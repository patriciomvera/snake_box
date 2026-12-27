import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 68727060930637) (lf 286739) (lf 286739)) (node (lf 25841275035683) (lf 3424585) (lf 25841275035683) (lf 25841275035683)) (lf 95509714830349899919622172) (lf 1080987069898670280)) (node (node (lf 117108525670547) (lf 8892402629997261095088) (lf 117108525670547) (lf 117108525670547)) (node (lf 3020251173) (lf 3408241) (lf 3020251173) (lf 3020251173)) (lf 106115557171361) (lf 136904298930377)) (node (node (lf 7969822190145161560200) (lf 3195139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1080969475564880044) (lf 116560312827956) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12027664488512367419458) (lf 9298167940976408625308)) (node (node (lf 1318945) (lf 3227943) (lf 1318945) (lf 1318945)) (node (lf 35737953542169) (lf 1736788) (lf 35737953542169) (lf 35737953542169)) (lf 6241755211) (lf 59930162520133))) (node (node (node (lf 13423149193) (lf 139104396091565) (lf 13423149193) (lf 13423149193)) (node (lf 100067236446375) (lf 3424597) (lf 100067236446375) (lf 100067236446375)) (lf 7084401006900703232156) (lf 51132995510293)) (node (node (lf 47832446984211) (lf 141303956054201) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992677) (lf 3473785) (lf 12684992677) (lf 12684992677)) (lf 5570601027) (lf 12765570287955624935450)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661834789) (lf 123157516910646) (lf 33538661834789) (lf 33538661834789)) (lf 1477224663142154248) (lf 122610245099679)) (node (node (lf 123705863938201) (lf 3211569) (lf 123705863938201) (lf 123705863938201)) (node (lf 101717107875993) (lf 128657893703776) (lf 101717107875993) (lf 101717107875993)) (lf 14832738501) (lf 7449894983))) (node (node (node (lf 13825851550) (lf 7449960495) (lf 13825851550) (lf 13825851550)) (node (lf 128104984289447) (lf 3162463) (lf 128104984289447) (lf 128104984289447)) (lf 11732417495893667069982) (lf 1761367)) (node (node (lf 963857191877664914) (lf 68726792364093) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11879702699) (lf 102264782405656) (lf 11879702699) (lf 11879702699)) (lf 55531042021443) (lf 68725718605901)) (node (node (lf 12684861595) (lf 3277077) (lf 12684861595) (lf 12684861595)) (node (lf 103366442524820) (lf 136351925076026) (lf 103366442524820) (lf 103366442524820)) (lf 8560262142083443769540) (lf 123710025212113)) (node (node (lf 11208532131) (lf 3359035) (lf 11208532131) (lf 11208532131)) (node (lf 9150449853405433495704) (lf 1966192) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 16040730831) (lf 1117024664621449416))) (node (node (node (lf 1220629) (lf 132507192107217) (lf 1220629) (lf 1220629)) (node (lf 58827831894059) (lf 3408231) (lf 58827831894059) (lf 58827831894059)) (lf 35738222010417) (lf 123709622509781)) (node (node (lf 88520954929289) (lf 141304224751841) (lf 88520954929289) (lf 88520954929289)) (node (lf 62125695672361) (lf 105564391079976) (lf 62125695672361) (lf 62125695672361)) (lf 125908377215173) (lf 139103053766869)) (node (node (lf 6375596059) (lf 3490077) (lf 6375596059) (lf 6375596059)) (node (lf 104465954168982) (lf 119860189937736) (lf 104465954168982) (lf 104465954168982)) (lf 120410416455883) (lf 9445746397716005191888)) (node (node (lf 95119098552483) (lf 3506497) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026797) (lf 12396644407632502292552) (lf 13355938164155175485482)))) (node (node (node (node (lf 1335443) (lf 110016382146554406048989228) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 3162443) (lf 3154452519) (lf 3154452519)) (lf 106115557187741) (lf 5704933443)) (node (node (lf 117110136316053) (lf 811091) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094042157) (lf 3506545) (lf 4094042157) (lf 4094042157)) (lf 141300197728417) (lf 9150593986187843240136)) (node (node (lf 50029859676187) (lf 3326211) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (lf 118211393151171) (lf 53332690034719)) (node (node (lf 53328528793625) (lf 3457321) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524279119897) (lf 128657222615126) (lf 66524279119897) (lf 66524279119897)) (lf 7315529805) (lf 1603340847750594596))) (node (node (node (lf 147339658756124) (lf 9298240007368016167084) (lf 147339658756124) (lf 147339658756124)) (node (lf 22542605918217) (lf 3359063) (lf 22542605918217) (lf 22542605918217)) (lf 9298010295745849426076) (lf 12544200348022960848916)) (node (node (lf 10256777044239291965458) (lf 140754200232120) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1433647) (lf 3219847) (lf 1433647) (lf 1433647)) (lf 6644359235) (lf 14832853195)) (node (node (lf 1946378261) (lf 3326221) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286613) (lf 136351656640566) (lf 33538930286613) (lf 33538930286613)) (lf 119311039013063) (lf 1008928926440472734)) (node (node (lf 1008894837821505688) (lf 3375413) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115288703129) (lf 1835104) (lf 106115288703129) (lf 106115288703129)) (lf 5436465227) (lf 196819158614054))) (node (node (node (lf 3422724115) (lf 131957436268750) (lf 3422724115) (lf 3422724115)) (node (lf 128104984289445) (lf 3440993) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405471) (lf 1540282755446358086)) (node (node (lf 13745439023113) (lf 1711436585126035516) (lf 13745439023113) (lf 13745439023113)) (node (lf 11745452199) (lf 117657945423896) (lf 11745452199) (lf 11745452199)) (lf 55531042086981) (lf 53332555767837)) (node (node (lf 14832378013) (lf 3227927) (lf 14832378013) (lf 14832378013)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (lf 8560262142083443769480) (lf 141302345490649)) (node (node (lf 1351717) (lf 3244349) (lf 1351717) (lf 1351717)) (lf 34638710399003) (lf 14966972615) (lf 1117024664621220008))) (node (node (node (lf 46731190509587) (lf 132507191877809) (lf 46731190509587) (lf 46731190509587)) (node (lf 10994736881380184383522) (lf 3539303) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 11806208975238511067168) (lf 123709622509769)) (node (node (lf 88520954912905) (lf 141304224555201) (lf 88520954912905) (lf 88520954912905)) (node (lf 11216124826914795126824) (lf 119858042454056) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1026937276696404162) (lf 123709890928845)) (node (node (lf 86441664369572614550798358) (lf 3178785) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515577) (lf 131954818023496) (lf 1515577) (lf 1515577)) (lf 129207314784459) (lf 9445746397715736690848)) (node (node (lf 125905692565667) (lf 3457347) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504349) (lf 123709085573325) (lf 62129722712165)))) (node (node (node (node (lf 1122313) (lf 132507057873069) (lf 1122313) (lf 1122313)) (node (lf 3691372583) (lf 3490125) (lf 3691372583) (lf 3691372583)) (lf 139100906021045) (lf 5839151123)) (node (node (lf 954862087519248530) (lf 2039929) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7315365933) (lf 3473779) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595545776) (lf 9150593986187843141784)) (node (node (lf 50031738707987) (lf 3482023) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 138550545711156) (lf 3691405331) (lf 3691405331)) (lf 1646665) (lf 52232909938719)) (node (node (lf 53330676293661) (lf 3195179) (lf 53330676293661) (lf 53330676293661)) (node (lf 66524279021593) (lf 1753174) (lf 66524279021593) (lf 66524279021593)) (lf 100344827939109294114947140) (lf 130307766132901))) (node (node (node (lf 13691617436) (lf 9298240007367613317292) (lf 13691617436) (lf 13691617436)) (node (lf 31338833158153) (lf 3490135) (lf 31338833158153) (lf 31338833158153)) (lf 35738356244511) (lf 119311307415701)) (node (node (lf 100615985504407) (lf 2072811) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449485359) (lf 3441021) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 1810525)) (node (node (lf 4093911069) (lf 3260687) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782356) (lf 109963645616186) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128106595147913) (lf 53332690051105)) (node (node (lf 2617548835) (lf 3506485) (lf 2617548835) (lf 2617548835)) (node (lf 136901614280857) (lf 138553766936676) (lf 136901614280857) (lf 136901614280857)) (lf 5302214727) (lf 132506789388457))) (node (node (node (lf 5570224147) (lf 1974385) (lf 5570224147) (lf 5570224147)) (node (lf 6789194545579406164104) (lf 3539297) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309471) (lf 122610110881943)) (node (node (lf 10330428900450345598996) (lf 17249050813) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040452263) (lf 128653061865496) (lf 16040452263) (lf 16040452263)) (lf 112713432342723) (lf 68725718556701)) (node (node (lf 8117414157133615939732) (lf 3408153) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437260579666835947558) (lf 125357211287616) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 58829979623499) (lf 141302345490593)) (node (node (lf 29140078338083) (lf 3277119) (lf 29140078338083) (lf 29140078338083)) (lf 34638576115739) (lf 1712209) (lf 59930565173291))) (node (node (node (lf 46732801155093) (lf 141303419347153) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816082649251) (lf 3309933) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421857) (lf 119311441666201)) (node (node (lf 119309428007061) (lf 141303419248833) (lf 119309428007061) (lf 119309428007061)) (node (lf 132503030849705) (lf 131952670539816) (lf 132503030849705) (lf 132503030849705)) (lf 47833655337027) (lf 139103322218653)) (node (node (lf 14966595743) (lf 3293473) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136309) (lf 117661971955796) (lf 66524279136309) (lf 66524279136309)) (lf 129207314768067) (lf 6778806339)) (node (node (lf 125906229469349) (lf 3293509) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977645) (lf 132506252353743) (lf 68726792478821)))) (node (node (node (node (lf 145140367032329) (lf 139104396091621) (lf 145140367032329) (lf 145140367032329)) (node (lf 100617059377319) (lf 3342673) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472877) (lf 1744981)) (node (node (lf 47830433718291) (lf 25233924152) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906218155) (lf 3375481) (lf 15906218155) (lf 15906218155)) (lf 9445602263833815416992) (lf 51133398278219)) (node (node (lf 120407194837147) (lf 3178761) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (lf 44535120437257) (lf 123710025195679)) (node (node (lf 106113677910169) (lf 3457325) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614297269) (lf 136354072559706) (lf 136901614297269) (lf 136901614297269)) (lf 15906480331) (lf 129757943210148))) (node (node (node (lf 148439304618014) (lf 62129856929839) (lf 148439304618014) (lf 148439304618014)) (node (lf 10920724719606218129416) (lf 3440987) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 34638576148511) (lf 120960776315028)) (node (node (lf 118208171532435) (lf 1925307) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243495) (lf 3383707) (lf 4228243495) (lf 4228243495)) (lf 46734143692867) (lf 53332555816989)) (node (node (lf 6241624093) (lf 3391763) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (lf 128107668906181) (lf 1585320401457348640)) (node (node (lf 2886000675) (lf 3424567) (lf 2886000675) (lf 2886000675)) (node (lf 136901614182553) (lf 138554169589866) (lf 136901614182553) (lf 136901614182553)) (lf 7449862223) (lf 136905372803273))) (node (node (node (lf 10134659219) (lf 13577312605488510795824) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123400) (lf 3457381) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 860289795624386718) (lf 122060287959190)) (node (node (lf 88520954929301) (lf 141304224653501) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622121) (lf 1245208) (lf 35737416622121) (lf 35737416622121)) (lf 125907840311491) (lf 123709890977997)) (node (node (lf 4228128799) (lf 3522841) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579116744491030) (lf 138551351017536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 12175256455500821782594) (lf 141302345474257)) (node (node (lf 55528894308389) (lf 3375425) (lf 55528894308389) (lf 55528894308389)) (lf 11584825526706189451290) (lf 53331750395977) (lf 13355938164705535475786))) (node (node (node (lf 86321931657363) (lf 141303419314353) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053944579064430763) (lf 3285391) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744825) (lf 123709622493337)) (node (node (lf 7969714099905612644488) (lf 1157563658807279808) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607917) (lf 100067638165556) (lf 132504104607917) (lf 132504104607917)) (lf 5839069255) (lf 8265136760400524181660)) (node (node (lf 12819095703) (lf 3178789) (lf 12819095703) (lf 12819095703)) (node (lf 31339772715033) (lf 128657088397396) (lf 31339772715033) (lf 31339772715033)) (lf 1053962173263995074) (lf 811043)) (node (node (lf 1026919682362613922) (lf 3293511) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 68723839311901) (lf 132506252353737) (lf 68726792478765))))) (node (node (node (node (node (lf 548883) (lf 68727060930605) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 3457353) (lf 30239321546787) (lf 30239321546787)) (lf 95509714830349899516968988) (lf 1080987069898653896)) (node (node (lf 117110136283283) (lf 9445818464107209818288) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009387) (lf 3441009) (lf 4094009387) (lf 4094009387)) (lf 141300197728441) (lf 123709622395033)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 1080969475564880040) (lf 117659824472116) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 113812943986883) (lf 1826911)) (node (node (lf 35736342749213) (lf 3375401) (lf 35736342749213) (lf 35736342749213)) (node (lf 66524816023605) (lf 119861129461846) (lf 66524816023605) (lf 66524816023605)) (lf 7315497035) (lf 59930162520101))) (node (node (node (lf 368669) (lf 139104127590605) (lf 368669) (lf 368669)) (node (lf 100067236438178) (lf 3473749) (lf 100067236438178) (lf 100067236438178)) (lf 9298023808194401697964) (lf 1531274456545771588)) (node (node (lf 47832447049751) (lf 136904835801273) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218149) (lf 3506553) (lf 15906218149) (lf 15906218149)) (lf 6644342851) (lf 12765561280206010400794)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661834773) (lf 125356540198966) (lf 33538661834773) (lf 33538661834773)) (lf 1477224663142137864) (lf 1008928926708973774)) (node (node (lf 123708011454621) (lf 3244337) (lf 123708011454621) (lf 123708011454621)) (node (lf 136901614297257) (lf 131956428636256) (lf 136901614297257) (lf 136901614297257)) (lf 15906480325) (lf 7449665575))) (node (node (node (lf 1204243) (lf 13503521126143666798638) (lf 1204243) (lf 1204243)) (node (lf 128105521160359) (lf 3318163) (lf 128105521160359) (lf 128105521160359)) (lf 11732412989545260630046) (lf 52232641470487)) (node (node (lf 963870386419851410) (lf 208915598770268) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11879702695) (lf 105563317338136) (lf 11879702695) (lf 11879702695)) (lf 46734412161093) (lf 68725718605853)) (node (node (lf 14832345243) (lf 3326229) (lf 14832345243) (lf 14832345243)) (node (lf 101167217803412) (lf 138550948364346) (lf 101167217803412) (lf 101167217803412)) (lf 7969930299079227113608) (lf 141302345490653)) (node (node (lf 11476967587) (lf 3391803) (lf 11476967587) (lf 11476967587)) (node (lf 9150449853405299277976) (lf 138555109113976) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 13893198023) (lf 1117024664621449384))) (node (node (node (lf 29138736029715) (lf 132507192107185) (lf 29138736029715) (lf 29138736029715)) (node (lf 58827831861283) (lf 3424615) (lf 58827831861283) (lf 58827831861283)) (lf 35738221944865) (lf 119311441764553)) (node (node (lf 119307817394327) (lf 141304224751809) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446957) (lf 109962437656616) (lf 62126769446957) (lf 62126769446957)) (lf 125908377247941) (lf 121510733455517)) (node (node (lf 4228112407) (lf 3440927) (lf 4228112407) (lf 4228112407)) (node (lf 101167352037526) (lf 123158724870216) (lf 101167352037526) (lf 101167352037526)) (lf 129206509478091) (lf 8302034753247350751392)) (node (node (lf 99517145063587) (lf 3522881) (lf 99517145063587) (lf 99517145063587)) (lf 35738222026781) (lf 12396716465226540220488) (lf 15906726091)))) (node (node (node (node (lf 1597587) (lf 132507057873125) (lf 1597587) (lf 1597587)) (node (lf 3691323431) (lf 3195211) (lf 3691323431) (lf 3691323431)) (lf 139101174472891) (lf 5704933395)) (node (node (lf 117110136348821) (lf 811059) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315267629) (lf 3359091) (lf 7315267629) (lf 7315267629)) (lf 106115288670369) (lf 8265118743802991411352)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 128654940913716) (lf 3557187603) (lf 3557187603)) (lf 113263121064130) (lf 53332690001999)) (node (node (lf 53330676293663) (lf 3506473) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953443865) (lf 131955757547606) (lf 35737953443865) (lf 35737953443865)) (lf 6241755205) (lf 1603336999258325028))) (node (node (node (lf 1417373) (lf 8855504637150434525356) (lf 1417373) (lf 1417373)) (node (lf 31339370061863) (lf 3408215) (lf 31339370061863) (lf 31339370061863)) (lf 1564735) (lf 1531274456545656852)) (node (node (lf 87421443301523) (lf 136904768684216) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719403) (lf 3375485) (lf 3288719403) (lf 3288719403)) (lf 6644392003) (lf 14967070923)) (node (node (lf 4093878299) (lf 3162383) (lf 4093878299) (lf 4093878299)) (node (lf 31339638464533) (lf 138550679928886) (lf 31339638464533) (lf 31339638464533)) (lf 128107132035271) (lf 1004422578034032798)) (node (node (lf 1008911880453079196) (lf 3391797) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 136902151184565) (lf 128658162139236) (lf 136902151184565) (lf 136902151184565)) (lf 5436465223) (lf 196819963920422))) (node (node (node (lf 5570207763) (lf 131957436268718) (lf 5570207763) (lf 5570207763)) (node (lf 128105521160357) (lf 3473761) (lf 128105521160357) (lf 128105521160357)) (lf 106115691372719) (lf 1540282755446358038)) (node (node (lf 18143619768329) (lf 1711436585126035516) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226795) (lf 119856968712216) (lf 12819226795) (lf 12819226795)) (lf 11953868503918762827842) (lf 68725987057741)) (node (node (lf 12684861589) (lf 3277079) (lf 12684861589) (lf 12684861589)) (node (lf 31339772698647) (lf 117660629778496) (lf 31339772698647) (lf 31339772698647)) (lf 8560262142083443753096) (lf 123710025179297)) (node (node (lf 24741763391523) (lf 3277117) (lf 24741763391523) (lf 24741763391523)) (lf 33539064487979) (lf 16040714439) (lf 1925227))) (node (node (node (lf 46732801122323) (lf 141303419347177) (lf 46732801122323) (lf 46732801122323)) (node (lf 96218878664867) (lf 3359083) (lf 96218878664867) (lf 96218878664867)) (lf 11806208974138999439392) (lf 136904298930391)) (node (node (lf 101715631349909) (lf 141303956250849) (lf 101715631349909) (lf 101715631349909)) (node (lf 11216124835161333678124) (lf 123156577386536) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1026937276964839618) (lf 139103322218709)) (node (node (lf 10805829787) (lf 3211553) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558581) (lf 136352864600136) (lf 35737953558581) (lf 35737953558581)) (lf 120410416439491) (lf 9445746396616225063072)) (node (node (lf 125906229436579) (lf 3490115) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860085) (lf 132505178595533) (lf 68727060930667)))) (node (node (node (node (lf 40134926082057) (lf 139104127639781) (lf 40134926082057) (lf 40134926082057)) (node (lf 10846928735012546469922) (lf 3178833) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 106115557138605) (lf 6107586627)) (node (node (lf 954862087519273109) (lf 3080313) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 90673421238059478307651620) (lf 3506547) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9445602264933595545760) (lf 9150593986187708924056)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 1474612) (lf 3959840803) (lf 3959840803)) (lf 44535120453701) (lf 12913153249393756454942)) (node (node (lf 53330676293657) (lf 3244331) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288719541) (lf 123159932829786) (lf 106115288719541) (lf 106115288719541)) (lf 14027432139) (lf 128108474179749))) (node (node (node (lf 385055) (lf 1957999) (lf 385055) (lf 385055)) (node (lf 10920724719606218145828) (lf 3539287) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738356211759) (lf 121510330671253)) (node (node (lf 118208171548823) (lf 2072795) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 3473789) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 53332555817045)) (node (node (lf 6241394717) (lf 3293455) (lf 6241394717) (lf 6241394717)) (node (lf 11363446580124630417428) (lf 116560715481146) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 119311039013061) (lf 53332689952801)) (node (node (lf 2885984291) (lf 3522869) (lf 2885984291) (lf 2885984291)) (node (lf 106115288604825) (lf 1867876) (lf 106115288604825) (lf 106115288604825)) (lf 6375989323) (lf 136904835899593))) (node (node (node (lf 3422773267) (lf 62129856946257) (lf 3422773267) (lf 3422773267)) (node (lf 8560118009301034123428) (lf 3375461) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 864796144299327662) (lf 119311441649815)) (node (node (lf 10330428896601853558792) (lf 16980484285) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040583343) (lf 131951596797976) (lf 16040583343) (lf 16040583343)) (lf 117111478853827) (lf 105180088500219139439820828)) (node (node (lf 1302559) (lf 3424537) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947542) (lf 128655746220096) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 50033081278531) (lf 123709890961617)) (node (node (lf 55528894275619) (lf 3309887) (lf 55528894275619) (lf 55528894275619)) (lf 11584834534455804051498) (lf 53331750412365) (lf 59930564976683))) (node (node (node (lf 46732801187861) (lf 141303419347121) (lf 46732801187861) (lf 46732801187861)) (node (lf 129204361715875) (lf 3342701) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744829) (lf 136903762043033)) (node (node (lf 101715631349897) (lf 1157563659344281824) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607919) (lf 136350717116456) (lf 132504104607919) (lf 132504104607919)) (lf 4899528771) (lf 139103053717709)) (node (node (lf 10671579287) (lf 3359011) (lf 10671579287) (lf 10671579287)) (node (lf 35737953558569) (lf 119860995244116) (lf 35737953558569) (lf 35737953558569)) (lf 981897982156300482) (lf 6778806307)) (node (node (lf 125906229502117) (lf 3342661) (lf 125906229502117) (lf 125906229502117)) (lf 35738221977629) (lf 123709085556937) (lf 59930565189709)))) (node (node (node (node (lf 110512261243017) (lf 132507057823949) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 3342675) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472861) (lf 51132995625029)) (node (node (lf 30238650343447) (lf 25233924152) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686309) (lf 3408249) (lf 11879686309) (lf 11879686309)) (lf 1597507) (lf 51133398278171)) (node (node (lf 102814874558611) (lf 3211529) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286643) (lf 116560447045686) (lf 33538930286643) (lf 33538930286643)) (lf 1477224663142154308) (lf 123710025162959)) (node (node (lf 123705863954585) (lf 3506477) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288719529) (lf 138553095848026) (lf 106115288719529) (lf 106115288719529)) (lf 14027432133) (lf 127558718357668))) (node (node (node (lf 1433759) (lf 7584211023) (lf 1433759) (lf 1433759)) (node (lf 97318121824421) (lf 3490139) (lf 97318121824421) (lf 97318121824421)) (lf 11732417495893935570990) (lf 118761551593620)) (node (node (lf 118209782145171) (lf 1794235) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468967) (lf 92369177608216) (lf 7449468967) (lf 7449468967)) (lf 55530236715075) (lf 51133398294605)) (node (node (lf 85837127663781805736280084) (lf 3490067) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973625493) (lf 125356808634426) (lf 101716973625493) (lf 101716973625493)) (lf 128106595131529) (lf 1585320401457250336)) (node (node (lf 3422871587) (lf 3473719) (lf 3422871587) (lf 3422871587)) (node (lf 7084382990303170461848) (lf 1917034) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14027448523) (lf 136905372803241))) (node (node (node (lf 10403094675) (lf 1657386792661942320) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034107016) (lf 3506533) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1581121) (lf 118761685827734)) (node (node (lf 84122774184073) (lf 141304224522429) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695688745) (lf 98967321215016) (lf 62125695688745) (lf 62125695688745)) (lf 125908377182403) (lf 139103322218715)) (node (node (lf 6375612447) (lf 3162395) (lf 6375612447) (lf 6375612447)) (node (lf 105015777091735) (lf 1572928) (lf 105015777091735) (lf 105015777091735)) (lf 12175328513094859710530) (lf 123709890896033)) (node (node (lf 55528894341157) (lf 3408193) (lf 55528894341157) (lf 55528894341157)) (lf 855787295844155546) (lf 62127843418185) (lf 13355938164705535475754))) (node (node (node (lf 99516071190675) (lf 132506789224625) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053944579064422562) (lf 3309935) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691323553) (lf 136903762026697)) (node (node (lf 7969822190145161576596) (lf 1157561459784024256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132504104607913) (lf 102266661453876) (lf 132504104607913) (lf 132504104607913)) (lf 5302181955) (lf 9298167940976811344028)) (node (node (lf 14966579351) (lf 3227941) (lf 14966579351) (lf 14966579351)) (node (lf 66524279136297) (lf 131955623329876) (lf 66524279136297) (lf 66524279136297)) (lf 1679437) (lf 7181459523)) (node (node (lf 1026919682631049378) (lf 3342663) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 68723570810925) (lf 1008921229322191048) (lf 68727060930661))))) (node (node (node (node (node (lf 548899) (lf 68726792429645) (lf 548899) (lf 548899)) (node (lf 2751782947) (lf 3490121) (lf 2751782947) (lf 2751782947)) (lf 106115557187765) (lf 5839167571)) (node (node (lf 99516339658901) (lf 9445818464106941382832) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234859) (lf 3457393) (lf 7315234859) (lf 7315234859)) (lf 106115557105825) (lf 136904298930329)) (node (node (lf 17044376608787) (lf 3227907) (lf 17044376608787) (lf 17044376608787)) (node (lf 3691421747) (lf 119858847760436) (lf 3691421747) (lf 3691421747)) (lf 118210990497987) (lf 53332690034775)) (node (node (lf 53328528793629) (lf 3408169) (lf 53328528793629) (lf 53328528793629)) (node (lf 31339638497305) (lf 123159664394326) (lf 31339638497305) (lf 31339638497305)) (lf 5436448837) (lf 59930162274341))) (node (node (node (lf 630813) (lf 139104127590573) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 3490133) (lf 1384489) (lf 1384489)) (lf 9298023808194401697948) (lf 1531274456545771540)) (node (node (lf 10256632915856673923090) (lf 140754200363224) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 15906349229) (lf 3539321) (lf 15906349229) (lf 15906349229)) (lf 5033746499) (lf 12765570287405265141786)) (node (node (lf 981886983952629915) (lf 3260685) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 29140480991253) (lf 128655075131446) (lf 29140480991253) (lf 29140480991253)) (lf 128106595147973) (lf 1008928926708973726)) (node (node (lf 123708011454617) (lf 3309873) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614297241) (lf 136354475212896) (lf 136901614297241) (lf 136901614297241)) (lf 15906611405) (lf 196819964149830))) (node (node (node (lf 1543675923) (lf 132507192090831) (lf 1543675923) (lf 1543675923)) (node (lf 128104447402121) (lf 3375457) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405495) (lf 47834326425623)) (node (node (lf 1253401) (lf 208915598770236) (lf 1253401) (lf 1253401)) (node (lf 12819243183) (lf 109961363914776) (lf 12819243183) (lf 12819243183)) (lf 55530505183301) (lf 53332555767885)) (node (node (lf 10805813397) (lf 3162391) (lf 10805813397) (lf 10805813397)) (node (lf 103366241058964) (lf 1523770) (lf 103366241058964) (lf 103366241058964)) (lf 8560226109437932765320) (lf 123710025212065)) (node (node (lf 11476983971) (lf 3440955) (lf 11476983971) (lf 11476983971)) (node (lf 1531963) (lf 2031736) (lf 1531963) (lf 1531963)) (lf 14966972619) (lf 1080992018976014504))) (node (node (node (lf 46730922074131) (lf 141303419363561) (lf 46730922074131) (lf 46730922074131)) (node (lf 10994520702001000833058) (lf 3457383) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779568176) (lf 136903762043093)) (node (node (lf 119307280507017) (lf 141304224686305) (lf 119307280507017) (lf 119307280507017)) (node (lf 62126769446953) (lf 116559507521576) (lf 62126769446953) (lf 62126769446953)) (lf 954875284611965122) (lf 139103053766861)) (node (node (lf 6375596055) (lf 3490079) (lf 6375596055) (lf 6375596055)) (node (lf 855785096552431766) (lf 125357748158536) (lf 855785096552431766) (lf 855785096552431766)) (lf 120410282221763) (lf 9445746397716005191840)) (node (node (lf 125905424130211) (lf 3547567) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311931) (lf 12396716473473078771788) (lf 1071986469458493610)))) (node (node (node (node (lf 1597603) (lf 139104396091627) (lf 1597603) (lf 1597603)) (node (lf 3154436131) (lf 3260747) (lf 3154436131) (lf 3154436131)) (lf 103916399665325) (lf 6107619411)) (node (node (lf 810733705035423890) (lf 679987) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094009381) (lf 3391859) (lf 4094009381) (lf 4094009381)) (lf 141300197630113) (lf 9150593986187843240088)) (node (node (lf 50029859659795) (lf 3416479) (lf 50029859659795) (lf 50029859659795)) (node (lf 3959873587) (lf 131953475846196) (lf 3959873587) (lf 3959873587)) (lf 117661167575234) (lf 53332690001951)) (node (node (lf 35736342732825) (lf 3522857) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524816023593) (lf 136353804124246) (lf 66524816023593) (lf 66524816023593)) (lf 7315497029) (lf 1603340847750348836))) (node (node (node (lf 1679517) (lf 9298240007368015970476) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 3424599) (lf 26940786663433) (lf 26940786663433)) (lf 35738356244535) (lf 121510599237829)) (node (node (lf 100615582834835) (lf 1153058409375531192) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719399) (lf 3391869) (lf 3288719399) (lf 3288719399)) (lf 97322144410151951708749891) (lf 14967070875)) (node (node (lf 6241361947) (lf 3211535) (lf 6241361947) (lf 6241361947)) (node (lf 33538661720085) (lf 1490998) (lf 33538661720085) (lf 33538661720085)) (lf 128107668906183) (lf 1843297)) (node (node (lf 1008911880453079192) (lf 3424565) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 101716973658265) (lf 131956697071716) (lf 101716973658265) (lf 101716973658265)) (lf 6376005711) (lf 136905372803301))) (node (node (node (lf 1812127763) (lf 131957436039342) (lf 1812127763) (lf 1812127763)) (node (lf 101716705222793) (lf 3490145) (lf 101716705222793) (lf 101716705222793)) (lf 106115691372703) (lf 1540278906820018198)) (node (node (lf 31337759301641) (lf 17249050861) (lf 31337759301641) (lf 31337759301641)) (node (lf 16040452267) (lf 123155503644696) (lf 16040452267) (lf 16040452267)) (lf 11953940561512800755778) (lf 68725987057693)) (node (node (lf 14832345237) (lf 3326231) (lf 14832345237) (lf 14832345237)) (node (lf 30239992635415) (lf 119859653066816) (lf 30239992635415) (lf 30239992635415)) (lf 1663051) (lf 141302345490641)) (node (node (lf 29139809902627) (lf 3309885) (lf 29139809902627) (lf 29139809902627)) (lf 33539064487963) (lf 16040845519) (lf 61030211084363))) (node (node (node (lf 29139004497941) (lf 132507057856721) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204361732267) (lf 3391851) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421881) (lf 123709622509721)) (node (node (lf 119307817394325) (lf 141303956250817) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751783085) (lf 125355600674856) (lf 106114751783085) (lf 106114751783085)) (lf 1026937276964864197) (lf 123709890928797)) (node (node (lf 10805829783) (lf 3244321) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813353) (lf 138551887888456) (lf 31339772813353) (lf 31339772813353)) (lf 129206509461699) (lf 827491)) (node (node (lf 99517413531813) (lf 3178821) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860077) (lf 123709085573321) (lf 62129722712141)))) (node (node (node (node (lf 145138219417609) (lf 130307900350669) (lf 145138219417609) (lf 145138219417609)) (node (lf 96218610196643) (lf 3211601) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138589) (lf 6107586579)) (node (node (lf 1237015) (lf 25233924152) (lf 1237015) (lf 1237015)) (node (lf 11879686315) (lf 3539315) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595480224) (lf 1794139)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 102266795671606) (lf 3959840787) (lf 3959840787)) (lf 40136939708425) (lf 123710025195735)) (node (node (lf 10625612834976808796184) (lf 3260715) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 101717107974313) (lf 125358956118106) (lf 101717107974313) (lf 101717107974313)) (lf 13758980293) (lf 130307497435301))) (node (node (node (lf 647199) (lf 7584211051) (lf 647199) (lf 647199)) (node (lf 10920724715757726105608) (lf 3359067) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356211743) (lf 120960776315076)) (node (node (lf 118209782161559) (lf 2072763) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243499) (lf 3506557) (lf 4228243499) (lf 4228243499)) (lf 111063963566275) (lf 53332555817037)) (node (node (lf 4093878293) (lf 3326223) (lf 4093878293) (lf 4093878293)) (node (lf 11363464594523139899412) (lf 117660227125306) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 128107132035269) (lf 53332555735073)) (node (node (lf 3422855203) (lf 3359031) (lf 3422855203) (lf 3422855203)) (node (lf 136902151184553) (lf 131957099724906) (lf 136902151184553) (lf 136902151184553)) (lf 6375989319) (lf 136904835899561))) (node (node (node (lf 5570256915) (lf 1657386792662171728) (lf 5570256915) (lf 5570256915)) (node (lf 8560081976655523119240) (lf 3391845) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 864796144299327646) (lf 122609976533143)) (node (node (lf 10330428900450345598984) (lf 16980353213) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8781505959783715651750) (lf 136349643374616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907571876035) (lf 105181121517887267174711324)) (node (node (lf 2214846491) (lf 3473689) (lf 2214846491) (lf 2214846491)) (node (lf 11437233557518980268054) (lf 131954281152576) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 58829979639883) (lf 141302345474265)) (node (node (lf 29140078370853) (lf 3326271) (lf 29140078370853) (lf 29140078370853)) (lf 11584834534455804051482) (lf 53331750412361) (lf 61030076801067))) (node (node (node (lf 10182836931263069331474) (lf 132507057660081) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 837765199746654370) (lf 3162479) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691389105) (lf 123709622493385)) (node (node (lf 119309428072601) (lf 1157563659344281792) (lf 119309428072601) (lf 119309428072601)) (node (lf 106114751766697) (lf 138549740404776) (lf 106114751766697) (lf 106114751766697)) (lf 47834058006599) (lf 139103053717661)) (node (node (lf 12819095707) (lf 3457315) (lf 12819095707) (lf 12819095707)) (node (lf 35737953558553) (lf 123159530176596) (lf 35737953558553) (lf 35737953558553)) (lf 1053955576194228418) (lf 876643)) (node (node (lf 810742502202319010) (lf 3162439) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723839311925) (lf 132505178579145) (lf 59930565189677)))) (node (node (node (node (lf 11275534473) (lf 132507057823917) (lf 11275534473) (lf 11275534473)) (node (lf 95668787273890) (lf 3375445) (lf 95668787273890) (lf 95668787273890)) (lf 139100905971885) (lf 51132995624981)) (node (node (lf 47830836387863) (lf 141303956185305) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685025453) (lf 3424633) (lf 12685025453) (lf 12685025453)) (lf 4765294659) (lf 12765570287955625001034)) (node (node (lf 120407060603027) (lf 3227913) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638579237) (lf 117659958689846) (lf 31339638579237) (lf 31339638579237)) (lf 12101424440460528091144) (lf 123710025162911)) (node (node (lf 123708011454623) (lf 3457327) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288719513) (lf 1785946) (lf 106115288719513) (lf 106115288719513)) (lf 14832771277) (lf 129757741613220))) (node (node (node (lf 1695903) (lf 7584210991) (lf 1695903) (lf 1695903)) (node (lf 92919941079177) (lf 3277149) (lf 92919941079177) (lf 92919941079177)) (lf 11732417495893935570974) (lf 120960574849172)) (node (node (lf 118209782210711) (lf 138554170359994) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449600047) (lf 98966247473176) (lf 7449600047) (lf 7449600047)) (lf 46734412128323) (lf 68725718605909)) (node (node (lf 10805813403) (lf 3178773) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 128655343566906) (lf 103915996881045) (lf 103915996881045)) (lf 128107668971721) (lf 1585320401323032608)) (node (node (lf 6644129827) (lf 3506487) (lf 6644129827) (lf 6644129827)) (node (lf 9150449853405433594024) (lf 136355548954736) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14027448519) (lf 132506789159081))) (node (node (node (lf 10403111059) (lf 1657386792527724592) (lf 10403111059) (lf 10403111059)) (node (lf 1400875) (lf 3539301) (lf 1400875) (lf 1400875)) (lf 35738356260913) (lf 999917878962077846)) (node (node (lf 101715094462613) (lf 1153060608667254972) (lf 101715094462613) (lf 101715094462613)) (node (lf 62126769446959) (lf 100066832859176) (lf 62126769446959) (lf 62126769446959)) (lf 117111747322053) (lf 123709890977949)) (node (node (lf 2080595991) (lf 3244315) (lf 2080595991) (lf 2080595991)) (node (lf 105015642742935) (lf 116561655005256) (lf 105015642742935) (lf 105015642742935)) (lf 12175328519692063703115) (lf 141302345474209)) (node (node (lf 10773132750418941878306) (lf 3440961) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1548349) (lf 62128917192781) (lf 13355938164705535279146))) (node (node (node (lf 117108257235091) (lf 9445818464107210014928) (lf 117108257235091) (lf 117108257235091)) (node (lf 1417261) (lf 3342703) (lf 1417261) (lf 1417261)) (lf 141300197744801) (lf 119311307448473)) (node (node (lf 7969822186296669536392) (lf 3162371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864788446912544936) (lf 105565196386356) (lf 864788446912544936) (lf 864788446912544936)) (lf 5839052867) (lf 9298167940976811278492)) (node (node (lf 14966841503) (lf 3309861) (lf 14966841503) (lf 14966841503)) (node (lf 66524279136281) (lf 136353669906516) (lf 66524279136281) (lf 66524279136281)) (lf 5436448843) (lf 7181459491)) (node (node (lf 1026919682631073957) (lf 3375433) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 68723570810909) (lf 1080978823360118984) (lf 62129722662989))))) (node (node (node (node (node (lf 141841429446674) (lf 68726792429613) (lf 141841429446674) (lf 141841429446674)) (node (lf 30239724216359) (lf 3539273) (lf 30239724216359) (lf 30239724216359)) (lf 106115557187757) (lf 6107603027)) (node (node (lf 117108525703317) (lf 9445818463007429755056) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703013) (lf 3482023) (lf 3288703013) (lf 3288703013)) (lf 141300197728433) (lf 136903761928345)) (node (node (lf 32437673631771) (lf 3260675) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (lf 118211393167559) (lf 53332690034767)) (node (node (lf 35736342749209) (lf 3424553) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279119913) (lf 125358687682646) (lf 66524279119913) (lf 66524279119913)) (lf 6241787981) (lf 1603340847750594628))) (node (node (node (lf 630829) (lf 9298240007368016167116) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 3539285) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401632412) (lf 1531270608053633044)) (node (node (lf 10256777031044749778962) (lf 140754200363192) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 8707709976289488486564) (lf 3187075) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570617411) (lf 14967087323)) (node (node (lf 1286173) (lf 3293453) (lf 1286173) (lf 1286173)) (node (lf 33538930286629) (lf 131953610063926) (lf 33538930286629) (lf 33538930286629)) (lf 110514274869385) (lf 1008928926708908190)) (node (node (lf 864779649745649816) (lf 3227955) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288703145) (lf 138553498501216) (lf 106115288703145) (lf 106115288703145)) (lf 8707854109071898132676) (lf 196819964149798))) (node (node (node (lf 1812111379) (lf 132507192090799) (lf 1812111379) (lf 1812111379)) (node (lf 101716705222821) (lf 3408225) (lf 101716705222821) (lf 101716705222821)) (lf 106115691405487) (lf 52232641372183)) (node (node (lf 18143619768341) (lf 208915598639164) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040468655) (lf 116558433779736) (lf 16040468655) (lf 16040468655)) (lf 55531042054213) (lf 68725987057749)) (node (node (lf 12684894365) (lf 3211543) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163456660) (lf 109964048269376) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262138234951729288) (lf 123710025179345)) (node (node (lf 93469629776035) (lf 3522875) (lf 93469629776035) (lf 93469629776035)) (node (lf 34638710399019) (lf 2064508) (lf 34638710399019) (lf 34638710399019)) (lf 16040714443) (lf 1117020815994978472))) (node (node (node (lf 29139004465171) (lf 132507192074417) (lf 29139004465171) (lf 29139004465171)) (node (lf 10994736874783114616866) (lf 3506535) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568160) (lf 119311441764505)) (node (node (lf 119309428007063) (lf 141304224686273) (lf 119309428007063) (lf 119309428007063)) (node (lf 11215908654132681343016) (lf 117659019165736) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1026932878649893058) (lf 139103053766813)) (node (node (lf 6375858207) (lf 3522847) (lf 6375858207) (lf 6375858207)) (node (lf 104465886920854) (lf 128656283091016) (lf 104465886920854) (lf 104465886920854)) (lf 129206375243971) (lf 9445746397716005126304)) (node (node (lf 99517413499043) (lf 3359043) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504365) (lf 114912858317001) (lf 1941613)))) (node (node (node (node (lf 13020446866) (lf 132507057873101) (lf 13020446866) (lf 13020446866)) (node (lf 3691307043) (lf 3342667) (lf 3691307043) (lf 3691307043)) (lf 103916399665309) (lf 5839151171)) (node (node (lf 954848893111279762) (lf 203416228479026) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7315234853) (lf 3424627) (lf 7315234853) (lf 7315234853)) (lf 7121298999747529801888) (lf 9150562459341049888920)) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 136351522422836) (lf 3691405347) (lf 3691405347)) (lf 117661570228418) (lf 52232909938767)) (node (node (lf 53328528777241) (lf 3162411) (lf 53328528777241) (lf 53328528777241)) (node (lf 66524816023577) (lf 138552827412566) (lf 66524816023577) (lf 66524816023577)) (lf 7315628109) (lf 130307766132933))) (node (node (node (lf 1679533) (lf 9298226494919463764140) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 3473751) (lf 26940786647049) (lf 26940786647049)) (lf 35738356244527) (lf 121510599237781)) (node (node (lf 118207768879251) (lf 1153058409375531192) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228259887) (lf 3416479) (lf 4228259887) (lf 4228259887)) (lf 13356277955) (lf 999920078253801626)) (node (node (lf 2214830101) (lf 3244303) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608782372) (lf 105565599039546) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 119310502125705) (lf 53332690051153)) (node (node (lf 1335331) (lf 3473717) (lf 1335331) (lf 1335331)) (node (lf 136901614280873) (lf 136354743648356) (lf 136901614280873) (lf 136901614280873)) (lf 7449747535) (lf 132506789388489))) (node (node (node (lf 3422740499) (lf 131407344681134) (lf 3422740499) (lf 3422740499)) (node (lf 128105521225897) (lf 3514795) (lf 128105521225897) (lf 128105521225897)) (lf 105015911309487) (lf 1540282755446259734)) (node (node (lf 18143619751945) (lf 17249050845) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226791) (lf 125354526933016) (lf 12819226791) (lf 12819226791)) (lf 11953940565911115702338) (lf 68725718556749)) (node (node (lf 14832607389) (lf 3375385) (lf 14832607389) (lf 14832607389)) (node (lf 34638307581975) (lf 123158187999296) (lf 34638307581975) (lf 34638307581975)) (lf 50032947060803) (lf 123710025113761)) (node (node (lf 55528088969251) (lf 3211583) (lf 55528088969251) (lf 55528088969251)) (lf 34638576115755) (lf 8781650092566125297862) (lf 59930565173323))) (node (node (node (lf 46731190542357) (lf 132507057856689) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204227498147) (lf 3457387) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421873) (lf 136903762043081)) (node (node (lf 101715094446217) (lf 141303956119745) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783081) (lf 128654135607336) (lf 106114751783081) (lf 106114751783081)) (lf 1630279) (lf 139103322218701)) (node (node (lf 12819112095) (lf 3277089) (lf 12819112095) (lf 12819112095)) (node (lf 31339772813337) (lf 1638472) (lf 31339772813337) (lf 31339772813337)) (lf 129207314800843) (lf 7181475939)) (node (node (lf 125905692598437) (lf 3227973) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860061) (lf 132505178595529) (lf 62129722712109)))) (node (node (node (node (lf 145140366901257) (lf 130307900350637) (lf 145140366901257) (lf 145140366901257)) (node (lf 100616656707747) (lf 3244369) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472885) (lf 102157552558725185994768402)) (node (node (lf 30238247673875) (lf 25233924152) (lf 30238247673875) (lf 30238247673875)) (node (lf 11611234469) (lf 3252619) (lf 11611234469) (lf 11611234469)) (lf 9445602264933327044768) (lf 52233044189267)) (node (node (lf 87421711769747) (lf 3383707) (lf 87421711769747) (lf 87421711769747)) (node (lf 92484965266054652776169490) (lf 105565330604086) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 44535120453641) (lf 123710025195727)) (node (node (lf 10625756950164884652056) (lf 3309867) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 101717107974297) (lf 131956025983066) (lf 101717107974297) (lf 101717107974297)) (lf 14832738507) (lf 129757943210180))) (node (node (node (lf 647215) (lf 62129856929871) (lf 647215) (lf 647215)) (node (lf 10920724719606218145800) (lf 3391835) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 34638576148527) (lf 990910679573102740)) (node (node (lf 100615985488019) (lf 1925339) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468971) (lf 3539325) (lf 7449468971) (lf 7449468971)) (lf 1613893) (lf 68725987057755)) (node (node (lf 6241361941) (lf 3358995) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608667668) (lf 119859250413626) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 114912455598217) (lf 1585320401457348688)) (node (node (lf 6644080675) (lf 3408183) (lf 6644080675) (lf 6644080675)) (node (lf 136902151184537) (lf 136355146301546) (lf 136902151184537) (lf 136902151184537)) (lf 7449731143) (lf 128108474212521))) (node (node (node (lf 82814444134824463330082835) (lf 1657386792662171696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560118005452542083208) (lf 3424613) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 864796144299262110) (lf 122060287959238)) (node (node (lf 10330428900450345582600) (lf 141304224653533) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1450033) (lf 138548666662936) (lf 1450033) (lf 1450033)) (lf 117111747289283) (lf 123709890978005)) (node (node (lf 2214846487) (lf 3490073) (lf 2214846487) (lf 2214846487)) (node (lf 11437260579666835849238) (lf 136352327729216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 58829979607107) (lf 123709890961569)) (node (node (lf 55528357437477) (lf 3350935) (lf 55528357437477) (lf 55528357437477)) (lf 11584834534455803985946) (lf 62128917192783) (lf 58830516477995))) (node (node (node (lf 10182981046451145187346) (lf 141303419314385) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1053937981860438178) (lf 3211631) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691389089) (lf 136904298930389)) (node (node (lf 6789122479188201341064) (lf 1157563659344150720) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030833321) (lf 1376296) (lf 132503030833321) (lf 132503030833321)) (lf 5302198343) (lf 9298167940976811344076)) (node (node (lf 14966579355) (lf 3522851) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023607) (lf 125358553464916) (lf 66524816023607) (lf 66524816023607)) (lf 1053962173398221003) (lf 811075)) (node (node (lf 1026915284316102818) (lf 3211591) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723839311917) (lf 132506252353741) (lf 68726792478797)))) (node (node (node (node (lf 13423018121) (lf 139104396091597) (lf 13423018121) (lf 13423018121)) (node (lf 100066833784994) (lf 3391829) (lf 100066833784994) (lf 100066833784994)) (lf 139100905971869) (lf 46734814781461)) (node (node (lf 47832447000599) (lf 141303956185273) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906250925) (lf 3449251) (lf 15906250925) (lf 15906250925)) (lf 5033730115) (lf 12765570287955625000986)) (node (node (lf 120407194820755) (lf 3178765) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638579221) (lf 119858981978166) (lf 31339638579221) (lf 31339638579221)) (lf 1477220814650114056) (lf 122610245099727)) (node (node (lf 106113677893785) (lf 3178801) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184567) (lf 125359358771296) (lf 136902151184567) (lf 136902151184567)) (lf 15906513101) (lf 1062977070777794724))) (node (node (node (lf 1695919) (lf 7449960527) (lf 1695919) (lf 1695919)) (node (lf 128104447402149) (lf 3342685) (lf 128104447402149) (lf 128104447402149)) (lf 11732417495893935505438) (lf 990910679573102740)) (node (node (lf 819742003801809042) (lf 2072701) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 91277957943850287122169894) (lf 100065759117336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 55530505150531) (lf 51133398294557)) (node (node (lf 10537361557) (lf 3227925) (lf 10537361557) (lf 10537361557)) (node (lf 103366442524836) (lf 131953878499386) (lf 103366442524836) (lf 103366442524836)) (lf 128107132035209) (lf 123710025212121)) (node (node (lf 87650737709102135901454371) (lf 3522871) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9150418326558640242840) (lf 138554572243056) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14966989007) (lf 136904835670185))) (node (node (node (lf 84672462880915) (lf 141303419363565) (lf 84672462880915) (lf 84672462880915)) (node (lf 58827831877675) (lf 3359079) (lf 58827831877675) (lf 58827831877675)) (lf 35738356162593) (lf 122060220711062)) (node (node (lf 119307280507029) (lf 141304224751857) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737416605737) (lf 102265856147496) (lf 35737416605737) (lf 35737416605737)) (lf 125907840344261) (lf 121510733455565)) (node (node (lf 4228112411) (lf 3277083) (lf 4228112411) (lf 4228112411)) (node (lf 104465954168998) (lf 117661166649416) (lf 104465954168998) (lf 104465954168998)) (lf 113813212455107) (lf 123709622460577)) (node (node (lf 10773348923201055662114) (lf 3473729) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738222026805) (lf 62128917192777) (lf 13355929156955920744490))) (node (node (node (lf 99516339626131) (lf 9445818464107210014896) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703019) (lf 3375473) (lf 3288703019) (lf 3288703019)) (lf 106115557171377) (lf 136903762026649)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1080961229026328744) (lf 109963242962996) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 5839118407) (lf 9298154428528259072156)) (node (node (lf 8191210140627843104918) (lf 3211559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953542185) (lf 138552693194836) (lf 35737953542185) (lf 35737953542185)) (lf 5167996997) (lf 1876069)) (node (node (lf 1368103) (lf 3408201) (lf 1368103) (lf 1368103)) (lf 95507501207548606221221916) (lf 1080987069898670284) (lf 62129722662957))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13bc3264df5813e19326f9c28d050e11aa6f8c7e10fb6160c2ac4def80da0cc2667c071199d2fb65f68a5e9bdb0f7c2334deb870637a618383df065d247e48f80289bcf0da444c4de587ea0e0c6604de39af6231a6f0ccbd112d2f765ee8a9c9bbf18146eec0710c49376e26387869bb30e2444b4bfd99261e1a47fc8ff17f9375e4498dd59532374e48b8a291ba313e43244dcf8fe2230a6e6cbdd1441372e44980711b8f371c5514dc9956a371e64b86249b8b0fd44634dc380e20cc26e0c76f0fe236fe2638dbd8f0e2f7452b4dbb8fd636e64618d7b9af62ab26dbc4c71b6b1e1c52c86229b67097c131869f0d3a042c0888db18aae15445fc4c03816a300a6d7cc850f1128265538a08884b12c42ca84ea8847109401584229a3717dc68d4c9b8836326a6d6c59f0b361e5a6d5c39b06bd36a60d186f10ec920be2d280310de220ba08cc1190d5d369e2d084e49b4b16842754da3870a368600980d69b3f2e443328b809b3b0c1459645298cb214a432f4d9b82da05e424a46e58dce1b926ccc3b3034a03fa6cbc6830ed1365620b83409b27199c32d4d918e361d826c7c2fb092136361c188969b17308c4494d89910e0b1c43e4d87921a361652387389b07078c6c0c21504ad35fe3138d7d943e35ee4868d799536224a6bbcce91125280e5438a029aeb1c6c6b9c5070cb935c63f387969adf1d4407f4d6d8e0a1ce26b5c4e10c7d35a66458a9a9acf0ec44544d65991618aa6b1c1ff06c5358648b8a290c91357e33988aa9abb1d4432c49839aae260a6adca9f1459356660386489aaf2ae45144d5585420d0a6a9c2e5047135466238a529a9f060407f49d1926229e44e84d4d83e21ec43cc4d4b8eea352627c87a49a8f07c43d8880b0f3135164a28aa712d1329e1d38ca694832a9c5204d4385de123a6a0c3dd067d34fe202833e926b0e9c17d848e921700e448589349a7b0fac1ea4d3b8bbe1cea69cc3691151342e685862a9a6f287c5578a469a6b34245004d338e6a148a698c305066534be1cc88aa9a5b12bc2854d2b903600c2694c235131b24544c64987953e261a693c17d059e115a692cd19118d348e6498c449a4326d448b89830469347e27087969a3b207c4434d1b9036221a67ac81f19e934665ed89ac9a2f2f6c5104d158eda1e92689c76d0f51344622283609a1f33dc4c24d0d859e0102685ca210e7a34264878a489a0f28944638913156934161cc88a89a0733f44ed4d0192262a8c44b4cff875622a267ecaaf135533ee38a865899f327fc67bcaaf14a933d6410803099e72a8c4abca4f12ad33c66238a4499df1ee44524ced89ba18d2675c9b515722762674c90f1539256e553895a99cf2a7454f89dc99cb2774671c90f153a2252670c7bf1911337e3fd8c4299bb136c66dc55f0969336620b83930925335e17d849699ab0cf43ce4cd3954230643d34cd189c600c2667c6050c4d33361cc836093130f94463491192222622665c88f13522ae45454cc989ae18d2663c825006133161da88a69987070c13b4cc1913232fe4638cbd953632ee5578aac99731adc4868aad118d32de33588ef114932d633288aa99670eac4534cb18cca196a657c90d14c132b61c9836098d331a411a4cab8e42197a654cc6d1369329e17d8498994b314c19749b3922a26ca651c3b505f60962650c627193f287c4868c9d9536225a64dc419006132661ca8362992f244c5124c9591c622a2649c62714b329645438a2299230ccc647ca25191b293c4d84c8b955e287a644c3af1155321e3c58c85981e26ba641c3a7080a32060f8833e98ff1e9463ecc47153131ee54e8a9f150531e635b88c698ef13dc3d24c758eda1e2a639ca03150e2a824c0ca97130131c64718c6f873e229a4e0c917138131b648b8a99113131ae1cf88a898d326244888c6795422262632caa30a3e28164898a0498c719ec4524c6189fe19242dc87a498bf0eac62ec8ed114d316e3ba888e98b313843ce4c578c1a1c3c27f864898ab198c32d4c539132308661089aa98a30e641b14c4f91d62292626c4ff0eea20fc3d2499592be29e44ca4c4b860e0fac1974c49860a0db410583330f5226a4623cab914bd3116263878a98871db43c44c4189c618c461fc345187b105461dc413006130e6303888e986f199432c4c3585560992619ca09154e27b2618c79b0f32168c40e8030985f1e6c3cc85a309c930b63b787e90fb530ae3b787f10fb129ae55c8a6a98531dbc3f04c278466309652f8ab91305308e52a8c21955e2a6a60fc0a301422f8a60ecacd00e22c1a60dc9bb18332a1c5324c1780c2189260ac1c90f39304e030833298231e1c607c91114b1303604f83529817082c1a84c07980e28a2481c90300d624040034c09921a287c3124c07922e2872602c79d0f2e1ed40fa4bf7800e076c5fb46e58dca00c2601c6710cb524b64968c0180522486481892097ff20d43d34bfd91fa001a5fdc06b00e62fe60038bf7805223f4553891e97eb22641a88bf395322fc655c89b497df28a45f6c91717d72a644494be98ff62f9e1fa88c497cb131c5b14be3841e08445f0c00700722404554892c97bf24b401c4bdd91862f6e4878ab097b3223c44a8a8b15722a625ebc3a101fd2f5627787a897a702d432d4bd1811218ea5e7c377112d2f360f8879a97972c5c5e4c38d15b9) (q (ReplayFast.packedGroup 6 0xa452189269f6f18343244fb591121e1a7d9c7e70f393ec63f588c49f5f1adc5b9475f8ebe221a7d6c87f0b3e2212542ca85150e292a7d5cd7110a93ea604a83549f4f1ed44554fa5834612527d1c76d16ed27464e880389203240400349f1948627c27d0c09509de19727cfc6b71d9524861738029124226827cec0290996248c4f7ca9713dd3e6e15782ad06a13e6603083309f0307247c04f978f7e1a1c4564f95838607ea7c9c01b01ed3e4635b88c2955b2abc55688c49f1f1a1c4554f8d83fe0d527c5c20f0ef21e9a7c4c83b107a00e44e8843e9f0f16644164f858f7e19bc4564f838a0a196a7c0c1ff04a13dfe0b5813d03513df60c0873a9ec33d843d24f7b896e3de62e885429eef1eec4534f758f6a229a7b9c7fb1eb53aae42a8a5f9d56297a7b8c7bf1d193dbe3df88ac9edb1efc4554f6b8a12195a7b4c56d09693d9e3db87969ecb1dd45bc4f638c1a2dca7b0c8890c993d7e45c8b789ebb23c42fc88849eb7215c4628f5999762a027abc4df0f2d34ae01c892b123120a640e8d2a904f209c017882894c700e4495899e93eb2a9c4fa4455953e298c3d3445388aa00ec2294f5589f2224c732864e9e032ac452486cd1e02231a7a9c6f50de600c27a8c6ef0de200c27a7c70b0e763d362d586489e97120c239835e9e9314c432d4f4782fa115a7a2c5df106a1fac42a4c7d912a31f43d44f4386860cfc0a5808e9e83113405883609e7f22ec5a24f3d967a0f945a94f3b8b3e17ea6dbc76d1b6d3ce61b98f37861a10b41a84f358f76393a6dac4c70c0e36d2799ca8d111d3cc628987369e5f07943cc4cf999f2147a796c6071cb53cae3378cee9e5307642638f1a9e4f1eb43cf4f25860e0c1458a4c398cca18e2608c4c7182230e2702c1d91e4a3a526c3ce051b0e3982687cd0f046932be27c888f195e1e92495caa7125530466088a909e4b32141974f23896215d26a8c7a51aa21e1a790c88f1b0e192253acaa714e93c7e01c80a5126229e44a54a55955e295278ec307065d3c6e3118a590f153c6604a864c9e2f3bbc3244f158392310a789c7ff0f113c460638e4c9e1f1f9c4614f0d85ca2172489c07112262ad2785c7fb098e3c264618d170c45288654f8a2094af2a7c52b4953953e254a783c8ed19fd3bfe1828dc506d63bfa782c8bb08ad3c0e2908ab114032a7c5004f0182621ce277fcab113720d4a4dfc9e5137d3bf60f8879c9df707c41284ef9906a1e9277bc76d0ff6376a77ac3b3091d3bce2ef8ef183261cf2777cc19145d31b66368a5e9ddb3b7c4ef4eeb8d623ba63fd8db89dcf37844c44ee58416004c11a4ee388560d7a770c4ef0c913b7e5438a849dbb13e476dc5df0a3535a64498d690c453b663d78d1e991b13bc32b4a25944a32341984ed7896e188a76ac8b1109d345627c8d149da71fa47204ed18f5e221a1a7c34f0f55307e1a98c1f06a124be497803898ff31fc4494a2d94922a7c5168dd09d9f13e4532c649145e2a1c53287a49d9b20cc4414a4d949e2932765c7eb11853b263fd87869d8f1ac46604ec583921e22761c60d1cc13b063f387989d7f1ac44634ebd87d6231a486c90d155a371275dce7306813ae66ab8a449d6f1f9c7534eb5921a2ab44614bdd912a1fec5ee4eb387ba3302758c76d1c293abe6238aaa9d5b2adc4d9832e9d572ae453f4ea981120402753cbdd11293a9665d8a469d470e9407f4a5594aa310a750c8350eea1e9254eca9d1d0d26ae182832e921f291c524890d121e26ac50083330a463a7e0308e969d3b020c1a24e9b816a364a74cc3bd01120f0274bc4b70c753a560ec8c429d2719cc6b34e918fce1e1a747c623188e287254eca9d11253a3633788aa9d1701c41994e8984161e9a743c5df0e6d3a16105888f0f4e32be6578a8c93732a7c4dc4e83953e298a740c1d9065e32146224e7f816a39f61ce80fe9b8f371c44c4e7b816a03fa514c3df07a9245e27c85df0c9228a448b8a450e6d26f65188a4f137939e67028351151a2abc4db4e77860a2a2e48b8a8b111d361e5158aaf1519287e6c38a1e9ceb181427c84c70c92301c3114d09871e064c44b8739153b342454e4e7387ba231a489c913144a39326accd591c9939c60ec8c749cdf0b9411b4e6d813e064c3258e6b9452245c52287389cd3064c39c4e6787222262732cd571531398e64f8e4c9cc3027c3254e5f8c9634066808a309cbb0b9442b4e5b898e188a72cc3dd065d395e30286229cab177c729c7050e6d39466c58c449c9f0ebc4534e4d8c0a1892725c5df106a2152724c1890e75391e6c587889c8b226c61187889c8718145ec4e418ede1e2271fcc53066d38f61c7889893c7376c2638c92922b24544f14e3b94a61e2271ccd17119138de0c980130716035a71ace0917b72f6c52b4e3387320cfa718c5df10a938be2ef885c9c5b13e43d44e2b87261262714c351044e1192713c0890689389626287869c47183c47f4e21813e387e21683529c3b1b1c4614e1b91ca237270cc6b11c2f12dc31e4e1584161ea2709c6090c162fe2708cbf306a5383e3b787f309921e1a4dac9b51572253a706c0610685382e27c864c9c131fc44624e0784160d52702c30d111d35066a088c49c071dbc700c7e90f0d37fe326851501a537f60c6806d01a137ee003897f12032aa44804df9832224b649680389bef) (ReplayFast.packedGroup 6 0x318c5b7508183260f7c4ee8a491fc6284439c873b085e10c416f86b90d6a1754496507f8f662dbc27c90711e4141f6172837f08c941ee1db88aea0f31eb43cc5073978e2c4c5e28b9120e62e7283bc4e116dd41d65b782e51c5d41ce306830715ee0e1c44b8a9b138e41c63ba904ca09f413c0ea891ea0df136c25a506d938e35e2252c4a5176541ae3ba8baa9a8b0b6c42d44a5878a35142528b9116261db45ce83070c1a2a2c54c8bc515ee41a61c38894894b40742528b90a0cf031c39c5065855a268417544a5894a2e72831c077120e2502830cb5b20bf28dc82089a8894b2ea45e384a5162525860eb83e105be097c4b044a58c1a0c1c3b68a8b12ea259c7908a53148a26a44bb89990c962bdc0ec904d20be1ac47a9869d0e721a7c6d9827d0aaa12942a88157021604446008923120a2f7c10081bea0bf28dc5ad81d920a22b641c28f1d07ba237482ec7e70f11416e33f9059874a22a282bc09506c141560888bf8a0a724044a380a4a0a319fc81e504f860e1ae435a891f07ce0cd478e8045070a01da826c8b11775412e1d28687115141261c383070c0a1acc44b8a9b15322a8c64589c71aae293432490430e6d411e1ef8a0d85ca2832822c4cd000e27ca821c4a90c4a188c03585130b0a4092820c76d151540fe18389c6a07b0edc454503b933a29ac6d987da9a8b35145a249618fea258281cc3a5114d35166a28b12a06b1fd44fc4d45970235145d95025899a27b43bc88fe9a8b2e7457b901d17222ea430383070d6640945158a470c961cdc39c8157206a0db41bf83851a8a1a7c51c90378eda25ca6a2c157021604440ca8d45014940d63b681d90c0e0c1c4b98975111e28e464b89b30d3e1a747268a371e3a042c2be807107ce40ce0ca9031921225ba812c607204940be0ca855b13ce25ba812c307204940b61838c8b19fa271c1998f1d0ee21dcc039806b07ce23fc48f902b8d8a40a62648622a04f224c54d90258eda271a811c60d0c954086810838d07062b6a810cae1070e2bf280fd01f06f60e1c57c501f95b60dc456e4a3787be28da80ecba917221c145ce501b861a0d4280cc63b095e196a80bcba50d6e2e6280ac5bf0b921522809c42d07ca1192808c5dd0bae24b2807c08b082a0d02806c09f0c9d402e8058add07222afa805c37d06f62aea804c391002608e2803cba90d6e2e72802c1710351400e414803109c61e72800c2cd05a2071a7ffc5c90b8a12d27fec5c90a1d3fd67fa8ffb97761fc45d94ff997762f047fbc8350fb13fd65dd8ff117653fce3b687f10f0d3fc63b78786952f2a5c5da87f117593f9656c8ba915ee2dbc799c5df00261482758cbb315ee3ac459647258b9a1c9c01d884c8e471c9401e8722957305ec0604aaf89ba150a554c4d30a852a9e41a8ba0953f2a7c56e837515752a7e1c58373157d2a5e3f587fb17552a565918a4f15f12a4e31d814d0c692a4605d8360948700245214a8f87d61fec5278a879a322312542c02d024129e64e387a90c8b19141aa4a4f83b2312a521c08314770d0c1a082a103ed28de183837f03b20cba51ac42d06e61192518c67b14371ecc4554a1183260e2c2354a0d861a10b41b9820b06a2282e675846493f3075c62149eb950a21724ebc2c11fc900a64eb8028800f275c00349d593ae27524a6c9d71299250e4eb89428073290c01c49e9948627e24b8ca4312e1249653c8924921329e4484490794f2241a4f3ca7914190c5e54b8316920b2a5c482497b952e25ea4a4ca97129124fe54b893e923b2a5c48e49e59552282a4c8caa91321263e553898e928b2a9c4a24973953e25ca4e3caaf1e65015e557805693872abc51b49a7955e270a4b1cab912c524e655c893892532ae4494499d957228d249dc9e5127505a64f28168933727944e3495993ca25622c8ca4f0b2125965278964926f293c49b413b949e04ea498ca4f126126665278a3a92ef293c51844ad950e12b215fca87057d25865438960837f2a1c0df488f952a223a4baca93111d25ce547888e92cf2a4444746179436185a2c8ca110b2112b64f484ac92cb27ac256496393ce12b218bc9a7062d0afe4ce82be8527266c149496193320a4a0dfc975037d24ee4bb81be927325cc0df416992ce05a249bc96502d124ce4b181688277258409d40579272015a498c93b00ad24a649b8056807324cc01c4925926200e2014c9290051248e49180289213249401440079212001a483c907000d2416482800698231dbc6084d518eda354263ec76d18f937f61c08dfc9fdf20d46a54f9787723e5a7f6c7b519893d061ce8f409b5323a46d44e8d8f663a327cac2971f293fae1d58d3e986b09fc61a4f238b2a3c8a7f4cf3f17393f9e3b687770ef223f600381df11fa2a9c4bc4fe5852a0c027f1c1930702119a7f0c01b01fd316e3b38761034a1a3a546caaf151a316a7efc1a309313f760cf84989fb717342df88849fb321fc2e088869faf006c2a44fd586de3032537ca8714dd2ab655688969fa7006c08049ad953e26b2536caaf14d93f4609e84929f9f135425a4fcd89be1e7a556caad15353f2e3068b709f9317dc3b34fc7901e2044018492b925600e214cc29904ed3d8627c8f609f8b1484291849d099d3f0e3668fc187fa231a7dfc2bd05760d427dec05b06813eee03683fd06613ee609b8330924f))) (q (q (ReplayFast.packedGroup 6 0xcc286ac6050c95434e1ef818b08cd434618383e9219f01cc19850cd82e21252865c33102520f52864c013046d431e0238114a18b205c3ce50c38bb242fe0098522a16f1ff42ee8854a0c307646298f1ca05b07643c640c7818e28fe4598bc68dab00a451f86d4818f031c5894fa18eee1de45f040c7818e2ea241cca8b11621dd45d042018eea2a2a063c3070402031c57b8bc717022e7430386b31f422f141c3889715362a845518c8b19fa270c4e38edf149a37743128623217601cc03584a320c21c1c384902d176620e46f588b117761df448388ff12de247c0ca85850e7920e625b81c9039a1e7447f89050fce204c40c891f125e2eec5e0858510722152816c1d920594186251869d0e6e15fc2d4891f141223fc3be855a9f432e04359860715ee0c1c8308bb3208e2b641c280711922377485b81c9143a288c513870315163b7c501895913660cc41ee83df16b63e843378b6f0026368c06981810e66025485f879b185e4306257865ea17f228c3d6852109322f043d082d710b53e8656c8af7114a1ecc3d68b6f1782004c7f28fa101a5411e33988a511521eb41d283b7208e2f0285bc6b30c0e0c1c6488ddd039a075450e8c8b133a2a2c523869f0d3a1cdc0858111095615f45fc5061860e076485b8ad90ce622a41db9060a17b1b243628c00a1770e1c849c3072125187e19988890c3e1e2a85cc1cd03aa384a85bc385192301c46488ddca16b182430588fea16719cc81e4e5b8c0e1acc72d420184022ea2858c615120942be67e833300c2270c31c8e9f0d62222434f4ef9a0422252487c66511491f360ec8e9e8403243c0638bc7173a2c4c10087030e0e1c24826830717662bdc0ec876f0f9a2f143328c37114a22a432b809506d213bc74f895114c242bc3dc8ef9178142be4548af716de3ac41b4839f074a2d6c56c8013032603523e6cbb30ede0c1c57b81d9070e225454d8aa119ee33f474f89110f120cbc33386630fe61fd41f48ad916de247c009900912560ab411a420196262f1c57b8bb304022f143e6904c9dcb284451a8ad9074a2cb23e6c66511520da4452830703b21dbc74f8a6115021f345b787b917821fa441a8e5d0f4e2d6c105839f16591f3633281d9060e22a41b4876f1d3e26143e68a5d136628dc5ad839f20a22cb47728ad88f9b0764183876f1d3e298452387890f1612dc31d863500c21ac419989a9133a2a2c79887a50f5221043e682050d4220fc8464e9f99ee33f43c58e9f066508061838bb315ee076430c8387112a2a6c5508aa319ee33f45268333065e41341ee83e907ce1dbc8478789138e1e2c3f387f30c2a2374491891f120a1ac449f89ef04c61cdc39c8077099606fc2ea8189040224aa487c90f175142b6333904f816a1962487d04f121e2f1457b8bc7173a2c4c45883870e0e1c245dd90a7912a2a6c8408aa0a11f1dec843c613138d420660c83070eea271c30a861320e61e9c420892f120a098c0e681bea0e708241028be0a09f243c0638bc517522bdc5e38b9d162622c41c3830717761dd444a8a9b138e1854309904f20e6429c5b7507396260e1c44a8aa3149a2a6c67e908120e62f02840c387112a2a8460c8edf153633f43ba8a9d0bbe20d435a885b0f4e0b848435073860e20643cc81c91bd60cbc5ad83dd11ba1ac47a9873705f21744443504f978a2bdc1c38895153633f4183904f09c2198c31d907300c23d4c19988251829413e5e28af7070e22545518a4d153633f467487c916de42048278b5aa1030c1c1c3861907be37ac8408331039a2b6447f8667127a41cc03b86b103221ce2827c387112a2a8c5268957154230645018911153633f43ba83070efe186485687a50f4e13bc27b8209040a082c48288ff165a24bc8278e9b15b1413e49e80130312423c6d1873901aa1764036904ea15b20641c38833108220fc8568ad90cce41cc3588f530e6e0be42e88882a15b20643bf86190026423c2e8888305ae0be48048f530392237420d9002a11f1cec8478189215724ac4f650a98cce18d2853c4e10cc618d47a988250f2d429635a90a38bb21cda850c1810929427e0e48798a13b1e6c3cb82a303e9426e6d685faa1330b942325073a0e618e284bc39d212b02d41b0509387ce42460ea832ea11f1cdc35a8fc4921f031c5e38665114a1ecc3d688a9121e1c0c32b84ef17522bdc5e08b6f1162177c5dd8775106a1e945338c47140a29fc7f2885b076e0b945ad490f921e2c4a823cb2d208e2d6a846c6150c26043c5f05087840a089c4828f1d07d2248a487c3070cca22a41b488a50f661eb45d48af717822dbc2ef90870d621cdc4588a4914962eec7418edf0eea20d43d3885b044e08b448750878cca22943d68bc10c6a421c271878f135e237476f88b119362eec5ad883521170b9442d5089976a177c5b350878cca22a41b488a5187241ce31a80610f1e412619884a587ba2372063c4a520e62f1c3bf901d018e2f145d48af717222e045ce9049162541fe69b86229ac3358454c40c7a03a2ea45c88b81173a2c4c3598605060e41fc4588bbb0eea3c844e38a8b09de13e45158a47143a2dbc32587370e72189431185d1018e12dc2a0868715b136ce4e28a391b660f4a842ceb91d0d420e03886b30c4941ce2529073178e40745c88b9d16260c1c306907f11622eec3ba8f2109f2) (ReplayFast.packedGroup 6 0x22545e290c70a9e448c596906706a5153e56c8077208e24f44a08b9111fe2424306854f0d39451e57b902f170234cc57b902f1702401c75e8ab5149a2ac46748d5b140226e44d68b9d17520c1c1f590930662293c0308bb3112e2f14863916115b2451c8918b2d086e10e439b901117821eb44878ec31721448e8918e6916b5448e63787b30f5a2dbc7438bc0a18f2bdc381901d208e199448786570f661eb42779164a05f401c75e8ab5149a2aac4ce8ab114422e745d483072246181c1b6838706fe0e144b98b2d178a2b64863869d0d3e042c088810f09561ce439b81950b5225a4817877d11fd432e65d8ebca05f188c39c87370b0a40ba863d0f920393ebe3638faea18730048ad4c538ab600a4507457d8afa1cda4b8c97115ee2e046298d3386da0e1c1c28b2d178a416c56c4c5392e22e0457b8ba90d2a0c1c06383eb22a6432c4e28bc518a626bc4d489b11366303c5018bf11382255c55b83d507a63af446282850d9624244af804d06a62cb482d8ad91a6619ec5b7801301aa034c0c490c6809b0574026811498a72e044e28bc521960c1c1f58f1d21260cc452781cd176614745588aab156e26e450089c1122a0f541e9804718a6430c7f18927224a44b45ad89970066057413383530ef62cb44b9839f0c1e367c4544c53808e2e0456c80770cfe416449e8b2d12b60d4c0ae81148a3b0fac183833100c2432c75e88c50d621b2c61c86390c7a2e4433f867b096e2b645b78063002644b430784f10a3a424c49389971e3a073418383d507a64494019816122663c824e2cc53138a45566f08ebc938b0fac183833100c2424c5c090611766432c35886cb19c618f449189c509c224fc1ea889716de44940238aa302ba055403b8957002603528a9c97117022bdc5d48695060e031c1f59151178a45545588aab135a26e450089c10662293c0308bb322c22b648619147060e26b41988ad900c62bdc78e81cd212628048a98927225a0f644cb82b504ce1dec4b9860f094e2e4448787b30f5a45967f28bc0a18701845c090c31b3e19ec5b780130bb2458e27c8520a18718ec25b84e121862dba8b0caf70cfe18ec82c84e1165a00842168b5b076e03f404a8e06a2ab2e0457b9151178a1a541f58ebd1f86231436587d3135e26c460789111406255c8aa87f922bf22dc5dd51558d622e04600915515b234cc6cf867b16de004c8ab915b22bb0ae41578236a2b72f7c8acc5d509ea14828abc16302b20352738c1670e162f7a699c6b10c7218d47388061096e2dbc0098d32a2ab19fc31a84b71ce22dbc82c8b2d085a10e45ad90b3172210dc5ef84f50baa146a738c635096e44bc7388bb28fa71ac41838f1d21260cc40e6892700c2265c61c86390c7a2e4433f867b096e2b645b78063002644b430784f10fa6454c1ec851d938a28046ad851d0e5e19228a9c15f22491f4e15a826722661f4c4b28974a2a337841f58ebd1f86231435886cb18a60fac5c0906117660c1c67189c51e3a424c19881cd1246249c030893f132e18f425b84e1112e2dbc54d8aa11406454403b912d0026147c25484a7138d4546023804b07b2271c15a9132a29f1b4c4848a3ca29b314c198514b9406146a8a4c9a707a9432e18383eb1f862ac455589ad1382432a8a3cfc31a323eea8a2cab5149a1ce28a1c4f90c9d428e36590a2a283193c3248051014944fe3fd8c4317b6231289ec0450c22192a89dc7ad18dd44e60ea8334a26f175439d51358eea25ca899c7d104cd44c6270879ea25f138431a512d9e3a424c895c1cd17f144a6308804d0c95449e26d8634a24b0c1c84983311212011c4af811493a7314c85d49718d2a0c1c06383eb17522bdc3638ebd15622aac55a8a211ab62704526912306da0e1c1bf8385178a2d6c56c90b31722181472b8e4d222e25cc251807308820f541e981bd120a257408a870d02aa1ce2220c44102ce056439c44419c9a01cc72b84a3222e18141838441056a0f6408a895d12b625244828969014a1dcc0ca864d20861cf2220c44113a625c401c81951e9d448e3638ebd156233a44d68a21060e0fac44b8f1d21a2424c1988a4f178a07240e6806b00e22ecc56c90471722181472b8973096e128c3cd88ff0f66247c890c4c316dd1f561838ab1155626b44b989c107aa0f4c0de87d504ce008c0ea811500d60cd288cc30715622aac4d689c122320f5288fc8b7174144760398334a23719cc8275119860e4344198806b0229445e305806b0c49445660c8966a06f40dc55848ad8f7222b2889c5b70c9144466bd8ebca21b24ac8868bdea21f01bc06b510d923e12f4480510b8c12182c48050f39362255c64b89af1406303c0388013098e43cc699cd331b45442625b879aa20f071413a50d987be4362882c7751775440e3d68a0d1781440634390e0a1ff18145c850fd96b610b459650fb944a393271dca8b1c7543e63399058a1ef25744af890512121b1425e50f58eda3112879c4c70c46222462250f185620aec11950ed912e2a6c64590eca1df128c4e350ed925624bc5ef891f217a12f448290eb8c1601ac6e344bd8c1212f43114e2995322a945f889151c5143a625b879ca1cf0c1c70250e5898e1e324cac115132a099a871c4c70c5543863d988a4a1bf19bc2a550dd90ae215416d9010a1b718243bd8972a1b301c47f190d79a06)) (q (ReplayFast.packedGroup 6 0x64c7f18a11078610ac216822f165a415c06a47d7916640721decba915ee2f141c38bc7018e0f1c4738b5b112a2a6c67e86190fae2b643ee83bd173a25145c843bd8cce2bdc5e2838716b60f7c8308bb3060e0cc403088950c7218ec55186b109c2293401087390302040407c80b5077925161ef8387060e36343068a9b15322a2c67e89c31aae37ac198916b0c92073489e84a920c51f7656c838707be0c1c4a286670fba01841988c2120d125161ef8387060e338c5248ad90c322ea45c88d8d15362a6467e8d571bd60cc40e68061227a1f7433e8b6f0fda01dc49e88ff125313c48c847ed832204dc39c47e1928a23fc27891408faf0e1c1ef906117660c1c6ec8d090326274c54d8aa115322a8c5528cfd1406355c4ab8a4d122a37ac1988def0e76119c508806100c6161c216842f086208bc494912d22fe0354309894717be3d3c05443c7978e0f1c5e28ba911622eec4598b9d0e0e1c243eb43c7878e2f1457b83871782225454d8cfd018e23ec5e3861917520c1c3f68ad920e22ecc0ec906106660fa44598b9d18b21ac454e8b6f0cfa1f8474f81110ee21dcc831507195ee0e1c5e0889515362ea406390710d62235c54e8b6f09c22b6433e8cfd060e18ec0308c15066541c657b88b3070e225454d8cfd1542280c8388a98a10313848535071973a2b645f88bc115ee2ea418380c720e22e4433386390c6a44bc03084b700422dbc199916f0bbe148c596822906a141c6183860d20e22a2a83bcfef16dd1fb657b8bc5070e2f0444a8a9b19fa42ec5518a4d154224445e38ba9060e37bc3f68bb303b20ccc62c86b10e721cdc0c480cf20220b6c11c4c59870e225454d8cfd060e0764199806119ee18f425b88b11c062eea3f6cba915ee2f045e28387112a2a845018c130efe2a6c67e8def078e42ec5518a4d178e18648ce907716de1fb40878189126e1ce404e86b1214e2e423f6c6191542280c5518a4d153633f46f7877f20ee2dbc1838c590d623d4c39b85d70bba00a450790af17221fb48408bbaa15f2a646ab8a9b138618343248a8b0d3a12a43ba855a98b318645508a03154629343bf907716de304c18388b11776429c62c8b90a14f198c31a50778bbe4294009892313de3f1262cca990c1a0802609c4b709c245cc5b743c7978a031c47d8bc1078e059c5e38ba9178a22cc5ce87070fae41323f6c4e10cc6431431d81c918251f5e57b8387214d1b563338638878f2bdc1c38895154629345508911153633f45d48307078e41841988bb300c21b5454e8b6f09c21f5c56c867d0c751f5e85d83871bde1ce439b8189019e457480846d595ee0e1c44a8a9b19fa0c1c1e3832f039a41845d9833121762a646ab8aa114063b7c4e189a70c322ea47dc90770daa1ad44918927127e265c03b8615008e2a2c1ec86a5056a1f5c13346d58c321fb436a858718b2215283bccfd15ee0e1c7dc83070662018485d8ba900c624a435a912d0c261ddc54549298d62186436a858b0b0e18f485f9076878f2bdc1c3889515362f1c5d48307018e0f244948ad9078e2a745b7867d0fc22ecc467912e8fc333f40ec833300c21f748578b9c8fbb1b8431c43c795ee0e1c44a8a9b19fa42ec54c8619178e437482683c707920fa453683070fba1f8434c82008fbb1fb436a85810fb9437649483e915ee0e1c44a8a9b19fa42ec54c8d5718b30af456c842b178e2ea44588bbb106e467435a8c0117be10e40b18b2d073a42548118b9092530fa457b8387112a2a6c67e90bb1546293455089111dbe2ea44948739153a1cdc0c48b6f20220af415c82af21ba08cc3f381c903b231645d9492997520f1c1e483e915ee0e1c44a8a9b19fa42ec54c8aa11dbe2f1c183919d0d6a248c4588bbb211e20d43f0869915161df43e7890521ba018c0b189288fc329b44e186a511121f828cecbc7233722cc5ce5161a2c2065a0dec1bd226544763438a1a9dc3181477047d5997626da15bc307155627041e982b707aa2ac44d68039124a2f7c4cb895f0faa182c8858115039a44728ccc7990f3a1ecc2724d199a323af28cbc3851b85465668c8330a327138431d51918c1e19228c7c2e11006215a8bdcc37187201648bd518d9d7a3a9439b518b9aae27f28c4c3eb1d7a3f0c46286cb230f201c48f50478702411a8c2c6050c91460e05a867301fd3a8e05a86731d4546062ef885a9a9f02546a7517f870a37bc8498c00a0fb0f7c83e51398b7a17fa1f3c30707ce44e28bec67b225d45ee3328c390c6a448c04684af0d5e00b445b85758b8615d28bcc80b0f2d45de3639154a2eb1b240398e4ca2e7177c85f5171931e099a8b7c667073a02d484a847d01fd45ae35c916aa0631ce439b8157032a1774818516d87be3f8a3f6c58f0da9176e2ed87ed10a945ae085869ea2d3156c35251678026147a8b2c19522c324944b7515b8e76161c39c5153812a034a8a3c21b06bd448e09f805b0119436618383df1fc60f544d389da9f730c1c1f48fb8a18f12cc2e1850a9bdf0c1c1f48deea08f0c1c86c49d3870e274a063c0c7162540be1f688c5050a0f4a699c20b17e925c61f2819308cd153e0eb88071885031e063897115ee40bc5c08d3315ee0fac8038ebd155627041839147173a0f540858111205e2e0455a8a4d133a2ac46748a01137226b45d48f1d21260cc452781cd1766) (ReplayFast.packedGroup 6 0x2bdc00980c516b61f5c4768731178203543238fe48a3b1ac45d486c7170245f45b783c30a3a01845e08da311da064c5ad47d797521b1c5c087e70d961ac45ad88ed1782200c3f58909124e25bc4cb87d715b219fc1e18635225e01f426d8b6f001e177c0d7873b032a00cc0ac826707a51f5e28e889d18261e5a28ecc130c690f1e57b8201178a2ea428e8b810d8e3af455a8a4d156226e418383eb15ee465c56c90d1189607241e387030fae41a45ad894511da2f023ebca21060e0cc403590d10c4625cc25b84a30f3644b43d99120878f2bdc62581cd0d8e3af45588a2121a2424c1f58307066201ac87b8ab7122a2ad45268d5b1372465c56c8061231a27141e3818b0fae1194857842f0d0e44342ea8b6e8faf2aac4ce8ab114420b6422f910d223216a4303869c878f2d6c4768bc1078e40c43e9d0d5172114763eb8af704022f1462581c907d60c1c1de8b6f0042186445f8ba90a3a2d6c47c87ad0fa619fc6cf8ad90e0a1c343858fbb032629c436585d91d7a3a9439e4a71a2fe44945ef842f21b11f4e62581c907d60c1c1988061077a2dbc57b8ba9078618ec75e84b715622adc5008915215e0b64117851f0a4616d439985d908ce10b42188b2d17be45fc45583a515b114761008bc5189607241f58307066201841de8b6f0c322ea44768bc10bbe1fb433f8d9f15b21c14386870b0026147475e8ab11402458a28ec3071f76312c0e483eb066201841de8b6f0d621b2c31e917f18262f7c4ff8a0505b632ec5448e2f0fa614723f6cba9078618ec75e8ab1156a28045268c130e7a2b640c083b702011f5e57b88bf0fae2d6c47c885115ee08045e28c4b03920fac1838331077a2dbc30c90930efe2ea43f6867f1b3e2b647dd8063032627143658927225a29c430784f10c923c84515877b1976202446249c5a28a3af23f6c06107d62bdc5d483c31d7a463455a8ab70bb2175452689150fda1ce48578c0103160b645ef47d784022f144768bc104022f1462581c907d60c1c1988061077a2dbc5d485df0c32463435886cb0d9a0f0c33f8d9f0c7a2b64609806313fa44b46ab892887871ac431c43bd8f6613843cd4201870e45545d4838722ee1adc8a889c480232bdc5d480c7178e0ef447188df16b62f041ef837f05ca08041e18bb303b228dc4d78cfd1dbe24444ed8239046628d4508846b1dca119400882b9165a2b640c081910e66460c42e8b910ffa1ffc6008e7087872ea41008af711c62d6c46f8bc105ca0dfc1ef83c319fa276c51a8a1108d63b945968ad90302447401091830fad0f0e57b88e316b60dfc1ef8f1d039a0724183833100c2424c5d482010e06237c5e08edb170243448cb806b15b23df44ee89db13b228844dc8a01134e41a41e190631776204c3cc889f22061ecc5968021016a19cc07e43c3975243dc80e8b910d2a1c34385811507862eec40987990f3a1ecc25b8edd16dd42e627c851a87870f0c1ea842f221941a63028b910ce6446c32c8b2d012a387a7becaf705ca11ac23290af02b61cc4399842f0d0e19cc5b78b910e1639c48868c011202288c26184f122953b6e3818af705ca2ea483486e1203a199432b90af0c7613bc4ee84b709c2280476d8b6e84032bdc4718b5b11be2f04172837f07be08045d981d9146e26bc67e891113b608cc51a8ee508ca07fc7718b2c89572474491420195ee238c5ad88df17820b941bf83df09562e0410089a919fa355c4ed8a35142211ac7728b2d15b2060488e802116de460c5c887e18c0a3742100caf711c62d6c1bf83df1e3a0724183833100c212ac5c0919715b2237c5e082e504022eec4098799113a227c3d990af00422dbc4f081010bbe29347be420195ee0dfc86883df060e0cc478e919715b242e403082e50fc2080452289d91d0e42bc3438b6e8fc32bdc1bf83df1e3a0734183833100d601848cb8ad921a2424c36283c3123e44b44ec877b146a11ac85789c703161a1c3398a2b16de1f845c850b980c22bdc172837f07be181430e90b91722177433987370b0642be57b8a1108d63b9456c81810202447401049eb832601da255caf711c62d6c46f8bc105ca0dfc1ef84ab135233f46ab89db146a28442358ee5165a2b640c0867f223a00845b780ff012a02d48a18b908957186457b88e316b6237c5e082e506fe0f7c183833100c241a435886e1173a12ac0c887ed08d6160e48a8a5089570dfc84982e507be42bc2558a4513b21cdc39c84650bae17740c5842f125912ae183899d0d3a2a2c34f84ab022244b42ee858313d61cda857c37f07be3c740e6830706620b9430a8613225a241c2ee89410e6e01dc5288915142141c6324918b0a3541a6172863d0c7219fc56c8a1113ba28046095063860e080262cc73702b61cf21dec3bd15ee2f148348a9918b22e02714c5dd0b1a21524a2c1cd217242d42ee89691289338e0e490e898b32f1c18388b1177608044e9c6072335251639e815b03290f0e30e83c30efa2a2a3eec6070c450f1e22d8ad91d0e40c439c873716de06042ee8671121225bc0ca815906a62cb41ce80b501f6018419990b90c490f0e362861d12462a2c3bd8904877b2bdc5e28387178e0c1c06383c711ce2d6c1ef889515362a8c5528cfd12ae24546f583bd0e060f0c56c87d7215a2cb42168e2887872d6c1ef8af7178a0e1c6f58ba9018a)))) (q (q (q (ReplayFast.packedGroup 6 0x18f293dc60d17b11e0665d8781118549e630d89c68f03322c4e387810c4549de0c7873ca4eb076472252738326119c4ee8ce91c7949c6335926f91de33fa936c97903b9278650289e09d9b1db4105901b136e26ec67b8911140630643c382370a461e9c3f382d70ba23b32935c0b3035549a63b8877311fd43ce0ec90f3066544960ec9124a4cf0b9410591e10f4d44962638c45066622248925265877222a2931c2e50465498610582329d6b3ad45404da389f2004c0388605135e26a44d88a031aae325c4ab85211ba218946d185d10e061ac40c0925f8ece22743b14a87950e0cc251ac2e5146949764ba89771be9496e08080fd02da06aa48bc605122d44e62a391390a9549660c98a1f1bbd495e3b68f1aa4ab01cc929c4c909822fe2928c6c7118d493e463924d95162aaa925c605249339846038ddc8b07160c233524782e206aa922c2a3067d490e40383f7119549063308638a47f076c720523d902e2054018523b84161ddc1aa80a1120948e61d8923781120d0291ac64d24673bbc3d4445f8416027c27c80131bea28bc519891112b226fc11b80d508be0d5a918c7b90a9548be27e84ff17c148b620e841f006148ae3269229938e28aa841c6072105489e55888c4a44b202c43e52238c0a01c45128626a44312bc287521f8c1a25ca90ec70b2019486e4e389b6a4330ba42355217813e2b6290aca610f4d43de87b8e94a4270c143b68e951c0a082c52983f5188e2fc43d3835524230d440b18f88a41f0f94506520d90aa31ec44a42b3856606e4132520b83e21e62904c3f506fe07648ff52079cba481667b8a80a4071dbc87b8ed2a403231446183f907ee161c7f251ff94ae26b48fec78923f7222c19751f982e2069a8fbc57f099547d687b8786a3e707c48f8c817102a0cfc1a1814b006147be3b9830912e52fde0e98bf6a3db07fc77151eb87f647a640388c4a3cf1dcc18489c6a3cb0e641af51e38cca195a8f0ca5f10ad477e1f586bd0662323c31251dd82e602fa8edc35305720d528ecc60f09e219328ebc06306160cc28eac3f5070226b452b8337065e01b4031888b06121e243c58805100e12ec5fc513b91da44ea8e9c6390c76053c6684c3ba01e30ea5ffc77517fd47463c887930b4d473e26e90a6a39b069408051cb8e3634b2830c38720c147265588ebc9b2317c46c851c78cb6172469651c58b9634b28e1c67718d5470625b8634a37f21b43b551bd8bee1daa8ddc1a5073a04028dcc607236f2a3464e51b585f212528d9c6070d3d46c602c808ca35f173442751ad80c245328d5c2f9110546a60388dd91843308419851a783660a0413350e9a1d22aca0dbc1b703bd397e3028e5ea34b072476051a391de41428d0c9591465436e4778c6a9207436c3be8902a33f2aac4ce869c9ac322543028d609337266c55b5189916e2e628c1c03d018145be64b8974a2ab0b742324dc38702370a8a8cc390c761ba48a5c525228712bc27351418dae18e2899c7650ed616fc2fe4ed383b23b4a892cc8f0c4d448647791198d024382881c71d0e36010287bcc0f12cd43a676f8854a1bb076411a50d980c219e431c4cc79046331a862c4c71c05430e0a2876aa15f06943368e7ea0d319d4833c6eb0c71005e48c80169db719d476d5031847208d415682ea9fcb17847bec02914313c4635d86229dcb19b48274edb8dd644ba6a2c0710c4d304e3d288890c9129c63eb89c5123e1b2c40088c2938b1b344a2c3ef118d133e26789ef12451fb65248f012146247a3ebc3ed0e63200c462451d9ab6288478890d4888328846ad8a4d1c9a419c86a43e785620aec11b43c7851e2312008c01116250ade1c5819308d108c6338904e84031de410287a6818f12c42ca84e68023031c57b801107d608045e283c706fe2d6c4768bc104622ecc3fd88c51562295c74a423195ee08045e283c706fe2d6c4768bc106da0e1456c8369175244740108b6f056e2e0411889af13663b7c55b8ebd1e8a457c80342b79752177c5968ad904022f141f583070d8e3af48c68ab115662aac55a8a211ab63b7c4e08a4d0e7a06040ad9183203a2e4434a86050e1639344b980730882459415b8d4484630dfc5ad88ed17820db45968369070a2b6433f911d16de2ea42ef837f16b60fac18383e71d7a46345588703140242b43f68b9100c213e419a82310a410f9e30c8ba90bbe1dfc1f58307200e1b2c36683c300c20f9c19a8923046227bc7e28a05116e2a247a28bba878f2bdc1008bc507d62ea418383c717662a3c0ec8a4f178226bc4d489b1136633f44768c0f1382255c5268ab713b62d6c75e8fc3118a46244ad898f0e62147456c473197521b1c5c086b10cfe18d425b8c748a3b2ea43638b810d96201c600819312e210bc2188bdf0a3a367c33d870b226e2dba28ecba90d8e2e0440386b70d620f0c31a8061096e0344026878b07b21dcc89943c795ee08045e283eb17520f1c4d789a9136226cc67e8a031382255c5268ab713b63af47e188c50d622ea43638b8122fa2dbc3f383eb117e2bdc183851d15b219fc1e1863500fa021c25b84db09c6003c01881e90f321eb447c8bc108b6177c3eb851b0e0613bc27c8657172114763588ba90d8e2e048be8b6f0d960fac57b8307002614746cf873112e22844217843105be430a398c6b117521b1c5c0917d16de) (ReplayFast.packedGroup 6 0x163c2c4873ca61f0e04987542b8fe21dbc704878928530f740e4833ea84f1adc6e75425838207daa11c38d112911561058454982b1f9c60a54218266119aa0fc6791d515076696865aa8370fd41828330a8330024090541782c6192a968c8f125a2316aa0ac1631259504e1fc94118da2231aa07c6cf0986188aa06c3a51155502e1bb8356a6e30b749b854098c0a35a2a03c7810999501604a8ccca80707244c38238a8030fdc4018aaca7ff200c462828910ad444e2dc9112a7fb07ac1a24d5380260e2c6a953fb896e1e5a9fcc8c31ae312dc6b853f79a2e4b529facd7b25ad4f4e9e98a9aa7e70f9446253f187ee11929f7c5ad0b7221529f6c7750fb54fae4b48196a7d30d0c02c8f42a7cf0c544e353e585161192121c36704860d829f1c7e91aa14f864498c230f154f7e0c38466a7bb35f431253db8fe21e229ecc93f00e9375e3068dd69efb3df42f153d78c0e35a26dec7fb1b794f563638f098fd63c229e9ccbb27a31af446153cf9aae4cba9e6d2f508cd4f2e3638ecaa7933d143638a8119763b2a9e3c5df098e215490287869ba71c0c6e94dbf8d8e36fa9e2c36d1c094f0e67b8a2aa783271c4db8c0ca77f040407f805901854ef60448638a7771524910854a998711141c9802b277204fc0a283db091e22e41608cc3067d4ee61c98340a76f0bec43f4daf83b236bc51b53b58f764ece1d188a6a7631fa43ec4645911a191299fd33f06c54ebe0a68da7275b002c04753a586860cfc0a593a4a7570cfc9d4c40d081e00c29d3c343067e1e643cd814b0b464e961528030a747230c463880107de247a609cc471aae304a9d0c3af076200729cfc68b273b00742a2539b8cca18d29ccc5a5029e00c2858c61321614e5e09e8122a72b1abc45d816b027a04829c9c8dd0c7a1e541a2539194ae26b48fd878aa71f17e433a8760a71b198432b4e25900a38929c5c8ed05f212429c4c8e705f6221a9c3c6d724814e162fc88f10ed54e0e971830f12094e060148a7310114dfe44a8c231c05279e2ad89e712bd4df6182836b06a14dee0c886c90e714de60bc80c0a6ef052c0465375906a2c2a9b9c5391b4d4dc6171892ca32312748c8521386da484a7ceccbb138e230c7e184a10d961b1c7ce4bed97da3fba9b7c76f20d94db654d8cf725c14dae25b92e0a6d316542b95367853a0c02939c38f24e54d960a08120a6c709ec1535361829a1be4319862f0a854d7e14b8274a6ab105c23b9354a6bb051424a535b916a11629acc14903514d5e0fb833ea6ab05141a04ca586e20c146524efb874e3bea813c607204d4d4e1a08345075e07da9a8c3f511952fde26484c117ed4d3e63084fd0aba25929a6c76d269227e4878934ca68f19342da864a93f3310c4fc9346a69b41cc5ef823305163002878c20921e21e9a9a5c09d0c96056c068534983ae4d1e0e78bf8a68b074c1848332a687027c06853418f724cd299fd2fb06c1324e0388c92a67b1eec45751c391de470a99dc7bb189d346668c8c4aa673004c85f92df0a3d449643087669927131c6499124a66f238499ac68111494cce1f881db066d4cc627c932f8c1a1c1432449d1812a0d9a221c9d108854cb604e932c82d3043c2188168a65b1c4486a532b85be075c119532989f2131c8b3531180264c42873c3df21cd4c9e36188c6a64b0ff40368336a6470b0c24b53218d7a35a243cc493091e21e4479531f889a0302892c1d9224a222c622531d89761dc43c5531b8ba215126b1c0951ac54c660ff8256a62f064c0685315997639ca989c91900294c46279851ea61f1b1c95b888d1bb94c363b687a6a6171834382864aa6131b1c72b530791c6229a982c77726071de4482530180e24b5297fc39d016a344297ec0b50cda33ea97dc2cf04394be6168821ca5ef0b941fa8f5aa5eb32ec4ed52f3812a3442978c30b138d4bbe6bb8a82a5db06743b152eb872a0d0a974c97f04254b9615c92e4a5cf06ec0d8832ea5cb0ab423252e38622182c4e352e18eda1e1a96fc5ab0bc94b7639e85ad0bc54b6e04f90d4a5b31ac43b052d78d7a231a96ac6070d7a1892969c2e523014b463818dd0a1230fc484852cf850e1192703c3051c0d4b363638ebca597199c31d52c9812a3bfa963c6c71b8912ae2558014a58b25ec0ef490d921a276a961c30506d610d40518352a257075489550cf87e6433a673c89719ce119a6f6c36b085a37b2960c16d01854afe2608904a3530fd48d452bd8eea25d295dc7051cc14ade1fa80710d8e4ada89bc70b226d37fe038860524460cc44d489b11aae255c6ff4a2580e228946ef52b9915222943da83baa56f0cc44d68ab11b8943ce03890f2a56b034c4da8354a42b082c90a48ad91da22b2959c805205a162c46152b1808e044a398c3fb0e614abe44b92ad9cca1932955c2d10445363e4738d8ea553374c50e52a78d9e230a8e6c68523994a961a1846d06894a8e1b89176a543127c2ac529f937e0d5294ec76f17b14a663039298a537028c32543ff9212272c1ff529980e2477a94bca8b15314a56105837b19a7334c44a4e85906a1dd474250d38862434a949c38923514a463038624a51f11a40988464a51b16142c38e56a5174a242338133025e3932944c139026a3932943c6071b954a1616b85d110b94a0e1f58aaca50308642258364a4ff35ec462527d8dc2)) (q (ReplayFast.packedGroup 6 0x564404795958062138c31a5591805a0514ac85593884e00b40a3814f2b2317f43b1558f9e86023c01581f6ab1b32ec7c8558b8722004c44d8cf301a556261c8801318d1561e14d82feab0b19e4a868638ab0707ac1a1558186860d0451d91d1187955fe01080feaafb07cc9d2879caaf70ecc0d280faaaf30b0c17f5577873a3442956c605255a224aabac085068155ce3419485016a42547a08d751a1955c635e86a2aadf181c3598dc6aadb021c018556b937225cc3bb8c1e9a071194681832eaad323b47955567874a0e8c00e55658f7e19ec1d188aaaac70e549d25561aac22b0c1bb8abeaac30e3c1be8b16aabf2b441c78b52a3f31dac8fc8760a0ff1acc263907f1ca555767698c85149d556e0f2879aaab31bb47e3555785ca0adaaaac1e3067d554e0f5879caaa30f2c3ed5171885a45c2aa7c30d236d55361398040aa5f1dd4a97554b842e1f2243bc8770ec9552620484070061551e2a8892caa8b12dc31f4e99867e3a641a25543888a0d7aaa0c4f91e414f9614893e4a59f0a34967501f86d20d0c80f553f974a1acc5cc553d85220ffaa9dc6090c162f8aa9cc1db18860a441974e7b874239eaa9bc7430ded54d637186df006154ce1a181e3001d54c60a39236aa5f0c1c1c18bd8aa470e5c0449522a7b71dbc9ed552d854207eaa95c38123ad54a60f8920b0f36168c9d25527988e2fc470a888b06a945c61bb9170aa4b1d943b4859d0bf945c68b88894aa4748dc1a18c3b2a430a840a78426aa3f0a941518346a5eb4bd49f9551d810a0ea41a0551b8d8e373a892c6570cbe19c405f485f90be4492a8cc7031d0d545e32c951580b202fa687cd0f18e9544e27b85d50a4154463b693e0aa1f18e431e867509cd543637486ed0061542e0048c510732016451d550989c244bc3cb879b15261694a83c2a300614cf61da88ed2679541627c8fef1dde193aa81c5c3096615caa80c0bb06cd53fe00580c0a98f05cca6354fd8eca21c43b154fb828a069aa7cc4c70a3553de2838656a9eb1ef4a5654f387ca4b5aa78cd7b1f2153be105820f03b94ac60d28768a2e32a9448a8a9917e22a6c4d38cbb07ca0c344c493f30fae406c1ea83d30b1e04b43f5891f25ca06e48b841618d461a740b092b0a9db1ef444354eb85f21262a74c30d17b14a5e1869296a9cf21fc43e82f90bee3d4464d88dc817302e400752218fce174443e424da442093400e54e587723f4aa71c19d0ec953860088afaa9bf0b4c1af54dd82f605f41b054db8e9e068c7e388829aa308646d549e58a3a1ce24c8c66b0cad1cce2638d5080d31b1c6e78ab314de30b46158aab133a3b7c5588a57156a1fc43b78dbd1c1e1e2442a8857098206cc14085d7055640445ef899113ca442c4808c350ab20444034916b07de1ccc09d54d98b923432a6bc7b90bf21a044568761076e0ed400e92310a9212bc6d254d5898e534e27c8d50a9a32bec1868af89c3f0dac70f54cf8c0a533692688c2a9972cec0ec8ade952b2a5456e54c980e251eaa63c05d024153161ba842d12e14dd69ba8b0c9f5f3ebc5ba86bd1725530e3869072a983167438054bf8b76164c2ff54bd81661962a5dd1151d4152e60c98a1f1bb952de10c835ea62f01c41c09316835b06ac0d68145003603f2838c60509f2131c2ef9070a96b332c51b54b38a1e52c62a385490b3613aaa57c01b04b552b600d8258a9570b4402054a9817a196291fcfaf1185410e4449042a1e70e1487951df8c0e477a425c7f5247d212609f80308df7212401f884a8def1bdc01686faa707222c9c1445f86e6117a8efc30723bd4a661839298a3530e3c8d45275870e49d29d8c76f2761439e1bf90e6a56f0e0495b509186fe4242940c39b25014d7e3309066a3ef127c8fb41bd850a06f2883c2c9220d070e0e1935ea3bb01748ee54a78a8e16f42a554a586fe2a3aa51c6c7198152860fa879ca93f2564513549d874a4472a4dc4e10c7952661868354a92f02ec99f549587ba01841a05493801207ac7a1549192a6261c06a8d630469523e1fa89aaa91b222474449ab86d626aa6fcc18b1bf1522e6458e56a913018c19952efa5de2152a43c013071608e2755c5df106a3aac7f75485816a0e5c1b1548380120232a40cf4327d2002499f44419562110455a547f8f5a317aa3ec6c71d4d51ee1f58a86a8f301c41b78330a8d31ed4a345477811251d61d68342a8e71ac46dc547187ea3ab2a37c3eb118951b60f8946b874e0cfaa34c67f28cf0ee44555465851a0a2411954638c8a398294fd29f14d15186476907a9b7f1db46df545f8c0a3c2a51ac3e527e64bd451a545d86da07648168c851e39516e04a930aa8b3131c0e4862b00c20d1aa2bc0890c79489e1ee927ea4130fd490492269f6b322c67b8fb4a8ab085c1af5453912639949855451875a19f40448fd2a4271fec909544f89fe4872a26c46708d60abc174544b88ce11ac60082af13420ba2a24c7bf0a95511e00481c11e853ed67da8622a88b00342755443860a0d52a20c4c7287f1b1c6de543d87ee2312a1dc77303621e226fdcdfb042550e63b787e91c8d47a61f691e8a6d74dac31a4a559126295454d49f193e226929b6d36d112550de67b87869a4334841aa4fd5860a3f52a1ad05119fe0232a19c00b011950c6060933ea44348c49108548a85f0a2c148846aa85b) (ReplayFast.packedGroup 6 0x71ab4bcbb90fd22efab4ad56111295a4e5d98bbb16b62f04596837726fd5a4657b8bc717762f045968ff50416294c6238bfead1f2f1c5d98b811ff62ff2b46caf728462d6a0fec1e103fa1e4c344968b916e3c8ab39caf7178a2c4c1c38af7178a34cc59641fd83c259cc29c800d096e13ac21295ad0d1200bc45b81fcad0b2bdc5e38bb3168a2eec5ad8bc105ca20d41f28f7283fb01040e488b320d65a1422996890f7e07f467f88ef17661e2c6078ab3178e2e045dd951b17515a260e4906b2c6e2f12b43c8f111055a160e4844b20d65a04b41c78b17655a064598c0f15663cfc5e38ffb27e62d6ab3fcc0f154259e644a8bc4ace7003427484e50f261654344c6892b5b05f40ba86ae8d13010468682cb038d078645d86892ce614e429d852509c2137445b803d007e116422b803f007a18e4b3b95ad0e3e1c5c0f0964aab5b18e4b3b865703c259e4b3f87c283c3002410b839b06c656b40f0956d018159fe3de964b11e24e3ab3bd6550116079c0185675827e0482b39c03d117600fc22c84570d1259cc3c984e32caa59dc38b88b72cea59f63da966eaceb59d43d8964aacef22dc01e803f08b2115c00496772cea59ee3da9679a38659bab3ac7c92a9659d41cd8363003e036c0728638acef00fc01e84570f62592c2f888f10ece4e5423d85c7110545ee8bd91e2aceb1f24aa5839b2b5b071cad68250ace700f445d803f08ae1a240068009096e139c01685950b36048435788b711661c5c2e696272c6211d43dd88ed110622a423786312ce30d04b374e2d972238b45b7566f80222d12b36cbb12cda2efa69ec3071a7959b67018bb8a8bb0faca2e566b94be3d12b23cb0316163fbc57f4689917600fc01e800d096e591c3c986890ac2170c2b785bb0b8a466427285390f6e1ebc22c84572caa195c4599669acae599e3b0847d0ec5599618391b6acc703f407f8145012159863ba87a6acbf2cfc5aa8b0d1746411c569565d96f618145c5565b97862efc5dc8af51656593e41a877525291a26b2388bb0d121eb4b2787030e3e1c5c45987b30f5a2f1cb2ccbc12c5f58bc5c846899176591c01e803f08b2115c3c984b70d12593c38f8717116e09e43db84df2caa22ccb2bd61b00225942b2acc3d2ca70e4c19f5651966a18145994279801a1394aa58278ac9f00f40068009116e1abc37d8121005a139429285350b9d593600680090d5e048401684e52c9314e4292865684f3071c01782788d1322ecb238793001a1ebc3d884e50b3600f4004802d024200bc010803f08ae22cc22c88b70d5e09e438f87170b9a071c344847506ba592419f964b80223cfab24c42908e203fca495647917600fc01e800d001212dc275842509d200b429c812108b2115cb209645916e22cc63586af11de1c7c5e3961dac3a58aab21c7871186588eb118b76ac8312dc45b88b32c4d58fe5b78af717762f1c5d98b91165a2b6427c8ff30416027c1bc952714a558f6835878b1fe658ee58581d915dd11d623c8475110558e61d49236ac4f2f14b138bc6ac532f145e38b812c522ea2b1bd3e1176558c6b188bc6ac6b0ebcaaa5631ac622f02b19c3af067d58c65d48b6f17763fd49028f44a4272bdc5d98b1324262cb2b17cba916de2e043638916ac5b13e45b4506b8eda41aab15d62d17214f569ea8bbcac372f1cb0d962b27aa224c54d8c8b2c5b2ea49848b80a7ab2edc5be93d5174958ae5bd8bbd174658a63638d68ac4f224c54d8cf71fe958964498bc4ac471b1c5cf5621867e0d141d6808eac3f1dbc9f0561d9446303c7fa561b970a2dc45c593d51711586658c8b27164a3d1459056178d8e36eab0ac3051d09584e299859b09c95846a7d8762ac1f05cc02e80c2ac1b1fa43b791f4ac1713e4302851b140a25d2214c02d005e10a2b04c1011f4e0082b03c1d906fe08d2958c8f1256131b6636930cac0b10dc21c8bdeac0707c4b00c3a7068d57fe0c4873902ca0352afec2092bf721043d355f991e2069433683a92bf2126465382f305f2440c3b287691b2e17dc0108031029a0402afcc3a90cda06944788c3d082617dc8de876927321c7438d804105e6125cad88882a37b23c48de55f78b3616843b554bb8eea52eaafac7fb1c8d57ce17795f18896125aa31ca2b136e518a8d6d1ad0c7957be72b86230c0e2e0aaf6c4d10a8a57ae2c984b4abd300c461e9574abcf0e0c6f0cde117d157962d08c3c9b2f17e46cb55e38f6254a2af0cd7b1311577e18a8a8a9ae33b7c50188551ae2146aaeec6672779576e3339055011218e42d08f53245a57660f68346895706440c984aaa0ab0224965410b82164152aebcc8b0c4545860ac9160abab3b4c3f49206aba72bd456b8bbf1e662e9aae8c3eb28de266c1ea55cf92b6044aae6c39d06c9572e1f58fb0ab93198ca7b55c7803e0942ae2c63b15260232ae1c7490e8618d2ae0c2ef04a156fe1fa8466ab7b064c5d455bb816a2b62adcc76b0e3617f2adbc2c5110556d62a6869cab67040c02f55b18b9a05f4ad7c2d30081443e0c6910eab5b0bd413c55ab889a56a62258040ab4f25ec49155a587ba31e27adc2e51eb5568e0a381a6ab430114054559f8abe173c2cd84b4ab3b246400c559b99ca555a65cc3e512e232e44ed52df8a3e4b7c291559984b2095c14d8300ab2f0e54a5b5591ab220534a86808eab23))) (q (q (ReplayFast.packedGroup 6 0x2f145f58d570fa62e02b65d1a908ae0b3c01f872908a61ab43c984b72ba60da41ad83952b3614e429a87af09aa23d400791f900fe017aacdcbc5112a2a845018b6f15ee2b645c884f922cd2786229842b0e2a5214b6388f71106574c1b4839513c22d645d38bc315ea2b5cacd8bbeaba74fa41b149e188a610ac25b836906b60e544f085390a4a196a4f0c6930cb613bc4f0938797022d145ad8ba907ca528a8a4d1a908ae00fc79181e1058a0b2c16782d308a61d3c3c9842b0d2a1abc4599675229218e430c84db09c2138cb68800f00ba04741b1803106d209f415383dd084632641cb93870d221cb45e28bc707ba226c5568a9b154a32ec48a8e730b1e453c099846716b54e1e25b93870cbe5b2c27789e111362a8450196c12ba62db24f0cb5716d62e945798bbd15aa004caab89e10a3d5b06556968997761fac5e0550596f22dc458d8b5d158e54145bd561baca22cd47308ac0ab5b2d2c5a38fef16a946a601e8f232b594526229874f0f2607842158457007e0b3c79186af020659d48d4800b00ba04741b1968922924664628967d1146227c2cd8760a2930da43c984b72d020d141cb83dd2d4a069c27285390a6a1ebc3b193d52c36226c446965122922a6a514c30714515a2632f85250a1546a622b803f1e461abcb3a82c5059e1e4c0079395024212bc26a84d902820d148d496810f5a59f42fe925ead032e045a28bbb16b62e445898bc5060e0e0c3ba8e42ace303e41ad8100a353114c32b865f06b602d400f825110ca32c6335966e90cb21945a18b7f16b22f0c56b8b11060e0f7c949486597022d145ad8b1315b22f1418391a88e9f22ec459886519620784b40874f2ce21164b6696892d8219dc47788a9076a5aec29a87c4ad8312dcb605689996259c422c803f0e525a2461c96e72da95a26658967108b20b1416784b70f8214ec3e196ed2d1159c6658844b2da65ba425b96eb096e589c1cf86392c62134cb3854cba9962beab69d6df23865b4c65895811e4616ecb3356f18cc25b72b6fccb1096e589c1cf96df2dd714e4b1856dfab0218e425880c72ce3003c3df8059267d5606b7586ae8e9f5a044328cb1096e59c447896df08b20b4c16296cd11061c5429a874f0f764144b1f474f99625b7c22c82d32d9a59c4162968111e2220c3a782c5096e2f14ac0836909325a9cb77cb2d06e22c4ab76c3692b015baeb3a8638add31c5c02056df90ca5a04b3891c32d5559c6b4088651962078425b967108b200fc16982cf058a5b34b63872908ea220c47696df0a72199c00f96890f8d5b7e6588459007e1ca431c96df2dcf14942698c552dcb016400756df858a0b3c01f84b71a5a1f1c32d951501b65a22b38d68110ca32c40f084b72dbe5b9431896e10e5217342df84752c4e1eec476888308de59c2b70c44b2dc15b96b1396e391da31aab70c71f00815b7e65896ab0f721eec47680c725f631ac35786312da15b7632c865700825b6e05d8509001d5a0625b9680adb30e8c45456d78176003a3a4cf3f16b62c4c7fd8daf15ed1d1e3a38749110532c601e8cb0ad9b219401f803b1e461abcb3a86390a725b34b6b86770f815b5e79186af2cea18e429c96d5896e58c2b69c5390f815b4661c867f11465b3e1b1805d01815b36432803b2cea18e416282d3007e12dcb6686772c4d5b3625b96c711062274b1356cbad8e220c44e88f6ad930eb41a056c78a6a166c2fd56b788460a9a432c8bb10c907e60fc82a6ad3b082c5ff567f97762f04b588b9116de59165298c471fdd5606b3f96b090cb22ccb4e96af2d4610940f0964502ea1ab454285390082173c35681752cea1bec22b84590f7a01042e788650ec25adc1c99580ac8b5a7421284b70d5e05f422c84572d565b1c29c964500815b1eb4e84250d5e05f402087172d715b165d98b8117762dbc5e38bc117521dbca2056c391ce220ab60cbc51b165afe5d98bbb1c062f02344c68916255aee23c96beaceb016cb3a56b58c0a3a1254bd06b27aa224c54d8cf7152d4f565be8bc3171a18149ea569d858a00ec45996ad2d765ad4225969cad7f11dc3b5569d896e5b0438196910f7e0ed4b5c88ef0e2a22a43a5868509325a741ee96bf2c872ac452b96b0952f32ec7008a972c855b0621284b70d5e2a143df96909c032ec45dc8e01177d5afe54b88c4ad3f00ec01f969f0ca21ca2b5ecbc716b63fecb588bdb97b64fcab5dd6ad11660b4c16296af0f72220c47596b997662e045b78bc71ff636fc5d45689ad120942b5bc7bd2c955ad625b96b391665a06b4096b19fea2f1a542c4e909da002c54256af8a6a166c27656ad91665aae25b9626ad5307249f056a7858a0b4c61e84730b36220ab52c02d005e109ab51c525095e13a20f0c8bb03c107f60f382a683c307846588041059634340fe8793038d5a765b68bb9171e2efc56b8b2b2a0b027ca82568b96da2ee45c78bed177d32c60be81752d161aba0fec8b7096e07f465887bf0f7222ccb4e56a185ca2d42b4fc44b06b623e4454569dad0a112cb484cb1859e0b2c0e384b72d111a265d98bbb17822cb41b8937e83fb078479181fd001a12dc28586892d120724459803b00123cfc5d98bbb178e4f6c3f88c0f156638249f9946f07ba2d6c58992390896078c05f8cb12c7d5a6e8359636ad2f2a5cb4b8bb083fb22ec0fe569984e2) (ReplayFast.packedGroup 6 0x113435485cf00815ade47a876902de069c22b96f305960b14b5b56578e02595cb7cc14f06895bde60c969c993f327c72b56f5861a3a12b79c397068507e645b81f8add705e40ba96e980be003a4cdcebd13360f4ab63c3eb07ca2bf2b38cb3b13122d420fcc1f90d4e039ab21cc3d068d56de16995b683f3039cb2186e10c5a18cc36b85a10d6212dcb3881f90f721efcb6394310756541661e8340a863114c47c8d0483f359c4a1880e70b42590c31686e12a6a1b5c35884b709ce00340fc9504adb322a4236c3a30f8907e613d87bb25f65b6417c88ed115233fc23681f8adb3115c229817918a25b1e0088b3d16762d0c8f0c7f123c11d265d98749178d59c60739643096e1b84b13543181ce16848a596430dc618b432b86e12a6a18cc36b86b1096e00fc01d82d3058a5b1cb74800b001a134cb1394312a0a23b48d5543188a606aca1887c511f25b62a18c7bb1106008444f967128615ba607396430dae168431695350dc212dc27396270f721efcb7484532dd65bb667f966eadd7114c16282cb08e611e4153966f03ce290c00756e988965a12b73c03f08b15b861d787c4adbf362c7f856d591262a6c65d88c7174e2d649398ad6ac8722ccb2156d191c631aab67c8e321655b0e17c96c2ad77224c5be8e571719590e07385a109da12dc35896ab0f725416a828bc6ab672dfc5c7940917855416b4b91e1ac86230a073c8b701cd46a69d483449d3b484c5e04c21968a2c4c44a830718411d3e591837d159d039e45d80e68d5b0b9441a87eb23c10786b158bc681cf22cc35691a90e9e1e4c0f080e709b6138427195050f5a56cc22c803f001e3c8c2fe850b1d3a5b3cb6887290cee23bcb5d88a8ada330e433280590cb55b3eac096cb8cee59f2ad9cc652cf554163a780e709c6136c356879303c25414ad9800f1d3a47768ee96b4ab972d045db8bc3177a572c58756b5978a5a9eb778894ab6713848d495b32dc259caad9c79309c6319422584e109b646a421595b32ce72f145f6cbbb16de2f045f68b90ab675b745e38631001e5b4405d95b2aa0b1d3c07384e309b61ab43c981e108561ec4a82800f2cd23a7661e8e9cab374a94b3455058e9e1ec407384e30d5a46a43c9844b2d9631945a280410e2e0042632c39318760cfa4f0cbc516de2bdc5898b9115b213e46ec801318c9039e356874f0f2607844f080e70f5a1ed43d9959b2a0a59bc38a95d0aa0b1c0c1d5833f187a136400792a500f6585c38a8beb97d65412b33c8c70d8e2de47d88b7aac2f2eec5e38b8116de2f049e48ba8ab3746a422c803f1e4610ac35781032cea4a94acd55d1968a2eec5c08bc115ee2c4c5c88b2d060e5ad2acdcb45178e2c4cb4483072ba1477654d8cbb0fa72d143e98bc681cf27843a7842b01ce59ccb454475a3ba2f1a073c1e10e9e1ab44f080e72352116401f879308ea585c29c853509be566c61e87292d760cfab0bc2c5059e1e4c3e483a71df60cfc00f8c3d09b2003c03d92a4ab371e4c29c852509aa003c32d8059254911d68d489e108b200fc16986ad0e9e1e4c25b87af0f625a9c19f8369075211d4b6387152b3547765dd8b81178a2f048a4d6171751039e8d48459007e3c8c16282cf0f2610ac35781032cea4a94b3996670f2645243db8d2d0cbe195c8ee80e701ca09428a4c7c90a4a4522b39c7b12cd32d14596830d2ce5452632f865723ba19b4b2549e18d5a112c8d4874f0f2607844f087b50f6608742ca91492cd25ba4b3e5669873e314419f9481068611cc06f9058a2931ed410e87ad0df60e7c3d987930d5e59d41a191492cfa23bc63586852d9d452635780412da619ac99f94c70ca600b430185ce93c31ab48d4874f0f2612dc8a496e113c259a4b45cbc511ef2f1c47b8892acd312dc3a787930d5a45248d496e113c21ec48d4844b2dd2592a4f0d5ab07260cfc38b85cd0b7e0d0c1ee846f08e6018444193d513c22dfc5c786051afd27864f08892a2931ab422591a90e9e1e4c21591492daa5b7cb3486af0206599eb3387b7178a5b44b455667896e1f24b2b85390a6a599ab34c4b71e4616ec2ca85390f6e59a2b6fc7af0f62592c4788c5b2db717c402056d58e9e1e4c8d486ad229210acb6596492daa040c35785958b2a12c427256d5978e5b4647b88932da15b4e32c96db0cad5b465a08bb7177a2c3c18387eb2ba15b3605a80bb001e1a4c2578656ad971d3c3c991a90d5a07848a4844b0f620104b2585f111e21d9c23d81a308ee5a1c99f85c72d3f531c3575149acaa0e4c2ca83432cea1aba47bca9b19762d143e9cbbb1782572c58946ad916645248d48457007e078416282cb059e0b4c229874f0f261f4c26d84e109c6003c47b86390d5a017c1ad8651015a1ca400f874704a219dc3e448f78106020421182a700611f4e8a487032352115c3a787d30f5a1ed43d988f72d032e045f5cbbb16de2f045c884f90c0a1dd441a8a6493c32a6c65d9689118923de16784530e2a5a7c628966e8fa71f4cb4087d3229207848d48457058a0b4c01f84530e9e1c54b6388f71106278429c852509aa5b5c32d49e18e2a46a422b803f058a0b3c229879313c22faca0ec0b506c52fae00f82512cdd278638a845306b627841d087c893c31a4ca0e47d3a2921c0c0f091a908ae0b1416782d3007e114c3a7879313c25b2c1cb8363012a)) (q (ReplayFast.packedGroup 6 0x5c8c1b49768aed753ec3b25769968a2f145e3968925062c4ab8fc7930f6e137cb2487152e3e5d9eb2a966ead1722dcb45967280bb0174007575f940a2a22b60cbc52d822f1ab45c8b72c821e4c3db84df2e3e5954b45571f968a2f145e38b5b15ee5a241f2838d1559046645b9641007a3c8c11081190f5e1ec42858cab2e3e5d7657b8b2d04165c72ba0d0fd16895c7e01e8f230442024c1b381ff0f5e5c765e28bbb11261dd45509629983238b2a3ecb4316721b1c59953d583c258a208cc8b7007a3c8c110964101260464270850b21ff32acb39422182f6088243ccaa115b2280c85f4279968a2f1c5ad968927e5046601e8f2302321edcb0b803d0a161c6435781730cbe59ca110c1730d5d046608c87c883c343fc5c0411f8e3221e4357411984f200f4791803b0f2612dc29c853509be0884b2d81e12eba23ccbaf81190e424f544498a9b191658aa08cc6af0232047c0b58031001e125414a81c683c3596c25b88f52e825c74b8f81e084f300ec3c9947d0f6e09e400780b7048551f6bb387c90f2614e429a84df2eba59545c08bc7178a004457d8b3d15be2ce459f83870fd651f2bb3c7c911ea12dc29c85252e3a5d9c3908656aecf07849ea487982d61d9a127c879049e1252bb2cb1307062d6abb1c395067d5d865ad917116595d7e1ee84e10f6e137c61e8b8100222f145e38adf16722bec1c394a2ab8f0e6c020821925020bbc05695c6aebb1c6497641e191262a6c64581e0aeb70f4cbacc15f02295d5e5988edd16715d564c79750aea72bfc76e8b068517216c1458854aea30f641ea82b504cd5d3e2c7912cae9b0fd45974fd182823f42ba5c241091d5d265508c191c295d1e29c85350ec55d161868f209ccb224c73290d4a6bb052c9ae574380e235faba0cb4115e62ef45ab920f16515cfe5c286c716e15cf6ad381dcae7735fc09b8d68ad435a845765739861a2ca2b9bc30d138d586eb0d8b14ae6b0f0451d5733874e0d0ab98c37107122afa764cbb30eda3b22b97c215038d5cb65938b0d06e20cc2b95c369092d5ca659f8ebd16195c9e0f6833eae4b23d43b3816b034d5c8e121839506be08fc10b800f00b24baab90c343068a5a9424184810ed55c7e3909648ae3b1c64b89571b833a4e120fec08b010630f401881fd001d5c661f583d8ae2f5b9432d54d1acea0d12792cf2529a15c561af800f04360102960c10114864b0407e51e197662eec8f08bc698cf2f1459696b115b2303c1be8c66ae2714e429a8760ae231dbc3c5570f8d5e1d8c0b59580ae1b198467d570b83b22c42b84c6d71b495c1e00481f6ace359c44638dcf1e79024e45d8092ae0b0eac1a057038e2e173ab80c7ad0f72139a165c2cb058a0a9ab7fcb81193e2e42764cbb317823b245e356fd97762f045e28dbb178d5b563f5883525ed024e45b8092ad9b50245c853738c5a4dcab5dcebd178d266eb63899a81cf0dec699409381ce1a9c049536395ee2c4c8cb8ad8a54b2ea45c08b1316b652e456c4cb18dba00c2229cb5f170a2e249e48b8a83f32dfc3028b8e81cb1c545f68700812707e43c980e70b421ac425b80930016003425884af09aa136c459936301ca1ed42298cb1178e2e045dd8b91178218147844cb19962195a229c6b117da4a94229835b873259a41a183dd00c20d6cb23c8c7178d0d6e5588a210c562e02072c8b30f26168435884b72d761f24b2386570cbe0d6c0bc84532cae02fc22c8d0d01ca0ecc1628250ac8f2f146bd8e7d2c8e3af45868ecb16150d6e37d86570cbe05e4b66835b06ba02d43a9801f0b9e09441628040ad771ac45f687012d764a9422956bbacd25aec97e865f06b63d0ab5dd5b31ce62ac45108ce92d7559a61a2833f072e023a9b1c09301ce002c45981f909b612bc3c985a1085612dc3d887ad28621b749b184532cd24a969528c3d011e548e1d4833ea6c750c436e8031001a4bec00586b12a465b543ab87530eaa5bf49b14b0f96fa2d045db8b8d161e181472b8775060e45bab7ed5b725fa197c0bc835b08ae0be424c83dd2df75be44638b4316fe2f0c5888ad7060e4a4ab7ccab12dcf33a4b1256d5801a195c9b1cbc51af639f4b2388c707ba5b1c17c844b26c5548ea9192fd0cbe0d6cae95523978a548c0478397067e35ec739964796fe50245c7552386860d141b48895153632ec7398bc6a8631c04b378bed829a5be2049c1f90f26039c2d086b101261b5c319862d0dc2548c5f6943108a64a94b3e543189c21e4ca188f598f6a004459e8b4316722cfc5988f591d9550c6632943097db1b8436b862d0c6613843c985a10f92591c229853b16d6595c285865717d9595e01e96e6ac8f4bac47b8b6aaa47039c049863303f21b5c3c987b10f5a59bca9192a508a5548e36b966f0b42319436b86330b422f14b2586e10dae1ac42159523068a0f74b6a4b6b976e2f0c5d28b6b177a572c7accf591e89580eb238b0c8a7730f4b01409383f21e4c07385a11b4e4dcc8cc853b0a4a14d43db87af1166024a73ecb332ca235a2049c5a10856024c2298e7d029a1c0423c96692b3730f419f447988ee11e43b44e7d88a610acacd40938b42595c0a6870100625becb2a8091012601640d28e7cadf723d43b4816f29f6115c16782cb058a0a9c211807b2d6f071c00756578cae1bec2d084b72cae1b7401896b70896) (ReplayFast.packedGroup 6 0x2ea43b6943e89d7039408c84e90f7e1ee429c8093096e13ac3558a0d916e5a42355c02f0732479493794252d4a0cfa08cc8b30231047e5a28bc115ee2d6c5068b2c823303943da87ad0f260464271811f26e618cc35586d70f5a1ac43d988b71eb11aae35583ab2c851aae36b88f91a0a460a08fc11909c603943d987b50f5a047c86c96cb2cf6584435595812cde593638a970eac235b2c31c80610f661ed4b3e91a31e4a477295ac6af0ec216ec79151dd97222bdc5b78b13165a2b64105801306da027c95a50d9823e046407287b50f5a5b2c8c180e50f5a1ed408c811f0f26138c45b8423012618e486c91dd2c2259ba355d0c70d56478ab08d70d017a5cca8eec7ad0df61eccb3e850d2c214366043807d074a4364018800f228e07148ee56118c72138c3d987ad22465844ac086af2e061c64a7d876b113e0d8402c9714ac233c8c355803d0b76584208fc11909c603943c9811f0756566aac0c5fd007a16fcac0545d96a62c945068aee823f024c07287930f5a1ecc08c811f0f6a460e5e38429968a2f0457b8b5b241e2cb208fcccd07320d0c3188089010622dc68288f9023e0884b9980c0823f22dc35590c71e46195c8c1411981ca1ecc3da8793012646646d38595005a00bc2cd88b7023210a408f964d2cde51743d9969f8f6a1cd28cbcda307d6465ab26c7b50f5a0e7c1af9579092223bcb3e411f8f661ed408f87352cde517633587152d3d047e3d687b3023e228c1b094c70d5e1c0c3289680823f1ed408f964d2d3d047e3d687b32cfa047c1b094c70d5e2fae3819680823f227c1d291f88233166c01787b30b2a369c3da87ad0f2604641d583432d76517444e8beb023e49c4b0b411f823e1a2a5f5c07b01da125c17f82c105865ada08fd71d023e59d4357870317d55a7eb4f8658ad770eacb5d9480823300b4b528119068a0cfc03d889f114647e4b0b571d8d0a49bab5dc3ab0686333406f945da4de585aa0ac7fb28b928d63fd8a34a5533ce43ea8988a3bb0c0c1534c87990e28da6cdccf71502215a29dd73f171d093e5df86c7174504661a2833f0762023a072c8b302321684b20879301ca1ebc3d88da70c662f1435886d7049e30fcb37424f91262a6c65d9415178d03965e2811926e6168435896410f26024c25b80e51b4e1f2437186332a6a1b5c479853b23ba0bd412783dd1bc62f1a127c24f09220ecc0d49005007a366c285865ca3bb47744498a9b19762dac5e351dda5d65c9229dc8932e3a2a6c550853b1976280c8ee88c72e524aa459a96bb16055c764498a9b154232ec50191dd282b39cc1a28b6a81cb4dcc2d086b10f2612dc29284e10f6e505407286572c9b1c54b3740e581ca5922b14cb4928122d2aa0ad6cd17013ce61058f38a5535d4c1f59756a3bb2e3c5df8ba71dba2db25b5c8c709cb5b1cba68afa845b231c4618f3d0fd62cfc4c48b54823322ccb2084b7116e04645b587af0f6208b4272975d2e662d145e28bc715ee2dbc5968ba9002257741bd820b061a224c56c8d3315362a840099589087210dc65d89111406544c11b852317be271414385d91801407e5dd8af716de2cb45c8877506f613e495444e5845a59045b587b10f5e046445b879323ba12dc2ca84e5005a407c4f0cbc513c259ba80fc7150d5e59d4a63865f09de2f145dd8af7165a407c3ba92a9ae9222628eed64116d61ebc11687b1116e1cd65a28bbb15ee2cb40f0830d04161dd4b148966845b59045b587b10f5e046445b8793012608b439a97332cde590445b8119045a024c3c98b6b0f5e1ec439a973309c659545a28bc517762f1c57b8b6f17522d6caee877507ca0e3456c8893155a064c0098a9b15422a8c55287f70ff232ec5018c1912ae24544e295132bfa0354a0a89708e6b139439a87150e3e142cb37802d23ba0e5c1c986932d4a196c05d9668a3bb4254a4049e1978e2e045d486c711262a6c6458cbb0c565dbc463473589ca00b42ca964d0d5e531c32f83670a1600fc10e422dac822dac3d887af116e1e4c25b91dd09c62784bb38bc5168a2f1c57b8b6f17222ea4b8e8b5b09f2224c1f2838d15362a845528cbb14062454463851b0a3e1cd4116846a93c31a5425b87930f5e1ec427192a913c15c7e43d8496aa9719e40d287030ec943661af80dd06cd27865a28bc5178e2bdc58983eb060e0e1c8a690d913c14aa639686192caa4aa29eac67927794aa65a28bc517762f1c57b8b6f17222d6c27c83e5071a5c744498aad15362a8455287f70ff232ec5018915118e147c8a7822d026611aa8eec4b727aa59045b587af09ca166c2ca87b1023222dc3c984b723ba4a0e5a28bc517762bdc0f08b13060e0e1c8db51dda3ba0184b3a86af0e062e045b78b9103c24aa431351ddade61a3cb904b6b823222dcb20954b2e3e5da48ee97332ee24a0c5b557758b92142a941cb45178e5a2458996ef25055dc6b9284e30f265dc43e4576198e642fab99c7150cc2560479185c30cad5c96bb08bc4a3bb5da4b8f87930b2a1394b9287c908ea1c5435796752e664772bb9c7eb10ad5c962cd802d0b2a11d447a87150d5e1d843369724aee330f4a35576f87ba5db60308344aed35c7cb395761968a2f04bb08bc6ae3f1edcb27568b8e2a5922b27cbc1178a2eec57b964f1659552e45b964101265a2cb8f87c9048602ec007954b06be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8724f0c6dd17da59f21adc6b1230600c4380835b08461cd44f0836706be227c45183a5018200f40b6952493c3278410e4b0f9322195c38088a3029a053c1a3967c859b22cc23a88b7059a1ac4b7e42cd916e039445d81190f261a9c23a80930f6212dc35891b51cfa00342d094310dba00c416683dd187a50545588ce911262c3a166c2f911e21254153875b04f60b348d551b58b42002c2578657294a1ac4a18866d236a0f7461e96faa8631684a1851b58dba1d5c3aa91b500615296b7c8bc70d622dac7398bed068a590c0475415918e56ca73ed5b3178a39f4af09628a7170784b5b53738eb612529abcae504162c6a7e8c5f12e053d66a938aaa9d9b1dd43d440e588ea1b8435884b701ca22dc8f040e589b60392276c7ad0f7213b2655caf717762d6c5968b452d3a306c79c4bab975658ec78d4beb80263b32542cb3115c62c6479c8b4693c30b24b8546abadfe2f12353c6a708e914e6ba4889288eb024c25b80e50016003425884af08ea22dc459853913c22a1435588bb272a497c4c885350b3617f4b57803f0f6a087439a836706be0e940fe4a8593c212c445d800b272a12dc26d84d309ae58c433b95810ec52786258800d11761abc25787ad0f721eec4f08a850076088410e8cab06ce1cd257acaf5162127863d684b1001a1abc0059395096e135c4f08f58971319fc9de49e18f761eb447690511712448c31c88a31fa2124c24b829d00612196b338ba1045a3ec412745399176219407288b708ea024c25b89e10a721aae35584d52c2d14e64f087030962003400584b70e2a2facb4085390f7e1c547ac88ef26ae49bca0a4beb93c213545f55357873e31ac99f868503f92fae38a8bea93c34e2c01d803f095e002c25b84db09a6278439486651872196c3e294a511f24d5c9b954a5915249941d180bea6e700ec1da8d5105de4dcc05f49e1a71600fc26984d70bfa136c01d84b713c223bc7ac49e18cee27843b5538bac7e5294b20938b0f7e5b129c5c00d271608748f2966eac8300343da821d27164794b3e54a5ac7e12dc26d94a4ac7f1c5c38c804095eb2db45bf8af517622e9c8798ad6ab5b1dd492654d1ab5a2d4aa52c4d32c6150d6a528ba0a71712dcb0b87b32d214d960d28ad8a05b40b47f88b0aa6af0f74b5d502d9fe240b457748659166219287fc2f309292e2661e83ab27164d5a432c4750126039400588b710ca22ec5c487ad096e4a0a5c4c7bb0f721eb447696b9096e5bb433f8665157258fc666966e90cb039445b809308ea22ec38a88eb0e321eec3dc87ad001612dc432874b13c23d64635873493c3002c31c88a9028a50d407581a690cb1c5447587bb0f721eb443296af0ed6228c3428ab906c21cd2432c8eb0f5a12dc33b86390ed621ec7ac935d286911d60728093096e278445b88b31712219423a84d509a6592454b44758f82219445988b709b611d2432c00b09624e54ba387c1096222dc45d800b095e1e4c26d88b30d5e4e54432822121fd21963e4936529a259cc32f86570cda02fc432839b2e9636aa5c4c0e513c222cc45b8093096e2e24b2087af2c4d590645b96412d595c961ca8340ad570bec1cd848eac8312c400688b711761abc257800b0f261ec4b3794d10076088410e8cab2d5553469b294d097132e24b20487790ee1d8a5c4c09301ca002c00684b1095e278445b88bb0f26135426d87b111661abc9ca8b890cbe195c110866d26ca59d41a2886511e2125443d876697131abc5c4803b04420874b55c3672eb92e269b296751711278645980e5096e2784b5588b709aa136cb0b84d50e2a22dcb39572183925952b87c37b16355aae45b962693c3039445d89e1116e5aaa4f0c4b70f26135426d87b113c21c0c38a96bd15325892b5ecd5716de2e440f08dd0a5075af45a24b89868a4a0a5b3cb8916cd5c361fa8e80ae170b0c1534b8996f21f845c44bcb97960ddc1bd8ae0ad9716fc2e68882ad772ecc5dd8e35178d5ade57b8b6f17222cb45ad845f15b158565e08af72c2a2cb2b59d70b15e9316e4788c5a849f093c5bd569987ea3ec2072c8bb01c959ee2029638ac9b228c3428f42ac870d14078833eac2320d472e54a58d8e2de271ace351fe550fe5e38bc1141b2bdc5ad8bbb2d1220d47ad44e9ad320102072c8b301c907f611080c081cb283407284e90232024c0fe87bb2cde1ee4b80802f0f7612dc27588ed075622a4318867f0cca0d0ca1291e5116e58fa275c4b71eb107f65068119096e07f4275537381b2123a275c8b72c6107f650680e50f7e59bc27584e909ba03943df8119075630f452181fd0c6654d41a381e7001d07f627584e909ba30f407283ab0a7218e40458031067e0a5c14d81fc941b0394274867722820464b8484b7141a1ee43dd970111d6031c016859b0ed6593445b88a901d647e48e1963e941b0394274867702325c2425b8a0d018e139c2cd964d116e59fa506c0e509d2046425b87bf141a4dcc8e1941597662d145e38bc115ee2c4ca0a8b2ca6e7283407287bf023243665d98b45178e2f0457b8b13294a2d6a506c4e901ca19dc93784eb81ca04643df90d889d3046407284e90f7e13acb3780e5023213a43df87b90a7212dc9b990db14194dce072811909d21efc3dc90d9916e5a127acc8b72d6513ae072811909d21ee427584b70d572ecc5e38bc11702) (ReplayFast.packedGroup 6 0x5544b1b84c1252e081418982011a261e042db86050a014a5e85a95df11fd379e5c097a303962ecc3b688f10dba1b646588c3d05f2379c3de9757074e329c0f6975d16de1d5c1a384c700c2023c45b8c672d1e0024ae396d303c1379ebd18cb105f21b6461e88f10d622e0445d8b4503962ecc3b68bc50f8e2bdc2fc8de7034a06743ab8ad9003a0e4444c8a9b154233dc6458c191d22150c2778eb10f4a0e4cafc883317225a1c72680612a3d379e3b48e2b093219a45968de703c24a5abd3c4ef1a2551665b794591ca15e96260861b138e0c5418988feaf4722ccbd0d6e715622f1c5ad81cb11762d149f9979f916e3feabcec2650fb61f7c41f8558990b1e2c64289aaa19b05f4866579b860e2a2aa6dc2f3108e536abccc393005e0d04b2a808f00b2079c99f42cd8cf20b32b99c6d70cc2196443b816d2e65090e0608242ae671b5c33097330c695e5e4109795883223727dec2fb074e1244bca85990d5e3ef49ca57958bee024c2d396872b6e158442757938ba2582abc8d549088e125230fccf719fa187c4e3578f8012023a6b2cdd900e2359454d578d874e07b4128578b864a35fabc4c19300e95e1e1cd9785a8aa2a44007578396720c1c583578189f24032a7cc5b70b5e53e2bbfce251112503abbec3250c4d5dee17d83a711e230f4248480f8bee203abbcc40528d55dde315862300e6384abb8c40d2e4d5dbe8f5891eaed3078cb10576791e2329abaec3b3034a1262babc8f1033a329a724c029180228645ef85e31c915d4e8c884caae970e4c1af574983fe0d7a2b8c5712bc15d1e0088b3aae7f16ac3d257158bea169ab85c1cf047125163688944adf7211c179844729b61252b60d3e50f11593e5518a4d153633dc0c9942d0e7a16149705551839e1e143158d69026a384a407c80f01265542a1ec807287957e61c985070a0a56ac5489714ab77163c3c355b38062068cad95551901e15a436c85a6a8432a9448a8a9b19760fe4a1088c6a7e30b7c9f8541187fa5042587c675161d3a4625b8e9101254f9e3689289118d4b4626488050f0d45260c8873ca0df33dc65d942a91ef23c40d28d96827b05ac09e81a68a7b17e43348760867727cc26542eb8dae4e3a115c1d927b5072e45b88bb11662f145e38bbb03962f0447b822b03e235ec7d8827907ba51aa115c8b71776072c5e0883511662f1445d88f7178e5a243ba86951fd2590457b964f0f923d6c5ad83932afa0bacb629535225e403c56c853d00620e4411596c114da0f747fc833f0a9a4742175c8351eb62d6c5c082eb2e7e4522175c8350eea07841158cbb14da271caa88fb083971ebc5b787b115ee214445b8bbb11662f1c5e286951fd259040e596fb16260cec5ad83932afa0baca9a96290c7a400c030808903d62b6499f80952b150baeb2086951fd22f144598bc70f622bdcb7d8b13116e1ebc42881cb17762dbc19d8b5b07261dd45c0889315362a846458cbb12223064afe906f17521b1c4e288c3118e1f9c3fc87f707ba1e744938341039207ac4d28061267e0bac72690092b762e42837cbc50f5e2dbc4498aa312ae2a646ab96410d2a3fa44598bc70f622bdcb7d8b13116e21440e58bbb06762d6c1c9957d2e1632c48378b9103c24b42837c8f107262bdcafc871515b2524c3b3839100264cfc0c08621812a035219dcaf72df62c4c3ba83e5071a225454d8cbb1312231435887e70ff21e740e481f303d618845c096290c6a5bf431e8031001e0cec0448565267e41bc32981fc8c430f9457b838d112a2a6c65d88c51312163c54c8d571542280ca0986c70052248c50c8621012a4cfc1cb8ad90026562496f82050972186c9f389048c432ea4a0a8b9125fa2b64009958b0c424b7ab7dc3872df62252b9fc3930cd255cc38a8cfb0cae524c05d97298a0a003ab85c8f1072617dc43d85f1187a56ac2485703ab560d82abec02f2af9558eab196a52ec55bfe1c6838f15755bf6041863c845720d4530966115022a6cbb9822b11295bee60a8a9aaddb1b44367891e9eb70f947ad56c58cfa2f428f9c1f123e61e72b5dc0ad001d47c63c891f0ad5b1ddc3d2452d8cbe14b432c4c1599fa32eca378c1518950d3e27c834f1ec158a604596289273242c50c8938ad3f0fac18383d2ad2324bc91dc7792475599e1c38391157934ce1c88013013a226454c8aa31aae255c327815b01a924e628f85210b0a17920e5cbbb0eea2dbc57b8bc52eba2cb4320830d06f6082c6998895087210dc2168a9b15422a64546891118322fc4b308e1506aa20fc27980512c0a00e44978901134a252413189390396029c17590c8ac931b5c9ea56418f1e024ab1fcbe7162558ee5b6963196ba1b1c5b145eb8bd6220ab14d5350c79578628284b4ab9b13bc7504bbf97723a845df55b399625292ac0c76109121d8aa52c7670a7a1d92a18c3a92bd150563028e0a99631b6465851b58cda4ac287fc4452b9939f622390fe961f1b5c31a49e18c6a18f404486908d4f07cc8d444ed9256267c1754479839a0c24102893888eb2f1457b8b6f165a2b64105958886b719b4166c1a510ed04668d5803081cb17c423c4093916612dc04988b708ea1ac48f0409391660b343da84750b42039427688bb02321354257800d00161e4c3538093096e2c3c45b89e10e020d6cb4f88ef073e31ac1af87572646)) (q (ReplayFast.packedGroup 6 0x32ec46288c3051a04e42c58c67229d14d618c864f178e072c5d9804d17822a6c67b8cdf0eda1fec3e087c3044a2d6c47a8535170207849688cbb118a504c4e383f7124606d44bd81dc8c9f072c5d9876d153633dc5e3804d1782337c764872d0ff61a543278bef9626076c65d88c511860ff4190858b24f2453a327c1cb009a1f045e38bb3178233dc66f876d1d921fec18c8bef08b6193c5c092d118cf32ec46288c3051a1b441ff97a5123d2fbe0e5804d17662f1c5e08cbb0ff62d6c407d3f31e7d0b3654880892d8a0b34a9a47eda0aa2a44af296388d57195c2829786842b0854ae0464fad162c3a29ac6750dae59248a08635011614d48fc435b828a051c1a042eb8db217cc3b0404d91660132121c8b516890136121870303962ecc3b68bc50d2a2f1c17587bd16de193c5d4889315362a8454c8ce919ee322c65d8cfd134e30646ab8e912f421aac5c0880f168a3c041ad8b1307d60c1c8f58e09138e1fb44ad898f17de2e447168f551252184402688ff03725c625f7cb130d2a1c7c390804105522fbc1b496ef0712112c84a8ad897df0c1c1f58c4b0662074c8d3804b2ea25d64b4f435b85f62f145d9876d074e0d6c4f090550c7a1c7c390801f0116401445b8ffb1c8e23140e483dd04a2343449a480f978a2ecc3b68bc716de2ea44498a9b19762a646ab8aa1183233dc674870318ce2c4c4078b911c5a37447aa89290c2207fc04a91eb0fda23fc1078b2d073611141b2480f878a2dbc5d98bc70eda2f145d48893153633dc7128a6d197633a438186950e3e1c8402082a911723fec5dd962723d6391c25d87ed03a6263c504979c8d571b1c2638e51118e18ac0e483dd00c20cb4b008b128c9f0bac3de8b6f178e090c38181cb17662f1438a87170e322e44020880f170222ec5a297a111e2193c44c836917de2c4cb7786ab26ca57ca5f7c6d70e2e1c6402093d515b20df4596874788963542327c6d70e2e1c6402082f10f7a2dbc38a8b9109f21c0c3b68a9b153233dc67e8d5718263a446e8864f1066223404a874725022c4cb7783eb0d560cc456c80610cf255ea407cbef0fc11d1e5c893d50c6a2b6400f8747013e1f9c5968395101d0bae5e3824303962ecc3b68bc50f8e2bdc28888bb168a3b147de8011197e18641754cbf97522d145e28b810d8e224caa88cbe9f7b2ecc3b687150e2e1c6447885f900820bcca2c90611f7a226454d8cf71d222c3a7decb910d2a2e040f08fbd113141861c8837b15b22cb40d2844b2e553ef63b68a9b15422a645518cf71976271c60c8d570a9e4b4497083152222130446483ef13f13b1645d8b45178e072c3e3851115ee090c3818bb30eda2f144288b5b2dce5a341f28a4915622a6c5508a991546418446388c519ee30646ab8b13100e3a44a528ba91f7a3b14b628ad8a94b1c545878b91168a1a545c081e12221516617987e71ff6211cb43542b98323ac231bcdc50d6218da762cd0903261b2c3668ec50e753ef6381876d17024b44363937b0e6e3b166008a150bc616bcb9f42439166090a6f3c8e711ba12640cf8cf48487072c5e28bc711762d144498a9b1976090c589979f28dd090e0e58bb3178a090c4498a9b19ee32ec5e397a318cf0e9ca15915e86b70e9ca9a84132e4d090e121835b0c3222ec5a28bc703962ecc3b68bc50f8e2bdc008851105d70bac5488ad911260e4454d8cf70a9e22dc5d48bc7197627145368bc51ff62eecb138aad11861b2c49189ef23ee132c3ef84a10796271a548c67d27790bae0e58bc717662f143588893153632ec6e7915e859b547c049424386b622ec5a28bc72f46072c5d98bc511e21b5c17587c716de090c58986ab059a2b62355c30707d61b5c3b6838911322a6c67b8cfd138e3a44712953923ae37bc6258331123e074c03088ff0c6e183c3308b9084870bec47882eb0dae2f1c5d99649074e2b6400f86ab187a22dc2fb8ffb2e661d9c0ce8471101e22641be8b2d0486002cb91480f8eda2a6c5508cf718321e247c08e2c8d5723c4b248ad9074e0bec36b97572ece12440d186ab181e2a8444c837d165a112cb938341008200c4b3a85610d5d1aae5d9876d116e0cfc7fd8ec486b722ec5a28bc72f46072c5d9876d178a2e041ad8ba90d8e224c54d8c8b19763af4463945916250d6e6f38b8111762d145e397a303962ecc3b68bc50d2a1aac3de8b6f098e203c589830715220d6c5c8979318b52a465a28b13060e0fac5c0929315b1203e5c081cb17661a54bd18bc711762d146f386ab0f7a2dbc2638bc511e20e9ca528c0f154222647de8c3d101e17dc3b38c5b034a06742388c6715224e54acb856100813ef6bd182fb11e22f14bb3975d03462b641be8b2d116e3ef4ae3c03103da5952a52cb8117661ef45b784c7116e5ac2355c8f117022ecc3b68bc50f8e2bdca5285f9034a1d8456c866907222e440f0889915362a8454c8aa319ee322c4e38c191aae4b442a7831322221aac72684c100de4d3e94b891ea2231db44e38313062a33dc96886d1123e2824bd288ff1fe64d3a6f3c8bb168a2f1c5e286b11bce44445894de78d622e0445d8b45178e5e8c0e58bb30eda2f146f388931536322c65d88c728b30f74aa887bd074e5162aa8cba917022f144498a9b197627145d9876d19ee4b441f6891f13ea230c5508c1919162a643e38af70a22) (ReplayFast.packedGroup 6 0x59dc99f96d3018257e48f156d380761134ac9c21d23c9319645b8827012656443e28c65178d564636b86770c693196ac886652736341436f953511f207b46325591a0d60e645d98bbb17822dbc5c888352d61483e5758b21241e2d3a296d71d116e013429687b50f6611ecac88bc12c2e49c46555591809a5c7445b852d0f6a1ecc23d839922364a0ca4981f3267e02ecb0b911b073249c433596d32b2656441a0571d978e22dc026852d0f6a1ecc23d87350732585c5e08b4503c22e445b78af717765a2427c88351fde3d6c5338b5b12ee5c743269493012a4cfa296c52d178d4a0e1cc92828a5b14b45d9571fadca28ea296d71f08f601345a2852d0f7e22dcb0b927117b62f02757c4c716dd14b6b8f847b009a22dc29692712d0914b623d971f116e01343e2866f0cae13bc2968ba917022eec7588eaf2a3514b623d88b7009a1f1433786570a5a02f4afc9684ae3f5c7c5d957238d023412b8fc8b708f60134b8f87bf2cff2e045b784c72cfd5c7e23d88b72e3e5c8c026572b8d0249bab91c7c50d0249bcb42565d967e2e2cb2e962d15a62c9c6fa960114552f6e3fd8b8116de2f6c5ad5721999a0254b9050e9a1d2230ab8fcbc708f622dcb4b971f167e2cf459a8b332ca22cec59c947d106a01a4461870d15622ad46ad8a4d0c96055c39c571f809a11ecb0e4dbf8ff636fa5edcbdb1ded58765d9876d17822e040f08b9117521fec36394cf11860c345588b2d14ae28841cc8cdf0c4a38360e48e0ca63f0e14911447b916e11ea960cceb1e714ad604483b10cfe4b0292ece9f14c1465e1839196a1cf1a1482c5057861a497271bc8eb0f721eec01083b7034a1a1407f8769277e05e4b8f4d23870a3a023f8c4c706820cfc03081c91a451d260e0800e88f72f1c23d886b0126013447588ed113a1eb43dd87b920ae18d431d86b100c22bdc5b78b4517662eec7fd8ba916b6373c8738ab11626254c5e88e3715b111ee5e392b508f601343d6906b0f761ee45d98bbb1ff61d245c88ba9168a2dbc57b966f0fe2416c1cc8ad9148641bc98f89db14c22d6c716838b2c3a25c23f8c4f915ee2cb475887f1061a298460c84c50976259c67b8cbb0c2227144fc531f8756416c8378a611c5a07fc628931f23c95ac66a4964da0de29823a4cb4515ee41ac33291e309de59347fd8af70e922c4c63593c5165959367838d0516b6306c596563da0b6319436f86af03fa04840ba8cccac3b07fc21591e4a56b01343d6847b1fa14a0e88d9480a0af01343d68fd18f725ae271acb8116de2ecc263961c88f7013423d86d70cee1d8431a886d01252eae26383e51c6911ee02687ad08f61ee45b78bb31702131c94147f1a0ae3fca23dc47b009a3f4423d804d0f5a2eac3dd87b9172249c44c884ef178e2ecc3f8905716de131cb1e505794a640fe6238eb08fe32ccc5bc8b1b16ee2b9458087f127893f46635866b1721370600580be88f7013423d8bab8dae19dc8d1863924de18d489192b488f7190402687bb0f5a1ee482b8dc12d622f1c02687b908f62dbc635839f0f5a41ac3dd84f9170218146a48a6114ce25dc3268095267e0d8c00481c12c9a2eac59d903f161111ee2f88641009a1ee4419847b0db2158492f93951fa2002c28650579b822dbc1cf84f920d62e0430290572e435d2491a56b1972256ac6e0c6410e692eae8358d4914c233dc5c084c71fe911ee0269657238617c43d6906b0f761ee45c0860517662dbc2638bab0d621d843b38685034611c423d80312d0e5e643f3963d23ea2ff46078ab316260c8c4624bab898e370478d9721175530ee61d9726ad1f027c1bc8354a9770c1ca5d568d988e27627aac0731ea9533e36394ce9ee70b7441e8f72ac7707cc3ce55bb9742064c5684e1183e24baa4cacb5528722d42155c42d1c2105061508141006105562328467055605544ca545d96362be46ee8abea86b162cadd4f3d83da5d8a738cf3d28b925ae4b581968a771ddc3bc8901245e39c4324424f849e58ec29d8fef286947ce1d391f29fef1dd47fb568b87be4532b1bc16f02f203fab14c4a3093a1e92b13c3a72a095806b2e9737164d579617a848ea98712e4a6187a898373ce460d8e14a78b0c341f593c4abbf18443868be2ab831db436388c71562295c9688aab138228842638c451b7e188c3158807111a18241ea83d3025206cc9a74a7995322fc45508c1915360dec105830d14f155ee1c38a4eaaa318f451d834303ce54d2a52c7a9069a2a2aa1ad4351771516659a8b312ca237429b2c1a30ecd49e6b6388c4a22300acb145061815e003a802c3dd08160cc47dec30716893e7660c8edf107a4c34156885698b320f44298c5917bd3d560358bf69d931ff4bbb4c21968a0f7c610404d91660132762c88d219d35463b68c4317ee1e1a60fc377086a307a6a0c2c9038a088a65fc88d0c492fbe5368c2c8a6b0a8414e82508397413ca4290950e3e1c84686404d978a224c0e5804d17662f045e3876d0a6a2ea43e187c12f422fbc58987fb0a222a6c67b8ec919be076c633ccbb118a0c847ce4bef97822ecc5e387fb0eda2f141d388932bea2a6c0e48cbb1a81193ea8f95348a6b2f14449872d009a2f040e58bb3178e1fec3b68695153633dc7648cdf17de2f1c0e58bb3009a2f0454d8cf719be3b2439687fb0eda1a5418c853508b6))) (q (q (ReplayFast.packedGroup 6 0xcc44d481e115154b2674191d51a26072498c5197827e04848cb522186d60dbc561519791d6229a7a7c1c918890b569078ba2827f04fc16a8bc715ea2ea45a2919721b20e8c1dc8f251e9d465e1cc83af232e2e0216ac13f17520b5447c93c495eb0eac1da966e8d5751044448f0a85ab2f1c09f8af52cde2d1491092c915b22e045e08bb3162601c43fd82d5060e51ec355836f16594b260908d5e8d5719bc32c86570d5602f428395a8a4432d145c08bc117662e4458987fb0eda0c1ca674af5a4422bd45e35221827e0484455866f05d52bd609f961d168904fe5d48bc715ea04fc9108b810d8e2dac5588a2116b62c4cb37930f25530ee456c522187320ebc5c08b45232f1b1c5ad8b2d25522bda81bc9b91c3d2bd657a8ba89e9f2e046a7cb5b2b662c4a57acbc71a9e2bd409f8b4517022d6c58983070d8e4adc56c911b0ce62cb4ba092c90cb1353e5e38af5027e2d145c08b5b1766078458983070d8e40dc6e24af582422bd4455866f2cd5050602d834106865a940a04c5d854200c257acbc715ea1b1c5c04af5827e21440908b8111562bd43458511116e41acb388ab1156a28846ad8a4d1ff658ac5a28b5b17662e440f08ad9299a1324260819306260c544828f4f0e7a285c2f14af597021a1c5a28b5b17662e440f08b6f29960f943b684f92b8210acb90413f824223b409f8c5d06d20ed41cf83b717523c948cb88a521e619bc57a86c71a9d465e8798bc70d8e465a4b3c6050eda259c60784c71a2a582c3c38833244131760908c5c827f048462f405b80b604fc047566b916e5ae2b2fc88d182e0d02b16cbc716b62b645899603860e4adaad9d2b715b1496692c8ad6aad70e1456c551f916e2cf283bc76d20ed532e5e38b5b17662cb40f089890eda0c34926540587ca57029bec5a526f94f1609088a6a6fb16744434e8187d63a028cbcf2521e60044b288afb2996324456050f380222cca83bc4c71b453ef658487e916153e06b2f8b7a824322cc0904f5996262dbc57b90f315b1353e6a797469b4745bc3114d4f8eda0044a708b3315be2cc4a658b391582131c879888d1e35282e5898b6f15ee0784794473391c25c8a321c42b280914ae5868b0715fe580cb358b0a88f70db41c28abe83fb282c9be4121978e0484295804d03fa1ed423d86430e66264433588b709de196404a8b1315ee2cb43e9836d04163d62399c121009a59f40fe4643824214ac02681fd0f6a11ecb37866b116e436c5a296c7287d14ae02681fd2c82048429595912cf914ae5e38121009a07f43da87b3004211ecb37852b0c861ccc8c146439e4a2c4c5a28b810c862e42399c8ef0d0a06941db9525007a4efa295c47b024201340fe87b30f6a59bcb20873311de439c45b852b18ca2c4c5c08b910c0a3ef43218b31167a2c3e3ba8cae8a5714ac58647338f6a59bc5c08bc117222c4c7de8b450c0a1ed43d9802107d6190c5b78af716b61a141d284f906fe0b9460a89db145611ac6a7864c8c870fac9b18b6f15ee368c56c452b967e2e2c5bd8af116d2465c56941fd809a07f4090847b0c8601340fe852b23c613bc61b8665024211ec3e288b7104e41acb4b80932b2218d431d86b12a6a018402c95c522360ee493280db1e4a23e458982f5178e2d1446183eb156226b474183351f021ea2295c04d03fa048423d852b0c871efcb378b0f012622dc413452d8c8655aa295cbc7024211ec5a288b72d2e2ecc589946f15623a0c5e08c65172234545b74477a0ee2e42176c09f1bfd07f602681fd0f7e11ec23b82ed132222dc277969717662f046328b810e662dba23bc04d03fa1efc23d88b727890bb623d804d03fa1efc175c8b72c2d0b563b68b8116de51045d4421fac5a2d120fed51f03fa0134b42847b0f8a1a0467d812121b223bc4c8852b0ed206740d280bf0012087c17595b30a0e010417684ef115222dc1b4847720d65a5c37d8bb305aa14b412e8c650f4a298467b8cfd14da310c61696b329962c2c5278aeead0b547c090847b116e5742b3fcbb30eda1fec5c08b6f03c2131c8fa5677968a2f045ed8bb2ac5b2ecc57b8b2d084e2c4aa8fc47b024243643e2804d03fa1a0486d53c5acfe2eca624c2c710991aa62d288308a5b2dec5788bad164e2b4c58681d900e23122213c7fb278907f6090966e82eb2cfc5c58bb515e258b45938b550eea306a090c04d0a5a1aa4b20959122221ed43d9847b03fa5bf431a88a3113a55f4018951f0d5e05d40908427007a0cfc30091d0aa3f16643ce81eb0aca003a0bad3950d5e048401d817505fe125a0fec1fd009a1aa43da847b0a5a59045e395352afa0eac2144c3b83e6547c3ce46a9809a1aa41d787bf0a5a11ec45b882701265644b3b8665273622a436f9535187623e2b3bd06b17662eec5e38bc116de2e4463296b08d5314b4026847b0f8a19ec45b8827012618d431d80832d0a0eac5e386df2d0a30f4a9a906b0d520cfc0e481e7001e12d42778bc118ca1e945308cf72c7b337c5d94c65906a2eea0fec52d009a0e6463296410f6a4444abe953500624e6cb7e8635113a19fcb1e8427067e07ac99f800f0aca07f2b1ec3992afa54d431a867f2dfa4e6c88880312cee07ac3ce85992c7959de1cc933f2da60302632c04d0a5a11ec1cc88b7104e024cac88c650cf65594b6286350c76341452186df11f2) (ReplayFast.packedGroup 6 0x14ae5d486c71782181456c88b70a562eecb448c6511160c4c7658f0915622acc5558a2114de39343ec87db00de15fc24f825f269d39c60f897629c4718447114df783d64e9a58ec913168a2e04596830d116e14aa489c1210282317c12742d58b421e5a127cbc717222c4c5a28141024203cc1278c6f11de44ec18382d5170116564898ebc85ab37dc295424f828203cc1278bc7172216545a28b1302422e0479283eb20f623bc59682d515b212dc038836f013e1e5c87d8dff247a1ac45b781a30d021d922cacb450b2a048483d88ef2ba22c741da8681115d165645b8b91024241ec4778f25168a2e045898b2d163a2b641f586810bf20dbc96c8a24849f2f1c12788b70b2937de0088225175207845c08b1317821b1c75e8ab1144228044b9962b1bbe393488b87770ef212dc56c806111fe1e5c48c923d002a067c54a8b6f0bbe458a54ac68729c916567928b91170214ae5d4968917761dd4a6742d597022c4c5968a9515b1093e5a280f3028200444768fec828305045e341758d0a14aa0a0c17501e6048416a824f1bee0e647408a851156050434087550d5e165445b957d1f0e1e5a6fbcb4501e605d416a824f116e07845968bbb04f20c34ad6424f824223ac1278b091d024e2c597c1f1075e4e9a58ecbbb0eea415a584c685076222ba16ac2d5168914b60388a21135a333c584833685ab0b5445b852c950b1a14a06452d9626078429648658f3207244d5452d84f22eec8318aaa85ab05d409088eb05aa40e445b8b9116b62d145c086052d8e2b6458983071b8626a48828a8a85ab048412782d5172114ae1dc88ae85db48841ba8abc85ab3c9447588a7114a0da434288b705aa2cbc5a48ac3168e2c5c57e96c705d90b567928b452d8e2e04596860515b238844db8cfd151a370c585424f91d64cd20bacbc7168a0484127852b11f23a040ba8e4f05a905d609080f31bee093c29588f91d022e0445b81748a572d1409080f31bee093c45b852b07322e045d48b9102421814363952916b62dbc5dd8af7131213e43ba8ab1155644d45108d5b1d065af418a930918c2530a295cb8117521b1c5ad852b13122c7455894d71372202c79c920b15cd14ae3638b5b13122ac4a6b8a2110164fec984424f82422d14008852b11f24ecc2958df7168a2e0445b824e8a572d14079812117022ea45c886c716d62aac5588a210c0a4c2425b879710162eec8318b1288a713e430289ad1ab625cc19a87e10c9a1ddc3bc806b02ca414a116c1f128e905d63638453045a05d455881f114421e6c25b930882eb08b40ba8ab1241e39c44dc93c91509093eb638f2508a614ac432860515622acc74189731dbe534412787752c322e84844842d0a5948c60f58c2e9dff047402f452d86d60c1c5b5918d1dfe2ac4385852ca32f0ee44534df7968a04849189197024203cc9188b812a5a0e644558ba9292654a445b933f012a2d6c3638ad9032626245588ab5226a28846ad8a4d111a188c39e84b7172217446fb939eaa5b2e045d488b70d8e535c4c48b5aa9af44d49e2c30d1659465e3439196a6330e64a945231968a048400892310d0e519a89acab103c244d45dd5231970258b45d451158762447281bd0110e792c260e4910888530ee488e421f99d63882079c0f3178d04fe302876d222903ce09f8121043e32dc79f8bb3043e04fc3358659012a03cc0908b0917821fec2148b2d16b64fcc644830d156240dc5895197876222aa10fcbb3043e3cfa83dc8ef0d0a41ea54ac30d07d60dbc911421f827e2a54477812118de1db409f8a9511de03cc090821f2b5222bc1d583b71e4a59fcb2e421f8eda04fc54a88ef01e6048434088af06d20eac1da8f2503c22c4c447821f1366293c5784a9597663cfc54a80f32ced3a061cc88a69c430c341ba8e20952b04fc34080f302422a54584c8ab07460e6486c4a9597221db409f8681170203cc0908a951912460a54ac6051e4a25cc558927912cf1fec5e040f3827e0484475919706d22e04079839f29ae0eac1da83b7196e3c944b38b3b16462e1c5848acf16ca027c1f58dfe92cf3c944b3965115f62b7c5608c931661259e3b6896716be2c0c7408ae692cf1db43028a8b138e4f1452989a914562984a9692d1152a31844b3960515c645fc57f40f3827e23ac09080f3166b19ac452424d82da069a079c13f232e2e04475812101e60e641d183a5049a2cecb288afb15be2b046499335166109365d9919701e60e641d28b8106d24c6458940f3827e465c5c08369024248c459d9651165e2c543b6824d0d0a0ec41dc80f315f63c9456f970d166109365978b3502422b04ad98b310d020932ad9c4c709f2117c6fa8adf14560ebc6458ccf15f548c65d9813f232e56cc5c8876d170223ac09086052b820ec41dc8f25138e26dc53080f312ce2a12079c8eb0bf2365c3b080f3246215242579708ab831db40909057049b23ac2fc87690ec2052465881a7007a00ec1268887110a204442755b38eda04fc340868520ad56a6342876d20ad54b6302876d138e26dc5308c0d12ce2c62649c3851925532e6918ae6a88301c41f583070c0a2a2c50e8aab1352333ca37878506691d7e17d825904b60704a9681fb09320a8c3af505783c22dbc5c88ad9165a13e482b53c58eda2b145648605222b44544b35319ad8e1db41838ad900e2)) (q (ReplayFast.packedGroup 6 0x58b60c78738a293452460051a1a62e468486a5207a40e3a52b0ec83505ba215ab0cc68728cf1efca3356038eda35243d290b709fa132aae0c4ef0a81550634087b3115d4c8e07987190e2e4c8c3819540ab5b12641628492aa832e440f0972b2a814c8e1d588ef21b656ac1af874b26460102aa0cbb316de2cb488fc76d223d2f6e34293be97572d145898bab11662f6aa8fc7b524154d763da8c8897b7219407981e117221c0c5ed935d073250fca65c8b72d0150fe3408a1aa6bb460c844c3af1c0b1ed4a944bdb91d61eb45848e8126b92eae58988b3172238145d58b5b178e2ecc5e083e517b61a0467088b7287d2eae5c088eb21123a043dc88b716b62f1c5d98b6f17562eea844c60511d62d6c5969089061a2c244e387bb136e3ce457b452b8a562f12a20c7b72a513e3e0f88df71c6b096c12b82c3044526d60c983751c4226d49a14d89a6f65e2439c452b9b123e3c432852a9c0b22dc835452b96262d144598e05178e2e445c080f30e065874b2c91150a5538165a288ed1166381489d8c6f0f7222dc71a8bc69c0b2e445c0860501e61c0c62f87b9165a0c34702535d965a361c56c511f861a55027c7cf8f0eea547c7c788b301e61c0c5c08b9116b61dd488f8bc70ef21ddc3b683e50d8e231c5588ab51442356c52693091c9a1f8486a8737008a4a348224f8f968a36245c08b9101e62ea43818b5b1f1e28fa966ce61137a388258ecc8b19762c744e34f8f8d8e18144c48ab1156a28846ad8973149a4c247269191062a0c4c9bd873911fe064c49e80749edf1ee47c74d89978a1d7e432875e99970ed47b74bb99766204c5dd48658eea457a3afcb45116656b45dc8bc70e321c5c381886517021d7c6c48ccb26ba4b345c8535d8f662eca665c8ef20f6332c1da88af0e961a0400f804105de125c6868258a59b0c1c9664ccb87d60c1c18c81e119964d8a6c4c30703c22a2c5558d2392ce51ba3afc31910ca2e041838d230ebe2e44302897512ee1f846c487ad0f722d926c4cd89259b1814702cf2109f22dba6c4c6810bf24cf400e93ba9a4723bc83d81a5076e1a14b0587bb00424efc08080ff015a010404882f308964d723afc3eb060e1d7c3dd87b91b122b245738d2316bd362618386051e42510427c8ac48ebf1dfc1f5830706324b340208ac91b122d7c00f875f299536263408d89267a22b43f38e0515cd4b3647783070c0a04fc5458aab1d7a51bc35887e716de23bc34085f9270a5704456475f876a1d7c99e4865970221945c84e0586d2381289acb5b1b862b62432c605060e0c645e383eb12ea2a2c4bb8aab13521f8493c80410fce2dbc6c48bc116b61fec6e18bb315b252743d988651659362647587b90bf236225dcd6030eea547c3ba888b11662e0445b913517724b345d04f3b910a3cec43f560397222d145c088b3178e580c5d4560b876e1a1c45656099bbe2b62b01c605274d57f656c8e611659244e41a8912abe70e0455f55db87723dd2ae8c83516f1465e46f87bb232d354688b8d50ab97167c2ff55c18916221aad9c2f503de4e7aad6c0f31789066e341819b0ec93f5e34185f91fad56a648f892311fe25ec0358331066a0dfc0ef5573916e572a514c431145134762fa8d1caae301cc3648624aa5b01cc31255278ffe076c621453b911214ea9d1c7d72745266e18c899aa92f0024a4b551d882a5472a73c3ad2bb5539630395709987103c661475f91e21d7a83fc60520fd121e1c9848683fb0dac0fe499b860e266a71bce3720f5536e88e9608a9af082ca93420d8ef208323a8c75129b553463ba95fca9930e5cab94e538d66394aa61c8f129cd51ee183947a9c3f0c1470f41cb872e072aa57c2f52f1911e63bc8478a9232084b61540d860e5c629fdc39b2be50bb622d82eca78f239cbcb53b38dc218d29d7c3931b294a862bf92a0a72f18cc9d7536982d64e5a258c4b126d14e661529398a74f0c1c363924d1d794e7e1d994ae99cf38a4266418b8862062c673531b90261e6296cc70d2583062c39c420d907a08343d35283907a4b943d3521b90762f7a907c841042259828b1c0472ea103ce45980f2a2370f7c4d550fba0d6271a7e6c4ef2635236646c8fcd245942265c88b4515b22d6c0f08b2d061a486c710504795b22c4c8238b5a9eb33d645d949138fd24f1a0a0c8871fb217ea079c121028203cc3358cb7114a22ac475891307320ebc8c1491382820484079866b11560da445288eb2112446c45b8bc716262d141838912a1130504079866b0242229447588ab196e22dc1b490890772460a844cbc71e4a244e5c08b13168a2b64b4494c881e703cc57a8912a0c73c245a24913978e244c0798399168a0ebc1d883691e132d6c5d48ad92e822cb457b92c112e1244e079824f077259ba079c14101e6048474688a71e12244a7c3c7971f0e12d2243c1f12ec6121c12d50579bee07c412d825705de088a489cbc717522d1409080f3028222ac3398e8d12262e043638b5b15b22dbc4c4819315622adc48a94c5165a54a49418af7039240e61c580132921244e0a080f30242229c74689131e1323b41754913828204844558673049f2e045ad8b13178e2d145d4960315b105060908141049e244c4778cb29227244c5e34e73a23a2b5a489c91317212c76739965e922703cc4898b81168a2c74295949d05d5) (ReplayFast.packedGroup 6 0x4d1c47f8211086e02841ac5803907a600ac04d39f300f07041114e039246247c48293470142476a4f8d06b1c0635e246cc8931542306458d920f13e10a5e0f888d92ec509de14b8276b00b07c41d6833e93d327a44be47ef85c61fbc42b580384224c3252cd02b14b2383a9a3c92b11fe02849a35801896e5ceabffc4c312592f965ba8be5173d5fe600597f8affb2d245e78b1aaff753bc1a857f98a0a4492b3ecc3103de00c2b01d2af069a1ea294dc70d25352f261bb8bc8ac03176cb3e50a187ba4282701d601167d27c641a8b7711261fa4a1c8a9b154233dc76f8c191c06215c5ff9603050e089c4f882e6afef1dbc6c357f5971a5d1459457f3af362a62bf8cb7516c61f845c24cd384aa096c0ff836919a55fbe24a80eb09215fb69ac8494afd717bc44057e98742006c17857e7870251eabf2c7fb26d9319e63392e0aab71edcaad49b580c226d27f0c3b31fc14d0e0c98375268530ce8fb8c33254159b6b4b8cf71976230cb3657e38b16161439b57e18f864e72241c48309124efabefc2c103855f6ebed8ee8afbb162c28d57db8d6212dc4f05759aeb20f62becc1ff1a253d8627c809f1bea47647b08889111a184441d87a9181a5f5e21a8be28c4313bc28b8620afab0bdc0f6825aafa707a43cc57d1875a54a2977c7e925dd3bd60cc8ef4a32b2c848ca8b06af9f064c5675195860a0fd48ca4abb86fe2aea295c3f50a55487604f91d9013e48745f19442af9b295c66f525d8eda0c1470a81d924b946568ca935097a301f431d464f8cfe4ef404483b10c9e19fc1d88bd1012622aa806cab11976356ca31900caf9719ec670421f843e5312be4c67f24c95dc61d7977094bf297c96957c7a53e223422f57c5981a33ac4b857c3861a4a7ab91c67b2e455f063d98c62af7f4a7c27c88891be948169028854a53f13e41058379013e4a7c70a57bd91c22292ac7d58f14754b6e96d8b48af770d6c0d557b991da31babdbc1e12be55ed65c08bc117762ecc8628b6e8e7f1cfc3a188a49fab2e445898b2d1faa2b62bd9cbc11cba2bdab04cb812c122e4284ccb5b21322bdabd8cddd160557ce5c08c9396de2c4c57b8ad919262ecaaead5d51765282e3b78a0aaa830bb4af954ad8f7e0ee4a5654cbaa92124a3afc75f00814c8e47587bb02e91d7e1d194b681e7072c3af8715117603ca77bcb6f17572f0477b8bb28ebf072c44894cb11761d7c5d58b1311de0eacaa0932283fb2f045ad8b2d16262bdc1fa82e5041607f296dcb4b162e4b6c56154cb83962244a6588bb0ebe2eac589947f26450a7614e8886af5f0a8c0fd54cb9176532a991d3231689532e079870329952f6e1db81a517b55eb61a080312f57051424c57a98d0a49943e288a4af4b007c12d56b995ea1e5c2cc8030ac2b2eecb0a8b12a8f30c14a3c4af58f360a8c3cb452b860a0dacb8c445583e60d12175c3b91f4d072e29588bb01e61c8438f8f09116e0bac33795692d7241ac4598b8100822ea4b4b882715ea3dc4455809308aa072ca4b844b003a451c00785050a865e36a5f84b4ad733c2429582eb11765e32175c8b711665ae478482eb1eee22eca3f966eaf1b2bd4746578980e20cd2b8ec2f308965c7222acbc1178e1b1c4618af7165a2ac46328454ae430dbc7454f77876a23b47bb5405844609627e8c0b5074a5c8484a42f185e23d2610c82589e1322ec7a4852b2f4a22cc7e89789280a1eb48708b45178e2d6c54f8f08a80b5e343dc9404af1b4384a02866f11560da48318bc6af133f447a497a5116614ac45d87bb19125e8c1d7866f003e3e3ca02cb452e822e045ad8ba916de2f1ca028bb2a1eb43d45d84fd19e925e94459852b117603cc390871f07325e3445b97a92f1219447e888aaaf530e643d68df71156194499f578d8f763224328978caf4b14ac45d8f491166093cb3797a38f764362bd0c88710fa0b1c17e579f817a01027c1c00f017e3e0abcec8df2769353e6a78b12af3300a44f984cca08f20a43cb45ff8a92151c2cd85fe9e93411c7a488bb1166460a870c3b11abd411e7a488bb0a560bac3378ce121c22d14ba08b81208e2ea2bcbcb3916ea2d3c5668b0707be370abc9c97903bd43863df90d98772357a7c2c7b5075e3e3a7a4c8bb0a5622cc47c8f4905d619bc68290e121b10bae45982ea9e9322cc47c852b1f0a0baa0e5c66f016a0e946af8f4903955e26bc48c508397072c05a83a5292e598abc6cc992f1334346664f6d87463db2babcb4517022ea458983071eb15d1e1d18f749a9f0c146a74f8587463e12310c6210cbd244e4898b80a96f113ca5b57378fd23972489d06b17662ea45e08b6f12262eeab99c1ef0f3d1b9e37386e5198e07bc3cc572b8cde5c8e3df88a4ae4334341b1452b912222ec295571d892e12440a381a8ae334654463516fa2de3772b86c76d0fe15c261db911cadfb07c4b1952bf944225cc3118311061e4afab63d69d15ed35663028d589eaf206c7ab56c3805607cc61856bd96b62f1c5e08bbb165a2bdcb448c652d3a297c72e56b387625ab69d493ab068207cc0428030ad0b1e740498798a49f1dd492752c7a58e2f1ab3fc43305ba11a2b3ec5df26e2216ab3bcb6f293a2cb2b38c4fd2d593cce27c8f32acd71eb48bc565d9cd22af2b2cc30512e53bb642b8eed08d517762ee86cb0e6e3a949a856518d92)))) (q (q (q (ReplayFast.packedGroup 6 0x181c3028b82974b2e945d18ba7173e3ebc7744f498be6150c6d287629c9f078c49ac4172c410d7654a83b300360d7401e80b30162066482b9451126a0034a59493586ba2a541d981991fa6006c05980b11c6a05e419e89350392514482b8ce12556360645a850f916260b21aeca950766006c1ae8e4f24a2338428780410a0e140ca448009015a365471a82230392096417d92aa8a1f2a5472783b300360bbc9cf825903c6086428780af2e510d7654a83b30036022403d808501b23604b72835d0a8e140c282804101860bbc7a44d81801a078c6fb8d810082522428394b086bb5b942688c3d00620bd41ae5835987a579401858318bce1512b1ed8312c7a224c5e1563d9f5e58f45588d5b172a2e2c7748b99171a4c2c5d24b8b972e2e8c9858b8a972b2e545cf930b170d60ce5588a212bdd39b635987051cd960c654d8a991976355cb1e8b8f174e4c2c5cd563d9f5e231a54bc3b306852a561d980df0cfa1a0c3438a95068e0f7420b8a96a4a338443db9056952f2e045d48bc511262a6c65d9251178d2a561d9868701be2a540e481f11b2a4aaa54ac0e30766006c17d87bd29ea4e7c0e0835d187a078c0f881c901be1a1c54b800f2c7a134454a92aaac7b037ca04c3b31b292a5600d87bd0bea2a542a24a9783e20724338867d01be1a0c34383b3003602b46ca92ab0f7a17d454a8a96a5572f144498a9b19ee2f1cb1e8bc0952f078c0f88545096e168c6ca8a9705f622049558258952f2e445c08ba9178a2a5ca0488b7305f3ebc3598b9a86bb60ac12c848f06ba088ac15c03f00760bbc12c8d0d091d393e1d9801b1fa615242a3819f0b36360e61e95d900612a561d9801b152a02bc28385050166003c6c18040952b0ecc00d8a9504b24e7c0e0850f1e8202b410c80410a065222287c223007e00ec2874a9589de0254727848d152a60aac16cbbb17662f144f8d43913e1393e04a8e4f30572f145c892ad170258e42429450a913003c061913f83c6085c12b450f8a1e002c06142d9978e44fc5e042b785b210bc15b520b87120c2ca44505999ee4f6c0e9884b19761dbc6e78e09286a0c841fe89c7124642c48a74fcd968a3f345c88b5b178202240308af7177641645d9876f0fd246746558c650e663d6c5e3519d976607845c08eaf17f941663428bc1177646745b78cab1fde416453088e1197609e28ced49d19553f365d48b9116b602245c0806115ee3f345e2838d1cc61b1c359919c9f9b02245d481e117222d6c5e08b8100c22bdc5dd80f3173a40743598fcd17661dbc3f4862517fa296450e8a23191613046ab899d181e291c8d9878926f644a49a44fcd811203cc88a8effa03a5a02736ca9b15322a8c6458d57149a395c9978737096e3f324b8c5c10b9a1da2321c049026a2fe202fc05f0cf61384549405f811600ac5b7920b15b260a45ad864312e22cb41ba8e6d068a5bf40f58af7002618e4358950d2a6a050c5d481931526136c007805f012a03544a7895314921ce4381901d0cae13bca6b4e6d8c86022c01591d292e3022c1cc8d2f06860d043c9814f0c7d190ec148b5b24162b645b7808b005a19dc3328ba9032639b45968e1107322bdc1a08eff0716004c91693a9173a40745e38b450d6e1ce45248a5112a6245406a864312e139b6736920b15b218646cf809f30522d6c1ba86771752064c5b786951dfe0ebc57b801301aa253c5f88e211fd13bfe88896410cee2ea430c8d9f30522d6c04583430f2a3bfa736c677175218646cf866530522d6c9058ad9011600b45ce901d0c1a60747368bc70d6248b49c988a1068160a61d5900e9dff347c0158efea41751a401095309dff2dbc27c879724161e6425b84e309b62bdc01081eb0062003c045953115b2064c1c580130a3e27f45038d5712b24cc406a8b9d012a3bfaa98c08b076219fca9881008a67609c3cb803f058e14cc43e58278f2e3f6444385338a66426a613c3730416309c74458258e5a2e4480e8916b047181c5ce44ab9446322c5018a470a4612ac39e52b781e60ebc5898b8107462cb418283b915b20ed45ad8369173a181cc118ba92f7a2f1c1fa8dc313524adc54558239702181c81b88a4a56f32241d18b2d07720ed41b492b725721db45d952b791122c4c1828b8115b201c45ad9037175223845e383f50d7a5c6281bcb13060a2d6c56c8b810e5a064c95b86b321062f1c9528c91144e322c46f8709136624545238bc1219e59fc6f99036965f1efc597529b911a0c44187864d253648bac10cb811722367c9cd9641115560763968641173a4074c0e581f96b61cb432088b511763fa45e3901d0c1a607635b8e6cb0372c4c7ea8ad9137227747f1490d87ea0b944868464b0330e041fa86bd14494aee30692bab02f078494d8b90a54305640ab83528fbf4a84132c2650fbd60562d487d89d5f2e047578bb295ab0dd456a581394423932c08c1f30f31500618888fe8557225418682aa983f0ddca008c1eb01f07bc6184c1f979e2a646ab8bf11542306454d8cbb06ee4a9c60f580d8fee1fe4491560395c20e4456152a790024a9a60fccbb282618144918c1f2706222c27e9602b0170724a4356ed9d063a8260fc6051c861ddc3bc8e03006a307a52fca5f1d1151f65bf8b7b1dd22dda59fcb3f16762d0ca3e8ee8a68f1f5cb7693a286b30c347c596711c46) (ReplayFast.packedGroup 6 0x96416c8417015e01ec0768749305610942bb435d882e120c057867d0d060ecc17d87bd116633d46f393890b3a1be216cc0af0d0e19c433e868301560ecc00d835d00c249447c981810b7617fc17d82d929e917fe5e3801b07660d740309251015e1a1c341867d17022f145d488930d8e2a6c65d88c312ce2eca2ddc7bd009a2e942dd8893154629342ff8b7f171e2e6c3598d6c8bff3ebc80e87388b772e945de8b7d17322f0c5d78b8d0ff654fc38291451f2115de26880410a0660c216cc34106ba018454b823b039202ac1d98f930906360c00d925107ba11c42448cad042a0b447d682d917650d76057867d0d0e19c4341835c884b08ec2128222891b1edcbe8448381560ecc042819f1f2510962268ef486bb2e045e28b911752224c3028a9b19161894110c6c7178d08561d9801b30120962057c0ab0766006c07e8d990b763f84030808900f606040cc80af04420d7410a8483091a10940e5804d0aed10962128577a776151c2ff859b2faa00c2246c0ab00360ecc07e807b04423f840cc835d042a120c0578181011201842dd8d99001e12cc2468577084b1efc212457781563f8400d83b301fa01ec6cc85bb011202bc110835d03320854241800f096612349b4804125020bbc27793bb1c6a096482b81ed067a3434a5582c900620f6c2cf87e520d640745c88b2d17021814ba28b44891b072c026939529824eea241d7290cb90d7611080ab1ae6088400d83b3015603f403d80891fc216ec6cc835d0396013424182f50062179c2b0854b0b424e52241c0ab003636641d980fd0112072c026807b0b7609649cf81c1001e07b428195ed00610d7601f80ab1fc206641d9801b06ba1efc7b68f9709061234b1a940486bb02bc0558fe10302006c1d980fd00f602240308d99084a15dcbe8835c8aef0ecc00d82fb0bde09649cf85490382140c00744258f6e1ef41aecb8b174a0d744498a9b153210946458d5729122dc45b98647265d0d765be8b99171a54fca448705143d0886055801b076603f40448061044240542e485bf0f7e01342a184b706b9109654d8aa319162934a4487391f5e2dfa1aecbc51702608c6bf422181563f840cc801b076603f403d8d990e520854b94801b01563f840cc8d99044108560f182150081088632d8728815f006c1d980ab01fa01ec04485bb1c9e003c20b8fe1033202bc281804105de22cc11094f5059e363a110c0ab00360ecc07e807b011216ec727800f1fc20664281804125020bbc28282211a1a111c77d94ad0597094445881c9305908860558fe100360ecc07e807b011216ec727800f0332140c020928105de141427784171b32116c45a97ef11c6407411081c903e222c48358bbb176623644f892ab2fea2d02110c01b076602ac07e807b011216ec49a40af80360ecc05580fd00f602242dd8e4f001e105c6cc80af006207b4b1040af89a2151c2a187bd2f1902ae54a80ab0fda02bc05a80b30b760884727800f0a0a449454a835d0f7e013405587ed0b7608840578e4f001e141420b80b3016a006c16580410e4e0bbc474975c859700fc2df82230a8652bc26880308443088416580ab016602bc54a85bb016a0ecc00d842505de0b3c12894af03c600c400784d10ace5782212c8b908b10b2e1108a9506ba1efc05587b70fda02cc057804d0f7a0ecc00d88270596003c5ca81e3096e5abcb518425042a01048358bc50df6173c38d8893153633dcb368faf1c010b2e54a85bb015602d43f6835d0f7e01343db801b001a14142bb854309a230f401881ed295e0b2c11145bb876602142c9c19f1fa515deb5784b50b2616ec2bb4221815602cc0578a950766006c1108b950a0a150caf58a95076639947e9819f1b0539961d9808501b260d25cac00f03c6085402085070a86179cacd4221815602cc05a80af0766006c11080d9033e2e540208d8309a2003c0f18214972b00fca99800d09a2088c59fd4af0061088605587ed06ba1edcb5184b70f7e02cc02687bd152a0ecc00d8fd300c20214c1a84d12dca06bc0f1821500822e045e2822111e62ea42498893080a35fc59f8d7715322224303860915622e6c5cb929714e1088638d8f4881570d743df804d076602ac0588b951cca018404280d904424c247bd84b717022f149558d7ea61317b42f98041089660d27bdc01b152a0d745ca87bf012a51442a14221972a0d743df804d012a0882732c0ab172a0d743df804d0f7a1edc54a80950766006c7e993af030206945c54b95952a2e52055ca9501562e56044863b15221684b1340ab86ba1efc02687bd0f6e2a5404a83b3003602ac9df8181034a03646ca8b8b974a2e2c5b88b7d28a62dca5c5cba517162e645c6953f0e0a39ac9854b8b91262a6c54c8cbb1aae2e545c58e65171e1fec91f4e6591262a8c5268a991aae2a6c64592ad261613bc5cd8faf26123dec39e422197022f145c8901d1cc902ae1ae87bf152a02541d9801b015606647e98085044251462778da597022f149568b9091b32dc45be8b7b11b22dd2110c179306a018411096e509a257ac2a1422182f260d40bd87bf0f6e1ef404a800d1c9e3d246d285430ba252fc2ce8221174a51444498a9b1532322c6ab948916e24c2c5b95489a55660bc312545196fa2e645c6930b1d72394a6d2ce4f001a02542128da504425da41ee963ca557)) (q (ReplayFast.packedGroup 6 0x5240d350df9d1a4e8486f53bb80c202249cac62517014dde5d48a3b24a14da6375935f26ee237292ec3a31f4d332e2aa883f0fb129ce47786811995202644c8c2327b51096476867f076e42ccb0588af267a2e445b787ad15ee13e492e8bb286bb32ec645860725ae230c3118291026a163448f8909005225044f98a7310124da403a832306ba10944e3536980060124a0348099916181c311858d1386131c25c880906ba01d40248047138e1f3ca72435d9916188c2c6911706ba23fa9a9c003008e53948d985b38b66156a984cc390c76138c37e52ab8d6e1acc59588d716352e365c68f32a4a30b942ef801303261cf45248a4b130e280476f8e6f0a421e8c8c05239ac82564290fc67f2a62193c82a93bd0b421bf290bc7c520f5484633b9140a38f2cb45a2830d238d4816add8b52a3ff1834c0e51c7ae822ea45ad8b2d178e2e4456c8b45153e5f1251dd007178d016651d80592b1d462e46f88dd104233d440f808b0c7a4d4c00684e6a28b462c28f4f639ec64aac5b851259ff62f1a884d2d50c4e43f65b684c71761435e2fb97a0a0af023c0a688dc9ec74aac7b1501995922e147348b4a9f2f2d6435e8b489f2743f480d4b3591d62cd27b0d49f01ad3cc63dd8c889deb3d24696803d2a2906ae1828f9682d7082c27b883b0f55051ea3d974d150d02fe0a3816b03550236332808d0c7218ec2d084e7001612bc80c80bf02f6195a046c6651dea1c0c8f18c3700b2571404684af005a139a77ac8d7178e3cc44d68ab11362293446b866511560da41da8ef516b62ea45d98b6f15b22c4c59683f503263f8c851873b0e7210d421985d50d9a24aca1e891e9e63235c33288ab06d20ed40308eb49deb01844ee89ad1d6b2d6c5898b2d28362f1a732c65b0cae05ec75a48d78cca3cc445583a321b23d8473288d709c23d244678c391dea545246bcf311ec24e6c7a988d72e6539967b08e651f253e5e1ef90d71bd9399679890d90cca322445583a31df639947cb8c5509de22c425b8bc117662eec63293e29f2f025479890d90cca322445583a31df60da47b088e111c6399449ac8b517822d6c5d48b13165a2d14ba08e1f19d624d277dc6651df53cc67b08e650f6a1efc4708f311ea64e6c25b88b117822ea45d98b6f1776177c63287e9240a4b82798c8e10cca3e5c32b870311622f045d48bb316de1db42ef8bbb18ca1fa442a8a831512295c7418a4d1fe21e9425b8f311f5b1ac49cd4f97805e452c7c9c8cf27353deeb9380309e9319947a44f618cca5c8c48788a92f921ed41d783a31df738d477d8f49a38e30da77dc6651d6a3bd601e817b1a5a478a75ad515017e18e400586f309cd39963dd88df121d38d631d95c500b2002c61b97750cb504161a4831919d25ad41828bb3178e26b471a810506d60fd419781d915ee04ee3dd88aa820b0d243b8867f1d062d6c0828bc1267a23b475890b309f22e42082cbc70ee219fc5d98a570ff64dac5e38bb30ff62d6c18287710cfe3a0c4d68a570d6204143b68e952a4e4b84c018e2515ee12dc09d88ef1752177c31d806106620ff44908eb510b92f4633f8bd082775f243b841058d622f1c5d987fb0ee23a0c52b836d15ee1db466f952725c2600c71281d306560c9c25d97c916b623bc4658ba915662ad42ef8edf10aa217441d82e71242267c47f892b020a061409d4e4fa43e2e7271acbb3135a0ee41db83a515ee2d6c59681d9146e26ac5a283f51c1b22d45e34771adce14447578b8114421dc45d48e070c461acc7004e079702181c700c0f317393516313862300e21b1c56c9197178d1dc66a285111d5e2e045d98a2114ae2f047008bc72efe1fec3c3878d11121dcc3b881db17f6189a700ca5717022ecc862904c9a8b14447578bb31702288452b876d01e631145ce81d90c0e2bdc9918d4515b1379e1fa83df04862f1a6ccce831ab626e47b04d81a6622e7223ecea308fa42526b9cb2d04160db418288c321d22ac44dc9211172933bebe98030974b03e404a8b959c0e2cb25c6c9fd1aae4cc25c5c911290d2a5e0f98030952b4b345964a1f8f2e227446e49f191622eec45a8b450c2618544468889134e33dc3c587870fe61fd43f48bc111be22943dd8af703b2073c9a48b13021633fc6828b5b2e820f8c1ea496790323b6249acb5b07be45b484c88dbac322b6246cc1d90ff647fa3a4c7b31766076466f4629935a28841c08b8128f2370c0388b2d111a0cdc0e480f3173a420c5d486810e922bdc0ec8bb30f665ef45e386bd221218a23a4c6811ed91ca630c867f242e367a37dc4f309ee2f82323c8ed19dd17fe35c962c8b77127428045779886215ca1d8287044e5cf2298cfaf17362e9c3598b7e8a1f14c4010448391fe0fcc48f4425a4d21dec404435da3ce0c2440482ef8efa271a16cd2390112236c91684dd0c7d0b2e7068626815f2e040f086268157120c05786710cfa1a1c055801b05b20d7421287b70766365420b83b301da143c1779281091e0b3c22382ca8a1f01ec0768417076615dc2dd833f0392092424784490a1d16ee07684170766590c124935b091d15deb34823f1931109616c835d082e120c05786710cfa1a1c05583b30036109417a82ef0062502403d8e4f001e13442bb8bcd2c86072411d8d81089a0d92212c2d907663654241939f03da00c40f183b30036) (ReplayFast.packedGroup 6 0x59761db8c94a5a74b4c5ad5495807a00fc22b53b396b60b940c9872d173a407439c8a4714a2270c48a91b314220f24aab450f85ca3c343f3850e926b2f045d4829716de24d4983cb81234303cc842d8251e131acc5ce493597220a5c5b78bc11752177c1dc867f11560bac5d989350eda13e425b851b13fe27f467b8d571d224cbc5ce493597522e449d98635173a4074358908526610a5e3df8f09170219ec455829716263c245c09565165a1efc33d88a511c62d6c1b588df11ae2e4499b83b915b2027c49a4f098f7e0a5c58993371752186478483a307720ed495b8b2d15b22d6c3378b91013e4684789c0f320393c2630c80f31ee21efc14b9337203a52549838b5a852f1efc1d788a7052e5f2c5c0429791c2238c1d78f710c320a5c784901c852f0ebc7b88b9111c22ea4302861911c62d6c45a87bf01e62e74359961915b24b340c982970e722ecc5248a211e26188aa4ac61908b603cc3df93372c322e745d486b30c3260ba789c4c711be2f043b688e311c218645b787bf11422884303862509823c4c4b98049120a0c4c12148a191424ada789ca210c0e18643128061099212dc6ad8a570d2a3dc45c8864909de52543438ad9305e0d0c03781c91e26248aa4ac7bf1eda151c00d95fc8aef549c3ff8576a33b2f045d98bbb0fd2467281bc1ff012a31425aaca49148e288465d9109292a4b5a5a3ce8715fe5864b2e49e79ee2007a3fecb5b173a2f0456c86070702420c81b8c8b165a291c1d18ef31ee22dba255c7fd095516a65a58b4f16aa245c5a34113a5b21cdc08985a913cd60c65668abd15a62b2c56286071d0e293445892bc9aa333dc6458d50a4932c1c5c29249159952e65828b4d172652e4565582f973a181c9524a2d96ba2dcc5ba8b711ec628b472a52bd957e4af45684b53962e2d4c8b7c77522dd2ed65938bb5257b0c1495e5601961a2af45838afd1de62bfa5f2cbe5060a3774ab88ac315962b145698ad10e122a345409600abb72ea45ad8ef317812f96312862300e22f94aed8acca2df0c148b7582d9fde2f02b90caff0fc22c0ab69c6e301e5564e33b95950c72449c81cc081001d3e1e18297209e732d6c5968af71e722d123f1c7970fce0e646fb81f111464cfc0f981c91a5e3a04060800f0cd619bc3328653096a23343f18f8728fe2ea45b78af701e60e6481c53d1a7ee4f4281cc53116b65fd456c819320722ac2451c399267e00ec0bc95928adb19cc4518665292603cc44e949729025b4c99f800f03e61e4c32984b52f5a15b48f29579092d5eb61ad81a88adb1114ad5844b0ada157cac388bd245a5eb2c0ec6b7233e3e429b2c8f126c9602645b95030fc9421e3bb9086b00f11c4ad1555b89c2556a976c71d25d95656a86959499a31e643cb81f319a1600e04586ed0c715fd64618bc69c734b5435e8e38af9311240205637ac6e3432be3c24909310df656c837d16595f164718cb29ef70e9c8078c3d1ef5404e35e8b8099d72d6c59688b111722f1c5a2901319d63e4abddd54908921252bc6c1a50d063f82a04c7bb0cfe4ed400f940904b15da647690b3165a19044768ad92ed22e046cf890f293e4cf467f88a90f5a2dbc57b8b131c6a0da45d98013041612dc0ec8d0eaed32cb41868ba911da18640e58b9d0c0e1accbb48b131e5651fc5b7907717655da63598607061a0dbc8b792990eea41345e351c98c3222fc5d482212c5628848e44c0783c22e44b048c072bf95d365c097458d7a2e72b99c7670eca17e4347507fa206197a7e6c29505fd234645a88b123362e445e283b11ace237c47088cf11a22f045d493bd06822e0483f8fccae530e5c84a57238c6a18e426e96e7811600c2b5ac675225d52be341801b295d57162858d2d00165712861d0c323f15abe19c88dcad4720646a65691811259b633c9066952354d454856698f625f4273dc0950cb106b600d904f016a39ec0b881ac8f9f1f3c34e56438752105c2494cd78766335ab1ec7b71a3d58d62ef86b721d158b63068caeac4f0eac47788ae8eb31ecc51884e12f824e842a5875922f9588633597bcaba357445bd55ed916a22c4be595e12bd70eac64a55e199562f02addc5a30c69566e1cc8340aa7f0e64596553397822eec5c88eab9d562dba83fd6fd2c322ecc5b785df20fd512600d944899c71fec7c8450fa90e338c85f4245a1c219cca029485016a0914287865ca983004c49c434f86f62a645f8820b203610dc21c830d1aae315cb488a78802f2a645f8820b06f62a8460c87a711160d541a881630eee1eac1008d5712220d3c04f80a1245e23fc00b915c9a0334047054301853e0c02a5fc8330fc952ce3598607192152c635e8cc0a95f17e43de85489ebb0bec3de8f5c92630c1c30681110132018c8eb89311361417e183905e9e2f3c5c3d5445faf8e222422f54ad9bea0c149144ca38f76328a4dec20b06da0c1404f97bf137a510aa4fc67b0c8d522604381a101f1514e2f98aae8c1f183c3bd89c6a8a35144454526587724994a28c8ab0f7623e2a0dc63b0b4230e2a04d80704b53e567ca89d704a1501e67a808b26bd08861108b80a4d701bc312521fab0e123a080c665076254c4044921f01fa0404471926aa80b0ec4751909502de5eea97ad2f520254f8e2d0834517da18cc37c52cd965a2e4456c8b5b259a2d120d3c7610ed2))) (q (q (ReplayFast.packedGroup 6 0x22943378cc5276a2cd289ac03d0076213a7acc1d929653b560fa866b2ead351656f830715b5323e5898ba917023abc89a8c8f1a892cd67b1901d2599282e5a283071625223e05b800e8ea72ea47ac8b808c5b2ecc5c08a0b177514cec118b80848f41ac44789bf1e7107d63d688df114a2cd43a987ad10321e6414d81c90f2e12dc46f88b3116222d4a0e88a706d2091c0fa8533001a0e7c1db847f1e4a2374358862d1b4e19bc80e8f631daa584c6d18c910eea2c2ab09cb3316e22c6c7b28d869dab2b1c56887751b452cd63a987ad10321e6414d879711be19dc7a888dd283a229c123847f03ea5e8400696128ea720643d688df110e21fc76a803b05a60b443cb87991b5a072445a941d114e22941b49827166a19dc34287532c26237400583dd193603041b397411e4a2c4c19789a92fbf2fc47ea4ed59032237c3d68fd91daa21fa299d8270a661e62bd5c1a511e21262b8ec03b2e393d5e3d78f5699b30d8466c816d2f5955e60088adeaaef32ec4e188c70d3e0f7408183da852b01343cb40ad891e55e4015829507b622ec7a09577015a048aabcd57906bd106620c8f50af3b052c048957f80120872a75c1a5270a55fa20cc41929d55a3646e846f2d9557c617995f086572a2c5298a1d188a0cac313551d834a239c1d484170932547417c8cf51ea25a029a2c1a50d061daa999c779138e06ec3d44483a68a4ccc2418336a6f347949bc8c509e8f3d1c22b8763007a17f270dc6eb1c35160e0c983750b055a0620b956b91d2237248bc705122d357645588a70cd623e223ec6731d260ec475180b508fa3574a025231801a48c2a5dc71b0a15415e19e9056a897105c67a886f2f560d02299c53305360bf2a0ed6a3103251fc46f87ad114a5b0c96c98270a660bf2964c08525914b664728f512f4223742fb922ca5930e5c1a0524380fe003a8eec825302147564378498a0f3238c7f65007952e0cfa37bc80b20f118062498499058a0bfa2c1c5831de5170637b85a70c0200fc2e081c383861f92752c677189d21963dd8cef10a2031411286192f3a4ed4ab283a3178e23b44758b6f003e22ac5ad8ba91b3e0fd40c98ea5176613e443292c913ba29245588fe308d644dc96c9243055e24ac4cf944c9d4b4ed447588ed16b65e7430c87bb074622ac6cf8665018a559400f8cef23aa2ea40c98bc707ea55945b790070d9a1b2c75250079752231c5588ab5135a293439c91ff20393a965d48193178e0fd480391ff136233f44d68a4d13b62ac489b8fe308d60abc45d8b4521a651bc495942f123d21969da88eb17525e745e386cd0d96401c4768b5b03260fd430c87bb074622ac6cf86652aca2dbc67788511d4a47748ff89af19fa30644ed846b05ae09640ff88651c5947fe0e48c4b1e7d47769da83a30f76475612d88730f313a960c983f507462ecc752825b04ae0b5c0ff84f908d65a346894ea583260fd41128319039247544ee8fe3085651540fd827d289533be1c4836f07022f145968b5b11da4ed25dccbc717522e7451d8f911d4a3952040d04b16de2d14183877f0f961864452808115ee33bc3f38bb9101648f440b8bc717822a4c1f5946f096e2ac44d68a01224218e4a868ba911f2177cc1a90bf15b1448603080872ad60cc2677ccef1f4f22c45e34cef8f3207240408af7168a18647d38ad9306a2d6c1bf8d190d6218e4043807d19dd3e9e5a283eb0f3207240408af7114a412c5b7830706320e1419789af122200445d2c8eb11de2f046a98b5a81032d1430c925d165a3e9c3cb879909c6136c0e481ef03ca00c400780810c721ac437a8bc71a322e948904fa7a4ba2cb48258b6f168a0c1c3bf87cb0fce2ee4405923d102e2f1c5e083eb28de2ac455a8ab7135a293448a8fa70dc618e40308087066244861b78ad8a09719eca844fa7937226b45e3946920963e9c33b8665175228ec80e8e86a0972b645a283eb060e0c641b483a3076a0cc4596974116b60184a628fd5187254345d44e759c422d6a6b9cba914762dbc2ef8d729b3b22ac45487b911f1349e8ff8b9c896321f443f85f109625f7c3f24847908a211c0204c6f8f16303c55086191e3622645e280f3173a1acc35e8ba9143e2f1a603c1ff04162cb41d2941c945f2ea430c80f3173a1acc1d28b91203a28bc5d98e7516de1a1cb0c904b1ede22ac47c88d12cdd28be35983a506920314b3b84f9266235645158d5b149239545e087ad114e237c1ae8bc691a32ea45c080f3173a1acc5178b91203a23449988e751ab62ecc52487ad1caa2f02468c89116de1a1c4684a2f874a4254a428d270489287e47090e68f2322cc5ce860711c628bc5d488b1224222d45dd8b6f168a3fb460387ad178213e4a5d8b130756105c937833f0f261e440f98f51143d301e3208cb318de41ec5898d9d15b201c48ee4a2f91662e7438286410c32238c4588bbb180e2dbc7f68af70eea4cc427c8a2f2d02306489d8e151659301e4598b9d0e0a1acc320861911c61eccb848cb318de301c589519fa33e230ac1dc68111f15cfe41d973f10a939e61868e78b0730e6c68858378cfe0ec404480fcb06b2e04c17c67f30492e965c0867f174a60961db88aa974b19fc02f8b13152613845968149029a2d6c1b58dc5156226e4a348af700422e92677c635224e138c91e8cef001d60863589821200d) (ReplayFast.packedGroup 6 0x2d143918977198902ee22b808f073e237c63588b3048e1eec0fa93af0c5a105ca2588dd1c661d5c76a942518a2542c06f8ae8811f115c04788df0a1a190405d8d9f1a0902ee45a88df08ae143487c808f13e2091c3dc87bb03ea2cd43328e35096e3d2405d80bd1162465c5d9906b2af21cd40ec8b128e6b2d6c5898c871689143645a808f0a1a2e02391c30712e914360fa82470f7627c42868c8f11be115c82d89f11166091c3dd81f507323414521867711624de480e906b03fe2e4437cc4f924663742286c2470f722dba22bc50d06b6091c3dd81f50f7200848c584568a1b115c04789f11166091c3dc87bb03ea5b3c2868b7716ba2dcc5728b1b16e21db427c8e1514c2299c4bb933116ea22d445892231e4a43ea286c8df20a1115e59682470f722dbc45a824703ea22c43dd84570a1918b646f82470f7207d482f450da0d62bdc5c88b452f862b6222bc24703ea0d6c45a87b90f76199477d90f286b72e04047c9f1048e1ee43dd81f50c320d6caf9850d011e115c12387b90f76008446f96cf034a0edc5ed86851c6e10640bd94ea8a1b023c22b88b5168a5da412387bb011e22d445886190f721cd21adc247011e115c4f881f511be22d41d588b1082e512c83588dd06821ac40308625143a2a2c9e28b44811f115c30c88b3048e1eec0fa88df18d60e7c4378ed50a1a18b420b93af067e0d6c0769707011d18b64378619048e1ee43dd81f50c5a091c0fa88df13e21ee43dd90f919251436437824703ea115c30c87b90f76143420b8beb0c32115c12387bb03ea143420b89f10f7257ca286c8df048e115c1cf8aeb2be221bc635861911661ee43dd88dd09261264226887b10ce0104637814d0df2165c286868b292e023a286c86f08ae0e7c46f8c6b1166091c3dc87bb2d9e037c391933f0b9e00342864c6f88ae091c437861913e21ee43dd81f5275e324c5f5d6cf0c592bae46991d490df115c1cf824711be2bac67a88d310de3f7a575c8df08ae31ac1cf87570cd6287c45982470f76237464d85f715d657c492f8ab9089a5a343954ab986c20d7cabf8ab895d71214238819d2d0e0d841af80c105a255fa3abc75708312a7e3778c9a946f038c1b24a2f885a39e222bc2470f722dbc4598b9d0c3228dc63784c7116a27c412387bb03ea237c5178f4f153e0e646829481292e19ac0e4958f038231448f280bd08ae22c483587f11e361e2c46986b314b656dc5668aeb140a174485f4a9f916a5d045178c6f098e091c3dd88df16b62bdc5a28ad9165a2a7c5f54f4f945e28dc63782470f721eec30c8b9115ee2b649c593290eda0e644ff948119ee3d3a517ca3718de22d44f888b311be3a4c5179223203a2e44596911f1689488e46f91bf8d0a359a517c8df146e3a4c45a90e7145d31be0fa8bb2946f28dc30c89f1048e1ee43dd81f516262ecc5ad8af72be63abc0ec837f0eda31ba4f8c8b313e214ca82bcb610c0e2d727a1cac70c0e2b2a76ac02f00561be49e34ae9a75e512c82b8f4293e322cc4f88ae911be31ac3328de693e3237c574905b048e1ee476a86651a0a38d47a480bb017a27c48cbc6eb26be4da4a7d91be93e3237c0fa82470f722ba476a86651a0a416c71a88a91e92025425b836911661eec5b78bb3173a2d6c57b8ad913e22ea40c9801312a2035276ac8b31bcd2ba612387b90f7600840fa8ed515d2462e8c592b5146d462e46f8e93146d2ba612387b903ea1eec45a8ed511662ba45c8866521e739942778f39285626ea732c6570cb639940bd95150c753b5645982470f721eec0fa88df20a23b545748efb1606417e1d58cff082e0d04317918a9df7237c82882470f7207d43328f071df52ba644688890c1a2d845748acb253e2c7a76ac8df20a222cc12387b903ea0c6477d8de7972218345ce4cc59ba22e4251bc1f5176628dc12387bb116a3ce251bcb13048e1eec3dc8b6f146e26ec60c8911136e33dc3b68ae1162e082c70a81d906da331411a4a37936e33f412387bb0f722dbc6f38add146e22d458a4de7848e1eec57b89bb183224444db8cf70eda082c70a81d92c0e331628a8c74991f2c4c5d98b4516b6417c57b4b3596ee2ccc5728b0120be2d22123c1f511be22cc45282470cca19dc33f901d166a4ed46474b359166237c45282470cca19dc80e867f114e22d459a839907562e745c8860d152b2d1456c8a9516b52cd645988df114a091c3328677203a19fc45381f5166a0e7c647c8b1116a466c5d98b9117762d1456c8b2d0c1a5fda59ac8df114a091c33281f5116222d48cd8b1317662e445dd8b4514162d6c57b860d0ede52d2123c8df114a229c45a81f5048e1a141d886730d0e465c879862d9162466c5d486b30c59091e46f88a706d222c445a88b303ea2cd464783991e6a0eac5c08b9d198a2cec1238b22998b5d045b78b4515b23abc5968beb15ed091e303830d048d323e46f88a51bce19ac59a88b5116607d476a8cc5276a3c946474f59960a181c5804c8f96262d142998b5b07be323a6f3cb3511be229c1b488b5116607d47b18f5916262e445058ad917023abcaf99223198a379c5ad4f59966a237c45383991e6a0eac9c54b3591be229445388b5116619bc9a08f63203a2cd41cc83ab25992cd646f9341114e0da445a88b303ea2cd48cd8b1317662ea45058ad915ee3d645c04b35a682)) (q (ReplayFast.packedGroup 6 0x1eb47c288ab15ee117c6cf4ae1975203cc3278ad9165a2d6c1ba88b3178e02dc531c8bb20c5203e5ad819315ee0e2c4598bc717762ecc079839920de254409d8b6f0026035c03084eb2aa104ee33d8d9c816f2ecc83580f3106622cc0a387bb166a04ec332867f0cf62e4400f8bbb178e2b645ad8a63075e203c59682f120de298405b8e2c901f22cc8928bc720d603cc5a9880e94c703cc4198147166a22cc09d867b0cca2e445b78b5b0cfe2b645e384f916262ba44328cef07ea2ac45968aeb135a26e46ad843523ae487209dc8b301e620cc0a38b35044a2ecc632813b06d20ee41d783a3178e2c4c5dd912515d22b645968b5b108220fc55b8193060a0fd448a8ae11fc611ac0ed843514c60ba209dc13b028d2d4e1ba809f177620fc4208ab11372356cbe5929b16de25cc606835523b21844beb4b3781e619dc99d8146966b1eec1da933d11da0bec33d9409007e3cea05bc1ff26f231448f280b71e092c363328f30828f03cc4598827028e1efc04988b32b222ea4b4b8a3f166a2e449cd86b111862acc76f8bbb1782392c5b74147916603ccb4b8b0d06d20ebc1da83a316262cb41828b37242201845e388bb028d2cde4598b0d076a03cc57c88f918c62cda586c8b301e65a5c5868ba915f22e44455867b163d2cde4598b9117522cd6b4b8b1f97763aac5e04b0d81e619dc4554afd8dae19dc38a90d9191245ea57cc665121e22ac1da88f882835ebc0fd802f028105a60b48abf15f20e0458b4aeb96b62c4c5e38ba907ea606a574cb5b162644945f34ae197ce0fd4aa08eac957b1264248816f26b12aee5ad8ba920ea2bda553cbbb168a0784596830d14a32f045d98eaf2c19290e5dd8b1317822ecc9018af68843052c150833d084127c639d8eb91cc1279e5e08bc716de3c2c5d948d986fe2fa41fa88d91561237e16d97ff217d21be56c8b5b258e345c6ee445797522e045ce8ad908ae2cb241cc03d033a1c74a9248358d7a24323fed10f0d7e30244a8475780e237246e24735978e2e0456c974516d62ac45108ddd162518b63168ac315762af2316c62d070a0e04570462d95fa0e2c56d458395ae37745bf450d9692377456144f787ea37145588a21135a26aca2e4457860a52ca1adcf091701091eadc876483eb325c4c540df8f6a436406f8247116207d2123c00d00163dc433785050746195c32d817b1f0507d646b8b81011e235c3da962121b241e407980df2112126c5dd81f5111a3d0c3038f5920ae2e5c5a68b9300e2177c41a81930702091c36286c906b625544d78a4b262e3a2c39d809503921c0c860879a86b720d430387751dbe30645378d710fde2ffc27b891f141242d40dc8df0848f064c2ef8ef31a16292452589531ae2145406b41f58f6a436446b962120f2023c0799089177607d4123850d06b62b4c56588350d66115cba3983128ba1c1c5f2435ba1060d6c5a6450d961a4dd45828aff0d66177cb008623149612dc76f8faa86b7064c841807107022e5c5b08627106a177c25b87970fce215454189531d06035c28a8ea0848f07d404787b52c42436483c80df21122eec3ba8ba3159a2d3c5538b0700e20e0431384b70f361e5c0e487e7048e26bc60c8a6f0fb21534ae684b483eb023c46b87b52c42436483c80f321122eec3ba82250efe28745138a6b136607d45d18acd169e2e4c5538b070702091c0e487990fce331c9f687d9050206cc0ef897b024e15444914247960e3a2c45a978283eb322c5238a2712b2288c76f87b521b2235c83c808f01e642245dd81f5172e2d345658b61160a20d498b81930bbe3bcc8c0873b0bb635c436485b502ca4dc20facc8b148e325c3da90d92112235c04780f320f25884359960103ea4af43fe974683eb41e404787b521b242246458a472c421accb008c9711ae03cc123974716a62ed47798b6e81bf22c406f858303ea235c07987b521b20bb65968b81173a2b642998bbb16261acc8b740df81be22c41d18f7124ba07d40ff88d7011e03cc83c87b521b258843208d9f173a2b645b78bc117761accaed8cf117fd07d63da96211751037e46b80f320f21ed486c9621116a07d42c180df1e4a5e5c5ba8b931352181c41c41f5a1b2023c1d18f71003e0964acc82c5228e540400740df91ae023c07990790f6a43642c1850d03ea003c14b80df164e2c5c58f8abf15f22c6495590831a6e3bca0fac8d70f6a079414b8c2e81bf1ed486c90790b0605a445a850d11ae023c079962100860a5c4588bbb01be0724617416985da488457e40df9e4a037c5618afd29662d3206fcf2501be2e5c56994b31619037e7928169135226c464b80df085a07d43ba8f59151505a6792835b1d1605a457f45838f6a43647c283af13cd143646b8b8088af235c07982478d66235c04787fc82d33c947458afb15f210b42ef8193160a1acc123873d0e12026c0b48a5086b72afc55e911b1581091e2ef8f2503263a2c7ac8afb15f22c1458586b30e7a160c5248a4714a20f841f18a211386245431184692cfe130c05d93710e0e1a720faccfd13b60f7c86989b1192e26a44e089ad22da3e04681846707a62b2c7a18ad105ba0b8c0c882630d6636cc383910c81bf2cdc5998ac121062bea05dc5552a8d023e459845711be023c635835b0cca19dc80e8247116a22c40fa80bb13e21ee45b7906b1626) (ReplayFast.packedGroup 6 0x2f042988f63156228840528b11122e10a42c140a59562356c5108849178214c47b184f70c4a029458397f100e210a456640a59ec62ac451086250c460d2455a8a4d155626746ad877f0e6e5f8c74385d7014a52745a58b5f15fe2d84324913d2322410c7a7869f274e044a052cab11442188c55a8a4d2fc61ce43128aab133a356ca5c9019233e1a7c985913d232214742ad815d014a253450744f79562356c2988f630b5213dc5e045a9afe22c84214924889ef2ad45268ab11ab614c43bf8e870b5210a496d84f7168d16a66ad8a210a622d2c58c8b5f0b522bfc2ee8305299e445c8c8902490930ed4298884917822d3c5bf8e73122d2d3e745911d15b121262988f63178e230c5c0901d15622124510851d2f6114364098d5d178d13de0b48b4f0f6a13dc5a68d170a1913de7c18ab114424c3c7a184f703923b5c3cd4d5d81021f9c40988b700fe3c246ae85310f6a43644618ab114422e045898b9d15b2420c5d44d5d81021ed43358f091026202c65b92b71ab93c2604087b500fe48f440587e31e1243643328e3524ba3d2457c86ed24823bd4a8a871d23c53c2604087b500fe3c2433b8dcc9e1302043f188b71026202c3f38bc71d172f0480e8ba9173a1adc7c88ab5149a1cdc2ef8b6e9b9b22e471b47e38f6a412a3cac06125a9020617f8813116e01fc91e812710161f9c5e08bc716262e740408dcd0a662e0435e87e311862ac451092d500e22b6433986850f291f8e5ce8bc70d7a2dbc5898bc111862ac455a8a21149a1f8c5d490851d0e420c381904f15b11f8e5e388c3156e24545598edf17822bdc39690db16b61f8c1fa92f706fe0b9448685af107a1d5c8b0846a9b9b2c4c0408b6f1026202c45b923d0fce37343c78a930c323a2c5e04dcd8c322c4c0408b6f1026202c5e088b70fce37344558e8b8cee2ee46cf4dcd962602045b78af71026202c5e088b706d20e941cf88b915b22d6c71b867726ed020645b8b9d10261f9c3d98d730cf622e40404d73a93a2b645e38b810d7a1f545ad88c307ea205e3148ab08fab52741cf8e8d1b9a582217fc813116e01fc3f382ff102e2f1c79d87d4902f0bfc7848813116e01fc91e881510161f9c40b8fab178e1f565898b9d15ee2cb45c086bd060a0db446187d51815205e409880b1e12116c45b807f0fce004440b4849956a293439c8ba8902f35cc5e342ff9d16202c82b802108563c2403f8817247a20540cf83b720be0bfc424849302964734b37484991de59ba17fc3b72a92123c30082ff058222741ed884929b5417e784807f20f63f7a82bcf092e123a2e82b807f10261f9c45c8e8aa0af3cec784807f247a20544058fab1fbf22e4b374fab91de1bb433b81a3226535ce5e08b131ae62bda7d0c8b92e8120d65e08fa1178e2c4c5ce8af7165a2d6c5c0836d10693e865e38b13173a2bdc5968b5b0a662e0435e83050a5610d497b8433299a01ac41d8fa09e13202c40988b92305345e5a6860716912d3e5838acd169e01c48ca450d9f22345c2864b4b9e122d2a7c1d3511f222c120fac62303ea08ca7c0d83326a116a62988a2d122e57bc2d48a1d1442355c55893512e41245e5cd8ba7171e245c5b64f59956e018448a94db030211aa784cb4d1e122d227a7d81d1ba22d8279dc7b320953c2e37695929e132d3c38285a8997310b465c4ead83d6071a3f1cf0d16b501fe45c807f00be48f23cad01d2c5d01fe40988b7247a205440587e721123ab48f893a5114e1e5403f8c3d11de0d042988061178e230c5588a210a664e5203fcbc721123ab445388f9287e22ac34281c923061f8c03f834107ba231455889871e0b2bdc56c8ba516dd3bee5d28ad89d5b0eac1cc91829ae312646b884928ae313542b84eab84422ea2754c6c71bb93a2e5e38e79968a2e0456c8af716260e14038947a823b04740074e4b9bee490c1a04e3781022c4a6f8c6b11d4d37263f3927e88ab18cc22a95349b6b069434187629aeb19a46ba4db39112230c30d87869ae30b14ac34d3786f62a8454c801718322fc46ab94d71c2a028c444888b2476444c692cfbf125d342e09881390e710d3644584f90c0e28ac53087e118ae19346a487a90e22013c1a682bb1e3d33c63bb912a998b02d41d28021292e5014b314c5d91de42ca5e8c0870dc618e2587c60d161d030e04483b1004254c40618101256a138c91b8c5d068504060808e92818760dc1d8867f1d5205b45e890550185324e04496f2991f02d47a44c878cfe22aa3e6c3050eda0db43e64c6f84160db486e4c63a4aa0cda617c69f0d3a04a424f8bf8859b0b340794c09883e0d025f5c30521ed2f961fa830517b504061d88673277a04043ae8ea897b734941974bb5a8e237125d1c6b31b692be646b8af8972f27b44f9898f125623fc0148c350e1218548b54b538f7e2f04589874915ed2bae07988ab116648e451887ad2c8218d43588bbb178e2dbc5d48bc10fd6177c63290e895c3022492d40b7816e593468a445f96de2eec3ba80f30c3222cc5e3864f003e2bac5d9845f028e3cc459b8d9f15c25ac222fcb6f01e6193c00f8aeb17662b645dd87750c322cb45ad88b3178e2bdcb5e845f1b3e22a44758ae120de4852575c0f30c9e2b6430c8b2d16b622cc7c28af72d7a117c3d68d9f11552b86079864f003e2b645b78619165a2d6c6328bc115c2)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2544549195116a0da439680c516562f1c5ad8b6f15ee2e541fa81fd05ca26dc4dd89b9086a10cc67e8c1913ba3ad40b5846b125604bc9f54b2b962e2b7459596d511722c928cad183116232aa8c5c6c312451ab63568feea2f720f490d4f79806254343b0859b0c6921664b991f5150612dc7bc8858a2df18349e0516d8ff64fca8b0c19d00813e0e26384f91a2a146c42987869f0319ac86d4ab99eee2ecc57b8bbb165a41acb718665073e3e0ca4f8ad917222dbc27c8ab9162608ac1c28a5314ba311c4d987a9149e07fcaa18b4495732cb4bdc8f832386527c7bb88ed073e5c74b71866516de2e4427c906b117e0484222844d05923e041a18ab903fe314473580c1001d2ae627c964d1a2504865c8839f23ca333455c81ff043a070404a8feb246a04846f34fad99ee32ec3c388c3096e3eb28a4c7b90cf622aa7c1cb2d1edf19fc1d296e311563dbc3dd80211f062c4c5ad8ffb1766482457b51478c1a1c4404e864aa2671b346604fd7803644fc2fc86831fae152c257807b2d7603f288fc71b2b91447638e94a8a237172c42742bb8f520aec3d250fb872e48da87cd3cd118d43de6d18623061e0c4451188ff14064c42879c02d0bee16848fc41718b9205c47e850e98cca0e941cc8e34a1bb19944558d2f074a38d2866c0932b2102363dd8b0d2f460232783c6651e0d42267838e349cff01f407e4d0b8ce2006cbf48e7f0332413c80a8040879b1c1435b8a9b15322a8c65d8d57149a231c14889c30c1a192c6858739138e1a7c0ab804f123e0f34ae7507b91e20bec83cc5f929d93f063618fc0a0eb46aca864869833a23c443485f72f75417e30384c72641415e7bd8747073632b4a2a80bd2dae010428484d719b5412e43f8fd9109d40ae3748c38a04b1af41ae45fb85f25432177c30f05dd17ae2ce85fa88df30f423785eaa0331a0c9c24fab99160d3202ec05d11793e4ead597289f07022433f905b2a6223ac92d4f8183ee509462880c10cca03cc45e42c991da00bc20982f92caa38ac0f397ad267e470c02c427791e230f4249849103460be40184173861a0dec94e405d880a330c1c984451a220d7c02e83db0592071413b8d3e80bb01740b9800880bb01740b981229ec30bdca764df98e6e1ce42c48df898b320ec429914918b127ae02589ea9e9f131c44493e11bb607640ed81d3216a246448f858f0b1218ac2918071002932f64498cbd28213d0e3368bd288bb11742764f3b8eda33dc65d89c719be0c844624cd7834a23c466b4f0b8d0a5ef276bcbdb1d1707241de4e738f3233440f981eb1e1534d669a8e869cd70e641af8c5102f253fa662c673198936660e48d529ad71ecc68f430384de0a9c0e382c30605313e3d68c4e9abb5b5c7a44d17ab96347a669c67f28c1332e35b87051cd64cc25ebc76d19ee389498e8bd6983b13e430689ff1456193462b809d12712f5e67b8cfd0a9e4c948eb8bf8976b042448544418e0a1af42208ce297371a1cb2e4b93871628844c392bf20561894995806f12452e3e45b8aea970b3b7c60c885b0a263a825c1c5fd007a16fcbb5461f83a6187c8f34b73834a0e7424b4b718bbe38c442e93ef056224aa3ffc4c70ffe0b8c7da8a811c5d20bea428ee50432440a406c2fb0bf21ef47ae8887101a20644108cf5105e4d940d185cd219a56bc24a4b63a0d62f625b0c6d100de371a1f8c7ff07e2076c8fe435d99160d7496a41ad874219c40d64b59861601ac199461f9112223430f4b4fa47a33425a6c79919a207cc04586390dea54d445e4b4b8cc654225a3c19d0ecd2c4633e9508960f419c3758087224e331caca97d300f9024604896e8960b19e431c912700f92c0e2fe85bd0e36195a37cc76d0df12bfe7b086248aef009c2bb4935811e24d2565c76d19a51ff603787fc8adb49c42b64ac9b03e2d12516c3751b312536445923a922f1db4b9f490d8eda499a424c37f121906ae1b581aa82370d247c940838eea332a007c083001d045e08d800e8123045c007407980f2003a03ec07d001d01ee03d800e8087010c007400b80160242091c00b0245002600481228183002406046498716498a2eec38b24a116a65638acb25ae2b5a2c1d3f725ad14b628386710cb9147635992c0848f1bb49208145048d143604386ed1ad513de00d8bd682271c4405190d4814b22dc91e81271026202c3f387cb00fe0204784850d014a2f1c3da811320f62a14589845303921e6c25b8b9d17022d6c35e8f8088a72e745968b8116b61af4182836b1769044e089868114e649745898b81173a2cb45c88ad916b60c14c0c41138f6a044cba388ef17022b6422984f70d7a230c5898ab11442582227bcb05169a0fd45f383810a5a2ac2089c1131701114e5c18ac927a201c458141139ec62e745c886bd16262cb45b78ad92c1213e450e8d571be902964248bc10a6202945bf8b7316922dd45b888c30e0a2ad45168a4d085239a456340a590922f042988f630f6a029408988c315622acc65d8a21135a3b7c27b80c508522d2c31184b70f3607242c1851d17262c1c5b1948f07ea0d34229451d8e1a1c14385851d16c1160e5c18b8516be1c24383851da81e4dc471744f79ec6189460e8b131bba2b245898ddd0e0a2b2a089cb9b174e1c145c740a590922f0429880a511862c4448b8ba7171e2d642149258814b) (ReplayFast.packedGroup 6 0x282a5f5cb9117762ecc5e087e91f5e2faa553c8e117762f047d78aa7196e2e443c88bb30fd245cc5f54aa791c218645dd8bc11f5e465c5d987e9239a2e4455387bf17d753545b74aa797762ecc3b78bc10fd22bdc8ce8b2d154e2fac340926f162546765dd8bb30ede287c86d8681233a57cc03093aea39b19ac9388f8111522c4c59683b5060a290a8cbc7910f6a2e449388f812c2946563ba8d4b1d122e447c08b2ca2e71dbc539868115ee589c4578b13073e2fac596516397762f043f586191c02230a481c1e11702240c4b94e018d7a38028a8d185291628aa70cc38b0026064c2ef8957140a293406b90bf1de6018470c514b874a321a4f8cb911bce40744f8502b97225a3c59649e380e2278a170c2e1100638ba165ccf719160b2c3c54daf91c2470c33b8b5b1a0a22d45898daf1689336666c8c05089a5eb2553c8b5154d3f4633b926e95c30ec433f953115c13ebe6328bc09ac72f1c44a8a9b197633dc5a2916d0ff6358c462946f165a0f745898cdf16b63e560e496529ac7225454c8bf1153632ec67b8bdd0fae1fec462946f07de0c3466f883b0eda50d460089232c0a25ecbfd4adba8562a8244ec6650cde22fcb0b44cf973a19cc56c8bc10cca19bc339866b1a2e358c5b78d6f096e177c5c08eaf0a66130c263812b0e06133c5248ab10e7a576c46388c303020e7c1ee87e70f3a1e5c44e8d70899f2bdc00986651702177c3398a21130e280484192d50a422c4c03084ef0732524cacd83430392197c6a996d716b612d42b684152d7104ae7438a49148e28845008cbb1386231c4618ecb05220f7434f869d0256127c26785df21064b54030959b15b600a40098a0f0a4216c42ad4ebf80c233ea6b7cb810c0e188c5118a0315b22bdc8b98bc09acf576c5b74d638cd62ea268bc6650cd6072c7d74cfb87ba566a1fdc69b07b10f1e1fd83c723f514d6ad580412bca086429a4c05882e35c419f473f99763afa0b4c665117e1cfc0b491272dca18e239fc73f09c23d2239fc6650cb218d454985790e7e1bf401785a5180915e633287b31c6905a60b4863b152650ccb72416989b65b5c0b487b5117e46520b4c4db2dae4ae42718579117e23e426d86b12a1a1bb439f816923c532461a181f323a60d02624c85510ba0a1c1588920894701dc0009162819313c425191d90192147a61bc70f0e2224ba5c7c4e10f6619ec2a585470b7a345a595c6c7192128d61cc8d2f171e1f124ebc1c918e926467a9841d1321266eac58d632b1126467a981f3109a0d1246cc4db0f3921367a981f30dea331c319879c8ebb00bc41194a083d307a421188bd247a0c0a0b4c4ef2dae05a45e38b5b16262f046e2875d15625bb45dd475da47a22e45a284232e82266c68c825d03921f9415385cb18910c06075866b04460c043ae87430dd21bb461b91e32362450c31d475d844603ac9cd92410eba12bc273802d29065b947a4475d81d6088c920939b018e0c0447088ef0cd6264432d85fd0e361c74016802b0082545441884e7001a07ec3ae88ab07462c4c3afcbc716b62ecc5e088d915ed1d76030801f113e1f14a5b821904a22c4c56c8b451f2a0b1c3f29697178e5f9c5ad430181d619ac18089910cb61c743ae82c52a2a40aa3aec66b2db2243a2fed43329065c5a236c0eb0cd64e6c92094fb0ed657dc58143018cd622a448785fd08da0c022fec66b22a10c060758ef50cd6088c0758e34844719ac111890f2dc222a2162c66b1322196c38e824daa2a3704273863a844719acc0180eb003e088c4c8865b0e361c743a195c300824904a8a83991a5e1f1410c9597058a09440f681e30062135cb6b422391c219ac93782231a5e32248c188b90cd634bc4708c8924de5af20fec1fd1781088e33580eb003e227c12695c30c7618d4a868223223a1f14b9385350432085cb784223ab221ba4a81866b2a1a238444f926f003e545c01e803b0f8a2b64285977103da00345a2822304a20b5c2fe884d0602275c3f245fd965a5a5c5e38b5b06ea4bd2126c0eb229612bc374859b297619acc01926f186e093492f40eb8cd606846b383b121c203ac9de905501121d743a186e929b6452c8f140eb834219ac6b388e118ba17f4175802101d6460c1d880b5199a5214a4a963681d719ac1758d6711c20ec459580b501d517f607981a10cd6359c4708bc1170213965e38bb31d5e2e743b686bd1b7907f65e38b5b17662cb451a8af68343002c0d088e12f5106860058c5d1782068458984e50bfa2cb41828bc716b62ecc5b783f506d61fec0fe8be68bfb19ac88e8ee50e361d7a272cbc700163174589866b09ca17f4596911d1dca1c6c7e845fd968a2f041838b5b17662dbc8b6836b0ff607f63b68ab1150e295c3b880610f0e12dc96541a18342002c3e241a1ac422f1c335800b196e58844558a85178243640d083c5242506861b48bc1168a5d045e384e5034249e43fd8bb283432adc48a9098801719ac175800b150a588465b9194801719ac175802100162384477889f01d602d48ca40eb9ade1962005c66b05d6008445490b321ce07f467d86590cb61c6c696850b001a17f400581a101d61d1496591970f3a301415088dd2329465e3f38cc71069002e87380f90ed6053400586eb232b460c595c8b92d7917f62fe859f005e30120fecb1321662f0433582eb21ce)) (q (ReplayFast.packedGroup 6 0x2bdcb0a969d04160db46f38a69001638d44df81a99f523d22049c4831702017433b935d00ba120c5c086770eb22dbc5e08bc724de2d6c02f8bbb0fd63ebc57b96bd1cba1ab46978d0515062e4491c898701d63c14aca81c9117a1034719405d89062e045d480ef03522b6404987d310b224345b78bc115ee3ebc5dd8bc70fd638c45418e8317022c7c3ba8e891b3e2cb451a805d104924365dd8bc1178e1fac4868ba890b3120c5c080ef0352024c3e98b6f0efe2b645dd8bc1178e1fac5d48faf16261cc47e188c30d9600a44f9885915ee24363da8af92a6521662ef80131c625d7c7e247d3af8228c447c83b5003a2e3a049c1a915b22eec5e0848301de2f1c3f58ba917023ebc5d9882719c6373c5ce86b10d9a1b2c0a38af710b22dbc33d8635096e024c7f88a5319ee29ac5408c2b185a463cbb988551cba249c01485d716b6265c5078559000a30d41e287d3075622aa42cc7eb104a38c45418a8114ae3b4c58983ab20dd06a65dd8bc1090603bc5e387eb17522e047d781a915ee21645b78e311506295c4868bb31b9e3b4c3588b89162524367d78bc1090603bc5e38bbb0fd606a457b890d076e0ec45ad92f7162524362418b810cfe2eec5e080ef178e2ea45758f9f1739216624180ef17022164be087b3305e23e242cc483170219fc5dd8bc101de2f1c5d48bb3104e338c6e78b9d0d622e2431a8ae9012660920d4c48301de2f1c5d48b8117820ee40d48a311766051c6718b9c83532eec3ba8bc10fd62dbc58f8f4517222a047d69469176503be5c08bbb1f5e22cc3ba81a901de294457b40ef97761dd44598faf01de2e446f3901d10b23b3c5b74859844a19fc5dd8faf144a14445e0877516b60b9442c8bb32cee3a2c61348598cfe1fa4903890d16262cb416c8d0481df19fc3ba8bc12d9e2d6c42c8a5f01de2ecc3f4920716260b6474940ef8f66138465a80ef2595297e5ad8bc115c22c4c5c795d490b32d6c112867f17522dbc0108a5f165a323c8568ea31526491a0d4cbbb0eea22cc5d48b8117823ebc56c8a5115ee06a442c8d9f14ca2dbc41295eb0af129965c08faf178222cc5dd877515b2294457b81a910b2367c00e8a65162615e45c795d516b529965e08af717522eec7d788b52bd62d6c655838b032634bc3d98bb30fd2215c7768a8307ba295c78a8e3290b33ebc5e088b317761dd456c8a51003a2bdc5ce8ba9171a1c143068b6f0cf629fc58988b52bd62d147d78ad917522f045dd877514ca13bc5ad8a950716064c69787b317661fa442b8eed10b22a041e58bee94ff2f0457b8bbb1f5e2e3c5d987e91b363a52528c29711ae2dbc5c88de7203a3b3a0d4c2d715b222cc5ce8ba917022eec5e0822505ca2d6c0d48579171a18345b7867b144b5b44512457995b22c4c1c288e317022e446cf890f2da22cb4b4e8a6114d21f344df8bb3172a5f042bc80951e9126c604e809917c106a647183ab082e124424c816f26aa06a2412cb5b25a6386454444839776120c41289b111a22942512cb2d17762f045128af691a3186429988d1052e2d645d98a7f17762f043f48af71f5e2d6c4899207162622d41228b4496b3234414b8af70c322ea41ad853317822d645c887911226527456c93b304852d6614b8ba90c3219bc53f8b5b122634bca4e8b1315b24a946ee8703144e256473d9316922722d4af048d197761dd430c853317522f047d78b6f1226421406f8af714fe2d6c4688a5f165929fe4718cb318e25852528cba917824f2c5e349b189062ea45dd8bc1279628fa412c61901e62eec241856d17662f043f48ba90c323ebc299923f178e26c457b8825165a2896b7a8242936318642b687bf1225209630c8ba906b614cc5ce8bb30ede2f043f48ba316de209458988b507322d1412288e317363362122c39915ee2ea41ad8533173a1dbc5e087e916b639745418a7f14ae40ec3c48703203a07241229480904b2bdc5d98e9514b633dc64b8a811bba2b645cd97b316b515b65d4861917821ed43d9961701e62bdc5b7853306b63bfc2ef856d1626585446888e321660e7c56c8013070a37740388a23144e2bfc50189b30302148c8028d710c0212dc412879c91a32ea41ad8b6f15ee2f045ad8cc5136115b63d980f31dfe2ea41ad853316de1ed457b961717762f0445a8b452dea2cb42b68b5b11a226c62ee8ad88adb1ed42b695ea890718645dd8bc11f5e458c51f8bc7173a14cc4708aa716b6289424188b50f6a1ecc57b95e116de1dd41728a1f15b22e2c57b8ad900260e2c1728b451626282c1ef80712c5a4d8c5c889af136219ac76f8c9712ae216c31280d70ba21ac40c0876a89072a9c30c8bbb17823ebc5d987e90ede2fac589848316de278c56c8a1f165a0c1452844839f5e2f045538beb16262eec3f48b5b0f7e2bdcb0a8e9506fe076450f8a5314ba2b6453589b300e24ec45ac85570aa2120a5f5cbbb116a2fac5b787bf0e6632aa5f5c8b5168a1dbc86284c714a6296c5358c97185a4ec4311825f04c616042ab86bf269d2e2e1cc8d05290219ac0e48b91290e30946a54a258c3214cc5ce93372c422fac45a8b45154e4cdcb108b9116de2d6c4708bbb1782229c785836915b245cc5128b2d2e821dd49e04a2595b23a04ba38b1315ee0f7c5128931263e0b949b186bf0d7612e44d7912b171545ce5a2830d2a7e) (ReplayFast.packedGroup 6 0x2ecc0058c712d9e3e042b6857881df05a40058069162601745588a5717762f045d987710fd2431442c80ee82d3002c02e8ab11d062eec5e080df1139002e02e8ab11d062eec5e0800b17223fbc1228069162601745588a5717762f045b7816914e623bc57b91191da62eca0b4cb6f02d2002c5c882450e5a01a45898bc700ba2adc48a8ab1137226b45dd8bc116b60fd43148ad9038e2bdc3af82e506fe59dca4e846b1d6a0c14961812f120625aa0e3c2450d02002c0b481e100d22c4c5dd805d15623db43ba840c82d3002c5c8824500d22c4c5e38bbb17821fac02e8ab1135a295c33b816916de071c5ad83f504c23db4596830513560dac54381c900c248441de8e4f0ede2eca130cbc7178219dc21481c794e623bc57b8749114905a60058b9100ba2ac4741982d1775002e034800b048a2eec02e8ab114ae26b413081a115b22c4c7d78e8316de0c0423b8b5b07022f1c1fa866b17821fac5598a6f137238d49f68f49141a097404a87b515fa49740b48b2d03ca071c1828f8c88ef23bc7f6919515ed09865e3826116a632da130cbc116262f1c23b8ad90cd61fac5ad83f5070209847b68b2d1d6a26ac03081c90c760ef425b92e1176509865ad8bc704c22f0223bd1a32c3210a65ad8261adaa2bda005c2450cd62eec5e08bc70fd601a4589805d1562295c0798b9d00162dbc130842917660bac6b997092d7910a63358bc11da6519c57b426197822f1c3f58b131442295c56c826117663b4c57b8a7316b60fd4314426197022f1c35e8b13223250fc6b9826111de0eea005c0f3173a2e045898a210a221dc4005930115b109165dd8bc1178e01745598edf175209147a28b6e848b01a4589805d15562eec1228af70f7e10a457c956501262cb45d98147060a1dbc6f38a8a8853091457b8ba900d22c4c02e8ab114422e047558261028e2e7484188da881b596459642618f7e10a4b048f7111425caa122c06916262eec5e0805d15623a0c5108a571da62ecc0498eab17022ea45e3824516b623e4987910115b109165e087eb0faa5a745964093af821f4cb8488f880d30174555899d156629bc76f8ab114ae2eec5e08faf01262bdc2068bb30fd230b49d88245178e120c9ed8ff50392073c0eb849f0afe3fac5a2826108ee2ea43ac977310aa175c034861918662e5c8fb406997522f1c3b787e917023aac03480f3173a14cc384903a88ef3f4493786811d5d09165dd840d17661dbc5e087e901262bdc02e8ab11372295c45a8b45048a23848df8ad908ee2dbc8628b81060236bc7e88b911cea2cb223bc245116a024c39986810d59091645a8b451f5e2eec02e8ab314de2f042068bb3185a097c4598b9d2762155c2a882630216024c3b787e9155626745d480ef17461acc30c8b6f2366407433795eb048a244a206c09315ee01745598edf15623a0c5dd8bc11f5e10345b7847711a224345d4856d2f8a4b4a486c4770c323ebc5dd805d15623a0c5598edf01262bdc2068b6f11a222cc29989871782238455391bf16b6244c56c83991b325202468cbc1178e1fac24191950eb31d645e044779782024c57b840d16de01745598edf17763ebc5c08477178e1fac2418fd10eb338c45d44483978239745ad44779702017c0778cc70cee238437590672d5e22a2206d115081a186433d875901de1f4a206d11515b21ecc0498af700ba2ad45268ab11d062eec5e08b8101e65a745968d2f0cde1a045c88ba904463aac80e89e481270ebc0498483081a28c4079440d81264d7424188b3177601745588e8308ee10345c88bc1147e1fac58f8ba889072eec02e8ab11d06024c9ae84770f6a088c241447797821a043358476913b3fbc5c8448397822e74049935d00ba2ad45268ba9147610345c88e55165e2dba206c89d178d024e1d7805d1562295c5dd8bc11f5e2ecc0a387e9173a024c7b88b6f218a2e0446b8301178e58d45d44093828e2e745dd805d17822ecc5588e830125088e46880ee81272e447f78b6f19c25f2c14b96190d022e045e38ad908822ea202ec90d012610345e38bbb17661dbc2418b8100ba19dc7d7926f13e65f2c1d78b6f044641bc5c88a611a9127ce2068bc716b62f040498bbb1f620fdc5d987e9118604e4486876f00ba1cb42418faf15ee5ecc5418a8114ae29b483793db286a30ac1cc81cf123e453c2ab8699165a23fc1888972921b024c2068bc717762ecc5e084831702017433b8b132d322d6c8e188ef165a243456c836f11520ed457b955d1d392436049840d104e120c5c0805d0cee2c4c5e38bc117765a645ad88ef114a43348e18b2d060a2ecc3b78faf18ba2e446f38a43195e1efc5b7440d97762f040498bb30fd2120c5c0805d081a2c4c42cc67711c21bac45488b506d245cc5a290670c6a018425b8ff114ba26cc198833307be07645ad83b515ed10362418b8100ba19dc4708d0524de22d45e088a9075e32aa049c4831702017433b809311c222d4be0840d2d22341400f8f850d5b49bcaf0440d89062e0402e809311c25f043758677114a103450f96d120ce18d43c784e311ba052c5c191f8881b120c5c0805d0cee024c47088a50f6a2bdc45a8a0b2f822dbc5dd8bc1165a5784b4e8a67234625dc56c97bf0af1024e2418b8100ba19dc5dd8bc1178e024c589969916b6470c4778b2d2232229418292390f6a))) (q (q (ReplayFast.packedGroup 6 0x99c0f488ef03fa2ecc428800b0f3222c48c183bd0846282c5a2889f178e2d6c58983f515ee0dfc0838b6f06065654a868639010e448456c89af19fa004c48889db1cde47b483e43bd84ce07a44778b5b10a2002c0fe8bb31162041c5b78af70b0607ac3cc889f2b060cfc03083dd02960ef404488b92b2a2b648c1826f00260e2c75681ff1cde262c488895713be4264215915319990ef6006919911725a92133c1e903fa2ecc2138583077a03cc13343bd80be39ccaca889f03e632443ce84db001d099e5ce8851001622c42138af703d223bc5ad82e5178e041c5b78b810a661af41de889f04ce2b64009838b11722d148c194f32902500c558426783d223bc428800b11622f1c0838b6f01d6099c5c884f9267e02543268a2b191632ec9dd862d99f6231a1decb810b0607a44778851001607f45d988b1020e2dbc57b8d2f0f2e1e6425b81c9077a03ac13343bd877a3bea2c1c851001607f40408bb2884f214400581fd17660204428800b03fa2ecc45881e915ee23bc5ad82e516260dfc213858311722f1c4778b5b16260fd4505862d0f325a1444f8b9d0e6637147ac97188e671ac435e8b8109b601f431c462d83921e4c6818a852e81160e42881fd1766002c4588bc703d223bc5ad8b1307ea2bdc1bf82e5213a1e7444f81c911722d145059183182a340c4c2842b2e9208ca213c851001607f45d988b1178e07a44778b5b16262bdc1bf810716de2b64213879d03922e944c28c150d59109e56c8851001622e4213456d970203cc03885831739109e428800b11622f1c0f488ef16b62c4c57b837f168a109c5c0807123be11de45b8b9c884f12dc57b810716de004c0f488ef10a2002c0fe8bb31162136c71b9239113e460c6ae933f1722379c04a84f9228a19320f4c851001607f45d988b1178e041c5b78af7084e19dc04081e9172213e423b90db21ce34144528b5b0c5a2b64589923907ea004c5ce88b9168a282c498856d096e147c4ff8cbb19fa421c5b58be71bde5d3a2b6c79d0c6a07243588d1888ef041c5b7842703d22e44428800b15ee2cb4105842915b2030c589836d0ada11b6596846d16dd10a65968b9108522224446929e88db19dc828926f15b226f458941e983fa2ecc213867710a2002c4588bc7020e2bdc07588a906d207a45968579041649c441c8b131c6a0c147a488b9012a54545a2835524820fac39f89b683d3243c91c8677115222c486d90e91a0a22e488e84db09c63574236824703d25432213c851001622c45e38b81084e2b6423b866b01e62e7429986bd0e66436c6828b5b0eae2c4a399c4770cd603cc5ce88a906d221440058b81084e2b644588bc70af249c458992990d5b22e45a2457995ee2cb410588a906d22144005856d96b60b946754477820e109c428800b03fa2ecc45881e108ee120e5ad96b715b22bdc0f08b9116de2e045e380f309f22e7435e875716260e64a499481267e072404a8d531306193223bc1e11722041c5b78b81084e2b6457b8851001607f45d988b1178e11dc1cf80f309f22e7435e847b1626524c451933f29fe0254b72864d2b364c54515447b8d7a0e7c1c292991bbe2d1450e8d111aae3c6223bc1e1020e2dbc2138ad915ee10a65c88b2d013e13e41058df5246a28cc44589bf2055109e428800b1162041c34280eb21ce40f4133cb81178e03cc5ce86bd16de2e4427c8b2d03c22bdc5ad82670762109c21489b7191632ec9dd8eba8853222c1b9820b129a302c21a8433125e30dc41d8f16884f385458e8a6084cf2cb457b8b5b06e621445c08bc701e62e7435e81e117222c4c41a852b1b8a200440180731562248c4dc894d081907f6428800b1f4e041c5b787fb0efe099c2138b8103fa2e44700945e83fb214408380eb0cd6041c5a288bf10a239e4938842903f9109e33b8267168a041c42888bf0efe109c3af81fd162610a63e28d2e884f19dc1338b450efe21440838af724de436c90b8b1308f62a3a133c851044722e400541f5833a5eea083c1f5044623ac47088ef15ee1cb42888bb3178e2d6c5e0800b0f9622e417287fb0eda2d141f293f31eb63dcc5588ab3155620ec52b8edf1382337c2a7878710ba073c2c285e1142628544c7892b1802099c218810707ad098637491f88447088c58993350f72002c45886811a0a22e49379182844707d499a87b902d24cd43dc800b0d0222c486d8b2d178207d45d98af7178e109c11141f58f664cd43d9868115ee238447788eb178e2d6c5e0800b05ca02043cb8d6b0f3212dc0798b8103922e7429986bd04c22cb41b9820b03e90ef6aeb898484c31ecc697949d16262b641fa88171b89088e5e3831900163a7404087b32232347c3cc88ef01e6072422941c7978e068604788b1001505a600588b10ebd03be3438c4f2c162d6c0779115162503be5d4808f06d60fd4077966b0dee13840e4822117b503be1fa8ba9011e2eec02e8221249d017602e86b122f901761fa836b1dad002e5e08bbb00ba2ac452b80691626002c45980ef16de0a5c57b8ed317661ecc99b822281df2eec02e8ab100d22c4c5e080ef15ee14440058ab31dbe3a0c4d68faf1fde5a745c88b2d02d22d6c9698ba911c222d433581a1168a282c88e8ad907be370c5c086eb08d905a60778af7178201745588e8317765a745968fef1722295c0348b131da6) (ReplayFast.packedGroup 6 0xe7c1c2807101a618ac04a8a211a222ac475e8b44858b02a41cf810701d63aac5c08ba916de03cc5ce85331ade188c89d8a231766520460789d68387322c65d862b00c201c43168b128153041c5c080eb17522dbc56c864115ee2d6c0e1808f178e3aac162834906062ecc757817b01510c0e0758af707162ea40c98b8116de004c3d6817b12a207a406b809500e22c4c1cc9231267d0b1608380eb15ee070c0478eab178e2b645ad838b1752064c5c08b6f00262cb40798b9d0a66418c57f806511722eec3ba82c50972130c1818cbb151a4b5c18783f70c850c0e5238a611de2144c70a42c58eea004c3118da3143a289c645830f188e25645238e15241e57fc37d41c395b22d6c5b78bc1001622c45d48eab0bb902a61c58193002625444c289db13fe291c88781e901ae57fc28f90bf0e72011405485b50bb2251c4a58c01124a4cac15c93f082f7023c5e38b81191632ec9878b1301e62e7496b8ebf25a9041e57b8b6f15b2004c0758ba90cca041c0bd865b23c6025438181c316b6064c1c581e912a225544a98cfd14062924154808f178e428c39c86b114761b349cd8c39096e018498884eb0f5a34bc58983f5066e54ac89542a9975234ec5e041c3a3c6199432d80bd0c3231ac1cf96e311c632d45e380eb17522dbc5e085df00161c0c3208af70f8a0204c1088b90e6e2d14524918d14022c4c85f8a35096e1c9c392879d007e17140e1417b820e199430c8af716de2b6400980eb17521904277817b096e3d2404a851f13fe281c65d895903d22d6c635839f2dc6238c65a800b178e1f1445c982109c61e4c5a29655049b3af458941e983260e2c06a417b8cca18ec030939b0d62041c57b8b6f15b2004c0758ba921ba43a471a817b17661f1404782c5178e2d6c0c9838b01ae254465d906f13121ab45dd417b8cca43a45b78af721ba4e6c3588a930c7613bc00980eb17521eb4426957d1782002c51a8bc70062177c0408b9d0af614843ce8a03140207ac5258a8311464cfc743873d05c219543848707031e3004b6e82a917bd041e3328ad916de2bdc5968379020e05ec277820b03d22a4c0fe87ad208d07f657b801301d62ea45e0800b0bbe0204290879d140e072469441e982f607a408384e309b605ec2778af715b22cb41bc866501d64e5c0fe808f2e022f1c45288ab11da0eec02f8a63261107f69cb86b1096e19945b78ad90026002c45c88b10a3e2d145e389ff140632ec5258ebd1ace2c4c1d58c9082f7041c33280eb17522dbc56c8af723c6196c381817b2a2a30e431d86b1096e07f45e085df1a6a42fa0fec6650cb6478c0bd95150c76138c61c8dc115ee2b64596837901d6023cb808bc7114a22ac47683bb20c6017c9d484552611041e332810703fa478c32d817b2a2a506a0fec10715ee2ecc56c8b2d06f219945b7801301d62ea427781fd273618ec37986df00c22f1c5ce824d17820b145ad819301ae50ac4aa42c58cca4222126c5df1e06338a0fec5a103d33bd461c410783d2041c3589143273507a633291e30cb605ec126410795ee2b645b7801301d62ea427781071782177c290903f13f9041e2778af717662cb4332810716263ac43e68a60820f023c5e38bb315ee2b64596837901d63c1c758906314c232ec45c8dcf177503ae57b810716de03ac5e0808f11d62f1c0f4867703fa341459680c315b210a47838c4f16b6600c5d9876d04c20b142778eb1183629845a288b91ff63eb2130c5f704c107f60838b6f15ee03ac5e081e9011e2f1c4758b131d4a1eb45d981d903fa2e4427c830315b2439c596846d1d622d6c5308cfd291d0c0e5e08b9109f23a943d68bb30eda07640478bc70e5a004c214838523862d6c1fa8303096e56445ce83c3065e0c245eb8a6107790f0e27c89af19fa30641dec2bb18390c0e67c8c7483fb2bdc58980eb178207a475287ad176607640478bc70cee23ac0838b6f11520da40fe8ad91c6a004c25b8d0f18ea082c52e8c0f165a26cc55991c3149e2d6c5a283f511720cdc7fd8061078623220fec1e901d62f0475287ad17661db457b81d9020e2dbc33b808f178e23ac82890e716b62cb41fa87cd190a26145308c6f0a2a3ac20f4c1fd162603cc29980eb178207a4475810715ee313c5d98eaf2be607643b68c7514a6439c133ce77165907f65c080eb1782023c5e380f3173a1af429981e911d6041c5b78af71a0a2cb40fe8e9324e2313c69c8ad916b62ecc75780130eda36dc3fe90f7100a461a0fec0eb178223ac0f48d051702023c5e380f3173a1af4299810716de2bdc5c8842909f22b6458487ad1d5e3a3c75841e9970203ac5e0808f178e23ac0838b6f0e5a2bdc33586851722078456c80f308522e7435e81e916263a041cc87ad29022ecc75781c924ad07a65e0808f178e1af427c801308f6377c5ad8a1d191660646238c1d11160aea075c10710a2002c0fe8bb3116207a447780eb0cd619dc34281e1090503ae428800b11720ef45058851001622c45a2830317022f1c0f488ef16b62c4c1fa8af706fe099c0d7810701e62e7429986bd25ae1cd442497191a322ac4075842f086201ac03981d51442356c5c88c5722190c0e428800b03fa2ecc4588bc703d223bc5ad83bd16260fd457b837f04ce0b9404083030392070445c8a0b230638dc681889f1dc50c0e428800b1172)) (q (ReplayFast.packedGroup 6 0x2540618b9d261628ac65d80fd288e016207ecb9d175219eca4f95eb1782338c5e340c3813a03cca4f80c1916e002a054c3ab089a02a4a7f80c081530eac1b1933f288e070433d8e3308e633fa04ec0eb15ee2dbc05480c315b2027458980fd075605c45d9876d085204144fe8c471c5a07fc62891e51cd61134060c0c12e3d041604e8b1315ee2dbc07580a9018603f40b88ad908522ea41d581c330520d245d9876d172213e40098f330a42147c5e085d1096e023c47681052f722f1cb8e8121157256ac2268fc7108a11bc164959b006218bc2b185a683872ecc3b68b6f17222e040f08eaf02560b2c515417195b22dbc5d48b91085244ec5e0800b171a11da07ec09d1626030c56c80eb17522dbc0548b9116b6064c0d08bc701fa332c5ce80f300be22dc03487ad023f20a466840fd81d602a404e8b1303422bdc5e380c315b22d6c5d4819316de2e446658429173a22dc40740d596de2e4427c8c471aae38b481b864c813b2bdc5b780c315b2004c0758ba901520c641c2809d17020784bdb807101aa2d6c0c9810715fd03560f08b8117222dbc5d48791178e05c4754409d95ee030c56c838516de004c07580a91722047c0058bbb011e2f1c04e8bb31ff607641158a5314b629745f88957131a26cc11c82d701fa23b455c809f060a303406a832f0856428204ec11f0016023c0618ad916de03ac0548b91013a070c3f380fd22760b1207ecbc715ee0e1418c801317522d6c0c983f517ce2ac455a8ab712a6293448a91372b7e2844157801101f9027608f800b011e2f1c5dd8af701862b641c28b6f002603ac5d480a9172226144c589111976255c52689df058a44ec5ad819307ea2f9c0f48fc3226e56fc50887f70ff20274157892c8387047c57b80c315b22dbc05481c314d2281c00587ad1776004c5c884f91a9610a4290851f106644ec2e884b716b6220479382d73015070e08f800b011e2f1c57b80c315b20e1418c8b6f002603ac5d480a91722256448a82c522762d6c0c983f5038656fc50882af0022456407e42c595ee030c56c80a917222dbc4de8b2c838727f4623811f122a2564005808f178e2eec18c8af716de030c56c801301d62ea40548b910852352ca688011227620fc07e8b5a823f0c640e14105adc610a207ec3f503d23f8c04e809f0885030e5b780eb15ee03f4596811f0cfe030c589836d05da023c5e3966f058a1dfc0828ab1084a2d6c1fa8e0905ff22e45dd42c581d603f4596811f01862c4c57b836d01520bb4047966f178e0c1433f8b6f17661eb46698b5b07ea0b145dd82ff0f3222ec0e48a3b17b50bfe596830506da2ea45c887e710522f9c0938bd115622ad45ce901d1bce26b44dc8d5b081a2934494909125861df48528e0285db002c162c0eb01fa047c0618fde846b2ea4111c10103ab2dbc5d481a9a60e2f020b8ca1d1aae04ae0798d8081fb03f408fcb81018a02a45b780eb1752047c8d08bc0823f02a45b780eb175204060478bc710a22e045c880f3173a4cc48128a2a81fb0084075914b01fa2b84080808f0f5a2f1c7ef8f6e820303ac07e905b001622c447c40fda0b623b48a587c520b623b4005867f074a03ac45c966f01bb022464840a9804202a433980fd1702037474d8ea302e2413a06ec021015203f45c08101162603745e3808f2d9e22d45ad8b4507be047a06ec021015203f45c0810116262bdc596836d0ce62dbc075801101ba2ecc9098bc103b21db43e68425130a29845ad8c6f1d620fd428a8c8481bb03ac01080a901fa2e04080966f15ee082c589836d0c8206a45ad812b0d6260849cd8c3901ba3d220d4cb81084a088a095c3050a5637140308ab1259626e40d440fd81522dbc0758af70c3206845e38eab02561dfc07e8b5b198a2cb4079853303aa2c4c74990e10f5a23e20eac3730a5637141fa830517b601cc55881cd03aa28844d68973281e1ddcad441fd83922f9207ec0eb015206840958bc70c322dbc0108ba915ee42cc47680f31782002c5ce8533010207f423e8b2d11722d1407e830d143a0b1454540fd8c322f1c75583b70ce603cc2998235216623b40058623277612dca6d80fd18761e740cf90610062159c2e042c58ef21ddc9e48a1d14462884623899d1dbe2ac40b582e1268e4a9c0858a090ab6539211ac1eb2b060cfc9dd83dd1a0d07f605490b311da002c0e1c0eb1fbd04ae57b8bb30c3203ac0d08eab178e2dbc05480f30eda2e742998f291e5a2c4c51083b11562231c1ee87f0820f03cc1ad40d39c0e188a054c1a1020e02a418c80eb01a62cb4182875315b22bdc1bc8ba901e604ac22b81c90dee0bb2054c0d30152041c5c080eb162603cc299812b07562dbca3f8bb32ed21db45a284050fe104ae08380f30a662e740698b2d01d63aac5c08ba916de2b640058d6f13ce12dc45c8b45061a002c57b8bc1165a0de400980eb17520bfc105879d03fa072427782351a42262c04a8a4d2a32197a069c10701d63aac5e380a917022ea45b78ad915ee0e7c06984b71d5e131c261913b1782002c0e18b1301e6524c5ce8533099e04ac45588b90e0647c4a4088a3267e195cbd696d7218e14242e080412b5630f48f282c3091d070e5e38ad906320e1403888b9168a282c1f5971881a7041c0758eab178e02a45c08af716de2b6400981c312a2034c1628b1281a7) (ReplayFast.packedGroup 6 0x2a2a077c5d7106e4bba075c8b5168a2d6c5e28b132eca225454d8cfd1bd622c45dd88b517522c4cb378bc52eca282c0758b81168a2d6c1ef8bc101de2ecc44a937f0ede453454d8aa3096e271c0308a4d235a49f4358863b1bce198c3338d6715b103be112877f11662e745dd83df18ca3634a978a9b154218543098cfd1dbe30643f7966125ce23f2075c225168a2d6c1ef8bc51782225c54d8aa119fa3b7c60c8deb066201ac07580ef11622eec632952f0fde42d4bc940ef83622ffc82640eb96b62d145e28897154a24548698a9b19fa43446f58cf707be2f041f881d317ee03ac36290bd123e23fc9348897154a24545508c19250645ec3d284fb21d903ae6458ec91f69030e39b85d718a61a7205cca3b2c8d0276098813501ad024e1268b44812317cc040c4df0a95017e740983b1a5d017605c809080a7017400588b100a602743d9805d001602043cc81c901d6017c57b8bc71d56024c58980c315b20e1468c86ac8187002c02f8bc70f661e640e4949d01e65c242294093813a014c02e800b0f6602043cb84df0f3203ac02f81f301e6024ca4e96b32862460a049c0eb013a014c02e800b00be2e043d980810f2e135426f879903e600c40f59243178e3aac25b8bc10a66188c5108ab1118e0f74b82959b11f203f433785788103014c02e80810015017e3d980931026347a02ec09d00a61ecc02e8b13018619ec2708a3100be4e84414854b1e4e17d454b40c381d60274029805d1626030c5ad808f17523aac07980ef293a0e6456c8e8d032640740bd8d8481df014c02e8b13013a4454075809d00a6017458980c316b603cc2998b9d011e3aac5c088510f6614445d48ad901fa3cac0778623096e437c438879681df2e040c98bc7191628845238ab10e721cf4a0988c72fea1c1c1fb942d1ef9030e3d98c5e80bb023c029809d01d601745ad86472276582cab4867b165a2b645c88b811d563c4c925405d811e2f1c029809d0a2203ac1fa805d1d563714558862915b259dc1828e0701dd01760478bc701862cb4182805c818728c427097c10cf61eccab3854b10e235aa029c0eb15ee014c58980c316b604840478fdf178e2ecc89292088243030c02981691625030e04e80c30cf6191c0058fa7013a014c58980c30cf6191c0058bc115ee2ecc0ec80eb1752041423b40c395ee2ecc0298b1301d602740e38ba901e60d6c5ce8b8103b2030c5ad810517820484b058369073e115a082c10519c504865c08ba901e60d6c0618b5b0a662e743b681d92c1622b456c866f070a2cac03890831e362e4480e830b1ab228745118a27144213242608f0109fe311c6ab8c0f122225649a5934c818707641bf83f51b8a48245ed8ab1100e0c2c18489ad18c64e42034c4411739014e0298b5b17661db404e80eb17522bdc0618b2d04160dcc090813b15b201a479c90632e8226e45e389dd011e555c5e0406982e203ac04e8bb30eda014c0618b2d15ee082c5ad8373024204ec00e88b5117201a445d8a3a80d32f1c3378bb30eda01a47fd91e10f723eb425b8a6117aa151a0b8c0eb013a2ecc3b6805301862cb457b820b16b60dcc090813b15b22ea45c080f30a660d6c5178b45116a2f1c5c98ab12a360bfa09dc66f16b60ec4749813b1b3a0b6445a8533038504860298b5b15ee030c596837304162ecc3b6809d01d6048409d8de702e222d40e1ca2f168905c61d886871b3904ee1d880f3152202246aa92368243014c06180eb01fa03cc09088bb238d048604e867b0186023caf640fd95b22e445968b5b175240746f38d271c1a2a52061c05316b62ecc3b6809d01d62ea41cc80c303422f1c09d8d9d17020784079835b0d0e2c7480e8ad9148e39a2061c39900a60274075866f03423672029c0c300a502a62ce854280a7014c57b80eb175202745d980a90cde57acab480fd003a2f0400588b7178e1fec3b68ba9173a28ec6718dbd299a2ac425b85331d0618d454987a90dfa13bc2ce8aae80a72bdc0758ba9013a2ecc054866f2bd655a407e8ad917822f1c3fd800b08b61db428880c300a6298465d8fad020e230a061c09d015219bcaf58bc72ad22f0467f8bb301d62ea457b81ff04162cb40618f4b173a38cc67181c9020b5f3455840538c822ecc3b68af70f524c342db883d116e2f1c3b68ba9173a28ec6718dbd15622ad424e8a570a02337c4fb89fb039e24044ea890b062a014c027831108760624384893681fb55a45e0866f2bd62f1c3fd83ab115619043b68511180e1fb416680fd170214cc1ad923f188e2a2c6de8ab10f524c342608a570b6e337c28081c9039e27dc7f58901062a2d12054cbb3013a03ac5d48af7172202a4b058bc1001622c45e380fd1aae04140ff820b165a030c628945b173904160758ba9013a2ecc3b680a92c16002c4588bc717821fec07e8105111a267462387cb17222bdc3d4930d09fe13f441e80c3173a407451d8ce3303a1a7c6de8ab10afe014c52b855b13f22ed450741059722533c5458b810c9e379a07ec7fb14a62aac9708f91096e2e74b6280f2815302740758bb315ee1db456c80a9165a0de410580fd0cf6527caf58bc100162f1c45b8b9117522e7480e900d19c503f65c8809f17520eac5c081e101e60d6c91a901d28c6322c4e38d872cbe10145a240a9972203ac5d483ab1766027405491e5199a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f1c5e28ba9172240746f38f01112628e452488030fd620041e68777018502a63319055214e18ec549801d001e00c428280a8841b03c45d98bc701de5a245e0880310022f145d48b811d5635dc5248a83156208344498a9b1542322c60c8289009a2e7429980b925aa1c243118135124630044f7917b05990a265c087e70f2e12dc16c8d68841b2ea45e08bc501de2e047558d7919162f1cb4480f11006200439b873910a606044498aa11dbe30641068b1305122b64b28892313de0b3431182d9916e14ca166c5112c52339a144ccbb191603ac0778bc72d1203c47558bb30fce23cc05583a9051212dc3cb879d009a35c4162c3dd01710a265c0962b0c4618ac338853300c203ec2b8824bab064182106ccbb063205a645c809282c332eca0840f1978a2ea45b78bc111262a8450185df01d623cc0778bc72d1203c425b85230a362a8c5268c191536270c67e88030fd6200422d816111822a7439e85b502b604c448f892312122824495897b12de065400988b7173a083427981df216223fc2ad920b0d4604441ff4161978e03bcb448bc511262a6c65d88b7017103c65d98bc7100620043f380f1052a28ea078cba9178a2dbc4498aa3149a2a845018911153632ec2ef8bb3178e116c54e873d0302056c46383dd0262248c48489ef12de06540b08b810f2e1e740e480f115ee004c80485210b6a237a0b0cbb30c323f143cb879d00262bdc078c24b2f8d03be0778a3b116e2eec0b08bb302d23aac35880f116de429c5c88a3b178e2ea436586b7178a2f0479f88930eea2a6c5508cbb14da306453887d92ce23a8450485b10ab1058651d8161178109364498c7b10b903c65d98eab02d21ac451d86350c7a2f1c5d486cb0d9a1b1c47980eb08b62f145e085df11262a6c5508cbb1dbe280c71787590562093401788c507ba0a244908923044a27bc7e2801315b203c40768600849b22dc5d9804d038f1e5c57a882c82d32f145e080ef14763aac2708b6f11262a8476f875902c322dc63240ef978e36e45e240eb978a2f045ad80eb01de2dbc0b081691766071c2708eab1af65fd20e3cbb3178e2f145d4889315362a8465d8edf1f222e740268be71626230c75591110f362d3c0f881c7177505a65e080eb01de05845e38bc5049a3ba45ad88931546255c54c8d5715423b7c54d8cbb178e2ea475581690d961b3436386b1096e2dbcb628ad9214e18f41c7819317220184a1e80d7124624744f7801909963c343979190849b4db45e2416996265d946f0416181de03ac5e38bc12d122f1c3fd880310022dbc5ad8bc502d222dc7558b81178e2d6c5ce85331126378c6b48a9b07ca0fe464589c3123e248c96a895b13de058424f84cc82d32f1c3fd8bb3100620043f38bc517521384b1e8d1f0f3a2bdc02681c911260e341728b9d14762a845518cc11dbe244452683f904663164104908b0bae40443848df881df03ac5ad8bc517822ea4288889315362a8c65d8a4d01de2ecc12687e7058a2c4c16696850f3a2e7451d80b9096e2a746b383dd02d2407456c8b8127c65772166cbc7100620045d48893154629345508a0312223b7c2ef8b5b03e207cc57b92d30a1e2b6416c82cd1d56316216ccbc7100620045d488931546293451d8c58859b0224a9a863d2bba12dc85c8b90858b2f144498a9b19fa32ec5e3838307ea02e48ff8bc511262a6c65d8bc707ea5a1405c424d978a03ac4498a9b19762f1c5ad963f01de2ecc5e28ba901d62f044498aa11dbe144455d8a9b19762f1c7c88b9d009a5f440778bb3178a2ea40758bc111262a8476f8511157607c454d8cbb178e3e445ce804d1c5e0b5c5518a4d15322fc45ad801f15b2095412d81931ace07fc1ca82a90d9a1b2c59693ef26e205940b3940a81df2ea45e280eb1782224c54d8cbb178e14443bf8b5b15423b7c3fd8e2f05c65f9475784c5096e2a8c526895717ce23147748b1308c204e423186b1123e0aa44f0863d16e24154030816501a22b62075c8fb178a2f045d488b501d603bc5b7824d0efe0b145c08eaf02d2466a162cba9178a03bc5b78bc111f622d4075824d11262a8c5268aa11dbe2a6c67b877f116622c45ce8bbb2d7e1fa4a1c84c51576072416282c9a8ee2b62162cb5b17822dbc5d48e2f05c6064c6b382a90d721c245b8891e849b2d145ad8bb3116222cc5dd8b9d049a31941648b8113220b1431e8ad9011620946638efd15ed0b263ba86b30c0e224c0b48c7f153a41b4550870906260c545c282dd0df50b164c89456849b22cc5ce84b702d22e044c884e3245a08ae46e93930116331a0b4c6b327ad03be07588b5168a23ec5e28bc11752144445980ef176622c45dd816917020d6c29988930eea31946b48aa115322a2c63f8edf06260c5424e8e292089071eb088af682d313844c8863d0116331c66a88dc81df22cc5ad8bc502d222c46c5877f2d7e2eec5e28bc1173a14445d4889301de2a6c55089c314da306476f8bbb0ede2f043f48c651ff259847ce90b7185a1fbc42b849f23ee50ec5cb4169978a22d45a288b3173a1444075831916b62ea444986b30c0e2a6c5508a99154635a464589c3183229342608625027605a44458315252e001c480893d13f6070c6c487050e0e05c415d8bde83871c2428e41718a0216c42da869c82d32f144599027173904ee3b981218626) (ReplayFast.packedGroup 6 0x2f1c0a482cd8d623ada158cbc511662f1c45d8b4505622c4c1f588b3178e052476342b191662d1436c8cb1178a2f1c11781490d6207ccb2a8ee716b50a567318b90845f08341178a3e841b01341068052851307cc22a879e845f08bc14480c1117e05243588bc5015222546588a9b03de32ec787968485132f040a486b100a62f1444a8a9b19763b2c8af422f965a05243588851045e2f141448b132d8632c4a9a8ba91702225c54d8aa11532322c65d891118322fc47878d4d2d0a1e5c57b81c9096e082c11994a30c465194444888d21e21e9c3d480e706aa16dc0b1845c851308bc1448bc4845f014c11780f285130a2418c829505622e04117964a85630c64144829517522cb434a92a31fd10a560a486b119621b6447882f9103a21fc4438fd90eb6225c54d8cbb012621a4bc88040851305243588b5b07ea0a240798cc117890a2659686e3045e30c402981c9194a2f12117d5350dc6603a113cbc7178a225c54d8c8b19764fe4315420d8f6a01320c7c0f3015105260a488b7031e2f1400596d31051063e0a4818f1626072c448804d0fce1b9ca398bc68293063c58981cb2d0a07bc372953501e62f1402681490f2d072e0298af7070e2f120c7c369039608340f981f10dca014c0268185031e4e6416a420d841a0d1a0e5c369044e2f1402987b5114e4d743aa862f0395089e0a68891044e07cc01885a50b420a52113c369067e08369cc9684831f06149d49399187a5484b42418586d20d020a7cb2d06f62bda0a4d64111220da418c8389070e5d94b778ad915ee05245c095350dc61b5c0f78c3101510526b2084b711221ac40a492fd2d99052630c85a1096e2f1c054870105f6053c0a4848f2b5611145a291c9016a342c38f90c11b4d03c61918cbe8187175c383873680331db45e28bc111262a6c67b80a901d62ea43c48787039212dc06180f10ba2177c2eb8b6f044e00645898bc5112603ac05484172a462a8460c877f030a0cfc1d397e0830b13bc19f83a707263ac200ccb6f096e07245e288931546255c54d8c8b175207640e98af7030a186426091751eaa189488b8901172214cc48d8019031e2b6400d820c831f063c144418595ee2dbc25b8893154629344ab8aa118322ea45c0919b0d2a061433190a70c763d4c379806105ea08bc56c818f0bfe0e2438480d700323e74695422f845e006c2779360830b1a5401288931546293454c8d5715422ea45c8901d23221ce426581851f3a42aa078cbc5178203c4113c6b9233503c64498aa11dbe215412682b100462a6c67b878903922a8c5268c8b08b61cf439b818f030a4fbc56c803917be26941739275039e2c4c20b83a9068e02249dd910b1701030e5e08bc511262a6c67b878903921e1c5518a4d15322fc45508edf01d6116c5d480c3004e15ec2c584bf0b0a42dcbf1873d049a4fbc0ad82b122ca24bc01c89a505ce49d40e78391044e2c4c4829655165a0c4404b835481872f145e08893153633dc3c3878903922a8476f80a901d6116c5d480c303b2074c0ed8af71892247c49185df123a00640788b8117ee42d497842898712035a106c671009a152a078c5df16de248c4f784b711262a646ab8aa118321864265849d041a01840788ad9045e19f417a8f530c6908be1d9801b2fb20942078c8931546255c550838901e1083693e8b9d265e2e44331863a81e3035c0c480f081872f045e28893153633dc3c481c90f0e2a8460c877f015203ac5d48b13082e030cb29820d093a0cfc1d38eb0841b072420b9653165a18644498a9917e22a8476f820d06d20e9c1d48af715b2075c9a489230622025c4f783550996089c2ef824c841b072420b9653165a186422d834700c202241068ad9124627bc26585df18924d2404b958a841b0a1c42b88b118c9030e0548b1301d6105c5e08bc511262a6c67b87890392030c0eb946b15ed030e4498a9b19ee1e1c5c084c11626105c3c481c915423b7c4d388bf08b62ea448f8923124e30044e684030186271c30590b5269206cc57b8c49074e5d8c2eb8d3f165a2d14b0283d281874e0c19f8393165902a65e08bc701521fecb128a9b1976030c077ceab2fe9030e5e080eb015258945508edf153632ec67b8bc70ff62f1422d8ba901862dbc2ef80ef162608343b695f524ea389462440ef978e2f0405487fb01d658945508edf178a030c5b78759175238bc54d8cbb1546255c67b80ef0eda0ac45e08bc70ff6116cafa87871c4a0a1c25b84bb20aa2b641178b45138a24841c88d62845f07242028d3f068a0da41d3839300c22bdc596822f2b16035c04b818f269103be5e38bc101521fecb128bc501862a6c67b80ef2fb61e1a077c76d0151030e5e38bc101522ea40759625153632ec55189571532355c5508edf19ee2f1406182890eda2e4428887fb0c32116cafa8787096e5b1456c8ee9118a1ac436686cb051a18f448f892301de01844f78391039e132c711919126964fbc397892b05b60932144cbc70ff6198c3b68787096e3bac31a40c38152589454d80c3175108361fe86cd119503c67ce901081df1b2c4918c4913de1cbcba940c3978e2f043fd8b130a2233dc66f95270eda319a054cbc7178a2f045d980ef2d1203c41068d770fce347c0268a3b09c21e74b1e8bc71562030c33190a715261bf4017816903d602a2061ca3b173a)) (q (ReplayFast.packedGroup 6 0xbfc4e3828f0e5a33f4198861d229e012c65d946f051e0fac463858f0732462a142c0f701f61a0c0104103834a5eac031c5f11fb222147ed939910bd012e183804b036e32ec1f588c728de163c67e833500c61dfc09b83ab048a2f1467e830707d632ec46389a728de40bc08197890d8e186421587f906f23c7445f83871bd62bdc14282f115a222dc2d442f188560bc41c28b5a85e31b1c5d44285870e2bdc1b883ba820733f418383eb066a269c65d946f050a0f640238103205e057c21587f900c6231c09b87e706f2018478e88bf05e20e1c6f5837107122bdc03b893d12b6045434a8c7906060eee5908b1719ae5cc2181c303158e2d24298838585f623c45b943038f620f143cc879703ca136cb7496bb111e2b345688ac3108e23c425842f1848a2f12025c06319fa0c1c1f583351976231c09b946f06f23c740db8245134e187402582f10ff20a1481783d902be1a6c08a895d127e01dc1c49189176d0bc6025861d0efe04dc358858f0fce01841b48909270225043e58077018a0e241b78381070a2df45948b5715e60bec3d8863d0c72136c27184e1003e0bc412d904b03de07944788031202e1a4408e96d72dd1018e67e830707d60cd465d88c7026e3c7412280630c3a012c18183bd00ed0c0e65d83eb118e51bc2c78941121247ac5d9406399fa0c1c1f583351976231c09b946f0b1e3c7412289c706060e240318baf24d25dba181c307197651bc7fd87cb19fa0fac19a8bb319760fac463813728de163c4d3830723d6479c484892712be25044cb84a32ea21af41814379978206de12289a719fa32ec1f5830728de231c7d887310b1e0de430c83bb0d8606dc78e83351212249c4a0899709460ef61c48bc4836f0eec4d38cbb07d609147d88731118e51bc2c786c3124e265c1de81110d3625f4484894106f218643fd8cfd060e0c644e381b7044a2f1400881cb176644b4198889509520ac403084a315420b64501916716dd0eee1bc861919760fac463946f0b1e1cc467e831907fa0eec112838700223ee41f8c72d229d0eee1fe83bb197651bc3fd83eb118e1cc47d889a707e10ff61e28319117e32ec12288512ae62e621bcc245178a0de41fe8b8087e30fc4096940d077a06cc962899287e332eca3787fb07d6231c2c787311f62269c1838909124e0bfc4af897d132e271c0ef83bd00aa0fc21fec3bb197651bc3fd83eb118e163c3988fb1134e33f41839411268e249c4ad898f12fa0ef41818331070e077c00083f183665d6a181ccbb28220fac463946f134e0c1c30e806b138e04540af8302877732ec1f588c728de163c3988fb1134e33f41838f1d066a0e2409b8909124e248c4a08997094618740359305138d0c0eb4f8d3d060606f21bcccbb07d60de21ccccbb07d6231c361946f0b1e269c183839907750f0e8d3969e877b0fac18383d5281a0ad48d343bb85fe271a1dbcb7b0ff62dda1d8ccbb07d651bc46386c3301a163c4d383eb060e0dfc1cc89c687572a349c0437f8efa1fe41bf43a58f624eda1cfc7b105f60e6c12d437f934e423c3e8837e87331a6c85881b328190dfe08583d885ff0a3cad381b6848b0dfc17f824519760fac45f8bb300a651bc05c87fb17821eec752437f85fe32ec1f58b9d06f34b5c5c0436d8f760d7695b88ae85ff09145d9808d19fa33dc1f5830701e61db41ae86351d220bfa1aec245176633f465d8d230cfe2b6433b8ba90c32367c1bc8052848b33f445f835d06da014c8658d17172203cc33b867f17522b6445b824506f321946778b2d1896087c0e482ed16b50db61ae8cbb07d622fc5ce80b925ae19dc5c0435d99fa32ec1ae88ab06d251bc8d28c4a86bb1ed402943238cee313a181c03302290bfe455863906d23e62176d33d0f760ed417d867f0cf65e920dbc783036d0b6627086750c750ac625090ee851316342c588c8849f08940298bc50722226454d8cfd1bde424c54c8923060e46dc858822f84c611e2113c6c31981083617988f1034a5eac24b93992b6d07f65c08bc70d7a02a4428835c829300bc01586fe828f051c0298bc7178a1ac4759950d0a66051c1a086b100a62f1444b8a9b19164eea0a3c1470d6205220c2d48525f642520a4c3dd00a62f1cb7c88c6828f2bdc0298bc506f62cb41c38b1307222b6435890fb0a66051c6be93ba828f2bdc0298bc5070e0614589408d828e03cc36b8ba9011e2f1c0a480530d62023433d933d16b645241b483b9075e2b64589819307ea22ecba090f8811b052436b8053012602345c88ba92a6a023c5e38b2d0d621a547bb8b5b03fa0ee456c821f1fd107f60298f7716b60bdc0478bc70f76321c56c801f06ea5f5412d81fd1625052602983a3028e1eec07995352296559456c801f10ca5f5458941478126014c45b8146812708bc459820d0126014cba3925d0eaa03040a48ba900a60e8c1a4913b26322c4c11380c52cee43646438100844f2b64029831910ca093a0a4c053074603cc8a5952911722b6458988650015024e11388b3178a08bc0a486b1178e225c54d8cbb1176024c46381f107ba5d8a113c14911662f1c5e282b1112a2a6c65d820d045e1ac446383dd05122e0445d8bc7168a59bc4c48b5b07260d040308226851322cc5e382b10d6205245e282d9112a2a6c65d88c707ba0834a9a88bb051259ba16cc8b3178a) (ReplayFast.packedGroup 6 0x28847968c171c222eca064c05316260ebcb8696fd1765019e56c8b6f17022ea4079853306b621bc04795da808f2b645968ba90c32199433d87291b3e2dbc0338a4513b226a44a789fd0192011c5ad81931bda2b22064c4f9165a2b641b78ba90632014c11281c901922d6c0c993431bfa37cc89b832d303611ac219843500722f7c4d28c0105d21764bee8ef2819313e456c836f060a014c176800b019222c45e3833107d61ab2067cba9173a28ec72a4047965a033c30c867b1b3e011c5b740cf965a2b641b780f308ad011e3208ad906de014c1da83051752144427c868b00ce26a44fe8333065e0f7406488ed05f62cd40238490819301845d48bc10bbe146c29084b7019e27c4046863c80cf13e404f836f17e2355ca218df523b25e04a2795de80ab01545b78ba900ce032434580c5044503e611a8b6e81932cb445f8eab17022ea418c87b521b22b646a7807106de3ddc0c78b9d08ae4b540e48a210f322ac43f397f480cf22fc7558b8100aa2ea418c87b50746019c6af8ad901e601c4299862510de288489d8ab102d2002a033d74716de2ea434580c500ce040447c4067a276075202acba9117e19ec337868717023aac0f08b9115b216544379609168a287451080f31aae2ac480e97f52bfa44ec025c8b92d11011e169940880670fac1838319197633f44d3824500962f140198af703960044abd81cd06622ecc030804700aa3ee46f790d10252019c4648ad917020f54a0681a50cf20b6415a914116de00845ce80f9237602545969087172a082c21c890513761bec4c98c19037a1ea202ac04719fa0fac183803303960cc40308245178a2bdcabd8bb30096073485d8319002206dc4d38cbb1916015409689271246265c49f90b1138e057c46486b10d7a2e0416c8b6f24822e4444c8aa11532280c6ab81792ea2128c064810a82f301849208b91178223c4183908f2256093c89e954b15b1057e1bf9380825b1a540e5833100c20a2436088c90b1204b45c085330c4504b60e58af705b22dbc010810315b2069433c80f9237602546548b9482075d84733405599fa0fac183803303960cc40308245178a2bdcabd8bb3063200440db8bc10096072465d8b9d00aa0a2408188c90d9e161c5c082d922822dbc33c88791131040e3fb83031775015667e8245178a00cc57b957b17662e7402683eb0096072465d80551d82232202ac04b19fa09145e2803315ee42ec48f831900221cb41f5830703960cc40e6914f216a01ac67889c6808f091418c8bc5006600443968cfd07d60c1c0e5833100962bdc0e690bb2af606dc65d8b5b28de231c2c7813712124e0451e83b100aa1b4c3bd95a8806709145e28319044a04b401980472eca0bc2019c12d044a012c4d38cbb07d60c1c5d48c7928de231c147858f12120bfc4af89c702be00cc00081b32eb1011e0db8bc105f604b41228bc50096269c183831911e2011c1b483892dde2b641c295ab0856040cb4f8d3d009a06cc1408b9d02220eaa023c1b71782012c0e48cfd07d60c1c1988061008e2ecc0bc8ad900e22e0412e86390f621bb4618425d808e2ecc67e83eb060e0cc40bc8ad900e22e040db8bc10096072467b8cbb048a2f1419a801f073e2cb43d882fb04aa07fc1b84179836e2f040238bb30f620fac67b8cbb0096072467e830706620cd45b7806111e20bec0968225134e322c0d283b319ae040c129842b1a1a5a7c0bc81b3050203ec0ef86790cda25f45c081e1281e249a023c3eb009607241228bc5036e2f0467e83070662097402388f105f604b40ed81d307560de456c83b319ae040c129842b2b5607fc5fa8b2c86f30c1c122804b036e2f0409681d319fa0fac198825d008e076c1d58cf7197607245e2833516de0bec062801f1132096c12a8a99073607fc5f88b2d28860d4404d843707750cd603082fb20f61ef43f3939f11922b64358807117020b6433a83bd1765097667e83eb060e0cc4030812d036e2f041228bc50096269c65d8cf707aa5034215825d03660ad41408cd715b2475c0388b8106f20eac19a907b05b219d43f38bb311921ac41ded54525c10cd60d1842b19ae0bec0e48b6f003e096c12a839b09022cb421c8335172219841dd8bb32b2a20a415343bb83fe22645508c190df6344a1d5c22519ee01343d887bd173a2ecc1de8b6e86f333f41988cd715b201c45c091d700c223c417d822519ee125c24a839b165a0de45ce83bb16de0eac3d88bb3077b3f9c8438e2517f10eae1dd82fb178a07241d5833517210eee83d939907310eae33083ab20f64e649c243ab91e20bec00f92410dda4e649db8833075630c45d943ab95962f121bcc8f105f62f1402686d700c60de41cc833517221c5433094fc873319d49c2433595b2027c0e4801f04aa07fc19a43798dae2b6447882fb039241ec9db801f04aa07fca5587190eca0dc63308b91013e0cd66549442825b06dc5e08245178a269c67e8cbb07d60c1c18c88c7138a04b47dc8ba907aa0e24bb296ef08560e1456c415f99760fac463804b134e5a7c69e81b30d3600ca02ac04b197651bc1f588c70b1e0a3c48f830706320ec44e38011216a0fc2019c04b197651bc14783eb118e163c4938997124625ec484895f134e0c1c0ef8e092ea2015408a803302be0f0a181c80b2d090bc6183804b19760fac463946f0b1e))) (q (q (ReplayFast.packedGroup 6 0x2ac405c8a5715b2337c04481c928e902ee0468bc1001645b435640b9811a011c02987b506022e445b78055178202dc4708bc717661fec6f3806d16261db44778b5b15622aac51680d5165902de02a8047011a19dc5b78053115222941d787b516262ecc180876d1722379c27c8066811b011c33b933b00a5017e0298b6f00aa2f0402f877f008e0c045c88de7011a2c4c3b687e70cee02dc5968d0511c22f1c06a8a5315561e2446281c907ba58ca05bc05f0eda13e43bf87e7008e19dc02980b7061a2d140d097710d5256ec41840b7951625d452989770f1237d40e482c8811b017c3b684f90fce011c33b8067115201b63b684f9008e014c11288e111de2f1c5ad8f3b17ce0fd45308ab11ee6344c52b8e4f23de1e1c182830b097637ea033c05307720e8c56c94ad1659017e5d9805f014a002a02fc323008d0156023867700aa2ecc45b8c4f0015015602380530efe22dc59b404780be01540058bc1008e2ea40298067172201b45d987b51e121f8c3cc879716de07940f784b709b6138c0188edd2072280c31c8a4b01263d4c067406d80aa002c458805517821db40338b9100be18645d48053178e1fec0368b9d1476379c5dc901d020a467ca668dbd16de127c8fb81b52aca27b4a008b2c80db0154060406780aa002c45b805517822ea4029805f15f21efc5b785df0f6a2ecc3b688d7178e1fec00587cb008e08945ce8a3b19c60414b1a8dbd1f5a2aac41e883b098a12ec5238a81133a38bc033845b1de64aa4a284067850e3124173899f141224ac2ad81090e121a8202fc0551782011c5d48053044a2e040798b9d06b6017c29983b905d62ecc0338297192a2dbc7578b5b0bbe3cb46db87ff0955019e02a8bc1008e014c02f806705d60ee40798b811ee21392033c05300be0ee45d4804701e60d6c5ce8b8100aa2f045c8901d00ce22bc9838b6f052e2f1c47c80ab1626286c5d9876d19c604146de8ab11eaa604a02fc05f15b1019e02a8bc11752014c3da87bf176641c45b7405f9752019c083805e80cf011c02992b71155017e02f80551782011c5d480530f6a1efc5d98b6f01e61dc45ce8a491562359c67183b5192a2f1a02fcba9170201545e0804700a62c4c1d78ce126ba03cc757853306b613943118c951916291c6b34055808e2ea4029808f267a01545c080f31d5614cc064886f1e622c4a02ac053008e4cf4047926500a6011c7988ba900a6011c99e8b5b15b2064c589805f011a18e403080551e7d017e0298ad910ca2cb4182808f178e011c99e8b5b07ea0e045d4819300be2eec4288225173a28ec05b8067017243e45ed806d156a2adc2198435122a11ac6f9863b05d202ec25b899f134224ac60085d30fee164202fc053008e4cf45ad808f178e2ea445b8a3b01922b6402f819316260e0443283f51f4243e2064c08f00a6011c99e9264816f023c0298047267a01849328067811e28ec0298047267a2d6c5e38ad900be2c4c432852b1659017e02987bb008e4cf45868d2f01f90156029886503562cb2023c0550cf619fc00f8053008e0ed402f88ed05f6328c59a82d12811017e0238055001622c45e38bc100a60ed433d8b6f0c32367c0338b131c0a017c5d9406780aa002c4588bc70cf62dbc5e08ba90bbe18646cf84f900a6019c5d987b51e121e5c25b851b117227fc034c0331689019e02a800b11622f1c33d8b6f178218646cf805f8ff622dc5dc404780aa19ec5b7867f15b218646cf86651752014c5ad819300be2c4c0238865001622dc5d48b9d203a4cc475c82a880bf06845d480550cfe2b645ad81930cf62dbc30c8d9f178e332c5ce80c100aa2ea430c8d9f0cf62dbc33f8ad916b6064c5e38ccb173a014c3dd805f263222dc02a867b16de2ecc02983af0c32367c5d480b71775017e02980550cf619fc1d78ba90c32367c5b78ad916b6064c6658b9d165a117c10f86ac80ab2ea40298b8100ce1efc3378687052e078456c8eab00aa2d6c4378b1301e603f480e805f1cd205ec523405580a6019c14b8bc70d0e2b6433781e117022ea402a8bb300d22c4c7548a1d192e355c02983b503c22e44079876d0e462e741338b4525e64c2a034c053076a0a5c7558ad903c22e443df8b81175201a4bdc80f3165a1db45ce901d2576361c5158b451916271c202965e80d3014c14b8bc715b22ea45e08b91170203cc034405580a6019c14b8bc700aa2cbc589406780ce031433980f880cf068400f805300ce0ed45c08bc71d5603243da80551eea2c4c2438f8e81932f1c5b78ba900a62ecc06486ab178103261da88ed05f61eec6518f3504b607040a0406797022ea40298067162603241d78a49148e288465d81010d16034c5e38eab118e0f7407996fd173a14cc5aa40d380a6037c757810701a62e02080c067019229246ad8b6f175219cc0958b9080cf2d6c033867302022ac40948bc71d563712094c93500a504065c88b6f1752356c095406796b62dbc5c08ba900a61a2c0338a49148e1dc465d80df258d03265b78ba9025204040648ad8820303143398101035104a65b78ba9025203143398b9101e62e741ad8e5502022f02094cb6f15b2007c079805316260ebc5c08ba9173a14cc1ad95db011e1eec7c78bb31e5a1db451087f115620b12064cb1317022ea402980f3173a14cc1ad95db011e03241ee80b91562) (ReplayFast.packedGroup 6 0x38406d814681f713bc282824501f601346fb40fb80f6418407d40db8bea2244026806d0ce206a405583a901b603ec10f854109de14141258244843f06a41d484b709be22dc835889506862a6c0e48cf72d05036e2fa8891009a19c47ab824509de152406d865a81c303a4448806d035202ac1d48147009a03842778505043e01ec6fb8244843f0ea4a82819900da141c02082f3112201340d483a90bea0d041ee8489110e1f9c5568bc681c30134338821f0bea1524070865a843f0ea461e83410ce2036432d4147828e03a6459841700da19c43f683a9043e239c76a83412862207c2fa88dd0b4203a4b2195b726b6093e0be94bc81d319c40cc80e901b2150c32c85070e4d087e10f841700da19c405583a91122365419f80e901b2093c283852d202a16fc2a187930f85093e10f83a91b2a03640cc806d0ce21c9c32c421f815601b420b867103520ea445a8341067e087c127803b297a561c0be848e849f19c439397f90cae01ec27781eb048b2b6c44a421f807e595c90f41d580f60d020e3c2c11f9901b60e3806d1522104cb1c406d838e01b459681a9018a14444598b9117022ea4448845b01523aac5e38897193e214454d8a991546322c65d8d57149a231cbfa93e7302e0a442c68c012066285404741c780da2cb40d480c51122071c0cd8f63173a07540fe8c9c83ab02ac57b8ed5116a22c4a188b4517763d5c0b98bb2838f01b459681a90156051c45a889515ee2e745c8834f1689051e44880a880db2cb40d4851100da0304122857b028e23c40ea831908b622540e383c5178e5d3444a8a9b1976322c5e38b8117225fd410f8cc0828f030412285f3268a00bc03683a9018202ac0a342458d0630f4b1c806d034a2cb40d48511048a4e140a49430848b0ea444a81c704475ab410acb9d178e2e045e08bb30d7a2f720e3ca9b172232ec5ce8bc717022f045a286bd25ae4a9c64f87d717ba0c341f782b12f3101b634181a5044622cc47b9649165a06a40e38215008217b40368762842b054c45d889515322a6c5a28d5717e20c3465d8bc7170222dc5c881e117825a245dd92a71c861f5c46188c50c1e1df409c8e0280db01b45e341c78d06069411188b3165a0ea401d93bf034a1a0c10a88bb11ee59240558af7178e22dc0f0806d168a2eec6da81730a7e14dc0e38bb284472cb40d4889107521c5c38c8041044602ac57b88b72cf22f045dd8235adee2a82111c683034a17e41069384843f4a24a9e40c18d06030210ac5f30db21d8a0f2c683034a0ea419f834103e607ac03d943109a214142f984b50b2e1d8a0d4c1a906f62cb20eac0892c72104cac241bd829218020bcc1a507521d940bc93450e3617cc0208c3d2b5906de2fc92b1041a440a060c1a501560ea447480c1180906ae3589680835302ac57b41a1834a40620cdc67d011258e461e84dd0c75063e17c8f5082f717e43d7922482f31c740cd4175874e32043d881f1082a30c20b4d13103de3d4a0afc7bd276d05063679028825b027c1aa8357111a059c730412b9032326c70d412985a20852084c6e92379041e33c8b06820b264431e84e3245a0d1207ec2fb01f9040683d880d103e326a07ec3b329e903e635e8e5681e706941cd86830f6e5e3400d8fd32b6602c4048803102960534c1580410bda40546da40df8066327206ac3952881034e4119680819f1ec468d40c9811251dc0f69584818310649c240bb882e594a05cd04f23963d0a05bc4d30c69029609d973c812708041028d130b6e1402047d2dd0e7102360ce875b108e5a1a03fc3a92f5501b60498bb30d62002c5e28ee91781019e0198d7880bf017c36186c1124d017e46388c307f2201449340558062543467640539b962b62023c31d112d002e005805300be011c5398b5b052e2f1c02a83f50d0201b45c080f3173a4b5c558862915b2006c5598edf14ae2f043df92b7287e2ecc3fd92e119be12dc0e49449250a096a02fc05500a6011c0058a7316b60a5c5e3808d17821f8c5d987fb17ce2ac452b9565165a0c141b583f5150e01843408e9725c10156029800b008e1a046708b128017011c029805f00ce23ac0058055162601fca8f405580be011c03388eb001623bc02a80530f6a06845e3808f15b22a140798453014a427a047c04700ce23bc5ad81a1178e0fd402a856c80cf017c0298f7500be014cba38b2d008e1ed40ba8ad900aa023c3358b91013e06845e38b8116de0da41d783b516262d6c18283f51bfd017e5d98055008e03cc3b6853300ce2e44335806d1782002c02f88a900aa2e045b78053075e0ee45898ad913c622c43fd8bc6811f0d74029406d808e014c475836c80cf01540798533173a2ecc3b68b6f1d5e2e04023805309f201b404788eb26461eec79a8bc715b2007c58986bd00ce333c78d8a1d0392311cbec825680db2dbc02a8b8101e62e745d98bc100163e9c35e945e80bf01540798b81008e23842724055808e02dc4778b5b11c22f1c046800b178219dc029806d19122c4c02a8be91b9a2eca02ac053008e19dc03688ab07462cb46448b13016e23bc5ad88e1178e023402f8ab1135a523c0e48799008e014c33b806d1156322458983a3156201540468bb30602379c3b6840c80db011c05b88ef16b623845e38055011a2f045b780530f6a2ecc18087fb1722379c0368b130176)) (q (ReplayFast.packedGroup 6 0x2412216c16302ce43520aecffb27e5045621683df060a2a6c54c8cfd134e2fc48678e1f1e6e0cc497383d500d6057408a89c712ba182448245d9a752138c175879c8baf1984aca45d392564c4c49c42ed8cf20e5c06e40b7816e0bb22e2c86110c623c440f8cf519361bc40d184952b621d9a2e0c8f11f920daa067c2fb019d16fe2fc87af10f916d647885b519361bbc2fb881f0ece121444145b591e211f42da8cf510ea3e922dac5f711e2530c1b5887b26e511f6478847d11ba4d9467a4447888e5f222d4c2fb074e12422cec8051801034e0188f5101a5027644b8aa312ae027489945958a0633720b6c3932b56123cbd6816d007607041b245919ef61ba424188f1237a1d842c8847128aa164e66482ec8b233dec17d84912b5656ecb65458b834a19e40848c3d2c710ed601090ae84b319f41da82590163066405845858f120c9c462458385f65eaa2bfc3c51fd115e621a8bde8ae350ec18783508adb53240264563826a0ffa2adc7b72a11156603286268aa32a646ab8aa11dbe444c9f78f4d2419151e051835302ce397a29fc6272e7601d2299c44b092914c61d39528848f00b433082468a5b0414318879c8a57355c8898c4709f21ea454581bb06f2399c63994c08a3b033449c4513938e0c54201450f8ede49ea27bd5ff075513ae54d89c319761adc7c887cf0799139e3b68d1305760de2272c4bb0f0d1346284959e899f5bfcb0144c5954a245454c8bf1086a4a84233415988ca056423544bf8be217dc478977b187a329c0b781a31a1a2cfa258c19708d512ae1c890c8895306941cb8405088a124c47880ac89470c148ed449f8f5e138433a85f90912152c0f7801c893b331c043863a891319d4a86912e890f0ecc7ee4483872617dc2f895ab04ed11f6a488f5088f70becbae4479834a1bac33c8109278e55b431c446f891e21cc249446da7ca4b3c52a446383fe48d222fcb0b00e22b4222ec04506a5115e01790d688ab010438d81a688a705343b5444f808217c438d91b4888324fc497443ba30a410c729442991723fea213ccbb084b22e410f44238d6641da206d0c30b362e0a201ca6b15161f643ed83130aae154412f8bf887fb242c50c43f18b920d8c0be8d0c843b20a476c41c1838208720f4c01303d10b5640d82d487d700c461e814d06810eae49581fc869f004c15b83ab069d0f6645d901c869748ac530834b1a250f26907922e8787005c44c43bd8a123da21dac08707690eee5d98bbb26fe2f0219dc88b06120c2c3c5800706750ee637a8cf4876b0ecc2c943b187425aec1b143af912a308c3c643ab929224ba14dc3f5066e47ec030878b096e18da12cc01b07420a6c020821904b200c426e854b0b3a18d2058c0b109ed0a6e00d83a1075600c4a5384d304b2085cb5d8e7e84b3095c14d8258875713742f3854a87470e847e9439f87ee50bc556438b8f7a3f5a0fad6870be217dc0fa8040870b388c48f438191fe07f21bfc14d18110de64978981042506de4468c471aae06da1b8d1f309c63dea1b7d10725f21f921b6c02d09c61d74a41863c86d7326cab5435da80e386a1adc8211c350d5e3d78b4a869f064c1c581e92b42035a19cd4fb02de05b41b0433582da123a196c5c92a2d09c6020844f22460c8c81c814b04e20f6a191c50b0bf90c0e0be94d886035b5c99f42ad855a24820b4c7b70dea331c0b442ff83c64baa178c3ad2bb10bb6007863885d70cf431e42e98de6207c26e971485cf33d446e8f5305f22af2116c0890459092e271824a85b302241cb866719210b263d883952a510b1654b96548583241461b42b58f921e7a154c08b2c7600c214bc4210f390a263d791308503021c0a841f7854600340fb42678cfa18fa12ec03f073656ac6a1424b90361e7a122c1e32ef1088e09c914e843f3fec4614215978a31b45d941fd8ff21fdc48f41e58d4a1a8485886b9124506f64458a9917e20dec00b894d1a4906dea52864c83530cf419c825a82f31f942cb980882931a0c9ce4147aa1a5b9ca8740e181c218d2077d50d0cea5c8a074d50d2481038687984e681835ce45a0406d8f7a150200cc01917650136036804d034a19c4060871501c2195a060c3a900da013407d80c1035202ac07784050292051c358874303ca22e444880e8828f0134060806d075203ec0778405034a1fb433881a90156051c2f992ed0ec62254381871b15360104223848f173a2f1c299974d038e55da0a3c04d018201b41d480fb01de1fb40d4822281f7069433881b7270903be036804d01821fb40d480ef187a03ec0a381e50429052606081a50ce21fb405583a9037a05e20a3c6710e821d340bc40fb83522cb403687ed009a03045e380ef187a02ac1d4889503fa051c3818db5029203ea0fec1fd178d03be02680c100da06943f68671165a06a405585f3178e03bc3b18703112a051c0fed74d1981051e54d89c315ee2e745a285332e9a1a7c18683c901cd03be0d4806d0fda013406081a50be62f1c01788910ce202ac1d486b10b4233041ee86012a6e07943e195c1048903a6b2d96971d4d036ea2281f6809b0134074806d0fda06a444a8a9b018a22440fe8b9c809b224402683a901b630f403680e90fda06a40a380fb116e5b0c07740fbaaea00c2077c895153632ec89280ee81c301b433881a901560ea444880fa81b7) (ReplayFast.packedGroup 6 0x1214768465191e2440c22582f3114e0dac46e85f7113a227c328835f090246f2453c74511aa12520c7c8f10bf21ebc7ab8887031e0daa452d1350d29228e2f885cd10f922862b08040913b17dc478836106ce11fc240889f113a1d9a067c8f1019d227e17982d1110522762fb88832d96213a448c5f10e2e1d9a447c5f91da122163d888f105f6067468d97ba8aeb30f42fb91b4896712cc2ba487b8eea13e4915487991e211ec3d882fb074a007c82582d104a921ce79185bc90e30984916486f9eae5b0caf442639fb2426a0dfc263040a06fa03cd05509b6199c82a93bd0b421bf45f6814303d601e2435c341068a07c41e048699d365dd48564865872e37dc0c248638c0e15fa42cc2c509c61b7caa9863d10b20c02430c20b2d1d217e26d8796810317d404042eb89c60bac80148599eae13649d68565224e1d6425a8653267d214e05d81f103d64ebc1c9899106fe4eb4b72864c8e431c8438f8040909b1dbc13181d3041e24ea424c6c924d520e68588922906b270c41685570d3920c627e84c122a120b64e189c723660c4c08546e380ca494a34bc73d011e16b438483fc8cf71c14286c76f0c1a224c54d8a9920da270c6ab813b062a45ac4948db10cf50f5e35f925284ff177c69d86970e79060e1a8820f259e1b8a0adc431021e0f5c1ea846508ce09fc131888d062a060c0ad8db10d49127e3ba92e52bf512263ba883f18ed0a26144850d04390a2624f8489103a0a22412c6bd1dcd144e54d85131531205e1fb8c0090274f4c44947f7ac0a039a0dec0a3037913ae3068a9b09d61fdcac6480f87122d140198ad6901b181c92692d686e72f2439a83730e990fc605a8bd307e2413a3ffc8570b12216a3fec669220653dc02042cfa90a0b3cb9443798f520aec1bc80011e3d15de8818ee488771c1421d4023804615da0dbc88b036d1fb627c8d36815b111405647e38c0e4422395c77d1d691a5634a872a8dfb1a5437e47d58d2a22f2393c6950e4d1bfe34a86fe80131a5400441238d2a048a2b9c6950ae5049634a8124823b04745ce456b8ad62e7236fc6df17391b863708b9c8acb15945ce47218e422e7238cc71917391c5e38b8b9c8e2b1c545ce46dd8dba2e7236dc6db17391b6636c8b9c8daf1b5c5ce456f8ade2e7238fc71f173915862b08b9c8ad315a45ce443b8d6610ea2bec6cb0af9024e00280928fa721aca25440da72e10321e1c37b07851f4630387fc815b0e7405647cf8d7a4d4a3e6d72d0e650dd61ba8cb88b230e9c2c84261805a098229ac39b0a69180e58186028f930a9492247c7a8fa1c923e2d7fd0e491f0eb49866480ab19d402a47c18f6259f22f3c3911b4115061ba85e6830b0e5c0c24149829215021c5c39707151efe3de8d0a8f7733bc0e5441991d21062394c8930e511ee688196f08f6b0e4cb8147b3872a44fa286c67d0a19040647481008f5b0e9c6c1479f8cea514a3ccc67929111e4637991ce8f075bbc332477daeca19923bdd55f0e7d1abe0b798068b7b1abc5ce42159dca440c10c82148a533b64270867d152620a21d0c65f0b7a14a42854215816a0e841b141558372055203cd06100f1002e0058214856b002c15a477180165cd223ac00b08e903ae00580ea8153002c05440c18016030200cc00b00311d7e00597328ebb002c6d24759801627823abc00b18b51d560058e988ea7002cb3943c180160f023a6c00b15e51d260058b568e87002c47d468d80161a3239fc00b176d0efe00583be8e6b002c594473380162ef2397c00b11e51ca60058bc28d23002c348468f80161a3a349c00b0d251c960058b7c8e47002c3e4470180161f0237bc00b0f851bd600587c68ddf078cb9743cd95360f34ac6457d900a5634c0e8a470af91b9e811860d009e44a44ba89990d3d1b4e27e86d32ce11b961078f8b18fa16dc42146e3938e421c605861511fe49b234dc69b2bb91b4e15d884286971db4306927b09f2271c1a546b5801655845948ad516ad1aae2f985448d5312dca1b407980f25ba2351c843121629f2350c6230c4a01bc929469ba0aa168430b947729ce4ea4a90468b912a1992343c00b11ea1032342c3dd1f291a0620b822b932208aa33fcabd11b919ee08581e48cef5f3c5a841e583ca1ad43504189861a062404d8439021e0d544dc89328ce71adc2bf40ed81da5eb2337c8b9116a5a5a2d2c5a52b75192e30692290c9519ae2d285970fc919960058bc48cab225c42881db03a6076454c9041154a245454d8cfd0c0e42c430986151346241c4a08b4516b60f7ca2683310326064403b464f85ee0a9a326c363288e4cfa323d3d912451176024845c8c8702d4a42865f03fe5e9a31bc397245a4b24803462f99ca5312316c663232514fe4919253127e14fa314c5070081185e04496c8800f001c30b461d86162412280c7a70f561ddc28045238eda2a6c67b8c4503b22a845018cfd1916131c291801507125d0c6f78f4e8a471db454d8cf7188a074c0ed8ddb1542280c64584c70a46147c2c484f32eee2fec3648f4f0c4d18065f18e232b3a455a2ffc6cb0fee3a9a247c7f907da2ab21f9c3932e5232b424780bd2f590aae1bb809b05550e0e1c18895154a245454d8cfd00460fcc86780731c7e2234184830b1afe371c26384b9026623fc235897905ca077a2f3c187013603422eec92f062a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10846b6833888431034902961f0ced0ad605f805d0dd619947a982ab1e7a226c1a486e10d620ad431d86910c820ce645a8aa5122a2a8c4ab8ba915ee2dbc5ad8ad9168a34243848707069d0ad603082ab017e0174375866513222ea45b78b5b1776108456c4297868a079c14b42ab817e199402e86e1116a0aac5ad4297868a07b43b841e98e0a2e4202ec8b100b904165b29331170d017633280bf052e43ec45a919b056a0ce40758ba915b22dbc5ad8bbb03261434738881915ee22645508aa31406255c0f485e7012a018408293fd0c7a07243c984b709b6562466890bf22ce01740ff862106ce5254393450d96de43ec56c8ba917661dbc21080610c7a0d1425b96a88843226c55189571766064c2f380d101ae2bdc04a9763193207240ff961f0a2a31f2206cba12c3e2e7a19cc2b5116a0a5c87d8665017e09249af86610c6a12dc20688cd06720eea1d8c59b0c050ad68cd88b5052e43ec33280bf056a1a443ac8639096e01845d48ad916de2d6c5dd8b91168a064c1d88bb31ce22bdc44c8cf30bcd0ec638296df0fea1fcc28642b5852e43ec8cd88b50cca02fc124889b15422a6455189111aae255c56c8b6f16b62e445e08b45228e0ec4738822b15ee23340098d531cde07240ff810511b20ad4296887109d2018427181812b163d1c4e843b18c1a2f045dd889b15423b7c54c8bb307761fa49b7813b0aa212ecb0e85dc852f199405f83b1052e466c9ea8b2d15b22dbc5c8809f0c1a340214bc3b116b6199405f8297116a1d6425b84211c4e072444d8a9b19ee2eccb888bba88431a4431c8b2d17522b645c889b516890a5e1d88665052e08b480f43b18cca57745ad80bf116a466c155c89715362a8454c8c1917e22cb456c8b6f168a2eec79b830d0556483c244820f151a0bfe858892e85d74db45d9429784561d0cb518755039211d212bc08904ad099e91684111046138c14b863c8493239470d822b104233d440f808b028e0d14b9281f6847b0d84acb80bd008251542c9800f0c62194c66d4125805a0bfc31e84d72dae5e14b7496eb024902fe33280bf03c72b641c78b5a817f0bac379824911960da4649808921f6099c0f1863d09ae5aecb7480bf01ee08f41d842678cca096e5ad838d15ed095e26e826684935a441248665099e095c0e481f108420e3c4ca88b10ef5095e175802d005e0da44658665099e0154456824904ae208c296959484af007c380825b04ae08649b344218cca133c45684110dd6072421081f10c7a2b3c25b9510915b092433288cb06d243ec19f88b103921dec26781f1132a0e3c5699439159d0bae33288cb06d248b487d8341067e022c01881ed099d0926375836911ca0924916834111ba022c67a42498dd64f54458919b11ca232c1b4802d005e17dc40f826100aa237433082eb0492038c456424991ca038c124884f05a2537a124c87d1106092437a425b803e1c0412d48d18aca003a178c41d05e1232e332874996b60ddc596437386e62f2c3a448bd834a19e4084404794ae33a44b980470f1122ee505936e916f44945f38bc682cf059ca0b445d831a4dc203bc45d00ed15e63848bde886710cc2bc48b395a2117c1c48ca0915f181cba1432d807a0cb2451c79d272e0d12004c40507b600242bf4871aeda035a229c03128620d04347845284a71b644538c3d05f22044046849884a3094412987bd003d209eaaa800e8f1b201c0ed87888bd7239c238965708b223742f595b683eb25c40fa4671833219c2362c6bd08ed0bd647482f5153e4d142f98c9a832b25b40ca44018d921b14200890913951dce3628e290c55171e7c586fb0f550bd6474975d11ba0bd47a841298252057a2cfc6eb0cf218d4271836a8b0b1e1c3c68773051a5cf2243c2fb19ea239c24342a5834a0a94413446f99ee32ec2c242a591d20a94415859f0b8d067e414819f081211ba338c0b30ce23f82152c2f5054a5d723edc6711fa5121e20d848681d3565404380e8880f101c2049594825303f43de82fb02511e6e30386b327b9171e4748f510ed50e1e45a966e860f1b5cb5a4283870e2bda0b4c6650b8e3b6c07588712ab6171c0b4949b2c7a331c81c849b024e13843db879b03921f9c5e68061117e116c5898e3f112e2a6c67e8a6d0666222c1838309061624144e4840105062eec7d787da90e314943db84e1179a1994589886987122b622e3c7b72a1219d405445258f6e2c42274c00f30063ab4135959486732d34738872285fb241450b42c38d624a4436d427183e20e54ae942419dca0a243309241223a449c32b94fb0a1617c43b1421b8e2a1c6c881871d051219849208635224e34b4434971704361f5427481eb04e108fe38d829c81c717c401f88e511ba22d4916841d292a038c22b82fd0dea5b2c2e3888281c717c401f839506be0d84120904b2d9608fc0714241872a17c4120823b1146038e97587670ec2038c19c40f58076239446e85f92b6e0b0c44182d101e90b0e47285f92b6e00ec46e82c301eb03d48cd86950cd20d9c3b580b52b450a7647288dd0cc24d7c31a814b0cb634b402a85f90a4a0a7232dd35f02961984472865b1e8621c48d848ad86860ce43b394dd0d2903d63b387612b4603d451b48ab872e5ab2090c121252d22a6017802b0dfd229e36c86dd0061171eb8985c70b4d227647887670eae) (ReplayFast.packedGroup 6 0x2f7c600838316265ca41b3835f15b202541b4806f031a034205bc66517022d6c05b825b15ee0b94100928f269d02de3328f4315b209c41c780b707be2c4a087cb6f0cca2e044498aa11dbe176c5ad87ef15322fc460c8b45165a0ddc1868f3709123e2c8db90b52a76247c1f184c481af1c440ab8e5e817300ec3328893153633dcbda40878972155c2788964807700ec3324043931e247a01dcb5b017208a440c8ed9116a08ac05c82291032214401d80872eca18648cd8ba916de2d14b378a0b07be08943d88f2f1126453442f804315362a845528cfd134e421c60c89151bd6043c0e4931b17762a3424f8489125e00e449f8905134a035c0e89218847f4cc45c8423d86121872115c03b162508a604380ea821f043c51441fb89f6154c4b240e1885e455206bc19113d502fe35c9276817300ec04388b5162619945ad877d14162d145d980eb17521a2c54d8cfd1bd619548cd40998572002a043c0bf0dd60264472822926be198488e808701720384a7d8819047e1d92043d35f0dd6035c88f829d010e33d2070c229017e02e407086648173198437580b90c69038601d86eb0452198431a84b7013202fc88e935f11ca22c407094fb003e003425794330ed61ee432d802b1c3607ec3f3886d10ea08ac77c8a9b19ee40b45d9422b84320952114c8b5116200ec8cd86652eca04165898b91168a2eec44b860d0eea5fca06bc8e50dd619d4082409981324d7c45a80610cca00ec06b41c5a36e2eea04cc665013219d4833803b116a018406b41af8f1e127206bcb1316b61df461040bf8cca22d401d8f25017e1e0c5898b5b168a0f7c44b8a9b19fa0cc4030966c817f1bac06b8675017e2394082c5f923f21dac0a28638817f199406b86eb017e22c401d9081214e12dc34440bf9162035c01d919b1db602fa06bc0d7116a06bc0828664835f2394375803b26be19840d7881911ba052c8fc85fd0be257120d7c6610dd618d447280e1095e3992082d74100761e0c44b97df1531035e33288b1116a00ec792875326be01843c18b1316b65a2c5a240bf8f062c4c5d98bbb165a2e443b7830524f500ee5ad88b1007500fe5b78b9126622ea201dc0bf0cca00ec91686f304ce00fc12b95dd01ae06bc44b8a991aae324c0e483970af610448cd81c508562ea45c881e90c1a4c2c04a836503fe041437c8b6e838b2a6c5528cf7122a2ecc5a28b6f17222eec5d4867b0ede5b020d7c8b10076104491686f3007e1994aee82672336056e5d98b2d168a2e445dd830d0c1a4dba06bd691007f2d6c8cd80d7007648b401f86f304ce10441ee8665017e225c54d8a9902ee270c458879117662d145c88bbb01d62ea43b7860d05d207a4545854d07a21a9201fcb5b007600fc0d7919b116202fc06b8665245a1bcc44b8aa312ae2a9448a8a4d1536270c4d38641069210441ee817708562b645a28b6f17762ea40c9815b038a0d3c57b8395047a04920e2c5d50e0e1cea0d7c0d7007648b4379841107ba199405f86910b26466c44b8b5b1532355c0d7817715b22d145b78b91175210bc382932f261624a427a89b082ef2a9448a8ad92b7a119a06bc03b083e107402a872d007e00ec91686f304ce10441ee8665017e035c45888e52336207c2fb82610cc2225c54d8a99154a29b448a817716b621441a48ad917662d145b78b91177610c4217860d0ede14ac09d906d062a0f3c61485570aaa2f820bbcb5b08ca119c16b818111061d9c2e688a481af026401d922d0de6099c33280bf0cc222c417840b788ca119c0c3845c813322c43a9403f916200fa02ec09916b500fe332803b082200fc1ee974117522d6c9398ad8807f00ec208922d0cca017401f88e504c22d6c330969515322fc404ccb2d15b22d147108b9080bb107c20e8054807f00ec91686f304ce1d4c3308635096e1f0a01dc8b1017e22fc01d90fb0c2e383479c8bf30d1500ee02e803b20d208ac01f86e11ea60264331863b09a60d1414b81e72dae315432c96e90a0e05dc393403f80ba00ec834822b0cca18f41a284b703925a6a01dc05d0a22199405f808b01321e4401882ab045602dc35886e10c6600ec79e801d007e214444a8aa3154a293448a88b517522d6c5d98ad9168a2bdc0c98d092c9e0adc34b403f8cc60d6a01dc0b70dc20174155808b01321e440188665017e03ac1dc88b5119e0ad40f687bd05ee193c825887f2002198c007827b0a0a00fc01d95150e4e197205bc05d055608ac04580990f2200c40308665017e429c25b80b71e7a22545508aa31832255c5d48b5b17762ecc56c8af72c3e064c06880d7012a08a462a84ef1d9902de04582ab00ba026485387910062198c05b81e70eaa03ac67a87bd05ee193c0e2826b04aa14dc2938881235e195a155c09906ba02fc332805d1db61bac15590a681330ce402e822b01310d6e37b9138845708ac4b3874281330ce445a805d0cca02fc075919b112e21442888a991546355c5268ba916b62ecc56c8b91168a07a40c9860d26164cbc09d8c570e76456c04c84fd05fa178a19cc05d1db61bac02e86752e460d6c02e86eb0cea02fc33282f18c6a0aae25b83ba80bb22c402e8f530cca02fc155808921f60bc445a82b5912a2a645f88f38855701747a989910dc21bac3588665017e0aac1a48f3d11362a8c52682b5096e18cc1a281c9081a)) (q (ReplayFast.packedGroup 6 0x1acc72d80d1138e188c31284c100925d945898099036d01260248ba916b6070c359860710a20c640c0937b1cd21a7408a8736830301245b78bb317522d6c42881e90e0e060412d838f06ee2b640d68b2c830301845b78191269a09c457b818103262b641d687da8323064409a808f08d6119c50982af125509c63b7873d1efa1fd46f98788836f33dc071884b19161dbc30f81b68457190c1678720836f42d44e3830b24a6189c192961e8363182c3048aa118322a6c67b891f269227d485a8c450125069e24f892a82cf2a6c4e38aa118322a640db92e305de0f2208ac5550bc601d44a18a1881c7383c0d840999d8a55c2043c0eb0047008c33240738c0e1dd460884c71b6e1e1c18a86bf0806294a013c16708860af404c4023916200ec5c0919b0c0e22d45dd80230efa282c8db402380762e0401180e31032466c30388b5168a2eec5ad80732d46009c12d8af70f5e1dd444c91b716de2a6c5508a9915460c546458911140630646ab80871722093456c8013022a1f4416f948709560724147879d0a2612dc3d1851e822b181c00987d1022a040c31193110b0e08aa08ac4c3097208aa043c4890eea181c27c80870fc23b34388907281c72ecc5dd876f00762e045ad80730046214439688b504e2466c30380e31132096c1c7838d15b220bc1c58b9116de045427c89ff145629841a6922b1e420aec62b80f582ca174a071c03b1702008c5dd8bb3116a09c48cd8607168a1dbc5ad807311ca2a6c5508a99154633dc64589c3138e306409d8315022a17e413d80e315ee40d4a688297172219a4109911d034e2b6422a871b0d421ac407a4297a06a383c303876f052e1e2c3138623026e1dbc9a48db109fa259214bc4c124a6241408586bf186e46ca071c0230bf201cc47287bd20f23d8443e82c71ea2038c427427b8ede1f9c46982670f1225840e4976315ed04566458cf700762e04011919b0c0e2ecc03988e516de3abc6ed82cb0c461f9c1ca86b111ba04549164271968a1dbc3be8a0b1626226454d8cf719fa271c30f8e0f1096434470942678fce33d43c3812724a509560ec86070ede226494e8a9b06120c2c67b8c8b10961e2c0cb9252849b19b41094027ad4620640134213ae520e5c1f841b19096247a0cbc6070d7e54b2097c7e719ea1e243c3812717ed045637a845681971c5c42740738cca22c4037c03b116a466c5ad8b81165a2eec5a283770171009e8ee92d8804719944588115116a00ec0118b8120422f045ad8bbb15ee2d147d78a0b16263634a9782e507be453454d8aa10c12182c0398cfd1dbe1ffc8964023822a009c065806f0cd2008c288872d00762f0409784cf003a2d6c5c08bbb15ee3ebc3ba889505ca2a8463f8edf09de1fbc84581330ba216ac30385433002043a097c637030a208c26f9552822b032c45a8027004601bc01d80d511625d945ad8b8117762d145058b1307be46dc949860715b2035e38a8ee4819722c445a803b2bc2032c792878316b62e045968bbb168a2c4c3ba91b7112a181c08a40cb80de008c45a803b091a1ad48cd8b81165a2eec5a280b98c0e553a013c06f0046093401386650efa035412d40278cca0934011806f0a221cb401d8b5b17022f045c8889715362a8454c8aa519fa3b7c6ab891503622d1412a919b18ae02e457b82e5004e04bc06b8e5d21161ffc08793e50bc210bc1fe40b98f6e035498d8b13039237a2013c83d112e2a646ab8c57154a245455089111dbe2a6c64582e5025e035c49589691426084c01383e1017211ac14781970472192406587a32559084e48f826104263c3212ac1b1168a00ec5c08b91112e2a646ab8aa118323b7c0f08bc116b609341a4806f0a221cb45dd8faf0eea2ffc8db8c612ce21fbc189831504aa240416e82e525d106c601d8b5b049a008c03788b1170207845c8919b112e2a646ab8aa118323b7c54d8bc10a221cb45dd8faf151a59c45ff8c570fde06c412a4261a51a3f9212ac897154a245454c8d5715423b7c54d8c8b0ffe216c08785e12516284c21682b9125506c60dd834905ba0b9457b81b104aa25fc589830b120109562088e70849b008c037824d0f061ad42468372849b1994458803b116a2eec0f08b2d2a9e2d12099c7150cad04be1f1846b025e04cc731422b8242247a06bc42d01ae11a2087c7ff021d084e2c6858f1cad07762b485a6836306ec1094023916201bc01d88b503ba19945ad8bbb17022f045d98b450fd21dbc0118a0b16261df41ef83bb1c8a3d548a6402396b60c640d886410a22008a0eec8b5007607743328bbb1766078445d41dd916a01bc288872d00760c643328b5b17762e045e08bb303c22d143f4876f112650e49b78a9b15422a641898cf714da3b7cb5f8e0f09824a5c4bc8a1303ba178441b981483bb093478682e303b906c612d838f06ee2b644178b2c80472f046328bbb17661dbc3f48665112a39141dd800b15362a840d88cf71dbe306401197370f4a245c0ee89e90b7508a63818ee080df22c403741d199ee322c4e3977d188906363b68f8282af1c64020410f9fca216a068c60709923c4205cc5e126e2217205bc1f10e4501be5dd88b5007602e45e0866516b62d145c08b6f11262a8454c8aa3154a3b7c60c8957122a1d4c7d787ef0bb6043c3ba848918fe598427784f303fe02dc2158431085e) (ReplayFast.packedGroup 6 0x2ecc5c08eaf15b20474ba1838900e2226436d860b153606b667b8cfd025e401446e41958f1606b4621416980460bec47385c520964e2416985f719364dcc1b5411d96262e0475788af15b1034e0ce844d092d030e2238494817f0124332408396361a8455f40738c0e3a12035c76d060a2a6c5508aa519ee33f44d389c314da271c8478c19109a54e40418615241e24048469605022607941ea83e91b6101260118073175201240618b8100d64ebc03080be80d72f040698af711262a8460c806b1659034e151802301a60122061c2a3004601240398ba9053e22c48cd8ad9177606dc57b839111362a646ab80c3165a4ebc05d839300c2022c0e481eb13360b140078b6f0f2216545c8945b0f69030e5e08391046902fe3cd919a80d75a748264049809201cc1c34049a336008c0398ba916260a8c03580bf16de1edc0618b810c0e1acc4498dcb15b2006c13d8048818722c40b440bf9782008c0398ba9162601ac22d88930bbe2a6c5508a991546322c76f8c191aae29349988b91017e2b6497f8a0b01862e0430386b3032e445c743873d022a1c240ca40c391623a6cae68bba817f2f042ef82250046116c05f88b117763ebc5ff828b10b6176c156406b80d6466a053c4db023901ae15280c511622eec5898b2d0f060a8c3bf8073178201ac13f823515ed01ae1828ba91702181cab786b3112e01ac54d8a991546322c84782ef138e2fc46ab8a4d120210ec06180a684ff22c45dd8b13165a0c143c182a300e62ea45e0816916de224c54d8aa115322a8c60c8bf1149a3ebc546920f1d423e2c13f861525421bea152c8b117762cb45898bc115b237645508c192d8e01cc5d48b1315b237645508c191dbe2a6c67e8c8b11622cb4151877f178208941528b8128f201c47c3828d1f5e3e2c3b981df12f225f485a9571124d0a96112807317522c4c56c8dd91542306476f8a9b19fa22c45dd8783165a0a8c5e0802308b605a45b785df1f5e483c8c0828b0bb6248445a8def16890a8e5e08bb300e622c45dd87e900310a7e01183a9082e48da068c0d116350a761c98f7b104e415c26b95ab1ffe134214bc2cf0382521213dc0b5180619c4940862884e301843d6424783a63a7a11ac2351135090e1ce83f1212d070e0118747220503beb338af680e7008c47480ef00e622c445a919b17022f045dd8b451f5e181c3ba8243011e2c4c505979b138e2a64530889903860a0c1c48b9115b2352c0798b6e84871dd4596830d2dea271c57b8a9b036e5a9a047c08f036f008c069c41728d9015e18686070222025c0328056811f008c474841701760e4c0f98d710346034a039c8b1011e03bc01188e900e62e045e08bb317761dbc7d782431626070c44c89d3036d070e0e5838903862b62121c7e90ede2e040118417233622d405d83930c0e2d140e48e4114a6296c5458c97062a597c35f8402838706949fd857680e7023c0778b8117822ecc5dd8b2d0fd23ebc0398783162622641828a9b13a62a32039cb2d1702008c8cd88b50c0e2d141868073151a2dbc54d856d06fa22620d7cc8b19ee008c20b89c72cbe0cfc35881c920ba5a02047c8b101de008c8358b8117822e440f08bb31f5e2eec3f494d516de023c58981b71132072c1c481af15b106de54c979b0485023e0778b8117821fa4a6a8b6f0046105c8cd808f275e02ec1c98061039222d45fe8c43168a294c52d813b14d62a2c64b8c2d2cbe0c5412f83d6811f2cb4026837d011d06be34182a505e906b63f387851cb223720adc6071f9503be01188e90dd603bc76d815b0cc2091caca8cc72f29056e01180ef11d2060476d919b116222d48268a0b17223ebc5878b6e81df056c01188b111d21bac077935f0cc218d425b81ad035e1e4488f8c9b06d620acad5829f09220da41dd41af8cc218d412383b10ec21dac38d81a51a5a17f20d6c66126be1bac01196810176022c2d2950681df466c45886eb116a03bc8358bc1035a19d48268a0b17222ecc30687e9238247d20d6d06b14162e447d7962d16dd03be0ad80230dd65a0405d87e703920a8c0778bc1209a2e445d98b6f2c8a39020adc6eb004623a40ad86610c6a06b476d84e3048e331c1b541ad8dd6056c3308635096e4d7c030802311d222d445881ad0f063c940d7889905d62a6c3f38fbd19fa41220d7c02311d21bac45a8f250f06198431a84b726be01845d68899153633dc67e92e10f9a1f9c25241ad8dd6056c3308635096e008cb4087e705d5056e458815b1db61d4a0c8c60d1721056e458919b116a056a083c0230b3e19e40d7810683031a0401140a7814e059e38492a10e71029e4a38bdf014e128a08ad0872606271a089c7070af103465728f652ba24a52047c8971532355c08980878eea059a037c8490dc501267368b90807716e4351402391621994037919b010e012440c8023007622d45ad8b8117762ea444986b30c0e2d144288a9b15422a645518aa51916270c60c8957149a245431286230386018425b8775151a5e6c50583150626554c7088af729a2023c684869d22d601d42aa8440811f2bdc0e186b3069207a43828707030a24bc4858ad9120a28640c9834f097a023a024c0490cc9026603d83428093224c01d8b8100462ea45d98bbb0ede2d6c0438a9b15422a8c5528cf7191633f44e189111832293448a919b0c0e))) (q (q (ReplayFast.packedGroup 6 0x36c03086351e4a12dc57b81d9066626bc607878b0ede413206ccb1300d602e40118059009211e4077919b116222d406c8ae715de351428740d980d6008c02c804908f203bc37588e903b20474444888d01b2327208ec06b00460164024847901de22d48268a0b2539036e01186eb11d2198406d8cf511a6068c6d4876b220621d429940db8dd6008c330863524824f1c23c88e911ba0dac20d87911ef2472c2fe40b99162199405c919a81b333dc67e8194817301ac5898283176602e457288b50c0e35145b140b980d62c4c1418b8117760954589405981b202e401180590302239c05f4059a336199405c802301b2105c02c806b08b6012442888b501b658e41b48bb317522cb457b904d168a2b640b988990c2a184c54d8aa1153233dc4888c1917e240d408e80b9004618345c880d9082e58e456c88b5168a01ac57b8059165a2ea45d980db06d2214422d87030e0e04a40098b6f0cc6323475841298c261854186812906a20d4c103820301360bfa094c439086e5814276970b12010476186820b261a302ca688189107e5814276890101db073c11940b98cca01ac57b8059116a22c48cd8b2d17022eec5a2837b017101ce039873481b301ac1c34059817e0364011839301b64ebc03080bb082e239c8cd805901da20640f581f311ba1ac442983eb03aa165c2d084b509de2ea40f48b911ab22e02076c0bf004603648cd839301b6016445a93af00c222c403580ec820b008c1c980bb082e239c035974b09220be4a1240ed82b641ac5d481e917662e445dd8af7168a2e043598a591c9a20c450e8a23133a04ec94b8c0f22d640d448f4059817e0364011839301b602ec20b88e700d6016440c88dd052e214a06dc023082e239cb1c900f05cd016601180bf01b222c4473839301764ebc20b919b00d641ac14b8ba9003a193405e80592f5a5e3c0f38e2b005a0dfc06d88dd0fce1f4c43a8bb317022e8c5b795f90a89036633288b500d6538406c88b1116a466c03582830209036645a806b29c22ea405f802301b222d4458919b00d60a0c076896717762bdc5a28a0b16de46dc44c8a9b15422a6467e89c3183242eca688489045e04746f78ad90cce090a08ec6130c2a24048468db102260792080c775040236c43ec40ed916222d48cd806b05062eec50580e3a3722e0206cc8b500d653848cd88b1017e0364332885100d6008c22d828317662eec57b8b4514161dbc12a81d91702226454d8aa119ee33f474f89110f1240d433186670fe62dbc56c917f20124194ac440d9916a466c458866500d62ecc5c88bbb1626072c505850e80d702fc03580e301b2008c05f806b10321ec49c488b105f603b4094815e81b3008c05f806b10321ec49c488e705f63f641cd95ab092236b464d406b817e01ac06c811d020204bc5c8410180460404a8e801f035904be0e1811d817e008c06c810100d60e6c458906b17222ecc5b7919b0c1a04bc08e8169170104be0358b910c1a02fc27c8665177604bc1a4822514162c4c546927b2c5a06dc43d8a61071220fc388837881b302fc03580d902de2e4406c81c3a33622c445a8f250cca1e0c3068b628253008c4738487025103660358b9100d602fc01182fb07362ecc8cd8ba903d2239c30688b120d606dc20b8e2b01b216a49aa8b812b5633d40b48fd90f7a2dba0dbc0bf025e1834332802305f6239c5058b13138e192c7908a9b012a13e444c928116de0e243de8ad9090e412a0d6c02311ce105c65385a926aa12fc0ce8cf52b6e4d6a0b7c02311ce105c1d38ca70b524d5445a816f19ea17ac01182fb11ce1ef468e8129193619fa0b4c023082e1fc20a2c5232216246a097c0230736102c2228d8e823b008c20b824881b3008c17d88e7082e58e47bd881f0cfd01ae01180bf11ce0bec06c806b10321ec4458938901c603b40d6815e81db008c473881904c5038e01188e70f6222c440c81690749036601188e7082e0e9c2d48ca7116a4d540b78cf50682237419f81ed1ea25eb407680ab042617aa035c0bf00460bec473811d01c622c445a919b20d603648268ba90cca2c4c5d98ad914162d143dd8899153633dc67e89c7210e212c6f7861500d62cb41cd812f0cfe2af424c87e719ea051470b8786825f008c1ee8c9b065e15ec0e9883880d72a6c67b884b154a01ac42687f317f1036601182fb11ce121c33383b3035a03641f880230cce0364127919b116a239cb2b87270bd6195c24c8d2d11aa42a206cc02311ce124424b8c9b11aa42a436a859b01b2220c8e28d9281c7047405f802311ce04bc24388b120d606b45d48bb316de2e0475780e325fe282c8cd86070845038e5dd8b130cca1e0c5968899060a2a6c67b8c8b1096311470781d32eee1b2407190b5138d06b613d8128825f047405f802308b622fc0d688b120d6057c3f38cf5024e2eec5d4866516262ecc5c08ad9071201c444c8a9b153233dc67e8d51025e4b8442583310c365e6c200415f80460bec3de88e71a3a326c0af904b11ba44d416997ec825f0c2c09741ad817e008c473866516262ecc5c08eaf15b23764ba18d65071201c43b68a9b0c161ac40d6411d804602fc4738101036e0474375866126be4f1c31a8235038636a47bc42359cca0cb469641b78046069424383b30cda10648de836a823b02fc011810111ce22c483586651626) (ReplayFast.packedGroup 6 0x41e4788106823b33f45468fbb1071038e330874701c5041e23d88bd2a9103f605c872d002a186444a8a9b162641645dd40c191e2023caac907a80e32c4c08e80b90e5a005430c889515362a6467b8cbb19fa355c8f58af70eda07649598cdf01fa2d6c1fa8dc505360cbc06086610cea22348a78b9116de315c03840fd912a2a6c67b8af703b2337c5e08e950fce31d465d92b300662d148f58a991aae2a8460c89110f96186422d88f10afe3f0407e8c0117222684330810720621bd45b781310a2a447475840fd99ee076466f876d21e232ec95991eb0c1a3f044e3891f01fa29d462b8842826323c4423887d10fe17c4054412f87f2089a095c311061e48ba08ec0b90e5a005430c811d162504a68788b2d172a0c141058c0b1d12058c197823328ca20fc2764127923e36c44c78264823b3fec835889524ea2a6c82c8aee820f023ca8686e910220be4082808d2f76211a082c5f920ea023a07ec76d1a9259c419d40ef90021b0475340e3a206195a06dc3211c46271a061c8f12df6440a060c13702720cda02bc1a300ad02ee098953c816304e43c49435051a453a054c2f30081005600a86648037181c08a4015802a006c039c0230151006e5c08bb3002a006c58980b91782579c5ad401b9766006c58980bb00e61e0c141838901062b6200dcb13003601cc5d9401b96261e0c141838915b21a0c0d2827b01625e3400d83a31722025403086050eba35fc27784b70a8617b42f980410a6a00c40a5825c802b19945c08bb3002a0304bb2878301862c4c06d83890176224c65e8a9b154233dc64580331406038c36380d90f023d3c59892ff1589038e56692ff1671036e060801501861e0cbb28b1300461db45b6838915ae2e9c87e8893153633dc05d90f525fe074c18e8b43028a0caa061cb811766005406197650f062c4c141838901722ea456c80d90eda1efc0f0906c81b31b1c18f831b1a0e32fa061cb810183008c00a8b1301822ec4b118b9f22ee225c59d8427153503060398b12817f23c40d295f10aed005600a8664810702d4940857680e3224c5508a03153641b48f3830b004b00a448f8a1911fe179425d84f30a35005600a8b771602008c5bf872d11262a6c01990591ebe2cca00acbb31626020c00a88930eda02ec54d8aa1140601c465d9411191633dc30f91e70f060a0c1c48f4f042a2b1200ac0230e5a21445b690fd0eda224c7288a9b154207640e981db19ee322c0e88a03111a3d3c85a80251232284cbbb92df02724a4c00a40bb81761db44498cbd15362a8467b8c8b140601c48f386051e9e2d7a05dc02303f22db487e876d03a22a6c39440839626020c05d807380e602e205dd765050623dca5780fd0606335a05cc023178d020e0418b12811f19a42fc853d0ed61d44881408380462f1c56c838900e7224c54d861f0eda01c64498a9b197647ac67b8cbd25a2247c85a906d0616494cbc593e080d723c417d839b01a6094442382192db65a1a02cc893204a2a6a02bc409018501260118bc717662bdc5dd81d91011008e02b802300b223a4038818100d6020c02488b10e7e1d3439988b5011e03048cd80730e49020e0118071082e016402b8819031e5a047a882f903e601fc45140718046016402b8071010604ac05f408380b2015c03881070dd601ac1b64071817e199445a80711e4a1e0c8cd88b101c62eea038c06b00ae01640118819031e00848cd88b5116201c40d2839d215e10640ad85c10e062c4c14188991532355c5b3966528b101c602b8059004620640c7919b11d222d403580ef01062bec5998adf15822cc43038071112e372c54d86b10d7e1aec6458cfd11ba189c1ee84b9066e475c895408380b201ac07788b10106226454d8c8b01722de422f82c28173466c08e806b01de5994589408380ae01640118819031e01ac077919b116223a446e836b010619442e084810d5e0d7c2da81ff05a20704419879d113212dc5508c190f4e59847b28b0b13a622ca041c5f70d1e22748de819d090a5b2c34a40578cca016405c80490106015c5d940838046105c03586eb1c364f1c67a881f0116051c0fb834480af008c02c80b91162012445a951d233601ac06c80832016015c5778ae515be2b743b7860729d1020e01180db020a1714b40405780b202e40248023116222d4a8e919b00ae2cf45998ac10ede181c44c8a9b19ee322c0d7903507262c5417792e30d42099c0d5405780b202e40248023116254748cd80bb0d623d4406d827d023a226454d8a99191604ec0418b7915a22c9402b86a08107226454d8c8b253a05cc18a80828177016405c802323365a0405d811d8c0e2e0205dc0b9009233d409387e71162226454d8a9919ee02ea082c023082e0414241844b220611f206cc0b900b20124011951d023a03641c88ad8823b01ac57b40d980b202e402488b5233622c406c80db168a056c9e2929d1775036e37880232a3a01ac9d783932f1e4eb4b8f933e81b3016405c80230092547444c8a991aae2a6c8cd815b11d222c445a968119ea068c3af870301b22cf4599961b0ede0e4c0d740d98092016405c80232d0233d409387e711322a6c67b8a992336056c45880bb82762d8c011888b061a0c543c487870392075c92980bb163502e63328bb300d602e40118059009211e407786eb116a2c4c06c92410cc2)) (q (ReplayFast.packedGroup 6 0x1af402980b905122e0435e87af0bf22e4447b819f0d2a17240a484b7193d015e58980b902c2059c0038057089204240598b8115b21af4943405783b2001c0b3816101222dbc58980b911e2015c5c086bd0c0e225c6e58a9b15b2322c67e92ff034a067c2278197281e445c3118b2d15ee39f425c830507ba44ac1974057962623c433080fb00ae101c376950d02f220a417c8bbb01ca1dd456c81ad1bb21d143ad8aa12356306441981cd0f49033e47880cf11720becaa4817f0dda068cbc8814282ff033c414803103de21e20a1c2fb0f62033c47880410f8217c47ed9364820f23c433c81db020e069445e80212a92079473e881d05f207d402040b38e3a0674478866d016646d43b2817f0bee050c0e541098e3a0674478866102121d942fd97ba839b13bc9c641ad8932125422283be81cb23c40d297ab1cfa1254020910301c9015e330840711e2364489386390082111c28582f32fde015c2fe40fb8cc223c43d8810705f607346c891270c72015c191409183da1ebc47881ad03f2024400e80fb0406552423f937c812306b433482890f5e17e447885490122141c0e5804105e6015a101c8f111ee069473e910283f306b4334828911e2033c17d8f5d0396068c4b8805683db067447885f90e3a19a43b441798dda20a4a86866111e2211c8d585f10e82010413681790cad0736a8682f90dda20a442f88871fb21d04285938c8047198431a84e3224e4904120871b004634b42b9880b108e1f94aa69716835b19a42fc88f1270a1d840d1910310520bcc447419f91e2033caa4847a82cf15fc0b0416589fa3584957816518c21c4a07bc44511e206941ce90ff2be203dcbce849282c302e4332806980d22c4a094c8f10f5e17e44058011111e067438c82f9114e1d9a078c8f10e2a14f407886dd105103c647887150a7a223c17c88a6813f23c444895ab092d00464058130800f199400381d90efe2e0405c8ba903122c4c8bb889721d62d1454d8c8b197605840d688c7052203c40088bbb301a006c7f4401190a21f2c9c0858d10c6188a003c665013e004400380b917522c4c5ad83f519821adc7f44007813e0764003889701722ea45c8966f02522eec3ba85ff079a15fa094ca991aae202c76c8b6f266215fa003cb130c82116c04f80110c32076442880b917522bdcb378357112a2dbc54d8aa115322a8c65d8cfd122230645f88957149a3f0c45c8bbb0eea1224a68819f172a2cb409483050a7207340b38a8d09e60144003419f975202e497f8ad900263fa406fc6b709ee3e4204fcb130172027c06f8ba9168a2d6c3398de4813f027c5894117891e17fc600409f8172027c08b80691172225c54d8aa115322a8c65d8c1917e229345d48bbb16de2cb47e18305241e12242bf81679f221adc0b383aa813f076408b87b1044a1444270852922f2067c44b8a9b15322a8c5f88d5712ae2ea456c8bbb17222cb47ea8775013e513c1828355138e183c10786110c01067e3d88b4a822f076403481ed1172225c1ec8ba917762e44275857e80fb11141cd87b1033e3cbc42f96bb00fa5ba43cb811703ef138c3e041ed888a0e6c3d892ff2f0a52dca2a88b910be0a6441484092d563dfc1ed4069912a01a454d41e5aa1a069445e954900621e64b07828083b711140d288bd073a532a071c0e3088a076c2849786823319d42fc83992e3606849c781a3003a1a542e48fc7155223c433a938f0bf20e64b8d81a11ffa068c423801d0f3e04620edd8390e8e5e7a0ecc0250cc9008e011821a83ab008c4544079804601e20e9c0230fa9074601186fc8397008c37f41c38046203a0e0c0230d0d06de0119124835f008c75541ad80465fd20d5c0231f2d065601187e2831f008c3954189804608820c0c023177d05ce01187c682df008c87a41698046558a0afc0232d2d056601182788297008c397414780462b5a09bc02316d9036e403859c80d70564258404980462ec47c88b9e804b2ecc0118025112a2a6c65d806b178d00960118025002a02e43b68895153633dc65d8145162600cc5d48b451f86030448f8049172222e48928789118a074c06d40fd938e3184369823c8093030444a8a9b19763f0c0198b450eda33dc0a28a9917e22a8460c8911009203f409b8af700162cb422288b91b562eec0ff884118d9002e7df8211001504de3b681d921e103f6011876d112a2a6c4e38cf7197605147e180c10052283c4938997124627bc0198aa1183229b430c86ad224a2eec7fa87891f22128426581d309121f7a061d2ff15b1030640286cb1d4d01261828b2d088a248c11e849b2f0e22e402440718c8a31f2012c72d002a186405c802516262f043b68895153632ec8f58cf70ff62f7479d8cdf118a50d40e981391072088a012c0230172009444a8a9b197601ae5898b5b00661ab445b402581fa11dc58980fd00e202e400a8c9d0eda33dc67e8033168a041c56c81471722198406080c316de37647128aa11532280c035878d004901ae56c8fbb264a0c140e4806b165900963b688510e5a248c09b91e7138e0c2c11e8025097613cc2a98962828f051c44c4137911a04da0a3ca991aae2a8460c876d05f623c4112860d1516479c6309147060a2cb4273839b09f2034c5b788471eb9051640388c5051a1e22061c6611f8e1bb40d18409018653f209bc2472161) (ReplayFast.packedGroup 6 0x3044e2854f1d12302c60080638b6e581201ac035168a00041f2803308b65d0444a8ee70d6257740bb403580662d145ad80631766225454d8a9917e22a8460c8cbb006a0fb41f78b2d00e62ea43b6830d10a20304a13800b138e248c49390b114f61b9203ec6df239d018e00083a7112a011e0318a9a806702e40238b4507ca00d40238895153600cc5a240478002011c03b889515362d6c1c98069168a00d41ee83ef07da0cfc1a081c900c22ecc56c8af700fa266c5b7407d8c3214445508c1912222a6c4e18cf70c822ea457b876d14aa43c435b80c118ea036c49189f7022627bc04991f721621a7203bc001052e324a034c0010726018a023c895153632ec0238b4527e60f947fd803508ed011e0008895153632ec1ca8067006a0f741a08b5b104e01a47fd8047009101a60008f7b09ae0ef4ad5905680cf00041ca806388ee2ecc023c001006f41bc5dd403599821adc5d44033997603949f9402586320002003c6c10d86247c085975480031994003800116b62c4c05c8d8d153632ec5f3968900661ab2000c0010cc9005e1058a9b1532005c4e38bf1107606f41aa4001817200045894015a7461a7c08888fe8003051c0008783002a0a0c1c4802500ce030c56c8b910c1a00d45d9889301e62a645b78d571c160254c1c40358eda1fec0238ab1118a0c6c1938e3a804b15fc0334001962600dc03483c5004a1dfc0a3801508b6225454d8aa1153232ec67e89c318322fc46ab873102a603bc7e080fb123e248c03e8a0917221834b38823d022a46dc4e38035020200044a68b2c80030004491823d12122504493897d1802273c56e81df00c6036405080771a6104060008923047a24244a0892712fa30044e783c50efe116c11281df00c603641998b81008a382c03b8b190a4a2afa03bc07723b610fa03ec14700fa01a207dc45b0e5a0f1444a8a9b19763f0407787311532355c5508c191dbe270c1a48b910c1a300448f8923139e263c50480fb15ee01f4b388201047a24148db8269006a10f4080870f17be0b6c10482be8203375c62b8bdf05b6043a01ac60d006a1c44086916881f7225454d8cbb1f821cc40778025124e25f4491860d1532355c5508c1919fa1dfc112807d2ce208f408a800103be03641998ad9008a03cc7058b6e80fb22e46324063924e248c4be823d1c861de45fd81df066500de00a806902a6040432083c5028e116c44a80ef15362a8454c8cbb1dbe244460c8bf10e623f040318af7172a2cb41058c01060a0d444e789f702c610fc7c480371f3645743d5807d0a01018e44a8a9b19763f043988a9917e22a8460c8cfd01de00943bf8225165a248c182908701f62b6408e8063170104763368407023903ee18280fa823b1864112877f018a04742158b2d124e2424182897d12820d4403b820f03be34c208ec661034a0eccaf280e8820301a497f8015028e225454d8aa119763064398814d02a63f040778af715b222e453680071f5e5a245dd820102020c2c08e41538afe01a20a6c895153632ec39884452f0e038c24d8b81254e5044491823d00c615fa0a3c007178103f633a855a81b3249c491897d01b103ee4938923180225f404d80d983be482c482409b841e3e2c1aa809b22f501f628b885a80c71af4875801a802b01cc003c665162601f4003838905065d9456c88f105f6001c3c18cd708f60694ad580630be21ec400a867912e21dac9cc968680fb1994589800707122b64003878301fa5d94141814700fa03ec05c8ba9170206bc0f08bbb01b21dd44b98a8b1562287446383290c4903ee141838900fa21445c080b900b211da03ec07d01f5051e0038283071203f4bb28783002a054c0a68147159e224c3b68a9b08de10a40e1415391262a6c54c8d5701722ea45b78b9100664cc47f4414d8f7a09620a1c3ef264d03f607e86648213041c33186570e8e1c8207ecb13000e03f443441078a0a141cad5978681fb2c4c00387832eca4bfc07dc0b900cf019c5a240e588ee3fea06fc6b716e9033e3d786630c5a1384840814d0a9617d40e840b389f20242029c01301bd00e62828fce800f19940b381d900a6001c05980b916261dfc4288b5b17222dbc1fa860d09f2224c6608aad15362a8454c8aa50d821b0c65d8cfd1832355c48a8c571ba21c44067892f17be00e44958c0114f607f41e380fc819f0fd424f82bb078e4e02059c0530165001e0298167000e0764072871d01722c4c5ad83f5112a330454d86b10d7a33f45c086610482033a07bc0bd08a20d82072c05302ce001c0ec80b916262d6c1fa80b3112a330454d86b10d7a33f45c086610046033e31c8061031d02ce05c8b1316b60fd40b3800703b20a24a588b8080af1ec46608aad0d621f9c89386390c6a3cbc81c81f680a705840b380070e5a076442888f11626015c5c8860d00a6054c4428af701662dbc01084f911322a8454c87ed1222280c60c8d57165a315c705809501222b640ed80f68167183405c85f90f5e0a245c086bd193e372c44c84b715b22a640a488f71aae08a2029cb910c1a02e40298b6f11322a6c5508a99191624445018c191aae315c7058dd1012a1c440598b810d7a398cb048061034a067c1428af7073a1fb459640b397222dbc27c872d10a2041c0678ad915ee0246a60801304120f9c3d540539722183405c82891702)))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc080868d003a02040008101003a1ebc1c98c3d058a595472584d50a96529c06e8796820300041c987af10dd03ee0008393201e20a416284e30dbe3b643ac40838002532404183b480231ebc0f68010817f00040ba8393090602fca49864d29020c0405e81d31016004442387932d0e0ef405440f3800205d438a839301ae120c326948129260c040f988a726ca0b14a6385650b790036000802d059e3e4c14b81851e821c842b0879d001a50646d385bc807300041c981750f5e21946fb801d29020c0426a850500723d5c3cb85450ad630f406ec87502d9017e00084e12102017c31640db80021984c019595005e0b1420981f311e220a417c88d9054e350461f84e90552440c61886331b22458443b40c7800205d41c9900f058a20a401784e32aa60c040e98567077a0dbcad5974a8187198438a80350dae449c31c8657065a142a059c3710001023e000817500e20e4c807882910b102360008795277101f60078c3e80e300041d4866701b901be00084e1210218b403e805f859a0aa2003c0b9176601bc44a8a9b19ee1db465d8145168a2d6c1f28e0902ba45b477394351532355c5508c19000e2e4423b805f0c1a315c3618a7b138e04ec369891f062a23fa037c0b917660094037800717222d14596876d061a225454d8a9919ee32ec4e38bf1028a1834038820f1c4625e4a7780e5188501be5d98025168a001c3b6889515362a8454c8cf7191632ec60c8d57028a2e4403781e1170204ec54592d1128a0c5448f925318c214fc50481211fe603b42ae84fd095901be00080071722225454d8cf71532355c5508c191406244465d876d072641bc5dd806f011a023c5e087fb19be1a14462408f80020e4c8078b9111e2120c2c58fc715b2451c62b808f01a6030a047c0010b162b6447888510e5a2e4417d82f915ee543408c80b316dd0236000889515360e4c8378477177501be000889515360e4c8378bbb175203041e6847680171f244534007976601bc05c800b2e82001c5c08b4516b62cb43b683e5061a203444a8a9b15322a94a108cf71976269c9718bf1122a051470483d307aa055480d400b9766002c396806f000e2e045a28b2d0eda023418688951ff61fec4028a9b15422f0497189c71406181c38a808f01b62dbc7578ad9003e394406380f315ed031e00088f11ff60e9c17d84bf04a62d1c06340f3839e4c4417e933881b7000438a88f1034a0ea433682530ec9023e00087151ff623c433485f903da023c3b480c70916094a005cbb3112e2a645f88aa118322a6c65d8cf700de001c5c0807317522d14596876d2a3621444e280c1061a0514014891f0016271c53e86e5216901be05c8bb301b601bc396800717022d145ad808d1dce1b147fd40db81b62eca076c6070d7a4b5409d80650d41036e000839300de1cb4003876d112a2a6c54c8cf7191632ec0a28b81168a02343fd8bc101ca02fc30386bd15b204ec4e383150d410366000848311e20e4c06980c6811b1db444a8a9b19ee4b4475386bd0119031e3f38ffb0187211c4414093800219a488e95f90265023644a8a9b19ee1db465d814515323a9c46292e107de088c260891f1b660482037c0b9176600940468895153633dc65d8c8b1532001c3208b8117522d1457b81af0a9e1db496889c5121206c44a0813b138e371c6b4831500de01d2046c007270e1d1c003889515362a8454c8cf7191632ec5018c19170201cc5d48b45176606bc42882fb138a546c3b68ea7043e05143f380db14ee023404986072ade016409d806f1ad1024e000822b0e42195c32f8693017a1ef442397eb008102363b684ef020e1e9415d8b6f29f2210a028c56f0b9d001e00380b8806723c400086613006447401995ab08961c6c6c896dd1ef21ba40f396548067000424183930cc2600cba58277005e16947bc889f2205001e00380330cc2225454d8aa1153233dc4888c1917e2023479c8b2d168a2ecc57b8eb1018e116c186876d0416153c605800b06aa3a244e384390b6e129c02884ed125e03b4482408d8002001c44a8a9b19ee32ec55180330cc2600c396911d00ee00d45a28bb315ee2b64063876d0a9e2f040468b5b1dce4fcc0ae86b10d861b043f388470c7218d44918029096e286463a81cf2162271c18a93490936003c0fd85e502062dbc02a84dd223e09bc2b987e4811b00045d98661223a600c1c988f120de2eec7e388470262041437a40358cc21b5c31c80350c69001e05c8025018600cc3308b450126225454d8a99154a33dc65d89a717e224545968bb3061a1db48438145018e2f04046974102362d6c0c1820f07ca26249ed8006818f2f743fd86b126d502360008895153632ec2c582fb0119030e0198661168a024c0618025044a225454d8a9919ee32ec4d38bb30eda05145ad83e513121ac436186c10c6a12dc3c5973d062604ec0d983fa818700041ca8661223a1d1c7bd910300821ba409286570bd21424ac08826811b030c31a86b12a1a3a9c10f84130fce0234bb340c38002225454d8cf705f60e9c3b684b725c21e2c3f38ffb039241ec12880c703fe3504a5f8c6c812700cc33086d70c6a12dc44a8a9b19ee11dc7fa40358e2a447409996750b7a11dc7918561096500ce01980b9006a225454d8cf715322fc45508c1919762d145968ba917662bdc758876d061a) (ReplayFast.packedGroup 6 0x5d0418680e715ee351c5dd88970eea0c341f28a9b1532508465d89a7151a2fc49f983d30c12406c0fe81b9252d00d65ad83e517021cb423b8bbb0eea00d40f08b91112e2a6c5508a99155a32ec60c8d57128a07f45208165024100d65dd8b5b07ca035c56c8e3d155a2a6c5508aa50fce32ec60c8915128a26240fe803516de017424481a680bb10c49ef40358d62035c38a87af0cd217e432b87630a0e04f44398796803700540089386802f35340004015800221440088007002a1cb418386d727aa030c44b8aa1153224445018c1917e22dbc56c8b9100ba13e41648af7002634cc29080910b5e16b46094015800200440038b4516b62ea400a8b2d2e820c3431780e715b208b457b401580022d145ad83e517520b2457b94231dce2a8454c86cd183200545c8818b08ee2eeca68811717be13fc385883f182500560008b4528462a9448a8aa312ae2a8460c8ba906920f9432082d908ee01bc56c817717762dbc2188489069d004605c8007168a00d40088bc1112a2a6c0778c8b1976270c3eb803b0f96005c5c086bd0c0e4d1c96b894514120f74491808d165a0c348438bd900361de408880150b66539200bc03b1782225403980b315ee0114596830d00be2e44306801680bf00043309803169e042c02f8722808b00041c9900f02160b1201dcbc1112a2a6c5368cbb2d122eec7d788c3118a4fb47fb877507961a645ec4011800200d45a280070efe21440ba8af700c62e0435e8607008a2cb4186803b11e200445c88899078646dc3f68833177605ec5b7401195ee2cb4105830d1702181c0088b6f0042225c54d8a99236e322c5f88bbb0c46526440584b70f3a02540e480a12b122b62008cb2d061a2e04303801103890116000803500c62e0430386bd000e05d457b8851168a1dfc1a480dd0e5a02fc0818b9116de327c731889709f212e454d8aa1153224445018c191aae4ccc62b8fb7282a1c44022809120a5018e000800702ea2bdc01a8b4500c62cb418680711722024c144858b16de2b643f68e6681272e443068ba9112a0f0c8368a990f424f3a038c00102ea2bdc596820b061a214422d807101b60074067889501ce2a8454c8437087224445018c1917e2025ca4c4063800e00d405480c717522e44065889503d218346ea8b6e806b2d1400380631782225454d8aa1153232ec60c8bf11aae1f5c01a8b2d061a024c5c08945254e4d1c600809b1722151c07fd17b06b1026e0318b451782225454d8cbb000e00d40498b81128a1f5c953892318024d1c596830d15322fc45508c191dbe322c039877f01362dbc0798af702d61fda079cbc108b6089423b968917763ebc42b920f124103c60008c3d28d9026e00089ef0a2215b456c809b216a2f643bb84cd0ab22412049c00100e60c1c36b93d5018601f201ac06317822d1444a8a9b19761f5c0398007006a2e044a292a71246024c078851100f903c60038063006a2e040398bc1168a225454d8cbb128a1f5c953892301262e440f08aa11dbe322c39684772d123ebc42a855104c1024e0008b810726024c06b8b6f15b2524c0538af729020c0400981c9093631a44cd820500ca2412053c0010726035c38a809303e238443a3965527d2016c83f86d9218e16f201ac073060e00d403ec4770ea5018e0008b45000e1dfc428817515ee029c596830d00fa00ec0318b9103c2226454d87ed151a2dbc0948bba80c72bdc105830d10a2116c0788b6f0042225c5508a991222280c60c8bf11816526421b8439012a028456c80632b11028600081a5075219b407f409796de2bdc596820b15b211d4031c4ab012e004c14384ed0b8e16dc2d7852080772e04105830d175206bc44a80e719823a9c5508aa3086e10e41f783ed1832293403193810b12163439b8d6900765232031c8951542306408b8ecd00c6598203ec00102ea214403e8af7165a082c1868ba9112a039c54c843708722fc46ab949901e62e44050853b14f103ce57b88951542280c4888ba9165a082c22d807100de2b645b784750956004c143951309d9029e000800702ea2bdc4288b450efe023c06e80f3014e120c0828b9103c22dbc16288970db22a646e9875681bb00045c08393035e22546608ea715362a8454c83dd07de0fb464593b9067e597c03081c90c56371c2c682b11112247c9c081bf252d023e06e808f01f5042e271802f102a015405bc00119a202dc3ce402dacea16f2015c001005a00ac0d1841508a5040e0008483072605d43d78101003a040c01684151c9609dc26a95ab0a061512081c00102ea040400e87af090623c441482c50b7e223c26f82f30a8a45e488d40a9800223c41c98483201e20a416284e30dd2554c31e85a7001e157c3ce95ab067a124c248819d0151032e0008393201e0872053c105020501f600088f10dae11dc053882900fa554c0f584e32006310461e82f9054e09ac06585f100821c64a7140cb91e246ac065876080fb029c0858829021a000427184db0f2601f2086c0010dae1e7431e82a9001e17dc2b291d0814f000436b81a3082a022c0a8863d27fa029a085c11f0001041600088f1072600b40d186dd04ee2244ad54103800205d4080801d08ee1ebc24188f110520b1444785bf0db2137c17986ab0b4e170c42740dd8002120c1c9900f0dae20a416284e32aa6169c468863c8103)) (q (ReplayFast.packedGroup 6 0x20cc4238285177602546a58eef282900ee27c87670e061f848a88a2b096e270cada85a6806f1bd45c88bb316de2e0404b8fab027d00b6000800f006600342c5815b034a002c478800706d2365c01d81a10e061ac45a28af717222ecc5c0876d106200b401b857b007e0fbc1f6882d123e28ac09086e714a627e201fc76d119238e45588aab14ae356c4ce813b0a9e4b843738c2e806f00040d28c3d039602141428347012a072481193c30f1100b6000800706d200dc2c581a103aa1ac40d288f11b2e1c0c341803b09061f9c0db8807100a00b441695f70b2e28ac86a9185012a13bc0a488670fca441c1b14037834206944788d972be2034cbd5804127325b2a016c0010b1607541f5400f8016001c0a7800b001a001c1b480390002120c47881a52be2003c3b386d9114e30f417c807e801f1c5c0ab400b800e002c1be8001008e002c0ba8033009a2d145968b9117662dbc186834a801700040ba82fb0066003400380d90016003c5a28b91005a204c5c0402d80022b640ba8bb30c1a1db4241872d10a20da42c8900f1ef619d42bd8b6f09f200b468a94d31d9e32bc53384bb0e1e0c541898a0512ee24047058a15019a1794290402d800213e456c81751766183417d872d10a20da441996871f8e2eec41f8841005a27fc51591470a3a382a016c4f90eda33dc4e3878909ca0c4c0e489b108c60942007c001001605d400682fb01b200cc055858b02b62ecc5b780671701002e0008175001a0bec06c803317222ecc007800b1d5e0baa005c001000e0da4006907b0016000400682fb02ea03640828483007e001c1b48036801f00043b6800706d2016c17d88f101a6120c36b8591001e3dec04f874b16de13e40348a53188e1e9441996870b461664016863c80d3001c1b492e1188612dc0e4863d04a259d410c88a10b7900de0008bb305d6224c25b8a9b00d200da01fc105007d016e00082fb034a160c04f86d9187900ce0038033029e00cc0068007010600e2019c00d000e0da4019837d000219b40d28cd70b06016c0be8459187a17dc10691bc80b700042ba8582806700040ba82fb001a23c400383690066036406987470ffa2ecc5c08eaf16de1db43c38a5b192e016c30380678d7a36da02dc0010e8e032c88180830066041402d86b10db209c4871405b8002041417d809f007e15842de805b298e4ee42388cac807f571c000400d800e00fc0a78001007e00340ba8067009a224c54d8aa119ee32ec60c8b6f168a2ea45968b91176613e44e2830d0eda1ea483681451c4a083c1c2406786fa001a01fc00d00ce0204036805d11262a646ab803e81030004033800d02ea01b65d48b9117661db40f4860d112615f41e6406780020034003836911262a6c03380fb03c206bc5c08477220a2c72007c0011ef61b7c17d87bd09ba18f431a806d067a06a4128852f042e003c2b284b480db00047bd86df09ba18f441385650e8e12d428187b52b560cd402040699f8e0772028c0e511890036003800d029e00040068b45000e05d41be80c5009a011c4498a9b1976050c049802519ee32ec6458bb3035e2cb47578b810eda0514971862b25a2191a023c00102ea001c1b4804711250036428800700a200344498a9b0072031403b9025170100e656c839115ed00360008051000e0da40068067011e524ca40803906021a4c4498a9b197601a406582f302da0f740d788c680d31c7c7b54067912601a454d400d8002014403b82cf290a02d47c9829701021c840ff865f112613bc5508c1908ee01b4b2a881b001901460008b4502ea01444498a9b191632ec0338bb3175202f45b78e5b170102f60008747019605d435b8c79043e0f74422829d2771024e00086671ef64ef42d0905480cf00040ba889300ce2a6a036d06b0f5101460008747019605d417d87bd020e09ec028806d01262b6405e8b75173e224c54d8a99191632ec8f480ec817b02f46bd821e817b02f406340cb80025e7c3da40c78bde211444040bd8fce53c2036c0010cc63dec2fa84dd00d90146000810702ea1d1c08487210cbe02f402085ef00a22ea46bd8189043d014642280508187000404493fd160902fe54d8cbb19162e04059d2d707ba0232050c025112a2a6c6458cc10ac618aa04dceaf1fe9025e5c08eaf01f22e42049c6bd01bd020638f823080630004a868257006101c60eb83fe80df0004417872310c9018e00080890cfa464a02fc05916f501760658080806b13e462b803480af0b240004053abc6000201dc0010202013201ad1470121005624494d100a500460008089192643ec1509584800f02e40008011000e005401a8b4516b601cc5e0803b07ca22548b88ee701de2a6c54c8aa5165a1ac436186bd1976355c48a8b8127e61f5c07082ed0fce247c56c805d1256015c02f8c571721015e00082ed03e20354708879d0c62070201ac001002a00440038b4516b60f9401a8b2d2e820c340738af71a8e2eec3ba880d170208b456c837522de2ea45c8866100ad00d65ad8035104a2e0201ac00107ca21443bf82c915ee508c7738a9b15422a9435b86c10d8632ec4888c19122a2ea49f982ed05122b645b7801300ba00d49c08c01093e12245ef403585be0a3c11c401b9aea343200ac011002a225454d8cbb08ee056200ac0010022001c00a801b168a2d6c5c08035165a) (ReplayFast.packedGroup 6 0x1b545e58df0803f02e40008007003e00c40048851018a008457b825b16de2254019800f00b22e041768037165a1fb45c84033800200845b78009003e00c412d889515362bdc42880c500662cb43f68b91001e409403c8b80806700040108b6f17520024003801f0062096c44a8a991aae22ac40d803b05b208fc019403b80020e5c004825b170206bc6f183dd06820cfc0308297052900de000866d0112415407484e30d4d00ce00088ab21f61b7c2ec4031acd20002010c01f10a203140318036803f02e40108009003e00c45e58895153633dc6458cbb00762ecc57b8b5b16de2e0459694132efe00ca01dc001001200840188bcb112a2a6c65d803d000e00ec9ea4031803e00f4007801117662dbc82f8b80803f2144062800f003e00040108009006200f434180891796001c44a8a9b197600ec31c4031801e00f442880c5000e00c400f401b80020e5ca429095016a03dc00d40318002324c87d82a1081e00c201ec00f11262a6c65d800717521adc212403b8d621092010c0b900020084064803c8043000400783ad10a203145d486b71bc601641ee92371701002605c80010752001c202800906820184c02967b007e003c01084a911262a6c64592d5008e0342010c03f00e5002605c8bb3000201040288007001212a4026967b1702224c54d8b6f08b600ec368802080773ba40224021804a322c67b977f098e116c00383c500421fec93f90e500e21612010cc8b19ee5dfc5788021164e00ce2638cf704161db463a8c7d25c613cc9a440098002010402880072cf6116c0a58009009a224c54d8aa319762934019803b00a6009400383c5173e588c5d68e1d0bbe378c95380bb0e79014e22d8ba90d8e36fc022c021008900ee01d8b6916ca58c45ee4033804a224c5508edf000e0f145728b7700662d745ba817316f60b843fd80c10d9a0ffc93f400980020ea42028445198602b42488199038e0f6c004857f0682048c03d40518002001cb3d8b810156014409b83a9080a224c54d8cf7191615fc0ca8061068e07240b74051800202ac003967b11262a6c67b809b008f22e4003404599823a9c1488007078a201426380a0808302e401fc001000e59ec01ec0c510a200de007801f80b22e02007c57f000d002e000927f2852391a003c007001e096c007800703c6001c00787490002003c00f800b03e238440b480610f3a12dc01b882f11262a6c64580ae8017000400f822500162d145c08037105e00f200fc001001e002c06480ea801f001c007801f007100ee571837b163100ceb878ae480432c9c1bd8af0803f003c00f814f000d007e05c801f001e002c01b8083168a2bdc5c88b811782224c54d8aa11532322c65d8c19268e00840598476804331945dd82012ce21dd494b401f801e001c01c800f000e0da400f8021006e00040d2941e803f066c000400f800e003c05c837d0016003c00f803b006600fc4498a9b15422a646458cbb18322fc46ab8b45165a2e440f08b8116de2f049f39415281e4d1c3eb8c01014603fa01fc00b000e00dc007801f00760da401f8b45165a2e045e096891776224c93f8dbb15420fbc1f686bd0d9e3b7c60c80f2807f000433681f1034a03c440a879d0b36168426c87630132440c13986ee8077000400f800f0016001c1be8b8101562dbc05c8893153633dc5d5401f801e00dc003802d06f9003e05c80010076003c00f8e71187a0f7401f84df1b923d9a01fc00b112602fc03e403b8002003c00f8e71082630f420a8e1103e200dc005800706d220bc05387472ba64eb49f491030196441cbc283a120fe11cc23884ef0b961d9c449866b154202fc60c8180801f000400f8e71187a105401b800b01fa011400786610ea5007e01b822500162d1400f8b81007600f65c880b9004a18144498a9b1976322c67b8a9927ce2ecc5e08cdf0eda05040a280a480771d1c065803d0ffa02e45c08893153633dc77b401f817200040058f7b006e1ba40038369201e00bc02a8701168a00ec00f87b30b26224c54d8a991aae2a8460c8cbb0cc22e442bd8ad90ea62ecc5b78bc108ee34543eb883d1076050c8a3892c80770004055808301922e445c0889315362a8467b8a0318322ecc5b7818d178100de0058072806700043db8530801f138c2d280b68017001c005800f0e9100b60648000801f002c003800f04b500ae1268000801f002c00381e3000200b40158225001e21440038369018a0e2c02988931532355c5508c1914061cb45c88bb316de07845c084f9282a1db46e88c61057603d2016c001000e002c007882f03c500ae00080070016003c06481e2801f001c005825b017200b4007800b0002224c54d8cbb00562ea4ad290fa801f003c016c00b11262a6c65d8b4516b606bc4c4402b83c6001a007c0010016001c16481e3000243ec1ee8893153632ec028400d8d360002005c0b9000e002c0a7800b000e00e4000800d0906003c005803311e2001c1b480c50b1606940ad95f1005a00dc0158829058a00bc2bd8b4515ee2e445b78b810d7a00ec2d082d52aa61e7413a81c9007e0b5c433866b17761dd4023808d07ba0cf41428095008250543fc825f12ee0a4a023ca1d19160d3454540418eea13e404a96bb282a48d4915849b145608241028315058220d201fc0010b162e040d2848311e2034cbd59687067a))) (q (q (ReplayFast.packedGroup 6 0x4b54753807b151a01940fe980d0062016c4fa8af7000a06d499981bb2b1205c2006c3dd00c20262000cb810002011c44a8a991aae2fc45508c19000600240038015001a2e4456c8af717762cb4a68820b10c23b34096812a801b0d240038003002a0004023800b10a222545508c19140624440048ad915ee2eec5c88b5b189a00345d4828916de13e46998090801b22545508c19189a53445528915000e0f140c985ff073e003400984f9013a34cc496400d80221c34221800c80232a8c5268ce91e023922000c047001622545518a4d12ae2a8460c8a9b1976000c004800700022e0400a800f003a0f0400b80110cc202042eb4017805e00f4031401580761ec400b824b1052014c03a4001808e2e0400580030012001c02b857f002a0a243308000802b002444a8aa312ae00740058a4d1542306454d8cbb000600460678ad915ee2eec5d48b5b16de04bc00a4001a23a020401188290bae1ba401e8075272e0002005c851000e116c005857f112a2a6c65d8c8b000e0f1435e860725ae016475387dd16c21634036400b8006001c02a8851112a2a646ab8aa11832280c4888b810016006c2bf8011003e2ea41448018803f2a646ab81e917223b0c5964011800e000c02a80471702006c2bf800b015201740088af68037000c0038055008e002c5c08009003a036c0078af7019e00465b78ba9002622545518957149a2a8460c8a9b1976027400a8bba8017002456c40038172011c7fd800b0012003c00180112dfe404c75340118022003a001c00f008e41ac7fd800b0012001c1e28619003e133c5d9801b11323a9c5568e4715362a8436086c307ba0fdc0e48cf714da3064491804d0f0e27bc0308af715b22eec0e794d12162049c5b18003009e562c265401f801e116c008c04720d63fec00383c5112649fc54d8cf71976087c36086c30021006e0058009099e2d4444c8a9b19ee32ec8358ffb000e0f14753927f028a50d409c80788033002457b8ad9172200d45b7400b808e002c0038893153632ec035821e802301e40a28bb28017006c00c8011044a011c835801f0062002a00fd06b0c32002435a96951d4e2a6c54c8cf71976231409c8bb3286a05143c4807d036a2a2c00f872d032202c200fc0092d2a2a6c67b8cbb0d6a3a9c8358ba90d962ecc75388c5027218640048145004a1e24013892300fa1a444f780050a22132a00dc0330022011c835800b80162eca00cc01100120084023906b0036078c5d980270cc2006200dc04720d600440048007010a01fc04181c900360df400f857e8037020c222801b04760232010c01100120084023906b001e2ecc01486b51d4e009c35b8661175100a6018800a804f3a9c44a86b115361aa431a40218022002400382fb010a01fc04181c9008e41ac00d800f003e391c3a7401f9d4e22543588a9b011e33dc65d86610f12012200dc03f088a038c0454011808e3fea004c00901710036a10892c801300245c0800f0036204a004c00d00360084004800700a219e4008808917963a9c35880c30c7e138c0344011804219e4028800d0036002400f801100822f2c35888950c7e2a6c55084b71976244446283dd012e07241d78bad2d422c8c9308aec801b00ac010802d001a0024013802917222e0460f8b5a8057006c015402780520084016822500360034396800917222e04449927f15362a8467b8c8b1dbe280c60c9289004e2ecc5ad818d122e0fdc230826110b9009e004800d1722224c54d8cbb254e006c93f8c8b25122a9448a8a991aae33dc3028007078a15445d98b5b004e1db466f846d1c8606d403e4029803e2f0200dc007003e012a008c01100410036003801f0042003400d8029006e002402f8bcb1d4e01ae809857e80bf00a4006802ba44e024a014c0c5000e002400f8021001a006c2bf803700be20043f5802b1796225454d89c300d633041488b810c0e00a2035c00917960084396801f018a1af436086c3035623045bd8b1b15ca2f3c40182e5154a242448a896f00d500ae003801f004200342bf8037018a024c1ee805f0fd622e49fa8b788037006c037400d8056003c00680210e5a002400f8073013e2f2c02088950d7a06ac03b8a9b15422dec5bb8fa305ca33dc65d8edf12223064786878726ae245c11b85192401027e039802b001e00341128db900ef007c00486bd0d821b0c0d58b7b16362ddc3e28fa306ee2a6c5508a991c8a33dc65d8edf18322fc40a28917180201f4219857080e70034007802b003e0edc35e860702be1f2c00480c500be1fec400880316a22c8c5e783771bc62a6c4e18028805700ac010404180122f2c7534029818a371c09a80291246283c49f87cf0081008600f8072801b002400f8007001a01dc3378020804b00942c240018552000204dce71000102664358000812f389c00040958c9a0002049d8050001023e2c98000811b5d2c000408b87e60002044c2ed00010216122800081075de40004081b006000203fcf7b000101f6012973c80f72c740004079804a0ffa03ad1a9000101c6a49800080db0094a9e4069a7520002033ccc30001018e9d5800080b7009418b405599060002029c08b000101460448000809b0d14000404586820002020c02500e900fe2028000807b07cc000403b83e20002019c3a7000100c61ca8000804300040448009001a) (ReplayFast.packedGroup 3 0x10a000c895154a245455189570006002400580010c320014023800f15b22eec5c881e116b62cb40068086801f011c0008009000a225454d800b154a245454c8d571542306465d800315b22eec5c88b5b282631340098011265a003a009d4d1093e2bdc1ee809a800b00040058895154a245455189571542306454d8a6d1976000c004804715b22eec5ad877528260014596920f25c60034008883f18fe3e2c2d884fb07021f62008c92b17be07f47538aad0d9e205a006c009030e10d42a0800d08cd00160008895153632ec005804716b6002456c941317761dd43208aa11832270c6458007078a0d242bf86bd0c0e)) (q (ReplayFast.packedGroup 2 0x4001800903c60da40048071000e00fc02a80452016019c9d696e50129001600083690006002400380050002000c004800700aa00e2002c4cf0d6a00ec04d806307ba138c7d9927e8003011c00088951542306476f8a9b14da32ec00383c52d122eec5e08faf1d4e23145ff93ed1fee4ffc09c82b30b02) (ReplayFast.packedGroup 0 0x33280b9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h63 h64 h115 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2767,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,Z3654,Z899,Z899⟩,Z1505,(R Z2062 u72 72)⟩,⟨⟨Z454,Z2908,Z454,Z454⟩,⟨(R u6 Z1063 6),Z3827,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1625,Z2266⟩,⟨⟨Z579,Z3319,Z579,Z579⟩,⟨(R Z1213 u72 72),Z4052,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R Z1768 u3 3),Z2381⟩,⟨⟨Z739,Z3501,Z739,Z739⟩,⟨Z1387,(R (R Z4122 u63 63) u127 127),Z1387,Z1387⟩,(R u6 Z1914 6),Z2547⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2794,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R (R Z949 u67 67) u115 115),Z3710,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1528,Z2135⟩,⟨⟨Z490,Z3097,Z490,Z490⟩,⟨(R u70 Z1100 70),Z3862,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1649 1),(R Z2300 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1274,Z4069,Z1274,Z1274⟩,(R (R Z1824 u44 44) u52 52),Z2421⟩,⟨⟨Z778,Z3546,Z778,Z778⟩,⟨Z1409,Z4142,Z1409,Z1409⟩,(R u70 Z1949 70),(R u51 Z2606 51)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u51 Z2819 51),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z984,Z3750,Z984,Z984⟩,(R Z1559 u63 63),Z2170⟩,⟨⟨(R Z522 u67 67),Z3178,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1139 71),Z4018,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1701,Z2337⟩,⟨⟨(R u70 Z667 70),Z3417,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4087,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1846,Z2463⟩,⟨⟨(R u65 Z821 65),Z3589,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1426,(R (R Z4164 u63 63) u127 127),Z1426,Z1426⟩,(R u71 Z1994 71),(R Z2694 u115 115)⟩⟩,⟨⟨⟨Z421,Z2888,Z421,Z421⟩,⟨Z1019,Z3786,Z1019,Z1019⟩,Z1598,Z2250⟩,⟨⟨Z558,Z3302,Z558,Z558⟩,⟨Z1176,Z4035,Z1176,Z1176⟩,Z1733,Z2361⟩,⟨⟨(R u7 Z701 7),Z3456,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4104,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1880,Z2482⟩,⟨⟨Z872,Z3618,Z872,Z872⟩,Z1483,(R Z2033 u8 8),(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z905 51),Z3661,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1510,(R u57 Z2072 57)⟩,⟨⟨Z463,(R u57 Z2926 57),Z463,Z463⟩,⟨(R u6 Z1071 6),Z3831,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1629,Z2270⟩,⟨⟨Z584,Z3327,Z584,Z584⟩,⟨(R u57 Z1225 57),Z4056,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1783,Z2386⟩,⟨⟨Z746,Z3512,Z746,Z746⟩,⟨Z1391,Z4127,Z1391,Z1391⟩,(R u6 Z1921 6),(R (R Z2563 u52 52) u58 58)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2801,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z954,Z3716,Z954,Z954⟩,Z1532,(R Z2142 u58 58)⟩,⟨⟨(R Z500 u3 3),(R (R Z3101 u122 122) u123 123),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨Z1110,Z3868,Z1110,Z1110⟩,(R u1 Z1656 1),(R u125 Z2310 125)⟩,⟨⟨(R u6 Z638 6),Z3380,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1281,Z4074,Z1281,Z1281⟩,Z1830,(R Z2433 u127 127)⟩,⟨⟨(R Z787 u72 72),Z3563,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1413,(R (R Z4146 u63 63) u127 127),Z1413,Z1413⟩,(R u7 Z1962 7),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z2853 u115 115) u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z990,Z3760,Z990,Z990⟩,Z1563,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z529,(R (R Z3183 u58 58) u61 61),Z529,Z529⟩,⟨(R u71 Z1148 71),Z4022,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1710,Z2342⟩,⟨⟨(R u70 Z674 70),Z3425,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1322,Z4091,Z1322,Z1322⟩,Z1850,Z2467⟩,⟨⟨Z845,Z3601,Z845,Z845⟩,Z1431,(R u71 Z2002 71),(R Z2698 u115 115)⟩⟩,⟨⟨⟨Z428,Z2895,Z428,Z428⟩,⟨(R Z1029 u5 5),Z3792,(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R Z1612 u64 64),Z2254⟩,⟨⟨Z564,Z3306,Z564,Z564⟩,⟨(R Z1186 u8 8),Z4039,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R Z1743 u66 66),Z2366⟩,⟨⟨Z709,Z3469,Z709,Z709⟩,⟨Z1375,Z4109,Z1375,Z1375⟩,Z1886,Z2486⟩,⟨⟨Z878,Z3627,Z878,Z878⟩,Z1487,Z2039,Z2754⟩⟩⟩,⟨⟨⟨⟨Z141,Z2783,Z141,Z141⟩,⟨(R u51 Z916 51),Z3677,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1514,(R u57 Z2080 57)⟩,⟨⟨(R Z472 u66 66),Z3052,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u6 Z1077 6),Z3839,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1635,Z2274⟩,⟨⟨Z599,Z3335,Z599,Z599⟩,⟨(R u57 Z1232 57),Z4061,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1799,Z2395⟩,⟨⟨Z755,Z3519,Z755,Z755⟩,⟨Z1395,(R (R Z4131 u63 63) u127 127),Z1395,Z1395⟩,Z1926,Z2580⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2805,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z965,Z3722,Z965,Z965⟩,Z1537,Z2158⟩,⟨⟨Z506,(R u125 (R u121 Z3136 121) 125),Z506,Z506⟩,⟨(R u7 Z1120 7),Z3876,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),Z2329⟩,⟨⟨(R u6 Z647 6),Z3386,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1292 u58 58),Z4078,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1835,Z2439⟩,⟨⟨(R u1 Z795 1),Z3569,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1417,Z4151,Z1417,Z1417⟩,(R u7 Z1971 7),Z2686⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2859,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z998,Z3764,Z998,Z998⟩,Z1572,Z2203⟩,⟨⟨(R Z550 u44 44),(R u125 Z3188 125),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1155 71),Z4027,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1720,Z2348⟩,⟨⟨Z682,Z3433,Z682,Z682⟩,⟨(R Z1344 u59 59),Z4095,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1860,Z2471⟩,⟨⟨Z850,Z3610,Z850,Z850⟩,Z1440,Z2011,Z2707⟩⟩,⟨⟨⟨Z437,Z2899,Z437,Z437⟩,⟨Z1041,Z3816,Z1041,Z1041⟩,Z1616,Z2258⟩,⟨⟨Z569,Z3310,Z569,Z569⟩,⟨Z1196,Z4044,Z1196,Z1196⟩,Z1748,Z2371⟩,⟨⟨(R u71 Z721 71),Z3473,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1379,Z4113,Z1379,Z1379⟩,Z1895,(R u57 Z2496 57)⟩,⟨⟨Z886,Z3639,Z886,Z886⟩,Z1492,Z2045,Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2790,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z929,Z3696,Z929,Z929⟩,Z1522,Z2117⟩,⟨⟨Z478,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z478,Z478⟩,⟨(R u70 Z1093 70),Z3858,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1639,Z2281⟩,⟨⟨Z610,Z3351,Z610,Z610⟩,⟨Z1269,Z4065,Z1269,Z1269⟩,Z1812,Z2412⟩,⟨⟨Z771,Z3531,Z771,Z771⟩,⟨Z1405,Z4137,Z1405,Z1405⟩,(R u70 Z1941 70),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2810,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z977 u52 52),Z3737,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1546,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z513,(R u125 (R u121 Z3149 121) 125),Z513,Z513⟩,⟨(R u7 Z1127 7),Z3881,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1695,Z2333⟩,⟨⟨(R u6 Z653 6),Z3403,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1307,Z4082,Z1307,Z1307⟩,Z1839,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3575,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1421,Z4160,Z1421,Z1421⟩,(R u7 Z1978 7),Z2690⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z2882 u52 52),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1002,Z3780,Z1002,Z1002⟩,(R Z1586 u127 127),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z554,Z3199,Z554,Z554⟩,⟨Z1168,(R (R Z4031 u63 63) u127 127),Z1168,Z1168⟩,Z1725,Z2357⟩,⟨⟨(R u7 Z694 7),Z3439,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1348 u59 59),Z4100,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z1874 u5 5),Z2475⟩,⟨⟨Z860,Z3614,Z860,Z860⟩,(R Z1453 u61 61),Z2022,(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z448,Z2903,Z448,Z448⟩,⟨(R Z1054 u69 69),Z3823,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1620,Z2262⟩,⟨⟨Z575,(R Z3314 u127 127),Z575,Z575⟩,⟨Z1204,Z4048,Z1204,Z1204⟩,(R u51 Z1754 51),Z2377⟩,⟨⟨(R u71 Z729 71),Z3488,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1383,Z4118,Z1383,Z1383⟩,(R Z1903 u69 69),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z895 u66 66),Z3649,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1497,Z2054,Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2768,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z900,Z3656,Z900,Z900⟩,Z1507,(R Z2063 u72 72)⟩,⟨⟨Z457,Z2909,Z457,Z457⟩,⟨(R u6 Z1065 6),Z3828,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1626,Z2267⟩,⟨⟨Z580,Z3320,Z580,Z580⟩,⟨(R Z1214 u72 72),Z4053,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1773,Z2382⟩,⟨⟨Z742,Z3508,Z742,Z742⟩,⟨Z1388,Z4123,Z1388,Z1388⟩,(R u6 Z1915 6),Z2548⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2796,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z950 u67 67) u115 115),Z3712,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1529,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z493,Z3098,Z493,Z493⟩,⟨(R u70 Z1102 70),Z3863,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1650 1),(R Z2301 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1275,Z4070,Z1275,Z1275⟩,(R (R Z1825 u44 44) u52 52),(R Z2429 u127 127)⟩,⟨⟨Z781,Z3547,Z781,Z781⟩,⟨Z1410,Z4143,Z1410,Z1410⟩,(R u70 Z1950 70),(R u51 Z2613 51)⟩⟩,⟨⟨⟨Z368,(R Z2830 u63 63),Z368,Z368⟩,⟨Z986,Z3756,Z986,Z986⟩,(R Z1560 u63 63),Z2183⟩,⟨⟨(R Z526 u67 67),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1142 71),Z4019,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1704,Z2339⟩,⟨⟨(R u70 Z668 70),Z3420,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4088,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1847,Z2464⟩,⟨⟨(R u65 Z824 65),Z3591,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1427,Z4165,Z1427,Z1427⟩,(R u71 Z1997 71),(R Z2695 u115 115)⟩⟩,⟨⟨⟨Z424,Z2889,Z424,Z424⟩,⟨Z1022,Z3787,Z1022,Z1022⟩,Z1601,Z2251⟩,⟨⟨Z560,Z3303,Z560,Z560⟩,⟨Z1178,Z4036,Z1178,Z1178⟩,Z1736,Z2362⟩,⟨⟨(R u7 Z703 7),Z3463,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4105,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1881,Z2483⟩,⟨⟨Z873,Z3619,Z873,Z873⟩,Z1484,(R Z2034 u8 8),(R u125 Z2734 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z907 51),Z3663,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1511,(R u57 Z2074 57)⟩,⟨⟨Z466,(R u57 Z2927 57),Z466,Z466⟩,⟨(R u6 Z1073 6),Z3833,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1630,Z2271⟩,⟨⟨Z590,Z3328,Z590,Z590⟩,⟨(R u57 Z1226 57),Z4058,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1795 u67 67) u115 115),Z2387⟩,⟨⟨Z749,Z3514,Z749,Z749⟩,⟨Z1392,Z4128,Z1392,Z1392⟩,(R u6 Z1923 6),(R (R Z2565 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2802,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z956,Z3718,Z956,Z956⟩,Z1534,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z501,(R (R Z3102 u122 122) u123 123),Z501,Z501⟩,⟨(R u7 Z1113 7),Z3873,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1659 1),(R u125 Z2316 125)⟩,⟨⟨(R u6 Z641 6),Z3382,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1283,Z4075,Z1283,Z1283⟩,Z1831,(R Z2434 u127 127)⟩,⟨⟨(R Z789 u72 72),Z3564,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1414,Z4148,Z1414,Z1414⟩,(R u7 Z1965 7),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z2854 u115 115) u127 127),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z992,Z3761,Z992,Z992⟩,Z1565,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z532,(R (R Z3184 u58 58) u64 64),Z532,Z532⟩,⟨(R u71 Z1150 71),Z4023,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1715 u2 2),Z2343⟩,⟨⟨(R u70 Z676 70),Z3427,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1330,Z4092,Z1330,Z1330⟩,Z1851,Z2468⟩,⟨⟨Z846,Z3602,Z846,Z846⟩,Z1433,(R u71 Z2003 71),Z2700⟩⟩,⟨⟨⟨Z431,Z2896,Z431,Z431⟩,⟨Z1031,Z3801,Z1031,Z1031⟩,(R Z1613 u64 64),Z2255⟩,⟨⟨Z565,Z3307,Z565,Z565⟩,⟨(R Z1187 u8 8),Z4040,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1744 u66 66),Z2367⟩,⟨⟨(R u71 Z714 71),Z3470,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1376,Z4110,Z1376,Z1376⟩,Z1889,Z2487⟩,⟨⟨Z880,Z3629,Z880,Z880⟩,Z1488,Z2040,Z2755⟩⟩⟩,⟨⟨⟨⟨Z161,Z2784,Z161,Z161⟩,⟨(R Z919 u3 3),Z3689,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1518,(R u57 Z2081 57)⟩,⟨⟨(R Z473 u66 66),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1079,Z3840,Z1079,Z1079⟩,Z1636,Z2275⟩,⟨⟨(R Z601 u5 5),Z3337,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),(R (R Z4062 u63 63) u127 127),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1800,(R Z2406 u63 63)⟩,⟨⟨Z758,Z3521,Z758,Z758⟩,⟨Z1402,Z4132,Z1402,Z1402⟩,(R u70 Z1935 70),Z2583⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2806,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z973 u52 52),Z3724,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1539,Z2161⟩,⟨⟨Z507,(R u125 (R u121 Z3137 121) 125),Z507,Z507⟩,⟨(R u7 Z1122 7),Z3877,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),Z2330⟩,⟨⟨(R u6 Z648 6),Z3388,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1293 u58 58),Z4079,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1836,Z2444⟩,⟨⟨(R u1 Z798 1),Z3570,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1418,(R (R Z4152 u63 63) u127 127),Z1418,Z1418⟩,(R u7 Z1973 7),Z2687⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2862,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z999,Z3775,Z999,Z999⟩,(R Z1582 u127 127),Z2205⟩,⟨⟨(R Z551 u44 44),(R u125 Z3193 125),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1156 71),Z4028,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1721,Z2351⟩,⟨⟨Z686,Z3434,Z686,Z686⟩,⟨(R Z1345 u59 59),Z4097,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1863,Z2472⟩,⟨⟨Z854,Z3611,Z854,Z854⟩,(R Z1450 u61 61),Z2013,Z2710⟩⟩,⟨⟨⟨Z440,Z2900,Z440,Z440⟩,⟨Z1043,Z3817,Z1043,Z1043⟩,Z1617,Z2259⟩,⟨⟨Z570,(R Z3311 u127 127),Z570,Z570⟩,⟨Z1198,Z4045,Z1198,Z1198⟩,(R u51 Z1749 51),Z2372⟩,⟨⟨(R u71 Z723 71),Z3477,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1380,Z4114,Z1380,Z1380⟩,(R Z1900 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z889,Z3641,Z889,Z889⟩,Z1493,Z2048,Z2759⟩⟩⟩,⟨⟨⟨⟨Z187,Z2791,Z187,Z187⟩,⟨Z935,Z3706,Z935,Z935⟩,Z1523,Z2122⟩,⟨⟨Z480,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z480,Z480⟩,⟨(R u70 Z1095 70),Z3859,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1640,Z2283⟩,⟨⟨Z612,Z3352,Z612,Z612⟩,⟨Z1270,Z4066,Z1270,Z1270⟩,(R (R Z1820 u44 44) u52 52),Z2413⟩,⟨⟨Z772,Z3533,Z772,Z772⟩,⟨Z1406,Z4138,Z1406,Z1406⟩,(R u70 Z1944 70),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u51 Z2812 51),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z978,Z3739,Z978,Z978⟩,(R Z1556 u63 63),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z516,(R u125 (R u121 Z3150 121) 125),Z516,Z516⟩,⟨(R u7 Z1129 7),Z4015,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1696,Z2334⟩,⟨⟨Z656,Z3408,Z656,Z656⟩,⟨Z1309,Z4083,Z1309,Z1309⟩,Z1841,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3577,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1422,(R (R Z4161 u63 63) u127 127),Z1422,Z1422⟩,(R u71 Z1988 71),Z2691⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z2884 u52 52) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1003,Z3782,Z1003,Z1003⟩,Z1587,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z555,Z3200,Z555,Z555⟩,⟨Z1170,Z4032,Z1170,Z1170⟩,Z1727,Z2358⟩,⟨⟨(R u7 Z695 7),Z3441,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1354,(R (R Z4101 u63 63) u127 127),Z1354,Z1354⟩,(R Z1875 u5 5),Z2476⟩,⟨⟨Z863,Z3615,Z863,Z863⟩,(R Z1475 u89 89),Z2023,(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z450,Z2904,Z450,Z450⟩,⟨(R Z1056 u69 69),Z3824,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1621,Z2263⟩,⟨⟨Z576,(R Z3315 u127 127),Z576,Z576⟩,⟨Z1207,Z4049,Z1207,Z1207⟩,(R u51 Z1758 51),Z2378⟩,⟨⟨(R u71 Z730 71),Z3491,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1384,Z4119,Z1384,Z1384⟩,Z1905,(R u57 Z2505 57)⟩,⟨⟨(R Z896 u66 66),Z3651,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1499,(R Z2059 u72 72),Z2764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2770,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u51 Z902 51),Z3658,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1508,(R u57 Z2067 57)⟩,⟨⟨Z459,Z2910,Z459,Z459⟩,⟨(R u6 Z1067 6),Z3829,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1627,Z2268⟩,⟨⟨Z581,Z3321,Z581,Z581⟩,⟨(R u57 Z1220 57),Z4054,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1774,Z2383⟩,⟨⟨Z743,Z3509,Z743,Z743⟩,⟨Z1389,Z4124,Z1389,Z1389⟩,(R u6 Z1918 6),Z2560⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2797,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3713,Z951,Z951⟩,Z1530,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R Z495 u3 3),(R (R Z3099 u122 122) u123 123),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1103 70),Z3864,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1653 1),(R Z2302 u61 61)⟩,⟨⟨(R Z630 u69 69),Z3376,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1277,Z4072,Z1277,Z1277⟩,Z1828,(R Z2431 u127 127)⟩,⟨⟨Z784,Z3550,Z784,Z784⟩,⟨Z1411,Z4144,Z1411,Z1411⟩,(R u70 Z1951 70),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2835,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z987,Z3758,Z987,Z987⟩,Z1561,Z2185⟩,⟨⟨Z527,(R (R (R Z3180 u58 58) u61 61) u64 64),Z527,Z527⟩,⟨(R u71 Z1144 71),Z4020,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1705,Z2340⟩,⟨⟨(R u70 Z670 70),Z3422,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z4089 u63 63) u127 127),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1848,Z2465⟩,⟨⟨(R u65 Z830 65),Z3593,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1428,(R (R Z4166 u63 63) u127 127),Z1428,Z1428⟩,(R u71 Z1999 71),(R Z2696 u115 115)⟩⟩,⟨⟨⟨Z425,Z2890,Z425,Z425⟩,⟨(R Z1025 u5 5),Z3789,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1609 u64 64),Z2252⟩,⟨⟨Z562,Z3304,Z562,Z562⟩,⟨Z1181,Z4037,Z1181,Z1181⟩,(R Z1741 u66 66),Z2363⟩,⟨⟨(R u7 Z704 7),Z3465,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1373 u123 123),Z4106,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1883,Z2484⟩,⟨⟨Z875,Z3620,Z875,Z875⟩,Z1485,(R Z2035 u8 8),(R Z2749 u113 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2781,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z911 51),Z3666,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1512,(R u57 Z2076 57)⟩,⟨⟨(R Z468 u66 66),(R u57 Z2928 57),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1074 6),Z3835,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1633,Z2272⟩,⟨⟨Z593,Z3331,Z593,Z593⟩,⟨(R u57 Z1229 57),Z4059,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z1796 u67 67) u115 115),Z2389⟩,⟨⟨Z751,Z3515,Z751,Z751⟩,⟨Z1393,Z4129,Z1393,Z1393⟩,(R u6 Z1924 6),(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2803,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z3719,Z957,Z957⟩,Z1535,Z2154⟩,⟨⟨Z503,(R Z3103 u123 123),Z503,Z503⟩,⟨(R u7 Z1116 7),Z3874,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1661,(R u125 Z2318 125)⟩,⟨⟨(R u6 Z642 6),Z3384,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1286,(R (R Z4076 u63 63) u127 127),Z1286,Z1286⟩,Z1833,Z2435⟩,⟨⟨(R Z790 u72 72),Z3566,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1415,Z4149,Z1415,Z1415⟩,(R u7 Z1967 7),Z2684⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z2857 u115 115) u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z994,Z3762,Z994,Z994⟩,Z1566,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z535,(R u125 Z3186 125),Z535,Z535⟩,⟨(R u71 Z1152 71),Z4024,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1716 u2 2),Z2345⟩,⟨⟨(R u70 Z677 70),Z3430,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1336,Z4093,Z1336,Z1336⟩,Z1852,Z2469⟩,⟨⟨Z847,Z3603,Z847,Z847⟩,Z1434,(R u71 Z2004 71),Z2703⟩⟩,⟨⟨⟨Z433,Z2897,Z433,Z433⟩,⟨Z1034,Z3803,Z1034,Z1034⟩,Z1614,Z2256⟩,⟨⟨Z566,Z3308,Z566,Z566⟩,⟨Z1191,Z4041,Z1191,Z1191⟩,(R Z1745 u66 66),Z2368⟩,⟨⟨(R u71 Z717 71),Z3471,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1377,Z4111,Z1377,Z1377⟩,Z1890,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z882,Z3632,Z882,Z882⟩,Z1490,Z2042,Z2756⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2785,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z925,Z3690,Z925,Z925⟩,Z1519,(R u57 Z2083 57)⟩,⟨⟨Z474,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z474,Z474⟩,⟨(R u70 Z1086 70),Z3841,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1637,Z2276⟩,⟨⟨(R Z602 u5 5),Z3339,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4063,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1803,Z2409⟩,⟨⟨(R Z760 u8 8),Z3522,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1403,Z4133,Z1403,Z1403⟩,(R u70 Z1938 70),Z2586⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u51 Z2807 51),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z975 u52 52),Z3733,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1540,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z510,(R u125 (R u121 Z3138 121) 125),Z510,Z510⟩,⟨(R u7 Z1124 7),Z3878,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1687 u105 105) u113 113),Z2331⟩,⟨⟨(R u6 Z650 6),Z3390,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1294 u58 58),Z4080,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1837,Z2450⟩,⟨⟨(R u1 Z800 1),Z3572,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1419,Z4158,Z1419,Z1419⟩,(R u7 Z1976 7),Z2688⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z2880 u52 52) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1000,Z3776,Z1000,Z1000⟩,(R Z1583 u127 127),Z2214⟩,⟨⟨(R Z552 u44 44),(R u125 Z3194 125),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1158,Z4029,Z1158,Z1158⟩,Z1722,Z2354⟩,⟨⟨(R u7 Z688 7),Z3436,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1346 u59 59),Z4098,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1866,Z2473⟩,⟨⟨Z856,Z3612,Z856,Z856⟩,(R Z1451 u61 61),Z2016,Z2713⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2901,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R Z1051 u69 69),Z3818,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1618,Z2260⟩,⟨⟨Z572,(R Z3312 u127 127),Z572,Z572⟩,⟨Z1200,Z4046,Z1200,Z1200⟩,Z1751,Z2374⟩,⟨⟨(R u71 Z726 71),Z3483,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1381,Z4115,Z1381,Z1381⟩,(R Z1901 u69 69),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z892 u66 66),Z3642,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1494,Z2049,Z2760⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2792,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R (R Z947 u67 67) u115 115),Z3707,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1525,Z2124⟩,⟨⟨Z481,Z3095,Z481,Z481⟩,⟨(R u70 Z1097 70),Z3860,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1644 1),(R Z2297 u61 61)⟩,⟨⟨Z613,Z3353,Z613,Z613⟩,⟨Z1271,Z4067,Z1271,Z1271⟩,(R Z1821 u44 44),Z2415⟩,⟨⟨Z775,Z3540,Z775,Z775⟩,⟨Z1407,(R (R Z4139 u63 63) u127 127),Z1407,Z1407⟩,(R u70 Z1946 70),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u51 Z2813 51),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z980,Z3746,Z980,Z980⟩,(R Z1557 u63 63),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z519,(R (R u125 Z3155 125) u127 127),Z519,Z519⟩,⟨(R u7 Z1130 7),Z4016,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1698,Z2335⟩,⟨⟨(R u70 Z661 70),Z3412,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,Z4085,Z1312,Z1312⟩,Z1842,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3578,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1423,Z4162,Z1423,Z1423⟩,(R u71 Z1991 71),Z2692⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z2885 u52 52) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1004,Z3783,Z1004,Z1004⟩,Z1589,(R Z2221 u123 123)⟩,⟨⟨Z556,(R Z3210 u122 122),Z556,Z556⟩,⟨Z1172,Z4033,Z1172,Z1172⟩,Z1730,Z2359⟩,⟨⟨(R u7 Z697 7),Z3445,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1365,Z4102,Z1365,Z1365⟩,(R Z1876 u5 5),Z2477⟩,⟨⟨(R Z866 u2 2),Z3616,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1481,Z2025,(R Z2724 u61 61)⟩⟩,⟨⟨⟨Z451,Z2906,Z451,Z451⟩,⟨Z1057,Z3825,Z1057,Z1057⟩,Z1623,Z2264⟩,⟨⟨Z577,Z3317,Z577,Z577⟩,⟨(R Z1210 u72 72),Z4050,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u51 Z1760 51),Z2379⟩,⟨⟨(R u71 Z732 71),Z3495,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1385,Z4120,Z1385,Z1385⟩,(R u6 Z1909 6),(R u57 Z2506 57)⟩,⟨⟨(R Z897 u66 66),Z3652,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1500,(R Z2060 u72 72),Z2765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2771,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z903,Z3660,Z903,Z903⟩,Z1509,(R u57 Z2070 57)⟩,⟨⟨Z460,Z2911,Z460,Z460⟩,⟨(R u6 Z1069 6),Z3830,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1628,Z2269⟩,⟨⟨Z583,Z3323,Z583,Z583⟩,⟨(R u57 Z1223 57),Z4055,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1777,Z2384⟩,⟨⟨Z745,Z3510,Z745,Z745⟩,⟨Z1390,Z4125,Z1390,Z1390⟩,(R u6 Z1920 6),(R (R Z2562 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2800,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3715,Z952,Z952⟩,Z1531,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R Z496 u3 3),(R (R Z3100 u122 122) u123 123),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1105,Z3866,Z1105,Z1105⟩,(R u1 Z1655 1),(R u125 Z2305 125)⟩,⟨⟨Z633,Z3378,Z633,Z633⟩,⟨Z1280,Z4073,Z1280,Z1280⟩,Z1829,(R Z2432 u127 127)⟩,⟨⟨(R Z786 u72 72),Z3557,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1412,Z4145,Z1412,Z1412⟩,Z1952,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2836,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z988,Z3759,Z988,Z988⟩,Z1562,Z2188⟩,⟨⟨Z528,(R (R (R Z3181 u58 58) u61 61) u64 64),Z528,Z528⟩,⟨(R u71 Z1146 71),Z4021,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1707,Z2341⟩,⟨⟨(R u70 Z673 70),Z3424,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1321 u122 122),Z4090,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1849,Z2466⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3596,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1430,(R (R Z4167 u63 63) u127 127),Z1430,Z1430⟩,(R u71 Z2000 71),(R Z2697 u115 115)⟩⟩,⟨⟨⟨Z427,Z2892,Z427,Z427⟩,⟨(R Z1027 u5 5),Z3791,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1610 u64 64),Z2253⟩,⟨⟨Z563,Z3305,Z563,Z563⟩,⟨(R Z1184 u8 8),Z4038,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R Z1742 u66 66),Z2365⟩,⟨⟨(R u7 Z706 7),Z3467,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4108,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1884,Z2485⟩,⟨⟨Z876,Z3621,Z876,Z876⟩,Z1486,Z2038,Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2782,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u51 Z913 51),Z3670,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1513,(R u57 Z2078 57)⟩,⟨⟨(R Z469 u66 66),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1076 6),Z3837,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1634,Z2273⟩,⟨⟨Z596,Z3333,Z596,Z596⟩,⟨(R u57 Z1231 57),Z4060,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1798 u67 67) u115 115),Z2393⟩,⟨⟨Z752,Z3517,Z752,Z752⟩,⟨Z1394,Z4130,Z1394,Z1394⟩,(R u6 Z1925 6),Z2579⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2804,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z3721,Z963,Z963⟩,Z1536,Z2156⟩,⟨⟨Z504,(R Z3104 u122 122),Z504,Z504⟩,⟨(R u7 Z1118 7),Z3875,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1670 65),(R Z2324 u105 105)⟩,⟨⟨(R u6 Z644 6),Z3385,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1291 u58 58),Z4077,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1834,Z2437⟩,⟨⟨Z792,Z3568,Z792,Z792⟩,⟨Z1416,Z4150,Z1416,Z1416⟩,(R u7 Z1968 7),Z2685⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z2858 u115 115) u127 127),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z995,Z3763,Z995,Z995⟩,Z1571,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z538,(R u125 Z3187 125),Z538,Z538⟩,⟨(R u71 Z1153 71),Z4025,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1718 u2 2),Z2346⟩,⟨⟨(R u70 Z679 70),Z3432,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1339,Z4094,Z1339,Z1339⟩,Z1857,Z2470⟩,⟨⟨Z849,Z3608,Z849,Z849⟩,Z1439,Z2005,Z2706⟩⟩,⟨⟨⟨Z434,Z2898,Z434,Z434⟩,⟨Z1037,Z3806,Z1037,Z1037⟩,Z1615,Z2257⟩,⟨⟨Z567,Z3309,Z567,Z567⟩,⟨Z1194,Z4043,Z1194,Z1194⟩,Z1746,Z2369⟩,⟨⟨(R u71 Z720 71),Z3472,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1378,(R (R Z4112 u63 63) u127 127),Z1378,Z1378⟩,Z1892,(R u57 Z2493 57)⟩,⟨⟨Z884,Z3635,Z884,Z884⟩,Z1491,Z2043,Z2757⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2786,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z926,Z3691,Z926,Z926⟩,Z1520,Z2086⟩,⟨⟨Z477,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z477,Z477⟩,⟨(R u70 Z1089 70),Z3854,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1638,Z2277⟩,⟨⟨Z607,Z3341,Z607,Z607⟩,⟨Z1237,Z4064,Z1237,Z1237⟩,Z1806,Z2410⟩,⟨⟨(R Z761 u8 8),Z3524,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1404,Z4136,Z1404,Z1404⟩,(R u70 Z1940 70),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2809,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z976 u52 52),Z3735,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1545,(R Z2165 u105 105)⟩,⟨⟨Z512,(R u125 (R u121 Z3148 121) 125),Z512,Z512⟩,⟨(R u7 Z1126 7),Z3879,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1693,Z2332⟩,⟨⟨(R u6 Z651 6),Z3401,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1295 u58 58),Z4081,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1838,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3574,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1420,Z4159,Z1420,Z1420⟩,(R u7 Z1977 7),Z2689⟩⟩,⟨⟨⟨Z391,(R (R Z2881 u52 52) u64 64),Z391,Z391⟩,⟨Z1001,Z3778,Z1001,Z1001⟩,(R Z1584 u127 127),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R Z553 u44 44),Z3198,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1163,Z4030,Z1163,Z1163⟩,Z1724,Z2356⟩,⟨⟨(R u7 Z691 7),Z3437,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1347 u59 59),Z4099,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1869,Z2474⟩,⟨⟨Z858,Z3613,Z858,Z858⟩,(R Z1452 u61 61),Z2019,Z2719⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2902,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1053 u69 69),Z3820,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1619,Z2261⟩,⟨⟨Z574,(R Z3313 u127 127),Z574,Z574⟩,⟨Z1202,(R (R Z4047 u63 63) u127 127),Z1202,Z1202⟩,(R u51 Z1752 51),Z2376⟩,⟨⟨(R u71 Z727 71),Z3486,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1382,Z4116,Z1382,Z1382⟩,(R Z1902 u69 69),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z894 u66 66),Z3644,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1496,Z2051,Z2761⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2793,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R (R Z948 u67 67) u115 115),Z3708,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1526,Z2126⟩,⟨⟨Z484,Z3096,Z484,Z484⟩,⟨(R u70 Z1099 70),Z3861,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1647 1),(R Z2299 u61 61)⟩,⟨⟨Z619,Z3372,Z619,Z619⟩,⟨Z1272,Z4068,Z1272,Z1272⟩,(R (R Z1823 u44 44) u52 52),Z2419⟩,⟨⟨Z777,Z3545,Z777,Z777⟩,⟨Z1408,Z4140,Z1408,Z1408⟩,(R u70 Z1947 70),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u51 Z2818 51),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z981,Z3749,Z981,Z981⟩,(R Z1558 u63 63),(R Z2169 u122 122)⟩,⟨⟨(R Z521 u67 67),Z3158,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1132,Z4017,Z1132,Z1132⟩,Z1699,Z2336⟩,⟨⟨(R u70 Z664 70),Z3415,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4086,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1844,Z2462⟩,⟨⟨Z814,Z3579,Z814,Z814⟩,⟨Z1425,Z4163,Z1425,Z1425⟩,(R u71 Z1993 71),Z2693⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z2887,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1013,Z3784,Z1013,Z1013⟩,Z1595,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z557,Z3301,Z557,Z557⟩,⟨Z1174,Z4034,Z1174,Z1174⟩,Z1731,Z2360⟩,⟨⟨(R u7 Z700 7),Z3446,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4103,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1879,Z2479⟩,⟨⟨(R Z868 u2 2),Z3617,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1482,Z2028,(R Z2725 u61 61)⟩⟩,⟨⟨⟨Z453,Z2907,Z453,Z453⟩,⟨(R u6 Z1060 6),Z3826,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1624,Z2265⟩,⟨⟨Z578,Z3318,Z578,Z578⟩,⟨(R Z1212 u72 72),Z4051,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u51 Z1763 51),Z2380⟩,⟨⟨Z735,Z3500,Z735,Z735⟩,⟨Z1386,Z4121,Z1386,Z1386⟩,(R u6 Z1912 6),Z2541⟩,⟨⟨Z898,Z3653,Z898,Z898⟩,Z1502,(R Z2061 u72 72),Z2766⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
