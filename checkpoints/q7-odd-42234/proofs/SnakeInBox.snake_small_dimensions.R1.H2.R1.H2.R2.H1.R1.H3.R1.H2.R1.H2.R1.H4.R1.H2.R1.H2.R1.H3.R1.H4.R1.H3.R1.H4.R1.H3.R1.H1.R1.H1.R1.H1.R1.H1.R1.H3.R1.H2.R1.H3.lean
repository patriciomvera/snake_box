import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2462393 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1080995317913600174) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 3375481) (lf 99517413499043) (lf 99517413499043)) (node (lf 105016045559963) (lf 16643981414) (lf 105016045559963) (lf 105016045559963)) (lf 1744981)) (node (node (lf 647215) (lf 17114587327) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 1187975) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200686117039) (lf 68725718605909)) (node (node (lf 47832447000599) (lf 3244315) (lf 47832447000599) (lf 47832447000599)) (node (lf 11215841098488869093392) (lf 16644186232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8412634141899923931268) (lf 1053967672365564066)) (node (node (lf 14832345243) (lf 3195211) (lf 14832345243) (lf 14832345243)) (node (lf 101717107957927) (lf 109963645616186) (lf 101717107957927) (lf 101717107957927)) (lf 6241755205) (lf 1071986469458690218))) (node (node (node (lf 873787397950718084) (lf 16175177905) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 3359103) (lf 56628540153895) (lf 56628540153895)) (lf 33539064504349) (lf 990909030104334484)) (node (node (lf 1450129) (lf 2072817) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 14228185172) (lf 1417261) (lf 1417261)) (lf 12953575613) (lf 16980353237)) (node (node (lf 88520954929301) (lf 3244331) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827363070096) (lf 128653061865496) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 113263053914246) (lf 130307497435301)) (node (node (lf 10805829783) (lf 3178841) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813337) (lf 1572966) (lf 31339772813337) (lf 31339772813337)) (lf 6376005711) (lf 68727060930605))) (node (node (node (lf 1237127) (lf 17114800375) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 12080021509) (lf 26940786663461) (lf 26940786663461)) (lf 139100906021021) (lf 5839069209)) (node (node (lf 12013723795) (lf 3350935) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 16912539772) (lf 12685025453) (lf 12685025453)) (lf 6644359235) (lf 14967070927)) (node (node (lf 32437673615379) (lf 3408183) (lf 32437673615379) (lf 32437673615379)) (node (lf 12282388627) (lf 131952670539816) (lf 12282388627) (lf 12282388627)) (lf 1044945627757707400) (lf 136904835899561)) (node (node (lf 12953329821) (lf 3162467) (lf 12953329821) (lf 12953329821)) (node (lf 136902151184567) (lf 14227783764) (lf 136902151184567) (lf 136902151184567)) (lf 14966972615) (lf 139104396091565))) (node (node (node (lf 9887797121271134814212) (lf 1711436585126035516) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 15301640197) (lf 128104984289445) (lf 128104984289445)) (lf 34638576148511) (lf 12765570287405265141786)) (node (node (lf 117108257235091) (lf 3211535) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 13422960712) (lf 7449600047) (lf 7449600047)) (lf 55531042021443) (lf 1859683)) (node (node (lf 837756402579759250) (lf 3211583) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973740181) (lf 138550545711156) (lf 101716973740181) (lf 101716973740181)) (lf 120410416439491) (lf 61030076801099)) (node (node (lf 15235080355) (lf 3457387) (lf 15235080355) (lf 15235080355)) (node (lf 9150449853405433594008) (lf 17046683734) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 5839167571) (lf 69826438324327)))) (node (node (node (node (lf 548883) (lf 62129856946225) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 3473785) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911276715) (lf 136355146301546) (lf 105015911276715) (lf 105015911276715)) (lf 51132995624981)) (node (node (lf 1302663) (lf 1148553160883421374) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 11275395112) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866551) (lf 68725718556701)) (node (node (lf 84023517438318590189256710) (lf 3227941) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 17046839422) (lf 106114751783085) (lf 106114751783085)) (lf 1630279) (lf 1603340847750594628)) (node (node (lf 12684861589) (lf 3457359) (lf 12684861589) (lf 12684861589)) (node (lf 105015642742935) (lf 125356808634426) (lf 105015642742935) (lf 105015642742935)) (lf 13758980293) (lf 1941613))) (node (node (node (lf 303109) (lf 8892402629997261095088) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 3473791) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723570810925) (lf 6376054855)) (node (node (lf 1812111379) (lf 16712081601) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 14630838362) (lf 7315234859) (lf 7315234859)) (lf 12953559225) (lf 139103053717709)) (node (node (lf 101715631349911) (lf 3178801) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187619) (lf 139648178307096) (lf 3557187619) (lf 3557187619)) (lf 44535120453641) (lf 1062975421309026468)) (node (node (lf 14966579355) (lf 3391835) (lf 14966579355) (lf 14966579355)) (node (lf 66524279136281) (lf 16913006716) (lf 66524279136281) (lf 66524279136281)) (lf 7449731147) (lf 132507057873125))) (node (node (node (lf 79790579942186610048679940) (lf 2039929) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145828) (lf 12482723845) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 139101174472877) (lf 8120770585)) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906349229) (lf 10201735192) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 17114587295)) (node (node (lf 10404224882845128286226) (lf 3211577) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (lf 50032947060803) (lf 132506789159081)) (node (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (node (lf 106115288703145) (lf 128657088397396) (lf 106115288703145) (lf 106115288703145)) (lf 1712209) (lf 9298240007368016167084))) (node (node (node (lf 1417349) (lf 139104060407996) (lf 1417349) (lf 1417349)) (node (lf 128104984289417) (lf 15704342533) (lf 128104984289417) (lf 128104984289417)) (lf 69823216672815) (lf 121510733439131)) (node (node (lf 99516339658901) (lf 3326223) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 1187926) (lf 12819243183) (lf 12819243183)) (lf 97926681079912863791333380) (lf 6778806307)) (node (node (lf 2214830107) (lf 3547567) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 109963377180726) (lf 103915996881045) (lf 103915996881045)) (lf 981897982156300482) (lf 13355938164705535279146)) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (node (lf 34638710399019) (lf 131956025983066) (lf 34638710399019) (lf 34638710399019)) (lf 6107619411) (lf 69826438291535)))) (node (node (node (node (lf 1335429) (lf 1657386792661942320) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 3219847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7010609527555859234970) (lf 138554572243056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 121510330785989)) (node (node (lf 1695903) (lf 2089209) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 12214919222) (lf 129204361715875) (lf 129204361715875)) (lf 140200551833759) (lf 16980353243)) (node (node (lf 711652314142883974) (lf 3309863) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607919) (lf 102264782405656) (lf 132504104607919) (lf 132504104607919)) (lf 56630687899719) (lf 130307766132963)) (node (node (lf 1302559) (lf 3342675) (lf 1302559) (lf 1302559)) (node (lf 7010591510958326464662) (lf 136351925076026) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906513101) (lf 68726792478821))) (node (node (node (lf 1351813) (lf 203416228479026) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 1105925) (lf 100616656707747) (lf 100616656707747)) (lf 106115557187765) (lf 52232641470487)) (node (node (lf 5570224147) (lf 3162371) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 1106022) (lf 4094009381) (lf 4094009381)) (lf 7121298999747529801888) (lf 52232909938767)) (node (node (lf 6789122479188201341064) (lf 3326257) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 12886278184) (lf 3959840787) (lf 3959840787)) (lf 12101424440460528091144) (lf 1612349146651181094)) (node (node (lf 8191210140627843104918) (lf 3277149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279021593) (lf 119860189937736) (lf 66524279021593) (lf 66524279021593)) (lf 100949364644900102929465414) (lf 130307900350669))) (node (node (node (lf 7379382255801213173892) (lf 136905775456441) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218129416) (lf 13422362629) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 7084401006900703232156) (lf 52233044189259)) (node (node (lf 46732801122323) (lf 3227913) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 12080783412) (lf 3288719399) (lf 3288719399)) (lf 14161600707) (lf 1827037)) (node (node (lf 120407194837147) (lf 3440955) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 116560312827956) (lf 33538661834773) (lf 33538661834773)) (lf 12175256455500821782594) (lf 1080992018976014504)) (node (node (lf 6644097059) (lf 3408231) (lf 6644097059) (lf 6644097059)) (node (lf 136901614280873) (lf 139652204838996) (lf 136901614280873) (lf 136901614280873)) (lf 114912858317001) (lf 1957999))) (node (node (node (lf 1679533) (lf 210015244632126) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 16643981317) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11732696719070832476190) (lf 122610245001371)) (node (node (lf 6641530511650192507012) (lf 3195157) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 15302008932) (lf 16040452267) (lf 16040452267)) (lf 117111747289283) (lf 7181459523)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 125356540198966) (lf 846776247694688404) (lf 846776247694688404)) (lf 1679437) (lf 130307900334283)) (node (node (lf 55528357437477) (lf 3457393) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638576115755) (lf 15301656676) (lf 34638576115755) (lf 34638576115755)) (lf 6107586579) (lf 132507192090831)))) (node (node (node (node (lf 1597575) (lf 132507192074449) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (node (lf 846779546229620890) (lf 139654889193596) (lf 846779546229620890) (lf 846779546229620890)) (lf 120960574963908)) (node (node (lf 401425) (lf 2089153) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 1572999) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371810785588751483038) (lf 121510733455517)) (node (node (lf 1253401) (lf 3457321) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 10201251864) (lf 132504104607913) (lf 132504104607913)) (lf 98531217785703672605851654) (lf 125909316706469)) (node (node (lf 4228112407) (lf 3408215) (lf 4228112407) (lf 4228112407)) (node (lf 9076653869361651826838) (lf 14228652116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8707854109071898132676) (lf 68727060930661))) (node (node (node (lf 188423) (lf 1859795) (lf 188423) (lf 188423)) (node (lf 819747502366670982) (lf 1187973) (lf 819747502366670982) (lf 819747502366670982)) (lf 103916399665325) (lf 5839167561)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 16107233392) (lf 11611234469) (lf 11611234469)) (lf 5570601027) (lf 69825364451359)) (node (node (lf 828750302635278472) (lf 3424565) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12148170915) (lf 119858042454056) (lf 12148170915) (lf 12148170915)) (lf 114912455598217) (lf 136905372803301)) (node (node (lf 10805829785) (lf 3277151) (lf 10805829785) (lf 10805829785)) (node (lf 101717107974297) (lf 131954818023496) (lf 101717107974297) (lf 101717107974297)) (lf 16040730831) (lf 139104396091621))) (node (node (node (lf 630801) (lf 68726792364093) (lf 630801) (lf 630801)) (node (lf 128104984289447) (lf 704517) (lf 128104984289447) (lf 128104984289447)) (lf 9298010295745849426076) (lf 52232909905995)) (node (node (lf 83417800140907063963435012) (lf 3260685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 12483436602) (lf 4228243499) (lf 4228243499)) (lf 8338874188302428700867) (lf 1810641)) (node (node (lf 102815008776339) (lf 3195197) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782356) (lf 12080431156) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509478091) (lf 61030211084387)) (node (node (lf 12013838499) (lf 3539303) (lf 12013838499) (lf 12013838499)) (node (lf 136902151184537) (lf 15704342614) (lf 136902151184537) (lf 136902151184537)) (lf 14027432137) (lf 62129856897103))) (node (node (node (lf 647185) (lf 17114783983) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 17046683653) (lf 58827831877675) (lf 58827831877675)) (lf 140200686117051) (lf 999920078253801626)) (node (node (lf 7822230220957885309060) (lf 3227927) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 15704662122) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840344261) (lf 15369789635)) (node (node (lf 85837127663781805736280084) (lf 3227975) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835947558) (lf 136351656640566) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497035) (lf 131407411962027)) (node (node (lf 88255274378863047984037892) (lf 3424627) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11584825526706189451290) (lf 138553766936676) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14295916691) (lf 140203773485263))))) (node (node (node (node (node (lf 548869) (lf 1144046262788145326) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 3408249) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399648939) (lf 16912449638) (lf 103916399648939) (lf 103916399648939)) (lf 6241820755)) (node (node (lf 9961593105864873607174) (lf 140204310388927) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380184383522) (lf 10200743943) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 140200686117023) (lf 68725718605901)) (node (node (lf 47832446984211) (lf 3277083) (lf 47832446984211) (lf 47832446984211)) (node (lf 11216124826914795126800) (lf 16912449553) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8412670170696942895236) (lf 1876069)) (node (node (lf 10805813397) (lf 3244363) (lf 10805813397) (lf 10805813397)) (node (lf 135802505339063) (lf 116560715481146) (lf 135802505339063) (lf 135802505339063)) (lf 7315497029) (lf 1071986469458493610))) (node (node (node (lf 1089541) (lf 16175145169) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 3383707) (lf 56628003266595) (lf 56628003266595)) (lf 68723570860085) (lf 120960574849172)) (node (node (lf 1712273) (lf 16980517057) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 704519) (lf 3288703019) (lf 3288703019)) (lf 12953575609) (lf 14832803997)) (node (node (lf 84122774184073) (lf 3309867) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466419) (lf 131951596797976) (lf 1466419) (lf 1466419)) (lf 1646665) (lf 1062977070778040516)) (node (node (lf 12819112095) (lf 3227993) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136309) (lf 15705047146) (lf 66524279136309) (lf 66524279136309)) (lf 7449747535) (lf 68726792429645))) (node (node (node (lf 1368199) (lf 16712130743) (lf 1368199) (lf 1368199)) (node (lf 31338833174565) (lf 12080685108) (lf 31338833174565) (lf 31338833174565)) (lf 106115557138605) (lf 8120885273)) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 15906250925) (lf 17046683655) (lf 15906250925) (lf 15906250925)) (lf 6644392003) (lf 17114587355)) (node (node (lf 50029859659795) (lf 3424567) (lf 50029859659795) (lf 50029859659795)) (node (lf 12550824099) (lf 136350717116456) (lf 12550824099) (lf 12550824099)) (lf 1044949476249747592) (lf 128108474212521)) (node (node (lf 12953329817) (lf 3195235) (lf 12953329817) (lf 12953329817)) (node (lf 101717107875993) (lf 119860995244116) (lf 101717107875993) (lf 101717107875993)) (lf 16040714439) (lf 139104127590605))) (node (node (node (lf 1286289) (lf 1711436585126035516) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 15301910628) (lf 128105521160357) (lf 128105521160357)) (lf 69823216705591) (lf 122610379350227)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 91277957943850287122169894) (lf 14227767313) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 55530505183301) (lf 6913040483)) (node (node (lf 981871590655615122) (lf 3277119) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 139650057355316) (lf 103916265447589) (lf 103916265447589)) (lf 129206509461699) (lf 61030076801067)) (node (node (lf 12013887651) (lf 3309933) (lf 12013887651) (lf 12013887651)) (node (lf 9150449853405433495704) (lf 125358956118106) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 6107603027) (lf 61030076833839)))) (node (node (node (node (lf 548899) (lf 62129722499121) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 3506553) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015911276699) (lf 138554169589866) (lf 105015911276699) (lf 105015911276699)) (lf 6241820741)) (node (node (lf 1433735) (lf 17114833145) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 12080021511) (lf 129204227498147) (lf 129204227498147)) (lf 140200551866543) (lf 12839352759550854397980)) (node (node (lf 100615582834835) (lf 3309861) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 92369177608216) (lf 132503030849709) (lf 132503030849709)) (lf 43435608825923) (lf 1603340847750594596)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (node (lf 135802505322663) (lf 12483084346) (lf 135802505322663) (lf 135802505322663)) (lf 14832738507) (lf 62129722712165))) (node (node (node (lf 565253) (lf 811091) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 3506559) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 68723570810909) (lf 6376054807)) (node (node (lf 3422724115) (lf 2040001) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 15301640199) (lf 3288703013) (lf 3288703013)) (lf 12953559217) (lf 139103053717661)) (node (node (lf 88520954912905) (lf 3211569) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 98967321215016) (lf 3557187603) (lf 3557187603)) (lf 5436416069) (lf 1062977070777794724)) (node (node (lf 12819095703) (lf 3440987) (lf 12819095703) (lf 12819095703)) (node (lf 31339638497305) (lf 17047224446) (lf 31339638497305) (lf 31339638497305)) (lf 6375989319) (lf 132507057873101))) (node (node (node (lf 79791760533807327459983364) (lf 25233924152) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920688686960707141640) (lf 12483338298) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 139101174472861) (lf 1549304248285069336)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 11274616849) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161584323) (lf 140202699612367)) (node (node (lf 10404368998033204142098) (lf 3227961) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286643) (lf 102266661453876) (lf 33538930286643) (lf 33538930286643)) (lf 58829979623499) (lf 136904835670185)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (node (lf 106115288703129) (lf 131955623329876) (lf 106115288703129) (lf 106115288703129)) (lf 62127843434569) (lf 8855504637150434525356))) (node (node (node (lf 1679493) (lf 2089087) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 15704563818) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216672799) (lf 121510733373595)) (node (node (lf 117108525703317) (lf 3490067) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 14630469649) (lf 16040468655) (lf 16040468655)) (lf 112713432342723) (lf 7181492323)) (node (node (lf 1946378261) (lf 3490115) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571364) (lf 116560447045686) (lf 846777897163571364) (lf 846777897163571364)) (lf 1053955576194228418) (lf 13355929156955920744490)) (node (node (lf 29139809902627) (lf 3375473) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638710399003) (lf 136354072559706) (lf 34638710399003) (lf 34638710399003)) (lf 5839151171) (lf 69826438291503)))) (node (node (node (node (lf 1597573) (lf 1657386792527724592) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 3375485) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 855787295844221098) (lf 139654083887216) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510330785941)) (node (node (lf 1695919) (lf 17114800321) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 12482723847) (lf 129205167055019) (lf 129205167055019)) (lf 7084410014100092207262) (lf 14832853149)) (node (node (lf 819738705199775878) (lf 3375401) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106114751766697) (lf 12886147096) (lf 106114751766697) (lf 106114751766697)) (lf 56630687883331) (lf 128108474425541)) (node (node (lf 2080595991) (lf 3391829) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651925158) (lf 138550948364346) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832738501) (lf 59930565189677))) (node (node (node (lf 1613957) (lf 2023651) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 1089543) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187757) (lf 47834326425623)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 15704342535) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 69825364451415)) (node (node (lf 720660063086346376) (lf 3227955) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 92484965266054652776169490) (lf 109962437656616) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128106595147973) (lf 1612345298024710182)) (node (node (lf 106113677910173) (lf 3342685) (lf 106113677910173) (lf 106113677910173)) (node (lf 11511308765289750265880) (lf 125357748158536) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14027448523) (lf 130307900350637))) (node (node (node (lf 7379454313395251101828) (lf 16712016057) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 13422862408) (lf 92919941079177) (lf 92919941079177)) (lf 9298023808194401697964) (lf 52233044189211)) (node (node (lf 29139004497941) (lf 3178765) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 12214255633) (lf 4228259887) (lf 4228259887)) (lf 15235342531) (lf 14967087265)) (node (node (lf 102814874558611) (lf 3506491) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286629) (lf 12080300084) (lf 33538930286629) (lf 33538930286629)) (lf 12175328513094859710530) (lf 1117020815994978472)) (node (node (lf 6644129827) (lf 3424615) (lf 6644129827) (lf 6644129827)) (node (lf 136901614280857) (lf 14630469718) (lf 136901614280857) (lf 136901614280857)) (lf 14027448525) (lf 62129856929895))) (node (node (node (lf 918828892453732484) (lf 210015244501054) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 16644087928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405495) (lf 120410684874907)) (node (node (lf 7822122132367603810436) (lf 3227925) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 835601) (lf 12819226791) (lf 12819226791)) (lf 125907840311491) (lf 7181459491)) (node (node (lf 4093878293) (lf 3342661) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 12214648886) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 130307900334251)) (node (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576115739) (lf 128658162139236) (lf 34638576115739) (lf 34638576115739)) (lf 102157552558725185994768402) (lf 132507192090799)))) (node (node (node (node (lf 1335443) (lf 132507192074417) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 3473789) (lf 56627600613411) (lf 56627600613411)) (lf 855786745484361882) (lf 990909030104334484)) (node (node (lf 663569) (lf 16980582641) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 13422362631) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9371810785588483047582) (lf 139103053766861)) (node (node (lf 1677910037) (lf 3522857) (lf 1677910037) (lf 1677910037)) (node (lf 8855234388183685070992) (lf 119856968712216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 113812943986883) (lf 130307766132933)) (node (node (lf 6375596055) (lf 3424599) (lf 6375596055) (lf 6375596055)) (node (lf 9076653868811560468630) (lf 1572950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1695823) (lf 62129722662989))) (node (node (node (lf 319495) (lf 1859763) (lf 319495) (lf 319495)) (node (lf 819750800968704134) (lf 10201636888) (lf 819750800968704134) (lf 819750800968704134)) (lf 103916399665309) (lf 8120885333)) (node (node (lf 12013707411) (lf 3260675) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 16643981319) (lf 12684992683) (lf 12684992683)) (lf 6644342851) (lf 69825364418639)) (node (node (lf 828750302635262088) (lf 3473717) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12148170899) (lf 125355600674856) (lf 12148170899) (lf 12148170899)) (lf 128106595131529) (lf 132506789388489)) (node (node (lf 12953329823) (lf 3318163) (lf 12953329823) (lf 12953329823)) (node (lf 136901614297269) (lf 136352864600136) (lf 136901614297269) (lf 136901614297269)) (lf 13893198023) (lf 132507057823949))) (node (node (node (lf 368669) (lf 208915598770268) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 1089622) (lf 128105521160359) (lf 128105521160359)) (lf 9298023808193998979228) (lf 12765570287955625001034)) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 1572881) (lf 7449468971) (lf 7449468971)) (lf 1613893) (lf 14832771233)) (node (node (lf 120407194820755) (lf 3277117) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363446580124630417428) (lf 128654940913716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410282221763) (lf 61030211084331)) (node (node (lf 15235063971) (lf 3359083) (lf 15235063971) (lf 15235063971)) (node (lf 136901614182553) (lf 16107044950) (lf 136901614182553) (lf 136901614182553)) (lf 16174948553) (lf 62129856897071))) (node (node (node (lf 647175) (lf 17114783935) (lf 647175) (lf 647175)) (node (lf 58827831894059) (lf 17046741118) (lf 58827831894059) (lf 58827831894059)) (lf 106115691372719) (lf 990912328639266970)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 16107044881) (lf 1450033) (lf 1450033)) (lf 125908377215173) (lf 15369789603)) (node (node (lf 10805813403) (lf 3342663) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 138550679928886) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436448837) (lf 131407411765419)) (node (node (lf 95119098552483) (lf 3473779) (lf 95119098552483) (lf 95119098552483)) (node (lf 11584834533905444192282) (lf 139653278580836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14698569923) (lf 140203773485231))))) (node (node (node (node (node (lf 286727) (lf 1974385) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 3424633) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399648923) (lf 17046683750) (lf 103916399648923) (lf 103916399648923)) (lf 5704933445)) (node (node (lf 1302673) (lf 140204310257855) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 10201653272) (lf 102816082665643) (lf 102816082665643)) (lf 105015911309487) (lf 68725718605853)) (node (node (lf 47832447049751) (lf 3490077) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124826914660876304) (lf 16912621692) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 8412670172895966150788) (lf 59930162520101)) (node (node (lf 12684894365) (lf 3293515) (lf 12684894365) (lf 12684894365)) (node (lf 135802102669479) (lf 12482953274) (lf 135802102669479) (lf 135802102669479)) (lf 7315628109) (lf 1062978719843958954))) (node (node (node (lf 73733) (lf 16175145137) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 3408255) (lf 56628540137507) (lf 56628540137507)) (lf 68723570860077) (lf 6376054867)) (node (node (lf 1204243) (lf 2072769) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 1106006) (lf 3020251173) (lf 3020251173)) (lf 12953575601) (lf 16980353229)) (node (node (lf 101715094462613) (lf 3326251) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691421747) (lf 136349643374616) (lf 3691421747) (lf 3691421747)) (lf 44535120453701) (lf 1062977070778040484)) (node (node (lf 10671579287) (lf 3293529) (lf 10671579287) (lf 10671579287)) (node (lf 31339772715033) (lf 16107700336) (lf 31339772715033) (lf 31339772715033)) (lf 5302214727) (lf 68726792429613))) (node (node (node (lf 1630343) (lf 17114783927) (lf 1630343) (lf 1630343)) (node (lf 31339370061863) (lf 12214255621) (lf 31339370061863) (lf 31339370061863)) (lf 106115557138589) (lf 8120868937)) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 17046757502) (lf 12684992677) (lf 12684992677)) (lf 97322144410151951708749891) (lf 14967070879)) (node (node (lf 50031738740763) (lf 3473719) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824083) (lf 138549740404776) (lf 12550824083) (lf 12550824083)) (lf 1044949476249731208) (lf 136905372803273)) (node (node (lf 7084274890716363292816) (lf 3375461) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614297257) (lf 125358553464916) (lf 136901614297257) (lf 136901614297257)) (lf 16040845519) (lf 139104127590573))) (node (node (node (lf 1679505) (lf 16980484317) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 835589) (lf 128104447385737) (lf 128104447385737)) (lf 69823216705583) (lf 122610379350219)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 14228267092) (lf 11879702699) (lf 11879702699)) (lf 55531042054213) (lf 7181475939)) (node (node (lf 981886983818403986) (lf 3309887) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447573) (lf 102266795671606) (lf 103916265447573) (lf 103916265447573)) (lf 129207314800843) (lf 13355938164705535475786)) (node (node (lf 15235113123) (lf 3342701) (lf 15235113123) (lf 15235113123)) (node (lf 9150449853405299277976) (lf 14630568026) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 5704933443) (lf 69826438324303)))) (node (node (node (node (lf 9518817198302440767492) (lf 1657386792662171728) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 3539321) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911211163) (lf 139653681234026) (lf 105015911211163) (lf 105015911211163)) (lf 6241820693)) (node (node (lf 1695879) (lf 2089213) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 12080701492) (lf 129205167038635) (lf 129205167038635)) (lf 140200551866527) (lf 14832853205)) (node (node (lf 100615985504407) (lf 3211559) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783081) (lf 98966247473176) (lf 106114751783081) (lf 106114751783081)) (lf 56629748359235) (lf 1603336999258325028)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (node (lf 135802505322647) (lf 128655343566906) (lf 135802505322647) (lf 135802505322647)) (lf 15906480331) (lf 68727060930667))) (node (node (node (lf 1122437) (lf 811059) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 3539327) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11658617006051033448476) (lf 5839052823)) (node (node (lf 5570207763) (lf 1974465) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 15301927012) (lf 4094042157) (lf 4094042157)) (lf 12953559201) (lf 9298154428528259072156)) (node (node (lf 101715631349909) (lf 3244337) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959873587) (lf 100066832859176) (lf 3959873587) (lf 3959873587)) (lf 44535120437257) (lf 56631493189671)) (node (node (lf 14966579351) (lf 3490139) (lf 14966579351) (lf 14966579351)) (node (lf 66524279119913) (lf 116561655005256) (lf 66524279119913) (lf 66524279119913)) (lf 7449731143) (lf 132507057873069))) (node (node (node (lf 110512261243017) (lf 16712130793) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 1572869) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 139100905971885) (lf 1549304248150851608)) (node (node (lf 29138736029715) (lf 3178761) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 11275477032) (lf 1433647) (lf 1433647)) (lf 15235326147) (lf 140202699612319)) (node (node (lf 87421711769747) (lf 3359035) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339638579237) (lf 12886376500) (lf 31339638579237) (lf 31339638579237)) (lf 50033081278531) (lf 1117024664621449416)) (node (node (lf 6644080675) (lf 3539301) (lf 6644080675) (lf 6644080675)) (node (lf 136902151184565) (lf 136353669906516) (lf 136902151184565) (lf 136902151184565)) (lf 62127843418185) (lf 9298240007368015970476))) (node (node (node (lf 1417373) (lf 69826438225983) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 16107044869) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11732412989545260630046) (lf 122610245066955)) (node (node (lf 117110136316053) (lf 3522835) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 14630920282) (lf 11745452199) (lf 11745452199)) (lf 117111478853827) (lf 6913024067)) (node (node (lf 4093878299) (lf 3178821) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571348) (lf 12214517814) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053962173398221003) (lf 13355938164155175485482)) (node (node (lf 55528894275619) (lf 3408241) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064487979) (lf 138553095848026) (lf 33539064487979) (lf 33539064487979)) (lf 5839151123) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1204359) (lf 16175194349) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 3391869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 855787295844221082) (lf 138555109113976) (lf 855787295844221082) (lf 855787295844221082)) (lf 117112149942421)) (node (node (lf 927837191354318982) (lf 2089201) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 12483354682) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751548590) (lf 121510733455565)) (node (node (lf 819742003801809030) (lf 3408169) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 132503030833321) (lf 109961363914776) (lf 132503030833321) (lf 132503030833321)) (lf 56630687948871) (lf 128108474425509)) (node (node (lf 4228112411) (lf 3424597) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651925142) (lf 139650460008506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906480325) (lf 68726792478797))) (node (node (node (lf 1105927) (lf 2023635) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 139269) (lf 100617059360931) (lf 100617059360931)) (lf 106115557187741) (lf 52232641372183)) (node (node (lf 82814444134824463330082835) (lf 3195139) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 15704580202) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 828750302635278484) (lf 3375413) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12282405043) (lf 116559507521576) (lf 12282405043) (lf 12282405043)) (lf 128107132035271) (lf 1612349146650951718)) (node (node (lf 10805829789) (lf 3162463) (lf 10805829789) (lf 10805829789)) (node (lf 106115288719541) (lf 13422608456) (lf 106115288719541) (lf 106115288719541)) (lf 14027448519) (lf 139104127639757))) (node (node (node (lf 237585) (lf 136905708339384) (lf 237585) (lf 237585)) (node (lf 128104447402149) (lf 14227767301) (lf 128104447402149) (lf 128104447402149)) (lf 9298023808194401697948) (lf 51133398278219)) (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 12215001142) (lf 7449485359) (lf 7449485359)) (lf 14161633475) (lf 1827025)) (node (node (lf 120407060603027) (lf 3522875) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286613) (lf 119858847760436) (lf 33538930286613) (lf 33538930286613)) (lf 113813212455107) (lf 1117024664621220008)) (node (node (lf 11208532131) (lf 3457383) (lf 11208532131) (lf 11208532131)) (node (lf 106115288604825) (lf 15301640278) (lf 106115288604825) (lf 106115288604825)) (lf 14027448521) (lf 69826572574827))) (node (node (node (lf 253969) (lf 1720444884026638398) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 16912449541) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405487) (lf 999920078253867210)) (node (node (lf 7822230218758660702340) (lf 3277077) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 1187942) (lf 16040452263) (lf 16040452263)) (lf 125908377182403) (lf 106993846205060452603936802)) (node (node (lf 6241361941) (lf 3162439) (lf 6241361941) (lf 6241361941)) (node (lf 1499191) (lf 128655075131446) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 130307900137643)) (node (node (lf 55528894341157) (lf 3359091) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584834534455804051498) (lf 131956697071716) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14698586323) (lf 140203907735759)))) (node (node (node (node (lf 1597587) (lf 16175177961) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 3506557) (lf 30239724216359) (lf 30239724216359)) (lf 1548349) (lf 120960574963860)) (node (node (lf 1187977) (lf 2072825) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 13422878792) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9371806279240076607646) (lf 139103053766813)) (node (node (lf 1677893641) (lf 3162411) (lf 1677893641) (lf 1677893641)) (node (lf 8855301943827497320592) (lf 125354526933016) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 109964519030918) (lf 130307766132901)) (node (node (lf 6375858207) (lf 3473751) (lf 6375858207) (lf 6375858207)) (node (lf 1515577) (lf 14631305306) (lf 1515577) (lf 1515577)) (lf 5436465227) (lf 62129722662957))) (node (node (node (lf 581639) (lf 1728691) (lf 581639) (lf 581639)) (node (lf 819750800901554310) (lf 11274616837) (lf 819750800901554310) (lf 819750800901554310)) (lf 139100906021045) (lf 5839167513)) (node (node (lf 14161191059) (lf 3293443) (lf 14161191059) (lf 14161191059)) (node (lf 15906218155) (lf 16644104312) (lf 15906218155) (lf 15906218155)) (lf 5033746499) (lf 69825364418591)) (node (node (lf 1269787) (lf 3522869) (lf 1269787) (lf 1269787)) (node (lf 12550856883) (lf 11275124776) (lf 12550856883) (lf 12550856883)) (lf 1044949476249747652) (lf 132506789388457)) (node (node (lf 106113677893785) (lf 3342687) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288719529) (lf 138551887888456) (lf 106115288719529) (lf 106115288719529)) (lf 14966972619) (lf 132507057823917))) (node (node (node (lf 630813) (lf 208915598770236) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 14630469637) (lf 128104447402121) (lf 128104447402121)) (lf 1564735) (lf 12765570287955625000986)) (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 1573009) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 1712289)) (node (node (lf 120409073901723) (lf 3309885) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464594523139899412) (lf 131953475846196) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206375243971) (lf 59930565173323)) (node (node (lf 11476983971) (lf 3391851) (lf 11476983971) (lf 11476983971)) (node (lf 7084382990303170461848) (lf 16643981398) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8855378520966094717072) (lf 69826572574799))) (node (node (node (lf 385055) (lf 17114718431) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 139271) (lf 58827831861283) (lf 58827831861283)) (lf 106115691372703) (lf 999919527894007962)) (node (node (lf 30238247673875) (lf 3162395) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695688745) (lf 16107315312) (lf 62125695688745) (lf 62125695688745)) (lf 125908377247941) (lf 15772442819)) (node (node (lf 10537361557) (lf 3424585) (lf 10537361557) (lf 10537361557)) (node (lf 11437233557518980268054) (lf 139650191573046) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241787981) (lf 129207851638955)) (node (node (lf 99517145063587) (lf 3539315) (lf 99517145063587) (lf 99517145063587)) (node (lf 105016045559987) (lf 15704342630) (lf 105016045559987) (lf 105016045559987)) (lf 14698569875) (lf 1144046262788374734))))) (node (node (node (node (node (lf 286739) (lf 62129856946257) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399583387) (lf 131957099724906) (lf 103916399583387) (lf 103916399583387)) (lf 51132995625029)) (node (node (lf 1695889) (lf 140203773386943) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 11274616839) (lf 129204361732267) (lf 129204361732267)) (lf 105015911309471) (lf 68725718556749)) (node (node (lf 84022336846697872777953286) (lf 3178789) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526761) (lf 17046683665) (lf 97318524526761) (lf 97318524526761)) (lf 8412670172896167501956) (lf 59930162274341)) (node (node (lf 14832378013) (lf 3342667) (lf 14832378013) (lf 14832378013)) (node (lf 135802102669463) (lf 119859250413626) (lf 135802102669463) (lf 135802102669463)) (lf 14027432139) (lf 1071985919098699946))) (node (node (node (lf 172037) (lf 132506789224625) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 3441023) (lf 56628540203047) (lf 56628540203047)) (lf 68723570860061) (lf 5839151175)) (node (node (lf 1543675923) (lf 2040049) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 14630469639) (lf 4094009387) (lf 4094009387)) (lf 12953575585) (lf 16980353181)) (node (node (lf 88520954929289) (lf 3457327) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959857203) (lf 138548666662936) (lf 3959857203) (lf 3959857203)) (lf 5436416071) (lf 1044961022799544484)) (node (node (lf 12819095707) (lf 3359067) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136297) (lf 16644571256) (lf 66524279136297) (lf 66524279136297)) (lf 6375989323) (lf 110016382146554406048989228))) (node (node (node (lf 40134926082057) (lf 139654621749430) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 12214902838) (lf 31339370061861) (lf 31339370061861)) (lf 139101174472885) (lf 8120868889)) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 15906218149) (lf 10200743953) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 17114587343)) (node (node (lf 50031738707987) (lf 3522871) (lf 50031738707987) (lf 50031738707987)) (node (lf 6863008549520194945170) (lf 139649252048936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1663051) (lf 136905372803241)) (node (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (node (lf 136901614297241) (lf 14227914836) (lf 136901614297241) (lf 136901614297241)) (lf 8781650092566125297862) (lf 9298240007368016167116))) (node (node (node (lf 1286277) (lf 16980484285) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 1089638) (lf 128105521225897) (lf 128105521225897)) (lf 69823216705567) (lf 121510733439179)) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 704529) (lf 11879702695) (lf 11879702695)) (lf 97926090784102505085681668) (lf 6778806339)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 12886392886) (lf 101716973625493) (lf 101716973625493)) (lf 129207314768067) (lf 13355938164705535475754)) (node (node (lf 8338730055520019054755) (lf 3211631) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1531963) (lf 128657491050586) (lf 1531963) (lf 1531963)) (lf 5704933395) (lf 69826438324271)))) (node (node (node (node (lf 1204357) (lf 1657386792662171696) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 3187075) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 102816351084699) (lf 136355548954736) (lf 102816351084699) (lf 102816351084699)) (lf 12544200348022960848916)) (node (node (lf 1433759) (lf 17114833089) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 12214255623) (lf 102816082649251) (lf 102816082649251)) (lf 140200551833775) (lf 14832853197)) (node (node (lf 100615985488019) (lf 3227943) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849705) (lf 100065759117336) (lf 132503030849705) (lf 132503030849705)) (lf 56630151028807) (lf 1603340847750348836)) (node (node (lf 8117414157133615939732) (lf 3342673) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 135801968320663) (lf 131953878499386) (lf 135801968320663) (lf 135801968320663)) (lf 14027432133) (lf 62129722712141))) (node (node (node (lf 1220741) (lf 679987) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 57349) (lf 96218610196643) (lf 96218610196643)) (lf 11658900734477227884572) (lf 52232641470535)) (node (node (lf 1812127763) (lf 1144052860462170304) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 835591) (lf 7315267629) (lf 7315267629)) (lf 12953460897) (lf 1826911)) (node (node (lf 101715094446217) (lf 3309873) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840803) (lf 102265856147496) (lf 3959840803) (lf 3959840803)) (lf 5436416009) (lf 1612349146651181126)) (node (node (lf 14966841503) (lf 3195229) (lf 14966841503) (lf 14966841503)) (node (lf 66524279119897) (lf 13422477384) (lf 66524279119897) (lf 66524279119897)) (lf 7449862223) (lf 139104127639781))) (node (node (node (lf 6198790635083801870468) (lf 16712130745) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218145800) (lf 1572997) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 139100905971869) (lf 1794139)) (node (node (lf 29139004465171) (lf 3211529) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 12080021521) (lf 3288719403) (lf 3288719403)) (lf 13624729795) (lf 1144036915530023070)) (node (node (lf 102815008792731) (lf 3391803) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 109963242962996) (lf 33538661834789) (lf 33538661834789)) (lf 58829979607107) (lf 1117024664621449384)) (node (node (lf 2886000675) (lf 3359079) (lf 2886000675) (lf 2886000675)) (node (lf 101716973658265) (lf 138552693194836) (lf 101716973658265) (lf 101716973658265)) (lf 12396576851988690042896) (lf 9298240007367613317292))) (node (node (node (lf 1679517) (lf 210015244632158) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 16107217008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11732696719070832541726) (lf 122610245066907)) (node (node (lf 117110136348821) (lf 3178773) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 15301640209) (lf 12819226795) (lf 12819226795)) (lf 125907571876035) (lf 6913024035)) (node (node (lf 6241361947) (lf 3195205) (lf 6241361947) (lf 6241361947)) (node (lf 828761849185206420) (lf 119858981978166) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053962173398212802) (lf 131407546245323)) (node (node (lf 29140078370853) (lf 3441009) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064487963) (lf 139652607492186) (lf 33539064487963) (lf 33539064487963)) (lf 6107586627) (lf 140203907735787)))) (node (node (node (node (lf 1335431) (lf 16175194345) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 3416479) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 855787295844155546) (lf 139654620758136) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330671253)) (node (node (lf 139273) (lf 17114734785) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 1572871) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588751548574) (lf 139103053766869)) (node (node (lf 819742003734659206) (lf 3424553) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132504104607917) (lf 116558433779736) (lf 132504104607917) (lf 132504104607917)) (lf 98530627489893313900199942) (lf 130307497681093)) (node (node (lf 6375596059) (lf 3359063) (lf 6375596059) (lf 6375596059)) (node (lf 9076626847213796245654) (lf 13423345736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906611405) (lf 68726792478765))) (node (node (node (lf 73735) (lf 2023603) (lf 73735) (lf 73735)) (node (lf 783718705347707014) (lf 1089553) (lf 783718705347707014) (lf 783718705347707014)) (lf 139101174472891) (lf 12617996332616565440534)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 16107044871) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 828746454143238280) (lf 3391797) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550840499) (lf 11274993704) (lf 12550840499) (lf 12550840499)) (lf 128107132035269) (lf 13208364209366475784230)) (node (node (lf 106113677910169) (lf 3211615) (lf 106113677910169) (lf 106113677910169)) (node (lf 101717107974313) (lf 128656283091016) (lf 101717107974313) (lf 101717107974313)) (lf 14966989007) (lf 139104127639725))) (node (node (node (lf 368657) (lf 2072701) (lf 368657) (lf 368657)) (node (lf 97318121824393) (lf 14228168788) (lf 97318121824393) (lf 97318121824393)) (lf 9298023808194401632412) (lf 51133398278171)) (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 12482723857) (lf 3154468903) (lf 3154468903)) (lf 15235375299) (lf 1826977)) (node (node (lf 120409073885339) (lf 3178813) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782372) (lf 125356405981236) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416455883) (lf 1925227)) (node (node (lf 11476967587) (lf 3506535) (lf 11476967587) (lf 11476967587)) (node (lf 136902151184553) (lf 835670) (lf 136902151184553) (lf 136902151184553)) (lf 16174948559) (lf 69826572574823))) (node (node (node (lf 385041) (lf 1720444884026638398) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 16912523388) (lf 1400875) (lf 1400875)) (lf 106115691405471) (lf 999920078253867162)) (node (node (lf 7822230220957683957892) (lf 3211543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 15704342545) (lf 16040583343) (lf 16040583343)) (lf 117111747322053) (lf 15772459235)) (node (node (lf 6241624093) (lf 3211591) (lf 6241624093) (lf 6241624093)) (node (lf 34638441930791) (lf 131953610063926) (lf 34638441930791) (lf 34638441930791)) (lf 6241755211) (lf 131407411962059)) (node (node (lf 88253503491431971867082756) (lf 3391859) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11584834534455804051482) (lf 136354743648356) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14295916739) (lf 140203907735727)))) (node (node (node (node (lf 1597603) (lf 16175177937) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 3539325) (lf 56628003282983) (lf 56628003282983)) (lf 33539064504365) (lf 117112082825364)) (node (node (lf 1319057) (lf 16980582593) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 14227767303) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421881) (lf 14832804045)) (node (node (lf 3825410069) (lf 3195179) (lf 3825410069) (lf 3825410069)) (node (lf 8855301943827497287824) (lf 10201382936) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 113263121064070) (lf 128108474179749)) (node (node (lf 10805829787) (lf 3490135) (lf 10805829787) (lf 10805829787)) (node (lf 31339772813353) (lf 15302393956) (lf 31339772813353) (lf 31339772813353)) (lf 5436465223) (lf 68727060930637))) (node (node (node (lf 1122439) (lf 135255098540210) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 11275378728) (lf 1384489) (lf 1384489)) (lf 139100906021037) (lf 8120885321)) (node (node (lf 10403111059) (lf 3326211) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 16912449543) (lf 11879686309) (lf 11879686309)) (lf 5570617411) (lf 12913148743045081579550)) (node (node (lf 50031738724379) (lf 3359031) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388643) (lf 128654135607336) (lf 12282388643) (lf 12282388643)) (lf 936859236700815496) (lf 136904835899593)) (node (node (lf 10805813401) (lf 3514795) (lf 10805813401) (lf 10805813401)) (node (lf 106115288719513) (lf 139651399532616) (lf 106115288719513) (lf 106115288719513)) (lf 16040714443) (lf 139104396091597))) (node (node (node (lf 630829) (lf 208915598639164) (lf 630829) (lf 630829)) (node (lf 97318121808009) (lf 14630821978) (lf 97318121808009) (lf 97318121808009)) (lf 34638576148527) (lf 12765561280206010400794)) (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 13422362641) (lf 7449468967) (lf 7449468967)) (lf 55530505150531) (lf 122060556337312)) (node (node (lf 120409073868947) (lf 3162431) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608667668) (lf 136351522422836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314784459) (lf 59930565173291)) (node (node (lf 12013854883) (lf 3441003) (lf 12013854883) (lf 12013854883)) (node (lf 9150449853405433594024) (lf 16912449622) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1728595) (lf 69826572574767))) (node (node (node (lf 647199) (lf 17114718399) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 1105937) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200686117047) (lf 1810525)) (node (node (lf 30238650343447) (lf 3195163) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672361) (lf 16643981329) (lf 62125695672361) (lf 62125695672361)) (lf 7822338331541218279556) (lf 15772442787)) (node (node (lf 12684861595) (lf 3162443) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579116744491030) (lf 12886425658) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315529805) (lf 1071986469458690250)) (node (node (lf 125905424130211) (lf 3252619) (lf 125905424130211) (lf 125905424130211)) (node (lf 105016045559979) (lf 16107044966) (lf 105016045559979) (lf 105016045559979)) (lf 981901281160872082) (lf 1144046262788374702))))))
set_option maxRecDepth 524288 in
private def p2462393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32043b34df991322b726f7c4ed0e99230e46187891bdd37de44c845a9beb1e643844df3813e02743218ac901da0f2c09d4df18846217a651c0a3013a328a465c9cf1196284c42d4def942a216a619c84b0f3230ca6f6cdd710bd37ae6db87349bd332545094de7901a37965108de3944627aa6d9cdb310b5378619b84149bbf03b409d4ddd9a9a217a6edc85b1a9a21ba6eccc331095375e6788a189b6736cc5094dd58fa61bac3974c878dfe321a6e9c32506ad374619e84129b9f039c1b84dcd87be03b41f14dcb9b5a20fa6e4c1f31925371e3bc841a95b3105456c48c593a62314513886e9b67232c5108db310dd3716401877e9b871e243844dc18a2e327e64f80829b7f03541ad4dbd84421cc26ddc22110621cc4665cccb13ed36e61bc8a271287281c4a14db7944e2be650389d293eb0efc09c4761934e27d4510865b106221bc2a386e10ec21f443bf8af89b6b2bf46d9c7d715e936c61928daf919627d44184dad803600743804dab8c762ba26d4c9971401369e06381629b4b1f544374da38bfa0582469c0610aa225fc4694da198ea1c2a6cfc7cb10d13676372870a9b3715ac33e4d998e0220fa6cbc9c50e1536563f0872e9b2730c46c34d918482203a618cc311391363e28887329b1b1f843984d8b8bd622ca6c4c2210e65361e3c8885c9b0b1b9462ac78b0e1122d650888b4924b315404148c1924a154446089869b070c941bd4d8181a60d626bfc8d300c130ce6198a049afb13943844c4f90e2117420948b39166313a6bdc79110b535e606a83589aef1c2461989c892ff283c4bf445589921624282445388aa01b42294d758bea19da661c85f1426232c5108c3e8897112c6614d738b22163c3914d71877a0e4a6b7c59309fd35b62c9850498bb1a7462e4d6b87aa35a60e181389acf111c1b64d659072187a48cc0eb0d46188a463c24d1232231c6b1ca091095358627787269abf1b6c3114d5d8c7629526adc22f04e1355e6ab89369ab313ec3114d5791863556501884a9aa71f5c69e4d518c5a1cd26a7c85b1a9b32d45094d4b940e266a4cbca23132d35264558a4c9a8f32544e24d45810611b46a1c8e513d2258a6a0c20b0e7a1c924acca1112b134fe3758d3d8a221cba69dc6f7107d34e6105873d0dee1ea439245a38b42168a4daca0f136934de19b843106d534d64de88e9810623044744d3388460fda698cd2310dd34be41d87809a5b299468e8a609a570c941ad4d2987762152693c15f0835246e3dd80729193232448d4d258fd221ba48bca07122d348e65a89c49a43111c1b54d1f8f12217268ec02b005232ba3e0c4fb0e451efe3df87c09a3730c449c4d198fae345e371872e9a2b1b8c3994d138dc61f5c3984ce388e6338a688c33d09121052687c2f30129168e2d1886e9a1b255c2174cc19982212a685ca17126d342667a886e9a0f285c4e347c18f8201ca682c84b0fae32e2681cca110e134063eb887099ff33d44394cfd8d3e33ee27b861899f3231450248fd941e23f267bc87119eb28844658cf39402212a678c8c5140a212a65ec74b197933be43985af10e12386041814b11c223fe50888fe99db0cf421b841499d71e646494cb7996e21ca674c7dd10dd339e4658a2110e5339621e841499c70cf41ca4ce19442232c4f5880e99bf082c3a1872499bb2824637873099b713f40394cd990860cd41dd839499af231c48c4cd589e21862669c7c500e533465018ccf942e285248ac937118624541264ccd88f23102665c8c313a132b665689189993082c1b54cc58bea3312663c5670cf933163468676927b232449e4cc3889201ca660ca03142e24dc1ad4cbf866a0edc1cb4993942e264a65ec3d110a932ee3508618997321c465bca01196b288c5104cb3992a2802658ca05140e27ba657c6e30e1932b64f98a08921f27fc4874cab87ea2536465894c99530c9c653c029004e0d6a652c73b194713ec2a24ca1940e289a64fc8e312f327fc4bc4c9d8dd620c264dc5090e5d31ce639893699330cd442183bb072d325e193842306ad325651189ce99271b8c3854c9181ce1872647c44300e53236167827e92db25fc507896c99171c9c39285950f7a01ca644c7270e4a165427f4c87852a1e1a642c6e50f161d9a641c6e50f221d92640ca1313b7288c4ed4c7f8b1a0af40394c7d851e106a63dc58d0cf531e641e84050ced31de37d883e98eb271c639ca17140531c60828103187525164a28c6f93e62752636c35718d707a43944c6981960d6a633c415035e19da632c15f0ced318e23b84149397231c4e54c6182020dea45bc8b701a222d40064c5f8e521c8c3a0820e98bb1a6c0394c5b88821eda62cc7810f0e0b242c6807298af0bcc0f34c5591c2314e03088d5916e2352628c7d30e61313e458800c989b1bf42b387849897003403088b1141e234a624c379188f2804622ca23127d1ede3db87b500e5310e2b286cb0ce9310619b8431082930fe2318870987b146c2b084d8987708941138c39801a020c45a8a1111c130de4708082986b20c43cc89f91867216c618c8c5143130be418884b13ea288c5004c2d899a13243bf4c2b878604e2614c1fd06dd309e076861e984b082c3934c21983e2d9c61083a704162cc2611cb690c7e2db2610c39d06d6307e5b38c1d87462d3260dc02f017205f40b0808500e5) (q (ReplayFast.packedGroup 6 0x2d424e4ca071392274c38485251a313926724880c9cb3369472acd4d1bf5019603283d707aa395c5e64d738dc62f1245ac8b500192356180806111aa24aa697cd2f082525c64ff897099930b4c168837892df1074209493f942225ba49bc0b902fa03da496c1d7042912be0ef81dd0825104602681388227013458b406580ca22ac72e406599922a842088113106e12bc25580651cd912be4198cc916d639845a883250e862a845728a571cb22f3c72a841d086a10cc03984f91ae61c8c393878903d2217450c8a0712720d5c1d08b17009a1512089ccc916d610447308b510e8603ec550892d09560194089804d10aa12ba496ccc916d610447308b51064a1d0c07d8aa110aa2f341d1884b1406280450b8a23126e24fc1be821904e6397c02684b10342045248dcd4d10b910466648aa1123612ac0328117034a104441b84148823246c18684ab154233240328117034a0c645e58bc5125a215444c8bd1178e332455089cf047a077c0ee8410923722645e8891b178d39ae20e8a15942e285442e4e59886e395625880650342045a729c2b90825246e7298bc517821f5c4558bcd114a2f3c3cc8e5519922dac02681c31cb2246c425492d8e961d245e38bcb125a09644e78e6a9cdb045c0d28414925b24b4735c89917a124b63a58bcd178239543a58bcd0e922f2c5e38cc916d62b8c52a804d0386246c496884a9cd31b5c2584e67844a1bbc3984e658f121caa731c5d90dbd350e3ec87db0106350c2384c698fc221ba4f8c29508252756357886e938f0cdc209492d8fae1b8c291823f1406282472c8a1713e61e6c3ce89c713e227546898d190432089c284826b03d21c3426d84b509ce14fc4b885c913fe20444968300895f2f341d1884b064a280c5008a17144624dc49f837d043209cc13884af03d231a409d4e5f883a12ac72f4e61841634da72fc35703d209b2032c34500c939663718a031412285c4f989c713e22754385880f0e6207a417d821904d5393e1d18b509993393c4218bcd178239647278cc9108639765e68bc10c862c5c72dc04d1ad5396631f8bac9caf2f0472ac643162d33266648e53915a2f2a664ce4f071e394c5e28cc91c9e0e3c4218bcd17820ef419e8a570c7e190c5d68b170e86042c0e1804d04e604ec25580f702fa1052729ce4f108a2f445e383bd1086273e37187d7179a2f0431f8643114a2eb458b8bcf009a1e644e78d190a1218a44378a271452281c4f989c913e21c2440684db1ca3172429f49cf93a2273c50b8a23138e27ac385880f03d20bec1354e4f9c9e22ac5e64de39bc6273a727c3bd067a0e4c118823319c62a845728a57178218fc3218bad162e042c0268e2b0386008409d80950a3617542a18259096210c421a80f69c9b17a45e14cc9877a0cf42188cc89c97203c724c85d1c8f333c4f64e458836104c0bf8c5892370e741d18b51086212c23e4c7bd12351f1e3e380710f91372e0638dca92eb283c4ba4e438e161c3c37384e69c830cb423183f6892f30fc5b3449580de01b43e54399892e023c24a4391873220dc1c84e3f88d61af44394e3d9bce30fa71dc82d1bfe21c26d3c33d107e104c20c84871b4d38e617882989c6f31cc1ab46a78d561aa403946a58d4a1a9c0394e35895212841c94e3380de01c42284e31835e1262717c78d101932ce4258cb30e6538b61b7836b031203ca715c47d021a0e52644cc8900661c9a714c9f71061251611089450e5d343e0218d0e9c4f00bc019861e9c4b0c9c1928b6489ab19dc33c84d50ad5388e37186e517f9332e288883119961cba46fca0f11bd3886264856a9a8f1cbc6a387089c3f00bc01986209c3b062430e48fb8106041c47289e911f5386e19383569c3312241cd4945928a0de270bc6e31be90d9e1b38726932b281c4ca4e15940e27226ffcdff1451384e3be867c91971e644658d1892fb281c4be4e118dd61f846de494792d2251a707c77d08353836105826a9c1703140b04dfd866a20fa6bec6e30f3235f26f9c33d107d1ab63e8878087e711744384065817e1052031c06300ca0fcc57286ad113a36ae6d58b0087e71a841f94db3868e20fa650c6e30fae266e418886f194227e23b0c8c51a310fce3b08aed0cfe0fcc5808db315d10fce574876115e2028c04f83f31b6a2bf4582867f15da1e6442d8a19140e266c1ce809d0bd218fc3218ae1159204e409d80fb0c2e14fc284863715ba1acc44c8b089b6b22b456e43f395da2c143b08af10cfe2ba46d98b01109630cc5018afd142e225450a8b0910b6217c3c4841d07e536ce5828af1114e224457e8b090f321acc6d94ca38fa221c2566c45d0725230e19b8d3a8ec31d846fc8b088ec32bb403180650ec21ab433f8acd11852b6639f8ca2959b107457486b3160a217c5098a23144221bc5668ae10c7e2c044538db4959b328c39d8db491872ba403180650ec21ab45828aed0cfe2b744558b011186212c31f8df315c22b4465183ad1599230e50188c307e51d8644e8b010d4237f21f9c6b30bd2280c5028a01142e281c51189a9144e1d8432e8873064604f422e83f315b1382651488111c0f27cc4f84e05867620fa701c73b0f8138063c58d9c8bff006c00f85fe98e30dec638837891c7238c0414dff93e627543974acd8e862b326fecdab15c937ee3c6885a9b3700740af8d9a9903) (ReplayFast.packedGroup 6 0x3a9e71187910e113a964e189ad1d471b943844c1b9836301c3c88bf49d43118c4394e9f811e200a74ec031005e0dba74dc6ff067220fa74cc817103a1dfa74bc5f70dfa20fa74ac1ad02213a4e27b853e9d0b13b429f4e61835a045a714c339107e076c1b54ced86da0dcc19c8210813b02740294c1b8f1a1e645f94ac594e62c040394ac18bea1bdc27a85670c421dfc50b867b0f62306a55ecb4317222d7c5508bf695732dc453f8b48956b00cc27a8a989563187c0c58618955b0cec2fc883e955303b409a4aa5899213c45444a7780360cec53b4aa188461e6453f8a9d9a36217254cc3470082010c1c84a9580de0582548c031005e0dca546c9690e6618ce319837c95131dfc50b87ce950b1e04540c7291423075c5084a7f83e6325a53bc0e714bf0dbc1b682c5042128c62b384d894471cfc42a4a178efe0af43c34a118572083a507c1f1192500865378020940f296c50349ff94ae27fa4feca4f13f927ee52389fa93f329dc4fc49f394e627ca4f4ca7b13d1270e53589c29383294c4e049bf948626fa4ddca3b137526be53389ae935b298c4d649a9947e26a24d3ca4b134d269652f89a4934711cc676499f9472268a4b3ca37133d00fe016803e806b28cc01a492d8046259a050c0311259025617280a080a700b4029404f805a013a028c02d00a1009604b80248093025c0244025806e0092024c0370091006600c8094802f005c04a4015802a0252010cab90041281e552802093ff2a8401049fd953200824fdca91004127e6560802093e72af401049e9958a00824e1cab50041270654e8020937f2a3401049bb950a00824d7cab1004126b6556802093532a2401049a7952a00824d2caa90041268e5408020933f29fc010408b81160082044c0890041011602280208087010c010403f807e008201ac0350041259e5188020811b0234010404180820082030c96700c100364b3800c9263259c49840839376020a45ec9bb117926464dd89a4930b26ec4c248d993d2236245fc9e9117d22ee4f488ba866727fc19948b993fe22e24c4c9ff1345252e4ff894a921327fc48448f993fe23e2479c9ff11e523464ff88d08deb284437a4981942226ba4b5ca111301247e508891e91e3284447848e5941e23924afca0f12bd2476507891c91d7281c4754969942e38a24aaca171351253e50b894e9267288c4d340b592d202d2493c96912a913164df84c482f326fc0bc48dd937e2372482c9bf135923b64df899e8b6327cc2d842e393e60b8a418c9fd106123ae4fc883091cf27ec41846f593861bd2472c9c10de917ce4c885f28b6326242d844c592d61312199c93306650b8e49382e282f324140bc40b591da02d246ec8eb0169020e473808291b32394041406191ba018246bc8d700c122fe46c8060801b22fc00648bd917a003245dc8bb001922e645c800c9a871f5c6a14d478dc6351a61dc03b1875372e0628dca9b3717f46cd48b1805222c2659c6e31965397637b8e849c571f4c69f441187b61042672c3bf1c55173e19b8ce4821300e4084430381320c0a182c0990609036e01380da8603026418041f7805207da0fcc02903f1041e01c8106845700ec1154229807608a2116c03b0459145e01e85168a3300f428c44e9805613a2273c02b09cd012e04d85ce804b00940254049804a012206cc02701b124b615c892c9a070f3469b40a18142340a6b7c3c91cc135b60198d6e991b00cc6b64521808a148228ec0450a39147e022851e8a0700cc2814053807e014a2eec0a30bb903c601780f081eb00bc07a40f3805e03ca07bc02f01ed0c6e050831a863f028418f432181420c820e2c09f0389013e01f804e80a300fc02842a385463232088c0410221045602081148477010c11d41178082045a27fc03309fd03e601780f8863b028418e42178062085a11cc043047108f6021823c846f010c11b450580661412280c0330a01141e0198506842b00c410a421180620842109c0310425083e018820e926f00bc49b4e218b12388222ac03308a922c637186ed0dde00340fc88b1141e241a681c2b706393276038845a9443159433a4a0588e6211a4fbc5650f09274e2e8853e939f37944384525942e27dc64e41138a4a2032032c06508e62dac23c8bd108ba22ac5e68113178a39744568bc71a0a2f2a089c8ad022527260268542894b15942e34113978e1b8c4558bcd00ca128c2398b6b08f22f4422e8bcb0fae044c5d688a5179e1e644388a21144e27244064113978e019423c8bd117961f5c25188ab179a12942398b6b08ba273c68189d3140a344c42582190752044c13949cf978e019423c8bd10fae22ac5e6847316d611744e78b51074633da4e7cbc711560194251847917a234dc12a89ce9d231d0442a4e8f874231824f0c9f313c13a3635786de9d17013409d4e5d873a0e8c72e4939940e24e2744c6b31785277650b89dc9d0f0a1417c4e858f621dfc2c48722942b28545014e8383521052740c5e9178139fe3d587ad00e539f6146841291bf237c0414e7b857a0a6273cc42b10bd39de17082df06f139d6069842b06b101964558bcd00ca39c67388bac9ce705d41ac4a2193de27ac5038a2313a62814510884b10e20e8c1bb8b511a2639845e248db80c226ec46d4e718c7e2f02737c18b0dbd39b641e84149cbf1e3442e4e5d9cc2))) (q (q (ReplayFast.packedGroup 6 0x3e8e46d892308460c9c7d14d81884624d449e8cb5143e21bc6f8885d0fba1a1c34487a11dfd2ad637b85f50c3a186441f80e1067e2ad2285c46508ce108c19383ab1b0239d464b83591f6626c446b81eb019a172c45c850b1fa93eee61b87d51f753fee2c4867a9f873ee44384f7d942632d47e142db864e284c4a683f505b60fdc50c89391fda020c46c8c371246240c7be85e71ec6052c0f58f749ff31c94394873f09fd346e68d8df09af30eac6bc4fe79a360d627d1cc971f463f9a6ffc7e90a1e37fc6924ff789f6187a7fac0070152107c1404ff3848e20427f8c5f516da2f645ea88430dee20fc1a0833f140e2ad45408c4c9fdf0bfc3d0880e9fdb009c014835c9fd702644084fe99a9618da64fc87308ce3a8464f88fb0c6d05c63ef828112462bcc46d416980b60c9c0b8816906ba3f9e1fc81eb05013f964218b729fc729947904fe18f46139a79acf3510e13f7e1a0833f13f936061d58d811e26314a7abcf5710dd3e46755867a883f0c9c20f8f909fbb16ec2b54fcb9f9619d27edc7a90e4533466688df09fb328443c24fd78bfa0d0441f4fd598a635fc61b88b30fba15342d84fd398121b945fb4efb9df630523c7c5cd0f1e20327e8c33f1f9f1bfc41f4c77867e31da28cc5190c6d3f362a986609f9706a433d4fc9846a0e4a7e3c17d017203c27e2c7d717c9311e110884b188e3b6a70fc5f50d2e387c30c861d1aea19d4065817d01720584264858906b20244042841d0ad61edc4344fbf864e3efa470c32706b20fdc1fa80d1032e23827e1cfb910dd3f063d788689f7f10847394fbd986e3eee48f82809b030c9c2108d809f731f5c59e4fb787f209dc3c04fb5884a217415483f49f67119c2328c369e170cb47854c49844231244254ad195a2005400c8017137d3ec62a4865a9f5f253c7cf4fad8d023eae6eb8df09f53064c057814a9f4f19fc30e4fa585a6093a7d1c1951efd3e861938f389f3f02a405683f912d20b647c64cab864e108c6f8885d0b0a32ac4d8816f02ea0fdc1ac893912a126c634588bf13613e760ba8f9b9aae0d624d9c5850d1626cc0308d571e253e6600b89a89f2f005c4f94cab864e32aa777ceef01b53a9e3ab8ea69f2b30c442e4f938dee1ca277ecefd18113e460f7835c95832f342fa8b0114e62fdc7c486f7158203ac07086190f0227cc27e828b00e53e3e4218a229f1b1d7c1404f8b89f61caa7c4cbcd1f0f17d430e4f8589f618627c1ce1b1e2607ac6254f8189ea18627bfc3271e260d6445f80a91206052a7bec3271432284c49c88eb129a0fdc1fa81d30ec60a0402d81ef02963dee068835c9ee70c9c2118f7919de289c5128939199e253c7a38f131be20fdc3438f7311fa35fa7bcc3270846236446f89031ef237c442e86870d1235fc655cf13055232ac49a4f79864e28645098939129a3dcc1fb4f778ec60a027bac0d706b93dce1938f4706b23dc6068814a9edf31bc4734f6d875a212c7b5c3ad064e108c5018a01199e342c4a78df110ba3cac70d8f4706b216140f580d10c1235fc46b88b91b5e23f448e86f102963da614083f89ecf2d743eb8b589ecb1ba437388b49ec717942f388b49ec31bdc3924f5f83ba0a5a47dc46711f53d762f08be09b2f36bc6cb4f5b867e0d044f448f9812e026412842d585aa0b7c124410986f639dc47c81089eb32e947abc7d717413d565cf8ba10e721f5c5d24f5394c61ebc3dc8a6b0faa29ba7a8cbf50faa2fca7a7c7d517493d3610c8d8c9e97179437888ea9e931bfc14587809e8f0c9c21080d706b13d1600c801500851db63b385790ed93d0e47f891f05020fe4054814a9e831bdc3d987289e7f1f846014f3d83e6355c70d4f3b83e61c3a79cc3590196187279bcc111e6b1f5c60148e185b62382799c5bd1c413cb679683f69e6317d434b861c9e5f1bb43778c389e5b249c5164f2b875a3c4e1938f129e531f5c61f4f278a123462792c5e50bce22ca78fcf1f12d217c62f888b89e473b8c4254f2195e62abc4924f1f8de23c762f789689e37087c10d8c389e331f846844f1783d21c9278ac7270e460b1c1074f13883e07bc1ab41c984a2093c0e4822c9e2317c42f7814518713c3e2a98f0d92fe35fa785c46306f5266e37587e113353c26512886e9e0f13ec5df4f058bee13d426c4f0397e61bac5f84f0197e61f845f84eff88ce11944924efd8fc2300277dc3ad10953be64378ef78fc22f5a77ac6e318093bce3f08b589de3051c6254eef91e6235a64fc03d08ca21bc2d68c9f0a312bb65768019002a005c4d24eed864e25a2772cee5029123ee23288fa91f323e44714eeb9d423ba64b48a249dcf22e44c14ee591fe30da771cb31075a2d32770ca2719f23b7e4258edd9dba0e9c1d68b489dbb2cac1d18b2c9db70cb41bc4ed9850e1e0a2dbc5b70b82150a76bc2951c893b565ec8bdb17ae1f4c3b34ed381de11141b64ed19da22cb41d88b0e9da30ea41d38b0a9d9f2dd43c88b709d9b06a40b14ecb8762011c1284ec98f9201cc763c4fd0e513b1617882f503cd3b0e14a8e7f0f013b0673f877e9d7f024c2de8787142e0a5a75ec1ad02293aee2e085209b1b1bac6c64eb99d6a2dfa75bc46316cd3ad67508b669d533aa4759cc0d0f222fea758cea116ee36945ba4eaf981a304c6028ead8fa61d92755c1a902c13aa66068ea317f5) (ReplayFast.packedGroup 6 0x23dc48e86f7028a26c43c085e10f0a16fc47581d3083f0a041668802828b352c2f48145028e23ac08381d30c6e130445940538a160eb41d58b2515fe2aec538842307ce014c49a893d1b0232d450f886f1b4a37c442e90190fa21f74604867f0f121e644038ac117d5014e232850b075a0eac5928aff15762c04538839f073a108c1938549179a17840298a27144a28a46a58ccf129e381c6f8885d203212ec34486870f1a1f7445f88db1206248c306868106ba0c9c0f58247050220441fc859f1f5218da029c5e1064e21bc6d287d70fba107c06580d1027623ec0298523097628646a588eb0c6e130464f44bb9be240644c4441f9f66108c193841f06ba07ac0f989891be228644ca88eb0c1e12ec37a49898d121a1c77f45498a160eb41d58b2515fe2aec5808a71073a108c19383e70c0215245f585e91312289c5128a2911d6333c4a78e070dc237c442e90190d061a143c48799100e35fc45f8bf70fba247447a8cad06ba036c0038f9e995b07a41238729102213ec2e58bba931317a4232846710de36943eb87dd11c6262465680cb0276014c291864c995b3ecc2118327083e0d740f581f3100e37c450c8a1311d624cc37a84c30cb5201e34186851dfd152630083ad07562c9482885f50d1a032c07580e10c320d740f481f317ee407c27a84fd13e62b1437d8549144a333c42e87890eaa1c922a4cbf710de36943e88c090f662b02285c423064e254c1ac850b0a9221cc5138a2519f2333c4258df10c1a2f322a4ccd1195a17a44038549144e289467c8ccf109637c43408bcc900f2bfc7d68ae28a9321bc3ee8c9703d63c4c193842306b2329c5508fb3100e212c5e68f4701a21a0477f88b51be2152450989330cb5201e43787dd1f66247c3eb8da508ca119c193842306b2329c5018a09199e25a46f8885d0dea13047df8683100e3ebc7ea4cad88ca3c4c1938ca7084632b45138a2519f2333c4a7884b1be2217457f8bcd0d121a1c3c68fa2995b1194231846719a221bc6d28e750fae32b2668cabb0c762a7a656cc9703d63c4c57f8cad109608b45018cd1121939d643787dd1b4a11942338c9703d63c4c193842306b2329c7d98cd11406212c5e68f471ffa3d0c6f88da9924e287a668c32708460d64667894f1be23efc7a1495388460c9c1f38935127a253465a8a1f141a21cc4378da51be2217480c884b0fa21f7460487890f3e29c455d8aff157a1bdc77f816f1f6d142e2118327194e0d6406590510a1621cc5138a2519f2333c4a7884b1be20fdc55d8aff17d63efc34181470cae3e0c47586ed1801142e193842306b2032c64b81eb1e26329c30083e712a6289c5128a2919f2333c4258df110ba2aec57f8abd17d619fc7df86830c4635fc45f84fb123a23d45dd8faf0a16036a4a9c46508c6325c0f58f13064e108c1ac8601154221bc6d287d70fba39d466885e912a624341168cad1f6600f401c8abb0c6e36a44254cad812e026457f884b195a093a4a9c8f1123e0a0479083f912a2254c47589050dea130c3304f21828e04fc06d4cd1992e07ac789832708460d645f5902d10963efc6684e7590de1f746d2846508ce325c0f58f13064e108c1ac8ca71cea033481685e91e4228645098cf91266212c55d8aff11c63bfc45c86831f613c861938e750fba1f5c23284671e26329c6f886831e4140b6232846717d62a9c575884b1f66280c4a78f429f57303c5ed902d1f560eb46ab4fab875a108c79e8bf5064e0d64065863f177213ec311867f1f5541863598b36a0bf1b94475505d9156414a82dcbe90d662f6a82cc6ed12d1415e29984c70a01415661b8fb3202541462fa868d0c3934d669a86be9c3f387c8289053913a2ea2828c8ab1c3d38060f98e00a09f21bc6d287d717f9387e70f8b311c3e22945a2504d9b0a348c6d2504b8c762cd2824c3e910e1411e4e588e6a08b381c40650438c8a2f1a7f5c09b1fd541065db8645179140fe232903d8fbe21c2669c7c319a540ee31d8baca0731bdc3d7803100661ca281bc02f0066295c3508622a06b19145e5503397b62ee431f8c0ea0631f54438502f919a0092816c63b17953dd60258061131d108619384211ee940a61d68d549eaf190c5ed4efb8c8e2f2a70fcefb205222bc8128f571c3e2e9a815c649172d3d5e8128ba5174e212c5008cb51ead40a64529027982a3cde5ef863f17793cd62fa868d0cea1b7c2b2855f0bb93bee79b8efb1e6a22ba812c3ad174d3cd65d383ad1c3f2e6c4258a031a161abc19383e70d6618ec5ce8e1f17313bee4528c1518223bec5048a01196a3cd4703902117be118c5bd8b27077e070c436845d075a1abc3598bed0c762f3c346901f0dbe2fe42e48f3d2047204420e82fb096140863218bdea03f1a342fa8f849e6f3cdc5138cf91df6229480ecf23174d3cde4378f5910de229479b50138fbe0bf4809501b884e217a7e4c33f1f91406621290178f4221726c8cd130f3236446495015849e09341558302a0273824438501184423b6a807c6ef04361cc2806c61920171324804c5890a0107c649f8c5303e2390a6b2c73f09f6359439350078d2e1862802c0eb0c39400e48189230dee31343c2855f1ff207a41ae80d10c12052c475807d1f1b074c7c6500192720d627ffc6870d123fbc77f4f7b83e63dec7b24ffd8d0e1a2477f860d083d)) (q (ReplayFast.packedGroup 6 0xd7440685a30af63ecc62980cf1ec920261d581c9073a21b4211832710121d6c4c48a19127222dc359880b20a21a34065835d048e392c3c6893293131d6c6a484231be2217480c867f0f3e1e342a68685101624ce455845d07ce2e7c75b8ba310862ad2326c11d02e2108c1938aa10eb6193450c893906b2032c828880b0d6622de4558b9a901722ac5ce464d8eb605140e48d4908ca108c1938df110ba40643c4879f0f1a15343428fbf02de24d44a683f90c9a1aec7d9891f0502074c3128dae901322ac589475b91562e62326c46308ba0f9c5cd8bd316da0f047f8454d93621adc77f44c192a2289c3ad411d88460c9c0b8811d10e6289c512893915f2333c4a78fed1be2217480c83f507ee1e7c3cc878d02de051445f88db18a635fc4818923131a072426086810a9a16c41408f2500fa1f7c16b88eb02960024472873520aa149c02545b1927207ac0e9835d0c1223aa2a6c07f01023fd40a544c1839205bc0a28d7f15f20c9c0b589b10fae403c260411d82e204745098cb510de1f5c0b5411d88ca108c1938df110ba40643cf878d039235240a2811d0d0a201c46d8d7f0fba248c437816b144e289457c894f201e0a041fc84c1828e195c45986ed11d50476211885d028a35240e4878d0f3e40646f8811d08ca119c26086891312360445f88db1206248c3ee886f1452381c512894f144e2be4193816b201e0a041fc814b01a20d7412182470e6a167c40844c1828a35240e48327136205d40b7816b0fae21bc5138a2512722be44a7835d201e0fe47de824703d60eac42483270fba21bc5128a29129e381c1fc88110502172c49189910c9905ae4558ba0823b11942338423064e07246a48145023a28645098939129a24cc65a8c9706b23c4c4378da503d61f7461b891f05020fe40b580a918a63d0c45a86831e223ec20a2c8ab15b50476211885d0f1a1e7c6f8901908c635240e48465064e051477f88bf11ae236c3ee88f5121e248c4378a27144a28a448b8939129e325c1ac8fa303d63ebc34088b901b617bc2a688eb09821bb42d8822d1016047412741c991562a5a0a2c46508c6119c1938fbf02de24ec49a8cd7129a32d41fc886f0fae1f7440481c90502248c4908145010507260f581cf049105c64558ba480a7387c02981c902e222dc5168cad039205c457f8abb0d5e108c1938beb17ba1af435d8abd1426253465a83f710e204f416d8cc517992af65f5902507562c940e18aff157629c42118df110ba406433f879f0f321e3436f8bf71812172464f868918a64152516c8b7039205c457f8abb14e2108c1938abd0d6e1ae43298a19142624e44a68cb5192e3c4c1fa903f10e207ac7dd46538d721adc21183271be2406432986830d0a0fdc6298927186e28b481f4abd839205c457f8abb14e2108c1938beb157a2864509893912a60d645e680cb20a12af60e4817115fe2aec53884231be22174655879f0d12254c49a8abd0d7a2f7255ec423064e3dcc7bf8f2d207d254e2118327129a32d41fb903f19de065c7bc48b7839205c455e8953143224e45ee86b3039205c41d58b2512a6284c4a68a1b1c0e28645d381c310da2bfc55d8a710d5e108c1938beb17ba1aec7178ac10bc236bc45b880d0f3e1e84562ceff1fe6108245bc5e115762bfc7d98beb132a11942338a71064e172436f86930d1e2b141508f690af639d43078f4b0de622da7b4c46508ce237c4c58639009539d647f832700ba15ec30780d11e86052c0e983f895832f343468ac09c5f2e9c57f8abb14e219fc7ff8ac18dbe17245608bf719a31e644064ac1993e38bc604495395fe2aec53884231be2217480c87990f1a302473a895317ed2af60e4817115fe2aec538842307ce2af4560893d143e37c442e90190f1a334473acbeb0d6e201a668cc0912a719fc5d38aff157629c43578c9f12a6262264fcbcd1f1235d480f8fc703863cd2560c1710846325c0f58ac11426327c656c6b317b9327e4a6832706b2032c789846508ce2bfc55d8a7117d641445e68f4701a22f7435d85e11f6636bc7a186f111692b067898aff157629c42118df110ba3efc3cf8eff12a71aec5ee417188460c9c1d6884b140628245008ccf1a16253c7038cb51be2217480c8fed06ae40fc7df879f0f1a07ac4a983f510e21f5c0b849539f7e0c9c2118fed10da3fac6bf8fa3123a194c7b4475b87ea1d6c43848fb9406333c6f8842310ba161468583ad1f7e119c2328eff0d6e3dac4d941c98392303a37ac327084618341ac41c9875a355c0e485499796142e31d8bda83930eb4193842306b2032c828905a80a7387c0299025174a254c5d38adb1096280465a8873039221ba029ce1f08460c9c7d580530a1621cc5138a25122e24e467c8ccf129e37c442e901907ea0fdc3cf878d0a9205bc19384231fda325c1ac884b03d62bfc6298d7f117e263448e88f5050201f404082fd20260b5c7bf804b049e1a040238f208a17142c2a4c3ad17b9142e2858a2719f2212c5ee450b92a621bc57387d7180207263ee87d71e260c9c653846508c6108c4258a031412333c66b8df110ba3efc3cf880911ae3bfc0a2c90f006e0722029ce1f1f56108c193850b075a0eac1cf8a7115762bfc59281c300a621cc5138a25199e253c6f8885d20320fd41fb87890f3e1e643c6827702de314c6bf8bf71812) (ReplayFast.packedGroup 6 0x26f601e89bc93671f5c271886f0b56044c01e88711366067437187991fd6203446f898b139e1c244e58a1b10b6278e2be804a939f16ac2bd804a89c71f5c3718799144e28945148e1515f2333c7038c930e1234746898d9110b621747f5880f05621604168817711a9044e3eb86e30f32138c4378a271452385470381130e11138e2888ae70fae1e6427185271019138e01e87d70dc61e644f789ed13d638546678cb519261c2468e885b10ba21c415884e302ee26cc4decc53131126ce3eb879905ba0b4c6898de3101d26866228daf06f60de437680fd01fe30ea4c8c3cb1a6d26262d58953833a30da499c37b05ba0df247dc61d0c3e063466d48f79da6323a472c743009a150245bc6eb18a1202638e871f0b311d6600b801900811bce0e1813a820f1cec08384fb005a188c39586a30f9108b635b8d24825f04bc02986f5075a08b423284670de63eb45268a9715b63db237ac8ad174d15361d68f3c825f08b4211845d00a6201437990251d6e293c56e8adb152e2e9c5cc8a4d1e7a2e7c37a8b13025e2e5c4258a031402333c6858cb51be221747898fbf1366201c2a688fb1bfe2e82097c73b020e13ec091867f0d4637c43e48a190e5624e40f48c96824713ec7c28623106a20f4097812307291bd62118f3d173e2e6456e8119009e041c81546f3915a014a329c02f0066188a2a6c58511b615344f1886f0eb21e9a326c6490c822f72325c643175d16c6657852f89b6186225dc6b710dd10863598bd485b7178c32e42a597da1acc5ef424b8fa23422116c05303a722844568ba8820f176c652407b91422f7a029ce1f000a2d04029807b020e2d0c7e18601147a2b2c2118327144e289449c8ccf129e37c442e901907ea0fdc34086870d121e243cc878d04ee2ce445f88db1676400c59f417998e60d62083c10700f72a1c51e8acb00f605e45128fc2823b072c152828080f728f45658423064e21cc5138a251272333c4a78df110ba40641fa83f702de1e7c3cc89b1117e236c32b88f5121623ac0e981f9192e0d7408f8f2080a72cc44558b4300f621b43578b311682108c02983af16162cdc3598b39023a412a0f5c35d1ee20fe208ec1c316821a3436f85c9023a39220e6d045143504765a087990f1a2cec59f901f1e69014e02981078c762cda029cdd7150e28f456584231be2217480c879f00a6153203dcb4100f63df45438acb147a360421183271be2217480c84bb0d0e1a243cc87dd11b621bc4858a27166e178430688eb06ba033e0e681f880f72d047be8b43168201ec1d78423064e37c442e90190f121e7c3cc878d16762cfc7dc886f144e2cdc0838939019d041e4378a291c0e28944aa8a271a9611942318467150e28f4565868518a623dc4958301100e17a4408859f0b3a18dc3308147020d033e37b8b35147a2b2c59c89b1203e05d43aa8f1706b901ee6eb8a87147a2b2c2118df110ba4064684879f0fba3bfc029c84b18e63efa002ce1f00a604740b880cf1a920514002839d073e01ec211832703d607cc3cc885d1432284c70a8939129a32d4649870b07ee40fc6778197155e3dec61b41eb800a0e741d5839f00f621242118327039207ac50c8a1b1426245c703894d196a0fd41fb903f10e233bc0cb87d50fae0b6c61b88df11c61acc2f1891f1342243c47581d3050208b40f787a105fe192c125852f102507ae002839f03920e7403d8423064e37c442e90190ca61a1c344878d117e01846298d7f1206263c45b86bd0d76178461b87df05fa40fc5138a2514522be4475894f1c0e0fd41fb85b105ae052c00488e510221cd4288804a80f735240a281c908460c9c0bc8a25207e21c4677807b03e61e6442e8a191426385449c894d0e160d741fa83f703a61b9c0cb80a9187105e62118327199e253c6f8885d2032194c1fb879f02d305bc4d8407b8fae3f944558f5510a900160bc81691a92108c193807b03d605a46a48005126a1082002cdf10d12406434388db1246108c42e878d0d020c9c4a68cb512a60fd481f8005050110860b486f51be101ee03f807b01021adc7b941699a9205a40bccaf30fae273c7f5416988460c9c0b4817903d728645098939129a32d464b8f1307ea0fdc81f887103d6065c3ea828112460724041417999561acc551865282d31adc6778d4d1955033e08e8171019e0c9c2118809143224e47f68a13196a253450d8e07143a24cc232884903920514210879f0f421e3432686f30d6e3ecc77f891f01ae05a409f81788de7212449988091432286c7038a13129a32d40e4814508421e843cf8327084624e47f6886d116e1aec3798ac48c9b05140e4886d0c9a3ffa210c327084624e47f683ab10da1194233880d0b463ecc46f89a10de61acc4c48e4b1fde091c2108c529313173432546f388ce119447489bd11c60c9c21189391fda21b47ff8fb3132a1afc2f088eb1ed215ec4c4860f1e961bcc06888b89313017c73a493390da11944248423064e35240e481451012286450d8a131272381c4a68cb51af23d1c64b83591e2607ac0688933101a1e7c3c68eff0d6e3e8a499c46508ce168c7d988df1dfe22d44d085cd1e96192c3598f42901305140e48d490976193635d88b6819f05c408e864d028a07244368423064e20240f9879910ba392c50c8a1b14260bfc70a89391c0e32d43858f3b1fda)))) (q (q (ReplayFast.packedGroup 6 0x270c37b8a6299931a0442f4a6b8526106a523c90903f128de2d5872e94670bb43c0495d85ee126a4abc2930916106a3f2c29908311d760d08116885f21cc6778d348327190c503411b85e2106a011ca4f004622ac53940b58442336a011c11b00ce00bc0188023148610c41b84023948e226453d811b002600440078193135202d4531842f004627e232cc7e511bd12e62d1804a8047299c1d1884b1402311465a8a0918de280c6678325146e00cc00980110046003c018822106f2363423489c30dee1ca43c487a910b62174010842b08521f5c647886f0e6a15f44de442f864a0e8c0098011001e26a405a842f14c621244258a03141228046378cb509721e2432c44b994c612e432cc8a30cb112e64ee84b912d1196601980310e561ca437b8a6b1f5e1d5225cc5df14c6004c008800f0f5e3d4c4328a6b0eca21bc2a386590d5e3fc2217ca630066004c008800f00621b8441587290f721ebc0108a6b1f72299a05ac3e7016a12e44ab81f307460c944258a031a0e342c1ad835702e610bc15a8dc914cd12e60078011002627e40f983a3064a28cc011884b1406342c1ad835709723dfc37486e71166034481b44b982e6003c008801313f228dc01182b5085e257446d879b114629ba05ac1f307460c941f38a370046212c5018a09140228346838ccf1a16335c65a8c4511960d6c1ab842b1eda314c6bf88d7125623f44b8819b0eba03540668149016a20ac7bf870d0f3212e42738ecb19920c0a0cdc46b06f6066c4394f6d8f463cec732c58110b51d761d181f3064a212c5018d0b06ae10ac1ad83e711fa39943ae89a5815205223aec3a31096280c66788cb00460c946858357085628dc42d87a311ae23cc1ad8f71146e00cc01780130022008c00789ff01b602b43ae89a50d1a292a732c3a303e60c944258a031a16294e801835a816b0c94519802312d212d437388b301fa033405a4193913229ec0c98a471cca294c0098011001e1bcc32489ba9e8f10a480b4e65802600440078f47004239943a18f6c9ccb0e8c019802d0026004400780310a8a17244d781130fae298c7328c8e8de70f543794f478e923d1a7cfc7891bb13d1e019802d1f3d292e2fa86208237046c0c9c8ab0026004400789f313f23dec81b411b94962264523811b1486064c7e18a728327291c44c811b148629ec7f2819299e71a1c42d419399e6118c1968067005e004c008800f006231141bc836f135e0f247a3411b94f6118c1968a371466008c2118fad02360d6449a8939196a31144a68a1910e23a84677837b1cee0fdc7da8df110ba066c46f858502de35fa08dc42308c60cb451b8a33200637c46618a191426250c65a894d06f63a8467783f7014e046c0c9862b0211400e0098011001e19fc306865313fd238647089b08de700bc01686f29f5b00bc016839d07423eb224fc36f093e0dc27ffc4b70aa13ff64a3837c90c71e244314ff5988a0df24adc8bf12b610b27f9c6cd0ce93fc633a89a49f87019c01780311f853fb66378d6299bb08841d38cdd10953f96033839d07463f5674e8a429f870f341b74fbd901a149c3974fbb8862104a7dcc7d30dd636ea7dbc2eb06353ebe0098011001e3ebc6c689ae9f6308cc23d83909f5f004c008800f0e863d1c4d74f3d806600c479e4fad8de628ea7d5c4691cee21c27d1c2930f01389e303896880cf004c008800f107a019c7134f9f8bb615127bfc1f31b4336844254f7d835e06a420b406780260044007806713e63dee31d8a069c4f389c4ff4f7991b226e47b9c63b0d7d3dc631d8a5a9ed7190c4dd4f558dce1ba44594a91802600440078891114e2a42790c7d71c95295e7b5802080cf004c008800f14b63c8452b80671ea92a7654e835880cf019c1ec8a4e80cf0044007801300ce26fc44e89f9106e00bc0168891027604dc42a88a714f606e40108117067a292c7b8805280cf2274017802d1ee628ec03383d30de53dce7908a570c7a296a7b8c7411edb298c7b5c113135d3da60078011002622ac4fe4f558c7a26ea7a3c2211351224e44989fc9e871e640104a9194f600840898a6680cf01a4033833707a6115c5484f3d8f121e643948a629e6b36bc5094f2d8b7a19ea790c83d1c4d36760fa8d9c9e2f1ecc3d880729e270884376837d020622e2788c3d31e1f03b41b64e7589a216d42904e2f8a26145461c4e1f889a113c0394dff82ae19ea6ebc6411651364631e8b289b0323ac50c885c9af3176c2a14d49898e14824a0c9691281336e4e88730995b0af420c4cab906e105420d82bb08b5329620a82bb0835327e19286e31b9208844e28c95188a1cc41be83790332350a647c80d18e732c44254c51833e1b7a16bc2d7039e09fa562cde108320bbc73d4ac184161c9255ec6e1107214bc3844ab59a0e27b20f8c04b03e22632550c3bb108632641c980b7090e0442516c489082528762ba84e69367411c384497784161ecc3d8836b06de0624039475d92aa25a432e865f09861d7435b85791e1d232e21484e38f4a217225ac6e9065225a2089c7990dc61f5c27181130e5e351c46589d115f200ac2c08d07199e27bc649885d1fd620340bb82b100c2168c4c7852b0095044e3eb84e310de1b8c3cc81130b5626cc4f789ed1c2a333c384885b096a28744bb86290a2d28762c0893f0c16139a4e7c3bb0725) (q (ReplayFast.packedGroup 6 0xcc44b450758736096c1ca50738f16351a838c15f083141be3c8870aa0db20ec41983bd072941ae584806380c62ba26bbc7991aed41a6340885a95fb13342824af582be19ea578cafd15e2044c57a4db5899a1402051c4cd086d027e1968f6e810f17a47748cda810b04ec09c80b7022d018e57a886b0146027c04280870c7618fc5728ae11b6a2bc480f86cf00c61b7a833c0ed0c394196386882d06b5418e2a18d490a89244648882289b6b36d457e8113160a416e4528adca0ab1ec4279877f0b861362823c473208a05f46205045876a0db281ec78b0ec918ce4178632a01330b4804503996ca2e547088b8c802300441cb5037852a1e1280bc36f06d6062480b502d866e0dac815c439087601ca812c3390df60dbc1b587250e4e06242ca9017859201ca62bc6ff0ede0b1c62b8c8aa0270d0c1a289faa007122c14987fb111220cc3c04ff18526104c17b87809fcb106433887849fab0b4c81e4fc390b6217c3cf84271afd3ebe41b84150836063415d80729f5b0f441e9804e920b24145154f718df61ca27b4c5fd0bf627ea2f8c597031a01ca2f7c5ef0be13d1619b8f0e9e7b05ec0b14ee58cc2196c0ca816f1dc9257e211842908da257c6bf4ad595aa005c00a801913f53cb637c86fb13f5279601580290e1d1e9e03089e50f4d3c7e4258c751b093c5e2fa8f2d1ae93a560618e9495932b2400b8019002a26ea76bc83d106a0e4c1cb81ab022139d62a28e750a813b2605e80f49d8706240784ec18fa62d6a73fcbd720222e1247bc36f017a317a007c00f11ed387e0078e1e8eb3003c3ac4cd3801e334a722c00f1e2d25de007897691f7003c47d4e37801e3d12716c00f1d9138660078ec29c1b003c76b408b801e022a64fc00f1d81022600780888083003c0204a99801e2a62046c00f0119010e0078042808b003c02246a7801e1a9a3e4c00f0f911a9600786a49917003c7224c7f801e39fa62fc00f1c591efe00787be8897003c2254c5d801e317262dc00f18fd31660078c8a989f003c62f4073801e01ca548c00f18b11ede00787b694f7003c62d4a73831a060420b499f873e327a21bc5950a0100d60078a73135a10dc4cf8a7b0f7e1edc44e803513e529ee41e86a1140e187407589bb0c8622744f94a73801e1a8421b883d011a267c3dc8cd30f863e142ee861d14e6060c36f4a73801e023421b87af0f8615ac4cf8cd30d4220f4044861d02fa19ec44686ce94df18fc4e04a638d6621ba01ac035111a27a221bc6a110d210dc4fe4a4f8b1215a2521c2c1063910de0078447094212a421b8a98947f05fc0b0496785720a5a4a9c18102c524b61d183250de738dc425452b879238320c9c5a112a500d601089c30faa1e2401a8967125a1c0c37287c70a563694438819d0326212c6478a031412168c68389dd1c0e1c2c3848765190a203c0e5857b096e0b644748083186e238c4c38923116a154415183311e3d064e00789c30faa21c422e804300820e741c889fb08c60e8c4d389fd137e0cdc21b81928a57003c022803f144e28a470a8e070e12203426d852b14f508ae1b6837107a208420c9c00f011639ec6274067839e08aa017c21f05aa1cc2016c00f008601041918325064e27ec4d388451c31008e0f6832906b5004e1de8390802300bc1ca400f8046004c008800f005a290c03383bb0772064c4f9406780ce00b601686f31ed229ca379c0130022003c1d689fd0de628fa016c0130022003c7b489f31ef600b2329c639140d00b60098011001e27fc0168a9114e500b60078011002627fc79e89f90ca619fc6ec802d14c6003c008801313fe3cf44fc879914de22b45274f3d8d42194a68dcd1b192d3b2e0d281109d3b1acc6d24e6b8d7221ca069c42b01a60d7a728c6bb1a49378e0898020946708dc17a8a3280cf019c52146e78fc221c226ec4dd0dce1c32548c011001e004c300802d14c640dc54889f899b71acc4394a7b9ca22702033c0671d39299e3f089ae94b71bb437788b894a719d4449c5c50efd223e174831c84831f5c4d7406b902e2222034c3bf022100be1798236805b00bc016889d14e500ce1e381108063378c408402f8022003c009802d14e600bc4df80231086019c034803300d600c44fc888f14f6224c010824119b61d044d489af0fae00144d389fd078211cc1c98219046e024c17a82ed14721ca43e68d3b0f0e106c339856894731b8439884131cd62742449c02d1d95223e009800f002200b44498a72805f008c033802f00620eec1b7424180d200cc03580310e561c9c37b87cc805b00b45334107877e070c258402d949e00b45378a39005e004c008800f0062296c31f863b1382041c4ff402d9e7a004c008800f1ee226a47d68faf137e212c5048c6f1c0e280c6858ccf006600c401687350e5e1b8441686eb0e52270c3c49039101e27e41208a5310b500b60098011001e3dc44d48fad1096280465a802d111e29ec4378629140d00b62848033005a004c008800f0b92149c29f89c0911f004c008800f1ee226a47d68c8f19b6223c4fc4faf8046019c0178031076a0dba7d6c067073a0eb47ea4f718026004400786f313f93d4e0dd86de9e7b1f5c44c8a7a94771f4c40746f394b6190c3798a3a8327064c4dd4a15942a212a486c90d0451336e0098011001e336a765c8a714e5336e3c687991e7a) (ReplayFast.packedGroup 6 0x2e6a03dd1570bf217dc5038277052a01ec5f0915d17be22545ec87910dca280c4ee8ed4a2bb01ec4468be09def0dac6e6837080f717e42fb8a07052a2f648ab8a0313ba3bdc2fc85f7140e0a545ec86e504ee32143b38bdb0f2201ea8adc6e51b0e1e44640515790963d168ab8b6d07463d145a95157873a17e42fb8a07107a20d48ab8b53075a2cdc5cd823122b311cc1c95157873a17e42fb8a07107a20d48ab839308e62e6a8abc39d03aa34dc5cd4f45873a0ea45cd8b1908623d128aac5110d662ec28a9c16300e6069c21f91518512104a8a7c39d06de3b728a6c7f10fe600528a5d14b0dfa1bfc4d4514b8efe1e1417887f11399315e070861c80c7018c62b45f180c617c27d6c0631f593ebe0318faea02f018c80b502d80c640b2812c0632049387e0318e1e8eb3018c3ac4cd380c6334a722c0631c8925de031897691f7018c47d4e2d80c638b270cc0631c3138360318e0c993f018c64f401780c6005a00ac0630029006603180188d4f018c35347c980c61f22352c0630d49322e0318c8a98ff018c63f47bf80c61efa225c063089531760318c5c98b7018c62d4c5980c63162027c063009d0146031805080e7018c0394a9180c62a423dbc0630f6d29ee0318a7aa2930ad44ad49538832104c0d38952a28f018c34c869500e5451641e85f70bf20dbc0fe8040a28703b40c281871e1e20f430e400f81da003a837c6e520dd08561628214a2831be437d89f2a27f0b1c1b84f9780c600647cb513d907216542cb8620a277018c1058ac10e4e165480b51398c762f8289bcc95188a3624416837ca26b20cc41a9126a057018c815400f80c63c3c1b7800f1f330b140c684569d070b24163837299db03a41e58cec9a1b018c3db8780939b018c00c8f98927b060487548c9835e3a0a2d6c4631752340c5c9402f873e088437181f30e1a27144e68c95188a232449e8df90e660de41be802f04920d5c1ad85ad03320ab40b988df1a1944ce031869f0d4601ca898c6950cf544be3c2877f05e20a5a896c063002e005400c89a6a2571dfc3c186ff22530bbc14b512780c613ec7c287230e4e2ac42cb82c700e5449600f85630531448e031855f00e61a4c0a88676a24307fc762511f868a0d0c4df511d803a0442875c1a521d5207e40f86dea23707a416551198306071288bc1af034e19da88ac1570831444e1468780a07b1d2481e511196be2d4c31f81c3169e013404250f7835e43da887ccb519b507de110822503ed269632f865b032e2692886c1ab0191442e5128c3ea213118c196837ea20f044c5ae510584ee1d9a881c969144a21da880c2c5082543fe35e8873033218da87ec51121f71f846a350f980c6159c2af815702be01cc62b808a9de73bcc5ad50f78d822b4287ac5111a8d43ce5a5832d169143c679a885aa1df2e3c5c48b2f17162b5c5b28a93133d2ae655c8b2ca1db2e3c3cc8b88a1d702fc0b04d7d96ba2d445ac8d7d169d43a603180150eb1439e37187089d832d747608b589edf3dbc6ea50e584660e4a871c18908b543861e2841b03ba08da86fc063002e006400a89f8a1bb14842a085430b1e141282ac04d04e940f602682729c6f0bd46cec0631c6d04be1a4812e800b08fc002405390d6014a2aac6fd0aa91e4e3c98d9c8fff018c0be80728ffb1ff404987fe83e3026c0f8495f8856257a097c23f025d001643580049c5f00f471740538692014a78dc03b1e3515562aa905495430cf45504f7f875a3dfa552c4cd154940de372903c9d7f171475f4d958dd636520c9c09b0325262601e89889f631bfc81b4f8d877a3ec250ec4b7143928b619e8a2c9ebf0aa47c64f058df23c1238bc2ed1ebd028e38b80a292cf075c4b350db8a8216d42a250d980c6005c00a8019135d435e0318017002a00644fe4ecb817e3b2a687c0631a1d38de00b8e36a1ab210c1e38a22a1a70ed423f83929db7118c76d50d18036081462f50cf883a24b2866c343107d432e066835a95bb3f5456e4dbf908a0cf424483928adb15b426c4915803603c2023c047122a36fa864c01d02c1431e6298192a18b108c54e50c381da43061e7836ea17f108c42e50bd87920daa7fec33d1a7527667fe89d8a177075c10850b9887a21a264dcc9b0a7d42de14a8780a16b03b41b84d639396358a859c5f9022d42c61188392a15f006c07b50ad817e19da855c3cf01da3a2a4cfc799133d42a62768618a14f0c941be50a591be428e3f5887105ba37e2271c42509c5428668387089d1f0c94747509f803a03c2835cddd10e1416e685835e9bf31b8c3984b09842e079a582c335139d2c063c886e51b0e1c2c20e8af183d20daa572c1d504212b863ce8d7e95bb1f7c4084ad9847a09aa031d05b160a018c5728add15c237e45808891114e2b645788b089bf337e48354ae98f1231aa56ecadd11562c0431f8ae8a13b1a143418c52954b13d45524dab80360582031cadd1b562c244558062a1371a2442f406380c62c0284cc4db0c1d425e09d8139016e03da84ac3c710a936ae4488daaa10b196c42d85472109424e0ee841aa12317ec41f508f8fbe42362348870a1171e8442e82ad101d31962fe8c64a11308141b850878fd621c2842c7890efd420e3cc9068a10303cc1b8507f8b4216bc406507d8ace19d283dc8030f0141e61b780b718bd134e2698520a0ef))) (q (q (ReplayFast.packedGroup 6 0x2e523f1c21f0fc61cc28d2c01723493dbe3758f6ea3a317d478b8e210cf51f9e3f38370a39f01cc8ba917ca39b18ec5b651cb811e024440051c98e7a44ea8e3c3311b5d471641d836e9de3081c1b9413f827e3bc28e1c10b07c9470624886c9111146fe0d4833d0836232415d8298a37b010c1cd51bb884642fc6d483f6a3730cfc04451b7877e0e428dac4231cbd46ce028826aa363123c2488018a35f08cc1c851ad8da218628d5c6470c8a2c528d3d1a3234d46a62398414a34f06bc2e282f7234b005400c89e8a34717140d782f7002d468621388d4a33f11f46878335076a11ec8748396a33b242446b519b8ace44ba8ccc019002a005c503519784e609c415f831ca32b0cd41db90e4a32701cc27e8618a32301bc0c1918f8bba1b7a8c6d1330c39462e102836ea313123c1c95187841a405c3945185813a04da8c1c4891111448e3629122a3030f540e181348fcf0cec19c89e88cb31f9c32c517f877e338a8bec0e906d945ee31d8bd4a2f3024c048807302c615948bb831f0f8e0b2a8bbc825103a0b2a8bac445088601ca8b9c59500e545c60758072a2db45b433b516f8bea35d48b6c67502ae157c0394c71928623ac3768c70a2d717ec2fe89aea2d30f1c1e2804ea2bf10fc73e51578e9642761e288549e8b0edc19a90169df32c4c1d48b6685370aec14d4ecd83fe1c9a73fc7e1118a3632614c1fd06d5287e5b68e7f166d207e1028728900f289c51289dd11d60fb43b3407b973601ec4568bda80f73be45f0881f17be01ec5c285f517a62b9c5518a590976212c50f8b9a8977280c5008ccf196a40fc61488070fba12ea403c4672032201c46f8fc29853280465a903f1406333c80c887319de1ae446f8c37213a3f0a50fc8051df22f8440f8bdf0bea2f4c03d8b850bf217dc5038ae71546296441e883510720e746148b6d1d9a0e4c22e847d08f6005c2cd915716a6108c1938053143e0fd413b8f4503cd287e4a78927144a287c81f88732032217c35c86830d0a24927a2c1ff1e89455e41e85f91dae3be45f0881f17be17dc50380ed06de08147a2cbd502262f5a766cc2916da0e7477c8be100f62e142fc85f7140e20f40ea8231166e014c1d88ecd16a530a61ce85f90bee281c41e83a307520e9c5a98b19166e03b46144ef991322e6a148c291002d3b5641e8201089a0dc2766c36f01da2c62763c6eb185d374e11887548ed71dac226844f1d8d1dae41e837122ba184c669886880f717d45e98ae71546296441c9157140628046678cb500f62f543b58ed517c23be420e8dd308ba0ffc4388cef10e622843e886b917be217442f87890b0a1a143c08bd90f2e1f9c4924dd3a2ae280c5008cb500f62f543b58ed517c23be420e8a0918de333c2fc85f7140e2b9c52c883d1072374c0b3844102fe2f7c20d885d10be0a540eb87890b0a2f6439287970e7a2f5c6298b370fc236346ca86e710de087c4c44dd3a2ae280c6858a01196a01ec5ea876b1daa3be420e85f5199e3d142fc85f7140e20f441a915f083622840b18ecd17be06940cf885f0cfe45a40f481d5040a0e6c5a98dd316d945a641c8c5922c7208c36f515f9072458a77ccbe10bf217dc50385f5107a20e477c915f0826458e0eb82891c59457e22e91630832069c0b14ef997c217e42fb8a07107a01b477c845d10e61abc89991630832069c0bd915f002e11d45cd5167872e126a8b1c29522c32f643738bd69df317e42fb8a07107a104c20a828f052a06040a7817b17b2005c77c915f8bae1b7a77cc6af1df1457641e80ef06e13b5644a876b80f62f548ab8a03199e17e42fb8a070bea20f441a876b22be2f7c8b0878910ba10748b3915d00de1ec48b1828f1daa10540b18ecd01222004444515d8f9a0a548ae516780da0a248b1c413083212340b15161906a20f42fa85f90bee281c8ab8a0300f62f543b5916110721ca439284fb09fa2e6c424883d106a177c23c8bd70eaa35bc5a9916322cb10d42198072a2c7104c25782951ae22f645b683250a4945860f481d503ae08145a98b9b08f2104c20d841d086a058c49681a507362db28afc88d0ed5184641c872909fa1844852c8691e7b110453dc43f00e51dae5ed9157140232d450189dd199e17d45e98be10ed62f646d287d510e229ec13b89531bf61e3432887689d8f20e40398cd31d8d29ee22e883d0826107472f895397be207e4528b9a8ed72f842fa8bdb22ae280465a85f90bee20f441c881f140e0a54209841b214a322a03dd157140232d45048e07140627741f385f90bee281c0e385f517a62b9c551883d0e0601ec8af8be10ed62f6c4a98f3d17b229ec3e8887108ba106c852c17f02c63a7e0488e9e9e7b1b943c58da50faa1d9c35c86b7101e0b3c61b891f054529ee41c8c870f0229ec164858d0f9d254e5ed8be1107a104c40fc45d10e21f5c5eb476ba2be2f842fa8bd300f6455c5008cb5141231bc50189dd199e2b9c5518a590bf220f441c88a117be429420e89530832104c0d3845d02c63cf44388cef10e6059c3e886af0d72207c5ec86e50f2235ec3f386830ca2237c3b582a71afd207e41c881f0f0142965738aa314b2361c42e885f17b21e243d287a30d0a1e046bf87d110e221bc5eb819d0d6e42928afd15f111a2f7a8afc07b22ae280c667883d112a2f6c3cc885d083a45762098ed588f2) (ReplayFast.packedGroup 6 0x6c8fc88390e26141422a806f1f2219d28fcc25924de14dc939871f0e861cfc39d926b1c424a148fc8016a5172c2c6248b0ea50b0bdc1778780a4d7117493592850d5e06bc00b8d0f05de079c1918339067e1b0c9438873144e33e476f8b4317224a260028b5ea50f2d1c60b8b63075a2d1c6028c1718922df2942c67902a2005c68782ef03ce20f433a527384b2007c26d850508aa49b4037926b03d2006c00b816105ee19e43bf86af24e64a1445583991e06117423d8bab10e6289c70a870d173d4a169428869114222943a781fd1c654a160f4845d25073c0c912927b0d5e1c344e29281996a21cc93fd13917a148969128c16a4fb3c0c357927b0e1a271465a8873175549ee5e28bd517f649e631d9224a4ef27144e58cb5141221cc93ac84b182d49ce00d816124e31b0c33c526f803e140c27f86fb0e3e01bc2c4926ba4d649b60d781a70cf149ae00d80171a1e0584177867b107a079a934c491091e005a933d2630c39499619f924701de0804039526382fa05826c7ccb50dcd0e2e5f08c051b1e2efa12cc38b04b2024400d8f1702c205f47c34d33864e34ca930cb5916a62d6c7158b4ea48320fc0f3884504750e2e12c80930122007c1c586fb0e3e49042ab85b30b7a3fe492f8499094f129c36f525f913249765cc8ba724b718ec5cd450b8a16303a92cc1370272060c07b52578dd61cc292acbcb0bc22f6a929cbc90dd62f1a928cc151822302c5a28b7b1806493e3e9924d8dd63372925cb850c822c42920c2590d824902924c44b10d1491e8ba9245876a0daa921cb850bc22e0a920c091003e006c91ec67902c201bc0bd84ff243b14dc36f438b84b2024422a801b003e14140378161071545e62508868a2331b2c33c438b8d8219e212cc0930686096488c8f170bea10348bc86fb0e3e1cf41c55179a232096400f91790e8a14042c4921ca26f44dc91e8f03247f385457c870d247144de5df8b47181a30645fd8be1180a2df459485111d4e088408083a5226e271291eca2710e548ee7819236a4732fcc5ea8bf1176614446ca52378e1a3a9c5ad81f3167d45e63609178a46b30245fb8ea7182948ce1e58f0ea2f3096488c8f17080221a444a8157081a17d400f801b08ba136c33a85570aca14040398749115a45e40f4820124273c0c8fe92251dc63c0c909522598122fdc6008c150dce348c75352139096280c5008d07196a1c34900cf0110e14466360825922321cec40b9200a2331b0400f825908aa205c88c51fd9832305c5a38bfb1d663dfc5b142598686024c12c91fd1e2e17d420692130df61c7c3a09225107d48c61108e7ea45f0f44614522d87a20daa87dcc1b18262ffc6038bf517b6489c87d402f97f22afc5818c03168a2dec5b08325005d267e5838ac3168e2fec6028b63133e2df26ebcdd717c148ae6098bff1cfe301a914cbbd17be1904593522797fe14445dc4dd79bae2efa912c843244708ec0f34f039c463c0a1c5c1e704760e2c41f521f9832302c73f8c0284b309641a1809124261bec38f91fd1e2e13ec27e840d0802055c0f380731ba647a416583130ea947f63608259243e14cc29b91fd24433ec43fe85c6a43f096400f84ff240216247d887fca427096400f92131e2e487c2ab86710b6614048fec6df094e47f290fd213243b17d490dc6c10ce9486643992179a461c22909c6c12425485611881e6a427096422a801f1f621ff488c5211908e20fa907c36b06e20f3c079520d98223064605904d17f1480e5e28bd1179241345e551f797aa2f6c6c28bd884b30d0c049801f09121b2c9018259108247dc37d873f0e3e1d0441f823b0bea079c27f840d0b1219e28fbc6cb2406096442084790686006c8fb8f170bea103420081570cea20fc2ab81db1b6a1d2c8bc51f7803e1b2c28284550b1e47dc88c5203957a155c8524abd8cf21004434425986862af437d871f24063c5c27d84fd081a10040ab875503ce01cc12c82caa407480c55e520b864a14447b752058c7e2d3a901c71f0df61b2c23c84890686024c43f887b107e177c90085330a6e1d0c27c86df0b8e08ec2b281e707fe0a240398183037e0dc49029202a4130c946245205a40a2de46008c091686303c903c3251f7148165cc86471625480e5868b530c862d7a900c01f09fe16242c7851d0b8d47fe8ff8b5e957b1b2c00f887f157a446633a85f50a0a140c2c785330b8d2af643d84790d9612241a1809109b615942d984550bea414441f86df223203b45d391ff1752306c90089cb157a2e7a900ca0910960e8c5b351ff96922d745ad8b57183a3c7a8fec5570686007c00d91fb0cee1034200815710d222bc426873f0e9620fc0ed9178a3f717d4282873f214a22ba8fcc6c503461b7a8fbc2f723461b7c0d1887f002e1ff42b28fb0a3eb0e741d1839715a947ce407880d10ba216c2e6817723e30ab44d851ef90b620348f6c57d13613cbe0ab8189083126864d08daf08d23cba0c3c06d030e062c00c8015007e43a40998ac90c8e44cc4ff4de39bc626b264fc0730abe327a88ad02b222947ae0d581a5083547a6179849aa3cf069405f8116a3cb300c3408be4a3c701bc0388458a3c304ec748809ca3bf3fb46fc507d8bf641f28eec45f08c230da8edc20b07920dca8ecc78d0fa61bac39791d78ece47564ee89d0a3a70ce41a18b630846)) (q (ReplayFast.packedGroup 6 0x44da91fc1e90d5e48fc91252d18bea19d424592af110a00646cc52cf8d5e117426d84850912486636091a500324862966ce2109920232965d2631e614b265f08bbf0c7e305a963c33506dd4b1651392399c2a2be43849238a5832fdc6048c1517762f7460090fd8f2243f295fcb7d07462d8a90cd0df135a270c372879124314af61da8a5ea5774744956d26320a14a3e931861ca23702fc0884fd39e7e302a7c3cb8d17122e4478f8b8e9d4b22048e881a7157b498c7c348819d4a227488d84551d4a2af444086af1fa6096426d928f24062af444086af24da1b0496091fca51f2284752cfd322361154936825908ba3a9495d92bd257e4ab494792c38d820062947c6af09b64a3c28152ad9d4a4aec19e8843258617ec95652c38e0237cc2fe916b13f2378c4f44df3908637ca95fc45518ca19d42fd8a5793f227a452b89aca57b096488d8fd3257611543a285030bf6133433d840b22f14aee752845524da117426d92bf257a4b0c95d52bd89b64af435786c1003200547cb8ad50a0648d43a483a713994afe22a926d08e64afa961c6af0d824694960c019002a270c4d6904d00414afe95e86c121ad4af622a92bb98ca19d42fd929b257327fc95bc9f30c764662752c45524da136c24492af15aa006400a90df0a0627fc4e189ad0f22466475289c5192a18ec7cb87450e9600844e690d92567088445b4fd3a236115412c845d08ea122c17782e9090a4a9433d867502be10040ab840b011621a47e9527d983e2e9a7e9c4cd09b64acc2758073059607a493e8fd30e964a427e9c6af1fa549f63a2927ca56b3034609923b17c230145df89c5192a38aa7e9d203175631544398a271c2a47dc31d8fd2a56745e491292b1973249c631d8645175d48d693b923b10e6289c67c884b246945e6426883ea237096488d845524da49c424e849922f22a5494d921aa2f3115433d8835107a17ec2fe8041008645e2938c455255e2a5493852af8d9619d494dc5fb0bfa023254ac019002a2a542825217a1d245e62518396a237446c8bc845504b24a9433d8675223622040478399242e210c6e59283947e21a290bc45504b24a9488d867511021abc22e84db1142480c7818c55a3fa21cc5138e1523ee18ec5fb8c0918aa303a8fecbe10c76305a6c2cbfb181a3614609511b811e115412c92a50cf6485c33a86af08ba136c8fe86c3223611ec941928f8e964a3a941c08f242e14ec17482f308ba136c251874f250607a41355299982e4a645b152638172498a88dc455254a19ec33a86c3011e485c357845d09b622bc3a58f03253621cc5138e1522364a8a956c4cd107d4aae19692a98bc23ee28fec08f242e14ec26d87490e8a22b422e8881244a1abc1cc91fd175649f419a88730dae07a45138cf910960e74953813914be02e462f52a7817e0444931813aa54b17ec2fe808aa5472fe46058c5518214a8660d885ca4e7044c6075267979e18ec5ef523b9d5230628fed2251e063b8c8fe884b140628046838cb510e23c0491d8ba8a42f140c283801d1529484e29b858f0a0d3e4631d8bce996f18ec5e44c1d80de01c422b48758a66131c281425984b221d494e80171f2232dc9338c1c996f1bec38f9292983b3e4412c8875253a005c24591d1080221a42fa8e210cea1abc1f3848508ea117426d8c1d196e38a67818e290e8e446c5fc8c1918163044439878b242d446e60d8bab10e6289c70a8709173d38a60178bab10e649cc5138e152475339e10082ca996f214c4268e28983b3e4443a91d1080221a42fa82591c4219d43578157253a005c242848b08ea0ba4177845d09b6489465b9067183a4a3c3a684f700e607ec1654c1d983a136c27b874900e6446c9094c1d89b64894357929510e6289c6118cf9183a212a65bcce7196e3062673cef924f649dc5008ce71d5132de65b927a9f23096443a929d1f22005a94fcbbb17ba1904592529d835e069c6ba529b975611ec935529997f630346098b7d07463c7a94bc1c3010948fe781929510e648fc5135295977e18fc5f0526f983649bc5fc4f919f22499e37f92849f23023c43a85f50036499c8e8487584b2007c7c888750df61c7c5849293002e05740d786791c42157c14a84ff0f021cec401529386860bcc6c7c28f03cd2c26245848d002d21d67c8834304b2007c22e84db0a0a1154281806f00e23ec429d8d8f035e005c687828f0916121443a874b0e8a4a4485c927916114a46357928f9e0649ac9398873144e38543848c1b24df302c3c58c1090eb06bc00b8485091611d41478d0f0d5e3ec41a1801b08ba49bc85c80f724f2079c0f4821704c61d2408b813724062eac43a927b251b2f7431e8b24a4f73be442548759e06280c5008d07196a1c347808874a4f320e443484010cf549be7d886af08ba4894937874924062eac4398a271c2a18ec8fb526f88ba3ec491286af068649f40f481e7107219ec2008bab10e6289c67c8edf10960e741b54d8f9f620d0c22e8abd0cf219d40ae840d1072005c6878475091612140f381e923f21d2c3a2926b1e0649cc386926f138a302c6c78c02a4e72cec5f88bf316e21b9c6db8e10a4df1c344e28cb51742044c3738c06a4d72d1c60c8c05181a304c5be8ea90442271464a88b6a3f33c0c93d870d138a32d464a8bab10e62e6c93c8629179236545e34f91803e) (ReplayFast.packedGroup 6 0x30b480486e1106620ec2af808b0a76315c30e926301ce35d435786c324921d2c10988ab113a4b92924c5f50c3a02dc07380cb05e6117493b8869249210741cc8397073a33fc5d35001a002289a67fccff02f32e545b1884b064e05e293bc0e705d20bcc22e92d3073222b4251874f04d607a493b927397ee305c60a9273180149de9808a2710e649da980ce1519f21c344258b7107522c7293bcbfb257e49dc38652d3816e039c17482ef05e611ec1cb92e504c60f92895c45524da2204969929b0cea3afc2e28afd00e244aa969c455152a006433d850510724a06038912e91030bdc76c912a894f0964440871f094e4a04969871308ba4c0427a85f509f64744968815f0816270441f8885261e1ce43a0884326294c3e04689f3260b18fc8cc530184b2220438f84a725024b4c389845d26021ce43a0873f25f62bd4982930f262a17ec00c86c125a14c564fd89e9138600844d489af26274acc988cdb70dcd4c3e19e8473108620fc986c5fb13f94c1623c92af21ad4c0612c88810e3e129c94092d32602489c96191b4a603319496885fb23694b4663292cd0ce94a0604982ef05d24a947108af50cf6022c200815709e64b42913c0150b7a2bd290bc33d0bf613cc41f838320592bd62fe8af494df29bc50351b593e63dee7bd89fe894f4b4c95d84a69d4b2e446048c15181e46d45af4dcf982e4afc425452b8676373a260c6e717160c9c21184c1217d129e9138ea511021c7c12c84a70a561ce43a09217247e4a0290bd2d3093a024c71092a5079a128490b52e398162dec6018e1116894aae72f8bca928b0e7c4a25281972a30345e88c13168e2d8c6028be116fa0c9c954523fa47e46ec5a9523f9c4a014c5c6924316ca2e2c5978fb9171d46ee5ae8b4b16922d6c5a88b2b25562d62727c327237514ae91384a7108e14aa714cb9525c63062295d227094e220412c845d1c521abc295923f0e864b8497e8873144e33e44258c2324e2393a91fd0f7247e3b84439452b84b222047529227094e38a4969849d01263884952871f250214ac27c91750946485a295d2a505d20bcc38f8755079214ac90b805122ea13cc045833b01be127a940d22725a6129c24e80931c4209649528ea511021c7c22e873b0942485c1ce9280a42f0dcc931867a9c534b4c24e92a51c5140e65c59039165d43de5ca8b7d065a4a1a253d2271d4a4b4c440871f04b2117423d84a7106a20dc4219217261a1d0c27c873b248e43da90bd3010ce9129e75288ab1d4a11ec91392d31102096422e84a7260a485c87b8743261b4b84985c6c100320054984d1990c7627fa87bc6c121ee4694029912ca5132e4460b92891685485e4408ea5094e096423d873b0e7a08dc90b85fb0bfa4c1e5038a6f13e5485e97d847b25a6485c1a0867b02c201bc96184fea42f11ec3609216a60b1b048cf44a79d4a489c440845d115a129c3a192e1260749c473844a78eaa14dc25353019c4216cc25352ff8c7e40ea97ed2e917a14bee2c484c909fd4be65c587d7171d38a63898e28a5c7303460991b516c5489e75292d31102096495d848108fe4b4c38992e310f6489a97ad17506e14b8e2ef85fb0bfa4a6c7b489c3134e27fc19692e30e721d0401090d91f722732971d1990c763e5a913c6c31c513a9696988810e3e1c4c12c845d1d4a0e6424c8093254a388497186af244e21a433d841d02fe04f49318161003a0d0441f917907064b1c7988e33243213fc4398743144e289467c894f1e464b9e5c88b5f064e0fda913d2d31d4a126412c92a505d20bbc440871f244e13d427e808b0c3a4b9607380e508a64b461658072a44f4b4c75284990126388412c92a50732220438f845d244e210c1c1867b24c64b1c90c92d125ce48fa913d2e30d5e4b4c752849905e60e64440871f08ba4b9439c87410e7e489c97a52f7972630640298b60a5eb2e6497492f125e718e45cb52f1970a014c5a9522799320eec19a80fb06d6107491392ef979e4bb65ef86391779489e5cc92e910e6289c5128d4b199e217c42e8603244e1e34975cbb70c722f62913cbdb244e18da974cbbf0c722f82972d2e30d5e3a94440845d25ca486491f8873144e33e442592e79dc61d0c95852e59d4a0964440871325a612649528dfd07314a0635792e110964a0450052e3a5a63a9424c80931c4209649528674a5c3305c6048bbb17ba300496fc6e70a2236dc6ca52dd971a1e345c74f11981a1e346094ea591021c4c12c8ea50bea1b0c78888451c513a963618ea4a5b7190458b52d9970a4b5e3218b10a5ab2e8c5cd8b97174238ac5d252d38122388493652d1a43248fc42592cf940232d489b523f979a2e446048bdd18022d7c19385e11dd31bac77486e6a43347f45e84ca99952292289bcba30dce2e82752c2591d4a3c442fd85fd254a02242494f118cee19d40d38e210126124a752c8810e3e1c4c12c8491108a38a441e85fb0bfa010c01f8041259a0e5c33c926302c201bc0bf817b09fe3fe41b8874302660f92714c83f0cee19d406292cc9103096422e88810bea4a7475291d102be100443492cd0cea38a423a84790d5e136c90c4e29910217d4752825923a2057c96686750d5e1004434840b02ae10341f3929d08ba136c96792d109360ba404584ed09e201cc165923f1e221d441038e289e2307a43a382131e22))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc2e28802890703e47fd87130e3e09642c98493094e120c4fbc68d1ff1124e33288870efd120e07c8ffb0e2609642c9867f094e1a4c346869100e635b429d8743090617f43338785051646d2241c073250a11749a089f7092606ac0d1848307be04e498c8c472022286494e8c21170637c45a8529d972237c45af4493a50a124a4fbd285092221144fb883f253a0d0495c5341a682124c43d9342894f17ec2535345874e31229a1c83f1d360cec0445341908a37f2253c01d0ace129a07cc0f9267f1b4412c533d8d2601ca96ed33d25ba216a972d1bb251218ec978927ea56f022c97240f984b203e400e85fb256d4cae5e4932b17a14cf66f8933b96ba37ec5ad533986e20dac1dc80f2a66f2f345ee93358c722eea24fc49f22ea03cc998c3cb06d54cb65098cb525fa4104938932b8dce2f1a994c18b031a0dc207cc2590d1a03e250fc3b7258d27d69308b5c8903302c5de8bdf180638ac6084399a2ea476a07ccffb0e3e1c4c12c85931ada3fe429d85330a6e1d0c39d84810d22164c22e80f90732287c251932922ea0dac05d89f4943f0e6422e8a1f265348fc87b4a1f88ba127c99489f586724c5207cc593143e062c457924701ee03e405b81c313e9491e19a9246a4ef079c0454a1f8ffa22bc23d847d24ee20f43338a1ea4ef11ec93b932b253a0e0c1c6849f026e4a2461091bb97062f440298b509843191c31d8b18943f127c2e3912d15a2014c8d244818d22164c7fc867f08ba136c3498481019646ec99685df107a22645d39251143e10745d18c212022212c50c8a031bf6264c3078bcaa65b49b4931867d1c42024c24951bb819619fc26d847f091e211499585df107a17f407b80f307720dac20e8a1f9106217c50c89950c1e2e62240c5930d2601cc33f845d265a494424085df107a4cd48a7884b2662280420e8c4506e2287c31d91baa66b2e446048b4318022de4607832d1f71120693692510902124e44c8492a6674a345e64481a4da117404982ef05d2120471082cb0cfa10742298161018a4cc41ce836ea663217c8088a18a65f0ee4963532d88fe4972995d277253a20fa8ddd1bb08462e0a994c33b093d4c9e2e280189aef2fdc60086e31aed27de14580170dfe27da95ec33525794c862118b4ca6333b8c5d34c4797262dec6018c15188e2d12808c94319f2212c5c88b43180240445bc4ffb84b21a347fd5301a2ea0db2969d17520894ade26484a6a53b0cfc1a0808c90ef49bc43b5277a4da388400a84a7894e19f2936c091034e388433e4d7797ee30546bb8c0e9ff709643688ffaa4030cb44d94ffb84b21154646801d094e17ec33e4885979218ec5ec48819e062202441cbcf17be18ec60a488190b628645098e15196a48ec384920090ef341c667885b2545129e0c081a702c1096612c84a7110221dc389871f250a3fec27a85f5253a13ec4418885244e02344e093170e72200c3c0840922f12216441928518ca45bc6ba808d051a10043c082cb1036200a441c5f51106221c4428781081220fa441c5f522de35d4146840b0f02220c69d4ffb894e21dc3899285110209647fd81af244e49b439f84ef236949b67fd81af1102129c43b8713250a489c936825925f64c642e2801913824c0498b4ffb894e21dc38992850e3e220412c907d18ca49dc9478ffaa4db21dc3898881094e49b4443888526321e0433684091a7549b6440848d094e21dc38992850e3e096483e8c6524ee3fee4ff808d0abe3fe495b4f6ba0560dc243bc88124da17d443b8869087e11042008ffb00e521de990926d253a22047b592d3244e129c12c845d10ee14ec27689ad011a27a44fc8a07264e1d14010811321b14c9e4f48041011a1abc7cb8873144e33e44258643073a26ec09c93258386435a43bd29d244e1abc2fa845d20164c6433d87d10b8a469c20680190f0a270437090d910ee289c57c8d3d23314c863618f6aa5a73dac357926d0bea22041f384a704b2117426d82f708ea122c1778485250a4b4c98c883b02be157c805841918ae1074815861d01ca01cc21f93210e8a1d2c017899f10e62894667885d26472e943cc8b9e933f267c6095321974e49ec5008cb510e64c7e5f0931d8c862ca27b5d26d253a17d444084a704b241f4632916f1aea19d404589ad011a0a34200900b10d2437c503931d13d2436408980210e8a1d247cb91770426419c7b5531d84b2129c4408c6520fa11e44fe531b910620fa936c881094e096422a926d15ea49dc9699319110e171400c8503011a46d43a28802a6331dfc3c18839081a19ea969c2f7185a022a93bc6750cf220e420687849103220496984f504b213ec94e84a70e264a148048ebf002a270493b849911564c5e00a930ea4ef49dc96953018e72200a969c4a711021c4c942825925a606bc75f801925021cfc0d78015003246d2972c01526163e5a969c4a711021c4c942825920fa4a0439f928f236a28862fe8a2100294a3e0d380890bfa19da940d2fb250213fa895c17b0dbd22064408259094e44ac94e85f525a600549478f16a5a7220412c84a722564a7496984990bea4b9429d84ed011a01048cc84a311563e5c3218d6913754b96805867b02c201bc0368db5225d4b4e12c84a7225649de94e92498d8640262fa928f0ced220612c84a722564a742fa84db05ee0bbc17492851102) (q (ReplayFast.packedGroup 6 0x398603785050c3a03944fe4e2580de141430e80eb01de03941f2936c9a63389487949f781f2136c44a8d310bbe20d441e85f50bfa323428285032426115429d8749114227da53bc83d106a0e6c1c983b91d2927de781806f26d61abc79f8e6113ee2e445fb8c09182a2de43c8920093ef3acc4fb9359246a3b7c1ce8139038630745d48eb906d6289c0f48e1514ee47e279fc6af26be1b14360936d1e7e2e9c4f98f97077e08d4088839a9e7f0e744568f3ea6db0e541c98041046a43a29b5c67918a205829b4c3cb027134c64508d30a6cf118c5b5535da3a23cc4945c1a924c534c644a928b26ba1d246984eb39e062fec5ca8c1717c2306491d8eb3180a2d1c5be832d138a08841d389b3192a311431987329a63136c9af86af26ce2fdc6048c1518023a9c3f08d30a6cf485c36292bb09b6485c36286c126be3884282867b00e201bc3578eab24c6006c10888ad183a4d9679f839d06e63b8a9b1c86f0726289c9b0c39d19e13cfe4258ba3173e280c5008d07196a3a9c79f886ea6bf22b45d5535da516485c9568502a6b72c6431f8b149a472e445fb8c09182a2de43c88ea11a463a8a91ad23510964c6c5018d0714ed4ab63608e210d8a4ab433d4759802a1d646ce839a93ef27dc9ac8ed110954d665018a011a0e32d49a48a7710e54d5e2318b78a6372e4c2318b7a94ef3b3c231931a8ebb04ec53b875d026d4d565fd8c0d183248ec6188d7aa6932e4c6018c0b16f61f8461f531ba6362e22767cecf16e14c6e7538b8c9d9f2dd47678ea2a517485c936c67506a2115255cc94f1a162ae49908e40a44b402c28085930ce927de5c88b7908c64892440c1f316c11b4e34b8c8c894f00540b043518cea40240488e2084b32e7c6bd8ba281f3117412c859301f20d444fb801d0bf6132426384cd263649b4440871f09de1ce43a08df325161ff499e84a70032126c2198d030d8219f42e3840d0b920b2c17d93490da54d4e5dc8bdb0c822c8a9a4c94510e236dc9a44945928a1f5c3ea8bfca69321c45148e0710224c9e5ff8bb917b634fc603494597fe1f8460346d3928a2d8a253c09d1be619fc22e82e9264e129c20e8401205610fc41f867d10a21abc3698117027248a442f8a1914262be465a89f510e62512440c2590d1a2202948c3cd06d9220607c89f7263617ec93684cd09920d4412c859309b6141c3a2874b003e17ec94592910cfe11746f9934911014d2e36085c6910349ac9378f03110221dc4e892e2a69337cc44f843f09364c9c5029178a523117462e807302ae063433e87e525214a2e2fd934b10824d224fbc2590b260d4494587130e3e27da4a2cc05177e304c5be8be1181a2d1c37585110fa60c944a2528b84b2485e2c9868d0a0934067818a19143638544f0870917e62fd47568bf0940b0cdc94544838e721d14280435186a2281438f80f90bf64c6c93684cd099209642c98d010d2601cc2419217108e20fc20583fd0cfa4b0c993c2ef05d20b2a90bc4c9098e13342fd926d09de13d4349801d08ba121419e9217003220fc3fe92e101ee1b041c1838d0b8e1b6c09a8e71984239c2241c5fb269619f420584829bdf1e345d24d01940a1c7c07c8351099209642c9869300e61b442fd867d081a10048bb47e5890a0cf43f24a0581f20d4498d8a051bde340298dc4cd099217ec3c29285185a103433e81af264d340612c869101f20d442fd926d04b2484c50284cd098e132433f845d09b649bc368931b1e06220443b8c03182230645128d00a63717ec33e840b0916006498d85c6a6a32f145ea934f8c762fda9a6c7091396341c50d89ed101e30446bd8c06a697122c3658018a69319f4205883ea68f2dc41d18b56940b09643468a04a67f0a343c24a05940a1a4412c4a0584b2164c28380f906a213242639213268e1d2426685fb003a136c99f867d0d2610346268a04a5e3171c00c4a058816100441f8a05107e1174912884723f24bc40f49338a68f122c24680190d961fd42e3435184b21a341a84df597f6304c6fa8c18a6771cf43a48500a627126c936c1af24d94a1e5be8b63064a4a1a945c343042543de6048bbb1802303c5ee8c151bf63dae6f48e2a9d1f2f7c5b08b7b1d1e2c9a252c6cb0ff2129243dc3371ed50d4612c80f90b26136c6468d6d0e261c7c29d87430e7621ec349807306a2425e942828d188f1e043c284a38aca200a1a8c6910d2619fc22e90f726263fec9288edd1dbe311c5018a011326333c65a933b10be4cac25183510386425a1a8c3510c1e191c417928a86a30d4406a928ba5162c7a989c45d08e62e9c978cee31096280465a925b265543de348902d094622ba7fdcc1718122d0c6008c0f26262de275fcb750f1a2dda623cba71dbe280c5008ccf196a216c89b8f1090f709646468d6d0e761d0c29b85330e3e1c4c07c848b08f20c7c24685930d861a4c03984a7090617f4333887f0b8e2e9c5849308894f10241fe82ca890721ec41f40f984b2164c7fd87130e3e03e494284a713ee120a253c01f094e3afc0d780188907120c07c8ffb0e264a1412c8593188e17d43338d6d0efe1e1439d880325360a2c99e4c4784b21a3412c848301f23fec38992850e3e164c22e8d6d0e861cec3488c47093a211c9a190f723764a2431d92f0988f311c97253418c7640469788be0988f491c45744938cca) (ReplayFast.packedGroup 6 0xcec9a1808b21ad0a5e9bc8ff302f21c7c38980f927021d549ca91e309fe17d490d938323660a5c41b833f153146ce1de801504663e34186810b23654e0e90d86c5270619da9cad17508860cd450f8589229a1e14897883503ba35c29c0cff326f205e427d874309f245d48dd92890e8613e48ba93409eb73d6c19f8341134e014c4df521b8aca486a14bd27705220aec14b52778f0238dc93b880280d320f441a936d00d231527a9c6c51ea54de67f988aea66719dc33d86cb1c4149b61fa819502950f8602883e104d5315641e88350736367462a8042a49322249b88678855f2044157880c9fe749243668ff30bea17f493685370dbe06e497cd3331caf308472b52b787f20fdc16c8280a4db13fc97d806f0b1e4e4a90ec5110e693fce92486cd0cee3fcc2c4817924da067c048921d09f6463a90ed21d25f549b6366809101f201ac41a8ff30cee162471087ef1b994926924925ea35f00540aa938100e52a666fe8341077a2a62800c3df0261315641e8835046a0e6a4fbc83d1d8a4a9238bc06d02aa0a5e04582968da71b2c95b417993ee1b4c0bc85fd0bea484c22a850500de4e4c0bc85f50a0a01c403784550bfa20e44fb86d30e2e1dfc3c2938d225d1c5e4fb81790bea115436985fd0a0a01bc0b086790d5e21a441e88350e2e03e426d86c3114a1b049018e330e9e3c0c62a83b726d9372e1968b7899ff0cb44b4417993ee1b4c0bc8fcb201614dc3628c510ced2a560818e2e82f327dc369871701f22a549ca8dcb10d24024452841d0d5e1b0482880cb229a06242af900b00e6387c29d82c1058a0aec3a7926d21e6343405b8833107641d469881791722305c5af8eb524fa40020bcc9fd18ae3be48d78cff02f23adc97c526d8fa238dc135839d174e46be68481789b972a549ca89f70da61c5c07c85050a06115403780710a7619d433d914d0e9e382c0b090eb0d5e1b0400d912f106622943ac86d702664ccc6e58a0124f5372e65a92d91d6a4c7a05bc0b700812a564fb86d30e2e03e493686c30d82388433d935d0a0a2a5403780710e9e372c0b04c55a3fa31549bc846317122e348268b8e9b9743ac4348dcb114a211c22883b7235d4de65b88b75209a2dda4fbc9f726f220e42fa85fd191a1414909845500de01c43bf8785225e4e349c9c6c526d54e360b082910b8a19e29bcd21726f21b1491286770a6e31429bcc71713ee4e5490b80f909b64e6c35786c10e9a1d3c9398de30a764e34419883b0dfe022c9bc84f70c3a315c8a680e701ca1ddc3be8073060e0be4119939310964e7e9cc8b530c862c329bcc6af09b6141422a806f0cf64534875911b2726212c93f839d026e30845e29379179d4e366f1921709b64e7422a8de3273a157c939861d26de1f4417a82eb271a212c1ce826b273e01cc0fd808b016e02ec1c89210a73f060c0c484b1115d4dbe9ce855f21e61e04143936ea73b1dfc1788784a737485c33a900908a94e661d183af161d4e5e5c48c3f16e14e5690b86c3244a19d433b853708aa1b7c0cf9008a727280c500938d1a0e32d46fa9391a71e1f5c5bb8ea1171d4e3e5c58ea116e54e365018a011a0e32d44378df49deb07ec1354de3802a378a6facbfb1dea37d26f1d0df21b2005c6f191a4a7170a1c045822f03cd4e265bb8b5d07460d6270bc0151c2d4e1e879808a9c2f437c86c8017135a385c010538583f6079a9c1c08f100637329c0c7fb050e1e029a7c15b011146e61a091b8a4031e6485f49f78e2e136c93789f70bea17f46468505242611540378f0326d61abc361934e8eb3446c3ac4c31986242fa88dc23307260e6c1e1911a93ef1c5c900921706a227da9bfc20706d54df65b8811316ed4dee0898ba493ef27dc282845500de19d433d8fcb1d5643ac6e586c1094e211c7c688aea69f480c8fe894510de289c70a91f70e124d3a9bccbcb02262f1a4fbd21713ee323422a92ad8d8619d21a8d2ad06a14dc62df8e20a6b31b1498cc6c1002d480638b874e93ef0d448e8861d0d9a498a38bc8a113ee1c5c41c85f508aa3a628fcc42307f11c5e4568716a387118c62450f38dfe0a443c04717a42e1c5a79fc6ff05161e1238bc71726761d242c48503229a1872730cfcb0abe3734712c6c51ae937360a8815b21e601ca55cc39b0726470c0204717912a27dc3a9853b0e2e2ae47128fcb08aa1ddc30e8dcd0d8a19dc0be80b921d6067c09c8847268603c2712cab913ee1d4c71284f723f21872712c4551f952ae64fb8ab90fe61fc486b4ab993ee1d4c44a8717175203e455c84f70c3a45342b2935926e21bfc3be8e61240208e4039830b05f12ae65d4850508aa01bc33a867b0efe1abc09e8e0b0dc21bfc79f92191a623ae45138a25263223ac55c92428e2f27dc3a980f90e2e13dc30e8e25102e47e29bbcee31a1147e636291f8a6eb212c7efcc75195d38964fb87531fbe03e438b861d229a159427b937326b24dc422988330dfe1df4712821322ee01ca9b9c7f321ad4dc63c0935905224dbc143920121bd4dbe039829701ca022a9acc0ef01ce01cc7a489fca29b19d4945867a8e2f141422a806f00e219d433d81a91d56382c875801b229a44bc3c188330e2e0e6a900c015139a44b47cb8ad1135a4c842a651f98cee40243ff80b921e73d240444f3f8a0a11540388c1d0cf60844759d26306e1))) (q (q (ReplayFast.packedGroup 6 0x498a7adc8431eb620fa95dc0c1115648fc2fa80c10e721c4c9d893b71b8a17d47e592ba9b8b4e745298dc4a76f0304389923f276e388404892baa76f17d44268aad25033a6c4fe523f81821cfc39c871f0e264ec407c8ff91ada4a0491f52a9980630445a28c0b17be2f3c9548b7aa47f163c39f92fb1ada1c7c38988ab00de05e439f87410e7230749d993b7107e210c91f53b782f21ce43fe873f0e8217f428e934b247e4dac9c993b4a47f48fc07853b5906a4db462a83c71d294ece0bc8e0b06e217f48a653b191220302877d0ef16954ebe19a83bb258e20fc0ed8a5ea75b2e5c5cd91e38c822c4a705c37106d60f4c0794179907a19ec7e58e0a818303040bc91e30e764eb29a0cd8d1811478e8f180c10b2605e49a093ad1802305c60787d717221c7c3a18b4325122e9c9238b79044230fc513894315f2442439a862d17b94d068f180c102f24d049d6c68d1ad94d062c9871f0a7613ec3a19340a72b0eb46845341a6824dbc8ba9247272a395c06f83cb06d60ce40e1808901094e568ba837307964be2998d33117054e369908b7ea6bb0cec4f951e38182478c965c899174d478e346889926dd33c650c8ee319e137be42d8def1745412e45b8ba08897412c59b40c18182112c7f9c8a5174d26e65c68b81171628243f086eb18de34f45c2444b9fe6112c0bc80c110d226e445292b10bea47449ae86751c4202449654eb5940238b665a84a7892e2dfa225c1791fe6030443489b90e3e1c4c07c8e2d0e7a4a0427e844b174e4a5425388b1970218fc5c244a78bea21a422593831c3e22c42538ba0916349f4423884b107e28048f18cb50cee1abc75a44a78bea294c253884b0c960e7479880eb01c24aac039938d2715129e2258e1f14a608fc20e8a03141228046858c6f196a3a643578677147e05fc2539395014a01cc143839d054234343e88b9b152e2e5c5a68d3d1162386a74ccf5910dd38b643489b90e3e1c4c3aa88171d321e0497d82bb1c5a062479849b989f61d0c27c873b1c3e112c94491bb13724d6e54c93318c762e1254cc053169926e689c91ba91cf4b8c6db934887172e3459f91c316e903c65ca8c0d180a2d1c5be8f53065a0884375838b11cd030654c80f1257603024b1c7e10dd636546c6886f007a0b742d5819d11b226e44b186bf08da34f4599812f169d19361c981250735192e9ad864d0c9503060bc80c10e764cc29d5cb9116864b840978b5ea74f005c9d0c01514dd4e066849369852e2e8a998c8ad23654aae6ce90e9072146ce9588ba6852f1f845d040c1953203c47f9817901f20a5c06042698f1a203a060d2bb115e030427f858f23664b248e990411cae0f540e180850dbe09a435784b102d210745138a2515f2333c758c48124e24aaa0b4ceb102d22e328d9c75501831d0c27d8f5d09f21c7c457923f22ea46cc08b811501824cc29abcb9126ae3fea8d9c4fb0e863d7491f853b25f2070c9b44f5d9826305c6068c05168e493c5be42979fe62a6407881790e3e03e414b8f5d257646ca9b9cb8d1b1a2e2a8d9c51d0ffa4bec27f806f0b1e49749b990eb269646cc034867aa6e7163c97d8f8d00264d2c6ce536f97364c5e31d8b98a47b17f462a51f3971e014c5ae51f18f1a397c6fd87d5101e20340bb857d23e13d7614b8754817f02fc0204a9982f22a6407880911c421cec7ae91f2871731bc1c551f38122388427f858f0d8a314433c4a9981e202447108ff302f22a647aec5f51f952af60d68f5c95332af43a184ff0b1e2a628e9cb9126ae4b827aec1a50cf12af655e87549ea73d745e84abd8a6e2a667a988ae83bf4e4443741699b4a2e3a078c1790e2605a4078873b03be22b42fa8a5326e643cc30e936f07c300541a3d3171381077e0bc816909fa03c43628d75102e37320b4c17901e21cec38992fb1d3103c67f993a101e205e438f871301f248f43aa928109fa17d40ef93a7157a35d4423883f02d217d4423883f0d5e294c1f0834721e6005c3e882eb274a01cc0e093810962032c075839d253e0c8c68491f323a630621f0ce9b1382022c98741dfa74e17d490d8847107e2a640b485f5068e435c0f181df21e60bac16583e100e64ea6075918ca74f17d49c14a538aca294a9d2c28726f30c2416551c3865a0e9c8e1523d82f213ec3a18ff327421c4c91e8847107e4de419d92e4a6f34b9419c91b4a47b4de429b8f5302f213ec7f9871f0e2620f42fe93a305221594360923ca74717f48da4291852249da9d0cff302f21c7c38980f9052e4a049bc85f509fa1d5490d938323664e6c19f8dd30522079a9cdc0410086004a449c56511254e561198391017e010419f8ec521e54e3619f808aa7034e74338818f00e60a1c18382caa5cf0cd41db836a852f3fcc0bc871f0e8613e4457924725121d0c27c871f248e13ec9a040f1a6f20a5c7f981790e264e043aa928109fa03c28f9cd091f362d8a888c03b0e6903c68ba85f52706211c41f80f102d302ec30e40f1a3c635d435785f52436180420e864f068e43cc3e880f114e22bfc5c88bbb182a305c6078b7910de118c6618a251452333c4a78e07203247cc973858502d103c6698841d0c3a032c0c480f107aa308c88883a31f354d0e7df89b0a5034bec27f92810efe1e149ce806f00364e340488802a6834d048dd51e382fe382a54cc8370672) (ReplayFast.packedGroup 6 0x136c92491d71e06177c6fb85ad01261b2c96586df1132071422d831d095e09ac1ce83c3109647fc5018ba91a0e25a41928ece9bef20f40508df70825475e2fe883d106a177c4f989bf00860104045808d22d600b44e191f51d8d1bc65018a09199e277470386f09e9f3d3c5d548d39a7e2e5a378ce5f1bf61e340bb880f0ece1da415686f111a5394e203867898fb1c7c2fe85f518fa394c8eb865393fe194c4e051d7818217d497d84ff0b1e01c4037851d094a03e48eb91fba3f64f3e456845aa3f727dc41e8839095e363c40b934aa3af17d497d80c11f6227dc25284ff0b1e01c4037851d107a03e43aa85ad0d824d2c91087d11132116c2098277256230545dd8bdd1802303c60486eb1c561e348eb50fb93ba1d9a729c5f518fa13fc2c7851d25f61c7c2fe88390182228444689f70eaa4efc3fe934b1adb4c1c2d6c83d107216b263ec5f5018213e485285fd236a1cec27c8743107a1c7c38984a5018203e47298d6d0d821b143378c7d002d35b629b883d018203e436f91fb095a07046b64e53907a20d4361888911321f447298fb10cf2055c03982890826079c20e821911062e9c771884b140628246678c6f1746397c92b8bfe9ca720f49b8867314cf0a5420d44a5818203e419b84a514ce164c30b91472056394c43d4a67894a299c82880e701de03e444885f520ce03049e790b909b64f4480592251f961b0487d88a714ad43ee02890b9066e3ec400b828f082610741b48365114e45e43a8922924de078413590fb05f64ad44a28e4aa7a30cdc27b8745205601cc8a88a56a79f0cdc389871f09fa20fc428902ca7970cdc2189232a79334244f4524f973e1e445d14f5b89fa21ea6b6d15100e5299e25280c1217203e42fa861d14ce039c8338d6d1eb6402c3a98051244a3f2c3609307066e07f400b828f045e0c3c209836504d53d6e2fa861d1ada039c0779067066e13dc3a48895205601cc209828d051227cc4e192d1137626bc4d489e90d5e0ec478c4d6d94ce039c07785f5066e1d3427b902b00e6104c146828914ae1b0c9684a6781ce03bc2fa83370e3e13f4816902b00e60e74209828d051227cc4e192d10d5e1b0c4f48a671a11129606080f9094a164c6468d6d20561cfc39d8de102be493a2d6c017045e363a252c0c101f23d6c2d685050a06484c43a8071094a1d143a593c8a49305743669248a7932bd485c8337112227dc52b8fb11e061ff49a58de3051e104c20e843117560c844a28ba105f208643988ba913a24ed666792a0a6a307a43874d939b263a9a95cc017046a363a252c4a524bb22b492e52afa1462492400cfb12369129606080f91eb627dc2d685030a761414038806f217221d49098af5066e136c3a784a514ae3ec40fe926f0ffa4d2c6f18801051e08bc41c841305f2264433a841d05f648643578945241a392c5d249f782ba1b1433c48019b1e08bc6f144a595ea42e436186750cf21b7c41c883502ba226444481c5094a27dc0fe92a5255e20024fbcf0324de0f3c3e8883913ee0c74135821926a21c244e28c951bf240ce6008d03978e18ec5eb44a5894a4e747d892b88b5b030407c8f5b15ea0cdc389871f20661ce439f8ff900de01c42c78e0b083a340c57a90b9066e22449df85ad1be619ec20393c88b5b147444887fd269610746818af5066e4f2c362866f276a106c2d682191b1e4f369528298a797340c20e8891106a14743fe934b15ea0cdc33c815d080e214c9b693c98b5a08649e3c1e713f916b65d5894517464f1c9e48871174a412c2d653c9944e289457c8ccf0902363472f8bfea78f2dcc5bb8b7b116e4f166f48e5e9b1f363c00b5033818203e47ad90330e3e1cec27f806f15ea26448d953c3976a420631f8bd693230cdc2188991210140ce06090b901f23d6c57a924f0eaa35bc81988aea77f3ec404693938efe4e744015033818203e47ad8af5249e13fc037858f00e203e47ad8af50eaa1c7c19b920f083a35bc85c87130d8619d433c86df106a057420381c511121e141e790c113ee04ac18e826b04324e4c819904b182a4ef65e7864517794ec631f8bdaa097397c50c8af920954e4e8208c08a707308c5bc524f8e3e0cdc3a184f9205621ec2098de102ae1ffc99c828d051227cc4d489c3135e008492789fa9eb70cdc2c4845520561c7c2098de110f6057c3ff828d05124b32060c0c1113a3d6a95dcabd022143be0898b889eb7030495d9051247e485c2fa8f5b0e8a43ba7add2bb20a248fc90b85f51eb643be805914c9eb70304455923f2576414490b93b9276248fc060874b27262eac95d84f720a2485c2fa80f92706486c6f18f5b277e2a648774f5b9086214c7ad8fc910764ece05b8010a727030495d905101ce17d491f921709ee4ec442693b92706486c74d808b1bc54aee06088ab2576030491f85030e961d149de536b9432284c70a8af9196a3b3c61f9038a577030491f85030e961d14282807100de11549098c8d276203e44558c1d25764ecc0ed8210a577323422a850500e201bc60e8321276608440eb81d500361e149c9936b0ffa1b0417c8de2a47f48fc44e80c0a47f48fc34692baa78337a46fd53bf9a622e4c6018c11168a2d845bd931b04421f5c61f839f1b714aee06088ab257603043a08739277b4ec45d593bb95322dfa9dcc5f5229a474471093b78122)) (q (ReplayFast.packedGroup 6 0x38747a7c343052a12bc0f34e1d8d861abc6408671082a105c1a2829301124c3c4e04c8195ea3f2c3bf914b13e626fc4f487d127291b4e4008d63042e1c4c529871f10361abc06084a501f21d5427d86d3272619c420a8a67106e32026b1c7131036200410b80c1094a03e46b1873b0d863c642c4867125f6299c3578e1d04970d1419e840313e627a476e824b0f01387678c867108360a3470e80729e3319ec20387849ac71c7c389881b1002085c25280c101f21d5427d84f91e7a294c36993930ce2358c533c34314cd358e3578c81106e106c1468073086a22ba50ac1ad01911b4e3668a050da60d0c78c4a058d9a0d140af8957244d206e40082170182129407c84db18ca19d433b916d1ca616242b2815d051a285440d933b1ac6104c1a1911f13e6022c8fd8a049ac70a340ae8c6518f210cc1628d6324ee1bfc52b4d6382ba400c7cb9249183e28166b18e169037285425288010182085c8b6828d0cee057433a856501f2136c3a78f4f082634bc502881b05953d3e6328c7908660b1475486ff1e33383476280169d5327cc4df89ad135e26a479181f31fbd285640080c1042e45b41468c6501f21c4c38f8a150e863aa42098343260d3aa633a85650cee05748b6828d0f0238dc6328c7927164e141a34a158182200410b916d051a1c4c3c0871f0cea159450a82cb10360bac4018899063d285640080c1042e19d42b2867702ba45b414687130f0238dc38f8c6518f210cc2c789fc900320044508217018228547998fcb1e320d0c07c931910023aa499d8071094a030410b8a151e6619ec0ab93ce9e732fec6068d9318313aa679c84a50182085c50a8f331f96200478c834301f23aa420984af142207949564ea989b610744568b9f110230246c98c14942b20040608f1906863ce410b84a501f2136c912904b0e920a24209843f08662e9c440cf231406341c7818b9f246e220438648019e723d3c0608f19042e129407c8a151e663f2c754886901f203042528f391e323d3c10b8a151e663f2c33d87fd0e9e0d0c20391ff10661b0400b8847045e200495c51ff8182085c07c84a51e723c647a78a151e6619ec0ab874d1f963aa421f807309ee101c29d87fd0e9e0d0c8ff520d84620e4c13181e6a3ff006c36080170eb208bc8f382f904ce47fa754c6af0686136c9068ea92542107498cc413051e4c62754ca191426385465a8ea9266725144374a158e9e0d0c82582890826107421f82c1086649cc9998833270a08c493e8a14a66749cc3a781fb0e9a14ec41f81e104d60e7450a4f4f912a030410b8f191e7203e43618f4ea49321143ac5221981230546c98bf6942b49bc50a8ba89e9f0d0c26d86752096151c1448413083a10fc219926f1752340668092a09e731c4c38f8f191e721cf47a7873b0182085c1a1883f094a03e49108f331f960d0c42386c1257148861a1904b0512163c2098219086648845d3524197b218fc5db5221a52a2e8c771884b141231bc6c693c29e9f030410b86c3068619d48258e210512024c9204f398182085c3898f19068620fc38f84a501f23ce47a78869087e412c36086c52572211a7a7c713068620fc38f92210e863d3c8258f331f964924956c6c11b1d49266e98846a09719d433b858902ae01ca7a7c3430512163c20982191ba61074219904b24fa212c5048c6f1e9e25145d0925717453d3e6028c0d1e9e495a910c71306861c7c3aa84fb09f248843578f330cf6055c0398289082610cc5d5894526ee2e9a910c7550a760d0c41f801b0cea19dc7108157012601cc2c7823b071e0e148ffd25925f13ce606082171e32129407c92ad2666055c3898343107e211438f85891c4201cc04982890b1e490420982190e86107421f843325f64e0c825927d1096280c5048d0b18de27d41928f38a0973024607904b18293c6610b80c1094a03e496886af1e662bd44f989bf135e270c8fd86c31e3227a28fdc04100860e741d1839113f5320641f8345190137de6fb80729d9f057420d4e53842e03048b68df7887e21a2640c9f3137e00844f489a904824e5243ac2411a11194e6d287d519c116b626d92d10d5e26b401089c3209a27a22c7c28903cd085e2d6889d0ca617f42c785f50b5a140c3a28a570a0a01c4252874b042e01bc43a84552426030407c89f71902394a329c8910b59163e2fa85ad0bfa030439f92fb0b1e3ec4329458f8b5a227441c85ad0bea1c7c7fc858f00e201bc39f851d25f61ce406084a501f21b2c44887fd1bed394e41e8839082a12bc33792211b1d37de41e883913ee4d2c6c784af190322ac22d4c7d8f1a320472f46cb8bfa20f441a85df137e010c4e0804122d6281c01089c3073614447b483251edd16b636588a101821b2c43485f518fa11542fe88390b5a1dfc3c293bf10fa394a2d6cc7d0e9e03042fa887508aa484c2fe883d106a129407c84db1bee3b3c3fe89f7269616b400b80a104c2475e12a82f89d9f22343654df793e626fc0218041011626b404680890042270c8fa8f1e8d9703e40608c7d0d9617d42828071094a140c3a4821700de21d422a921323f637da440c881168937de2fa93a28d9717d463e85030a7621d422a92130bfa20e425280c101f21d3c3658a57277e1ff44fb934b1bc616b4147822f1003098417c46cb8bea11542fe8801106a17d4282807100de) (ReplayFast.packedGroup 6 0x74109825b0cf63f2c9414311874e2daa12dc6c3005e13242fd867b042613340608fcb01f2096c1c288af003a3aac0bd8a3f09b61d3c35786c100320c34258839d07920ef41889298870b03e4017821309921334060825b0bf619ec00e8eab00da3f2c51f914d0d5e007c26d88ad070a1d245d5821126ca2e9a1c2c0f9005e084c2fd84c9099a030433d801d1d56096c03783510a0d0c4691a8d2284b7007c00e84c90bf619ec755806d053a05ec7e58a3f09de0c443fe87550d820064457830d0962096c17c431189ea13bc00f801d099217ec33d8eab00da0a740bd8fcb147e1b0400c831123650e069b4886e86231cf418884b1102e0be411c838507023202109c02f099217ec33d8157042631e468084eb1c3a1d3253dc86909e229ea70ec8a1042537de5d3927d20824a5414b8d089a0300bc26485fb0cf6055c6fb821298f313cc6fb42138d86084a440d02b082520965d18da51749200614293788427084c01784c9099a030435784db10021d34276920324e63c0c9378825144e4ccc8fe48259c2a1c248bd4801805e132426680c104261ff42fd867b02ae3f2c07c84ef09e61d54360807300320c1c3a9828505f210141198483908e3202109c02f0992133406085fb1f9619ec412881702ae1abc07c84db04261074202840718f24884241902b09d613c4360801920820be470e82191b26487a241c4db083a3ce4412881701f2120c8b284eb09e22002241d2210d5e220424186c1003208cc17c4c79904a205c2fd801f003a13bc27a873d09e63204360902b003203dc17c8239070a0e3c8c292f8842703e426d8c7904260cdc2098d01182e48ec4e58a09109649fc1ce84f106d60ae40394d01866e104c13b8c791e06136c6808c15181230045fb8ea70f221f844e289db0ecd340619b841318f2136c68084eb09e2410470e9271179e2f045d690fd178d38765d9863f17a934066808072842731e4412881701f2136c10987490d8200643a9807309e24864400c8ad26de4b023a9c28523ae0b2a109cc79003e1d4c10984eb1001340614292c298f31c7c27988018d8201cc00c828522ed1d1e5b386d3874e2cc2241cf39244249f49c042918c762f4210bca270dd62be469e40c18bf63f2c529939d003100be369821701820f9c25280f909b60a443a3841d1002319433a867725a2412c63c85470b123884203843f058a120c0498e1d244a1154937874b0c3a1dec761883303c21934680802e9c3b1c4c3a0877a90031b4c44e88009c13382443748018da622444004c818e2620fa400c0c1042e1b4c3a382911e6619ec202841d0d5e136c4008c8119573c0c79c894510de289c5128e15199e4a849514c818e2645e243ecbd90c7a2c8240dcb6316b239fc5ad48018522030425282170da61d1c799867b02ae120c03888a908b51dee6f992228e8f0a443698217018203e4434874725a2412c1a191508e8f22447998fcb0e8e20047998af50d5e270c52b8af513d21c4c3a0877a8e8f3ccc7e586af0e8e20061a193188e8f1d1c39c8af50e02270c4f4877b935e26a46f9923113f50a463698217018203e43bd880118ca19d433b916d1ca631e40ae8407058a0a4442088890eee45e2148c5890906159440d86ff0521206e2c484830aca022c40187810e26295a400c6d3113a20043bd86d3112203e40608e61103621d440d80f90182398410b84a50b1216f43388a0508aa459430e8403031232ac41f481b81f2030473086d3042e1294389873f14a63c6497d84030b1219c420d8d3b22ca0a34655818911f520063bd86d3042e030439c8745201619ec20388170f051dee3698217018203e44f8877b10d22004632916d011602341468d2f1122200a400c6d311221dec07c80c113e2200440d887595ea295a40dc671082a0d1452b48018ef603e406089f10da6085c3898a531b8a19c420a8417068a0a4c04487ef9156435a3bdc0f9018227c4369873901821d148058af5011a022c10b8fcb1152435a369c801042e030425280f910363984369877b2006281457a867b01160234203878310fa200a3bdc6d301f20304400881b1cc21abc252877b140a2bd436188748ef7200410b8a530da603e4060881b1cc2129470e46d381f20304400881b1cc21abc10b84a519021b4c99d858915ea19ec4f989bf080e47ec3c187d10fde4f22369cc8101f20304400881b1cc21b4c10b84a50ef539867d8867114cd1dee20e877b106620ec5028af513e626fc0218041135226b41cd81f31c1f24b44fd4a05907619c4707477b89b63c642c484550ef61fbc50287811d520a3421a80728ef73c6433886af0496106c14682930ef601cc21a8ea91cc2489a640c801018203e44f88c812676162457a88ad13f927c61a189f099031b4c3a9881b1002030407c8c811076104c20a88c9051a0a4c0af815713e601cc27b930a99031b4c40d8801042e030425280f909b6320450288971d51320635784db190219c420a8345115a3aa2369c81b1002085c25280c101f21c4c38f8a530da61cf47a790039e3216243618a159e3219c45338a530d5e100c20d828d052601cc0c48875142a489a43ac9f310ea26fa201c34508063f7e045907a9e9f3d3c70ec6c31ac71abc9c98671082a0d1488f89f310eb00844f491fb10e91b4e38f87131036200410b80c1094a03e46b186d30e76)))) (q (q (q (ReplayFast.packedGroup 6 0x280465a8ee3226e28246379381174221b409888d317450c1e6328833106a20dc39486750cee055c183820d040a01cc2ad89fc860f284414e841308ba0a7e9708ee31096280465a913725f90a76162845a84b722b412d4297937e27ec4d789f313520e9c904425b80261cf439d868f0d2601cc12d902b041a40b4394839d0df21bec14b845d25c2212c5008cb5265618ec8b08be0852f37840af8f7b174d096e5cd8ba32592096c14b88d317410966162841681f31be437d804080d730046ca8c08805f17ec00c815d0cf9004e017869100d6224414f829d005e164c009850700d61d2c79d85050bf6007c00e8afd08aa101433f80f909b619f434990eb02c202440479393046e214c45593550722239c4a2936b04b10a7e14e802f0b26004c0358f3b0a0a17ec9098afd08aa415c202867f01f2136c33e869302ba01cc99f87fd0b8e006414288ab0ffa49bc781935510ee25145d089d113da1cc410c82f905f64d344078bf480d70a74009802f0cfe136c035889511324dbc6bb406b805e164c14e80130a0a17ec202869308aa19f4283853b00d643ac92e874f115e35ac97c406b805e164c14e80130a0a17ec202869300e6115433e921315fa415c33f80f909b6057499f8f030a6649cc3a7926f0ffa499c42d85c71432006470a83070ea61c248b28b9e802700bc3488013112200bc2c98405053a1c7c035923f0bf6132427780131e761d0400f801d0e2619fc33e818121d605840398091011e4e4c11b829f11560c7c165845319322eac25288e6802700bc348801284bb3adc5d54213813a4002009c06b247e13bc14e8213002504c659b8bd717b22db41109256802701ac91f84c90bf6101433e801d005e06040b0819f011e02442c9807321d60a74277801f0e3e1c4c33f80f90a661d549c9829f21ee4dbc18982cb22ea0d4407b8013077a097409892f88a670a7492e406b80d6224429946db907a19a4652453380d60a7492f4213913246ca035c06b0e3e1c4c14e8405005e164c07c82130e821cfc7fc92fb003a17ec2638df30cfa06040ae8073267e208c3488181003a03dc3fe8073013a19fc8f387f722ca200400c85c70b921b6c0998db326a60bec2998cf11022204c4a28f1099e327b46678dfb176e32065ec88838c722f22411d02b066e382a3fbc7fd003e08e400e867f01ee1fdc2e38019050a0be416084130646129495447f7813a19fc36d8133094a14ce5e78c8117bd12966f7848394320c2e57c92d4842700bc348829d080a00bc2c980f9042601cc0ab818d14e6105441e8343068a19f496685670aca0a4c04487f6842701ac3898405005e03e418585330a6e13bc20187fd0426171c333866b1e9d084e07c802f0e2601ac18584ef080612943a1806d053a1c7c20285930cfe366c441848310021fdc0ae821301111fde7cb85d7802e4c22241cba719e237ba185c29d005e164c0358713080a03e497d84ff267e17ec3fe8f4f02ba46cc263806d1a46006436c85c680d70a74202802f0b2603e439c873d0e76120c97d84ff00d6007c26388451f5e407411c818102ba006403987f706163a1a241c71f053a101401785930e764bec27f801d0bf6131c33e818102ba01cc24185d7087e208c40b900322ed120e38f902b066e4ce42414cb7966a08845b545d7853a1c4c39d92fb005e164c20284ff0bf619f40c08073267e1cf438f8883115a175c3e88b9b196e300481dc63b178d32de65b8c6f14123c8c99a8bcc996f32dc69f903b177532de65b8c08904f495c39a8511176d175e0178593080a17ec33e818100e60574263867f01f2209c2eb8019050a0be41658219083a217c50c8af919f23c8c6009341182d175e2eb934a904f209c18592f0a06b081c1b7488190f60cdc15c8880a03b1fd441185c688074cfc146866b0aca084c6528403082d400e14292f09e9f19f41098ca5068a4b3279dc7390e8a141a761c2bb0f093ace5a08bff16ee08849154ea9a2ca105a6d9c8530961340681a8bb8947f0cd499c44f3a0862ed2202c6d1005d0d464238db2853b1a34017421386860a2420d402f805e00742fd84c9099a084c1a8829d0ce90d46434867b1f9645e42028a3e853b084c44884f31a0200bc26484cd0182084c07c83510d5e13242fd84db053a3b0c3a586af229a22ac7548bab10864ccc9d78eb29d8749bc26d8ec29d573c0c91c429d86a23ce426684c90bf6007c00e84ef0e824bf445586af2666289c57c87fd0cf63aac036829d06420be410c823924564dcc4218dfd00a649821a8c5fb06a12c164218b049e731b0436280189e330cdc41f4cab97962f6c31e8b2289e700bc2fd84c91f961b0400c84cd018203e410988910cf6055c68086af09b622ac65584f30e961d049378ec39e064bf4962933289e717ec2648fcb0d820064448867b02ae1abc26684db09e637cc7544eb3a4de289c70a8e1d973e38747518b5a9d5349ac753cba11cc32e7c9bd8ba889e7133400f84ef09e637cc3fe92fd047201cc4128945050a289c51482f915f2381c17d8481174a203c729c78d174532ae26d84f509da13c40398751060e1ff43a9841d195538767518f3b167d348e38f84f31003459440080729a03229c1094c818c7218f458a4c79966e2f5c7088b6c842700bc26485fb042619d21c2ca3f1d65096e6378a092039084e01784c90bf6) (ReplayFast.packedGroup 6 0xdac038841d1b66186446087431d624102460c6f90df602dc1ce883300221b4c93d80df1e590d4619b894506a23952202cd4f10e10d4638a86fb0df220e419b8351073a34dc816807121fa27f21a8c94510960d445008743196a29bc438845d18790d464258a01196a21c422e8c3d09590a8e12d8047128a0f9c009864f0e52082c1a886af2666289c5128a2915f22774703840518022d0c6078c15181201ac807878d0dd6194c3b28767101a0a8c2ce8573097a2302202c0130e52081420285fb0bea17f495280892615101602380130e52082c3aa8205041a0cdc41f80131b661864202815f060e0da4331c0c9108e12ae08592f8880b0cdc0098405060e19ec331902a880b004c0ab8671095601ca1a8c25b00261ca4102820d066e011c8008c0f182a30243c68405106a17f41a84405982a43f44f9901d21fa27cc19b867f080a19ac42d84d91432142457c806aa003082c3aa8205041a40047bdc5fb0bea17f47bd5001a1fa4002880d1470c4143f619b815f080a3192800cdb30cee19d40ab80730cc7156c2c38045007e14fa12dc0470026096c3a1866320021abc9998a2715f243dc821c9632085400641d8945200239566078c151812450461e8c6508ba19fc72a8870a00320ec4a28a6f187a319422e867f10e2289c5128af9199e12044b1927100ca37ba537c6fb0df229ba331c25b0e86011c00990fd0cc6117497090010e5207fc6d98c65220217ec2fa927113fd44066d98c650cee19d40ab815d00e6156c2ab808b1f4543f63579333144e2be487b90430bea18643948209228d43de6008bbb181e302483dce2b17b9410e9b79003a4e20192331c25b0e86011c0098663107a0d0c1a287290412098412a900313e636cc80e5003907a400c809cdb30ced400e1a28343107a1ff40ab815d081e01cc17c90132085198e12d80130cc6400c39481ff1b6631944f990578bf6407633b867502ae156c039466384b6400c33181e903fe407420d841302be055c20e829d00e6415c2fd9012a0af26fc9cd8e0ea03b0a64952883f187a407433b867d0b163eba80ec299254a4072821c9c1011a4c1280ec15700e60a6404590138ab636cc33a500384b6004c800c2090e51096e02389450496096c370883310761bec256815f187a106c65284150d5e09dc14c841d26660bb45138cf92002303c60a8c7d181140066848edf073a0e4a256c4ad228130f60af8c65194a36ca256c6fb0df220ec41986e101f226bc02189a90736337479644ab8bb2166212dc0470496004c12d815d0e52284412c83430835092e4a2824b095a2e9a12dc6630026011c3aa8c3d041e0d0c5088413083605fc14e8073041e075450887550ffa096c00b84ab05f13b862fa8c9fa28e186212dc01304b530f650889450ffa01c415f82c504061d4c5d384ad1d52104c0af883d067a27cc40c823905f200623a9c24b082620f41a2833d04723b7c17c8a0918de206400c89cd21b21d4c56a4819987a0232331c0130e5114166678e5e895b11742398ffa87c312b436f425b8ba2155c6d9859884971174282887108e63b82023c0130e7a096c37b8d231d0e011c8d286c50dee348c74391a520021bdc6918e87234a05741258a6707c1092e22e8487250d011e12d86f71d0e348c39e8013008e092c7cb815d035e06b4533823710320cdc6f08729194a198a40cc1af07c31ca412cca1104b2083a125c04704b61bdc743873b0e7a004c12583370e520834102823707c206bc0d688c90cc710ec8158363193e157c1c888190b32211c331883e87c31bdc7438d2300320f82540c3cb239d092e37b8e871a462a043578c4d0f021e143e8867119e206bc7be8a670496106a678c6af002e005456893951351011e12d86f71d0e348c39d873d002633c47cb804720030cdc394820d040a400a109c1ab2001011e37b8d231d0e3e5c394815d0dee07a45088c4d0f0a404c2af820f00e640741a18a671e5e45bc8f5848708ee068c1098046a03b2844809820f00e60d0c0c68418a0270b141018419068a27ca7cbc0151f2d33c612d86f70e76004c6788729041a081419b86f71d0e348c7d19003a00617ec2fe8088a007057469d916d0cfa211c2af84871f5d40060c580c899e3096c37b8e871a461cec39e801319e13e8e00b8019274133c637b872912c633c44694f3b9b6645b2678ca0918de284462687810f0a1f4465c845d1e7633c40ae883d083533c65088cf11e77284486c8017002a466410789a91382144416287350826088419e90129d0f1fcc7d14db38d1e4cf26bbd101041d348e2b287f10efd33c60ae82592245096e12d873b2591231623991b684b7096c357873b0026231457ec963260523166008bbb18122f743f088c51a7d258e2fa880091a7112c4259271075a2d42181c8df12520c0a12dc25b10ef17d400988018d1a18623fbd1410e52083410287ff0ab627ca3a9ce11138514ce2b080188a0b4b3c79144058cfa162c81583079bc21064177829884b722b412d429f92c61b9a023cc01179a2d0c5dd8b5f16f22c941cf83250442011a12dc25b18ca1cec39e8013060e0a7c19b873b00264ac41a8d141107e1ca42fd820513e50c7e37c86fb13f90a7e14f845d06a20cf4964831f174d0d4696493371e462824637831f06a208649e18d8d20810d461c9839b07ca04a48b1431f9e46)) (q (ReplayFast.packedGroup 6 0x30245a18b5f179a2f742f083510d5e413c3298e7f1336289c51282ff04360cac57c8ccf00d637ec289868918950d4657a8473067a19d441a85fb0d961bc44f94069808e1c6c24088090e2212b43a1824b067a11cc2e387cd0b2e163477085910f120f9c03486af06a225149998d091452381c22583ad16ba206c122880e80d32bd4239833d0cf219d40ae88350bf601a494d86cb0de30f8425746cb87360e4c1df92ba8b8f10cc201c2bd0825092e3fe87891eba092c4a285c70f9a15c42c685971dc2100c33a86af1d664ccc5138af919f23b7c6008c0916864acc5bc4403a4a2193c2ef883d080630046078c0916862d7c9038b788807251476e8edf1a12280c5048a010806333c4ee8c6f188a2174098841d02ee357435d841304ee1b2c5678b5d0de22d6a365c4290d962bdc5598bfd167e2dd446b8e6719ba0c9478946cb8ed21d9c26186eb0aa22bcc78645c780e210cc16182bd04b6104c754883d0686057440c82390ea60be47cb4481901212b4023871b0e221d542e3847309021f342c685970b221b2c8218a6e8d970cf44498675106a17ec90686ca942b17d430c45c7895a171c53780470e362852537c6af181e305c6048da5144e2be487b4a15a0861d522e3c4ad0eaa1ff4023871d142a1f342c685970b222bd433c867502ba17ec28e85c71ad9285625687551012011c38d878908660af450a8b5f16f20c944b18c011812303c5bc8c15182e2bfc538806514de19fc6788c010dd6303c3e98bbb082620f433a85470eca277c5ee8af91c5529be37587d31bf6376c8788a191436284c2f285e715f2381c65a8d8d20fe21c42358c3a942b011c38d8963101212b48018754937f0c2c5134893867a1ff433c867502ba20d42fd840d0a3a4d2c3ac4481857a0b242404809895a22ba1a8cc1906a22d8a240c64f067a104c964845d128a4b844388a27144a28a457c8ccf1c0e49c44b1848117962b8c52a91f1179112b640e804689570cf48d44403940628246678c6f10b64b8a12ad1471ae9084e9138c64808f004c02382550dee1ca410984ab1ac6100c62e8fc1088201cc2af8af5277d100e37b82c5212e100c7e044ab8dee1cf440b8a110f010ff63a192c884ab095402388a5175509560238ff307fa1d0c12a86f91072285402380130d2242e443488a5088210fc03984ab080249e488b86770aae1abc8d693a7090a37da255c7430df620ec41c8833128a29bc0af8c6508361abc8d682991bee08cc9b143fd84aa285402389450d2242e443488a507fa1abc44943fd9072319433b84010959095612a8ff3008d0fce2438485002d095602380130e52084c0f483f303fe082412a826318ba21a4452841d088201cc40484ab08020ff44df86d50b3219b48d6936e937f319494786770116010441a9166895726fc1a285fd18ca46b441f884709560e424dfc08d0112022c4df92ab1c1d20262fd901d0ab61b5440443f3808e004c3948213142a25143fe87551422395410181d518ba21a445284411dc60c84039884b0bb228042cc8cb50aae0fcc3324e558e52084c10782c51a9f1a444344cf188ba4b8250ac8a1008d224e77193808ccb0d0c20d82f902ba005a12dc34520e1084e85c820d18b9011e009804704b61bdc6a78cf10cca358c4f483450bfa057c10988932726157c50a9285035e46926b1c5fb118133c667888932726157c338856713e60d146b18a15942a40ac20a4d63a50a06bc7cb4d4f8dee0d0c7d882950ae6157c2b28781040601cc4018157250a299a678ccf10bf617f44f94cf19182084c4f9466584b61bdc023801319e20cdc394820b041a08143aa8f7b11823cec44993930abe19948158ff11192489c80f91b499e3096c37b80471a9e224c9c986650ace285494281af21b2489c00b80210fae33c43a18346942b224c9c985670ce219b4332855f14ce28546b14d4f9a9e096c37b804710963ac42fd85fd277e15943398eaf1ca93ac6023884b04b61bdc00988c104264efc2b28f931caa080c79d4e55937e022404583ad1f461d0c4d44d4f84b61bdc0238013140232d47c98d4f0bf617f49df85650ce63954757c29514ce1e0494288029cab17ec2fe93bf0ce6159441e883503d226fc0458041135e008440187d70f0221c4508845d20ea10548678f689a9f004c023825b1f261bdc4608213277e353c2af8565052a080c3c0916d00e6200c9428a7284270d140af8c3d18ca19f484b92850abe159403982130029353e00988c1011a022c4018781051a3cea460c56709b21dfc2e193928ae73ec414a81e70aca1e0417a880284b7011c1f3825b182e30641a88b63066e15cc37c86fb0e2a27a44608a0310960e7493f80e706dd23066028c0d0dd63c446098ccf13ba37ec757867f0a8e2bd22b9c3e7182e0d445b180130e52082c3aa901f24fd0d466068c0518261f4c3758f1114f22c1c1518ccf13ba37ec72f8f471d5e1d9c0bb857711b6248c49782d7116e31bc57c8a0913de212c40783ad059e0c02151c9d113da280c397880d1096149c1d68bbf0e862d1a12dc0470026193c4a2825b05461b841a886af2666289c5128a2915f2277470388c114e22aec6008c0f182a30248a0806b1cfe1e3405287650ece20342ce8573097a15440e78ee691831abc9998a25199e289c67c8af90e2a20e419b89451a120e7469b836f205a) (ReplayFast.packedGroup 6 0x12b65c58b8f165e2d9425687d719ba212c4168a09140231bc65a8c450c691306327894511ce1304286884b1da227e450a8a25199e29bc42e885b150a2dd45b98b6b0dd6180c4034a85865a0e9c59e8b3f166a180c2924a6f9d7e0e9c5a0878d167d28564a29333049630fc232846716ea2a3c5698b7716e63afc5b585f31ef127e62fa8c268be741fc2d589ef15f23652286c945140628245008ccf13ba381c65a9333049630fc5ba8a8f148a2b4c5bb8b731d7e1bac72f907f0de113065c58b2f171a49345b24399871601a412183470eaa082c28686f71e821ca4722881b0be64ef41058f410dee1ca4722881b0f621e24260884b184636cc1ce83a912ee20f41cc8a25199e217420e837301d246ac58b44c18f621e245018a01199e32d442d867f073220f44bb83c91eb2125a1ccc4c127220e647ac44c190de125c1ccc6af09820e622f9cb810c8a2e0a286c64f128a22c450a87890e521b8437c86fb14de29d455f8c03177a4d245bd89f90c7e289c19680a515f223ac733872f0c8a143400685f294df1e24394883b128a193c75f832d08c630fc5138a2519f2333c4a7884b1f6a0e741b5841d1986390493889630b0a05bc5718a55136128564588945142a300c6058bbd18224d245bd8e3d144e2be42938d94942b193c45889452706118c61f89631452410499692711c0e2f2c5718a5523e126e615689bc91a728cc4698235188d18d65498ad717162cbc5b287d719ba0884847819b10de1bb41be87350c6a16ac6e049919a16333c85f8ae9192d0e2e034824307160d1c400c74315f91c5e42586f30c8a200433146f3969e0e8c5b4466396a20e8c5b5438b8eaa407c972429f8c8e2c32121c069068e0a7c37b87a90486305c1c58729041a0814897855f00e6206c93f438b98322e5439e87a90dee0d1c5b1832708461ca460b8b4716c60eb40f486f284870a7c3d486f700d20d1c1218729041a0814897855f0ace01cc40d838b13e617f419d815501c6198c41f438b868e090c14f87a90dee1ca41068069040a44bc2af807310361cec39e838b0896081437b820d0f5244bc2af8567066a1c5c1ce83b1137217f437b87a9225e157c03980e302aa0cd46fe80c9071a042c4c88b14937327f48e789ba8e2f1bdc19a820d0f520814897855f00e6159c4258a01196a26e465c88730fa21abc3c089670e2e4a9404583878cee37f4071818d01920e1c1b649b9866a1bdc3d4912f0abe01cc2b38d2308ba25440aa80e30bfa03246fe8991070e4c045cb49918dee1ea48978d23132237f24a8c08912a1264619a855f00e6159c891895102aa038c064838706da18fc2228b9a92a327f404583b525550e2e89785670716211c4708951238626a42fe8e0492a345ac70289ae903717d440d48e19ed238144fd481b81de440240cc1550ced0e2e4d385fd06764842121c069053e1ea439d873d100a0d1c1c58c1504862eea3a9c63912c62f32121cb5f17220c9c2118b4318021bdc3ab8703025e1ab449c8af917ba144440c875316be2e44193842315fe29c44388735144a090c667894f06ba4a747da885d02ea16143d34819927231ac64b46ad92a2289c1fa887104ee1ab21c5c069053e1ea439d873d068e22c41c5881b0dee1d4c40c48d383ba28ca449c423064e0fd240dc96311a5206665c812f093d20263778f128fef0eb41d88b0c8edb087c7d247538fa22a1214fc73b25921cec14f90268d9717d43469066853f0a7c034873b068e1b2c5388abb15fe30046048bbb17221f8437592e117ba34fc4e88c6f199e2774514886f1ca21abc3788b9115fe2aec538885f10ba19fc3c485850f2e3bfc3448bcd0bea3314310867501ce1fda378c425084e0fa43b68efe8d971cec1a38afc89831ffc33b44ad965e0e9c5b243478e36004a14fc0690e7a1cec327829f160e29e46028c17172a30646068b4716c60c9c21183ad1f36212c5018ccf1a1614946f890bf1e5618247df858513610a7e32783471606300c60a8c0b168a2d8447383ad06ea0a7c4254347a7560d1c24fcb4f0c7e2d4a14fca09140231bc65a829e868f0d1c42583ad07172ccc31f8b36868f0e2c1ba864f140628245008cf9199e342c4a78c6f196a26e46f890bf0b0a0d1c24f8acb053e2cfa24fc423064e04bc79583ad0dce21c44398cef194e3efc57b8ab311c10e2e76f8a031412280467c8ccf18de32d481c838b16b62d645a48e1116550e2e1c58347967a0d1c5fe438b87161f842608c3f025e2cb21a3c12f09810a5e2118cc280d3011c38e84ad00d21ec47228347052e055c4578481a2ca12aa1a3c157066e40ac99484190eea120214bc04700d239143d987b1095a0d1c3a181571b6622bc8b284810eea159c754841904b611741a18296868f055c45791651b660d4424087750aca159c754841904b63df423a8343068d120657a867b107a17ec2fa8419052a46d21a8d16d0cf220f43ba841880d312b4023871d00d20d4445783b51a6d0d4603484ad008e1c7438d871106a21d0c45784810f9a01bc2c6859715ea28544c8448188620cdc038806d057a171c12d845d093e11dc23a85f50476163c98a881900310d4603484ad0eaa35bc457424b928a21c2034c4ad008e1c6c3888789101212043a1824b067a11cc2e387cd0ae216342cb85911dc201a45388abb15fe30046078c17182a))) (q (q (ReplayFast.packedGroup 6 0x2514684824b04871abc22e8e6d0ced01ae450806980d60ff41c3806b00d2090c60b8c050eaa0a8c25c8be10de20ee498e46f18dee2f8419a834711ce20641068205225e157c039881b052112e65a38c19172a304c60b8ac314f22c1c5b18327075a108c7cd901f109646ec50180d701a2333c685885d1be21e7c30490591f050a8e5a38c19172a304c6028c0d1e220a8c3e9833517560ed425c8ccf1cbe37ec20e867f0de20db225cc7d313a212e492b46f18dd627743b287670a8e0fb48a685df0a4912e64f68a0304d20914425438780d6305c1c3874325290a8e60686eb18261f4c60c8f1116c638a466782a2870f01a40358b9516fa0cb41218c171832304c6028ac314f22c1c3aa8b47074e212c6248a0308c2117c6679019070e1f6446f8fc3203e2f44256c6890d0e35fa1c3cc0504420e9c5ca832d10962804622837d141231bc624845f08c229e45838e670e6a2a545f0406b870e01ac3a18bbb068e1d4c5ee441f8dee159c460907d073319f40c08e4480d70e6403483871722090c0298b5f00d60ed45d3406b87320e1c12180691722014c5af833500d61bdc1a388e71ac620641068205225e27cc2af807301c60db42228ba680d70e641c38c010486303c60a80690c9e302420f8743177601ac1058335076e0dac20e93c520f501ae5dd8c091802303c3eb8b9115fe2aec7528a1914262be465a806b1c564ccc438903f0a1e119c69a441f84860e1c60a839900d22e440298b5f066a2d0c3aa8c0f18121e3460086eb0fae2e9c1da841f144a333c4ee8dfb1cbe1d9433f841d100e151c1b685df2299107e5ee8523181e30243c68c010dd61f5c57f8abb14e24ccc438903f1ca21af480f88e9179a263c2f083f113a227b4807806b101a38bc25c83310d0e43c21f8cccf13ba1bc472f4399870e30041218c0f0fae01a45c88c1515fe29c41a38b7908c630fc5138a2514522be4667894f1c0e399c1cc823f0e862eec1f8820b23a61bdc39487891c8a38f440781670b9a0bec80c885d11b62e9c20e892f0792476c180838b01d20b3419c805115b10fc65c88c15181e2bfc5388ea516be4a7480c87570dee42fc69988930b0a1e240b782770f021e1446d85651246107a1ccc38716f230041218c0f0fae01a45c88c3f144e2be47338a291c0e28946678943182a2bfc55d8a710eaa2d0c29182211fde442439887350dda2f7428a8105020638bc45a88b305fa26347e1880f102216140254387868e20041c3438b84161bdc4bb8728870f12b41c58399066a01a412183470eaa0e1c425839d203e112c72b926707e21bdc473881913f208341029285225244bc50ac4a30f0127e637b8d631032234c10283910983042c02043f1a03e340c2a487d710960fc44428a2714521e3457c8e07101e09146c643f1a03e340c12593330982119c232864f203e22143c685f312a218a431291d907e23dba4a8cae7154634d240cc3350e520dbc41986f90df64eca260cbdb0c76407c5e543878a4627e41c38bdf203e3e421c3c6f7140232d419a8347070e1f444a88d630e521e043bf820d040a259c2af80730982022c74c80e325a5130637b8729041a1f443bf855f00e608146b186af09821f5c6d9916b103226ba4a8c71d0f62491c7ac44c18dee358c39487810efe083410289670abe36cc01092a509810e1e37b8a01196a0cd41a3887110de117423284670d5e285451787891ac61ca41068205225e157c2b2807312a205542fe8386942b1abc19a8347174a0ed447386f7066a358c469872907260e441068205106a36cc856802093f3280465a8a0918de280c4a2824b2666119423389f914ea2c0c6018b451816403c3758d9517be18bc83b8e2e93f3280465a933308ce11944a28a091c0e148c4fc8feb145e1e3450a8bfc945f280c66790191412381c7f58a01196a217442d880d20fe109c2be84b91316263446f8a2f18a528565018ccf2032119c2328a01196a1e7c3c68ab314d22f6472888df1dfe407c7e18689179127e64a28a0918de280c57d8a6d16822ffc603900f1b2a2f6c3178e2f06621492256c069095a1d0c45844ad80d22e4c1cc838b04860d1c59784ad10960ec45888b8513f2262631d8b82895b2e2c5c787d7068e193c5018a091402333c4ee8c6f196a21c443786af095a262438e87b1248e2dfa4c4c6f71ac61ca41068205225e36cc4d3855f0bfa130640c8072895b2e2c3eb8ad726e62e3410f86eb0f1a36546fd8765131217cc25e857712d615421ccc38b00d2090c1a383990a461d0c25684c110963b444fc8635068e27e442583a70895239e38e87b1202d18d68e68b6a8c0703a41b944c18982280465a8603180630447948b7a8c07280465a8603272216bc436863516ee1f5c5b946358fa228046228cb51406253c667832d1f6a18d43c48e450f66216c0b3881b11ce1f5c3ef8b3d178e0e9c343819b1fc5239e5a0934517fd18d61968a01188a280c4a78cf90dee358c39487810efe1ab4106820504ee259c2af841d07f64a940458073027a0cec07180c906da03ec1ce8f0a8c07280465a8a0918de381c5018ccf187e21c44378b2d151e29145698b7716e611947f7900f0c06217442d880d20fe109c2be8efe8c072dcc5bb8ad3148a2a3c37b87890f3e358c394820d040a44bc4fd855f014a01cc0b388d7137a22e4286c6ed0e5d) (ReplayFast.packedGroup 6 0xb1442e84590f1231724b9c665008e1bd43a692731eba2f545fc8bf117ea1f5c5558aef14c21abc7968b571f222c741d7884b140628245008ccf1c0e32d44d185f50d1a19dc7e3861b00261e2442d897310b93e460e186af17aa18ec5e2868d1f053cb633280470dea49cc5ea8f2d0c862c72796c6cb134519967ae86f5008e49cc3a6874f0c9e19945798a6517fe300c3cc8f2d17ae3e4c5ac8ffb1096340c31d8643073a0e8c2fa868d163e2dcc0e1804d027204347c8886f144a28a46678e0710b62174465817723dd3e463e8894524363e4486c4ffb96b2300c5ff8799140628046678cb510b6217485f886f209e21cc33f841d17161f4422e8c6b1f4a0f540e1804d027604e425880b7061a3ce483e4f93808e1bd4332927317ae3e4c7d2cb1f0c862f5a7c9c6cb20753df633f8a290dbe381c2e4880c9e5b1abc5eb8d030c861a347c98b1e9bef172436f497382ee203c4068871055a3f542be90c68ccb1bd402392730dc6199460887d712e637dc93349738dea19947ae804724e61d343578f2d0d1a25cc4258f7d16c20ebc5938f9383863e0e36f853712c53df63658b270c863caa332c6e31eba1bd402392730e9a1d3c0898f7d1f0625cc42586651bef37dc4374665873a1a342fa87d1128a199490d86c51e56190c59186cb0386013409c808521d23e4623d8233061a0be4050826a9f07044c37186af12e6212c3328f831e5618a431286430e5e2c8c4e886cb199e25a45ae8323064e0d2c71d8b8f254211746e14f8389ee258a332c39d0d1a17d43e88945243641f466286750abe3cac3218b230386013409d813902fa1ffc0d290e9016e43ac8f38313045e19924b9c6e312e53df637a8113008e15249394d838746360a7bdc29503cd3da637f81e69ebb1bd44574183830606141b64f2d808e1bd49398f2d1e8b2f2c0898bce9e5b18ec795cbdb02262f7a789c5470b313c3679291c711653b9e1d78b289dc3305c3248bbe9db31384303896906620cbc4594eb58432477a2c7c3430b1d3ace1a184189d630bbc20a4eaf864e36ba6d1c6751b4619e2754d1d1149539b682d8a029ccb31fc3f98ed89caf006c0794e55a0161352714c8eb0bc22f72707cb85064e2d4a706c33f216137de5138e151181370e8b282d49b8310e4103833706d535b68a382550cea157c3ff8a4a9a47232c6bf4d218dfe348c69080169a9f007c37e919a9a431fcc87941fb83f60a2c1654cf78dfa159c50b4cf18abe3ec2673c45d083530f61a28c3d221a005265fccb90abe1e1265cc337222a01ca333c8390cce4cfa635c6ff0686383262ecfb113e2312e2af916498930d1461e481d8fd2145439746f5903a1bd2623d14722dd2a4e1458ce6903b20745494c3b81de1872549c8771525273600a89cc984f387c4344c238d12406a580cae315fb18ec5734ae9a0560cdc16ac4150826055c542424985aa21c416982dd049128c637e8a3095b316143844ac58c8e2c9a549ca9313f12a564568ada952718ec4568b9a950b0a340394a6f8d1e1662517cccf1a0e1e8c73290e693f322b45cc49f38abe16624d1c63b178925de215909a92e7280c68388c192c6201e26d8dc30025200615c90ba8ccb0a2424286648fcb22b45d047c38b4e3ffa3a9cb9b0c761b2c5cc46f19a0e333c58044bf8b5618bc25f85168da71654009469d833e05ec0e2469b92e6139a301c4730825141651288070a0911065ff8d8d180d0a8e038918680d33d1460e92e6808f01a44528047175501ae0738a4a808f01a47f9834700d20a8c3d786f70e52011c03581ff04120994131912f18ba157c7e0807303120614525813b25f101ae1a3806905461ebc37b872900d6011c3aa88a50f5e353c80f844126b646ea220c2c50f5e1bdc1028e1f0abe44ba151c069114a2e9c151804700d20d1c22083350d3a180c1db820b06de4b9c2278e1f19a61a6c394883310721be437d914d016e155c83a8cbf222e343a34ec335076a111c1b5871d041a3174434460380d6173e3aa901f26dd110603488a5088113562fa9006888311043a18b97068e191431f896317811106035804700d222949dd42a380d6011c1518b9126ae2de4231874325c10a8e035804700d20d1c15184410416173c26a8cd28b9f082c394883b0b9e0f2469045cf84161ca437d86f9107625142538a2719f249ec86080df13f91106151806b008e01a42208cd30e3a135622788a5128a129c5138cf9109649ec1ce8602888325143488869088e3ad45b386d310950a8e0358945008e01a445282a287fb2e3c61f8b76854749f4121ccf5094d011e0358069068e011c3c487af0e22334c3e1871d0f8a25140ab869d08820a8c19b881b0b9e2b1420c845d252609dc1c380170d8219e42a382431802302437384b90ed10e1e04886c509a90a8e034804719a6110434e815700d61ebc3e28789070e1d0c151833d0832105413b82ef08ba121c3f292e1002e1b0478b86790a8e090e4a28243144a27743b4888485473fcc15188a524f9090e125824326650a8e151884a870f01a40238cd308821a740ab806b0f5e25143e18789070e300460486eb07fa0cf420c841504ee11743b386e70973278451443fd980230243758b43181e2de47fd92b308ba2e9c4e88ea913ba44121c3c945070e0cf44d184151dc6117467b43879dba3b7c151ca01196a)) (q (ReplayFast.packedGroup 6 0x1a4c88641b58bf617f4044883d0ff61bdc39481e912ce080c0ea87851b66157c3398073036a226443f8ee31e46114c501818f1a16032c764864d1a620d6c5a64c4d8dee20fc51087b31e820ae41068c4d23723b7c76e8a031a9e175e44c9316870b006400a85d6818b08547c18187070a031444c8ba8870b1bdc1a3808f20061c7472287b30d260544510907d0cf220d441e85fd0eea47049118088818b08547c186f70dea061c3aa8e71068e031441a8837108a0e143c4871d1c8a1a4c33b926302fe453c1b8884b11323cb21c2c6f70e521dfc3c090030abe159c15c90c12025031610a8f830dee1bd40c387551ce20d1c4448899200e42e468787890e3a1a4c83e9043018a20f42fe83850cf21dd49e340c5a0fa20fc33b80c52501410e7968f229ce31fe42b290bb1b66410a510cdb3224619d20c3c2151f061bdc1a390cf0e8636cc83e86f51ada061c51085fd1ce21fec7d1808903fe1ca4722876f221b054433c4e71944220d410a8f83068e433c3a18db30dea35b40c38889200e42e43d885dd1ce244160df86de944308547c18347219e1d0c6d986f51ada061c33a86770abe17748958072830f0d1c04880930ff2486c2b281872006288441e867911121e2438e813d08ba0e1493393311c9e24326b6c347203e35b43aa51018dda13a287bc67f1f09353e5c2899116a50e662b3907d0732353a6b6c5f51ada433e1048f40830f20d404880931886400c0c38e44a18f216c3c4872904164b72801c6f72005430687991af01150e2e1e4838a9d5b1bac75650bb8aca285a85cce45200d42c66f48df8a15b2a4415d84569f07085444c8f8326dd426e0d181ab027141ee5cf885b0f322e9222cc45906013d0e00a80171e8626b283bc3c903fa0dca838c3c9260133fe92a8cff16ed416e3e388769f071bd43a6868d198a40240cf8f82a0131a348045059862612c2821c5d5012244648958da2a0832f3c31e8bdea07312346248088a04f0e9c5b6501d95a2108c896501b868e258a525cd751496069c93150078dee4a14801c78112ce1ca2800c5950c313fee3468e129fe718fc5d94a8d940231145048c6f14060e9c110832d151929fe1d68a7e9f27005c00c89ac9f2321148c14187830219f42b28017030d3dd62458c6b01153cb65018ccf16fe3c26990885c9c2717d433b92630c41030637e85670181347641c815f1c26096a518c7811076106a40dc06d1035201e41b836c8d2317ec51845ad98de381c3ed8df905a2203a2bdc28d193631344f44215842a22940238baa853f45345254047853e011c10a88a5173d11664c2892e853f08547f98215053e22945d0429f8dea011c3a6821508b216b43a785231e121a444038945053e1e2411f8f2d1a3a28242bd8e0718de016c02e880f101a346468982d10b3e3d76025898f12620c02796c8a517490a7e14f905112c63bee7e391d0900f1bd4023874d042a11642d68f090f121edc0b38f5d0a46201c2bd8d1d90960ebc4528b128af71f5c5018a091a0e381c6378d1d1926439c7f5880d1a3207d42bd8f2c900f1b8c59183af1096280c683880712c63bea7aec8a516993cb62cf8f74853f0a7c5a84f098b5a004c4b192f89c4f2d2c1d78b1099370a3412d4c5785da077411e46d39dda3c222d6c215114a2e9c5d08e270f12011c37a874d042a1a443a7845919362e94026936f0da617d48288c5712c6212c27b84ed27720e7493e87cb0b5a0b1c1618f27846209aa64dcc9b174d3b6616282c104d5326e10a8e2719361eda713c01312c64dba6fac55f1e79326e9b7897381d64142486cb510c762d4a369c7d7140628246838e0718de20342e486e30fae201c64d46658f6e21a222cc215114a2e9c10a88a5042a011c37a874d0e9e1994365905112c603bc00984f708b2219c3e58f03040e201c97389cb141249ea332c215008e1bd43a6874f25f20f3c026866508b23c0c4868e1f0da6387c2ec804d0d2214fc4b988670b3125ce2ab855b0a41243634888690f1225cc1039173121925ce4a292e706d62e9419b8179094e151c51289dd206e2212486c1e9040e1c2c03989c50bb2325429f85491e4e340a22cc6910f6e004c22c88688ccb0f3c07481bf1d1511663488e1f10ce17644f94215842a306437a8c13008e2fec60292730e9e08fc3a6864f08b2212c1ce88af12e62d8c6e783af07462ca40e1804d02762f8431d866513a20e743cc86e3158629e46fa8a191c2a33ac0f6834d11d6189c2f685eb1a2a1cbc45a87db121937d653c8b07217e232c42e885b172a107421589b108e60cf42558571082612c415b87fe8ccb2d8c6098bfb18321e6460286e314f22c1c3278d071bea199467549738dea011c9398215263e1bd40239273042a1b2c93f44598dea0854609804717f630643cc8c050dc629e4583864f1406341c6fa8ceb12e6085460c804717f6301437a8c131406341c6758df50f321b8c5618a79160e193c1a48ccf10ba216c15881770b0211644d8497396c619960fa8ccf10ba216c215834f0b02389c4d84459999e217442d82b10d12256c76c8d7e842b3d7437a804724e61d343a7864f0cca29845778bf517e22fe43eb8bd512e621bc6848a2514520e746678e070c76190c5e291f1163a17d43468bf30d96070c026921b268e04ec09c80eb021a43a4186847b046612c4135841d042a) (ReplayFast.packedGroup 6 0x2eac7ac85e1065a30fc5138a2512862be42928ba307322cc41108d5122110e6637b83d1073244ec41b8cbc892f010c24b80c51736353c588863d1705353e4488043092e03145cd88a71a9e2d4431e8b0c9a9f210c0628d4f1b222f426a7d09d00a5125e453889116fe193c9908ba1174a2e645268adb17362d9c5a68bab1eb2178475b84971986289c51286890d0e333c4a789fb9e8e42fc6bf88fd123a27ea67fc6f70f521c8c39292fb1fb10e6637b839899b31bdc3d487230e4a4bec10481ff225d2b061028c888733082c89d8ac1191220f43d98398993f4e744b3878499030f4c5114c719d5e284a62fc8ab139e2ea2528c84310a9273e45589cf173d27ee4a1832d1c8223ac1fa8fa91ebe089c88449838db2260c2a24455906a19d433b845523ce013420886dd0a89273e5d088a7112233fa4ddcbc7178a3d144488bd0934f18f458849838a86131c90b48e187422c4a441cb9b0c7a2c4a43fcf45178921467768a2490330cd42fe85fb1dae39c462f40f3817205f4079475d908634a2388c3db10a9031642190948087010c44e80c48e033cb45da43479dfe21c2021c04302d60312021c0c511223fec1a389631a9e010c0628ffb0e7e1d048dd90110e02368c3a0873f00a64bf2380c639169d14ee7808bb28a5747cc609450fa0862fea251c2f30479124660887d718310e165fa87d717f50a8e6be8b5681e34104593409f8b2e1f3a035cbd11b222f82021c09f203642e4021809f1a9e416c06283d10e9617d46a7806b20164894009867509e21f3c30b8e8280d703143a583d10bea353c40d80f100d6295c37f833903fa48bc30c8695228e45d480b938b1e7e128c856406b80d60cec0739035228d03c634883850a3d010e021809f018a353c3a880f120b621042fa8e9b12c6136c00984f709da14ec3c487cf05920b1c3ae852b140e26b44d489bb134e27ec3718709074a040419682211fea2712078c09f1a9e03c482d41dba72e2fea08ac9450fa63032078cd4f0ea217d40628963002613dc27687cf05920b1c2958a5706723a6c42890168087027c2fa80c507760cd402183470e8202d41518c9e816b1c54388881880870cd406283bb1086027c2fa8d4f016a20fc02187c71b5a004c40d80f10e0207840ed8c99139e4b1c24880ed022103c619a8843107e0e1426b91b110fe3362021c335108617d474d8d6d1d2e1d2c912861f01ce02dc0218c98816b416c19a83bb108617d474d8d6d1d2e1d2c9128a5700d6039c8a38207258d027e85c80c51ff61cfc9778115018a3fec3a0873f1a9e193c28780f1016a2ebc5db86eb013d02d605a85e791562dfa05ac945016a179c4418bd9026236dc640488398e217922f3c78d0bcb22ac5d140b5971e301c37580b48a1f4bf419a8843128a404c2878a5115362b7c5d68b81175e2edc2f086eb0f1a14144388e5108ba0fc44e789d11e99143e809894511c2220c5c28a5915462f0459b8bd90dd632045138a251452141457c89dd1c0e179c2f28d95201e3ab43c788b90a1e260c2a84c8190de21c481f85f308ce2542441c8830c722e0a441c88318e31bac71589d118de333c4ee8a291cbe41243b348e18f1a320220fcc9919b2086422e9311116d04560628d4f1ff61cfc1a381151ac6391420f8dd7018a1cfc8678115068e358c722841f26a61f5c3d98db320fa1e2437b88e117022da471e8b970b92070436f48e18e7e107c92587d70e7e107c3a088e108c60cb471e8c3f013617242e58a270dbe07045cd8b311732293454b8b130bc20e9463848e196ce23841e68e058672434220fc3d301d206fc8f04115818a433c37b87410e7e02741a38835106e214420f82a311ce1ca4102912f0aca157c8018073011e022c0c180e302aa021408a80c89ac71bdc3948d63041a0814897856520064a94702808aa007200c80150cf8dee1d041a3884307760cd46fe88e70bfa17ec39488d3040a010464c50c7857e0b041b84ffb9ff60314860c8ab175142e644880c4a0872f445df84e525693fee7fd80c511562e7a809cbdb179618e45dc4ffb818a22447fd41cd839a216a7fdc0c51a9e3fea803cf8317293fee4558cff974a044c5d540b596822ddc67f80b49f2700547c94f83a1de2e3a796c63917ad1d7607683d30eb935b64218d6c9e0318e45ea4edf8c724b6a738c1d50085368e31c8b809adb0eec74d8335275e20fc00886fd016d353e45380c4989b4d9c5c1409f96662edc5d68b8116d2178404f8e1095b32f843f08bd894973c045fd49f5812201bc34785571b4524f61cf8b5e90ff19d449e867c8f8b04041d2837c8e2f082416540c5818a226410a40c5818a2e9a37ac7c504061ca2326c20b143d173e422848f11110e16048801d0ac2058433e40c5818a223410a41878b022b62062c21511321bd47c185cf042a3e0c1a386f5018a061c8e58ffb0e86226495841b58b8616fc26c808c830f3e0c3a18f371f061d0c06283470dea08540c38833106a20dc42288b127060e1410581b50e5219d42c69017079e192a1c2c7171406282463789f5074626420dac67f1b66431c15193611431061e10a88891f061d0c10a8899068e4ac43468a4a818b3e0c37a80c51ada499a062c215018a21e410a80c50ff63e0c37b86f5030e1d547388d6d068e0e1462685fb0bfa02243268729040a06d2326ce450ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x317c0ee8387160a01bc22d510796b22d8c5b0910716ad37a6037806d0f9d29a66f48d94924b29a45598af7124944965308aab15de2492890c5970f990c3e187911f846609ca88dc3c51d21433637d90cc9d633ac420c4c7b98f61e0a7e7c3431f9d4466284910ca22f2be468b8ba0a22b2e8473f8ba2a1cb0cf424290e4a21b4c446ca51098936104a87ec345068627f287ccba1166248c45d150ef890a121c6f150e19bba3a62868c2c908b5371637b8dc5219e19ea6dccdb910e13f9e7f3885e99e3159494d867a892733c424950cf82ae3912249c6f70f62157c249929b27250f661ec8a2299e31ec46784d1d82be20e468e8c7b0cf91cb63968bc698f7157c815409f8f9e027c63d50b980de42e2862c7250e4e165441190b980da1f32856c5fd2619425637b8337040a3dea75ec33721fa057c75e830706ca0322848d02b00e6055c183505595ea27a2824c3d31fb5124e37b87b10abe4e749c98dc50926155433e815f277d40e63a083d122753f6e19b902b205a0db410680e900e53dd6989872a9e8b1ca400987249e13329414c4eeb90860cf41c9450d8a26143276fc157083536b66d68fd68d9b123436649579dbe0d140af89568d9b0574533808f0d9a00bc81c47118e961c42017c567005d3b7e3fd82931eea1bf42b387869cc3210c19e839521c20e6a6d1c87310de11743e88c6a9aa71bf48484c5f8ace0a5404449a79e562f5243fd37d16f51cb643f8bd0873322ac5bf8b4d1b4622745d083990d86354c37588a70e5a210c1dd8a23134e2e5c31c8c5f17b1269e42183bb14462f045d69253219e031476f472d9aa6229c1cc89a717322e6c3618ba904ba1abc74c8a25129e333c5138d4b128620b47da86ef0dda293454b8adb16ce2e943968103116622e47e186870d12235a396c82b0c6e1cb48844d53934e0e6435788a71d32289c57c8e6110860eec5118d6317822f2c6a98bac9cc30e6435789a717322e6c2f0894b16cd317e8678c5f018a20626d1cba1113a229c73089a69a934dec5cf49a787321b0c5d5494b865a3baa49ac20b0e861c9c4fd913b09de4d72493c20b13f60b9e13a827105ce08f2428c6f71fb520c61e88e9083d72cc49598b66808f193c1a481eb0d5e125c5e68bdd14e22bfc6008b910bc20c9c36286c10d863e5c60b80471062229460a8423115a303c3eb875d00a621bc5bc830d077a289c512823304da24e466781e9124e4a72418cba7092f07ac41885e71156125a29dc6e30a75125e44e8ba10d5e1b0c5cc882d0dc20d2437186eb10a2125c97e80530a761d049768e99144a333c51389390692108c6f88f090f121c940f489278c1a0d7224bc53b0e72125c97548518d5e1b0c1a48453105a1b8436088a717563a640298a27144a1d2c49c8ccf0dae1b4436a885117520d242118f090f121c8c39284f91a9213bc0f4820903fe150c1ae8073007e032c0aa818e90a31b8c5cf483182d607ac36186af10622e149218b95170622746d18b930692229c5c78f830fae1cfc4378a2711d634c406289a6906307ac36186af11562e645cd85e1114e2eac4288e988d5b1f4c5e441eb8732010c600904903d622b46078b910c9e1b8c5fb86eb114a30542118c090dde1bb41938bdd179a178455d8aff14e20d2444c8c1725121f5c002875d251a04643568789217e28645098939196a394481f887108ce3ecc47188b5129603441d983588d5b1ab432785e115fe29c43ae8b79266a41f40e183bd009a1b7c7458d6b0baa043405b90e921e60cfc7a246ad9b660c4c1048dfd266907ae82488a5073241545fb904917220c9c5ee8bcd0bc2300460a84231b5e20c44758a13126a249c84a86ad0dee226460b885d0f1207aa84ec313041237f2356c3491d4907ae5138b9108460c9c55d8aff14e20d24327885d253a25dc72886ad0d0e3bfc7d9846705660aa447f81eaa12b22b48245055a0920e645c888a5064e2f745e685e1182a108c6d789c5142622b460787990e12182c43049c98bb62722824c399174d1e763ce81f5192514163c685048ef70d0c3bd4fc3a0323f0a0b2c01b02c9411e8749046816b1c4c05a5035835e40d2676c44519d9018e1a18062822b201408a4e198876386251cc83b147107c64f281f09c2f006470b4c3d82be30f2721c9e51c8505968a98164a08f36748fa412f90d604ba181c09906050c1e19b8306a08706949535041811e446a6f1c0191bc540d604791bea04b062c8c850138eea43e2676c06d19d9018e14a8062800b0d2400242238dde088a7a1c0191e8522060388880a007185c9dc4fff835e4a3a7fdc5fb2479363e1a18d8e8fc71bac3f14ff5864e4312732c06d1cc93dd63fd8f749fb30c9c8fc4f4d867248ba7a2c6fb22413cfe2fa91309c330cd482347c38dfe386237ac6fb0de915d62ba87c28c9721243254f2d8672462a780c84322ad3b5e04991249d6f15d47ff4887910e469a527c4c9149d17c616485f09bfb0f5482a42238fb6088c3984d918fb230da6c5c0a9256d0e6644e83989afb16ec2a14d63a5e62e6a6a7c9fb041609d4138830d047933fe10592e699b317b46c54c5f8dee37f24fdc20520490e6645583988ebb1f5c2318871144a253c6678a270846330c344868713f50e661cc8ba8892f336467f43998086125c3ae8b7f0086317c24b8891114e2e845cc8b9b16ce) (q (ReplayFast.packedGroup 6 0xcc44e866d1bc61b042ea8c49022239841cd81570d3a08dc25781d503ba116c36f81e10db61dea019cf01067a210c06283c7113a0e4c1ca866d046e367425781d503ba042c01981e10d82175420e877b02ae19a486886df11a6004c093926f173e2eac29f89450a122ea442e9117143119be2ea86de8cdb1b14582402f805e15ae4418b98805f2274031873f0ce200bc336809310461d4400e834502be3ac4652841b08b601bc6d9856b0cdd1d4618f885306860a3c209841b0ea2055c86887249047024c37b829310460bd44268853068a349a426c84d13e1214e78a84ef0115208e14986f719160d14411484d86861d446c7482385261bdc63587871e2a1324045466da1aa08ec39f889d005e435c3608c490cda159407b8693054636ca336c31f109a214c33684ef09f21c84411808c8cdb1c9c78a8a110cd9214e391872509de284487e8412909b2134393872321720a72426c4ef09f243f404687510e4a208e2c787cc8ea3284476f829c8d231f5c6dc402f8d8a057401781b91892409418f8db30db63d3c8944671a1aa1cfc02683db0ce2023c04286d71892045c92c4671a32e08f40ff84af148609d2031c8a700c519be1478407279a19ea336c343082519ae7558a27070115ce81584010be2163433c4557866e3784209815702be2004705453b883a143e48d88728a0f20dc41985038526322a252c2c710450e1e0ae8c6513ee0e1c33b8c5f10721e02031c84900c60e6224bcb8917162e545c7811317250e6624b839880c722ac03142658382063a031c2650da2018a151c6f7051a39143c2426580c61abc28784a50a0e018c36286c10d5e22746f1872d05264bb497481b505460cdc31e80f907a609944198503205632e481682c71fc9140e19b80710abe32fc3c3878912ba25bc2ab426580c61abc28384a5113a1cb497692e9054606d431e80f907a60cdc3628d530a061b5436b8855010a1d44132922d205a10744f987890aad0a8e55e872d1d3206d451385e11c2a0a8c19288eb0a762e82252c0630d5e143c19e88430a0e018c3608d53113a43bc2528a050dfe21d2283c0630d5e143c2838843106e20d4419889d00c61b1435784931b8a4bec3388c4f09364a147588789083a4bf42abce99144a333c42e92ee8a0f018c35785070a1f4bf44df88248a0f018c36286f7094a141c69d8fcf1b8a0d142b389fc8a0f17ec2fe866f0cda27f4643895d14cd129603186c50d820cf46f98fd71aa619bc89b40639156018a185d1290e46163403942d5a3aa1d920dac9a717ad03e658f8b2302262c7207bd07d18ca1bdc9df90cf0cf1018e44e80f701f2210c185872d25da141c41b88351066018c3478db3051a06d44ae849b212e44c48098a88836b20dc41982d51f5e17c4335878480c7319433a921b22da06d400b80631fe20b142b9430b81f2210c41b8835106603dc44e850f061600740af8c4918ca19f424d868f012615aa185c89d01ee03e44198835106e210c28784a50cea155c348830b180a2f847a98bbf182630345be920b16c51a4600f8833040a2134644430b8a8e2ea44a28ba1174a2e8c375878d0eca0c2c4ef4557913a03e442180f7106620d441b850f094a155c4fe44a58cfe1292339c20d104512962528ba88aaf20d441992d120ae2134894450f8a1e126c94287b31e75143e2498c4905aa2ba428789fd14ce055c722829d1ff1143e2b3907d1b6617c499f40f9913a03e46cd45078906143a27fca13196a3d6443841b594ae1bf42b3907d0d1e141c5448691036a147a019c33d08360a3c0ee8e6100663baa241cd49174103e607c867f09fe22745d58ba91742120c5cd851d8a222e5a241cba1174a2e8c5348dfa81f313fc07c845d175625144df887081f303e42fd851d107a319427f87fd01ee22744fe855702ae19cc241841305120a3c03980170ba64d2a241c41d17522e945d184831cbd155e33c8ca508364bec14781d7002e3dc42ab87cc8ccf20f49b68c55078e3b2a07ccc6509fe43343338df301f21be422e89c3138226bc50392df13d1199e27f90cd25a219dc0ab867518ca03dc08b89fd0df215842ad9057107e177489483370e821b7c49b809d038a214c09b40f9a19a0cf46f986f901f246f227fc6f709fe1a4c6d98e450cce4cfc1469097219a1594335856714623124045880289ff1bdc632907d1fbe13fc0ab86731c8a4efa27fcfdf107a124c83e84ff18ca1bdc07b86790aca177489b8c4f09364a147588e45030a1b7a627c6f714ce2ba4652841b0eea313a89bd13707e627f289bca67008231527efd07d18ca1bdc90d867722da433469d840f0f663f7a07bc89d02ba03dc4198835106e19dc33e867f0d1e36cc7d792fb109a44a439692ed226249bc241885aa263425c146912d8be21062894c727058e1c8a812c15d226227da07bc89d01ee366e6b1872c957b2df443f8b72805f00bc0ae8c4914ce0222017c08f012200ba07bd3ad012206e4894912b013a2af484d81ab07a604cc81280f718ca1a3c6cd4abd8372057462481b1063e44b441e8ca51b662af4898c6df0b0e0e1a896d12b013a19dc33e883f219a1a4c97d833701ee3c54429813aa2570f6c74851298122023c401815d0dee124c2ee86df0d2636cc722828d212e28c2582c15d011e0cf42438e61083632946248415021a36cc82b92bb0112) (ReplayFast.packedGroup 6 0x28246838ccf1a16381c16a853d0fa21dbc0fd82fb1022199c9c4477b95a243a47c98f9721be005c7a1803f140e436437186431efe2b244d48d6b21ad058604787fb02c2022c37f877a90eb2d143cc8b4090a7303c5fb8c150f32214a29ec6ff1e921e248738b57171214f45fc485396be2e445fb8c15180230c4873484d8be244fa411cbf91a2e300a3fec8451fa10586047895702c11dee037806d15121f3c2b393868ea31d0c76646dd808617d434686c3198a407c44686750f8e258c7108013012217542dd86df0a8622640bd81c50256414236dcc0b18223ab46014673841209b2338d1cb034e2222336c2051ee119a62e483a3191d199e6088b5d08462e3a252c4a51715186e17d82688ae728744b68eb685ab186c601415b9c461c22021c891259622542b982d50d861a3483e8cc50bea199c02186691442056c3d98203011119a636190090ccf1b0c16a868d0bea310c662895702ba3e8a2b9c5f505aa1a3462186c30cea157c2ee8cc518a215ca30dcbff16b22e2c9008bf08ae71b0c2fa868d0c3615cc16a461b85aa1a342fa8c4312ae3e8a2b9d07d244a384a2abc20d1e8114f685f8df10f1219fc3bf907d0cee157c6e642d5913217d4361868d0cea151c44688910a7a2eec6048c01182a2f7416a8895181d0b5637587d30f1a0b54715453d8a7a17d434690512006186229ec8950a7a1b2c325453d8bea2244361868d198a19d40ae853d108a0cf47c884890b7e4dc471b839324920e6c1f281250c3514f660f884b141231bc96a42038df6080c392453399a601cc43482c50e4914862038c5b10d113fe076837289730c5413a82c7105112965ac84231805124e9da8a0288072fe45b08f7f168900d61a18034861310cc18484b0874b30245fb879118290e668b28412870f07cc5af4351866e21ec21c82b908310c8637b9126863f2e845898b9b172e2cc418f8b668147028c009431f8a2208841d2810113b23622185cddd10dd0be6784841a84b70a343d6878084273d445fd412780de327207bc289083103c67588c3c80d71d9425c8870805f22444248399115600ba031c0f9164d00be453806b005e049c10980f700c6227418590b901e240ac3e68673057a096a078c063005e03c4093821301ee0c2c5d5873f0d1e163457a8351106a19d435782f886171cfc19b830b106620e437d831f1902288c0af8ebd087208347588f7485f343e45b340f7913a0be407b832120561f3c0368c9b09490c86347855f13ee2bd44ae849b190e0bbc52b86fd0f0d03de17c833701ee1bfc37e8a5702be347436086c51bc625741778c7b1d610be637b849301ee1ecc6d98cb905261dd44fb849a81ef4a1484b80f7197e126c6d985fd18be27da109c0f1005e084c2ab843d0065084e09380f1005e018c39f889d04261ff41c3883306160c842ec84f90a8a013c17c8baa86430cdc81584030f990c2e3928723040a083427c909085f30e1c41a88330e7e41241e9806f00e21a3c2ec84f913f60c8418587230a7a08e433a87891d761abc79c82f904ee25144378a2513ba2e845d184558dd61d9a1c3c73f066e32045118351003617f40af8ca51d790d4644e8337063e20fc85682052189084e2498ae8824f03c40178063113a210c1dd866d14460d4422e848521de1b042ea83870ffa49bc0938ba917560eec19b824b144a333c950885b083a19fc1b5836d04261b7c7388aa1024232621c3c6c10776210c19b8d6d1aa6159441c85fd10324a6c9df82950ae60dac20c836d03aa19a464c81210dbd0d4642180630776288c44e833707260e542ab902b08721a3c2ec8ae520f20dbc08581210dbe1b046f1936d0cce13ac2ad87c714dd03de9429097093636cc362916c81e300bc031905317560cdc65e88332072120a017c06b01e200bc22e80630e7e227407b8ba917560d44299824b0cfe28945d28671199e126c04982ef1ca6217420e825b063e214c00f92930a4213fc101815700e6176427c853c86a31bdc22e835105ee0bbc94287870f1239142b3815708aa13fa1a8c4930dee117424d80910d8a057440183870f121ecc6d9835108ab107422a40f780c603c401780f70ad519c636281a3204914ce1258a25199e37ba27fceb104b60d0c045445589fe21721c3c6c5212e36cc1c340f7809a0f6c84d849b012614ca078c89d0066018c078889d1e02013c0178485090e210c22e873f01ee11545d5804f04962894667867110b619fc86b86c10baa150c36f85bb0d3a19e2338c6710f1a32aa338c87d179111566018c191816437c2ea91190a8503de19e86f71aa63f5c22a87b31b66435c360856501ed115637b8725277e284450a40f180c64354035c89d00672ea42418baa805f00bc019889d00d500ce078808f012600cc01783e700c6227422a85338e9601341ed90630dba0212093c5d50a3614cc9a540f1824e2274017806b81e2120c0354127806600bc1f38063113a049c22acba90906267a093c74b009a0f6c4c18855232e11549ac823c806700bc03188430066023c338889d0cce2eac4a281271b5a0442093c66724de023c049833d10863fec1cd8df304320bb40934667811e024c19e88430526354c20d815f0cce3f3c0454671867a210c1e3889d07260e547e4821905da042c52b92a51aa637cc9378bab128a049e5d48a39174100ce780833d1086))) (q (q (ReplayFast.packedGroup 6 0x3e8c2fa883d106a43a40b189af0a7e223486f802d1abe04ca016c019002e005406580ed15a2411c0168f9b083a407486b8479082926be00b8015003200fc87484db09f6185409b839d1096280c683888d1c2d26b62ec8e9293533e5c4d48017002a00646488021008a00fc87491991f4618ec32189ff159226b456890d71096326c0e18a031412273409c81331a0e342c63783bf019603ac56a8c99064a14fc1ad85d903d207cc0398f931e82436495989ae935b006400b801520ce03b433f86a10c3e437c27d8c3313593276350861c9933136c27d89ad03e641924d4d0d7002e006400a8c991352326e00c8017002a00fc87491990c8635ac5644c99873a005c00c8015007e43a41d88d69159132467cb8017003200549848c911f2e005c00c8015008a00fc64c8fa30bb614fa64ccc991592190c8cc4c99a1b2006400b8015007e43a464e8c990c2a326a64ec0170032005401f90e90c2e326e99281329933136c00c8017002a419c5688fa30e761d244d689cd075a07cc9ba4c919f2e3e8c00b8019002a011401f8d78991b18fc3524c898d661f5c7044c858d423e1263dc8330f66444a43cc87904e9317e0d681111d2a324204ac0a1012a09aa62dc69f1cc5315619a913a98a3013c2a24c4f874e0ec45be8b29066a2a02624c07b0c39310e421911a987b17c40c686fd0b2613247618072986317dc27a86210be21ca260fc3c91b812eb60609054960b2bac0218b0695eb3d4c0218a3895d31174209825c94732ba451c8bc084bb09745bf4ae994723932570cba914df1a045cc4a579fea2dfa51fcca521c61052518c85b10be15e40b6914881ef0d0c07b4a07a6fe01ca4e9c79b15c121f65be8c050442429a3a5c20d00e51a9603d861889d713dc31142138426076a26cc83b107a1362223c3d5009a21f413941218242396a1c4cbe517c6044c5f442e7837a3a2a090c04d07aa0b9c352810b066a281c4f480e902420e243a587490e8629ba1c4c447071228fc05b820704c201cc25884eb071a467c28d89d29443146c29f4a0787aa03b48a2861f20e2164c83346a587aa1a9485580ed228a06dc30f9067022e164c51046a587aa01343529296842b010c10a46a585ce1d2c3a1874907aa01340d581b71d1603a45188071140e14d452b86a514df2264396927314d318ec50a4a57835a1b7a503c1ab1462281c05b84eb0bb214fa503c1ab146206b43a1801f140d28e62f185e117a5281e2ec853f191a1b7a1c4c1fd0672111c90742e787aa01341c48091021a06dc6a790ab05ce007c86e42e787aa0e240db8e8b01d20434026809120c60b9c10385d900e50e261ea838903863a2a1c4c3d5009a037c0748121140e02dc1c485410a3643a408b830d223d0e2605b84eb22ea01cc1898388946345d482c807294430cec8384389943a09cc258838904792876049808f061a09cc68784b0942b06d45f04a07822e27f60fe823104e127a60e189e893e7007408b49e987aa3a2a3c9c3af0656432a36dc8ab17551486683906f03da1e4c66786e51af6361c0c3834f085625a446b85ef1361135607784d509f6359455882050bee17e44f444d589aa14846eb466981de0eec69492c706da1c7c0c6862289ab20cc41b90390b3a13522d0c3cd1da5167639f913489ab13546eb4521a256135604e80ef07a6450c09d4459866e0db481680ef058e01ca123c83d1f0100d630084590086193c01a8c1918162dec608926f17f21f545d4824709aa2c9c1d486491e3e212c6478a030b4227742b986da89ab1a340e186cb0dbe19a45b040358bea116434b8d750cea229472a86970086258c7988e210b1213b4801817d017202440498f3d006a1484884445989aa167422c84d513e627de452926693e7407c4528f368ea701343a189268baf0454602445989aa11642cec8a51829116635780430c9e116460c8c0b1822091c5fc4459914a1352123c7d51b4a4134372878b1a12289c5128a290ca638544ee8e070e1640dc642880d048e0aac2ce8eb7059e116226acba709aa1abc2eb8825144e33e493d884b0ea6307a2ebc043252a407c4ec44d5974e2e945d4936f00861abc26a84db0bad2766021927e89cb13945e645d797562e8c8268b9e8087010c01785d69387083439245cf8ff6173a4e0c27708a926be00c8015002e270a4d3cb3107622c4a4cfc04b1019260e3cf8cf292df18fc5c0496d8c76214a2ebc899174e22645cd80430bad255e0a581cb07f112b680c84ad1f851b763ed86dc91a70884127487d9bfa21e60ea823c90a72db41d18b5290432ddc1d18b5c8ffb052c1fc42b985720a623bdc20b079e0daa36ec2271bf11b3631d8aa289cb2eec2728bf68d8707dc1bc453d883a3e6a229cbc117962eb47158bc68087225402142d590420b943c04235853228b20b0c845091e08d419f839a80871b0c662804301724142021c6dd0bea1b0c34686750abe2244021901f111a331483e8c4305aa1b2c4b1861d09b605840448e9b0ffa21e444c8dcd0f122e845d383dfa4f6280c68390e7173d05860b0926315d211e486b42d58dba1b0c6628043203e22342fa868d188641f40b0889112c6136c3bd8089033e1b7c29c86c3111a17d436e868d18861b340218cc5033e226422986df0b92224480f8853034a288433a861d0ffa032c7e38d31183e04e442583df1406) (ReplayFast.packedGroup 6 0x391412a81df005e03bc82842558f661ec43ff9051005d077e0ef85f5005d077e3d98db31c8a19dc3578255005e25cc82880cb01e2010c3d787a90f1222ac36d81df169909564218c7683bf077c12e88e1144e295c4a18e8e81e303c412a802e81e303c4722815700861ecc6d986c50d8200541498cc70ace0d14797853b182e2f8431d905117a114ee07886c50d8239140ab87b31b6600546638567068a0a4c79787af0d5e14ec60a8bdf0c7641445e74cc78aaa4a9433d455594ce468c643453b8f12159c3ba83450836106422e853a84ab39140ab87b30bea451c33d85670eea0d1420c8f2f11f503c6722815701e2373402187af0f521ecc12a802f0f62459445740f19c8a055c66383450f6631942aa80890be2062c2fe80f08aab319494d85650cfa06040af80730aaa02221a2c343068935f60e186de8c0f20ac42d86070e11356e076932e8f8f3fa451346d7a0162a9421b877e8823224460943d181d6188a160c5bd190d0a7622284b08027229c017889d0f8e21dc017801307b60f4476190508027004c017905112c61a3442a88371086400c8e880b9053a4dfc7a6909109e2022214ec02f12c61a348e891e7113a010c55e88ab142a136c828926f0bea441c7e38325053a0b0433a86d70822120c6068c13180a2fec5df87d321e90b068058e210b6601346be429da4de3c0c60c8c0b17f230447e98c03209a351c31789b28027010c44e802f12c6285426d926f1e06004c60c8c0b17f230447e98c03053a441c8268d4721ea18bc6fc89b31e023b7a14ec02f113a258c82886cb200640ac27b9228802722743e3802f12c6004c828868d0bea400c8e8815d01720a7436583d106d23704815904b09ee13c436080510112356c00a429d805e22743e3896300264144346926f083a474445581891f8e0a7422d885d07b60b0450c827515f2013496a4edf864a2af2766cf950e1d23864708b669d87258c3468efa9bbb0624162836908a1339620c8eb1053131365a6832518990bce179823a989b2cc47dc8ba2988f151c64f406380c62ca23fdc7f90ff60052470c8e1169926165f085e917dd169e6268bd08193032404441e3830229cc20a81e30531043e5ca832716c5010608780408aeb2f5c3598be4884310845f1427f8b4e09fc491898501061ae42ba447f8b2e17c46ee410b96560ebc5858ee31dba0e740e188a5115a22645a28b4108fe2d1c0298b2f166e0adc20e84350866042c41a8b3d0fae044c59d8c4716721acc18586811b122cd2623cb4716822cf40898b3b166e18fc599901f0895042e5958ee3073a3b741d788a5168a22b45a08899168e014c597847f16160cf40e182b7083a10cc21a8ce522fe0e4c08582191d86058c6238b3f1cbe286457c88b71679311e623833d1aa64db2623c6c1188e112a761c41b03ba0bb411b42b7867a12c476182b708253b0e19e831b05ca104a23fc47f08e62d1c0298b2e9d7b417c59f4eb78ace0222759cdb71b792b0600f86fb15812416482865a86770ce419d80889d5703a41dc836c8d93038c04446c78d8e1b22749c833106e40e2738c3d322f91b263648014868b0d140444e6382fe299a730c6f71f9e34ec78a834509ea022272ac7f10fe60052729d1231f9516ae04885aa89bf22d426f8c529c9b0cdc20c4e239072385e3c085bf0f09384e3c087870b1a15a2705c3bd19c5382641c902b06ca18746fec5930c3d29ae2428a6a8933024404984989bf32ee45de8bb302262ed26f3cf6714c5378e20c8413034e126a6f0c7d714c5122e246848b0029377620a85c7030201ca6ebcd890c3a3e04072c0e50111319683e8c650111331e2fd8cc69b9b0a5475947eb8fd611944384dc58dda3c726d6c5f90bee022441c875189f61d426cecf571645366e325929e9b1344cc8c941a183421b7a6bcc7250e4608346bac4fd00e535b607786a30c3935a659487d5164123de41e88f69acb28245008e07196a203c1fec3fd1825357e4f28a609a9306b40424d27906e0daa68ec4770825343e23b801499e701bc036844501d2476c3e74ccb96520ea45be4cc58bfa17ec0444cbf8faa303a503c3c91da645d45034cbd95462b9c52c8bdf17c22e145ed84bb17a532e60d384b0993703bc3104c9997a21a045f74c91979a1a045f54aed982a0c2c60b4ad5856e0c6a568cb85065a2db2318ccb5188a3a843188f0a804301340104ac981da32724ffc5e321e127368a39066804707b4003802306ae05cc7774753879e1d4a14fd147053d26be01c803b214e2a3a170c86f05c221ca4d4c7430f811fbe2f48cca8db32df45318b6c86cf1cfc00b84fb1f5a151436c8f850c4620e41b346ad8d5a2f2a253cde7094d16ae049849a811b1c84311408b8c3218742ca87fe811302340458089002909065d9878b176d04ce11081019a4a1fa42d58734808b20bc4158dbd10da4d1201fca01188a08841d38a0918de1cc4416837d06f206643768735201e335c31f8101020638bc459902f0ed900b632f857910b500862ed87490a8500661518072802b1fbc00a40178b3a288a00ac9a9107a20d400b8015003232440108f97007e43a48cc863b0c8627fc56485f515da011401691a50d6609044378a2719f2212c1ce9047026e03b4568404581d606fc099402d9f2e005c00a8019192226a48cc863b13fe190c564803f008a)) (q (ReplayFast.packedGroup 6 0x430404680d502d722ac5a640d58a76095442187a90b3e16840b580d514460f045d240d5808e1ea43c486f700a617ec86a804f01a917ee2ef85e31be62e1a06ac7d70e7e43547c783c116262e7406a868120d2073450c85c9132a42642a245a184aa167c86a8843112202343d887a923762e641e084811d96338a2cfc75b0f5214ec12a80470f12202c34090691432286c5098af91c0e32d438081710fae167c5318b368b3f1f5c1ba8feb101e0bf40b5822d00a61014437819d08da2594041803d222114ee44886da84ab22ac4488bab0f52011c12a8ba517422e743eb8b3116ce2e5c1108b9b068f298c2888dea84ab1ea444887af011a011c72287890b3e0d1c26d8ba504aa2ea45a68bab17421f5c5ce8b99152e29345988b670a762b848348469064a08841cf8ddb21e2073450c86ef0dda064c4ca8943116a183c05390a684ab1ea43d7808d112239142cf8ba5008e1e2412a43478f522e943d487af011a22447228789008e167c1a386f70e7e3c5439381d903ae168422e8e6315d116863c487af008e09521a3c3470a55167e27d801712320f721a3cbab17524e3412e91bb10ba0d1c8f28a130fae38b229dcb9d0bc62e6226ad0d50e7e13ec0278e750641129e3518dd6892308140f3408d912202320a0caad1d2e0222046c8ab02821ec48248e45011a15aa1e6c6b3173509565d58ba10fae21c45128ccf17522e748348b98811b03bc351808d10f5050672287b104aa03bc0a085a1079a45d441e83730e422ac20a0c2550282011c72287af09220cd4334449184ba135407787890d46188c6b68ba90e42457420e885d142632d45ce846199b62e6a12ac7af008e1ea43c48255066a22ac12e8bab17520d1c5378b9c84ab05043d780470f521e2437b903904aa239c42a4255873a0f341dd825d17562ea41a3845f04aa1a045ce4255996e095222fd1e5178d0d1e7ac840482831ebc0238e450f521e2441a88371086050433f85f103164ca41b68721079a09745d58ab102e22ea41a384050fae15d20a0c837106a39143d887af0f521e2442790170e42326c41b81831156210c12e8bab17520d1c35786df0b9205040b84347906e143c20e8e710ad505065d087d7094d03c62488c02808f39140ef8047203e25cc6cd40e39b66394a023c1df0f521184071839d03be010c10a87af0f521ecc6d980f11c8a059c3d887890dee0d1c60a8abb182e29c457f8b91179a30045ee80470fae17845af8ba722ea117c5a1850b0a7621bc5128a291456333c7039019101e0914637898310b6235c39a87310c1a14348078c5311721454316882d186e050446e450ba07e0bf4670445f99e6315449a8051124d0d1e07181df0f5e1ea40788e450f661ec46818db30c9e27643c4845f068e499a22fc7d71436284c7038cb5101a21bc97c85c90d5e44121a3d3310f12216c3eb9019217e0d1c343857d17322d4471e8b6b066a2a0497c434782ce0d1c6ae845f0c762b8a22fc63b13610d1e5e08b9b16a630846798a81166e0cd481340e383be010c3d787a901e2193c72281670f12038c01d846108be142c5ef8a5917c22b9c5ee8bd7170a212c3eb8a03141228046848ccf1c0e32d483f898320320d1a22fcbcd17062f3c5e88a5515c6117c5e3450b8f121ea43d78e4502ce010c07881df01c600ec23082150f6636cc3d885e10c76305460b8a7115fe2e4460080470fae2d7c5d381c122ea142c29d886f144e28945148d4b199e381c31c89832032314c4c6880d0096145431b92f901f603a41e581348a772bfc5388043182e1abc35e86bb20fa237c2568a13196a30fc5bc8335076a17ea285c21f044e2d0c5bc820b248d038e0ef87a901c611862858bca82ab055404440e383be40cc3d7804303be03c43278e4502ce1e240718bcd17062f3c5e88a5515c6117e42587d71406323c667885b203247b2071c1df00861ebc0788e4502ce1e240718a4915ae2e445c98b9510961f5c5018a09140234246678e0718de32d442e8983101e1cd443882ad1faa26f2071c7890f521ebc72281670c9e010c07881df08be08543d98db30f62118429d8c171096280c667885d217e10745d580e316c514ee3c487a90f5e193c02180f103be1184722816708be08543d98db30f621f5c29d8871144e289467c8ccf1096217485f8ba7083a2d7c071c335076a2a044fd836d1032038c75b914c8a77077c02187890f521ebc32780f108c21f5c722816708be08543d98db30f6214ec5d3859f142632d443786af20fa011c5af8335076a45d42fdc9fb0d920db22cfc85d217e10745af83351d564be229dc46508ce1f5c4258a091a12323c7038c6f20fe026c39a803d1ef1118660c8abf16063054248884b141228046848e07196a41fc438903f08ce3de222fc5fb08be30645bd931b065a14ea22fc5fd1586305c5828a7916fa212c1968a03141214ec6678c6f08c2117c25688df0fb2323c2cf87348bfb17f45bc832d08c614ea2fec7d71096280c5048a011aca34246678c6f196a02647ea898320321cd44388c3f148a26f22fdca4915ae2e445c98b9510961f5c5018a09140234246b28ccf18de32d47ea885d13061cd44dc88708a770de44a38a0d10961a4460b425597062f2c5e885a716d62f1c196869083bf1ecc6d981df003617f412a41df8f6636cc0ef80890bf609566eb802e83bf) (ReplayFast.packedGroup 6 0x259e1e68b9c8ad7259c2b54df38bb213e42a24deb9d122f024b3c89d0e7e07ac37b8deb011a00bc392872309f213bc8248c81193e259c0498a4e9bd722740f586f70e7e02340178de58e4a1c8c50884f909de32026ebc345107d29ee2fb861d0c3203ac3db8a7a9b1703b46c54db19b622df26dec0e10c3931364218df3067a3a5c07a82951902388c6264d5f834e006a6a9c3370dfe3824044837099370cdc0a0829515223732640c7810f0a16fc2b44c4d824e0f622f2c6810d660c2a22fcc9b10210f662098487090a005218fc093011e1b3a0f5c8ab063e18040f5802f17390c7e4558b99002e0f6c0b888ab21aa2d9c27d83670e7e0c7c89385df189a2e820f5c6010bc61b6c0b8841121aa179464090c10f1a1a046fd8a13196a3a740f5845f16a61b643758db083d743540b8871107b207aa640c17121aa320474990c10d0222ac0f54d35a5663012578c08906d928165f487d517cd1b76389861e8823251420889450dba224460646dd928a1f4c4488c048baf175c60946c390860cf46a98a0487fb010c078884b140232d45018ccf1a0e125c61990190f320ff46af885d217e2af420e8427220e0cd43618c0517421f7481f83b50dba1604578870e8dbb010c6028aaf15e63f8c77f88730d7a2f5a361c3350086044c6758bab03d249121fec84b140231141968e7706ea32d45018ccf1a0e010c3278c3320321e646af885d217e109c1fe8af3155e30149c78f0b0fba066c7f18c371a6a061c0818f6487fb0cb40898ceb0fb21b8c5618b07030e314c46b91dd12121b0a0edc84b140232d424b8abd03b60ff44258a091c0e3fac5008cb518de280c6678d07187e29e460c8c05186640643cc86e30dba061c407885d1b7a4682502c5f5108637cc7e88c6502be167c33d8f17002a3ffc5024c6798ce3ac433b867b0b7a0052633c15d18cd370602191389b3318fc5dc4d1b907a1862554c47b002a41641198ed88e2b0f2c55443dd9f8e28fa18fcb67169a0c946cc8ba70df61be441c86e10c32187c55880cb01c202e447083dd0e2a1cac3a0873f063d1c5641d87890be2165c669807317520af420c8a5687bb20cc6cc8ba70df21bec41c861f01c2238405c86190cfe2ac45a686f7107607a438a885507ba08243538ba908b6346c67285e69b332e6c6cc84fb1b5318fc5cb4d998df61be441c861f01c236463218b129b17259410688fb0c3e0db427a833a92cb0dbc4b283729acb036c0038d8a9abb154c32d4d5990d6336c359825d1b462092618c7dd0d6e34224b2c83b18620cea30bc6a7089a185a355c6fb12c9185e35586a719a6083430b83711a4b20ec19d8cf389ea1ca230bc6a7041a1aac66986170e521bd44b241eb97422e8c9e081ea99d31a1446b4ce193ba195475647db8fb63642663c41d0846104c2f34cb7818e3662229c4531791326e6f28a628fdb3f1c30f45a98b521fb263bc13d05b52ba6574924e939301344fe85db1392151426380df098204da16fc73305be1cba615c3b91e1d306e0708136975b1e5c63486e7137a3652582c6851cf12ba64568c1a8b8317042dd8674957317a45ea4aad888645d427b847da266188a23dc47b08fa0052537c431066e38641da847319c60e4c2ba841705da077415c8d368aeb15d40d2801a8aeb02fc0d2816288bf00bc4208c051806117c4a285751bb5274e6bf89d303ea1c3a2c9c5930a0128de69287e9146d29ae1d183250335292619283a3085639cc6f64a2b8dc6341c667896919d60d3c42e4a0d8e4a35e41068205094d27ee0d58110939b3a6c04449b98d7633a24b9cc550c9a27ec4b2c6f90111251e19d83708ed71dac10280f4924f28bc95744df9eca1c2c38481ed09bd246e7228d78923344cc30c48e7a17e36a444948dd89d2183a45acc9d0d4203ac1a08cd31b12080c070414d8082053406448798c3a0d04070484f9d5a194442d481981ea20fa1f8c7d507e120260738ab88e0320b4404469180862eb22bdc0430af519c607a8dd6853f17d414f4669909204ba316c1a90ce117f60219392894f03d425342d585d60b522fdccc525a1124619c84908bf30cd475545a18bea27322cfc33d14d50d062fb8f8081eb17dc1a040e7867e03d2044c0e70111054e0a98088829b0534044415982b2022206ec0dd01110386070808881bf037c044415f82be022205dc0bb0111031e0638088817b02f404443418bf2022205cc0b9011103d61a080888187030c04440a5814a022200ec01d01e9058e00e81628037006c0b141118036044208bc01b022d15565708b9c89ab391471143f383fe09ac136874300a10f5e6d68f848643190c593431d81d61a8c6ac42c1809a30aa062c0471c8a1ecc3d787a90f1202340c2889121821d04160817107b622ac06281bf063a013497e8ba10fae2e745cd8ae10d66376a18ec085011e0c7443c9196858322ac2b54255868a34ea0c2c2550f6639149d4808d030a22ac9d64255811a20d474883d722564eb40c2c74101ab36b4190408d84aa035426a88ab0f5e2ea437b87a90f623914023889104aa03540c288ab0a7602343c4901105821acc5aa8053170d0b069c6891b1d3106163518843067a37cc74b85f9011205ec0c286df0bba16cc2dc8c86830b0a5419e818502fe053c20986cf23460b020c2ca670aaa16f41f9417b830a05ec6e640d58f5e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c2318b7908ca342c211835d05520fe4054813d032a02b40658e1b073a264408c83ab00a22d0c798873d07ee07fc391830f180213d44b486ef0dda039c61c80c90b36010400a40ad9a160c9c211835d199e217c0ba867f217e032c70d8e911322253c30480ad023e0aa47da83f9032a195c0a5890111e6036c1d78f8917d5047e05686090bbe05d433f85850196009c45f88f501b60ebc30e8bcc819b342c193842306ba333c42f8175004e386c0668609015a1ff408f80da8ffb333c211885f217e16144d48991129e0c9c47788f511fa22fc46582a91f6a2fec1fc84670cae052a066cd0b064e108c1ae8ccf10be05d485f8585004e386c748899112d21ff41d780cd15762fdc7aa8d228ffb0c9c4b48ccf217e2ba43ab8d0b08460d7442f81750b0a009c06789a91322253c4318aab17f61e9c1548fb507f22fc405486ef0dda22ec45e890311ea248c3fe8a5b9992036a431cccf0846217c0ba90bf0b0a009c4c8894f064e232c25a88bf11b6240c47a89231aca4adc3408df08a57033c2118d0b1c363a4460783af16462e94193835d13520f9c1a4852b01960e740e18bdb1d1636621fbc839106a20f407a81ff159a4852067c991129e342c6678423064e42fc42f8e5f1e8e16141fb860114b61a140678e1b06ba009c45f88db11ea248c08f8d64819f296c4a78ccf08463a444d488051cbe3d1c42f90bf0b0a2644342802911b6248c7b28657121622fc47a81e907ee18043cc8d0b064e25a4067823f000a3b645fd8359019635944318ee094b70fdc3008ccf0846217c85f85851e8e26446858c9114b600a47a683ad26853d366488a5b199e42fc3cc842310be3d1c72f894f1ead3d1637b8f4499230f9c6678e91217e1e243cc842310be19fc1fb86011a160c9c5f58bf7042a3c547c443f7999e26447488f4f14e226a44028bcd095a247447e8977182e3244211885f217e253c6858327000a3d341ae860901a237c44b487fd07ed3d3e6488ccf1352201485f87991e8e108c72f885f129e296c7a78bd1000a3d5e7a6816f1fb23d940e58a4712413d360148ccf217e1e64211885f0b0a3d1c72f8991129e0c9c45f88db1e3a240c485892312d207e47b280b31e993d3e52d8029199e42fc3cc842310be16147a38e5f1322253c685832712ee12b446d88fd123a242c7b28df106b20eb40fc80071e9b072c9364df1999e25dc211885f217e253c193860901a225a40a581951be1296e66784231352217c85f85851e8e397c4c8894f1a160c9c70d835d075e009c0ba88bf11b6235c48188f51246359430480d112d237c43fe8ac314b630123fec46508ce3d7c3fe4df1912634cc6f88f5e9923333c2118e911352201442f90bf0b0a3d1c72f8991129e342c193864f19921a146488bd114aa2a7c45f88db11ae23d449180051e5e386c1ae83af1ac93cbe667842310be1a1485f85851322253c1938f2f1e9926a6667842310ae010c44c885f1352155264bc11d112526a644a8899174a333c21188951132217c68580431e9e26a47df8991064e329c85f8585192e0acc30088db124622fc47a8359019607a44a78e5f0f3235943248f569ecb108c19383f71fb20b6408e4f57973e218c5cb49a98846217c85f878910ae0d247718ba50aaa397c3cc8ba3173e1bdc4d48f539b522e6a7a7ce9125953d3678e89689e8718ec5e94f09999e108c42f867f1e113d065e2868117c530e655d8a7118713cde2928c009e631cf418c83bd04e93cbe32b85ef03963f6278ec2b3233a033a566c27703ba2b341fa4e9195fa14ea36ec8390db92bf645588a715fa342c667842306922e9485f885f1cbe1e643c4867f17462e7c1a086f71e3a0e7402987411d22310c392883511c207fc6de4f1d8692325c0f487250e822a626f8c07d02952bf6017880b0eb6333c2118cc89323264456d4a7d95be2b9c3208ac6946b22445834991932222ac57f49919a16108c1938df101960d641d78ac715b60e8c569805900aa01dc03c805700ea2644892835d03da07a41ce8a7f1596212457e8ae314fa28d44a78ccf217e217c6c3878915d21e64382867f15f625a418c8f1d15d6195c2f78921256d3c76060821501c208c41364df19e3a2bac02c805500ee01e402b8075132244941938f2f1be225a2797c6e315e53c7657e8ae3199e108c2fa8fa710bd26464248afd15c6342c6678423064e0f9c4c88aeb0bea42fc42f87890cfe085430e8f1581960d740f48f450e561bdc8014f099a163e824c8c9911be317a45734991999e42fc19389690dc22bf457187891e122bf4571899109f637c2784c3ad159626a46f8cadf0c7e2b9a57ecccf1be218043408aeb15fa00bc57f40cf8e0a033a431c4fb0c3e188c41c867f10c61ca2780cbef18323bee3428dec8af3314c2bc8583134a183a777c0431dd72f840218edf182e1a341484edf8d1a00ba76cc6db168e0eb460b4dc19b821a345e84c6382ba318a761c33524893ade23a939d0abe370a658ccb110253aae39191290f993a4e0778cd29d1f0cbc6d74c6d90760c8c6364e258d1a05747124e8981c2187a73cc47b020d2eb600f86ff19011e563ca8bac9ce70b140c480729beb33140af867b1bea319a738c96710dd398e4558e091ca73a9c36d4e3d82261e648f2885a9c5b2f2c72c8bc89c1322ac2b54d4d9a9a41a26f2c6f71bc9) (ReplayFast.packedGroup 6 0x305c04f8c7f01c62d8c0878041217e280c50c8a13109638541d78c0516521b8c8738daf09b618141e88bd081c71b6c60b838d013e038c0a5c6db13b2305a071cc3b18fd027e36d814b013e038c1c7867b0ace1dc419d921081c71b6c60b838d015a1b6c60b804710ae038c3e7855f0b2a2f8414f829081c702b404f814b00da0b1c15e844301c60f241b083b321921f9a1d9c08f03523f2c83e877106760eca1b0d14d24c60d842b38771011e0ece911934e81c70b0c2218e8324c606ec65c409f8296215c0568335076a0e3c90d809f01c60b1c221836a81c70ed419a80470f9e038c0378dab24c600548758f8d14bd0e3e36d8c17071b17d493f409f876a011c90d8677013e11ec22182c31cd1052e36d8c17008e2fec42b80ad172a2d8c21180410a9a280c5a3884b1b9e0e741d78b2903862f8431d863f17a22efc2fa8e5b009a486c08690431552027a056c6db182e29e4583814b0f12011c5fd80ad107620f419e8337068a2df495f8b630ace0e3433f86750cf6055c2078c7f0f0e304c3e8884b1e72323c5018a09059a15f46838d0b1c0e30143ce8dc914922354407438d8db6376460b40ad829602b441c86fd0dfe1dc43b9815f225a19ea056c14b008e2fec3c486db182e0e34149847508261074218885d16c6301450c86e31c2a33e45f08f7f0e16212c31f8dcf168e07a415980ad071e2efa1c6c14b071a33141d9847f1b8631942af867b1e72057a1d9c38d198a1b6c60b8477234a15941d98a170f0e0ffc2068c67228e27621d9c565198a052c443867d1e7611940af438d8296011c5fd86db182e0a541c68c870fa20ecc8d285c50b72301437184c508e62df466e8b471dde486c33c85df08020fdc0fe90bc898b052c23f83e108250ece23b8ece871b1dbc2b28d0f18d5052e0a583430dfe31747d88eb708ee15948d242a98aca0aa4743801482970ecc662838d1b660d140af814b1896319a232c56719ee171c4438eef0ce90ece219857a871b1bf42b380c1267e36ca187c3c91a6d0aa637e86ff02be20ec3be855f22ca1062056c6db182e0e748728b7d257e0ea43658b2881430c3c5fd80ad01421b8c36d8c17106e0aa45e884a70d1a258c50384db16c61c244e58a091436212c6e7885d075e10741d98b29071a01ca050c0a1056502b63cc80cc814320dc25380a1140e2eaa050c601061e1b6c60b8bfb0dc602845b1898507ee2f841c7884b08ca280c6838ceb01590e3e5b184a70db6305c1ce83af17562ca40e18e5b009a3a2c1c780eb04d60c4c039446583ea07b442b8bef0dc61b6c60b8a7915862c1c4258a031412282c667852112d231bc1a7832b10be3c0442e86830f321c1c6298d7f13ce22cc289850d098a0b7c2d440a1930a0aa45e884a708ca02840f48bfb106e0fdc29584db0e1a27146d7810f17564594301452b97c2129c41a86190c3e44cc739852b17560e361e181c31cb60e3482c452b8db64c7460b44a7906a33f2232c8351ada081c1fcc073226633ea1fbc6db16c6373c6d88a00876720dc41a841d08462e540ab8c66861f1d0c89a82b397a20aa636d91fc83971c8c39284fd03fe08242538072832b07fc104867082973ec4348412f8bea41f433a833b0abe281a08fc567068903364568c12808326a40678041015b4d7c6094041999e02b411f804112ee0332056c195199e108c187885f1a160d2477180ad023d010666784231d220c3c42f90bf0f1201044a78d0b064e0f9c11f80cd02de1a147ec8b9d03962e6454b8215173604bc1548b9e819b333c18790bf0846217c2c28041056600a44c8894f064e22fc78e890312d20ecc2338a97019a052c00389568767333c211885f0082253c4498d330396195c0a541959d220c3c5d3414b8082333c85f82b30846217c2c289910052236c49188d7121222fc481894f064e07e46c392b70166052c03e8195192d0c3e4568ccf217e108c42f8585008200a40678991064e2adc00280cd061e18044bb8f1d24aa25a2187c0cf17d22adc74883e7199e42fc211885f0b0a01041598789005226444a78d0b064e2f2c4d8816f1fb22f6c0e5812f17ea0854154cf1520a104be1598029129e333c6c38705256e25a449185ed0bd622f208fcfbf064e26440208029199e108c42f90bf0b0a3c744b485df0566342c1ac8609136203347848a9e815b010466790bf0566108c42f85850052033c4c8894f1a160c9c53f8669075a34cc1ac8fbf0f4e047c30480ac819b010466790bf0566108c42f8585005226447978ce8815b195c4d840419a160c9c211835d004e386c0678991129e333c85f885f0b0a05d40668703015a010445f87a7120623d409783af12d21d7c1fa83f9032a02a452d814a825f0c9c74880ad1322033c667842310be42fc2c28d0b06ba009c066870302ea010479b87a6823f333c85f8e91129e0c9c4b4812f0ebe224a020cd0b064e108c1ae8ccf10be1834685832708460d744a78ccf217e0aa41fc813d015a03343c4852b0196386c1ce834900820eb41d183af12d2042c370811f115a2d9a08fc9f90e7a0fdc392872303fe13d407380c9098222b458940419a160c9c211835d129e333c85f82a907f202a47da885f02ea386c4d48e91182e2f34231804101b623c44a4812f076501062958ccf217e1e240668e910f2e302437b8e03064e253c7da89a9182e)) (q (ReplayFast.packedGroup 6 0x2bec4258a03199e341c20b84131a5e20ec41e8323068a1e243d58c7f0f5a1e1c4b484c90ffe29cc303862115c502660d9805700b201d403b807900aa00c4892884b141231bc70380990136204c3cc8b0315e6015c02c807500ee01e402a8031224a0acc10c8d1303b500c6159815103662a5457d815500622bdc37b884b1412381c7f587d118ae1e02018ca9515f601d403b805700f2015402c8fe30566086404c809b0fa600c445b41558f122a5457d81b30132026c0aa42b395ce0acc31f8ade88ff185c31084fd09ea387c4a342b395e62b6c0d9809901360acc57d884b1412381c40887d711322c1a159c09715960acc18c847e898b1d0c105836b1076358419d447f87aa40f223bc41508cb054c039445f906a46340758d8882a3054456d438d857a022a132c1c3077a1d0c72d804d1d1642740868df300e606240c58a1d002a17542db8d7c82a32b9c0a880971596190c31d863f158e2b8c56f831d1b5a1d0c84e8d8882a3015c02c807500ee01e402a9125012e2b2c1de88ad15f62b9c321863b0c7e2b1c5718adf0386013472d8e8b01d6117c1328b0302a21a841c6445f8366026404d884b0f3232c2207c3b70e8625ca159c2b3158d0e3e1fb838e87fb1d0c62a43f7a18607f407a438f81da430c103918c83672b6c573839d012e2b2c321863b0c7e2b1c5718adf024201340e18e5b159e04ec1d180eb15a604340d9826502a20e348998aa90baa28821c6c0971596013472d81c3027603ac0d9861884cb02dc118826500e6316c18bcebb135909961898ef4836713dc2768073016e0c4c1188ef4825f039c2768d1a812f025c57f826503660eb41d383b1159e2b4c56d8ac715ce18ec31f812f15c62b7c5568c2a85d70cf48ac4265952a099403a807700ae01e402a80591fc6025c57f8afb0fae31cc7f542b38c862b9a14ec845066a434a143cafb160e225c56d4265960e226456d41db911a2c1a04bc097113a2c0a04bc07500ee015c03c805500b23f8c11f8857114e2bec0ed8acf012e22445838e6302260d9c577409795ce229c57d8adf00ea01dc02b807900aa01647f185110132025c04d8891160e1f5c7f5845f13de2bac4be802f12c6136c29841db914e2bec03a807700ae01e402a80591fc6026404d81db13de20443eb8a3483b70a7456f81db114e2bec1438aef00ea01dc02b807900aa01647f1891704ca2b4c42182b3078e215457380990136224480d8b0719122baa159ca7d053b229c57d828715de1cfc14e81e9056627bc48b826515a6210c51183c115b50ace57d80990136204c40887891ec2104214ec8a715f60a1c577873f069201d403b805700f2015402c8fe3047e026404d829d122e27bc40988110f1210443eb8b070086379214ec26511f22b4c1ce8a50850f01d403b805700f2015402c8fe30132026c0f9879919d62ad4409426580ea01dc02b807900aa01647f18099012e0e7c46941db95c618e457341b3875a0e9c567833515a50556658884a82a317dc580414b89da187a097c6430c762b8c0768ac681c721c4437819d015a038c61b8aeb14c62b9a071caa714c62a8a056c6bb0d6e2f4a050cfd50601027e36d8c17263e028437f8839013e3bac0608dbd056502860a5809f1dd602b45ca86db182e038c5b18041140604bc4258dcf073a0acc2fa8a5308f638345f08c050c7e02845df412f815a2e540718b630082280c36d8c17025e2f840568b9501c62d8c0208a030296027c77580c10db6305c6e7863f0982396c5df412f9dce212a071c14b013e3bac06080ad0db6305c0978c9f0abe038c4ec412f9dd6027c0978cc514a6052c1e480c1036646949ce855f22ea0dcc9d286c900e504be0a5809f1dd602b40fe80c1067604bc1438150825f1b6c60b86c5025e49fa0a8d0f31d8a46920a5c09f1dd603040568b9510ae1b6c60b8b470296304c1d98b63042a054414e877f0f02157c2b282651e92075c0aa8c4f248e076c5fd4265a2ea3314132429d81820cec36d88571826305c37b86ff17f60a7404489d8853b297c95e839d03b70ff40ed4151980a1b6c60b80ad172a2d1c1d98b631dd61f441c781510dc21bdc37f877719ba453495e8b7c82a3052c056809f1dd61b6c60b8b95168e0ecc5b18e9f050e200c17582f101820cec2fe855f22ea0a741658ec502a10a7636d8c17015a2e545a3814b18260ecc5b1809f1dd63a7c14385fd0abe45d440182eb05e20bdc71b8215180a03040f4829d062e2fec1e88150862f052c056809f1dd61b6c60b8b95168e0ecc5b18e9f050e200c175870304220e3493f429da2ea1b6c60b849115262fec03986e30f32070414e839d1b410a1e060833b0aca486c3608679107227d49318c9f25e909960d991a5050e05420d9d34f0d8a19da0aac77f0abe45d43c080c10e4a0f440eb815180e61b240aa826482972d1c775809f015a2e5436d8c1707662d8c18b814b0bea05442af914d03650546060833b0db6305c03991751502206c07787e71652054469086491e0e08420d9c0c106763f2c6908e55225e1e0c37b880114be12a43f3415180e645d40a881b3031d0c5e36d8c17015a2e545a383b316c6027c7758317071a052a1e8c6f713850ece0209028871b17d403880c122ea2a4c1b0c0890c390a7e19a904481c70cec503409f8db6305c6e0804717f61e240568b950db6) (ReplayFast.packedGroup 6 0x499c258807508ba21cc64c40759096280465a8a0312aa333c03a4151915a229408b8571013e00ec01c83490cfe1a7c425815101b101d603a927e82a30f9c4258a01196a280c4aa8ccf24fe01d415280f110dd01d60188a391bda216c03a8a551bd62f0c8a4816d0cb901d601880371bda18ec52c8bd317b64524847816d00ea0b6a08bd1750132027c01c88ad0796212c5018ccf01b23f6c08b8bc117a62f6c5ef908317a9045e31d872c81b3280465a8cbd052218ec2d38cdb1785027e0e1809f01b21b2c01d80391096280465a8c45022e05a400a85d50dbe05e40a88eeb1c7e2b440cd41798386027c36580d9115a22941e58fdb14d21cb20b4d1750322054419b8c6282a3212c5008a03266200c401b8c45196a253c32783cb065a49fc7858fab08c63b6c0a88c3e822f027c01d803903860364365927f006200dc1e59175022e0b344258a01188a32d4501894f0c9e4cc41968f0b1db6118c61f819b02a303ec677842f026a2364041863101d2240c4918daf00e607441508f7702970fd41fd816d1f51027e36589f707961b043628015115a070c35786cb007600e4424809f1096280c5008ccf196a3a8443787d1029610748ba843110ba43b40b482151cb9052e998811788ea271c17284b0813f21244568121168e027c93a8c13181a28246378d34807722945bd8039007637b420e86350133025c919403b838622945bd83cb0cfe00ec5b7868116d603b404b803d1bbe188c29c8d7c80771b2c31a40398076070c04c80392466316c8ba40d98bb21a3c36f403980720e9c31a409980720e9c01d8635007b070c07692330e2a110c0d689f3231a045c061403b80720e9c04b8634807300e404b8121165a00ec45688a50079025e19d883d01da052a01ec1211672046459a803d11322d1a01ec337165e0d242919061168a178c340803d1d4100ee19d83370242212445288ad168a2d0401d809700de1a3c2ad8178807700ec59d409789de025a01dc04300762d1a04bc83b042a1c8c0238eaa807304845968039089500f60188b45168228f45138a25132a333c4aa885f10b6260c32e865b056a05b443a8a3111ae252c0a388f312e2130c06c88dc8077044c59e403982420f2c07693cb24662cdc6b3836f165e10741629175168a0cb42d084f71672187c31185e9107203d433f85970b16081442f8c9f16763af450c4037955e2a8c04b8aa70bd200ec01c803d006e2aec0ed8637133a31bc39a889115861f5c4538ab680f31f1c6f04037812e2a9c2f48039007a1b3454f863f0c862a6c541809913a2275c63788ed141218dc3598ac3006e2aac3718079111a2afc667884b073a21744b4841d06960c8c7878a8a80f301e44468abe80f32aac3cc8895156d00de01b870309f601e404dc09b224d026601b803b007a34543998aab0dc213ec03c9126812f025c55f88a5152d025e04b81b3156d025e0e48abb00862b0c08986cd15562a7c80f8150806f00ec01e80371576025c55586e31a2a27446838099156e1d1454d8639153e09344608aa6849b00dc55d803d0076025c5558d1513ae23b401c85e90c6e076e359853a8133025c555803701322aea04bc03715761cfc54d8739156e00ec01c803d11221b6c3eb873513ae23b431c8a9f2036025a04cc8911586044c44e8abe812f2a9c2f486b30c6d00de01d8039007a212410a8aa70bd200dc5558d1513ae23b431b86b31586226454b40378c862a0c31d8a9f0c7e2a6c04b8a8b0e761d0c27d80370131025e424863f0c76190c54d8a9f1506025c0aa874f036722b454b415581da42ac1c7804d079e06e419d833513e604da04bc63b153e190c541863f15361d0c27d8037012d026604c874302a318fc54d4099956e21245438755075a13ec3218a83063a026439481459072026e37d86f91d11026601e8e4515663fb46ea409781da187c36e8623107a1ca44269132806f07a401b8a8b040a03b407a861e806f2a1c01d8037075a231a03cc83510722aac73a87230e4e01e407a8a9f0c7618f455d8a831122227445387111cc501e60f488350bbe2aac10281ff15162a1c02780791576288c04690d5073a2acc54789af0dd60c944a04079807600dc01e863b075a2a7c126831d12261f247228c95156e37545594077896e24fc4b584e90f22154a03ac0310d6e1ae44258a03199e41a466482b50d02178c4aa899311c630dc4b8896b00ea01740b9816d0c1e197c32284b70aa635ec2744075806223fc2f18955132615e202cc7e1221a12f40354057852a0a340ac814f0aba01ca02ac08f01220f646f140318062051457f4031856608640d9805700b201d403b807900aa212c5048c6f0062249404b8d8d15e5025e04c82868063026457d81b31096280462282b3043205445698adb00622b5c76d8897160d00c656d805700b201d403b807900aa00c489281b3056608647f191df0fa2054462b809915f6212c5008c4515a6025c565809b08ba128c1bc87c3064a10d45678e4d02fa41da04dcadb01322bec4518b0300ae016403a807700f20154018912503660acc10c8fe323be1f440a88c6b047a023c0498adb18ae026457d884b1406333c04d841d22ca10d45488ded0f5620e433f87830552293c575861919922b8a04dc05700b201d403b807900aa00c489281b3056608647f191df0fa205443718c570132))) (q (q (ReplayFast.packedGroup 6 0x7cc6604863821a0b022e8c04d0786174403990db09da0afc11884c118350afe13882bf04e5174627b85d10a89210e1e18e8a90831d244e4450b8fbe142a40dc81b1785207e3ee831a903718f45e9473f8406064a2b5c8a70ad61cfc2694807942235da046c6f7011a31323fec64117a516d619b8fba84530b94487822887170e2c27e8a06867f0eec106902b06d5045e19f81168a83106c17682f889a713ec2a085450b6a134c73a91268fcf004c19b829510310f4e1e987948fb71e2c5cf47c781ea1882023c0471e891eb637b891a8f4f07f450f479d866a30aa3cbc3cf1de11e560768d8b1e5a03d23c8c865200a1eda3bbc4f506891bd6311861f0d4e1bd407a413781da0f3c0269067228a04da1fbc83d07ed1dbe07683cf041625923a5c4fd0edd1b2e39e83b712e5194e3a592468ca320e440f80f48be7082c3a18f8a8b4b1cec7c542d981d6063a153c6ff0f0901662ca8721248d000e0e786eb0fae01641538da50006277c4ee8af913da3ef2153ca2714522be47038fbc839f1bac3eb85f310de289c5128af913ba1cbc2d28eac80b31f5c02c86531b4a000c4f089dd143627b442d89e31019000e16c86cb033a0b9448782a9130e0c6c3eb8ead08aa000c50c8a1b15f233e47038d8d1096203c1bb81cf048a08a2001c85d10b605dc15385770ca2080c00185508ca728945148ccf13ba381c42d8ead101a15dc025405985b21f5c4c5898f00b224c44378d091cfe194c5128245199e2774180885d054e1152365c2d90dd61f5c4388405221a34140358a27144a28a42bb85a515f2333c4ee8e071b1a217422a880f101a0a9c12285271eb9016637589750566067435e910d00b2145a16cc6eb0fae1ddc51490311faa0b6436582688eef1f5c7038c6f101e0b446c647738fae28245008e07196a1c1e7ea880e8823104438347718df21bec06f4739867a1ce400a476f8f761caa0f7c1ef085224b2187c1fd061d1d7e58e864317a91d760bb83fa8e73121c17c473398122d6c1d18b74824b049430f471595d2216a383ccbf18111c162fa84f504aa4742380c5f50d8219d42d9c5b30dbd1b7614a8f688d9b039c1628201040e0ee406f84c1100e0042365d0fb13d919a676e8b43127a2de22fec5f518cd0f6e4168a01188a0e9c01f853b1cee0b92007c837106a419c9e580ed1bfa003a0f5cb530bd22d520d9cd73178d05c64d58a19144e197432d8ea10bf9004e4558171173206cc0098b9c836719a40b8801310821b6c4218837106606cc22e896704ba2e6c44e8ba90aaa1b2c5a6863d1626229c7ac8ea721c2376c39f8e0903d610746638789009a0f6c7f88c57232d06ce44e88410db62e6c3598a4d174219a40098171147206cc4198ba90aaa1b2c5a68325114e2e947ac8ea721c2376c881873f1c1210ac21487890f3e1bbc37687230e4a077c1b784ef03fe0292365c66902e2210436d88371066229c75390391cc51a4645391068cd70dbc0ef466982e22e6c5cb8639173105c645381708cb3170c831417190821b6c4558171113a3a9a2cec6e3010d147641a9133200201ca0b8c59d1156004c42086db106605c43a081cb018a10444df8e7082e322ac5cd859d1156210400981b30db62e840b887d71ce2289c57c851d04422cc228ec51d0e6900c60188c388caf00c43d34631806247b2306c0310f29182601889d2806f00dc01887da89bf00c401b84de8c0b00dc0188d448c0700c401b892684ff00dc018827e804700c4011403f806e00c401f45fd806228c2290c031006e1482256c031095917ee01b8cd88bef00c446a45ef80621d722e3c0371e1916be018895a860700dc18143f1806200dc1f8413f806e00c409f45a9806e3d522d3c037006219622d0c0370062268225dc031006e12ea2c2c03700623b922bdc0370bdd15e6018895e8a9b00c47e14193806e064a29dc0370e0114ae0188e2e89d300c44de44c5806e3d8a25bc0371e49128e01b80311f6510be01880371dfd0fee01889b0821300dc018810887eb00dc45e400d806e00321bcc03711710dbe01b88b2863700dc0188c3685cb00dc01888e2856700c401b88de855300dc01888e8810700dc0188082854b00c445f42878062236a030c03100c1093601888d6840700c462941df806235fa0edc0311e3505ae01b80311a85004e0178841108620dc41a88331dbe41444b1816b23a2400c0ae81db0f12022c16482c7057a104c0098341115602e48f481e68027258c26d86db00260bcc2c7815f0bf613b479c86af08ea19aa0edc02f12c63b7c0b591d120a221dc45581df114e076a0efc17d106a0d046c482030171076e44e88411ca505ae44e88410db6229c0b588ab1d4d05ae4538edf106a486c017896320a2210436d88371066077c80d84fd03963d145068a111ce61e044018ff10bce014c0b541c9967a2cec0898b408367210c0bcc8ab16cd05a65fb906f181105467d8858b1759045e1cb89fb072503666e58b90816349a41c9409f8f0e16f470940978792131201ec33b007901d60188037129e0cb461f8ea108c63c2c7d5819b0b5e042404180b1015e248c4b48e4107f60a9c7bb4039913200e201ec0df06d900ee1728ad4807300ec01c81210386027c452811700e215c42ec88ad02a235f4357831f063601d404b803c80eb0f2c1a4884b1402036465a83e70862) (ReplayFast.packedGroup 6 0xa6e46d88bf17862e744058beb05362dbc1d48b1b053b03b41c7883d231a110c3cb429b91b622fc5e18b9d073a0cd41c78a070d3e23b418787a703fa08c41b5829d07161aac1f98491061a0a6a14ec8db066a22fc5e18b9d140e1a7c4768231053a2fbc1c488ad173923b607a8cd5066123a60fe836910ed12b681f82b30959238e3718a370c05236e46d8b5490c706dc43148db90162fac5ce83a316de0eb459c83af11b62c6a46fc70b06a6217246dcbd310162fac5f2863f176209944568be317d2044c46cc89917dd1d4e3a1820b109e31543a948d7820614aa460cd6f11aa2c6c9e5889711822f0a46ac80b17d6190c5e9457d90162fac4258a03199e29743eb885b191e15f43ae40d58e860352469c2e70825233637783789167202c5f58bef140232d462283251f5629ac5ce8be51406333c4bb8a0918de335c52e86450c8e22cc59c81ef0442040415988cd1252077c0128983202922ce500880b17d62fbc42b8c45064a191c58d81c30c8a2ec45f28a03199e25dc6858a5d047e0f5472d88ad1d1603ec5f480cb214e260c71e8f4706b6089445948c79016212c5f548c190162fac3228647176200e458d48bf90163d0c5f548bd980a010c5f248bb97c6010c5fd48b986863dea3a8cfc71ce61062393c3c90e4d1a5e3c287811d3e16fc71b43618df61d420d0c1ad0341039607a86190c3a13dc0728072866303d41b040c18d2e03041a28df4865f25a4198832e8eef0cec0a042df8eee31b208fc6e31a2a0b7c114402d8d0600b2060c697023e219c06045338682187430c80e101d613f437d8532916b333c4aa9084805b26ac50c802c9167291c12648a38c8e2f0a44bc1c3077210c423988ad056d220e50180cf09762d52393c20b18aa44ec393833b09de01446a7484f8ee247123a0c083125d1bd639d84fb0bb60f142a28209009d108666980eb0de90f1639d84fb0bb644cc1eb8c50873f03a43b88c58848f368c1c041cb84123e2a046c85711221b6c0e588a71d4e0f145cb88910db62e8445387bf0396215c7538c4300a6179c1a48705011a2e8c5d2880b048e148c96a424798de2be451484212665072e4538b6703962cc41cf8ba104420c9444886db0f7e0d2400988571d4e3d640298db90bce1174382880b0e82061437b884901ea206412a824709ea1a8c8998729051a09643c08e9f02c5212614a89f1024e2eb20e5cb67064a1efc44886db0692004c42b88a7174a3a9c89581cb11c22e8c3c687411016414438280cb14ad1d065d18f59174a2e841e6878d2666266c6ed8ce11449072e3a081850dee072a382c0130d1a258c2fa8705068243340af47bf8e022e621bdc0a706f51c461498ce6827306e408681388e031c044558d628e0322444e788ab0026229c3008e090e22220a179c6db10ae08ee4538ea6847308e411d82f305ea31aa36ec59f046d1a6e57c8420805700ac013860e8c2b31a4590432f93b636bc3b28767065e153c2a582790cd517f611886dc843b1f7c10e8db88ad7012c030898e878b22440098a23078a45a42b541458f9205122e0c64d002115ce2b487828a73075411b4537891231aa27fcc151812303c60086eb0fa631f224ac6f909921c8a19cc33921110ab64f78a1904d21e3c6fd8e5f055a1d72224ce4710bd10863c689df1432213a173c17f0ae90af606880d70cd509be1e584fe823f17d434b866502ae37fc08f85fc842717342fb415b81d60b9a01ac4490d422124446815b006a366c07586650f7e212c5018a011a0e32d410984db12c632345d88baf176e2efc74e8bb8842747dc31f8bb717663c7c5dc415b8d4221a201ac449111a1a843c488a5114200d44b186191072177c41a807b01ea056c24a821301da09bc5fd8c0d16c61b944258f7f14062d1c4b4804d064a043c5be8da704620f0c04a426f84de10847a88d0884df148c3008ba51096280c5008d0713ba32d482780ad0d6628145f390370ae63a8a109c6431b3a2c6c5948d6902cb1acc684415b8c86225c3db40358f12112426d80350f6e03ac3af884b1406341c8738fa4806b13b42ca861509b6228445287890892223424a869b0f962b2407082c3058e0af41098035200621247c3884b140628046838cb523ee36140ad88a303ce039c7388d59140900d607086a110ae212407b834502ca00d41ec85c10e0204ac10a8542842713b426d88a1114a223435085370baa14e436a8e210cea084c07b834502c9084e4248f871096280c5008d07196a36140ad826f1c39056e0ad8b57042608c402948a38dc21c2421083808d371d7c6ce8f1f0c272f643218b208893032c34d841d0312184c6428d89089a112421f8da91c1e3e6c5a9461399a622342fa807b0ed61854450884b0c2628045aa8b63196a379a34dc6a10d36228c03d88690c86334c075864b07ae2c2a451c6a1109222ca34dc6a110921a6c45188b3990a18646cd88b50e3621a2451c83900f6185439488a50c86334c44bc0eb16251a6e44686a110921a6c41e807b01ea1dac43488a10c86075c66980eb02fa2c345948419000a2c4234dc6a1190a18646cd871f1169184e37a80cb1072184c394886903d21074736884a801b20b4194832b0e1a003434d414589f605147014865875a2192443c8390c390b9e1ea82e690ef03d430e47f3847a315c3f9878090eb212c63a870e90cb)) (q (ReplayFast.packedGroup 6 0x2d6455808d05e62d340178c430026229c455800f0db60eec1e98d29016a061419f91330ce23cb4550841f043212463599114883f107c5ed433f867a01c419f441f805e0f4c1dd833d0026206408b8bd717b2077420f91eb02210616017833d002606143f388190d2e1242179c8ab05e51b760468b4c805f004c01787fd0fda22443b890c10e021f8c5cc83c105d6338c36e84c10dfa28cc45480c50e591b76009877121821c045cc83c119c60bac01787fd0fda1f8c76586dc8ffb2244017877121821c0436d8deb001e004c3fe880b16a229bc570480b805e003c3f1877121821b6c3808deb0ffa2f045e48b35114e2f2c74e8a271c2a2be47008f411c12114a3fec7010db6229c71647ed8bfe3f423f1c771114e310c860870113751dc642b905c8e43036c1ae4719864a021a335c5e71721153e36d8c168a97153c2a5866a8a571a9c07240e381c6312223fcff10f0a1e046f185bf07b10dee310847f09fa1c8461341098dfe42da056c52b065602b2055c0ab06f501d6677832d00ea001c08446fb8d561c647ad45c18df620cc3b884c1077217023e3c6f919e51e9e26d90e68f2b0cac1bc45178e621cd437685168b430b7430240fd81fa1682383c469210d0846218833706e20db41e482108afb0a5471145798f6e219c8ae449593e2299c0d4847782fe006a232c7d11d69105e5008cb5141231bc20b4369a05613f4394820506d21f1a20bc7d71372144469e83f38e6a1bbc114438987721e5218fc06f01d6188c53d8500801f003c5ce42f7a266039607a90a901c9072e3a181ca85cf03d4854833085c30a4c37b8c8a81c729ec07040d3867a0f6402bc2e70835003e456889900ae003c2e2831f100502b62f68968801f23644568be9015a0bdc4528bed001e0b843cc87a10f3e2f8c1c487a701a6038c1f9916517ca003c4568be910162fac02b87d1015a2d5452e8d05109634246f6819d141228042158e0718de32d410181df1256105c5b7846903260acc40881010442028220bc8ad10162fac0568b55001e212c5048c6f033a070c02b87d114ba0dd41df82b70af22f4c13282dd22aa1cd21f9c0e305ee22945f682e101a6070c0568b55115a2fa4007878d17ce1e645f183890f4e21ac03782ad17860fcc5018ccf10be10744598b6f077e12ac15b89370aea4602156c07100de44cc20b86de81c70bdc4528bed05c2034c0e180ad115a2fa43cc8be30f1a2f9c37b83890f3e1e8452e867f01c618041fd86df0682059c1568071082f161c6c48fb101e90ab65428c8081c722945f682e100ae22b45f487d10f422f0c34483f3140232d4438886f033a038a069c80b17d602b45aa88ad17d2003c3c68be70f322f8c37b83890f4e1e7c3d08a5d16360ab4232841d22ca105c451860109fa0fec39481e91aae034a20bc00f101637b45f542ad96362f8c37b8057015a11dc15689f1226603d4146933f082e16fc52787ec88ef202c5f591650d3e228a232c80b17d602b44568be9001e1e345f3879917c60e243d38b1b1146202c5f580ad16aa355c37b89f101ea119424a84f519020d141468476892b1ca431081e901963f1c1ad83230829119607a806f09fa188484f8fc7017610521f9c8a50ffa2fb21c4c00f17d2202c5f58a5d170e220c42542f78f120e24170c8ad17d2015c3e880ad16aa003c4058beb1bb2212c5018a091402333c7038cb51e8e2174215857c85bf0bdc0d785c500290ab640d8b1a84c7067416e895084c31f8c3758a371c221b9c63481bb833a181202bc3f307120ab40568b5514ba22fc44c8bef0ffa280c4418ccf1a162e1c63581bb1e8e015a0ddc00f02ce10ac42f885d12ee05d43c4879917860d7c5f180f505be07a437b8d3b0e5231ec6ba4057917e0ab40568b5514ba1ff45018a091402220c6678e07196a31145c38c6b0e0e1e243cc8be30dee1dfc3c082931182038c42f841d00ae10541a284950ac630b400a87290376096413182610961015e149828d00ae00542ac8ed708c9038e52e879f03be26d4101880b17d60fec07180811ee60b82071c31b0fba038a460c293051a202c5f5819114d600545b785591dae11942404707999e217442d8fc50afb202c5f5800f14ba21bc438857d0e0e23022bec00f0d0e15f45f248bf917e2362460c2030326323a45fcbe70f1a202c5f5800317c91ff600788c6855b02b415688db07110ab64058beb11322fbc22e88ad055a2fa23d3c45d10160ab45f5451d88ea343a067c0cf1aa90ab66828be4815b02b41f9429b8f46080a056cbe5071222645f7880b17d6003c52e884b022634143eb8a03140233e45f18d09199e32d40ce851d16de0cd43d38b87015a12b45e1829b081e0e2c5d882ad17cd1e9e1c484311ade0a7c44b829b0de303cc255451d90162fac44c8bef0712003c4258a01196a044c5f18f2911822e1a1c4c8a517d90a6e1da83351da6003c4058beb05363c3c14f836b16360e24932865301ea02245f187fd176213b430c867f18660fce4568be887131a7c1da83351da6003c4058beb11da07540eb820517c6212c50186f117ce045c187c69f00e220d428e86190b120a9a14dc3b50536235458d429b888644cc8ba81c301da377c31184f70139003e42b880b17d60e7446d88bf17862e7414d8b3907620e9c58d8b6f01da1e540078d5b066a0a7c1628ae51c69) (ReplayFast.packedGroup 6 0x63608d81798d8e3e420a9c489067a010c3f18013182a122419e80430126034c142815319ca02fc2ba818102f1054e02184890126034c1768dbf050a046c7c8833d108a38d40c6845b07720d940a9418d8026046c02184890126034c1428f91182a06240c68153098205e61a0926682a73a540098c1511f6499a08dc489067a05e40a9819502360be20cac0430aea01b40bf8e39145905e60ac8489067a2114021817b03ba05e41cd417b882611dc20d4179867a010c244841f1b7e056414482f1002a04441df83b9025205ae062877103c6006c68841598912010c048808f02b206b40d280d31f221ce405181e52396205440b872482b3122419e88450736054c7c890350352424a0a9c013108a0cf42448395073a0e6c10c8c1518161f446018fed24ad054626d90a0819306640b540c18d8e222205ac219067d02368108b26808f10740f48ec2802722ac009402f84822ee200bc043001d004e00987bf20b9004e4538b9b20ba215c44886db002602d4017808d016a224436d905d002e179c0098c43225605e412e8d3111c2011c0078cdb144e28944a18afd18c22c32023c01720a21a344b18195008e400a05ac0b5172e030444886db1736005c2f38a9907a6478a05ac0b50183417442b88911ca5023682e88571122023488340b5a0ba0d9c36e4017802e4174455808c802f005c82e88ab169a215c44886db0026229c017c8311d4d005e4558ba11736224436d8017005e05e45988221016a124400740b5a0ba1c044558b9910ae224436d87050475028e0eb82b8805f4174380802f0eb5027e2618378805f027c01780f514ce17d44f8817f0036067c0648495113a1b7c45580a3205616442c38fb08147299c4f8817f0ce100be051809f00263f3c0608151068a09546eb80b902b21de43fd8413016a22748998433110200ba05ac0131f9e03040a880b51bad0306009809f014603040a8c0131d2e22ac82e83370db903162e285b90dbd03061a28dc71bad02f62cb90008147028c05e83451076027c635828d01ea03043bf8c2d0aba2ac403940c1817a0d1406284c7013e31ac07a80c10c3103160518775017a0d1441d8f0509b213b444e88a70dad02f6009809f18d6028c14680f51d2e206469d80bd082a0304198861901ca36d444e88ab024d0306051828d226502f60518013013e31ac07a8e97051a054c05c80731bfa004c04f8c6b10323a5c05ac0b9110d028e04f8c6b0026028c05a8e970172106a05ac0b5013e31ac07a883b068a1e1c2648618816b028c04f8a73016a01cc05e82c90f6e104c860833711561b7205ecc6b1a5e1e048158f3d22ca20ec37e80b9147d028e05e80a3016b165c2c587828147027c05e8a7318d603d4051889f22ca104c697834518fe02d205ec09f18d621da051c09f18d603d400980730146375c686825b016b2a9430f40a3813e01cc440883b0dee457c448802e813f005c00980a3081610340d38e97013e057c05c881902a602f40608887016a222c3db86a90b5615ca05ac017017a02d405e801701461034009840b1d2e027c07a815f0172054c0d380c1103234ec200848b018a1e0c89e8073058e0dc401740c58ad2293c2c58620817b004c051840b013e20643708e9702be003c07a8d3b0172100422e801702f2227c23c929111521b6c88387191429027e00980a308163a5c2068fcf0dfe17d46af806f190202f444f809f102a03146f4409f80263f3c05e85f50146357c205851d030205ec37f8e97081a321c04f85b2817b028c20680131f9e17d42058e970dfe069c00b80c11c2602d644885aa8147004c05180b5017a3f3c37f82951b9a05445d68109250a388c28e8b09024e226c4014151817a373425080bd01460a5437f801f002e22442d58e130182205474f40c9852a17c40a840bd913a004c05e8e9708121bf445580f508ba005c86080c90f0e1e143e880c10f12205404881a3035e123436d84050cfe186427684f1231d03268608013017a3a5c45580b501461174264856309161b6c68d867f0a8e003c0468b5303d61acc4828cda817b227444888ab002603d412a80b5005f00bc86040b580260cdc74b80b508624a446e680bd139902d6051889d0026117400b80b5107203d43f38dcd083a40ac21d8c9b0fa2468c06081a3091a1b6c4388a25199e03240a88fb10b0e1b7a064cd1f218102d600983371d2e005c7e78f191186273406481ab016a03040f0828d07fe08aa0f0ce4d0f0644f481540c18ff6257205ac77d1c9a40ac2c585890c41028e00b8013008617d47128fcf016a126c05182ef1c9a40ac2af8f3e816b17d428e8cf10aca1a548a3867d22ca0a3416f8419107642ea051c0130bea3f3c06090c100861a3433d856704aa00be0468690802f00bc05a80170d1a1b0a00bc0b5005e0cf444e801707760f041e380a307ba078465291471d51078605a889d067a00bc00985f5107e005c1e083c70776028c1ee8ecb073607840af84cd0c3d028e00b83bb016a0f1c0178e25090a00540518fc720a1028e3468f16802f02d444e802f0026028c00b88550e8a416a051c02f016a0cf400985f5107e004c4b180a310a91f8e17c8575046b01b40bf82348ee3063422d4671a1a2212205ac891016911668e581ad1f21107e0ee8057095d02d605a905c867f1bfc45c42f39b464cca0c2d02b08b1))))) (q (q (q (ReplayFast.packedGroup 6 0x499c0cf439b8de606521c3d34702490d9e331817a86c74afc2a7434fa786054a085c10b035d0bd631d81ac85d313bc4724215851e3b8c5a683af162608cc026839d0b9e0cc436a80e71d0a4dba021c28f1dc62d345d282ed173608cc1ce8215067a2dfc1748bab0086003c247888d0b9e17a41c88ba90d5e03ec4d489990c6d0ba60738b9b05ea13b498b4215851e3b8c5a683af16262e941768b9b046601345d0839d06622eac7ac821507220e4c41988350c762e6406a8ea7012a1a8464e861901d613b41fc93850981085622e82e91c7609cc10a8743001e16745cf4331908a462217ad36f01aa346c3508ea685db0bb42848b9b17422e8c6ea8c6f14522744771828f04660b341ce82f500862114007848f072617a41918f6e85eb2e845d186eb169a0a3c1ba833085db2e845d186eb059a2d341d78b131dc60a3c1ba839d17360bd46ea89d118de28a41768331975644346348e51033a1894776860485eb0a3c7718b4d075e2c4c5cd8ba3059a2e84526823f06ea0e741768bab0c5239fc28986270c52266c195832905e30fd448842ed8466024c0268043108a123c7e48391072613049b7883b107a13b44d6856c85bf19e4007401380263bf215cc0130e650a3e009927c84ef004c33440d980260362018c0130061096e0098aec84ab004c2724241802624d211dc0131c5108560098214846f004c939423580263a92115c0131ded07ae009928883cb004c96441e38026374a0f0c01307c5075e00988ae835f004c5a141ad802629c20d3c013181106960098b788347004c607419f802630520cac013177506360098bdc82f7004c5e6417980262d7a0b5c013164905a6009884682c3004c3aa415380263002094c0130e9904960098bf68237004c3a740d38f4e1862063ca550c762962044c0f501120cc42c9861e8183004c77c8ba6817f004c6cd405780ae122419e88450086030404780bf073605841768413083632dc0bf8162817f004c44c8ba70026030402180930912034c1788f910da20bb46df80bf0772317c97c40bf8026030405f88450086024c24480d305e23e4444c86d105da36fc19e80c720820f0c51f861d25f1031e0098845067a030405f883f00ae3c0c02180930912034c44a926f11320bb46df839d051e09dc007880907ca100c42584cd173e2e6c5018181024a36842f489691d820d3c0c640bf80ae010c049848901a6225444c82ed1b7e0e74147800f01ea02fa060c013067a12240bc8415083a031c021811b108a04a40f2883f02a609dc20f8057018230545fb83a5168605ac42e87d114323e4470a816914ee0e1a060c33d00861224063811b083e36fc0bc8415083a211409481e5107e09dc02b80c107723a547c887d102f617fa060c013067a010c24480c70236107c6df8179082a12a41ce88450252079441f815304ee075c1f2810d1b1e06540604179867a010c24480c70236107c6df839d108a04a40f2883f02a609dc0eb81a50aea363c037817d10f605e40cac01300ae1f443fa926f25960606781884b140627743b38b3f17e63dfc5ad41538086060468881530ae9060624488451c1a0f0c74a8f910fa20cf4021812904ee015c20e85ff02d605ee03d83210ebe190c8ad8b2082d7004c60a8c0922b62fda0a9c489108a38341e18e951f220cf4021841f1ae204a40f281d7034a1a740c080c51b1d046e17c815311a5031e02b8489067a2114021839b018e08c417c88950c5a32dc11a8162818f211419e84890736010c11b81dd02f6106c44a862c817f49bc5d48b9902b21a046ec405789120cf44228057073602fc2578a2d05da08dc0098057067a1224422839b017e12bc51682ed1cf6028c1ca907507861cac08884fb1b3502fe19e8489108a015c1cd80bf03ba0bb420382f8817f004c021833d0912211444a841b0c5a05ec0bf81630172031c05f82c90f9a1654890841d00ae0e541ce811b0c420654422833d0912015c2548394817f004c02b8895067a122442280bf20ea106c0bf841d072a0e741cd811b008618b43aa817b02c608dc06382f51f2212a43688f8502d502fe009833d0912106c0bf884500ae0e5405f83b70786382c22d81110396366a088c01325f102fe0098895067a122420d817f083a211402b8395073a0e6c08d8043022218b40bd81631c6e02fc05c8f9109521b443928887032b06345d3416b831a0562088c489067a010c048809302f608da05fc363100d015e244833d008602fc02b8412817f22540098845067a010c244811102a60bc417680bf082a38d420e8dbf1f220a1413b811b0da205ac8ca83c3147e3a5447d92f882d7004c1ce804302d613041a084ff031b212c5018ccf0aaa217a0b5c013011e44741f2833125f102fe08880430aea060405f813d067a12240a982ed1b7e0e741788f910d5e003c435889906822bd40ac884b140625542aa865c82b3004c5d3415385f20a6403685748223122419e804302520a3c0884129a3d605ea088c89508b20cf40218489083e36fc09483b9022104a636388991f220a2419e80430912107c6df8153021a04a40b5801482a722543638f912396044208dc489067a010c0ac811b1f22054c0bd828f0d8d054e244833d108a054c1cd854100260cf4244884502a60e6c0ac8c1500860634176841302fe058c06380b917be18fc5de8ff724cd) (q (ReplayFast.packedGroup 6 0x83e44c828e819f01340e1813b019e0c4c452887f0e8637cc2a182710a8a01cc0ff84c701b9033e1398743114a21fa04dc8ad051d014e067808d0136072c45284b91096280465a8053181a251453181d988b2008c7c240538396212c5008cb5141231bc0ec80530f1a0c820eccbff0f1a300a067c08d0136013c27d861307ba072c4258a01196a28246378e070dd6033c39785090a7e1724406805398262d04029826083970d241d6810a819f1f842eb409b869213ec04d88a5072a188a04dc4fb114a0e547c2883901ea245485c8729011a2844037806d041e07643a881ea811b36b46428dad1f0a1d0c6d69127019e026c1ca8253019e026c1ca85d1011a033c04d83950cfe44cc7cf81ca872b19fc0d381a3033e153c0c68e590d661162129c39d06c21be46d68ff7016e02e441d88330dc21d0c269867f019e026c2e8939f072e0e5410c823304a611747c587890be239ec20c83bb13a2289412583dd0bae1cc21ddcccf012a216c5b040cf8e8636b427d85f3184a20ec3558621109a448204dc0170ba20f142e2809b0776171c06785e917b22f6c25c884b140633846ec45c78ba20f72067c3bb01360f142e885c51b5a17d42e38057019e173c76340cf980e033c5c645f5864a3b1c30945c79d7e171a1ddc3c50ba2171400b8dad034e15bc0a9818d0dd617a41dd8057034a0c9487b90f0877706342f48153034e1bac2e885cf1e6a08d204dc3c50ba2171400b85e70bd217d40d3815302d61bac1d0809b00ae0eec63882348beb0f141d79399163e2c8459180570dd61e341dd8c71217d179e0c683af163117463a1804d09a5026e3a18dad09f6069404d93988b9f0c9c70792d70cd5171e87b8dd88b8b005c0cf8bdf1816300c59385e9075e3b1c192832716f6015c5c945c39b5a008c0ca8217842e298a2e0c19f114a05622dfc1610e4516ee0af84a08b73419c05f45b38c8205aa2d2ce8f0b8d167622d847700e5165e32c85428b2718e40bd430781e6395c183458b82ba122c20a883d0941161e31c818c8b0722b40ac457f8c7206522bac3a102d5133e2678fdc8ae71abc250456f82b222b420188a5033d15b632081948ad30db41b8820b03c1159e12288108acb08843e245638e7a082c6a086fb0e55158672b83388abf151c254455b8df220fa06fc1630036037a051ce4d1d62028a1d5c3ab02d5150630e80230aaa150430c455589524a2c00745419e6638849db84a08a3715ec12641db83b61cc227fcba50fb62e8a25cc4b917b5137e05f84d987124c0a25ccbd90f1a2f7a061c11701860e5a201c1a70f1a068a1e2c899169905161e2831d02890f1637a83c50f7a16921edcf8524090cbe501832f14010c8e3a1872a860b1a042f188b485db1c8c3948743142104e608283da812b0d241d783bb00822c9a021c80f0afe2042010cb9b051e3b8c5a683af1626010c1ce863f172e1d2402680210bb6418c2e1851b1d7612e41e085d122664412021cb9b1b522d341d78b131dc60a3c1ce809500862e6c0268139002a0c8c26d840305da13ec1e042ed97422e945cf84df060a2eac17684e509090c165d08ba5173e137c36383050fa21fe426c44df8dc616fc2de84df09ca2eac7c8888d16fe2ea419387991365139668c8db71bc1137e00b841f022a13668398ba28807136c5d08ba50bbe17a41e0801708b2121427d8bab173e3d646a3878b0952107c5d143238baa14fc2a285c30a3616ec75d8743060a177c2f483c108b21862182cba1173e1b8c5d282ed17563e444468b7f17523abc3cc8a13217d0bb65d08b9f174a34646378a291bc20f0410ac02308b212a204ac28f169a0ebc589839d1dc6013409c8ba1174a14245cd830506460f044d6862709b214fc47285d5002a08cc1768215012a2eac75386a10c32100c3118839270a45c226ccba1078213ec5cf86e309b62d341d78b131dc6013428489ad17362e9431484d921ce27144e58cb514363abc5bf84df175236bc1a5885c89bf1a844468f3d175621a46d28de11746008c3c844d997421b8c5d28b4d0f121e645d486a1111a21a45d58f3d1eb21b4c5bf4323851e3b8c5d08b4d075e2c4c5d2839d009a04e4284830505d20f0400f84ed1d0a03d42ea801504660cc45d58cbb1d4d0c165cd832301ce0ba45cf86e3078204bc350867f08b22ea42f48c3481430284182400186520002266c6fd1aa50ade23982b686f71dac1bd40038f1a000a1fec6f907f90a8e03682a28993193c367401b8c9e006a0b1c64f02c5130e3278568895f193c2b7400f8cf6003a254c675001d128633b800e82bf057c007449b8ac2003a24ac695001d124634c800e82af055c007415d82ba003a247c55b001d122e362800e890b1b0400744778d26003a22dc68f001d1166346800e883f1594007440d8ace003a205c55f001d1026662800e804717d400740018002008a10ec46904390efe4f284de856f0efc15b4407820a235a1dec3bd1551031e06381ac86f7185c1bd42bd804e0af20a6c0e7029902c642280b080ef160c03b440381ea3a2202acd1d00a910061dc884086a301c41a843fd867617021a1c3430bf90ede1db83fc87b30cf41ec43ff876e27f21fac74321390c2623a830887cb0f3c3a943e38ebe04921eecfa502a50f4e31a81a487a31ecc1e843c790a606321e0d36f02b10eee713866a874b) (ReplayFast.packedGroup 6 0x333c703902310bd0686847886f0d721adc0d040af839a0a5c335878d0f421e7c19281ad08ba1474438906b0b36289c5128a290856250c57c89551c0e09340308811130e17dc168837f02a6088c6e2857b06f2154c057865e846b0c4c219828d0e2d084e37b81c303561474104843320b108260e1859d03f6102c8b2806700e507ee9ce8fb1002a102424584a88357107c1518fb105d106860e687a10f3e020c18d892f04060c042158449102104ee04086be81bb1f7c40f409b819e0e8c1e2809b01ba09dc0cb828f027606ac03981a102b603ac1cd863f226631220d5c1ab04260ae20d5c1a104ee04ec06a84fd073644cc646413b84ee033c1d183c5027610740098197051e0e7418983f504120e6c1658213057207ec146864506ce1f1c07081c309620bbc24e81ab2301084e06783a3078a2d8c04d882116b2000c12f8b60827704ec06783a3078a2d8c14788ad1ecd04ee04d81a104be09dc06783a3078a2d840cb828f073a070c109813b07360f5c8834213878a2d8c89983130cfe44cc661906b1696117421984b0837b392450985c9196a275436f41a192da0d9a009c28f115a004a0cbc0cf273e15d40bc41918fbe0c0209ace2b02a5004e1478899026a004c14788a5046d059e6838ccf11bd04d600980cf07460f1406ec25f220d019e0ab8dcd031e102406e840d001d004e14788ad019e004c1d1806705720a3c41088a5078a2d8c1e98b6080cf019c1b38013273e084c13b828f073a1ea43d88e450f6606f40ad80eb0bba44cc1dd81a10269053e20484a080cf0f1c31d801384261c0c0678277051e0e740bc8325074205ac107836300ce0c643dc87c90f761ea40cf81bd06420ae40b3816b035a1e2411f80130a3a19ac0208423217e393c4738a250a1e28640cb827904fa09ec4388cef12720acc18d876311de241c47581f9098a02cc3904013837a0c643c484b1083a21745098cb5002621c2033c25f033e083c0d18363019e05e41d0816b04261e2413b828f073a070c0338015061a06445128235096211740a74235873a0a3c3c4817904be083c0cf80cf074205ac0e1821300ce005413b830d032228940d18363046a10443354235841e097c1b18789033e17c41ce828f02f2033c1d0816b0386084c033801504ee0c340c88a25034610d48b28e450b220b6415c4191999e010442e866b083a11d4258414f898e21c2033c0cf02f20e840b5828f0386097c0cf820f03460d8c19282130f1209dc11f8191088e053c20e885d1432284c4a18cb5046a1ec4722916502fe19ac23188e710e640fc7948cef0d5e0b940d8890f01f6019c1bf4235841e097c1b18789033e053c20e885d142632d416485f1019e05e41d0816b051e070c0d182b90f9a36942c88e8c829f0a3c13b80cf042605e41d0816b041e0d8c0d1825f033e111c0e18789073a41640a78e4500e60ae4890859105b2289466782350b1641a41b0817a85b33a346d2414f851e033c0bc8213041e0d8c0d1825f033e111c3c4814f144a06342638c3f14c619ac23b858a829f033c0bc83a102d60a3c0e18ccf0082216c335867f029e162c16c906906cd131e3eb8152888f14743358041144a1046794815284bf22941474213851e22641b1809b0122033c147839d04264e7c1d18821038622945b0825f0776391415c83d380062d621ddc06d01d64634859813484bf0e74147827704264e7c0e1836704be0ae472283bb009a1d0c2ea8e8b0b6e39ba12fc367019e084c1d1828f114a2d849cf81c306c6026c41087572172097c1e9939f04ee0a3c1fa83bb8c8a0e6a109c3630136033c13b828f073a068c0bc8325074205ac0e1821319a639140cf82b90822054c1b0836704be0eec1e9c0732242174c36f43bb8dd61e24038831306421014774806b0cfe1a042ef855e86c3054c722841119a6067c0e181a30f120e546c480bd06260d8438d83210c3219fc20243958b8606321b0c153038601c4189867306420d8410c86af1cfd095e359825684bf1abc24282578d023962109c28f019e05e41d0816b0386026c0d1836301221e2413b839d00de01b410988a50f9a067c0c6808505f6097c12b81530fae3c84407842313d619ac65a833f1bc20ba203cc6b30bd2144403c4213851e22941ce828f019e01bc0bc83a102d6070c1b1832102ce026c0d181ad0f1209dc11f819f04261d0c0ca81530fae21c45138a2514522be46678e071e8e203c40685cd0bee089c39a85110319084e1ce828f019e01bc0bc83a102d6070c1b1832102ce06b40498277047e06342238153032a1f5c2888871144e28945148af9199e381c39a8f47101e2034113821286c3070c0a987d710e23df4202432188ba118c25891650cd50ba62ce8409057f107c139c4850951094e8b2823d09fa03d40ff8728847b10cc21a8d888317149c39a40cf819e0e6c0d2813b8c7e0f1a067c1a5273e0a3c067889916f9033e435818b013609dc147839d114a01340e1813b1ad6033c55e874305d209c40ff80b6819f09dc026839d051e070c1e381a5019e176409d8535057e01cc075863b06cd062e13b828f073a070c04d88a5031608f455e836107a5062e0268252819f4e7c04d8277009a0a3c0e1839d041e0d8c067818b04a7023c042418b809a35ac0e18d49009a070c09d8d7d0316229411e8abd06c242ba067c0cf16e5))) (q (q (ReplayFast.packedGroup 6 0x312407a86b31b4506267e381dd031210fc48a852a83bb19946e6806d0a55067e65a81c5017e1a8406180230c3232742768fc7001e128420f86af091600540cf8eb91755067e0cf83451d61071606181c524f6280465a826b263d071635080230c3232747e38276837b1734647419f8d42067c79e40c3844e387c35481590186094c7a940c3911a06f419a82271c3e1aa4227844d017e13dc1fc84a7038a23b431188391d2e22843da83650186077434b42798882304a13acc1319b62f6a0dec88d04f2089c21e825d089e11340ac81bd04ea02fc1fc807b175609f667a8cda84eb387c354843d0046102c2aa827484f7008c2a04279844e02fc0e2ce1f0d52113c22684f707f217644768023003e219c2cc84af0b7a02440e28c5a84eb1aa406d42278d42089c33280ef10d21e247e08159037a3274311857909b609ce0f48875173d089e113827304e909de0078f33094109d6350827505ce18743118ed509ee22846cf40f7851203dc02a801a84eb1dac6424273837a00d40ac4271891a058a113c6a1044d09ae5d18b9b1d3a2e9212fc49b04e5089e434825f017e03b456482270c45097e749837a84a703b42754227899610da107ce97139a0dc20dec25300e205640de8335073a1a84113843d041e356c0768389071e2b240f48ae51892221c311883500460e4c26d85890b2a13dc64f845d111a3c0c5cf870d03ca443c4e2420f844e1a840ac89a711d2094c0378071073a06f40ac89a7022e0fe411388a11b120144094820f04e208cc52142278d42094c0ac81bd066a0e743ce836b044e269a129c159037a0cd41ce8e1f0f3a0db41b580ef00e6081c4d3422783fa23b2107c051025209d208bc83501ea0fdc1188116839b23b403941bd818206f41fb8ac8837b1d1c0ac41a19c2a33e4475870b069a212a0cfc02301b63f1c00784a10b1246b206dc0230c3902ae05580da805f2ed45d9802f21cd065e5cf84ff0e1105263e580730d4e18740c48868826b107c254412584d609b43a4805081ab20ec37f86fd15e1033e41e8c2901e903162058784815f082c692838a81371a044ff408582ae01f43e1815e80270a3c456801280fb103437e877e80b7010488540138136004c107854e8093035404640138136097c43582370136004c15c825f033e068c0cb82770092033c147839d011a0d9c3a183f5009a05e40d6818d04ae17840e18df30b3a3a2c042807302a6426c0c485ef0b1619aa009c09b0026016c03e818c80b7026c12f886b046d004e04d825f10d608dc02d825f0092026c0098197019e09dc14787430dee1f041b38703033e068c2918179035a0e740a987d7052e19ac05782131bc20632057c325144e289457c8ccf1e8e25dc4c1885f03be09341aa897512e202bc25f882b096e089439b40af932a23ac880860e813f178c6e288dc80b7026c12f886b031a016c11b807d8092065c04d825f033e068c0bc81ad0026033c13b828f073a03540a983670bc21a042f782130cd5016e024819704ee01341ce828f03860214048809b04be067c0d181790026033c02d8799024a1d0c0a990630fae1724057405b8136097c0cf81a3098e376a024c25f041e026c0d18363098e016c33f8197051e070c1b1809b033e06540d18179034201242148f470f4206f2024c67f032e0a3c0e183630136067c0678179064a06b40098277047e0e740248a27144a28a44a180411c0e19ac03e8227101a20442b7879f05f617dc37b8213046a11a4168868106fe05ec07d834104a6117c8c084b11bae03842be851c80fb026c0cf817906c6012451280410cd628a470389dd144e250c33f8197051e070c00980cf04ee0e742e485cb0b9a04d40e6868102f60d0436f834500fa15bc37b823504a6117c4648dd7099203d4062810880fb1abc0d682a5120609340208955064a08fc40785f700fa11a4168837f031a03ec2f48103010e46040a480e10cc2071c04f41cd813606b40308987033e033c0bc83250026065c13b823f051e0e7410983fb057215bc7a582690aa217dc1678768826b08fc2158685039a04d2024c67f032e0a3c0e1809b033e05e400980cf04ee0e74847886f10e230fc357846b0cd637dc357845d04f206b408c823f044e012213cc67f038615c4343868322ca05ec82c845f04ab0d0401190cd0b75089e21586851c920736109856e809317dc27482031022233c18d89ef00921adc4be85310c160fea0d0c09b046d062e847886f032621c209ac85d1c96284c65a908f10e20284235874080b70d8c04d819f032a068c0678179064a06b413b823f0342172c2e68135070e1e6442d84051432286c234846b1c2a24e470380830566203c497830100b60a8421482ab0c120d7426d8255019611f209ac09b03460d8c09a85cd0b96067c0678179064a06b40c5886f1cb2096c5138a25085210ac57c895502a609340308e671b8a261c2bd8d5c8317026c0d18363026a17342e580cf02f2067c0d686b902a607340c589d118de333c5148f47160a423c39f8870839b0ddc113840520d60c6c3d0842b040504d62e5809b019e05e40cf82970cd6065c147801304ee0e7410982b90ade37ec72c8405143211a42358af9026a25420d0c09b019e05e40cf8363032e0a3c0d1801304ee0e74057c2970cd6070c0d6823f039a15bc3cc8125042602bc0d08a251452) (ReplayFast.packedGroup 6 0x2b666784e30dc628dc5178603085e39aa054c02f16c22ea40178c030dc6212c5008cb51832282463790a3140629d45ef88ad182203c468c8d051a1206740564005837600140548bab1096280c6838c05168e07cc67580cc815300bc0198601000a06043ab81bb1096280c6838ccf1a1634b410d80a902262d045008997196a28246378a150dc628dc6838d2d03a6008c22c81f30b6102a64658bff167a1e6461981f31eda03741fd81df186202a40ba421b9096280c6838d2d1402265c65a8a0918de00cc4568ba10dc628dc5988d0703e632bc26d8b9b03a61164011861883a71b8c2f4896906560a8a0ddc02f220e22b45a64181800a00cc300818115d23c0c4258f7f140628f42908b3e83032ba45b18b5916b62cac779884b23be34240c08a031402087c10d8d07199e277465a90e7141e2174641887107d209fa002c02f18061b8c60c8b4516c2212c5048a0118de32d48518a3703a6304400280f11a0a33740dd8d0883231e7c3418dd8815325fc4258a031a0e27945008cb51412335c4aa81f31efe092426e882b105a16a405482b282eb212c5018ccf1e8e2c145048e071a0e30c43cc8c3313ca1a0c1438203049a24bc4c689710096390c668881303e606420a5c859134903760ba817706bd017e0bb8799055620b437286e90336037447f891f12b22604345805f050210b4231814b1e1507c661987991096280c667885d02ee30c425d86830b5e212c5048cd71c0e280c68382b105fe1c3c40982510a5a07c2155c1770e16061c15883fa806700bc1458033046e22640ac40dd863603742d18cd08367178c0f14033805e0a2c0198b51178a2f3c5e58799173206cc3968f7f002e2cd40328b83064e42fc50c822711d502a6432855301521ae4330403385562e7c14582ab0066005c01082890d0230cc5d24033805e00ca155c899055502060408fd500850aae017828b14d1035e215868901ae3f9a000c643000217ea151c4b52146333c4658a2f008225543598b0519b6077c301858506de12f487f42a188563e746f6403582ae31fc01a4297915a0082145c8ad07810a2601783a484fb00bc562427b8dd6403c2a5876484ef18fc5da4275824204420eec1dd16d509b65da8b691e522e02135c0fb0432231209ac1350942057400a410b8fee042a017c8a5005d089e2f18e8083cf15bc51d81a683c73714466896883bb2f1c59a92530d5a33720e2c2f514b1065e20093028313057424584a08037006c5334149879a3a62096c5d909f204b207bc19d0b41010e02180f6825b102c2cc40ad8c5e02b2017c02f078104ae0ab807281ef15ac40840eb84160582073c91d03bd038e1948794815b12d405640c3801212f42c240858816003c01ac08502ba3952017c88d11420564061802f004601ec0738baa805f05640618035005e038c350861909da32740978bab01ee03ac07083f9025619943db86ff0516377434b81e6825700bc3508619006a321406180e309b62eac13d826b144e3854781819681ef030c07b8b9b01cf1acc07340f7993a030c7e386a109421abc073ce99144e33e4010884a81c71a8430c84ed09ee3274642812f1e7a21a4071822701d603840e2814904ea03dc16382c30baa121425486df099e04b409585431e4e046a071c61909da13dc0c48fc7038900be0ac8035018600bc0718839106a20f401180f500f602fc07381e503ba289c67c8f23078608c40ff83970726079c086849905de0052073c0bf01c601ec01780350186078c7918a01196a039c0f241e381ea20f441a8839078608c40ff83930c22163c44784210e3609b2073c0230d660bcc07a40e3805e00d435080bf06823274299861901ce0384075871b0e3e1c4c0f18d8903ce0aec434402f84ee00ba06dc63f177d00be05f86a10186327430c80eb09b6402c06d8555005e1edc3328e3308a20aec07140db8d4202fc30c900b09b6327406d802f0f2229ec150402f83ca251413e8a271c2a47dc31f802e84fb298c5cd40db8d4202fc30c80352016030c151800f0d5e121413a8f3d10ce13c406d81e5128a0084684427590d20e341ec41dd8d663a620d8c4870361067e13a8cdb1a0a2f5a03acb631bce2d4a01ac88d114205645d58075033e030c00986a1006a07741448d3104ba0a5c011827d00f50a5e3508c9d019603ac29e86648513030c0098227004603d403d86b319ea368a113ccfb0f2242920eec0c3169900d606180130d420a5c0618013006a0a240114035818601d400986a1193a33ec79e803480eb228403a815881c7402c6da878480eb1a840cf81dd00ea038c13b80c30d423f04698841d002632740658f9b093d038e3d786f71f82089c79e80f50c2213f40ff85be80eb2eac0618013109628046228cb5140607740cf81190d42038c12e8eb910e21abc1518cdb0d722db403a8b848547008c80684a881c71a8418f8a7b0cca1edc79e80db01c61acc6d180f501c23272071c6a10cca3cf403d80e3052a0c3c7e740db8816036c150cfb101c107760cf86a103ba0794061801304ee089c14bc27b051333d413542779b5201ea113c6190a6613f438d90a483bb030c009884b140232d45d586a104d6008c30c900b09521abc412419f9142067c0ac41c59e7a0d140a48cad10d1067e5d580c324f628040cf8cb5038a02fc35081dd04ba11820eec1890c3a)) (q (ReplayFast.packedGroup 6 0x28046858041188a32a45c58b2f170a04646988b6504424d1401f80c9214d04661ba8899023104be000825f1096280c0208b850c7e2e0431d804905f1048e3158d82823f0d3c13283dc8233212c5018a091402333c68580411c0e31bc65a8f4719522e145ca89b90fae341468486bd0c0a3f5416e87310e6a20b428882a1008504363eb8d051a121ae42368add043e02043b685290e6902de3eb908f0315021e0c482bf0029019e1f382cd05c2181465140258386005c0118459047a21e415b81692199006e1ea81c304261ecc722859d086a019a005c25f1b3a097c00588991825002e08c825f17fe2d7400581cb109628046228cb5141231bc66b837107ce2d040008261180e006c5bb822103de1c1c535810105ca0c0c468824f2762009200dc1c308e60adc5ed8549086a459431f8e450d3e0ab45dc834102460c5a005c89904be0e640098b5d075e2c8c1cb803317b618fc5dc815b0386210c4318e5b009a2ffc5fa86e314da304c00585e9010e3e0c23980a912d20d341a5801a815317a435980fb1332289431b82f30a1202dc4d681630901006e019860104be341c6678a2f25420034259801b0981021e2f486b30dc60c9c369808711d61fa42518a19217e2c14054400b84be304c5ae8399075e2c8c0e18013072e00cc5ed863f1772210c065815b10c601341d1839d001611cc08686af18b6459482c812a821b0e64009847304be2d741d78b23072e00cc5ed863f17721164097802310c62ffc5fa86e30c02047c0528a27144a2be408640a588b2008c99982f310de0afc05287d10a060052086c25f17b61b8c5368b5d0a4225a46038627057e345c08680150fa2141c3ac411f806611640118e5b01f601340e1801304be20bc08f8999144a18dc9998509057e26b41de812a823f0d3401984590046341c297870c8017097c6098bb917fe2fd437180330c022d7418f82f5064e01044e88a25103a428c1cd82e512e2047c00581ed06ba24ec4e5870b1fc21c3208fc459004608fc5ff811f0452142413c89ad057e0ef4039439b8d7a119c439439984be00041cc8bdb0a9218fc2e88bb887332c8c655864900922ee21cbc265071b4ec45dc437b850e0934485837a871721147fe8056870f0a1c1268203121603fc1bdc1f90f260de207fc2251cce0df407f803686ef05847304371971e0ecc5a0418b840617dc0c58810825704ac24042978fee0eac0bc425f8b060a5c12f436d8df2155425080b70b7a11ec83643678f52395441443658846360217cc2f916a10d8e6a6886e84fb09f414d43618c9209221afc58702f50d564258dd91bda2824500842718de32d43f5860c851718fc12441b98c920a8a0d8c3250ac904362cf8015091606e408681b084bf0a2c4568159115a097c0a28f528687092431f8952850b4594039828507b10be614d8041170503de3738c6901ee363212fc89500020d0c0ac40a58dfa0292119c33d031208cc118801505f2097c0af434588e637421a1c001115a08da194ccb5132e26e428c40958b4e4234159402f805e0252190c02f09710c7e017849680af00bc02b4313805e3e62078c02f01e1018e017806284b700bc12d430f805e37e2186c02f15c10c060178a1485ff00bc25242f5805e199a177c02f104506d601781b4824f00bc09342d9805e2af2168c02f220d0b3e017872c80d300bc0344237805e08da164c02f24dd0b1e017931a858700bc60e42c1805e4bda15dc02f14e9075e01781d6857300bc60542b1805e2dea155c02f16c10a8e0178b26853700bc5e74281805e304213fc02f180509460178c18849300bc5de421b805e115a0f9c02f0f9d074e0178bf8837700bc5a24175805e2e4a09acc691cfe289416b90fa81531e9414d400180022e7c44c800116ae02a40198b9f005e2fc45fa8bfb070a2fe44258a01196a21bc357800317e6341422e8a0300822e245ea8de10046037622c8215026a1034205829301b902a600088ad173d02960708886810b12543d58084800b18cc65940018066180400083c5000a0294054884b1406341c69681bb02ea2e920ddc0a9030300bc5d440a991320002052c8950001001644c8ba0800300bc0198601000a02a40c091071096280c6838d2d014a05d46098001090505d6371884b1406333c4658d070f3230cc5158ceb10ba061c0f681770a361d72000c0a50c02212c5018a01132e32d45048c6f02ea008c22c800081bb0d141cc4001805e212c5018041092e341c69685210226301c6858ccf142a00042158a491bda217455e80dd0f1207a46ce863f0686070c6fc82c10982103437e825f03f500064258a03145e1b8c66788cb1402265c65a8a0918de342c47181df049a00044b490ff0a26038a0bac02f0dc628dc6838d2d03a63caa052c02f0c02212c5018d071a5a14840208497199e232c5008cb51412381c11f8bff180a2ff43cc8c33090621740bb817507f60aac31885710dc2334440987d101422a24494840d083e16a428e8c6b014905d65ff8c050c0242040ba4181815200cc45687e51096280c6838d2d1756212c5008cb5140618040c0802308b22d34020852116fe2e8c0c480350942003c3578485081a21cc00a83450e2106064258a01196a282463786e3146e280c4cb8b4d03a62e6a066c7a510ba0ac438540ad9096280465a8a0918de280c05684271df5) (ReplayFast.packedGroup 6 0x1ae42f38b8504ca1fac5d782b3125202ac293808081570abc0508810805f072c020802f04ca22c2053c86b075a004c1ba825f014d01fe00383af0396004c00b80ab165201fc13281e480ff005c0558007002601fc0e583af16522f84239800b073a097c01988bb00461164371879902ce27b431f8bbf02b602dc2eb8233101e0bac17d84a722ca041a05bc4590046021c15f90e5094e0a12055c007002601fc1d781cb00160e740018113015602dc239825f0c7e18ec032802308b2012411e8341176e12ac4f8815e816f179c00d8bd88157097c00b8033163a0c045f9802308b2070c043830921ca18fc09584a7176501fe00b8007075e0eb40e5800b00260dd403f8b95021e29e402089d117c218ec31f8bd101ba22ec3718799217e286450d8e1511d616b467586270bd617b40f682f11a2901fe00b8007075a072c005801306ea097c00187d7014e02ac05b86bd0d7618a406189d1144a1cd4397887105ba01fa061c1cb00260104017826512dd02de3eb825f10de18ec51282f9008201244b740ab8396004c12f85e7170a2f640e1826500822ebc512864510de2f04357802308b2085436f82bf08161772053c7d7200e0c0402089d1144a21bc3f5839b137218a4040c7350e5e01fe0e88228800f097c00383c51096280465a8075000e2d6400583c516c6341412f8f671a120674425800316b62904064800116a61aec0138b49007e18fc5958b4f003600a60248110804f1bdc5008cb508ba0f9c1ba833d00ce18143b987890051001e003802700c322646024027804e001c5eb86b31a12009c0038bd70d6621ac2f48a6501920f9c005825f0fbe1f744258a031402333c4aa8cb5132e06447a38b05033e01847f1819912f643fc31f80c30651009e0038bd701920004005825f002e22f40138b7302d20c94150807f10962cf450081ef043a32d44dc8e3f1fc61e7c31d80a71bb22f1c4a2867f00463e141bb407f80160004003802716e60c9415088bd17ae032412f807f1a121af435d8081014e3f8c3d08429153a0d3c1ee80cb13d1029e000879f0c762f1c01184591f0a06f45da4081a11e11a45138943024501fe45e894500360f7201bc40d1e09009e00388bd0192005c5eb83e70002002c12f8375067a11cc013884b141228047038cb51a1226e443886bd0c0a0b4c166880f04d21e245fe86f7005306ac9c980150816057424040278fa2251463582e10dee10246458087051a1672003c0c907ce0004381800b1096280c5048a01199e342c4aa8c6f196a31147a3808103222c1405b810d004e077c126803712fe02ac2f4850d01c6078c763896900fe029c003853b11321b62003c007004e093407182a511ea0a1c485820312c22cb40fc863b06f6040c0148d2a814f001c013824d01c60a9447a82871216080c4b083e70e0608fc0fc863b06f60d6c03280a70c7e00a45b485d1161d03765df85d1165102ae1f380b7022900a6055893308e1009e01380291a56291201bc0810192002c000870307ce02dc08a810d1096280c6678b0503223d1c5008c45040600dc06e889916fa2d1c082887c81bb002c4258a030192000444c80dc822b22645f0410d80021c0c1f380b71096280c6678b0503223d1c5008997141231bc703895506ea0cf4239889917c229e42f4820303be09344b0891d12fe04345a381150a1a403c07183791d8e0a0c03f846f02861ac418d82fd043e0b8a0a1c5e914f218fc09785150c861cd431b826b165104be18d82fd008501fe2f4807f0d6a050c7e641158fa2045401b8c6b0dee1ad4645863f060a0a345df82f717a104364258a03199e2c147a381910002226453c824d040617a45048c6f1a161c0c11f80dd0a1a038c0f1800706f62ca406dc26501b5037612f87d1022a00dc37b86b50c7e0c145df804900c902de4258a03199e2c140c88f47140232d45048c6f19ae381c4aa8d0b00061f5c6828de1186221bc0ce8a590406077c143824d12c20c6c47e897f1216423c3b9822305ba04342bd873103f220b4376835706b6154c0a54081802e02045f081c5000102060c5800b1096280465a8a031a1603241f3800104be000c3eb8d0510de1174357808106ea0c9465380dd089600fc05b8bc081bb008c22c80dd1f0a4902040c3e7049e112c0638a01196a1f5c437819d141231bc5018ccf010225dc1508bc1105a0cac728850d03b502065008cb50fae21bc0ce8a03199e3d1c5048c6f1c0e020409d820317821e7c72887730c0902063eb886f033a2584097846d05ba4874040424f804a008c22c8f85017d062e00b800b000203240c5821397c207161488017004611647c281e4831708fc4258a03199e3d1c5008cb51412381c68587d71a0a071419287071492329c0c5879f13063764318880c838b280465a87d710de000c11f8a03199e0f9c1098065038a04ec31d812e8427280465a87d710de0674357845d141231bc011845901ba3e145ec8bb7104e0b7420b4133864a0e1a05bcd050fae34240ce884b1406333c7a38a01196a28246378e071a16260c4bb8213064a11a46538951026602da109ca45025e04ee7a3898312ee080a097c19d12c226dc09d846c81930004005825f019229041e28b5916c62d2c4258f671a0a12ec5018a011a12119c6678cb516a61aec2568b510233008c22c83da8193002c097884b1406)))) (q (q (q (ReplayFast.packedGroup 6 0x289450c86870d7a1aec04a8f4703bd013600381a504ca044200dc523000e05e412f81a30a9e00a40bd80310cd606342f081530fae08dc0d685c1003606bc0178043034a0c94110821d01ae36ec6dc86ef08d601344f78a19144e3fbc09d89b9025d01364a18af9214e101c39a4043a2ca04ac1468344805f116c021401d84be001c0d18153035e05e42a7802902f600c4335818d0fae06b42e08a27144a24e457c8ccf201e14347a3897713060af412680e306b218f420e816b03860ada00dc01b005e1674021916500e607040ab818f1b9a3b2400e80bb1d62021a021c7b1025900c60c68153035a17041938041084628941cd903f137212b450c893904760d6437686ef01a200c2019c5c10d02153c437825b144a10744aa8c77095500a6003854f04be08dc0bc818d006600fc0d7802502d600a4029856c8053001c0b5856d000e05ac019815304be08dc2a781a302f207646f086b3144e28944a18ccf005206c40d24029800e097c11b84fb0dee153c0d181530fae11cc014867f1f0a188c07a8fc714cd009612f80070346054c0d7818d0fae05e40d685c1004a37842f486b3144e289457c8ccf12aa27747a38b05008a06540218403034e1494195827a808b37845138af90fae144403c873501f6086411088c50349010e37b831d09f6391417687851c2e1ca42a3851d0cc204f45338258807f001c0c6803304be08dc0d18179009206542d98153031a153c3eb803f034a05a41928043034e1bac1ca87ef08b2433443c40438a221f5c00d802f1bc201e48998a2701f60d0457c918101c21cd40ff80b4807f1f5c2e08473007e069c1ca8e2b047a2be408389ef0c3500fe239833d07aa1bdc017845f018500ce2a7825f0346054c3eb823702f217040f5866b047e0124020805b032a274451285111a7a0e6c81f89b907e500be3d982348053001c2e0825b10b610743c482ed0689009e2338e6a801708845018a01007e25a462287d902720df2003c8990052001c01781bb04be0a0413f82ab00160a8c1d7884b140232d45048c6f00020aec07882511a1221c40ce80330562254c6f089b9004d00ce6228cb5075e0c941108045020203f48534029800e00bc12f8028804f09441f38a01196a2824637828104fe0dd401380f7057100be12f80070556002c15183af000209f40248360801b190c4a9400b913200bc1f3825f000e0a04155800b0396212c5008cb5141231bc00081bb04fe0aec07882511a1221c40ce89530d6626e401f80f7001a0ac2017c25f000e002c014c8990581002e44c800b0052097c003828104fe0aac15d80f104a2254c01780130562212c6828d09064a28240ce84690d761acc63782e5003614347338379057217b4763402f800e254c017800a801b009c15c400b800e254c145800704be0a0401982ab0002254c014889901e2094400581d307aa09fc15d815b001a274451282ef0c5221ba006c5230dc6004c019860104be341c4b4834d0e160b243cd80b7001a144c2724029800e00a444c82508053001c0ba802912a6097c140827f005e004c1638d04805f09941454029800e254c44c827f03a61b8c155832704be0a04078825100163284776862913a23462005c1d304fe189c3128760800f00a40308029000e004c5ac81cb023e00a4003801316b2072c1d78b1f17ae0e74005825f00662fc43cc802f008609dc239860117ae070c5ac8a6504be396c026884302b6218c0548ccf0a4221745fe841d13e212ac0b180e0808711cc19e81c306ea008c22c8043010e0afc872859f061220cc04582088087008c22c818907ce1e643008bd714ca2ff44a2852113da289440789b9014a092c7ea86bd0c0900be005802917e21e640038b59075e2c7c00981cb17ae070c1d68b8b05fe0c9c020920113da289450c8a130c7e26e481f839b1c2a24e44a6834f0566020c172831b1cb6210c494898b124625e407d80cb06ba07d40f680a11026203c02587d500ba4adc08e83bf0166224c004886d065100a600380130016097c01783c505a22d8c0018b5b0dee00a419e847316a6190c31f863b161a2d3c5a881c3008613ec18e81d9056e39148b2823d05da316c26a841b03521322021cb53078a097c1688265240900a601783c504be0b440058b6300062d6c37b8f671482001c5a58b5300522cac085890d008601d435985e9144e289431f8af9199e25545a7850d201e406427d831d1c8a1ca403f8683027e311c330407f8a9a19740a3836e80870f1412f811905a100a65a9801304be18fc5a78265005100be00580070026072c1d7807f005e22645f085e90086029c5fd40438dc61e640d08a1910ba0d2c1a98d96805f001c009802f075e072c005839d0086020412f8b190c7e00a458a4081800611cc19e81c304ca02ac31f8bb725fe1bdc06188350101030e70688188157070c0018bd9260601ec69d8081847a416422f40438016001c0e583af00fe00bc08987d7002611cc12f803301f206d45308a630d6617a431f8a27144a28a41878d4b199e381c72d804d1e8e2c1407d86370a1214544d6804322ca0bec083402f800e0ebc0e58013005e020444c80a79652036c5f04081801600bc03f825f010217a444c8b95021e2fec371879906c9020644c8300805f01fc00383ad0396002c00983750fae029c01789d113da28944378de1045a) (ReplayFast.packedGroup 6 0x18a46ca40158002176c39d86f70f5200bc42883d10e4a13bc03982050d921024174814d002a0b541b340338016212c5048a0118de32d41c08ba30dd636343738a3704c5004e00080050046076422c85b88017002c1288013115a03c468486b312a5003600682a28027002c0098288804b000401791750ca6491c14f847702fa08140a740138002002c002802303b2116412490670371002e0028013172a0094456927f00663014609884b14f200645a3804516fa0cb45f085e9001501160008335076a3b4c01f865280673014609884b140627746678f11181a175c42d885d08aa3ab437583ed0caa30ba012c01304260012009c013115a00cc022884b1402009465a8463033d011601988ad00260014022884b018e12ec2a4404580020ed419a8ed30ca601c401f894509be0fe40b2807a807f000427e80710dee1ec4020865107f100ce4568013000a01140b48033260600fc000401b88b601bc00d403383b200dc4a2884b141228046378cb500664c9c61f826d16e634fc5ba4045800222b400283b5008a014c037806d088a11dc2fc829f1c0a1ffc364884b0812280465a805b80b610342aa405b8ae64cca029c001000a004c45680450ca615c422d80531096280c5048a01199e381c63780c700b6006e37b801b08160184722939280c302442428dab05bd016e65a8945264e114c999824b2032308c217863b064241fa029c5d9005e116c0228cf526661abc6be8110809b00041058322808b00040ec84de808300046bc80eb0e5100de000845900461bdc74d82bf0eee147c01b403f80720442012ca4509762dda00dc0710dee3914205912e803300041e4820b12ca03bc72280ae802700145c2884b13122e145c58a01196a004c6f088b1028a2e3a009c1d9116100160028181002600145d54013800a2e7c0028ba1000a1b8c4258a03141228046838ccf18de32d469680cd00264cc45cd839b11c6308c5cc4013800200144258a01196a1b8c5048c6f1406341c66780cd1a5a004c056802317360e6c47184271bda19fc8338d9080272dfc002c005051200144a982511096280465a801314c622b40784013800200144a9802308b2419c32182a2800b00640028bf117f62e245b884631a0a006a002c007003200946028a7917c22e545be86e3065a212c31d8a0314022a345e88d07199e253c4b48c45168e03342ef85ed0bd217ac00282250bf60de4483892103ee324c8378ceb0f122ba43d18c130026077c20e885f02de4ada012c019004a011401f4025800200640128bd70c862c7c01c834e804b00944258a031a0e34b40568040804b0004011845920ce3e94000802308b2419c00c81690dc6212c5018a091402341c667894f145e31bc65a8d2d019a28dc026802515d23a6c02380330736180c213885f02de3904587864916d100ce0198b6c809b000483392d8808f0b9c000401980322f544d18019008e2fec5f88bd50d6634244568384808f000400c802308b2419c1f140198082011c6028bd720760134532884b09760062026c0010c0229944258a031a0e333c27188ad17fe30cc3cc885d083a1d74761858126a1011e00080451096280c6838ccf115a304c3cc8ceb008e2172022c041022601144568548808b00044258a031a0e34b405681130046116483388ad1b390106456831e8067118c1968cb5188a00cc750403f80022f1c279864700722c7a019cfab19de066c4a840259096280c68386e3199e03345008dd910ba439c213875d09c2077c30385a48043000410381fd2266073200ecc330f3219fc069401b915a2fd200cc8ad17fd004e00083c901aa004c41b8d27140e102c64f401380020f2406a8319107e3a6c19d87f3081a327c1378124800f0d24000c00702b2001c00c828f00021c0c00983c5002e097c0c08ba1174a29345b3884b064a064450182a11326333c7a3824d12e2006c5cc830d03661914068809e8037004c1e280070302097c5d28019051e2e844258a03199e3d1c5008c45141231bc6858b67064a0a8400b8dc5032229340008703173617a431f800b172e2cc409985d11625006600c800702b100660038013078a008400081811096280c0208b7f07820cf400380570912211400b8e97071603d429b89f114ce1fe4093817f09860062009c00704be075a003c899000e006c0098297035e00fc088401384be001c2a7803302a6006c00981a30b82070c0128195031a01340d781eb008a0adc20e9165003a100c0d38f6b10b901360038025032a063401f8592804b070c003815304be068c2a787d70066006c00985c104ca06bc0f582b7031a009420e916502f617942ec800702a6097c0d1854f0fae00cc00d85c108b600bc36f8403034e1abc72582451cfd00ce003825f113208da018c4331cf9006e44c801a805303d443c401b84be001c2a781a302f206b42e0823702a61f5c014817b031a1784018866b0036378412b86b30d0228940d3836304b6255437b87890f3e1e84215865b0066077c2a381a512fe4e4c192859b1b8a154a00dc007005205ec0c6801b0afd007622d86f70f62102c0d581fa8037001c0bc825f0346153c014817b006206340a987d7046e170400d8403034e014c0d2804d003a06bc4dc886f10e203dc35e860515f20bf44f781e680a7054c375818d0bc206b42e0832501ae149411d90f11336)) (q (ReplayFast.packedGroup 6 0x11e42da880100760dcc25880e9036e037a010c001115a004400293cb112e00e40108d01004e1a04322803d18662eca013c00714aa2cd45e88bc5004e07c2010c0010022001444b88ad2796008402dc001000a0044456889700720282010ca5517a22f140138bcb16d6212c6198799140628245008d07199e253c7038cb5188a2174003908f00bd004644c8001000a4f2c0328121115a0282007d3cb2605001600280210015001601083c1000a0084034874700b6004400740698002016c1f2876f00424ac202dc0210782000402d800500421d1c19a800f073a03b46ad879d14be0804572831304360cc4058818300ea1b1c337405b8042016c958800101da0fdc1c78069231a187430f833b187a1e5a034c001004206045748ba301da0fdc8c6861d0c3e1e5c33f84db083a218450c8e151d462e7a02dc02107820554000404d87f202fa010c899001f003c01081d6801f003c026811080970004204865322ea01b423b829f0ffe016c364403d96660e9c5b4402786222cd2007c001001e00e40269302801f003c0268288801f0134007927e8037176400d845b26661abc6be400f80020084007806907fa024c048804d2606176427c85230ae201c4002839d2662340c001888500361ec4394866d012a01fc31d8b3714b2009c5128ccf1992107473c803d00763edc04140278fae1fac1168027095a0b941548a19143625e44c78af91c0e145c025856680ff089c3eb857114aa2cd45e08a630d66289c5128af9199e2554286900f203204fc03f86610cfe3c4a04ac559193d024e02680210a91024600083350ca601b4540405180a20252034c04d00420c0431d82ce809b00040078005073a01340278ed1066a3b4c034865309be01be000869f0bb226b402383411d7608141f08ec280d3003c002804d012a0084028c06901f20ec40e4404d801e00141ce804d013a00040e18dde809b0004019809919da110c00a400f80420014028809f01224c0c000820b073a00e43a18097199601bc70288f701261c9c8ba86f90dee471427c85d90172251402687890b1a17c400783630d5e0f82048c001013e0144010800501220b3c09080a18c8a0c3c5df409f80a20084002809f01220124325409f853a0002028c00100a209d498140518002014467f9175088a0084002839d00920102028c021013e018c0288647059d014600080050042027c19a839d022e3b4c50380710d3e0fe4094805107fe23b204fc001066a04841c7930281230b641d480628083000432681170d5613f405e804080df0ac41d482a280d306ec1d882a280430014456802104ba0f040008181175603043a3838f07ee1dbc076833b20ce463430f867f0f2e136c20e8c3d20d62e8c6c98a4a804322b4002839d0042269c1e08001066a03b43ce8d5b0712297c16182c5062607548c6807300ea20d401181bf0bb60e4c36f806f1c6100864568181004204440008197004322b45d08001000a0e743658117066a0e3c05f83e30122027c01087490bb60fe433f836b00d20c5420e81251052217c10c87d12161027e0008117066a0e3c05f809105ce0fe40108231062a049204acb4707622ca2049cb6b07522c5a014c00101da0ce401440919ada0002045c0010ca2155c48c40838aba1e0a040cd9d0f320f8a03ec561000101e6000840903fa23da037c093011e132200ac0012266094c0394005800a005444c8180802b01bc00a83c0803f212c5018ccf061a41ea00ac06f1ea6007c00a806f000a005c27d80791096280c667808300fa02045d04083800219fc89985571bdd020600084fb1f0a188c2ef865101de1e247228dd917461a1452687d30dd60cba03ec01f00664b6203cc01500de2e9200fc01500de001400b884b140628245008d07199e31bc6228d2d20f619fc3418685003e01e45cf807d174a1e645b3808120322c4c1968203049a2e8407f86e30af630ba040cb8b16222e041ef864109b61a9203ec00101da36a46244079803e0054037884b1406333c83d867f017e01d600080ed0f3a419c31182c30996140200fc005002e0054037884b1406333c83d86850d0619fc6838d2d008e071c00f8b9f174a2dfc80c824d17422d9c2bd86e3065a30ba00fc01500de212c5018ccf20f619fc002801f1b3a2c4c5d0884b1406341c321807b003a2f5200fc001008e007c19d8d5b0f3a419c09b82530d9a0ee440081d5083a07cc0588e2300c101be44c800480c3124c425405399be0002008c845002100ce00084fb01da3fdc31180f50ca217c419c401180020ee419a8d5b0f3a03b41028313002203d431084f5098100b68e48000802b2254002400b9b222e6a002c00b000a0602009c73d006500160058bab000a004c0058b7f149a2e9425d884a800b002c5d5800b1742004c005802d000a0052019c001041619341cf8110802b2dfc5268ba3061a0d52002c005028a0052016c8050026002c00287030eae00cc5bf8a4d17320c342f18ded1bb2212c21284271406280467c8657196a00b411680270fd6051c1f781b305c900ce00287a90dee380c00ac00b1ea5004e00581d7002649fc0098d03006600540b480130016001402987d10485014e00087a90dee01f43bf833b107e1024102866d0e4a1cec97d40158026340c00980050066005498140339096280465a8a0918de002c0198ba30702) (ReplayFast.packedGroup 6 0x2e845d18003174900460078c21115a2e6400888ad109628246378009001e0014018803b03c200d4023931d02d2212c5008cb5001200141c086af0d6644cc12a404797ae2b64098403b80120514081403580e200f404a4031805a1cf4086874b0f9201dc05440118012001407e80630022002437b87a91c06040a013c00500aa003c37880da803f00140418011003b00140268055001e034403f8473095614e47658390802305a402d40098012002e007800c8013002c00f80050012015c008801715d2003c7688dd90d0207744258a031a0e046c027801d07c5007e0088009002e002c00780270062269c00f4031800a003c02f8055018611e4079803113e203ba014c05f014e122442289f101ea041a013c00b0022046c004800f009e009c4d3884b1406341c0148b9f003b003c6ce80bf07ba439c00e84db1ce900a60078080804f001402f8055018611e44f8803101de1ffc34f80f680232254004c00b000a0f9c0048ae91e060044014802700c2376442581771406341c6678d2d019a061c0034027801e0142008c063002200247818ae90016003c45689a7173e009c03d83dd0c862ca40078027109601ec50086430d6632d430a401180c6008c0048f0315d2002c00788ad134e009c1f14009801e00ec0078111000a003c005804f115a00240f080750cfe004402387ab0161002600288ad001600d400789a71096280c6838955009e017c0048dd91bda1e2420e8011008e44cc146847f07b2106437088390dfa1bfc06a80c70fe204f405c81e90f06187c2a384db0cbe1c3455c4011801e02fa004c375000a22b40058035001e269c42580111406341c6968008808f176c0238109102e165a004c6850d0619fc6678d070c02003c00283e7017e0f8c29180470dc6071c066824d12e215ec4b480930012139c873870d0f1207a40848465067d00d602f8023010a00d404e80b5082a200405380650706041a03ac00b001e07844d3800500be37646f68789083a03547f88de31002029a005c00b00c7003c088404d88ea0a4c06e403b80c6190c180400b8016003c015800500aa033c059805f01120132014cbf517e22fec0018bf2804f3764425867f1406054430c4011801e0f72005c00b001f004400781808023003c0088b99001e496a010cbd717c2000c5ec4015978e2f440018bc880230084008800f000a01d400a80e90e8e376433f80290c4613f404e401580ea0084008800f000a017c00a810f0e8e19fc42586231406136c667885d083a09cc07f40118022038c01d8027000a03a4019816102261e34920805b0196117a089c0270719038e01d80e301e24c0a01dc00f004e4c8a00ac005002a00ea087c00f0e8e3762000c3070001033e06780008147028c000410d8ac60002085c6510001041e107800081ab035400041058ad20002081c4df000104060a0800081ff42d400040fd9a72000207dc6fb000103e61b4800081ef23b400040f187ca0002077c211000103b6461800081d7225c00040e987120002071c76f000103862ab800080b3016400040df8ca6000206ec5b50001036e14f8000812f025c00040d7876e0002069c40f00010346761800081970f4400040c98d560002063c4cd0001030e6668000817b1eb400040bb8d92000205bcac1000102d672680008167307c00040b1830a0002057c64d000102b61208000815742540004007800e16ba054c87b0001029e1158000814b491c00040a1a2ea000204fce05000102768158000813338640004095a05a0002049c007066502267698000810735bc000407f876a000203bc0ef000101d6076800080db31040004069866a0002032c36b0001017e19b800080bb10ec00040558862000201ec20d000100e61028000805b082c000402b87920002013c895004e00f41a14027807a4a540008039007a001419b8027005a003c02a8747109628245008c6f196a00ac0b4805b24820e043598c7880b7000419b86f7047242540a0402b801e1d1c5cc864500550156000803d09b2009a01cc03d00aa4c0a016c001079e082c427802c8057212c00780071406333c8348cc9056a178c34089930056280465a895519f200141f38b67174200e40b88707045a017435c831b12b210b201ec02700660042013c00f030200f4013800f256100f6000800f0042009c01e87471096280c6678d07000a03b402d8001066e19fc899871508722134863828d1526378c23f808909ae399202dc00101da003c00290670c4603d426d900b099610dc7d88b9f17462ba47514055800211640119066807b009c0108011007700041dc8005066e03b46ad879d14be07a440082c5083a40ac89986231892136c8058595054e2ba47668ff2804f009c0084039800e0ad400283e717322e845b385af0bc61c1c116817102e605b435c860f0cbe01dc18d4027800200840078039004e03b45d580010e8e001419b884b140628046678cb5007619fc89986a30d3e1c5421c828d0826378c02a84190b5639940b184c2807700140238c490d66091a01cc005002200560008d5b0f3a0b1421d8014804f0014008800101da008c833861f09221254276807310f608040af8350804300040028337071e00461e0800f80020014218833700221dec44b8039001d00460008005279622b400880270042016c14d402780020f2c2188017199a))) (q (q (ReplayFast.packedGroup 5 0x1bac0ec817b031a17842a787d701d6024433585050035007603f81d9010600b407880af01ae01e4052809f01e6116c1b640178022000c0a98237031a153c01780a1012e06bc00e802f0142025c0ec80250122029400b804f0e3a016436a854480430044002800302a608dc0c681d90a9e1e2420186f7005e014c0d78017003b06940b48221003e0074076401f800600540d287d70cd603647948463144e250c57c8d5106fd005e05086f700fe036c06f8091014a010c04f8c9f081a02ea003c01500121f5c2f182db02da001c1f5813f07de1bb488140158022000c0d14013813605ea008c0030b05003600280090d12003c1438923001a04d2007c00500121a1c3448202801b1af435d831a80173acc4374009800606b2002c5c10007003c00680630016000c004800f000a017c0088057002620e407d80c9020a188434f809c802700440058013000a000c02b8009001e49ec5018ccf002e005404680be802f107404e885d0d3e1e2407c4013800a000c02b80090062005400780c10025005600280090006015c00781e1006a005c02f8105014e01dc01c8015014609c405c4015802e017c2098415053202e4047816280270024002841d013a37b427e87bb0cfe042c30c40118016000c004800f000a017c37b88950022004c0828077007e02f47228073007a0a3401a82cb04ce00a2009c05f091221144f881008023027402e803e80172264001c00b002a0044004800f003e2eac4d380c10026000c00486f701ae040a009c009001e269c00980c0803f003c0028083004e3b4200ac01500220e74004800f000a007c4d380c1005a034c057809500ee010200fc011073a0024007800500be020c044804f1da2037c037864a802b0044004800f000a00c445689a68023212c5008cb50012003c002805f0022005400f802304964ccc22e80030d5e05a401080550d6601b40ab803b00fa10242ad815e8077116412a4023803e00444258a0918de381c50189dd199e00141f38a79180a3c446068c130bae376442e88b708aa3ab4845817705ae15dc073401f801e4c7c00a80111096280465a8009000a017c0b48d3b003a0524004800f003e044200ec05f081202ac14a8239045e0074041809d1bc5007637b87b1018900560078c210022003c00e8021263a004400e8021002a212c5008cb50012001499989450d5e298c0eb802300aa026406d80d101be12ac01c803b017100860108bda8077125424784a8803b003c98f800f022200441ba8009003a212c5008cb50012001402f8ba117362e947ac8d051bc226e4684845d033a008c0338459010d007600280830039005600a8bca8007) (ReplayFast.packedGroup 4 0x4e0088003046e00040ca818d008a164a006c011000600040ca8237000f00641af40018022000c00a800502a6153c3eb8237000200340d28007034e1bac0098017835e384434d800a8027004400180050806020c04680d90025001e0088003000a005400681a50002054c2a787d7046e1bdc00b817b0d02006c0d7818d0d66298c1b1800b061628943d0879f0dde2554003401b800600ac056401789f6022c0708e45226601dc311400d802a001400880030002153c11b800d034e005c0bd82570319005e008807f00d201240198089009e037c03885d9135a1a7c1fc80e509a200e475d83e101a100360088003000a005400081530a9e1f5c11b86f7008a035c0bd81af0d0206343598a6306c60c2c5138a250f421e7c57c8955201e001a000c0110006005400281530a9e1f5c11b81d902f606342f08021002e069c3758001034a006c3358083035e38444e88c6f15f2333c51489ef1306216c8478fef0019006e00280150dd61f5c2828f288003000c0088017046e076403f801b003a015404c80350002036a00ec003002200140048015046e076403f801b013e153c0108017034e054c00e81cf035e1bac0bd818d0bc2148c3eb866b0a0a142c125804b07360aa41f88571131e27b44cf401b800600440028015046e00740a98017034e)) (q (ReplayFast.packedGroup 3 0x8841a3818c800f000c003400b800600540048001032a054c2a787d70026069c10b818c8013000c0088005002a00240a98001032a153c3eb800d0806069c375801b035e00640d2800b1c2227446378af9199e28a44f7824b211e3fbc3c7880d1bf6397c0c9800f0eb900660028011002a000c00681a7080600040ca81530a9e1f5c0c68e2b0032274433589dd00aa27041a2401b8022000c0a98001032a00342a78237010619ac0c680198022000c00280150012100c0d381cf0dd61444715910d07e22742006c0110006054c00082370a9e00340d781610196004c0d28221031a05a42ce8037016e007c204804d010d) (ReplayFast.packedGroup 2 0x302b222640088003002a00140a9854f046e1f5c004800b034a000420181a70dd6001c0418016800f000c00a80050dd606943eb866b01b2118c77484050caa01aa000c011002a000c00581a50012054c00081950a9e1f5c11b8007035e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462393 : (runProg 6 (evenMask 217) (s2462393,get4 s2462393 0) p2462393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h64 h107 h112 h115 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462393 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2855 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z3858,Z876,Z876⟩,⟨Z1457,(R Z4155 u115 115),Z1457,Z1457⟩,Z2117⟩,⟨⟨(R u7 Z297 7),(R u128 Z3247 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z3942,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1569,Z2335⟩,⟨⟨Z484,Z3445,Z484,Z484⟩,⟨(R Z1184 u32 32),Z4010,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1742,(R Z2537 u115 115)⟩,⟨⟨(R u70 Z668 70),Z3663,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1350,Z4078,Z1350,Z1350⟩,(R u6 Z1923 6),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z2900 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z3880,Z907,Z907⟩,Z1487,(R Z2168 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 (R u112 Z3304 112) 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3958,Z1057,Z1057⟩,(R u128 Z1617 128),(R u112 Z2367 112)⟩,⟨⟨Z554,Z3521,Z554,Z554⟩,⟨Z1215,Z4027,Z1215,Z1215⟩,(R (R Z1798 u107 107) u115 115),Z2586⟩,⟨⟨(R u71 Z717 71),Z3725,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1378,(R (R Z4096 u32 32) u115 115),Z1378,Z1378⟩,(R u7 Z1967 7),Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z3026 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z3907,Z952,Z952⟩,Z1517,(R u44 Z2232 44)⟩,⟨⟨(R u65 Z408 65),Z3328,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),Z3976,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1656 1),(R u112 Z2410 112)⟩,⟨⟨Z592,Z3574,Z592,Z592⟩,⟨(R u121 Z1258 121),Z4044,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1849 u108 108),Z2688⟩,⟨⟨(R u112 Z781 112),Z3765,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1408,(R Z4113 u107 107),Z1408,Z1408⟩,(R u71 Z2002 71),Z2794⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z3925,Z990,Z990⟩,Z1546,(R Z2302 u61 61)⟩,⟨⟨Z451,Z3384,Z451,Z451⟩,⟨(R u7 Z1130 7),Z3992,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1701,Z2488⟩,⟨⟨(R Z627 u69 69),Z3608,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1298,Z4061,Z1298,Z1298⟩,Z1889,Z2712⟩,⟨⟨(R u65 Z834 65),Z3806,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1424,(R Z4131 u107 107),Z1424,Z1424⟩,(R u57 Z2067 57),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z3862,Z884,Z884⟩,⟨Z1465,Z4159,Z1465,Z1465⟩,Z2124⟩,⟨⟨(R u71 Z308 71),(R Z3263 u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z3946,Z1035,Z1035⟩,Z1573,Z2348⟩,⟨⟨Z496,Z3491,Z496,Z496⟩,⟨Z1191,Z4014,Z1191,Z1191⟩,Z1746,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z676 70),Z3684,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1365,Z4083,Z1365,Z1365⟩,(R u70 Z1938 70),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2908,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3884,Z919,Z919⟩,Z1499,(R u44 Z2175 44)⟩,⟨⟨(R u1 Z373 1),(R u128 Z3308 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3962,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u128 Z1626 128),Z2372⟩,⟨⟨Z559,Z3545,Z559,Z559⟩,⟨(R u57 Z1225 57),Z4031,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1806,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3735,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1385,(R Z4100 u32 32),Z1385,Z1385⟩,(R u7 Z1974 7),Z2780⟩⟩,⟨⟨⟨Z162,Z3052,Z162,Z162⟩,⟨(R Z973 u52 52),Z3911,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1522,(R u44 Z2243 44)⟩,⟨⟨Z417,Z3339,Z417,Z417⟩,⟨(R u70 Z1103 70),Z3980,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),(R u112 Z2418 112)⟩,⟨⟨(R Z601 u5 5),Z3582,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1269,Z4048,Z1269,Z1269⟩,Z1857,Z2692⟩,⟨⟨(R u1 Z795 1),Z3778,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1412,Z4118,Z1412,Z1412⟩,Z2011,Z2801⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3209 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z996,Z3929,Z996,Z996⟩,Z1552,Z2309⟩,⟨⟨Z459,Z3390,Z459,Z459⟩,⟨(R u71 Z1144 71),(R Z3996 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1716,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z635 6),Z3620,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,Z4065,Z1312,Z1312⟩,(R Z1900 u69 69),(R Z2724 u61 61)⟩,⟨⟨Z845,Z3823,Z845,Z845⟩,⟨Z1430,Z4136,Z1430,Z1430⟩,(R u57 Z2076 57),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2884 u52 52) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3868,Z894,Z894⟩,⟨Z1475,Z4163,Z1475,Z1475⟩,Z2148⟩,⟨⟨(R u71 Z312 71),(R u128 (R u112 Z3296 112) 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z3950,Z1043,Z1043⟩,Z1579,(R u112 Z2358 112)⟩,⟨⟨(R Z522 u107 107),Z3505,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1198,Z4018,Z1198,Z1198⟩,Z1754,Z2568⟩,⟨⟨Z686,Z3706,Z686,Z686⟩,⟨Z1369,Z4087,Z1369,Z1369⟩,(R u70 Z1947 70),Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z3896,Z926,Z926⟩,Z1508,Z2183⟩,⟨⟨(R u1 Z383 1),Z3317,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),(R Z3968 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1634,Z2393⟩,⟨⟨Z574,Z3551,Z574,Z574⟩,⟨(R u57 Z1235 57),(R Z4035 u32 32),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1822 u52 52),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z735,Z3746,Z735,Z735⟩,⟨Z1395,Z4104,Z1395,Z1395⟩,Z1979,Z2785⟩⟩,⟨⟨⟨Z189,Z3087,Z189,Z189⟩,⟨(R Z977 u52 52),Z3915,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1528,Z2278⟩,⟨⟨Z431,Z3353,Z431,Z431⟩,⟨(R u7 Z1116 7),Z3984,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1681 65),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z610,Z3593,Z610,Z610⟩,⟨Z1275,Z4052,Z1275,Z1275⟩,(R Z1874 u5 5),(R Z2696 u115 115)⟩,⟨⟨(R u1 Z808 1),Z3786,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1416,Z4122,Z1416,Z1416⟩,Z2038,Z2806⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z3933,Z1001,Z1001⟩,(R Z1558 u32 32),Z2317⟩,⟨⟨Z468,Z3413,Z468,Z468⟩,⟨(R u71 Z1152 71),Z4002,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1724,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1320 u122 122),Z4070,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1905,Z2732⟩,⟨⟨Z858,Z3829,Z858,Z858⟩,⟨Z1439,(R Z4147 u115 115),Z1439,Z1439⟩,(R u57 Z2083 57),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2891,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3876,Z898,Z898⟩,⟨(R Z1479 u125 125),Z4167,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2164 u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 (R u112 Z3300 112) 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),(R Z3954 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1584,Z2362⟩,⟨⟨Z527,Z3512,Z527,Z527⟩,⟨Z1207,(R Z4022 u107 107),Z1207,Z1207⟩,Z1769,Z2577⟩,⟨⟨(R u7 Z703 7),Z3718,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1373,(R Z4091 u32 32),Z1373,Z1373⟩,Z1952,Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2942 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z948 u115 115),Z3902,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1512,(R u44 Z2225 44)⟩,⟨⟨(R u65 Z399 65),Z3321,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z3972,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1649 1),Z2398⟩,⟨⟨(R Z578 u108 108),Z3566,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1251 121),Z4039,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1838,Z2684⟩,⟨⟨(R u112 Z772 112),Z3754,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1404,Z4109,Z1404,Z1404⟩,(R u71 Z1994 71),Z2790⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3178,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z984,(R Z3919 u107 107),Z984,Z984⟩,Z1532,Z2287⟩,⟨⟨Z442,Z3376,Z442,Z442⟩,⟨(R u7 Z1124 7),Z3988,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1687,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z618,Z3599,Z618,Z618⟩,⟨(R Z1292 u58 58),(R Z4057 u115 115),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1881,Z2701⟩,⟨⟨(R u65 Z826 65),Z3792,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1420,(R Z4127 u107 107),Z1420,Z1420⟩,(R u112 Z2048 112),Z2812⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3242 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,Z3937,Z1013,Z1013⟩,Z1564,(R Z2326 u125 125)⟩,⟨⟨Z473,Z3425,Z473,Z473⟩,⟨Z1158,Z4006,Z1158,Z1158⟩,Z1731,(R u121 Z2522 121)⟩,⟨⟨Z656,Z3645,Z656,Z656⟩,⟨(R Z1344 u59 59),Z4074,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1915 6),Z2739⟩,⟨⟨Z868,Z3837,Z868,Z868⟩,⟨(R Z1453 u61 61),Z4151,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2100 121),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2857 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z878,Z3859,Z878,Z878⟩,⟨Z1459,(R Z4156 u115 115),Z1459,Z1459⟩,(R u44 Z2118 44)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3255,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1029 u5 5),Z3943,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1570,Z2337⟩,⟨⟨Z490,Z3446,Z490,Z490⟩,⟨(R Z1187 u32 32),Z4011,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1743,Z2541⟩,⟨⟨(R u70 Z670 70),Z3665,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1355,Z4079,Z1355,Z1355⟩,(R u6 Z1924 6),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z35,(R u128 Z2902 128),Z35,Z35⟩,⟨Z911,Z3881,Z911,Z911⟩,Z1488,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z3305 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),(R Z3959 u107 107),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u128 Z1620 128),(R u112 Z2368 112)⟩,⟨⟨Z555,Z3524,Z555,Z555⟩,⟨Z1216,Z4028,Z1216,Z1216⟩,Z1799,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3727,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1379,(R Z4097 u32 32),Z1379,Z1379⟩,(R u7 Z1968 7),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z3029 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z953,Z3908,Z953,Z953⟩,Z1518,(R u44 Z2233 44)⟩,⟨⟨(R u65 Z409 65),Z3331,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1099 70),Z3977,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1659 1),(R u112 Z2411 112)⟩,⟨⟨Z593,Z3575,Z593,Z593⟩,⟨(R u121 Z1260 121),Z4045,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1850 u108 108),Z2689⟩,⟨⟨(R u112 Z784 112),Z3767,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1409,Z4114,Z1409,Z1409⟩,(R u71 Z2003 71),Z2796⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3184 u58 58) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z3926,Z992,Z992⟩,Z1547,Z2303⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨Z1132,Z3993,Z1132,Z1132⟩,Z1705,(R u57 Z2490 57)⟩,⟨⟨(R Z628 u69 69),Z3610,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1306,Z4062,Z1306,Z1306⟩,Z1890,Z2713⟩,⟨⟨(R u65 Z835 65),Z3816,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1426,Z4133,Z1426,Z1426⟩,(R u57 Z2070 57),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z886,Z3863,Z886,Z886⟩,⟨Z1466,Z4160,Z1466,Z1466⟩,(R u44 Z2128 44)⟩,⟨⟨(R u71 Z309 71),(R u128 Z3291 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z3947,Z1037,Z1037⟩,Z1575,(R Z2351 u48 48)⟩,⟨⟨Z503,Z3495,Z503,Z503⟩,⟨Z1193,Z4015,Z1193,Z1193⟩,Z1747,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1366,(R Z4084 u115 115),Z1366,Z1366⟩,(R u70 Z1940 70),Z2754⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z3885,Z921,Z921⟩,Z1500,(R u44 Z2177 44)⟩,⟨⟨(R u1 Z376 1),(R u128 (R u112 Z3309 112) 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z3965,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u128 Z1628 128),Z2374⟩,⟨⟨Z564,Z3546,Z564,Z564⟩,⟨(R u57 Z1226 57),Z4032,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u44 Z1810 44),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3737,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1389,(R Z4101 u32 32),Z1389,Z1389⟩,(R u7 Z1976 7),Z2782⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z163,Z163⟩,⟨(R Z974 u52 52),Z3912,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1523,(R (R u44 Z2248 44) u48 48)⟩,⟨⟨Z421,Z3341,Z421,Z421⟩,⟨Z1105,Z3981,Z1105,Z1105⟩,(R u65 Z1675 65),Z2422⟩,⟨⟨(R Z602 u5 5),Z3583,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1270,Z4049,Z1270,Z1270⟩,Z1860,Z2693⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1413,Z4119,Z1413,Z1413⟩,Z2017,Z2802⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3211,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z3930,Z998,Z998⟩,Z1553,Z2311⟩,⟨⟨Z460,Z3408,Z460,Z460⟩,⟨(R u71 Z1146 71),Z3997,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1720,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z638 6),Z3629,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1317 u122 122),Z4066,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1901 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z847,Z3826,Z847,Z847⟩,⟨Z1431,Z4137,Z1431,Z1431⟩,(R u57 Z2078 57),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2885 u52 52) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z3873,Z895,Z895⟩,⟨(R Z1476 u125 125),Z4164,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2150⟩,⟨⟨(R u71 Z313 71),(R u128 Z3297 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z3951,Z1045,Z1045⟩,Z1581,(R u112 Z2359 112)⟩,⟨⟨(R Z524 u107 107),Z3508,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1200,(R Z4019 u32 32),Z1200,Z1200⟩,Z1760,Z2570⟩,⟨⟨(R u7 Z697 7),Z3708,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1370,Z4088,Z1370,Z1370⟩,(R u70 Z1949 70),Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2936 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z3897,Z929,Z929⟩,Z1509,Z2185⟩,⟨⟨(R u1 Z386 1),Z3318,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z3969,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,Z2394⟩,⟨⟨(R Z575 u108 108),Z3557,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1237,Z4036,Z1237,Z1237⟩,Z1828,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z768,Z3749,Z768,Z768⟩,⟨(R Z1400 u32 32),Z4106,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u71 Z1988 71),Z2786⟩⟩,⟨⟨⟨Z190,(R u128 Z3096 128),Z190,Z190⟩,⟨Z980,Z3916,Z980,Z980⟩,Z1529,Z2280⟩,⟨⟨Z433,Z3372,Z433,Z433⟩,⟨(R u7 Z1118 7),Z3985,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1682 65),(R u112 Z2465 112)⟩,⟨⟨Z612,Z3595,Z612,Z612⟩,⟨Z1280,(R Z4053 u107 107),Z1280,Z1280⟩,(R Z1875 u5 5),(R Z2697 u115 115)⟩,⟨⟨(R u1 Z811 1),Z3787,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1417,(R Z4123 u107 107),Z1417,Z1417⟩,(R u112 Z2039 112),Z2807⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z3934,Z1002,Z1002⟩,Z1561,Z2320⟩,⟨⟨Z469,Z3415,Z469,Z469⟩,⟨(R u71 Z1153 71),(R Z4003 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1725,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z3641,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1321 u122 122),(R Z4071 u115 115),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),Z2733⟩,⟨⟨Z860,Z3830,Z860,Z860⟩,⟨Z1440,Z4148,Z1440,Z1440⟩,Z2086,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2892,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3877,Z902,Z902⟩,(R Z1480 u125 125),(R Z2165 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z3301 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z3955,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1585,Z2363⟩,⟨⟨(R u44 Z531 44),Z3515,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1212,Z4023,Z1212,Z1212⟩,Z1773,Z2579⟩,⟨⟨(R u7 Z704 7),Z3719,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1374,(R (R Z4092 u32 32) u107 107),Z1374,Z1374⟩,Z1958,Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z949 u115 115),Z3904,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1513,(R u44 Z2226 44)⟩,⟨⟨(R u65 Z402 65),Z3323,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z3973,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1650 1),Z2399⟩,⟨⟨(R Z579 u108 108),Z3568,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1252 121),Z4041,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1841,Z2685⟩,⟨⟨(R u112 Z775 112),Z3756,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1405,Z4110,Z1405,Z1405⟩,(R u71 Z1997 71),Z2791⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,(R Z3920 u107 107),Z986,Z986⟩,Z1533,(R Z2297 u61 61)⟩,⟨⟨Z443,Z3378,Z443,Z443⟩,⟨(R u7 Z1126 7),(R Z3989 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1693,(R u112 Z2476 112)⟩,⟨⟨Z619,Z3602,Z619,Z619⟩,⟨(R Z1293 u58 58),Z4058,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1883,Z2704⟩,⟨⟨(R u65 Z828 65),Z3801,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1421,(R Z4128 u107 107),Z1421,Z1421⟩,(R u112 Z2054 112),Z2813⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u128 Z3244 128),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1019,Z3938,Z1019,Z1019⟩,Z1565,(R Z2327 u125 125)⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,⟨Z1163,Z4007,Z1163,Z1163⟩,Z1733,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z661 70),Z3651,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),Z4075,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1918 6),Z2742⟩,⟨⟨Z872,Z3839,Z872,Z872⟩,⟨(R Z1454 u61 61),Z4152,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 Z2107 121),Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2859,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z880,Z3860,Z880,Z880⟩,⟨Z1460,(R Z4157 u115 115),Z1460,Z1460⟩,(R u44 Z2119 44)⟩,⟨⟨(R u71 Z301 71),Z3256,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z3944,Z1032,Z1032⟩,Z1571,Z2339⟩,⟨⟨Z493,Z3456,Z493,Z493⟩,⟨(R Z1189 u32 32),Z4012,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1744,Z2548⟩,⟨⟨(R u70 Z673 70),Z3668,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1357,(R Z4080 u107 107),Z1357,Z1357⟩,(R u6 Z1925 6),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z2903 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3882,Z913,Z913⟩,Z1490,(R u44 Z2171 44)⟩,⟨⟨Z368,(R u128 (R u112 Z3306 112) 128),Z368,Z368⟩,⟨(R u6 Z1063 6),(R Z3960 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u128 Z1622 128),(R u112 Z2369 112)⟩,⟨⟨Z556,Z3525,Z556,Z556⟩,⟨(R u57 Z1220 57),Z4029,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1800,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3730,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1383,(R Z4098 u32 32),Z1383,Z1383⟩,(R u7 Z1971 7),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3038 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,Z3909,Z956,Z956⟩,Z1519,(R u44 Z2237 44)⟩,⟨⟨(R u65 Z411 65),Z3333,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z3978,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1661,(R u112 Z2412 112)⟩,⟨⟨Z596,Z3577,Z596,Z596⟩,⟨(R u121 Z1261 121),Z4046,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1851 u108 108),Z2690⟩,⟨⟨Z786,Z3775,Z786,Z786⟩,⟨Z1410,Z4116,Z1410,Z1410⟩,(R u71 Z2004 71),Z2797⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3198 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,(R Z3927 u115 115),Z993,Z993⟩,Z1549,Z2304⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨(R u71 Z1139 71),Z3994,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1707,(R u57 Z2493 57)⟩,⟨⟨(R Z631 u69 69),Z3611,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1307,Z4063,Z1307,Z1307⟩,Z1892,(R Z2721 u61 61)⟩,⟨⟨(R u65 Z837 65),Z3817,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1427,(R Z4134 u115 115),Z1427,Z1427⟩,(R u57 Z2072 57),Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2880 u52 52) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z3864,Z889,Z889⟩,⟨Z1468,Z4161,Z1468,Z1468⟩,(R u44 Z2130 44)⟩,⟨⟨(R u71 Z310 71),(R u128 (R u112 Z3293 112) 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z3948,Z1039,Z1039⟩,Z1576,(R u112 Z2356 112)⟩,⟨⟨Z506,Z3500,Z506,Z506⟩,⟨Z1194,Z4016,Z1194,Z1194⟩,Z1749,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1367,Z4085,Z1367,Z1367⟩,(R u70 Z1941 70),Z2755⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z924,Z3886,Z924,Z924⟩,(R Z1502 u32 32),(R u44 Z2179 44)⟩,⟨⟨(R u1 Z377 1),(R u128 (R u112 Z3310 112) 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z3966,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1629 128),Z2380⟩,⟨⟨Z565,Z3547,Z565,Z565⟩,⟨(R u57 Z1229 57),Z4033,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1812,Z2610⟩,⟨⟨(R u71 Z730 71),Z3739,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1390,Z4102,Z1390,Z1390⟩,(R u7 Z1977 7),Z2783⟩⟩,⟨⟨⟨Z187,(R u128 Z3083 128),Z187,Z187⟩,⟨(R Z975 u52 52),(R Z3913 u32 32),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1525,(R (R u44 Z2249 44) u48 48)⟩,⟨⟨Z424,Z3351,Z424,Z424⟩,⟨Z1110,Z3982,Z1110,Z1110⟩,(R u65 Z1676 65),Z2424⟩,⟨⟨Z607,Z3589,Z607,Z607⟩,⟨Z1271,(R Z4050 u32 32),Z1271,Z1271⟩,Z1863,(R Z2694 u115 115)⟩,⟨⟨(R u1 Z802 1),Z3783,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1414,Z4120,Z1414,Z1414⟩,Z2023,Z2803⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3231,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z3931,Z999,Z999⟩,(R Z1555 u32 32),Z2313⟩,⟨⟨Z463,Z3410,Z463,Z463⟩,⟨(R u71 Z1148 71),Z3998,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1721,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z641 6),Z3632,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1318 u122 122),(R Z4067 u107 107),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1902 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z854,Z3827,Z854,Z854⟩,⟨Z1433,Z4138,Z1433,Z1433⟩,(R u57 Z2080 57),Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z2887 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3874,Z896,Z896⟩,⟨(R Z1477 u125 125),Z4165,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2152⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 (R u112 Z3298 112) 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z3952,Z1048,Z1048⟩,Z1582,Z2360⟩,⟨⟨(R Z525 u107 107),Z3509,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1202,Z4020,Z1202,Z1202⟩,Z1763,Z2571⟩,⟨⟨(R u7 Z700 7),Z3710,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1371,Z4089,Z1371,Z1371⟩,(R u70 Z1950 70),Z2761⟩⟩,⟨⟨⟨Z88,(R u121 Z2937 121),Z88,Z88⟩,⟨Z935,Z3899,Z935,Z935⟩,Z1510,Z2188⟩,⟨⟨Z391,Z3319,Z391,Z391⟩,⟨(R u6 Z1077 6),Z3970,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨(R Z576 u108 108),Z3563,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1246 121),Z4037,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1831,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u112 Z769 112),Z3750,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1402,(R Z4107 u115 115),Z1402,Z1402⟩,(R u71 Z1991 71),Z2787⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3102 u108 108) u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z981,Z3917,Z981,Z981⟩,Z1530,Z2281⟩,⟨⟨Z437,Z3373,Z437,Z437⟩,⟨(R u7 Z1120 7),Z3986,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1684 65),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z613,Z3596,Z613,Z613⟩,⟨Z1281,Z4054,Z1281,Z1281⟩,Z1879,(R Z2698 u115 115)⟩,⟨⟨(R u65 Z821 65),Z3789,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1418,(R Z4125 u107 107),Z1418,Z1418⟩,(R u112 Z2042 112),Z2808⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3236 u59 59) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z3935,Z1003,Z1003⟩,Z1562,(R Z2323 u125 125)⟩,⟨⟨Z471,Z3417,Z471,Z471⟩,⟨(R u71 Z1155 71),(R Z4004 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1727,Z2511⟩,⟨⟨(R u6 Z651 6),Z3642,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1322,Z4072,Z1322,Z1322⟩,(R u6 Z1912 6),Z2736⟩,⟨⟨Z863,Z3833,Z863,Z863⟩,⟨(R Z1450 u61 61),Z4149,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2096 121),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z2896 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z3878,Z903,Z903⟩,Z1481,(R (R Z2166 u108 108) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 (R u112 Z3302 112) 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z3956,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1586,Z2365⟩,⟨⟨(R u44 Z542 44),Z3517,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1213,Z4025,Z1213,Z1213⟩,(R (R Z1796 u107 107) u115 115),Z2580⟩,⟨⟨(R u7 Z706 7),Z3721,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1375,(R Z4093 u32 32),Z1375,Z1375⟩,(R u7 Z1962 7),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z950 u115 115),Z3905,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1514,(R u44 Z2227 44)⟩,⟨⟨(R u65 Z403 65),Z3325,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1093 70),Z3974,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1653 1),Z2401⟩,⟨⟨Z580,Z3570,Z580,Z580⟩,⟨(R u121 Z1255 121),(R Z4042 u115 115),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1846 u108 108),Z2686⟩,⟨⟨Z777,Z3757,Z777,Z777⟩,⟨Z1406,Z4111,Z1406,Z1406⟩,(R u71 Z1999 71),Z2792⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z3921,Z987,Z987⟩,Z1534,(R Z2299 u61 61)⟩,⟨⟨Z448,Z3380,Z448,Z448⟩,⟨(R u7 Z1127 7),(R Z3990 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z622,Z3603,Z622,Z622⟩,⟨(R Z1294 u58 58),Z4059,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1884,Z2706⟩,⟨⟨(R u65 Z830 65),Z3803,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1422,(R Z4129 u107 107),Z1422,Z1422⟩,Z2060,Z2814⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 Z3245 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z3939,Z1022,Z1022⟩,Z1566,(R Z2328 u125 125)⟩,⟨⟨Z477,Z3441,Z477,Z477⟩,⟨Z1170,Z4008,Z1170,Z1170⟩,Z1736,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z664 70),Z3654,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1346 u59 59),Z4076,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1920 6),Z2745⟩,⟨⟨Z873,Z3841,Z873,Z873⟩,⟨Z1455,(R Z4153 u115 115),Z1455,Z1455⟩,(R u121 Z2109 121),(R Z2853 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z3861,Z882,Z882⟩,⟨Z1462,Z4158,Z1462,Z1462⟩,Z2122⟩,⟨⟨(R u71 Z303 71),Z3257,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z3945,Z1034,Z1034⟩,Z1572,Z2346⟩,⟨⟨Z495,Z3488,Z495,Z495⟩,⟨Z1190,Z4013,Z1190,Z1190⟩,Z1745,Z2560⟩,⟨⟨(R u70 Z674 70),Z3670,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1358,Z4081,Z1358,Z1358⟩,(R u70 Z1935 70),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2904,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3883,Z916,Z916⟩,Z1491,(R u44 Z2172 44)⟩,⟨⟨(R u1 Z370 1),(R u128 (R u112 Z3307 112) 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z3961,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u128 Z1623 128),(R u112 Z2371 112)⟩,⟨⟨Z558,Z3540,Z558,Z558⟩,⟨(R u57 Z1223 57),Z4030,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u44 Z1804 44),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3733,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1384,(R Z4099 u32 32),Z1384,Z1384⟩,(R u7 Z1973 7),Z2776⟩⟩,⟨⟨⟨Z161,(R (R Z3050 u107 107) u115 115),Z161,Z161⟩,⟨Z962,Z3910,Z962,Z962⟩,Z1520,(R u44 Z2239 44)⟩,⟨⟨(R u65 Z412 65),Z3335,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1102 70),Z3979,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),(R u112 Z2416 112)⟩,⟨⟨Z599,Z3579,Z599,Z599⟩,⟨Z1263,Z4047,Z1263,Z1263⟩,Z1852,Z2691⟩,⟨⟨Z792,Z3776,Z792,Z792⟩,⟨Z1411,(R Z4117 u115 115),Z1411,Z1411⟩,Z2005,Z2800⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 Z3199 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z995,(R Z3928 u115 115),Z995,Z995⟩,Z1550,Z2307⟩,⟨⟨Z457,Z3388,Z457,Z457⟩,⟨(R u71 Z1142 71),(R Z3995 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1715,(R u57 Z2496 57)⟩,⟨⟨Z633,Z3613,Z633,Z633⟩,⟨Z1309,(R Z4064 u32 32),Z1309,Z1309⟩,Z1895,(R Z2722 u61 61)⟩,⟨⟨Z840,Z3820,Z840,Z840⟩,⟨Z1428,Z4135,Z1428,Z1428⟩,(R u57 Z2074 57),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2881 u52 52) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3866,Z892,Z892⟩,⟨Z1471,Z4162,Z1471,Z1471⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z311 71),(R u128 Z3294 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z3949,Z1041,Z1041⟩,Z1578,(R u112 Z2357 112)⟩,⟨⟨Z512,Z3501,Z512,Z512⟩,⟨Z1196,Z4017,Z1196,Z1196⟩,Z1752,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z682,Z3696,Z682,Z682⟩,⟨Z1368,Z4086,Z1368,Z1368⟩,(R u70 Z1944 70),Z2756⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3895,Z925,Z925⟩,(R Z1505 u32 32),Z2181⟩,⟨⟨(R u1 Z379 1),(R u128 Z3312 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),(R Z3967 u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1633 128),Z2382⟩,⟨⟨Z567,Z3550,Z567,Z567⟩,⟨(R u57 Z1234 57),Z4034,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u44 Z1817 44),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3743,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1391,(R Z4103 u107 107),Z1391,Z1391⟩,(R u7 Z1978 7),Z2784⟩⟩,⟨⟨⟨Z188,(R u128 Z3085 128),Z188,Z188⟩,⟨(R Z976 u52 52),(R Z3914 u32 32),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1526,Z2276⟩,⟨⟨Z427,Z3352,Z427,Z427⟩,⟨(R u7 Z1113 7),Z3983,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1679 65),(R Z2434 u107 107)⟩,⟨⟨Z609,Z3591,Z609,Z609⟩,⟨Z1274,Z4051,Z1274,Z1274⟩,Z1869,(R Z2695 u115 115)⟩,⟨⟨(R u1 Z804 1),Z3784,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1415,Z4121,Z1415,Z1415⟩,(R Z2033 u48 48),Z2805⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z3932,Z1000,Z1000⟩,(R Z1557 u32 32),Z2315⟩,⟨⟨Z466,Z3412,Z466,Z466⟩,⟨(R u71 Z1150 71),Z4001,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1722,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z642 6),Z3633,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1319 u122 122),Z4068,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1904 u69 69),Z2729⟩,⟨⟨Z856,Z3828,Z856,Z856⟩,⟨Z1434,Z4139,Z1434,Z1434⟩,(R u57 Z2081 57),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z2890 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z3875,Z897,Z897⟩,⟨(R Z1478 u125 125),Z4166,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2161⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z3299 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),(R Z3953 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1583,Z2361⟩,⟨⟨(R Z526 u107 107),Z3510,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1204,Z4021,Z1204,Z1204⟩,Z1768,Z2573⟩,⟨⟨(R u7 Z701 7),Z3716,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1372,(R Z4090 u32 32),Z1372,Z1372⟩,(R u70 Z1951 70),Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2938 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z947 u115 115),Z3901,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1511,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z396 65),Z3320,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z3971,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨(R Z577 u108 108),Z3564,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1249 121),(R Z4038 u107 107),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1837,(R Z2620 u59 59)⟩,⟨⟨Z771,Z3752,Z771,Z771⟩,⟨Z1403,Z4108,Z1403,Z1403⟩,(R u71 Z1993 71),Z2788⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3158,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z983,Z3918,Z983,Z983⟩,Z1531,Z2283⟩,⟨⟨Z440,Z3375,Z440,Z440⟩,⟨(R u7 Z1122 7),Z3987,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1685 65),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z616,Z3598,Z616,Z616⟩,⟨(R Z1291 u58 58),Z4056,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1880,Z2700⟩,⟨⟨(R u65 Z824 65),Z3791,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1419,(R (R Z4126 u107 107) u115 115),Z1419,Z1419⟩,(R u112 Z2045 112),Z2811⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3237 u59 59) u61 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z3936,Z1004,Z1004⟩,Z1563,(R Z2325 u125 125)⟩,⟨⟨Z472,Z3424,Z472,Z472⟩,⟨(R u71 Z1156 71),Z4005,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1730,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z653 6),Z3644,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1327,Z4073,Z1327,Z1327⟩,(R u6 Z1914 6),Z2738⟩,⟨⟨Z866,Z3835,Z866,Z866⟩,⟨(R Z1451 u61 61),Z4150,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2098 121),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z2899 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3879,Z905,Z905⟩,Z1486,(R (R Z2167 u108 108) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z3303 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z3957,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1614,(R u112 Z2366 112)⟩,⟨⟨(R u44 Z543 44),Z3519,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1214,(R Z4026 u115 115),Z1214,Z1214⟩,(R (R Z1797 u107 107) u115 115),Z2583⟩,⟨⟨(R u71 Z714 71),Z3722,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1377,(R Z4095 u32 32),Z1377,Z1377⟩,(R u7 Z1965 7),Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3906,Z951,Z951⟩,Z1516,(R u44 Z2231 44)⟩,⟨⟨(R u65 Z405 65),Z3327,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z3975,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1655 1),(R Z2404 u48 48)⟩,⟨⟨Z590,Z3572,Z590,Z590⟩,⟨(R u121 Z1257 121),Z4043,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1847 u108 108),Z2687⟩,⟨⟨(R u112 Z778 112),Z3763,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1407,Z4112,Z1407,Z1407⟩,(R u71 Z2000 71),Z2793⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z989,Z3922,Z989,Z989⟩,Z1545,(R Z2301 u61 61)⟩,⟨⟨Z450,Z3382,Z450,Z450⟩,⟨(R u7 Z1129 7),Z3991,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1699,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z625,Z3606,Z625,Z625⟩,⟨(R Z1295 u58 58),Z4060,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1886,Z2707⟩,⟨⟨(R u65 Z832 65),Z3805,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1423,(R Z4130 u107 107),Z1423,Z1423⟩,Z2064,Z2815⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z3246 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z3941,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1567,Z2329⟩,⟨⟨Z480,Z3443,Z480,Z480⟩,⟨Z1176,Z4009,Z1176,Z1176⟩,Z1741,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z667 70),Z3661,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1348 u59 59),(R Z4077 u32 32),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1921 6),(R Z2747 u125 125)⟩,⟨⟨Z875,Z3854,Z875,Z875⟩,⟨Z1456,(R Z4154 u115 115),Z1456,Z1456⟩,(R Z2112 u107 107),(R Z2854 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462393 ok2462393)
