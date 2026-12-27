import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304358904033) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 12483354682) (lf 56628003282983) (lf 56628003282983)) (lf 6644392003) (lf 69825364451359)) (node (node (lf 1695889) (lf 3277089) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 14227767320) (lf 11879686309) (lf 11879686309)) (lf 113813212455107) (lf 15839568068)) (node (node (lf 963870386419851398) (lf 3539285) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101167217803412) (lf 139650460008506) (lf 101167217803412) (lf 101167217803412)) (lf 6107603027) (lf 68726792478797)) (node (node (lf 6375596059) (lf 3441021) (lf 6375596059) (lf 6375596059)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (lf 136903762026697) (lf 141303419347121))) (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 15704580202) (lf 3288670247) (lf 3288670247)) (lf 117111478853827) (lf 122610245099679)) (node (node (lf 1712273) (lf 3211569) (lf 1712273) (lf 1712273)) (node (lf 7449468967) (lf 117659019165736) (lf 7449468967) (lf 7449468967)) (lf 6241787981) (lf 8121016421)) (node (node (lf 50031738740763) (lf 3195229) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813337) (lf 14227914836) (lf 31339772813337) (lf 31339772813337)) (lf 51132995510293) (lf 139104127639757)) (node (node (lf 1318945) (lf 1089553) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 12765561280206010400794) (lf 2089143))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 12215001142) (lf 58827831861283) (lf 58827831861283)) (lf 56630687899719) (lf 141302345490593)) (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703017) (lf 15033860148) (lf 3288703017) (lf 3288703017)) (lf 6376005711) (lf 8121098281)) (node (node (lf 981871590655615122) (lf 3228009) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639513) (lf 125358956118106) (lf 8120639513) (lf 8120639513)) (lf 52232775720983) (lf 62129856929895)) (node (node (lf 3422904355) (lf 14362386518) (lf 3422904355) (lf 3422904355)) (lf 8523341855) (lf 68725718605853) (lf 1711436585126035516))) (node (node (node (lf 1417361) (lf 3277079) (lf 1417361) (lf 1417361)) (node (lf 1053944578930204834) (lf 1187942) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 114912455598217) (lf 6778806307)) (node (node (lf 954862087049461892) (lf 3195205) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691405331) (lf 128655075131446) (lf 3691405331) (lf 3691405331)) (lf 16040845519) (lf 131407546245291)) (node (node (lf 12684861595) (lf 3473779) (lf 12684861595) (lf 12684861595)) (node (lf 105016045559979) (lf 131956697071716) (lf 105016045559979) (lf 105016045559979)) (lf 66526426882121) (lf 140203907735759)) (node (node (lf 99517145063587) (lf 16912523388) (lf 99517145063587) (lf 99517145063587)) (lf 1144019320927797406) (lf 123709890928797) (lf 1720444884026638398)))) (node (node (node (node (lf 548883) (lf 141303956250849) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 14228185172) (lf 56628540203047) (lf 56628540203047)) (lf 13624729795) (lf 12913288357382577569822)) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 15301640216) (lf 15906218149) (lf 15906218149)) (lf 129206375243971) (lf 129757741613220)) (node (node (lf 48930482233367) (lf 3473751) (lf 48930482233367) (lf 48930482233367)) (node (lf 30239992635415) (lf 15034024008) (lf 30239992635415) (lf 30239992635415)) (lf 5839151171) (lf 68727060930605)) (node (node (lf 86441664369572614550798358) (lf 3359103) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094074909) (lf 1794139) (lf 1085498367919390896))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 101716168335497) (lf 16644104312) (lf 101716168335497) (lf 101716168335497)) (lf 125908377182403) (lf 8265145767599913156766)) (node (node (lf 3422724115) (lf 3277107) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 11275124776) (lf 12819243183) (lf 12819243183)) (lf 14027432139) (lf 7584145481)) (node (node (lf 10404369013426366930962) (lf 3211615) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639543) (lf 138552693194836) (lf 8120639543) (lf 8120639543)) (lf 12544200348022960848916) (lf 132507057823917)) (node (node (lf 123705863954589) (lf 11275378728) (lf 123705863954589) (lf 123705863954589)) (lf 1135011022429913244) (lf 121510733373595) (lf 8120901689))) (node (node (node (lf 79791760605864921497911300) (lf 3244303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 13422960712) (lf 102816082665643) (lf 102816082665643)) (lf 113812943986883) (lf 123709890896033)) (node (node (lf 46731190542357) (lf 3522875) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (lf 6375989319) (lf 1925227)) (node (node (lf 2214830107) (lf 3457387) (lf 2214830107) (lf 2214830107)) (node (lf 136901614297257) (lf 136354072559706) (lf 136901614297257) (lf 136901614297257)) (lf 52232641372183) (lf 69826572574767)) (node (node (lf 11476983971) (lf 1835141) (lf 11476983971) (lf 11476983971)) (lf 69823216672815) (lf 12839492372788972978204) (lf 141304224653501))) (node (node (node (lf 1679517) (lf 3522841) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 16107315312) (lf 3020251173) (lf 3020251173)) (lf 936859236700815496) (lf 7181459523)) (node (node (lf 30238650343447) (lf 3457353) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 139650191573046) (lf 1482805) (lf 1482805)) (lf 12396716465226540220432) (lf 130857723322538)) (node (node (lf 14832378013) (lf 3375481) (lf 14832378013) (lf 14832378013)) (node (lf 104466222637226) (lf 15704342630) (lf 104466222637226) (lf 104466222637226)) (lf 48933972287513) (lf 1144046262788374734)) (node (node (lf 125906229436579) (lf 1187847) (lf 125906229436579) (lf 125906229436579)) (lf 11806195463340117327904) (lf 139103053717661) (lf 17249067231)))) (node (node (node (node (lf 1597573) (lf 1157564758855909600) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 14630838362) (lf 100616656707747) (lf 100616656707747)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 1187857) (lf 3227943) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 16643981336) (lf 3288719403) (lf 3288719403)) (lf 129207314800843) (lf 7449927751)) (node (node (lf 84626873552489231146975240) (lf 3227993) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11437260579666835849238) (lf 131954818023496) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1744981) (lf 110016824881924623227781164)) (node (node (lf 14966595743) (lf 3473791) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 51133398278219) (lf 811091))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 828759099802173604) (lf 17046757502) (lf 828759099802173604) (lf 828759099802173604)) (lf 125908377247941) (lf 9371950412022486253726)) (node (node (lf 3422773267) (lf 3473717) (lf 3422773267) (lf 3422773267)) (node (lf 16040452267) (lf 138549740404776) (lf 16040452267) (lf 16040452267)) (lf 14027432133) (lf 6912811049)) (node (node (lf 102814874558611) (lf 3342687) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639465) (lf 125358687682646) (lf 3825639465) (lf 3825639465)) (lf 119311307415701) (lf 139104127590573)) (node (node (lf 1335331) (lf 12214902838) (lf 1335331) (lf 1335331)) (lf 4228341815) (lf 999920078253801626) (lf 16711884985))) (node (node (node (lf 368657) (lf 3391763) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 14362484822) (lf 129205167038635) (lf 129205167038635)) (lf 963883583378350214) (lf 8302034753247350751392)) (node (node (lf 83418980732527781374738436) (lf 3408193) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961229026328720) (lf 102266795671606) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14027448523) (lf 59930565173291)) (node (node (lf 4093911069) (lf 3285391) (lf 4093911069) (lf 4093911069)) (node (lf 136351858475176) (lf 1835110) (lf 136351858475176) (lf 136351858475176)) (lf 12617996333166656798742) (lf 69826438324303)) (node (node (lf 55528894275619) (lf 1089638) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866551) (lf 123709890977949) (lf 140754468700348))) (node (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (node (lf 7315267629) (lf 16912621692) (lf 7315267629) (lf 7315267629)) (lf 1663051) (lf 59930162520133)) (node (node (lf 47832446984211) (lf 3342667) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363446580124630417428) (lf 119859250413626) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 123709085556937) (lf 1941613)) (node (node (lf 8117414157133615939732) (lf 3473785) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104466155389082) (lf 17046683750) (lf 104466155389082) (lf 104466155389082)) (lf 123709622509781) (lf 1974385)) (node (node (lf 125906229502117) (lf 1105944) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969377509408) (lf 9298167940976811278492) (lf 17114718431)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 15301927012) (lf 819750800901554310) (lf 819750800901554310)) (lf 55531042086981) (lf 140202833862863)) (node (node (lf 663569) (lf 3244331) (lf 663569) (lf 663569)) (node (lf 3154468903) (lf 100066832859176) (lf 3154468903) (lf 3154468903)) (lf 1053962173398212802) (lf 61029808365607)) (node (node (lf 84628054252200188107210760) (lf 3440987) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639127) (lf 117661971955796) (lf 12416639127) (lf 12416639127)) (lf 51132995624981) (lf 132507057873069)) (node (node (lf 12819095703) (lf 1105925) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 52232909905947) (lf 2089209))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 828759099802157192) (lf 11275477032) (lf 828759099802157192) (lf 828759099802157192)) (lf 8412670172896167501956) (lf 123710025179345)) (node (node (lf 10403094675) (lf 3408183) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 109963242962996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480325) (lf 8121000009)) (node (node (lf 120407194820755) (lf 3457381) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279119913) (lf 136353804124246) (lf 66524279119913) (lf 66524279119913)) (lf 118761551593620) (lf 9298240007368015970476)) (node (node (lf 6644080675) (lf 13422862408) (lf 6644080675) (lf 6644080675)) (lf 4228309039) (lf 51133398294605) (lf 68726792364093))) (node (node (node (lf 630813) (lf 3277077) (lf 630813) (lf 630813)) (node (lf 129205167022243) (lf 1835153) (lf 129205167022243) (lf 129205167022243)) (lf 99135164195684672269221896) (lf 9445746396616225063072)) (node (node (lf 117110136283283) (lf 3391811) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 119858981978166) (lf 3557187619) (lf 3557187619)) (lf 14966972619) (lf 13355938164705535475754)) (node (node (lf 6241624093) (lf 3482023) (lf 6241624093) (lf 6241624093)) (node (lf 11584834534455804051482) (lf 16913268860) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1777753) (lf 110620845065368920025317422)) (node (node (lf 88253503491431971867082756) (lf 16107217008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 860289795624386718) (lf 139103053766861) (lf 69826438225983))) (node (node (node (lf 647215) (lf 3522847) (lf 647215) (lf 647215)) (node (lf 11879686315) (lf 12080021528) (lf 11879686315) (lf 11879686315)) (lf 58829979607107) (lf 6778560549)) (node (node (lf 100615985488019) (lf 3375445) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973625493) (lf 128655343566906) (lf 101716973625493) (lf 101716973625493)) (lf 8265082710607389065360) (lf 62129722712109)) (node (node (lf 4228128799) (lf 3219847) (lf 4228128799) (lf 4228128799)) (node (lf 4094124061) (lf 139653681234026) (lf 4094124061) (lf 4094124061)) (lf 136904298930391) (lf 141303419363565)) (node (node (lf 1368103) (lf 12080701492) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 52232909938767) (lf 141304359002361))))) (node (node (node (node (node (lf 548869) (lf 141304224751857) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 13422362631) (lf 56628540153895) (lf 56628540153895)) (lf 97322144410151951708749891) (lf 69825364418639)) (node (node (lf 1302663) (lf 3293473) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 14362001432) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 15839568036)) (node (node (lf 18143619768341) (lf 3359063) (lf 18143619768341) (lf 18143619768341)) (node (lf 103366241058964) (lf 116561655005256) (lf 103366241058964) (lf 103366241058964)) (lf 5704933443) (lf 68726792478765)) (node (node (lf 4228112407) (lf 3473789) (lf 4228112407) (lf 4228112407)) (node (lf 68723570860077) (lf 139654620758136) (lf 68723570860077) (lf 68723570860077)) (lf 136904298930377) (lf 132507057660081))) (node (node (node (lf 73733) (lf 3326211) (lf 73733) (lf 73733)) (node (lf 3825541159) (lf 16107044871) (lf 3825541159) (lf 3825541159)) (lf 125907571876035) (lf 140202699612367)) (node (node (lf 1204243) (lf 3244337) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 119858042454056) (lf 7449600047) (lf 7449600047)) (lf 6241755205) (lf 6913040457)) (node (node (lf 50031738707987) (lf 3277149) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136309) (lf 128657088397396) (lf 66524279136309) (lf 66524279136309)) (lf 12544200349672429731908) (lf 139104127639725)) (node (node (lf 2214846489) (lf 196613) (lf 2214846489) (lf 2214846489)) (lf 139100905971869) (lf 12765570287405265141786) (lf 1761463))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833058) (lf 12482723857) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687883331) (lf 123709890961617)) (node (node (lf 46730922074131) (lf 3391803) (lf 46730922074131) (lf 46730922074131)) (node (lf 7583703085) (lf 125356405981236) (lf 7583703085) (lf 7583703085)) (lf 7449747535) (lf 7583899689)) (node (node (lf 981886983952629915) (lf 3359083) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279021593) (lf 14630568026) (lf 66524279021593) (lf 66524279021593)) (lf 48934106488855) (lf 69826572574827)) (node (node (lf 6644129827) (lf 14630469637) (lf 6644129827) (lf 6644129827)) (lf 69823216705591) (lf 68725718556749) (lf 1711436585126035516))) (node (node (node (lf 1679505) (lf 3375385) (lf 1679505) (lf 1679505)) (node (lf 1053944579064422562) (lf 15704342545) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 119311039013001) (lf 7181492323)) (node (node (lf 954862087519248516) (lf 3227973) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3959840803) (lf 131953610063926) (lf 3959840803) (lf 3959840803)) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 14832345243) (lf 3506547) (lf 14832345243) (lf 14832345243)) (node (lf 103916399583387) (lf 136354743648356) (lf 103916399583387) (lf 103916399583387)) (lf 48934106505241) (lf 140203907735727)) (node (node (lf 125905424130211) (lf 17046683653) (lf 125905424130211) (lf 125905424130211)) (lf 4228358177) (lf 139103322218701) (lf 1720444884026638398)))) (node (node (node (node (lf 9518817198302440767492) (lf 1157564759124410608) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 14362001415) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 111063963566275) (lf 123710025195735)) (node (node (lf 1695903) (lf 3309861) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 835608) (lf 15906349229) (lf 15906349229)) (lf 129207314784459) (lf 7449927779)) (node (node (lf 48932092846103) (lf 3490135) (lf 48932092846103) (lf 48932092846103)) (node (lf 11437260579666835947558) (lf 125357748158536) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5839151123) (lf 68726792429645)) (node (node (lf 10805829787) (lf 3383707) (lf 10805829787) (lf 10805829787)) (lf 8389107765) (lf 52233044189267) (lf 9445818464107209818288))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 101716705222821) (lf 16912449543) (lf 101716705222821) (lf 101716705222821)) (lf 117111747322053) (lf 9371954918371161194654)) (node (node (lf 5570207763) (lf 3375413) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 128654135607336) (lf 16040468655) (lf 16040468655)) (lf 13758980293) (lf 7584145449)) (node (node (lf 87421711769747) (lf 3244383) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772715033) (lf 139652204838996) (lf 31339772715033) (lf 31339772715033)) (lf 12544200349672429617172) (lf 139104396091597)) (node (node (lf 88521290514576) (lf 12080021509) (lf 88521290514576) (lf 88521290514576)) (lf 1135011022429847708) (lf 122610245001371) (lf 206716306915384))) (node (node (node (lf 756683911430455428) (lf 3260687) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204361732267) (lf 14227767313) (lf 129204361732267) (lf 129204361732267)) (lf 118210990497987) (lf 141302345441489)) (node (node (lf 46732801155093) (lf 3277117) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849705) (lf 136351522422836) (lf 132503030849705) (lf 132503030849705)) (lf 7449731143) (lf 61030211084363)) (node (node (lf 1946378261) (lf 3195245) (lf 1946378261) (lf 1946378261)) (node (lf 136901614280873) (lf 138553095848026) (lf 136901614280873) (lf 136901614280873)) (lf 12617996333166656897094) (lf 69826438324327)) (node (node (lf 93469629776035) (lf 15301640197) (lf 93469629776035) (lf 93469629776035)) (lf 69823216672799) (lf 123709890978005) (lf 141304224522429))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 16643981329) (lf 7315234859) (lf 7315234859)) (lf 972888033719779464) (lf 7181459491)) (node (node (lf 47830836387863) (lf 3539273) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538661834773) (lf 109963645616186) (lf 33538661834773) (lf 33538661834773)) (lf 123709085573321) (lf 1071986469458493610)) (node (node (lf 12684861589) (lf 3408249) (lf 12684861589) (lf 12684861589)) (node (lf 104466222637210) (lf 16107044966) (lf 104466222637210) (lf 104466222637210)) (lf 66526426865689) (lf 1144046262788374702)) (node (node (lf 99517413531813) (lf 1105937) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969646010416) (lf 9298167940976811344076) (lf 17249067199)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 1835015) (lf 100617059377319) (lf 100617059377319)) (lf 55531042021443) (lf 123710025162959)) (node (node (lf 139273) (lf 3309863) (lf 139273) (lf 139273)) (node (lf 3288719399) (lf 16912449560) (lf 3288719399) (lf 3288719399)) (lf 129207314768067) (lf 7449927719)) (node (node (lf 84628054144109948558278664) (lf 3277145) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11437260579116744491030) (lf 136352864600136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 51133264076883) (lf 132507057873125)) (node (node (lf 10671579287) (lf 3506559) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 51133398278171) (lf 811059))) (node (node (node (lf 1105927) (lf 3178761) (lf 1105927) (lf 1105927)) (node (lf 792726454291169416) (lf 196625) (lf 792726454291169416) (lf 792726454291169416)) (lf 7822338331541218279556) (lf 123710025212121)) (node (node (lf 5570256915) (lf 3506485) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 139649252048936) (lf 12819226791) (lf 12819226791)) (lf 14832771277) (lf 8121098341)) (node (node (lf 120407060603027) (lf 3514795) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825639449) (lf 14362132566) (lf 3825639449) (lf 3825639449)) (lf 121510330671253) (lf 9298240007368016167116)) (node (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 4228341807) (lf 120960977551514) (lf 141303956054201))) (node (node (node (lf 630801) (lf 3490067) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 14630469649) (lf 102816082649251) (lf 102816082649251)) (lf 963883583311200390) (lf 9445746397716005191840)) (node (node (lf 83418980840616371454885892) (lf 3440961) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1080961228892078224) (lf 109963377180726) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14966989007) (lf 59930564976683)) (node (node (lf 6241394717) (lf 3309935) (lf 6241394717) (lf 6241394717)) (node (lf 1531963) (lf 15705309290) (lf 1531963) (lf 1531963)) (lf 12617996332616565440534) (lf 69826438324271)) (node (node (lf 29140078370853) (lf 15704342533) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 121510733455565) (lf 139104060407996))) (node (node (node (lf 647185) (lf 3293467) (lf 647185) (lf 647185)) (node (lf 4094009381) (lf 17046683665) (lf 4094009381) (lf 4094009381)) (lf 58829979623499) (lf 59930162520101)) (node (node (lf 47832447049751) (lf 3490127) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464594523139899412) (lf 15033909306) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 132505178579145) (lf 62129722712165)) (node (node (lf 1302559) (lf 3506553) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 119311441764553) (lf 7584194641)) (node (node (lf 6641602578041397330052) (lf 11274616839) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441184869865881632) (lf 9298154428528259072156) (lf 17114718399)))) (node (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 835591) (lf 1384489) (lf 1384489)) (lf 97926090784102505085681668) (lf 140202833862815)) (node (node (lf 1187977) (lf 3260715) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 1679437) (lf 56631493189671)) (node (node (lf 84628054252200188107194376) (lf 3490139) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 855785096552431766) (lf 119860995244116) (lf 855785096552431766) (lf 855785096552431766)) (lf 51133264076869) (lf 139104127639781)) (node (node (lf 14966579351) (lf 1089543) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 12765570287955625001034) (lf 2040023))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 12080021521) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 141302345490649)) (node (node (lf 10403111059) (lf 3424567) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 15906611405) (lf 8120999977)) (node (node (lf 120409073901723) (lf 3408231) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279119897) (lf 138552827412566) (lf 66524279119897) (lf 66524279119897)) (lf 120960574849172) (lf 9298226494919463764140)) (node (node (lf 2886000675) (lf 14227767301) (lf 2886000675) (lf 2886000675)) (lf 4228309023) (lf 68725718605909) (lf 208915598770268))) (node (node (node (lf 630829) (lf 3162391) (lf 630829) (lf 630829)) (node (lf 837765199746654370) (lf 15301640209) (lf 837765199746654370) (lf 837765199746654370)) (lf 110514274869385) (lf 6913040483)) (node (node (lf 117110136348821) (lf 3457347) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 15033876534) (lf 3557187603) (lf 3557187603)) (lf 16040714443) (lf 13355929156955920744490)) (node (node (lf 85837127663781805736280084) (lf 3359091) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11584834534455803985946) (lf 17047486590) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 48934106603593) (lf 140203907735787)) (node (node (lf 88255274378863047984037892) (lf 16643981317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1144019321196298414) (lf 139103053766813) (lf 210015244632158))) (node (node (node (lf 9961593105864873607174) (lf 3178785) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234469) (lf 12214255640) (lf 11611234469) (lf 11611234469)) (lf 12175256455500821782594) (lf 59930162274341)) (node (node (lf 819742003734659206) (lf 3391829) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103915996881045) (lf 131953878499386) (lf 103915996881045) (lf 103915996881045)) (lf 8855378520966094717072) (lf 68726792478821)) (node (node (lf 6375612447) (lf 3375485) (lf 6375612447) (lf 6375612447)) (node (lf 8389107771) (lf 136355548954736) (lf 8389107771) (lf 8389107771)) (lf 136903762043081) (lf 132507192107217)) (node (node (lf 30239321546787) (lf 12214255623) (lf 30239321546787) (lf 30239321546787)) (lf 6644342851) (lf 69825364451415) (lf 141304359002353))))) (node (node (node (node (node (lf 286727) (lf 141304224751841) (lf 286727) (lf 286727)) (node (lf 30239724199971) (lf 13422878792) (lf 30239724199971) (lf 30239724199971)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 1433735) (lf 3178789) (lf 1433735) (lf 1433735)) (node (lf 15906250925) (lf 14630469656) (lf 15906250925) (lf 15906250925)) (lf 129206509478091) (lf 15369535652)) (node (node (lf 31337759301653) (lf 3408215) (lf 31337759301653) (lf 31337759301653)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (lf 5704933395) (lf 68727060930661)) (node (node (lf 6375596055) (lf 3506557) (lf 6375596055) (lf 6375596055)) (node (lf 68723570860061) (lf 139654889193596) (lf 68723570860061) (lf 68723570860061)) (lf 1117012018962530504) (lf 1153054011731837136))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 16107233392) (lf 3288670245) (lf 3288670245)) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 1543675923) (lf 3309873) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 15033761832) (lf 11879702699) (lf 11879702699)) (lf 7315497029) (lf 6913040425)) (node (node (lf 10404224882845128286226) (lf 3342685) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825655849) (lf 131955623329876) (lf 3825655849) (lf 3825655849)) (lf 12544200349672429731860) (lf 139104396091621)) (node (node (lf 2214830105) (lf 1089560) (lf 2214830105) (lf 2214830105)) (lf 851282596235411612) (lf 122610379350219) (lf 139654621479094))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 10994736874783114616866) (lf 12483436602) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687948871) (lf 141302345474265)) (node (node (lf 46732801122323) (lf 3440955) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583703081) (lf 12080431156) (lf 7583703081) (lf 7583703081)) (lf 6375989323) (lf 8120770601)) (node (node (lf 981886983818403986) (lf 3391851) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107974313) (lf 128657491050586) (lf 101717107974313) (lf 101717107974313)) (lf 52232641470487) (lf 69826572574823)) (node (node (lf 11208532131) (lf 14630821978) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 68725718556701) (lf 1711436585126035516))) (node (node (node (lf 1286277) (lf 3408153) (lf 1286277) (lf 1286277)) (node (lf 1417261) (lf 15704662122) (lf 1417261) (lf 1417261)) (lf 972891882211819716) (lf 6913024067)) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 3959840787) (lf 136351656640566) (lf 3959840787) (lf 3959840787)) (lf 1712209) (lf 131407411765419)) (node (node (lf 10805813397) (lf 3539315) (lf 10805813397) (lf 10805813397)) (node (lf 105015911211163) (lf 138553766936676) (lf 105015911211163) (lf 105015911211163)) (lf 66526426882073) (lf 140203773485263)) (node (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (lf 4094107697) (lf 139103322218653) (lf 1720444884026638398)))) (node (node (node (node (lf 1204357) (lf 1157564759124410592) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 14362402902) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 123710025195727)) (node (node (lf 1695919) (lf 3162407) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 15704342552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416439491) (lf 6913024071)) (node (node (lf 48930482233365) (lf 3539287) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437260579666835947542) (lf 13422608456) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6107586627) (lf 68726792429613)) (node (node (lf 10805829783) (lf 3408255) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 52233044189259) (lf 1153054011731607728))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 97318121808009) (lf 16912539772) (lf 97318121808009) (lf 97318121808009)) (lf 125907840344261) (lf 9371954918371161129118)) (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 131952670539816) (lf 11745452199) (lf 11745452199)) (lf 14832738507) (lf 8121016393)) (node (node (lf 102815008792731) (lf 3277151) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136297) (lf 119861129461846) (lf 66524279136297) (lf 66524279136297)) (lf 121510599237829) (lf 139104396091565)) (node (node (lf 123156108132496) (lf 12080685108) (lf 123156108132496) (lf 123156108132496)) (lf 1135011022027194524) (lf 122060556427466) (lf 17249018073))) (node (node (node (lf 900799099506311300) (lf 3293455) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102815948431523) (lf 14228267092) (lf 102815948431523) (lf 102815948431523)) (lf 118211393167559) (lf 141302345441441)) (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833321) (lf 138550545711156) (lf 132503030833321) (lf 132503030833321)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 6241361947) (lf 3309933) (lf 6241361947) (lf 6241361947)) (node (lf 101717040857256) (lf 139652607492186) (lf 101717040857256) (lf 101717040857256)) (lf 12617996333166656897046) (lf 61030076833871)) (node (node (lf 1351717) (lf 15301910628) (lf 1351717) (lf 1351717)) (lf 105015911309487) (lf 123709890977997) (lf 140754468831452))) (node (node (node (lf 918828892453732484) (lf 3195163) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 16644186232) (lf 3288703013) (lf 3288703013)) (lf 972891882211819656) (lf 1876069)) (node (node (lf 47832447000599) (lf 3162443) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464596172608782372) (lf 116560715481146) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 132505178595529) (lf 129758144315562)) (node (node (lf 14832345237) (lf 3424633) (lf 14832345237) (lf 14832345237)) (node (lf 855787295844155546) (lf 16643981414) (lf 855787295844155546) (lf 855787295844155546)) (lf 66526426767385) (lf 1144046262788145326)) (node (node (lf 125905692598437) (lf 1187975) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969646010400) (lf 8265136760400524181660) (lf 141304358887647)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 1835143) (lf 100617059360931) (lf 100617059360931)) (lf 46734412161093) (lf 140202833862871)) (node (node (lf 270353) (lf 3162411) (lf 270353) (lf 270353)) (node (lf 4228259887) (lf 17046683672) (lf 4228259887) (lf 4228259887)) (lf 981897982156300482) (lf 6912794663)) (node (node (lf 84628054252200188107210772) (lf 3359067) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819308727) (lf 138551887888456) (lf 12819308727) (lf 12819308727)) (lf 48933972369429) (lf 139104396091627)) (node (node (lf 12819095707) (lf 3539327) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 51133398212635) (lf 679987))) (node (node (node (lf 73735) (lf 3211529) (lf 73735) (lf 73735)) (node (lf 828755251310133384) (lf 1187864) (lf 828755251310133384) (lf 828755251310133384)) (lf 8412634141899923931268) (lf 123710025212113)) (node (node (lf 82814444134824463330082835) (lf 3522869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 100067638165556) (lf 16040452263) (lf 16040452263)) (lf 15906513101) (lf 7584129097)) (node (node (lf 120409073885339) (lf 3391845) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639541) (lf 128657222615126) (lf 8120639541) (lf 8120639541)) (lf 120960776315076) (lf 9298240007368016167084)) (node (node (lf 2885984291) (lf 12483338298) (lf 2885984291) (lf 2885984291)) (lf 4228341791) (lf 122060489179290) (lf 140754200232120))) (node (node (node (lf 630789) (lf 3178773) (lf 630789) (lf 630789)) (node (lf 129204361715875) (lf 14630920282) (lf 129204361715875) (lf 129204361715875)) (lf 1646665) (lf 9445746397716005126304)) (node (node (lf 99516339626131) (lf 3522881) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 116560447045686) (lf 3691421747) (lf 3691421747)) (lf 16040730831) (lf 61030076801067)) (node (node (lf 4093878293) (lf 3342703) (lf 4093878293) (lf 4093878293)) (node (lf 33539064487979) (lf 16107962480) (lf 33539064487979) (lf 33539064487979)) (lf 14967054551) (lf 69826438291535)) (node (node (lf 55528894308389) (lf 15704563818) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866527) (lf 139103053766869) (lf 1153060608667254972))) (node (node (node (lf 385055) (lf 3522845) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 17046839422) (lf 7315234853) (lf 7315234853)) (lf 58829174300739) (lf 7315693637)) (node (node (lf 84022336846697872777953286) (lf 3178833) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363464596172608667668) (lf 125356808634426) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 132506252353741) (lf 68727060930667)) (node (node (lf 2214846491) (lf 3539321) (lf 2214846491) (lf 2214846491)) (node (lf 4094124085) (lf 136355146301546) (lf 4094124085) (lf 4094124085)) (lf 136903762043093) (lf 7584194609)) (node (node (lf 8412490009117514285188) (lf 11275395112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1597507) (lf 9298167940976408625308) (lf 17114587327)))) (node (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 1106022) (lf 26940786663461) (lf 26940786663461)) (lf 97926681079912863791333380) (lf 122610245099727)) (node (node (lf 1319057) (lf 3309867) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 109962437656616) (lf 7449468971) (lf 7449468971)) (lf 5167996997) (lf 13208364209366475784230)) (node (node (lf 1269787) (lf 3539291) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 15034122324) (lf 1515577) (lf 1515577)) (lf 51133264076821) (lf 130307900350669)) (node (node (lf 14966841503) (lf 139269) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 12765570287955625000986) (lf 2039991))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 12080783412) (lf 58827831877675) (lf 58827831877675)) (lf 47833655337027) (lf 123710025179297)) (node (node (lf 84672462880915) (lf 3506487) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719401) (lf 117659824472116) (lf 3288719401) (lf 3288719401)) (lf 8707854109071898132676) (lf 6778593321)) (node (node (lf 120409073868947) (lf 3424615) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825541145) (lf 139652339056726) (lf 3825541145) (lf 3825541145)) (lf 990910679573102740) (lf 9298240007367613317292)) (node (node (lf 3422871587) (lf 14228168788) (lf 3422871587) (lf 3422871587)) (lf 8523341879) (lf 51133398294557) (lf 208915598770236))) (node (node (node (lf 9887797121271134814212) (lf 3211543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 15302008932) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119310502125705) (lf 7181475939)) (node (node (lf 810733704834072708) (lf 3490115) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959873587) (lf 125356540198966) (lf 3959873587) (lf 3959873587)) (lf 14966972615) (lf 13355938164155175485482)) (node (node (lf 10805813403) (lf 3391859) (lf 10805813403) (lf 10805813403)) (node (lf 11584825526706189451290) (lf 15301656676) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 66526426882133) (lf 132507192090831)) (node (node (lf 88255274414894044227608580) (lf 16644087928) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1144019321196298398) (lf 123709890928845) (lf 210015244632126))) (node (node (node (lf 1302673) (lf 3211553) (lf 1302673) (lf 1302673)) (node (lf 12684992683) (lf 12482723864) (lf 12684992683) (lf 12684992683)) (lf 12175328513094859710530) (lf 13134568224772871192612)) (node (node (lf 963857191810515078) (lf 3424597) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103366442524836) (lf 136351925076026) (lf 103366442524836) (lf 103366442524836)) (lf 8855446076609906966672) (lf 59930565189709)) (node (node (lf 2080595991) (lf 3391869) (lf 2080595991) (lf 2080595991)) (node (lf 33539064504365) (lf 138554572243056) (lf 33539064504365) (lf 33539064504365)) (lf 123709622493385) (lf 141303419363537)) (node (node (lf 56627600613411) (lf 12214919222) (lf 56627600613411) (lf 56627600613411)) (lf 5033746499) (lf 52232909938719) (lf 141304359002337))))) (node (node (node (node (node (lf 286739) (lf 141304224686305) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 14227767303) (lf 56628540137507) (lf 56628540137507)) (lf 13624713411) (lf 12913148743045081579550)) (node (node (lf 1695879) (lf 3195173) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 1835032) (lf 12684992677) (lf 12684992677)) (lf 120410282221763) (lf 129757741613220)) (node (node (lf 48929945346069) (lf 3424599) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307680279) (lf 119860189937736) (lf 34638307680279) (lf 34638307680279)) (lf 6107619411) (lf 68727060930637)) (node (node (lf 6375858207) (lf 3539325) (lf 6375858207) (lf 6375858207)) (lf 4094074925) (lf 1117015867454570696) (lf 1153054011731837104))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 3288670217) (lf 16643981319) (lf 3288670217) (lf 3288670217)) (lf 125907840311491) (lf 9371954918371161194702)) (node (node (lf 1812111379) (lf 3162419) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 125355600674856) (lf 11879702695) (lf 11879702695)) (lf 7315628109) (lf 8121098343)) (node (node (lf 10404368998033204142098) (lf 3162463) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825655833) (lf 136353669906516) (lf 3825655833) (lf 3825655833)) (lf 12544182333624451366932) (lf 132507057823949)) (node (node (lf 10625473221738958618640) (lf 11274616837) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1135011022429913260) (lf 122610379350171) (lf 2039929))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218878664867) (lf 13422362641) (lf 96218878664867) (lf 96218878664867)) (lf 98531217785703672605851654) (lf 141302345474257)) (node (node (lf 29139004497941) (lf 3506491) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494582086001678942224) (lf 128654940913716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7449731147) (lf 13282196226605524254760)) (node (node (lf 1286173) (lf 3441003) (lf 1286173) (lf 1286173)) (node (lf 136901614297269) (lf 131956025983066) (lf 136901614297269) (lf 136901614297269)) (lf 47834326425623) (lf 69826572574799)) (node (node (lf 11476967587) (lf 1835013) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 12839352759550854397980) (lf 141304224653533))) (node (node (node (lf 1417373) (lf 3490073) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 16107044881) (lf 3288703019) (lf 3288703019)) (lf 7969930299079227113608) (lf 6913024035)) (node (node (lf 30238247673875) (lf 3342663) (lf 30238247673875) (lf 30238247673875)) (node (lf 92484965266054652776169490) (lf 138550679928886) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12396576851988690042896) (lf 130857723322570)) (node (node (lf 12684894365) (lf 3252619) (lf 12684894365) (lf 12684894365)) (node (lf 855787295844155546) (lf 139653278580836) (lf 855787295844155546) (lf 855787295844155546)) (lf 66526426865737) (lf 140203773485231)) (node (node (lf 125905692565667) (lf 139271) (lf 125905692565667) (lf 125905692565667)) (lf 4094042145) (lf 139103053717709) (lf 17249067247)))) (node (node (node (node (lf 1335429) (lf 1157564759124345056) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 14630469639) (lf 96218610196643) (lf 96218610196643)) (lf 46734143692867) (lf 140202833862875)) (node (node (lf 927837191354318982) (lf 3211559) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 16107044888) (lf 1433647) (lf 1433647)) (lf 129206509461699) (lf 6913024039)) (node (node (lf 48932092846101) (lf 3178841) (lf 48932092846101) (lf 48932092846101)) (node (lf 11437233557518980268054) (lf 128656283091016) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6107586579) (lf 110016382146554406048989228)) (node (node (lf 12819112095) (lf 3441023) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 52233044189211) (lf 1153054011597390000))) (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 101716705222793) (lf 17046683655) (lf 101716705222793) (lf 101716705222793)) (lf 125908377215173) (lf 9371954918370892693662)) (node (node (lf 3422740499) (lf 3424565) (lf 3422740499) (lf 3422740499)) (node (lf 12819226795) (lf 136350717116456) (lf 12819226795) (lf 12819226795)) (lf 15906480331) (lf 8121016361)) (node (node (lf 120407194837147) (lf 3318163) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136281) (lf 15034138710) (lf 66524279136281) (lf 66524279136281)) (lf 121510599237781) (lf 139104127590605)) (node (node (lf 123156108116112) (lf 12214255621) (lf 123156108116112) (lf 123156108116112)) (lf 1564735) (lf 122060556427418) (lf 17249018041))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 14362001425) (lf 129204227498147) (lf 129204227498147)) (lf 927851487757353094) (lf 9445746397716005191888)) (node (node (lf 83417800140907063963435012) (lf 3375425) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 797232803100295312) (lf 139650057355316) (lf 797232803100295312) (lf 797232803100295312)) (lf 100949364644900102929465414) (lf 59930565173323)) (node (node (lf 2214830101) (lf 3342701) (lf 2214830101) (lf 2214830101)) (node (lf 136351858475188) (lf 15302656100) (lf 136351858475188) (lf 136351858475188)) (lf 12617969311018801217558) (lf 61030076833839)) (node (node (lf 29139809902627) (lf 835589) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309471) (lf 139103322218715) (lf 140754468831420))) (node (node (node (lf 253969) (lf 3244315) (lf 253969) (lf 253969)) (node (lf 4094042157) (lf 16912449553) (lf 4094042157) (lf 4094042157)) (lf 972891882211803272) (lf 7315693667)) (node (node (lf 30238650327059) (lf 3195211) (lf 30238650327059) (lf 30238650327059)) (node (lf 11363464596172608782356) (lf 117660227125306) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 132506252353743) (lf 130857655943338)) (node (node (lf 14832607389) (lf 3449251) (lf 14832607389) (lf 14832607389)) (node (lf 103366643761306) (lf 16912449638) (lf 103366643761306) (lf 103366643761306)) (lf 12691760790363645214744) (lf 1144045712696787118)) (node (node (lf 125906229469349) (lf 196615) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969645944864) (lf 9298167940976811344028) (lf 141304358756543)))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 819750800968704134) (lf 15301640199) (lf 819750800968704134) (lf 819750800968704134)) (lf 55531042054213) (lf 123710025162911)) (node (node (lf 401425) (lf 3195179) (lf 401425) (lf 401425)) (node (lf 7449485359) (lf 98967321215016) (lf 7449485359) (lf 7449485359)) (lf 1053955576194228418) (lf 61029808365639)) (node (node (lf 84628054252196339615170568) (lf 3391835) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416639143) (lf 139651399532616) (lf 12416639143) (lf 12416639143)) (lf 51132995625029) (lf 132507057873101)) (node (node (lf 14966579355) (lf 57349) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 52232909905995) (lf 203416228479026))) (node (node (node (lf 188423) (lf 3227913) (lf 188423) (lf 188423)) (node (lf 828759099802173576) (lf 11274616849) (lf 828759099802173576) (lf 828759099802173576)) (lf 8412670172895966150788) (lf 141302345490653)) (node (node (lf 10134659219) (lf 3359031) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (lf 14832738501) (lf 7584129065)) (node (node (lf 102815008776339) (lf 3424613) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638497305) (lf 131955757547606) (lf 31339638497305) (lf 31339638497305)) (lf 120960776315028) (lf 8855504637150434525356)) (node (node (lf 3422855203) (lf 13422362629) (lf 3422855203) (lf 3422855203)) (lf 8523341883) (lf 1810525) (lf 2072701))) (node (node (node (lf 368669) (lf 3227925) (lf 368669) (lf 368669)) (node (lf 129205167055019) (lf 1835025) (lf 129205167055019) (lf 129205167055019)) (lf 40136939708425) (lf 9445746397715736690848)) (node (node (lf 117108525670547) (lf 3547567) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 117659958689846) (lf 3959857203) (lf 3959857203)) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 6241361941) (lf 3457393) (lf 6241361941) (lf 6241361941)) (node (lf 11584834534455804051498) (lf 16644833400) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 999917878962077846) (lf 69826438291503)) (node (node (lf 55528894341157) (lf 16107044869) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833775) (lf 121510733455517) (lf 2089087))) (node (node (node (lf 647199) (lf 3490079) (lf 647199) (lf 647199)) (node (lf 7315365933) (lf 11274616856) (lf 7315365933) (lf 7315365933)) (lf 58829979639883) (lf 7315693605)) (node (node (lf 84023517438318590189256710) (lf 3342673) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 12483084346) (lf 103916265447573) (lf 103916265447573)) (lf 132506252353737) (lf 62129722712141)) (node (node (lf 2214846487) (lf 3187075) (lf 2214846487) (lf 2214846487)) (node (lf 4094124077) (lf 138554169589866) (lf 4094124077) (lf 4094124077)) (lf 123709622509769) (lf 13577312605488510795824)) (node (node (lf 8412526040113556504708) (lf 12080021511) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4765294659) (lf 1826911) (lf 1153061708313116862)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 15704342535) (lf 26940786663433) (lf 26940786663433)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 116559507521576) (lf 4228243495) (lf 4228243495)) (lf 7315497035) (lf 7584145509)) (node (node (lf 50031738724379) (lf 3178845) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825655861) (lf 125358553464916) (lf 3825655861) (lf 3825655861)) (lf 48933972254741) (lf 130307900350637)) (node (node (lf 8191210140627843104918) (lf 1187845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 12765570287955624935450) (lf 2089175))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 12214255633) (lf 58827831894059) (lf 58827831894059)) (lf 47834058006599) (lf 141302345490641)) (node (node (lf 1220629) (lf 3522871) (lf 1220629) (lf 1220629)) (node (lf 7583703087) (lf 119858847760436) (lf 7583703087) (lf 7583703087)) (lf 1695823) (lf 8121098313)) (node (node (lf 837756402579759250) (lf 3457383) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639529) (lf 15034171482) (lf 8120639529) (lf 8120639529)) (lf 1761367) (lf 1957999)) (node (node (lf 6644097059) (lf 14362001413) (lf 6644097059) (lf 6644097059)) (lf 8523341871) (lf 68725718605901) (lf 208915598639164))) (node (node (node (lf 1286289) (lf 3227927) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 835601) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013061) (lf 6778806339)) (node (node (lf 954848892909928580) (lf 3178821) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691405347) (lf 12214648886) (lf 3691405347) (lf 3691405347)) (lf 16040714439) (lf 131407546245323)) (node (node (lf 10537361557) (lf 3424627) (lf 10537361557) (lf 10537361557)) (node (lf 11584834533905444192282) (lf 128658162139236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 48934106603545) (lf 132507192090799)) (node (node (lf 95119098552483) (lf 16912449541) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196232862) (lf 139103322218709) (lf 210015244501054))) (node (node (node (lf 1433745) (lf 3244321) (lf 1433745) (lf 1433745)) (node (lf 15906218155) (lf 13422362648) (lf 15906218155) (lf 15906218155)) (lf 12175328519692063703115) (lf 130307497435301)) (node (node (lf 963870385950048390) (lf 3490133) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103366442524820) (lf 138550948364346) (lf 103366442524820) (lf 103366442524820)) (lf 5839167571) (lf 59930565189677)) (node (node (lf 4228112411) (lf 3416479) (lf 4228112411) (lf 4228112411)) (node (lf 33539064504349) (lf 139654083887216) (lf 33539064504349) (lf 33539064504349)) (lf 136904298930389) (lf 141303419347153)) (node (node (lf 30239724216359) (lf 12482723847) (lf 30239724216359) (lf 30239724216359)) (lf 6644359235) (lf 69825364451407) (lf 141304358969569))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3334085805501da26bc4e787a113c6276c0138025004623a44d587ab12d225ac4b98831104e20b44c488ad126a219c17882f5187e046c3c9837307c60e2c4d987dd13be271c3a28c13100e275a474c9db139e330c3d54055937e01546388ccd13b60cec085882b804e009416a8c5e903f07bc274c7130d0501564df805518e1130e26084c281d314cc181405581ca042c66689db01d2265c19789bf0f3e273c4f183bd137e01544ce8029004a008c3d58c6112d225ac4b88973108a212c4188827105620b440a881f131223ec474886711ea24b43ee87df02361d143aa85f70342275c30389c709d230c44dd85710aae195c21d84f71975249e4bb8926932f26ac66689db01d2042c072899713be0cbc3d58969106226244e387fd100e278c4eb83bd192d265e4ed832f137e00a401287ab12d225ac4188827116e262447d89c718aa15c42bb89bb136e149c6188795132e278c40086bf13ad265e4ce8997077a1f743ef830b099a181c150884f9262209603d8825109d315601189db065e1eac4e38971105623a44b5882711f625a441889890f6e26fc02a899d00521e7c4f1880b077a1dc462a87df0bee13342ab89cf08763184422884b102a207c47a892d09d2181c22c8c31199133461c08358999b33340768cd09827267c01480270042304c3e787d102c61bc425d806d0cfa1cc44e54cd38f2a149a65ec405089d042e65e810a995f0e6c3e94c9f827a0dc264ec72700d9312e3ed873f0f19042e66689db137e1e7c4f1810b195e327464f89df18e21e7c4f1856d136e15ac4dd810b189532be4df83bd18e132764ed879f13c615b44db856b137632744ef8c4b18e31e8c4d74c4b939e32bc4d58c7107161a4c6254cd18f3a26ba667c7550fb533363cd89be999733043df4cc392d6209c47d8cc2999326dc65789ba998f10bc3404cc58e4e1e3a659c72b1965330e64489bb0d5a32bc4db4cc1975a22ba65fcbad11f932f607689af0aca1e744ed4cbb88b226da65cc2b3011d2f765ee8988996f32d446844c389861f6a65ac97f115932ce396806c996324cc4334caf8d421abc4e58b9f134d32b63a5869c99571774654c42b0a69329e45b898b119d20a6414896c994b1a4c3ee4ca3913e21ae4bb886a993b15642b5856d1376271c64e89b6994325b44b788d2992f325c3ee4c9f8ab2267c010856b0ada26ec4e389b70bbe14d429b842b0fa21f340b5828b00d9327640385df13ae14d421786b31395326e0ce83e099331f7c26687dc908f01ec093884710db25e44364c8f991e22aa64bc745139d32562a584cb0fb5324e3a387da992325a42fd8c8f906226243ef4c8d87360daa645c2fb0d0d322601480251905304e4cf80211825321e0f78682990b10c40364c8389fe149a640c37b0f7d31fe3cb88ab1316256a63ec4250a6931ee398806c98f325ac63bc97f12f931d6413897d0f7d31ce62288aa986300a40128c3098e3009c01282d505e20c2c637cbc7115531864ce89970f5625a441889890fbe1f742668c6098d331a445b4c6d98ba0bb2635c83113121f72634c83112d21eaa633c4930b6931962e585ae98c7211c630c75700f522d641788b498b7316c47d4c5f85e231764568c5b904e31664b587aa98af311c3d54c5590021eac62489e298a720b447f4c5191fe313e49988b2989b25fc47d4c4b98521f72624c7dd188f25a4622c98b1311304e3e8836f0f9e179425d8c129123259c4484c4386ea0d5a620c357118320c44604c3f85ae30f6013802505e130ee217846e98731c6c3e74c37920e25bc4c74c358cc61e5a619c5070bf211142a54c318a02149a602cc05115930be438889b92a2226a616c2d707020bb2615c4b700d9302e2568c0a98530b544c4898f106220a445588cf11760bbc1f681030619309e1488242984b0fe424e847b083a23b44bb88de98471a1434184b90e5201b2610c6850d0612e42194c1f84b21bba60ec65d0df61b5a60dc65d0df62eec36b8c1992f6305e4c58942982b12bc609c27f00d930463538b54981f1acc5aa4c0d895e16ca605c4af0f993026124836c980f1a7c5aa4c0592fe25aa601c0f301e22eca49fc959127d300605f852497ff148c5fec40d0d012fee17780cb150d2fe60b7836a97ef0dac5fac19d0b5d2fce09e85ae97c72f8c5aa4bf18d6a2c225f7cb5717db2ed45a84939905624e25f5c0ed06192fa6101830a97cf2f744814be589761b9a5f1cb4f17c31a7c5a84bdf904e22b41774bdd906223e25e5c00b03ae2f2a5edc5d900d92f661cf8bc497af0e7c1ce806c97ab1ba4377828b095e01b25e9c2b3039520ee423881980ba206441d4bd19026002a5e7c4930dd92f360058bcb80ba204c4bb8838979325a45e3c98b116d2f16391872100d92f0e2488bc18c4616b25dfc3c30fb92ef63828bbb87161ef25dcc6a116a12ede224848d08152ed63508b4e9767081c1048bb1801601ec40b8979108d2ebe423807a975b20a44c04bab880e1b9a5d4cb55174f1a9c5a84ba586521eaa5d1c32917431a9c56f4b9f885e2e760f7868497372b143538ac897232e3c5c8832903de2e6619f8a98972f2c843538b24972b15645c38535085e2e4e597856116112e4618e82fd171f0ca419a8ab4971b2e245c5cb6316da1a7c5bd4b8997122d743538b6097131a843598b6a970f2d5c58e855d165d) (q (ReplayFast.packedGroup 6 0x29643228d0914a233842bb8d1491ff23fc62782ee9b8b0edc3ee4dc39b2229a26e0c745088236ee47487da9b4f03b41938d5d077a35ae698830c9a1336ec536806300be29642bf85f30b06292451a8a4d14aa141c2ac807f00fa16dc6d38a750bf6342451e879d14820f8407683271aba0ef4482890b12fe24cc48b88bd0b3a0c3408e82dd1ad534260658d4f1a1223e26d3cda71b772964322805f00c636ec2f98d6194c235846dfc6a714d136f61868c0306152126424807a9b7729646dcc57d17a136de3928d489b6b1fec6b0c0a1013e358268acd15149136ce37a87ba9a97006c09e8d4a9b6307343424c1998321b626d7c1ef06a136b6214868090631bc43c444679062119c6d3c79914d936662838d5c9b2f1bc43414cdb87021efa233c467104f361453444679b3220c4233862d8f422902233c5b708ce18b452888311b2e028404f879914da1e343ad8a710652028404f809b0f1e336c37887bb12fa209c4b587ab0ab215846d34d9d98ea25aa6cbc62d08ce020403e85d50bbe18a2418c62d08ce020403e862f0b9618c2316c62d0f3e365c5388a7508ce17dc2db879b14da367453488310ae636ae35f8a489063367453486b3106229726d4c7450fb53676050809f1b3920c6050809f1b5220c44c487db0e7e1e346ba4da98142027c04d897b0f761bc43c78a690d7e369e61d8a489b4b261c45a82ec8c5b1e8c3cf8d970bee16dc040807d0c6e18b42d38a711b47290453a807f00fa0f844838989106225ec6c5c7bf06e60dec6c54da1865e28d26cfc9970f7d36763c7878d0de21cfc3dd8d9b932e1f6a6ccc63714b1365e233808100fa17542ef862c9b2b0b541764d6981b20c0a233c06300be119c6b486150c3e17b26b4cd6914b1364e51c8a3d03de08e26c8c0a1013e1e343e387889b1f36145364d8d8d6629726c5c36b148936263b686e69b0f1a7c52e4d858d4e29826c1c0cb05e135a62338d691b031e6c5364d7f877a241c6bec30b1af3263c45dc96f117524f64b7893c9ad32934233860b14aa14046b48a3d0b6e35e451a8d7b8ad6032c62dcc5b0a4935e619d8a349aef1cfc3738a649aeb29a46b6c74514c135a6233860b14aa29346b485b714ea17dc2808d6d106225a46b9ca351ae315ac1a087aa9adf15ac51a4d6d922a26242ce87df023a0ebc3ef83b71ad732345224d6988ce018c02f85f50c1617ca698c90b126622f2233c46714b123ee482897f12b920b627f8441082e18ce2a58be70a45119e5268a5109fe17dc2db80a1013618cc4168a6d0aba359c3d5896912d620c4413890311f6152c291843b081a119c6988a489acf0d0451a4d618f1e1c94688482d949a20b451a8a510abe13fc2fb85b7010201f43ce8799148218bc3188d5d0b9e240c538883111f225ec6a78d611acb0dcc3df482d94a229342fb85b7105a28d2433c8671a9d20b64168a3d09fe157c0658d4f11f220c44818d5d0f3a2902416c31d09fe1e741a58a41146a28e4076855f0a9a242c41688bd0f32298453a8203077a0c426b1c10b12d1358605f80cb05fe28f26afc68114b93576076854c9ab723e40768831120615326aacd5505dd356639f87889aaf13fc2914d55821622aa6a9c7430fb535466a08a689a9f13fc2924d4d8b9e1f426a5c4970b6935263fd87ce9a8f1fec3e64d4590061e3a6a1c99511ab0fb4417c82f11a9350634f8a609a7f32fc3e14d3d81da34ee16e830c975b2eb449b4d398a12205269bc0ed1a6b0ec41864d338a0614145e648b7916e262c4314d3188822982697c6fb0f7934b64f4899f0122030c0648bcc9a570b743cb44578a9e115c08b481792f2205a41dc83b00f534a6139826d07e5349e16a830c9a4b1bec5dd4d238e963152690c0c705dd320e0658c829a3f0dd41f64d1d866a0b5c1ba82ec907320e402e4d1b8cf2149a68cc38b066a345e3df8c790f55345667f8a6c9a2713fc06585249a2329743508a609a1f0cec3d54d0d875e0da2685c40d08d12f4667f8a48902b20545e84d099062240c683ca611a0b11042a54d038df61eea680c98518a6149267fc6ad14c133f61c587be99f7032c177495380f61d64426892f12a533e611e82410b3a166c08f812308f211cc5e647e1876e1f82476c97711d90ea620384ab086d0e9e1d48067074d33de3e887cf0bd232ca67ac7bf12f620c44c48bbe998b13d46624cf3896a12c43404cf198161252677c6ab16d933b625d806d0bca1cea675c4b7086533a65a785791661339e6738b090af22c12673c57b0b062cba672c6b10d561a945b084f71615338e25b84368d7b1af46718a9d0d6e2c2a671c6c30d6a2a9a670c09d0142294452c85790cad337e598869f1665337666e8aad153a1aa45544cdd99ba1b0c3588b6a99bb2c443558b0c99b7018403180a10e761e3a35ec6bd16c133664dc86b113a1011e19b804702351af658886bd1559335e66a8b0d0d7a2aa266ac6a30d4a2a725edc5db17b5250e3e1897b1062250c4ad86d70b2e1e5a666c3350f5533262ae8c8899871e3c65dc2ab0f09325e107823498e31bc43404c6b93a61bec4e54c61989a25aa62fc28700d931561de87dc987f01544d14c31989a14aa609c8311206152a4cec7bb132f31144bd49358e8a31aa483c3bd0fbd23a661b854a915b25bc483486797ce152a085c98b1205015666689db0682) (ReplayFast.packedGroup 6 0xc467144538086114a228c04308a1113e021844e89f3028427c44fd814213f227dc0a109f5037601680dc81c300b407040df805a037a167c09f059d0b4e04f82d2835702740d541ad813a06b2025c03d009506be04e81ae809b00f40264c2784ce309a07dc03f01f503f601f80fc820300fc08040ff807e03fa10bc041042d10ce018843281c700b407142d1813e0b4210cc041043110de0188436886b00c421a4439806210e20fbc02f03ed07d601781f483e700bc0f94dd38956374a1d4c031075139b60f081eb04b9204e32d86650cce002c0ed881312ee2212735c27905a139a638e86829ccf05bc2fa8c3580d60eb24aec97f12ba30d2732c4910dcd398e3c384d50f1d39863508b209cbf0c845f5494992b225224bec97d0f55397641487aa9cb71b8c2d94e5985da22be4b788ae9caf17ec58d494592fe251272acb030d5a2c82729c42d0d11394638e86e71c9f12ac340497d92fa25aa726c19706d5392e2838b189c931c5c38c806c9c8f09441b44845908a01ea722c27f04b9390e1c987be9c830a8c150830a9c7f055c177484180ba24bc4204e3d8bf638ee283854a9c731bd43de4e378f0e12d43c64817902e002a471c96711c538d614a8293061538ce12b83689c6302fc1774e2f8f2a3572470c97911c138b60e483689c5709741b44e2981da2a02713cc371ab925f64bf897d0f79389627886509c471d2c3ed4e2184b20da270fc5f70fb5387621186809c3716dc6d94e198d3e2c9270bcb250d3e2c7a70acb190aca2a02709c6ad160538462838b1a9c1f13dc3c64e0d885a1a0264ec37106d205845ea47358e523272399c73300d61cd2705c2dd07860d62704c06900ce1cda703c5d50fa235ae2d785ad05160584605806c87bb35ac70043db87ba02241ed4e058796380e30287de9c0303b42b1854e9bff2a945aa8b5b15e60b141db83ea9bfb17a42f3806c9bf7178c2f2806c9bf301a403583a49bef0c0417e816b01bd37d61bd8af89843308401886849be712d427c4df1864a37be16e8ded87620c2a6f5c95d0f2d37a60f1868299af335c5ae8b0b0d622a9a65cc0411971379e16587630f19379601680310a71378e14183a49bc30b5c16a8ad08aeb15d429b4dc79b8e2982673c6a319cd377e514808e9bbb1a8c5824ddb8f321e7c59c4dd98d462c0a6ebc65b0cba2da2695c1610b6523ee69588fb1ab937563518b08908b25dc4224dd3880e125a6e8c02d02d632ca6e7c79711f6152a6d5c02d006214ea6d0c2d705d927b66d580611b4227b26e1c6f10f75361e2db8c809aa329843548d51149127b653084670142027402f80630bea27b432b85831492370c53086a314ba028404f807f01021e3c3c687130f321dba4f6c96d14c214fc050809b13da0204322880914d237345248d8708de11b421184529b9b370c53049039316240c2a74c3b8b0230ea6e5c705082e1eec65f852291fb25bc47e493792de24da6e3c6a314b9370e3548a689b6b1d143ee4da3877a35ba6d0c5cb14b135de16283f092db29444b68d809adf0b5467e831f1b1525b65288dab0f4625b2670c96b12fe25f43dd86f10f1d25b66d18a7514e2361453484670142027402f80630b6e29046b78d7714c225b43d58ce10ab2195c2fa496d8142027c4b5896d12fe25bc4be898f0f761bc43c5873f18a935de6d08a409adf29846bb8da30f4e018440685cb1ade29326c5c98111760c326bbca411b4629d4538806100fe01f42db83e106521eac4b58d7712fe16a44be8d8a9b5701842e78a58917f235c45f4da39b0a29a46da8da31b0a29a423380a1013a200432b8bd18aee2f426d1c05f00c617d46c8ca6119c31a843568a5d149215cc6d1406180c233826a8c0a1013627b4040846d08de10842294c4f988e1f6a030c0610f3229d2030c0611a8229a43eb8d51189e028404f878f00fe020438a876f1b213546627880314d201846a0cd4114b9313e23380a1189e027402f80630be2195c0308d5119c333845364d5194ba20246a84ce19a2201866278ce100be018c2f980610f36370c5364da38d5a368a6bbc3bd12d625b44bf896f12fa263c3dd8d230fba1bc46bb49898e7e1f72030c4670142313c04e805f00c633842f886570be6018453a87ff100236aa030ca5508ce0284627809d00be018c67085f10cae17cc2db898900c1370e61d8bd09aeb3704530498986e629442fd8a710f7e25ec4c589890fb630ec5248cff14da20246ba4dab94d236ac5364da398762922030ca5114aa17ec3eb850708ce0284627809d00be018c67085f10cae17cc53885b700c2263c4c6896f12fe25b448b859d023a368c3ce8a6d1ace1eac61d8561149101863eb807f00fa018402f808100c61f7c3ed8907075e0edc39f8a41148a0da41b581410032006c12e84950dce1c4c3ce880a99c333846e18dc71b1d36ae6d58c3b8142026c61d4dc98876152a4abc95912ad371e6848a69189e119c050809d0136017c0318a611b96195c2f68dc908de371a6e5ca611a1229a402f80630f8e201434085ed1b9310bc6e3c6a9149136fe203868099c301fc0408ce11b7e29b43cc876c9b7f36fc5304c6198c2148a6dfcce11b7d351624a86ec99c3313c23380a1013a017c031872514c234245368d1519c217b268ac8070cad342639280a1013e3512670c6ad0d0210bc5244c4f88ce))) (q (q (ReplayFast.packedGroup 6 0x31be63789e09e3f2d0c34f8b469e3b140c28288149e373c3c46e8f198a1e206a78bca5f143620ea78ac6af16b9323e6478f049e272d24788c6af16853c3e3348f0d8a1a2372785cab30d5e2dc2784c37505dd3c1e0e68d1c9e0b2a94781ced716ad3c065588b810d5e2dba77fc6af15893bf61f582251b413bee3588b129df33a7c3d54ef7839a1a0a77ac22507d53bce3428681051207ca778c7250f0933ce67984f89ddf0b141f5437d86fa074c1764c8f8f36323a776c71b1dda37f43e64eed8e621f3c143827d0d0e1ba4376842909b633c2609cc1312d133e6462891919f20d5a775cb1d0ab62c22771cc370fb5323e6478ee316b13ba641789949dc73b8c5ad4ee78e361a0c3e687cf050e37f2772c8fb15293b8e5608e9d06a62a941db837506621f7c4c78995115e20bc6d08dff039a1c943414ee1858a0cc41f54edf87860c3276ec6630e9623744c687da9db710a42054ed98a0e2cfa76bc6af16a1323e6478b4e9dab2d7c3318b5c9da72d7c3a58b5c9da30f1c1e2883a9d9f1d2c5b64c8f9d3a323a766c0d1103a2162765c2dd1d553b263ed874b16a13b1e55986a516e13b163a58ac49d87048c5e64c8f96b62a946478ac094ab295400b8013002a246a760c6bb15513afe162897e9d7b107400588e49d77032c5414eb98cb62b1275bc0cb14ed3ad616b88dc9d673a8c0924eb190be2122757c55f150d3ab67398eab91ba2632754cc0b081612e425b87cc9d4f10642914ea5955e2d8c3528b6c991f0edc64789e09d4721b45d74ea18a0e153274fc33f066a2a5a4f0c37513c13a765ad8b3f0bf62cba74dc2dd06153a6612586ea89bb134c26e846c9d2f0ec41bd83ea9d2b096464e4e9388be1e225ccc9611266259c4ad8ba518f234ba197c0ed0aa10cb65cc832f065a29da748cae10df62b72747c73500da3a3621886869d170ac415a81ca9d13096472486e89d0f39243734e8589ba13642054e83951e2a2c3548a7e9d03066c0804e7f89ba114a73ace751cfb0edc3ef4e7b96f21bec5b34e798e821b5a73bc197027d39d64838ad0944328845b986fb16c139ce1e187de9cd72bdc56f82dd07860d5a6f5c0890ed9329e270876d14630224317462b805e00b418046278c56022c3134a2d96ae2c242b68a86945328645ab4a25944a2a641938a76944b0cf41928a7a94431bd43828b5e943b2a140768ad894332cbc2b28a86941b28345794a15942217c429a4a118a7205b429a49f588ce174c4fa4a0d8f7a0e045604a0984f21ba2502ccdb0f761c145614a018a8e0c3a4fec6e713321cf24c5c1c7131527e60ea8c2c93eb16942eb899900d927c618082ff050e07d24f5c4930916169421a853493c30b5c19881d505d927161d8832507d526d6249840a93331b9c13f86ee931709ec0f9497f85ba0ec41928203061625e665383ea905b156c416401f93b2007a4bbc9c112ed25be4de896e92cf26c44b3496593c225924b1c9c912c525864ee896092bf27944af495b93aa256a4acc9b912b125464d68950929726944a5494193a22502499c9cd126524be4d4892e924326d4490491b938a246a48bc9a1122d00f6015803c8067266c01948cd80422332047c2a51cd5012e015804a809b00ac0264049812600d40244017802e023a00ac015011d004e009808e803f289400f4977941a007a4b7ca09003d259e4fe801e92cb28b400f4963942a007a4b0ca29003d257e518801e92b7288400f4959940a007a4a8c9f9003d252e4f8801e9283287400f49339432007a497c9f5003d2486500801e9237284400f491793d6007a042c085003d020e041801e8087010c00f40418082007a01ec03d003d00ce019801e919b266400f4087810e007a01fc03f003d0176466805c80172334005407b925e01ea410c92f1041220e497888290e724bc439483f92a220fa411c951104520764a8881c9037259c40d491592ce2502488c967122122264b3888890bf259c42f485792ce215a41bc967106d242e4bc894a91e725e449048ef92f223ba44bc979112d221e4bc8886909b25dc426489592ee2252446c9771119216e4bb885a90f325bc43c48dd92fe37aa429c97f10a502d64bf80b491b725fc48b48c392fe230a43bc98b10ed235e4c589148313235c0c4415b91ae056a464c8d7119121a646b8868899f24cc267485192662142425c9331095210e499884291b324cc48d48a99266242a201c95908051e5e4b28796914f258c3cb487992be1e5a43bc95b0f2d21d64b08796899f23cc267440391b6100a429c8d90805214646e840285cf22a4173484d914e0b9a0c4c8790311212e43b818882b721d40ad40b590a202d2421c853016901ee426807a907f212c03d405d9086017241ec83d00b9208e41f805c8017208c00548219042002a40ec81d0015206e40d800a9ce31a9c3578aad03de1ab45888e6f885e1a12614c3211851300e01b8c02976700e45d94b958f4e2e52409c027102532b63318cac99df1b04677482b864620aa07bc03701ed0b1e04b82c6834f02540d340d1804a0342069c02501a5076601381d883bb009c0ee41db804e076a07ac03701e9083601c820c841700e410544478076111a20ec029083930960148c24883700a420d44e78132139a024c0230091033e01280ce9cd7027c7354df3814237ca65ec043197933ae0188cea99c7) (ReplayFast.packedGroup 6 0x402654b86ab1589401e1018e9aa00b14d4801c407095610d2800cfc10a753ffe3548b709ffb079c3414ffb848a0d5a7fcc6c316fd3f1e4238b5a9eff20dc41e4f058a02148a21ec43d1fd53bd62178dff8ae614d25fdc0a501ed28362ea8536908f0b5c5fd8f051426271c52b8aa51bfe2d641c083b70662211c58e8a0d0fbe32643ee8f7f1ff23bd44c0897b130e22bc460882f1e860d641f681811efb3f1c0d34ef5938e295c19883811426336c3de85bb0de23d944f08c2d1dee2d3a506c33107020b5c4c7898d132a22bc63b88c3105e3d0c66d835907da16ec2e181751ef9211e19883b70702144450688470b123a747cb8cdb1302261c457882f1dea30b2506c51106620edc1c08a57138e0b5c3ef898f131a22bc63b82ef185a0df47cc80bf039e16245064ff987020b5c19b8fef115622d4460898706b2336c0c085bb1ef13fde438889d0d06073417980c50a32049c43c80751f1b070c7c64f9785ae16dc2c7857506b202fc7cb4ff5915e0bba6ffcaa514ae284c16b835310062d541db8375066237fc46988d1119e22bc4618c4506fa36841ac83570fbe3ed664c87dd039e060414e8baf0e863ed27d5cfab0fb93fce63b88b89fe3330466d4fef866e33ea7f6ccc105dd3fae284854a9fd322b42a94fe78f3a2b7a78bc9cf1e2d3f96554869f154d3f8e27f854a9fc32d9434f8b6e9fbf0edc770c3751dc13f7632d88789fb716047c44fd99f8216ba7e4cfc90b593f5e2178fd58e261a027e9c98b0dd93f460668d4e9f9f22541224fcd96ea19745b14fcb84062d427e4c1970b653f1e41f88809f8b11c43734fc38d5e2daa7e0c15f017203727dfc8c311a13ef6349830a9f770dd41ac437f85ae0dfa799c2d705de0d641ab80c503023cca7dcc74516a138fe38d87d286ff0dfc71f4fb7894e20627dac89704893ece20484d7089d3ec63538aa89f5f1c6c3434fad8d4e2c82690c2d706fe34827d5c74515513ea611d86e897f72fec5604fa787061ef413583569f4b0f1c1e28bae9dbf0b7476f4fa381ae05c27d0c35706b60b940934f9f95721ab45624f2798ee320277fceff152d3c0e25484f8991f28f40098017002a25425fdcb5b154a0cc45528f2705ae323c1c08b3f076e2fec45588b5118231144c383590fbe163c66d4bfb876e3c0c5fd8b1d05ae0e046d0837d05de073c05f8a0d12f631143ef8f9d8f363a72506cb3f14ae271c50982d707020d4c5068cdb094e16dc2e0883d0aea3a7459787df0a0e263c4c6887911860d64091881b0cca2d425fdcb3f05ae0e042dd8cdb17f626024f3c9970fbd002e23e88f100ba279c0054f279e4e2d6a7bbc17d015a049a793cf770b12323c55283b71e4e211e52b89c714260b5c1c08f99130225ec45788c1188a0bbc1ac87dd0fbe32640a580a71efe06044234f9b90da049a7ccc2d70702336c3de84a718823e4c0a6815706b23e5e1778f95915e23127c9c5c71046248a7c8c015125d3e3e00a8960905720ac4d74c4185ae31025d6cbad0f793b3e7678b749f1b1b441224055804a008c02a81169f1710bc3444f89885e14d27c3cda106fa3e160e78bcc9f07142c056854c9f0310a429a4f7d85ae0df41778823014e21c40934e319c6214da7bbcb5b191e0edc5528f771e4e0b5c1c08f7d0fbe2fec4c74f7d85ae0e040c08359118a2fee4578bfa9eef2a942c48f7d1e4e295c4e382d707023dfc7bb87dc9eff1d5c5a84f7d954a162450989c714ae0cc416b83811ef232647bbc98f131a22bc63b88c31e860df466d83590b863ddc7bdc86b10713de616b8381107e21144388f7919b61ef42e185c5107231061be826b188222aa7bcc2d7130225ec45788c106b23dde16b8f4305de03140934f758a0a03142924c958c063252265c4cb0a9523a630188e9199d3dae4228f6b175d323e6478ac09ee719745634f718192046a7b7cac90e8a2b127b6c7d10f9e1cc45ed4f6b9072104440b4f358cc2197c40b4c8f991e0d4c16b8b5b16b2272452c8aa51ed62c742ea8d2b0fa235ac5ab83730bee0ce473e8f35131d3dae5ad8aa514ae271c50982d70b120dd41988f6517f53da65a88f678e962d4a7b2c33106ea0edc16b88ab116632d44608c4518a623441ac83570fba1f7c1f683eb03020a742668149058221145d7882510f620e44368931034e049c30380cb0abe142c6a784a30a4d3d8e0e68f618e361a0a7afc4ff16793d761d88ae89eb70d647acc11d0b5d3d5e28280c518b5104628184110a453ac61868e411d6203da7aacf4d04893d4e35b8b6a985f049c61782449ea3197459a4f4f882e14aa7a6c5031e9719a443c4f49849e1ba27a3c4ff0a993d1627f88789e870b5c1bf8f41819a0bba79fc0170026010279ec6d9093e1b7279dc86d112e09141ae80a7024d3ce638f86869e6f1d2c5b74f239e462a7a79ac8af10520bbc3d580bf0ab214da799c29d108d35ae3e88d6b0f99381e5e287ce9a5717543e887cd051636ac7038d2b0e361cbc036816102d616cc29d8e7789b2374a695c5d50fa21f341458dab1c0e34ac0b5806d181616cc05c8e769a570a2c2ea8dab0a6e14ec2c084b9086a01b42038d2a9e63080c6bf4f2f882e2ae276bced715493cb63a987dc9e571d0c5df4f2991922652793c337150d3c965a8874516a936c62068db086fb0b5c1be4f238d5e2c82790c745177d)) (q (ReplayFast.packedGroup 6 0x41ce29c8dfd1f8241c613f836ea0df0b541d8837520db0c345efcbdf117141a63d88a9520be1e6c59e879d15d203b416a82e916e20c745c290691156419c5e38b2b061a14e450883af1f8241ac1d88b00a0d70dac1b8827d075941a63ce8ae905aa0c741c582eea0cf157c27f88ab1166042c658854f022e10ec220804508d62c5a832c5390a6a3f046fe906386d609f41b850618d3e2dc282fc0bf019614e4595505d86f63afa14cc2990376090a722c36b06de0abc7224d8b877a0b546c58bbaa0b70e3c0d283f291ef0c3482383bb108912863de87bb071e0e3425088f6a0b31e4c17649eba06a172c7e085af13d616ca82ac5df0f9a1f44145905500da12d482bc64f0cb206440d5505582d640b2829c1ef0e3e1c7417e830102d601b2828ca59002a004c4b1504f8cc20b6443c4bcb83a22f2a826c3910e1a1ef2825c66105b22372824c03b1032412207dc19301f541262648187175d411e186829f061d411606082db05dd321629b853902de3212821c42b1bfd410600a8017007d40fe2ff8ccea07b1bc43c25039805a00c429e4ff78ada158c59c4fef8bfe1f6a7d5c5fb16613e664038f978e4a1f327bcc5010b393ade40387d083873adc1be8aad076e070a78dc3ff06ad070e0e18fab134e28dc1c082d7131e26344578c771186336c3de901106ae0d642dd85c30b8a1bc4382882310823fdc5534c058ad6032c6878c0505dd3bf62ae8f46838727cc4d38a371e362abc0e18f79131a3eaa1ffc1b504d209120e1ca9f13e6269c51b838105ae1f7c4c7898d115e22b463b88c319b61ef4808835706b216dc0a687070e0a3e4c4118841107a164c0918859111621e40e181db103630b417983ff017e3bf42ba8105021e15445504f1b934e28dc7d5838105ae263c4c688af18ee230c66d87bd20220d5c1ac87070e0a053441188411f262164445859310f2070c0ed82ed05e60cec77e4dbb8e8e10fc6dd4eef8372076a677c55d09fe15346b187aa86fb3adc7e38cef1e360df41db83311ddd3de61c082d718ee230c66d87bd202240e41ac87071eab05347c94eef9f323e5c7aa8fef1ef2233c7774f7999b6171480885c3108222741c087bd0dea16ec16b88c1188a3de41ab9029000a091280dc8ad0a9d3d567f78f991ea93fbe16b903d18793e663558a5e9eab3d547cbc987105e3bba7aac38119b63e642fd9039140e3e5c5054f4b8196045a620c0b701b90df678d8a2313ae299c1db8c410afe2a3c592833706f9310653389d714463d2c198837d87020b5c620898112f622bc4608c45185a0bbc1be835706b21f7464c81cf018a060414e884900f6206c44e8f5498830e0416b8cdb0f7a170c2e28c41108220644a68fef0e1e27e445588c1188a0d5c1ac87dd1932060414e8bae9fdf0b5c7f788af1e9a0bbc0628f869fdf23144c78fee9e973d2c19b8a8e9e972c9453389d714460e0416b901b130225ec45788c1188a30b4177837d06ae0d643ee8c99039e02fc0538181053a212403d881b206a22745a382450b323d2a80dcb2514ce275c1c08cdb1f3217ec7cb8b369e37406c78d503b8cca21e278dc38105ae288c4eb8a67076e1f7c4c7898d18ee230c66d87bd1f4e0d5c1ac8331029a129c420894d107a22bc1c082d713f230b4177870f039e029c368881b1e363d347c950398c0217fc1c082d719b640442c785bf0b820d6440c88c9175e26548144f7987020b5c4608c4506b240a464c81811ef13fbe1ab86cd0fb93ec62df85c11da13d9646489869dfb048c08f80d09d6f3f1c1a98fb11dfa2ac44028eb70bee3d942bc8583154217ec81f8aa29f6b314c4534f658bee20141a99039154617ec3cd8aa09d6f0b5c1db83750fbe263c4578eb70afe29dc54f8cfb866633ea75bceb7063e1e7454c4eb786ea0edc16b87df131e22bc17780bf205a3adc54f4f3b89fe2a7a77ecfb105ae3f1c77e8f3b145629bc5be83b706ea0cc47da4f3b8bee0b5c1a988051eca40ec2bf85790b0640fc79d8b1915060dd41988eef196e3fba81fc5cf0f9a1f446fc828b074a05840b385b10caa134427d503b9eca20142fb8353207240ea81eccb511a23bbe1db8eeea0773cec3cd86ab16653cee16b86050c0617ec5078a53076e0dd41988eef11a6234446788af118631146d082ef06fa0d6481487dd039e052c5d787431e753d9616b8a2313ae299c1ba903b0afe15e45478b25166e3fbc2fd8f64a07720142fb835320722d1c2fd879b166d40e62e786530f9a1f440b3903785160e9281ac5cb0a6d213e4278606a0673aac3ee501b8662406a77ec3b706ea0cc43ef898f132a22bc4178efc9f6333bc5568fb1155d40c605f85269f6b3ed47775029878a1d243ee4c7b8e5e31ea233c467205140be0168031137a177c29e4467813a02842338658a05b177c29b502b8cba21da421c50105ae03140918842a05302740508656a04f177c3e85025807600dc2a750238b9e182c32948f789ce017447b50218b46166c091811f0b722f3280fc83f175e24b430385011032105480ec5b90a45406e1db8eef1dd21f7a80cc6c5162133be67790189f6b234c46888cf115e230c622837d1b420d647da83569ddf0dd477750199f862dea80bc0cb0a4d40562be85cb1f113f1e7e38ac0a0270e143df50118706403e38487bca01b09d43de5009a0122b22805c2e506b1) (ReplayFast.packedGroup 6 0x3d3c20a89cd107a38fc40d87d313aa06d437886da93830e2c60249b993920044007800d006200b44dc891b0b9614ea4dcc011001e003422b8961205e26e44d883bd13ca0034008800f0aca27024dcc9b1001a004400789c908ae25844dc896519fa31e45d2502fa17a40bc83b89e4a05f14444e48011001e003422b896113620c7c483898f185220a41c587ab12ca156481750bd93920044007800d20ee27942fd89770ae2379283bc9c913620044007800d137225946b780ed13831e7c4bb49b98bbe36aa22bc9c913620b5418f8011001e00343cd89c101da26e440290c70196157c83b8d5511fe0bbc22b85f70b6e22cc4ac8cb10b0604540d08652a0ef1e6c4e089b9218e157c06589b101da0b5418f90d320ee42f222bc4ff0abe032c22b49b993621e6c4e080ed05aa0c7c008800f001a25941c590d50ab215fc2c189bd1372032c27f845782220bbc45588b3021632c422b50d5801a003c0088965071626c43cd89c105aa0c7c018802d21aa16dc47f853912dd23fe065855f11fe344a86ac38b13621e6c4e080ed05aa0c7c018802d0a7a26f4065855f1aaa0bbc2fb88ab11662f1c658830d022a0ef40d089e50ffe194a869c011001e00341b9838b12ca20143e850d185de22bc4c08cfc9e9f15a47a74d5b8a02157c68985fb1ab522de08b88b7061d433e7f687bca19b1d4442243cb87960c340c287dea197029c092500f8722403a6b1c7ab1ac6153a854c5d50a75232e41188ca99b300c401590a919b143262ae87aaa18f0044007800d12de15fc81750c58b861eea23dc3f908f5424e8498960a13f427c45e49d193a2007a849c011001e00344a08031005e1a8484950c38d6226e2860c87712d142fe19d8c04a17b0044007800d0b6e173c48d90bb8a02149285cc55d1a9d05461f8815107d542de85a83ed02a6053c6a750b582b205546a74dbb8c0636ea859c38112f9274635389d0a15742ac497508b806200bc84543c9879239043ee50b184ae1ba2857c3bd061519c663b87bb189a23743388522a15b07fc5d750ab84062742854c4f708dd429e32f86611029429684e801ea1470b144e250a1914e427e4548e00a13b1a7c4a04d5589fe157c0658d551ab9426e2af8da6a1331c5437350978d3e007a84ac2a31075424e34289cca1233144291508f8832104c5e6508d99fa2542845c6f10e0a1a1c4e6508990ee25ea843c4d90b6542160ca83d8a10715c429b50818e3e1c74036507f81e2206a83cc06900ce1cea833c443088a2ec282fc3a1074601b2615c7cf0f9a0e841d18c2a808b011454a4c5f8f9e1f34341816f18bd21463588b16808b011482f8b710f3a2ba43cd8b3d0f5e0c74076840d05aa21448338b2b09fe157c06581110a4e41de47c8901178e21a418683e30229419e5b3865b14ea27945eb8b4d0a0e405c58090671dcf0e741cf8ee6a02f0ec441b830c9dcf37f403684b90f992f5e69585d50fa21f341ce839f097201b2428c0ed081a0b5453a89e510a22cac773842f08622de458b86630882158c7ec8507169a34ac5eb8f6c9fb3153c46e890490a303b416a8a7513ca13fc2af80cb0222149c1b9837511f21f3c3e88b01178e31ec0b1830d075e0daa022d05f0f3a2dc43cd8b3d0f622e140228b6710a21bc43418a95039a103457482d505d20c7453a89e5069a0e2c0f181ed02220bb459588ab085e10c4214810b162e01b44af84411c02035c28385370bae2d32763c6ab156538c627f855f202d21465c2905f081a1e745748b710f362cf43d8831d10a22c5c1c5844105aa0ba454a80ed0ac604445958e31120a153c19785070bee2d345ad90350b963f62718c38b18ee32d483c8e3090a31e6c59e905f008a2d9c2178b2b170a10343ce8ae905aa0c741c581111529100e43c89810f79044627f855f019623fc2934045970a417c206879d15d20b545b8879b167a1ebc3d8831d14e628bc7638a95071603b420181d710a20bbc4558bc720c22dfc3518b17022241dc022883311ee12fc4518b5b20fb13dc23650779d8e086c22a80490221228e202845282231e74574831d0f362cf482f8ec7152a03b416a838b05de22ac5e3830d0776411c4578981116632c43d787b114e628bc4f188a3022206845ad907d0de21c143858b7f103241dc25f8baea0fb0e2c3d787b120c241e45bf907b89ee1962428c1d703a20e2c16a80bf0196031c0608b2b0a6e21444c2867720f12146076865b14e628bc4f1885120f226045ad9035169a141c43c50798b6e1f12428c8a90cb61c2c41e883910361424221855310a2131447b883791ba22e2201cb3d01da2e141c5821b16e2196c20682d5063a29cc51789e305da22c445588b3196a24e45e3810b1962234433e830f208e0c3437887050e1a1c2c3518695040e0eec5bf8b17106e0124451881910722ebc25f9077018220542848403098a154a83bcb3d063a045c2af8b5b165613dc210878f08a608bc23648a3818e06940884837871620d441b88191146069416383f2a0d31a94559505fa0be41a2839c73f0f0d41be3558b7ea0cf33dc832c69f16fd417e5b8879d15d21e6c59e87af0f620c7416a82e914ea279454a80ed20be41bc580907310ca22e418683af20ca2cac2af9067022a0f8c1775073952a417c1748a7513ca313465a82ef06e61f3c3e885b720e62cac83ac55f1a25)))) (q (q (ReplayFast.packedGroup 6 0x6c06f49c587620b744e28fbf06ad44de12c86eca25f0c0417e816b225d44d617e9133872e0e64036513186020bf4341868502d612e4897c28b00d9414e53090530d052f4e36f828917a632721c2c7bb0f7e1c1c1c28838a25b0dac1b8816f04fa01b2290c34b009506de207852105ea0bbc13a81b705b62f3278cc4bb02de01b2286c50d1e313cd646d859b1ef21f7c263817f014e052c151883f10922ebc438881b1e6a049417188dca257449c2f28dfb196644a61ce87ce9d67168c2cd817f029a3aca893c7d10f9a0e7c6595125978a0e8c3e851238a7619fc181512189ee15f4327511f94820054009801712cd44763ee8c99134a0a5c5d7511b80620b7c40d511980ba253c38751178ce6416288ac0d901b60502843d0870b5d252e51a8015002e004c4a5511385aa0c7c185511182d60372887d00706160c3410180ed1515401e599900715dd3fae161883a98570fdc7f5400d801a30aa5ebc00d17ad3b9e0068ee6a0bf003482f5041801a410263dc00d18f5420600690809c0f00347035053801a414a62fc00d18bd32160068c84a0ab003482a4d6b801a35aa7b6c00d1ed93cfe0068f3e9d1f00347474eed801a3bb2744c00d1d113a560068e94810b00340424e87801a3a1a4fac00d13e9020e0068082807f003401f4087801a021a020c00d0081010e00680429bfb00346fe4735801a1cd26fdc00d1bf532760068c9c9c9300347244df7801a37da67bc00d19ed33b60068cec996700346594bdb801a2f6a60ac00d1829308e0068c2280db00340364bd5801a2f525e2c00d17892f660068bd8a21b250449986a312b1442e25c8434a21317ec3ed51078956125272ece5d11a544160b0813ea207198c43c51018bbe43fe40387cca1fb09ec12d50fb8e5a1f3a87cc163028143de35d8932a13b1c5400f871b213a24ca87ac2ff06060d2c0fa50f38d6624ca878c60507821f8a877c7fd0f9943b61c587c4979710642098bcaa1d706ac32a50e98a9e13242a650e785aa43963d089669fe3074416c82f0822b03b408a41939fe230b207ec19301f9438e2fd8d52a1871dec32a50ab870e075c17a508b81d6422a849c121076a0622845c5fd1e8d087e08c821f07e1056e0d280c902b5333e3018cce93cb141c4f250398e961f72672c2bb0f11336615d83ea93cb17ec2a649dd8e7e1ba24e4c5830f6900860658527120223f445a898105ea19dc5dd400d801a1e740104011878220ea007c5fb0fbd0036008800d001e424a4dec4ff0a9d26c63328667103526b62d689a989c21b9a4d2c17902f61f7a4d0cc7711a118ae1a2830080cb0a7c0324293837a06cc176406585260faa018c2e10a0a2372017c0a5179900b60fc831080430044006800f0042424a015c6f112f90086008800d001e250403289ad005a00bc180834b125e00844e48583218500864e4800d001e004403289ad136200ac16e892121562594016802f06020c0c1b98021003e00c484587bc806326c487189e5077a18ac03289ad1302261c414882f134a0fac4ee82c5069626a2010c065135a00b4017830306e60c044d890e313ca0ef4006800f002200ac16e89212156259431580210f7e26044bd89871052311441789a50fbe0fb44ee85f703420d2c40480310cae24bc6728940804301944d6802d005e0c0c1b98301001a003c008802113ba0d2c66c892e9337263c07688bb06210086006800f002201944d689b100560b7449090ab12ca16dc81c89bd0b86171487189e5077a18ac4d0899b004226944b5896912ea31dc622882f0f7a1f7464c87df07da0fac14b817b04e220ea871c00d001e00443cc9092a15700b40178de587360c0a4ecc0ed062100ae008800f001a00ac84989b1077a1e644f2402b8c5600aa4b0c55f1ab918ae03289ad063a18aa015c065135a00b4008800f001a00bc01588bb117e234c4ba89a513ba0c04181834b06e624bc1f582c513b233644e44031806200bc342402b8022003c006802b11a620a48558961134b2694008800f001a35c46f250ab93620c2c03290ab135943862dd87be805726c41858065135a00b4017830306e600aa86fc5010b761492855c02d0022003c006802f06020d2c855406580ca269286ec3d306d1436e1c382ed04db09b41f5402b80560faa86cc25706e1435e44481da9bcb37944b750d591a231dc67e50d38ace1eaa863c2b707c142f612b83d306e141de2db8652a05f0e2c1de82d5063e263c4ca9023915e22ec41782ed061608747a04f858b7617ec4f38cfc9e830e2c1f54dab85aa0c7c1dd80f30619347e0e98f8499430e247a0402b857607e4015802f044208cc4d449d18f5632841f6443f8c0610fc2a5491b863e0ec468f44578e861f72032c9b100ca0034008800f063e0b5422b8961123625944e0896f0b6e36aa4e6c4131035246e0068011001e26c418f845712c2272403285b712360dcc3e8880713a126e63ef8c99109d246e16a8011001e00346028dab12dd0196008800f001a115c4b089b1063e26e44de80cb0ad6019448d850118b501964e4800d001e00444d8831f05aa115c4b089b9137a27044b285cf0ad6032c0328d71180a3d5c62d896b06e60e1c1c483750f2213fc2818c4d196a251449089770a560bc430585af0b5a04ec23881ab139a25642bb9023100e25044eac6a7003d27364d0899b0042) (q (ReplayFast.packedGroup 6 0x1efa048c5c3082a148a03fc2bf1fd5017e51a80910c6601fc53a805f08ce06dc27f8a350abe342453880a1013a27b42c18655149217dc8ac809f120a341a04fc4ff0abe313463b85230f76103420b86f11abd024602f80a1013a027c2fb865513da3424538805f00fe29d44b58c77013e17dc050809d0caa16dc3d08a41036e13fc6268a350abe148c4b4810b043e153c1fb85250192119c29f85110122267c2c284550f7e1eec252827700ba34b447282df0c5b19c420e421f81da18b204fc969021601fc53a81b709fe28d42af8d5d0c5901fe02f80a1013e027403f8a69043e19542fb8c4b036e028404e805f043e19542fb846709fe28d42af898f11fa22b4414854d0a9610ec413858322c9209e27f8a350abe14fc28880a1013629b42c287ab020a342c293421f80be27b403f8a691a1229c410f8d7314d9087e2db80a1013e338203fcd8f036e017c23384ff146a157c050809d13da160c32a8a490bee35d2031c79d07c1017e0db84ff146a157c6848a710a2201fc03e805f0102018c2e285bb0b8629544138a6d0ffe202453a8a6914a229041f08a61147a087c1b9837b148a0dac09e80df13d31ebc17f421f877a0c9c07689e90122267c10f8c770f7a1bc4382870914ba20646438a39058a0fac46988cf117622b40c4831112da42b210fc3bd064e03b443288b911a224144c6831107d635742a790e90fba01941618745043d298619380cb07160b545ef8dc694a3209c3ce8a6c904f28d41a08826843f02444f4899f107223dc16f8841112620648248baf0622068c10f820c904f209c0db8a350abe1eac4b4810b188a13fc53a896d14a206dc51a855f1a1229c43d5896b196a018c2e185c5012201fc03e899f010220641c6897d22da1c3413a8a5d14c21abc51c8c87191e299606582f492db03ac302854c904f200441344cb899a132a0c4c10b188a3252094c1e90605018e4b681b709fe28d42af8d0914e202444cf806314d220244008a6d14ea0d046b88c5b12d625a44ba80c30192313463b8c450a461efc3dd8c81094a09dc411881910e204a40c48a5194c227a40488ccf175e1b0e1df87570fb906260758605134a0f040c44063946a29440318a750ffe18ce6b88a6c80c7018c52481b709fe28d42af80a10136361453689ed0b064524237846d081a10ec319406380fa01fc040896d14aa06dc27f8a350abe3424538851108aa1afc6e58a6d14ba27b46b380630f76260447e85231a26103451e868503de1b0c51c406380c61bc437a8a650d0210cc24985ad1ada387a528c1b709fe28d42af8d0914e225ac6268c770a461eec20686f10e0a357a4b6ca351a1229c44b68a7510021ffc5348a6d0d6635c41a08a5d12d631dc3dd86f11b5d25b604e858900c202840db853f010201f43eb86310ca217ec6848a7109fe28d42af8a5114ba25b45368583101229246e58a6892db27a4048899f1ae20d044b64a519a1229c451a81b70abe02742c48061014214fc040807d0fae18c432885fb09fe2944536880b1ae225ac8ad8c4d14ca148c3898bfc94a306dc27f8a350abe160c4048a491aea29a20dbca51036e36026b3c98f131a23f463b85231a231eec638c40d18e12f4665f90de836f06dc688496d98b625ac4b48c4d188a148c3ed84131e69131e2dd8f04836f28d45e891670ad625b45288d0914e227a4050809d012201fc03e899f010206dc2bb86510bee18543058a7514aa16ec28087ab18b625ac4b480c9189a31dc46d8c450a4643843dd8f790b361f6c3ef849d098d06de5248a350a222f448b3807d00fe02046c98a511ace425452a87a712da3424538805f036e28f42d787a3190e0d4417f80b901bd06de2b587ab12d632d463b8c4d13d202444cf838b180a33f45dd84150b8a06da84acd0914e236be28085bb0ad61eac4b58c4d17fd359e2b58d0914e227a4048807f00fa267c04085f70c2a182c53a8a550b7614043d58c5b12d625a40648c4d18ee236c622852321c21eec7bc859b0fb61f7c20a84c784ee05fc263909497a30dcc51a856b12da29446848a710142027403f807d0102359c3d5896b18ee438452a860b17a219426c9ca350de236bc1b98d92a2db1bc4684897d14e1364e2b58d0914e2027c04d8d9312f936be28891670de228d42b587a714a23424538807f00fa017c04080631b0a29a4389897d0f560dec1c5896b148a28f463b87bb0b7629543058d4b01be0bfc18187a31b5d45ae1bd87bca2d3037c1815167946a0c7419d8343147a28e40f782fca28f0e341f54dcd8e863712684cd09100a451c5364dc7877a2faa6b0c4930b5934266848d6114d9342623385831492371c5248d091b9945966838a48a28f201c4134cd381420274328860b228e2942602c33b180a032c669516384e20faa8b0c7fd0fa1457e0d183eca2bb04f41b74d93863a0cec1a18d92a2b714042dd896b12d231dc46d8c450f76166c36587daa2b301fc03e80810b7629643078a54a2af16ec6d951558b761eea8a9c9a107d9454609e85b2a29f08641194d419a8229a28a6c8dd11722faa8a5c5071d56003a8a3d14714c14526050809d0bee194452c51478a7e028404d80810d5a29248a2c46d114611ba8a1c45308121b9a8a0c71d084e1b9c26f840aa27f0dec568513d87360da2500c795140144ee4ca882f07d544e60b68ceb1f7f) (ReplayFast.packedGroup 6 0xd5a8f4c1e105f9401e3e887cd0e571cac82f4fb195ae401c550474786f60edc640916b07da0fac2df85c11e2a206488e467192d625a463b8c45205219c47d887471fdd3ec61e390111f6221141c2467192d23114814896b18ee40443ef8c990c0221145d786710709479e0f48682a3cb1a9c59b51e384aa00528f0c5df21dd477e59b91dd8d4e2cca8edd039166547661cf839d00d9475e3e887cd073e31ea8eac47310753a3663d8e8c9bd7022c6f551d3873a37f28e8c7fb224d473e3598b36a2c70d4417e512b900e44aa60cc65d1a5e1bec60c49538fba32644a94f1584ee458a136c27304d907ee19282df03f642ba760cc471b892f4e5e98f15154d2f4e3508ec080bf017c5e94f1980be3c62290c05f0a4144b602f912ca25f017c897513580be44d2895c05f2255449e02f9126a263017c898400d80be00325ebc05f17ad3b9e02f8ee6a0bf017c82f4c7b80be31ea840c05f2101381e02f8e0698bf017c62f4c8580be321282ac05f20a935ae02f8d6a9edb017c7b64d2b80be34aa747c05f1d1d3bb602f8eec9d13017c7444e9580be3a52743c05f1d0d005602f80148027017c009401780be005a6fec05f1bf91cd602f87349bf7017c6fd4c9d80be3272724c05f1c91374602f8dd099ef017c67b4ced80be33b2659c05f19652f6e02f8bda982b017c60a4c2380be308a025c05f0095013602f804c80db017c0364bd580be2f525e2c05f17892f6602f8bd8a1f30dbc1b4819521f1430627f90c12191473602f85d70ba601b28e5c3332089472602f905f0f9e471e14483029f1f017c00b8f8e9bbf017c31186251bbd471602f81ef190e1a1425c912ea3871a9c5b851c1877a2dfa7e5cfcb15b546fe1de830ca37b003c2b28c56a267017c89951bb82de0eaa8dcc9a122d53f3e5d283b11f9d430e02f8bc50dd11de63bc90c29f23017c00b8f90a36f156435387ab236b0d0454551b38d4e2b8a726c19d1c9946c629b853b0afa10d28d7c05f0bba178403651ad8dda1b9c158825aa3571a7c57a51a98d5e2a6a8d3c05f002a004c00b8920a34b1a9c5a151a38fe61b9a8d0c3b1065236f2892c05f224a1f328cfc16d05fd467602f87251c1a317a8cdc05f085e3e243408685142212ec144806ca333135c2048494a32f0074247825ca32b017c245806d0ba204bc2d7519383c63a2a8c8c6530caa15dc27d477f8ca61dfc328518f82ca06aa8c6c6f5158d462e09a836ea313094437451878d422b0a8c2c69f1585460e27b8650a303267481c517f86f643828bcd179158522164468884a2fb03cc6b1517b871a0b0c1f547c592ea20bc4b58c77071e28d43e24fcf92ea20bc4b48bc712d6230c63b837b05ba32048b590111d360d641ab84a7029a1bd441c806503763f3a865c5a10b36060486551798d422b128bbc199017945d68a2917380be08bc0254f0389a23c0a8b8c98d177d45be1e182dd062545b63dd8997120d459e0588124a117422c56151659b8a456e4cb916aa2b323744c687e49b37366c6815149814620528a0cec5159d425629190950a51446e02f8493091604d409e806d17a60212762cec5158d43f655b90ada2d6428e4cb8e7ca12b157c067508b95721a8c56250679b5e2b0a820cab705ba2ad2810c4ad092d3fae18f8d349f1b42243dd4f4795f62bd434f8af69e7f16d42d68163027d397e03385f49c3f2bec3828af49b971a8c34f8b109b8f2b245628db98d522ae26d7cac90d3e2b126d2c05f002641026cace191641301e6038b4e9b272c742dd8b3e9b1f363c5ae8b611b231aa45854d8f9b1e2dac3518b109b1f1a7c35a8b0c8953134425484fc9b1b2d946c08b6e9b17160c2324bdf97be2faa6c2c6a31629360634f8b7c9aeb017c00a8017002625926b9c6a5156135b658686b516d5357e15a8cff80be33fa35bc6b715510df610d837c83871f5c0e1484785d2211a696c3271b8d1dae16a8d2c8ed3017c0af806c8bdf1da4046876a8bd717ac03485ee9aab14048104d518f26446a602c56b18090df63eb837c9797009c5e54d418076419a0e1c2e90385211e3eb8846890312048a049c18682270269dc31f1b1534b61908d549a27157c8454d0b8ae240b2022c799008934261358f8c81f7071c87e40bb817603ea683c05f002a004c00b894081fb02ec07e4cb980be32e267fc0151e7d33860f9868699a7073464ac40d0d11312e217853a98770b744ae4a7587863a6a538c38b14db0c7c6ca4a6981820bc252ec98b06d1296600c80dc94a30e048674a4d81960c841774a4986f6428a522cc77177529061c58da4947b0e043de4a39877a444a500ca011ab9232e0e381f4872b232c1ca49ed84b21ba2233c3b11a750a561f683f3052a0b1a137c2d5061d028616a8e5e813b367c3ee405f80be296204dc27104ee0fca040c26f058d01f64c788ad1e8d018638a87cc80bf017c526846713da29240308a6d101230ec6a0406180be29344f68a490afa018404e80a10ca2026c040807d19a63644318409b8142017c52689ed149215f404d846f08ce2004534805f149a27b4524842f1b1928d60a983ec93db017c5268cff14da15fc233880914d2354467f8d80933f0e2c16a82ee904f141c2fd8d048ce317042df881888cf017c52684670afe36e4536406180be29342e580608c671f7c10fc1830a9906de1c7809f8b8a))) (q (q (ReplayFast.packedGroup 6 0x2b4c3568adea667183c40093330eb61fda99bcc3d135542ce19a86f521653ec65778ad707623ec299acad31a0a2b7a999cdd32616188c3fb533187622b8a997c3b115a94cb616e8ae4a65708240788d40816f02dc01f49f186a227c26cacd95163d4ca637382b10dd94c9e191833b14f54c96991874515c639cc57d532395ee39cc56f50978026341c00a9096a643083c0e5531f95ba2b0c19182eea63b004c68380150d4224ca98dcb3b16522b346418a92a633077c0e553178ece092c37453158272020a989cb6526231a845b7530f83d60bf2986cadd0d3e2b8a5f0cbe116a94c2e26d8dd2a61309f41815307877a2b42982c38106b94c0e8f186e8a5ff04bc09c92ff00d94c062d681970b654bfe7a48082a5fb490418152fb87622b9a820cde120814be61e18ad4832f065c92052f79506158453f52f5876e2bd221ad003086a12dc2d652f3876e2bfa978c74b1b894bbe1db8af8a5db175467152eb802604fa974c5cb19c54b9e95c87bf1a0637d2972d2e50e8a1d0c5b452e596d61d2c5b952e38c1a138a970c2af05520a3295dc4070dda49245d583650b6a067495d52df84a21bb296ec3e1256f067495b4f519ea22cc296dd03916a14b6605d8556a5af2cec5668ae701422a4a6b7c0ed1add4b5692482510dd21bb4248876ca5a70d942da52d183323692967cae10dea2b8a948d29116794b362d286e709c21db27b2c37b1eca336a965cafd19b62b2a964c5d100d94b1e59484ff16754b0e59192c316554b165648db3158d4b0e81c8b20a58305b40b78302a57f2bbc0768a7ca57b15ac2ae8a82a577138400b4f659eca0d5a95ccc8115e9484e15b9212a56f022c0ca8dd30b693d4e5548f5316b94ad616e90c0a56744cc18152b195c62ab48178ac8a55f41845bf52ad832a16ba955d0391a0d4aa65f992730b594a9e00984d922a14a961498884a5472c5c3568b70a51b48f427f928ca5432dfc94fcab30d562dc2910c2d72441491e57e8b83248e2aba94ec5610aba2c0a947d28f16554a6e255840708654a663538b7ca52f2bdc3a28afaa52b2bf456582d706b14a4e57f8b8503862b32948caef03862af2947cb170ab62cf2946c6f516694a2e06a80bca51301544d1528796f21bd45bf528595d62bdc941c6b115354a065818b210d522c927ddc2d71f7549fe575927d95ee49ee3548afaa4f32cac5808acf152a2e0c16b89c0a4ef02341ec52758e961f92939cdd3080e021a938cb7715ce2b3459d8b6f15261d2c0508d790fc93cde79b8b76a4df004c00f50a5a14a24ca936c335063e2b92935cb67162e1ad45bf524181724902934ca210f79499e5b38b170d462dc2932cb0f0ace2c8a931caff159a2784558526180d201ac1d5525f87162b0a92ec38b12f9496e5bd8b6d0d522c4a92ccb150d5a2dba928ca2124a22d9292bc2b324ab094c0e5525387a60f5400a525196ee1bcc5be524f85aa426a926cb670d662dfa925cb1f16421a9454f4f259e4a1f72924c2b7055e1ba2923c37d159549160ce81950b61490e57b869f15f549060af813e97272e4c5ab4cd185ae334291fc1cb0f42085a91ecb2509fe2cda91dcb230cc62c827e5cfcb154948e657784ff15d947a61a591e8a4672c549198b7ca46f0d2c17e4d7396ca35cc5b75061a0c22d9a919c6a916dd473e58b8fff9ffe2dfa76acdd71da9468e8e78b309d5f2cbc7578b1c9b8704d40b5836e9b0f019c03480170026058c0b6816f234648cc4b58c771b86361c8968920a4671eac18e82ff191e343c4a54dc382de05b42db8dc3062a0bfc67e8c8e9b87019c8d18dc307b1468e00b8013129615ac4b791af12c5370e00b8013223e05b40b792330f5625ac63b81630b6e019c034912d06de097491b895f1b8617448284dc3892a370c8d1523780ce05bc0b1836f04ba01a489683af12d231144b58c770b6e005c3dd87dd0fbe1bc439f85f70dce12543eb8069026a16bc1f0912ca46b2ecc1855233863a0c8c17f8950a12f425c499523180da122c743522f8dd21c5c724918ba266462a916c2b307c148ae5b785bb1685257e00a895ea1f70e8487d4a01920a22e45005229a10e374c2d94c5d8a7614d405f855918ba0bba913c5d51eda1f3438d8c7b02c205ac912d0870b66374c29d522385ca21da761c11f1d8547be3fd91eea4430e0451e921f9eca0d6290ec5391422037290dc63b0c6e14d290cc0cb219d485e2b5856714fd35562078d54a42b0e2c1f6521385521e2a4afc013002e257a7b8c1a51ee148463c68785050a0b3a907c889107948360b381aa92ef005c009801512ed482e3608aa89eb332041ac85b71eb14826025846c85a308dc11a828105a1481e03684310a69481663c8c80889b11342ab51958c224652901c75f24030b2c3c451ff853a06ec349820ca3fb13fc6e750cd8ea643328fdc56b1a1d47e62dd85a0a3ef16bc2d68135091601b2442c38b00ca0fac17690db043a083444281da805f0ef434c8665005d3ede1c588d31302263c7a083ed177633f4138911d02a63eda83bc38b11a626041f68cfd034241da8fac3eb196e0bb2723c39d1c8d45862ef9160a3e70d1489751f186820ca453d51ef99ee1cac3e787cd0bce417a017c38b063e0b543ee898f131a265445788bb18ee20bc185830d19fa2eec86d82ef0526055c253802ea3db078c34251eb9f52) (ReplayFast.packedGroup 6 0x4e92a62c0670eb6430c13e8d48a7db019c9f654c392ca320449054c199022bcaa5fc177034d52f62ea87d10f9a0e6c82f84b9095e52ee980853aa973263c45d8d2c9a87350c81c54b7978a176ca5acbd90fa136f619483bb1b7952ce7e09228a96315ac58e54af84a245720e4c2ad03920862a56c13d010d52ae19a8ac4a9530edc1ba82d7282d396e09a8e5b2315529e37181caa94b07ac03654a39332516aa50cb1f293f15ac544549d80ba24942e4549b8646349aa4cc25903954da65be936915fd525e0b2816705fd525653e8c811525524e8b48dc30605524634f8b36a91f37443e652239e3a488c40a548d8e2e51aaa45c44310a55226157836aa90f0b5c43b5485917e0c42a41c24906d148962ea8cf700c21f346598dd102c24892828c01720a13a66724875f1d31520600c80de986330c44b5547f912a0a62a3ec375066a0faaa3dcaef05ae2af2a3ccaf305ae2b02a3bce7d156d34ce2958523019a34caa31c71928c551d61cb930ea8e7413441c5471a7c600543af9302a8df124c4cc546d99022bdaa35c48b226d51a60b6806ca2ef4f948bb8012a8cf462c24586eca8cb124c9f190b1279d462e8c5806ca8c70e5c166825103d60a32a30d05f0fa1517e4c08fb700230efc008545d879e0f347c7545ba39a47da35dc6bb153551668999448a8af1c5c24584f30856174c25e545585ca3502a29c095012e0fc2a28c0131f21513e82f87d2a8930dac1b4813528915136386944b871a1ef2a24c25100d928d64ba882f12d631dc1c78a350f7d451e5ed91f685830b048a3409f8726027a465c27b119500460db8010a16b171485a87bea88f131423d5445900e1f52a21c18b288305740d5543f89ee15dc327543d85321b72a1dc5cb22414f9e4a28c771a064f9c60e4d25958a34945ae5217a42e2a042b68b02a8732bac2b38aeca86f47cc930934ca86b0cfc1a08a76a8672bdc3a58af8a863036429d542fa85e07c45ed8e3ea85f0a1c38d81e920be122c8d6542d97b61f4aa15cdc515d950a66e28ab6a84f18442d7542592922642a11c5c50b8620e2a10c74515bd507e289895ca35346a457b541d82c616d2a0dc6f1282d5066a0291cd20014fb606d93eca82f23144c789dd86ae1f7411d89dca8270614a09541587020b5c1ab541382f60462a08c7df0fb64e4c3a29390a81f311ca06d2e50fb9502e13f8368a813263463b9233280f2eec6e353aba7562e0aa02d1cd0b5d500e09a83aca7b34f645e053bd850e4b549de8e3ea8030e745ed53ff88e21b729fecc4516a24fee81c8b52a7f30dc415c813b00294fde65781f117b54fd6899836aa7e7124c20586e709be4e0a9f8d13704b2072c24886e9056a1db29f7c99d0fb94fb68e6853aa7d74f9c36b53e98b5e16b409a848700d94f9e2db84710b594f9609e8bf320c60dac2da91cd259205bc25685f4976f2edc0434f8f80263e3a858c75f216138ce9248e32a593173496453e389221d7437353e18e062f329efc5870a694f760f892b2a7b7418c8e653d9891a021a9ebc48d002d397e0358e5ea7ab0dac1b782af04b94f4e5318a1f13a63edc5bb53d1850e0eb29e7c017027616d29e6c7630fed4f2e1c58acaa7930edc7ae53c797064dac57e53c58d562a929e1d13322d14b163df838b25894f0654f820315a94efe14182b8a75b4acc13d93aca21f2aa45b89391221d4bee97d8afe97571d6c5d553bda5be16a483153bb931a4e6a9dccaeb153a2c346f88ad298130e7460453b7961a159c59053b5849a0dc235acb7d162a1ad45b253b3964a2cdc571876b151d4ec62ad855f14fd4e9e3ed874b274d4bf688292fca75f0ec457a535da6ba1f6a9d6d13306d1354e3ef93a71aa64e4a9d5c3bd15c94ea610982b88f1713fc68244d389a613843c553a7920e2b829d2cfc9135a4ca400b53a395c22cd43b58a8ca74305ac05e539f8b660d8c376539d95521d2c555539ba5ca1f6a9ccc5ad0b5e12ac09a806ca72f0ef45705395849a072a834d06916cd21465b8885115653b1e7638b7ea72747045715391877a2b7a9c7cb6b271b0e2c71c538b84b20dc29c4c13b0c2216c292ad25500294e1e586856116654e1689b808727071b9c994876ca7034ce4572537f95ea2a6c3528af694630234518505da0ba2e129bec1c315854dee0e18ac9158a2a5c53c8ab504061d1419583c31afa2efa9bcd3012452374c9bbc08b2481362699489ad1b1141765808b7116fe2acc82e8ae8a6eb2d7455489e115894dce553905d15b94dc63548b08a6df0ec456f4eeb9dd62cba9b6cc4d1aad428e8518c808a8713fc2a18522a6d732044cb8dc4a6d31d146e24df1840637c29b3c7bf06f633f455b536586f60e2c55b5363a4661efc3dd8df50dea320457d536181da3b7a97bcb5125e22bca7fbd2f71fee1594582535f876e2baa9aec7df25de1d2c9ac535b95f6070c564518da31a2b227aecf5d16014d661db8af6a6af2c045c2928722d54d5637a916aa6a74a8c5c14f5f9ebe2caa992d3250fb54d466e28af2935b12444d649a9892226a29a7c3b715e54d361a282fca69725043a2801ea6930dfc7c95347892218342d653458b5e16cc3118dd2a6870d5c0bf8126a6832ccc6ae8a8aa67f2cd46ae8a8ca57b385459c8b270abe2a4270ad2bd1c2909161ae83590536091299ec01302664cee98b806ca673)) (q (ReplayFast.packedGroup 6 0x410443c898122d61c145bf8a8f15c6298456443dd9b2a07163cd879d2b160f7463a81c515ea48e45688aef15ee29f46eb8aeb0b0645d26ebc55f082e11043588e01153624141a58c4d19062ada0e2d58b07ba31d418e81c516ba2b7c59983b105ba13fc6eb8ddd97d62a2a6ebc37b117222ec63b88dd1bae1e645b88cd5a8361ef20e2d58b07ba31d40e28add07620b7418e8b3109fe3354544855f01da2fac45e88a90a9e1e642208ce9161533562c18b0b1512110484f8bea838b562c1ee8cd5038a37748bac79919d107160e28c749bb31a8c9dc41c58cb60c743cc8ce9038a55f2674c80909ee195c3278169259206ac045808922ea339e3c7878d0e321dba66ad58b07ba31d467385832afa196c18e8799038b07141db8ce920820d2c66a4ce989fe196c46e88b917d61a8c5694c758f361e7458c8aed19d20dec18e880915aa4cbc16e8dd909ee193c2db8a8117d631d445c4ce98b0637621eed58b10121ed42c191bb0f3a0f720e2cf5f162e2cf454a8ae9088207121eed58b10121ed42c18dd9299e2d746748add15122c2c1d8832709fe03b416e844107b9533e2c4958b10121ed42c185791bb21564a6a8a8b15be2ccc586837b07620c9c16e84ff17d6105c45c88bb2a86313463b88c311ba234c2e285271a5e533c7d383570cc2030c61754d590121ed42bc855929aa1e6493085af0b6e190cabb95992b0e0c9cacd558795ae26bc51f89fb2b0d566e640936b130e1cfc417878d05763a5aaccc9a313de28ccac38a82a9ab196c40487b50af2160c820879929aa2b3c55a8a79157a565e27f9588a9ab0deca6a831f15d229ec4d78a3f13f655ee1db958ea9ab0dec32d957d01960bbc45586a329a937666ec8b209eab3e9c7aa8358a37755ec57b519f8b6a397c25691bb233e17d28c2d1851591562e3cc958aab2b0b7441b8df0ab271a7c5b3559190f23edaac5c79b2b153fae7db88bb1fd5563e19980cb2b1b3fd47db558b96b62d445a7865b163a2cbc27f8af3150e55fcac4c2dd11ba22e4696558789fe196c640936b214626043aa87570c0a23f443c88490a460b8c17289ccab0b13fca89ce7d1d6a2632930d58105fe0c049309512aaf355e458b558385561dbaac0c0b902be037aabfc79d15b530063ca8c0105fd37666ec8b1eaafb1a8c53f557ba6fa2bd2abbcb8516ce2ba47af9576aaf3196c20b9568aaef320432d82dd211155ce25d9572aaeb39242fa957389661e3a637caad15f62dac5b08ac918de548aab8c01b2a4e16d2ab7c1610b5d55b67b6952f20bd55ae1ba8c28aad33ed429154f9900a173c6a687cd20be12bca7c556795ea1a9454d5565969e1a94552556385ba080c1928d7eaac3200c87d8bdb200d1cae39587d092f325e4889537d8d462baa834d55f23564df4834555fa6b62dfa9bec69f26f955765be87451709556e5b0874516cd53dea7b8a92aab312ec39e555796562cf447f8a94a6e74dcc57a5555a5ca1d045bc55538b9655462bf8534a4df0054937554f820202f2aa6c6a9162d552e24595498b9a16b2aa3c69f2a89536600994d8a0cb41945b35545955a2b8ca7e88b91be146ae8d58afaaa87355c65f946ca90b35e418850a1a90a24320e2c2dd214101060e280409e773cec550554196522bb45918b1f165654e437d9164a5f34be4576553f967a1d2c59a553d961e1d2c58b553b9da62d9aa9ccb230e962caaa9bc6b1156154d658186b1153d54ce2ae8b24aa6317546b5552f8e5e17643e654e7a9ce1fda80dc19f1302039480d545585c65152836c0f1018a41b2a96c8c506b1487e16e837b22d60ec490f4f459e8a2ce2a95cbdb0f8e54a60f88686aa4f136c24b4c8b8a764fb463d8c8b0fa554965b5952395c637c4556552196d22b846f88aaaaa3f31ec3e98687050e0e92a8ecb3517d62a32a8dc1ef0c5554661948ae0a4ef022c93b448d8116006c246813f0b69545e1a08a78aa2b38fc2d79513850e54460b0806caa1f173c3fe8d6a9ef73dec7bb550d817e316a617c3eb07da0a440ba8c2e9d733ae4561550b8762447aa84c1eb2699541e26f84db0816021aa82caf72a071ab457554e78b96539a732c7651cc94cf696491950b594c0e981933d010939e63318e78aa03175c8e690811e7209ec37454ff892226629f5d3eb0f75468616e91a087572f5413e83aa9c3f1eec3df837b1c3d53f691e94dd15c52f962458be4a9f731dc4a287bd1bea1b5c3a0916b15f553e625d85aca9ef2ca459d907515995386a708b6ca9eb0f549f28082a5d71ca439a81352809062e2d786550316057497554f383e247349ef54cf95ee2b7c1bd94cea9e3120c03654ef895a16d2a76caed27823a6c56a54eb991e0e048d354e98eb61c4ca7254e78b5e14ec0ca9240a9cb492437480fb0d0d507624894e3283a2f0aa51c4912945531638a94c4a9c739249f154e19be22b92a6fc37b18ee230c8b583570de23ea2a6ec2dd11b927e619c89f8a9b72ca42ae8b3aa9b3005400b8932a7b7169c9ed54d79a0633f456154d596062c1455c84ff290d534e15d947ca9a3022c046876107b21fdaa67c2dd06b1533637d916aa9972a9c6f88adc9b0f00546c354c987a63a5404250f792d631dc8b5896b18ee2eec55b4f91802643dc7c854c78b5e490429d4ca3824e328c16354c38026005ca6154c5a98a2f6c6a353a58926) (ReplayFast.packedGroup 6 0x16a47e3878f179e567c18e87b108d608a40e5803d017a03945609557282e22ec1868adaab3f1ed423182389d7707144018ebb0b9e35343e6956f19653aee3ce8ebaab3b200ca91559b8bb2176c5ed8cb30f9e0a0cacc5565aaca2d4275dc79b1d7556663c78e6309f13aee0e2956120821e644018af32792548cab088032b323f1c75d8b1cab33200c6b54ebb9daa16dc2ed8bdb19660b343e787871cc60dcc143873f0ede0ad4118831d1582555c3ee898f115e21e417784ff1d7555f654595458d3e2a22a9bc2ef290e22aaa91d52f0e4a317a714ce29163107163cd81c4a7a72b9c6f88ab0a7732b6c6f88aa4a5072bdca6a9282a6e71aa4575535783de4d3269cc50b1a7144c60f49130a50b1a6c1895261aa9a2dc28ddd31b094652728a4c6a915a541b60508d790fb92f7e065832117bd3ec63a5895d131a1f7266ac6ab156125465998b3707bb1aac55041c5838a33541ee8aff16de2cec4a88799170a3ec4aae8dc5131e22ec7e9879d15cd3f4e69b8a929f632dbc3ff8f5b962a5354a9b495187ba2cec4a8879d15fe2b341ba82d7165213fc5b78a2b15ce1e641d8831f20da2e149b4837d131e26544578879105e368486d881292a31e7466a83dd159a2cec5948b6f038a1e643ff89511b0b4dcc7e9495195ce0c7c57f837509fe4f4c54943dd8f3a071466a83dd1f62254457b8afb131353546c24951838a33541ee87991f622544a6a905d076e3d6c56f8b6b15520b7452488d1119e537c62289889eb728947ad510f8d562a627adc37b1eb60edc3c982dd2a8a2a643a282c5227637127adc3b71eb61cfc3a294df1172548a7adc37b1eb52546acc959d12a241ceace907325ca37148b2898f0de24b3c16e8c87237541ce5748b7926ae0b749304fb18f3220243ff94d5250a3afe3ce94d510a2289483988bb1f623afc56f82dd221d3afe5128ebf20e622ec69b93b922071ac454c5073876e0dec4698981131e0fac8b587dd05761bc48394ebf94fe1ac453b4db18196157c47e88af190636c417a43dd8f3a0f72088c2d71656044454a4951a47a3d7c946955522c90f76abe8799038a41041ee89511366290c57b89ff24722c0455b8ad1077a440a4a8c37b2b3625444df8b37149e282c56b8abd167a1d141d8831f22ca3edc37888af0d0633d60e68a6c92a30dec820858919ea13fcacf8ac9135627dc51d8acf156a1d1475f8dc522ca4dac54b898f0de21c1c38485b70b8a21e43418d611072199433381e3229225427adcdc526d626342db88c31eb5567e820858919ea13fc1bd8111152a0edcabbca7b134627bc5199103863e3edc45d8879005e444a67ac37b1376292c5038b2b15762b549978b250e8a33d418f8fb722ca129c457870926910f76820879907ba26cc5218af713fe48e45808ab715a22be41de831f22050f76abe87992b3a0f7459b8b3d2a7e55dc59a559d96e22da45b592e52aed56665908b2b164a2c8ca9c95778dea45921eed57707ba273c50d8a5f2b31510632a94410b6155f666a81c50f3a55f2acdc9cf1436297c5909599958a2dc48348a8a9fa71c4c340868325363f4a9e9c2d719f622ac45788770cc62de497793d2aafb1e643ff90412b1655f457b89cf1436297c5908ac516e22b7c1bd83b12b1e2a2aac5d04116322bbc4df8a4f14162b5c55e8b3d06f60ec4ac78a82aafb55f4abb55878b5e16d4964929b0e521a02abbd5772af62b544d78a3f13f62b445748ab514f641a61db9068aafb1c4c9b9954b0d021a0c219898b179d55ee18f832714f155de820957715da2c0455b8ad114c229f2abbc37b07ba55dc4d78a3f13f62ba455a957b14f555de1d884ff2a8e34dc45c8cb512ba33ec563554794f22a544d189ef14662a34881d1031f6d0f764dd8a4b140e2cac55d8ad5265e2a0407683dc99ab33545ac55438d522c5266accd516a1548656f8d37151553561a591c4a99f1c4c3408683253607c40f491aca83725744c653738e261a04341929b03da078c8d64c71a5361a02088c0cb066604446388a50a4c3198c84451bb917621e43319520a33f07a46105175a536427e994907781f61bb266acaf320ee33541a39261233e16ba66ac799163a2a1c5978b5b15b613fc1bd83b705ba34dcac488b91176198c63b8cd516a541de57987991fd72c7454394791b230dec4e38a1314ae2b04abd8b5a9b0b1aac54d4d8199f62a1a0d6c171031e06b26b6cd37150d07163cd81c516de2d94ac587991b022d945b78d850fff20242c18ce90f6907163cd81c487bb0b7418f8fea87531a9455641c5838a562c1ee83a916ba2d8459887ff0b0636423ffc4ff16ba2bd41bd81c516c2296c4e5958b0b1235b43ff8b672ab64bd43ee916526d6263c4c687070e1217144618823108221c444e8dd71c171e7456e4dd791760b74705887906ae3ddc684820922dd35b60e28b6116ba562c3da8d6d0f32375a6b6c31d15ea2b749b982dd275e0d2c5448ac317d622ec83b43a9838a3d1c0e283a91ada0ea40e28dca875307141d48b6b16662a2c382837b0f7a260445d8d371fcd41a61bd82d72b1d34de16e83271a6d0ea63ce83a89baf0d241a39068875307141d48c7599be2cda1d4c65b0752196c1ee81c518ea0d2caa34c758f3231d21d4d58b0b060f740e287b50ffe31d493085af0b6a191c1d484650812135c2294c7589fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2d9452d8a17139641a454448f1805e42ba285c95f16ce2de423fc713198502462608c830c1e17dc0488b2116662bdcac28b7081231304641860f0c1a18442fb850b15de48e48d38b0115da0ba42c480910b9e20143e687d105160e940b3847f15d649ecace86a315e911fe4028b0105d23b34ab34091851e290c4d989ff15fe4bb457584410ab61e2c8fe88e9120a22b416c82db189a263c04887df1c460f044128baf11e2205c23f840f10a54bb617492ed2acf2bec3a287db131e21e49d9c79d20814bb62c18aff05d2202466186f10f6a2eec4c0897b10f23114820935d06921c4cab3450b8982320c30785f725da20142e787d106e6142c9d955d385ae2cf4aeb8b36a767574c16b93b31ebe13fc91e95d78e8a1f844c788af19f62a0a9d9d5d305ae21dc46e88ab131a4ecaaeac7b50f3a0d329d9c2d70f3a3fac9e493b30e8a1f92ae9cb2b164a0edc3a287e5131e22ec3ce95a28a1720142e787d105d21f3414583a502ce051c1b982d72b3a1c542858ecd2ba62c143518b30aba713fc45388dd115226343c58b172a7a1f82766c58320f5142e16b8b191376281c5958b1f2a720edc3f2879d131e2b5445788bb10f20c7c5f585090a163b32976c4c11906183c2fb92ecaba3012c8a252ed85ae16246c092ed149e2cf44df8a0b1676428c1db83750b86171473e898f131a22bc43c8c771186141428185191f4e0d5c179883d036a206aac7c0450f694bb627f82d72b1e0e0443b88ab2a263fae67d8a949987202427b8cc29eab33ec5444d9185961e1a6c0c2d7149626ec5958b2906ea428c1db90ad1cfa129c4c68c7711863d52641cd8116a22bcc3cc8feb0cc6196c6c882e916b62d3c6418b529b232c743c982e916b236445434feb8f323facace92ed1da93fae1748feb16b137ce3c68df30f0d573e5498ae706ea1daaae2c013002e5712ae6c013002e00544ac55cb8d4a2a62ae4c31f2b8f0ccc53d55c5802a25ba766c31f14da0bbc0e88ecc9b03360457955c38e264922adecad32b771a8c56e558f967656145c24d81963a2cbc27f837505ae521c6c04f77896a13f26c0c8ab1b013406137869b0a9d334e54880cb1c62334c1794935850e1a22260d58f038a2db417484c10b9e56f432d866316c62dd47b08e3f1bf25452260c1c52b7a2e0495e84c08d1b174484044c1838a2db43318b750cb62bf459c8b2709fe289c53589db0b12570c5bd83b3019a171468081b68767199c33286630cb613fc49a8709058640444c0898312f622b44ab88c10d1a153c2a584c1076624a63a29164898313342608776876706143048929126221b44128f7707663eea49ac37505ae57142e195c12b7622ac1db8934ab8b0dd416b84ff19fa26044bd88fd115a23047ba881b10de22641228f77024e06042a655bb86ea0b5c27f95c1104620e445588af10e2225440a88c1021626041228f771f0643a4add55c3838a2d8c0e28afd2b1e53945c18b2714d6276c51390691521570641c883d102a222406282ef05e60cc40ed54e58e2620043ad87f70f0a1b9ca7284f7253556ee1ba87bd1902129c16b95bb030256fe1da8fbaab7b071457e8b2716720dd427f82d710ee22ac67d8a90ab7718244948931103220941d98fa6ab730334292558f838a2d5a6ebc3c31bad3cd62808f34aa570e2cac74385a0220e1282ac80520a92f7e16a8bde991754ac64551f98a0247e2aaac7712aa93bb69138eecab6f201c87d8dfb200d48d618680f301e248d279ac0251e693cce2668f3289430264250531d802e4c7272dce5b00d9354e3eb8d52a2ef04f48bb402f807200ba88ec097223925e618f89789ecb0b5c7b24fcf86523f3a829c1ef20a541562bf905491d311144745097802e425a84dc4ff2135446e371911aa39301ac8e4405f84b2017a1bec2e906f95076311941caa5754acab653ad80d64eb29bcc53326f14a36288928ca55b06749564a5185ae294274cc0671d311e2e2ad878aa9931d9ca64530585ae4c12953d2a717e5362e27b8d8aa7930d4c9e455b58baa14d2a23c49d288d3fde3d38ff6a32f02348cb447b893a11ea89cc5332271441e20391069e330a2c78c55b3812a025c1f955b18d562abaad7c6a715f556b694c8b6eaafb2dc48bac6a116cd3ee638993e299bf029c12241c5838a3ee43cd8cde9f73201475dc5cf1ad5372e6e58b0a9adb1c6c34091750d05337e0e28d6d1f7256a4ad38ebb16aa1e745798b5119be1d146e2898f117655f469b94178d3e2b727dcd5a7038a35b475d941719072d545798fb90e361a0434181cd081a1e7458e8eaf1b8a263c59788fd115e2b046418a7b2b570dd453655a98e3650bc34155a78f322d6a794c3b71b8a3ca47dd559f9daa2372a7cd4fd131935b63cd879d038a53e44028af3038a53e44028b2f0f323aec0e294f9100a4f24acf8f25131e22ec6b6880515b556963e48e5320bd567e59e8b71152a2de47af8ae90cc6567a9a0d34115bd568e58c8a811a6e2b52ad0cb3d16022a547af8ae92b3f0b74acdc8371a6d55be0f88682aaaf07b434154f9838a555c2e794f91a9a1f34145956f0749555e0e28d6b038a17642ed941718f6317aa0bcb4f17c23aee3cc81c510063aeca9192ed8f3a200c03087150f9e2f6c13e8bcf25da558482085cf2b361e6c1418e6308a60a1c1b985db0b6e038c57993c90dda) (q (ReplayFast.packedGroup 6 0x1e7470c86631d9607142fb850b0c1e39f44c688c318ee263c45d87930c1a18449e495a310e6293c4df8b3b12ee32048b5837b036e3e9c14785c307660d5a439c5f70c1e39f44c788bb0cc61e443068f5b10e63f4c5734873a79217dc73e898d131e22b445d88c318ee1e4c7d387910bee1624640916b06f606dca6f85b70b861bc41ab83590eda4e949c18683023a0a3c24581f103d234240368085113a225406a80a3017a21cc07281270aa601bc34d883922de26ba7add07316ed3b2e0e2860f0c1a202470594cf1d7e2dda70cc79d1c3207142fb850b0c1e39f44c788bb0c1a568c7658b3b15ae42b46f886f1190e2a82765cecb09fe39f44c68c771d5a53f446e89af147e27ec57382e505c632048b581b72022170c378883d0d024e0c40d840d08e2522a765c4ff1cfa263463b8ead15ce4b3c8b54e19838a183c30688091c163afc7ad4e0b9012160c27b87b5194f14848a2450b838a183c3068611194e198c7058b790cda142ca674ca7838a183c5958f5f167a17dc6534e0b8f3a535482e4ca78f3a2a542af8ca69baf11fc0e2860f0bee375c5908b3316e213fc7058b6f0b9e20143ce912515be3b547564e0b96422d740e2860f16e22ccc27f86110c1a341c52f89cf143617dc85190ad0b6e170c2e286f10e0a1bec386883916d62da4a3893a5010a1e7405190a71d95375e23f81c50c1e17dc70c8dd72ac2173c40291251daa4194972879d1c1652445984e0b89fe4f243f2898d29fa4f243f2898f10f20b74a0b4dd7838a183c30686110bee375c59e8b3b166225dc8568e7d29221bc437d898f10122cd445d875f1b221e745508df115ad375e0e2860f1c3217dc2c484ff1ff61e4c32d8b6516ce296c4e5837b214642b41db8e7d0b8617144c7898d18ee230c7d3883910d622546eb8e0a9ff7386427f81c50c1e17dc7fd879d29f24a3c7569416a51f2e145b38ae906f61c1416e84029ff738640e2860f0c1a18442fb879d2792568427f87df1d5a263c88f8ae7115a42b43c586f119862b4a70ccb1f1ff6558470c4ffb838a184430695c50c1e2cac2fb8b292a82385c85688090ebe1bc46c88cc32a6911fe0e2860f0c1a18442fb89ab14762b1455d8c8f159e0a3c1db94550f26196c33186671d722b1c947847f159a2b247b7837b214642b43f087090b8617144c68839118622547fd5455838a183c56786110c1a323c1478abd158a17dc55d84ff147626aca3b898f14f2157c45688790a9625b4a2a4ead85ba3ab2641cc8316ad559e0f791312ab5558eacd8a90aab708e411a82a704311cae3fd90fb17b61cac6a34efb9df62aba9e2c6e901f61a0a772d3c516a93b2e57b8adf1d964c8a653cee515d1320e5a88af31906198c32d81112ab61e645608ca7169e56a45a94ca7838a329c2fb879d0cc61e4c9e48b5b16a62d6473e94df1319556e0e285f70f322b04ab0879d0cb62d3c331955b190e2d6c56d95631549556e378871316ee42b45bc4c8395e6320c58e54f996fe53e4a08551395122b74976cd5d1a6234da669cc4d18ee23746b28c00990707143ce85f71d5e2a1c59784ff11f62b6a260c2dd15b5044604884c10222183c5c18afd05ae2c9c59c84ff16da17dc1ba8c830cb6198c332866716c62dd4976871b295223f44578cd2a5db2e0c1db837505ae289c53589db170242b48518e7d094e17144c7898d115e31dc4618fa72b81320ea898b828c832f1c0858dab2226152c1038d4082232d5c048c4c10bee320c308860d0c1e02443c9811115ee469c32d86630cca199c57a8af9251e2bfc5808aed148626cc4ff82e908fe2bec3a287db131e26344578c770c814a3e2e788050e361f32320c38b177606dc67e900f094e570223fc47f0c8136162c1958e82231e4c307860d0bee0ba408885cf100a35343e68373051637e41d2816725da36145908b711cfa263c4578cfb1515361640287930f22196c3318d811b0a4a3c27d86590ab2574caad871b16e63704587555b8cb61e445b08dc116154bb6ace80611da94a3e6c088051d9a4a3c38d879d27454a3eaad87e1131e22bc7aa4d85a4761c6c58f4d8196ce1c6c5bc41118f26183c30686110bee16246c08111139e297c6838b7116de0a3c9ac90a3215a1f7c2e185c5131a31dc4618fa7282a0ece420889d1a1104462c485f70c1e36043c987910c1a0ba432d8663022219041d98e7d25da263c4568d85167647f63c58b149b0b39f44c68c77131e22bc1c08cdb22d61bc43408683253607349c182f316e62cd4587851d1b810ece6c08b3d145e2dfc4f18a73170a2c5c947878b0766241463b81b68c8319049768d8525de2cd48fe8b0ea5db4bd45988b0b23fb1f7c502cc370f1519065b38d8516f1044632d85890bee183c6c082e9074e1e4c3c8860d0c22160c8fe81111cfa070c4c7898d115e31dc46192ed0c8218dc31f8a052ace0dd467d8a92aacf0e048b586f10d021a0c21688a3084607340f681e308da0bcc036803d017e04cc0b84a058cce199432d879305d22d9497a8a5b142e272c5b08a050702027c7d385c32b814bb6457858305d21ed418e834927924bb4ab3958b1675559eae783811b6255da976cb6507023d52088cb3d170a2d9c1ba8110a3fb198c32d82e90a1647f493d86f10e2642b45bb527b8b0620243da84f719861e3c3418015050208ac0f951fd8cb6) (ReplayFast.packedGroup 6 0x41ce839813b27ca4e2c04150738112022c8394d4d900a173c6a6916f073e476425a8c0b0caa4e240d54dcb9b962c32ae7c06900ce1cf2a9cd5391641572e05e80e3291120ee4e98a1f14c620eaad3c9cb142e296c41d495989761ce24a0c941003e1aa44ac55a18596084c11b53b9a7722bca9e9d3d315fd4fde9fb8b50ab3b572c56f559ba2d204d4a44d48906dd56463c7878505560b3aac5c6b1157156162ed8cb2aaeb1bec563555b96a61bec5a741f783ee556a9d3d3a727221f7aab6ca8116522aec1c58c28aacf0b54a9544b188da11ac25884fcaa4b549457d55618696559a5f8cb4f17e22d52168ccff05a1555e16a8d7caa8331dc5aa8b5916a64e3456050218b6a40842d74325863e0c9454b552f8fa612f48ec4d27863e349a071c16b01c531ce55a8ae115be29ec7118c731b0553e62ed8bdb18f6555a1b0c79b06c1533e1e683cf212d53266cf9410a96f0a2c1d6548da96e45baa16cd89259a16ca6becd7d0fb94fde6ea8b4ea7c72dbc66a8b7c80fb01f471152cd826a42024e6c5b5026a17d21b0c361165d11fe0f79236876723f443c852305c20b7c4e6436186c20eccab243618f322c745a8847f259a55841b0879d09fe0ecc76a87a71906271c5098a57169e2d6c5a98adb16b20ef43a586fb0fba3ec44c682e105be31dc4a287bb0f7a06dca2686d70b6e170c1b9883d08e245448f4881b07ea258a9dec3a9273f4e7c9d0c6b716b94e7e94183a996c20ea45b552838d3e4a0c5ae52dd85c2206a956cb5d25062d821b0c7a7190611fc966922f0f320d82917c259285a48bc3ae801502760dbca469132a4970b3c3c4436188fe4b34ab083b30f4e320c3ce942d06c24ef409e93e325ba022ca6480d524961ebc9d094af06d60b3caba92aca49750b49f1808b299202fc757913505fa122c1b991510b6e4fdc925486789fe219a1b0c7a7190611fc966942d0f3a55841a59463277a4f8c04583611d5e532491b9135017e0dcc38b848b273e16dc58e93f79a9e23f44c093f6a7c704f41f08013254e0dac78c93e286c3022ca6482fb22ba39341b054c9827a02f47409176a77b1e9c641847f259a50b43ce8963277a51a627f8b1ca85b1d7c12b922ea77b124c23f92cd2ac21e9c64193bd01163f249e785b70bee39341b99133096e26d421d8eaf0a96241463b93f78f7e2d629dec01707c2538c03494589d973fec00a92531d954e8609e913305ee122c05e8e810b694b7646581f5050e4572031c39b25ba52bc72380850106018a96ecbdb195e1c8472d52cd87662f8a606c73d2ab230321b0c13d23ee4f942da8361091651a417f43b38f320eca95dc6f119293db63938e0c9dcb3b945a8499b80d2019c39c43b38f4e320c23f83b313361e749188f6d003a07a4611806925820e6409a918b06d6094c1f0808b092e49127b6d2311eda3f2a918c06703e2308a7e5d13300da04d49ea4f6d8e4e1a042558f6c97eb44d43938e52933711fc3ce94d516a23b1ca6a8adb077a28944cd43b38f4e320c23f8bf50f3a0ecc7dc8fd50e2642c434181e903e23f2ca2c913300da4aec1f08e4d010603548bb4fcb89163db621384b722a2258a1d9c47f0f4e320ca6a879d15b636c4a2c83af07660c744cdcb5b1f962a1c4cd8f24876744cca2c913505fe07c4ac0918b00da095c0b680d507c20ecc2d94db18e3a122c99493831b124b3424085b5027a4e126c0c71d23152fd6ab6839b1eda2f846c08bf50f8e176c5ed93f722d204f48ae8c8d04924b743444bf5873632bc63d872f0e6204d48c58c8d1c8a094c5fa83e09b032f841cd834722620bf49fb8c7b026a39125f0c71b27ee1a0a23fcb2f16a22f843d38c831b623604ad3873f0e8a1d2c5aa8b530e263ee434190b10dce1ba4828827b02760ecc918847f1c9a066c9d04d818e7e56747b68d8116fe4b9438d93bc9b033db4ace873f0cda1d043a295551b024ef69de8c710dcd4ef638d8f6d1ec21a0421693bd23b250b26d8cdb1131e569c3ee83bd2afd5246831825ca9170ee415f83f09b632b046d88b5b11761e7456d82d51a5a2a1a6d8cac10f4e320c5f08f6d16b22f8458e838b150e0ccc6d85455826a0dc2478c2d5063e23c46eb540185aa21e29beca9f06622b549e082d5215d4cae63b90ec9edb1fe47b6928faa5e4762941c6ab154d45be3e694010f9d42f61ea8eca97c32f845a74ffb9ff604f485e4ecb82764e2c8b74be19d962f828b7c0890c4a53d4839c493279d3fee3b382572992124c3774fd396e62da434f8b5e9d971e9c6418ecb1006449c2ec85db23b232cc3e74ecb95823b2c5ac4f5b863e22ec4568dab22260c34995854a9d972cbc58e879916b62d3c5a884ff0cb6271c5098a571bae55fa75fc7df0fb60ebc70cc73f1d29375e16a83bd063e56424f3c9e7177521ce16a8f8c88ff022409d85af0b6a12b47338e5f0bea0dbc0b691770766125c00e825c8767124c12c8082838b071430783b315ee2adc91c8aed160211fc3ce85f715de2bec3a287db131e22b4285cad112c229f223fc1c508fe1834705928315d511fe0e2860d15ee2bd48d58e0b26f90ece0e2860f0bee11fc6eb850b07662dc45b783b7215a1f7c3788995105e21cc5b5868303de2aa43ce8a4915bd21ce28583b3038a183c5b885f716de42b437886110c1a341c4048cc31d7d142e402956c8767))) (q (q (ReplayFast.packedGroup 6 0x33167148d3a99771ad46398cc5197613fc84d8a8b2aee29e2673d12b10120b2c6738d911c6e37dc835837104ae41e239dc9772b9a5714683895f223e0ef49d884ff1a0a30dc3ef443386c2017c026879d225610cc04482cb0e760d2c11b8239245a083c0f593e5010a443696493e88e77017c21982cb01120d84404804d0f3a01f4895910d218e48b46c88e3704660a2496491f70e75443602f843306c22024026912b0596339c6c88e371abe37de09a806d296e520a6afd12d0b5d339e044808d0562357c1b88369046604d49e8443386c2017c404879d225601f4219834b0f6a339c1f093e51bee07ac0f092c927d24432673c08b027616bc9648643059a339a219c36100be20243ce912b08660f8494784ef2426174496482cd1cc609fc845d4b706d110ce02f8361011610cc3b7813b22562024aed85d125920b343c3827f296e0dba219c36100be10cc38c933c88670d8402f8433075e04ec0458809009a1e7403e85af267a0b341288ce70f0e0dbc321873f050e1ed4119831d03f2422c90cc045159d422e35a9557211533164df8a4f14162af4ab38a8299770b548454c7396762ca45668bdf15251ad6ade8ade886704ec3ce912b03534f9407f819f035241aa03ec36100be20243ce84330c1a184403e86b518e632ec86382a9055e33143c38729231532ee90c81352b021cd49d6806d09ea32ec662521986d60dc489982a5198931ce30888092baa18e463990c723fb0aa43c64c73a25631cc09a8c2327a22972639d06b06e2174412985b325363bca03ec36108661844306879d00be44ac404804d2ac24a3c1658cc527e204d4a03805f06c244ac3ce84330c221834404804d2ac24a3c8fe82cb198a4fc409a85d10bee1dacac39219218e48b46c8823704661bc418e81cd18e61e4c3ca85b308e201f290cc05f06c244ac3ce84330bee202402695610c22183494791fd0ed6561c1658cc527e204d42e894cf0de216cc1b8847125360ab43428237039a0c7463987930f2a01f603e89bb1496281c56a8dd7157501f63c9921905aa29e45628abd158e03b42af807ca4332b5c56f8ad315c21e2c3a586d7128a24123b5cb2b167a2ba4567876b152931ceac38c7315aa0ef4ab6890698e731ccaa38abd24322a0aaa3c4ff077a426caa38a8aab0f2b9c1de9270a99f20246c882b106e147f638990b088671e7402f8361101247f4219808d09de0f8490985d125921cd473194c984f20a0c1b45465859a398a909c655288616ba219c36100be47f4219879d2256519490986b5299217342e892c91a9657caa64c80917e65324acd81e903e2533aaa2cbf304a60924a67d3e901095326899839909ea43aa909d12b10124a3caea9587026a1cd4611868127a2262c94d83690b5a190c909546586c220240269561251e0b2c66293f10ba204d42d753f185961cd40368d9103da357c119528f9aea25dcae2895f223e252c5308c8e886720247ea871325365194675843309ea51028fec3610276561a35ad5cd1a0e0716358945080bf0d843d3805f012302440e2405f86c2017c308860d0bee47f42db85a70b9e4b2494790970d6a473c9f894c9280f0dcca4453f1a99e418a947c36123fa173c964805f0ba217342d285a70c2218342fb866d0f3a4e148e7928f2bf644cca448012a70b094484086eca3fb1e748fe805f0bee3654aeb91cf282231d44c784ff115a25846a652cd900a52328fec05f0bee0d84336926b0f3a47f48e795eb251f48cca0895f1251e263c4ca92cf094e46343dc88af117620bc16a83bd205e444c18f8a6d03660fb4a298c3d1e2a076c0a9920ea3fb1e741b0926b00be18442fb8db1285a4a6c2d595e5075e0f8492494890de20dcc89991fd16562cf45748acf17be2a528fed411131e26344568c770f7a2cec59491fd16dd4a3eafa939aa4d7201494787d09fa7577c34084af00d9293616a8a4c9a9b2a2caa28a8e936b35845f99385259a16c202fc3611a9a578c3ce94072bae1ad402f92511daa49ac97283bd281a57744c687bb128a16dc2d684710dae3f4a02fc05f0b9a4b2412889b5218e0f8496a95e1223627f24dad449225a3c642d486ec80bf2fcc2d6934723ee26d400a805f1c660a1c9f854078f3a578c1b08d4d2bee501c00d813d27ca2fcc2da83e10b9a023424b540786c23534af1879d2bee57ec2d695e9233e501c8e7519f803a467aa03d29b08e248ccaf894072bde503437892cf0f72263c34388af039a29b46e35407a5ca4e449c993970cc61bd436b89491306501aaf4c3611a9a1e74af195f72bf657a44a055fb86c216dc2e685d1259257ccaf891ceabe707c49e155f1a46657cca06939127264e5caf88db2abd34aa4af455f786c257dc1f092490e3e57e696491f6abef36c41b093e528925164a838941271604d484093d10d05541e2498d6125923c6496f49b5a14a124c6b085cd087227f44da950708a157d64c68c77280d57ce4c68c77246633f46e355f1abba4522af7d2e528121f72af6d4b70d0557aea6a8cdcabd3577c9f455e7934a0fb2af2c3710dc61a02af1c3611a9a04ec3ce85af0b6a16dc2e692c9225a4a6caef95d70d6a5784928926b2bba1eeaaf0d2d504a23c641b755df8d0a0a2434055dd92f6311462ad2e518a9576e09d9426abb304ec2d755d7a61a2b7aae9c2d5063e43428b7c1c70d0d) (ReplayFast.packedGroup 6 0x1e3c15890792115107e40487ff0c1a184493d87290e6a4b2409a8ecd02ce0daa0d4c36100be038c404879d09ee06a43ff861103f7431c8fe83e083530d8402f858301c620243ce87b5225613dca2a87ff0c1a4514aea822f251e1d7c3c640e383524ef4071879d0d1a107c02f836124d62edc4cd81fb22661ce4af9827f22b907ee1b0805f01c606a43ce868d083e2edc378926b25424f8c1d7858309361734278842d095e576c23283e10876023422985ad07ea17dca06898f131a22ec456893d0ed631dc71b87bb02b207ec62a82030d5632b45b94c5595423cec5558553195a0c244ae476b8ed62b8a20fc361259a315420f8daf22661cf403394af197536be2e6848b2712431c1f082af0ddd31566d8841f0e3e4b248c582570dc64e241f0468d8f3a06a407183610d1a4f0c1b9839b22660e5caeb8d731b5e49a44bd8c4518aa4a826d7c5cd1ae6122c8a88daf0de24abcaeb83bd0c8e1ef42fb897b27d231148528e190fb936be245915128d64e94852468d8352038c1b0805f0b0649ac3468bb719ce13c42168d8d809611ba673d13328161ce25dbc6830d0207a40f8842d1f9529765b5897916e507ee4e78a1b14be2ccc5908aa909fe0e340fd855320fe20f24dac6ab155525e633186d88ed7443c56f468d9b6251620d4c0e306c2017c2c1879d06961ed4a6a88052bae36540d483af0d1a36349578ed518ea3534a0684ff0abe263c4c688ad18ee334c4b092690b6e17dc1b985af2b020bfa346c41f0d1a0adc15482b3055e08c437781eb09161cf2346c3e10c2204ecaec95e12679107e92492d507c24b2430891f68353038c1b0805f29aa1e740d4868d255e160c1a587b5100a535439992512bae0ef4a06898d18ee49a43dd83730b6e48dc1b591e903d604f48528fcb083e13c424384bc8d1b0d84a6a834b0352575ca2c806b0b9a122c8fb9347270616cc2fb86f12b020bfc1b992af0c8f0ef471b41a98b0653541a587b5100a3632071c0e30f3a06a41d7805f06c21624346864719ce26d492f838b1b5d038e3ce81a9075e0d8402f858324d6038c9f189790ed62edca0685b7131e263495895db117631dc1f0937d193e02341578a5d0f7a0dcc8ae8ef3003a495c229948903ce04d403684f1085a119252ed2cf231a1bd494689d3143e298c478497996e22dfc5748acf15660e2c162820312f11dae1d78a5d24921bc438f9081259204d4a4483731c6e17dc8fb40e386c249ac02f879d03520ebc2c486470ed6339c5db85b72bb60f8408082af271e04f48ae80e30179339e5958b3d15d22b3c54a838b17bd2edea06898d18ee4b123b5c58906c206a41d7879d24d6191c5db92490de21c7c84092c9026a16bc2fb948906e638dc3b54bb786c206a43ce8a5d87c2184452e871f2679297696a92c92bb5191e59d8b2913be2e145378ae7159a2a4c5db80a10abe0e241c388b9189a46eca7b41a98f3a191c1b0805f0d1a575c6ca81a9051e4abc63a84ff14ba3b546738d4d077a03b42af940d131e263447e88bb115a21e463b8031191202844b690e90a9e409416f8c9f14762ebc221881699cf2b3462a8c7385aa3aaa52ec647255e06a412b879d0c8e26d41b98368936b31d4aeb8d951a9a0ef45ef906690e7114c23241a986c2017c346879d0c8e160c4da85ef0352425c30684eb27ca2974852887306d60da4a21824d25921942439d2511daa575c1b9920d0ca216dc6398f5f170a21cc5674c73abae4b945db83bd01392ede1de8c7294bb13ac22493d725c506a634681a8936b0d8402f868d0c8e515484b860d09224f944da90a51c424e2c6739136936b0d843068d612a0e1734a24468d8b0620142e787d1073e476427890568c8f0d8402f858324d61a3402595d5136a02348a286470c7e2fcca0349b58d1a0d84935805f136a1e7410b94c9251e18349f28a5c936b0d84935879d13691a361b0926b00be1e745db808902021a349c7813d2b954e3e044808d271e021410781e324a94e3e2c484230d02577c37892c927d21ce42fb849b271e2e14567838b0ed54e3ea089587131e26344568c770f7a1eec0ac938f1376292c1c68f92a71f2eec55a8abd232729e474ac4ff12c1327e562938f16d11a3612b8e950d1a327c042468d8926108c9f9868d28593a568c98e94976f017c1b0879d24d626d4a64928f0c1a4f945db954703c6266ca6786851c5a10b49ca806caa8f37a45db54cf933652da5dbcbb70846021aa64d26b0353184409d81a8936b5154947860d136951563089072a80f3bcc129836906e2501c09a95ec9de73bcc2118084a4d7173c93549b5892226d42e8938525912976a6494cf14ba108c216867f28aa021a52eca5d0d09533e52e8682a9935324342868113364f42a64c423085a021ca03868328ab4e5439c5407931651549e853f18e8a35f202fc3610f4e017c048407d84760ae202fc07d00be335a9e1c36b06d204d409e88cb22d14df6590937d1575484e1b98e378fbe265c3de4df784ae3272673c135296d32ee14493c28e770ef4748463985061e3a219d4c9059d017e02f836110121e7402684330bee1834308873b059632ec1a587b5046e18e415a878c9977017c1b0912b10121e7421985f70c1a184439d82cb009a01f467383af218e48b41578d911c6e08cc378828900da04d41b783730ed632ec56a8b291576)) (q (ReplayFast.packedGroup 6 0x52ac87653638b9640d49bc8534a29f084c4a0931326c6453c58653638426250498986ad0d7e2daa989cc650276172c2d6880124ba13d4277849727ae0f4c9e6525d900231942e594430ca9462e5b486ad161d453e3538b10a1db2dac56293870dea49724a0c79912822d5a846cae51d0734dc54849418f3e25025c9d0f716a1250684689410f322e4c8c585d5239a175c74190ed229e260441487ab063a01349898bd30e6a07c4344937906014c4e16681eb0471453e8e685b724624b9a876d18b0baa4962741cb930b6e4d8c3d583411d0542368c585d512821e645c985b724b24d9c4c088290f5652ac3568335157125068c585d3239a1e648a7853312820f4689993ad25660bfc1e881eb06a125068c5914f0f322e4c2ea85d3239a16dc109894121da0ebc1e88b8f2a821eac975842912d625a47fe8c77178e4b5c846813d1a9655c42da84d10f1209e4141915ca1db084c9f287a1171e55043d592eb085225ac63b8ffd29e925068c585d50f3225041e894909283462c2ea8799229e2e4c8e685b704264f943d08b8f0f5625aca6b8c77085248cc6e3894121da079c6cb514f8f322e4c8c585d50ba647342db8213297a453c1e8950726264baca798688a6272e4ca2a896b18ee4c4c87b9556ab370134119555796d2340c5ae5541971e535c3d5514f8f321e84a83913306d2092413d8279049a01348a79162aa0f2e3c3d595df29ad53d68468964a9af25ac63b94c91a4a535ca67cb0f0d462d7aa64d0f716dd52f63cc918b239a577c5c6549197262e3c3d5954112d5462e3cf918b0f32541ca6454038d5a2ae29efcacd295e2bfa8c5c7f1042616bc2d681352992400c95493990e6a3ff287bc6a12ad92e6600a8b989be740042d747f1a99e53d23f7cc7b00da1f4c14386828c570b24a0142138c1e188c3f885d309f247342eb862b0f3218941098f8f16262db43b182c90f121cd4aa342138c561e6430786230fe2174c27c91cd0bae16dca03861f172652f43b182c921ee37cc3c487ef0e6a09fc15c940b17a6084ca2a50f78c1e188c3b183d323151fc63f8862b280e183c31286230c3e1e6487b8f8f17022bf4aab93df245210c408e84f92b361bc43d0946aa1ef18ac3cc87f1280e187c3078b9324d24f7c9bc9229085210c431286232922183c31184f92b361bc439a867f0266021487b8161060543de92c90f70f560c7474f820f059608c2acdc7630fd21e12ac3c6a116bd49a6934957796ba55b63568b0aa4d31a8435c8b0c8fe31e6493487f12aaf2c4c5b695478d462d8a934d5470fe31fc43f4862b0c1e188c67987850e4e1cd409a953124d1551e31586230c1e1fa43f88df30c4a335c16594909a4b34945b4553d8d42341aa98c623026a05ac2d994892712125aa64c79927bd4e06166823905121e22929c01504a6494c1b44ce78d422d92315c7990c3e183c81b8ce70b6e47342ea94c92bbe4de492d8b9326c62e943d5938119ba0cd40f6862b1b8d542e19a8b9aa6c725ac63b9362a993339c2d391cd0c46532492993b4a993187c3118451206e339c2d28edb0c4a25049ed801299cf1e6430f860f19ce5324a83d3790b0e14da52fc9cf14be3f3c5b754f596d653be3568b10a99f1a9c35f8b0c99cf40dc3128623244e532473b8429086248a48a8813500da25040f3801504a6494c341836919ce52daa64c61f0f32183c9ef54bd8c4a188ca48d4911a0d489e81b87e9244d40de3cc8b8c9c13382481b54af85ae0dd419a8c5ca9473b9c3e854918d5a573209cc139204151ae90f8ae4a8ab47c43d5542d967634dc57354258ffa54c2a05c96b18ee4b9c5ac5263996a31dc973926316c9501e3fd9224a7b70f4c9ed540389f21e229fccb7516c61bec5c0531f96ca497c98f518ba39a174c2d38249059213e48c5836c973335d4647838b17314fce00d813d29ea04045f9852f017903fe1ea813b01fd4fa6ada8535243a4f6c9f253c3914612c29c7c33114ed4e263118625002d4df61c595d2a6eb02fc2db8536a6e3188c3b294a2a68b004c00b803c9fdb3fb487652e3aa16469a96ad3010a6d28064c08c77115a280419752cd9fe634da962cb5526e22d4293dd041130222bc93d8ac081d33c6414480e8a563400c377528f869651d2946d37515ed2f5e5eb95b4a4f70e2c176526b8baa52f43e88bd7222214ea934d3450a7547f69f6806c8a172bbc57692390a1512362da85ad02c612328ddc13b07aa022483c4e199c322b0a8c5cf190f1145de45d8d26a14b509436e5097981645426cfcd9f0fb510e625b8438a1170ef4573507f966e48f42a55079a9220dc27aacac31e772cc456e80a115113bce59e8acf15d2028454a4eaba762355a70ccb1f176e3d526d8c2510e321ba26a5c13d1a962fca6d7cf6d0b5e07a42fa816d256530d60348c349a9753bc6a54ce9a91245da65dc6d7284a1f7207fc0ff035e067a62ac08d01164f5c2d64bb795860b5456e47ff877a35f23b5c5af026a31ec34087d30d1b10b48ec40e38f32038a20fc6a31a0d08beabd95c683f754f458641a989ae1192071c79b00bd02469fc836906e20a0ca01405f86c21e9c048836100be160c071880909ee1ed43ce81fb0352382c3068ce883f707ec308818f0cad06a60d4836100be160c07188090f3a1ed489584f7083e1ffc3068611228a5754117928f0f1a) (ReplayFast.packedGroup 6 0x3a9698e8dde84a7084c06e8421085e1e6409f94070c3e1d8c04282530b6e47342d382c9048e0f5c7528a29069e077c93188b912d6515457e908d1671077e164820f03be08c2752c3d327690f5e1eb82150571094e06e9229023a084c2108085027e10bc3cc94070c3e28a412987a114032804692cafd17024fe4a354a0196b251544b5896918ee2f1c69286a113c1094e3cc861f145204fc3b18213085e189431185f7280e0f4c929825306e602440fc8215041e28946b98bd316ea2d8c59c8ae515222804697426197a63a9206ec6250c464144311813f042603748cd8cc70d0a3db4aef85590de21cd48e6853b1f8216cc24b801d03e6188c8e6853b1f8216cc24b801d017e1e6409f94072a62098479c9041236e42a49ef4f398ec60f5c79c50a9971e25f41bd8af281bb04fc06e87990c3e501c8548b570f4216dc51490dda8165152854d3db01b941de3508d24a06f2edc98f40dd827e501c3cc80dd0a7602fc888815f29122ed45658afd17024fe4548833314a13ce616593a8976b2ed48764c15a9962bd209fc13f182a084a62ec1e106a127d614582891ad1278627c8ac2827f1e6410990dd027d12a63128623002a1d9c4fa4469a85a2bfa197cf19238d04fe09f91cd2bbe40da114c08b09223cfa09fc9e1065e084c3cc8bc31ac216b42d7848b095231749f694310a6a37fc0368559027e41dca63808303ca093c22987a11e7248fc0e58469045244bca278b4f16ae1a8452f50778276414209fc0891ff604fa62ecdf313c30cbc96589e10b4a40dc8e685d72a02420479c876720ed2786965832f13c24fb429d9301091601b4a48903693c34b2c85486250c461e644f08ddf1aea469c647894b29d60b5c62e49e18c3e4b2c29d930113c212a4197848b0926084c81b930301ae4c5c0365303810a47b424652cba1521894311832f0f323fec7658ddf271249660098434a44f1a9c68350a9865e1e642ea90a9244e4c04245925927da2f14a275259971a547c0b58e3ea44f1fa4a4651b795962e049e5926d219d0cbe109832f182b1e6480a8b8c865f1e6410990dd182a0cbc81b93ed1fa6577c8e685aca1bb10bc5c64c15842630542179036982b0cbc81b8c151be542ce19a8ac89f7307a43434f3b87a6520a76dd54521b9322e109857300324fca60ad5df23992e561ea813b20c5258e2d4813b279e00544b1432f8f320cbc5ab443593aa341a197c32f206e4734109842f2bbd0cbe1099037085e14ec21a93ed065e3f4c980432fa06e10d430f8b951916084c217943127da14ec31286230bee41441e9832f0b560dac1b882fb182a1a1a197c7a116a651544b5896918ee042c5ac8b551c720dcc92980851db610ec3538b3315160cbc56f4c8b842610bc6454435a06e084c217853b1f123f042d98471244e10d479d4c5d8676317279dd3df21da3cec7dc86f5236e198ca7d896a886b40dc109842f0a763f042d98435244e42ca21ac6250c46084c9c48013086a125a859c213085e14ec7e083d320d70dac0b5906a9f732b1ca578af89e772b24a578afa9cff44cc92949e1881239fa315cb770cba2d9227ccadd275e3cea246c04b08d110d6034842b01bb037429d421389f2084c859875b26e2123492c87990b963194aa588011786358497f94e71f1e10d4389930289f3084c859875b26e213e43898fb919e61ba43418789054a03ea27cc799091a084c92c90b3298a2e043ad937115fa2d8c315808b25fe4c242db85d7239a174c56592cb1c9213e44c08789115e0b344f08aae8c571e64246821321661d6ca5e85d7239a174c724941d0c563e3aa5ec21324b24dc4a675317a1024c5a9b8c48d24b2084c3cc945b1ff64dc4a1293c5a17a3e3a246d259042612342e58c65178635842d6848b0fe21d6c97f94bd299e1c4c98193c497571a9c5b7448da4b2084c3f8875b299253bc984848d0e263ee47ea92311ca21a0c3748bab280a4c0c07d530981164bfc2eb91cd0ba639247a484f90f1209e41418281179e35a4041448da9de1fc4a6482130eb64964a6785d7239a3924a6b8f49011a124424680870dd6036407d9308a9af1fc410992592992533c2eb8e49239a535c98e52ff9ac216b42d7848b025e392497f54ef84261fc43ad94c924d21c4c7dc8cf30d061ba43c480fb0596262aa6bd3170425533e6b08435298d532610992590eb652f66d8945aa92307c479c4d399a72237252fcb6b15ee297c56f54258baa1c8c1ce87d2a4b31e6410986230c1e42cc3ad92591bbe2db458986b10d462abc5b182cb0e2633cc3c45363a1ee1ab43578713190e2a72989d0f7243f2dbc57b921f15bd49763d0911ea4b3183c8a7cb510d5a2c22876cac5295e2bda859c7990fe2496a4d0d011134245ea109c79f0425250635394ee8427084c4a08c65023a50943cc90b316262db45c08b390d522dec98987a115fa2b941bd82dd07620d6446288bb1d0542ce10989410b9616b42389425229e42cc7fb90ed1002497427a84ef1ba64fb4a73806d0e7e48c43d0945512d62514a649577183a533c5b450eda31648cca828ff724b22c448768a7ea4b33fdc91995050d5a2dac54590ed86f61bd41a0897ca167084c4a085cb0b5a3194859925d09de374c80050b384262504a12914f24b254149b1855927ae43b458890b315714f5e5b493cd8d4e2dca876d2590d5a)))) (q (q (ReplayFast.packedGroup 6 0x187c07f8b2e827f1a8459840ff895203fc09f878117d9258e59086a1163d1e0631286231eda48c473f8fca827f037458e878101ba17dc254861f170e04fc58e84ff12d625a4626810b19123f8c8128a5718ee13fc5a88b5315822d642218bbb12ba027c381870105b60b645e640ff96ae037430f85f701fe2e1c3d094548f0343242d4c7a1171d03fe4b4810b01fd169e3568b04827f0f4c09f91d08b4b25a40858fe3165d12a606e80e307a111a653b92ed1531118e1628ab087a32ea45ab407d857601f2196c37314d9084e3e88e090f9904fe5ed85a7181103fe5a88b1d16121e2c59740dd842604fc06e860f100250ea06ec0ff027e03742eb8e490f32084c5ab8cc717d9098611d8f6481ff037407f813f0eb64bfc1308bc320a10986109813f01ba515c19685d704c10cb607f813f01ba1d6c3d08ffb0112084ca2b87991ac216bc920832d298e14dc231813302c2021417f8c5d06050cb606e8ffb011203fc2d7924104260f4419683d78ae614da1e8c79916ad0cb6109832d0f3204fca0380ff0b5e03746b0875b0f423fec217808924820474a2b853714525154231896902662f1c04289e128e21bc4350921e865b03747fd8089298e03fe312862320a2037409f83d701ba3fec07f861f0f32084c09f94570eb6501c51487e90f420f4406d93ed0a6e117c3c2878d1bce1bc415d835105fe3c041b9832d15fa2db4572897f155d0cb6196897c88c7392403682c91d250f5e8e685a51d310f46724806d05921e1a130ce492675091e3c082a50dd103fe3cc8b57042603fc2178bec81ff18943118799027e03743ad80ff048e175c8e684a92a021694724946f1d321bac6ef8cff268a03ec13c82331f21091e09f80ff0f3203747ea8bb516ad06a60998fa281ff189431180dd1ff6414206ec7a101fe091c8e685d30426037429982610f3204fca03842f03510cbe8468afc84c31e641e840dd848e47342eb80ff027e037439a952881bb1e843cc813f280e037412381a98b6e0f5a06ec21301fe091c2e991cd0b6e03743cc813f280e44cc3d08b951e7606a43cf8a2908c609843b0832e88c74baca94432f945244cc79d85b704c213b423192b3065e0a043c44463945216dc297846f00960b343c486f108ba51545ab445d92d631dc3dd8b5884c339fc92e80171f1e35d4a6c895b174a31e468142478f32084c123842f17dd091e07f93ed01ba16b47e98f3883bf54f47c740ff83be084c07f842f048e16dc22e42478f421e6410980dd01fe1e7c51485af023a077c217813f280e28020efc0ff01ba04fc0ef930b0ec61d842d685b51a9604ec4b141df842603fc2178799027e501c06e87a1048e16dc3cf8a2903be0ebc61a89f51595077e3d08799069e084c2158469239a1084217813f280e4f9483185a903be118c27684e308b64e0413041df869e02140ef8260848f03743d0821301fe10bc3cc813f280e16bc3cf8a291f82091c1d78b57186b51544b5896918ee2f1c7aa907725ad091e9cc92a9049a04fc109836905160a0c749853681ff091c8e695df048e16dc07f845d8f4211725ccc7ab295608e48c3445d827e501c3cc83d684731a846878a8881ff037407f813f04264bac66340ff847203743cc813f280e091c2eb87a10f3e28a40d4845d0ec203fc231445d8f32084c09f80dd048e1e840d4879f0ba608e4a03846908b906a609f94070426322c0d4445d94520d3c8e685d708c6098490e84ed059a4e043c4845d296e09fc27185a906dd27d65c08b39152235bc57241a99a9604f40d485b492c7005c4b1902088d304ec1ea912c88c7005c5cc41a989da06a211cc799027e501c06e808d048e16dc2eb91cd04721e84231801b204204743cf8a2908d21cd434481cd03da2894780927b26cd11a61298d2488c708e412385d70112037479f8fd30f3204fc12382390f4216dca0383d78f3e4412129d45512d625a463b8bc7292a4b9c2344239827e091c8e682c90bae1d8c3cc8213280e0f4c3d095df1e763c649e88789069e4fa4231823917a62d5a123cdf301bb1e64109813f01ba188c312801304a61d8c73b824707ae10ac914915125aa04cc03682c913ea3a4a123c799042604fc06e86230c4a004c129824707af1e849ed85b7085e187ca039104848f04fc311862501ba004c1098253085648a4099806d0592091c73b876325aa117c3f4878c84a7037412983d7286203648e6832f2a510f5e3cc861f01ba094c514813f0c461894009940707ae16dc2eb91cd27b61cd434481ed16ae3be44b58c7726ce2d621ebc13f04261d8c00d8019048e14ec06b93010e6a125c344806b09e648040f9425381ba187c129943101b2169c05e87a11d01094e09f86230c4a0374009825327b616dc30f94070f3228a43d090a884a7188c06e86250026091c3cc861f145204fca0387a104a5091e00d813f280e04f48a883d306d630d424b40dd8c4a188c109879921ba10bc752821321ba10ac210842f01ba1894311861f027e501c3cc8763010a39fc87685b7239a0b2412383d7220b28a485450ed8c461894109842b0842021473f93790f3248a43d0910525fa317417f50dd81ba4fb409f82131e721cd466350a9a1ba2bf45c08b3915ca2a4496692e69e731e645f74253969e2d5ca2a896b18ee2d4c5ac94cd15e50376312862304261e6406e842f04a6) (q (ReplayFast.packedGroup 6 0x320e72f87b701ba2e3c3b887e6971f037472f80ff0c1e01041e987f70f3e1e843b182b106d20dcc5c78b2716ea2ce45bd8b6d15ca13fc37a8e390cc6260c4bd887712920b5473c8acb08e255248994b8f808203fc30783d30fee0ac41b483730ec61e843cf8e5f0f6e4f9406e8c83164a2dcc5718b37171e0ca42ae897d072e2e34378910d0d0607a40424c838f421e7c35380dd16422ccc5b48adf0aba1bd41948c829cbf037472f8e6517022dbc3d0879f18ab315459d4e6581fe183ca874e5f808203fc30783d30fee36f45c08b6f0ec64a626dec0ff0c1e3aea6c3c7a115c932f616c81db05e901063cf8040993f42fc5474be5a17e2a2a020c7a101ba03fc3fe880117ca2c9c5ba8b3915ca2db45c08b7b09fe198c37a804115fa0b74844916a97cb037407f87fd100201043f3d1df172e1574ad68a5f236615745d2896b189a33243f38a6316e63f3c57c47e7974a25ac33186a70c8101063f38040971f15745c787ab12d631dc64f84ff12ba320c16a918c812303fc3fe88012b59010607f8801171a0f4c07f860f0ffa4f944008091055a0da402086831e320a2c39c84af0b59010607f860f008232f4886409187a603fc30787fd27ca02345f28cbd221a4b24042954503d2024265ec2871e7501de27f855d218219943338d2500ee36f2641c7ab12d631dc07f860f12fa1eec2db83731db52f961e980ff0c1e02240469255010a443479d8249277d03fe06e80e301fd2f0e960916881ff1e7c07f4bc18e521e225c3cb250d662c7a500d4b1150d1fce9dc8b508beb32f434040ff81ba17d407f8c828e571d94114c49129fe1bbc114801904b503fe3d080fe870b4044a11838481ff1cac06e80ff0bea2e1c59780dd16a22c745ac8e9914021d6c5aa40ff81fe1caca6291de8c470734ad540ff8f421cac07f94c50bea03745c38f3f0e3656a47b08d6d0d022e3c206842d0f5625ac6268b971aae16dca8a4435802a10d22fac72b0c4603fc06e85f51eaa4f143b28491178216d472f813517ca01b22fac72b01fe17d43f98bc309224b4c3774bc38bea0f5431190508beb1cac2fa87651cca2f0c78c8be5289117d67ac80ff27ca1cac83980dd0c46005c00a8d071ef641cc6ba8c9d04a247dc6c38be50be93dee3ad89d49eb303fc3958f55a91a451c3f58e469e7f1caca628b8c9e731abc5504ef98d5e2a7a6a5c3231a95349641e88391036349407890469c13049c1ae472b8e562d5a6efcd71150536be3578aa49a230d148e2472b8f421caa4fac34517a51cae06e872b0b1227d45a98b2f170e34445da4d6b83de1a22688ce0915b52ed6576932f176931565948aff16ee377c57349f5965e27d456d4ba792d651524fac0dd170e1cac5d389f517da2d541948b59219225ac63b8c4d09fe03fc06e8b531ad636bc68885b717e631549ec81e918421a147b6840d20624aca688cd111aad36be31180ff01ba41448dd813b003a07a46d78c209d4b04d4a784e99938e295c5ac8af31f9e2b6a395c7a10e553a4e0f795a5269939fe13d825c9ca30c9c548472b96ae2e9c3958b7316d23944ac3472b974e1cac59b8b33027e39463fd95229c132d445798ddf8cc60b7419490c08e572e9c39589f49adf1a7418584431aa11cae5aa8adb0e560ca46b5cb5115b62b043318d4b85aa4302254c771095126f601d8037137a282a692c845102a03c48744d0395f20ec45704c8ba75e2b72644c6bf0d822a7262ecb13082e2d8a311c0dd01c6188a61ac68903de56c2608cc7711862fba604c2dd17df0dec7ac4bb59376292c5948aed16462b541bd8ba505ba0ca44b58969146a25f44618bc70e021c0c1ac8f7b06191dae7838ac48c47188c3cf8b2e8c472d5c29f80dd0c462e1c3b58b1d17521d8c3d08b5114022d625cad20528a9280627f8af315b60b745d283b112d62574a6f8b52939b47ec545476b81ba188c04680ff1ff60f4c5d48bed0ed628043408dd3096e2732500c7350e4e04d46af476b811a16bc2d681351ba63f4a312cc2303da01b2311c0ff0c4618943b547e98d8208323b5cb510a7e03746088c828c4b03fc3b58b6d16f62e3435486ab16261894557476b81fe2e343b589410d4e1abc3128aac8ed72dac35f86c1161a189455446238ec61fec31182a90f0e56146b54625a9f21daa311c7630ff61fda1bbc377103103fe312862320a2037407180fe8c3f2bec2d2c6a715ed03fe06e85f70c3e03fc7fd8b8719061fa42c487a10b4927d606e8b1c8b4b1b245008b2f15e62d442d2803b088a110c4bf896b12d231345e38c8914ae27d22d2c5a50f560ca456d4a0196322ca45768ad506f64cbc1948ba505ba28d44b5896912ea31dc4618bc7021620bc7d3835706b23a6c0dd8f83185d27d68d08ada8fd303fca6280ff0ece2e34728871b0fd2317a320d4fd15f512a606e8b9681ff0374071861f165e187c06e80ff19062e1c2fb84a9163a19044bfcd71150d1e066b88a8a8c8325ac4b485a502162d4477e8a5716a6110c6268c89007631dc27f866311ba02bc5798b59298245ac17181b70b864f82254c61f01ba03fc64184a9170e0a3c2fb872b163a13fc3d08b8f0f5625a43c0810b13a6298c5b48af9158e2b8477e83b101e219023c0c0dd095203fc3fd872b163a13fc4b487810cc62b04a438af28f0325ac5628af705ae548cacf40ff96ae) (ReplayFast.packedGroup 6 0x200401580410c822bec5be8b2514ce288c4eb8b6b15c64cc416e83290f3e2cdc864807792d625a451a8c7711862f1c0858c811f4e170c03b46418b12037407f88010ffa01043cf83098d922eac5d0830905ba1692184cb970652256c4ba882f12d22f1c4b588c30b4a0dec1d889a11bda34d451a835706b206ec0568c2e831725ac86440419ff63b2c85e801724b100ae07f860f0082062c4e9864116f61d843d087f724ee274c07f818b008219045bd876109de00ac908804113a619045bd818b0ec203fc2778309059a1e32320c79f0f42010457280dd00822c9c59c84ff16ea39945c086f516da1d0433187e715fa0b7432047e780822db4ad8804101ba2c9c5ba818b13a61dc47328b8116722db43f382d515961bd43a0808b01fe183c498898312922e343548e7912f207bc5898471047613ac53191330b9a5102498c0dd03161dc4732804116ea24c45c049d38f3e01046c3804101fe20045bd8b6d2b62010406e8b2716ea062c07f880116f61ff45c08b3916da1f9c16a8acb05ba2bf43a086f513a6260c4a4897904761a7c5b181ef14c60e5c1844a6381ba4574a4949d3808203745938b75031603fc4008b7b0ffa2e0459c8b6d0fce0b5456582dd15fa24c6045802b1b6638e42db8373254e4f640f08e9917191f9e3a0866309fe1bd4320c879128e26045d1428582ea05247be418b8f3e01040158f8f171e2bf43d08ae505ba03745938b3909fe2dd45b6895d11723a0a048c2d719f501063cf828501fe183c020818b012203743d087b729a21f9a0c5c79f01220a140c58b3515f21e8457082dd01ba2c8c2ae8a63143e274ca8c83b1174a28d44b5896918ee230c5e3810b19023e9c2e1807716d10c1e53e8a4d156d062e0488285008200ac3d080dd03162c645778ad705ba0ec4129896b1bbd094e07f860f1821062e06e87b7060e1624320855d04a61cfc498818b15a22e9c07f860f18ee4f9c793916b15ba16dc3788681266616b20c5c55d09fe03fc3078ba512d631dc461894527ce2e543318edb12ba2e8c27b82dd0de2062c3c78af50d060a049644b9581fe183c57b936f181124c606e87b70b1219041d7908512622b442ae80ff0c1e16bc2db8b949263157427f8329174a25ac4b48975189a31dc085882f19924094a298e5f18ee03fc30790210b5e0fd42db8d5112ba51b2129c0ff0c1e1edc3fb908507b216d42d792b70b6e17447e982528c8338545da43078f421f9a142c79f060e01040158b8f09520a149eb430981fe183c64143078056024406e80410c821e845c787d70b123a9425f8285164a2cdc571855d174a25ac4b88969127e2f1c0858306850b03fc30784ef0ec21e143c68285259219542d685af02ba53c2183cc7714ce288c4eb8b37247a2dac571855d12ba198c1948e5f1aa2110c75d8d63126203cc18388250e9e0c22752c0dd1a0e25dcae2925d002e004c00a866309fe15741948917119a00cc5d290c112d631dc72f8d510886358c076894a9cbf06dc6b7897d0f760e342e1883c9adf1c04381883c8613157427f8d511ade110c1848d62974703fc30793ea8c8303745c792270f4219043b88b971746256e86491dc8c832e3c07f860f12d631dc6d985b70b5e16b409a84d121d501063cf80ff100201049eb44a9802e004c00a895a808303fc40091df0122010407f8801095219041a08a8e8c8303fc40080dd164a157457d837b219225f44b587a111862bec571864126620b743688356895312a41a08d5f8d4e2a2a254c09100821bd4254855d12fa0dec2d2404181fe200402093d68e0f1c1c862404181fe200402091df01fe200406e855d172d010607f880123be03fc4008ea500820ca479f404181fe200475280dd012201045cb84ff1cbe357c79fc7a115c53aee83f8d63030a182272fc5b70b9a397c9644d5f81fe20045b5866301ba024425f8b9721820b5456487ab12d631dc0db89d71446299c27f808b00561f5c2c492a727b2357c2e18b8d03d23aec6cb897c9d771eac4b4810b12d6313427f8373071a0c0c41e8839017e35444938527088630ac8be86089abf357c5c64ea59d4a0ca43d08ba09d4b00ac020808b012203743d5896b18ee36cc2db92a727b21bd44be838b01fe20041b987b7171a1a9c3608b9b155207a474cd1691336321a72fc7b70f56316c4b580bf18ee36cc3dd87bf24a20e2c9ee8ac89abf1eac4b58c771a32316c3df8ac9017e0dcc0944435834e0fc2020c0ff100200ac30780410026005c21a4c559646157459a40918f3e02446de80dd1abe1e8462a8b6e9abf00ac0488dbd01fe183cad68b8f1aea13bc3b0878d0f0a0a14641d2c90b5a3a942d74b8f81fe183c020c3d50276357c2e685ae805703fc30780410f421e7c06e8e5f171e00ac5938b7516722db45728afd09fe198c16e887710f225ec462935516f61d8c3fb83af17dd00ae72f8b8f01fe183c02080dd0f6e16246418ebb1d322dcc59a87630aba1fdca8c8df5055200aa74cc58901ba03fc30780411cbe1edc5c78c831d763a643db87e70ec61fdc15487870f1a1bc427b8f3f0ace15745824f3f9e7e2b5c577832906f625f279fd45512d63b6c63b916b15a13b6e27f896b12ba0b74a814ebb96322c943b187f7176a0aa42b0878d09ee2c0a74ccb2116662bdc5b58adf0aba1d8c3fb82a906520dec015c02b0f0d))) (q (q (ReplayFast.packedGroup 6 0x2f1c6229051077a341c6e087e72b6e323c8898693227d336640385cf0faa1e1c1b98cd8a27f005c00a80131b8a44b68958920a20b07147c790d5125d42a61cd9356a12307147c790d5189224ba0efc1c503bd42365e287d2a0fb07147c78015002e004c021803d0aee341c83e89d4a0db07148544ee39a0e005c00a8013003e37060e2908c8e472f6439142d1915215320e2c0150026005c0e2801f05a23704a2842d19dc6323c0e28017002a004c01e834b05a13ba63ee8ee91e813b8e3cc895f002a004c00b81c5003e1e7488f8d070e8a252c3cc895f077a1e6c83689769ce71c6c69a8d6c9b831aac6834d6793ca17ec7714c218a0e17ec6e0441f8bee39ca196c5bb1acd071600a80170026010c01e91051296341c3cd8977038a1e644af832d0f3a447c86a8017002a004c20f89651006489452a85070bf64bb4490912b20a1107e3cc895f065a1e7488f8017002a004c48b88cd00664144404857f0f6a0d2c647830985aa0c22196c017002a004c196841f12650cb622a8d07065a323ca6a81c4865b005400b801301c629544b7832d0b6e16ec4b288031f2d0cb600a8017002625bc0718a550a021e7488f8d0721aa30844b288030e4a424416a87972ad222d42068689039a0cb43e750918e4a005c3318681095233ac0304c21802a005c009896f01c62954280879d223e341c86a838b225a198c61084a9039a3f54536840d212144b63ce911f05aa448e43b897b19f944362808876a20b573482890ed8b0641f2875c5df00c143761de831f05aa304286ac559002a005c0098043007a341c86a8f8f0d5a1a9c86e50d59a0e156400a80170026010c01e90d5003e1a7c35494d92b9a11ac217896f1296157c3cd8976a1ab43acae68559002a005c0098043007a4352875c79b12ee158c4a550dd8fce573486ac46d09ee4142497c017002a004c01e8cff0f560c7419f83351a0e24bc64786a1046a07bca6c4d478e4a351a867c57d0bbe3e22678ccf10dcd430e03382512185431638f91888a13142433488dca17b004c00a8017077a259c3ce90a99a0e42363538f8e9c4b177471250859966036c6854f359e6a1f6a83fc37321c141de55186ab168541ce8dc8e969e63036c8914da7896e0c0c96085330bd911a616e8da708d241cc2af8a9f1e622c82839ca8b1e6229da6d3caa11e622cca234c2dd1b4e11a47988a8aa0632ba459e8b2b152a2c042af92eca047451404584dd02d3193c32b81690355382e3cd858309ee202470589c9011a14849088c2f89be11b23a6c4770e9a1b5a316cf190d050bae63b8c4d0a0243843dd852304ee055425288391046017442c88e5129e408c31680cf05d630bc62e88dc8c5b0024054862ca04731342808523094a236c20b840f0e1e30bc06780a9014e237436791f8985f313429184a51eea30bc40a50218afe1ed2808c57f20693fee53d8ab515aa157c06590df01c62b621bbc37906ed3f3e56d8a871a6e2bca717ce2f1a59191e56d8b5b0c8e2d627d1d469165d3d7e7af802b1c213e4689f8ae69f070dbc1b48195218d3df61d783691eb938467088bb516313d767ae93c9260d3a467488ae69ef73a6c95f83109cf739ec5c24f5996822d2c37d8b449eab28745964f3f89ea5642793c3bd15b138465da8e109e130dec3e0436787320d9a76dc12b25153b2e1c590ce9d77241c1de9177131d3a968ec836a9c2b3d1c5a891851a9a4c944c788af2082385274ccdc5260e1f7272fcac11cbe2b6a741d3931592349c5714e6595722b4c72fc3bd1a4d38561998f089bdb2cac2808ddf81c62d32391c7d10e4637ea6dec8af165629343ce8ae89b532d545a88da916b5361e6c98b58889b184c2264d35900a33ce3e787cd073a37ea641c815071220e262ed0a70cd21c3a617d04b05b21c3c60fc66b11b930461c5958c9813066c3144bcd80da31ec706462f827e2cca314c629005618ba5dac50109fe2cb25d3cb6f16ca2e8e3508b8094d30cec16d8a68974320f42868f92972b1f3425a8658971f02a40aa8bcc94c716048cd445f94121a0404682ab08be1e12504c6811cc61e3c22fc45f19e524c640287cf0f9a178c82f48ff86964862395c6a71705190617f913501b60a24036460f87160b1486a83ea87b30e2c1de8cfd1f6e408c4c3432f86660e2c2dd88fe86130ccc1de8d2d055322ec7db4253a1021a1c0f881e9235a12b4036422982d631ea0bbc807224103feaaa8b7081bb05e40bb830c80ef263c41490c880833174593402b81ba038c07f860f005601dc02082a90f3e36f411487a115ca2bf416e8b8116720ec412942a9808203fc3fe8b8104522bf43d08ddb15ca0ec416e825384a622e41974229808200ac7fd93c4808300ac07f860f008201de0468765126208a2020c02b0c820c243d0872b01fe183c020879f1b7a037403b875b0fee53944e9933d25920f642d782a9249204743c686f109ee4c4a4e9c71914121e1a03bcb2514ce288c4eb8b3716d62bec57193310aba0b74194807717491cae07f860f0056190406e8dbd00820c245be8b6f29ca339a020cdbd01fe183c020875b1b6257e2184c02b0c821e7c6de872b0ee203742c487a106111cae3b88dbd008119060158641126203fc307808d0e5524c6248876501fe183c60f95f90b6a51bca5646418f4219023f3c01724dd190606e80ff0ffa) (ReplayFast.packedGroup 6 0x5ee021895f0056295405285bd002e005400988cd122e16e466c81c51f1e055419490d50f5625ac65a8975105e439c86d8819114221f44b48bc72936086c06594bf07e238d483682c682ab010c92e895e814b010c4af8017002a004c8728017002600540aa892105ba010c4af802b14aa07147c78329014a140466c90d5122e233401987ab12d625a46268c7711b623745e38523298616742cd83fb1d3611c424e8d07037e196c3318ec329b212a4132871b235905560e28f8f06520294021895f00562954280821b21aa005c00a8013119a00cc1a9815521ce0b8416f8c5b0f5602fc4b58973189a31dc46d8cb10a4605ec2ce859b1266052c1fc84171aa2207440a886f10b220cc09280cf0092068c0be811882ab005c0aa81c51f1e0ca4052804312be00ac52a850121aa00540098c5b0f5602fc4b58969189a31dc085852302f624cc20b95cd129625846d2417b991e07bc6f283031aca35d20aac1c51f1e43540aa8d191ae90556683804312be07147c780a50056295466c90d5002e005400988cd0066055425489d50ff61d6c015871519e10556280866310f21e5c4539569123222fc629859b22263dd4350847307f2081c3568ebc814b010c4af8017002a004c8728015002e004c021895f0056295428081c51f1e336486a8917119a0ca462d87ab12d625a46268bc70a460554490846705ba3a6c0c280a511ba0fec6838bb30bf234020aac1c51f1e435419487ab12ea20bc4b48bc712d632d4021895f005629542808c5b002a005c009847d12ca33641a9815507da0fac0a7817b040a09b41618a6d0fce323cadb9050840b010c4af802b14aa14040e28f8f21aa313429188db0652336400b80150026245c4668033072a081441c883d10d621148658e3507f235421cac04312be00ac52a8501002e00540098917119a17e4262897721964144438907d10461054ae6415586a6005400b801308fa259420890d50086257c0158a550a0207147c7832918b605543d5896b189a148c4b48bc708fa336400b80150026245c4668033072a105410295cd0bf236964bb907d20a110461b9804312be099482887fd1bf61f42102c501189a148c46d8411093a168486580a7030221bc436881b175e3544102830a872b0ca462d81550f5625ac626852312d22f1c48b88cd00660e5441c90e722263d5c46e81bf07f6205223ec04312be00ac52a8501038a3e3c86a8017002a004c48b88cd006624bc4b58c4d18ee236c86f8523036e32043dd87bf24ba09dc2528839107a21ac47690cb07f213146a8847d0d9e237266cc04312be3364680c79f12ed33661d7804312be00ac00b8015002633644b28d011b6a323c00b801500263694646909d0282058c6574d018086257c92e83b907763402391c72319e53406683804312be497400b80150026439c0e28f8f066a00ac52a850721aa245c46680330f5625ac4b488dd178e042c332866718662ebc40b80f11a013366021895f19b236d63d092e299b3010c4af83af24ba0ee41dd8cd89b4b00540098c8f20f2050403383991c5533660e28f8f0086257c92e832921aa24bc4b4810b12d6236c63b802b14aa141c00a80170026245c46680331a0e30cc4228cd906e60e341c7836b107204742df85a1093e1eea66cc013002a005c0e28f8f0086257c0158a5521aa24bc4b58c77196a259c6478917119a1efc4be85c10b7e1bc441c870d190e53624b3c917119a33f4873838b177617042df82ed04ea20e2021c21b21aa005c00a8013122e23340198da519fe44144b5896912ea31dc65a88db188a042c4178cd91aea370402183af076e0f041df83bd12ce0c6c18e83450f46252c64789771a0e33f41c58bbb199e41142538845175e227c4778ee30ee20f7c3a380571b691d1e48f84a71072171c13a8a6487bf141c2fd8eb30a960ff423e4043802a005c00990912696005c00a80130066233448b81c51f1e44144148cd91aea407c4b48c450fbe17dc3eb804307be0f843a39146a03f0cd47db47479b8212a48288c8f28c657e2021c1c51f1e33646ba90911a0e1d5c8828969188a32643ef8975105e2f1c4b588c318ee435400b80150026245c4668033217a447c194804312420b741bd874707960fb41ac884f17d60a12021c1c51f1e44144148017002a004c48b88cd006633646ba90bd223e0ca47db8c8f1b8212a4a31804297d7042c5e38beb01da1e5417082df1a82153a021d10519b235d40e28f8f223e0ca451a90911a0e1d5c4b48c450fbe17dc64c8dc1095225ac63b8c4d20a21f5c86a8015002e004c0218917119a00cc6d287a52bf214fc83e855714aa57342b8860112de45548708277203d42f666c8d75220a20a400b80150026245c46680331b4a33fc18d831d068a3edc6474dc1a20a25a462292ab19b235d48828975105e25a4622896b18ee086c00b80150026245c46680331b4a33fc1d783c1077e0ef44b3831b063a0d143d1894b191e25dc683838b17764e3466787010e06211441c889f1b6b069414a4cd9802e00540098cd9003e42f400a8013002e336400f910512d231146da8d0699b344144b48c4520a2005c00a80131b82336439f913e9b830edc8964cd9a0a2005c00980151b82259c8828975105e25a462281c51f1e341c81c84a90e2a56dc647833519b2451e52a800f0f4625da6e0d10512d2)) (q (ReplayFast.packedGroup 6 0x25de8d79206831b0634328496f8d061a040f8843100d9259e06d85e10a6d2596547856b1649257e5008b5683eb0a240fa4743a42e2a4459385691625021e86f85bb1a7d02163a18b7a8107020c0438085002504be09785b29297036c29d4933964e16ec5a4492f8caa194c27b85848d7b17ec5a544119c821d444244045925e3784022831f1c221f5c7ae8de110f21e5c46e88c5131e22d445f89050fca328461e86bd237e142c720837506b2368467d817d03ae2a145198411151a33e486685b9107110466f088b506ea33ec3648410808b196c545909b008a3d42497ce110fae3d746f089fb147e26bc56e8ad514f62b44a95833301960dd457382ef008a22ac81593a29243548457b49179702367c5c148cd89ee379a441c5651b311fe657782dd15ad1f9e2be8f888f6714047c647af801e30dc4f24721a39a52ea35ec037007209bc4fd46498fb60a8c3ef464194c6452231accf318f617941cf87d089fb2ba47c88f5d22763a62254c5650f55127638d847f8f9a1a0425b8c5e882323247dd812106ae36847a1882f07fe227444181a707d901160228805028a0dcc3918de119f622cc62988ab0a22378407184110ad2105c0658f4f0b6e149c03085011e3d104658383fb16190116402814506e61c8c6f08cfb1156311428880e3008a104223ec2cd0f1d011640285830f6a563c3cd8045076e196c5a1800f1665104628880e31bc22bdc57883fb8cb644320a2c7d10bca381a022c8050e461e743cc879b1eba41540718e1107f601146f081450bca37ec7038bc504fa1ba439f9032828b2014391814520aa038c1fd80450f3a3784174879b1c221e643d887d10f9a0a2c1d281670ca617dc43c898f28210fee40287230f321e747ae879b01c6104489283fa8823038c40287230f321e747ae879b0bca37ec70383a107f748648208abf22962af20a2c80500c205142e785df0f3638420a2c8052b6e1c8c9d988050e2a01842f185e50b9e1f3c6fd828304fa2f543ae875f00261e6414395b7063a1c8c3ce92190dda0f6c3c78f61092a13dc31a864911ba006c45c8145033e039473291bf15ba0e563518ade846f22ec43c865b18290816598951315e900f601e820501b60e5403584fd046e4c3cae84237840a036c1ca806b09fa329a01ec20501b208dc01e91e927790e566fe806d0fa60ab625c8534846f108422485351bfa08dc987804b08d508de210852108d5081601982ff0606283429b85390a4237f42f4842103ca00f49e181438116050caa74043811a0f82019c043100a200c1028c0700c600cc00d80190086200c3fc8805073611fc11b804b0f360e54a44836b055a38fc38d879d0f5a0f84340808b278633aa1cac063046e010c402839b08fe012c0198803026202e463d82ff195e1ecc2f684b3096e11bc66e42ad87360dbc9ea806700d609fc2f68cae846f00cc021839b01b235a417f81f10f6637f429b4205808620145a840638066006c00c80430ff2038c0e28bf322a250c40318e768067010c401880500662f8a06fca8715b6389c6d44033840a037c657871b073611fc01986f10086200c3fc88052b020dbc1b5823b075e2d4476392e50fba26344a28979136a2972102c39b13d2010a019c0df195e010c1cd803318f61cbc06d86411bca1ecc0bdc67f0a7900ce0bd80df195e010c401839b040a08dc156803300da1cdc06d825921e900ce25c84b52b6a00cc6c642ad808632bc40182ad0e6e12e4ada80330d790ab65e280db0a6d097606d8bc4846f010c401808f07361ecc2c082fd0c8201340e388cb0e4209741568236840b010c0bd80df195e200c402839b227a0dbc0ca820505fe190488a84b92b6a16045f8420586de1ecc0efc5350a6e12e43b4417b81be32bc02188030e624a3c9de40df80860e6c3e381c521f2037c6fe827b0f5e0bf206fcbc3038e09ec06f816d13d1037e06f806d21ea12dc340404387361f440bd8043038b1754071417b87361f3c3e884bb003e00640aa8e0700da391405c91c882ab019c0b690f480870e6c3e787d10976007c87c827f1bfa01b45e1816d038e43d201ec087010a020c0e2403387360d2c8f4930f05fe190406c80db0e4239140a08089032a097489e401f87361f3c3e88c3918f61cc40b192c103d24f5200bc70307221ef200ac5c30e021eea009cd07002651440e286af1f1d004e68381550086257c0e28f8f21aa1eac00a801324b900560218d0112bd004e4b48bc7007a07147c78cd922260824a4d810b12d632d463b804312be005c00a801321ce05540ef94d9003e25bc0158a5521aa245c46680331b5630cc4228c0312ce3c3c828896509521ff4776403d9a0e07147c790d5125e25d44178969178e05ec88f81df29b2323c0f78155002a005c0098cd90086257c86a8917007a233467f82330576252c1f881a30f3e25dc0768beb04120c420bdc0430f42257a0aac04312be07147c78017002a004c19490e4814b074428688dc803f010c4af8015002e004c0158a55014a16ec4b290510ffa16dc0e28f8f02aa323cadb90ef0fa2007c82f872f21e505560e28f8f21aa055419487ab12ea20bc4b48bc712d632d4626804312be00ac52a80a520a216f42dc850119b2086c00b80150026245c466803321ce444ca4d90db107a22240bd82f10a4e06cc0ed8bcb082e03c4ae6907d12ed) (ReplayFast.packedGroup 6 0x49aa398d1d71bfa1cc48944bf18d562a8a159c8050c69085e15982168fff1d143ff43d986620f625edc2d5077a47d25ead36916dd25864b0938f14f12586199833d152d1d9e53c8a95038629f23b2c7650ece004a401c12d06e11fe623b91d48c870b5c45345ed87622e9a23fcaa30a022a7a21ccad70a0e2b621f4d2f9165508de13e8bd4845f33dc2ef948f2059086604580890edd07de1db8af08287003c55e4045808a050c659880304321f440b38dd1200e449c38a847f03ee14dc2c08cd683ef1e748208ed50f323d743cd805f1c2221e43cb898f117e2fc421c8ecd19ad01160a18cb3100608643e881671ba2401c893872d0e2a11fc3ce90410f321e6c7ae8ed503ee017c7088879131e011401e8ecd087101160a18715100608648938799200e1e74820847f0e5a1f446e881f71daa1e6c02f8e110f2e22fc45a8879131e32cc7ae816706e6386411b8ef32b4610e4117855927621dfc55e85f7008908be70883e9045e389a0fbc5370b0214ec3d8804d221600740fb4411817a020a1f4cf5d20821bc470c82370c861e5c4538875117e22a449c8ef32b4626f42f681cd07d22ad467d8a7a87d321e4462835706b21e5c45f88d304362e9c186951d03f205f4acd82bb0f060fa432a80950bee4564208889123fd190e3218e190cba2a3467d8b228bdb19f46d08f2e846f2b441838aec84331e640a18cb302da1cb46fe8bdb08fe1c546768f190f3617b43ce89611eba3a7470885b708fe086476a9041046e21e4775898f08721fe2321cf73158517b60a1871508fe1cb4676956489671a8c58340f996020b5c567403f81f200fa230cac505aa3f9a21cc7990f363a747b487e4869b0f0c93a423792c200f47578219208221e4453898f11522b6c2859341078649d499f421986960bfa0a1c47f10061f343e7816f0f321e743cd8143001a12dc036827d050e0a0c3c787871cc608dc912852d0bbe08643da959908c208cc1a64237896e10e402f84f70bd9050e3cd879d0f32200c3e687cf0b6e11fc11b806b2ae6178c2ec85e7096638443c28643006656441a587b50ab2050c3fccb01007a2d9c5958b7115d20b74abc41438f3a1e6440187cd0f36178c5a8803310061f342ec85e31d3a3d7439f87e5131e179c708847f02861fe47ee8b30828722b447e834b00661f342f385d91c22178c74e8c0b0f9e05bc2db854b08763aa40a180bf1a9e2c720a1c2ab0602427c0f0876f0286020a321c16f12c20e9211bc79b0f3a1e6440187cd0f9e05bc1b9847f00da417c8ec827d050e0a0c7ae90410f1e1e1c731873f1c56177c2e7864309ee38443da92190432566c11b898f0fca0a9c6a2865b0f2e22fc6ec4d45966617ec5a142a79f562d0211bd041115e08dc9464219854e08643b7801d1a8938ae40187870e7e1e7482087991eba1e6cacc8e2b0bda3a742c087b50a720c7490c80bf0fca263c45788bb15b60bbc53c8d2d157938ae401922506c111fe392880308fd389e5678a79157e2adc55e8ab5056b17ec97642a7856a0a9c3c3445f9412117c3414aa795561bec5534c839fe242ac64182f49be317ec73e4dc18bbe5112463c35f118e16826dad125028a3c644984d6781da359a6d4c19d0c5111a651284689b4f20144988d8d074631ea22fc45f05020b3a6d2cda507420e8c63d8d989b4b1ff46c64d999bf643ba129cda70fa5007e00f871b224a30e4006816f04a536363e787d10e6237ea06ac0d5010535d6398956e8c37186430d4d69a9721f7230dc61b0025231e46c88c69acb15fc404958e9ac32c046b08ab32b1e298c58b82e91f8e20247fc4d6196021e745748d650d021a0c2188429039a07b40f1806d0106035c29b85b70bd22e146b081929acb298c58b87131ffd35861908a949aa315fc5ad4d3f8eba1d7c0094d07a32a3f22680ca8f15c62cdc5d1c0ed0abe1eba021c08b00851b8655f8acf156a2af455d85fb0b7645b2323ca1d1a762b621edc75b0e2a392438986df0ebe1d74009864717461b841ed4ba785ba20dc74d43db832a0dbc1ed4ba397462e9c6808b711a0e2d9a5d3c3cf0e7e1bc41d78b01174e1f7455b8a45948a2632683cba31a021e743508b829a031cfc37883af22b61f725d3c18f033a065439f86f1075e4fbc2db8171248a1de406d8d9297472d945b7879d1745191e0c7819d0e7e1bc41d783731e3249143bc86470f3a2e9a323c3730c8e0dcc1d78ba7974e1ef44bd8c450fba2d9c67fcb830d422dc2323c79b1d3a191a678c6e909b61bb2639cc73120d33ae0ce801294cb0e2c5324cd9879a436201ec03d159e33645ad403d869600cc3cd8b01167a00f43ce87b516e22a5457485590b02160c7af80e329aa3a745b3865b11f500f63cd8805100633ac595879d0b02298c01e87cb1952417a675c8050f36144467583611d3933ae3cd8b3d09fe14444018b7f00662dc48188e932b2533664028d84994f0dbc1b4819507c1323e3a2910892c355fc3cd8b1d191e038c2f580330b6e38445608b2f150e41d45f3896087a70f541e98012991f1e640718f9c982b175c0714c078afe25dc29b8f811807035c0414bf39ac22fcc0414bf196e22ba45598df116012fae5e89154979709641b74bc38eae0f143ee4a5d8cca3c3252ad50515f91196210846494034f1c5c049e9951e159459b49d59fee2ce454885631625)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d6438994d50096035c84086f1075e010c7bb84b104ae1b8c1b283e10332063c76d808308a24acc89a80db0f620f448a2885088a31c6c5ac80d71d3a1c4c84086f10cfe102c21d845114c617ac6c38eaf07a205c45978b2b017e219a258c043075e1c74099871b22662d6438994d50096035c38f90810de20dbc7c181630ed21bbc79882ff23320f443d884b110a10d8612c81e91c42495c6534347863a0d1c7ae905d06860d841f284e50b762fc45a344e5a7821d9a1f2d22b16410d863dd93ef1302261c45d882f2a4a1d1457b8adf14922aa2099c71b01ae420438986f10f361e74a6a81330b6e3c640b692c105fe19fc3d88f5d20ba2844231834306c24fbc12ac7451a8904ce06b90810e3a1c6c38986f1026644bc33f894b292e535412a43d19e4a361c4ce42558f3a1e6c7ae905d06860d842fb8d451d3a0f44272846304aa1d1474c898d132231dc4ab87bd07ca1dda231c79d0f360c621e8c6550f5a19421b0c79d0f364c944c7898d115a31dc8b5850a826753543ce879b0e36035c84087130de20c743d88f5d20ba04cc4b3831904aa0d0e5b793d31af22f5212ac25515ee35148564319964a34045a342558e8a3a644c7898d117631dca76915517e104ce38d871320ba3d74792898f11761fca06bd081017a035c0998361182a4fb406d867f0a6e1ec418041a9a2d62bca099c713017a0f42097d55d16dd035e38980bd17521c4c05e8b5501ae02f40718b5681af00ac38d80bd08c61c7c37891cd12522d447ed802b2a9a3f6caa180d726e504461e1922081af1d147ed80d7131a31dc51e8db881af2efcabf40bd8e3e4b24088871b017a42042318721025e020c09980d718ca40d431e83a7035104be840871f25924d1c097831700262f6c12a4317a592341a097c6e3025e478a05ec71f08c60444390880b01c24b2401590810e3a4fb406d867f017a020c89883030f4a058418b94a70b6502f606d802b026644bc05e83190f49044607087130e5604445bd90b3063a0d0c8e28aac86870d0c54741118e560c7440580e108c632145b6811115961aac8e28aae990b1cac18e87130d4e1b04554905317360cec545492997022e0c57e892916d91cae40580e100561c6c38984632102051c378872b13ae288c5338b7d16fe2c945bd8b6b15f632143de87bb0706170c41c8c1312d231145e18b371dd63b4470188449ac304cc0414c85930220a4609c9650f551cae070872b16da2c846098981105243244058b3298271c6c5b7846315ee1bc48b5472b81c2118c609802b01c21cac378871b01c224a46424ce9a262035417f4c858d4e2e02609c6a715f91d9e5768b2516560fa456a8b2105ba4fc212ac25510160384015871b0e26118c37887a5042a072c0f49293248e00ac94887670aca25849b2897c9017038438f92c90056420438e871b0e26182c9a385af02ba202c8c84bdb83c64c824d4d55f238626a43608a9a9353070c77f4721892610a439046df89fe157460990c881c31c7c96480e10032301c07140e1a1021b7c07080e301b6404236fc71f0e3a1da480880e281c31c7c96485af0bee182c3ce80e3202202fc231802b0e361c4c37880e10afe12042aa90fd159915569928de11eba38ac4c78ecb11764b5a240cd61159d118e38f9081026a26a423180e3239a15548088c0701ae44445e544638902420409a802b0e3e1c4c642860b25921844306801304ae16cc24986df193a33646e18cb908c62dfc5c18bdb17e7553c0414bdba4aa078c3608ab288c7120464286110c1a420409a871f2592004c2d9849304ae1b7c64e8cb929120dcc6e18cd90c1626a438d87130bee2fcc5be8acd15ce49b408080bd010649540e681e308c62f6a642cb570e262ea2633d1c316fd2fce37886e306e20dbc1d792128aab120484081350e3e47342d990870dc60dc41b78dc3033a32142aa86288903420409a8481179605bc2d74481a10204d4633871f0e362fcc24080831e3205b467449a9a10204d438f8d810dc616d438f9081026a1c7489994891c9a26a40094d819b02519a4d4c02b13521c74840913328b2396c0b682ff062a010a240cbf3092216d40b1813d00da12040414eeb89fe15740c44ee38b860e2c4ba882f12d632d4414945f108a026c43d8747034d31862ae84ff18c24322226c57708993b1e7e18aac940b17ec502800e9d5300ac5bf8a671446275c81a80bf21ba2df44028bd68ca7194c32c861909f53a4e7f4898e9c6b1e7457142a98552444a703c7d10bd2381a665cccb05d934ee7db838b1cb129065208cfc992f473429a8537245210ac3b44be3884a2d421a4c34901c615fc40487b501c60d2c73244259ece2d6a1a4c0e3084a0d2c7328063084a0d24aeb834b20ce3534928879b16b231d40768d3b1c6910965f18c9701c64044aa985cb26f248a405c8e93261e47a47e5842501053a4e73280e293cf0ef44f34c9781c62f8caa990110b964de4914813b01723a4c1a582fb28ea44cc9cc842b084a18340268083192e004a749c0e317c63996aa990110b9652ca71ac02b255d38aeabd8a7b06662ad2676c3bd159d04e609c85b524e6487209cc01b011604e2031c0e319da56d403187ad1a5537660b5828705f60e92676c0631a564de43d68a0c80c733b43d685d500c614d4a598a0c99ef17dc75d4ced838a038c3e891d9212e) (q (ReplayFast.packedGroup 6 0x3b546358e210f6e3a4439d8dc91bae027446a820717412a9e3db8455154e365c9fc4eff8782579a778d1530f7d2a9e553879b1ad12a9e6f087b71de23d643588aa70692556a778c5070f6e1e747488de108822f7470088ad131e3bc43cc8e7a9de31cec0074edba35e4482721c4f70f1d31fe2e08e42949b0b5463f8a4c91ab0e3c3ee809d132a054c46a4ecb858e0fc272dcaf90df62bd2023c153008d3886385870116bd380e2548c47988e44226f0cb5d0df62da26e4c7b71d22296c4e58a170e760aa2175c5bb05d536e6365859a983f0b7c60f4d978d7255da6c2cd8516be1c3441d4d858e061becad346338c0a18ca6b4cb350df62cc26adcb230df62c7a649cb0f0df62c2a631d57515852f7654686fb15111fde30d87f694ab15745d249ff900e43aa4c4caeb060e36e457e490d86460b541e548bf877a407a3c9c60107821f7a35dc38b21c1153e341896f03e207a41b044178c06324a183caf7082e1e4c57680e315e20c1c2dd8aff15e6201424e879915f22c04331879d0f36369c7ae904122962bba183c307082e2bdc4c4879916022bdc1838a7d0f26038c5788aed156e1aec83a8bdd191d0c1e57d8a7d15e61e4c0718af115da011457f85bb060e160c404879b0f321ed4577879d16022b446ad8ab707c70d2c70543078f3a1e6c5688a7d064e2bac3c98aed0ad2013457b80e315e2140420b8aef257e1104358854f153624144869561196a21a445f8ab7060e028406583e302291e4e20b8af70f262a6c3588a6315d51e4e35d879d0f260d2c8208ab714fa2bdc56889ff15f61e645808f5d0e8a35a24ffca7d1366290c4ff804515fe0c246b28af28f271e4c52a880915e5295620b8a6324fd1e4e3da857f15e5105e3cc879d15a21e6c5778f47008a2bfc58084171366290c4ff8af30afe20249bf87b514fa0d2c1848ab6882f105c3ce8ad0882f29f457684170abe1aee3cd8aee882f2bdc0718af10f322c0457a8aed060a140432d89b3148627fc8d5804515fe16ec20b87bb036e5134385883d10320ecc4c7903f1cea3a643008c628d3707bc6cb461f8f261a6c18740d99b0a2bf457c8a550f3e2bbc30f8afd0ffa13dc06c861b0ec63bc457a8de70d750366adb8ab70f422b4406c8aed15ee198c6a54a5594aa36163fe8dc915ea1f5c6d28ab71b0a2bac022927c9b93011492142378eb601842f28dfb046e05126c5c16b1789133626682971089105e57685bb0a02260447e88ad0a46103420b8aeb1bc22bcc3cd8d8b1b922bba6f0c79b15de1e642fd8b009b7b07b46fd4db98d5a2bda6c4c5c51b03032462d4d79a19225ac63b85c318c212943dd4015836e005441c8011219a1f72683c3c11c0534063a48ced877e1f72175cc4d05d6437a66acaf50d422bda662c2db018a0bc2642d08112dd31762b9919a986b22bc67d412b807e04ac2084bf19cf216343dd4bdb9e863cca154c31f0551000e0018c5c97ab1f5ca0844518a7e11425c7c025171d29960158d8892831a9c61a460f8662183a3a6c33314c9091e331874c82ef0aac1234141a6c6250206cc5df02ed017e015805e8107036404141318262020a095c12b010504de09b8082827b04f404140b98172020a051c0a30105006e00d8140803300640a04bd195521b145864a4995022a148708a9294832a8c2dd8a9e933b2f44870494b9d8e1b86353920a8a171a9c54743198342194212ac0d70e361c4c37880df04aa1e6c3cc8319170a1e743b382d0865f2d345748b2b0b760b5418f8a4086331e742f586e10a160c645a68ae9167a2a5416a832e86330c643a28bbb130225ec47e8c450fba0ef47fd8ad68a172cac6628ad4890330a43ee42558f36298c06f80d70e3e420438d87130de226742f0857f06c214dc0ef879d0f3202fc0b58bcb1c56252c82084811d96142c12a8507157926765318713258909564ce8abd15ae2cdc1de8254933b26742fd8647157d2676a08898f131a22b463b8451133a158c5dd8ab8933b2eec53c494b96fa2e145b78b4b162a2a4c59d89298ac63082405c7db1cfa4a5a3f9c16702ba2f2a1b2c79d06c91c8654a8b85165616ec3dd838b1b7a2602168ce1116962b9c59492d715262cec45e80ed0abe17ec16843658e260d9466e425597760e2c4bd8e37188a1f743cd825486cb1c4c3cc871b01be298c2f5872106c91d9e8458b848e434a7c39093908e5733b455a4721877a443a1b2c7130e36037c3cc8a630bd6035c37893e30f360d943708b4d15662ba459585bb064a183a2f5c9d71446299c5be8b7f15922a3c57191c12ace2c922a6c12d2715142e55f8a5115e1139666a8b6e87bb0f745994451a6824cd42a68d0501da29fa1b0c5e1180d037e3cc80de82f7059c0b28302826707a40e540df8f3a04cca6a871d009644cc06b871f21021c6c38986f10f36037c0bd83d1075e3df41b582570ed204b400992b30cfe11444288f2706c212c62fd83bd15ad0d861e8939306320d84a0844518b0613ac23743d1831e0d945c28b7115d22cac5a68ab3152a2cf40768203144a16ec1888ff30f750d9618c87450fba0d864c68c770d562ac454f915515450c665b78adf164248ac6a2916c831f0c645bf417b81b617842bf817b2565037e38e813322661e6c06b8e9d0e2642040c7836b02c63cc47088eaf01be2cba0c7c1330e3a1c6c89983610f36) (ReplayFast.packedGroup 6 0x1e642c1879b0f3a03a426e84eb0f6a0cb439f92e5025e1d148a186e716862b7c9c88b331552441c007868108d640bc2909066865b41dc2728ddf0b061e6c07484dd09d613c43da83d92012102470883dd1bbe1e742fd9109131e22b422995d715aa29ec2af832c88a71e6c3ce8469060e44cc22986830d0207a40f882f9084601b409893f529124b4420844539a9a3a546ca44099bbe298c9cf43d99bbe1e6c3ce83d914c631d4aeb9109205e3f921ecc3d92212263463b838b081243848178ad487b32b5c16a83d8886f16ec1e84409954229041e8c5fb1b3d0d1e5eb80e281d31bc426e84f10b061ed418e8ddf0f3203a4aea879d0f3651840fa8a6306ca038c39c834707a209fc1458d0c83eb1bc4399873d18ea019c144827f05160c0c7be81f506d23e0c653836f24ae266404480b92236006a0fac30720ba0d0c459916a82ab0da41e783cd002503a678c804b09ba13ac27885830f6a0c746ef95d50f3a1e6c074846b08a610240aa95df06ca36344ac4155803a3c642db86f10f3205540fa806d060609fc7df8f7d0bbe1ccc63a89991f060c1c82e834311663c22074cf1909e21e64671899b0bde037c0a2843701d25562671cf19003a108c210815503ea3efc181499b933637846d38ce2933713ac2788e2114c60d94071899b0be53886399955925d212544cc44dd8b06012c26e81690116388271ac30703864022712ce4d002513762c184dd1c43160c3cd91449c17023404486309bbf20242c18e0b2ba90f6658c89bf165a293c5058aa10b760f626ebc2d510ed1c866ef8e210e42375c4c088af239e2dfc5678b8507161e745748a6d039a39bc830472196f238840718b4d16fe2e1437a8721159d38865bf8b710d562acca6a95929baf375c95742138bbe2014aa894a3042537862ef88052aa2409c49884b920bd375e6eb8b2b14c6473a6ebcdd7170a377e5bf9261007a4a826ebcb7916fe1bd428887bb0b76377a470c8e1083937267f1936d1209034e069811481ff3724972879901fd3726972879916fd365e41f87f910e204942d04d858a0225726b4cc7721c1356e6838c3712d935561e081a3242934f6075909299c3158c3d74cdf900a1c8a5fbc0d5082113665fb94890b5e16cc26c801297ef04ec5fb420f811a083c92a4cc38722403482c42bd86620af41df87531dd131ae0e781d306620d4c53389d7144631ac2df85c11a3e20e423c88950486324c4c68995128a20bc36e90cd0782457a649c793108a43347f74c6b94ce275c51181d306620d4c67e897b130e311446b882f0f2631ac112905a98d71fe42d0859b024a17fc7514c638ac6209a629c0e316aa15fc7548e34985f3f0483549e581a2001c66f49b58bf217f442447c79bfa0e846fe81f1060637f40f885e918f614cc34342538e6226d46fe85d50f8e07c41298686936b32bc7988c7a934f01ac3978ce0864b29e455a8325152e2b144d382031576038c55f879b157a03b42af8799159e1cac85089e4934f2a5c56289a70d4a2b0a4d3cac514c6562a23fc38b136a38e43538983129225ec37a86630d5639e44d38a3713e62a8c23f8aaf08ee11e46178799156530be6228d0110ee1e4c16d82d91761191e3db864719fa290461785bb0d562d1a617c6ab16491ade34f86b68fff2b1454b8ab5064a080c3ff4bdd8b8220f2553c2b725a12886283914c91670dec4c08987117620bca9283eb058a2a6469e8a768b2b165459a473b8d622a822caca0b137e293c55e947b01960dd467d88ab1166230446b8c531f760d5c29285270b1e165411e82411aa9191e5b7864716d51ad68ab8b348c8f1edc5b483e51b6515ee4049020872b0e5435a85810af61ed21cacadd0c8e0e54569464795ba56741a58ab501761e645748bbb12f631142bd879b15ae4e9c2fb85fb15b650ec323457b90122b6a05dcaa7192628843db80bb27f21bc439d8bdd0af6556c40484f719861ed43c7878522e630bc3b74bdd8f6e02ec9fc8a2117ba2024aad4bdd8f6e02ec9fc8aa719262884378955b174313dc2c1878f0f6a1ea68b990228e771edc05d879927f102ee5e9955b14422a9c64987b7017639ec0158f590de213dc4008de708fa1e1430d87611db6004c6ad85bb0a021cec68c8c6317ba0d046b88c5b12d602fc63b87bf25ce0dcc1ea83691cda0c0a39dc56b17b902ee6f080bb12d231143618971127e25ac4a28ed518d638843508b5f14b63b4c38190391c4637141e0873b107236148248895098a50f4656473b954e324c5108de10d422d7c05d8969188a25ac63b8e232ab613dc2fb87b7071e06dc3df8d5b0b6e17042be86511eb2510c6324465934a3b2a05dc0bb1ab635c45ee40bb81761eac1a08bdc817737843508b4f0f5215646f086a116be2f4c3eb8aa71926288437887b709ee2f742b28d6908ca259c3d18e910e76348c4ca882f0176086430b878905760b341f891af063102ee6f086a116be1edc7488d23131a31dc5538c930ab2288427b8bdd0aca35a43eb81ab17420f840098613089a194471280bb0b6e4fd49734ba198d637843508a5b1c422d7c3818ed30f521cec46a881911421edc7488d23132a20bc3578bd30fae28843b886f1051e0b2c163878907d63a5c15883731f06396a232cbdd0aca35a428887a31741112e22584649743497c6318b5f0e063b4c52d8a171bc2))) (q (q (ReplayFast.packedGroup 6 0x3ea4a0a4bef8eb61ba25ebc7610f09101620284e2924b2ce44928b6c949325745b6496186622d5c4b08b4f149231dc51e89978de2265a4ccc8c31e1e1b444cc4bbd8b2614340da930494930cec5434a4196861a9c5a3496180560cc465a8c7712c22d245208a3c93333b0c1ae49618662025c63b8381147a1efc82684a716ae170450989c7107a029665a838105ae0cd468e911701492496283895c86631e6419848ff84ea483c4ac433191fe1d241988c7716ce28f45ad87051aca2dfa47fc8ff066231dc1c08799169a438459548ff866200ac47f8cb507020b5c07189250a6e02fc177879d063e2ba2492c3311aa11f8612a86828e931e741988cb518ee1e645748a3d0de2137634181cd14e10f9603a81268663230c63b82d7076e33f466883e509ba0cc459080e30cb6271458d4331876e230c63b8bbb07ca19b405d892505ae2fbc67e85b70de2505411d8331196a0e0416b879d0dd234fc30887490fc214da3a4c5810e91249616b8c7719fa2eec37888c3076e505411d833107ca19b405d85b7196a0e043ce86e90dda1d74883853b0fc302fcae482ee8e9337545a844dd996a0e0416b851119f6038c63b83810f6e29221f2c3310ee231dc67e88c3076e33440a68bbb094e0b5c7d38097196a0e043db84dd187a0bbc420894d0e1e1d24288851901c63ec41f2474998ee2eec198877105ae230c1db8fa719fa129c04b8cd1029a32d426e8c3d1082253438794150da20174492857598ee33f446183b719a205345dd84a705ae23742c985c689bb0ccc18f879d14f50cc663b8cfd11860edc668814d1776129ca0a82d71f4e025c65a8381066200940538841107a20e4445889d10ae21ac26e8749177a15d46d0833301a245fc28c812700ea342446e4575836a15d40ed4749964a33ec547457599fa05341db82e906a6086c9ad938d1dc20ffc46780750e923114093858f0fc1137663b8bbb19fa129c46183b719a2053416b8fa7012e0e0465a94150662009441e88571082222c41c80a7017e16dc288857501a20ccc61681b506fa076c4ac8705144634e459b433185de0bcc1988333004e06d45478841177a137204bc99914d6025c1f7c79914e5025e4b08a4b133229ac04b8095196a31dc1c082d7076e33f41f785b7119e31145eb80bf05de0ccc5194bd78aea293c0078a572022294a520c6771a3927162c988dc9333014c027807100e6014403789992b4e01cc038806f00a6013c028899d8d423c5a4cdca4700e601c40378053009e01443568f16933331dc51e86f1132e0cec5194997996a3bdc616496198ee336c28885bb14a625840718a6a92c30e0416b90bf146525663398eee926310bc2be8538866f0cdc1c090451a423e1c3578a1a91ff038c01585cb16b522ce47f82f690a31ab458b47ff827a0dba399c73316551ce635781dc8e6715ac54a46b58d5e2aca323c33b15290ea61d486828c1f3f2431485ac8a431afc5bf44fd81b631ea272c2e310ed137644581da896312c48e98e068987319c5c144b1a96a1f321fcc823107a21c440d83f9219511fe2e595da88a70a1c0b5806c8753078c0f6806d1ac2501215ec7db09621f72153c2a715122b7474a8b3083a703a41d480e9274203a4941418f854e1a7c6a240e9831e03a4071845281d303a40c782f725ca038c80493e312c2074c5568a8f26b62c945a38b7316d60af406585010b760e2c323866321a2260416d88af18d61d320e9c4c309ba074c23f8b2089bb11fc5a144c388fe2da20e9c5bb1b66261c417897b11ae31144c18957130222bc37a8501071611fcad98aa91516273c50d82c50c1e3f7c3a691cb1aaa416c3bb83bf03a6130c6cb44d5932e4552229c2550d06114c340418f81c6063a250ca8f15c634dc59b418f8f36063a1a1c311020e14a20c7c2f706864b94074879d031e2d2c5738b2916762a4c2af8d66831f1e740c782f706864b9422a84d506ca12c43ee898d132231dc4ab84dd15462cb44e18b450c061bd416284a10eed13762fd86b4896312c4793418fa726063a26ac34305ee03a43ce8d53131e22b44c68c7709aa290435583e489ab1eec96783bd031e36cc5918a8d1d2a2cd21a1c79d068511ae278842d08dd0d9672b8b1886870d94341868103e207a426e842d00da108c0218343226604c41b5434381d20d9434084dd01c6012c17b830708d60d0c374873f09be13549b5846d0b06364a26ec0e3220e4e0a235c30701c60bdc11d879d144a0d0c1bd846b2a4a2c945a38d69117111ae1bd846b155229043a2936a88d70b144e2942109f903ee07d808d220d114e4c5842d084604ba074cee5100a03a2204cf610e36427c3409107085a108c04680fb025d0bde17b8b5a87bb375c57442f785ee21421eccb2b01c6032c2b4899d16990be643f81a685ef03a45b88ab3101241ba097c6e90dda136c24a40e99bbe160c3cc87b509ba13c4074879d025e33cc4988c5f060e4104637921903861ffa097c5830f3a03a426e84eb09e21ed46ef8799025e038caa99011084257544b382f705f2020c036832d1e924de49ca82171c590cb6745876c825f160c3cd879d01d2137427584f10f6a377c3cc812f0e42417490c91330a4238cc3b691430dce441c235412f9bbe1e642c1879b0f3a1ed418e812f151e4e4c5718aad16d62d1c59b80ed001e080ca42412f9bbe) (ReplayFast.packedGroup 6 0x1efc25380ab04ea009c082809711860b5c51383b7282a33440da814d1082208c41c894d12460cdc46e8f1d0ae90cde13a86730da21c3a0bfc617002502ce0558c77147a09d41c087bf094e025c0138841113a20f4444882310e2230c16b81db1a5e0914059812700ea05fc671400586fe0b5c04b80ab004e31dc1c087bf147a129c47f88dd04ea210444e88c3196a0bbc28c8f9306ba164c0028a07066e0912179c0ab18ee28f413a83810f7e129c0138105012e230c65a82d713f20edc19c8cd105de0dfc88c891f0a320bca1aec0ab18ee28f413a83810f7e129c0138097076a2f72179c5931f2502ae65a82d707020bcc0128da1020a025c4618c77147a1efc253815707ca19b40558705104644644388859124a0cec46e86d106ae0d740bf80a70d82049a492c2d7066202ac04b810518ee0e043df8a3d094e32d4179802507ca19b40ab87051492446248fcc77147a230c16b88dd076e1b44a0a4705996a347416b88c318ee3e9c0528331076e2e0a055ccb505ae0e041798c770f7e055c51e84a71b42025c461851901561c141358fa706ba05fc2c9812710d6247c2e34705815614640ab84a7004a208c42c892487cb32d416b838105e631dc3df8157004a36841f2851901561c14492c33301a11c1663b83810f7e28f425380a5012e230c16b885510b221ac411904d04d63e9c5b3835d078e164c09343e5996a0b5c1c082f318ee1efc0ab8a3d094e00946d08331012e23741f2833b0182289c5b190a728e50f9616b88dd18ee28f405d86c9196a0e0417987bf02ae129c0128105014a025c46183e5142e2d9c88c826b1f4e0d745ae80a70cce199440e882110e2216444e89330d83438406843e598ee0e043df8157147a129c012809711860b5c826904b104621044388859113a279412285bb07c904160528331012e230c65a8c7707020b5c51e87bf1c72403c37884a70e0a249428889610b1217043608da105e6009405f88191046210442c889d13ca0cec0878105144e2e0c5b18b57198e26645898b390a0e36ec7d287ae8d8325844618c7707020cc405287711c72403c3df8a3d094e025c2e0802710822274686859311160b5c174835311ba256410d86c1248d2586492851118ee0e043df8a3d094e403c04b8cb5132e258401389b106724d224d8c99712c231dc51e870507021efc8078e3911862ef24cbcc77066228f4378870507021efc4928511094e403c04b8cb505ae276c5b18683039a0bcc0ab8f92924b31dc04b83311362276c0528771164e0e1444a886b013e2e0c49283810f7e28f44618cb505ae0df44cb82f30a3203141f288dd12660d624d8c92518ee02943b88a3d0e0a403c1c08e390f7e230c4b089b116560df45dec997029a4c1468681b521ae22624cbc02718ee28f438283810f7e129c8078e39012e230c16b8823108223fc438888b113a23740ed8d0d0166265a4d8c961004e31dc51e870507021efc253900f1c72025c4618cb505ae027c1c2884110d622544458d0d07ca0bbc19c81db000e265e0da934287cb31dc04f83810f7e28f446182d70a32031446e812702fe0f924b0cc77070202943df8a3d094e403c71c8097118632d416b8da105e60cec01281571046210441e887110b222744f28519018a23741f28933145e26c45b84933878a0f1c6848e0887cb505466883e51a11249663b8381066202943b887bf147a129c8078e39012e230c65a82d70b1243842e08933165626ec5038823108220f442c889d06fa0ed46d082f3067627921dacc7707021efc2e08a3d094e025c46182d7177a317a052c097118632d463b838105ae00ac4928a3d0f7e129c4cb8335187a30b4177837f04ea208c42088711116227405289611c72343405383b5024e164c63743b580ea0ed4671c3ff282925865a390e11649029665a82d718ee24944cb8335187a0e043df837f012e28f42538c2d04ea01744a7883d0a223e4c6718a2312c202943874ce398ee0e043df8cb5132e0cd41bf809705ae30f451e84a7185a09d4420889d118638e46718d0c98df31bc46e4d0d87020b5c1ac930505360ffa671cc77147a32d44cb8335185a09d41c087bf06fe0b5c61e84a7012e14447c9859311ba0e0465a8c77132e0cd451e8c2d04ea1efc1bf82d7187a129c04b8841111631be3608958932f31bc63b8925066228f45bd8705132e2d8a637c33119c5317e47f88dc933316dc841893292c3025c63b8381147a1efc2e089611add0cde63b8a3d0a221c0c1c08d2f0f7e129c04b8cb505ae30f4616837f1f2635bc787888912c200144f7833703b52586253809711860e0416b8999177a2372492c33118de338c63b83810f7e00ac1988c6f1266317c5ba85b712c232d416b82ef017e420c4924ce386662a4262fcc6f18ee28f4378875b18bd31be6378c7707021efc51e84a70ee2025c4618cb505ae0cd468e88dd187a0bbc1bf8cc3222e06e441e911912ba19a4368835d014e286c40d49998cd61c0c4cc4c6f98ee0e043df8a3d094e00ac1988097118632d416b8c6f12660cd468e8c3d05de0dfc13a85191f2620f45038bbc98df14443cf802b066231bc63b83810f7e28f42538097118632d416b83351a3a30f41bf82751f2620f42838a0b177931be5a48507167131ae32d8b309763289c4ed8bb0924b24945a44c5f8f420cc44618ae50762)) (q (ReplayFast.packedGroup 6 0x31346ab840d0d1207bc4fb907513dd19ce3508a170d5a280c3538a2306ba28bc3fd919c801b07bc006868888b33e2c0f68dfc86bb02f45078507007200dc01d85fb0aa62424454893f12e632b450f835d144e1a9c35686af0d42288c50189f3142e1c4c6438cc713ee281c19a90c886bb284c01d80bd141e141c01b85fb0aa622b44c7853f06ba00ec01c80bd141e141c01b85fb0aa6242449f8cad143e14fc39f87451446202422c8a170d46280c2c184c389ee1ed43d4878c88b3202412a8fd50f0a13bc88386e6817b02f450943ef8d5a280a05ec3ef144e00ac517853f007200dc01d84c3140e157427f89bd1ac61abc350890913e6285c49f8cad143e02f4643845889870fbc51386ad140640543508a1688b30cd44fb43ef81c6284c2bf85cb07de1164511434781c615fc402834688b31a7c3548a171f12280a1f7c0e30f3a27ec2bd831d202202fc01c8035006e00ec4f783d91406158c45b81170f2a240c43143d99012038c2e590110afe13dc766816520ad0dfe16f92dc825b15f48d78537231e196208dcd610821044e94e8b050ace2c62052c6811719026612c8251026e04b4244806c812b02240458155194d024e5a38045169101ce35e8b3a80e32efc56d406f81c60af2029c5c31d4d0146076830f06221e540c38d5c8047013c0118f7f0091013e028804f00a601bc038807306fe29ac78b80a514a6038c52b857f0126291c80a811b0ce5024e0528a5306fe29ac0718a572aa6103480880bf14661b04527806f00e20144039804f00a63c5c0498095013211042b1845911d621a408980ed0985029652b8a33014a29bc037807100a201cc02780531e2e1b04527837f14d60f6451b879914e617ec1f785590afe160c5258a47009a16ec220882d10ce296c065879d2ac228ea08dc37f14d61e6453983d9023628da1f7c37f14d61e6453983d9146e1de452583ef14ce046e2bd879d0696046a3bcc37f14d6130c51986c1149e157c1bf8a6b0f3229cc390c0ed0e0b0ef43d7411b947e046c51d43ef80de01c40288073009e014c78b837f14d61a7c3548a5b14c6291a08dc0a514de0e2c04a831f077a046c9ba8ef082370294537838b063e56cc65b899e814b0dfc53583ef14a6046c03180a5100a295a1f7c37f14d60fbc519811b06fe29ac0228a670d82293c037807100a201cc02780531e2e24a4523869f0b02466c52d411b86fe29ac0718a530d8238445258a4f00de01c40288073009e014c78b811b147600cc5218a330abe295c3cc88051b6a29cc41d85fb0cc623ec261c79d147d046e52584c306fe29ac0228a6714660dfc53580e314a6292c3608a4f00de01c40288073009e014c78b8093012a157c199811b10c61e646228c8f14e51b061bf879b14d519cead3869f14cd191e39f877b0ef219642fb855918ae1f6a261c0cb14650f962b9842f14210f763e3853b0862417c181437f80e601c40378053009e01441bf8f1707ca266c2ac86a114b6466c1ee43e589863974a2943dd949615ac519437f86fe0f7451f83bd0ab201cc038806f00a6013c0288a730f3e293c78b855d0ac2292c523919b07c90dfe1bf8cb112e6191a2bac13100d90dfe2ba8a730f3e293c1bf8a328af31ff4679437f87ba28fc2618093012a0dfa2bac3dd077a28fa1eec07300e201bc029804f00a23c5c1ee86a714cd0f76037807100a201cc02780531e2e15e451d84c30aea1eac4ba882f2b660f74537837314ae201c6c683e48c8f130c3d5457987b228dc039807100de014c02780511a222674ad34575946615943d18a4e89870d0451943e58d42569a1ecc06f00e20144039804f00a63c5c1ec86af14d50f66037807100a201cc02780531e2e0f643558a6687bb0e2cad943d980de01c40288073009e014c78b821b0d62291c6ef8a56876b108429a437f81da04621b0cf6106c235d438d8681213e1024255929b1bfa513a1b0cbe1285d0516402814486bb283c8848a0a86734c54a134337807a130a17bc2f716cd0cc606b8c0d065f09441b742f7807a33fa179c2f30b8216fc42042f38f7e1eec1c7870b108106d62be8caa829b01b48d78ca881bf04d426c403d85ee2d6c06f8583007a2e14179838b036a2cac071814d1bda2d3439090e112f61e7419783dd16e2073432d87e116cd06d606f81b516fe298c83042f385ee037c5ad8583159e0d2c3da94d516e220248324105a35e01b4215955081bf2d6c17b9267020a202439082f3159e037c64342f3952a499c1988b8507160bcc1ec8b16820b499c1988b8505e60bdc6f68b2b162e2d6c082879d0ab215e454a8ae9167a53545b880e3159e11045a680cb1c022f9c86f433196b62014022849d0e4105360a68b5a85e72c5c0da8ffe839f1a04341843103c607b41b0806c836b2d6c2bf814d9012041645987b48157078c0f68c06814b12c46954003804e21044a68839039e3c7406288dd0006347a002c0ab014a00145ad40ab814a00141988b830c8e02940028cb507020b5c1778331170602ac95140b38d722c5a055c0bf152a032c59589312af9025e206853c800b025c0828c7707021efc65a82e91d3e0bcc0024097820a31dc1c087bf196a086c04b833506fd025e63b8a3d07021efc25380ab004e025c16b88ff11ba0edc63b83810f7e02ac461941519a206d42c980b2820b31dc1988a3d0702) (ReplayFast.packedGroup 6 0x108406d808300da3924127922f23d23d2498c83071eba0dcc39f81f905ba01c46be898f131a22ec49e88c306260d6408e85af0bee0c9c5418a891516196c34e85471d5906762ea944f04ba283206fc79b00be035c2c0811100c6298c3cc803d0f3a067402285d5141a037c05f8fc10b5e17dc70a419d95822d6401a804f01c61e6401e879b138e2cbc1848a8682731adc62940df8f36017c06f83388223174c654406381ae04443cd805f14c6018c05d8581192e1e6401e879d023616dcab2834b251e4c3c1b987c112f631145f18e9882371e6c02f8581192e01ac29a8537245210849bc80b9226609340f2841482231e6c02f80d714c6018c05d858101c61e6401e811112f631145a883bd084a1f72088c7bb0f7a16dc1b9811126c9018e0318b588223071429b40d78f36017c9fb80d700c6046c09c86f10e520a2c13f82892466044418195df08521902088c0ff01c61e6401e8dc702220dbc1838bbf0e922632088c7991b8e038c01e811d033a0444183419d8f32371c01e8369075e4ff44bd8bba82734fdc340819d02364fdc34181e703e2035c3cd805f0f3a10a4296853303e610447408139020107ce3cd805f27ee10a408d868303da079c0f88799027a0e520cec11b27ee1a0c0f3828103e207b406b879b00be1e6401e879d0d0248a421480b9027a14dc18390410f5a28249bd411b81ae4fdc3cd805f0f3200f43ce91cd023606743418681245210c4214806d0ed2358409a853703c60c1c82087ad08be4dea0ced3f701ae046c3cd805f239a018c378819d245210c4214867f00da358409a81f31ba6183a0f9c0e30f3200f418383c30f3a410408e808d04be072c5ac8e2b03f248848a08d7c833b1bc49fb80d702361e6c02f91cd00c61e643ce853b017e37cc7e08a310b66421c00984af092e067400e9079060e2d647158a511581046e3cd805f239a046c0f985b3245212bc8fe41f38f36017c8e681df0f6244c40f993ed0a763f4c05c860f1d0a16b20f9c4310cfe44ba08dc79b00be1a0c0f48681245210a46b0896e81af4fdc3cd805f01ae1a0c13d91cd274a26b4307848b00da07cc06d81e902363584604940483e71e6c02f93f701ae09ec8e689ad0c1e122c9d2868304b601b43cc81f3072a516c09a8da9271509ee9fb80d70d061e640f681f104f6079c1438bcf0ffe0e567e38306838b3f0426c40e38f3a038c57381c5068e2b6a0e2c79d1fce038c573804515c645243ce8adb0f362b5c3cc803d15b217ec21c81c501c62b9c7f383951b4e41042048edd15c10e563ce80e315ce011457194171fcd07163ce80e315ce0e54034806707522b6a06fc39f038a037a1d4c0451a6a337c1598736872b1e740718ae7008a0e5469a8ada872b31ecaeb4339a84a01b2071c79d01c62b6a18bc6ed0dde39241ed88031a7d096e1d481ed03c630242d5806d18061042071c79d07c62b8c0718799007a1e6c56b8fe70afe20243d4831704b6298c39a825515a617845708a7b1cca11042b185370cc62b6421c816b02ca17ec3bf86591b9e382c2778e252081096e18b87a90f3a0f8c571880901c615fc3cc879b072a392438c85e1142214dc0b581650efe196476684ef0ef6442c4f58631256200747058e4d04b50c5e3ce83e315c620243cd8ba10f3a038c7f38ad30fc2073c881412f8f3604bc37486bd1a7e0ce47fe83168fc31e745698fe70f3a56ea3d4c79d07c62b8c071857f12ce1b0456e857b06965672360c73512dd19060419379082b1e643ce8ca724ae0da21f1c0e30f3a3f9c3b886412619038e3cc803d0f3a1e6c56b8fe701c62b5456c85bb0bf6105456983e3261a2b8c074874529aa367c1c58ab487c71e743cd841515a60f8c55a8adb15ae2b5436080e315b2202453d80cb17d61bc45d043e38f3a1054569879b15ae2b5436083e315ba53546ef8ada8d83157c53d43e39fce196c3ce879b0f3200f4071841515a62b5456c85bb1c222b5c360898d19a60f8c56d46c1809e00d42fd85bb22121a444338fe31b9224142098f34882b1e743cd8ad70f3200f40718ad90bf62b542dd8e11135e3f9c220855b105a1e2c3d48dc9120a22b420a8c7711b6263c2ce814b009e17ec61087bf0f76388c36047a98882156c433477989c218c235ec5cb00bd111e2238b6c856b141c15a4673a35e420a223cafd155e565457243efa65a2bf21aed32316e105fe5c18afd16da2d8c572865b1d59045ea998b36817b239c223403b89c21e1201ccadd0d422b7a01bc61302fd00d650d80bd14161e6c5138035145e02f43cf8a0a806b1af433989fb13de284c1ae86a1142e00e401d86ad140600d450f8cad127e26446914035817a282c2bb87132336321c50389f70ad60cec01c8035006e00ec3508d0f142e25c44b9893f19621a9c65681171446287c0658713140e331c1f746c184ee446235ec6a7144519ce05e87a314150d7635789f2817b0d74517879906ba28bc05e8a0f0a0e00dc01d8a270d4e1ab43508a231406285c35e86730e521b0481285530aba17dc5098edb140d1b0651386a1142e1a9c51180bd141e0d7451786af13e619cc3898a1f0e4e141c48288a912ba25cc36089f705aa1e844fd46c1944e07bc897831d095227ba35ec801142519ce3398a2b0d42285c35789f30d5a280c05e8a0f0d7a331c50346bd8a7e15744de85bb120a)))) (q (q (ReplayFast.packedGroup 6 0x16dc082879900be038c01e879b008a20241de8111157e2b3453c83250bf603b4166916d0f5e1bc42b18e43157104461de82d50222452c7aa4111877a368c0c74103808a1e64071803d0f362cec55e8a8306420ef41098da30716040c7784073820a1e6402f857f01c600f43cd879d0a6e02fc0228213022201cc2fd89c30a9e2afa109c9bf1676153c55e4111877a04443ef8ebb131e2afc56288bb115a141c2a986951c560c420c7cb6f16ca2d2c566865b0a0e0b5441b8d26822303b461f83bd008a1f7c4c781110a9e29e2088cb6f16ca2d2c566865b0a0e5002082c57f00be038c3cc803d0f361e74114821318ea063ca0883bd131a31dc0829067055a0b5475d831f0b6e30fc29b80bf0a8e0a22082c2bd0f3200f43ce879b00be08a40c79411131e22b445d80e3077a31d42bf8967022214dc6a680ed1a6e0c9c7178311060e158c0fc8dcb020a108404181e52729044615e81110f32084c01e879d0f36017c114818f2822263463b898f117631d407185b7235e14cc6a68d37060e0cac9478d728657017c0718799007a1e7470f916d275a02ec021910725bd0af60888799042600f43ce879b00be08a40c79411131a31dc4c788bb18ea038caa885b7235e0ab46a68d37060e4a3c1cb8d7322da02ec1288e33194d0ab61de906705aa33f4144cb6f16ca2d2c32d914a82231e64109803d0f3a1e6c02f8229031e038c63a857f0de2573c1568289051604442db82bd007a48dc8b68d72822315fc11482132b9e0ab414582890de21e6c3cc803d00be063c63a80e30f3a14d415e923702210af601e9411131e22ec1de90670142279c7f08a8e855b46bc156806c842708a42bf902d100a37842ef87cd0fa2362c10942298afe0af481688050bbe363411487cc857b298c02f8799007a1e6c3ce832b29aa073c378825501fe502415e432b94c633720c7cc750bf6063c5a342f381da0cac1884035806a0dfa027c04f05e5000e01a804f00051ea60278bb08efb013c47f477b809e44621fcc035009e0fe23b6c035009e22fa3a3c035009e26d2175c035009e0baa39ec035009e26e2377c035009e324a35ec04f006a3b8a35bc04f006a1fe2266c04f006a1332154c035009e0aa2338c04f006a34ea00ac035009e00521bbc04f06ed190602780351905183e01a804f171d175601a804f1e6916ae0278035203d0f7e027803507bd155601a804f211d153e01a804f21b9151e01a804f182114b602787468613013c01a8308850b00d402782848a1b00d40278d24870b013c1c244d9809e35ba25cc04f246912be0278f5a88ff00d402795c088bf00d475e43b3806a0eca21cc035009e23c203fc035009e01fa214c035009e41a2212c03524451056027949c881300d4027945e87c7013c01a884e802300d4027801087b7013c01a8d32805f013c01743d9809e00d44a943ab806a013c76143a9809e00d47db4395806a013c8664349809e00d43384347806a013c7594339806a1432198c03522390cb6027803511ed0c4e0278d408603013c8244281806a3c7213fc04f006a2f6a13dc04f006a3b4212fc04f1f25097601a804f1ed5096e01a804f1d61093e01a8820842f00d440e41f5806a205a0f9c04f006a33e20f3c0351035077e01a8814839700d40278bae838b00d40278848833b013c01a884482bf00d40278824827300d4027883e80f700d4027807a825f013c411411b809e210202ec04f00b9037e027883c81af013c40c40b9809e20e2038c0351025018e0278bb280bf1e6c02f87990f3a018c35e90112aa615fc038922926f204ec06b81df05160a2413f836901be3e0405c922d0395037eaa98349042e4e5409e842119ad035e3cd805f00c6554c35e8071245215fc80880df0692035c070cddf19ad037e0af8f8112ee3ff405c40d780e21e6c03186bd06924ab409c8f5320ce1a7c351811b162101c63cd805f00c6404405f80e30f3200f403880d701c204bc83382d5033a037c183831f29520dd47fa419d80c601c41a380d70f36017caa984b90e7a0a2c378879901c204bc8339011017e1af401e879d1f82319426c85f70aa904be3cd805f0afe554c4b3834b025e12e4a52912e825f0d2c3cd805f0afe259c03886bd268e40441a38799274a2994041848b03c247a489a832d0755038606b806300e21e6c35e934700be15fcaa99011068e1e64070896702224e945328083091601b40f2832d1e9104463cc879b0f3a12e4036828b05120bf418e81f481c3035c03180710f361af49a3805f2aa640441a38799007a419c0e1830708fe004c12b8dc301be12e4036828b0662512488d82b713f9037e3cd86bd268e017c23f801304ae01c480883470f324e9453292491c661ba4245906b08a60cb405c40d780c601c43cd86bd268e017caa990110f3200f40708431039e1a0c2a7898b08a61ba43b68e331c6901c63cd805f0afe554c35e807101c23e0421884e9039e153c4c5812e80e31e6c02f857f00e215ec1ec834b13d501c63cd805f2aa61af49a388a30afe012c87689eb2006259c7e48d3f1d0d018e3cd805f01ae298cab2879b00be035c2c080630222037c0ce879906961ed44078071182a4734a718e49251e4c3c0f583ab04fa0c043be8bcf0a6621ca038c79b00be035c2c080df06961ed43cc806302220674407803d0f3a298c07185350a6e) (q (ReplayFast.packedGroup 6 0xc260e282f39122082a168d0851b810af63968dc0856708fc11e86b6855f017447242adaa7e2cca153c5e918f61162144c57308950956041853684534b84a41417b886205ea109cdd90d0d078e3578a9c81ff51dc567408581fe02120e9c1ef068a2fd20bdc7270d1105165458565166504ce544856516610446899948881c702ec3dd4085810a2dd2055d32718d901be1f7887680bf1c0c38080b88067004c65c82af026500b664381ef0e6a4b040bd8654801702ac037879900be1e6c071803d00163abc54380ed0e0a2cfa005c06f0f3200cc5ac80ab01c600f4016800b138e0c24560402d80de2a1a005c0ab00de1e6402f80e3007a2cfc00580ed16120ef4670400b81561e64071805f00de2cfc28380ed0f363a7401e8a630b022d3c00585b70a6e14d45a880db084210ac32d83bd120e0c9c041806d1d5a263c0f28307117600b49ca400b81da141c4e38b51169e0ef4483916d0cb61bec385870d131e26348a588ad18ee236c16f82e10aa61efc2cd844508860e3c00540ab80de1e6c597404583ce0712019c0e3008a0b74183803305aa01bc5604045808a1e643cd805f00de3a74071803d0f3a2f544c788bb0156384443c8111165e397c61f80ed1d5e2d4453c83bd0cce12ba088c04500660c1c3cd805f1c221e743cc806f1d3a00f45ea898f115a22ec07180e92b4611a432d94d5054d02ae3ce80450f321e6c02f806f1d3a00f45ea898f117602ac01981059f9e2cba074c921166502ae3ce80450f321e6c02f806f1d3a00f45ea898f1176038c055887901d22ccc55e868f147103a63cc803d01c60ef43ce87990f36017c0378e9d007a2f544c780e3015621e42888995105e22ec4578b55138e2d445608e5f01d2028418f86ab01e2215486d807114da0bc41c480d081d322b445d86670cca077c07892850aa502ae76c8b2e812731ac599407396661cec582406f8f36017c0398e1101c61e6401e80ab020a01bc4dd83bd01262ca40c78abb028a074ca6a8e1681271e6401e807300be01bc58d80e3077a1e6c1b28111157638a475d406f820a01cc02f80e30f3200f43cd879d0f4e03a459681e301261d141098abf05aa2a1469688bb131e01ba109c799007a017c3d381e3012604143a288050f3601cc70880e30f3a369c0198db5060e3a6416e959f1319078e3cc803d00be1e7479389c3020a02ac3cd80731c22038c5a5818f157e05145a381d30d3e53545a0418f863e0ea445d843881d3038c3cc803d077a1e6401e8105015601cc02f879b0f3a03a40a281d329aa31d42318c8f0d3e263c45682a6828b160c4048ddf06961ed2074c1450f3200f4039805f0f361e7416880e9020a02ac2c1807300be1e6401e879b0b76063c39f874508c62024261418f807a4fbc04e86f10716419c4048ba081d3051408280ab00e6017c3cc803d0f361e74074880917420b4437882550b7646040c740e98f3200f4071879b0f3a17ac3a287dd131e22b407482d5157a17ec8c940e98f3200f43ce85eb0e8a1f744ca882f131a31dc4c788bb115e03a43cd805f1c2221e44ae8a5d0cce063c12a86810d0610b421181ed03c6028c03681471c564b5c8bd93370e0e073e0ef80b8831f2ddc59a8f85158d05163cc803d020a02ac3cd805f00e63844071879d008a2014088818f0e8a05143ee82b31392263c4c6849d20820c7445d895d2a39063e59b8a8f159217ec9274145822220143cc803d020a1e6c02f80731c221e743a287dd131e22bc0c78723028a41041b988790cb638620c7c7450fba263c7088ed510f21a7c5db4111900a01143cc803d0f36017c0398e1101c6369c0198db5060e03fc76a82dd22b221e42fd898f166e3cac59a410580e61e6401e879d16424e44545879b00be1e6401e8b4316662e8c07140ab8f36017c03980e30f3200f43ce80ab16662d0c590939115164ec407687ae81571e6c02f80731c22038c3cc803d0f3a0414a9a80ab04061ac45828b0714fe4ec41de85fb05e634c422840ab8f36038c02f8799007a0ef405541058f36017c03980e30f3200f4082818f077a04445408b1b1c523384581411181c61e6401e83bd00be04449d880e300be1e6401e872109662d020c7d4d5020a01cc02f80e30f3200f43cd879d077a063c16881cf2762084c53c8f851509084e1de80ed14c21ebc55f41cf93762a041848aba831f5354082879b00be01cc70880e30f321e740228805056636341b99281007a0ef49d88e2717be04465428a0514fd04163cd805f00e638440718799007a2cb458c8a83160a15a41de86a31662535455e80cb04260acc7398595060d040e0ce80b881c306841f840ab95422a8c54e8a05153d01ce08180e1020a01cc2bd831d14c62024022857f00be038c3cc803d0f361e7402695d5039e095439a85e10a6e02ac0b581650cb21dfc27787830bee18c41198e4d03f20c1c7ae8f7b24e222e445e874911522af455f8a7918c62ae2081c0e1020a01cc2bd831d0cda1e6402f804501c600f43cd879d16de35142308ac5139e4e44483898f132a22bc45d882f215e19c40d9888481c301cc082857f12ce1b02039c10500e603841a5857a81c303840824073820a01143cc80e3007a1e6c03989cf16de2ccc5628309151501ce08280730b6e040c02280e30f3200f4088865b1d72272c5b28309151104463ce8073235e) (ReplayFast.packedGroup 6 0xd9a2a2c00b1692007c2a28b2c84e7002c3d58b4882bb002c5a4882100162d24192880102ba186a03ec975105e25a45e3896b11860ec403e4191a2c247842be81912059095e64695811bc9007e19286471696002c5a48615169a00dc00f85f70f462b64483898f131a20a463b8257160e2a146b88813154609cc16586f10c7d09ce58d800b16921eec2db8ef504e518fe3c3863f0f1101f616e837b1bde3a5c1ab81f900f9191e19282b7856e2afc0a5c14b06cf44ac57842b7ab6e0c920aec4f71bce1fe200fc4e1056e002c5a4801f169a186c3b18a40803f002c5a487ed0e7e17dc4e1815d15e21f6c0fb898f131a26544148c77105e007c5a5829d11aa0dec640916507d61bc478a84a705761dd412f8b4721a6390c583401f82ba2bc40a58abf0fae1fb4401801f102d05763bc8f2702ba17dc39f87e3131e20a43af415d8fda1de456c85f70e7e3c9c3f1898d18ee13840ae42a987160aa416a92a482bb002c5a483290fae2d0c2f7876f05560ac40058b490e7e1a843568b41160e44ac7218b4b0de21cd49f78bbb0b6e2afc323815d06cd1de63eb873f0bee1f6c4c788290ebe08643d187788ebf2d0c0058b490d4e2d1c3af80370e71205eadb85ee8fdb1fb45a6873f0bee002c5a487db131e20a4139800b16920a743d586370e722d0c3568b071dea205c58d42b7856e33aa40ec2d5079115d627b878484af002c40e8b488133095c1288099002612148cb8574864b0c945a348238e16035a40dcc7d04a90e16814819d070920265a1800b10122d2239cc00b16922cb439c829d801620145a442258f3e2d3210bc3bb0395052e192837506a6002c5a48335168e206c5a681f702ea371473e8c99024e0fb41f589a5052e04e4496814b042e181a0a5c00b1692206c5a6835303ee05d46e28375066a39f464c812707da1eac7888224824f0dd416b88d311a222bc46182ef06ae3eec14e8181014e052c093422580162d2440d8b4d06a607dc0ba8c991cfa37141ba8335134a089446883eb099a0a5c43d889f0e7a0b1c2b28057034d08961ba82d7196a230c17783571f76043414e828482eb0dd416b8335131e26344ca88af118620bc68e82ef06ae3eec1f690db07d608940a7829102ea029c651481b90362d1a410cb07103b1ab45a1481b86a6206c3cf8b2c9037002c5a48335042e1ce63d585458aca2a12192c00b0649085e10b87390a8a2cfa3dac89f058d1ce60058b49066a2bc416b837512d632d41778975105e25a462288c3169a07dc30283eb07da3eec0a78331014e3e6a2a2caf112d600145a5880712d22f1c0058b49066a1e8411b8ad916862d1423386630a8a521a10bcaf112d600145a5800b16920cd416b8375196a0bbc68e8975105e25a45e38c45138639f459f8b4d100e08dc3d08b4515b214246f78467123634dc0d980f1029e52fc10b888084e71ed45a041dd80162d245428d7112d631dc62681cd03ba0e2c5dd92bb1809077633687ff00162d245428d7112d631dc0db8341039a270c55f873906e609cc08d888b03ba0bf410d87a306a11ce6336800b1692270c4be827502362d0c44587389033002c5a488178ad62a1221cc76d115e22ec4cf8515087120563508b409027002c78947ff80162d243ff880f930220a46b88a8490131ab458347ff80162d242e187ff1a322afa402c3411509200e3e08b408fff002c5a485c30f821eec5a086f1190e1fe67888aa28fc315742e1833518c21eac252932b12d51f060058b490f6b1a845a147b196e200ac5a1430d81e60c340c38cee8f5b1eac4b481891af2040a3d3c5f728323a720cdc19b03191e7629a85370856300c036479b95b6002c572857d267107ce43c81f28f33361459342af863a4714a1a40018012000415747838f761efc0db8277094a1dea3a4c20907720c2a1f9c3f30b7e16ec4dd80d687e7270c58d85c301ad03764ba882f12d22f1c1dd80dd07d905e61f5817907e51cee06f81b321ad1c8e58d85c50b8631dc4e188dd0efa1ef2390d0d701bd1c164ba882f12d231144b58c77002202e406b87dd099a21f421a46fb90022f5a237c42f0afa13dc360846f03da012a360c57d235e3e2235ed1d91c7e36f47b046b788e616e42cd45f1985e14dc2f885388d2b07b47c545f1896e17c40b18bf88d0f30dc71e4631985250322f5c38b1302263c67e87bd0b06170402f45e98a9e02fc29b45d595aa4f042cac3bd0551160e3c9903f033916061de8ad48aff01ac79f42af855e10722bdc0a702960492093c12710da072a2b1c0cb05d514ce60b88770dae1b6417184c388f211cc11e81ce8973079c44c44b5920a22b4626898f1aae149420985d489671e4c32481ca895f0844a4c449d834e04e44404469912e072a231c6f5128e26045f84461818a03340e7445992d625a452e8bc7097111463508b0a8897074417641918f92177c0b5828b00da2e5425a864f032248321bfc1330d6627a219fc4f308dd089e1bf800b16920cfc3d58975105e2d341e08969188a26941f887df12e632c4542822728250dfe0058b49067e1eac5a68969188a2cb41bf83e30d862d0a1bfc00b16920cfc3d58b4d12d2311448387a315b10d961c6809b12f90d2e8648969188a341c4b58c77036e13fc2ae8189105234642d58bbb077e1af2195cdf70fed0c9e38986e709a21e12192d1a51691))) (q (q (ReplayFast.packedGroup 6 0x166c2d0818122cd018e03183b90621034e54586a115110266005895e80fb034c03e809917d9034e0058b5700fb04b4005875b01321e84400879f0202034c195807d0fee00ac0018b3916c6141c32d8459119a111a096c75b01321e843cf810101a60cac03e88010fee2f4c1658e0f21ed01f600588010fee2db45b78adf15ee0ca403e8bd3174a23349c34101900208da069c00b02020ebc3ad88010f3e1e8404c802b000610141ea83d30fea2db44e78b6f15be2ccc2778db10652123c096896b12e61f142868c7719620b5417087bd0f760e342db85bb0b7e04bc32a8a8b028a21640d080d2825b002c5998adf16da2e9452a8963025a4e1a286c00b16da0ca44b48bc71bb9123e3ad8801080a0f4c277903c880b002c015800302021e7c3d092771666141c57b8adf05ba2db404c8b5d16de273c1d7837b06521014009817308922e944be896b12d228d4386870b178e042c46e865f0cc21432224c00b028a2db2202c00b02021e845b68adf06522bdc5b7837b001604043cf8b6d16de4924378814512f90406005879f0f420264015800302020f4c2028ae507de2ce457e8b630a0e196cab144058eb602643d0880102020f4c11b845909ee1a843c2878d16ca2bd456e86f105760ca483943dd823e02e20b6c00b23e23944572415d80160574ab68b6282bb002c32d86a107de2ce48a68a908203002c3ad88010f3e1e8404c808b0c3213bca68815d0c9e195408081ab0b0a463c034853b2362400c2024101811604040d59443231e1fcc208848f0892138a0aec75b0f42200430c94d11b6244ac277808b0f3e02648d7815d02da058c0b78bcb07ba138c22c844917e5116687b80fa812725ac16a8459012623721eec4ef0c3220043d094d122561d6c6d891af02ba058c0b7836f0dc61e120aec75b005617cc2568e8681f7002caa38b1281330264400875b0e261b9c015878509de441c07d95c300260f54a7440fb81321d6c38986470dce00ac19580fa813319fc0ae86150f3e2864336802b0fae1b243b887a123e202647af8d8728aa25ac4b98c4d18ee32c49448b59163a1e0c29140998016191c3ad87130cfe27b4373809902ba1e7c0158cc7044a161c3f583dd06d617c4255913281f71c4c07d467f8eb61c4c3738647005603ee34180fb1fa9191e3898bee8c3f002c5c08b7518322d8a30ac00b16ad181e0058a288af7057c4aa432b90020caa28cc8010ca912ee00589db15fa2dd4091811f056d04b6275812c88d31eac19ac3352a2d119655b8aff1a320c1a21cc2dd202d10063e387d087e700ac00142b38db20acc36b43e782420d6a18fc1c71cfd08ae234824283a351fc65641bf83a20ada056c2d5063e241c75d8c731afe263c4c68c3f037e22bc46d859d0b3602b40be840103ce21bc2bd822b02490f7629a8a15097612b437343898eca431a1c1c687001d0d9e16b812110f254b21a5c025004e0bd2183c30715f900f601e8b82856f11e423981ce854337f4192429d9c661bb43748ca709b60552133c2cd051908ae1c482ee844f14ec1ee84310cfe513a112c713198e1b9c781878483ef0edc19883e710da035c1338fa083bb1e7c708418391c2072a0aec75b0ff61c546a491d9073e302c743414b85b6079a08cc703070625f2001c003167d01461288dfa8007002c5a491a50005007e0c181871df9000e0018ad9003e1e845a6401f96861f045a08b47003e0a74005800315b20d9c5a489c30d5a1abc5838aa30232052c5968739069601440e98abe82971f045a0801f00162d1c0018ad906ce2d245428d710ad625ac02881dd196a074c3a68abe8233002c1b3880f169101464ba882f12d2311400f8367036e0a742888af103ee0dec028401f803e2d2a08ac4f70aee05a200fc2b7168d000e5a38003157e007cadb8b4a803f2d1c0018abf003e0ef40058b4906520d9c0a587ab12ea20bc4b48bc7188a25ac63b8511138606dc3ee8907193201441c681150a7e38146bc815d0e0a0a844ec411580162d241b3851106522d1c0018abf02961eac4b58c7712d231144ba882f003e0ef40db8051071a326448387d71386089c3ff80b901ae249c450860700ea1192028c3ed0f7a0fac3df8f1507e60cc200fc809169a56dc5a5880100162d24194836702961eac4b58c77189a0c1427b8225165a2ed45a1801f0b6e42e43df87bb017e0dcc37882ff06060d441158e42803f11540058b4906520d9c3d58973196225a40858bc7060a007c4e1865503422a1450e81151d2a030c6b190e90232110c30f90c105be00d40fa892b106a1824024820300a1052e40c836680072d1c001814b1695000e0058b4906520d9c4e180030aba2cb411284391685000e1c582d500162d2419483670a221eac68c897d12d617142e18cb5133e29b428c827500061c8a1dac88703b50d9e0058b4910422d0c005836716910c961da879c84e71ca47c5401f803e2d0a0aec29d00162d2459689c3176a15740db87ac803f002c5a485f702ba2d3400f83250d5e09ca2a2c3b504a90c9656c8907131e20a439c427384e62afc404832515460a740058b4902ba2d3400f8b2d0bee2a142548969188a39f457881d3102909ce4048273053a002c5a4815d169a007c59689c306960d9e58d857d0d42466c5a0427380162d244028545169609cc4b48c45064a05745a685f71cfa) (ReplayFast.packedGroup 6 0x1fb42f8866d000a23444c6892d07e6140400288b90e0619b41ba865f07621a1c88982370fc6198c103948710d222ac066873b14e124b62f8865f0d0e00f41d49039115e0aa2037c6150de2201c037892b8b9e1f32037c307058a10141ba865f0366111c33086f10a0208dc331806f115629b40e686770d060602490c6632b290b1630a82c50fda56dc2f2491f86b20d5c090811f0d9a08fc05c87e50bfe0672162c3070366111c33086f1058a321c37142c58cbe0ec411b87e30cc6565445d8501131e0fcc81c803c836706cc3788921123e08dc2c38c87120506ce33086f10c2a248416291010be210143d28e2b036600f4494c3f30cbe0b543cf850d046e141c3318877115613720d9c65f05aa1c0c3368687077a16542a78671075206cc45d82371a862fa40a7873b83b6222426c42c59242197c30a86610de211bc32385f123c2177c01e87c108ae263c45d89290a6a10c4a2789210de211bc2f886150bbe19848f0803d0c8e1f0422b898f115e197c45d89290a6a10c44ca882f131a230c37b86f90cda10147158a39205a02fc3e984050d0e0dcc8ec83ed07d61e0c17a82c502921cea494c5df0ae214341958d3701420c1c6578404924b198c2208fd8924318543788920923f1854378891f12431fb488085e4923f1854139846f219e17c248dc375060d134617f830303de0d4225bcde909a204d409e8dbf0d02189425b85ac89a316bc2da85db0bb236fc24b952700da134448bc2cd178124261b9837526ae1012481c6b10dc508ae14d822a91d7126c4758f3c91ff1b8c358823691f70dcc1c587d30be123de2db852291e3004481c48a18bb62282475c23b23b20da2473c00b0ffd2386358858691ab0b543d0865e919b1be437b80b88e2301744a78710917f002c3fb48bda90204a245bc55901323e2438248b388e216b2451c8d71b7122862ec806c8c430bf417f9581063f0dbca44831e8113022418f80948c3b188430e801291331a8c2c341978b5a065c00148859cee374c9bb85ae8f97161c2cfc6a3046d040e3a887530d96167c090811f02050f9e36683e707291bd635286e28de7236c37984790b351bce46d88dd1ef20b8c1d546c18b6e1f2c60046699912406455645e58cc2191c379818088df198437a864685632cec2f886df1651099e2028ac5230e2b1420288250cd22b042f28885157609cca014263859a3ff43c3826303da099a131c2b104c509ce23782730d8122165669365080a0fcc8708873930220a4437cd7114f117965608ab700fa2b1c33183f30f421c946db8d47156a44046fc85e515761404aca8625152d19a6562882500fa2b1c331840510de2b34a8b87a10cd22ad437887010e0621cc4428aba8203236c60f895d05c20adc0804885880a331ca014873880a0d4c1f985010b761e7c55e855d2182318452a8c5b05c20b7c4b58c4d18ee236c85a83f890df44ac560466987e62b142028acd2a2e1ab455c86690f76260441487ab10de2aec864879f157921be2ac919a8cd32b342db85bb15821f9c55d40a78cd619a462688db1a9e355c2aa8f79014e117a436c50121124382434c2d72a6d12d62fd84b482031e540804627a06e0602193c75d064d17f60d185fc8be7019c9c245898b1217ca00cc5890031006e2c4801a892b162424a44998b1212622d9c5890c4d000e2d980028b5b16b400145af8b5e000a433d315000504f609e800290c7358400145d38ba6000a2ebc5d70005176e2ed8002826b04d4001413b8276000a243c487000517662ec80028c43188400146118c22000a306c60d0005182e30580028ba3174400145cf8b9e000a2e6c5cd0005172e2e5800289231244001461d8c3a000a241c4830005124e24980028917122c001481d8ee205121fcc02507f112d628384b48a5b0d2c296418f877a063a191c3231039081609982048bfb17f469e48558ad63622117c807045d213e4b184468d6f297c11b422788924d02017c02f0b2905362be814c83bb1f1c113402b805607722aac5010d6d1186012846084a70e6c12940298052155222fc02908bd1df6013877c841f0224107413382660602415c82b0d0d21262f390428e3f1c7cab7484592ca191a420d14f0c2920fe5d48614907b536c2f84839a8720c1a41bd2650cc120d69c38236905b2e5c223482597361012410ccc90d0d16c62d880028b6b16d4001431b84220c6a40cc237102f1aa42c34815846e204e35586e290232df45d585f0901f081c140400b80163b3a3ccc00b0f3101be005806e901b002c4f8480980163bea1f7c00b07dd1ea600587a882ff002c0bf40a580160292402c00b1f99200e00589408fff002c50047f9801624ba3fbc00b122d1fce00589d48e87002c3a14041801601023f6c00b27f11fae005945c8fc7002ca7047c580163d123e0c00b27551e9600593ca8f3b002c5c5478380164a523bcc00b1e011d96005925a8ebf002c95e475b801649e239cc00b22c51ca600592468e47002c9a94705801628b21a8c00b06a11b8e0058aae8d0f002c4ed467f80162042330c00b16e90d3e005834e8cbf002c572464780162dea30cc00b101917c60058b808b0f002c58945858016161a286c00b1671123e0058584888f002c593440580162b2a195c00b15210c4600587a4846f002c5b6418180162d8a0a2c00b171904b60f093208203)) (q (ReplayFast.packedGroup 6 0x1e943fb809d077e0f041f1819d0ab63f4402f408d8cc208dc33182c9007a002c2f887010e061fb430a80cf09de12fc2db80330d0e1bc413984470ffe0f9c47e808d0b9a04040aa84050f4a1fdc04e83c1077e0f8c213d075065505562db81f10f461a14959850d081a02fc27f8528811b16dc3ff8447097e02340aa850110f2109c0e982cf0f12137c90444278be200f49b584050f4a33f416d82d90fee02744c18601077e252411587a908f21b721eec5f10e021c0c01e84ef097e023404585b70d0e1bc41ee84470ffe0f9c45687a30a1a109c2c38e63086605541e8959103a61e92219c5b7020211f421983af013a48c43d244278ab61ac441386e328ca040208ac08b02290f9e4c0898f11e10f762e5827306ee15c40b443778b0e14341adc507221217ec4c788ad0fe63412164c615019e13bc37886fa819f033c01e82498f4200ca0d9c4e50849055603580670b11033e0d98281019e040c2f8850d088e16dc01986150cc20b242e6810102aa33f46408405060e07c43f592b32b02418a0aac0330cc217c4164835b0c0618143eb898111fa239c27f86870de21fac831813b00260a3c124819d02aa017c1439133080a033421a435b8be21f5c85183070fd6418c09d8013049205541b988be859313fc34385fb21460b241c7805f10d60c3c4c7898d115a236c2ce859b0d9e237405881251a260caa187c6490ddd0b262fd83d10f7e228c4bd41038cda111c28684ff0b6e1dc401986150cc21a1c3db87a1100e173c6fd8635007a099418385fb076e56dc202837505ae168416485550da224744648356819f06cc22382810a1a13fc2db80330c2a198434387ed030220143d085cf1bf61bf437f803d0bf60b241878307076e1bcc16b82e505c626343f286cd0ea61d440818919123a23f446480cf06b60f9c1ee40cf89fe0de41bb80df0052072c42b85290bfa033a164c879123216742cd811d0d9645641d783b720c60c1a140c7a3006506ce30a85df0bc217743f682730b0e189447f41018b9a1744036409588da137c8a2403b89de00ea037c7910a0a140c2d684710dba0a640dd84b8806701bc30a80330fda44ac2f240338cbe00cc20282d51c5604041f987c10cc200f403781b3088e185434386f10cda02542f885cf225623ec323808508ae1be437b8d7d131e22bc7a68ca10e75025620282d50d0e1c0c38087a5075216542a788af1e9a0a4c066847e806704041f987c10cc200f403781b3088e197c30a86870de208743f685f1006616dc2e685d1226601b40f8830305fa08dc00580bf063a0274164838f0f2a017c4078d7c80671bc430a806f020208743f683f30be21f04330803d0366111c343803309fe143430585af0b5a08dc81c898d18ee06dc02f8281036236fc09e40338de218540378101043a17c423787ed012a00cc05f8303025207c42bc831e812b1984378861500de040410e85f10e0611bc3f683f30f8200f41a981b3088e197c3438373226613d42a184271f7212f404a82370016121c7d8809d027a0b7c2e283710b5e017c64d86d3912a0a3c1214427885a12ac2138003233e04f22a1d13309ea0fcc01e823b06c602542558002812b198425e8237001611c433190a5207100ce378861500de040410e85f10fda0fcc3e08661007a06cc223865f0d0e150c2e284d9006608ec11b800b0cc63ec481c8035131a0fd44a280950dba11c40014095826a22f409e403387e61f0401e865f0d0e0da404a836f008600cc09e83f5006a1b4a2a1c6f10c2a01bc080821d0be211bc3f683f30592150c1b4809506de010c0198579826a04f4036848709ea109c25e45438de218540378101043a08ec08083f30be21f04330803d0366111c32f86870a850b26378861500de040410e85f108de0fcc3f687c10cc200f40d984470cbe1a1c16481f1051a08ec2a1c2370016198c7d89039013a0b7c170898f131a0e3c47e894500be14a436e88ed03be11d423d421d8b9e32ba080c06f0366111c32f86150cc21a1c3788501020217c42a185e50c8e15e401e87c108ae263c47e821d080a32bc2db8dfb0bc607c495980bf086b3254294421d88ae26544178501131a307c4c788bb115e1bdc37c82d52b9228e469388dd1e1e328423088cd01ae0bc40ef887d0efa087407780e70869150e03781010be20c3e8958614859309e41648ca682030c3c01e800b061e06cc22385bb0a0201bc1a98661046e00f4381865f0d0e1f0404e87dd071e263402f886b02010c3e330846f017618543788801046e0c3c39f85750b0e1ac43718c8712521012187c46f0c2a08dc40081b30176197c33086f1061e0b542028c870dc6197c16a84050de21ac42c384dda46213dcac8430f846e198c3cf850d088e16ec280865f0f3221dc45c893b11f222ac26e8405190e1b8c51282030d3a0c3c5fe854289bb137432f46d39f6208da335c5f70b5d168628087110b7a047c33588c512320d7c36985a08cd714047a688790cd61b4436783ab118d0b16462898f123d01be1f783070366111c32f86610d0e0ec416284051c560dd403785e50c8e19b437c86f70e4200f404284571afa263c4578f4d1e861cee149847e8e4319b4183840506ea197c1d884470d0e0fcc28082370cc65654a438869174e22ac06682070e4229b2037c2c51c56101432f8307076206cc223866100de) (ReplayFast.packedGroup 6 0x198432382810f4200f411b80af0b9e1f4c067830723b2383440b40e586e204ec09e801323da085416982b8819f08dc3a086630a1a13fc6e2898d1d6a1aa420280cf0b0d02be37886150066001c2f2846f0be2198432386f90502143427f80910f4200f411b87410cc617ec884898f131a22b446d878b0b0e02bc3e980e5060e3ad420280cf819e417a072d1d9085a13c425e8dbf093102be34385b70bc605547bc8307023a3a92048c007049200f404286610502024432385e508de17c430a82370bde02bc275850d09fe1444378830719e603942db85cf0c6e17ec884898f131a22b446d859b08e2138c21d875f1c790396183866309fe1be434386f10fa632bc8ec8405085a54bc23884830bf6442476e898d05b20b6c46d89450b36168c36e85bd119a21ac44a812500ea090a057c661046e198c0038249007a021414080910a1a13fc323846f0be2179437880af1b8a263475a8405289e033e2168802815f198411b8663000e092401e82810a1a13fc32386f70df211bc2f886150d0e16dc2e785fb0de64eea054c5b72176173a048c0070ec902364848090800f00cc3d18006807701e433184c9098a32b436e829903760dec1db820b067a08841f540078de21854019808d019e08dc003803b088e09cc2c380a9007a200430d87631b22240a054c50d046e09cc2c384410bee43fc2f886610016388c4c788ad0d621b8c6888de904f236b43f98307104e1544306813d01ca1fac83584108077092401e850d0de21854019808d019e43fc2f880070bee198433682370d0e1f5c0058e23131e26344568c770f1606dc2c384d909ee02bc054863b0aea1e3c01d9582815f24543b886c68153143411b8e23131e22b43c5858709ee19b4182868706b602bc21d8fe30abe02a2057c21b1c46263c456878b2412161a054ce23131a31dc0db805f10b6263c456878b09fe3b742a98223015e0f0407a40078cc21bc430a8033011a033c87f8237060a06ac400803d00160a0c37180a3000e111a051c27311c1001e371823711c217c401e86e306b60c1c28687010e0619b411b86630d0e1bc422a84f7015210ec2218445091a0f9c206842311fa1f140fe9039131a31dc0db84d910ae001c0f382db0146479c202400789fe06c400382d9059216ec84a41fd860e00f42f887010e061a1c1df83c1002206744bd805f188a0f4488481b1059102a634382370be21c0c380850d007a101c27f8663195a08040fe837707ce1f1411183c101520f721bbc03d0d0e17c43818701080e32b40fe84ff0c060ddc76e80af07ba088a203c93f127a264466783e687bb00f41e083bf09fe17c438186630d0e0f4402f884d033a077c1c58ccf0c0623a423a898d1b3e146c42943d1807a0f042f885c5071e06dc1e887f71306180c4a485ad04564ffa054c4ff0e021c0c00480af01520ddc1f3819d11fa237c02f841d0b8a14a21bbcccf0c063a4a111c7010e0640e44c7898d132a23f449e8c77105e32b40db8221044607f402f8f4107d621343dc80a9000214a21adc50d046e198c343837b076e37144c7898d132a24f463b882f0d62161c13984470f8a06dc17282e300be077c2218cad0442088c1f54283807a17c4378828304e6111c1ad8279060d0d6e28681d30f4a10dc2d68de91b7e0b22141c5f104f20c1c28685f11bd2321c3d282831b5a36fc22384370b590a0e2c3850d06b60b2213ccdc5131a0014643840483571bc430a8033011a033c87f85f104f20a0c18381ab0f4200f2165c333065506ae11b87d7001637144c68005080a4d5c37186b10b0e13dc2ba86552b22086403381aa850709e428690ff0be208dc3d0803d00160a0c286858708820b2c3fc848f2886193c27787eb06d50a0e01e800b04e613dc2ba84470caa1e3c10c82ab288606ac009806709b656442d881d30f4a10da13cc50d21fe08dc13c87a1007a002c14184410b0e13dc2ba865504324832141c30706e614342f882cb088e10dc2d685af02c20ddc141806d075a321c2bf428380d60a0c731849686ef121c203893500d90b2e28682731b5a161c35886e31bd20b242fd910913261fcc4548e3a859304f42d74279a1fe0d4c1d38237190e1b8c4708263990e1372081c7f3104d033e04686150de21fb440387d5019e00ec277808b100e483432a40cf830208dc37886150fda201c06780330f421dbc2ba8898819f18543f68181046e1bc440386a50d461b8c2c382cb1c85023630a808d1bf6201c06784ef0de218e43788615019e023411b866102060b2401e85cf0b6e37ec2ef8447001609e42fd850d100e0454895858711320604131890284f3198c132868702aa44ac18341558a020edc3f2898d11b6155437941038cc208dc33182c9007a002c30a808d0b9e177c2238dfb04ca201c06785b70de217dc269861304f20a0c08181810dfa05544c687e5075e0edc1b4830682ab140434388db0de63de4183811d06dd023630a80cf0de2023431b803a811b0b243f6803d019e00cc30a8661046e002c1ee8645011a05542e587a306ed055630a86610066033c16487ed046e00f400583dd0c8a02342c385f10e021c0c25f8687088e0f9c456815508661e8c28644338bf61e2a0aac6870cc2033c25f82c9007a17c43818701046e111c1f388fd0b6e002c3ff87ed006618542e6810102aa17c401e8687080a))))) (q (q (q (ReplayFast.packedGroup 6 0x2af456b8b3515de0c8ca4d8a391e1e0dd40e280e70526079a019c5df020a1fc43e0803d091a342c2b882131f8214d46c78f81086200cc2478e3f0e3611dc227448f880a0cac318865e80670414202837306ea00cc183448d820a101432f82d50c8e0cac2ef87f30a1a028407688b911761ebc461898f08ae19846c78e3f0e360dcc10f89dd060d11de13e86ed19e21252200c521162d00ce2ef85710a6a10c47c08ea50086522401942b582d60584231853a84a716bc231921a843f177c8ec83b918163b9c80080028427177c685860b1f8216ba0f2c65f007a0cac18382b50a1907769a78b5a820b077408291ef20be179c1098144820b094c0f281dd20be041442486070736123410f87ab12d23114424840084a707940ee905f020a212421585e704260e6c246821f0a76065c24586070f56094c9a78b670d421ec2129c969188a2d4c96d8b5a820b04143d181e50e0a077482f839b091a087c2c282530f5625a4622840189762d6a129c5e704a6123c29b43d796fe0edc57d43a38e460edc4c443a187d601fc1f642d19506003c54a407f834601fa15ecb7f001e2cda082c1dd0736417c246821f03ca0af4424860702090af624681dd20be179c109926884a7126429b41e583ba094cadb81e484a70e8c1d0814c83cb077482f85e70426363a0eec1dd0f8e177c15e41dd83ba1f4c38a8e3f02890776129847703ba0b4420083d71bfa130c3d181e4820b1eac4b48bc702090f5e0ee847707ae130e23b81dd05a21004246831113ea0bfa231c0031cee16ba168c5df0afa14da0eec1dd08c50af65f6848c840b4bdc5a941dd83ba0b4423b90cf0289077624681dd08020af41028dfd2a122f4a15ec0db091a0af45c444bba69e12ea102c1dd0c0e1234a2a81dd040912e626984c2857b32cc3e9420592d2311456d8b5316b6348c5a841dd88ee177c2be8545219e0774adb84b92779077623b80db029a0af423b85df0afa12340ee8499249a136c4c788bb18ea128428385fb0d66081224cc197110a14d20eec5df195e0774895814488ef11dc2ef87c7172612320f2c30303ca0c0c0f5880c88ef11dc8f7849889bf4bd435c935e89bb363c688866889b7136c59a8b371b9a2bba26dc5fb001e39f497790e315f511de23b87d32b6e07746c744a189422bea269c5fb1aa5130e59a8ad7166e0ef422b41dd89fa077225dc00f165d11de23b87d30fa219fc65980db0b0a14da23bc46305a211dc6c740b381662d9a231c48d17da100620084630cfd084e82f839b0e5e10c4109853a897307849a64475903601b2129c25308e912661298d8e891f122c0cb448d891a1e74adb861484a71f1c6d281dd04a6036c63d944f0fa610c4109448d88c6191c30a90cf103111de68580db18f625ba231c7250f8e513c0ee87d300d201ac17d8e8e843f05b410f94351a220cf61a080d2843f05b418e832b067a1b8c231821f20be01b406d82fe843f01a40b6832b067a1b8c231847702da087c195833d0dc6546c0f7935701b63a3482f447f8dc60cf41954477829a185223ad1ef0289118e1d09508843f1f2c0c04187830e087a03fc1a500fd0ee61dc8fc1000616bc255921a877314dc29d863b095616b210bc3b9042d11462288b0c88bb1cdc227c06d1bfa14dc0b587d2869b1b2400386870dae130c36c4241847e201c07d834d0bee50fa0aac3b70fca05544c6823d128a25e211fc2370e96198c2e785df088e14046fd82650b6e1b240038687089e21e446289470dae25e423c912b060e0edc0aa82410c0208fa227cdfb0e5a201c8958dfb060e0b5c20283a10f9d10d659b86bf1609101ea3d835915dd0f7677a814485171f343e8828b0b5a16bc605951087a312442d6423f860e198400386d9047e1b5c34382b308ee12ec1bc900b0f510dde24586ec86bf230c78785bf0a1e164c06f81e704820d7a1adc5bb0f650ce609a83211d1204f2190c4930dcd0bc6002917085a70ce481d81e685734ca400986110b590a9e24885f304410a662fb85ac85030a0437342838dce36c4140c48b00d909e66d68de905910926492823684873c8411b422380da04d42d7422182020856248860d0b59080624585ac83fb04d400141b18d561a9c37141ab8b961f9a067c0cf219e18540d580cf054e312c2178685039a577c5ce80bf18ba433c41286070f5625ac4b48cb5188a0bc416a8adb0f4206c419b41ab885e2e74a85842f173a0632067c0cf0fce20fa0c6c2cb0809033e8cd8b9f031a317421785590afa18540d5869503fa033c3d541fd866e25a462281b18f4e4e6a067c825019e2d420d5c5b70c2a1bc422e8468831b0fcc62e8811031a06ac0fe81b10a0e47920fecc5d16d211245b587ab12d62d4463b8e1b0fcd06c60d5818d18ba099c0d887a1236506c616a93cd12ba1a9c4b589e90f5506ae62e826710220fcc3308007046e191c195850d0cc6141c3d0865f05aa03b44ae88791f1a241423185b71d421f9c45b418d84ce16a419583210f42571a067c33b0a1502be3d08ae6806700dc22784fb002606342ab40078c2a001c2f2846f0be200cc22382370c8e433c40b40918886077a019c6f10c2a00cc00385e508de17c433086470df20a0428680910f4200f411b87410cc61a1c05787eb060e033c2db85cf0bf60552067c0cf0fa502be37886150066001c2f2846f0be2) (q (ReplayFast.packedGroup 6 0x111c27f865f0f8200f4343814506a6007438d83b900a2003c2fd8237080a263c4ca8ebb015a31cc333866505aa22bc41780f10b7a16e486d81ce803b197c3e08033088e191c01e8687028a198422b898f115a0284202801d0bf63a5419540a188ae265441784ff131a307c4c788bb115e0b546d58d27147202842848879194203c40ef824f0cc621ec4498151034e35dc1064045828a00cc02282bd02ce2cac59e8ae9219225ac65a8b0106c23d843118ace82cf00cc15f82bd1eba05140228e991cea1cfc2fb81670e361ba42e783a304fa0a040e38f60857b0af463343f18e36430c6fd86810d1a38fa15ec045028a0ee41a982a108aa00cc5cb82bd0013477428090c90bf61a9c4b589690dbe236c6228eeb1a0e1f7c6808008857b2cdc9c9807780ee0af2022c033008a3d741f889e316f22cac5bf8f5f167a2ba458090c905ba25ac4b489750d4e142460f8bc7105e119c6f78d3701e2079c0fa887f111e05443f443f180660afc9728e98857f263c414821d8ebe1eaa022cc67028a00cc972882d0386011400e84b9131e20a43d586a710890116972882d03861a9c02241c396664e4403b87dc808b2dcc5928b37247a2dac2ae90c911d2011200ec5cf0736070c10e836b291239143978c9b0086007424b85b0845f069c04d408187e202041f64151857e522c0a894be837b111c28684ff0ebe08ba0afc48b097902f60de820a8013057c00480bc889f3244864441580ee3712187c0b9082a17ec187401f8826157416d814b0052071400f90b680a30e6c6578051053910d61948dee881f336400944078c22004a140c71b06420a04200c8630b5d0ff6280841920390f761948ade81e718140798cee85032f1414043b98e360a9c2e783a30572122c8ec430d861a39041d2c57b0eb10e8e2e787d286ff25143cc8e7908e20ce21a7c5bd1b010ce630585cf0b590c8e207814a85431fc43b2423598f61f2409a836a808b25a46228d0713ae2b245e3896b15c63a0c16a8323183e03c42848044845f25b419541c3846a08720aed4812b023912082c8b902ba13e2019c0330541029645c873f118647aa019c105045e00cc21781c3014a08bc082803303860cce19980cf0dc10cce0678ec68387351c6db87251bfa0a1c7c54105845e04143928cc70065052e16c814a806700cc4204105820a00cc11783370cfe0ccc7768731019e20940e185a526b50cce0198b550d7e2c22159c687000e19843a082b285a30484adf42a180661852124c07d028908be019861500662fb2004c00907fa0d1a10fc4890dcd0796245800303230ce409d8d3e806700cc3d0822f0322079410f87252201090e3d58969188a4d742fd8aef166654fc6e241e5900e177c2be81e4843f04140c8912b13fe177c121803d080a1434183880505ae0dd41db821f229614ec801824884871fcc0828191066a090c8018249016604143d58969188a25ac4618191225627fc07f82a109be1f7a150c5fb15de3d441ba83b7290e166420340ff957a17ec07f4249a256177c08280031d6e44040b0872d0749090e0c885df0a76177c75b8dd1220106460c8822f8f4600ca0c8c1910afa466c0a2421f880a02fc1958fc106660bbc4558c45001e19ac3ef41918eca064410f8401020a1fcc2348969188a08bc40587d902cd087e08287f308d225a46228c671b1e087c2ef81911dda04141dc8e3f101617dc2d781610fdd087e3f98191020a1c8c12483a3281906460198d8f0bbe041410f82430e3638fc1ce91d9073e10c44bb81910a75090e3f982430493263c4148ccd1b8d090e39192e5221210d210fc7310bbe087c71f87d304a608d609a8c7a845f44243ee819f876e2bba0c8c4b10bbe1934325863b0fa60e7c8ec8fc10a62310466c952f090a004c1e7819e82cf0af4055c00f23b900ce2ef803322c243bc3fe879f015632cc0b381910afa41ea0c8c0330f3e02ac4ff8105032208bc32f419180661e7c055912b020a177c6a38e2b0fe61eac4b48bc713c2057635080e8815700cc0c880330bbe43bc8b083f3020a38ac055865f0a1a141c11a871b17b208dc18383b102b908d6082822f8a1a161c3f9832b01da0fcc330850704ce0b5412440ab8bbe00cc87780ab0e360512055c1050066099c2ef90ef22c20dcc3fe8e2b069e1fcc3d58969178e363c63d872f23ae059c82080d90ca61e6c1d8830b03f21fcc05581cd009a08d43344213a0061bb20a1c60b200a16b2033c72b028500ce2ef80330afa019c40381e589ee415c32c81671d6d019e019857d020a38ac2ef81e50cbe1f0401e832b0c8e1014117850d1a163f041098067060e0dd4614824284273bd44248213281a55ac7a3422f880a0b54195857d0bbe34b445c88bb196a263c22b8661205a02fc033891b05dd079601985df07ba0792109d1d908ba41c43e941e580660794109842f014b1c6c0524213820a084c4b48bc703ca00cc2be85df045e128435989e0845f14dc033cfc100ce05ac1ce8a590541019e8468bcb00ce0a820f2c0330afa04140f2919b042625a462284b92499084e1bf945483cb177c29a902d1f82118a019c5df020a00cc4ff8807225608bc3f982130cbe00f419584050a1a07940768cf7051508be2b8822e84271fcc7ae8105208238ac3d5896b12d232d46228bc7266e3bcc3ef8c990bee0a2c00782d10c02) (ReplayFast.packedGroup 6 0x34741688cfb10d20d5c5fd823d076a217201cc00900a202cc00e8f5d006600e456a8ae115be14043319039131e21e4adb90408073002401c806f0e4a0144059801d1eba201c019801920820384078850121a603fc6be8e99131e22bc43c868f0d061dac57b40ff8e7e15d40fd40f193762c8c5768b21157654e496183751e5230a46be898f1a86047c0908123040e0b4c17c40e192d625a465a8c451d321a0ca198f07228100e601c800900a202cc00e8033003241047158ed51eba14fc03b884f1ae214048bc8cd511ba21dc63983751172263445585ff0c020bbc74c80c504b502ce40385cf0157182c14540779eba25ac4b48c4525863a6428094dd28650146004880700a21c5403b809398721f346fd808f850e18b203bc00900a256dc7158033043a007417b80092b6e25ac65a80331c56410499b8f5d12d2311464c806701fe003c58c8ad7166614040494067900e173c0304051801201bc895803300a22cac59e8ae916f22dc4331806680df56dc7154051801201448958f5d0e4a201c03784f70aea1e3c39f821905760aac74c8013131e26542708829105e1eac2ac80e11a2901be004912b1eba00cc08987ab12d625a465a88c3188a4b0c3ef8e99286656dc121806f22810146028957c80cf4ad458040518012014427b880700660064715807712d2019c62285cf003a4d742fb808e80ef213c03b90c90559019e7158969188a4e9c03385fb0bfe26fc58c8ad7166614041de809280ef01dc427408f8caa0216a2185ae80ff04ec30885ae80ef432409f81c280a302cc01980191c56044c3d58969188a25ac4618cb5274e014496187dd003a4504a19824300df0dd413f4051a1ee4e4200ed12b00110066adb800980121e8c00c8647007a00240a280330f82197c11b8745003a101471582d50d561b8c028871b0fba3d8403f898f039a0dcc72c4051800e198422b837f131900760a2801d0e3601441b0401d803208dc3e08647007a0a840048577028a00cc003866108ae26341bf86ab07de0074371401980321e8c0044019803201dc4d48077003241040a2806f0e3600cc03f8373010a1a9c046cb2117ca2b12042cb25193e2b2203bc14500320d84037c0191eba00cc0b68c6725ca1f744c788290f5601a6416856b1abe211200cc009028a0a84037871b00a20fc46f580190f460e2200cc0690772006471f8e471bf500668ec839f085a269c00c938a80df00243d182a1001215dc0a2806f1c560074512406f98ce01bc9728077006620b43538ac527221f744c78829139901fe3e98dbd0d0501be972807706a6002401989d716e62c949c98ae316d62b2433187dd05aa263c4c689951afa22bc43c8945105e436c28085cf0c1601ba03bc2a1001215dc0a2894b003b0e6c01981ef09a25604646836f2912010c64d808f0392004c11981990aae116c8f68e450d1100260a282a1006600740048077010a01fc01e8647088e0c1c11b83b70e8a1f744c788af06c21ca4202808d065501fe1508145003a01fc0044085806601fc01e84470a1a1984042830709fe37144c680ab080a08dc072c6631d6902ae006847e80ff0cd4a1a800daa3607bc9ab816b2b4a31ec0064077801200740a280770c8e08dc0c690a9102501de004801d028a0cd48549434801300740a282a10066002401e8647088e143427f8077060e0edc03f82370e8a37144c7898d132a22bc41780ab06c210141ba82d706fa368475a8f2921b6048c03840ab8e360c1c2e783a3015a0dcc82f81c7080901fe01e8307076e00cc223850d09fe191c34380070cc2021422b898f131a26544a2882f046e198c4bc86ab1d6a1f14371840506aa4d5c1f583ed0ebe0cac82f88e9093601fa03bc0090c8e0514150807700d2205203bc35300660024223850d09fe191c01e8687003a05141508455000e198404285ef046e01dc2fd91090d563b744c689910dc6236c4a289572152155473c8979048e101423c81c105b6077c12788f5113a139c613877680ef19840198647046e001c28684470cda03944c7898d11fa251473c86ab0dc642a4202875f09fe11544748c251c620caa004c00918cd01a638d8e0d0d7900260198069001201dc7d6895b12d23114055880b0bf6067a03bcb25166e0f5c03b400980d20514004871b054200cc2e783a3015a0dcc82f80f102a2256c4b58969196a230c622880b02be059a0e3cf631b41059e4ad8969188a37142d2415f8e8a1f647b7827f15ed05460198fac81e32c9459b8afb07ae2b2486480a182ea25ac3ef8dc5196a230c13f4069828a0024150803307720fc439f80a1105a256c4b48c4522121f741d789511c8e2f3403486bc81432c9459b8c47219100260048033172e02848ee800900662e5c05090c912d23114a0686a726b1028659b83d7281e4322004c2a1008a0284078845506a60022078c2a1028a007402280a10bde256c4b48c4501cb173c31a939b281a17dc1d7823507460e748ec84f1085a12f42438483059245bc07240a1966e43244b48c45014217ec9cd40a1828a18d4150940d075e08d41d18e0d23b10116019882c803b05b40198045007a191c223850d0f82197c00e830707de028433080f10bf6426c19540f1828a1c6c01984470542173c1d18373015a417c2028bdf065502b6278842d02bd028622b898f117634dc195401d8066))) (q (q (ReplayFast.packedGroup 6 0x4b040b1831e812700cc7304067803a2d3c607801dab6e0512004c0090c2a0024019809900122d6c04980330012007438a806701662fb419a87ab12d6313458e850117fe024c4b48c45003a1c5400485b71c7e059c3ed87df0e7e077484c8e4f23b1059e004806702ce17ec3d18b2e82cf002430a800916b602cc0498067003a1b243b880090066026471587ab12d625a458e8501178e31147158adb15820ef416a8a390fba237434c80e08167002430a801d012602cc40f80091dad019e049801d001200cc059816702d60d840338fc7033d019e3d1816b0e2a37a46b68f610d023db484f81ed0846189424885db10c61f4c0338453025618a20cfc01d0126059c0b5819e82cf024c059801d0e2a0024019816706c2071c2028e2b007a197c1838375108e37a46b68f610d023db40e681ed084618946d088631156019c622841e838f00cc00e80930e2a02cc0b383610012067c7e38f611bd207b46b6868108463db4312886300ce17dc7ae8b5b0ee239f40ba8ac0833f00245794167803a024c38a819f0126007438a8191038e059c9248c9a82cf47641b6825102ce1f4a0e3c71503224764197806682d71c540c8816b033f17640f2416b99b247641b5836f079e0944009806d0922176c0fe406780ce16bc0b3c5db00d9024e04980090c29024e0048033013200240498b5a82a335c454a40938066002458e897f0012024c4b48c450409024e0b5815102ce024c059800916a62f8c5a8819f131e20a43d586af066a42a4552419f8cc600244e3850120721e4c81f86c3075e07140e5819f066a2b043d5896b189a25144ae80ab11d6052c06b84790dae09ac36e419f801242a46d7419780662c720b3c00900660264004816716a5024e0048033013200245a980930cc600245a84093812605ae0048b5a8127059c3d180b3003a002404983350f5625a462292f70f5625a462280ff0bee2d440b58dae8127059c0598151033e007400492f7131e20a46b887ab012613fc5414093863a23f404988790d8250d4392951b1ad622140cb419f82a200740598725006642a465785b70bb61764036943503e21eac6f2825712d625a405f83af189a311485c91da82cf00240b38b5a82d71c9425b41678012055656d8b510652315c69141518066002458e40b3801202cc30a4115996a31346c180cb1a3503fe7648b5281a7348c56e40b380122fb2049d00721f62282033c5d90401018641589aa80a320844df40398f821f7200ec009107d00661cd87ce801300cc0048039003200f422380510126060400e87a32b6e101418382d7076e08dc32d8715100e14343e284ff131e3ad448280b300cd014600c803d0cc2002411f8033088e201c00e8307046e002c02880610bee17ec286943f0b0e1a8c7cc818080c314043308663076e001c343815522b21f942de82e305ca26344a2834c80a3198411b8663001608fc00395b7080a0b5c1ba8051067211c436b832b186a251a028c2d7046e198c1db850d0f8a13fc462894722b23eec36b85f7023a11c42d8401980320144004809305ed0146004801900a201842b5809301a5018600480192256014404995b70d921dc45cc896b12d225d465a88c3188a20bc033879301ca1b0c81f81cb112e01841db917901530b5c1ba8f1b1a3901862808c4d2b6e201c57a8ab700c2412c1fe80a881cb4d6457b8ac507b21f7414b947c80a3024c0198962803300cc0288b2b0012201c0728725125614048958b0116f2006407c8acf06ea2dc4331887711563faa072d57d00a3002440380510e4a24ac895803302ce0064280816b0aba159c2b580ff02a229f41db8dc5131a2654417819f01ca13dc2ba878f04320aac00980370229039655c80e5106d067e5628b0d28fa13dc15d878e82a30544a3d8b3328362cd20b5c16b08d225a44ba8c45105e4d742fb819f076e371439f914129a61e1a0cfcaf70d5a2bac27b85750aee08640b4416b82a2263c414846882cf0024028912b0e4a201c0198aed164254e41db942b132a20bcadb8abb28fa0aec0afc6ad1c862c0a028c01d00a200cc00c896322f2057c2b580d282bf140476a8b9912d63ad466a4151a6ba17ec59a8aef25e22cca09fcb312a764422055c5010b7a56e2054c5b71bf602a4291826508261182028c009100e173c055801d001256dc3b8803300a204fc5cc855d0c5d04fe00488070b9e25a4622935d0bee0a2a028caed157654e41db8175285500e60048039007a1f0402880930cbe56dc20282d51c561c543648033088e201c0c082370cb644ac183837500ce140432188790f2e17b421c8a4d06ce22a4462898f116a08243c183570166368409180f707fe226c43040b38bf610cc3f285870e7e15d2028c039007a00244038661047e3e5c01c86610cbe00cc223803d0012201411b801d060e0fbc028850d01661e644c6824080a30c1c32f84ff2b120caa01cc0090072024c028957c81271c54403809280a3002402880b3007256dc71587150d92201c3b8803322563d74820813f01e22b7456a83fb15bd04fe71588cf12d2213c869917919aa51f415d8e4308a103c66228bc701c23ef474c40e1988a2f1c3c9806f87920f6201cc0510a7e0024019801d1eba02cc01c8b2b15d22de45808b710652140416e89210cc621dc3cb8ba7087222ac464820722ea19b4adb8acf06ea) (ReplayFast.packedGroup 6 0xcac06587a50f7a260447e81670a51008e33b80090f2a111c2f8875f0656059c065874d18a214a2010c001030208dc44c80010302111c2028021046e196c06c800911aa0fcc28085f11f6a437a010c001080a0b2c0048001030208dc32d8447080a17c401080230e1a0e440eb82ed116222ac457893910ee260433e85170f85008e01080010302002411b86a5088e10142f880230f4a03640b390d0804700242f8816f007a115411b865b0d0e14343e284ff11d2263c46e887710ca241449d88f90c66014c06b802303961d5c32487dd053e1a7419585491e95008600480010302111c20285f100420e440eb904d130222bc06c82f480430024000840505b60b643ca8181088e17c4343811500521e94010832a822b0b643ca8059013e1714066811502d505be1c985c5019a434208ac3930b8a0454292416b997e0f6a0b3c5b70b76021208ac90111fa22d44c082f50cf61f0a000c963001200041f9807d1daa04545b280bb06b6057e3d08bb6822b00041f98267027616ec3508d1901df15ac5454001800249a200fc1351c920642000c0ef293e00048bc80ef16ba00245b28a890472032c4b58c4d21be02142db8d18800345e40778b6717a611545ae80091662157427f8b65151208e419d885512d625a46bc8c4d18ee32d40858e31003e19943338000803f00245b2800515ea2a245988c4d1c62157419d84ff0196316c2dd85b7196a35e46a588dd15ba0b6416d845f07ea30ac2fb82c9003e12bc0e6874c810b182c2bb84f7010a1942000ccc3000103be8bc80ef0f4604ec3508a8b16e2273c56f80cb0a9d03be3af813b0d422a2c599833b095213fc4b58c4d18ee0454718904d01dd04ee004931082471eac4b4810b188a18cc3d641058f560184175896a803f1d7c19a87ab12d631dc08280090ebe0cd43d5896b18ee04844b98cb1251225d441789690216311465a8c4d16762ddc3158a93258e53dc98d8eeb11ba032c82590ab0832007c18783bf216d04860048b65020b02ec5dd40ef90aa0b6416d802881cf2d444ae8b528003000422f40b58c3a02a61e885af0276004a049c5ad0b5e3ecc96c408f9666141c113404585ba140409180e7018602d2019c1c50396079c06b85b91ee9007655d84ff157900662808e4a801b17ec5824009806600240068093003a00643fd8db71a8e1c940b7808f225601146f184471c86161c2ad8dda811f002400e80330f3e3aba022c093001200646db8d4702de1c943fd801d001a00cc8958de31c861e7c089401980121e8400e80330132024c00487fd1b1a023c00c865f008a0c1c1d88237001200cc223800d1c56007413383f30cc2198c3cf80ee8033002400e80330f3e0062022c09300121ff431a401d8012003413380450152007432f82d507e601f433080931a8e16dc6db83730e4a00cc2238105046d02a600e80a881b3032c19540ab81ae046c10b81cb11160c2c0ff81da8153011404980090c2a1ff46c6808f008a197c00486150ffa024c31a8307076236341b983f3001a099c16a8e2b0c8e00cc22385010cc208dc331887510d20d9c4a480cd0565011600e8093001201146a385b70e4a36dc03e83f30152140405580d902422b6c5708dfb0cc60a1c64a95688243011406c80a90156024c0048d470b6e36dc1b9872500fa1fec006826707e61ab4357810516a62c3c5558dfb09ee11f2082c5010cc655a43cb840d116a33d434440d98012003413382d5208244ac56d40ab8012024c0228db71a8e05bc5a88dfb050e308a054c093001201146db8d4702de1c943fd800d00662c7459086351bc6057a022c0090f4220fc0548044811f1c6c877808f1b3102a600483f30a02024c3fe8d8d06e618d4006904104ce0cd43d590bf12d6313465a88dd01560bb417781b9039a031408280a90e363ebc877840d11ed02a6006800904ce0cd43d5896b00c2024c3fe8d8d06e60fcc31a904101b2340c0544105812600243fe8d8d06e6003431a904104ce0cd43d5896b196a0bb40dc806107e61b2433180d915be0ec4054c8c306b204841ab8cb50f5625d441783ed07d6069c148887b112a077c78780a88127024c30a8bed012700243d0800904920024049879f00661d7a077c3750cbe0b5428086870a1a10e443485410a3a07ca049c00907e6024c3308805000e0034133865f05aa38ac01984470a02060434382370f3221dc4538875117223e445588d912921d2405583fd048e041405c80d7065a067410b817d01de061418585a3040e0ada082c1d7070e29b2049c0090f42024a00cc019172d024e004824900121e7c76a800d0012099c3eb80331ebe0514895904111ba0412033c3510c4100360068615001256dc6d28144803315748ef400d801a1e7c004400d801a00240198eaf2b6e36945c3855d23450036004801900ce36945a88daf00123694006884080cf0064049806706c1024ea2a806700120fcc0498501003236944b580b396a62b6c5a88c3b15e5019e00483f301261404033801907362e4462d80bf09a1024e00480191b4a065a033c009003236942db8d47107d00660048249003200763d08008803300745a7800900ce1fec00c83f30066024c5918ae115f2059c28082dd2b3e25aa049c01d012600245798167016625aa0b3c7ab0d420f72059c3f30a02197426088dc8033401c1cd80191966)) (q (ReplayFast.packedGroup 6 0x32b436e81bb041507760dc8b1d158234642dd87ab12d2042c4b58cb518ee17142e185b7071625f44e380970cda1dc4364801f064e1dec66c81dd198609d40548b2f1f46430466285f70a960b6418941dd99b202d40098227079e0daa029c21b16a22b0458e81b9138e077457994790a8e001433880c511a225ac136807100a61eaa152c1cf000a2bb2150cc4d0b7641d4175419b8336185214fc2030b29066e0cd8ed685032b1c9cb85aa84d71b14554424f8d5e2a5a0eac6af0275066e5608841033628643d5896b012e06e463b8bbb0de2331a0dfc0c7038d066e04b8205108210bc2b98ef507ca1cd434a8f8b00da0cfc1169572818f1ab40cb40c1853e2b4a04bc05903fa1e9404b807d049e198420288d5054220041f981810d0e000411b86a50dc61a8c2c384f70afa379c30d864f1db616dc13282cd0f1a1cfc19587c31fda26044c180c1018e22bc4a482ed037e307204bc059046e00f4202818103fa1a1c04b865f05aa1f042ca86710d2619dc52287dc812f0a840008059030208dc35185870afa1a9401e840503fa07543d2819b000e1984005828b1776306c4c0897b130e24dc4578c45105e025c77f87db2072131411582d90895066e0fe87a5080a00f4371857d03aa0c1c11b865b0ee21a1c3d182970a1a141c2fd826b0656066c5dd8e37130225ec4c383bf078224dc45788ad209e31144178583012e472c44f8313052a154c0848e3c83ab1dc40fe868707020752135c307007a07f42db91af0f7e09ac38c8251130225ec39f87550eae1bac43c8c4511ae11c416d83470fbd066e27b82970de20a9404583cf03360a0429e84210856125489b8137826e1042152c4f70de234fc4f68789059a0c9214bc5cb03af01fc00f8215081d075616b8005076e23444c687df1e821f743388eff099a0a5c0ea81d70f690a8e30087de8543016430a429f800a22e4178869314e9002600482b085330024673429180124bea145c0090c3d0a1e004846485030024617427f80121d9a13ec0090ffd09ae00487f684b70024963425780121ada127c0090fd9092600494f68487002441e4241801250da11fc0091e6d08e60048778846b002498d423380124bca113c0091ccd086600489de841b00245bb4205801218620ffc00915cd07f600485f083e7002456641e580122a4a0e7c009165107260048b7c838f00245b741b980122d620cfc0091709065e0048b148323002459d415f80120e9a09fc009075904ee0048ab08243002457f40d18e1a208a02cc145001201645618b6501a20fcc03e815f1daa02ec5dd898110f2141c3cf8b3081a3002402c8b5d15862d940008b6701a204ec0c8953b1daa2d7c05d8121130625ec4a48c450dae04fc71184710b960a620c8c059027606444b5809a83230024364805902762cc45b28b670ee22d7456189cb0002144402b809b82661eaa02bcc7719fa2eec253800511b632d44b4897510523114085882f0b56333c68386c30396067447788f3121621ec3878057013609d42e381a714d215941ef413b801201645b2925f16ce2d7456189cb0a7e04eca9d8ed516be02ec090898312f6261c4a48c45105e1b5c3618e231dfe13140e283e308f2165c0a588768277002402c8b6516ce2d7456189cb027626343d18add077a32942ca418d8a8e043490a413b80121b2402c877115862d944e58c77196a33f45dd84a70f462b743138a7102ae09d43bd40d1969e016602c8bb880df174c38b81e480b3016413386a1028a00245b7807d01760e2c4be879f089101660a286a1027600045b880d112d61eac93480590b960214224405982762dc4068896b0d722344562838b131a3bfc3d588b90ee22f4c10d80010892016436487a315be4e4416a806e80b315641c5851101762da402c8bba81a32b141c589cf0002144463b80051a5e41345dd8cfd15ee2da4378870b0b6e034412f807f028e34fc14140d1958a31dc5dd8cb5139e1dc4000851101a22ccc33b87a314e22b7a068cc77209a2eec3858c7f025e216465a838b222e34bc28388dd05b619dc17a80d10aca12a40a48968830f0b5c62140af801225ac46e82d5015d05f62fd888282eb2b6c1de83a8824f31141de89070fba32640c2854104b5016e00489df15fe4bcc16b837502ea371473e8c99024e51f477f83ed052e133444f82c700ae016c86d8f9503ed05c61de82a882d71ba44e98787054a0b3a08ac1710c7a16ba02cc059130224dc457809680b32eec4bd8c450f260e2c4c088af0696261c41788d71306252432e80d910f6227c08a829500b211cc0d38c1d0db604343a9875114a23fc4163822b1e8105260858c450a0e17ec88481890c6619241d24021821631142b085070042061c007409784ca075c85591af20b202fc04b867c822b227c48780b9052a17040d281490ade141c2fd859c81b31e4c377839519d900866228021072a4422010c10b188a1584283800f221218cc21f82a3074900060a2802100021852010c001169e2ee4000c02100020632011c0090be22eb433e40218002060411b8899004200040c082370cb6111c0118009080a17c43d2805305de4344455851310ed014e28e85152245008e00480210002111c20281810be21a1c16d80230826106428f86750cf21e943de8cc10c81008e0008181004210143ca80230012111c20285f10ebe) (ReplayFast.packedGroup 6 0x14c039896b23f62a52039c19f159e31dc67e804982ce214200bc05b008e014c00b89ab157607cc5628049157a00742ae90c912d625a44ba8c4d18ee3114085882f216a18cc36187ad04ca0e34080897d0e063c5456381d70e55012600b8ac5008e2aec02d8053012e0a0c7628ac710de198c29f81f3135625ac4b8896918ee251449f8c45036e1b0c3ee87db1a460f041f186af098a132436b86dd195a13640dd82f2802f011c04b804900e6005c4e781c716d22c84599838b00a335e42ae90c912fa25ac4b488290e0631dc77580110b55005e00b8219039e064412d8243041a4324474866312e225a46a590c1127e311416c82db0d86341c189807b0d5e32b444980bc802f19b43b880a9043a0e2c4b5897112d225d44148c4d18ee32d44a2893f188a20bc028809f177633f477f876d094e09243a580171c46136402f83e7023604bc3578891112a2294440803b034e0a52054c77113762c64591821d071625ac4b4897518ee31144178bbb19fa005c66786c31a0e129c03d825f114a054c357829480e70124023805300e6273c0e38b6916420e2c0548b0d21a6159c4b58d1912fa31342e284d9151602341918c04815327340e3896b18ee059c67e40738092011c03981cf041a02a48fd81e4815325a46228d230f4607fa039c0530092016c1a98047012e19b43b88235015201cc305896b12e225a44b9882918ee32d44a2893f188a32c404f8743251234645dd86c30b5616dc2e185ad08e20924331874b002e388c02f86dd06020742124ca8d0ef609d43a640a980a6011c02482350c1613dc2bb824923f60e2c546874b01520ef413cc7a314f50926029804700b6012411a853f06a61e8c4b58c77013e25d44178969188a25c449f8945196a20a49d3838b17761b0c77f834b0e7a0f8c14087d9098a1324331801700be074436e4235aa722c8c1c58e130c1613dc2bb80a9077a1e8c56a40a984f20272024c05b008e014c04b8713054e0a0c858801300922ccc0e38b210aba34642db807e8093014c04b871300b60a9c858801302e60a0c02380a9039e064412d8243219223a44b5896912e631346228cb10d8604e40ce89231066031c11c84550486073c10d804903ca092411a8f7109461722054c71321620aa408980a90f550aa633686c90e260ab485882a901520aaa156c77113762c6402b821c81530a9c009861101510aae8648f38855313dc38982a72406004c308875f0f5602a64b58c7719fa16dc054405780ae25aa141c713003e182c2d785b70b9a1744080828304a21cfc14e837106e60ebc04e86250471016e023805b054b1d6c0cf405b808e016c2028237088e09c41834297898a0f8a138c1fd000a2634468838105ae1a1c0b78429076e371477f83ed19321d5c24e41158f5625d44178969188a25ac63b8c4d26ca25f405089ab15762b1455b8abd003a42d436183b704e10286002817880b7016c0238771022a07cc0e78191024208cc8648375014104569b2811513562aec5628ab7157a00741db855d219228d44be896912ea31144178bc304e33c54091411582f2001408a4179a6ca48e457b89b315de2bb46bc855d21920a1c474897d12d625a44ba88290b8a102413a8271196a311441783650e9a05e4361849c822b25ac10e405b8ee2016c08a8f9f0ee2011c02d811503375414002896b00e5016e0f9805b043608e208ac04726ca045455d819b158909e66a182538b6e0c620cdcab70a7e1e8c8208ab510de03761db896901ba31145e1873c822b09e49b2853f008e04540cd8005131a4d743d182528527510c3284253800a263445c82d71eba094c56f8c99079224341f14279808e045436493650a7e1dc40cd8005117223444c687a31eba094c56f890d01c9094e002898d11a22f0c113ceff0e79066e57691fb14f90456029896b18ee0a940b3936680e71d0c3d54065800a3162023c053012e09cc02381fd080a00f411b85870f4a01cc113819b0a1a1984003800b08821ef44c0897b130e22bc49e8c45105e32b43588eff0fba333c0328293077a0c22039c1fd012e1014343830705ae0edc0028671131a07346e284e90015011e029809704e64a8c029809704e604540df8f9f033609cc129822700e625cc658896b18ee14443f99289008e055e35786ad1539011e5868b6915162aa400b8cfd1776129c12f8157008d094e2e5807f04e6024c3f987ab12d231140cd82530e6a04d415a85af0c1a522400942538b9601fc13c8de91b5a17dc306813d0fb6004c129873f1b21066e1398093052e0c4208ac053012e09cc154811500e625ac4b4897518ee230c622882f033626ac0f98ab7157a2ae49b293670f7a341c1db856113a2129c51a81f783ee0faa0cdc19b037d04560af809704e61dc410d81150fe61eac4b48c4505563b14a1442ab8336016a08ac5cb0e263f546f48dad086218946018863022a14da154c053012e089e13980938f46024a0f1c73502ca1dfa049c5cb0ae2182c04940738f5601cc41a856103c507763f987ab033725ac002950482eb017c05c85bf0f75014e30a80531dad03fe3578a7680a718545ad821b033608140298b5115822c740dc89c7071602643d58d1912fa25ac4b8896912ea20a42e185c518ee251449f8c45105e05d42d5876d0d863bfc0ee8be316a603fc331801700be0054180888d098a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c01940e580a6025c13980170ee2039455d85010b7626ac33687a314f22ad46b8856b10aa25ac4b48c4d18ee311429187bf0f76348c07ac4a5071a1dea072c053012e005c13987a301ca16ec2808d7b1346063c53d40e587162a044dd8ad50b2a0ef4349848080a301445b88851033e2b3c00b8053012e02f61398b2b0b7614046bd8a9480a301447cf8051017a273c0e38b0d15161e8c2b693910f5620a41d440bd80a2005c02980c70ee202f4017c7430f5625ac4b98cb1251200bc70940bd8ae21e8c356809d936e2b4c1de838b0bd216542db8693013901963568a7e80a30194562824f002e014c04b827300ca2aec2808ac503e626ac0288ac714f221546b8896b12d231dc62291550d86160c02f406580a6025c1398017015201943d1823900a6025c13980bd0b7614046bd80fe817b26ec2ea40a9838e2c8454585bb0ad63462032c051043609cc22a866d00ca073c0f2820d1ae214042b580cb0cc625ac4b889691af621dc626893f188a16e416c82db05aa149c361903f0f26117c18483f71959019603285bb0a0235ec4d1818f04f10196028827315022c8c1c587a315aa0ef46148d2280a315dc27b871309d234fc90186e70f12004c26b822d08d9011e4e78b2105422cca017cc4d0ac6437a013cc4f2191003600b8771001a07f43438405007a08dc18382d7000a0e0445c88d1131a37141db86710eae0fac007826d0b06143444f82c7003b1e8c3f1400d80a6025c0068b71033e1ab458b82730eb5003600681c7018e00340f9802f06ea014c04b8273004e073a006c02f002e014c9b2800d158a500c1db809709ee09cc55d85bb21c24dac4c3873f1d8a20bc3898ce507d50036017801d02e6005c02980970cda0194002898d00a2011c3d1800d1069011e00288d11eba011c4e78adf075222bc0b84051800a26340329365012e1dc422a8273015202f46f88050817b00144c688d105ae4d94590935901ca16ec4368dc50daa3d92028c005131a019416b8bc3207e04e4489856f0b7643848688981130a0094028402f802e014c0179504804f0b5c05e401d802e014c04b801d03fa1a1c202803d046e0c1c16b8005070223444c6815f04e20edc73e87931b8a111c00785470ce248541f5826d0016143405f81cd029e0aec26680b90e2619cc14685bf04c1007601381bf004e3e7c013801d0b6e014c04b9367130220a43d59505032607343a180c18bc2308a023c6ad0181009e00b8053012e09cc013804701ea067a023c01700a6025c13980270032115400e85b70cda011c5678ac5156e2af455d85fb1af2113c2ae8c610dbe0f141e380a191d2110c0c14047804e014c04b82730142009c029809704e613dc08a81790152011a013c053012e09cc00e85b7002e009c5b8819f159e2c0407c8b2b0702064c43681cd0cc613a45bc402780a6025c139802703e604840e782d706ea02f685f81e4804f014c04b8273003a16dc00b8027157621cc9b340278a7e025c1398455005e0b5c03280050702336c0c990d1131a26044bd8985039a009c46084e926ba180405485ff00a22c845b4935910da4dac36a818680a300144c68bc300a20712054c56b01790146488885f07020b5c5fd856f108621b433382d2805f025c13980a8803b00740178f9f03ba06fa006ce7d0d5a0032017c01d1f3e0074951801d037e00740cd9365002e014c84180bf0f4641047ae82ef21a222ac45a8c45118239d42c7858b19a21e5c57b89b3005e2b4200ec053012e19b43b8827300a2046c56781f3156e4d9400e411b80a2014c04b8273002e02843af811501eb0644119844f039d02860cf8b0116562cf4002818a808f025c050817926ca234402383b71e821c4c69f8ce480b729f457794331c050146029809704e613dc00b857700b62b3c0f98ab715764d942dd83b721460144778405b812e014c2bb8273002e0a9404b827301520b5c02d9365000a02344b587ab017a16ec436868b26d502f600288d105ae26ec54083b7031902a60908aed14fa16ec2b5828680b70b5c13984f7038e08cc0e783750a02016ca3e83ed0576068432885f71dba08343898d3f0c7d016e46988cf10f231143458dc480a317dc18c401d876e2af40f989ab157635e42ae90c912fa25ac4b48975146a313463b882f003a3c543bd401d821631140f98119157a26ac55d801d1af23bac85a86330f5a09ec7964047808e0014468896b131a1eac62a83b728fa0fb46e2875319320aec142873f10624882023c9b315da2bbc0288af8802f014c04b804700b60d4c00b81fd0d0e101401e8237088e02a428684ff031e197c05e8661000e002c3318bbb1302260c4bd87c51292311416c89791a0e333c3ee822b04760ebc132836906e204d409f40bd8e26007c15390b10fd6004c831810100fd02a600b81fd0f4a08dc01e840500b6014c04b853f0c160a0c33080070016198c5dd8073130623444c689491dfe1f743ed86d7077e0a5a039cc77128a1eec36b85b71165005e02d804700a6025c336801716e22cac0cf89e3159e0e2c0398b3d1ebe1f842ae90c91a3225f44b589750b6e171465a882f01522de4331870309b225746a5885f11120b6416d814b08861b7c6b1818501ea1d3435781da81531bc433687710d920a9c15c90b10ef6122c249801304ca3c54308806d075e15341644073959e) (ReplayFast.packedGroup 6 0x1a4c74c4017939632048b585c10b7e005c05d401186f61a8456f8a8b05ba00443d580571172234476f810907d9015e1bd8c77118632048b583590cde2712008c96b12d231dc69780e0801b2fb42e58145010a49a2004c299038d00161748001801200041f98267002238ac00681fd0d0e1e9432382370cbe0b5400284470d7616ec436816f1302261c9be8ccb0cce22ec41780c501960b4c43f86ab0d1e01c413794bf1a5100160068004807705143548587012e1852006c05701ce000413383f301521a9c073803b0a7e0004133838b002238ac1f9800913ae2c9457186bb0b76003416a898126fa21b445d80c50cca199c34781f5061609bc42e83bb01ed01862df85c101720eac0604059881a1a1201dc00900020fcc13386a7164a045c03240118f420006004800103fa10143d28647046e00f43a280e5000210141658001007a002432382370e8a07f434f87a5080a1a1c01d84470f46143435486ab002226044c1897b11fa22bc4ab8c451a0243c420b8059033a23d403085c3084d018627380610e120b0c3bb4061910e035c65080cd19790046000803d00c208dc202844704e20c1c00486470e8a07f43d284370f3a1a1c3de900f0e0e0274378846f0eea1dcc02c82a72706264c4ca8471105e3d0400884450c06133a02ccd0121e2105c0e5403b800200160048647046e1e7403086a9012e161a000c00918ce00ec00280011c56015c04580590cda1a9c4e78b2115be4e4416a876d0a9e270445788bb105203140b88d270f56049c467403b800a00047158057011600245b589d7164a2b8c063818f0a9e20a428a87aa800b0004715805901420182000c00918ce002402a8335000200244124001800a1b8400280e70012000435387811059000610d800501ce0004336896b18ee32d480786a7139e2c841c58707036e023406f8a8b05b222240ed874c800b039c0048c1300120e2c0738b2513ae2dac000866d060a01844b5897112d225d44148c77196a2514002893f188a20bc1d481b70d7633f45dd8afb0d863bfc1d785c3151e027c3a6852d0fb609d44468895033a00ec3bd40e780c20cd402c80a180120282072c65f0f821f74614832a818f00249c983a88183225412240ad8b9a1c7405640bd8c1604041008222815f17dc03940ab878e0a8a050c0970fe1027e39f92e51bee327403f825102010036280800c813b403c383809f01ad01fe03f82150025025e2be919a811f18141e387de811700245cd4061801220fa02bc00900ab071c029c6a703910026029840505960022029c335001100ce3898d3f0f11002601981fd0f4a002403e80070cc2099c46a83f3046e198c029850d0a0e100a019c0530012015c133807d012e00cc0e380550d5a065c13982430f5500ce029800904ce01f41f9877100c200643af87a100661eac56a923b1bae25a2030c05700120fcc1338053012e09cc03e87a123161fcc33687ab00c225ac4b48c77196a2f1c0858c7f071634645dd85b70b7e1bc4381808b02ae2ccc56f808f0a0e36ac16a8a6d0bf2307c055408b9bd236b43408683086207340f6806d14e2300c3cd853680af0024133807d07e6014c50c87ab12d61e8456d82d5165e141c073405587e6064410681c70a0e198c05740538f3e0022028c66310da3be2023c7351ca601b2019c5bb1af60412017c273004f055c5e840178d921dea006c5bb1af5002600b8053012e003400481fd080a00f411b87a5004e1c4c017850d0bf6141c01984470b7610dc35d873f12f61b9c46b84710b3500ce0fe8405007a143428385fb0e261e941a982730b0e110419587f3104e23a41c18905115a0efc65a88db131e472c88483470e7e3f12017c2370d0e07f401784470a02063c3d1865e805f1a1c0fe85710f46197c14f85e90dc617742f08624804f08dc34381fd0cc2001c00586631776260c4bd8949188a25e412386d70f26388c81c829b08f216340e2814b1285008626a87da8013005c04b866d0ee200bc00481bf1f3e008408987ab1a3225ac2dd8047004e2caa010d2a30ee20e2c01989cf16662c3441a87ab1a3225f44b485c10292008402f40338a2219b43b887f3004f1eac4b489731052009c6228cb100aa1b0c2f580570b4d009e1c5896b12d225d463b8cb5188a20bc63f8cfd17760d2c3c986c30b0616fc43d822f01710026017801700a6025c336845504e600640048acf03e62b1455d8abd0b7617ec6bc844f0aba318436f83bf07820282004c2730012067c59e8051165500261398019006608640e381910486073c2fd844f11d2002401383bf0782110c34b81c502964302019c27300662ccc59080518aba0192019c273006616ec3af8d18806709cc3368771163226ec3af8a810f56380c3a58056805f005c0298097005e2dc45678851017a067a017c0331f3e01440198017005e071c59093b700cb16ec68c402f80a200cc00b80c70ee200ba028c0331f3e014c2b887a3012e01444e781c727222b7c16a854f0ce202fc0e680c10a6d0146019815700a601442b887a30066185c04580c7012e0e2c032809d0ada34644be85b70de23e0429b8de90bea02dc2ab4033802e014c04b8273006602a4562403380a6025c1398051002e03940f981cf0a0208640b987a303ca07fc8fd856b1af60b544b589690b7a42fc46e8a5d189a31141c38667207e)) (q (ReplayFast.packedGroup 6 0x45ac1bd898712fa20bc2ac865703420fb49b787a30891005e27b880100fa02ec57a916b06f6261c4be882f0ab2195c0d083ed19161e8c099400d802e071c0298001002e067c0068049039e00bc11c881f047e3a644c788291ae20792024c001002e067c09081c7001a00bc0ff8239103e08fc0f28e99131e1ab445d819726c231740c8402f8002071c68881d4802f00bc19b802f002e003402489cf15ee2dac5a883490f561fc404b8056809300040178017001a56bc1bd86a71ce220b42dd88451a2d00be0008017001a00bc5b88b0106f6039457482dd0d5e2acc40f8b790cc621b45958b5b04e62142017c771002e00340178f5d00922bdc56f8b5106f60b7402d8b210b764384436936b12f6230407086d51cd5016e16e837b139e09cc586805b16d201942b68a8a80cb1eac68b897d023220a42df82c480b7000440f826a809300bc7ae8017001a012402d837b00ca03044bd88cf21c245ac64089bb15aa2c8c9618f150b820b744c6835f1f610196000837b0ee21b2440f86af15322a7c16e90e101e225ea02dc001001a005c017804915a246a440f8af90cc601dc07f4049800200bc7ae8017001a012402d80650f5603042ac897b22d6320437885b71b5a479c12a405b80021c4c40f8cc7004d012600b800d0092541462e805a80930004006881f235100be00b800d00922bdc5a8837b005e2c842dd80ef1a2d00be0008d11005d012600b800d009201c403c86af011a4e7454f85bb26d50236688800080f30004006801700e22bb48d485bb26ae0dcc04f8d1680e300040068d110d5e055c1398aa480cb0edc4b5896912ea027463b8c45105e45ac640903f207202ac5e18f15094e20ea024c0010ee2005c006866d0d92207c02491a900ca1abc54f8d7114ed01961db837b12d625d404e8c77105e43848b58c81137602a2024c001001a1c4c6638140802f005c19b8017001a012403282570ab21fc48cd805680cb000400b8049001a1a9c57d8ae306f60b74738882d151e35c404680dc8093005c0068049139e2bdc9ac8b6b16a226843d18b33018e2c844ad84ff0aba25ac4b48a350312048c63b8c4500ea0e12024c017001a000435786a71a222ab200bc001001a024c073801716e2278c5808b2b00922ba47ae86af1566207c5bc81510cc60b741bd896b12d228d463b88c312ba2f1c8b583570a063a6c02f81bb084901261bd8b2b13c62dc4182806516f2198c0248f5f167a43242ae90c112d625c44b4897d05c631dc49f810b00e2017c44689270366110c36f8d63030a182403c84cb0d3a1abc1054049952a35c44b58c7700923202032c00116e2207c0198156802f024c047806515ee2c8456f80a116d2005c59981c314aa35e42ae80f30ea21d4c04e81191e2d005e0328af706f6024c590808f1eba039c29f860b002e25ec467896928da0fb486987ab0b6e0684586855923050286000806515ee023c56f82dd01262c847ae8771001a19b4364881f155202846228bc7002e3a6464c830c81432bdc4e7897b119e51b4038916b05820282032c08f0622023c7ae80e7012614fc30580ad0d5a03044bd88cf12d21eac07c898d00ca20e441b81fb15a62c0c9b582dd283d01967ae857709ee03fc1bd8065190103fe5768d7114f903e674c90390eae37d411340c1988a2f1c74c90390d2650cc21a8ae0815b0004073808f1eba024c0068713103e02b44c788bb105203043d580f78d5e15ac53b40ad8c1614fc74c8e7519321cfc3ab83210dd21b9c1f1848b092205cc00991e304960404200806c811f024c05689cf15ee4d64590837b0f462ccc8648d790aba27444b5896912ea02744618c45105e023c0fb40ad8002024c3d186ad015a044ca82814101ed02b635787a301ce024c0068033015a2a8454f8a9b273a1052056c001006607bc9ab951b04821a243af83732b02345c2db84628067000427b8713015a3f5438f82630d06108c03681e901aa0884095801302ee00ca07bc1fb1d821eaa073c09316a21abc552800d01321eac4b58c7703521bc4066cc870001024e00680cd03564a8c00080cd001a06ac04987f30f5625a45e38c45004e344440f8f5d01d23a6481c953f28662b840468a8c819b03345ad40e58002344435a40cd801a2d440668f5d229e31742178a191faa1eac4b48c4527f50336000800d1a2208140668a190f5625a462293510e7e1d2c1128b52819b003462e8156819735ac00040c7800206ac26e40c592de0002060cb2107d253b204fc56b14f90036004800d2af9026e17281de801b003404f8b5d0d4e026c97a89cb15ea25ac4b48975013a31dc622882f257245ac81c80a99e2a0286253877a813f003435089cf15ee4d64599837b013e2c842ae90c913a225f44b48975013a0344622882f06620faa04fc37b1666273c2888a8b089212a48de8d1712fa0274386870b04bd02761db8a34811b12a45e49360811700042be854480e31714809406584a60fb202bc0ef1641005e57b8adf07860b746228bc706ba0f2464c83cb07c500360048bed001a015c5ae8af5163e0dec3538b6124d2005c544405797da00343508af716420dec0a292691516005e2b581671a2d00360068008802300040f581e1235e11d2006c0010f462fb42b88cd5001a259c934814d04ca3d74abe881d00222d7456e8017130225ec45d8c4514ea) (ReplayFast.packedGroup 6 0x10c03885cd01d244e43424071813a003403880c1010756040734071801a02740558c228087002401f808d00d60034095809d09ee01bc06086852b0252241b58463008604043b7891680df003405680ab008d01ae004812b007e02645a9815516b500fe0048011007e0ccc3f8403f801200340a48027003709cc76b401581b61cd406240118012003408a80ab01b604fc046894b1fae009a004c145001200444b1833d003600541f9807d0b7601c200ac01b067a00240088963103a49a40a2957d0f5625ac4b4897318ee31140858cb125122fb401f80bb01c645544be85b7010a18bc27f8eeb0c6601ac3508b5f071a0052035c01b00120cf43d58969188a55f4008896317da05144b58c77103a00fc07185b724d202ec8aa80850c5e13fc085863312e632c4944808e807f1eac4b98cb1251225ac63b8c4d001a1b2400185bb05d63c1487091550286129433a82770ef5006e004801129421a8402b4011a4d22f4c0a2800d00222fb440084f70afa06d46f380e10c3605a432b83d528860daa008c33d24d20514006803f01760044317801b17da13dc2be806b28aa25f44b5896906e631dc622810b01c6034c2db86a115162dc456f93a702fa17dc14980e680d704cc3508448803749a40a2800d17a6025c07c803f01760cf400880a7143225f41b980b301b601b424d87ab12d631dc071815901de026c0418969188a18bc18f80890036052cabe80af0bee18a468386490d4212fca268f16802349a45e98145001a15cc3d18bed09ee044c144814d002201ac0748083001a0934056812d194d00fe9348bd3028a0364188814500de2f4c93480d90c5e141c00680ff012e01940538205143216cc01f80ef0166036c0418e4900da108410f848909e612f43c7852f045a025201fc00d01c202ac215871709e606bc3c28d3f079e03d4041803f026d03d600680e106e6122420584bd0dda10ec2db836320361efa06cc00d01fe1e8c06c8259025a0c5c65380e1085612b46ff40d98ae6003419280d901c201b40b18a1129120dac21083e10332014a06cc573085613cc29c82890105017e02f80f51645017e06c817500be512a0a8d3910d4e4e4a0a7c0bd015a09447c190c481eb16ec870915501ea3c120a5c5d3090e16b205aca8b151a348c53d40938e2642c4095801f0006024c05a861d0b6a12b40704149813a03340bd873501b603a2033c0670a75050e280856b069d000e00180ad003e0cbc00140e7a91201442d7407988f61b5a037c00d00f201ba057ced501762d745b38b5f1da602bc71140dd810a050a037c06f003e03841b7836b1196039c18a80dc825304a4093806d04a2084a069cb5d16ce034c5af40a7a35e015203cc00d00f203fc037801f01c201b41b580db0bae06b2033c5d30bae03a4053806c8003019c0004141a6ae000209fc4d1000104b609680008257207c000412990360002093c5450001048e157800082432e74000402d805a000208fc1290001046e0e98000823333a400041178e3e000208acc850001035606a80008107020c000411392ce0002088d3f500010426a8d8000820b48c400040ffa8c6000207cd475000103ce9d6800081e34b0400040efa69a0002074d2b30001039e39c800081cb47cc00040e1a2660002002c00505cd036e06d800081bb0bf400040c7800a0762060c303000102ce17f8000815b0e5c00040ab87320002054c2fb0001029e0f88000814307a4000409f83d6000204ec1ef0001026e0f08000812f0d140004093840a007c858816b053a187437285b4811f31145998b2116d213fc0c480150e06512a03fc0010e2642c438f924a80070404000801f000501e60009463003e0404001c00300fe122c08840778c1616b2038c7ab18f2038a030c001003e0182032c00103c212ba030c259179644cc38b837680b71e7c3af405397ee0002006c053001a0c748da86a100920d045444055800215f42a28967042207840a682cd0461014ea1a800c80a31834203404589da1d743c4402f8b8216fc05c809b00c1005e2dd8b1c801b005c00680548033047c2de837902b5003600683f3002e014400c8045005e2e5c2dd8053130220a43d586a701dd014e000869b0f75006657d8b2500322a3a017c00d00a20fcc01786e1002e3f0a028c0170fe2011404b8017107d01160a28017802e071c006807d041a198c09087a103fe0a4416e81e507e61e7c5108190802f003403e83f3002e54143d080450fe6014463480e880a31ab453f8b0f15a62c14331850701da10e2022c79f001900be53b8a9f153600662dd92051ae1005e00683f3005e1e7c00b827300321d7c22a866d00fa1e8402889cf15ee2da45458adf16422ccc3d585bb008901461f9875f0f5625ac4b48c77178e01448bf95a280a31d7c3d5896b11b631dc626801915a22be45778aed0cc6307c2dd81b718c2149487080310f76129402d402f9082003403e8065005e005c1f98c5d00a601445a8402f801a0fcc50c87ab005e25aa029cc5d01321eac4b58c4d18ee06a4378805280cb005c0468ed680a31abc54d8aab15320dec16e805080b709dc1fc405380020fcc6b5840d098e2c72024d1c50001011607682dd12d625a460f88dd008a3c3c5e380a703ce411c3a3402f965e141c0594017801a01f405d8bed10022f4c93484f71bce186c00b86a115ee))) (q (q (ReplayFast.packedGroup 6 0x143437880d113da072c04587f31ab500660048237007a06040148025001e000c33080070016006c286844709fe196c195875f1ab623a401180190395008e004800d088e13fc47480070cc2060432d88ef004600b40718981130623f44a480791aad00b600680110b86171406b4023801a002400386610302196ca26838d130625ec1458949188a09a436b8e23288e008a00cc00d051e0efc0288018800700240018614804b002411b8181004a1bd2014c009046e060437a8009001a0044017801b001e08dc0c0865b007a1dc401487a30cbe1f040168661000e002c81c93ef1976263c4c685c10b2221e463b8c1f05c2513415b402d81fe00da014c009001a004410d832b06a6060432d803d088e14042dd87a30cbe05b43e080290c0217fc01680310eae08249f787dd0e1a1c2c33a898f01be23f445d8343076500c600680110b7600b428081c500f6072c45280d106b6455401a8981130e104c47e83b3105e14a40868080805b00341c7802c8053003400885bb0a02241c8b6898f131a2654386870b11fa21e463b88db006220bc16f804f036e3de44528029025e3c142948871021a049403a8080806f15c48d781130a6a392403684ab226e04a2017c0090036003c11b81810cb600f401387a30f81009e004800d046e182c0018661000e002c00cd039002701cc4c6400f801208dc0c086f500120c1c11b81810cb600f400784470656004c32f80192b2e143200cc009060e007c11b81810436003c19580190036226400484f7007e0212009c009001a08dc0c0821b001e0cac00c844700360c1c00f87a30a1a1d7c01385f7006e010402680130b6e320465f8eaa8027025c10a85ad0b5e124c07e802f2b42004a01bc00909ee00dc01fc5b7020209f438c82cd1ab100de27b8097042a16b42d784932b0203f40178013240639240b080b2805f025c0ca831b10cd009e00680090022143411b865b007a39f485690a3131e1c3438585c5115a1f1405c8fe305ca0b8c0484019801a00440048447007a0c1c1db837b0cb621b42dd850121c20b94171827d214626044c387550eae180447e882f003207140e587a91112034420980230a4614a4063810f04d9003e008800d0012006c183801f0d9200f41db837b046e060432d8025004e143428385fb2296003c85690a302fe0b8c4c7898d0e1a16dc04b88ad1186015401785870fe610f2013c009004a0c1c00f801b0d9208dc0c08571022639243d1816d004e2262016c1a51de1009e0048011001a0fbc32f803d060e0edc1bd84f7029a099416687890e7e09f474c8d7d131a081c4618a5d005d0096004801b046e172c01284590622025c02a40258b9615c406e401f8012003401e80070016459200dc0090c29005e004800d007a19840058d9a80230024343400d83fa00260068009003e00440e386a70d5e1ab40e4813b032e052404e806f01825604a4481b90c36200427b802c8023003400f83f30022252c03e87a1002e3c8c02280010b7651541b98d9c802f00444a5802700360022008c01f07e6002404e8017002220b403485010b76010c4c087a121c205b41b9802480231fc40048011019d005e00f83f3002e16ec2808009001a1e840b6814900b6010c62d8981017e01aa012d50d0181005e006801f00fa1e84004814900b6027472a8ad500de2e94060896b2b0231dca44836b07aa0f4c8c7876109da005c3dd86f11bd21e2416693d4802f0fcc2db80170c36146200fc009001a007c0f281c7033e1a9c35786ad039204ec0cb81490256046c0e7823f04fe31246b8401f801200fc00f894b105a027403480250a0216ec01b80431302263c87087bb06e64a1c0a081512819010e47e882921be515405f8108806f003473481232a1a03a2012c03f003e01a4004894b013a20b43f8800d004a00dc02185b70b9a174407080e902ba050405f80cb28aa10346184043801a027402180e1010603a2021c42d024100de004800d022e023405e8310804b20fc00fc03f001219b43b88037286a009c791801f0a0216ec0218f0b008a1eac62d8d1712d625a4012838f189a31dc622805e808b3c8c07b80568087003408b87131eda38748588683059e038403680a1008a04c408c801306d60f3c1a8401f806e00fc7918027286a00240068043003e3b5c02380010f461d7c3d5896b189a31dc02587bb0182047c378831f1c3a04f2023c00d01c21734023404b801a02fcac0852b063e016200fc00d022e1c4c00f806100063db470e90b1040a044403682cf02d6014c7318aa68087003401380090b6e3b5c0018043008e030408f831f026a04f439a8e1c808f13dc025800d01c202b4037872708d6028470e95910c760b22021c00d2b02039c054806e806f00fc0048043006e1d0c72a85010b76011c0b6945518b625ac05f8c7700d741fc09f4047811a002201bc043001204ac04e803f001a046c037816d01821a1405f840d006e011c2808c5b0a521ccc2b588f9188a02d2023c0370012003408d806b02da010c095803f15022caca9c85811c064fbc58c86f11bd2011a01bc009001a027403780c1023601ac0b68043025600fc2db85bb15022caca9c8e03163215dc0238de9041e00dc0f14047801202740378685084613dc00680c10256035405b8735008e113416682290ede2f02021c009013a00fc006808d00d6) (ReplayFast.packedGroup 5 0x6c40084f70afa044c82b400f8012006c11b809700aa03ea005c79f000500161ad8446800700240068237007a003c00180150026111c00d80050a1a17ec00b800902561b8c470800d002204ac36485fb0b761404336877109ee3db408b807f00da1cfc0a38437221200841c6898d0ef6236c24f859a800b002400680030026111c2dd8501002a0d4c007866d007a08dc00c8661000e002c331802122aa4fbc1ad86010bfe26044c183bd077e23f44a481c502721b6436b832b11c607042398479000a030c86f85290ad2107200cc009001e08dc09586e311c2003c00a87130f4604ac7b68e1d022e038403683510231005e003800b0041004e0048015001e05243718013046d0056004800d0006003c01e83070032111c2dd801f1902428c09589810bf61b8c45d801d0a19004e051861480070024007803d046e005c2868023002a111c27f80030cc2001c00580250026161c0468902804b002400680110cc6111c1a9803d0cbe1f0401c93ef1f6226342e185c505be31dc4a287bd0db20dcc1c6823b01721b4c6534013801200340078023002a000c3308007007a002c11b866300363db401283af079a1f740288012804b03841b581352b0203cc03640158012008c007823702921b8c470842f002a019a011c009001e00f411b8307003e185409586e300461cfc6e2898f11761f8c01988e0804700241838019003e003c38980170c2a1b9c188803318e100660048307001e08dc00f80090e2604ac6638808802f0024007803d046e005c04986610cc61e8c3e080270c29005e0048307003e0034004803d060e0edc1bd800f046e1c4c09587a30dc6197c51283ef0fc6080c0528d7c801f00340088009002e0604014850d007a00642fd84470b7608dc00783530cb6008c21b910900420e341c7898f131a1c2c09788ad0f8a236c4388f79016206f40924023801200340c080290a1a00f400c8017088e16ec11b875f096a1a4471e40178012003400880290a1a00f400c85fb0a0e003c11b81810cb614440118661000e002c00b8e231dba17042df898f131a24dc63b89450b3e513402786d90dae017444581c108f2239420d86a5018e19f2011c00903021bd4004850d007a03fc00d91af0656008c884898f11761a8c2c3808b00ca026ca4c865f02da1f040fc89d880470024006802d289a1434283873f0eaa1d5c01287bb0f7e0e3c011402580120034008850d0a0e17042df802301ae0092016c0090a1a17ec4c0897b115a311475f808b0206161a012c009001a0cac28685fb0a0e072c25983c1034603ac6ad89931c6e212c2ac87f306e604745e581268047002400680110656)) (q (ReplayFast.packedGroup 4 0x1411b803d0f821d149f791650b760c1c30a814f0621002e0018009000200ec11b400780020512002c0090002000c3ce8237011a06c2001c0010012191a000c009046e000c1f9807d0cc2001c005850d001e004c195875f000a005418387a1000220247b680e0802b00340088009088e16ec283866306f61ef40438981130625ec4c380c9018623f44568879129214cc2fe8c3305c61d3c12e87a9047a11e436d40058012004c007800b0006006c400823700fa1984331800707e602743d0800507de03340828c230e4e03c4074876902ca04443fa87f880270024009865f0036003c139858700060fcc005850d0a0e08dc03e86610cc60cac0b680ed0d6210e43718149060d004e004801b001e023437180a3046d003e00680090022000c1f9800b0a1a141c11b807d0cc2198c0038181001e111c2dd832b0ebe004c32f816d01da00141708015130223f445d88ad0766148c74a8d1318661d1c2098062802b00240069155088d001600480050019004e3d08002801f00240c0800307e6002c2868507046e01f433086630656003c32f816d01da10e418388990036000c40084f70afa004c0da91af01c23cec30d81690cae0f54a219062801f00240c082370dea002400182370302006c400800f235e177404f82cd01ca390c44c40138006) (ReplayFast.packedGroup 3 0x240018237102e0004004800d000600440058447000e19b4002865f046e1154007846f0cc2198c195816d00260fcc28085bb06b61eec17082df1302260c4c388fd129220bc1238e7908f211cc0fa845f042e14a48bd860f0741004e0008003001a002411b86610e82198c237800b088e001401e87c1003e00e49f78cbb060e263c2db85bb08e2185403b80250f2a1f12007c009000608dc0d8800d0012001c0058447000a197c04e8049019a0c740908e690de20cac206800f07e600ac2dd87bb130223f445d8f050a5202fc08380e908ce0c1a007c003001a0024003800b088e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  intro h32 h48 h52 h58 h59 h61 h64 h76 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3298,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z3952,Z905,Z905⟩,(R u1 Z1659 1),Z2398⟩,⟨⟨(R u71 Z303 71),Z3472,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),(R Z4021 u76 76),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1879,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z525 u76 76),Z3715,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4089,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 Z2070 57),Z2761⟩,⟨⟨(R u7 Z701 7),Z3876,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1488,Z4165,Z1488,Z1488⟩,Z2263,Z2900⟩⟩,⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨(R u52 Z958 52),Z3970,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1721,Z2421⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3546,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1129 7),Z4038,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1920 6),(R u52 Z2649 52)⟩,⟨⟨Z596,Z3743,Z596,Z596⟩,⟨Z1378,(R Z4117 u115 115),Z1378,Z1378⟩,Z2135,Z2787⟩,⟨⟨Z739,Z3901,Z739,Z739⟩,Z1525,(R Z2301 u61 61),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1022,Z3986,Z1022,Z1022⟩,Z1754,Z2471⟩,⟨⟨Z424,Z3589,Z424,Z424⟩,⟨(R u32 Z1174 32),(R Z4055 u48 48),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1967 7),(R u52 Z2665 52)⟩,⟨⟨(R Z628 u69 69),Z3795,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u32 Z1394 32),Z4133,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2177,Z2807⟩,⟨⟨(R u1 Z809 1),Z3920,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1544 32),Z2339,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3427,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1055 u69 69),(R Z4004 u115 115),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1838,(R u57 Z2497 57)⟩,⟨⟨(R Z471 u76 76),Z3633,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u57 Z1232 57),Z4072,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z2004 71),Z2730⟩,⟨⟨(R u70 Z667 70),Z3839,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1456,Z4149,Z1456,Z1456⟩,Z2231,Z2840⟩,⟨⟨Z873,Z3936,Z873,Z873⟩,(R Z1585 u96 96),Z2368,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3307,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z3958,Z916,Z916⟩,(R u65 Z1679 65),(R Z2406 u48 48)⟩,⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),(R Z4025 u76 76),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1884,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z534,Z3721,Z534,Z534⟩,⟨Z1336,(R Z4105 u48 48),Z1336,Z1336⟩,(R u57 Z2078 57),Z2768⟩,⟨⟨Z709,Z3880,Z709,Z709⟩,(R u32 Z1493 32),Z2276,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3333,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z985,Z3974,Z985,Z985⟩,Z1727,Z2430⟩,⟨⟨(R u1 Z376 1),Z3559,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1144 71),(R Z4042 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1935 70),(R u52 Z2653 52)⟩,⟨⟨(R Z605 u5 5),Z3752,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R u32 Z1382 32),Z4121,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R Z2142 u58 58),Z2792⟩,⟨⟨Z769,Z3906,Z769,Z769⟩,(R Z1530 u96 96),Z2311,(R u52 Z3072 52)⟩⟩,⟨⟨⟨Z164,Z3385,Z164,Z164⟩,⟨Z1032,Z3992,Z1032,Z1032⟩,Z1773,Z2476⟩,⟨⟨Z434,Z3596,Z434,Z434⟩,⟨Z1193,Z4059,Z1193,Z1193⟩,(R u7 Z1976 7),Z2700⟩,⟨⟨(R u6 Z635 6),Z3806,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1410,Z4137,Z1410,Z1410⟩,Z2188,Z2815⟩,⟨⟨(R u65 Z830 65),(R Z3924 u48 48),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1552,(R Z2353 u48 48),Z3199⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3439,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4008,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1848 u116 116),(R u57 Z2505 57)⟩,⟨⟨Z480,Z3656,Z480,Z480⟩,⟨Z1269,Z4076,Z1269,Z1269⟩,(R Z2035 u48 48),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3858,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4153 u115 115),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2238,(R Z2853 u115 115)⟩,⟨⟨Z880,Z3940,Z880,Z880⟩,(R u32 Z1608 32),Z2374,(R u123 Z3243 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3315 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z3962,Z926,Z926⟩,Z1698,Z2412⟩,⟨⟨Z315,Z3501,Z315,Z315⟩,⟨(R u7 Z1113 7),(R Z4029 u76 76),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1892,(R u52 Z2600 52)⟩,⟨⟨Z548,Z3727,Z548,Z548⟩,⟨(R Z1347 u59 59),Z4109,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2117,Z2779⟩,⟨⟨(R u71 Z721 71),Z3884,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,Z2281,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3341,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z999 u116 116),Z3978,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1736,Z2434⟩,⟨⟨(R u1 Z385 1),Z3568,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1152 71),Z4046,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1944 70),(R u52 Z2657 52)⟩,⟨⟨Z612,Z3757,Z612,Z612⟩,⟨(R u32 Z1386 32),Z4125,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2158,Z2797⟩,⟨⟨Z792,Z3910,Z792,Z792⟩,(R u32 Z1535 32),(R Z2326 u125 125),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3403,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z3996,Z1039,Z1039⟩,(R Z1797 u115 115),Z2483⟩,⟨⟨Z443,Z3615,Z443,Z443⟩,⟨(R Z1213 u96 96),Z4063,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z1988 71),Z2707⟩,⟨⟨(R u6 Z647 6),Z3823,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1426 u76 76) u96 96),(R (R Z4141 u48 48) u115 115),(R (R Z1426 u76 76) u96 96),(R (R Z1426 u76 76) u96 96)⟩,(R Z2195 u59 59),Z2820⟩,⟨⟨Z854,(R Z3928 u115 115),Z854,Z854⟩,Z1573,Z2359,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3446,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1073 6),Z4012,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1852,Z2547⟩,⟨⟨Z490,Z3670,Z490,Z490⟩,⟨(R Z1293 u58 58),Z4081,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2048,Z2753⟩,⟨⟨Z682,Z3862,Z682,Z682⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4157 u115 115),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2250,Z2859⟩,⟨⟨Z889,(R Z3944 u76 76),Z889,Z889⟩,(R (R u32 Z1612 32) u64 64),Z2379,(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z950 u115 115),Z3966,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1710,Z2416⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3521,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1122 7),Z4033,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1904 u69 69),Z2607⟩,⟨⟨Z552,Z3737,Z552,Z552⟩,⟨(R u123 Z1358 123),Z4113,(R u123 Z1358 123),(R u123 Z1358 123)⟩,Z2124,Z2783⟩,⟨⟨(R u71 Z729 71),Z3896,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,Z2289,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1003 u116 116),Z3982,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1745,Z2466⟩,⟨⟨(R u65 Z399 65),Z3574,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1158,Z4051,Z1158,Z1158⟩,(R u70 Z1950 70),(R u52 Z2661 52)⟩,⟨⟨Z619,Z3780,Z619,Z619⟩,⟨Z1390,Z4129,Z1390,Z1390⟩,(R (R Z2167 u105 105) u122 122),Z2803⟩,⟨⟨(R u1 Z802 1),Z3916,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1539 32),Z2334,Z3178⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3417,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1048,(R Z4000 u48 48),Z1048,Z1048⟩,Z1821,Z2487⟩,⟨⟨Z457,Z3623,Z457,Z457⟩,⟨(R u57 Z1225 57),Z4068,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1999 71),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3830,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1451 u61 61),(R Z4145 u48 48),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2223,Z2829⟩,⟨⟨Z866,Z3932,Z866,Z866⟩,(R Z1581 u96 96),Z2363,Z3231⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3467,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1086 70),(R Z4016 u76 76),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1869,(R u52 Z2557 52)⟩,⟨⟨Z512,Z3707,Z512,Z512⟩,⟨Z1309,Z4085,Z1309,Z1309⟩,Z2059,Z2757⟩,⟨⟨(R u7 Z694 7),Z3868,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u32 Z1484 32),Z4161,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2255,Z2887⟩,⟨⟨Z898,Z3948,Z898,Z898⟩,(R u1 Z1647 1),Z2393,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3301,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,Z3955,Z907,Z907⟩,Z1661,Z2399⟩,⟨⟨(R u71 Z308 71),Z3473,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),(R Z4022 u76 76),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1880,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z528,Z3716,Z528,Z528⟩,⟨(R (R Z1320 u89 89) u122 122),Z4102,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u57 Z2072 57),Z2762⟩,⟨⟨(R u7 Z703 7),Z3877,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1490,Z4166,Z1490,Z1490⟩,Z2266,Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3327,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u52 Z960 52),Z3971,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1722,Z2422⟩,⟨⟨Z368,Z3547,Z368,Z368⟩,⟨(R u7 Z1130 7),Z4039,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1923 6),(R u52 Z2650 52)⟩,⟨⟨Z599,Z3746,Z599,Z599⟩,⟨Z1379,Z4118,Z1379,Z1379⟩,(R Z2138 u58 58),Z2788⟩,⟨⟨(R u32 Z745 32),(R Z3903 u76 76),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1526,(R Z2302 u61 61),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1025 u5 5),Z3987,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1760,Z2472⟩,⟨⟨Z425,Z3591,Z425,Z425⟩,⟨(R u32 Z1178 32),Z4056,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1968 7),(R u52 Z2666 52)⟩,⟨⟨(R Z630 u69 69),Z3801,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1395,(R Z4134 u115 115),Z1395,Z1395⟩,Z2179,Z2808⟩,⟨⟨(R u1 Z811 1),Z3921,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1547,Z2346,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3432,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1056 u69 69),Z4005,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1843,(R u57 Z2499 57)⟩,⟨⟨(R Z473 u76 76),Z3635,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u57 Z1234 57),Z4073,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2005,Z2736⟩,⟨⟨(R u70 Z668 70),Z3840,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1462,Z4150,Z1462,Z1462⟩,Z2232,Z2841⟩,⟨⟨Z875,Z3937,Z875,Z875⟩,(R u32 Z1590 32),Z2369,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3312 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z3959,Z919,Z919⟩,(R (R Z1687 u105 105) u113 113),Z2409⟩,⟨⟨(R u71 Z312 71),Z3495,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),(R (R Z4026 u76 76) u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1886,(R u52 Z2595 52)⟩,⟨⟨Z537,Z3722,Z537,Z537⟩,⟨(R Z1344 u59 59),Z4106,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 Z2080 57),Z2770⟩,⟨⟨(R u71 Z714 71),Z3881,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1494 32),Z2277,Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3335,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z988,Z3975,Z988,Z988⟩,Z1730,Z2431⟩,⟨⟨(R u1 Z377 1),Z3563,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1146 71),Z4043,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1938 70),(R u52 Z2654 52)⟩,⟨⟨Z607,Z3753,Z607,Z607⟩,⟨Z1383,Z4122,Z1383,Z1383⟩,(R Z2143 u58 58),Z2793⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3907,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,(R Z1531 u96 96),Z2317,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3386,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1034,Z3993,Z1034,Z1034⟩,Z1774,Z2478⟩,⟨⟨Z437,Z3602,Z437,Z437⟩,⟨Z1196,Z4060,Z1196,Z1196⟩,(R u7 Z1977 7),Z2703⟩,⟨⟨(R u6 Z638 6),Z3811,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1416,Z4138,Z1416,Z1416⟩,(R Z2191 u59 59),Z2817⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3925,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1553,Z2356,Z3200⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),Z4009,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1849 u116 116),(R u57 Z2506 57)⟩,⟨⟨Z481,Z3660,Z481,Z481⟩,⟨Z1275,Z4078,Z1275,Z1275⟩,Z2042,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3859,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4154 u115 115),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2239,(R Z2854 u115 115)⟩,⟨⟨Z882,Z3941,Z882,Z882⟩,(R (R u32 Z1609 32) u64 64),Z2376,(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R Z3963 u48 48),Z929,Z929⟩,Z1701,Z2413⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3505,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1116 7),(R Z4030 u76 76),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1895,(R u52 Z2601 52)⟩,⟨⟨Z549,Z3729,Z549,Z549⟩,⟨(R Z1348 u59 59),Z4110,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2118,Z2780⟩,⟨⟨(R u71 Z723 71),Z3885,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,Z2283,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z88,Z3351,Z88,Z88⟩,⟨(R Z1000 u116 116),(R Z3979 u76 76),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1741,Z2462⟩,⟨⟨(R u1 Z386 1),Z3569,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1153 71),Z4047,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1946 70),(R u52 Z2658 52)⟩,⟨⟨Z613,Z3763,Z613,Z613⟩,⟨(R u32 Z1387 32),(R Z4126 u115 115),(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2161,Z2800⟩,⟨⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1536 32),(R (R Z2327 u105 105) u125 125),Z3097⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3408,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z3997,Z1041,Z1041⟩,(R Z1798 u115 115),Z2484⟩,⟨⟨Z446,Z3616,Z446,Z446⟩,⟨(R Z1215 u96 96),Z4065,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u71 Z1993 71),Z2710⟩,⟨⟨(R u6 Z648 6),Z3824,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1428,(R Z4142 u48 48),Z1428,Z1428⟩,(R Z2196 u59 59),Z2821⟩,⟨⟨Z856,Z3929,Z856,Z856⟩,Z1575,Z2360,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3447,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1074 6),Z4013,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1860,Z2548⟩,⟨⟨Z493,Z3686,Z493,Z493⟩,⟨(R Z1294 u58 58),(R Z4082 u48 48),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2049,Z2754⟩,⟨⟨Z686,Z3863,Z686,Z686⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,Z2251,(R u52 Z2871 52)⟩,⟨⟨Z892,Z3945,Z892,Z892⟩,(R (R u32 Z1613 32) u64 64),Z2380,(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,(R Z3967 u115 115),Z951,Z951⟩,Z1715,Z2418⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3522,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1905,Z2610⟩,⟨⟨Z553,Z3739,Z553,Z553⟩,⟨(R Z1369 u89 89),Z4114,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2128,Z2784⟩,⟨⟨(R u71 Z730 71),Z3897,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,(R Z2297 u61 61),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z3983,Z1004,Z1004⟩,Z1746,Z2467⟩,⟨⟨(R u65 Z405 65),Z3575,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,(R u70 Z1951 70),(R u52 Z2662 52)⟩,⟨⟨Z622,Z3786,Z622,Z622⟩,⟨Z1391,Z4130,Z1391,Z1391⟩,(R (R Z2168 u105 105) u122 122),Z2804⟩,⟨⟨(R u1 Z804 1),Z3917,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1540 32),Z2335,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3422,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1051 u69 69),Z4001,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1829,(R u57 Z2490 57)⟩,⟨⟨Z466,Z3627,Z466,Z466⟩,⟨(R u57 Z1226 57),(R Z4069 u48 48),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z2000 71),(R Z2725 u61 61)⟩,⟨⟨Z656,Z3833,Z656,Z656⟩,⟨(R Z1452 u61 61),(R Z4146 u48 48),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2225,Z2834⟩,⟨⟨Z868,Z3933,Z868,Z868⟩,(R Z1582 u96 96),Z2365,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3469,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1089 70),(R Z4017 u76 76),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1874 u5 5),Z2560⟩,⟨⟨(R Z521 u76 76),Z3708,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1312,Z4086,Z1312,Z1312⟩,Z2060,Z2758⟩,⟨⟨(R u7 Z695 7),Z3873,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u32 Z1485 32),Z4162,(R u32 Z1485 32),(R u32 Z1485 32)⟩,Z2257,Z2888⟩,⟨⟨Z900,Z3949,Z900,Z900⟩,(R u1 Z1650 1),Z2394,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3302,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,Z3956,Z909,Z909⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨(R u71 Z309 71),Z3488,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1099 70),(R Z4023 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1881,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z530,Z3718,Z530,Z530⟩,⟨Z1322,Z4103,Z1322,Z1322⟩,(R u57 Z2074 57),Z2764⟩,⟨⟨(R u7 Z704 7),Z3878,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1491,Z4167,Z1491,Z1491⟩,(R Z2273 u76 76),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3328,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u52 Z964 52),Z3972,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1724,Z2424⟩,⟨⟨(R u1 Z370 1),Z3550,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),(R Z4040 u48 48),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1924 6),(R u52 Z2651 52)⟩,⟨⟨(R Z601 u5 5),Z3749,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u32 Z1380 32),Z4119,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R Z2140 u58 58),Z2790⟩,⟨⟨(R u32 Z751 32),(R Z3904 u76 76),(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1528 u96 96),Z2304,(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨(R Z1027 u5 5),Z3988,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1763,Z2473⟩,⟨⟨Z431,Z3593,Z431,Z431⟩,⟨(R u32 Z1181 32),(R Z4057 u115 115),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1973 7),(R u52 Z2667 52)⟩,⟨⟨(R Z631 u69 69),Z3803,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1403,Z4135,Z1403,Z1403⟩,Z2183,Z2811⟩,⟨⟨(R u65 Z821 65),Z3922,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,Z2348,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3433,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1057,Z4006,Z1057,Z1057⟩,(R Z1846 u116 116),(R u57 Z2502 57)⟩,⟨⟨Z474,Z3641,Z474,Z474⟩,⟨(R u57 Z1235 57),Z4074,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2011,Z2742⟩,⟨⟨(R u70 Z670 70),Z3841,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1468,Z4151,Z1468,Z1468⟩,Z2233,Z2846⟩,⟨⟨Z876,Z3938,Z876,Z876⟩,(R u32 Z1598 32),Z2371,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3313 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z3960,Z921,Z921⟩,Z1693,Z2410⟩,⟨⟨(R u71 Z313 71),Z3498,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,(R Z4027 u76 76),Z1105,Z1105⟩,Z1889,(R u52 Z2597 52)⟩,⟨⟨Z540,Z3724,Z540,Z540⟩,⟨(R Z1345 u59 59),(R Z4107 u115 115),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2081 57),Z2771⟩,⟨⟨(R u71 Z717 71),Z3882,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1496 32),Z2278,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3337,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z989,Z3976,Z989,Z989⟩,Z1731,Z2432⟩,⟨⟨(R u1 Z379 1),Z3564,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4044,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1940 70),(R u52 Z2655 52)⟩,⟨⟨Z609,Z3754,Z609,Z609⟩,⟨Z1384,Z4123,Z1384,Z1384⟩,Z2154,Z2794⟩,⟨⟨(R (R Z790 u76 76) u96 96),Z3908,(R (R Z790 u76 76) u96 96),(R (R Z790 u76 76) u96 96)⟩,(R Z1533 u96 96),(R (R Z2323 u105 105) u125 125),(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3388,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1035,Z3994,Z1035,Z1035⟩,Z1777,Z2480⟩,⟨⟨Z440,Z3613,Z440,Z440⟩,⟨Z1202,Z4061,Z1202,Z1202⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨(R u6 Z642 6),Z3816,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1422 u76 76) u96 96),Z4139,(R (R Z1422 u76 76) u96 96),(R (R Z1422 u76 76) u96 96)⟩,(R Z2193 u59 59),Z2818⟩,⟨⟨Z845,Z3926,Z845,Z845⟩,Z1571,Z2357,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3443,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z4010,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1850 u116 116),Z2541⟩,⟨⟨Z484,Z3661,Z484,Z484⟩,⟨(R Z1291 u58 58),Z4079,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2043,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3860,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1478 u125 125),(R Z4155 u115 115),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2243,(R Z2857 u115 115)⟩,⟨⟨Z884,Z3942,Z884,Z884⟩,(R (R u32 Z1610 32) u64 64),Z2377,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z3964 u48 48),Z935,Z935⟩,Z1704,Z2414⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3517,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1118 7),(R Z4031 u76 76),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1900 u69 69),(R u52 Z2604 52)⟩,⟨⟨Z550,Z3733,Z550,Z550⟩,⟨(R u123 Z1355 123),Z4111,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z2121,Z2781⟩,⟨⟨(R u71 Z726 71),Z3886,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1506,Z2285,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3352,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1001 u116 116),(R Z3980 u76 76),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1742,Z2463⟩,⟨⟨Z391,Z3570,Z391,Z391⟩,⟨(R u71 Z1155 71),Z4048,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1947 70),(R u52 Z2659 52)⟩,⟨⟨Z616,Z3776,Z616,Z616⟩,⟨(R u32 Z1388 32),Z4127,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R (R Z2164 u105 105) u122 122),Z2801⟩,⟨⟨(R u1 Z798 1),Z3912,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1537 32),(R (R Z2328 u105 105) u125 125),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3412,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1043,Z3998,Z1043,Z1043⟩,Z1799,Z2485⟩,⟨⟨Z453,Z3619,Z453,Z453⟩,⟨(R u57 Z1220 57),Z4066,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1994 71),Z2713⟩,⟨⟨(R u6 Z650 6),Z3825,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1433,(R Z4143 u48 48),Z1433,Z1433⟩,(R u123 Z2202 123),Z2823⟩,⟨⟨Z860,Z3930,Z860,Z860⟩,Z1576,Z2361,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3458,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),Z4014,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1864,(R u52 Z2553 52)⟩,⟨⟨Z495,Z3689,Z495,Z495⟩,⟨(R Z1295 u58 58),Z4083,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2051,Z2755⟩,⟨⟨(R u7 Z688 7),Z3864,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1482 32),Z4159,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2252,(R u52 Z2872 52)⟩,⟨⟨Z894,Z3946,Z894,Z894⟩,Z1640,Z2381,(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,(R Z3968 u115 115),Z952,Z952⟩,Z1716,Z2419⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3524,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1126 7),Z4036,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1912 6),(R Z2620 u59 59)⟩,⟨⟨Z580,Z3741,Z580,Z580⟩,⟨Z1375,(R Z4115 u48 48),Z1375,Z1375⟩,Z2130,Z2785⟩,⟨⟨(R u71 Z732 71),Z3899,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,(R Z2299 u61 61),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,Z3984,Z1013,Z1013⟩,Z1748,Z2468⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3578,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u32 Z1168 32),Z4053,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1952,(R u52 Z2663 52)⟩,⟨⟨Z625,Z3787,Z625,Z625⟩,⟨(R u32 Z1392 32),Z4131,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R Z2169 u122 122),Z2805⟩,⟨⟨(R u1 Z806 1),Z3918,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1541 32),Z2336,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3424,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),Z4002,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1834,(R u57 Z2493 57)⟩,⟨⟨(R Z468 u76 76),Z3629,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1229 57),Z4070,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z2002 71),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3835,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1453 u61 61),(R Z4147 u115 115),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2226,Z2835⟩,⟨⟨Z871,Z3934,Z871,Z871⟩,(R Z1583 u96 96),Z2366,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3470,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1091 70),(R Z4018 u76 76),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1875 u5 5),(R Z2566 u58 58)⟩,⟨⟨(R Z522 u76 76),Z3710,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4087,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2061,Z2759⟩,⟨⟨(R u7 Z697 7),Z3874,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1486,Z4163,Z1486,Z1486⟩,Z2260,Z2893⟩,⟨⟨Z902,Z3950,Z902,Z902⟩,(R u1 Z1653 1),Z2395,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3304,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z3957,Z913,Z913⟩,(R u65 Z1673 65),(R Z2404 u48 48)⟩,⟨⟨(R u71 Z310 71),Z3489,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),(R (R Z4024 u48 48) u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1883,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z531,Z3719,Z531,Z531⟩,⟨Z1334,Z4104,Z1334,Z1334⟩,(R u57 Z2076 57),Z2767⟩,⟨⟨(R u7 Z706 7),Z3879,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1492 32),(R Z2274 u76 76),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3331,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z970 52),Z3973,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1725,Z2429⟩,⟨⟨(R u1 Z373 1),Z3553,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4041,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1925 6),(R u52 Z2652 52)⟩,⟨⟨(R Z602 u5 5),Z3750,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u32 Z1381 32),Z4120,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R Z2141 u58 58),Z2791⟩,⟨⟨(R Z761 u48 48),Z3905,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1529 u96 96),Z2306,Z3052⟩⟩,⟨⟨⟨Z161,Z3384,Z161,Z161⟩,⟨Z1031,Z3991,Z1031,Z1031⟩,Z1769,Z2475⟩,⟨⟨Z433,Z3595,Z433,Z433⟩,⟨Z1186,Z4058,Z1186,Z1186⟩,(R u7 Z1974 7),(R u52 Z2673 52)⟩,⟨⟨Z633,Z3805,Z633,Z633⟩,⟨Z1405,Z4136,Z1405,Z1405⟩,Z2185,Z2814⟩,⟨⟨(R u65 Z824 65),(R Z3923 u48 48),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,(R Z2351 u48 48),Z3198⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3437,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z4007,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1847,(R u57 Z2503 57)⟩,⟨⟨Z477,Z3651,Z477,Z477⟩,⟨Z1237,Z4075,Z1237,Z1237⟩,(R Z2033 u48 48),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3854,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1475 u89 89),Z4152,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2237,Z2847⟩,⟨⟨Z878,Z3939,Z878,Z878⟩,(R u32 Z1601 32),Z2372,(R u123 Z3242 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3314 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3961,Z925,Z925⟩,Z1695,Z2411⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3500,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1110,(R Z4028 u76 76),Z1110,Z1110⟩,Z1890,(R u52 Z2598 52)⟩,⟨⟨Z543,Z3725,Z543,Z543⟩,⟨(R Z1346 u59 59),Z4108,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2083 57),Z2776⟩,⟨⟨(R u71 Z720 71),Z3883,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),Z2280,(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3339,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z994,Z3977,Z994,Z994⟩,Z1733,Z2433⟩,⟨⟨(R u1 Z382 1),Z3566,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1150 71),Z4045,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1941 70),(R u52 Z2656 52)⟩,⟨⟨Z610,Z3756,Z610,Z610⟩,⟨Z1385,(R Z4124 u48 48),Z1385,Z1385⟩,Z2156,Z2796⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z3909,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,Z1534,(R (R Z2325 u105 105) u125 125),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z3995,Z1037,Z1037⟩,(R Z1795 u115 115),Z2482⟩,⟨⟨Z442,Z3614,Z442,Z442⟩,⟨(R Z1210 u96 96),Z4062,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1979,Z2706⟩,⟨⟨(R u6 Z644 6),Z3817,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1424 u76 76) u96 96),(R Z4140 u48 48),(R (R Z1424 u76 76) u96 96),(R (R Z1424 u76 76) u96 96)⟩,(R Z2194 u59 59),Z2819⟩,⟨⟨Z847,(R Z3927 u115 115),Z847,Z847⟩,Z1572,Z2358,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3445,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1071 6),Z4011,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1851 u116 116),(R u52 Z2542 52)⟩,⟨⟨Z486,Z3663,Z486,Z486⟩,⟨(R Z1292 u58 58),Z4080,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2045,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3861,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4156 u115 115),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2245 u48 48),(R Z2858 u115 115)⟩,⟨⟨Z886,(R Z3943 u76 76),Z886,Z886⟩,(R (R u32 Z1611 32) u64 64),Z2378,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z949 u115 115),Z3965,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1707,Z2415⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3519,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1120 7),Z4032,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1901 u69 69),Z2606⟩,⟨⟨Z551,Z3735,Z551,Z551⟩,⟨(R u123 Z1357 123),Z4112,(R u123 Z1357 123),(R u123 Z1357 123)⟩,Z2122,Z2782⟩,⟨⟨(R u71 Z727 71),Z3895,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2287,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3353,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1002 u116 116),Z3981,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1744,Z2464⟩,⟨⟨(R u65 Z396 65),Z3572,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),Z4049,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1949 70),(R u52 Z2660 52)⟩,⟨⟨Z618,Z3778,Z618,Z618⟩,⟨Z1389,Z4128,Z1389,Z1389⟩,(R (R Z2166 u105 105) u122 122),Z2802⟩,⟨⟨(R u1 Z800 1),Z3915,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1538 32),Z2329,Z3158⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3415,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1045,(R Z3999 u48 48),Z1045,Z1045⟩,Z1803,Z2486⟩,⟨⟨Z454,Z3620,Z454,Z454⟩,⟨(R u57 Z1223 57),Z4067,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3829,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1450 u61 61),(R Z4144 u48 48),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2218 u105 105),Z2824⟩,⟨⟨Z863,Z3931,Z863,Z863⟩,Z1578,Z2362,Z3211⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3465,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1077 6),(R Z4015 u76 76),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1866,(R u52 Z2554 52)⟩,⟨⟨Z496,Z3696,Z496,Z496⟩,⟨Z1307,(R Z4084 u115 115),Z1307,Z1307⟩,Z2054,Z2756⟩,⟨⟨(R u7 Z691 7),Z3866,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1483 32),Z4160,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2254,(R Z2883 u64 64)⟩,⟨⟨Z896,Z3947,Z896,Z896⟩,(R u1 Z1644 1),Z2382,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3324,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z957,Z3969,Z957,Z957⟩,Z1720,Z2420⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),Z4037,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1915 6),(R u52 Z2648 52)⟩,⟨⟨Z590,Z3742,Z590,Z590⟩,⟨(R u32 Z1376 32),Z4116,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2132,Z2786⟩,⟨⟨Z735,Z3900,Z735,Z735⟩,Z1517,(R Z2300 u61 61),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1019,Z3985,Z1019,Z1019⟩,Z1751,Z2469⟩,⟨⟨Z421,Z3579,Z421,Z421⟩,⟨(R u32 Z1172 32),Z4054,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1958,(R u52 Z2664 52)⟩,⟨⟨(R Z627 u69 69),Z3789,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u32 Z1393 32),(R Z4132 u48 48),(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2170,Z2806⟩,⟨⟨(R u1 Z808 1),Z3919,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1543 32),Z2337,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3425,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),(R Z4003 u115 115),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1836,(R u57 Z2496 57)⟩,⟨⟨(R Z469 u76 76),Z3632,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1231 57),(R Z4071 u115 115),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z2003 71),Z2729⟩,⟨⟨(R u70 Z664 70),Z3837,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1454 u61 61),Z4148,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2227,Z2836⟩,⟨⟨Z872,Z3935,Z872,Z872⟩,(R Z1584 u96 96),Z2367,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3471,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1093 70),(R Z4020 u76 76),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1876 u5 5),Z2586⟩,⟨⟨(R Z524 u76 76),Z3713,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4088,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u57 Z2067 57),Z2760⟩,⟨⟨(R u7 Z700 7),Z3875,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1487,Z4164,Z1487,Z1487⟩,Z2261,Z2899⟩,⟨⟨Z903,Z3951,Z903,Z903⟩,(R u1 Z1656 1),Z2396,Z3296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
