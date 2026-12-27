import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 206716306915384) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 12482723845) (lf 56628003282983) (lf 56628003282983)) (lf 11732696719070832476190) (lf 53332287332425)) (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 7315365933) (lf 1187864) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 9298167940976408625308)) (node (node (lf 47832446984211) (lf 3309881) (lf 47832446984211) (lf 47832446984211)) (node (lf 29140480991253) (lf 100067638165556) (lf 29140480991253) (lf 29140480991253)) (lf 129207314800843) (lf 6778560549)) (node (node (lf 4228112411) (lf 3359079) (lf 4228112411) (lf 4228112411)) (node (lf 864792845495992488) (lf 126458065109076) (lf 864792845495992488) (lf 864792845495992488)) (lf 5839151123) (lf 68726792429645))) (node (node (node (lf 1597587) (lf 16980484317) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 15435874309) (lf 127005875364007) (lf 127005875364007)) (lf 7084410014100092207262) (lf 123709622493385)) (node (node (lf 270353) (lf 3178773) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 14362484822) (lf 4228243495) (lf 4228243495)) (lf 98530627489893313900199942) (lf 122610245099727)) (node (node (lf 31338296188951) (lf 3342661) (lf 31338296188951) (lf 31338296188951)) (node (lf 828761849185206420) (lf 109963377180726) (lf 828761849185206420) (lf 828761849185206420)) (lf 13758980293) (lf 61029808136231)) (node (node (lf 1318945) (lf 3211631) (lf 1318945) (lf 1318945)) (node (lf 105015911276699) (lf 15705260138) (lf 105015911276699) (lf 105015911276699)) (lf 12544200349672429731908) (lf 16980484269))) (node (node (node (lf 581639) (lf 17114833145) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 11275395112) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 999920078253867162)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 17046839422) (lf 11879702697) (lf 11879702697)) (lf 1646665) (lf 53332690018385)) (node (node (lf 120407194820755) (lf 3244369) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 123157785346106) (lf 101717107859607) (lf 101717107859607)) (lf 7449731147) (lf 8120999977)) (node (node (lf 6644129827) (lf 3539321) (lf 6644129827) (lf 6644129827)) (node (lf 68723570810909) (lf 136354877866086) (lf 68723570810909) (lf 68723570810909)) (lf 1761367) (lf 16040943791))) (node (node (node (lf 9887797121271134814212) (lf 3162371) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 1785991) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 139103322218715)) (node (node (lf 46732801155093) (lf 3260715) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840787) (lf 17046683672) (lf 3959840787) (lf 3959840787)) (lf 972891882211819716) (lf 6778806339)) (node (node (lf 10537361557) (lf 3539287) (lf 10537361557) (lf 10537361557)) (node (lf 31339638497305) (lf 16913006716) (lf 31339638497305) (lf 31339638497305)) (lf 53331750412365) (lf 109411845445267746617638954)) (node (node (lf 99517145063587) (lf 3539327) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 999917878962176198) (lf 1958097)))) (node (node (node (node (lf 548871) (lf 8389615723) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 13422362629) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117051) (lf 48933972287513)) (node (node (lf 1302673) (lf 3178765) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 12080783412) (lf 15906218155) (lf 15906218155)) (lf 125908377247941) (lf 53332690001951)) (node (node (lf 84023517546408279781031942) (lf 3522875) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608782356) (lf 116560312827956) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1679437) (lf 15839568068)) (node (node (lf 6375858207) (lf 3178857) (lf 6375858207) (lf 6375858207)) (node (lf 1116998273120764072) (lf 139652204838996) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14295916739) (lf 16980484331))) (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 8486322024707362447494) (lf 16643981317) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588483047582) (lf 1008925627905638600)) (node (node (lf 1319057) (lf 3162391) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 15033573472) (lf 11879702695) (lf 11879702695)) (lf 127007083520195) (lf 140202699612319)) (node (node (lf 84628054252196339615170568) (lf 3342663) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772796951) (lf 123157516910646) (lf 31339772796951) (lf 31339772796951)) (lf 14832771277) (lf 15973802150)) (node (node (lf 10625756950164884652048) (lf 3359091) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 855787295844221098) (lf 125359358771296) (lf 855787295844221098) (lf 855787295844221098)) (lf 119311307530437) (lf 1957999))) (node (node (node (lf 1630343) (lf 17114800321) (lf 1630343) (lf 1630343)) (node (lf 828759099802173576) (lf 12214919222) (lf 828759099802173576) (lf 828759099802173576)) (lf 6644342851) (lf 1810525)) (node (node (lf 12013723795) (lf 3391779) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 12482723864) (lf 12953460909) (lf 12953460909)) (lf 48933703852103) (lf 12986944728738600517664)) (node (node (lf 981871590655615122) (lf 3277139) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552530086) (lf 136351925076026) (lf 855785096552530086) (lf 855785096552530086)) (lf 100949364644900102929465414) (lf 1621351947657871400)) (node (node (lf 12013838499) (lf 3391869) (lf 12013838499) (lf 12013838499)) (node (lf 106115557187757) (lf 138554169589866) (lf 106115557187757) (lf 106115557187757)) (lf 52232641470487) (lf 17114718415))) (node (node (node (lf 1286277) (lf 3227907) (lf 1286277) (lf 1286277)) (node (lf 129205167055019) (lf 15301927012) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 121510733455517)) (node (node (lf 117108525670547) (lf 3375413) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 12886278184) (lf 12148170899) (lf 12148170899)) (lf 972891882211803272) (lf 6913024035)) (node (node (lf 12684894365) (lf 3277151) (lf 12684894365) (lf 12684894365)) (node (lf 11511308765289750265880) (lf 14631370824) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14027448525) (lf 131407546245323)) (node (node (lf 125906229436579) (lf 139269) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401632412) (lf 999917328870719638) (lf 15906513073)))) (node (node (node (node (lf 9518817198302440767492) (lf 8255266875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 14362001413) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 66526963769369)) (node (node (lf 1433735) (lf 3293453) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 12483436602) (lf 15906218149) (lf 15906218149)) (lf 8412670172896167501956) (lf 69825364418591)) (node (node (lf 118209782210711) (lf 3211583) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973740197) (lf 125356405981236) (lf 101716973740197) (lf 101716973740197)) (lf 5436448837) (lf 129757741613220)) (node (node (lf 14966595743) (lf 3359083) (lf 14966595743) (lf 14966595743)) (node (lf 33539064487979) (lf 126458199326806) (lf 33539064487979) (lf 33539064487979)) (lf 14430134419) (lf 130307900350669))) (node (node (node (lf 1122437) (lf 1720444884832075870) (lf 1122437) (lf 1122437)) (node (lf 3825541157) (lf 17046683653) (lf 3825541157) (lf 3825541157)) (lf 12953575609) (lf 122610379350227)) (node (node (lf 1543675923) (lf 3375385) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 15436226662) (lf 12819226795) (lf 12819226795)) (lf 118211393151171) (lf 8265145767599913156766)) (node (node (lf 1270031589472165906) (lf 3162443) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11437260579666835947558) (lf 136351656640566) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906611405) (lf 130857387475110)) (node (node (lf 1008894837821505680) (lf 3539315) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 855786745484361882) (lf 138553498501216) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311307415701) (lf 69826438324271))) (node (node (node (lf 79791760605864921497911300) (lf 16980582593) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 1572999) (lf 58827831894059) (lf 58827831894059)) (lf 5570650179) (lf 68725987057741)) (node (node (lf 7748434236364146507923) (lf 3227941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 14362001432) (lf 3691421747) (lf 3691421747)) (lf 114912455614661) (lf 15101321437)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (node (lf 855784546461073558) (lf 14228652116) (lf 855784546461073558) (lf 855784546461073558)) (lf 13893198023) (lf 61030211084387)) (node (node (lf 801734203301724323) (lf 3506557) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 103916399665309) (lf 139654889193596) (lf 103916399665309) (lf 103916399665309)) (lf 12617996333166656897046) (lf 131407411994799))) (node (node (node (lf 1679517) (lf 3326211) (lf 1679517) (lf 1679517)) (node (lf 1053944578930204834) (lf 15704580202) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97926681079912863791333380) (lf 139103322218709)) (node (node (lf 954848892909928580) (lf 3506485) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 14631108648) (lf 12550824099) (lf 12550824099)) (lf 113813212455107) (lf 1876069)) (node (node (lf 14832607389) (lf 3440993) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297269) (lf 128656283091016) (lf 136901614297269) (lf 136901614297269)) (lf 14027432137) (lf 130857723322538)) (node (node (lf 125906229502117) (lf 196613) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148527) (lf 66526426882133) (lf 1007667)))) (node (node (node (node (lf 1204359) (lf 1711436586065690716) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 15033171973) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 136903762043093)) (node (node (lf 1695919) (lf 3244303) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 13422960712) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 140202833862875)) (node (node (lf 963870386419851398) (lf 3547567) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101716973625493) (lf 138550545711156) (lf 101716973625493) (lf 101716973625493)) (lf 7315497029) (lf 7449927751)) (node (node (lf 12819095703) (lf 3178861) (lf 12819095703) (lf 12819095703)) (node (lf 94905178115550791936065562) (lf 139652339056726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 51132995624981) (lf 16980484325))) (node (node (node (lf 1105927) (lf 1720444884026638398) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 1187975) (lf 92919941079177) (lf 92919941079177)) (lf 12953559201) (lf 121510733373595)) (node (node (lf 3422740499) (lf 3162395) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 16644186232) (lf 16040583343) (lf 16040583343)) (lf 7896134315035445444742) (lf 9371950412022486253726)) (node (node (lf 102814874558611) (lf 3490125) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 109963645616186) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6376005711) (lf 8121016393)) (node (node (lf 2617548835) (lf 3424633) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 136354743648356) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573217428) (lf 13503584176538181550126))) (node (node (node (lf 368657) (lf 2040001) (lf 368657) (lf 368657)) (node (lf 96218878664867) (lf 14228185172) (lf 96218878664867) (lf 96218878664867)) (lf 13624729795) (lf 12839366271999003951132)) (node (node (lf 29139004465171) (lf 3424553) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 15435874328) (lf 3959873587) (lf 3959873587)) (lf 114912455614601) (lf 15101272225)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136309) (lf 15302393956) (lf 66524279136309) (lf 66524279136309)) (lf 16040714439) (lf 61030076801067)) (node (node (lf 29140078370853) (lf 3408255) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 122610110881991) (lf 140203773452463))) (node (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (node (lf 4094009387) (lf 16912539772) (lf 4094009387) (lf 4094009387)) (lf 117111478853827) (lf 9298167940976811344076)) (node (node (lf 47830433718291) (lf 3424567) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538930286643) (lf 128654135607336) (lf 33538930286643) (lf 33538930286643)) (lf 129206375243971) (lf 59930162520101)) (node (node (lf 2214846487) (lf 3260771) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703145) (lf 117661971955796) (lf 106115288703145) (lf 106115288703145)) (lf 5839167571) (lf 1941613)) (node (node (lf 8412526040113757855876) (lf 12080021509) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705567) (lf 53332287348761) (lf 1666398938913718322))))) (node (node (node (node (node (lf 286725) (lf 16711884985) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 12483338298) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405495) (lf 66526963769429)) (node (node (lf 647199) (lf 3211529) (lf 647199) (lf 647199)) (node (lf 11879686315) (lf 11274616849) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 1826911)) (node (node (lf 47832447049751) (lf 3359035) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538930286629) (lf 102266661453876) (lf 33538930286629) (lf 33538930286629)) (lf 129207314768067) (lf 59930162274341)) (node (node (lf 6375596059) (lf 3408231) (lf 6375596059) (lf 6375596059)) (node (lf 1116998273120780468) (lf 128657088397396) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 12470386349580669698066) (lf 68726792429613))) (node (node (node (lf 1597603) (lf 16980484285) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 15436128358) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751548590) (lf 136904298930389)) (node (node (lf 401425) (lf 3195157) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 1785873) (lf 7449468967) (lf 7449468967)) (lf 98531217785703672605851654) (lf 140202699612375)) (node (node (lf 31338296188949) (lf 3162439) (lf 31338296188949) (lf 31338296188949)) (node (lf 846776247694688404) (lf 116560447045686) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 53328528793625) (lf 3285391) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911211163) (lf 16644784248) (lf 105015911211163) (lf 105015911211163)) (lf 12544200349672429731860) (lf 139104127590605))) (node (node (node (lf 1122439) (lf 2089213) (lf 1122439) (lf 1122439)) (node (lf 828759099802173604) (lf 12080021511) (lf 828759099802173604) (lf 828759099802173604)) (lf 4765294659) (lf 999920078253801626)) (node (node (lf 12013707411) (lf 3211553) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 11274616856) (lf 12953460911) (lf 12953460911)) (lf 44535120453701) (lf 53332689952801)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841255) (lf 125356808634426) (lf 105015642841255) (lf 105015642841255)) (lf 6375989319) (lf 6778593321)) (node (node (lf 87650737709102135901454371) (lf 3187075) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11658617006051033448476) (lf 138553901154406) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 48934106587207) (lf 17114718439))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (node (lf 129205167038635) (lf 15033171975) (lf 129205167038635) (lf 129205167038635)) (lf 46734412128323) (lf 123709890977949)) (node (node (lf 46732801187861) (lf 3309867) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 98967321215016) (lf 12282405043) (lf 12282405043)) (lf 936859236700815496) (lf 6778806307)) (node (node (lf 12684861595) (lf 3178845) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119913) (lf 17047224446) (lf 66524279119913) (lf 66524279119913)) (lf 53331750412361) (lf 109412288176133265261412394)) (node (node (lf 125905424130211) (lf 57349) (lf 125905424130211) (lf 125905424130211)) (lf 7084401006900703232156) (lf 999917878962176150) (lf 1958065)))) (node (node (node (node (lf 286739) (lf 8389615675) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 13422862408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 66526426865689)) (node (node (lf 1433745) (lf 3195149) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 12214255633) (lf 11879686309) (lf 11879686309)) (lf 7822338331541218279556) (lf 69825498701903)) (node (node (lf 100615985488019) (lf 3178813) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363446580124630417428) (lf 117659824472116) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 15839568036)) (node (node (lf 10805829787) (lf 3211625) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 14631485526) (lf 1531963) (lf 1531963)) (lf 14295916691) (lf 15906726093))) (node (node (node (lf 172037) (lf 69827243663455) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 16644087928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371806279240076607646) (lf 1117015867454570708)) (node (node (lf 1450129) (lf 3211543) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 15301640209) (lf 12819243183) (lf 12819243183)) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 84628054252200188107210760) (lf 3375433) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638307680295) (lf 125356540198966) (lf 34638307680295) (lf 34638307680295)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 106113677910173) (lf 3391859) (lf 106113677910173) (lf 106113677910173)) (node (lf 855787295844221082) (lf 126458870415456) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330785941) (lf 69826438324327))) (node (node (node (lf 1122313) (lf 2089185) (lf 1122313) (lf 1122313)) (node (lf 828759099802157192) (lf 12482723847) (lf 828759099802157192) (lf 828759099802157192)) (lf 5033746499) (lf 53332555767885)) (node (node (lf 14161207443) (lf 3506467) (lf 14161207443) (lf 14161207443)) (node (lf 12953460905) (lf 1572888) (lf 12953460905) (lf 12953460905)) (lf 5436416071) (lf 12986944728738600452128)) (node (node (lf 981886983818403986) (lf 3342675) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855785096552530070) (lf 138550948364346) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027448523) (lf 1621361843396739112)) (node (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187741) (lf 139653681234026) (lf 106115557187741) (lf 106115557187741)) (lf 47834326425623) (lf 17114718383))) (node (node (node (lf 1417349) (lf 3260675) (lf 1417349) (lf 1417349)) (node (lf 129205167022243) (lf 15435874311) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 139103053766861)) (node (node (lf 117110136283283) (lf 3391797) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 109962437656616) (lf 12550856883) (lf 12550856883)) (lf 1663051) (lf 7181459523)) (node (node (lf 14832378013) (lf 3318163) (lf 14832378013) (lf 14832378013)) (node (lf 11511308765289616048152) (lf 123158724870216) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 14027448521) (lf 130307900137643)) (node (node (lf 99517413531813) (lf 1187845) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 1777753) (lf 130857723101360)))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 14362386518) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 66526426767385)) (node (node (lf 1695879) (lf 3326221) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 1572881) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 12913153249393488019486)) (node (node (lf 819742003734659206) (lf 3277119) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103915996995749) (lf 126455917625396) (lf 103915996995749) (lf 103915996995749)) (lf 6241787981) (lf 1892455)) (node (node (lf 10671579287) (lf 3391851) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115755) (lf 128657222615126) (lf 34638576115755) (lf 34638576115755)) (lf 14698569923) (lf 130307900350637))) (node (node (node (lf 1220741) (lf 1720444884832075838) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 17046741118) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12953575601) (lf 122610379350219)) (node (node (lf 1812111379) (lf 3408153) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 15704342545) (lf 16040452267) (lf 16040452267)) (lf 127007486173379) (lf 9371954918371161194654)) (node (node (lf 87421711769747) (lf 3195211) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835947542) (lf 138550679928886) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8707854109071898132676) (lf 8121016421)) (node (node (lf 1008911880453079184) (lf 3252619) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1548349) (lf 139653010145376) (lf 1548349) (lf 1548349)) (lf 121510330671253) (lf 69826438291535))) (node (node (node (lf 756683911430455428) (lf 2072801) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827831861283) (lf 13422362631) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 68725987057693)) (node (node (lf 1220629) (lf 3309861) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 1785880) (lf 3959857203) (lf 3959857203)) (lf 119310502125765) (lf 15101321433)) (node (node (lf 6241361947) (lf 3490133) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 14362869846) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 61030211084331)) (node (node (lf 1351717) (lf 3539325) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 12617969311018801217558) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 16643981319) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681115941660810297348) (lf 123709890928797)) (node (node (lf 954862087049461892) (lf 3522869) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824083) (lf 123156577386536) (lf 12550824083) (lf 12550824083)) (lf 120410416455883) (lf 7315693667)) (node (node (lf 8117414157133615939732) (lf 3490145) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719529) (lf 136352864600136) (lf 106115288719529) (lf 106115288719529)) (lf 15101206729) (lf 1071986469458493610)) (node (node (lf 6641602578041397330052) (lf 1089560) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148511) (lf 48934106603545) (lf 811091)))) (node (node (node (node (lf 1335431) (lf 1711436586065690684) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 15033475168) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 123709622509769)) (node (node (lf 927837191354318982) (lf 3260687) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 14227767313) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 123710025195679)) (node (node (lf 18143619768341) (lf 3178821) (lf 18143619768341) (lf 18143619768341)) (node (lf 103915996881045) (lf 139650057355316) (lf 103915996881045) (lf 103915996881045)) (lf 7315628109) (lf 7449927719)) (node (node (lf 14966579351) (lf 3309933) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124557991190806554) (lf 15034171488) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 46734814781461) (lf 15906676941))) (node (node (node (lf 73735) (lf 14093884496544365527102) (lf 73735) (lf 73735)) (node (lf 101716705222823) (lf 196615) (lf 101716705222823) (lf 101716705222823)) (lf 12953526449) (lf 122610245001371)) (node (node (lf 5570224147) (lf 3195163) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 16912449553) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486430125394151096454) (lf 1843297)) (node (node (lf 120407060603027) (lf 3490127) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957927) (lf 116560715481146) (lf 101717107957927) (lf 101717107957927)) (lf 7449747535) (lf 8121016361)) (node (node (lf 2885984291) (lf 3449251) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860077) (lf 138553766936676) (lf 68723570860077) (lf 68723570860077)) (lf 972894631594852500) (lf 16040943847))) (node (node (node (lf 630801) (lf 16711950529) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 14362001415) (lf 102816082665643) (lf 102816082665643)) (lf 14161600707) (lf 12839492372788570325020)) (node (node (lf 46732801122323) (lf 3457321) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405347) (lf 15704342552) (lf 3691405347) (lf 3691405347)) (lf 119310502125705) (lf 8302034753247350751392)) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (node (lf 31339772715033) (lf 15436611686) (lf 31339772715033) (lf 31339772715033)) (lf 16040845519) (lf 58830516477995)) (node (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138589) (lf 122610110881943) (lf 9372022478413690945710))) (node (node (node (lf 647185) (lf 3514795) (lf 647185) (lf 647185)) (node (lf 7315234859) (lf 17046683655) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 9298167940976811344028)) (node (node (lf 30238650343447) (lf 3506487) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579221) (lf 136350717116456) (lf 31339638579221) (lf 31339638579221)) (lf 129207314784459) (lf 55531981545509)) (node (node (lf 4228128799) (lf 3309923) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184565) (lf 14631469140) (lf 136902151184565) (lf 136902151184565)) (lf 5704933443) (lf 68726792478821)) (node (node (lf 1368103) (lf 12080685108) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 66526426882121) (lf 1728691))))) (node (node (node (node (node (lf 155655) (lf 16711876792) (lf 155655) (lf 155655)) (node (lf 30239724199971) (lf 1572869) (lf 30239724199971) (lf 30239724199971)) (lf 106115691405487) (lf 53332287332377)) (node (node (lf 647215) (lf 3227913) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 11275477032) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 53332690001999)) (node (node (lf 84022336846697872777953286) (lf 3391803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661720085) (lf 12886376500) (lf 33538661720085) (lf 33538661720085)) (lf 981897982156300482) (lf 13134568224772871192612)) (node (node (lf 4228112407) (lf 3424615) (lf 4228112407) (lf 4228112407)) (node (lf 1116994424628740264) (lf 136353669906516) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 14430150867) (lf 13429720636300764741676))) (node (node (node (lf 873787397950718084) (lf 16980353213) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 15704342533) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548574) (lf 136903762026697)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 1786001) (lf 7449600047) (lf 7449600047)) (lf 98531217821732469624815622) (lf 122610245099679)) (node (node (lf 84628054144109948558278664) (lf 3211591) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 846777897163456660) (lf 117659958689846) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 131407143297191)) (node (node (lf 53328528777241) (lf 3309935) (lf 53328528777241) (lf 53328528777241)) (node (lf 102816351084699) (lf 16913219708) (lf 102816351084699) (lf 102816351084699)) (lf 12544182333624451366932) (lf 139104127590573))) (node (node (node (lf 1237127) (lf 17114833089) (lf 1237127) (lf 1237127)) (node (lf 792726454291169416) (lf 12080701492) (lf 792726454291169416) (lf 792726454291169416)) (lf 5033730115) (lf 990912328639266970)) (node (node (lf 14161191059) (lf 3244321) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766697) (lf 12080021528) (lf 106114751766697) (lf 106114751766697)) (lf 48933166964805) (lf 53332555800657)) (node (node (lf 120409073868947) (lf 3162451) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 126456320278586) (lf 105015642841239) (lf 105015642841239)) (lf 7449731143) (lf 8120770601)) (node (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (node (lf 11658900734477227884572) (lf 139653412798566) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 52232775720983) (lf 16040911055))) (node (node (node (lf 1417361) (lf 3195139) (lf 1417361) (lf 1417361)) (node (lf 102816082649251) (lf 15033491552) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 83418980732527781374738436) (lf 3178801) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 100066832859176) (lf 12550840499) (lf 12550840499)) (lf 972888033719779464) (lf 7181492323)) (node (node (lf 14832345243) (lf 3277149) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119897) (lf 116561655005256) (lf 66524279119897) (lf 66524279119897)) (lf 53331750395977) (lf 109412288167125515646877738)) (node (node (lf 99517413499043) (lf 1105925) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697964) (lf 972895731106496662) (lf 1941713)))) (node (node (node (node (lf 548883) (lf 8523833451) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 14227767301) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 106115691372703) (lf 66526963769417)) (node (node (lf 1695889) (lf 3244301) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 12215001142) (lf 12685025453) (lf 12685025453)) (lf 8412634141899923931268) (lf 69825498701855)) (node (node (lf 118208171532435) (lf 3277117) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464594523139899412) (lf 14631206964) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 15369535652)) (node (node (lf 10805829783) (lf 3228009) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399027) (lf 123159664394326) (lf 34638710399027) (lf 34638710399027)) (lf 14698602707) (lf 15906726061))) (node (node (node (lf 303109) (lf 69827243663423) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 16912449541) (lf 1384489) (lf 1384489)) (lf 12953575613) (lf 1117015867454570696)) (node (node (lf 1712273) (lf 3227927) (lf 1712273) (lf 1712273)) (node (lf 16040468655) (lf 15302008932) (lf 16040468655) (lf 16040468655)) (lf 127007486189767) (lf 140202699579551)) (node (node (lf 84628054252200188107194376) (lf 3424585) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638307680279) (lf 126456051843126) (lf 34638307680279) (lf 34638307680279)) (lf 14832738501) (lf 15503769766)) (node (node (lf 123708011454621) (lf 3424627) (lf 123708011454621) (lf 123708011454621)) (node (lf 855787295844155546) (lf 128657893703776) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237829) (lf 61030076833839))) (node (node (node (lf 40134926082057) (lf 2089153) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 12483354682) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 68725987057749)) (node (node (lf 12013756563) (lf 3522851) (lf 12013756563) (lf 12013756563)) (node (lf 7084346957107568115856) (lf 13422362648) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5973286983) (lf 12986944728738332016672)) (node (node (lf 1286173) (lf 3375445) (lf 1286173) (lf 1286173)) (node (lf 828762948696850582) (lf 139650460008506) (lf 828762948696850582) (lf 828762948696850582)) (lf 14027448519) (lf 1621361843262521384)) (node (node (lf 12013854883) (lf 3441021) (lf 12013854883) (lf 12013854883)) (node (lf 139101174472891) (lf 138555109113976) (lf 139101174472891) (lf 139101174472891)) (lf 52232641372183) (lf 140203773485287))) (node (node (node (lf 1679493) (lf 3285391) (lf 1679493) (lf 1679493)) (node (lf 837765199746654370) (lf 15436144742) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 139103053766813)) (node (node (lf 117110136348821) (lf 3424565) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 116559507521576) (lf 12282388643) (lf 12282388643)) (lf 58829040083011) (lf 7181459491)) (node (node (lf 12684861589) (lf 3375457) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719541) (lf 125357748158536) (lf 106115288719541) (lf 106115288719541)) (lf 15101206735) (lf 131407411765419)) (node (node (lf 125905692598437) (lf 1089553) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 53332287348821) (lf 1007715)))) (node (node (node (node (lf 1335429) (lf 68727731888189) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 1785861) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 123709622509781)) (node (node (lf 1433759) (lf 3162383) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 1573009) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 43435608825923) (lf 123710025195735)) (node (node (lf 963857191810515078) (lf 3309887) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 99517816152213) (lf 128654940913716) (lf 99517816152213) (lf 99517816152213)) (lf 7315529805) (lf 7449927779)) (node (node (lf 12819095707) (lf 3441003) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124558541550665770) (lf 136353804124246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14698569875) (lf 139104127639757))) (node (node (node (lf 1351813) (lf 1720444884831944766) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 1187847) (lf 97318121824421) (lf 97318121824421)) (lf 12953559225) (lf 122610379350171)) (node (node (lf 5570207763) (lf 3424537) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 15704662122) (lf 12819226791) (lf 12819226791)) (lf 127008023044291) (lf 9371954918371161129118)) (node (node (lf 102815008792731) (lf 3342667) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437233557518980268054) (lf 139650191573046) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1695823) (lf 6913040457)) (node (node (lf 1008911880453062800) (lf 3375481) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 33539064504365) (lf 126459138850916) (lf 33539064504365) (lf 33539064504365)) (lf 990910679573217476) (lf 69826438291503))) (node (node (node (lf 900799099506311300) (lf 2072769) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994520702001000833058) (lf 13422878792) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 68725718556749)) (node (node (lf 29138736029715) (lf 3211559) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187619) (lf 15033171992) (lf 3557187619) (lf 3557187619)) (lf 110514274869385) (lf 15101321425)) (node (node (lf 2214830101) (lf 3539285) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813353) (lf 1786048) (lf 31339772813353) (lf 31339772813353)) (lf 16040714443) (lf 59930565173323)) (node (node (lf 29139809902627) (lf 3359103) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 12617996333166656798742) (lf 140203773485231))) (node (node (node (lf 918828892453732484) (lf 3416479) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 16644104312) (lf 1417261) (lf 1417261)) (lf 97926681115943859833552900) (lf 139103053717709)) (node (node (lf 1237015) (lf 3359031) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 125355600674856) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129206509478091) (lf 6778806309)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (node (lf 136902151184567) (lf 138551887888456) (lf 136902151184567) (lf 136902151184567)) (lf 8265082710607389065360) (lf 129758144315562)) (node (node (lf 8412490009117514285188) (lf 11274616837) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705591) (lf 53332287348809) (lf 811059)))) (node (node (node (node (lf 1597575) (lf 1711436586065559612) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 15301640197) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 136904298930391)) (node (node (lf 1187857) (lf 3293455) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 14228267092) (lf 4228243499) (lf 4228243499)) (lf 56630687883331) (lf 123710025162959)) (node (node (lf 31337759301653) (lf 3195205) (lf 31337759301653) (lf 31337759301653)) (node (lf 846777897163571364) (lf 102266795671606) (lf 846777897163571364) (lf 846777897163571364)) (lf 100344827939109294114947140) (lf 61029808365639)) (node (node (lf 14966841503) (lf 3342701) (lf 14966841503) (lf 14966841503)) (node (lf 105016045559979) (lf 15302606948) (lf 105016045559979) (lf 105016045559979)) (lf 51133264076821) (lf 15906676909))) (node (node (node (lf 188423) (lf 17114587327) (lf 188423) (lf 188423)) (node (lf 101716168335497) (lf 1105944) (lf 101716168335497) (lf 101716168335497)) (lf 12953526433) (lf 120410684874907)) (node (node (lf 5570256915) (lf 3244315) (lf 5570256915) (lf 5570256915)) (node (lf 1369121227842879504) (lf 16912621692) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 8486466157489772093574) (lf 53332690051161)) (node (node (lf 120409073885339) (lf 3178833) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091751) (lf 117660227125306) (lf 105015777091751) (lf 105015777091751)) (lf 5302214727) (lf 6912811049)) (node (node (lf 6644080675) (lf 3473785) (lf 6644080675) (lf 6644080675)) (node (lf 68723570860061) (lf 139653278580836) (lf 68723570860061) (lf 68723570860061)) (lf 990909030104334484) (lf 17114718443))) (node (node (node (lf 237573) (lf 1843393) (lf 237573) (lf 237573)) (node (lf 129204361732267) (lf 14362402902) (lf 129204361732267) (lf 129204361732267)) (lf 14161633475) (lf 123709890978005)) (node (node (lf 29139004497941) (lf 3162411) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405331) (lf 16643981336) (lf 3691405331) (lf 3691405331)) (lf 119311039013061) (lf 6913040483)) (node (node (lf 6241624093) (lf 3473751) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136297) (lf 15705047146) (lf 66524279136297) (lf 66524279136297)) (lf 8781650092566125297862) (lf 109412288176133265261609034)) (node (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472885) (lf 119311441649815) (lf 1958125))) (node (node (node (lf 385031) (lf 3547567) (lf 385031) (lf 385031)) (node (lf 4094009381) (lf 17046757502) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 9298167940976811278492)) (node (node (lf 47830836387863) (lf 3522871) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538661834789) (lf 138549740404776) (lf 33538661834789) (lf 33538661834789)) (lf 120410416439491) (lf 7315693637)) (node (node (lf 6375612447) (lf 3391845) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280873) (lf 123159530176596) (lf 136901614280873) (lf 136901614280873)) (lf 5704933395) (lf 68726792478797)) (node (node (lf 56627600613411) (lf 12214255621) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672799) (lf 48934106505241) (lf 1720498))))) (node (node (node (node (node (lf 286727) (lf 8523849851) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 1572997) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405471) (lf 66526426865737)) (node (node (lf 9961593105864873607174) (lf 3326217) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 12080021521) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 69825498701911)) (node (node (lf 84023517438318590189256710) (lf 3440955) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608782372) (lf 109963242962996) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053955576194228418) (lf 130307497435301)) (node (node (lf 6375596055) (lf 3457383) (lf 6375596055) (lf 6375596055)) (node (lf 1116998273120780456) (lf 138552693194836) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 14698586323) (lf 15906726117))) (node (node (node (lf 1089541) (lf 139104060407996) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 15704563818) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588751483038) (lf 9150593986187843240136)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 15033171985) (lf 11879702699) (lf 11879702699)) (lf 118210990497987) (lf 140202699612367)) (node (node (lf 84628054252200188107210772) (lf 3227975) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1499191) (lf 14631223350) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 15973802182)) (node (node (lf 10625473221738958618640) (lf 3482023) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7010609527555859234970) (lf 17047437438) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 12544200349672429617172) (lf 9298226494919463764140))) (node (node (node (lf 1368199) (lf 2089209) (lf 1368199) (lf 1368199)) (node (lf 828755251310133384) (lf 12214255623) (lf 828755251310133384) (lf 828755251310133384)) (lf 5570601027) (lf 999919527894007962)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 11879686313) (lf 12214255640) (lf 11879686313) (lf 11879686313)) (lf 4899528773) (lf 12986944728738600517712)) (node (node (lf 837756402579759250) (lf 3227987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 128655343566906) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 1621361843396968520)) (node (node (lf 11476967587) (lf 3375485) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187765) (lf 136355146301546) (lf 106115557187765) (lf 106115557187765)) (lf 52232641470535) (lf 16040911023))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 15301640199) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 139103053766869)) (node (node (lf 99516339626131) (lf 3309873) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 102265856147496) (lf 12148170915) (lf 12148170915)) (lf 972891882211819656) (lf 6913024067)) (node (node (lf 10805813397) (lf 3342685) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 117661166649416) (lf 66524279021593) (lf 66524279021593)) (lf 12396576851988690042896) (lf 109412288176132714901618730)) (node (node (lf 125905692565667) (lf 1089543) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697948) (lf 999917878962077846) (lf 1941681)))) (node (node (node (node (lf 548899) (lf 8523833403) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 14228168788) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 53332287234073)) (node (node (lf 1302663) (lf 3260685) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 12482723857) (lf 12684992677) (lf 12684992677)) (lf 8412670172895966150788) (lf 69825364418639)) (node (node (lf 118209782145171) (lf 3162431) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608667668) (lf 123157382692916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 129757741613220)) (node (node (lf 12819112095) (lf 3309929) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399019) (lf 125358687682646) (lf 34638710399019) (lf 34638710399019)) (lf 14430134467) (lf 139104127639781))) (node (node (node (lf 565253) (lf 69826438225983) (lf 565253) (lf 565253)) (node (lf 22542605918217) (lf 16912523388) (lf 22542605918217) (lf 22542605918217)) (lf 106115691389105) (lf 1117015867454554312)) (node (node (lf 1204243) (lf 3277079) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 15435874321) (lf 11745452199) (lf 11745452199)) (lf 127008023060679) (lf 9371954918371161194702)) (node (node (lf 1269787) (lf 3457353) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (lf 15906480325) (lf 130857387475110)) (node (node (lf 864779649745649808) (lf 3506547) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 846779546229620890) (lf 136354475212896) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510599237781) (lf 69826438324303))) (node (node (node (lf 79791760533807327459983364) (lf 2072825) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827026554915) (lf 1572871) (lf 58827026554915) (lf 58827026554915)) (lf 6644359235) (lf 53332555767837)) (node (node (lf 14161240211) (lf 3195173) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 14227767320) (lf 1466419) (lf 1466419)) (lf 99135164195684672269221896) (lf 12986944727638820388896)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552431766) (lf 13423345736) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966989007) (lf 1925227)) (node (node (lf 12013887651) (lf 3473789) (lf 12013887651) (lf 12013887651)) (node (lf 103916399665325) (lf 139654620758136) (lf 103916399665325) (lf 103916399665325)) (lf 12617996333166656897094) (lf 131407411994831))) (node (node (node (lf 1417373) (lf 3293443) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 15704342535) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926090784102505085681668) (lf 123709890928845)) (node (node (lf 810733704834072708) (lf 3473717) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388627) (lf 117659019165736) (lf 12282388627) (lf 12282388627)) (lf 1486230763086635074) (lf 106993846205060452603936802)) (node (node (lf 14832345237) (lf 3408225) (lf 14832345237) (lf 14832345237)) (node (lf 101717107974313) (lf 126457259802696) (lf 101717107974313) (lf 101717107974313)) (lf 123709085556937) (lf 130857723322570)) (node (node (lf 125906229469349) (lf 1187973) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 48934106603593) (lf 1007699)))) (node (node (node (node (lf 1597573) (lf 68726792364093) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 1785989) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 119311441764553)) (node (node (lf 1695903) (lf 3211535) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 13422362641) (lf 1433647) (lf 1433647)) (lf 47833655337027) (lf 123710025195727)) (node (node (lf 963870385950048390) (lf 3350935) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916265447589) (lf 136351522422836) (lf 103916265447589) (lf 103916265447589)) (lf 6241755205) (lf 6913024039)) (node (node (lf 14966579355) (lf 3457387) (lf 14966579355) (lf 14966579355)) (node (lf 94905178124558541550665754) (lf 138552827412566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1744981) (lf 139104127639725))) (node (node (node (lf 1613957) (lf 14093884496544365527102) (lf 1613957) (lf 1613957)) (node (lf 101716168335525) (lf 1105937) (lf 101716168335525) (lf 101716168335525)) (lf 12953559217) (lf 121510733439179)) (node (node (lf 1812127763) (lf 3490073) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 16643981329) (lf 16040452263) (lf 16040452263)) (lf 127008023109831) (lf 9371954918370892693662)) (node (node (lf 120407194837147) (lf 3457357) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 12886425658) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436465223) (lf 6913040425)) (node (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (node (lf 33539064504349) (lf 128658162139236) (lf 33539064504349) (lf 33539064504349)) (lf 8117540287063797563540) (lf 13503516619794991923246))) (node (node (node (lf 237585) (lf 2040033) (lf 237585) (lf 237585)) (node (lf 10994736874783114616866) (lf 14227767303) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161584323) (lf 68725718556701)) (node (node (lf 46730922074131) (lf 3227943) (lf 46730922074131) (lf 46730922074131)) (node (lf 3557187603) (lf 15301640216) (lf 3557187603) (lf 3557187603)) (lf 119311039013063) (lf 15101305041)) (node (node (lf 4093911069) (lf 3359063) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813337) (lf 15033958496) (lf 31339772813337) (lf 31339772813337)) (lf 14966972615) (lf 59930565173291)) (node (node (lf 55528894275619) (lf 3383707) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 119311441748167) (lf 140203773452495))) (node (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 16912449543) (lf 3020251173) (lf 3020251173)) (lf 112713432342723) (lf 139103053717661)) (node (node (lf 30238247673875) (lf 3408183) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 126455112319016) (lf 1482805) (lf 1482805)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 2214846491) (lf 3195235) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297257) (lf 139651399532616) (lf 136901614297257) (lf 136901614297257)) (lf 1728595) (lf 130857655943338)) (node (node (lf 8412526040113556504708) (lf 11275378728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705583) (lf 66526963769431) (lf 679987)))) (node (node (node (node (lf 1335443) (lf 14020088513050138345532) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 15301910628) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 136903762043081)) (node (node (lf 139273) (lf 3326223) (lf 139273) (lf 139273)) (node (lf 7449468971) (lf 14362001425) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 123710025162911)) (node (node (lf 48929945346069) (lf 3227973) (lf 48929945346069) (lf 48929945346069)) (node (lf 846777897163571348) (lf 12886392886) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432139) (lf 61029808365607)) (node (node (lf 8191210140627843104918) (lf 3162479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559963) (lf 15436824678) (lf 105016045559963) (lf 105016045559963)) (lf 51132995510293) (lf 16980484301))) (node (node (node (lf 319495) (lf 140203706269886) (lf 319495) (lf 319495)) (node (lf 101716705222821) (lf 11274616839) (lf 101716705222821) (lf 101716705222821)) (lf 7121298999747529801888) (lf 999920078253867210)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 17046683665) (lf 11879702701) (lf 11879702701)) (lf 8486466157489704943750) (lf 53332690051105)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 14631256122) (lf 105015777091735) (lf 105015777091735)) (lf 6375989323) (lf 8121000009)) (node (node (lf 2886000675) (lf 3506553) (lf 2886000675) (lf 2886000675)) (node (lf 68723570810925) (lf 128658296356966) (lf 68723570810925) (lf 68723570810925)) (lf 990910679573102740) (lf 16040943823))) (node (node (node (lf 630813) (lf 1144052860462039232) (lf 630813) (lf 630813)) (node (lf 102815948431523) (lf 1785863) (lf 102815948431523) (lf 102815948431523)) (lf 945866985711370435) (lf 123709890977997)) (node (node (lf 46731190542357) (lf 3195179) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840803) (lf 16912449560) (lf 3959840803) (lf 3959840803)) (lf 114912455598217) (lf 7181475939)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136281) (lf 16644571256) (lf 66524279136281) (lf 66524279136281)) (lf 1712209) (lf 109412288176133265261609002)) (node (node (lf 88255274378863047984037892) (lf 3506559) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 122609976533143) (lf 16040960209))) (node (node (node (lf 647175) (lf 3383707) (lf 647175) (lf 647175)) (node (lf 7315234853) (lf 196625) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 9298154428528259072156)) (node (node (lf 47832447000599) (lf 3211577) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661834773) (lf 139649252048936) (lf 33538661834773) (lf 33538661834773)) (lf 129206509461699) (lf 7315693605)) (node (node (lf 2080595991) (lf 3424613) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184553) (lf 125358553464916) (lf 136902151184553) (lf 136902151184553)) (lf 5839151171) (lf 68726792478765)) (node (node (lf 30239724216359) (lf 12214902838) (lf 30239724216359) (lf 30239724216359)) (lf 11732412989545260630046) (lf 66526426882073) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cec4fa4d218f0e1faa68fc7b3106123664dd88d89a3b0ddc4024d1b9a322072649c4870e11300e3cf8c02990332bc649842d885a08646408a209a332fbc4764d1785d60eaa68acbef12a133562018cd49a2708643944d1185d6105c1d54d0f8d0e20d2686c5ff0bf228a442b8a189a17133c5044d09895e1c9a640c7390e663202683c219192534164188c8312d9340e016802b005204b418788b399f622ca680c2b5013533fe43b897092a7254c40e887b13a133f634586cd0a7714ec4184cfb939623aa67cc6950bc533de4e5897c99eb0dfc4024cf3937e33c64ba88b699df217450c4c6998d220ca676c7ab0e4533ae24185b499d321dc4dc48b9938622e2673c19d0851339641a85471065338e17283aa9177271445d4ce18c4a201266ec68719b9337e278845e99bb2004642883499b7173c2a2883099b308cc4fa4cd787a60eaa66ac2eb0695334e017802b199d33460f7870a999f15e42d24ccd85c60dc41a54ccb90f2236a664c6a10a02191a663c4091402202c4228a2c998b11f42da4cc38f4a01d2660c64d0b4d32fe43f89d5106132065048c81143932f625a85e8997726dc65cc9cb139132de64188e8996b18644024cb3980a23a2658c6830bc532be171836d069532b635285e8994327a44f18801136a21fc4ea88351066151c6504cab83de0c7263dcc7b11e932a63d487289947161c6514ca799320c1a652c5030c8d328e32e864099431ed4043487d90fa23ca64fc2cb049132764fc8c9b861632664758c9790ea32564db880099270b8c1b7834c992321ec4a94c8f92a625d44784c8d9396253a645c37d100932264078a30990f178c34a8a14990b26d4641c9d713a932064f2802703de0c7417482e70e1a11ec0124c7f8d4617a263ec9d518f721fc4da880098f30bbc176802491af26cc46b4c77872a240e43f890298eb0b4c639c02d00560c2a638ca0918df12bc6314c6d890e13a2433c087112e219c45d813098d7256c634c9bb13b5319e5148c6590b22812493c9b3124d318e2c286170bc930f661e88ea98c30b8c1b8834c98bf12bc3964c5d917e23864d188e098b70b4c1dc83069303275c4c04c598b0a18642f14c57888a142c277847118ab24c44e1891a98a71c34385852f0f3a01d2628c70d0e1614bc2454c438ab2310a627c7d90ab2026a626c26b0eed312e3e2809a98931eec3bb4c478dbe1dec3ae4c45938e26464eb899098870ae404d4c41827a05140a18c41004a097c132807509e6026a620c13d028613dc27e807504b6026a61fc50304d60092609cc13175a20245d8880d10862eca61ec9cb136d30ee56a80e1161d261e4d389869873081c1048bf597ea004261ac0d30b45304e6098c35176530de2d08c2988c21c2260fc0c90ff9306620d86ad107d30562c587fc982730a45d88c13182a09a413582631552299450d8c191736140c28084fb183e009404d8075028a0bcc3368c30986b30a44218bb09853304c60a826904d6098c5548a651436201c5d98b9b0a06140427d8c1f004a026c03a8c29028a0bcc20d8c3382e20eaa618c3ab033a1902614cc13182a09a41358aa914ca286c4038bb31736140c6148025185f05143204c2d880e0eaa609cc1504d6299450d8c13183e2e6a615c0ff0665309e1018330984b309c4ab4c13982a09a41318aa914ca286c6128c131766201c5d88b9b028604f404d879500ea1dbc335855b0c7d304e6128c1504d2098c5548a6514362e6c0a1813d1852304c03a863f0a621dba612cc250c8e2e6a612cc1504d209ac1318b9b1552299450d864518522ecc4038bb1184a19b403a4c298d521a9c04d4c2790fe2532604c01103ba3022612c66b0c8a307e2ca8593004930763358074982b29945548c1d176630946098777182a286c60f8b9b0a02026c20c8c230761309660e8bb3182a299450d841b07621fec17882f3004a307c5cd86a90c8d307660a8aa914ca286c4038bb1173630742818c19075e308e17882f3004930664038bb107ae306260ec7750f2a0f5c33683af0ff6191260acaa914ca286c60a81631736050c60b8c131766201c60c8bb10f2a1dd260bc7710eee0a4c2928074982b305c50d8a65183a0bc40128b9b1552299450d8143027a303428187950eee2ec44038c14983b286c5328aa90752065460e87710eee149460f8025173604f4280807501360a44610c2b503a1307e2818b9a983b06545548a6514360ae404d87d30aaa2ecc3ba880717622e6c09e8794983707ec0e981d098332aa450d880717622e6c1ea84fb00e9305e0a28b9a982b2ecc609c7d50fa6026a608c897181f0184433888a90c321840084c0d8a061dd2605c0111813018443089c31111301e4da8c0593ae23d23cbc7971129300e3d080748f2f270c49e47958f2e1e5403a4c018a021a9c31f4bff85ca0f1c1d54bfd87ea20ca5fdc5570bbe1ada5fcc4af0bc12fde27e845e97eb021c43289c5112d2fce44b808697e320645f7c87713992fb622a876e97d7163c2c8802497d312bc5f3c2130e592f962578be384321cb25f0c48716d52f7e0f7870c97b72f6458f8bdb06ba07bc5744bdd97ba2e343068b6697bb17dc2fd8b6a97b70d4c18e8bd9963e0d645824bd7971e17dc5d44bd597aa2f5c5bc85f716f92f5e30185f117192f565c28b950bda2eba5e9c033018205840a3808900e9) (q (ReplayFast.packedGroup 6 0x36fe17187fc9b7b1ccc5564dbb811a022403380630da21adc3408845152933fe67f89b89b730ecc40e4db786ea2a526dac745150936ce02e89b49b6303fc2e84da99b520c226d7c7a90fd536b62bc85a09b5702ac05383771a9d36a602e88e89b4f1ea44184da5861e368e1d988269b43216454a4d9f8af2168a6cec1a30d9935ae05580a706a60d7c6b54d9b843e1cc26ccc21f0e59365e42a8a949b2b141c3234d938156029c3a0824b1509364628386449b1f1a1c418494f952a253c42c8ab897df2fbc4bf4d758156029c1bb824a929f17ac4a78875136e074c05580a70e822a1412583531001196e2bf88608a27144c030888f10da259432d494f9aea2a144a787411571362e2bd857d1815360e17382e90049253e6ba8a8503b62a244e489ab129e074c3808d8b1b062a8430f8d8c9b0717ac55a8d83153a18946c6c7431531360e36f85791b06169406983209b170dc454687431532189430f8a9d154215e455a86df0bd616946c180d306460ecc6c28a9107a62af46c4c8091b0f1dec40d4d8590220b643fc4d83859e0b943fc8811152135d60e980ab014e35d455c824b06fe2a52634c33118d223e26bacd751562074c05580a7048a07ec10c824b156a1bc46be8ac106a62a342f58801136a21fc47a8d73152a03d42f58353100226d443f89d5101a26ac36f837915122a0416880ff0ff22a842bb873f153212bc2f48683106236063d487269ae70d4c19a82d11ae521964e28864982330440434d7f8926174a6bec0ad0156019c03287c310861e9c3f54d7b85a20cca6bac94f1ae935e63b3875f0a1e13ba6bbc0dd061135d60e985eb0156029c39987350e02092c55c8a9906fa189430f8a89153a2a84667ca8101c2333a6b9ca8906f22a526b8c6a31549222644480609adf0d644004d6d92b2174a5f8cbf1137135ae1248219151935a62bc8d6781c2168a6b2c3651001218e249846109c5218643188609ac7126c2e74d61937e32442d14d5f939a21de43b89b9100135760708308999316346644d5b810e1edc44e896b134924c64e1893087cf1154290848e87cb0f9c03783e4868307141a083209ab3161c3204d578dba1b7c5e087bb178d3556403881d138e21fc4ea8bfc9aa703240894d5186e6353e10c82488a5714ac29387089a9b1f1c6a5c21d0e5135261b983489a1712dc6854d478a5a122a6a2c58f096a350c39385e90f8e1f14088809a9a87008c25a87270e5a1f1c1114d41806a00dc50587430e1a287a69fcd3f16de1d0c57b4d3f8e6a1cdc5754d3d8bc6135c2f44c1d8cda307269dc4ad0e4d312e3e38c4a9a7311ec3864d378be2334a69ac2c5049524be4d3892e9a4712b4685c7c50e4d337e3bc870899b307ec3984cc789261cc2650c7c30e5132761fa8d0e993728943bd8a1c990f32344db4c8183f61ca2632c1fb0699282643f89570b9d27a640c89e39906271a4becc6b0b9d236e4dd895a90f700044f8405d93ae255a000c0f518ca28a400080ff13fa01741b3836513ea27e45028353190101760008c651452321c02e887b14622134502487b8fe21fb4016802b101e201c4068a01145a28545128c9d005e00b41e98801136e21d44a7897d19a6283433388270ef21e3c3828a1c90f3021c1ff889b1346244a02ec00101fe27f46328a2901fa321c07a8a051a162814016802b0052009c40089b7137e21d443d88eb129e22dc669812d141a01744fc830b18ea0b3c5008cd508060dcc1a889f50e761d043a28a21143a282410f84870e1a1c2414881f280bb20044de887911b626d443f89d5140a01744f4802d0052278c1718caf06da0fbc1a688351066343c0fd868f0352230443188951942021c51082990432336264bc57318d932262c387fc8003319451480f50002325c1a9836506be27e44fe8a0519aa32bc5008cc71911325e0008c8718ca28a44008a11140a1fc43f7802f005a00ac4db887511d6253c18585a513f228342c28d0b101e2804638c2e50ff9000607a8c8718ca28a45088001193627f45028365192e00bc016802b11d6253c63a830b14021fdc66a85a506e6283463889f4993731945148365190e227e016802b05a2326a216c4b108fe337a000cc651452227c4fe8a0501ea27e465782e306da0d340008367085a27d2454c1ef0d871e1c385400198ca28a444f89fd140a03d44fc8a11195e103c51883ef190e01744f4802b005200044f18801136a26dc4de89bf10fe21d443c887b13aa253c49788b7106a04b40c386c3021206a445489c3118131c639d874518e114ee29c853a99430b8c65083ef06960dbc691489f913e2842638cc711441227e502889f1a1721345184cc1805e00ac6604cef85ca0f1c18e489f93f22814677802900563194514835f190e20044df887b116e04b40d089bd10f224bc4db8875129e26d443f89d501ea1b0c41a883107de0fd43d48a01078e25a44fa873b113e1c9c510496986f20b2c21f489f8e7628843a284af14111b0e017802b00521a0c36186bf0b4e2854506858d0bc617a430b84931a1521ce0438873113d1a4e44d886d12d21a4a699c3b9072d33e62c68cf89a63253c4e5896e9a5f1fdc2d24d2d88a612ea695c2d1061534361b88804990f34346434d2987a6209a693c145076134963cd8074990f31945148a1101ea18443058a0d0bd628642c28c869a47) (ReplayFast.packedGroup 6 0x1eac5c182cb1cf22c2439c8b651cfe283c54e8a5905d60dcc66a8349042a084465587a904322e043d58b83059639e458485c10ffe03d4567885d16fa18ac1b289bf12ea22dc4da89d712ae26e44dd8971136e272c4e486870ba217543f784931cfa068409586cd0096157c2734e7d953a283c21f885507660f2c1e48b87103601d43bc85710fd539e61e38bff087e0ea40c9815f04c6026c73e80750f161dba655c37305d60d2410c8b8119aa03d43998b7f19562c2473c8d711cff35945674d71936a275c4ab89b91376276c6b8883099570dcc17583c7195539f627a84ff00ea00941e58e7b82720eaa73cc68710ba2df273bc4850e11305e1d883a902c6305a73ac35306b22c241e3843e9a4b1e7469249239386248a739c219069139c616c83f5072d39be5fe8b1e9cdb087c1a84e6b895a1cb2212c199033a3162211c425012a108a734c9cd12e2194c40e81570d91399e1fe86911069399607f85fd0ba5398e25c854d0ab21faa730c4151885397e159826e994f1fc46534e5d8cee19d403a4e5b833a109a72cc5ed1b59395e190831d02da03c2628cc511cab00dc38649ab93561fe2262c4c509861b1a729c1e30e1534fe69f8bb516da1cf457a4d01808e3402728ca610135393e528809a916722cc1844e4d85a60b4458e4e4b8b0a18642dc4e4994ea026a723c1990bd1374e320864308ba141a6e1c6dd0dbe2efa6c2cd851b8636c26e8c9c3112936f622a85069ad71fe46e185ce933f00cc01b85bc90c7218c4a8c6b91581218e5588863157a368455c8aad1b9e2a94324880712a22aa432e8a9d0be21d045428e0f103227344dd89b9100235ac540495190c6368455c8ab1155a373c32486bb0bee25424adc9c3133d254655e8807157220a405580a70e822a14707881910be27346a889bb151a26e46e848639b422ae45568dcf0b822a9405680a70c9219843338aa917aa2a742bc8dbd15621cfc54c88431ba62b043d487bb0d0e2ad4406883113b626ec4a8895b10c536f66d08dbd1571391604381051136268c4574e4385a60c1a720c41706a138fe08d8d9e9c7b20243bd88189c77201c6c74e39900e20626c1c9ef1472360a71bc7bb0e4d348605680ab0f76348271ac62518d938ce68a85a09c6326ec4a84e2f874a1ff24bfc9bb12fd22d64dd88b49c5b2b044248a949c5316343fe4dcf9b9e21d2496c9bb1259373e55083eb0156029c03180671b2e373c71586811c4a2a545588d51150a1d1454c8df58c2e37d2711c73f1559373e5468abd00c6019c6e78e291c461a04715c85d1529388e35c8ac1154a0fac32e8aa91c56388c4004e2b900e19244db89b9139626ec4e489db103238b47158a909c5b1de440380ad015636bc5fe4e2b8ef22a942c68e2b1c1e2ab2715c9ef14721ff43848481184538a65588a9500c6019c42e8e250d01389e3d48cd891fb246447e4e258e661ce45568a990c2e381a711c5eb0c1a37d454c4e21901a20ca70fc08900c6387606681469c3703842d34c7993de28e463c4e1985d61ff270bc46b0b4d38564f78a391b061ff2704c9cb1c11384e01080231c230bd43fe4e0f815a02ac3bc877b0fd61eec55a4e0d84261ca2703c7391c0d382e1f783489c13272440c4e0798da2a621a2c3450ff938160f78a8898db02b40538c6c9c07321c2d04e0185d21ff26ffc5850bc137f66e28332913322640434dfb89961b1a6fcc3671ad62a126fbc739156125ce4ba89729beb16145fc4df388122a526f8c021028a36526f7c7bd107d3116622875e9bdb0c7c19181ef070d37ae24087089bd31de43f54de5892603d42ea4ddb8aee1ff26b8c7ef0ba1345e3bc870a90ff21fc54249d58bfe2a02489c80b0772207243fcd5115610fae1f586b9909a2a5233fc05d12d90fae1f5867f011a022435b865d0d710fae1f588759b422ae21f5cd71011a022436886b50c6a18cc55483eb151a376c55e8ac10d0619243ff885f1b9e244c21884351a2e201c0458065136a26dc43f887513aa2724418883510321ea41fa877915220eac1d682f10ede09ba6f0c0ad014e1d0427484871559244e1f58a8d1b9e35c46ed8abd15821a0c32489131a2f37844004913900e02ac05489b5136e21fc43a89d5139220d440e83ef10db0ecc21f43eb9ae22b046ed8abd100e19fc2c286830c9202ac0548d1706a62a543688de515520fac40e83b3087e100c54883b91b7e2a221f5ca95064e2af44038a35015602a404e806500c6271c4e4887f10ea27544b78831106a1b1c36482a507de14ec0bd843f010e226c436891307fe0e2c6df83ea9b6f278c40e4d179a2e36dc55c8de51001379e4f188309bcb36dc55c86d11bc72aa46f0c6111501345e6b88ddb157a36dc56088070d06192405580a9011a02244da89b710fe21d44ea89c9106a20741f783b30da2217c35a843f0c6a0db454483b91a2e2a426dbc67f0c3236dc4024ddf8d9220746eeccb912dd376e33f808d0112199c33886b49bb30bac1d44dd781d60c8a33fcd970cfd37560f7824a9ba702b405588210fd537464008dcf86be2a026e6c0ad014e12bc30f84e69b97187c4024dc981c20c2a6ddc9db11f326ec47c49859376261233fcdbb00ce018c34086950cfd371e03289ef039207ca6e2c95f12ea23ea6e1c959139626aa6e0c579093611ac2e78c250b41218e2e788630b41))) (q (ReplayFast.packedGroup 6 0x2a74507874907660f341e58439079210dc5c3807510b22e1473a8c4116fe121473dc7dd0e11361e11c84e298832e14426885d0f762e245be8b83100e361c73d8ace8e93225438984c1086a03cc45b8b2310b22e14426885510ba1eec5c48b8716fa2e0c4038c4106a62b3c3088801137226ec4ed883310620fec345874898832e1454e8a59112a10d462582cb116e2c8c079843f031a2b3c74e835f188139ee3088d5e91e714943214895916e2c8c5c0843501e62a745078859170a1ccc426885510ba1f745bf8b89170e2df44758807112a0ecc1e383cb07922c2403a82d1090a1c440e9830711e624644e989c113c2207440086bd1061225642c8b8517021ccc5bf84350fba296454e8a0f0e121c2c44a848503da01d2620cb7d170a2de45ea8c2398fa38ea21ac2cb08692256384870b08f6078c6118e7b004910d607988b71646296454e8a0f10b22e1421a8b650e7e1ce45bf8b81109a215442e8b89170e2df4403860d11d620044dc89bb13b620c471d868316f22dec68587290e4e225410b8213096a10e404d802502863afa475c35306b23aea44aca59153a283c71d8b7916f6342c3948727042e12d404d8c2302860eaa21ac8b7164621645c28a9d141e21345c48895079a0f2c21a843907922e1c73a8075100e310447548ed937623b2620cb8510ba15c473e87eb139a14bc4dd89b9100217ac75e8bd491d72a745078b810e6615c45bf8d250fd522564758a59153a283c44a4c3f83da1c2a475c84d171222dc5918859170a03cc52c8a9b141a295c54e8a0f10aa21745c38b7d100e3a541a98379159e2c2430882d1100226dc4dc89cb1376272447589db1da220cc4188ecb07f61a2c0438b7b112e27144458ecf1da61de440e83bf00c21df45c187710ede30fc62082f307553a5640388b716462e043998b7f1d122c241ac843f16fa03cc52c8a9d141e3b945c186e51d2a2a7450787791a4a057c56783ad0c220934400875f136e264e4e589929d2b1fac74a84df0e113b963c387710ede1fac13482630a9615c404d81ab00e93a460fd8cc681e71ea445b8b23153a283c165884d10b2215442e8b89170a2e1c5be880701e60ecc1e383cb086a10e41e48b091cea01d41688ee516ca1cfc3068b7f100234944db87eb1396149c4758e909dcb2e143d48a9d141e39f42b889cd0fd626ec76c852f13722e0c40087ab0bd62f545c08ebd895e1382079c84d171221545c3880710b22e1445b8b2310ba2df416587a91536283452b8a9d01e6130439f860d16fe3af41a9837910022c244db89b9136a0b444e589bb13ae27244ed88f51d963b347738ee517053b9e4038ed10f5e021c44b89c511163a347674ee58f0e1dbc3f5854b0a3e15d275ec859170a03cc39f8b7f10ba2df43068739109a2e2442a8b87100e22dc59182cb1536283452b843f1d12068458482d106b220044db89b9136a272c4dd89d7139225c44ed88f51da23b2c67e8ecd010e225c44e89c512d6222c4d28ecf0f6e3a363bf877d00c103ce5b2884d17121ea452c8a9d141e03cc5c187ab1702225639482171d791d26403822d1536283452b835306f22b3c5848611100226dc4dc89cb137627244ed8ecb010e225c44a89c51386222c4c48ecf0ef61d22079c84d171221545c3880710b22e1442e8b7d05961ea452c8a9d141e3a345c08ee70ef23b64772835306f210f45678611100226dc4e589c9103219245bd813d075605cc17980f29dcb10fc0af8ee507593b9e3b88ee584d23af2746c84d171221645c282cb0e663a345bf4ee388f6117a75ec7290e4e3a9c25684a91d793b8624287109d433a844db4edf896a18a276ec19707553b6e06a81269db31e2c3c680749ba337440434ed7851209ba76ac72106613b4e328881700c209fc1834ed18ca60f0440e4ecf903620641e083bf0ca20182766c2a505460cc2765c3fd1d931a3441a4ec781ba0f041844e919d221c42762c15b06113b0e3fb83349d7b026c6118ebc8d271a4c0434ec1838e0ea275fc10d033d3af675e83aa912301844b588909d7b04fc0124ebb9d122c2275cc2d101fe0d5c19a8dc50ba93ade65c89589d6b0cbc0934e959d2a10fc12482f11d0208ac15783ac9d67201c40d486590ca0042746c7a914b22a7450787ab17061e1c3b882630fd609a42b8856b00ea026c09a8e8d0755247e4d9891e9d6309a41d44eaf81a60c2248ec9c51239331e3d4882f198d3ab624985d4998f331c2ea4eab838e07da754c1a1087d3a9e0e681cb07513a9624987269d4712a43934ea19396272440d4e9f875a0bc41374e9d895e10fc74a87fb0e5a342c2f482170322026a74dc7ab10613a662b387978f2e021a74bc26b07513a561d58e81087d3a4e25385e49d23074c1834e8f8c2204aa746cc231d1711ec3844e8983de33ba743c1fb04913a1625385e09d071a8c41f4e818316057c0d848b7916e2fae42c8b84916f0dcc17583490422085466a88b717d639fe5bc85ff159d2fae2f58a59153a283c5f58111021e2b3c04d80250c2212c45be869d0bc139e625885e0916f0dcc175834904322e0465588b716f2296454e837305d60d2410a8cd50222026c5078211021e00942588beb04322e043998b7f08f6117c27e8b7a99571ce45b248b7916e21345c448b786e60bac1a482191702084410a8cd514b22a745078cab0f52) (q (ReplayFast.packedGroup 6 0x34943844ee58b7216f423c862c9da71ddc4f2826c9d9f202c4048b469d7f012402285e49d7b066c08c4ebb8aae12fa755c80917413a7674e8b369d430fd458f4e9d9d1a2c7a74acbcb0ef62ef272ac0351ca93a361fa88349d03025435b46b385ce1ff2357c6b3012e1aba6e0c093011e1ada60ac80b100e2d325e9c5890ff929f60cd811494eb29d453cca790c1a184c56a4a7996d618445664a75975e2b743078b72948b29345224a718b0e120428185bd0ede2794322879117a529b65d4861115ad29a656980ff164d29365268b8d0bfe2b52532c023039e14143bb4a5594a2295459f4a618b7605bc2da4a5d85d23052513c3eb0cca289a52cc10f0695295640d83b9161929464058b3e949b17dc3088ad0949326c42fb8024942f007c1748a16948b2ebc5ca85f915b929065878b0b0bee2c5a51ec03500660c9251cc049008e1cc22e5c5cb0669275e0e389d6946f076c62d4a278c6619a44f28074942f03ac507c321063e0a3c0fa49ef8a06117a4f2c76f05121dda4ebc28503e5272e2f78dc0804b284c01249c5941e27124e1ca07138526ee4ff89ba936728bc4d949b1943626c24d7ca2b135d26b651989ac9357289c4d549a9941626a24d3c9fb134d268e4f989a2931b288c4c6497b943e25ea4bcc9f712f125de501897692eb285c4ba496b93de25aa4afc9ed12bd010e01880428073279c01c4917804e245a04dc0351d01014e018805280ab00c402a404f813e013a028c09f00a1013e01d804e80a300ec028401d803a026a00dc01b0135006600c809a804b297401249c594b200924e1ca51004926ee5248024936729e401249b194ca00924d7ca75004926b653e8024935729c401249a994aa00924d3ca450049268e51e8024931b29b4012497b94d200924bcca41004925de526802492eb2984012496b947200924afca37004902460488024811f023c012404980920092023c0470049010e0218024807300e4012491793ca0092049c09300490116022802480c3245c0304011922e0042443c917110d021e4b5808690df25ac4374939934624e2447c9a3111d21c64d1887090d7268c43548c993662322434c9b310d1252e4d9898c91a326cc46848ad936622b2452c9b3114922164d988848ddf27143774933938a24ca46fc9c511bd233e4e288ce9147271445148cd93862332487c9c3121d23764e188dc928b26ec4a2493b939626aa44dc9cb113524164e589049233275c49d48939232224a484c919121115264ba8548913b25d444e494992ea257a28ec9a70a391fe64d887f8928f26bc3fc4945935a1fe249dc9a90ff11bbe4bb86ee927325e4377493792f61bba2c1c9490b0523364a285829197252c2c148c9928e160a2a4c93b0a91147649b851c913b24e428e41c39196070a44dc8c90385224e46681c2810f2274043488f9136021a030c89300c12236446806090e3223c030401190e20042437c86f002121ae435801090d321a400848f586be23d26a2c01d1a89350e00e8d42987300fc61c4e638092398a6f8c5951be10d061768340993b203c64e4ced8dca33b2730c0491cc139b61768e6c99af0b9466b489f86b2227a627c049189d041e01e8106857b028c15e41a78142069a0d4c0a10351039601580e497fb203c5fe41df805a077a084c03d0211041601e8104841700fc105420d807e0832250c0410941129602084a4894701042514471805e11c262bc02f18ad11be017846e88eb00bc23a4473805e11ca027c029009d159e052856680a300a40284e89900e20ca623c809188d3a061428eaa9cfb0dec6774dbd86f23a22696c0491a59351e01b8d469aa701146a944bf809212fa25cc049097112f602484bc8977012425d4575815a15d2077c03301dd03c601980f0859b02ac16641af815206ba0d9c0a90365014e0218052836b02a40da4055808601520d8c0a90361310e0248c4297f7066c5fd4113808a044a08ac045022904660228118822f011408b4229808e08a2111c0470445122e01b848a83f300d40fc4227808e089a115c047045508960238224891f00dc247448d806e1232248c037092107de01a81f683eb00d40fa41f3806a07ca6bfc0a91d01255e2908dbc87cf00dc1f348f58bfe03fc40089b513ae23d44ab8337066607ec3fb8d7f0e5d39d62ff8db098970bac7394c4182e21a045f5c07307d9272625b873091d72c8c1af8ace911714043b740f381e627245bf40f381e610245c48855170e201c42e8b7d111621645c28a59153a1014203809b08062c8c1f788eb1a162de45ea8cdc939303cc4458a9d14b2101c6258859170a101404d8727095a26e639f8b64916f14043e7876e911703cc2018b2308122e2452c8a9d080a101c04d83ef170221645c288b716fe23ac6558855170e201c42e8b7d170a15ac44589db137626e44cbc8010c222b3a45bc859170a225e3998b80911720cc68788350f521eac5bc8683170612ac5bd85010ab910e62c685e0886b0d5c61540f388722d944cb8b81086a03cc45b8b2314b22a6c5068a57153a2fac5bf8859170a23ac3e187bb1896215442e8b89170605d45c38b7d100e183440089b71372272c4dd89c913b6388441883fb0d16021c5bd8897028627145ff888b16123b3c7688e8c97d71cfc5f549978e722faa44ac9a7132d1d2675088008873225421a88b71646) (ReplayFast.packedGroup 6 0x28ac59885871fd220c43d48ee7178e3f7413a8783177229c43fe877105da0bbc048826c9fbb276c41887a9120e1de41fc82d310e222fc3b8824d073204c47ee80bd12313fa61fb83f905a60ee4341868b17e6303c13d8399025e35627f3c9db120e244c3288ed107ee0fe416983b91c863d1c7ed81d5181e22441cc8bf311c61a2c12b8ee710613f5e48986510c923b4456e8acf147627c43a0858715ae3f5c2f58fe514f13f5e1fb83f91fad3f9624385b49fc7390c7a38fe183aa302a7ebc801136e33ec7a38c0f17e61a2c7eb4fdf890216d27eec89113361bcc3c24fdb85a63d1c1848871016622fc0984fd98016003c2c14fd793b625c44618fd717e53d9664c8f649faf14ec0d386cc9fab05ec364490985a60ee414f8395120e242447689d31c8628dc40d81d31a2e2ea263bcf4704f631dc4744fd395e60b4c1dc8baf06c63f344db89b519722414641881b072a20cc3bc8753049a1ea43b88bac9f9b3f345d74fab8d161a343268913139a33a47d58afb1f3a3e427d5cfd30c063eaa7e9c64d122627344768e3105a60ee4660846306c629cc55b8bf311763f4409880e3061a168c0ea8fbe9fa315f406d85a288c7193448989cd1c6233044e88973138e320c67488ed05a60ee47c88e431f0a3d1c1848a73156e075406d846299b71a3c66d4fcf8a8a173a4bec68f12fa347a7e6c8010c162b527e5c36305a60ee44db89b5197233ec482891310363d947218f850612146c0ea80db0b3222244468869123222e446e86eb0262095c1cc4fc98c9a244c4e68ce911da0b4c1dc830901c23e4456e446388c63e4e3458f9288c737442318bf29f8f1b7c58a40d78c0637445f98f6701ae3efc6b040d781be035c231c88908c621927e2c6e30dc221927e1c6871f113f063d58bac9f7f15ec2be88649f7b02dc0844fbb8e4e12d46284fb9839609b2658c8f713b20ccc41a80f519613e7e3018801136e33ec7a38f85137e25cc4da8c83101e07547d18f9f07f20fdc41788809f6f1e3c3854fb58af22e627d9c85516c53ec639d8bc49f5f0bb417789ac9f5b1d145bb4f9d86ca2b0a7cac36115b93c562c688e5043e17a43508f8291cb087c25b8f829103180c7ca81a71e290a661698603100226dc67d830b01c2036c7a38f8518e626fc4b989b5190626f46658905106620d4346868b05323e746e88bf311022304472888911763d9c0d381310d9e0e6c2b281bf009e0af4119429985320a7c1518233073604c43a288bd110a013a7d5c60515b93ea639b8bc09f4f0a7c60844499276169422489369f3b180c40089b7191a3e727d1c603100226d464188350d161a3441989b719f63e144828c8d03aa00b41698fa3120a32340ec81d503b600b4169864b1ece362c4488bf312761ec43da829f126e11241ca83050b493e8e7cc8fa30af616847d2c44912753e8e4358869117e2264098829f07353e866e88bf311123d9c23685a69f3f180c40089b719f63e144da8c83191a20c4419868d0d160fdc7cecdd111322fcc4448f6708c63e644344f9b9f1e0c2a7ccc57d01b63582231c57b08c61682793c3331d9a3c9c0834f9788c21c3a7cac8c1118637447b38f938a761b1a7c8c60310013a962bc8ea49f1f03845654f8d8af61bac4a24f8b84c21dc27c4c5790ba13e1e07f8ac29f0b0b4c1db80e306113e0e00e8019008d3dc67b88b969f030c240a783968a1f1d7c28787669eff26943db4f4b8e1a1c240e28f4a9efb22ec46f825707323dee05981309eef1ea451787ab1eee2f0c07487290e1a087c24080469ef31e4c3874f77957a28bc6294f7590023dce3088ade9ee31cec3a28bc31bea2dd27b7c8ed19d20c2440080d30bd616e2289ca2d15761b2428986cc9edb0a7c4334f6b8aa6255a6b0cd6110013da637386e917e93d9e327864b181d3d961b18f4785a63d1a7b1c2ef0ff9362e0ea81d91b153d862d28f5f88c21c327aec57b0afa21826b3c6051acd3d6e5578a6b18213d663a28b6c9eaf1d145b44201840207f45fa4f558e762eaa7a9c5650d8d3d466fa8c6f1a12156c0cd86b49e9f0d8c4004f4d8e1a1c247a5c29103e53d2629585749e8f0ed40ec83069e5b17b42bc89db13be38c446d8f2d1289282650489b49e8b088c01181c518a13d0e7a18b7d0bde2daa7a1c5ed0bea2d927a0c7990e153cfe09880e5114a22f279ec3f506653cee37287ab127627644184f398ab212e279bc48716ed3a9675285ce9e6b15342ba4f3387f20fdc608410590ca22ac0824f31914a2232797c0a501421b32728caa51ca13cb64b985cf1e521b1a795c47100222482794c44f0a6e168c2d080db09861444238891b1246218437484a29e4f22b444c4f259d1a24ec4ec4f23834e3c8643888c69e3f010429e84a3002224a278ec64b1e3711b42d04f199186069a78bc74117393c563648cfd0c963042789cae906c62c12788cf1106ba0d8c5804f1195c60d645724f0f9d1a2c9a786c80f1d393c2e5d38b9b0d0e2e2a784c2d906613c1e12e87729e0b16ec22985e49e0709ac60b44dd89ba1faa780c0ed07b60c7a77fc0ff0ba93bf677e8ae506ce2b1a77ec35f06ba2b0a77dcb2f0ef62caa77ccaf30c1a2baa77bcbbd1deb1d0457f4ef39a4a01d4778c4890e1d3bbe15982b703a13bb610e87309dd709ac76c87709dd33b643b743eb8902005c77283eb0cd2)))) (q (q (ReplayFast.packedGroup 6 0xe5c18488ed120d196632c887112c924e65be82d307721d045d48939139a23b467483091002034c2f5874517c216ea49ccb7d07721d045d48aa714320b4c489881b0c923dbc483893902b60c2443e89c1100217ac3a28fe516d524e628d82d3077219644b1896712ca22e40308f4704f61dfc47483990262002c00680bd0e7624e448c48e1803625e2459c2d3136e26d467d89051906390c1ca883304fe3e9a0bbc01b135d001625282d30772244c40d86490ca2265c002883513b627644ef88b511da24144b98c7306120e5c06980b30b7217ac7978c0f111a3f6c49f88a5010605fc0bb8f3101c9001648986bf0d7a1a1c341864905a60ee46818005013e2a7c7258c5914fe034c07a88b30255001648986bf0d7a1a341dc881b132e194425282d3133621c4002803d007622fc0988a3b072e04ac45a8906894b0b4c1dc8e9880130b4c1dc84a513fa27344e388ed19d2240c6418c731c863d1c1848397072a343c419883503aa02cc14f868d026222f445f88a511c2039412b8759128a23240048a79156e3a3e3088d6493fb0b4c1dc89131036192432889971fba27f441a89db13b2277c45a88ed11f224144b98c7306120e5c607888d01663f6c49f88a5010605fc0bb80e506662cc43088f3093fb244c76d86bd145222b644f89fc894b0b4c1dc8327094a27344e388b511da240c6418c731c863d1c1848397072a343c419883503aa02cc14f868d026222f445f88a5115a2384072810904ae1d644a288c9001229e4050809f1d1e2ada252c2d30772244c40d86490ca2265c7ee8f19106a276c4ec89df116a23b4482897318e60c2451b8397181e21c406980b31fb624fc453808302fe05dc0728f310c221292798c6cd025601342b34f1992260ee435e86bf1db6340e68189f09db7244c35e88c3133620045394e999da227344e388ed12063e0263bced11a323b1a53cc68b0d1a0b4c1dc899b139a271c476890319060c241cb8395106603547b6499b8d161a3416983b91226206c3288997181e22445f9899b14f220cc4ed89d911da24147ed839694f30b4c1dc87b1053e0e543c2890711da28da4cbc2d318ed263e79880e4926f2a6c5068b8506c6265c461c2d3077226dc4da8cb919f6241464189131da20e5c41a86510d1a3f6a3adc9d112e61b223aac6511ea51b0651f89f515060fdc1fc82d307722b0c3088801136e26d44df8cb919f624146418cf112263b4440d8e430612194413f80d50d8221c44448891106222fc46e899b1dce04c43c2839903ae095a38acc0f0e2a2fca3a3c7ab17811c563458f930a76194479186cc8ddf1d5c12b46c5805600a400081288ac30fdc1fc888f17e622fc2b046c187ee0fd41fc82d30d161a1c35f888f17e6340c45f88af181e09ec1cc81311f7a3b6a2b0c9130ca20ee440d8ed107ee0fe41698c0f1dce09ec3c18399026202f4005800d12321c543774495939a244c32886490772206c76889db120e0fdc1fc82d318e6390c7a383091fce3f6c0ea888901a6295c1cc88dd1c96095c52d87531c75001e00389cd19d2125455b88010a93184453f449587720b4c00389cd11da0c240698e4303aa074c51b8f4718e627444b989c71906240c4e7889519d224b41fb83f9092a129430884730e76017c32980d902aa053c1cc8a3b0a3b183428e86cb0a763a6228ec6110bee1a0c345882f010e2264471886904ae1bac4a284510eba1de4567851d14f237d456c451d97ba2e3c276c4870e2112962f58b851772161c2dd848714e911ce3088a3b077227344768e4303aa28dc16983091e8e31cc4e88973138e320c48189cf07ee0fe423986510d7a3f6c607888910620e645f988dd0f5e095a239c61107ee0fe42398c0f11862fcc0d3868b0a761b2a239c61107ee0fe416983b908e620c425285610f5e1b2c7be8f18894b223c5f988a71efa039405a80b3128a1d641cc44738c1a18441fb83f905a60ee434586c1111e21cc5f988a712423df4072877d001a02d40598473128a0e643ad851c892b0b4c40084951d8e2b7224ac8010772390c0ea8a3705a60c247a38c73094a19243288494894b29cc1fb83f905a60ee47c9808711322fcc4c78c0f1efa1df425286c7106215943d58746894b29cc4178add01aa21a437584ed0eb9001e1fb83f905a60ee44898ed1103619243288fdd000e23b44968ce918e6390c7a38309146e0754607889110e2034c49288a7092a17ac35e86c50a921844072800d016a251400284a517e515265c285870b7112962fb860d0e76129449b8ee70eaa20c42a489de892b3f741698c731e8e0ee418480d3181e28dc1fb83f910022e145398bb90b0e2fcc2de8461090e2dcc2b18add01aa01347f18495099d3f7616983b9156e2a6c3a0858715563f742f5860d1fca2a5a7eec801136e33ec18480d30b7a121c7ebc745152d001e1698fd7000e00ac0148a29000231cc3088a7191e233c409440079fae276c48389130ca20ee440d8ed107ee0fe41698a71007a001c01d8a730c2220044db89bf19f633c47a38fdb025622441cc86bf11c620c43a9825694e33f5c4ed83b912263b441fb83f914e21944324881b0bd6184435e8a4514ea2e14418858d1fca1ea45dc8783181e2fcc68f8d09178129c67f3887d138223a44ed89070772206c3bc89130ca2192476883f707ea0fe41c58801170a) (q (ReplayFast.packedGroup 6 0xb41864ddd922637743634f0f901e3c3a7b3c859000d3d8e2bc85ce9dcb0bbc17689c2945f187c5fc493986c235dc7a38c0e86771ca419d821f0ffa2f4c2c58046926f1a0c6ac48c3800e22ce427886790b22d82360ce4b1ee23562239c5510a0d03667f5863e80fb121c004c7870e11001e06c8afb00fa3e545d78afb0772203c1698009000e2e143268913138e240c6418397072a20cc239883480132ebc57d80091745036603e880f01b2298c50c8aa715e60d8c5cd86c116fa3f347e983f907ee3f2a360c59706c6203c2c3886707f224e206cc0d9094b0d8c7ce4473853e3eaa06cc07d0772203c231847313b627644768ce91972316c400881b03a61bfc3bc80d915da3be42768af488e701f406c8a3f13ea2a0c40786c1106a339434684731d1e2b0a239c80f094a0ee44db8cb91226206c32888b281b301f4231880f01b2001c49b44638c9a3e4465d8912800f203c2318fc9000d036603e880f001203642398a151546230a004c597101e001c2528597101e001c004407d80fa1122440c9d70ee91afe2ca8f628a272f1c36f8bb880fb01f44ed8ce90a262bf45e683631ee9144e03e8f8113b633a47478f5280fb01f422443eb85da1ff203ecf9f0d7e2b7c35f888100fa0fac5d28f6715fa0d8c3088d65136e33ec6bb8597137e25cc7b28513136a01744078e8d166620d44188cf306c633ec55e8a2d145e2aec53b87a9101e0b4c7728bc90f5e3cf439384930baa046c7ee8fa29dcb161c3fe82ef05da28e4281863f0cd23ba21f5c6bf174a1afc57e880f11023a34599883107d61a943508cf3157a28bc3d48729043e08847c14bfb896a1c9a1f5c6bf15fa18446b289b719f6203c4408e8d166620c403e82d319e6161c1b18abd145e1ea47728bc91eee1d045dd83eb0e521c9c10f82210aae37045fd8f8305de065c0684f7781a60c2c0e981db1eee2eea772c587145e289c3fe82ef05da26cc2818ee51ee2191235fc6bf1f4d3fae0cb86449fd3088439446bf8d7e01f27f3c1a7111e231a762c2210e611afe35f8ec49f7b03d40944fa381f221942bf893b089e173a7b8c161018203ba35fc74110aa1afc6498b5885330a64400488191023e7a7b6c6170bc52206343868300fa22047b3cf7115f922067d38f5300fa18441b28801136e33ec03f83650d060b4c1c588810d0e3d9c42a8b529ecf185c762c74510aa2d3a679c73b178522062c38667133e16d42dc8d590c7e034c0b080c1028e11542908309012e02241d985070f2a209a1dbc2d3076d1afe42a87990e822d6203ec07d089311245d846bd85a60c241cb839501b6060c7b6444990aa2d5a03ec07d03a90a664df89731e5d07565d2807f90aa2d5203ecfa300fa3f6c14c807f1ef9035e3c7882680ff193c3258f9f01c218141b0880f106a0fdc1fc883105a635947b289b7137e323467d897318ea0c2c79781db03aa035c448807f1a3e1ebc6c5844885330a647be43b7876e3b1214cc64f15ba203c41a83f707f20d8c3018f651e9e26dc4df8cfb12e631d47978a3b110101f6324880f05a61a0c346868b0d0e1af403e8a8313ea28fc57d8aed15de1634320812f15860d946b280e1136e33ec4828309076a3d9c79e883307360e5c13c829f1ece2fca03ec2991efa0d8435e86bf01c201f404f8ab7025a33cc7a74299959e2b7453f86bd0d160d8c7b28f4f136e33ec63a8f67053228ec79e4fa39ea63e8c7ed8f7d101e20d41fb83f91f7a3e7a7eec1d506153ef61b0860501c23ef44078d6501ae26fc4b98f929f473e8c7edcafd1f4f21545744fa39f463df26bbc2d3076e35da7d1c3610c0a03847de807d9f4e3e7c070860506c21a2c346880f05a6359406b89b700fa33ec7d1830a9f7b0294050809f0d9e04b445a89709f4f0fdc345868d01ae3e7e5e68f8190aa2d7a06bc0e10c0a0d841698d651eca26dc4df8c8d19f633c463a830b03aa035c01e803b02513df65c3885516a10a664f88a3b05313dbe3a28a5285330d8c4078f9f05313d961b18f649ea72b7c42a8aca9ea30eec40d827b07293cf61fc83f717e53c8636486c7034e14547904f3785b23cf2798c61110013c6607481729db720d41fb83f9103a20643638f93077614546084e998e821d145888c93160d340e1b38ac497c31d145834a798a3e15d252aca890032007400d89a693fb231c0bc81a693371cec589499782361b224b3c5f7173114763268b7a88eb121c3864473900217dc306873b17162da47a88b9e82ab223448f847481b30fdc1fc859705a60ee450a8a5f15462e8c3a08967139a273c4e389d111da33a444a8903190625cc7218f47061220040e981d508e61cec02f865302aa03640a7851d0731259e3a08b9d071629543bc849910fa270440089098c222b4a24cc3b91c86074c385446396f60fdc1fc84630c062e8a05bc17f016e04c223ac90917e612644b185cf0dfa111c23a4965830a05ec09549638ac61264267490983121a145f9490797120b4c1dc8741177a241c4e688ed19d20c2440080d30bd6183479b85ba920f1d045de8b8912261924483887d138220042f5860d1fca2dda483c3b917121d045de82d30612034c2de84871f59219e5538a1914c60b4c1dc8907139a271c476890319060c241cb8833106a33940a780b31212060c433490785a60ee4489881b0a36265c32c815302b6) (ReplayFast.packedGroup 6 0x540099043135e0b3c4f689e7004e0b9417589a713fe0d647689071981e2fcc837c3fb1d9a20ca82ac8071f2620c441a880713da279c013882f054a39a482a86c8a0d7005c00a8013208626bc3fd8037006617ac301906aa0db2134503506b8b762712834c2690ee1419e3fd9065802e005400986490c9a267c4e2506399ca1a4a37bccb90dee20622cfc59f061541863a08978a0bf1eec68446f7991a24ec37b85a0a0bb0c2c38185a6a0b7159c0d286cea0b300dc00b8015002600d438787790f3220644d95057802e00540099043100226ba82ac17b1821412601880352091413e00b80150026410c4d78031006a395450f8741209d414e50d857309d141460ce81970759411682285bca09f41244fb504d8e4e1cb43e38222a0971b843718860a0930b2c1254da98af217cc0708da91b61411e3c4876ea08b199c4ba504390b2281a605c46d08ca302a820c919138d30962f685791b6230946b3503f8aa619126a0cd4112f140f61b388009f9318547e4503b8f261e4403a503980e201bc3d3503788b6153425f5035893a127c5fa503387be0f8403a4bf98af217cc5fc5031827a1912817c453097d1a162fc86851dfd40b639b8afe9ad317cc6b4502b87560a1c1d85029853606fc12a502799c60ebc1588ed6a04b1fd418350238a1611ba810cc13168126c6554801b003226c2604c1d71811407e1df87831035407637182d51275406e1b88348a02701046079012a033301448c833306621b9c07b80fb1871405e35587d7107d40560c98112a027150c0c48bf2a0230ccc1508334892f15fc24b85d2a01f08641bb8246a01b035416b83089ffb120c4614ff9803600740224d77851e1c2a64bcc9720122b2a64bcc971ffa0ee4169890706c230f442e8b5e992f3ff44838c970bd61aec42e8b5f16a218846bb8aca9eeb07ec7b2c7bb0e5135de1b083b9101e0b4c7a78f65136e32e467d891310363dd46bb851b0e8a2a5c32c4c97920e40245af874116b22d4454a8053192e3fe2805c033006e16fa804c85d120d401e3098800a00b17942ab8d2ca007184c2fe8b94a0031cec5b74fff89121c227fec9071ff7214c42e8b609ff31d145a74c3d8c1603846b28c3d06113fde2f88f889feb06ec13b82569fe706f40ef4ff18be215e47f7c5d11b662002538c0e1025121ee015802910f631cc53889f09fdb32444a34fc59f8a2fca7f5c5870cba16e27e2cfc512313f8e22c855109713f4e37688689f9b1a7c34e8f8299871e8c6614fcb806a00dc3874fc98b0a16e27d5c041007a174a7d1c6e512753e5603089429e4316147f24bf981c21692520c61b17f1241e4838a4110b22c12754c653077a207274cc9711cd21d544444e3f91b638c471f8f8897c3118472c49979c62236c4b98d9f132e3e22520cf951026241c58d8b0f15c62c5c42f8ea914821a0c3438b0d161616345f08b17161e2b8c39d8fa316263c446848df50f522c247448c851f2129067548b17101e2b8c41a89db13b2277c6748cb912e61d145838b17150e27e45878ae30e762c4c52087dd0f8e1f1474c8a55161205d432686031f22207440c836707760ef47904a4195c62c5c39d8b131a12290468188009d532c5c58783f516023aa43418687161a2c2c2c68fa29f4f09fc40d4fa395122b8c3a2873b160e2c4c2578d451b3217a408789a69d532c5c5718745160e0fbc58b880f161e2b8c7d187a90fba1f8c4188e9913b627644ef8b0919d232e44b9864d0c063e4440e86c906a60ecc7544fa387ea2c045718b170e762c4c3a08b1107de203c5438a4313f227ec5878d090e521c9c520821f044212a42568a3914aa0bbc085834b06a620044db89b5137e33a465c8c8312e639a476d864d1612121c7a64da38c92368a7cfc2031e113e564838f81960a215458c4f7788aa14842464c779ee216f2483c005120e31da0f3c1e70e153d9e42c8b62920f2bfc4838b628eb71d6c4894907920e21645e7490797660d8c2318b89174e161c4834f47910a22326aec5a703a63e5a68cc12f073131de00289639f662f4249ccc9316ed24b624388c38b0a185c2da46ef8162041a003c5870cce16e2002c007000a158642c8b56838307043774005800a001c42c8ae8800b230c00380050ac123be68c89128ac30ee4169885916a2193448989cd11da2b2c1b08d5c809b346418440059186001c7b380050d061a1c026433b8b0a161c785404d940e2a545aa8b5315961b041b086490cd2244c4e688ed146e316c5ac81d318a500165658597101e0d84026883513b232e45aa8587000901360268b5482ab121c2dd404d949e2a4c50283610b2e0ee440782d30b0e0cec026883113b627644768cb90612244c069864919c216e47258b4f0bd605545a9404d949e2a4c502880f05a60d8463b8597077220142f586190c4a2d4c5a7804d139a274447688db12e60c247a3875501aa3ccc7f18545092b15fc2e7404d809a293c5498a050772203c40d877902aa23bc474892f120615844b1874308c21c245ac41559226194440783b9103601341fb83f905a60d8463b84951e8e24e449688db02a90cee2c38a95140e0ee4169880306760c2462d8a3701a6074c5ac85b90cd2314a65fcb5b13a73a6c5ae433b901e23a465f87a9149e2a4c5038a051d42203c474887d1206320c4e985611a3e0cec5ad4f758056))) (q (q (ReplayFast.packedGroup 6 0x1412822c8551385402e0b181469fc30a141364fcb81fe35c27d1c16b03613c9e172842a9d6b1a1c3634c0988da11946044e7d8026011c0248733131a39563dd872a9c2f174c2a185d0943f0dcc2018c4a940f075c16a830a93f70dcc1a748ef81fe049a1bac8ef18b5009e3e89068802f407c1df8ca6802b064c08a40139caa287c5038027002e005400989c306ea0dcc4fd4d4182220d42347c68f1a3d281e8278a068163089415b80b099f31eac7104c6581ea319251ec7a90ee128ce3268dac945715e42e94a238c7e156c3b74a1b8fa61a9c41f417d82f605f441a4a13856a0892501c80b103527fe404881c93f741844d749f785ba15f449d45398d9e14e42b349f387a60c8a4f6c8091f45279e2f98db0934f085c397461d8c9a244a0ffc2690761076646881de829f181c40040b1855e1dc2036c2690eed01ae15c842880d309a420c83b0806f07647f04027804e281a01ad063106900ce08985e88063182470b4027802e0054009806b1456053c00a8013002e01ac5158027138a00540098017102600c4019862513f63502019c069006e00cc03685bb2016161c33e40318066005c00a80130c463fac4ba4027804e00c450985f313e500c600b8013002a00c44d489a30c0a280c50d40318c1227ca013c06b1456009c42d8a1a804f00540098017006a02c40358a2b1cfa269c4d189ff004e287c4268a33006e00c432681ff004a18744d4861f0e2222ee3f284e88c3b13042cb8017006a31420ffc6871849009e4f989ff002a004c00b8035016201ac5158e7d134e213451989f7144627ec4bc80270ef21dec4d587bb11761dc2013c2d106ae03840ed830b11d2301407d88ed139a23c46788c83100e27b44f380270c3a407c505881903fe0f04326865510e2303c4638bf303523ad4672461d802e005400988e911da30144e68335103203d407f864d004a286c4ba861d19f1282e026881a93ef1cdc4fb89fb86fe4122035c0b1147a00cc01a806b13f60f1c19148bb84d21eec111872880d7005c00a801300d622ea4cfc7af1ba122ee4bc87411caa287a338c3fd0666061c41a406b93fe21345198671133e02c445d8a0b100e005c00a80131346184c165806b0e7e287a035c359100226d460282d1147a01ac0188015006a3f2c3c382450ef207ec3a4833107660fbc1d482af04dd03ee1fe80fb06653a464008db30ba535567488334917719241ac82d1006e00cc0188017002a004c01a82cb048a07ec4d188bb136a301419a80ff004a280c50d89750c9a16344e286170b6d280e01b80310ae6186c274499f8ce2213451989ff133e217450d499f933e18444f9499f900e0d6416889ed13ce009c40089b7136a26fc65c8c83180a25cc40e88191da23b2c7c983bf0ef23f2c50f878120e122ee01b803110023a3c2f590528ce3005c00a80130b8b21544d9459d928e1fe4648887d0b4a1c04185417f8b0e16f20a9c3c510e22432058c9ff109a280c058815302fe27ca14dc5f1100105fe00b8015002626bc4d9829b138a05fc50d8671133d0a6e5198013002a005c4d989af06be0fd416c8037006a182c63d83310536287c3cc8710853700c401a81fb0e8241e20bfca330d76203c01b8033002e00540099075134e3a3c4da8c831d1a0cec82241538026005400b80b1029f21444d9411f8dba35aa058ca03109a27fc0a780b113f6047c8398a2a823f27fc42680b113f628f401b8033002e0054009803506420de44bc870d0e82287a058c6bb1466203c1fa82d913da279c00b8015004e004c1dc908710b626bc14d80b1061223a44768c83180a240c4e68e891d1a33941998ecd072e3d44489881b030e374428d8153111102c61dc880f07ea0b644f689e70b3a244c6aa89cd138e23e4641890306663a3467283970162047c0bf85c51e4d16762f58017002a004c324859d2016271214dc3b9101e0fd416c89ed13ce009c3a48801136e26d465c8cfb120a320c4898f511d123a3467283b70a361af432c414f909a28cc501880f13fe0fd416c89ed13ce005c00a801314360a6c4d383b912ea41944898d55139a271c47688f91906240c7658ce5072e0e5414f8bf31176053c843c35713e5053e1848333029e02da832c017002a004c32690650b0e271214dc84d1466280c4ff880f07ea0b6451e89ed13ce00cc00b8015004e004c01a907306420c8c4d783530766268c3088801136e26d465c89051906301440e8ea91ea20e547658ce506621944444829b1ba142161ac8462a1071114277508199763e427eac6891fa941fe08185d0933f25d42c3899ea0fb301419a507b90e224341e1507993ee0b2c1225073947a00cc01a9072a0ef24644da5075947a00cc01a83dd064541ce1bd8320a0db0f1c1d44ec9901e0fe4764506b86ca30f2833c5f11b3d41660ae81591b3d415e1dc8748a0ab0854205834e947b005c00a8013147a26cc42a8a06a08707741834a3d947a286c42e8a06947b204c83690430d76217c8358a3d20ae0d4c8274a3da0d6419c8368a33100e0b3c4f689e7004e26dc4da89bf19d232e46418c0512e6207440c905907660a0450f87811f264154346907314060ee475489fb181e3ccc5f982e3147a20cc4ff83531d9941ce8368a3320ce41ac67489b5190626fc4b98807136e32e440c881d0502416450f878120aa1a347c98c05002e) (ReplayFast.packedGroup 6 0x193404e89d919721ccc71c8e0f156102766d08ab91c562aa43018d97157a193403380630b2e1a0454a80a9013a0f1c2158969217110ae6d08ab91c562aa44038a950116022404683ef1d12343c41a87a915421a0c728858d0c820e8c4f58e391c7a1de43b88ab4813b38ac6cb8abd15520274546842b0f5238ec6ba442b9b422ae43998d8d156102767158aa91b422ae45488ec90c06201c3268a95105202ac054808b01120c9c5fe8c9d1d1a10ac3d48aa10d1602741a9843f076620744f5c9cd19d235443998a991a122ac204ec3f505b238ac554864d1b422ae43018807146a02744f58801136e26d465c8905180a38e47548f511d9a1e046084f27811602241718f26886b0b4421a50d5804203ba867cdb7106535d66ba8aa09d6f193471c4e238d0e15e432685cf1d6e38e26e6c51b0a2a1b3a6c6c7411c4535d6378806521aa435c55c8d8d15621cdc54283771aea433c0fb4d8da1ae2ae46d58dcd1b1a2a1286bc7410e661cfc5428ab117ca2a6286ac0ab014e435455c87410e662a14558836f1a9d43561b888050c3e2a6439a8743156236ac5425033a0661ff280dc2e3203538a61758e289f8717b47e150d393b6236c7c450d19c3e1ff2867c0ab014e092c0e28248a19b116425d50cb81861ff26e2c6870bf230ac6e28efea19307a438550c7815a02ac6f450c5828a3562861c01f028d430641a81850ba1354605580a70116022404688010e721cfc3a2835315622ab45428d5104962a340f7835914a942fe32b881ca17b164c3fe50b786e639ca7e7c5471f9d336e02e8c8319b530be2ca8c2ea16b07a419150b38f6a3a22817c9db13b238c465c8cdf0b413f7e7148e509c3f033470f8fdd85e225aa7cac0f106453a96281863e9b4f320c6d34e239a262a12697c321017e395a61ec365187a03846974db583461b226d2c0ad014e121c2714d718e662ae2667c145075d31b61dc8308983f3e542b34aa5927e159a4eac1450c8921b675382229057032c60f46618c9a418c54e400793aa001a2e6c2d51fb9001e6368a991c4631b48178ab1216220044da8c8300ba001c55e88070b9a42dc41887a90cc220ac431c5891fbd20ae2e0808d0e5712e439346619d4a2a722e6c007157a201c8178ab1216220044da8c83136e32e405680ab0c9220643bc85cd1b5e20c22e6c007157a201c8178ab10cc242c440089b5136e32e432488190ef22a9402e86870b9a2aa432e8a9d185242d2003c79918da40bc55890b1100226dc67d8c8d0116022404687090e1611840e9872b14aa333c54e800701a616cc6d2472b953233446da4007800e2a92330d02f15621cac54e90b310561cac54e8579205e022c044808d136e35c46468cb90d0e42dc7288aa90c92218c33085a1157a1184403886c90571cac54e902f156220ac859d0b1053520ae2bc808b011202344db89b5191a32e402e85d11f8642dc4158e511552192443186610b422af466fc46110db337c40c472b815a02ac3958649154a19743338aa9157a1a1c40390b3136e35c465c87a91bd22062395cc6d153240bc55890b710da17442ea87f7092642cc4da8d71180a1ea43a28a851a261cac54681fb21620cd2859d02f21662ac2436cc6d153240bc55880ad015602a44ac88db129232e44ed89bf0e7e2ab46908ab5101a20c441a87a907de1fac3bc8799157a200440d8a9506a621b2636d02f18da218c85b8aad156202b405384e709d2124c22990b1100226d4641805d0b9e17543f780f5106a0fbc5408eff151a31e41a890bb843242e63a08a84a16f02b405486830d0e1b6c5544c6da05e2ac405680a718da139c2748a9d0926118485a8949137e42ca85ac579205e2ac405680a90b9e1a0c3438aa90db619242d08c8d136e42ce40090b19bf22a02817c5c10e2602b4053808d0e722a64273902f09d11e463c8847f0ede156422f50af880642b40b08bfea15b0db418f45cb8fee172a509c34d14260d2a855c16f1a8e42a601080f0a14f09ac3ba509f86420c740b6909ea14b0b9418e90a3879e0f4403a50a185ce0c8418e870b0e1a05b4297909f852601d284ec6871062173c2a284a298431da41488c21182d426e17882f3137542662c286190b69425e298817100e9425615487eaa127085c394509187720efc1ff890f1111423e3aa86c70d92158c0ab8c10a11b2a3400d8019003a26ea845c2e905ce28e41728ed32113116439350878e521c9c254821f009141e6030899d0f09389e7138330a07f161c81f8d5893472a0400d801d0032268a08fc2d1023d41d63fd8349069a066408a503789d240dc272507382da03ba838ca7d06a13e7e7cf83310666080c07f8ad89f3f2e447cf8b3ca0cb0c840628e56802f077400b449588861252831c08b01120234819c5871ca1004e00990329f9b004c7e64ff980263fe2661c013198540ee009903a91cb004c4724f8380263e0a78ac0131e293bce0098ef29dd7004c7754f0380263c0a048c013012137060098dc09dd3004c7744a278026289a047c013011d011600980448127004c04940478026011a75fc0131d7d012600980489473004c51c4e5d80263972692c0131a49305e0098c169db3004c76c4e578026395a601c013180530760098c1c98a7004c6294075802601d23cac0130f29418607785bca0a705c40b283aca09f14bc24650498a42)) (q (ReplayFast.packedGroup 6 0x1c52a8065155a0384054cd5d1b91029e046808b0112001c52a8913152202ac05383730152092c1d981d317e125ae046808b0112001c4b58a54951338ac5548603011a022c044800714aa25ac4004a0b9b2e2af47158aa9013a1de40318a9d0c9a180c003822d00ca2ab438587091b8e118450589b7191a376c2d04a0b811a022c04480071e9e2952031c063153201946498aac908b121c2de40079b422ae40038845150a0d9c5404845800e0d4c0328aad0156029c6ea40ad906a0fbc65740079b422ae40318a9900ca2ab471580ad1542211456080071b26121c3154845957201945568d6f015a2a8454a8065155a018c54c8487153a211455e8df3190e282a056c065155a018c54c80ad08f6360c54440ad80c62a6405680a71bf1381616c89ec9bf70fd47844df989d2138c2eb84a71c2937de3268e589be702743bc80631532019455687091be6121c54e4df380ca2ab47158aa9013a19343bc8c291cb1378e00f81e91cad373e111872c9aa3034c2d3406380c62a52690c2f10ff9018e42c806280cf16143fe4063909a21545608ab91c562aa43068d93011602240468abd100e35444da8c831a42255c03180671c7620c455086831ca2163431f4067813a1ea486340639c56018c0338dcf0d0216b40034d21957201945568d211bed36ae42a8abc9b2701945568d6f932e1c2263cc2eb082e0d225f8cca710392f8600f80ee932f019455687790f32027455e49378c0621da313c64d210238e204eca95013a2134560409d9c562aa44cb8ab9013a2a7449b8aa10bda193405680a71c72388c00389cd0926189c7188be109c52ad64038ab1a05e38ea4cbc93715422a5404e8a9d1c562aa42f6864d150221245608e390d0e27344cb89d0926f24dc544c08b011202347ef4a0b9c563e44554496b86ca2a024a8c80b20ad24de6d08ab91502027454e8e2b1552180c326893715120b941718a91151a202c1af8bf1100124de04e8a9d1c562aa4301864d06ca03844008d61136e1fbc70445a990160ee450542f581c20d5c184409d90ea38ac554808b0112018c04685a914aa2a043088d65126e0d944db89b5197233ec6418e5105ea03bc7b880c3013a206c6f083b315222a5486283ab0d060fbc20488351581027603180ef0186201c04e8ac085eb0bd45588e2b00ca2ab4046808b011216a452a8a81126e39442c385bd090e1ffc2dc8e250c591ae63458d1e8b53019455682f51562381c35c89510b5238524a8c065155a2f7c55a46b980ca2ab42408ab517be019455684810b1225442de80210d7125460328aad09022ad43868a811c0a24de7158aa9126e35bc4e649378c9238e44a846b980c603ba330c62d0b690bd635c896b15820bd42bb86610b0a364a17acac1100e38ac5548ab50116022404687fd1bc6295449b8021004631e454882f51bc236ac4e68ab9150235be6748e8e98f301945568ac10ffa02340458089156a378c52a8937090200847158aa912d62a641758a8d18f227346748da1157218346b74c7980c638e43249060926f31e470f8a8d126e2a441798fdc926f201c7158aa9011602240468de107ea271c6418e511a1e20d46e789369bc701945568d8309022f7a6f0c3b91035369625c8be69b2738ac5548aa10d0e2a642fa8807103227344e888db12e637ec2e7496b956a01945568e2b1552022c044808d1c6a121c6d28ab90e1a2f7c2548a8103a6078c52a8df912d63a3c2c589b719f6316c5488d7385e61ff255ac065155a022c044808d00ce2a146c98ab11b422ae43a28a991bc2369469085eb09522ad45408507101240f44db8cb91032418c3248d731ca1364e0328aad0e761cf455c8e35153135f60e682229aeb172c6d84d7188b23b4a63fc1c703e928d6135877080cb019454049eb8b1a31fa4a7c211069119867158661155121fe24f8684813b202c54887f1011a022c0448a5501a63dc418483b31be60eaa032c0651582211c04e8d71156110ae00f81c51cad02760328ac108560194560887f0f9a027451a8a990de21ffc71580ad014e019c3938d09095218ac24784e890ff019456086f11af902766ba8ab910fe42ec04e487f9aea2ae451a8a99129e0194560808b01120234546887f13d6364c4da8c05066a0b3c8194d9380ca2b0443f8e2b1e622aa26c6c2d1066931ee63d83349aeb01947164d73a1a2191251ac06515821cfc215494f80ca2b040fd8ca090ff0d7c215ca9510922ae204ec06519422b02032c6f10156029c045808900ca02346d08ab9013a295421589b7136a33ec60287410e661cfc43f8a8515622a645468a811bf20b444a783071b920ecc54e89eb06660cd41f783f503f62a4412281f701360bc41d449eb81ea03fc6378aa0929f2a0443f8a8d1b422ae439f8a990e662ac43a08a85085626d460280ad0156029c0e98d93048a07ec6b980ff1542342425787bb129e139a054c0ab01520dcc201843e885702340458089013a29546d08ab91c562aa47478a80813b368455c842b013a26dc400873321622ac243fcda115722a5405580a70e821ccc43f409d813a2a74044808b011a365c55e8e510b0e32e46d08ab9152a20a405489eb156a36241d98741150a25a479387fc93d7027454e80890116023472885871b422ae43998ab10f76422c3fe442b9c56378a04ecd97157a368455c8e2b1552) (ReplayFast.packedGroup 6 0x64c1d85159856a10a28abc6030be22ecc34a8b989d4b164c75243f187e20fcc5f951238036448a4f9c2e513e535d64ac88f71ae945562c3903f12ae19128a9ca59064532662de85b501a617ac64c8308a2a336b45c5514f88ee138c28f845e9c9f0784727514d8c423f828a5c7cd107d45263fe82e705d201228a3c1e318a145162308bdea28707ac1925141895e1cba89fd1330e4d411617782ed208944f60cb82eb07623b74143826ea2770bb40474f518c2e3d4289cc21506a144de2dd8a6101dd1b4636986d0a26b12a45f146d18da216d2898d11f0d5a44c26a0c2ed0422350286cc7d721b144ce25a8048a263447c3558018a25f182c3038acc9a83107c6a0512d9b261cb2895c111081a0d4288dc4b7081a102c88d512986e64402893c403075542de10c83731b2e42da892c4eb08bd448e00c801d135944862ad819d0572006a88fc10f0b2217a288ec40d01160b8c1b6840b1bf20d3288dc01b222144663e887cf1bf1445e468888ca22b140c7ff511385c60dbc7395111896a12dc00c8048804b007400c801b0049239611088e50bd1443e171836f1b8d443672b80f100de07d2885c72904420272884c2cd1cc5441e20b883ea20b1f04682c2c10fd51b2e68286caa20707340e4824494b30ba417389ac82a730946e48a590c9a193c32581dd02a5267e3d8899ea20308641a650ff8c1635921ecc3db07b201d287ec5871ab218fc09e84fb00e943ee3bb89e5141543e61bb8052a1ef18646ff50f58c4a3472879cacb06be2c7a878c811167d43be83a8211008d43b62c4858b090e0094875c1e30e19439e0f0831c9e731ca479c872c9de312240f4870e84cf099c00d45ab8b560f7c1f08ef08b571fec19190e70b56330c41350e98b0a161c5c550e78ff603b419150e587960f2403a50e387ae0f5403a4ef180ea330c7784c1b98360cc2838c41720e220fa870c3870639311636f8d890ef631126adc83319ca356a0a4c14900ea06541ea825f0751437e86f8af50e762ed286fc7330e822bda84bcbbb0e822bf2003c007212d427e003909ea14b001c85250a1800e4282009c00700253f360038fcc9987001c661503b800e40ea472c00711c93c560038f149de7001c7794eeb800e3baa781c0071e053ba60038ee88037001c00d4019800e006200ec007003939760038e5c9a4b001c6924e61800e398260bc007182d3b660038ed89a8b001c6a24c03800e300a60ec0071839313e0038c4e98a7001c6294053800e014a02ac00700a9310e0038c4280eb001c03a4795800e1e5286ec28120f541de2bc90770535436e2bd857d18714366256872ea1af001c334866500e94346148832282ef001c00e81769c93001c35386a91c91433629785310b79431e00381ef19a21c34297909ea18b177c75e50a3800e428a85dc17107d142e63268e3c91c3001c00e88e0a163001c00987991ced365e003834d0e5a365c39450918aaa42062c6864713d618fc831c1651c0d418682b85e30b0a16440785057817e044a76ec19d1db9415603981f68cdf001c337867300e940d62fa8d62a067199432249b3a04616542c989b3100e26b2811cba7202b201c5d24fff8eea1dbc159826c9ff31cec5734fe782de0c7a7f0c007090e3f94384870d14c214c414880749fbf154422c850489ff008c27f826e9fbb043c1a84eef83c63bba7ddc7d9107d381e0c98e069f73059c0d74f83827a0eba7adc73316253d4625585e09e771eac58a4f3186be2c02794c10d011d307e0cc80d09397193434389cb0bda15e440389db13b2277c71888db197225cc6d68d9f0b9e38e440e8eb508da056424f8783183d3c9e2a58a789e3f27645fe4dfd87ea0b646fe4f0d87ea0b6419c4f05920e2c0a754c28305993a3610a8d489ce335743644e6f8c3e265a727c213048d379e4048de71c7938fe2f68e229c6b155c0454e2d851e0ea2610c0070a0613ec09e814500ea30840484e2b96060b645804e258a46141a70fc5791c2b410440c4e0f8c8e18fc0b281469c1301bc3404e07818e051a6fcc00700323fe228ec51d173537ce1f386470c7e05946f0c52d0d01371e10a83489b5705b41f64da9800e006c00e80191365368627284e70a4e123a6cbc1991885364e15b80889b1704442f14089800e022264bc7f31e51321e17b8c96800b0bdc0024a5985a2321a33dc2ef14b119e633c80710cf51c5640387149b070f048484c97845a325a61ec60b187930260168c089adf010481a4d5d8be638fa69dc80b1ea134060168d8a800b20a40024791901a3cea100c03f040113c62788790990f0d5c6d44bf181423f9a560cd091f752af62c48f04957328847ad4ab587163c32556c80f1cdd2aa64058ea895431e6c7ff4a9d8bfe40f254cc44b1e3d2a564058de095231f1c8494a8d901e3a32544c80f1ce12a163e6873095030dcc82a4445888a408a0e0c27b0381282e1578fb8932f1544866498d838e3f824b5c0c7202921d6272854d09d102ae003801b003200744c640a7800e393a04ecd3b011900560638014811b001c00c801d003628e2045c0071a01022600d8f8280cb2e1c5e88fc3172d001e003887480c7193455a4007800e2a744cb8062800f282c5428a951b5638ac5548603011a022c044800714aa02743268779151226dc6468cb919f625ac0538a8d05a22a04046808b0112))))) (q (q (q (ReplayFast.packedGroup 6 0x93451e52c587720b4c1ca4d0386c6340a961d0e5224f0bac89352c1a1ae356295ed2bd16e94afe28389d4a57b2d943268b6aa5772dd424d8b96a3eb1054209801a9827320c609917919f247d2667c2f3199d4ae669481f1183927a64f48832a56f435c2de52a985ca05149548c2ea56b164c320863f027a13dc03a52b3828a30bc81583ab0c8e435c8f481710a461a02958c24d07514a8e4eb92a303e505de00c8176a1370bac84d52af8f8241a2758d1971d6147a632f91e89c5b38b40f952ad8a021efc3b752aba056435a941c4fd003938260398e08a4fb4a0c301927ca553191c29190a3254f338c1d782b104dd4a9666d8ab8a5470a3c1d652a18b2600740a18646a53f3a845b1529d95da080c591529b809201142f352998592439414a4287850e1dd294bd0e507594a563d58de6a52720c45e752918d421a9400e528f965219345915267a4ce2eb2946c5ef0be62b32945c7ab16b94a2636f8bc8a50f0b2c1b9843ea41b402c906528587120d2a941cb650c1a2df28d0d1a116e14a0607f8d8ca4ff085415d527d8c0e2daa8d0cb83177e2e4c8d0927b8af2358a93cc35d15d1288e2c980d9144648bc00e4dc19d7e3702717ce2f0ee93a5e1788e96a4ef05b4068526d85e249b2107c20f057549d657b87ab15f149ce2bc8790a4e3050c1d8526f8aae156c398519f85e2467c10e801aa4db09ac1d8526b96b249a63bd8b5ca4cf19345c1519fa33e006a925d24b02293a0604c8e80a4cb08841a4526393b63a72930c587242245544ab91ab812e463a7a1cf4316ce46ac5bc525fa4662e0292ed23d172d48ce9198bc2a4b7305440e5259982a495e40e9255a3b22cda4d7c2e9135d411682287fca4a703fc79b5205a40a400c2ff8b6694672f245c98bad14662e0a928c0891bf20d3a927c0c7008932b62c68caca49b2d2c5a0864d1675492e0cd924aa2e345c45e7524b8326190a7dacfb51711288e2808a22a493011402389faa48f2d043438b3ca48b0b8c1b7831ca487060409851dd9cfe2e545c285f315b939fe8ee8e7ea4830e641cb829d04ad485e4059216a44b489403a4c7398e627e291fcf2f154d48f65c6864d16f148ee16c8b30a47302347768a38a46f04046b75235817e0112919c64d175548c61bc8320a45f1dbc1598774a45b0d641b28ac6a4572d0c5fe8b2aa4532d145468b2ca44f0064055801b0e6625ea912c7d504ba1dc2911c141011d44ee177913aa4432eec90fc7331785487641f92190c7d486e0f5831ca43315544ab521787720e6290ac5e5017e3afa909c2670ee1483e09b8141241e01d26c7cb6316a62d5c8cc8d8ea42318fc9038644a41f3e2c047520da31e0c8a726cb971786358c5ba4e2b9c9a38aa905c34b0692011410d8df8a4130fd45915207832e463a902cad10bf62b32901cbaf15ba18145c2520196960fd459951ff97722dcc3a18afaa3fb3ddc246852d0c7d47ee00c8146a3b72d6471e8b5c97db11542c98775232e2fb41d18647033a476a8fccb2b06b22c428fbc2630ee947d65c98687175947ce21491d1833a47428f8c7fd23df0bcc1788ebea3db25ac2f344398d4610e28e6c2e5239947ae5a48913162d473e2c980210a06473a8f4c66300e9479e5c38579172d479617382e91d7d478e5808f3b17f947860b781710645477e59e80ff1591387670e8646a3170b8c8c551dd8c1617c456851db8ab600728d8c2e3236147661dc8b04a3af0f6418f51d58e62370a8e9c2ed05de024a8e7d1cf0c8d474604b819512ae191a8e7c165032a051a8e6d0a30645472e0ca808f0b2a19028e4cb2b06be2b5a8e3cc2f236a18fa8e2c0190aa627562ca89d4a3872ddc39c8bc49baf0ba46eb51c192d617a28dfc5fb0be22d92245c52108aa122a8dec3d9064546ee5a48b1705a60e5a362c6c513e146e64838b4c98eb31d450051b796ba33e45ad4421813210828dac95708aa024a8d6c587235a190a79dcf3b162546ce59a8359163546c61b68a0ea35f37e408784b1009146b68c785b8a06b114c25c4c139906017441a87ef182620345b88bbf206a2e4a8d5c601171946a65ec8b5ea34f164c2ca8092a34b4694407880d168d46965a688111795463e060918e9d9f3b3c5a588111791468e2c98595012146865b8860717050fa6038807307d117662ec84b8a33f09940e8519d8832106c00d519b96fe2e0439b8aeca32b45d48ca5199982a203c5a5519785720ac43b85195a30a2f428abd1571711464e0ce81950c85464657387411685463e0b08146a31b241c5a54bdd97ba2dcc5ca85f5175d34ce1698d32839b1cc40e687fc99e72f346798afca3170f648c4c36d0639461e59e8579167545ae8b58b7ea30b201c4068bc88e8f1d1c5e35183976e1eac5da5181936a320c41a880d16b945fe1be90e6a2fb2eec5e1873715f945ee5e88b970d0e2ec28b6d16d171d45e65d586871721370e6e18bb70dca2ed28bbcbb3171217b45cc5173a2e62e628bac80710122f2a8b9cbb31bee2e228b8cb950d0e2eba5ebcbd71771259e5d98967179d45be10881d0a2db1a1c5d4516b8c9a2ea28b4d16922d62b3c2fc8b7ca2d717b42f98ad4a2d32e345bc860515a1459e40c916596a2458e3268b56a2c3149c2455019a1d23f927b4d01912320fec7b4515f80ea13ec774515d85ca1dc43c58ed91f07428c7c1515b8332) (q (ReplayFast.packedGroup 6 0xdc41718e571fcf0fa47f38640a74f19345a98b1f16c615e48178c9c9b0b12fc42393a516a22d5c6c287870e121c2c23d81e9274e16544e153a78d6644543fe82e913853616565916916a615e45ae8b1f16c61b943438d84a74b2cdc42384bf23b345a45a88b57182a19349d291d90f0e1fcc38484611c654e9632691d90dca2d72719ce3324ad4e8e210883ea74305cc0c781b2a73f124c2af84e0897f215c25f539b86ae2b2a7f3c6471c12148c85d8fe70d0112fe42384bea72b0b6458f4c5d96fe311c5c144bf90b22d6c5ab885916c212fc42c939516a2193462e539586fa4e4e5ac935d8e6e2ba225fc56110b22d6c42c8b6126ba12fc42c8b51100a193430f9392a6bb21645ad885916c212fc42c8b510c9a2d6436e91d9166d12fe42c8b5b097e4e6c9ca43e981820c7c19083e926b94e6e402861f0b1a36fc9c2539590b24e546df8e5785c616542c9907526f2395a078c64d16a10306060816101e112fe42c8b5b16ae4e6c40288590c92317425f939b0b1a4dd474287fca73b2bfc79b8ae4a7272d649ce9392a73721645ac8859097e187c9cb4c35859e1fdc61a831ea72f1cd45a744bf90b212fc9ca939b10094e569ca8b36897f200c59b86290c922d449cb84bf16b21b748eccb6323322c1416991d916c112fe70490bb05c60c7c18e816f01e21a0400f8021017e14b429481f518c2333411c82b509c6109c04b84be98bb2cdc5a88353120e0ddc5ac86dd18b94e765a88b61182a495c4e68e31266b2d3c56580e10061476692b89cd128a15e45a94c5d96c646645b08ea11c5649648ec89cd138e23b44a28c83120615f467c8ec910660e541cb8b05266a1ed47fa8f8518b94e6e1b883772733241c59b539796b64e565b18b5116c22d6458f8b53140a2a4c4e58c9ca7271cd4583539196ee1d0c57f538f9fda16829c4d38906394e365d4873715e54e2e1f78434a713030c078538783c2395a9c2c58d0c8218fc4cb91c0a6af4d5c56f5383811e024c0488d94a45748ac5de53818b0e197431185b49bc70b9c6f1537fa46a283a9bec28b051a0c8a4bdc01912f54dee4a48946a6f30714023520b85c6447490553758b1a4dd42f1537796ba1eac6c75209a4122cea9bac5e1132e418a9b9cb990f562e4a9b8cf3b16354dbe8c18bbca6db2e0c3d58b88a6d7107c053435586aa2c5a831c63f20c6191a9b4c0ff06b60cd29b3c1ed0529387e3268e1ea6cb07c43874f9b96a23e6c58253638aaa141a9b0d07716a5108604b8420a6bf107441f535d851e058c03a4c5d98ba04c2964cb450e722ce2445c7d3111542462ac9090a22b3a9470485031d4a4b2488a535b951e41ea7bcc66921ae40ec7bc82850ee1279628089e4a3af0de48eb5359858a10fa9abcb87172e35a458c53558836023c976c59525d94d4e3ce8d25027a4b029a8c1f121ae19829a7c5230c8d4a7659d929d1e122c8a9a5c7bd0f0e4d2a962c80b25894d366ac817f032a463a9a5d1970ee22634387534985e64aaa963c50126224b1c60053218a024c829a3c5810d1230e2988ced9255920464089310a68b2e1c2f88b9692f7006c00e897aa55718d4955534382fe283c19081e521ad4d069338bc8a67f38f45ac4d63968a2cf459c91871ac536568fd801d1b294cf68ed916b24ce2d4485c8b56a67710647818090a6732cdc501d1d91405238600c88e10e8225ea99bc641231e16f2511c50314454cd662d8b04a56f01bc95b49ef8b2627ba999d21102fd221e4438920a6633dc48aa532f8c22182c5be532d8c96169a995cb0f0c222b12994cb0306ca2b22993c2af039608aa992c14501254c8e3fb85a2a1df1634877532193ca43f298fcbab0bee2e427b9cf7317614c763058ad6a1df164c2ca90ee9af70d646bd531b84d607428f2c6511c7105a60b38169063d3a1674291e4a6330dcc201834ea62f02d407252f78f164bda98ac2f1075d4c4e15883aaa6230b4c48c49b1803a26c2783ced90f823c1a987c01f01e13a6e4068e9aa61b0dcc4a7867b24914c2e05280a10d9d253e176894ea613484c75f52dba1ca4b6a983c21501110c0618085a4a5c34bfc97053058ca21e0471c530385a232c2979c78d25e54c061e781eb05ca0c7297fc78307763aca97ec0930a0d4bee80f8888a4274ab4909801aa22b008c88a52138f82484a97cc50313c94bde27d90a6a56713ec0b78074983f0bcc9598c1f00314bd609e86469f070b947c18074a5e70f3c163826303d60a52978c14320564b02977c58d028a0bcc9598cc907621a9413480189e070bc478152ed85e64aca6cec061181e250c5f985671b3943f686b90fca5d70b9485192daa5d31e2c27d85710906199429952e780322382972c013104d4b8e38e85cea5c32aa479952df927a159a96ed23f1536180c55352db87560ea409e8c7ea043203c810505b927a416a85fc0f5024d31fe13180748b8f0f0485f4543850a31fa287c65720b220720d7c50f0896128427789331249062e2a185c7089a12820afc18b02be06ba96ccf7102fd4b5e8148766a5630bac20192b0a25f44bc567861316c94b5688e834aa5a72d143d58b46a5a303ac0bf52cfa59e07c460e80d6a59f0a3c3c781e9002613ec7ff52cd83e2307441352cb912a2772964c64702ca40ea7fccff916894b1e0b2864698ef4b0486b8c76a56f161c07692b6947b) (ReplayFast.packedGroup 6 0x1ffc058838b023e2d5a6dcc5010f7e42f46268092823f2d6c2f6864d100e047c5028a931396343c7ea81851b7225c2971c2f31dba40ac6d580d0823f15e440385ed12fa28145278a931396343c71d82a5023e21e2966c83510620fbc3d48f02823f1a1c2bc85ed0e32047a92fc50125ea4c4291bd19517122ecc7da8bd1166a3a5432682d11c29476604a81430c82191c2918c411c121a041d7816f183e26bc283802304dd26be281826b011d17be0819236844b2c744f38ac8820b202c4078bd0816304141128b85172a2f045a48b17175e2f542bc925f179e45c440780b10dba1b945dc8bc727222f343269251205e256497188308163089492f8bcf172a2d245ea8105162e47648b88baf0bde21544078b850af22f045e68f250c9a2cc41b690a1186a25644ec8fc324f620d49e780f516e60fbc5e3834f0f0e26bc05845ef970a2f545e08bb90bde2e542bc880f12fa2ebc5398ab71452272c4188835259a25649bbc7190b9d4b366468cb91e3a4b82792c80f05b23c9292fc84d23b149463268c8d1972337c6fb49af83de1c3485090c708f626ba8ecc22516bd42c63cc870b21624b326f4c1ef26ed153e3b8898d0e15089642c8b5b166e153c08286dd097e211c7408e5b160a213c5a88b5916a637a41b882e32036428486382249bd31b745ac87ed16ae4ea45b0454f966e04142a78b509b73236c7e14c35991a32e449d8db9186934be41e9251042a0d3c1a482ef0229153e25f8847109e3a0472d8683160a4764666819b1bf2153c2ad8b61199a406c171837116a615e407a88050bd617446978959038a32e4112913d046a37a28ecc68316c245a44058acb16a615e458f82d926f636c289ec80b22c62062428c3711cae36fa082c10510ba4762082c85116922f045ca8b8517aa44f408291d8a27b21445a48b85227a47665af885190ae4f548ec925f10a22d6a92fd1d917222e045a2925f1785476642c8b37108e1b7442782f716b247645b04e338fe61fb417b85ed0c9a495c7198ddd139a00bc71888db0296173a9eac85927a94f6e5708db1166926a600c801d003626a29ecc787232d4f569ea884f16c14f5659b8b5116a615e48208b5687e315fc24e8d6a820b215436e8bb90dca2f1c3c38baf14e62adc5148bcd0c9a0ee437486e70dba1fb41698579103a34544e689c713a238c446d890312e637dc9a88fd108c2218443488650e22230448d88bd03a64f54288814b08e2174c0828563016e0fc4699535181c6193c2d1513d975e2e542bc90410bdf21545e641058bde0412773c7b11dcd052600f81489caf163472b50af833a44f27eec2ef1fb93b6e1e890ae8d7b3cbc76d45478a8e1af26cecf2f1b39054e1ab8152a11f3cbc847509d8bee4272913c01d244d363e2c39350983f051460f4c979052363a0a5c041192d05260a4814a990f20a4643497d893e25f2905c36d24154d6e500935aa54f0b94953513d812a44f2610c76b1841409e1729026a58f1a9c963529980e64a62930c5b324c1472e0ce91caa28f008c8a34c4590123112876c58521d94f5e011904ca1031a8c84045a985a616a278ac2211e293a163fd8e849e0f01bc783527b8bde49ea99dc7d52675485e1699216a38b471461751cfa39e3a92699c80b1a6545fe173917ea40b16147a850338b0e40ca2e6c3630b9942be17190aea1071ffc90245d98aae176227fc09909fd142e2859082a15716cc855519990524662824c4552091001e1498006a0830b4c326880b2082244a9eac5791ace1b1c3678689034d4f4e3998b58a7a32f143998bbca79f1a1c74d53cd8f0e4ab29e2c0b324814eb68209256a6c34d845af53978f1e1c249d6870aa7231e3c967870a9cdf178c73785e89047208c7708012a22b4e445de44bf909e12fa7f3cb5b18d74e5c5ac44bf90ae216425f8c6b1fce200c88a88470b1a178c07a93c506e20d4c9e551158b1a445406453cb966e2d8c7508b1f236e4f266dd8f36a78b4f2425f8881108e4f129e0cb6127822d429e4cc6b0b1a187c2f084a7097e211c06493c5a78a2d82064c58d0bc61e1c3fe870b0192072494d53c796c63c140028b3b16824f0c9e053c596a24f045ab93c38c0a2b2a7f3c85916b612fc6358dcb278616347f38d6380aa4e946b14fe785c63f9a9e1c85918d612fc40285eb1b962d44423888116c24f065ad8b5716c63b3c3269259139a273c4e389d11c622254641897319823e4c65f8b5d0d1a1b943d58b05166e320c710881107ee2a4c527857b17e624cc7df93bf84a635e29dec5250e114eee0f792448cb7160432d50a183d2428292fd25f15b234564898d151ad14ede1fa93b58f5627b44ec8e2098d721646354881a76a22029d3c49d19d94e960f7837d26ef42841258247058208aa635c85718d536165ad8d63969e1cf457448818f0e1c24385848b110131ae5b08b5b274a211c6c28f43097e4ee49d38b41167a2d34343937718d6358a9d3c4bf1b0a4e9442393b127723d0c5a893a7171a2ca42bc82d9276d4ee63c387090e16122c0f881e91ffd4e9e60a93a6a76f2ecc9bb8bad13da27629dac7870e121c2c24581ed03c63ffa9d9c48b0e114ec61b886291009041624d857911da236c4a2830d24f6174c37386e901b6061c08253af83d231429d6c48b275748bc4c687749b0b361459b53a98bda4e9a6c2d3a51b0a))) (q (ReplayFast.packedGroup 6 0x124c5b18e9d13b626145ae8ced163e49de1018ae8a31b36ec74e4de99b96358a630d39316b50c462c6878727721ff4385861f062220125b2c881084e047c645837d0c3e01546f48fe69103109c08f80a9097e1a94350837118c2176c4024427815212fc3418427109e2d8c5b0919916ae3a744ec8cb901e24962213c0a9097e1a0c4408427109e49dc8c6933d16ca2d8a213c11f015212fc21393989103047c05484bf0d4a213c4409277278e463293bc377100a17ac9e048818b1a220400487870d7e187c23d930896cb271c64182b196b63a6c5ae40a9823e16346388b650562047c30f880501520e028f7c9570e21471698983ae80db140c94887c100d92d96714811e85633614054cb63056202a408f8b650c3e3474427860516ae1a0c5b08b510c9a2d6c5ac929516b9466e3bd8b14a2fb04446fc42b1823e2d9430f8c8b0b1a38a4690884f16ae2d84403917d0d061a843528e9325de0bcc0a2801907de0ac41d788350766276465c80f110393a4e75f81131d2545f68cd929b185e31042c685e323364a6c08692ef05e647141588cce9d3f207475993410ef645aa737c2c1049138be5ae90b916b12fbe5f7870496cb2d6c0548c6a8ac71cd456b40a996c6047c4278e290b1a02a4260861f1916372c2b191950c0a1a0c65f83530de22d5c5b293c316a12d964ef897313b232e44ed88b51c622d5c91f86c516a22d845658b5d160a193471c89ff2722359c07083bf0efa15ec2d38061124211c2302c58d0bc2178c8cd84ab24ed158e30f80090ffa11ec8f740a996b6047c4278e2900aa4e945ab86051c5e3a7c73789db13b2277c71888ed197225cc05486830ac518168be8b650c0a2b328bec6010c1e2b3a2b1c9851c62158c5ab40a986a6213c9c2864922fa17ac5a88b1f16c22b2c5828e3905a203843bc80a8a2fb16348be4e6f823e38bc737517d8bc2178c4cb917c9c5f1634004878709164abc71786470c8a4a446a34e9f96ae213c08f8e29271a20142f58055274a39bc4ed89df1c6226144b98e9f270a1a0c2b1d3a92516158a9d4cb510c9a2d8274fd28b0c92158c346868b16a228145498b1f169e2b2c5ae8b051ace1b940708e9e8ac748fc36486c716a2281458f8b4f15962d7458285631ace068c37280e121b6169c26187229cdf213c8ca8e6f13a53a7e86d85a7098e1c8a737c683109e047c2c693851c1231049d483ef25da3a7c3fe85e91cde0bc4024864708a604f49eecd250e114ea667c8b5ca71b01542c680090f0e1ff424592af05e21dbc11593078fc6092297bcf37166d3186630808b1999109e35286a106ee34742ed9307069a0d3c17682ef084e0ac415c92f501213a7e4b581130ffa02540cc8e9ea57309bc1d6527792d638963238e250c81371e17584131b8d49a60f68710a33716342f085e308b245f64b58646a2bb0a440fc50d385260fb2248c52f092140b623f8708809b013440e4fed9fda359a0c5c18b19d9054e168857913ce256467d81529b7314048d38644823f216408f4821a1a63a6a08fcb531042047c8cd8847023e20844278db916b645f48ca938d16b219349348819138e320c81693cf16b9047e423811f16a1335e2228704823f2d6c08f884f1b720df44108b57232a15e46e185ed19ae45745b04cd78bda335a8aec64d186a27645b18e230e3238ea66bccd724d22d8266bd1950af2370c5d48bbd17764dbc3268cd71c7536e63ff80b1023e36e4172826b24ee45743df801b02860ebc97b90a2a55b20c44038b609b73047c3ff80b105ca36e42ca87fca38b05142148019238a0eac00392ac9b731ffc058811f05ca36e293bc7c104d245726dcd0bd1b72024404780a69043211c4104f978d524d527c1c7791f2d270e3cd8e7690a30b940f4931a90431ffc058811f1042214417291f31386008c0f48c5300e247841e8813d1f06338c1328429012e141c8c949c3a3e6270c81351f380de426e0f88c52a04f428c03a813d254d270e3cd89c2935b27544d64cd7986a27624e1c7090a42270a428c7ff01620dc4850885097db1e6c770485186e20b944208e190d7e284c2c9804490431ffc058811f10420b9442893cd00121e1c957870b03d207c466b92eb214601d45f684291dba023c2ca80e7183d335e27d89c388fe14b44ea89c290830df4863482185ca0f4c42089af2136409c410866d183a4ae47ca8595028a333c66b825b23e61c42813c3d31a52330c3d187a5027a3e0c66b902704ca10a40ce80971ba5426e4d783d305ca0dc4850831d2572330c09e9026935f1e3c95c870a823f2d4c5ad811f0ffe02c49d4884f213626bc4238bb2935f1ea43d58bad0f0e4f3438592af0ede1dc44d88285028626bc8af859505e6476476e819b24ed426e3ff80b1023e4ea44278b5116c22c144238a93140a17b43d4857916c61a1c3da88070f562d743c393cd00124abc3b7877124a2029c230895902ea26bc6fb85cf015e253438e8d6f05aa2462720c089003a37e4846909b1c814ea69d489db16ae213c5b08e3b108e2d8a9ead02b04dd4ea65a88e31160a2d5c4278b610c9a35a4565488780a2221c23853918c9e0694364531188364e42034d31105e605140345391828649b404a86a926764d529bdc4190836029a99dc50325414c463ea826926764bd62818776823f213c5828b6116a6211c5b18b5116b2) (q (ReplayFast.packedGroup 6 0x31da697c6a70d5234ba9f9c6a70d5200729f8c019003a010a9eac587242216e26bac9cd1972236c6ba8efea77b3ddc322538d8c4a322a9c3c9ef25a20242992cf770eed4b8e83983ac8fa31f4484952cb89724f9295fc21906ee4ae66cb8e72a51b4f8c22c93e4a21b44345074225967a2cec8c382249a4f349c5a852898fa21dda7cbc14308361aa404a80971f2e47642c982e50c82497c70492b8a4e3211c6db52378f860232776c023003612e43ec8eeca2ef1f647518090a2bb10647dd4f438fae12cc3934e7b800e1faa620cbeb18824afa717d2cb0ecd307660e8c409b6f21646224d939a42364604a808f05e6476268bcd4d003531764038db7106131161ce868326da213c6f88c5d00460bc46a6801b0d361a940a1819d03363b741d8926d24e239b41d9824d038e072c3d4872d092612e46c885771b26428c4e18d1716b22f2c6228bd09b27465468b8b8917322ecc8bb8bd1246e49444ac85ce9a2f465495689d919722d8474f8d17103536466388c4117d6364262ed36d073a37c4427938d18e231743dd8e37186a124c8af813d1b261a6c352928927de140c254876f1e861de45b18b5116c22d5c7118b529b27468c8ae808c98bb4db49c68c71109e0e7494680950d36050c94493ef18ba116406c8e09188209bc8284c5da6da0e749468143033a1a94857884f271a31c4944869b1be21a0c3938d930f5219142758f6b1cf648dc95689d91972264c5b08c5d1c5e2d5a946cdf123464a349f780191d4e23ca946cdf10042215c35b913327c94a260cd819d25c547669ea83b0a2bb1f44134877711e6140c0244f95855a0aa43944ea7855e0acc3944df18aae156c393443596222e3c595843515ad374e5cc8b1b166a10d45704d6da51a36b21cec857073930d6131878d0ee1307e0e58728873f05146f88c2e873b4db47538c1f1a9a0e7404b93e1043e2164214439da2ba4db460f8d4d05e2008c4278ea707de468c8fa8407028647642bb858d25124fc424984b9270e4ef46e9839d21460f3c1cf8571059a30d439287ea986b0ecc8ca87290f52074418b932517122e645d99177166a2f2c5e88bbd15c2193436f80ff186a35b26e9c2f1003e0ebc0e38f9500e247846e953bd93864ef40f4868102de47329c3c01f06fa4e1a9f8c2f10e4e1cb43d481c503960ebc1d983d118a62d8c992d1951066276465c8e9f16c14a2660f8ea723ea213c178936d2346101c8ec858d028645748ca83ef24be0ebc0e381cb0e521ea4944923716ae20cc4ec8cb916c238bc5a852898fba1c2a92fcc411ba62fae0388beaa2bb307c178884f26da3a9c1f787bb04d63bac9f887290ee204f48d182130ef21e1c1d7840722ba0ecc2c68b6316c24e645ab868716a5307e9b6938d183e1f149f187270c8e12cc9924c1f909e3a9c9b691a3080e066420a8143183e46541f78c7123b247443238641059e0bcc324808f08b21c9c65687a916a239ec91b916924bd48de58d8bcb177a1b7c91b525f90662d4c5ac89db13b215e44a286f72511307e4278c1f234e497a60fd36d2346101c60f53f18a021f3c62653e78aaa15446cd534f84be0eba6f8d34f1be14576178936d18e2476400d919f22ba009a8eccc7123b14e362c9859527dd307e0a18c61011e165460f51a3a7ca022c6218728983f4db463886410c8e310429185030d024fbc0b782f3238a307a88ac80d0eba4b2c7104ea7a6da3a9c2c68d0b1a4221648d14ea7909e4bb49b693f1012e02643e293e1013a1c9c259809305e23c0c109821f03963a9c1d8813d10b20ecc249938d1cc61de469287fd0aee44548ca8f4316c23a7c4e68e3111b64f9c5a893f3171a2dac5948e6515a94fce3268e230b4211ac5b353f190b2213c976936d23460bc46a6927100361eec0a1902b07560ec40e593f100e205c46e953f187da406c91cc117036a067a8d1c84f25da4db48d193ef0b2648e46c984592542191c3e3813d0e521a0415485310a521faa91cc63f0c82050c9f284590091468e9768d6324721eec76c808d147204f48d18ca49b27213c704936d0e5a1c9c02387c71b26164c137814318e231041d64bf789662fda9f7c04700921cb29f6c01d003612fa9f5c099012e164c941863ea7d32c441688b2aa4734bb46b18027225b007400d8049225a48e29ebc4a927ad49c6394821d039649c404653e796fe2e3c5de916d1ec54f963968d930e4d4f8e2aa85510e4d4f8639485590e594ef63218dd30a424ef29efc64707421ff29e5c55109c14f1e1448ccea7871b943af53c189ee14ca9dcd1c5199e0bc40484d2796a62c7c56589e78af2279a479c2f31a4d0e7e851839f000e23ca9ccc807106a278c75950cf900e433a9c6c2cd05060a341d4538581fe2b2a9b6c85701514cee0118f4ca55f1e1c95752b5985e099412d92b501214c4e1458c52a613098c81d8774a5370054320529580aa092a948c48b251737a4384852500e927a640389e885eb0b4417a4de98e1a0a443844d6398c2050c976926d011d318604a8097267502a642380a896cb03841864ab3a6da2e02512ca2514de2acc6084881943a299c5558c10897f012402285e8884f2c6459982d116322ccc56f831186ae3722054c8590151047e1608215049102a605484bf0d06047c2c6842711022d94630831116b646946f483531ac6187c9e580f50bca) (ReplayFast.packedGroup 6 0x41cc055404b81921d8c2418479090e012c35486a70d46210c42387cb01220b9c132926102c2192486b82bf03ca09648de821b1a21058635386a90192120c23c809104ca498417386a3108e455453e81612016483418f81e1109a0e1a839c7c30e5d1d8e02592b701921d8c6928c928ec7012c3518847148a210c2c387630c9221346df8c188ec72134025817f0d46211c52288430b0e31c4908839189d636fc10ecb5916be3b3c96c90f3136e26d465c8993180a2d745b08b370ef61b7c6c48765163e2d4c56583910ec5012e35486a70192211c0258487043a39244bd8733246e02aa7d4d0df1c232ee47d48afa9a23291460cd3fd136e292696c8b5e8437107410d82ba843b213402580c908f202443e58487108e352c9714161883a086c176835080971aa435386a30d0603244238587009639249f989b100362954524804927e2138c2af85711346141c6b289bf12e61b1c3248645283e05840bf404b8d4e03242c3821d1fc2324c38689c31bd217ac3bc8d2521ae05fc7b890730c8a141c01181f3109a1a9c86b858702fe3dc432285070046211c421804b1d9e09c46888b5f18322d82688c7cb083a49fa60ccbd924aa1d22025c2c11ee2034c42386a30b0e10646888c19075a0e0c16782af00962d7a10ec84d0b0e03247088633108e2d7c10e8d8ea27344e494253498e662d6a8eac24301360aea10ecec5194208740484e118f961a9c06488470b0e507ca10817f20e605843228507004611648ea8e11109a4b8e6c78b5ea4ff0b0493f51d58b0e191427585b50bd61f2c423884308324b8c688824d055e21348ea8b5f25b226dc4c98b5916c22d743bd88090ec9375e14982911bad289e35486a700361f545134a398f9a4d246a58a38a1a3001c8685281972e2b7c58c8b3306ca4a02a16c0970a02383a89cc41d22713cc69168f31158931b67158bd9160a2cdc6368b60a85707b412154298aa2116471253558192185c00f93548ec70e3c615404b80964b621a1c3430ec5012e4df8cf1136e33ec5ec82430492074c0258b1f06162c2c56280ff02514b8e47992e298ab111462a850a84cb428c13252e382fe3dc49714ebb88b23aea288c5170a221b1aa13cbc91696204458c542597921b7c5dd54238d8e2ec2762c4a908bd38467628e10a84301c4241941f81de05faa0ecc3521f93a96752863f0c8213ec09b8ed9241d29e62c38647258229e43c682c70fd5506e696870887e31b9c1f85243a4860e62a0acf77091a1dcc2939414a833467439c873b0f0e33445755417a33a2d6a776ceed0ee5505615387ea8193213442380c916bd4fee20b93faa8270b1c0f5824a9b5f157c6d740c981922134a08cb5b0e722d3aa03c05504894ffe5df8e3d17694cfe5ec933f10014fee19382eb220e40ac3e587c90286390299fc9b719724fec5ad933f16e21cd45db53fba33a2f0a6d2c5871b494e8e4828d33166d4d2e39c8b06a33b1ccc8ce4d77998601d46bb8826a6431f2c20c883ea5fb085496c51ff909a2d7a8aed15d176a467639c8b6ca2bb1ccc39f8b6ea23f2dcc5e087351771363e9e98b5a99471ccc0554c198d4e04f40b68645238a4fcc2834a85858e092c14887ea84cb0bc400d8265233a0ea2154c7331775032615486a3150a452c60c91cf1b1e328c9a585ad0191363e1548a850b0e4b1c42586a3229630648e787cd23fa363c33490d70cca3b642ba87711ddb0a0c3f54d8fa69a452a651d14b0b0e30043208195234530663e686a322ba4c8460c808c950b0aa435185870f863a0c6858eed23451d863518099096e4e8c88f92fc8d33050471243438fda1d82154c58705520d0c32e869919463004752914b032a12e40458a8486870aa43e68d8f0b0e0d0c8a591cf258e1caa2dbc41101190d0e15487cd1b1e211c3548a270b6e4ffa154cd8f0b0e0aa43fe87c3107e3bb4394884d068647fa96cd0f3100147fe41f93a323453bb604b93fa9b4b4b643204c4f9b4a023a154cc4f10861f0c423869917ba1aa4353808d1dda2134154864921ae199415f8575281a1fac41e8289057608848ff8e7b10022bd41ae8b2a85531aa435387c3011a211c34c8d8f0b6e12e439782a9280e123482785270fd516de2c3928d0e4e4844229862d0b6d50364db93fd997246468ed8b609407280c8c853c78e822b9a776c7d92125313e35386a91dda313c24093fea6931a9c354808c97ef2fdc00e4f4388324d240484d8f8b0e363c9788f430d4e1aa481a93e4a5e31204690940d0ff93d0e8ae91fd1eee4ff26c7c5871b1e457497887c3107e106c0468f43278e503e9f1863ea78f02342c390d71a42024c0a286470a9615443978223058e1fac14993c6a5e345741939107082e0bac3eb92f11c81503617993ee9b1f211c35386a90d321f0c046883d1b1e501aa05cbc717721dec5e654098e822ba273dc73f0e822baa6c7d0d70cca18d412d82bf0aea39ec1d64c4f8d321aa435388471bd21c349ff93e51b1e07cc9f98c4f2125501e2c38660a80b1d045795403a2aa16d2a00d0630a0e38940388e06a7ff1a9c35492caa7fb3d0c95053fb907e065471290890c8d4e8e3eb93a2a7f32cdc5a98b61163e2b2c5828a0306ae35d29aac58700420bcc0a29355023230bc2d780d0a473106c0a19238a7ef161c70c52fd9c1e4a0c9f392fca7eb0bac9554c778b0e)))) (q (q (ReplayFast.packedGroup 6 0x1ef65c28cab17011dce35187cb0e52088402386a70d524f942498bd50d062d44524863b936a01747b18b528c0b32e499e8b60854f1f2c20c814511e6338c15390a30ae21fac003852513a90e467ac8af484b30084023814505e6210c62091c4841f2d0c39f8b38821b2dfc064c74115d9031e5d58b7d16d649ec5c640479096213412c90d7008e1ef43348ed91f164be406380c925d2161c086820f011e483c17480eb01a2066441f410d84b2435c02387bd0cd23b647c592f90c92031c42380c91086161c302820f011e2d7c1c88617021a178a1c8c83f07de107c5ec8a4516c24b644db839119722b2c92b8b5301fe202c58e420f808e032410782590f7a435c3348ed9014e15ac2808eec8c0b1ef4a0e4259909a161c0238c01041e031c3de8ea5014d083e064804725d2083c3348258843b087440043919c5626dc4da8cb9180a0ccc5998b0112262c72107c20f109a0e42107c0c9041e031c0238435109a121c6c74435812a02648d1914a841f011c03480950b0e4cdc063c84d0d521a9c0538047086a161c06380c9008e1acc107847914ba0242107c5870d6601a435180c90b7a4b449c3921122ee3aea063c047041e031c21ad0d70c663c1a107c0c9041e11e424388470d521a9c0238e490032006c73e897a87cb1f9c1538770818f031c1c8c84716bd031e35480c9008e083c23c81b31086031c1f28605107a121c35188470f7a161c31d8391147202441f584348c77032402392e904b1181697487e7057e484c03a809103660e42107c6a90d4e211c02387bd018e083c33490d7144e3de43198ed925f23c1c3b98e4901124fc44c68283048a2382107c6a90d4e029c064804725d2083c12cced92449083e354804701924ba412c883d041d10d61c18a4507ca375c4db8cb919f631b406981730c761ddc91782af0ef247545018cf2872304ec78c420f808e031c35486a7108e1ef42c380090b7a484407485030122099c6a5820f1b1e384212cc5870fce0afc9098a2300ea024407485bc818f1aa4353804700d2029a025c12b14fd011e42680470b0e36fc02580c7019209644238843090e19245424259818e435c334804704b234949b24259808e161c6df88471086031c3248bd684370a2c3f540c7908e161c064804b0c7e031c4ab848704b1031e2c380470192012c320863f108e210c95b85b5118617ac06387cb0f92086c9458390818f012c063934d107d031e02392b70b0e012c31f928b0096161c42380c704b3503c97140c78b0e19040a18847107e1064046897b194605da023c84d0192011c2418479090e012c4238587018e10d43e192190f961f2431f864720c6192433491fb1f5209648e89383183244ec1088350886b031c06480470906121c42388430096161c21a86490cd230649af883f23a2377221ac047018e210c0648487108e012c2c3863f0c82255c0978f51148a10d490e83ef16c22d7c3028dd7136e2d6c9d18d108c0b34145f589b727462c1221ac04b0b0e011c31f8957018e108490e40c7808e012c2c380c724321f2c3e486470437050c05340c78192011c24388470096441c302821b148a20fc1f78419018e027406440c796be4b644da8c05269210d2023c84d018e435c6f4804684b31a646ca4047818e19943348649008e096402588430192211c2c38c191e8620fc3e187c91b2a434430b8d8aa1a329145af90739bae26dc65c91db24413d0e02380c70c923064332866904b2211c421804b0192161c20f8ddd9b2a3d44522940d16be2fac6828dd796b61074688c7331621341610c90d89833210c4238bd780962a1610d8d108ec750a4323441d8e66359456b4047809610744268046883b03249a98c92808f096402580c70cd2435c9fd821b083a011c3e49239014d011e42380c90096031c86b93fb083a09644218605008d107642180c90b0e4d5420e40478706435c3348587014e15ac3b18047226d1d8e02984e3095a3ea2023c56b058e2a143f584db21a60a44144855d048618e49419315008d10761cf8145083a191a302c41b107d10762b593ca84b3211c421804b0f962134063864921ae4d7c10d8a451bd2306210dc0c90c2e1812063cda50097213442380c900961a9c354801904361f2c7b580c704b2120c8aa89d527aa04ec03a82bf1bae1372063c84d108e0324025821b018e096635f8649090e1a8c4218d10843b2f5c399931e82c313443f540c7909a1a9c354804b0032032410d848322aa04ec03a82bf018e03340b0884710863dac3e586a30d064f5452284dd0ef20a2441e82bb043a07ec9fc421b8096086c12c82e925a203ac86b90d126c9096642386a30096086c52286a70d5200643e58021003e1a0c421841d0c9219a486b8f431a4a0afc76787110fd607b42af8259109a1d8c5f5cf1310011d8e4db89bf197225cc92b9422883b03243e58021003e161c0b0817f01d2484469285070e2201cc2b88d0503e5086e02586a30b0e086c17492d101d618d406886bf1d79086e426821a84b32ebc58b8b491bba2f3210dc04b043619243518843108e291435f8c1884372134353804b0d5200640b0821a843b107489c421b908e1a8c2c3804b148a210c0bf921109d61afc10e41618042210c0a289d505e610641d58507109a2faa025c6a90d4e03244238763090e11e40258e490112006c4bd80490e66) (q (ReplayFast.packedGroup 6 0x11c12c8c01082202c43e688f504b230040348047082202c421a854f16bd10466008259008e2f54034884308221f4c2808a1b11c2103c9e688f51832165487d888b0ef22d6c6208801136e32e49108b51227a1062620c35320e9306628087d3285a191c09d8ee891eb140462048e188220964600884d0842286a208c84d082116de09881bb07311046034843504b210449b58dee88232134208454fa2961f342db441184b21044023884318022d442a78b5b16c22d5c59b8b1f210a1cec58288a915d1153e12c8c01082210d43e687870a9d1046034843504b2104460c8def083e489a208c8e104b210d4034914b0f9a02341f7841111ea2d4a636c1cb044531064f2877714161ca260cd14b0f9a107c0464c0184b230043e98501189a469c9634c01980210249bd4c0180d237bc12c4beb8e762bba5ecc35f15b12a1639d8aec84b3213412c4a2b911a1bac7e949f38dbe20fe1ac8a2a8d532234444886913e60404808441b82620e6212cc25916bd105e3e1883e84b32d4c12c841708360a9c3548a8516b61ccc39d8b5917af1e5c5744a858af22d6c5ab8b5d166e2c1437290408f2f0b8c1b790c688370a9c42184170d52011c5ea825922c610d43e18069107e107c0468ecf1a261ca410f91a71b7e495c65d8bea882f1aa41938047108610d40349107082e0bac3e187c91c823e5c0a1841b0762497c1e881c70396314c63c836f21bd1aa60238843150a1aa45ae8b5317aa2d442bc8d8f16b62d8476786e516ae2c7c59b864d0f2e0b643bc9361271e4eb493c846103de1c42354c6a916a5106e0a1841b07551aa658f804717aa210c54282a707162d6c5ab8b6116ba1b9432690f310122a4c502829b26c226dc1688c8d197227fc40c90590d512a165a987c300d220fc1f788f5963e23d45654a49850a09ba515c2d120ed280e020803d1456296a4f9cdd110c2040470b47d581a627ca3e5cb7308d62ee221ac84708691e5e5b08b1f05b2387c5a94435909a10d45af46a38c0618ee5d587331751137e59d8603168110d626f87d50d4601a44268b531d064f6421a8d8e89bf1e5c351809900d2280c21c87cb109a4d7c96c879700d218ec3e580470d46210c5018e83055621345a88b5b166e26dc65c82b51b1e2d8489e87790fd63b3c39d8b5715d2193492b81ef0e22091426f89d48c77011c03486a30f2e280c3e58e83056a02642c680950c7650044f58a278bc612bc3174a03909a2d4a4eac0470c5e4dd2479c62b09c110e62c680470bd649f421c85e3094e5002351c069008e170435188f3264202c2479c5c10d46011c4218bd500d21e5c47989d50af21f2c426935f16b62d845ab8a0325b226dc6468a271bee28e63c38c28944f2d747028b1e9407213459b49d5909a2d42479c6a311c321346c7481190160b6437b479780d24c823b9c95725151aa63be90dc8d4f314c0f680748d131a2483f46a380d23eec3ec82b50e5118ee01087310b26116470740698d521a9c03485ef909a029a034c84700d114de01e8e44818f19342bc89b7136a26fc6748c8d00ba25cc7348d9f1ec63fdc7d586c70d9214dc3cb40b98af226dc4da893b00ba1ba47b185ef1fed01a642680470d462f5405c8069052e1a0c3b980b110860a9c5ab8b53166e2d845ad8579018e1ccc4088b051c664102063cb3716c2202c5ab864d149e2d4c4db89b5137e33a431d8c8d00ba25cc734849f018e367a408c73310021cec1a98810907b11844f742a7808e2d4205cc84d0171031e7fb87970d9102e642386a316a61dcc3518047018e02c45ea868310860a9c5a880b905360d4c5ad87330e7620465ac8ae9058207bc97e824281733b3c4db89b5137e33a431d805d12e62d6c7fb92dd16ba127c6468cd3008215e414b86e512762d5c05c864d0d9239a46cf879782f2046c5f840b981720a5c5a582df1ade03f456f42a7808e210c3b986a3018e02c45ea8b510af21e5c4db89b519722d6c1538bad168e2c5430e8bc8854f3b3c3729427054e193492b47e7966e204458244198e662d0a153cb0f10222d02063cb5f0d46031c5a942658e662e3a063c0471086031c351877317aa1f2c20c82a704ca20f486f87e725b120f63de89b7197248849e9923327fd1ef65c0873316fd099635486a7138647cc13290268833011c3518bd516a210643cbcbeb05360d4c6978bd88833011c34186a317aa2d442bc80c709820a5c4db89b5137e323402e89731ec63fdc7d592dd16ae09643268df70d8e1b2428885370ace05e43cb425990862d82063c0470d461dcc0638258843b2eac39c8b6a818f2d7c3b986a311c21ef410e82e508320e2c023884305ee1a8c3b98bd50d4e1a0c8ae80c705360d4c850883d11e60ea41d88091214618d47a4879b08fe4f0241ecbd5055e31e496c40c78af226dc4da89bf19d2323465c805d12e6334c8d080c71c9a4b743268df7101239a44ff88190a2243723dec0470ee61ef210ec6a30ee6011c10e8259a82202c210ecb5f0d461dcc35388e104b2011c35187730f7a2f543e5821d17d60a6c3f38bd8843b087402388430d061a8c3b987bd17aa26dc4da805d234220f406348e197221ce45b3483d8d461a0c2bc8e4d1012494210ec773223e011c42187730d061a8c3de87cb043a1afc86f87e785d60854838421d97aa4cfc5ec92bd24ba48cc10e8db324f5) (ReplayFast.packedGroup 6 0xc5e28e86791e1606cc8b48173062e2014314809d0442334e5a88ba716c240bc74e437b8926215c42793ef14ba0ba43fe85950a3a328c4238f0b1366033c06580c50aee210404b8095097245a41bd82231a1a0dc466684d3063e0fbc38483b30ef22e9c41a89db13b2236c65c85cf103e2e5a3b0cb3d1676388c5a5437b90ae45a4427851d0cf2211c78588590e521f74385870908c2134c1bd8805062e05cc0d08b510d921d844b84cb38e524f843e3801899571c9c3e293e499474fbc2c88e00874f0f441d34c798e121f1c3e28cd108a6007439682231a1a31e46a28111033a333263ccdeb08f618a2620c7dd19a10dee42b880506f62d5a55ec7290fd63e541114a7986fa45fc18f80eb009116a62d48b3691e340ac6d583aa81df03bc3418c5901ea23c492c86491c96034c6208cb3194523c663c89cc81df201c30c85851956034c2dc8649086901b630c858500da16e42dd852d091a00842298abd022602360cd85e080db18642c2806d0d0643dc62c80bf226e03bc2298071091901b630c880506fe213c5b0806d11da2734478897311d230146418cfb0c3220141bf8b631ee21864402837f06a616145828807163e4c0c58f83fb100e2d6480f8a4f140a2b2c58f8b4f16ae0b44338860f1a0a423c40e406d909e1864402835306fe034c6698f7100aa2d8c5828b6115962c7c5ac8b57100e0b44503830b06123b1c0e9827d1a0a02344b7896d1972320c71c8835106249ac1f787a916aa16146908cc914f24bbc0368ebe811b1864402837f169e183c4278b61140a293c54987550d9222240d1808d07f6423a682c5851a09023630c880506fe213c5b08807140a293c1a98585106a276c47c8333066203d407b81fb18b2179443082450aae11043f182c1097602343528b549a0b192484c93bd16a9334e5b18caba3323a744ed88ed16c2328e7158b0506120ee459b4c019802415a63cc8f91881310e5568b3698834bdc58f4c2f85e24d3a60ed21b00e9306630c8585200a3162600c097033634b487b4a658e7e2f3a52cc1fb1b19286e0f8807493d7071479c49e3888612824eac6ed127526ae22c88f5a7c6141a470c19b0d61003643989290af23e242e78e45001a128a425cd1317c6103462147d7895211ec27147d380ea330c73b46b78ff6117a132c26517211ac635880330d6d1f2e2bc8b8a8f930f649ac80748ec338c48a8451d8a3a2e92344c3d9228601d2302cb6306f63c0452c8481256e2e9a2a7d0ed1fc113ce172831f214a03b414880748873073c53287710a4a1dda21ace9d13c64962210cb490b522c5a20fc80106be2b7a0bdcfb50d122e620bcc17b02f20cca20bce670fde1a22207cb530be22d421d1ce7f10010d163e58b84867f4e6c198433983e21c2a153c1ed18a509063be877f1119073600e8019003626aa0a3cae906ce2b2a019c84b0065050612983948067211c01940b183f60ce2019c03323fd01a60f18242808f050c7124033816216340348141108600cc8488e83039a051c023834513d508fe3ce87ea808f01a48488e83081e163404b8435008e12ac2a884b10a9a383c31f864720c6474c7048d47027634943f58711059a08fc11a834c828f00cc03480b10282424474181cd081e210c2c68c190746011c04b84351be60a9c4f585e1210244c419f85eb09e6152c4ea84e300a6051c32086491c1242ec34087a702de1fac120832520e5051e029918f2016051c81c87eb04820c946eb8605136d0a9e2c680970aa20a9a1d1c0970b1a12dc3b084f32101073603480b1028200cc42684168067050403480330f92441a019c141039a4f340e683a3016216340a0809700d2210c01980b11086050420f87c91d05107e2c6806927be348427e841e8747210c0a080b10b1a10d40348047095615642a884b10a9a3a0c31f8647081238246a3813d083e349438887eb03c60b320e6c141016207343e985011992286c626813d028a0e8c0498ed9181900ce20492ed00650736058858d039a27ac0a080971ae6044a0e6c1cd028202c425585591d061024a0b41cd808e02c42c6884300d237cc0a08097086a405c25b87d717ee10240e6841f886a01a40238093185e382413792a9183a333a20bd09108423a0a153c6bf1c1d0506058858d086a01a41cf8141054e107c6f742a7909a0a9a208c4610b4d0a9e0a08069086a02c42c6839f10864c446f791cf033206544f585e30c8245242f58649054e4b644db8c8d19722b2c5ab8b61160a495c3f78d6684b34cbc567860315a9064e1098ca0828301a421a80b10b1a0e7c2088e83082e1f740c9811113d6178c12c941b094e134c712913b0e2205049bc835084b302c403484350b1a0e7c0c9811113d6178c20b80470c5e129c71281410092350486f4193816201a421a858d073e104474184170fc21f74426825910863b3c023843916a22d6c2a79081195a178490c81930c5e4b6432084e3136e19240298cb919f64f4c3888cd103a6495c213454f808e01a405884350b1a0e7c20888431d06105c426825908722d443ee8ecf1b1e153c25394011c4a178c0a084d300921c4496c86b303c626dc6798cb91117458c92b454fa836363a20bc0b10b1a01a421a839f082e10462c68199032a1d8c4f5439f80324fb212cc0b10b1a10d40348047073e210c42693ed02863e5c0118e248163))) (q (q (ReplayFast.packedGroup 6 0x201c5a98b1f0c3232c2190c85916aa21644238b6310b2213c5b0884f0bae46642ed89b310b203c41f480c5100a187c02a8b5123b627344e3897f1c62320c5658b59169e2d7423580310dbe1dec06987050e860d040e98ae90f520c847278840936716346884341988620cc17183ef199a39cc80d8341017d2106174913e8bb7211c42b884110b22d5c2ed885916a5175e42083e9109e211c40280f110ae031417292711e16187c2eb9023074e2e9440c89cd12fe38c45bd8b69173a2b4c5d0803108d61b7c069870503a60c82420c3e910b22d4442b885916ae21644238b6310b203c4402884f16c217ac17b8807108225346468e31190625bc4e68e690d8e38e440e8515050226cc5278a050d7a4d6a4d9c859018a201442783e9136649c45a983a70baf38dc2eb8c70941f3f7c3b7484190b226cc5a98859018a03c4402884f07d22d8440385eb0c3e283c2d3884101a6276465c881d07660c7c17382e923b644cc71b4a0f96b211ac5a748418b4e034c41a83ef10823a741718ccd1ce6406c33d8341221926ce42b885916ae216406280f1108e213c40285eb07d226cc5b082f71526293c5028acb16b22c7c5b18b51100e283c36493911aba27344ed8e39103a1af43c090dc941f25b4641896f19720b8c403881d1a1e0ecc1f7831d1ce6406c66681c5017d26ce5b083270b822d8c6938b55100e236c938926287d3215c42c8b57100a1864423885907d22d4c2edc68716c50fa6427884710b22d845b1885910ae03c442388050bd618642ed8ce100aa0fa417b8807136648fc36486c7141e276465c881d1032055c28a8b1f140a31141c590dc941f328c74e49b3900e03c4062885912de25b465c8c831d3a2d641728e3d103a2d741d98e3717a629e22edc5db07d321645aa8805109e211c0788857018a21641f489b30f521eec8ca8c8905ca0b8c3148b6310664ff44ec49b38b0e285c4d986b327dd26ce2c3861900461c9c394845309664adc4d986b119120b9470e49b3942e186404a822305c626cc2d7934287d3201430c8ce107d21cae84493e30e550fa606284eb100a213c423885710b21ea43dd8abd141e2d8a078c0f105c60fa464487ca941f186464b89d913262d745b08c4716b126ce92591931999176e17192be87d3215c0788371109e1474938884705c6343432480c510b20fa472b89b3141e29f42ed86a51e2a0d32507c8570c9203c41b882e3109e1474938885907d2395c32040bf941e02fc8864a7d85c60dc47408e5b2036333410f937f004229f24d9d1010c8219142ed855311c103c642b80c510b226cc1be88471916213c63c86190c3e147465980550b1a49c4727924d11663414078933d1a2338dc25a8a6881e3271c6418a8d01e22eca682c51d24e2163432486830c820fa48e082e92265334e2c9859527de084c79c4cb3a51e2cca63cc859163e216442b884f18f2328c938851c99472af45aa4c7990b2215c4d9884f16ae4ea464585eb06fa211c42c938d00aa31165658b6316a62cdc34380ff193a276c47c88db1e1a3bfc0fd8493260e1cba55ec58718e126ce42386491366311442c885716aa161c2dc85b518f203ac55e8a691b82471c9304c798b0e1aca622c85910ae26cc4278b6116ae2d8c30c880715962c7c5748b5316aa0d6c07f86870b0e31c474e93c9166d31060118f389583008c55ec453209926ce4238679909e06ce3e58859018a06cc6a1858d24e219e453489b3139a46424d9c9b3166d29a68a48e36936723e45658b59163e2ba41ad80cb03f6317c3a18b4e8cf321649d48678908349c45aa41b3836620de93887cb90b22d520d9c84f10b219e43148b5316c6466434381b31a1d1d865c6857916f90dee7da803306f518a694f8b368c0b3bec59943379e12477c19b44f39d2a2f421d3cb9d174a1dec5d040cf94d22e2a062c0c503d21c2c067839d8fba1c9a067c49310ae03140f4870b0f361e1c3cc877921420dc41a98c5305ce47846a6802310b2211c40187dd232a1ca40fd81cb019e2b040768e4a819f478406780ed0c0a16e419191cd06760ecc74e89d919723acc5b040cf98a202745b18b57019e311409a8f0b074e0fbc41a81b393b6236c69340cfa2d22d443b0929f019e3c2458f40cf91ee23e465c89db1d6e45ec74e40c5818a008442b81b3019e34341ce8727210e3b7a1cec857018a1f7463c40cf818a18a425a80c50c52114c5ef87090fba1ca411181fb0ef2213c4238493062e06cc42b885909e620141a98e8116aa0e7433c8b63019e2d8233cc8570ac1033e5a88eb7163e033c4e646298e4e310482644f390ae031418b81b30c510dee3e58b7a862f11ec2548bdf209906ce42b8847109e03148f98859154212042c4807500121c2453080ed256e18148ca87dd0bd6186440185bd1e161c9c003849309e60c7c1718e9d13b6236c5a98a690ba9033e47c88db01962b2459c8b3d230e3992065d29f1e11031665193ef05d221048f9885714ba031469280750e12121429393b1157a1f143e384b91b9d031642b884f27de297417487fd0b2a147465188471e1626cc06585771082216406287270e5a1ea43e38223199a45a41f78ba7106e2d848178b50818b215c42793ef14ba0ba43fe85950a3a19e465188471e1626cc06780c50aee21641bd8cb30e4a06cc8b4817307a20c5c190837119a5) (ReplayFast.packedGroup 6 0x1dd24e4c7cf139139063b887770a4a14122c8c5910b1e023a719c37319a907fe20981fe832b0ebc1d4819508511ab6356802481d303a40474e23a1ca0eaa188c2d1062114be386870b0a5e427a70ec169036132962c98ca49c2f09ac98a4e118f6a0fdc4194e0f8b1616240478e05890e43aa700c4a91bf311e42704df3896a178434e8da18bca177c2f04475a1062e5456e85fd16e502366828da115ba02342c585890b0a023c80181e908ea2dca046cda115ba17ac6828fe116e602348014da19a0a17ac6d08fe1011a420a6f7c70b0e1207c424480749baf03b433985b8811b1ff452e808c9b43162c2c48585011e420c0f484749a0b17ac8ee8dd70c1234142c78591011e36840f48be71a121c2c02987df09cd36862f591dd1bae182468285910b1e023c6d0872d0426014a12cc259240534166eb91dd0bd634142f04da99be24f92046c08d1b5137763fd90649baf47742578609a25e2b745c2860916e5373e89984b7004a0f1c203813f19c5370640c8bd09b67101c1d44dab880e00926d4c7fb05ce44cc2f24d958b2a164c0474d3594da34d2513ca270bd135ce0ce8e469a6b4724400409395c22cd45cc8b8906be03fc7f8409181260e7429785311a6a0de40488d6f8426078416582429a6b03ac2c585bc983b44748894091983a023e0478090983b024c5e947d1918206a21cec3791e020f6460e409386f20b9c17493ef0fa2215404984810a5e40e434483151a69024e17482e727de1fec1bc82cb012614942988ec50b7a0c5494a409390aa1f445ef903905d20b9c9f7837900ea504c02a84a90739024604980910049352e81189b7197220645d247d19a960c5417387fb01da03ac1bc93ef1a6a1f4403a82c5049601542548ec50ed21c9a69ac52f08f201d402a8d348fa31f443fd85252116117c762872500aa091a6a5cd6f0fa243346a54d6f8ff6162c2c4923103c24fba6a5d1d70f76422a2dfc5bf0b7a16143164d2f9a5e2cd252acfb314a934be1af8ae094ab26c442f8d2f0f0e2f3c4d487bb0e4e124c7b281fb136225ec59a8a55179d34be16589c5136225ec59a87bb179e1fac7b281fb0e4e124c2a6857514ab34245708a4517320d7c07f81771d2226d43fb907c938b1eec038878b0fd6147c77449bb826e19124d8c85d16c526a65de89a38e7e2dda4c7ca0b1ec925ee10c8f6492f31f1c3e2802492ef3f342f445c996022c0c715880f0b9224624bac9a70049257e63e8a8c922f2cf416c8b24905b03b403a45ef8e762ba22e4cc83180a2a342e48f368bcf008489b45c5838a088a272c73916b512fe0eb800b140e0c1c0ac898e888721947df84430b4902ae68992bf0fba02aa22dd0d7266502ae772870908a612045f180aa873f00f401f8d8d148d0d7641882a5106907362fb86c882ef17fc40040aba6da2d52053c0990851022679c845b0e5900960128d2f015501f63bf83bf1d65012632a80438efa38e201cc5110b41009600c92e70bce1cec0bb401b995e241a00cc0a70032007400d802506f2352a012c5e702ee139400e801b00322954012835d06b226d44dd8c83097d009600e8019003629544d189750072179c0bb84e5100226d464185ef2246007400d8019004a171441840258bde448c42e89b10d061a1c012858d073d00e62f791230036007400c804901121ea401c81cd0f5635ba01cc85d1362179c0bb85ef2246139440089b5180a320c25f908d05a23b3400e8019003626dc4ba80fb19f633a4024895f0086245c01c808912ee20b441782cb1caa21540558da90f6609144bc8dd103a6271418383bf1d321ccc4d4807d12f525de00e801b003225dc2e2c8070b8925de2f3817709ca20044da8c05185600942c68c83106a1a0c1cf44bf90ba26c42f79123003a006c00c924908060fbc4bb880f097d35be39780aa9a97010c0448c9e9a832fc43644979803a006c00c804301120924122835306f20dcc0e98a55211a268c1688dc88bcf216405344e58bd6006c00e80190092010c69780ab09ca05dc399873912f113962f5801b003a006402480431bf235044d484e51b42318c6a089a90bd6006c00e80190092010c2738573136200942fc89a289cb35044d485eb0036007400c80490086139c2b989b109ca34bc6fc8487108e4db44e286b50bda179c0124d419346215c30789b09a5f0064896497992f626a427284e7090e15cc4e2860313610d761a9801d00360064021808912f2007400d80191e9e0d7452a920b1375321664293ce9a5b15fc375893a897f007400d8019106a343c341802512ea163425f4979993e25e2190c37d0641349e5c4864d17a1344617190c68bbf177c0cd93e49a0b37c49f2819b0bc919e619083710cf1023617182e71aa644cc0464ccd80a613a2651c7f706ca0c2263ccbe3096a08649f08d131fba4fbc1768e6d1dde45f2622d0e90b710a1e00381710a5a1154143807494fb0de498049ad944626b253cc03314d321345aa4a17954600cc55f49b38d0e2cd4420c033164d176e3118fea81e303c42ebc85907d32d8c0198b54868313cc0d9c033074d03c642c832106e20df440988290366328c190837d06e2204c41481b3100e0d4c42b88590f96161c5ab80f106822cda078c0f1018a216440c91db0ef238dc3dd8a6908b21dba1a0c8290c52201c4e38cb91906343c9ca88290c52)) (q (ReplayFast.packedGroup 6 0x17546328cec81df18644278c8b10b2176c0774f51a0063d4220bc05d1906105a80dc219022e0d4280bcedf064516ae2d581e90225403e32b80df1ac1402e14d89b7197219546db85191c71069e0be81a6a00b1a340be86c89b6b1a346da5003806646920c1c183031246ea7f5c6171fc13e16022813301a1132626184c90b411af640386bc817317c405c45479f0a151a21acc1508693f4e4098fd29d3f461474f431780460c5a4d6c033135938463e094149be703ac3fe49778b2225da065c3270195334e4078e1087cb163466942ad855a0f926c8c13f1b212fde2c892148cf336548e3458f8b1e37ca190c3210cf1162e2c98bf685df00cc8ab41ff85d607fa08bd13501d5044e2c4811681d70bb4089408f81d6023a09cc139011d04ce099808e827f04fc047410f821e023a0a2c145011d0336066808e8187030c04741178b16023a089c2ef011d02be057808e8043008408b401f803e044a08ac01f022939fe57b874516dd21ee1bc887a94a3383c73f42bb84d20aea40fca5124aa207a415c82b022d3f765658ae906b62c7a52eca5d17a6023a7e9d24d227a2d427e3cd2717651afe35f83eb011d3f064258c789f2f19346b34c818f5232027a1cbab1d1e2b6233dc67b129e023a09dc13b011d3ce685080e7063d04160828c151695266e4cd8ae288b7161c281848108b528262bc85f114120a6a78cd26d2242313276bc2f30ff9384e8358ade9c0715e42f88cda9b6f17c42bc8e0305350bce17882f29b2700943e7809c9aeb1fdc30185a29a8301bc039837903d64e2434440c78bee26d40638c8306b902b640780ac9a37055c0ae81cc8f6f020404187b6999f1a1c4a68c8d1c62320c66d896f1cd2399c1ae8d40989f346c1834a2f896a36824d9d11b081a1cb46d4834711c921ee1ed843e907706748d145c997563f045d9433f848e1eac42c8b5a848f0c8442c833f00da189402a86190b92200c123462392f21cba2f3c3771fb91726036833f03f608645828033109e18643118b611f6a17ac2ed85c9163e0b4443d8b63149e2a4c5ae8acb16ae2d4c34380ff1aea363477388f913b6399a2edcf97163d091e124824718820b1c0fb45c9963e1864019884f0c462c145b18b6115962d5c5a980ff1c7636ec6c644b985a22c1211ecb29047726cc592406d84761ea419f880506ee0dfc1a98c8b0b0e213c7da84b916c21f144bc823d00da176c39685c91e71176e019858703f6176c34181971076179c32494029077271c64192ad15c22e6459a8bb30fc717e46ba45e790322d742798de716b1176e10985db0b2b161c2ca8647236a44da2edc143189d08f611d88050fc2176c11e872509cd176e19f823b0fc238042c38f190fc625e4645872d0bb6161c3fe8595011e44dc26a91028bb70cfc11d884f006620141bf87e11c0225e41bb8b610f52322c2c38fb50d0606740cb85db0c92364c314883b24b1176e2c39402897308ec19f8c8b0b0e176c9c0865d1ee24864322423b867e20141bb837f06a6322c2c384b9212628bc394872703f6084c11d84a9011e00cc4278b610bce13443f587792072434c76b8ccf267218a47a189cc8bcf023c2c390cb0b7516a62b584e689730cfc0369093097101b64028377191600cc03686950cba1b0225cc33f100a0ddc1bf884f19162d841a985870e521c9c109823b0b52025c25c85c9a06a179a2d4c0330b0e00948ac8df127c612cc0478e6325da1de482791ad0b76192406992590b52271c58d8f590b922c2a627ccd3012e16547098c4e945f3c64684433f90b24db47e9858d067e36dc51791410d4a25e26dbcfc7109e215c5ac8b61267a27347188b57160a2d443269334867f00cc6db936d1f8e3f4c2c68feb0c5238ac42781fb10ae2d8499e89cd11f22c7c19f8b049fd70ddc6e583eb00aa3f768078d4f051607da7e9c84f1f8e00cc6db885716b22d8499e89c716ba1b7c5a88fcd96a615e43f3469980662d8a2cac5950042025c34c4fc786424db2174c2e705d10f8e0b6828f06360f8a7dacfb50066213c8ca4fbb96ba20345b14fb5909e3ebe7558ba49f570ebc8e2826e856b0ad41144fa98ff64afa7cecacb160a0d845744e938b1e008c0108dcb0c3e129c1bb85e10bca066c7494f97a7362c12174c2e305d244cc826488b96c230544458b509f1348245c44f79812e02543ed40d181a2023a7accfc71621073e2498cd88217059482983ab039e09ba022c10b00893d468788ba09e8723e419b8b1e9e33187c2578a2f0ab6368221bc4370fd53c5657c877b15e93c26240870e9e0f3e745714ebb85ce3aea77dc41109c53bbe5858b0d0d0e00cc58d4dfd81fe0d6c6fe8db09ddb008c9d74ee588fe01d2166c28b05993b7e17382e9011d039e073808e8f4b1e9419c4ecf89a2458275fc55b0d613aee17282e91ffe11540474e99a77247140e782f385e6023a532ca651f5e3a641b98b629d33086495c4a6584321cb42548b77177a299410c87290e5a12a41bb87e31d2b01546a74e8386ca3a067b38bce9cff18947f04e7d8e121c2c9d589d7209215543b84e7784d61c247229049214d396e9f0872d1e7240d499d4e578046007c9bc870a9cab1efc3e080249c9f16443fe418f831e06341a840a7812e029a726c2e5075d20ee4e689c711f2320c41d8dd29c932ef45e78e478e662f12722c7710aaa) (ReplayFast.packedGroup 6 0x103494380f521ca17442ea8f150fee196c24f8f3d02810cf635586ac841b43ac0e1c81311ca49ac42e90a5195a2174852881306821f0c27991750f52070c19e8605041a05d477d8813136e26d465c8c83074e2ff44188e891e2a1a2c1f783fb1c4a43047689082841b0834400434186822174852434190260d0435d81c3067a1de44098829074e308c324864d211a161c3aa8f1510da423c3528df52116434437d80d88eab025420381431c4a190484190ed0eaa423a611c813074e201c4148cad0d76070c19e90cb100226dc4da8cb91906207461183b3080e050c71283ab21060bcc3aa8bfb211d432e409833d041a18120e1c81303860e9a656c6112101070e42e833d038632b484590cb13b633a439f8d34a197204c01984f322ea422c852860d067a18141068c2390260cf43028f1505b20fd48528713100226dc4da8cb9180a41bc6114cad867a217401981c31e2a21b484789791a11227e3f5856b004921b640984f3214a181485d85f712be08361af9080838700cc3bc885d12f2204c19e8605041a101401285351a16423c0e1908b0ad643ba106c0330ef221744bc833d041a420c3aa908f0b1a2fec82a82f30756439421b85711e4e14a43224755902618141ac917509e6429477d90bb0bee2bf444f8801136e26d44df8ce91972320c602805d082e25cc734835d073e3cbc8608ee70a8a2edc77f87830e290836019877910ba25e4409833d0c0a0b941e38bff075204f482a908f2196026429a81c3211639ac2b5820d10d9070e40984f3217645d485281c30eaa194c65650cb804a1ac4161825b256a1fac2948074a0ab25e45fd81451a16345a712c14317fd32b677d8ecb1959308e7a88ce5106a3bec34690c100ae2aa47128c229e2b2d1c712c77b1685308e5378d5a867b204c19e8c231a263c5486c8e249df71e043be8bb69ce7155c2a8863e9c4b1d14a05469d8d3a1a7c0124dcb84321cba656c35d2181308e6568c23211e12d40758dca995b25e4611908f102604446564dcb90261f0c27990d9281625e4611908f02221ea419e8725069a0d441a983ef1d12276c67488010c264202656ccad074d308e86c88130f8613cc2e087a9067a502c2fd873f20a92bf62fb8c2292ef10546c8408b92f2022c397433da1160cf484788131ce62bf478a908112ee42942fc90d9281605dc4da89bf19d2320c4b983a7006613cc85d874121a525de42e926a91cb4364a05461fa4e2161c712433d895e366419e811121950cf64098779067a39cc2578d990b22014c8408afd18de17a42f2908d0d0617ac30d861f214a502c3268f91136e26fc9358c8d12e632bc36390830abe038477d433d895e36642c88d7312f21cbc110833d068e022c6e588e512ee15ac355885f21df10cc3f54e738ef20aac1b9926a8557086473581171ce644040cc802512f20aac08f89a709b21faa82ac813098241544008afd0432204c57e835300aa327c9355055900e26d464188311a7a45b26a0c3730432015464f4d3d90ba2d62347c39d23ae05bc340416995020dcc165803310261de442c940b0fd62174877816921da34f42f480550a9a12ec12585752112008c82a4169a14a4204308855f102613cc5408373211e43c485d908b0ae215ac206802502ea1a3c6b2908305c60f641ce89691a8205a403a468f8c22204c2799175136a26fc6748c8312e639a41ae86c721a6146c3bd90c10d1e2efa878d08f214a204c27987551c761cfc8c150ed8d4a1a84012455980661f6c2ac86a10bd143ae5da877b177d436642c926a8367204c0d94dbba4a636ec64e50d3976e1df43bf8809155628744098e6900c222244a190d30ace14ec1a050d39556299c5db88130d9a068c1d3803309e6267c71d50d18e8a3c52865c97917f6043a4eac2db13a9312e2f28be797ce16424fec9790fd51d564ed8ce90e7e1304409919d176a432c57e835316b20b2c02a8d4f1a69070e86585fb2176429440381c313b627644ef88db197225cc39f881d247e1d5436381cd099628741408d1b0baa21c409089fc8387204c8658afd0bf642ec85288070ef220c43d481c30d8e157c39f8b59041b0b2c3f541c3900e42942fd90bb1062434441a83ef06ba204c8658afd06a613044b8896f12e6236c6748cb90e7e20748ce8bb714ce28745558bb50ea61d440e18aa91686312c69a41c38efa0a044098afd045a201c860824111123ccc83d83fd2122235c32d830305f208340e150cb8bf642ec8528807100226d44df8ce9190625cc734875521a63e4c86550a5a14a2ea2869d0bb0bf6200428d8807136a320c4188653219643463d790cd8e7e2eda865c8070bf620044da8c8306ba20d44df897300ba43040be81850d9a132c2ea50c1a1822edc3c18a24a1831dfc3bd8880a1771704343916d214b1dec5d650918d224302847cb930ef62e3a846cb830ef62dfa845cb710ef62db2206c40b081a0092844c2e325a92bf657e926b15fa3c548408367210f2164a055083a3362c4257ecafd15be0d9c433940aa1032b6c3bd8ad688231044384507f8a5a123283ecd97069141d60be81a8a0e70d641688670a0e3099c08746fb85961fac42e8f268b3f1bec2cf50658bfe1d22813d2bf204e0bb417180550bcd418e0cc8114a0af1acc0475053838a07ca813c117257d400e42c8b3698cb3a6c4ed88db130a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc42e80df17120a9c51591b881bf00cc34c885d17662cd440987b90c92165c8428e09169a037c95793cd004a101c6b1868321da024a06fc81300662ecc7c889b719723a0c8428b4d0c06165c3ff82f71796465406f89ff10320bc466f8709060a05e27a2c73b15fd30b60198c2d16c50a9e86b8669054d30b60198c2d0cf23d9c0198bcf1e8a2ecc3dc864917a247cc86b8b891f2226dc6468cb91d061c2c3848cd103d211848b98d43209a12bc6a34e8380663a0a7a2d1e90cc6426a616c85d00663d9c5e78b1b10aa2b843dc8649185a4cbc5c480e119bf2ecc5e88bcf1f2235844db87ef191a32e466f85a6985b00cc59a90d70cd2314c0f6803310aa2f447b38bcf0f7219245d991b914562e247048f91136e32e4616870b1d071de43c39195103130b60198f67179e2ecc5c48f91136e33ec8dc8b1b05a2074c0f9830705e20ecc7a280de9457435c3348de90f3a0f24629848103ce0a140a2895b85e60eba06fc033232a2f2c5e88bcf17122ecc8428f91169a26dc06f8cb9076627fa3dcc0330f722c6c7418ae08f7300cc74080330f7207bc57f836715c11ee61a980330f720c741718d2e8f7300cc00387110a5a0f645b1467980663eca0bcc179027a3b940a241799b2a00cc5d98b1b17962f443be877f232a28c450b84f30c92435c2968b890d02180c0b8814d01be0b3c17582f3166a46cc22a8f910c8e26dc4da89bf0d0633ec60289730d920c440bc8f2289e7365433c8f6b0c891046019919524e2037c5e88bcf1712180c6938bcb071628c450b8c8d1972206440e877909e61df486e80331712056420840df80662f449388bcf1712180c3dc89b71df6037a3dcce8f15c1037e0198bd124e22f3c6938b89191a32e440e81b701be08161b28ae0836f0bfc6ba40df806649c45e78b8917a23e444da8c051796349c65c88190efe28c450b877d1112256c49888dd0c062d8c06f8779191a3f444c986bb14f628ac3f9837b0af63d740db8205238a101409e81450752096c8168074840b06dc616803317960e2c87680250a6a3e8c1f78403166a0cc41029029040e1ee46bc4fa387560ea40a2826f1c124faa616c143185928ae64685a1127614645154f45a79a4abc01284071dbb3b746b1401f9bea31bc0cd801e9e2b0b8c8c44efb991a32e42e387ef26a13afe08b90b69d3f0364358863e937736540b8816d1376140c0684e738cba050c34d8d58927f24fc5a64df9851e05b403a4d8b86e62a041a590ed081a39cc2f44d1b8f821dc412e915e995b408c93881048adf15bc64dc48509d1322672c85ed08c21b1c9cf8f6298633edc3c793ab0e124124242847b013226342824c239b2a1ff2507c2e327ae3b7a49fc913163514163b887750aaa1412478ca0f0e4d23961d484150826009207ec09119a103e607e80f917e922d639486251fc2121c08981c50e19221e3dd877090db039c06847558de21ffc77b873314aa2f12365c6cb238a1904322855300491b2e0a18c308d5b0efc7d390248d571fec2da46059ee223c21f4c68707d117f6072800b27891076644927081974db431280cb1a1a2c7a065d36d16b600cc2c38327083a276c47c938d1fba2ba410180cb18e2400a20ec84f00662d8c9b68b61100e10722acc49b0bfa3bfa20ec587197e3a7441a92cd07de4bac27d878b0cca19145118144874f3a9c75487ea865739741ef832a86831d14574432b8cee397466181f106560c8c7848ede865739740f88677198616cc387420d9e8a396a0e1cad301c22dea0d9c9cd13b63b2c77341af90b22c7a0d2d2d719d9068e2538df882831a7c6c54125a4d6037e4099087041a467442e90a5041a070c6e18813098206cc279917502821ccc5db8a6715564dbc06f89b7137a26d44df8993130e320c4b986b91d3633e4346908114da0494150829d19da06bc3b341259df643046e8865320b5037e106873310ba34d40e190df0282423c10683730656200420e908301be1034844910f22f9037e8419081041a1ccc5db81c321be0b2c39d8141211e06cc8ba881309e6130442e90a51df61de404b80990a6a15ac3f5855b0aaa4814846916b0682068c0d280df0c0a38c445a8d750b46169c1d38f8d0aee221c2ac80f5024918161068813139a276c74f8cf907660fbc4b441a390ba0834399916b211a2edc3bf8aab14ce06cc8ba881309e613048528c9b1df60904444891f0d56048c0d18dd10d5a27344ed86048d5b38c46ba85a71f1a11c2355c4c11df6326c1068733176e1dfc5558c0f127e159c444885d22d606cc0e1936f14ce45d440984f3214a1b2c367868d12de25b46e88cb91906181674f8cd321b90d066bf8fa30c860e9a195c20d0e6621745364169865624ea0a0c85d102606cc27990bb214a17dc260820d0386326c77d90df0e660b2c5db8aab26de1dfc74d8afd13b6277c1a98ce912e634d40a083b3102e346c75a81cd181e068449f843f0ace14d420641419026070c42e90df041a1ccc0d984f321762edc74d89db19d234d44ec8cb9059617048ba8779103a3a7c32483a70b0e05043f58f791d7e05a43ed85550c7d05a694d8a808283326c1068733176e1dfc77d8aab10ba42940d99175102613cc85d8e9b13b232e440e8653181e22241d381c321be276c6748d3513be25cc48288db14ce17dc2af856b0ae21b340d087e102d2) (q (ReplayFast.packedGroup 6 0x202c1dc881d0a3609fc24c8871117e05fc48282f707162a2405e8131016e060c67a41c185ee08b4483415b876e202c1698499016600b465c83b9103a2a5428d8699127609fc35d8cfb14520c22059ccfb05a60ee4186802b0932241465c880b152a207428d815b03821bc41cb80b310e241e445f893b0eae09b2097c17f190d02ce67d82d3077232e4405881d01662d943268ad510ba2b2a059ccfb05a60ee4186880b120a32e454a827b073202cc69d8181103a056c721812f06ca3cfa097ccfb05a60ee4186880b120a32e454a827b073202cc69d881d02b6390c53c817f179e2e141fa812f01ca228c47f8c8706d104be65c8a950ef207040bf877f178e324c16989051a7629e45e78b5f07ea2cc41fb8cfb07720c34405827b073202cc0978181072e034c721835309320d8402a8afb111625ec0e581e30e12047c5e0848112761ba437380eb126e034429a845b808a00921cbc1c119f60b4c1dc830d1972202c40e815b152a390c0bf8499120a0e2c2bb8599016a0e5c13a877f04f634ec1cc8181026222f445280e506ca0d5c5e38b8517462cc422d86be872f02d42cc857702b6192428d80d300560d4c43888a701ca0d941ab8361170a2cc45af8afb059616f42dc84810912121c0758055049607b40f1885d00ea2e8c316813b021e03420e0ccfb05a60ee41868cb9101620740ad8a950a361de40158e4314f205fc24c8905024a1d3c0e08599016a1fec072836506ae0d845398bcf17722cc45af8afb203e25ec4488bc111c600641cb921724823ccc00781bf0f6622243f98659119a1ae424f89db130a1c8a00cc871117e2e142bb8649025e19640988ba30d7605d45118641207e484c3588019021e2a023fdccb910160ee440e8a950a3629e424c890505a6228445388b910e2407c13d8d3b177a106e1cc83f90261070667d82d307720c3465c880b103a056c54a851b0056390c0bf8499127607041b280d514e62ee482592fa8383202c169893b19722a54092874f19f60ee4186881d02b6146c0158e4314f205fc24c890505ee106c5dc8a67177a41e41b191f904f634ec783897b07322ed405986e90dce21ac43788bf11c6070220dccb910160ee440e815b152a146c0158499120a0b4c80f901d10e2224445f88a711c617f420d924083971fec08981e3039645ba20dccb91016171c1dc881d152a2414169859901b624ec098818118b107061fb83f90382106a62cd2c51a6631640e04bf59fea4b12514c5990cb124de5398a2917e9222e1658373049521261b28ad28d3309fc88b869882ff2124019817f1ecd21260bf8ba710922d5241dcdf11075072e12681cb1c160e52136c395073206047bd417f90ae15844458499120a32e440583b905a63b4454a881d0ef2146c324826d0de205fc0e9802d04fe1c44361889111a60014116893703be2d540dd8d1922a905fe1368cb910160ee440e8649111633ec1698e43061a034c66f87cb06a632d467082f70b0e05fc2dc84810bd621647ce85db16a62d3c07580ab0d0e2d6c24d8c6499bf09b444583b919f60b4c186802b0de232e4405881d152a146c7688499120a41e469d83f50f96337c42c8b5c99bf002424085870d7e06ba136c26d10b22d62136c7cb19722a54092880b077220743248779111633ec169838b0b0e288c66f830d01a616f472585b90c4a12347bb8e1123fa01c40398e9f206603642ad90c304da4c9266fccb9152a1de440583b9103a1924511888b0b0e407c3a7851b1da2126448282d303a600b40ed81d70df2224443888e3117e490409786410d06337c74183eb015e04c404083f904ae4b1266fc3f51e4a4b1405e8cde9d072c7c49b8ae499eb0d5c9e48a8c911721644148cb910260bdc1c588571115201640285b906a63aba66fcff518b3020409844999526126460ac859156d24de67a837f0596189494a4499997212643bc8a9489332a8c02d805700f201ec02c80770932220449b8a9b19f632e440583b9152a20740928649144630542c383590d7e2a2a61bc7331571305637f8c5a893333ec65c8a950ef2126449fc36514fd24e639c8ab8926f32e4489864d154e1ee455b885b15251ee61dc82d320d629fa34cc6f91fe519e60198a5e888f111c7d24631a1ae4aac815896b18b1104623c82efa1aa16ea0bccbd3011d037e0bc869905de19e40198bcf01be1ee43248bb3126e0a9c0198bd11712180c7c889b71972104449f925b03de0ecc9224411997232340198b8917a20bac318881d07661042318c7ef186d0bbe33c8033179e2f4406f87b90c921a645d989371d0626dc64689390fde30548ba82eb255e4f3489184150286358c93686830c6218cc9fa90ed05de23845c48b9922e63584504846101a6124c22f80d0927300cc3dc867917a22f3c34c8bb3126e3a0c4db8cb901be192440e83b312722e2466f82eb0823104495793cd2246105476e4cdf97662f3c30191b905c62d8c1b6831f01a6337a49cc0330d322f3c57f89370e8a24e2741c8011f22183449c8b88926f19e40198bb3179e2f443dc86491a4a3a0c33489cd126e2e22616c145075d037e01980df0cf22f42515c61115c11a6601989b081bf204c0198c2d178a1ee43248179179e037c58d91f323d2435c5d98b891f2226dc65c8e8319a23d1206fc03302f2037c5e7417980663d9a06fc69905ee) (ReplayFast.packedGroup 6 0x2aec23d848705e62a6c3dc8a8e852311e42da421b87c22adc051822d0e8a283c54b40a380b201ec02d807900ae01dc05182911101028e05181f78a422ada051cfd701460f7c39681c518462a8a051c4af153e12a41ef81f7045a028c55b8fb510ae213c0628aa715760d8c54d85ed0e523d2c0e287071d9e086c0f945ed8c9a17b42bc87a90f862ac455f4363916a07e63ee8c928147028c2578a9f142e07e42f58621154e29fc3438f2f06ce33fc0bb41f99fc2161c55140a3895e2a7c2498a9b01462aec3748a8706c6210c4298abf03f22822374d0b11545028e2578a9f0af217c41ef89c30952124c0e980a3013e1ba454381f103d201d40738755053626f44da8ccb00ba08cc2e981fb01ea1be23aac353063e0f6c54946f989521ca44bc813301a2365455146e9895e2a7c2bc85f109260f7c0e980a3013e0d8c37c89bd136a332c641805d0466174c0fd80f50e5232843d48abf1d120fbc197835115150f7e2908ab70e820f7c5554047808e1d8c68b814487bf016403d805b00f2015c03b81f7144a148455b83df150e1ba455d88090e161c343bc8745152e121c54d86f9136e32e440c8a930c9a1c0e42e8aa68df343fc53f46e98a422adc297c05900f6016c03c805700ee3d042fe452190b22a4a1efc3df156e0f8642780f115750f7e02c805b00ee01e403d80570bfa0f7c0698521013e02842978353100226fc678812d14fd0f7e3748abb06460f7c1f087410e8a2aac3e98a968dd329fc1b3852103ee016403d805b00f2015c03b8a2510120c8c1d987490ef21c2c09245fd8e822202290c7ff0e82023455541f98d0e2a9a0fbc1f903ee2ada0fcca9303f208b404f80a10ffe1d043a28aab152e1e1c50789c320be1c24385833907b201d454f847b03d2039c53f808d063e0d9c54e836d137e2a2c67882c981fe04aa0fbc1f7157603c40fcc1f905221b0c555429195261d0460a41f9845a275c16481f90522221a20dc787110d0b2611689d700121c1c443427b9fbe38da0fbc8551525060e7db81830f4a1e3c38493ab186214842458e5d25c9060e4d792ce8127024c20d8f67179e060c729827a8307060c20d8f67179e1d543858bbc83070b240498f67179e060c0f6827a8307024c7b38a55178a060c5a68b1b010226dc0fb8ae11ece2f3c87f83651aca1ce40bb8b890bd6153c5bb42c98126106c7b38bcf14aa33449e8409388363d9c5e786f90f761dc404989d70e163bda049c6f908361eec3b784fb0ee222dc3738a2303063d9c5e783d90dd201bc1648f8b04ba365401291cb1d4a1a0c34d819121da17f421f836d01251ba637c841b0f761dc43738a2303063d9c5e7915f14161ba40738ef7038e1c2a374c7bb22be1dbc27d83d914463b7c37492131b2a04ec18f864101a20db486287308df32bfc7b38fb1179d1ba603a83d9026e06ac0b946e79ece2f3c35fc0df04f51a6617190ac8bfb2d347b38a550f76241c3b88d1b1f164be41ec898d011e454a2dbcedf073914e629c86c8892f2ecc3018b888307060c20dc787076f2ef41cccf670eaa2f3a0c1cf6703062f3a1cbcf4517890da613183ae830709ec06f93cd255e288c0c1912305e613ec20392da84f71d545de426d86f233ba102d0d71d3d072e03a866f19d5060e85389ac83034cc42dc415b893603fc1ab8c0500ba363473284970ab221fc9a3412f97c6344c7d48df30fba114c384408194f2020409782f7201104be53c80bd16c50206097822d016600b424c89051972202c1dc82d3152a207413f851b10e21a6445f893b0306020400581bb248504be53c80bd02fe2f3c67d8cb910160ee440e8205076d02f605e81811972202c1dc8019103a33ec17b8f13000a04bc0ad40bd830232e440583b90032207467d822d017a0edc0e0c365159502f665c8a9510160ee440e851b016609fc0168499120a0b4c4388699117e02f20c1c0b3120a4b140dd8080830305fc00c8b5e817b24ec040800b0376106c1ca4081816632e454a827f10160ee440e851b093200b444888e3111a234443888bf120a0b4c0ef8d89248202f4098808103022fd200cc85d0032070465c880b0772204c40e851d0b2e00141168a950a3602cc13f802d0932241467d82d315a62e6c1b28ec7201a3a3c438888d030626d445f88d11b12072a0e0ccb9152a1de405981d30e1607020e5cc8303be3b242db41c1803232e440583b910ba207454a80b3191a04943a781c122d61c0c0e5864d187a2b520e5ccfb07722b3c1b2900d0305070665c885d152a04943a78019000a08b440583b9103a146c059827f005a12644828cfb05a6165c0e0922d06120edc43888910d32229c471893b0bfa02d40c141c18b0e165c65c885d152a1de440583b9103a19240928a230e9e006400282cb0a3602cc13f802d03a61264169837301d6090c10880af030628ec56a8ad71da2075c37c888d10d224ec2bf8ad1021e362a0c1ccb9152a202c1dc881d0a3602cc13f802d0932241467d82d306ca3b1c43888910cb241e445f88e31d1e075c92089b50262320c7644019997205fc409885d152a202c1dc881d0a361924059827f0ef200b40e98a79093224141698add17462ebc30e8ed1170a224447181c115f61a64165893b03062cc41b9824b0486015410884ed1772502c0eb8d89144649040578018830702cc0168cb9152a))) (q (ReplayFast.packedGroup 6 0x29cc8038a3a816707dc1648a72808307dc7b78a72807f26dc4da8081180a292c50f839e8077294c01d803f14cd00ee52981f714e60064535803b00821c2c38484610532298c30681ab12f21d54059855f1e92133c685892b14b6017429040b383ee29cc531860d007a1c24240870b1542293c05987eb0f4a0b2c21d807503e617f676f8f388357294c0fb8a730532298c30687b9007a1c24240870b154202cc527803d0eaa17f451f81ed00ea06ac3fd40b3807a1c2c0e98aa10c2629dc52781f714e60f648728a43149602cc4db8d6514751d560f187548ff703a409981728fa71d1451f47b9807a1c2c52987a521ae297a3d2c1ed0eab17f451f469f807a43a47f58a5a8cf31d0451f461390aa293a2fec1f70e8a29ca01eca4f14ae07dc5398a3b0c1617f451f801914d600f4533861321fe200439f8a4306be294c52382191cd63072309c01914d600f442e8a6314ce295c4db89b51972017401f875514a6417c53790b910aa29da01ec5fd147e295c00c8a6b0c2626d4602805d007a3f043aa461394ae07dc5398a3b0c1617f451f90ff1002290c1a9835f0f4913e634f8978807f07dc39f8a72807b00f433c8a7b007e291c7868a4b0bfa28fc3098dbd09f11e966888a468c2717f451f867914f607dc539803f007a3c341ac8a4b1b7a290a2feca4f03ee29cc3a28a530e82299c309822d14ae28ec3058801003229ac4e181f714e6182c01d803d136a26fc02e8cf10eaa04a42fe84af1a12034c521872d0f8e283c1ec91bd063e0db42e2475583ee29cc52d85f114051ba64bc910a8c2707dc5398367147517f60fb8a73007600f43058a708bf712bc5f38a40825b04b4290c03d0082175434385208bdb07bc1bc82cb0496152437c80548a930de40f782cb04960f643cd8711090a015200cca4f0032290c0fb8a730e721cec3998a53147e299c1b7c1ef06f21be45f683d8803314840fb8a7300320b261b28a3a8033293c1b78a5b10ba21545318a77059226dc4da8019180a292c1cf82eb0a921ff2164c1f7059229ca2a4c58d14bd148633c8a7a86df0dbc52f44f9873e290a1efc4ed03da39721b7c1f714e60a6453185f7006629ec020803d0d0e17544a489bf0e66299c01f895d130e33b453787870e7628fc6688a4305933a3c51d429990ba293a0fbc859149d04b62fc8a3a814b011c02e8ff70202320c701883506ba0cb47e240a385c60864889836f1b2d02868df8b670c0e2de204fceef161d01ee1358263027e04d427c807480f3025404b88e5032901de5fe823d1061016e48983b9139a23b45b240598e1a114c62840578caa3c6a014c04700523d1c028404b808e00a401d8c10808f07dc3aa8aa7008e028c541805900b601dc03c807b00ae02944408733155e084c39f8a970a42027c05085ed153e1644257812d1536180c4008299137e1a0c678804b0bd104b602c805b00ee01e403d8057014a220439f8a970e662abc3aa8aa70bda2a7c6fa86830a920a62052ca9310ba2a4c553884d10aa2afc55d812d0bda2a6c54f90e9014a3fac54b40a58bda2a7c02381fb07be2a2c290807b00f201dc02d80a100ae029402c860d10020a644da89bf0d0630144b98aa30d9e19246fd8a8f1ab2050c82a89388437185c2438e0f14c104b629086030c9a086c7c8412b9cae1642023ca7f0bfa0b2454b852101462a0c04f80a1014a184c0238a9b025a2002023c2c9152e184c54985fd0bf62a7c0238aa70a42027c05090e90c2a1e944df8cf1025603d437447a58c26028c5418d65150e1cfc0488cd1155504b639f89bd137e2aac4978cf10e5a04b424980e1099e451454346e98dd2178a2fec2c90bf91d5e41a88390fe23b52374c695154517ee1648a970bf61ba2023c5ed008d0f9619585bd091212040099016808f2a7c1648a970c1a0f7c545852101462a0c4008299136a1a0c64187570e722abc25b8729096a3d9465087a9157e2ff45478aa307ca011a3abc2c9152e01ec03c807700b6015c02c872d127117b62fb85ec8eab217454942c985922a4a381ce0f1fc90b26164885515750b26290875514fe148404f80a1137e33c44b982c901ea1c0c09542c994fe0284052885d154e152436686cf05921a0c3268a9f15462a6c2c68f6c8eab2004381c5490e051be60f7831d1a723b7a374c521100226fc67882c914fd1aae09c807485930f7c5458521013e028416443df87be2a4a2f6c6ab0533148414c44998432327a1efc85d154e15240518a8306e60f7c5438521013e028442a8abb0932200454789bf19aa33c4025c0f500951266290849919290f7e0518a8307be1e5c55543df87be01ec03c807700b6015c02c8c3701462a0c10c91131a0e066473585ec8d571a1c50b45fd952e01ec03c807700b6015c02c89388bdb028c5418025221e103454945218a422a4a297c80d10691486290893f150d14860518a8305960d4c53f835f151614845578219183a353c73580548a43028c541835314fe0d7c545807b00f201dc02d805700b23444399888087c335c407543df8e7e2a5a1b1c0eb08f21aaa051c07700f2016403d805700b6028c55c85210e762ada10dc9bf12e64c2a051ca9300b201ec02d807900ae01dc42c8ab70bfa086c5438859156e028c1168745152e0d8c0e48f4d08f60bcc547884d157e2174002436384362a1c051852f0e1a) (q (ReplayFast.packedGroup 6 0x84c62044bd80de4c4c11f443d9436462a1f1c3e30e1d0fb668589791fd200921c2c19b1aa50dfe5838a9516710d567078844867f1e6c38842ef83c209b2141cad90bfe2e42122d0a3238907360ae865881371ccc69a406d8b0e31c41228a530046050c2c3806d0cce03646ac84f309ee0fb487187a1104d01b6122809b14a6008c2d98143012a161c01981cd00da1a0c85782ef067e276465c828309e616d2141d1950c920a0a19fc0331ece46545ae8cbf255a0cfc1bf42ef94a6008c1228143012a01b401981cd05de42bc3418f67232a026c2d980970b0e18945b0835501b219242d68a5708be271c25e8c83048e4ab41bfc22319510d561228a53012e161c319895706fd01b604a8143048a073417780331ece465404d8e730b66294c01185871ab21d8c32486691c3200845b0812514ae271c0368625036a067c1f789e91b02304a036c033232a295c4e38c8307d200cc7b38cbf00da4132177c58721da1d8c87b41cd848a026c2d98143012a161c0e690ed1ab21d8c3248e19012a43b401991951bfe17ac5af92d9136e32e4141ca5716c10916529858718c2140c06c90d704c647dc1499050839b294c0118143012a0734175841523b107360198e730b66026c52981750b0e0fa45b08b5f235246540e68b63235246549568cbf16ba1ea45828ea317ba20044db8cb916ae28142f841cd93b627646748cb91002295c2f58bdd0c920a4204dca53004616cc7398143012a161c01984071c4a297c8ec82ef05d6356496086470ec61924333866509d64a5c1268283013609140d0818d0b2a17a42f5843d10b207341aa8243264e1c9c3d48f31144a293a0e6d195039a295c4e689d119d225cc4008baf144a1b220e6cbcd22f62e5c5d8880119fe0732122c4071c4a16cc0a182ef1ab2199494b809b25820a0c52f80330cce46541e4864914a6008c04a91d905d60b3c0cf843f01ea0d4c2ca882b0bd6185c4018055070a09140fd84d7179a31ec59944d794ae273447c8ce9066a200459842ef94be101c7128a530046050c2c382ef09e60dfe2de83ed00de4352177c0330d4a294c0118a5f215e06443418407028602548ec8e250b6639cc04b85870c92199c86b86690cca18cc8ca83c9252e0a24141843f06a6135c1778d7d06fe104452285750fd61ea45318a57139a271c6748c8310024a4a531cbcd16662e5c5e88f531f96200226bc5ad1006117c3168ec509ae3de43f542ef8b0e298c396845305dd298e04b80331ef2161c3f584110ae9297e2038a530286161c28180d92066435c52dc263252d295e092881894a7161c76b4a4f979e2f1c289880d1c5e20c2525cbcd1b122ee22d9c5870b663b5a523c143075640ac27d926d137601d22d9c5b30f0e3034511826321ad16ce24080230b66050c04a91d905ca37a496083ed804602542c390d704de03642de905109ee438c0b690e507d916ce0a1819d258216cc6f48143033a4b040cc858723a212043c382f303ce03422d9c143033a356496085b31bd1045608a8350948736540a28644947f184c41a4a3b90322aa4514c77f0efa19e2512d1ff22e10d567888afb06aa2cc250bc1e90e19283e4b98c8882b7218433c40a58ff619e200cc0190149011e023815a926f011c49b4a03808e41e24e5c0471e4503e600c804701f100d600c8047006906ce00c8047036521e600c804710f126be00c8cce8887006422144bf808e12fa01bc047003200da006c019008e00324d6c019008e302a05cc04701711aa600c80470d510906023824082a7011c0a94537808e14da32dc0190cb5267e00c8f2a927f011c00c92e09273011c83d492f80323672349c04700321a4a495c0470032356a47fc019008e267a45ec019008e3da245cc047139522de02390dc916b011c86d48a5808e360a44cc019008e3022448c0472025223e00c8fbe911b00647ae4547808e00642a34889808e00647d048738032011c79e48718032011c680486f808e00647994659808e196238ac019008e1c52435c01917e11af600c86bc80230064008486580322192434c01910d1218600c8860908700640238bf28fff006402388988ff7011c00c8dd08fa7006402388728f730064023888e810f006402380868f4b011c4384755808e2242030c04700c11a7e023888c8cff011c6074679808e2222309c0191e59080602382008be3011c00c8ee68ac7011c61c45219caa3ba2065c0cb07d32d5c1f48b52899f236c2ac8562887719fc7ea4419878e36ca1cfcfd310310e4673d839085931cfc5ba42ab869a418c1a44299a4762d220fbd229178906ae5e78b4917822ee459886dd1e4905463bb85531c8104b620c8b44818f283c3fe40b7a15248d2059cf5515e500fe02385f11a6e00fa020c3950736054405b403fa0b2437201ec807018d00ee3998b2c803307dc539803f0032291c1af8a3a803300f4020803f06a600ec0fb8a73149e00645358a3b06ce28fc04882aa808300fc0fb8a730592290a01fc03d003229ac01d804114b637d4341869f14ce12bc0fb8a730c2629dc01f89b51906297c01990ed14f6201c41887a9134e19e2020c29914c600fc4da805d025900fe01f829914c500fe0fb8a731002184451d403b83ee29cc529801914d600ec527803d007e290c04887d2807f184c53b8a4f003229ac0208a3f016600fc0598a5303ee) (ReplayFast.packedGroup 6 0x1ce45b4422f8f962e8c3058ad2840b040c19981891fe107e640089b5100e336c80580a4837b0b444038801136a3014641906f136e33ec65c893b0d5a171c19a8333037a2b448058e9111223fc20dec801137e33c44db8cfb05a203841888d61025208bc0de416b85e24c6a063cc930f0e031a099c60f0759031e64980c71a4a1af40fc8fe10c4a121c5ef8799154238142f5914d1fd637a438687790ffa2a4437c82cf022e1b0424984ad095226ac41580e902660bcc10283550c9205ac11b87c30e4108de2f581d30e5207ec11a82370e3e0fbc387884d0e432e8c6a58f3110011c3e2f591a910be1c3c19888408e3f17ac0cf843f0d061abc8d488410e3e477c5b0837516091c7e19a88fb129217545a9470f91ee23f465c89c1103e0c2237cc0c7090e1c3464987270e5a1f7c6c346c192f2027235ec16d000e0d5233ec68318ee3c2a307cea704dd031e0fc80c7090e1c347a681c90ffa07e670784871bd21c34307905303f21ca21a3c3471b2d18c625785910222043c23d928d08bd183e2438a170225181e3dd87ea8c0b044c38745d785961eec4e28ea30b6d163e76f8a5c8ac72cb42f6809a883f201c4b889cd13b639a43638819103a1af428a88b686132f3420f8b3283b328545bd86550cfd06f632b865519f632342d2830b0612167c0de83bf03b21a7a2b0c60b01c20d9467d8c8d0b46158432a85a505fa24ec2cf81bd08e21d140ef45618fe220541844547932633ec5bd87cb1746038439f8b9d06ca1fbc3f987f70af615f46518ec706160efc2b08c8d0a8d15860e98a1508c2119c388869f00c21de43c38869126a2e840dd875f0eca150428545478f962e8c5bd80e10c0e204c2d3851d086b21745aa44258e7e2e721bbc61b06ed0e9e20d87bb074d0dde2578d990b1e164408785e48643121c3108573056e13a40f68052856f121c31085730cde1c0c66642b5937e25cc4da8c8320090826305903c8303185c80c417f8d721ebc5df404b83da13b2023c85705ee02ac5a88b5b008e18944238f6700962d4c2c28181056a3a4c07782090c922d540bf88c30b721b046908bf701d243b42688ed922090ad60558b51008e012c5a98b5b054e4e4a104c2f701562d443128181054e2c7c16885851026211c67083531ece201c1c08e9301de0bcc1048d21056a0fbc05384251962009465c8269103a0ecc61691c51006493c2f142b58b0a18142dc85bb0c6214b433e81651865082658f82d11ece201c0558b5105ee2d741048a56854f16147f542098b0a3d9c4e38cb9190632c474d83ef0d061f2c31886c0830302ac5a888470c4a0bdc68e8907200638a43e5417f8b0a19245aa81811185010e3288042809702ac5a8804719c22d6c31285c10096347487c8ae914360ad2025c85701562d44023884716b63d9c5ab8ce106a60bdc1c08b1f05a2175c4038a05159617e407f83f10096276c47c88db01f636346d8887f0b02158a025c0ab16a22b2c2fc8b1f0bae201c5028d1f06ba20c476587fb14a22d640258cb91da24c1480f8678809703fc47b89591b1a1c8477f404796b602ac5a8885705ee204c5a780470bd6186402a8a9716a6126c5448f67100e1f2c0259003120e05fc4ac89d90baa3a7441a8c97197e03d41bb83ef0f52047c4a7834b01d6140c769404b9512215c3e58f67100e2d3c5ad80ab16a2011c30c8b5309362a5c56585eb009615649fb8b1e80972b2c5ad8a0505ee258446d88fd13b6347c41893f7163e176c16886711d720fc438f85630b0235aa023cd85169e02ac5a88b5b140a215c5ab82f7108e3d9c68e8acb0bb6201c58f860f05a21f2c2c382a70c9219443298a630b722a5c5a980d30936011c2ac80ff1d72371447488b111b608241fe88050252276c1df8d1f00950a9e0558b51108e1f2c2c38d1d16b631ac15b82a70b690ade0558b510b0e215c7b382f709020adc54b8ed708690ade1538a62856b1cdc5ac40ab90ae02aa114c1db0621089e1138229056a0adc78140ab951221642a385970f964db493883212006241c0558a9e8a8f165c2b087cb24e2400c9b68f67102632b4326832110b210d492b92551d4227344e390cf11da240c2ed8547160917ce2308d50890b1be45ef848507b106d61de886e82cf059c0da41538be637f40a94a0f93b6283c4ef4aa3827e0eaa54fd02726d92a7647f86788a7714ec3fd92de95374db43e542af855e31b222ac4550e110b9e17390b4952f21641f44a939dae140c32c92892541237e46f8842951f036c071815a95174db42c38dbe8baf1a1c2eb4a8980661f2a0a4c6751cba199c8718149185d08ae11593270f821dc2543c733175516a625685a895071ccc5ce4a7f8c9236da53dcaf10f963c5c5d14a7785d62f4c2c28df2941f38c446d8a0e94c742645318e4a8b5b3ea41f585ac94e7275c71646b78d6e0bca537c2e520d929ae04c80950d6127ae4f5870a94cf34246fa8c6f0f8a177a531cc011831297e2ab906094a7067471a42ab85da0aaa527c0eb021e284a50dc487206e3f82422c9310cf1200e82886b487bf19dc1ef47a1925a086c1efccc307bd1d8e2c28dbe8e1f023c2dc46598f9e1dda2f3c099012a4b2a2d9c0990ffa35f49f045ad8bce43d402a45958226161410f808889af135c089433f89120cfa062cb4f160a2ba439e80c516b513ce3cb93a489af)))) (q (q (ReplayFast.packedGroup 6 0x10d43e5897b15e21c3c12c871f0d063c2c82f84390e4218bc11085e0819f21541a487cb174610d42128a4d17161d3c17b8b9b174a3ebc1998801136a320c0678a69174e3c2c687871f07de444c38740cf884a0d2406787cb174610d45268ba5066620044da805d180a320c3a78faf17162e6c4268ba71e16343c57e8cc703f62052242c77f07761d22212c4f5064e0754212843517361f2c5d1834910aa2e941998801136e32e44268ba7090a2bc4402874116f62e7475b87790e5a395c82644858a9e1d3c1a48855174a1f2c21a8ba30666075440089b719723ebc1bc848514ae299c28e454f8f962e8c5b480550e8a1cfc5788b9d06f20b2c6ea4547895e2da2212c425095e0d22212c349096a2da421286bd15e1109676f8379218e1f2c2128ba289eb2c9c21c84f5069208861b684b7096a087c1109111008a422227ac34908722c9c3e58ba31b320864110859115e21d143a08b69173a1b043188d73195d10e659382e3067644ac2068349096e188a1a4c7cb17462e7c399873b0f862e7219dc36d05c60d22187c59104d63912176c7cb17460ccc40042a5854a13d203fca690f962e8c21a8585149a01fc1998801136a017464181511f5e43a42bb8ba117362e9c19d8547279e17441f78b9f01ea39b406741498cee05220eac435061d054653c82ed07de05445cf843517361f2c5d18ba703aa09ac21c8ba520460ccc2a78551136a320c74487a90ee21e1c5414551866610d45cd87cb174620042f5860d0e662da47f08b9c8a8f0ccc21a8b9b0f962e8c2a38b8a8a9f16148748547949a337221cc1d502a22e7c3e58ba30e662e743c78e7683ab05445cf87cb17462cfc0ea8a8285db05445cf87cb17462a0c01181d5167e3a5c936816320761414244800883ab07541c58151173e10d45cd87cb17460ccc2a389b710021ce421c85eb0bee1e1c1768e7c8a8f0204586843982a22e7c3e58ba3100a1ccca0c8af11c0a2e72176c54f16d105460a887cd05da10e462690fb0e5110e60a887cd0046154460f8e4085db05443e6872682a31c4c3a78023086a1f2c5d18ba702a20fbc1768ba520460ccc21c8801136a320c74488350f523c2c19d8ed7167e220c5938d9b22362d52176c15105da10e641d88b085db05441f787cb174610d45cd8ba700460bb440089b51906301402e8547164e158476b8b3f11d210e22b0c57721d20cec2e78d0f1072124c3f88e268a8f008c822857721d20cec2e7883909261ea46cd42ed86a6158459382ed043e365a0a8c7cb17461e745938547174e0544458879d164e1f2c45b8b3f174623a440089b5087310d45cd8c83180a32746fd8b8b21d207ec4e484390ff923a63e58ba3174e1ea463e8bfc916f1eec781479d82a222c401182ed1cda087c07a834906a623a45d288b7167e3c0c135879c91d31f2c5d18435208a15dc874833b1fdd22de1a987cb174620044db8081161a0db45aa48b1886a2e6c3e58ba30c1a29346fa8b6891070b641fa83330f962e8c21a8b9b12be200434689b519063014422d06f1255054621a86af174e008c42286b50ab6155c93781511b36084c15748458b0a1a0c3e58ba3086a2e6c0cb819b24da39b46378b3f164e2da430686b3161a21144af479da2b644622cac5951c3113b63ce84ec90ff2dec4028af08523044c148860490931d1457846d58daa1faa422c7cb10922e8a282cc7f0a091aae15c819d0ab6009227fc2d120dd13d614e834280f709a4131807b004a13d427f86aa908309a413187cb174605d48398025164e13d427f86ab258514fe2e6888c86871d7c1a186eb0a1a14fc42284ee905710146d5481f9eae2bc240acb8b164e1f2c5d18ad3019e3b0c73a48058f962e8c3a2873b0e822da45cf80c71739200e09c81328fbf1e0433f47d18182449a3e1c5ed15e11c862c887cb17460db46f18f168e3f1f2c5d18333100233a44098a151736147420f470f8f962e8c5788f5706da0b8c7808a7b138610f237cc36d05c6103421f8e1d031a422235ec7cb0e8a2e8a307c113198a18122a4c73f16d10cce3e58ba306662bc41b38ad286671f2c5d183330a8e2c9a199c3330c1e2e745aa81ef0a924912307c33306a61f2c5d18733173e1584593834785c6444c1a38d068ac31f2c5d1854786be2b4a256c9430a7111c66bf928686671f2c5d1884916190cbe0dd8254861f2e6c3e5890917450c167478ad2845f0c1c6c482d117422c9c3e58ba30e821ccc578897b173d07664db8813204632e42e3859705fa0c14117865503b2220c5698a151026408c3e58ba3136e32e42e3869f123e1d544698b55060a0bf44df8cf1191a0c3c2d284470ac10c3e0408b3f0b2e21c42a38af100a23ef4719422f936e204c8118ba71972171c67d8c8d0b2e285471c85a30b4e41742bd85190d3e2b4c48f854708e1070e4db8cfb191a165c117881703864c8c185422f936e33ec2cb81c3061d049e5cf89b719f632e45d382d1045e049c13fc3bf060e09fc759412796aa0ccc1038a150f962e8c5d38813204626d46418c0520e60b444db8cb90b8e26fc67885970e361c5c7448919065e22d444681c315a6049c35c87d0866728543e58ba3174e204c81189b519063014168906f20e626dc65c85c7191a363419986b910ba2e6a199c5970ff6210c3dc867903b222bc8058e391f32146470d8106846f) (q (ReplayFast.packedGroup 6 0x19241d0881887030bb41238859070203c642780f110cd091e41b806b0042161c036824725e22a4420e858b05e50e864e688f905da176c0d784b9074101ae41b807f00d50e96818802080d701ac3ee8d211dae00841d28c0c87430cd49c28b5280d701ac78183a100420e96134826300da43f486b80250aa640fc52183a521790e860358f0300420e8497a82f287432f4c0a283b080d701ac1d083e517a610260a2802087cb348403fc58700fd01ae01085871a4201ac1a6c587105636e428090d70c8e1aac4f2406b8b0e01b401982ed00d60d3432285031dad0d362c390d725f23b5a19ed3f700410cce62a870485db0084175841c852b400c5a4427b945620020caceb10eea1dc40ca855511c907ce163829483b30b8c1a6842b1425070e2de83e509121c1c97241978cfe2a92093cdcd23c901fe03f81128023004446540cf8a2211ba041c2d710d100865aa82ed10aa2e940108eab1742033c58687cb086a2e8c1998127173e065c0ec8801136e020459f89b5180a320c41480830f620d7427f8e891e162c9c1f78a1f07da35140888e6d1b21020e21a8b9b0f9621545d28ba30666049c5cf819703b220044db8cb9019e2c340108eab1da228545d0804300fa01844a1867f01022cfc4df8973136a320c0a880830d1a3b2c0be8b270d9a287c424856682a30d2434588428043033c5868855174a1f2c21a8ba30666049c5cf819703b220044db8081167e26fc4b989b5190632e45cd8a150e9e0cf45d390231da21eec20481f31d660ecc1df87550cfe26940a88ed9045e09ec62482690872210c49588a50a6a33f41f78327038600940d08135033e2fec0104439824e2e7c0cb80cf161a21545d287cb086a2e8c19981d9100226dc0408b3f067a05443c38439173909ee0938b9f02a21e2c13d422f8d1a1edc4184151942a102421a8b9b0f9621545d28ba30666049c5cf819703b220044db8cb9019e2c340408b3f067a408c7688ba703e63acc1df867f076611ac28e81510f761d3c4df8973136a301464180270ede1dc403d8841224e2c9c168906f108624ac29a8cfd07de39440e181a1033e116407a8a590e6107ce21a885508d614740a880cf161a2e943e58ba30666049c5cf819703b220044db8081167e0cf43dd8c35204632e43bc876f045e407c5ce80c71e4e07ca117c0cf161a21545d287cb086a2e8c1998127173e065c0ec8801136e020459f833d20462e9c3dd87790ede26d46418c0508d614740a88771108201ec01388171736102465c8ed10e9e26fc4b98cfb142a1a7c3aa867f1406235c48a8499108624ac29a8cfd07de0ffc72881a1045e067c0ed81d701ea082c6c64499819e2c3442a8ba50f9610d45d18333024e2e7c0cb81d9100226dc0408b3f067a10e68118ba7136a320c1ae84391e1511ae2048127173e065c0678b0d10aa2e943e5843517460ccc0ec8801136e020459f833d0f762e6c65c90231da22e9c4df8973136a30146418a15056a206440e8f930ef20a041d9876f0ee219fc135884300f6449c27f8b268813049c5cf8197019e2c3442a8ba50f9610d45d1833303b220044db8081167e0cf43dd902319722e6c284865110321de4478433d8812452a0cbc19705db21345d3419789320cf40ce8683086a21545d28127173e033c58688290d5e065c59f8081000a276463c8f0e832f10d441486af10aa405419e819b02ea1a0c3e58ba50666049c5cf80cf161a2e6c5d18a15032e2e841a482ed1f2211ac43f4349936e26d465c8c830be220c20cbc499024e2e7c19e819d032e033c3c3926d06921eec82f876f09161bec951871089332e7419e819b033a1a0c3e5843510aa2e940938b9f019e2c345cd8ba3142a1d0439f8af116d2406c5938ad31d1e26d46748c83109a2e9c81186af1062417c0d98ba0867b10d419e86b5024e37c45cf433d824e2e7c24c87cb17460cf43ec90931a12207a24cc435109a1aba235c43517361f2c5d185eb0c1a151c6254439a0be152211bc3730931076621a8b9b0f962e8c30188b116f5070e74b82f307560ea409f82691ca1060641587cf096e1c9a093c12710aa2e92093c7cb17462a0c42687cb024e2dec0e18181136a320c5d181d9046d10961508878869305443c380090902122417985050272388a0f9c70b0fd60b2c0f943058ede3c9c3f541d9974e10d4243800911862e847858e9a83031f2c21a8b9b17460bb43068a4d0bee1ccc5b481811739070e3e58435019e2c345cd8ba3060a213432488132046049c5bd87cb174626dc65c88190ef21ccc5ce8c93046d06e60dc81de824f204c0938a792045049e3e58ba3086a2e6c0678b0d06663e444db864d1972180c3898819103a0efc42681270386076459341c38f962e8c199843517363e4430180cf03862c32067c0cf06910f0e07b88bc83ab0fec85941578502242c49e89990786017c0ac815703aa1e12110c3c705ca0c8c18f837903e907562d3846b0a71033e42680cf17421c4c42a8ba50f962e8c199822103aa20044da8c83164e0bdc21a8ba72046220c59f82e5084a3c2c38f92cd14b910960678ba104422c9c42a8ba5174e1c4c0ea902311062cfc17287cb17460ccc40089b7197210d421287791c7214740a88a5c884b417c3dd80270ee21dbc13586fb0446373c3984221869229a45d3832710aa2e940678ba105ee) (ReplayFast.packedGroup 6 0xe1e02389668707011c53a4371808e355a1a7c047070d0d3602383888553011c57d4293808e2eba143c04716bd0966023862a848f011c5e341b3808e0e0a0d7c04716610676023885e82c3011c5e64145808e2dca097c0470c5904660238b94820b011c31740f1808e2e12077c047162d037e0238adc81b3011c5e040cb808e2ee200dca810816006a062c0471489030e089808f0c0a41fc2dd40ab8e7e2c82054c04704b1024e06187fc807700ec595407b8dc21b8c354406d808e43cc5af40338a4e13742ba4007800e3ebc019919480cf0bcc551401d8ee201ec3b74007804200cc082800702860074179814504d6019c3bb8c17146a3084280882b23ea10a2033c033020a0314003401d80660414003813d01963b6451140078066001c00e88071d02164c28186bf0c89001e0238033020a0bcc00380671d320eac1d78e1704c6365436591e921ae024c0128cc917aa01b405440939b2a06740cc864725660342036c033020a0bcc0338e171b2a1b2c40386e680cf00cc0498b61000e00cc08283c921ca13ec6268a4301de019a003c033020a0bcc00384fb0a021db43b483b1075e465c1f7882b0d560ecc851802500da10540558641008e02ac019810501b2201c06f8a931c91036602387f1179a2c647098b868157011c8d480330fe216346ca80d9179a2c645c38b97268a2ccc055829a81b3201c5b140ab936a329c6028c1a800f00cc08280ab0c8e190c6ca826b0eea001c70b40ab8066041417980ab0ab63c646ca8a430c9247a486b86ab076209a487688e101a20364049c80701262d8a055c263075e0a4c3ba401d806604142818593194a191405580ef003a4be2077c047179a47a486b8bb10c062e1a00ec55b04c647dc14983ad20a20ae400e40cb8066041409e86391dd200cc08280c582863952054c033020a02ac17980c51dd63b640a280a920d20092062c10502e205948e28e1701520092055c033020a140c055802300ce2d82055c13d02861482033c033020a019c06580c50155032e6ca8db90c8a20ac27d850305e64b6a055cb870066041405580cb1056100c2038cc90231032e0238033020a0bcc3f88bcd17fe0eac58c83b31c2502ae01981050a063294078819b1056058400e40678066041406580c500ce02aa062d0d7069a199452d4067808e034c3248033020a1fbc5e68b8701de168c6b08cc9191a20ac4db8bff00cd02ae6ca8033020a03140658649170e00cc0828503194a03c441580ab02c243b40978b9682c309a49178531252d02ae019810501e220ac65280ab076209a4876412f808e2f3417282eb05e62c645998ca506b21a0c5048db7092620f2055c047019636545cb8b87006604143f78bcd01a2140c652868301e220ac1d58bff050e02ac22f8949092626fc0338a0881e300cc05440ef806603660238b87179a2e5c0699067191a26dc9a281050fde3584033830916c2100c5ff4067808e2f3458c8f4f06b23c1c0338b328197365401981050c8a13ec28182f30d9643945b040c585e60342055cd950d0618cc2e7849313de1adc06840a997a246148118d950a02191c2ab93cd1776011c5e68e37243d019e02387ed020a408c0548e5500ce00945e6897b17864f3415440a9808e25ec5e182eb179a025420a806d0286358c5c383ab24da40ac341869b033643b46ca8a4d148e26ec5cb80d91db201d42968529015228247b1835312ba0d3c4c381fb0ede1ea439140a9808e124c47992ba80cf09a4209927e808f216453c8067200602a442b8907109e219c0558b51008e02a4062812f0b5903167b38067109e219c07780c4808f213c43380a9008e2c12062c0a910ae019c8018a97160a091c55a40a9818a02a402a80f10741031607880a905ee031469f40a981e22d6c01080cb1f6a03c442b8067200600cc0548f67271a33841a98371035e18a416c8b5d0f5649dc63440cb81e22a6c0d986251a1a03c40d9938d02c2213c4338a7910ae2a5c03390031016032a0b0c1b30c4a4e3407880672006161421a81af1fba0e1442788471ece04143148021217a1acc302905721ae16ec3c6937d02c2276c47c843916b5058603390031d3a2ab434187a902c243da21cc2d9184e2ba221ac1b306e233821c2cedf1d0a129c1c28c6285db199c01041b3909e0bb465a8a7901e201540d983a189e603c47f341b390ce215c54b80f100ce400c40581b301950df646d841e81973d9c03386291fba032a176c0f106fa3612065d18d019505e618a8178848f02044ec41b395160082065c067200606bc16c8f9f1e6e3e1c5a9406b93b606cc71d40678742008445980ab00ce2d4455e8b0480cf216c42c8067152e091c0358fb505da06bc5a98b5b160a008401980cb1ece2d3c4e98acb13b6236c2ac442b838e292220ec8df04a90f9653c8e8080cf019c42c8b5910b20f949ae8859048e2d6a1f2c3a1106e186442c8c8b16090e864278867048e21640234067906e18640338585090216ec5308c7121a90e063348020848f091c07883810ef20e8441b82ed018e1c2424083e500cf0bcc03343e593d6396c2f3822287430e04035812511650e061768857048e20dc03580210b0e01b469085b3070232d435883a1028a187a1d0c83705da0084036885700d6091c2c388590b660e0465a86b1109e219c4bc80f11f6a2b043948da503f6))) (q (q (ReplayFast.packedGroup 6 0x4e44bc92cb00ea1c9c2a684bc801f1ab40b082870872032c14b8293048e1de406c804700fe003c08c851d279e276c47c81a51b7a097c06f82a903fa0b9419e81ae83fb080c9b441a5a79e276465c89db130a236c3be877f101a319c07784ff1a5a1e4451482410cb6252c0d282a90e9a126c2fa8ced0baa07ec10380f5263206ba0d2c581279e277c4b989db130a27643728c670e7a00b40fe889b19da093c2e1849f125e037a007c0d902c21de42e0800f055202be39e8c930289003e06c86e50716165c4068c670ef217b40778deb05e6003c72980af081211344ed89d9034a2512226c07f101a20c467c868307de19041d5866521c90696372877d0efe203465c899309fe28a43d288dd0b06114422681a4801f03bc3be877f0b2e319c3bc8983197227b427f87691452002c00788cc8ed320344c389dd10621a3435c8cf91306264c372838b0ed2107422887668ed301fc372838b101a319c4c189871972264c4ee883119f21ae4341868d083a1d9c6bc84eb126a18fc030825f09fe03ba20ec29d08391d8e06385948e8f393c28e4297852e0a1a390c29505320b4c3cb80ee8e1f10241d8451b8b1a1ff21bec5150a36146475a8d311cb1097e332838100ea07c494c825f239a3c240474297852e01fc3874297852e06bc16880ef05321de43908d290e1e03c414981610c9a02a41be80de8e4302a406f8297035e10e4065829905a203bc1e3870f0e42199c315930f05cd1c8632480f102c20df653c858d06fa3a02387c2cf0ff90df6168829318ce046428e837d13cd0a5e16784390196215414b836d0e1e192439080a90e8e36fa390c36d1e02199421e470f86da058416787790e421c3c6df87471e02044c778843c8e8f0bdc0b080df0fe20a4c63380f11bc6164408c851d14f23a04928841f12de39c2398c57119350cf61b6833c8e1f0db4149864d01e201fc19ecf01087a12242da8c930ec604ba14bc85502c210e4065829301de0b4c14a82970e421c3c326833c8e4317ac05483831e420312387c29710aa03bc169829514f23a04201816101be1fdc14982470e1e359c19ec33d01e11c3e16982950fea0b3c3f8829318ce25346468e31190626444b789cd1b6a27fc2f883b310620ea4341851d049a16343b384eb0c7d0a5e42a80ef05a60a5453c8e810806058406f87f7059e1fc421c80cb0526091c63387790c921c3c07880a91f2e25346468e31190625bc4e68f931b6a27fc2e383b31452449c1d487fb02ca0a5c340842b0e3f14b4388470f81de0b4c14a82cf0ef2100c332838121ca4b0c03a83a9050a097c78484088dcf038406f46cb8526359c06f46c18d06141218ec31d063e030435fce4d238a10aa35ec095085600da35bc58d18e11ad62a885048d5f1d0c15444398de210e4356c855050d1aae129820711251a961b080de8d431cdc154469b8e6a051234bc63f240e008234acf6b12ae46ac3204689a3b229ac32046778e6a0362276cb9702c228245c343218f523422159c58b100109ce1598272856f0c8427682b68cdb0404432466b85ee0d942c9808115bd17fe10f907c8b3f2d4c14385ff159501ee3f9807a82a715e40a9400385aa000a01ec687007901de4078076870b1fd42cf410b8c2e0e12037c06f0215007651a801c81f316ac07c464580de4c22010c645004118fe31f80208c8319040104669a446008209dc13b004118ce319802089fb13f401046658cca0082333c66d004118e631c8020826f04dc01046358c6a008209ec13d0041050e0a180208c7b18f401046378c6e008227bc4f70041198e33580208cc31a94010465f8d36008232ec6970041191e34a80208c87198c01046318cbe0082317c65d0041140628080208c5b1a8401045038a06008227dc4fb004118ae6ca80208b1b163401044ff9026001c76844bf9026001c40e407b8fea01ea0a9c68702a5000e00184be80d72024035435986b213fa1d3c787074d189601189ea8c3f1fb43564619a60a24fa2c4cf51197d06d61dd81b4890b2024242405b85a6016a208c589082105c6305900e821705c40854609800e3702302cd35019517de3de80f08bb74a040b041cba2d228ca0e1c621039503e619581c2805700ac547407981d63e1201bcdb300f1000600080f8805b00b401b45d186f21f22017c02f135916fe017899e8817102c74644d78b0a135a20cc2e50831068e30b81a28b670db484445ad86f21a222d1cf7302c10bc64568c6682930bc40a442838506036219cc793067112e653c84b8843b0874149440f881e0a1a26fc4df0529164e99482948b174cac0774587a12e05822bacef71d01159e53680ca8ac73be4154445388a63b3a2b0cf070551156e69b8c668ab325e468941c183822c122abc6430041154e2f48551a1da00822a7c6470041152640788348a8f1fac161819c8127024c068409b81364b62298c8010e663d0c995409b813620045ec85628a4f03ac76f81af01de02f654680bd13b1011e02387468613011c1844521808e37b228ec0471449144e0238a4a8a23011c2df4299808e0a62282c047144d13d602389368357011c0d544f3808e144a25cc04714a911d602384748933011c682446b808e1822046c047011910860238420868b011c1a24439808e502a21ac0470cc110a60238cf28827011c8ee43a1808e47aa1c4c04721c1) (ReplayFast.packedGroup 6 0x344c3938fe9013a40d425991088a3f163470c44738c62190c03a4459a31e190221cc65f0cba0092095c6eb02550f961fd87fa86fb04dc2ab435790ba0a1a15ec73d02890a5e9d9863e84b70d5c06f41b988b211ca095c6ed005500b609d80d0801f0a1c42e83e50872032c3bc81b901de003c864837c801f10e414b8247001e03c401681b901de0af406580a90256096c174851c899b2b04384425b85d21de4614825a86fb10e414b8247001e03c40dc80ef01520df2265c6610cd2155a1eed04d27ca04442d9437d81961de43848461057a1d1c727825b823215e46d6825b12990af614987790c9219340b0882707ba0a1a0dcc02d0872091c14b800f025606e414a837d057a15dc261c3cd1dad12c62a786410a4623d224fc2f3004a345c753870e88671a0c33085510d8e25e42af8546879b350c6a2866107d90af61be82bd0d0635142c68ed6857b03c4149825b129a0af436580f086fb03c4406829318ce046428e91690af20df412d894d12da0af472c82410c261b1c7ea883106ba14ec26187511ad50af632682b98d5a058212dc80d190624643a88830837304ac00241a58cce01d2095c439019600b41438779001e03c414b8247037204ac08c851d22d215e4065877919a203bc406829318ce1c24230885502c21934309938f0ea238ea095c3ef0466342c63c8025035e0fd414a825b0e1204ac4e1847b21ca0692095c12b042608cc68580251b2212d40828da084b7317c39684b5047e078c6c8423f8596501a0dcc779019608cc66880ef01e22034149823f0c9a090468581b9004a06bc4258219022227ea120c29318ce046428e8a3e83730a4c32682cb01961de466880ef1a1606e43d487eb1a123d220dcc77f045a20346338e21219e276c1e088ed0482234406f8357062206e4634423f90aa0582119c7c7042e0b0439787eb08a61c22016c02d050d06ee2c686e5101a394c0dd86830aa23a6c16089d9132608c411986670cc6209403a81ed04b607ca119c8270042438c27584550a3e1d9c17987eb049a0ae41d842318c6a1024413902d21c506ee72981bb027a102422a87090d4e14b431f41bb8c82153c333866308aa141c9b180750a96013e163823e805b1de421c80cb005a08c402783cd104e199c3318c3f00e9013e21c80cb052e003c016824701e20364027858d046236f4077822d008e0a4c0b081bb035e0bac20183730696371c4a78111021e15448ec802509fa04f4258863f1bc2117a0ddc6e5101a319c11989d919f21ae476583fb0fa61fec42189351452171c1e080e3139a273c4768f8d128a2254186888f037635e2119c64d0efa1dfc4068c67191a32e44f685c71452090433f888d129608cc67c86b91d960fec4214233840e319c4ed89df130a25cc676874d099a132c26385a70d8e1b3c070868d139508c614382950872032c007802d048e0364372804701e22034149885502c219342f680ef074241041dc89cf0afa15ec62e90cf112a1a3434583f701631f4c27a8935277d00b614380b1052a0aa412380d9008e003c078829708720a4c016832705d6013c0548ddb0dca20343c889450d061a34345899513b6163467c8879053a1cf43b384eb18ae18fc324938e809f046428e9272805b02c406c82a90e7a051421981af052e08c41fd83fd07de080c00780f1048e20341498c67093e03bc42a81610c9a00b402780e307820132027c77d0efe203451482410eaa1fec44288e70d161ae402782bd0f22276c43888d9046500b607086e5101a1df4326804d1fda0f042be857b145200b43fd8dc9196e1ae224fc2951052003c21c80cb0ef20f1c172849f05ce0c8c0f88a6f19c621542158e5f0a8e15c409e8074893f03045ff4433835e04fc1544231855203640d78203008e091c406843281630aa412380d90dca011c00780f1101a0a5c1498c67016206bc1fa8203050e21540b0864d276a433c5fe8c69077a27841188a290d562232058c247052e20a448380d90dca203405889db1d36147409ac58d1b7d02c64a285771b7d003e21c80cb048e1de414386ad02c21dfc3be800f052a02c409a443398d204fe1ad80de826b03640b0829319261c240a28489026a1cf4154413581b2203463385ed0d4e03bc0a680810cfe276467c86b910e502c614a81610526031c5508deb016216dc26b82cb0d4e394c07780e90102276409a81191cc632745f181ae826b394c6858a911e9200943f580790f522ff40d740b18e160a5441480b103d2241a058cdeb15420a540b08829052602c408c851d0a4e241c6f7808f07b23c0434c835301be36ec0d740b19bd61c2409a83ed0cd202c209ac1131bd641348a489068163044c1f6810f01d6025406885b10aa2178a007c6ad02c20a1c21c80cb10520a5c1498779001e031c550870b21ca37ac0588d0b10563d240d28135086604fc1f641358e16079c0e38d1700ea04d41d64433a09a097c09fc095027e10ac1d6425f92f2151c88841a5987e1a9c7298802816337ac1798aa121ca031c1238c67023206940d781fd1b7a135c61f82cb0d4e394c0778e63027203a4035813301a223e41f7840701ea02c431141fd818e2a846f581a521ca1c2c0fe8407080a171431184331cc507f66f582f30e121c2c06381fd206a3b0482641fd81321f142e28728834b439438584030bce189421583ad027e)) (q (ReplayFast.packedGroup 6 0x223c6bc81d7140e06fc18886ef06691e865a88603038220044da8c05136e33ec5828b5916ba1b7c502868d0d161a0c41787b110861e8458f8e190faa1f9c1698857911e075c7cd47a18f4235ea3f7c58d10a6001435b8dbf0fde2cda411c9db19d24b623f7cb1f00da1f1c40047d59c322cda3e3c9b5180a3cdc3d0c0f50a091e7e42983e88f2b214c5ab46eb8cc61baa39ec2f113f1156e2ad8a108d3b2d443018b56860333dc646893b06021c122fdc74115c513e66418c051886320419843e38bf613e41f146959eb62c42102ce2b04b626d46418c05188633945a88b53040a2c7a344cc83236d19f60af86408bb3050c32f86408b2b2d447dd8b5d16b22d4c58f89f31609153630d852d895e134a272c1ef10464eea04ecfe90e4e0274254897689a7163432385e0884b15e44199091107e10921f1c4af134e1a742fd43df8af200621ebc13b0c810f560818b3d122e203c33841038d22040c7f843518f2a1da2176c26b00cd08161028ecd10510a3e3158dbe82c70eac8fa865d27ce155a06bc1f10fa901c6315854c800b0a1c53c8004806f0bac8ad8350800b01c442981c107aa2c145b18037166e0b4c0028163169e01fc24380c70f420f7c64c8a4d07d20ecc40080d70a59058e01b83d502c6139201bc3d50f3200dc6498b4e806f00dc272414987062002041c2d50105022e9a58b12806f0f543cc8deb1e822a8406380710b2a438c17988271cba052461f828b050a393c53980371cc6029c04541638f3237ac7a08aa1018e0bb403f88271aee0a3c0b681630e7a221c3dd86410bb2282c39743d594f22d8c03f82870fde0f5c30b83d505da134c1f1880f20be04b21f5c73316890f8e1f187ef07ae01c442983d507d6276c6748b0516ae3a3c56544a396221ccc82f8b1287d71a0c17688c308f237cc74e43e38fde0f5c17686170b7201c41f143d787aa0f5c4078b3687af01c442981c1149a20041ea89b519060fa43f7805d07ae3a745ac93490ffa03ac28187c687af214c0388f5107d220d441885891d3a0fbc3d48b3716a6241c6e58de520350f5603f8b63050e1fbc03882ed0cfa0f5430b88c30d2a16e21eac8530fde19f403881c1149a0f5440083eb09460bac1eb83ef23010f5e33e82ed00e21e7c87183d7090616f47b88be10d111e7e176879f109f04f41d544a39f76128a425c5451053021c7bf44a390a629341788071038220044da805d190626dc67d87ef0982165c1ae883113a62d745ac86df0f5e2d4c58f82d11cce24ec69688430ffe1604451892710ca128c50381d71dfe03940ac83068cfb0bb441443eb80e22c121eac2ed00e21a0c320813d0f3e0f5487184830cf90f861f583e10ff921263dd8bfb23e1211e5d4873f16d521068668b70907b2c4441bc73f160d20a63c4882721c6209627d8021003b00740a18e54900f20142da47a3827a201421a46959ee220120b6c07f02da058c40285bc8ceb01fc32088050da10f8e7b8864080e301c400983e3090619d41e9807f0b7a1a5c27b90568b572d5c5a98b5b190a20021f1c071002619d41f187ee89a701fc34a85b880e30bb42d58070865711143b2407185da0cac3d18071050e01fc413879f0b7216f43ee847909a63b7c1918805027607840e2872f21bd20160108f6b0c811e8e17688068f3f300c413469580fe1a5c34a85b486570bb419546eda80a2ea2195c32b0b571e24413432b94f20caa296c9b519061622246c4fd0dd90cae429848d00e2209c60180ed025e0caa246c853050e01c41c18585104a209c2d58c030f3e1f747bb848d17f64f441d28801136a320c29685888b57161440285bc87c7004c1e985ab0f4612241f185bc88af183c03a432b8a2216e422b904e81f32f4c82b832280e31e6419592e501f2209c038807306363bca412c35300da0a1c0a38347103f1e5c6c7481595ae204e3998ad89017161408982ab84220aaa404c4f7011d201e413880581da300a401c0ab16551fbe14387d996b21f3e39f8b4e8f9b087c15547cb812e297a39ec0751cba16e40b688268403319c3ff8201124e1c8c39e84a08f93051439a80ca8f8f11e476241158a0218fa011c02305e6100c10f811489e3008c04c84f104dd1f0e3b2875f0f5e13ba3dbcedf21ce023a3bac4fb0ee91bee37d876e8f3b26bc6fb47938a061dba3c7ce37138a3cd4303478d81023c7a3c2c0750cce209a2d8c26323ee20ac31c92968793140441543c58c9e192c1e287a512190a5e2d88747052d05ae0f1821302d50b1616283c904c64d9a3bbc027146a1dbc280850309f620ac01290e500cd1ab63e786ac8ed31da43b741578fa626743fd864d1d6e0a040ab8785155221ac6e6476d8ede30d43b4c4fb00e916c603f8deb0b611d9e6418e031cce210a355c8311b5e1b1a1fec3fb07fa1c5212dc6ab1e62096c07747518aa237fa181ce1f19ee32e449d901f10364c1427f857f00c20c0c490846f0e0904de09b86408e8f451c315470f8a021bb632e863e8dd713ec31f46cb8c9218fa356c5010edd1aae79881ae8c6b20ac1d54625893a21822fac8691281179e2c685e08bcb49948be834a8b8b394c2c885e51d16043a2e1c2b70c2a3f240a088630bc23ee425d856d0db516c6729854d881219022a5c65f0aae04dc7728668859b25e46898fe9004a15b416687ea8a5b1a0c31f452792f2) (ReplayFast.packedGroup 6 0x364c07580450696105459b4633960a18cc5a8463794ca3bda319c413038220044db8cb916b232342fb801715962d4c5ae8bf90af21b7c2f745f7800a2d822f7c0070b3a05c416a82d7005d001e0028006899b13346a387088b3b182c070859c8bcf1cdc3a180d914ce05122dfcb93165e1a1c00c45b1965e257c5a345ab8d0e282414d8493136a369c39341ff83fe2caa002c85500090bd616880e1191a33ec17a830b140e09f4380888d265a19e2130c261162904a607082d1128e1fe47f68c9119e221f4325864f0b4a0c440ee8899005203dc0944527929a2554602887d1bf60c440fd85268b130dcc74a452783a608fa272c1231bf5115609e92968847120409d43e98cc236a202fcf930d8e1b2429d805f10d50f4e1b28a70876f10342f243518b621404322431d886250aa142c1b9074909861b28ada84632b3c1b28b08844b1a0c2f3420595ce1d1459c41ff949a45b44af41c78b1a154408a40198af2320c7658018822b04543208143004906fe92382248377257c34187c6834b163431f8641132e47b20cfc801136a0174602895f23be355459e410b82160e720c1cea305e504d6681856081af2c441b28ad680f32c242bc8b0a800b29e4002403785ca0d3c18e4027950a2e02009d27b092a16fa002c03710a60014009813501ae060c01389070349009e0cf851b01ae1e2472993971f6e1c2431589c3275607b423d86a70a02199c09d8827004e37e403c86b0834b00dc09a80d7166d067e06b878901d6140c9d58fb6826b0a1c0028037002604d40c1878910a6070459b89071ca64e5c7db87090c56270c0f6847b0d4e04ec013868316c62c7c34e895e82cf106c119898c8027004c1434135806e1e2409a80370f1200748718e170c56059c0cf919719cd067e87183ad04c61e120b3c789003a438c013854f04c6140c4ad4013806e214c00980d716b22cdc9a487890f7625ec3b7890709f636fc31b92e481af1e2400e80d7026b198c27d8825214e18aa06bc1ff05d6438c70b83ab075e18ac20a8263004a01d428086670749009e37581a50c81004e01b8853000a004c93e916920be1a8c4298037000a004c93e916920be17da009c037076e363c00288530026070440089b500ba301464180370e9e1c4c0138b510c52035c74e82050d06163458f87c7166d035e3a79021101e2c745a180cd0e7e2cf482f8b38804f00dc3c487bb0ede13ec3c9801d004e28d43b682f321c60eac673866700e1004e6c780370f12214c3dd86ad208e1e4c3b884fb1dbe004c97286670c6618e41a8876d04c20a1412e84230646009491a8167033d00de01b82868073192c01c403790a60014054803716b903362bc86871a1e040c41c8a090fe23f3c7668757105100de06680370dde06fc3f987991e821c243cf81d308c2070440089b7191a33ec2d08649104e0ecc8128b04819b2d8c06b8135006e1b943f681bf0376070440089b519063a743418b5b0b1a1e64384851b1a16255c06641bb8dca1e6466887a116b5035e0df87990dde00dc3f980d6826b2d8c01b86ef037e1e643848461026a4b6431487f50fe61fb43cc8853136e26d46468905190616846218e9d0c921d64923882707660e5209ac7f30f32035e06b81c1100226dc6468cfb160a1fcc3cc8f410e12074c23090251b46168206bc2e507a634a45ed86490cce198c06b8d60806f00dc5b140d781ae01d201bc1bb10a600dc0e38135038220044da8c830a3e162434182310653241c7fc42318b1a06fc3cc851b01d61c2423f84550d4e199c31f41c78b1a146c1f680eb0cc2044465e403783761bbc0df8853006e071c0e085aa838f06fc37781bb006e2d6c39c8b4f09ca17ba01bc7991e821e7c0e08801136a3f343848e190c56087c0f381c71b321ca42938e61006d06ee0dd8b6283931cec57241bb90a61bbc0e4823116b61eac0dd8823188506ee3d581bf0f3206ec2f74231901a0fa458f8b5316b632fc2bc882113b6276449d832910ed072640686ef037e1e647a087090faa070440089b519061f9c2c6851b1a1607244ab80cd0d0619842a8883b1d3a25e48498231254503367a081c90f3218fc2a786670cc6033435384cc8fcf203458f8b53107e2c123eac7990e12118466887a110a63f7440089b5190620341f48e9d16a629fc69447a185d2146a3cfc1e9051d1bbe0028b50837f06fc14346b78e8605120dfc1bf16c514de1bd93db173106fe0df8d8e868f2eb474d8baa837f214c0028b5116ae2d6430186b7037e1d04400834715d106fe35b832716b22d7436f8fbb10a62d5c0028b51140a06fc4db89b5137e320c4b9852f10621ea43d7844316a61bbc09a890704321cfc8a08b4e8887320c1ae805d191a180c2bc90911f863d8c49d8f1d108621e417082df0e7e14dc221853b02361b3235bcb5910a62d5c0028b510c0606fc96c8b1f16ba1b7c7dd885316ae00145a88a05136e26d467d8c8310620d7474e8ecb0f5e0f7c4218b530d6e070458282d110ae24ea3cac5ff0c551bbe2c687d4868f0d4c1a381c0837f06fc6c74169916a05a20dfc79f0b1a1e54346868b0d0e1a0c4298005140a2d447dd8b5d16b2180c36f87ef03822c1440089b7136a264c6418c050f4238840df8b1f1c321f543f388730af6223c49993be837f264c67d86df07f60b443dc87d3108624ec45789350af6))))) (q (q (q (ReplayFast.packedGroup 6 0x2db42528d410e722ed2017c01d0382096c0068837094a35048ae401d800a001c03d800d24fa00bc50e8bbb22d62ea45888b6d1002118c4db89b5137e2d645a18c8d19723bec6418c0512e6295c40e88190e9e29e41d983bf0ef2280c5de84671b9a0ad47c985a7003a0384893886b06b22caa017c00d0f9e4574003807b001a49f440089b7197220dc0178081108e1cfc3268b3914ae0f1440c402f800a00341644017800a001c5d88bd119063b2c516917b07be2e5a006c00d0382096c00b8b0916fe129475f8896802f003406b800d00f6005c0e0825b094a0d9475f88128057001c32682fb05f2254c6ba40178d2a29e458d825b0056005c17581171e0900ae12d8be50269005e0028b0f0c062c6432689f90382096c04f8b0b083e236c3a08fc315c603d4894400d80f602a40068b7f16a200145c38b0901922002006c005000e01ec251800d143a2eec8b58ba908c63e443018b43136e26d44df8c8d19723bec641897316b2207452b881907660efc3a78a790ef2280c5de900b0a32373415a8f93171e169c00e905f01c2449c5da886b03aa2caa006c07b015229e40069349000e01ec0068801136e32e4251802b22ce04940038801136e323482f855b1972171c00b89b5073206f4188402b800a2d84006c07b09461304006802b0c062a1a015ca79000a001c40089b7136a26fc6468cb919f6320c4b9834b002e171c0158c730e662eac9198bc50c4e4c1415a8f9320ba065c07089cb0d9d00ae0038005100226dc65c85c7002e32343fb82d505ae00bc39992330b41003603d80a914f2001c002807b094620044db8c8d197233ec1808c7300ae00340718081002e00ac49d842720be2f9452b928f1f8e4d042cc815a80571fcc371802a884f00140038cb920ee49745cc8b3d1c72295c1e2c77900331eec3bb400d800a001c180805700f620044db8cfb18e626fc4b989b5180a320c38984a309822f445d8800d20be12bc5f2942517ce2b7c5998427127641ac1ac80fb03ae077444781bb10860f147c9400d800a001c5d88bd1100226d402e8c83136e45ec8f38b9700ca13b41ae901d127600647019091089e0004006405780f614b2015c6e100ae00ac37a830a8603001c03d8801136e32e464684a30fea1fdc16982d105aa0b5c2968587002e171c01785a106024a3c0de81248b0f00145a58a1f166514b6002852d20be3bdc2c38741024a189c579452d800a20042c387410aea2bcc01e8aee8947001453c8b19161e2c6c3138f91000a2c6453c8b1b024a00f42518b0a80f701ec1ab40e3800e0f0432b80e300991056324815e87c71de41d9801d224d0e1609e8ed9003901ee03d8d3c82bf1634323861b0ae61b6c320885d02bd01ee03d873310ba2d6a1a5c005243d0cbe0038801136a0174641909103f10c465a9800700ba301464185792016380c848867f10860d6458f41bd8f761c9c7b284a9043e03ac31587fc8303191c2c685e282e300142c3407b94f201ea0adc00705a232e467d89f712760124503857b02b501ee1ab807b037a096c0b8818116fe0c4482f89b886232dfc3a08aed06220f8c2354311800a2e1c0928b7f0e822bb44a88b3b01e62d420c0c00502e206f403d83110f760cbc5dd8ad727d241ac5ac83b91686060461a8f0308e6191c2c6863f0a0601c2197c07b0622417c2358171037a0cbc1c2800701c2096c39e8801136e323465c8cfb203e171c503858d0ffa0b3c6e486f50b3a15f444688990cf219542d3432f800a417c1644311800a001c0b881bd04b60d2c50e8bbb176e2ef456b8b2b024a182c40089510e9226dc4da83bf078232e467d89931906301452b8049062241cc1ac87550cf223fc4718831065e0d0a1a5c171037a01ec1a5834d8bd614b4235434b800e096c1a581250e7a20043a489b7077e0f0465c8a570caa191c2c6867914820d341c2434b800e0014599942515be0b442ce85770c8e2904164417180f605c42a68b06837b01ec1bb846b037a0d2c4dc8b7e86970ddc1a5897b07210d2e00283770c6e0d2c5dd8ad7024a0d944a8851f16850d2e16e834b070b1cfc566434b800e04941b28d650e9226dc4df83bf078232e467888410092295c362834d0cf10b7600282c8837b01ec1bb883c82e31cfc588407b86ae00141a5825b08260b6c03d8b7f170e20045a880c9936e020459d80f3019101ee00282db0696096c209807b143a2eec0de8bbc80f71c4c1a5817100f612e477a407b800e0b6c1a5825b08263fec39e8801136e26d465c8cfb180a01742e3901f00f6217458f82d106222d4c37a907680f7001c5688ac72016040c03d883e85b721745824171800a096c209817105b62dfc5c18b870ef61d045768951167603cc2ca42db800e096c20982dd070a2ef45e5837b15c22cd436f82da870b001c092825b0e921cf440083bf078226dc65c8a570caa19e41c281bd95ae2e3c595857901fe06f21c2c007069a2b6c56889f3158d0d3640089b719f632340708a07111a16941c285ee85bb00140038b331776509456f91e705b70b442ce4171800a001c12d8413163227e45888f59162a2c6c5848ac5161601e4580812501fe402c0b88749100241dc74889b705b20b7416d899312721cfc13c8a990ec90d2e42e82870c662c1420981c1100226dc4bd85f701020d341c887bb0e4e3d947f484a9043e) (q (ReplayFast.packedGroup 6 0x943bc91050249063e317807f0cfa1b6a0c1c6210ae63804317821901d6156432f818f0db5054e05585f6829325ec31085731c0201fc31785d912f238342048806822f02ac5ac80ab281103263dd87710ae61fac1568ea8815700140038057001a03240558a1d17760b2c0188b2b10ba2ea408b8a6716da027c3068749100225441df83c1136e26d45a18cb91906301471c8ecb06b2192432881530cfe05445db4117800a001c42e8ba900622cac5dd8a1d0e262e3c8b68a4d03fe2bf4400819f136e26d44df8ce90e9232e46418c0500ba105c4b9806b1cd20efc71c8d0f06b220a432883fd0a8a1a12055c0c900ae069c42e800d0596045c533809f108e0524003800d14ce00c44db89b5197233ec6418c05203e38e498284ff0c9202ac1688ecb06b231cc33f81510e7e0dfc0a98b70822f001c018885d001a01fc52688010e7a26dc4da89bf197202046418c0500ba25cc80f819f1c72206c32483c1032e4c1433c867f030602ac76583590e2a1fec0a8868b19ca20c41f785450d0a2cf45c980190f163b641d2813d022d060e0038a4d100226dc65c8081033e206c1e080310e7a19fc33c83b3137e25cc67889b500ba3014641822d098200a40de8ecb06b21c543fd81510d16339441883ef0f5215143428b3d1726006476c8183109d06f6003823d158e20d41ae89651149065e003885d149a20044db8cb90102067c40d8e39203e26d46028c83132633dc018873d001a165c5948b8d039a41cc286851700622ca41688ad5185603fc0cb83351eea2eb20cfc007149a20044da8c83006200bc5a08b3d248e38ac58e8e3b033e343a0d3c0050192217400681a714ce0b220d3c007000a00c4526917b100226d46418c0500ba20c43d48005172e2ccc56f85db039e3bfa0cbc0070dbe311c38287650f5e05860eb841c8193001400680570b2e03245dd8af510ba241c5a1802f07221d145338005000e2ea45dd8a1d171e45b45268afd10021d244db89b5137e0efc1e08cb919f6320c02e89731c720d7432881610cf21e9432d8581114e1734072892f19fa151408d85d482c3001c02e8c832122336c44040c981920034533839082a700640e3878b1db2101413484548193217448380570e2600342cb817101921cfc0038a4d100226dc65c881b1c72057480f89bf12e626d402e8c8319ee1d044fa8aef15e6054c98286791246056c38287f30dc242720adc00703ae1bd417e865b1275054e0ae8517039a1a7c343891f092a033a064c779024a1eec3bb93c6813f1de43c7812480cf019c012405780ae2c6c582800516022c4458c873f160e2b14064809f1c722734674880102ee162c2a68b0a813f00140038b07158a2c64389885d161e162c328865310021d244db89b519ee264c641805d1d96054c3a7905f1616027c77f8afd06ba212a0a9c007162227e40068597162a3d640a988ff123619e413e827906561c120a9c00717fa1d7c13c89388193032442e89b50565045e3b59296819300140038c0519062c045888b190e261de4092877b0f761ddc5818e2b07ea19c4422407b84d2071a02bcb05162217ec018cebf1a8100be3bc8019024900760039074801b00bc53c800d019600c406c869b0062003406c807b1d02007412d8327052603c407780cb0152045c00280070b82130406580d90dba3a0412d835302c2193407780df06c20aa416580c91fda163402b8005000e15ec2be80df0dba05843268c670102016c4b7898313b2074c0eb8db51f26090c44784f503f624943da812989421c8a08bc005000e1b740b082930c9a319c28e81190af222e44be9041106a0d7443c843b212100c600e825b001a032c071801d04b600340778ebf0d4a0aa200ec01d005f0034143401d94f2003400e8145019619dc002807b001a3a0414980f1003a0514300834502c2193407780cb01c606bc1688117005e04a42bb8005000e3a040a2816101e20a4c32680cb01be041407080311c62149c4e682951092295a094c005000e032c0b085a1271e38c41b889cd1c1a2fec1d085911dad00be002800702c20a4c3268119005e15e43ce4117828a1abc06540e3828a3504357401d801a01ec07880a914f2007406c84c101de032c39b8117035e037c002800702c20b440718e8101961b74149864d18ce0384094804d0afa15ec1df82f511ee25bc4ec80fb1f2622d419883fb09ea22246478a06822f032c0778293003a036439b82a90192037c002800702c20a4c32680e1009a0ecc1dc829501af100c2389126819300140b0864d01de1fdc169829501923e5c06f40c9800e38c44e68a57103a0f8c40c40579c320a5200eca79000a001c38984c102c20a4c32680ef0196319c00e82a91d7e06bc16880df01c200bc82f800f09e6295c70a89cd0e9615f42bd88ed1312281c430402f800a0584149864d0a3a309408c401d800a001c0b082930c9a032c0ed801d035e0b440718c4f077e00bc82f8a57139a23b411480de805f001400382d11d020584149864d18ce147408c857902a626bc37b8f1d12de27641fe8834803b00140038e8109820584149864d0196319c0de800f09e6295c4e689c713a225fc71888ed190625cc382846508da001c326801d0616166c70a401d800e1fdc0418d6726a223144a081a70a71003600e8b7f001a26e200ec00d003a070412d802f1622) (ReplayFast.packedGroup 6 0x1b7407782b918ce0a5421082d3152a03544e688ed07c6316c0e981d70d4606bc1b98243042a17042cb80110aa2110434e46a3810223dc3c6871b1bf51a769869205081916fe15c808113b2152405e83ef261a06ba014c2b918ce00a40838294847f0bac719840b22f900a63c08783010200a44ec820b0cb63b2443788430f6a0caa02bc5c10b2e299c0088057047d076e2c281d303b60aa4533823f042e084c2a886410c7e01c40a1928c813f0b2c04f4007800e16fa2d5c0070b55017e003805e8887001c2214169800e05a2181c0070ecd097e0038302800b001412f468f800e1aaa058c007016109060038240884b001c2124433800a10ca335c0050cd5151e00285468b4700142d14359800e0d621a4c007069114ee003853a82ff001c0bf42b5800e0ad2184c00506111a1600389d48687001c1a14513800a144a340c007147519f60038dde8cef001c52b4447800e111a1cfc007073d010600380408a1f001c2874671800a1a3a333c00720dd198e0039072806b001c01a465b800e1ae2327c0072121192e0028fc68c8b001c6274639800e380a304c0050c110d76003835c8c6f00148f34633800a349a309c0071a5918460028cb28173001c05c4605800a50922fdc007107d0136003804c87e3001c1f845ef800e4f0a2edc00718d1173600293568b8f001c928459d800e4b322cdc005268116660038e1e8b2b001c6bc4583800e171a2b3c0051c111566002917a8a8b001492e4531800a4932214c005085114b600292008a4f001491941cb800a072a28bc00724ad1436003892a89eb001c45e4065800a0192276c0071c29135600390768947001c817449d800e27da24ac0070ce105f6003817c88e3001c80f4467800e1d2222ac0052071113e0038f8c8877001c4be4427800e339220bc00719610ffe0038f9287fb001c30943e3800e25121efc00712310f26003893a878b001c74e43c3800e39a21cdc0071d950e560038e66870f001c687437f800e347a1b8c00514590d2e00388308657001c4194311800e1d92180c00517910bf60038834833b00140ce42fb800a2cca17ac00517850b260028b74858300145cb42b3800a1a02156c00707350a96003839484ff00143d3427d800a2eea13dc00710310956003875e845f001c3ae4229800e206a10cc0051695041e2c281a7070a20ac316810684171e0c3ef4029800e0ee4169865301ba0132001ca7900062d6442e802881cb01fc1c281a707920082014c00316b20014003800317522eec5de8029162200340728a4d22da2e3c4008afd136e26d48c1808119062d0c41a92cd07de07fe08981a7839a0e1487292970756098c17980750a060e0401040e5800a001c0018bbd177600a45da8ba9001a159c40089b519061ae458889b701022d0c6028ad70e7616142e08a1d034e03940e787f30fea1c5c59580fb07860cd20d3c005000e2ef45dd8bb5136a320c35c89b7197213fc4c98a1d26de2edc52b8125106220cc021807d0d1a0a9444040e5800a001c0018ba9177600a45da8b11001a165c65c8cfb01022d0c0e68385039e439459593e91276181413f8005000e2eec27f89b5137e320c60289730d72075433888430f72220445188cf1fb219440ef8e391a5602d407285830c2211046e682f30236069c1d541cf839a0e14961400394f200a49a4873300050736332878b1049054e341854e82930e141d591c510561544083c5010a9d000e0a4815300522f140e7802902a6000c4ed8ce90a61000e003800d0b2e00a40a98b13000607348ae861721be02045a287f7020e0d740a88b2d20de301c298415186e6100c11284a70cf5041e003800d0b2e00a40a98b130006170465c901f14422eac98284ff0f4a073467d8fd901021d0433c893111ba19fc4d088d51326082c12a8151045e041c2984151800e1fcc3bd876508a21f0a083c007137e25cc4da8c05168a288433f891111561e943fb815112562ae45df83ef07fe0e1419a80bb020e160c308844119fa0bcc08d83ab0766328a0e6c00d0b2e00a40a98b1300062eac0e681cf936e14c20e6c00722ba185c86f85c1144232e467d8081260a13fc80f8b450d3e073449d86f30dea2064185864901a631120e6ca2105a2020c596844106e6100c33d4003800e28845d59179149a2e4440089b7136a26fc6748cf7197233ec64189731cd24c1480f835d0d3e19e448f81cd0fe61fdc2bf865b03ae000c183873f125e11bc7c988170e090736003805d1906424495241bd8aa2153a0d3c3ef1af5060e24e808282a71ccc42e802916b505260028029243d045e0fd823e805329e401440ab967a287c592402981562ef401489a280af07ec05d8d8c8053001400380ab02922ecc5188bbd17a2015c00684c1022e08b425c8a6514ce09ec0928bcb166a2e641c389b7136a26fc4a887490dbe0b4465c8c0519e20efc1e08d2d127638f42c08651005219e45708dd3121e21840ad896508020a8414e889a829302ac5de89a3000a001c0558bd10a9a2e6408b84b910ba05240928ae124aa419208bcef7015702ac5ac8005022e02ac0a981830339067e40089b701022cda0c1c18302921f3a0cbc72b07490526006807f0c5e17644bc86210ae6063c32e8025042e0b044d381490366092426a86d08307003492a87cf0c4215cc0c18629031e1a0c32f865d2732))) (q (ReplayFast.packedGroup 6 0x45e27f8043022d05464db89b51972320c27f8150843b0b2c06c829305720a5404089d9043a04640ffd3cf1c76091c3d481fe843b0a5415c808113b23b2406c865b07721c842cb85c1020e091c00780470dca33e454a878d07de0fdc4e681af01be1f4c47683e3261a403422088ca820f16143c380091ca637ac24485bf0d4e1a0c1c083d68007000c0ce40e58d060ac2001c003072e000c4838107043a02cc0008ff901ca293440089b51cfe320c39d8af9279e2bba072c78700fe03940e68351070201d210ec0010006241c7fc821b890e01fc6908f4c820f000c4cd8003072e000c483810703cf0bd40e4c73b1fb5041e00082a7043a00047fc8107054e29dc12b89b7136a09240f38cb919060bc43bc84ff04de119c13d865b03920efc328839b03aa02920f3c0011ff2041c10d81e684df13fc5df8b2d02a301f402181510cf1079e00085850e121c2c6f58489034e275c8728075075e079c20442579002092630690010ac5000e001819c83bb1e1c0ee821b9bd60bca04ec2f50ab23a6c180400380020b2c0018b1b1f022c3c04e8b0b15fa1ea479d81ff8f0e324c182409d80062c4c04e934a839f2c045898f81160638ac8f183f51bf63cdc3a78d3b0082081c12b409d813a00020aac2a72695000e000800312c60bd40e78559149a20044da8c831d360c043c38c9302a9073e00182f5000202740aac739059101ae3c3830480070004001806b02aa122424082f303ba073c692807f034d07763c387fd1ca6044a0d3c13d034d073e17990e50596394c20483af238a0eac993831d04dd069e1c0880482ab00040018155034e2cd40e2c383100226dc67d87090e1a34940e983811a56034c28841a782aa0004001806b02b60e0c40089b5190626dc67d8cb900021c24386877903a609ec324851101a63dc4695830b165a2cbc16787ab0899056e16587870012394c6f5848904560bcc87286a702720eac02a843104910556000809d149a20044db8cfb1c1e121c649870d0ffa34940e982cf07020c2c069835480d701ac9648081136e200410e860d16ee2dbc3518b20822f01f433c406b890e002404e8a4d05e220044db8ce901022d045a68b1d168e01ac59e409d925a086c025cd250096199403a40038002000c04e80b59926270c692813d2585027604e8a7708060dcc1658055025e092408f888b038a10ac08980b50912120487286a702720eb205aca6127b902763c380091ca637ac24486a702724b0a001c00305a60ee404089b7100217ac52685850706055438180d30c920132001cb4516822d3439c8b39090e00249698afd054e2cf2000c00100060d5a014c6150b0a18bc32384d30c7e057c4cb401188063762000ca7900060a1c001801102321474740829301de032c15c8c67001a165c0008117052a073c05a824709e600a44ed89d912fe23b446d8cb91326144c238930509fe0ecc03087a50cf22484453815b0e0a02740d782d10792184c185931708de17e42638efe813b032c00685970062100c17582a907521d0c1268445062100a6001800d05720a4c74080110a3a04640778001022e0a540e780b509e6091c0658c670b2e14bc1ae834b0f521ebc01489cd139e25fc4768895013a06bc168839507c6076c3ff87d3010e15fc2c088a1126a238c43481d7140e1c14183850b077e0f04188931720521f8a04ec29501960c9c0188879055205d43a18023013a0512014ce810a3a0d2c00682b90526046408b829501de073c05a824718ce17c403f83951c3206ba000c1190a3a3a0414980cb0572319c2cb80d90dba1cd4000800f048e011c9e78de713b62764328865312fe32e44c9851308e2311c33c806102b6248466b400180020a5436e81190a3a3a0414982b918ce165c05a87830f021bfc01489db13b223b447c8cb909fe1e9445381dd035e0b441e4830b0aee4c5c9c581a683bb015c14a40018232147474082930572319c169808112b2276432d82fd06ba0d2c30c871901be03144e685d507e223b400081d718b5073e01782b8822f3a0407782b9017a241c01881ae816b02d471c864901c902d64e38c8300530bf41f7802880af01fc0e740298b3a07fa008c0030196003400885e705510046001800d0196004406c82931d0200a408b8295020e13cc12380ef006206bc533814505a20ae463380b5139a271c4e8897f11da23e41f18c83092a015c1f281dd077e410a1f2c2b91d8e037a0eec1610cf21a2c0ed40578ca211a42b28705113a074c0eb845100ad076e47f87fb07f60caa0b0c52f06960fbc3d488ff17f6383433c82f30812142471140b585a2170415c8c670b2e11c49828e3d09fe192433c81db02a2276c4ec897f11da0f8c382830b016a111c4664151873617c41a5832b0d160f9208bc00301de032c15c800d010223dc54a89cd11da316c51b81d3055200c40d78dfb14ce045a014c0cb0572003c82f85e7013e0aa2008ce81052603bc15c85970e261b7439a8737028a0aa430b8029001e091c0238011071605444e689cf138e25fc44a8c830bde311c32d8e9b19f23154346870503ba05820a8c38b028a170415c8c6708e24c1427f875500c219fc471892902a2276c4ec8985132617bc623902919da14f422584a082a3196c74d8cf90d1a054442183fb035d00a606f80ef0052041c008c0df0e6e0aa41658735028a) (q (ReplayFast.packedGroup 6 0x4f42b3844f00ea1424277409d85960a4c15c864d01b2319c3788787002606bc168809d0232147412083fd0696019e1f787a900cd02763c3858d010a0ecc8728645104a074c38f40858b1a0e140208e170c5a1544115882b0f820aea009c78705260ae43268c670de2045c08c851d0af201ec4ed89df07fa38c446d897305aa0b5c6fb80390025013614982b90c9a03640778001052a0e8416983b901020dd44e689cf009a27640e9889501b63b2432d86c3048e011c3728cf9089e0fdc058400b80060004378800b178a2e244b18bb3146218cc58d849708c63e445a689b7136a26fc5b18c8d1972264c77d8c0512e6182425f8281076606dc01a8bcb0dca28a44f6890f126222342bd80d7166a081c1988d8d030a100404287ad049e165201ac74f1406145428c86c70b421a0c2bb80408017002c5ab8003001600d40548b510bee020e40080010de2189c58289b71972193425f8281136a320c4df897307fe0ad46468cc113260e2c77d81b716b6020c5ae91b70dca1eac0844083936e32343a78a030a323e3c2d3403596ae02a440089b719722c1401a85f70c9a145a01acf7d01022cea005c0030002002c1c580f3006a45a440089b7137a26d46468cb9130e320c02e855b013a2eac5878449171a1d842c1900b0c7202e459480cd0b922eb4372807d13da109434f93a7010503363c3807a817320044da805d1906193c4db8cb90b0633ec0ea85fb0c3e07e203dc40300f50276001803522d220044da8c83001603cc1c582cb00021bc409880b9013a00f40438b0a817345a440089b7191a156c4df8973136a01746028c8319721d3c3c3815305ea0b042ac806505f603341ae832d0171054e1c2864d097e1a3c1d986831c2e18ac02041318006002c079803522d220044db8c8d0ab626fc4b989b5190632e40008403026202743268627007a12fc1408b0b17222e4c1d983c100864a1c0308739034212b2098c403136a320c3c3807b80ce0e143d492c324da0d2c27d862b02a500d6001803513b633a40ad40358016000c079807b006a2eb42e48a1908922c3c5d583471d1206240548801136e26f44df8cb9130e33c42c1804900fa1e9433c88c7035204c459482d103aa27b44488169911a081c67641319c662b5461d90be806b03cc03d8449161e2eac0008787015220044da8c83180a045c59481d50cc617042c68385006a0fbc03387c10aa2071c098804080cf0e1493687710ede1db43c982690a020f2c03341178f0e0b14201823f01ae4c341878e4509e2439203dc5c1059600043788603100226dc4de89b5130e320c602811706e23e0417a865b00f60c043728e9b19f21a341f7815905f60b44333816907921f4c676857b12521ce425041598b1a08fc06b930d085a439203dc9bf12e626d464186030f0e16341c2807b0d06010432081318a9e148c872407b86961a3c3d4864900f61dc208bc9bf12e626d464189bd130e26dc65c8c8d0c0617041c582cb1d6e1934660858d0ef20ad425f83ff0d1e0ecc14086830082035c0438b1516022c4c3728cf9008607540b489390fa633b40ac89290e72278c2d34087936e32e475b864d097e0a0430189b5190626fc4b983ff056a323466089931df606dc13780870dca1eac67c810993da054408b88790af624c414e8594810f180c660864d14062cbc28c8dcd03aa169c070886a80830e142a785030a020bcc31a400b800601040059169100201440438b091f0202ee01e8b0a810f45a440089b500ba320c169821b05ea0b042ac8f7d1ec60d2c38e84d480a32cec10c803d16790106587844904362d02005c00300021bc4020800b13f22c247c08b1316062c547c8864d0c06189c4db89b519d2107c242877d1972320c3458aa910de33e2005c05104360bd41808f7d0c0620044db89b5137e33ec6418cf10cb63b246698cf9010e1ee43ff852d0e72234c457888500160b22028cb3b0a62086426f8a01168a2d1c7c882b50dca26dc4de89b50692323465c898719061a2c08b925b19f2248c3fd81b70e720a840c583c88083000400186f10e9e1e1c02089f916123e045898b030b163e443268627136e26d44df82b5191a32e44828c83180a25cc554925b0cb6334c1d983bb010e1ee450188e3117e14646e681cf0b4206843fb857d250e04c41f7840d055a0934722404180021e1c16586f101760b4c10d82f51efa180c40089b7136a26fc67d890519063014678858d0cb63b2466980870f721ffc46988bf115e2214020800b060a1efc3e08e550aa20444a0d85e8801708b426080510015010617d852d1e6e2ff451e804080170b4c2e0822d064e3d4c83583d31b920ed4084800b03bd086e04089b702b702a440040bb80022cec29884df1f2200244db8461191a169c0708ac88007000c00080ef0176241c14a82a901b2086c15e40af8f0e02ba05dc287045a03641498e8118ce0ae4378821d071602ec08c81dd048e003c02393cf0dca276c4ec89851972264c27f804300fa045c12a867f11ba262c8148ced09361d3205dc21d071603641498c670572165c2e082a714ee06bc0ad82d1048e003c02386e50492276c4ec88f907c632e44c984ff008601f408b8255045e018446e84512052232c05d833484931b94168865b073633e40ed83fb0f72045c4e689cf11da0f8c44a8fd904aa107413b83bf060d) (ReplayFast.packedGroup 6 0x433c35384288053000c4d8800306ae00a4005800310ba17dc582806b966e02044db83a28053008c2fb806b0116002c01185f700d64b2404089b7005101ae0118b0500d6000c30d858d0c8e057c26985e30c62190c0dc8e070a9d01ae011800b00d6020c5ad873b15da43fc56140838046002c035800100061634041808516b61a8c58f40858ae61e1c882861b0b8a050472a83e081072cec87f8ac880d7000c4db8cb9082a4962014c46b1001002e01182870006000415b91c30046000c000800b056e00a45ad80358e761ce457540298c5e01fc15b802908ea20044da8c8303ba00d4692813d01ca190201ac62f1ca637ac20486748017008c001803500020adc23a8801160a002c2fb40358046000c3178001056e01fc32385c30c5e185432381a480472174001400b936e0204964400380460a1c01182b90526002c078864d1d0203bc0008003006a241c14a8051012a003c08c91690a3a3adc2bc8e3f139a271c4e88e3111b6320c4b98df71ad2193c1ae84c500bd00d615c829301e219340778c6700021bc4035800f1d6e27344e88e3112e600d450f806f035e04648b482d10b3238fc0a58eb4806b03bc15c86e70841002e01182870002008c74080030016241c03380870529002e03f8001018e2a8407782b905961a9c6a0800b070206bc01a851d017a1e8c14a4065807a2d4a026cfad15fd008e011819c806b000455086a7070201fc01a402380462ecc50c8449161e0004001804d01522df440089b7136a32e40408c83180a01742c18b4100ca014404a8bad171a1d8403e864f03f20d6404e8b2880cb11240548801136e02045a08b7d1972160c4da8c05190628640358a1f175a01bc594807d171a1d841ac832e809b008c5d98003000201344838067010e2d02026c07f0002031c5508a1908922c3c16586a71a82002c0a6838307022ca45d68801136e26d465c80811906301403e8b410cc604f43d186410d060582011c0231f02258c1b88001000601347be80a9100226dc4da8c8300ba020c483821900a2025418082c10ab218dc0328639070e0d7432787ff10f20b4434281010c2621a2041c0a9100226d402e8c05190626dc7be896306e20b2c03583010106161c10c835905a201bc160863700ca184c18186850cd901be548855100dd020e7be80830b560b02041c58d0376020c17d404d8046258c0018001018e0b243068801136a320c026890700ce021c10c404d80fe00040638aa105961a9c6a0800b07020bec01a82c1193a1e8c10c40359a162a442a881370049008e0008003009a00d40288085015220044db8cb9012a008c5c4863316362f2c1bd8d61097e09ec3be82ff050204ac1e440238152200401180bb1611008e05488010172008c39e80ab056a02c205ccb83007a2e4a058c15104760d22055d28f02a2499a011c0a9100226d402e8c83136e32e41758403015612fc1d991270752050c75389790046009439384b3081102ae32692670a8a283457e8687070e1ea42f88727030a3ab204ec4031c3218ac10f8e6d1cb600544e192c2812b342c1e6882b093e0254330806e80a31eec3c38776806b021402689070002000c8dc8f0509be2cec2988a011002189c03389bf00a21de401a89730b1a10cc1f681110a09021602680010006019c0428087818e01fc26181fd1a4a0e043d140858002000c0268907018e0812033c41b13ae1b0a026c0010006019c0548801136e26d44df8c8d1972301402e8973009a2e243198b1b0972244c25f827b1df60efc0db8bcb169a1de43be8a1f04662cd40428a3106f62e640bd86850c261aa2042c43300dd013600080a9100226fc4b989b519060b2c035804d0716287c079873d0c9a189c01e877904661a3c341806f172602ac0a88b0a80df342c2c6882b004a050c2a7864100de148c159404d900226dc65c808516062aa4041804c810b26dc67d8c75006a020e75f858880d71eec3c3877702ce1b0a033c2cb0002000c55080c70d4e135c6a08383100226dc0338b1b09722cd40408b4d018e069c0e24067829a00040638aa10702002c026813d074a1e8c32081b907d1013640089b5190626dc65c873d006a2c0c5808b151d922ff42428043153900d64db8081163a05445a3400b8f7601aa001c0010006002c483804d01de3a0414380f105260ae432682a901b202a401a8247001e011c3728eb713d227344e789c71c62261444a8c831fa217bc32d93cf1d360a74346887904020b44227403585260ae4326829518ce1bc403389db13b2277c7188cb91df625cc75b84bf07660efc01a4067852a1e1c14982b90c9a1bc406681af05a2020c08c824100ce38ea041c58d070a020c1e590e50eda13ec3e081bc81071634042804105861542026c04d16c6002c059800300160134013890703ce180c0418b36809b002c1cb800b0166002c0f380030016241c0138603100200043138329133626dc65c864d097e0ecc1408603191a33044df897319f61bc427f8035009a2efc57b8a2915b2038429f8f96809b1bc404389b71972193425f83b30c06323400889d71f06169c070873b1585002e001800b1d020a1c07882930572193406c80ef000202a4026838b013a091c00780470dca3adc4f489cd139e271c44a8c8304aa08bc32d8e3b1d360a7427581190d061a3443c88430b1a153c31f82d11266)))) (q (q (ReplayFast.packedGroup 6 0x19bc22b407b8c8e050422c405fa1be363c000805f22ba01e6085806b8cca3ff2034c2f500cf1ccc13e405fa1be45746c7805b8002185c171840b01121d4202bc2f70001012e6608a0c80872c9401e8b22805703d4360401b81ee13d2009c5d90e1e0092006c69107f21522000c001001a0704143400d80260004006825b0062158435280ee80270004006825b006204d2006ca79001a0d5c02d800d8036000412d802b057203bc74080d90526046428e80df018a0d841548287001a010c07880e10c9a367c68a894d052a320c00993cf048d010e16580d91d020ae40218cb91326020414a81dd048e003c02382290bde0ecc958404382320a4c74082b913b207fa006c0ef0002036412d800d01961cd406586dd0b2e0a1c63382b900860a5402b8247001e4f3c4ec8cb904be0be428940438dba0b4c04083b907e225bc4ec82fd06fe21cc30c891d139a033c4bf88ed07c6160443281d70e0a0c3406e820a805700ac589934b0002006c0158b1316361ccc58881c116162c3c021848700124dc40008135090e002413093cf13b2264c4ed898500be0e04025405f8dca383c000835304b60b2c0348fe506aa017c24984db1d0e1c8a02fc48719261de4692822f224a03a2021cb0b161e3bbc7c089f9149a01e412c82310c9a107c50788db26ee38ea015c01b149a00040e0836500ce2b4456a8ae115b2020c343800104b60d944f88f53005609849e789db13b2236c65c866b09fe01f4021869f00be02d42bc823080bf1e440c185ce80571304343800106ca27c47a986f104b61e1c6498231005619341fe835d00f6017c2c9401b803601ac1ab405b80b60002035c0010036016e42e81c08037006c74080d900d600041a9825b01de037c1b082a9050e0b2c034859105260ae404e8593010a03c4326805b03a6090c125821500aa154404485e90222043c01284fd0015021615c808113b23b2432d83b905a6037c2e08597020e0a9c123800f00aa1b9467c822911160fbc1fb89cd03a64c343ff88ed07c60c3422080d5119101ae00d80d9001a032c077800101be0a1c1b082a904b61a6c04486171bfe154420580eb06c60e04208401b80020d4c12d806b026a070416580690b1a0214589815500360154082811f0aa217842f18111235d006e000825b038204d404e858d06a60b2c034808900360444045810f08f6002c27e840d004a0854a15870904e21f7493f4069842201a2045c1110f0e395404587930ee215ac838401b8b1a006c2a940858002096c0e0806b026a02741b28ae115aa2b6404280a9013208c204ec40302b1026600083651ea6193401589f10b1a04d4165825b0b2619ac30e89d9139a273c39c865b19a63b247188895159a1ffc421805f1fa224cc34180890bd20894088809915b61e1c72a84dd0e221e4c0f1810e81331eac372844f0b2a094c434408b8f0e39543f54089894e12ac206930c810b00041b282a701071ce4566405f810227644b7875b02fa017a035c69500cf00041b288148037070412d8a8100361294581400194f20002011cd251dc201d2005c4a71dc5000e6af84be8003008c000800b000601ac04180670cbe050c04280890bb2153c31780bc810b050c32f8097000221740418573018e104c40089b7191a32e404286490c62190c23985cd097e34941d98c2f0c56153c045805301921f5c283408b858e07b430391ee810b050c32f85d90aae18ac22e89c311ea1e1c0b580c880cf020c4bc80850112019c317864308e6022c692809901760092044c62b00fe35340444067810a01544bc885d010602740128fe9036602ac03380b10c8218fc09e87728157085c737409d8ada197404e8641154204f425e8074810b25e42b980b90156021205ccd23017102162b98979019a014c3eb89c300ce12f403a813d074a021432040cd818e25e406680250466269c3c38d250f360a12066ce6b0cba12341098070817b190c94840898e8e022205dc2bf0dae1faa05ccd170c5502c60cb8d251f2a1b5204cc083013215b432e8089013a02ae25e8472811318ac044821f04190276320863f027a4a42045c97901061d1c0458025042e08cc3118d251fc6190c1d2408b8ada1974045804f08e5022e14b8641027a3492042c65d0a0d020e323858d1a16020c1e680850286176425886430f761e1c3b64085a346127a041c0831a161634323854d152200940a185d90a9e190c239848b1a4a49a2041c58d0c5e185497885b480d7000c16d800310ba17dc0418003001621740358475033d01ae00080c700d5020e001885d0bee000c005858d0c8e153442e8083033e17ac23581810c5e25ac32040838b1a0fb40a085eb033d00a63a28fda8017002c011c023050d002e00189b100060b6c014838b0016008c041808516b617dc5a88a0516a6103c5ae857920160a6c37287ab087626dc4de89b509aa32e44c38c8300ba0b5416b858300fa109433c862519d902160118b5b004617dc005802316a2021487f8aca810b002c014802301062d4428f89b519060ac44db8cb90b0630144de8987140a2c7c5ae91b705a20d64024807d13da22440b486788107000c00080290046020c005808516a1021e14d8bea810b104c40089b7191a2d4c5658a3917f1020e3c383850c8e1634320854f0c9218c432184730a061db413182f30f5206541d883b307de) (q (ReplayFast.packedGroup 6 0x197c33480c90c8203440b78ed880ef028c31080530b5218842b9862f031e021432f8d16805b2174004ca79033a000400d802d01b602a440089b7136a26fc65c8c83180a017467886c501de01ec04380bb06de0024021807701162ecc2e38b8880ef0b645cc8b8d247a2e4c03b80fb11fe1a02021c043166900263dd841b0d861e1c00482af131a1cbc2688546817720044db80bb01162ecc5de8b35171218cc1bd88108117022c021c043165103be000802d0036036c05484af20be03bc684836f0e5a41343ee8e5681df20044db8cb9003619dc3258531251e03ae2c681ba81b7000417180db01d242dc05a40e98002036c12c82e306da17fc05180530b5202fc2d940a381460002072c00105c60db42ff8e371a461ba425480dd808a16ca06dc00105c60db42ff84af17ca000468583dc805b006c063802d14ce293440089b7136a26fc65c89931906301402e8cf10d8a01ec04380bb01b603fc16c808b185640445d98bbd07e62aa41cc8677024a2f2c32882290dbe12141c7867f04aa0c442a0884281b7000400d80c7005a299c5268801137e33c436289b51906301402e807b010e25cc4db8cb909822cd45948b2b047a4bfc03b930515520d7449787af0b62175c3a08ae48177293440089b5180a320c4db8cb917322e345c78b25122e4bfc764930515520fd4333867f084e210a043cae115aa2b1c64e8ad080f72d345649247163a2cf41a58db11dfe1ea42498cd90b9500b600080c714ce293401683b307b2119c2b88779024a1eec21b402d80020b8c1b685ff018e028c78a8d2303ea0a2c37c401b94f2006c01685f6803700b45b1802d16b600b406e862900f6036c00d8689136a0e8a00dc00101ba036c03d802d003622a407087a91886276c47c8ce9010e02ea070c0010f0e1e4c76f87fd219218aa06dc02d01ba18a403d80db0d1226d4016880116a2182c56540db8002036c01680dd0c5201ec00d8787115203844ed88f919d202ec400873b0c162b0a070c6470b1a170435d8c43078a109c3d487b50f261dc43b7869309f614040ba802504ce097423983d700e903760168b5b005a006c39d8bd70001036e016807b16b61cec574802d003602a440089b719720e7c3bc80b199a2000203dc01b01620adc8e18001005a02c400d82b700f611d440089b5190600d43cb88a90c522d6c6218cf926e64b4c597808b15b502c60ce802d803600b405840d78b1a00f2058c00105ea17b40e4402d800200b45e2801b0bda3d1204ec85d01620122040c55b141900b6016809d10ba000400d85ed006a293440089b51906301406b80b500ee020439d871b1bf62b9206bc0010bda00d4024848700ee0204004873b24e9035606780010c5e01fc0d683db01da05cc2de82e70845033e0008d251bdd033629988090b7902d612c80530e620004029836d07b210f42fe847b09d221d405a8708817b00041b690a1051d0126000836d05c601fc7808d25087a12243328c93086900b6000858d013a006c37885ed006a217405e82a7015220044db89b5137e323465c8c83180a33c44b980bb0d8a017c06680f5005a02cc76486270c9a12fc1ff80cf009214640938adb0236169a067c3bb0cf2280c0da88ff1d1100b60008787067200244e1870b08f63aec05c81e901ce00b2066cf37273a1cec59640bd90ba002a01ac0351cfd02ee5c08f89253902e600091f300e9002e000836d0bda16348508053149e11ec253800b13861c2427184fd07b202d63f486f880f700042c285c10c2a191c03d862f1bae218c6228dff0f9612ea058c0010b0a0b8c1b68f011a4a10f4332833c813b006c04cc001168a1cec2f68ae6807b36fc000401b80362d649a4801b80d2006c01e8099177a2d0c5c78b2b01162b5a04cce47007a006c3998b45165a2e4456c808b82ee301c9294085800218841484081a2f207da01ec01b01022ef45c7808516fe0a6c01e885d17510216000836d05c63c04040885d00ae287400d8b8f16862ef45da8ba9149a45b457e88010f521ecc3da9183136a33a476c8c830786107c0068651110209d43b4408180360fac3998bc5172202045c0829b007a21745d5408180020db41718f01172201fc86f915d05960e742b880730a122b6414181c302ee2eac8bc89b7136a33a457e83c31972320c3d492ff001a0d743f58ab90f1605fa02fc657077a12fa00dc069010a017c2e0801b0d76022c5de8b4316562dfc04c80811369026698e880081030fd416c8c83180a0204546408b9c8e006c35d808500be170439980991002022c4da40999702182c56c408b968a2cb41fa82d9190630140fb80818cce109c040401b80ae021402f80a9100226dc4da89bf191a32e46418c0512e6022c5da8bbd17522d0c50e8b2b24562dfc8b58cd30736196c16c8dfb1e6e1eac25f8157116a006a045ce4700be1ccc510808a810b02145ac9349010b217403490df1b1e0004171805f0816457416580a901124f4440089bf19e21b144db8cb922ba017c0458ba916fe45ac31386770b1a15443bc85e902220212045c801137e25cc4da8c83136e32e464689c10e662d145d58b8125fe189c3268aa91d920ffc982867f0cf21bf437f86f3108618642d0832b0fee223414f82a31125021672a889e810714042ae407b8c2a16142e0862f00f63112040c4950d2501f600081eb03c2) (ReplayFast.packedGroup 6 0x2b204cc0790132140c280800105c6102c155845b0b65026600083d9001a026434b86988133000417186708107068436686cf0d0e48f203cc00105c60e743328043025e0aac307404380020b8c1ce866510160b2c24185bd00f20c6c12182110086023a03cc00110160b8c1ce8665090616f43db804389ee1a5a002c043000a01ae77e800280870004002800b800617b4005403b96520d7c56a400b902a0d7c01d4005800a437c0058034801316343168e78800b000400485ed00060014021915c80b700048be85b2809715ac3df87ea8087000404484c10bda0b8c20583530b1a016c2a885e90222009429a856b005201ac3d485550086271c3658676808718ec6418dc30086273471893d1009600044c88981190617047648e8907de0fdc439867b06761ffc499844103f6249c2508723177e2e042ca839304a6223c1ef406b800200a416587eb0aba115429284fd0b5a4c3c91a40598fee0b8416f8d751e3a168409184650bea14e2021c125155219dc11486330c9a499c32883bb1d92283402140298f7e020a004c00300123bf40548383003701e4000400980060d4c1c1800105c602a40358f0107b2462c03a828b0df218b49024005813204b2001ca790006006c00480590592258c10c80a505f614b416c8029000a3df4050814e800b000400d80db01162a8403f807501da0e042de8481000a05b41734029859203d401440a58002002402c800305921e5c0144059800601642fb40a189f226d202cc0030012006c0638f7d043203d47ed8f53041226d4641896310ba112402c82fb193a2ff419082c080b3217407a80c700b202d2004c0030bee000c004807785ba09f2004c0030012086400d885d1efa09f44b180a9100226dc4da89bf12e601dc17d80eb002d01de641844904fa258c1b8832701ca181402c82c10ab20e1c31c844280b30004171836d0bfe18ac07b4009800609f400482dc808719e443780c88013000c10c801b10ba258c00482fb0b46257c3418df50ab1002603f803c800729e405d80090086006c00180a501a2028440089b5180a0164004800306822d3a02cc00101161e5c6688bdf03de18a4692848b18a2016403b89790c462c7c5fd81fb066d03460018009073e49f46af40a5800202ec004804300363bb400187790e12122c0ce80a1100226d464180a50c522d8c000870919a20cac3d4904d0e52114c84a8222814b022c239870b0e12152c16640a1869a0282046c08d0001010e000807f003602ec004808b01b62a8403a80ed070216f42dc84810bd620044db8cb9000a07a4173870b07661de4114400580023b7c09d80d111ea155c6f885df03364b2a001c85d001203bc93e884d100226dc65c800301fa09ea001c00901de49f400d80bb109a20044da8c05190626dc4828c8d01b61de438480fb000a11840e5804322e602043bf877d01ba000c08383f51e6e2ff454683bd084e1ec40c380a4820f015c59d803f1679037642680db01ba14c2080c3ef05fa14da07ec0bb0012006c4da8c051906192c29880fb0c2237ec6408bfc800b000407d870909163bb407a8d0b07ba350c2668f490996001207dc0011dda0a3a06ec77910ba19243259267102e037430883f517fa0b643a982a481bb0004384848b1dda18ac07b80dd0d3203042ab8df10d62066c2d940dd80021c241ec852b08fe10dc3e280dd12f103de000836d05c6342c4d985e481eb17b400040ef8036002405d80d580022a841ec808b00ea03b4173811301fa03541c085bd0b72120476f813b025e034468585dd07b9036e045898f083502ee53c80bb00121f62064c8ff065502ee00483910002002402a801b06f208dc64f81fb10ba0e0c40089b5180a26a4004820f1bf6200a049c7bb0df5021600087bb01221bea03dc0010b1a1eec5488e0d1c6e2fec8888edf1e5219a40494045800216343dd86b317f6163a016c00106da1e546df400d800218ac0f08ddc801329e4000802d003601ec0048779093220044db8cb904f6003405d8b5c801b0004016801b00f6126440089b5180a011458f862920be3dd419b4009800200b400d807b093220044da8c83008a02141a78053001203242b9854d001a2d8c4e1808b0fae42841e2807508e604ec34188f50aad022e8f98000801b049440089b716ba32e4006827a810b000403d802d003602143bc808b093220044db8b5d197202ec13d408b800201ec01680450c52006c389874f20be12e424c808b1002310c4da8b1f180a0cdc151850d072a0f545bc4085800201ec016801b19a202140928499100226dc5ae8cb923b602ee000802d003601ec24c80090a9a0032042c0090ae6006c30382c70f76263c3b8407b80360024016804500f600042b986211c023b7c03f862f1bae02142da81c303ca0d3c0c784830712427c32f828d13f901ee00d8009005a01ea045c02d13b633a42cf880080f700042b986211c023b7c03f862f031e375c042865f00fa070c109897903a20b1c14486d4808b000401680090ae6006c0518053008a0e9c8f989c30fae1ba469180750a0e01de239865f06f90116000802d0036002403b8499100226dc65c8377008a04948ed8b5d001b2d8c233815d100226dc6468081136a320c4c98b3707762d4c5a8800d0af207e41ae87b104a20d0a022c0011eca087c3748e370952011405182e30c56))) (q (q (ReplayFast.packedGroup 6 0x37477e8117215248d40bd40b78006032407d811702d2047c05b8cd4812303240458aa100ea03b40b380db1c9d00763628c830006036c5a88b1f16ba2b2c5a986390a1e040c0ed8a29118208a400e83b3030223ba01ec0db007a18ac056821f02a2366462980910e52033473083aa80cb01945a841878cca13dc31f418181a606020bcc0a501620cfc69280ed024505d600180c90fa205a20b5c1870b79008601080d101b60e141b4802082c70fbc1c34131800604c40b6816102f205ba0adc0db02c5045606d91c50872190200cc0c90c5609ac70b8e970c7a19644154013800601f400c877904f61924326811500261d84341923d0c2239d456a40f9806e000a041c003010603e2099c5a9105504060018007020102460a18e6b0c46467c254840880f3000c06480db02da052c0a482cb012201e4415885d031204ca042c175010903e606d807f039a0e1408d814d0a8603e20acc0c902b2101c1764011819200442a1815a8203000c2098087019200341c28041224e03dc341810080fb1014134816a802b000c06d8087022205840648403224e00544fd8235087e35fc36c807c831335fc07e408380fe000c06d8083026207341c2811b029601d41d580ed07024e820c3c6650702048c05a8074806f036c03f87fc800300dc00041858d7e000207cc0f90001060e3db800083031484000409b813600020bfc58f000105e60bc800082fb3874000417b83b200020bbc8a9000105d62eb800082e70a44000416f8442000202bc057083d05b6177800082d729bc00041698d3200020b3c2e7000100fe02b803e82cb17f4000416184da00020adcf150001056620c800082af0ce4000415585d20002073c0e70001023e047800082a71e5c00041519dda00020a7c49900010536726800081230244000414b873a00020a4ca7d000102fe05f800082830c5c000413ba826000209bc851000104d602b893882634bcc000412da54e0002095d1e10001049e8d8800082474734000411f9bc6000208dd0a30001045e76d800082233c04000410f8d660002085cdbd000104266718000820f2f7c000410599de000207ec969000103ee1b6800081db03b400040f797fe0002077c2e3000103ae02b836a81cb0c8c00040dd863e000206dc2e5000103461e78000819b0f4400040c9878e0002061c31b000102ee18c8000816b07c400040ad83d20002052c1ef0001021e1bc800080ef000403b862b18e10086239800105ca0e1403b802080cb01945ab408380020b94979838500ee11cc010c62b0042004c27d82448103200465d867680ef00041c2826b1c2e428c3c5877480e745ac39985268093000400183c7000e0e1400b912705f5001e000858d078e0b940a4400394f2000a002c68305f9000e001804900da01240018efd10ba000400280f500060d4c03582cb00e6012400380771a5e472401d8055025e504c125805911d6193404086771c721de40494081800634bc4e689c711b6320c0df873f010e0d7c59040598002135c02c86650c1d0166000839d00ea0c541c085b8800f001407a807300060d4c260809904b2001c3dd80a4800f000c024803b010623ac32691c91a5e29340928677139a271c4e88e3111b6320c4b98081037e001c04386df06be01642cc8b24814b029405684a91c6d02b600082cb138a0f6403587271eca136411c87eb064a039c76c40a580020b2c4e280f5193e504c50580a509521dc424788ba814b139c3f28886814321b40004099800201ac04885d701320f642db84a91d4611e43f0872d09c609cc11c81f3105a0c9204cc001022615c42418665019901ce02480031dfa21740018049000a0d4c0358591059601cc02a8c9f0156092c01981050142009404c8591145e3ca2050c4b70aa2178204cc5910d6900ce000809900660c4c6a98199031a25a2019c0010122164416580f5073a01e401980250e4a3ca423e84f708bd0266000859101323b7c1898d0b096a00942f48d73032225a204cc0010122164416580f5073a00cc39285528067000403c859117f61fac04780c30a5200cc2de40798f8a15a43f540738002000c002835300d6164416584af14ce01cc76f8a911a164f946b985510a0a063443d85d108ee13dc76240738002000c257835300d6164416580791a4601cc0cc8f29031a21ec62f85d12152453c11c923080f3164403c850481070bec1af8f5280f312bc316866100e725e44ba406b9ade0002024c005000601240518146809321740028049006201ac03980b501f501ce0358005006203a41c8406b800a0124001835300cf1f34089803c8093001400183530016025c1f6400b80020b8c1db40058006001403680050016051c001400b8002207c002c0010006001417a8f5306ce3f6c2f68066800b2174002806b0002002c002c073000a01e402480b5006901e686f8073800217b431d80010bda4f4400085ed22ba000400285ed00060d4c03c82590106099404c84fb00e5026634380a5139a271c4e88e3111b6320c4b98e3b15661934644407380e61e2c1558ffe8107000400285ed00060d4c03c812d04b20b2c52683d9013202944e389d1190625cc05081b907ce13842af856b081a020c21f40a180f2003416580a10c92159c159816504fe153c341868e814b049433b8eb7112e45aa050c00d0002008431f80150d06) (ReplayFast.packedGroup 6 0x37ec786811d0242169c2368538802b000400180cb260a000400180050196017c97f86788027000406580d90d42000c0028001001a0a640d782950526032c74080d9045a004c08c80c50a3a32741f881ab13b627642c088f919724c1497f8aa90cf21d544308901040e37ec78680ff01d5004e00080d90196006c34d400d8002036406586a10002003414a80cb01b21a6c000800500060a4c078864d01b2032c36e8e810152037c00981190a3a15e445c805707c615246ae838d0cf9004e0008003098203ec077829301b2032c36e8e810b820224205855100b614d42b58029048e003c02386771bce27a44e6868d07de0fdc4c2867b1a921f4c22081fb125204a2006c00101960364350800101961a6c07d8042800b0004633400385720006000800d0bed00060018001109a003406d8005011a00b417d8091023e25244df8308800b000c000884d001a0e2c0b8827d0b0e287c0028f7d029e217418489b5002e0124037400d94f2008c006804d00423bf40008013011a009401380150d7620044df8cf1136a26dc65c8c8d0032000c06d851b0039009e0ce80258006004c0008051019200640118151011604b409e84091a4a40b405c40238046004c000808b138601d4001811b004200341a7814102c9008e00980010116270c03a8019001a014c00180db0a36217409e8259026603da010c013000200f400cc013001a000400180db154200fc08d80dd003202441a74019800600043b1801394f200341c884c1000215d4009812501f2053c0868019028e189c23380810dda0ecc324854d004e0004001802102b6050c37440218002000c31585d90dd1006600680f9021a004c092857500323bf4313885d0dd90066001800101b603ec66a85ff017d004e00685750722000482f8083029e004c0a3801500ca2002009c00d01060434000814f000605d477e88010032004a006c0010006036c006808b014a02c40bc817718a61e6c0668123018200840c98faa804300340528c53000602c43cd812302f203040668177011600848a3812c8043000c006810b000202c43bc8153011a4b644db8cb904f63234052879b0246036c629812b020e05e423d80e717d200940278b50801b29e400687d900420494006800101f2053c26080a300da020423386490766008c5a8802780da020432a92d9137e33c436289b713260494233815d00021c4c001838b16b22b2c58f8b5316ba04d407f85790dbe09e43428e91093a2a6418840258002053c96c80650c95008e00080a3000616342578023028632aa010c00d000600840ce400d81f200940438027010e0034001800100aa327c0358a1f0192036c00383850126010407b814d1db212443b58ebd14a6117c05040258006000442e84c1010e03e4017802504f627344e388db19060404013c0030192036c08280dd01820612012c087001a0004001802f143e03cc0a787130716193432a865722d64a3c56a803b1432200423389b7136a04d44c9805d04f2004c037859b171a1d8436f831101fe1a142e9849d1531004e4da805d136e32e40008003000e004a011c0db238a04246738640800b00040428078800329e4002800300020bd439d8fdb021617da000c025009603e40138035028e001400180db00e201f403980230002147c2098801136e323465c809b04f603940b38779030a3a2c20440238006046c318802280e7000c0138035000a036c05980a91f2226dc6468cb9097e09ec1d987791d1601cc04dc00301b6034c06085a7030a3d7a03ec077000501c60018027006a051c00280db0c921934059802102be104c40089b7191a013c01180e502ce061409e84091a4a3a2a011c0530006046c011879b0ade02b474586d300e1013e001815f0826008406d80d30182013c08a81850aee3d82027c0c30045012e00280a501f2000c0a9804b009e1d1c03e8631024642ac386407d814a000c06d807d01ca030408a407d800602940668c52809f001407c81530096000c0bb80a5004a036c2b9802301ca1c3406980c1238a042403e80a708e61f6c027407d88c2009407c815f08264b644db8c8d16a220142bb85a48047000c06880cd0045012e07c80a9000a0294012800301b64b644db8c8d19722d4402584bf076603942f9870c8097009407c9164804b217400280f9016e0094001810b004e00d408180b30152200432689b7191a32e413d87791d16000c06480db009601ce0b380e5081202d4096404b8006032406d80c100960614082404b81a602ec7af85a6804b0014001810b006a032403e8157044e1e1c4e181371d1601d40b281590272009407b842f009501a6243803f00fe05aa01fc0ed019d00560108002800b363c86f8015007e2174002403f8006032408b840301fa21740d8818d1c65001603480050f7a437c03980a90cee32ec04d401580d200143de90df00060e2c42e8073015200541328175013626dc6468cb91b5a12fc13d8519007d00560038002800b363c86f81310006457406d8087022205240b68113038621340a5857102de023c0d18a4d002a026c4da8c83019204b46bf80fd030e4f441f78004823f3df47a9800301b6146c42e82c10ab2279a01ec03d00050246001810b0192031c06d8aa100a2022c03a809101da07f40b380e50e0e044c2dd85bd0ce604ba081c353023e000c06d80c90216)) (q (ReplayFast.packedGroup 5 0x34154835b001e025414a400f8012001c546802b1e6d0036001800114f2002c740800901e20a4c326800720be19dc4e38c83035e0e6c12380a913a225cc1ff81db13121304389822d0e95002e42e80010196001c071800901d2001a004c001050e001c00480c701a9002653c803700020d5c0008287000200341548293052a3a0406f8009035e0d6c0058dbb0231002e00080df055206bc1ad829507ea0a640658007008a1adc00080030b0a06bc30b801f02e6105c3248cb90ced0026006800701f6019c00380fb0016025c3e284b71b36049c8c7808f0c5a002427e85af0aad00360008287000e021c165803100d6026402a80ab193e04ec1258033025e0162003ca7900020a1c000800d000e3a0406c8011002a091c00780010dca0324009401580ee001a008c001000e3a0403b8046801b0004003800d01b205e415480690579001e00082870002000c0038119002a03c42bc80d90022091c7408295002e06bc14c93b6802f02f4006401580023a040088047001a03d4154829501b202740d7829907ea080c2ed8001027d004600080150f52004400680071d0221740018001023203c42bc829322d2018a00ac0e100190046006878700fe043c0bf84810a0637a47ff400780020a1c00080111d02036400a80c9000e091c00780470dca004e00c80010006036c078864d1d6e27a44e783ef112a004c1d440158002004474080d9052a0054123800f008e005c00cc85d0525005e000800500061b94078864d1d6e27a44e789c7112a320c12a865b04a60e4c439888f09d900560008295001a03d41548e8101b2035c0d7829904060fd400a813f0bb5005600687a901c1004600080df001a027401b80108027093412a40118002003407a82a9035e0d6c06c82031d020a5414c83f50bb602bc023400d80020a1c42e80050002000c0658e8101b20a4c006801101e2193400989d9117232e408c80070ced004e00080c900260e1400380f702c60462009c0010006036c06c8247001e011c33b8cf9139e0fbc44a83a9049a17ba008c001019603643508001001a00440d7807f0b2e032406d80d901961b74740808702c2052c06e81d3039a060c123800f008e1af40be818701fa1a0c1f7882b05fa445429a862d13b604644bf84cf066500460648403224e0624008400d800203647408295001a06bc14c8013002a00043e440158002000c002829301e2193406586dd0982037c054801713b627644ef8e3111f20f8c65c897300be3adc98292ff002a018437e888d1286169c10384e50a71005e00080030c9a0fd40658ec90cb60cac3da871b0fa61fec4a18015139a274471888f912e6) (ReplayFast.packedGroup 3 0x828710ba29e400080050006002407882930c9a002c7408007023214748b485790b8e015c251895912de38c41ae864f1ec63ad401c84c90a75001e003800b01ea055428d400b80020a1c42e80010006001453c8e81001203c4149864d001605141a28601001a046428e8d6d1c62015a006c0010016051406586af00060004005805500120d141498a791d02032c0788007010e0b2c04f807b04963adc27981d317dd002e0008003000a002407882930c9a29e400581af1d02037c054800d023214744f388db00ad003600180010016037c003800901e20a4c3268a79035e3a042c6905f0cee27344e388f91906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h45 h52 h58 h59 h64 h76 h113 h120 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z3911,Z905,Z905⟩,(R Z1558 u32 32),Z2234⟩,⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1077 6),(R Z3980 u76 76),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,Z2381⟩,⟨⟨Z490,Z3586,Z490,Z490⟩,⟨Z1277,Z4048,Z1277,Z1277⟩,Z1892,(R u52 Z2557 52)⟩,⟨⟨(R u7 Z700 7),Z3784,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1422 u76 76),Z4117,(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u57 Z2080 57),Z2770⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3198 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z3927,Z942,Z942⟩,Z1581,Z2260⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3412,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),Z3996,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1768,Z2419⟩,⟨⟨Z533,Z3641,Z533,Z533⟩,⟨(R Z1319 u122 122),Z4065,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1938 70),Z2613⟩,⟨⟨Z739,Z3820,Z739,Z739⟩,⟨Z1466,(R Z4135 u45 45),Z1466,Z1466⟩,(R Z2138 u58 58),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3291 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,Z3946,Z989,Z989⟩,Z1640,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u120 Z1196 120),Z4014,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1799,Z2440⟩,⟨⟨Z619,Z3691,Z619,Z619⟩,⟨Z1356,Z4082,Z1356,Z1356⟩,(R u7 Z1974 7),(R u52 Z2662 52)⟩,⟨⟨(R u1 Z811 1),Z3864,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1500,Z4155,Z1500,Z1500⟩,Z2170,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3317,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,(R Z3962 u45 45),Z1037,Z1037⟩,Z1693,Z2358⟩,⟨⟨Z437,Z3522,Z437,Z437⟩,⟨(R u57 Z1235 57),(R Z4031 u76 76),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1846 u116 116),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z664 70),Z3724,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1389,(R Z4100 u32 32),Z1389,Z1389⟩,Z2013,Z2723⟩,⟨⟨Z873,Z3886,Z873,Z873⟩,Z1526,(R Z2217 u123 123),(R u128 (R u120 Z2893 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z3110 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z916,Z3915,Z916,Z916⟩,Z1564,Z2238⟩,⟨⟨(R u71 Z301 71),Z3372,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1093 70),Z3984,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1736,Z2389⟩,⟨⟨Z500,Z3596,Z500,Z500⟩,⟨(R Z1292 u58 58),Z4052,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1905,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3793,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1427 u76 76),Z4122,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R u121 Z2098 121),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3211,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z949,Z3933,Z949,Z949⟩,Z1585,(R Z2271 u76 76)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3422,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z4000,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1775,Z2424⟩,⟨⟨Z551,Z3651,Z551,Z551⟩,⟨Z1325,Z4069,Z1325,Z1325⟩,(R u70 Z1946 70),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z763 u32 32),Z3833,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R Z1476 u125 125),Z4140,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2145,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z3297 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1002 u116 116),Z3950,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1650 1),Z2329⟩,⟨⟨(R u65 Z408 65),Z3479,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u120 Z1204 120),(R Z4018 u76 76),(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1804,(R Z2458 u64 64)⟩,⟨⟨(R Z628 u69 69),Z3703,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1370 u123 123),Z4087,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1979,(R (R u52 Z2670 52) u56 56)⟩,⟨⟨(R u65 Z826 65),Z3874,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1509,Z4160,Z1509,Z1509⟩,Z2183,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3321,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1045,Z3966,Z1045,Z1045⟩,Z1705,Z2362⟩,⟨⟨Z454,Z3563,Z454,Z454⟩,⟨(R u121 Z1252 121),(R Z4035 u32 32),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1851 u116 116),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z673 70),Z3754,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1400 u32 32),(R Z4104 u45 45),(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u120 Z2040 120),Z2729⟩,⟨⟨Z880,Z3899,Z880,Z880⟩,Z1531,(R Z2222 u123 123),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3123 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z3919,Z926,Z926⟩,Z1570,Z2242⟩,⟨⟨(R u71 Z309 71),Z3378,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z3988,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1745,Z2401⟩,⟨⟨Z519,Z3608,Z519,Z519⟩,⟨Z1297,Z4056,Z1297,Z1297⟩,(R u6 Z1918 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3801,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1433,Z4126,Z1433,Z1433⟩,(R u121 Z2106 121),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3232 u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u52 Z966 52),Z3937,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u128 Z1620 128),Z2303⟩,⟨⟨(R u1 Z370 1),Z3432,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1150 71),Z4004,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1783,Z2430⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3661,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1344 u59 59),Z4074,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1951 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z787 u76 76),Z3841,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨(R Z1480 u125 125),Z4145,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2158,Z2821⟩⟩,⟨⟨⟨Z164,(R u128 Z3303 128),Z164,Z164⟩,⟨Z1019,(R Z3954 u32 32),Z1019,Z1019⟩,(R u1 Z1658 1),Z2343⟩,⟨⟨Z417,Z3491,Z417,Z417⟩,⟨(R u57 Z1220 57),(R Z4022 u76 76),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1826,(R u128 Z2464 128)⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1374 u123 123),(R Z4091 u32 32),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1997 71),Z2701⟩,⟨⟨(R Z840 u113 113),Z3878,(R Z840 u113 113),(R Z840 u113 113)⟩,⟨Z1513,Z4167,Z1513,Z1513⟩,(R Z2193 u59 59),Z2845⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3327,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1055 u69 69),Z3970,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1716,Z2367⟩,⟨⟨(R Z469 u76 76),Z3569,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u121 Z1260 121),(R Z4039 u45 45),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1879,Z2541⟩,⟨⟨(R u70 Z679 70),Z3760,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1405,Z4108,Z1405,Z1405⟩,(R u120 Z2049 120),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z889,(R Z3903 u76 76),Z889,Z889⟩,Z1545,Z2226,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3179 u58 58) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z3923,Z933,Z933⟩,Z1575,Z2252⟩,⟨⟨(R u71 Z313 71),Z3385,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1120 7),Z3992,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,Z2411⟩,⟨⟨(R Z525 u76 76),Z3620,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1309,Z4061,Z1309,Z1309⟩,(R u6 Z1924 6),(R u52 Z2600 52)⟩,⟨⟨(R u71 Z729 71),Z3810,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1453,Z4131,Z1453,Z1453⟩,Z2124,(R u120 Z2790 120)⟩⟩,⟨⟨⟨Z88,(R (R Z3236 u59 59) u64 64),Z88,Z88⟩,⟨Z980,Z3942,Z980,Z980⟩,(R u128 Z1629 128),Z2311⟩,⟨⟨(R u1 Z382 1),Z3441,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1156 71),Z4010,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1794,Z2434⟩,⟨⟨Z612,Z3677,Z612,Z612⟩,⟨(R Z1348 u59 59),Z4078,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1967 7),(R u52 Z2655 52)⟩,⟨⟨(R u1 Z795 1),Z3860,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1488,Z4150,Z1488,Z1488⟩,(R Z2166 u122 122),(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 (R u120 Z3308 120) 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1031,Z3958,Z1031,Z1031⟩,(R u65 Z1679 65),(R Z2351 u45 45)⟩,⟨⟨Z427,Z3510,Z427,Z427⟩,⟨(R u57 Z1229 57),(R Z4026 u76 76),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1832,(R u128 Z2480 128)⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1379,(R Z4095 u32 32),Z1379,Z1379⟩,(R u71 Z2003 71),Z2713⟩,⟨⟨Z856,Z3882,Z856,Z856⟩,Z1518,Z2201,Z2850⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3335,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1065 6),Z3976,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1721,Z2376⟩,⟨⟨Z478,Z3575,Z478,Z478⟩,⟨Z1270,Z4043,Z1270,Z1270⟩,Z1884,Z2548⟩,⟨⟨(R u7 Z691 7),Z3771,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1412,Z4113,Z1412,Z1412⟩,(R u57 Z2067 57),Z2753⟩,⟨⟨Z897,Z3907,Z897,Z897⟩,Z1550,Z2230,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3097 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z3912,Z907,Z907⟩,Z1561,Z2235⟩,⟨⟨(R u7 Z296 7),Z3352,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1086 70),Z3981,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,Z2382⟩,⟨⟨Z493,Z3589,Z493,Z493⟩,⟨Z1280,Z4049,Z1280,Z1280⟩,Z1895,Z2560⟩,⟨⟨(R u7 Z701 7),Z3786,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1424 u76 76),Z4118,(R Z1424 u76 76),(R Z1424 u76 76)⟩,(R Z2086 u45 45),Z2771⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3199 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,Z3928,Z945,Z945⟩,Z1582,Z2261⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3413,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),(R Z3997 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1769,Z2420⟩,⟨⟨Z539,Z3642,Z539,Z539⟩,⟨(R Z1320 u122 122),Z4066,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨Z746,Z3823,Z746,Z746⟩,⟨Z1468,(R Z4137 u45 45),Z1468,Z1468⟩,(R Z2140 u58 58),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R u120 Z3292 120) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z999 u116 116),Z3947,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1644 1),(R Z2326 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3470,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u120 Z1198 120),(R Z4015 u76 76),(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1800,Z2444⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,⟨Z1359,Z4083,Z1359,Z1359⟩,(R u7 Z1976 7),(R u52 Z2663 52)⟩,⟨⟨Z814,Z3866,Z814,Z814⟩,⟨(R Z1502 u32 32),Z4156,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2172,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3318,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1039,Z3963,Z1039,Z1039⟩,Z1698,Z2359⟩,⟨⟨Z440,Z3524,Z440,Z440⟩,⟨(R u121 Z1246 121),Z4032,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1848 u116 116),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z667 70),Z3742,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1390,(R Z4101 u32 32),Z1390,Z1390⟩,Z2016,Z2724⟩,⟨⟨Z875,Z3895,Z875,Z875⟩,Z1528,(R Z2219 u123 123),(R u128 (R u120 Z2894 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3112 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z3916,Z921,Z921⟩,Z1565,Z2239⟩,⟨⟨(R u71 Z302 71),Z3373,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z3985,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1741,Z2390⟩,⟨⟨Z512,Z3598,Z512,Z512⟩,⟨(R Z1293 u58 58),Z4053,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3794,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1428,(R Z4123 u45 45),Z1428,Z1428⟩,(R u121 Z2100 121),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3225,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z3934,Z950,Z950⟩,Z1586,(R Z2272 u76 76)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3424,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),Z4001,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1777,Z2425⟩,⟨⟨Z552,Z3652,Z552,Z552⟩,⟨Z1333,Z4070,Z1333,Z1333⟩,(R u70 Z1947 70),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z768,Z3835,Z768,Z768⟩,⟨(R Z1477 u125 125),Z4141,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2150,Z2817⟩⟩,⟨⟨⟨Z141,(R u128 (R u120 Z3298 120) 128),Z141,Z141⟩,⟨(R Z1003 u116 116),Z3951,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u1 Z1653 1),Z2340⟩,⟨⟨(R u65 Z409 65),Z3485,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u120 Z1207 120),(R (R Z4019 u32 32) u76 76),(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u52 Z1805 52),(R Z2459 u64 64)⟩,⟨⟨(R Z631 u69 69),Z3706,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1371 u123 123),Z4088,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1988 71),(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1510,Z4161,Z1510,Z1510⟩,Z2185,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3323,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1048,Z3967,Z1048,Z1048⟩,Z1707,Z2363⟩,⟨⟨Z457,Z3564,Z457,Z457⟩,⟨(R u121 Z1255 121),Z4036,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1852,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z674 70),Z3756,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1401 u32 32),Z4105,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u120 Z2043 120),Z2736⟩,⟨⟨Z882,Z3900,Z882,Z882⟩,Z1532,Z2223,(R u120 (R Z2908 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z3920,Z928,Z928⟩,Z1571,Z2243⟩,⟨⟨(R u71 Z310 71),Z3380,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),(R Z3989 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,(R Z2404 u45 45)⟩,⟨⟨(R Z521 u76 76),Z3610,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1300,Z4057,Z1300,Z1300⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨(R u71 Z723 71),Z3803,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1439,Z4127,Z1439,Z1439⟩,(R u121 Z2107 121),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3233 u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,Z3938,Z972,Z972⟩,(R u128 Z1622 128),Z2304⟩,⟨⟨(R u1 Z373 1),Z3433,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1152 71),Z4005,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1784,Z2431⟩,⟨⟨Z607,Z3663,Z607,Z607⟩,⟨(R Z1345 u59 59),Z4075,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1952,(R u52 Z2649 52)⟩,⟨⟨(R Z790 u76 76),Z3854,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨Z1481,Z4146,Z1481,Z1481⟩,Z2161,Z2823⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u128 (R u120 Z3304 120) 128),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1022,Z3955,Z1022,Z1022⟩,(R u65 Z1670 65),Z2345⟩,⟨⟨Z421,Z3495,Z421,Z421⟩,⟨(R u57 Z1223 57),(R (R Z4023 u45 45) u76 76),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1827,(R u128 Z2467 128)⟩,⟨⟨(R u6 Z642 6),Z3713,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,(R Z4092 u32 32),Z1375,Z1375⟩,(R u71 Z1999 71),Z2704⟩,⟨⟨Z845,Z3879,Z845,Z845⟩,Z1514,(R Z2194 u59 59),Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3328,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),Z3973,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1717,Z2368⟩,⟨⟨(R Z471 u76 76),Z3570,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u121 Z1261 121),Z4040,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1880,(R u52 Z2542 52)⟩,⟨⟨Z682,Z3762,Z682,Z682⟩,⟨Z1406,Z4110,Z1406,Z1406⟩,(R u120 Z2054 120),(R Z2750 u125 125)⟩,⟨⟨Z892,(R Z3904 u76 76),Z892,Z892⟩,Z1546,Z2227,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3180 u58 58) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z3924,Z935,Z935⟩,Z1576,Z2254⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3386,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),Z3993,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,Z2412⟩,⟨⟨Z528,Z3632,Z528,Z528⟩,⟨Z1312,Z4062,Z1312,Z1312⟩,(R u6 Z1925 6),(R u52 Z2601 52)⟩,⟨⟨(R u71 Z730 71),Z3816,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1454,(R Z4132 u45 45),Z1454,Z1454⟩,Z2126,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3237 u59 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z3943 u76 76),Z982,Z982⟩,(R u128 Z1631 128),Z2317⟩,⟨⟨(R u1 Z383 1),Z3443,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1158,Z4011,Z1158,Z1158⟩,Z1795,Z2435⟩,⟨⟨Z613,Z3686,Z613,Z613⟩,⟨Z1350,Z4079,Z1350,Z1350⟩,(R u7 Z1968 7),(R u52 Z2656 52)⟩,⟨⟨(R u1 Z798 1),Z3861,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1490,Z4151,Z1490,Z1490⟩,(R Z2167 u122 122),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z3309 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z3959,Z1032,Z1032⟩,(R u65 Z1681 65),(R Z2354 u45 45)⟩,⟨⟨Z431,Z3512,Z431,Z431⟩,⟨(R u57 Z1231 57),(R Z4027 u76 76),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1834,Z2483⟩,⟨⟨(R u6 Z651 6),Z3719,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1383,(R Z4096 u32 32),Z1383,Z1383⟩,(R u71 Z2004 71),Z2719⟩,⟨⟨Z860,Z3883,Z860,Z860⟩,Z1519,Z2203,Z2858⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3337,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1067 6),Z3977,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,Z2378⟩,⟨⟨Z480,Z3578,Z480,Z480⟩,⟨Z1272,Z4045,Z1272,Z1272⟩,Z1886,Z2551⟩,⟨⟨(R u7 Z694 7),Z3773,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1414,(R Z4114 u45 45),Z1414,Z1414⟩,(R u57 Z2072 57),Z2758⟩,⟨⟨Z898,Z3908,Z898,Z898⟩,Z1552,Z2231,(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,(R Z3913 u32 32),Z909,Z909⟩,Z1562,Z2236⟩,⟨⟨(R u7 Z297 7),Z3353,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1089 70),Z3982,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,Z2387⟩,⟨⟨Z495,Z3591,Z495,Z495⟩,⟨Z1286,(R Z4050 u32 32),Z1286,Z1286⟩,(R Z1900 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3787,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1425 u76 76),Z4120,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u121 Z2093 121),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3200 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z947,Z3929,Z947,Z947⟩,Z1583,Z2263⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),(R Z3998 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1770,Z2421⟩,⟨⟨Z549,Z3644,Z549,Z549⟩,⟨(R Z1321 u122 122),Z4067,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),Z2639⟩,⟨⟨Z752,Z3824,Z752,Z752⟩,⟨Z1471,(R Z4138 u45 45),Z1471,Z1471⟩,(R Z2141 u58 58),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3294 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1000 u116 116),Z3948,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u1 Z1647 1),(R Z2327 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3471,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1200,(R Z4016 u76 76),Z1200,Z1200⟩,Z1801,Z2446⟩,⟨⟨Z625,Z3697,Z625,Z625⟩,⟨Z1360,Z4084,Z1360,Z1360⟩,(R u7 Z1977 7),(R u52 Z2667 52)⟩,⟨⟨(R u65 Z821 65),Z3868,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1505 u32 32),Z4157,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2177,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3319,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1041,Z3964,Z1041,Z1041⟩,Z1701,Z2360⟩,⟨⟨Z443,Z3545,Z443,Z443⟩,⟨(R u121 Z1249 121),Z4033,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1849 u116 116),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z668 70),Z3746,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1391,Z4102,Z1391,Z1391⟩,Z2022,Z2725⟩,⟨⟨Z876,Z3896,Z876,Z876⟩,Z1529,(R Z2220 u123 123),(R u128 (R u120 Z2899 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3116 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z923,Z3917,Z923,Z923⟩,Z1566,Z2240⟩,⟨⟨(R u71 Z303 71),Z3375,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z3986,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1742,Z2392⟩,⟨⟨Z513,Z3602,Z513,Z513⟩,⟨(R Z1294 u58 58),(R Z4054 u45 45),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3795,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1429,Z4124,Z1429,Z1429⟩,(R u121 Z2102 121),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3226,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z3935,Z951,Z951⟩,(R u128 Z1617 128),(R Z2274 u76 76)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3425,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1146 71),Z4002,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1778,Z2427⟩,⟨⟨Z553,Z3654,Z553,Z553⟩,⟨Z1334,Z4071,Z1334,Z1334⟩,(R u70 Z1949 70),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z781,Z3837,Z781,Z781⟩,⟨(R Z1478 u125 125),Z4142,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2154,Z2819⟩⟩,⟨⟨⟨Z161,(R u128 (R u120 Z3299 120) 128),Z161,Z161⟩,⟨Z1004,Z3952,Z1004,Z1004⟩,(R u1 Z1655 1),Z2341⟩,⟨⟨(R u65 Z411 65),Z3486,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1210,(R Z4020 u76 76),Z1210,Z1210⟩,(R u52 Z1807 52),(R Z2460 u64 64)⟩,⟨⟨Z633,Z3707,Z633,Z633⟩,⟨(R Z1372 u123 123),Z4089,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1991 71),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u65 Z832 65),Z3876,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1511,Z4165,Z1511,Z1511⟩,Z2188,Z2843⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3324,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1051 u69 69),Z3968,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,Z2365⟩,⟨⟨Z466,Z3566,Z466,Z466⟩,⟨(R u121 Z1257 121),Z4037,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1858,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z676 70),Z3758,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1402,Z4106,Z1402,Z1402⟩,(R u120 Z2045 120),Z2742⟩,⟨⟨Z884,Z3901,Z884,Z884⟩,Z1533,Z2224,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3168,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,(R Z3921 u45 45),Z929,Z929⟩,Z1572,Z2250⟩,⟨⟨(R u71 Z311 71),Z3382,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,(R Z3990 u32 32),Z1105,Z1105⟩,Z1747,Z2409⟩,⟨⟨(R Z522 u76 76),Z3611,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1303,Z4058,Z1303,Z1303⟩,(R u6 Z1921 6),(R u52 Z2595 52)⟩,⟨⟨(R u71 Z726 71),Z3805,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1450,Z4129,Z1450,Z1450⟩,(R u121 Z2109 121),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3234 u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z3940,Z978,Z978⟩,(R u128 Z1626 128),Z2306⟩,⟨⟨(R u1 Z377 1),Z3434,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1153 71),Z4006,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1786,Z2432⟩,⟨⟨Z609,Z3670,Z609,Z609⟩,⟨(R Z1346 u59 59),Z4076,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1958,(R u52 Z2650 52)⟩,⟨⟨(R Z791 u76 76),Z3858,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨Z1486,Z4147,Z1486,Z1486⟩,(R Z2164 u122 122),Z2824⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u128 (R u120 Z3305 120) 128),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1025 u5 5),Z3956,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2346⟩,⟨⟨Z424,Z3500,Z424,Z424⟩,⟨(R u57 Z1225 57),(R Z4024 u76 76),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1829,(R u128 Z2469 128)⟩,⟨⟨(R u6 Z644 6),Z3715,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1377,(R (R Z4093 u32 32) u45 45),Z1377,Z1377⟩,(R u71 Z2000 71),Z2706⟩,⟨⟨Z847,Z3880,Z847,Z847⟩,Z1516,(R Z2195 u59 59),Z2847⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3331,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z3974,Z1057,Z1057⟩,Z1718,Z2372⟩,⟨⟨Z474,Z3572,Z474,Z474⟩,⟨Z1263,Z4041,Z1263,Z1263⟩,Z1881,(R u52 Z2545 52)⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,⟨Z1408,Z4111,Z1408,Z1408⟩,Z2059,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z894,Z3905,Z894,Z894⟩,Z1547,Z2228,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3181 u58 58) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z3925,Z937,Z937⟩,Z1578,Z2255⟩,⟨⟨Z315,Z3388,Z315,Z315⟩,⟨(R u7 Z1124 7),Z3994,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1760,Z2413⟩,⟨⟨Z530,Z3633,Z530,Z530⟩,⟨(R Z1317 u122 122),Z4063,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1926,Z2606⟩,⟨⟨(R u71 Z732 71),Z3817,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1456,(R Z4133 u45 45),Z1456,Z1456⟩,Z2130,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3247 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z985,(R Z3944 u76 76),Z985,Z985⟩,(R u128 Z1632 128),Z2320⟩,⟨⟨(R u1 Z386 1),Z3445,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4012,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1797,Z2436⟩,⟨⟨Z616,Z3689,Z616,Z616⟩,⟨Z1353,Z4080,Z1353,Z1353⟩,(R u7 Z1971 7),(R u52 Z2657 52)⟩,⟨⟨(R u1 Z802 1),Z3862,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1491,Z4152,Z1491,Z1491⟩,(R Z2168 u122 122),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u128 (R u120 Z3310 120) 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1034,Z3960,Z1034,Z1034⟩,(R u65 Z1684 65),Z2356⟩,⟨⟨Z433,Z3517,Z433,Z433⟩,⟨(R u57 Z1232 57),(R Z4029 u76 76),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1836,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3721,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1384,(R Z4097 u32 32),Z1384,Z1384⟩,Z2005,Z2721⟩,⟨⟨Z863,Z3884,Z863,Z863⟩,Z1520,Z2205,(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3339,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1074 6),Z3978,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,Z2379⟩,⟨⟨Z481,Z3579,Z481,Z481⟩,⟨Z1274,Z4046,Z1274,Z1274⟩,Z1889,(R u52 Z2553 52)⟩,⟨⟨(R u7 Z695 7),Z3776,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1416,Z4115,Z1416,Z1416⟩,(R u57 Z2074 57),Z2761⟩,⟨⟨Z902,Z3909,Z902,Z902⟩,Z1553,Z2232,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z3106 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,(R Z3914 u32 32),Z913,Z913⟩,Z1563,Z2237⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3359,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),Z3983,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1733,Z2388⟩,⟨⟨Z496,Z3593,Z496,Z496⟩,⟨(R Z1291 u58 58),Z4051,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1901 u69 69),Z2586⟩,⟨⟨(R u7 Z704 7),Z3789,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1426 u76 76),Z4121,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R u121 Z2096 121),(R u120 Z2780 120)⟩⟩,⟨⟨⟨Z35,(R (R Z3209 u122 122) u125 125),Z35,Z35⟩,⟨Z948,Z3930,Z948,Z948⟩,Z1584,Z2270⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),Z3999,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1774,Z2422⟩,⟨⟨Z550,Z3645,Z550,Z550⟩,⟨Z1322,(R Z4068 u45 45),Z1322,Z1322⟩,(R u70 Z1944 70),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z760 u32 32),Z3830,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1475,(R Z4139 u45 45),Z1475,Z1475⟩,(R Z2143 u58 58),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 (R u120 Z3295 120) 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1001 u116 116),Z3949,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1649 1),(R Z2328 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u120 Z1202 120),(R Z4017 u76 76),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u52 Z1802 52),(R Z2456 u64 64)⟩,⟨⟨(R Z627 u69 69),Z3701,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,Z4085,Z1365,Z1365⟩,(R u7 Z1978 7),(R (R u52 Z2668 52) u56 56)⟩,⟨⟨(R u65 Z824 65),Z3873,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1508,Z4159,Z1508,Z1508⟩,Z2181,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3320,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,Z3965,Z1043,Z1043⟩,Z1704,Z2361⟩,⟨⟨Z453,Z3550,Z453,Z453⟩,⟨(R u121 Z1251 121),Z4034,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1850 u116 116),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z670 70),Z3749,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4103,Z1395,Z1395⟩,(R Z2034 u56 56),Z2726⟩,⟨⟨Z878,Z3897,Z878,Z878⟩,Z1530,(R Z2221 u123 123),(R u128 (R u120 Z2900 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3118 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3918,Z925,Z925⟩,Z1567,Z2241⟩,⟨⟨(R u71 Z308 71),Z3376,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z3987,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1744,Z2399⟩,⟨⟨Z516,Z3606,Z516,Z516⟩,⟨(R Z1295 u58 58),Z4055,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3799,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1430,Z4125,Z1430,Z1430⟩,(R u121 Z2104 121),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3231,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z954,Z3936,Z954,Z954⟩,Z1618,(R Z2275 u76 76)⟩,⟨⟨Z368,Z3427,Z368,Z368⟩,⟨(R u71 Z1148 71),Z4003,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1780,Z2429⟩,⟨⟨Z580,Z3656,Z580,Z580⟩,⟨Z1339,Z4072,Z1339,Z1339⟩,(R u70 Z1950 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z786 u76 76),Z3840,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨(R Z1479 u125 125),Z4144,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2156,Z2820⟩⟩,⟨⟨⟨Z163,(R u128 (R u120 Z3301 120) 128),Z163,Z163⟩,⟨Z1017,(R Z3953 u32 32),Z1017,Z1017⟩,(R u1 Z1656 1),Z2342⟩,⟨⟨(R u65 Z412 65),Z3489,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1216,(R Z4021 u76 76),Z1216,Z1216⟩,Z1821,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1373 u123 123),(R Z4090 u32 32),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1993 71),Z2700⟩,⟨⟨(R u65 Z835 65),Z3877,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1512,Z4166,Z1512,Z1512⟩,(R Z2191 u59 59),Z2844⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3325,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z3969,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1715,Z2366⟩,⟨⟨(R Z468 u76 76),Z3568,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u121 Z1258 121),Z4038,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R (R Z1874 u5 5) u45 45),Z2511⟩,⟨⟨(R u70 Z677 70),Z3759,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1403,Z4107,Z1403,Z1403⟩,Z2048,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z886,Z3902,Z886,Z886⟩,Z1534,Z2225,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3178,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,(R Z3922 u45 45),Z931,Z931⟩,Z1573,Z2251⟩,⟨⟨(R u71 Z312 71),Z3384,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z3991,Z1110,Z1110⟩,Z1748,Z2410⟩,⟨⟨(R Z524 u76 76),Z3613,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1306,Z4060,Z1306,Z1306⟩,(R u6 Z1923 6),(R u52 Z2598 52)⟩,⟨⟨(R u71 Z727 71),Z3806,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1451,Z4130,Z1451,Z1451⟩,Z2117,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3235 u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z979,Z3941,Z979,Z979⟩,(R u128 Z1628 128),Z2307⟩,⟨⟨(R u1 Z379 1),Z3437,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4009,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1789,Z2433⟩,⟨⟨Z610,Z3675,Z610,Z610⟩,⟨(R Z1347 u59 59),(R Z4077 u32 32),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1965 7),(R u52 Z2651 52)⟩,⟨⟨Z792,Z3859,Z792,Z792⟩,⟨Z1487,Z4148,Z1487,Z1487⟩,Z2165,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 (R u120 Z3307 120) 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1027 u5 5),Z3957,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1675 65),Z2348⟩,⟨⟨Z425,Z3501,Z425,Z425⟩,⟨(R u57 Z1226 57),(R Z4025 u76 76),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1830,(R u128 Z2475 128)⟩,⟨⟨(R u6 Z647 6),Z3716,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1378,(R Z4094 u32 32),Z1378,Z1378⟩,(R u71 Z2002 71),Z2707⟩,⟨⟨Z854,Z3881,Z854,Z854⟩,Z1517,Z2198,Z2849⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3333,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),Z3975,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1720,Z2374⟩,⟨⟨Z477,Z3574,Z477,Z477⟩,⟨Z1269,Z4042,Z1269,Z1269⟩,Z1883,Z2547⟩,⟨⟨(R u7 Z688 7),Z3767,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1410,Z4112,Z1410,Z1410⟩,Z2064,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z896,Z3906,Z896,Z896⟩,Z1549,Z2229,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3182 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z3926,Z939,Z939⟩,Z1579,Z2257⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3390,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1126 7),Z3995,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,Z2415⟩,⟨⟨Z531,Z3635,Z531,Z531⟩,⟨(R Z1318 u122 122),(R Z4064 u32 32),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1935 70),Z2607⟩,⟨⟨Z735,Z3818,Z735,Z735⟩,⟨Z1457,(R Z4134 u45 45),Z1457,Z1457⟩,Z2135,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z988,Z3945,Z988,Z988⟩,Z1634,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u120 Z1193 120),Z4013,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1798,Z2439⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,⟨Z1354,(R Z4081 u45 45),Z1354,Z1354⟩,(R u7 Z1973 7),(R u52 Z2661 52)⟩,⟨⟨(R u1 Z804 1),Z3863,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1499,Z4153,Z1499,Z1499⟩,(R Z2169 u122 122),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3313 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1035,(R Z3961 u45 45),Z1035,Z1035⟩,(R Z1687 u113 113),Z2357⟩,⟨⟨Z434,Z3519,Z434,Z434⟩,⟨(R u57 Z1234 57),(R Z4030 u76 76),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1838,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1385,(R Z4099 u32 32),Z1385,Z1385⟩,Z2011,Z2722⟩,⟨⟨Z868,Z3885,Z868,Z868⟩,Z1525,Z2214,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3341,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1076 6),(R Z3979 u76 76),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,Z2380⟩,⟨⟨Z484,Z3582,Z484,Z484⟩,⟨Z1275,Z4047,Z1275,Z1275⟩,Z1890,(R u52 Z2554 52)⟩,⟨⟨(R u7 Z697 7),Z3778,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1419,Z4116,Z1419,Z1419⟩,(R u57 Z2078 57),Z2762⟩,⟨⟨Z903,Z3910,Z903,Z903⟩,(R Z1555 u32 32),Z2233,Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
