import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2466075 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125356405981236) (lf 286725) (lf 286725)) (lf 4094009387) (lf 6375989319) (lf 140754468700348)) (node (lf 270353) (lf 103915996881045) (lf 122610379350171) (lf 3244337)) (node (lf 102815008776339) (lf 68723570810909) (lf 1603336999258325028) (lf 3309933)) (node (lf 11476983971) (lf 117111747322053) (lf 130307900350669) (lf 1187975))) (node (node (node (lf 1089541) (lf 119860189937736) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 5436448841) (lf 3260675)) (node (lf 10403094675) (lf 8120639541) (lf 68725718605853) (lf 3350935)) (node (lf 6241624093) (lf 8523341883) (lf 132506789388489) (lf 3449251)) (node (lf 99517413531813) (lf 44535120453701) (lf 62129856929839) (lf 1106040))) (node (node (node (lf 6198790635083801870468) (lf 131956697071716) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 6241820741) (lf 3211535)) (node (lf 99516339658901) (lf 12416516248) (lf 1135028616763637916) (lf 3342667)) (node (lf 4228112411) (lf 4228358193) (lf 13355929156955920744490) (lf 3506559)) (node (lf 95668787273862) (lf 129207314800843) (lf 131957436039342) (lf 15302008932))) (node (node (lf 385041) (lf 132503030849705) (lf 991305) (lf 3277083)) (node (lf 720660063086346376) (lf 104466155389082) (lf 761937) (lf 3490145)) (node (lf 2214846489) (lf 13624729795) (lf 68726792478797) (lf 14630469637)) (node (lf 10994736874783114616866) (lf 14027432139) (lf 8892402629997261095088) (lf 10201530392)))) (node (node (node (node (lf 548899) (lf 138550545711156) (lf 548899) (lf 548899)) (lf 7315267629) (lf 14027448523) (lf 210015244632158)) (node (lf 1319057) (lf 103366241058964) (lf 122060556427418) (lf 3391797)) (node (lf 837756402579759250) (lf 139100906021037) (lf 130307497435301) (lf 3408241)) (node (lf 55528894275619) (lf 7822338331541218279556) (lf 139104396091621) (lf 12080701492))) (node (node (node (lf 1122437) (lf 138551887888456) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 132505178595529) (lf 3416479)) (node (lf 29138736029715) (lf 8120639529) (lf 8389369933) (lf 3522881)) (node (lf 14832345243) (lf 8523341871) (lf 131957033566408) (lf 3219847)) (node (lf 6641602578041397330052) (lf 128107132035269) (lf 69826572574767) (lf 10201735192))) (node (node (node (lf 368669) (lf 131957099724906) (lf 368669) (lf 368669)) (lf 12819226791) (lf 14765695124) (lf 3326223)) (node (lf 6641530511650192507012) (lf 11584834534455804051498) (lf 6376087583) (lf 3211601)) (node (lf 86441664369572614550798358) (lf 1441185969645944864) (lf 130857723322538) (lf 1187845)) (node (lf 31338833174565) (lf 1053962173398221003) (lf 1657386792662171728) (lf 983057))) (node (node (lf 9961593105864873607174) (lf 3959857203) (lf 1794139) (lf 3178789)) (node (lf 1269787) (lf 8389107771) (lf 7181475939) (lf 3424613)) (node (lf 88521290514576) (lf 55530505150531) (lf 62129722662957) (lf 15704342533)) (node (lf 129204227498147) (lf 14027432133) (lf 811059) (lf 102265856147496)))) (node (node (node (node (lf 1597573) (lf 119859250413626) (lf 1597573) (lf 1597573)) (lf 11879686315) (lf 14966972619) (lf 1720444884026638398)) (node (lf 1543675923) (lf 1396149973103820838) (lf 1810525) (lf 3359031)) (node (lf 2214830107) (lf 851282596235411612) (lf 129757741613220) (lf 3539313)) (node (lf 55528894341157) (lf 8412670172896167501956) (lf 139104396091565) (lf 14228185172))) (node (node (node (lf 188423) (lf 128657088397396) (lf 188423) (lf 188423)) (lf 4228243499) (lf 5704933443) (lf 3383707)) (node (lf 83417800140907063963435012) (lf 8120639541) (lf 121510733455565) (lf 3195205)) (node (lf 14832607389) (lf 8523341883) (lf 1925227) (lf 3441021)) (node (lf 3154452519) (lf 1044949476249731208) (lf 69826438324303) (lf 12482723857))) (node (node (node (lf 1286289) (lf 16107110512) (lf 1286289) (lf 1286289)) (lf 1450033) (lf 1826967) (lf 3277077)) (node (lf 2080579607) (lf 11584834533905444192282) (lf 69825364451359) (lf 3424597)) (node (lf 14966595743) (lf 4765294659) (lf 1941613) (lf 11274616837)) (node (lf 8560118005452542083208) (lf 5167996997) (lf 141303419363561) (lf 1187966))) (node (node (lf 1302663) (lf 417827) (lf 51133398212635) (lf 3522857)) (node (lf 50031738740763) (lf 68723570860077) (lf 811075) (lf 3408231)) (node (lf 3422855203) (lf 55531042086981) (lf 68726792429613) (lf 983045)) (node (lf 129205167055019) (lf 15906611405) (lf 2072701) (lf 128654135607336)))) (node (node (node (node (lf 1335443) (lf 12483231802) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 1712209) (lf 3187075)) (node (lf 1812127763) (lf 1515577) (lf 6241869853) (lf 3359035)) (node (lf 2214830101) (lf 1135011022027194524) (lf 196819964149830) (lf 3252619)) (node (lf 99517145063587) (lf 5302198343) (lf 1957999) (lf 15704342535))) (node (node (node (lf 1237127) (lf 14228111444) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 12470404363979179180050) (lf 3260685)) (node (lf 117108257235091) (lf 8120639529) (lf 139103053766813) (lf 3162443)) (node (lf 2214846487) (lf 8523341855) (lf 59930564976683) (lf 3383707)) (node (lf 385063) (lf 58829979607107) (lf 132507192090831) (lf 14228267092))) (node (node (node (lf 1679517) (lf 1032312) (lf 1679517) (lf 1679517)) (lf 7583703081) (lf 696345) (lf 3277079)) (node (lf 10671546515) (lf 104466222637226) (lf 778333) (lf 3490139)) (node (lf 12819095703) (lf 6644392003) (lf 62129722712109) (lf 12483338298)) (node (lf 58827026554915) (lf 6241755205) (lf 141303419314353) (lf 119856968712216))) (node (node (lf 1695903) (lf 11363464596172608782372) (lf 12765570287955624935450) (lf 3260715)) (node (lf 120407194837147) (lf 8389107765) (lf 1876069) (lf 3391851)) (node (lf 6644097059) (lf 125907571876035) (lf 139104396091627) (lf 1089662)) (node (lf 1053944578930204834) (lf 5436465223) (lf 141304224653533) (lf 102266661453876))))) (node (node (node (node (node (lf 548869) (lf 128654940913716) (lf 548869) (lf 548869)) (lf 7315234859) (lf 7449731143) (lf 139104060407996)) (node (lf 401425) (lf 103366442524836) (lf 121510733373595) (lf 3260721)) (node (lf 120407194820755) (lf 103916399665325) (lf 13134568224772871192612) (lf 3342701)) (node (lf 93469629776035) (lf 125907840344261) (lf 130307900350637) (lf 10201653272))) (node (node (node (lf 172037) (lf 125357748158536) (lf 172037) (lf 172037)) (lf 8707709976289488486564) (lf 7583965261) (lf 3293443)) (node (lf 10403111059) (lf 466985) (lf 6241820749) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 516143) (lf 132506789388457) (lf 3473785)) (node (lf 125905692598437) (lf 5436416071) (lf 8523751535) (lf 16912539772))) (node (node (node (lf 7379454313395251101828) (lf 15301804132) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745452199) (lf 12544200348022960848916) (lf 3244303)) (node (lf 117108525703317) (lf 1531963) (lf 1135028616360984732) (lf 3457357)) (node (lf 6375596059) (lf 4094107697) (lf 13355938164155175485482) (lf 3539327)) (node (lf 95668720124038) (lf 129207314768067) (lf 131407344681134) (lf 15704342545))) (node (node (lf 385055) (lf 132503030833321) (lf 598041) (lf 3490077)) (node (lf 828746454143238280) (lf 1548349) (lf 761889) (lf 3514795)) (node (lf 270367) (lf 111063963566275) (lf 68726792478765) (lf 14630821978)) (node (lf 102816082665643) (lf 13758980293) (lf 9445818464107209818288) (lf 138548666662936)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080627764) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 14966989007) (lf 210015244632126)) (node (lf 1450129) (lf 846777897163456660) (lf 999920078253801626) (lf 3424565)) (node (lf 981871590655615122) (lf 139100906021021) (lf 129757943210180) (lf 3441009)) (node (lf 29140078370853) (lf 8412634141899923931268) (lf 132507057823949) (lf 12483354682))) (node (node (node (lf 1220741) (lf 13422805064) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 132505178579145) (lf 3449251)) (node (lf 46732801122323) (lf 8120639513) (lf 8389369885) (lf 3547567)) (node (lf 14832378013) (lf 8523341855) (lf 131957033566376) (lf 3375485)) (node (lf 8412490009117514285188) (lf 128106595131529) (lf 8523735147) (lf 11274616849))) (node (node (node (lf 630813) (lf 15704457322) (lf 630813) (lf 630813)) (lf 16040452263) (lf 14295793812) (lf 3178773)) (node (lf 7822122132367603810436) (lf 11584834534455804051482) (lf 8523604047) (lf 3244369)) (node (lf 10805829787) (lf 1441185969377509408) (lf 1071986469458493610) (lf 1089553)) (node (lf 10920724719606218145828) (lf 1053962173398212802) (lf 1657386792662171696) (lf 1187960))) (node (node (lf 1302673) (lf 3557187619) (lf 52233044189259) (lf 3195173)) (node (lf 32437673631771) (lf 33539064504365) (lf 6778806339) (lf 3457381)) (node (lf 88521290481808) (lf 55531042021443) (lf 68727060930637) (lf 15704563818)) (node (lf 129205167038635) (lf 14832771277) (lf 679987) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 125356808634426) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 16040714443) (lf 2105596)) (node (lf 1812111379) (lf 1396149973103820822) (lf 6241869909) (lf 3408183)) (node (lf 1946378261) (lf 1135011022429913260) (lf 1062977070777794724) (lf 3359091)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 139104127590605) (lf 14630838362))) (node (node (node (lf 319495) (lf 131955623329876) (lf 319495) (lf 319495)) (lf 7449468971) (lf 5704933395) (lf 3178765)) (node (lf 83418980732527781374738436) (lf 66524279119913) (lf 139103053766869) (lf 3342661)) (node (lf 8117414157133615939732) (lf 69823216705583) (lf 61030211084363) (lf 3473789)) (node (lf 3154452519) (lf 1663051) (lf 69826438324271) (lf 12483436602))) (node (node (node (lf 1417361) (lf 138554572243056) (lf 1417361) (lf 1417361)) (lf 3288719401) (lf 14899789974) (lf 3293461)) (node (lf 10256524826167014998022) (lf 105016045559963) (lf 14967070927) (lf 3227993)) (node (lf 10671579287) (lf 5033730115) (lf 62129722712165) (lf 11275378728)) (node (lf 8560118009301034107016) (lf 6241755211) (lf 132507192074417) (lf 92369177608216))) (node (node (lf 1433735) (lf 417811) (lf 50033349713947) (lf 3162411)) (node (lf 50031738707987) (lf 68723570860061) (lf 811043) (lf 3424615)) (node (lf 6644080675) (lf 97926090784102505085681668) (lf 110016382146554406048989228) (lf 1089656)) (node (lf 129205167022243) (lf 8707854109071898132676) (lf 208915598770268) (lf 11275272232)))) (node (node (node (node (lf 1597587) (lf 138550948364346) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 62127843434573) (lf 3195139)) (node (lf 5570224147) (lf 466997) (lf 51133398294605) (lf 3391803)) (node (lf 6241394717) (lf 1564735) (lf 196819964149798) (lf 3375481)) (node (lf 125905424130211) (lf 12027628456416746422278) (lf 7584211051) (lf 15704580202))) (node (node (node (lf 1368199) (lf 14630715482) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 1744981) (lf 3293453)) (node (lf 99516339626131) (lf 8120639513) (lf 139103053717709) (lf 3195211)) (node (lf 4228128799) (lf 12819316910) (lf 61030076801067) (lf 3408255)) (node (lf 96218610196643) (lf 12175256455500821782594) (lf 132507192090799) (lf 14630469649))) (node (node (node (lf 1679533) (lf 16912466044) (lf 1679533) (lf 1679533)) (lf 91882494582086001678942224) (lf 8120868937) (lf 3162395)) (node (lf 1253401) (lf 104466222637210) (lf 6376104017) (lf 3318163)) (node (lf 14966579351) (lf 97322144410151951708749891) (lf 68726792478821) (lf 13422862408)) (node (lf 58827831894059) (lf 7315497029) (lf 132506789224625) (lf 125354526933016))) (node (node (lf 1695919) (lf 11363464596172608782356) (lf 12765561280206010400794) (lf 3309867)) (node (lf 102814874558611) (lf 8389107757) (lf 59930162520101) (lf 3441003)) (node (lf 6644129827) (lf 117111747289283) (lf 132507057873101) (lf 139271)) (node (lf 1417261) (lf 6376005711) (lf 141304224522429) (lf 109963242962996))))) (node (node (node (node (node (lf 286739) (lf 131953475846196) (lf 286739) (lf 286739)) (lf 3288703013) (lf 7449862223) (lf 1153060608667254972)) (node (lf 663569) (lf 103366442524820) (lf 122610245001371) (lf 3309873)) (node (lf 120409073901723) (lf 103916399665309) (lf 1603340847750348836) (lf 3285391)) (node (lf 1351717) (lf 125908377215173) (lf 139104127639757) (lf 11274616839))) (node (node (node (lf 303109) (lf 128656283091016) (lf 303109) (lf 303109)) (lf 1433647) (lf 7583965257) (lf 3326211)) (node (lf 84672462880915) (lf 466969) (lf 8389369941) (lf 3408193)) (node (lf 10537361557) (lf 516127) (lf 128108474212521) (lf 3539321)) (node (lf 125906229469349) (lf 128106595147973) (lf 7584211023) (lf 1032199))) (node (node (node (lf 237585) (lf 138553766936676) (lf 237585) (lf 237585)) (lf 12819226795) (lf 121510330671253) (lf 3260687)) (node (lf 117110136316053) (lf 33539064422427) (lf 1826911) (lf 3490127)) (node (lf 6375596055) (lf 1441185969646010416) (lf 131407411765419) (lf 1105925)) (node (lf 1384489) (lf 981897982156300482) (lf 1974385) (lf 15704662122))) (node (node (lf 647199) (lf 797232803100295312) (lf 991257) (lf 3522847)) (node (lf 828750302635278472) (lf 4094124085) (lf 1585318752055590944) (lf 3375461)) (node (lf 270365) (lf 1613893) (lf 68727060930661) (lf 15301640197)) (node (lf 129204361732267) (lf 14832738507) (lf 9445818464106941382832) (lf 10201579544)))) (node (node (node (node (lf 1204357) (lf 109963645616186) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 16040730831) (lf 210015244501054)) (node (lf 1712273) (lf 4228325415) (lf 120960977551514) (lf 3473717)) (node (lf 981886983952629915) (lf 139100905971885) (lf 129757943210148) (lf 3457393)) (node (lf 55528357437477) (lf 8412670170696942895236) (lf 132507057823917) (lf 13422878792))) (node (node (node (lf 1351813) (lf 119860995244116) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 941365585509941392) (lf 3482023)) (node (lf 29139004497941) (lf 3825639465) (lf 68725718556749) (lf 3424579)) (node (lf 12684861589) (lf 4228341807) (lf 128108407095464) (lf 3391869)) (node (lf 1368103) (lf 1044949476249747652) (lf 7449960527) (lf 11275477032))) (node (node (node (lf 630829) (lf 138554169589866) (lf 630829) (lf 630829)) (lf 16040583343) (lf 120960574849172) (lf 3195157)) (node (lf 7822230220957683957892) (lf 11584834534455803985946) (lf 8523603999) (lf 3277139)) (node (lf 10805829783) (lf 1441184869865881632) (lf 129758144315562) (lf 1187973)) (node (lf 128104447402149) (lf 1679437) (lf 1657386792661942320) (lf 16912621692))) (node (node (lf 1433745) (lf 3557187603) (lf 51133398278219) (lf 3227941)) (node (lf 50029859676187) (lf 33539064504349) (lf 6778806307) (lf 3539301)) (node (lf 2617548835) (lf 55530505183301) (lf 68727060930605) (lf 16107044869)) (node (lf 102816082649251) (lf 14832738501) (lf 203416228479026) (lf 119858042454056)))) (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 16040845519) (lf 2105584)) (node (lf 3422724115) (lf 1396146674166186006) (lf 6241869901) (lf 3424567)) (node (lf 4093878299) (lf 1135011022429913244) (lf 7449894951) (lf 3391859)) (node (lf 88255274378863047984037892) (lf 43435608825923) (lf 139104127590573) (lf 15301640199))) (node (node (node (lf 581639) (lf 14228062292) (lf 581639) (lf 581639)) (lf 4228243495) (lf 6107586627) (lf 3195149)) (node (lf 86321931657363) (lf 66524279119897) (lf 121510733455517) (lf 3211591)) (node (lf 1302559) (lf 69823216705567) (lf 61030211084331) (lf 3539325)) (node (lf 335911) (lf 58829979623499) (lf 8523735119) (lf 13422960712))) (node (node (node (lf 1679505) (lf 16107159664) (lf 1679505) (lf 1679505)) (lf 7583703087) (lf 696393) (lf 3211543)) (node (lf 87421443301523) (lf 103916399583387) (lf 14967070879) (lf 3391835)) (node (lf 12819095707) (lf 5570601027) (lf 68727060930667) (lf 12080685108)) (node (lf 1400875) (lf 7315497035) (lf 141303419347177) (lf 109961363914776))) (node (node (lf 1695879) (lf 3959840803) (lf 12765570287955625001034) (lf 3195179)) (node (lf 10404224882845128286226) (lf 4094074925) (lf 7181459523) (lf 3457383)) (node (lf 2886000675) (lf 112713432342723) (lf 110016824881924623227781164) (lf 16912523388)) (node (lf 837765199746654370) (lf 1695823) (lf 208915598770236) (lf 138549740404776)))) (node (node (node (node (lf 1597603) (lf 12483280954) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 5436465225) (lf 3219847)) (node (lf 3422773267) (lf 3825639465) (lf 68725718605909) (lf 3440955)) (node (lf 4093878293) (lf 516155) (lf 196819158614054) (lf 3408249)) (node (lf 99517413499043) (lf 13490512067) (lf 69826572574827) (lf 16107233392))) (node (node (node (lf 1630343) (lf 14630764634) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 5704933445) (lf 3326221)) (node (lf 117108525670547) (lf 101716973658265) (lf 139103053717661) (lf 3244363)) (node (lf 6375612447) (lf 12819316894) (lf 13355938164705535475786) (lf 3441023)) (node (lf 783718705347707014) (lf 12175328513094859710530) (lf 131957436268750) (lf 14630920282))) (node (node (lf 918828892453732484) (lf 97318524526761) (lf 5704851481) (lf 3195163)) (node (lf 18143619768341) (lf 855787295844155546) (lf 6376103969) (lf 3375457)) (node (lf 14966841503) (lf 13356277955) (lf 59930565189709) (lf 14227767301)) (node (lf 58827831861283) (lf 7315628109) (lf 9445818464107210014928) (lf 128653061865496))) (node (node (lf 927837191354318982) (lf 11363446580124630417428) (lf 12765570287405265141786) (lf 3178801)) (node (lf 120407060603027) (lf 8389107741) (lf 1603340847750594628) (lf 3457387)) (node (lf 87650737709102135901454371) (lf 125907840311491) (lf 132507057873069) (lf 1187847)) (node (lf 3288703019) (lf 5302214727) (lf 140754468831452) (lf 116560312827956))))) (node (node (node (node (node (lf 548883) (lf 12080578612) (lf 548883) (lf 548883)) (lf 4094042157) (lf 100949364644900102929465414) (lf 69826438225983)) (node (lf 1187977) (lf 101167217803412) (lf 122060556427466) (lf 3375413)) (node (lf 120409073868947) (lf 139100906021045) (lf 128108474179749) (lf 3375473)) (node (lf 29139809902627) (lf 125908377247941) (lf 139104127639725) (lf 11275395112))) (node (node (node (lf 565253) (lf 13422755912) (lf 565253) (lf 565253)) (lf 3288719403) (lf 101553901283135817486237712) (lf 3350935)) (node (lf 1220629) (lf 991289) (lf 6241820701) (lf 3440961)) (node (lf 12684861595) (lf 1040447) (lf 132506789159081) (lf 3187075)) (node (lf 125906229502117) (lf 110514274869385) (lf 7584210991) (lf 1106046))) (node (node (node (lf 368645) (lf 15301853284) (lf 368645) (lf 368645)) (lf 16040452267) (lf 14765695172) (lf 3293455)) (node (lf 117110136348821) (lf 32439015923739) (lf 8523604059) (lf 3178833)) (node (lf 6375858207) (lf 1441185969646010400) (lf 130857723322570) (lf 139269)) (node (lf 26940786663461) (lf 1053955576194228418) (lf 62129856946225) (lf 16107315312))) (node (node (lf 647215) (lf 434227) (lf 1549304248150851608) (lf 3522851)) (node (lf 828750302635262088) (lf 4094124061) (lf 827491) (lf 3391845)) (node (lf 270361) (lf 55530236715075) (lf 62129722662989) (lf 15301910628)) (node (lf 102815948431523) (lf 15906480331) (lf 9445818463007429755056) (lf 98967321215016)))) (node (node (node (node (lf 1335429) (lf 116560715481146) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 13893198023) (lf 1720444884026638398)) (node (lf 1204243) (lf 3422871575) (lf 122060489179290) (lf 3522869)) (node (lf 981886983818403986) (lf 139100905971869) (lf 127558718357668) (lf 3482023)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 139104396091597) (lf 14227767303))) (node (node (node (lf 1613957) (lf 125358553464916) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 6107603027) (lf 3547567)) (node (lf 46732801187861) (lf 3825639449) (lf 68725718556701) (lf 3178821)) (node (lf 14832345237) (lf 4228341791) (lf 131957033337000) (lf 3416479)) (node (lf 2751782947) (lf 936859236700815496) (lf 7449960495) (lf 12080783412))) (node (node (node (lf 9887797121271134814212) (lf 15704506474) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8781505959783715651750) (lf 120960574849172) (lf 3227925)) (node (lf 1237015) (lf 11584825526706189451290) (lf 69825364451407) (lf 3391829)) (node (lf 12819112095) (lf 1597507) (lf 130857655943338) (lf 10201636888)) (node (lf 97318121808009) (lf 5436448843) (lf 1657386792527724592) (lf 1032209))) (node (node (lf 1695889) (lf 483379) (lf 51133398278171) (lf 3309861)) (node (lf 50031738724379) (lf 68723570860085) (lf 876643) (lf 3359079)) (node (lf 2885984291) (lf 55531042054213) (lf 68726792429645) (lf 16107217008)) (node (lf 129204361715875) (lf 15906480325) (lf 25233924152) (lf 125355600674856)))) (node (node (node (node (lf 1597575) (lf 131953878499386) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 8781650092566125297862) (lf 3162371)) (node (lf 5570207763) (lf 1396149973103722518) (lf 8389369947) (lf 3473719)) (node (lf 6241361947) (lf 1135011022429847708) (lf 7449665575) (lf 3424627)) (node (lf 95119098552483) (lf 4899528771) (lf 8855504637150434525356) (lf 15301927012))) (node (node (node (lf 1122439) (lf 138552693194836) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 6107586579) (lf 3244301)) (node (lf 99516071190675) (lf 3825541145) (lf 139103053766861) (lf 3342663)) (node (lf 2214846491) (lf 8523341871) (lf 59930565173291) (lf 3359103)) (node (lf 319523) (lf 58829979639883) (lf 8523735087) (lf 14227767313))) (node (node (node (lf 1417373) (lf 16912449656) (lf 1417373) (lf 1417373)) (lf 7583703085) (lf 991317) (lf 3227927)) (node (lf 10268893331) (lf 105015911211163) (lf 122610177917086) (lf 3440987)) (node (lf 14966579355) (lf 5033746499) (lf 62129722712141) (lf 12482723845)) (node (lf 58827831877675) (lf 7315529805) (lf 141303419314385) (lf 116558433779736))) (node (node (lf 1433759) (lf 1482805) (lf 12765570287955625000986) (lf 3244331)) (node (lf 10404368998033204142098) (lf 4094074909) (lf 7181459491) (lf 3359083)) (node (lf 3422871587) (lf 117111478853827) (lf 132507057873125) (lf 1032197)) (node (lf 1053937981860438178) (lf 5436465227) (lf 208915598639164) (lf 11275321384)))) (node (node (node (node (lf 873787397950718084) (lf 116561655005256) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 7583965263) (lf 3227907)) (node (lf 5570256915) (lf 3825639449) (lf 68725718605901) (lf 3522875)) (node (lf 6241361941) (lf 4228341791) (lf 196819963920422) (lf 3424633)) (node (lf 125906229436579) (lf 927851487757353094) (lf 62129856929871) (lf 983047))) (node (node (node (lf 110512261243017) (lf 128658162139236) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 51132995624981) (lf 3162383)) (node (lf 117110136283283) (lf 12416614568) (lf 995415378645057692) (lf 3293515)) (node (lf 2080595991) (lf 12819218590) (lf 13355938164705535475754) (lf 3473791)) (node (lf 92370185240710) (lf 129207314784459) (lf 131957436268718) (lf 15301640209))) (node (node (lf 253969) (lf 132503030849709) (lf 8120868889) (lf 3244315)) (node (lf 3825410069) (lf 103366643761306) (lf 778273) (lf 3408225)) (node (lf 1318945) (lf 13624713411) (lf 59930565189677) (lf 14228168788)) (node (lf 10994520702001000833058) (lf 100344827939109294114947140) (lf 9445818464107210014896) (lf 131951596797976))) (node (node (lf 1187857) (lf 11363464594523139899412) (lf 122610379350219) (lf 3211569)) (node (lf 120409073885339) (lf 68723570810925) (lf 1603340847750594596) (lf 3178861)) (node (lf 11476967587) (lf 125908377182403) (lf 139104127639781) (lf 1105937)) (node (lf 3020251173) (lf 6375989323) (lf 140754468831420) (lf 119858847760436))))))
set_option maxRecDepth 524288 in
private def p2466075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15602a87ca8deb26f439f46918aca270a02ac9cf054e1f44193805489af13bc2d5898e80ab260406787cd0fa226c43e3805509ae0234045878100de12442f7871d0e461c7c397870f0e421cb437a873d0be6182c2a885990b5617843e285470786114c1c9839f0a4e26cc4bc4297852e239c34849818f9a01b40358491067e0a9c4eb87b3132626024ebc8d104de1cc434a829293030a9c3e8805509220b6c24189810bdd21ee273856510f526c64e787cd0b8a01b403787d10b82168c4eb85ef13621ee24ebc05509221c7438f872f0e421cb439e89bb0be617dc30588710f8a1544171831b0f66151c24182da939f015425987b988ae1ee202ac05100aa273c25f49d5864e168c30589d38e7a1c8438f89d1854e17ba4e7c7cb0f7a1f444d888e4939b131c4e5c32713930a9c47948e5898e23924e3c71f0e421cf449149c589ce168c456c5ed0c1222b438b49c38be61cc439086f3120927064d388d093030c9c38e871f0e5e1c84396873d0be625243058551130126fe23087ca8e1b1c3c38649098a422422321c64300d126f638786f50a311b8637186e0937715542f949698036041c4b446f78dee14fa4dcc9a7128126de2b284fc936b0bbc2fb49b38a42139c3e048658bde1594432499385c6255e4d385f68c63139c4ab44d793261314248806f00d6135c24086308e6f1cdc39cc7390e0d18c63e687d100da01ac19f89230e6e18c439585f705c60ba416d87b293630224043829905420aac3d787a9018a039a4d7c9250bed26b62f989ab924a18224d4c8650bdd269e4708730932f17bc4cb871a8dbf232c36f4993932601bc03584b309ad26962cd84ef0a31268e1338278933b029c4ce499f857217bc4cf871a93430afc06282c0933f18c4377898e933b0d94225499b831e2282315c6f30c56266639e8608932f18c439b89958b4618224c9c7b908ae1f2a4c8c7370c621c6c2f787ca931f06d428d498d864e248c4c5c29113131cf434ac7210d29261e39e89858e421bca4c1c2a10bdd26062cc85470f8925fe153897d898a239647286310e6e248a4bdc2e505951c4e31887130bd925e628e81b50f5925de17185f692eb09642e549738b3a18224b8c4b3090d25be44684fe92db16ac304496b89d213fa4b4c3c7091d259e19088c68d531d0c1a3862f8c5e1aa24b2c5ab0a31258e431895292c309bc149495f838e172a431c8630dd1257621285c88b9f10942e7495b8b56146a4acc36d09f9255e0da851c92ab13a42ae837109f9254e2ad85f492a313a44a7c55309f9186e394861a8c6b18d4034494d84ce0a4a4a5c5430a7e0f541dd49498b5624aa4a3c2e5068d2516158826905ca09e2319c633009d2196432871e90f70dbc27e46198c3221ea4a1c55b0be5250617c85f6927f0dbc49ec4fd10ca1ba249dc1d703ba11dc23a80ef01e60ee41da88788d731c9c35c431586be0f8c1c74313862a015c18949398e5618c439b8870926f22441e2493587da0e22499c3ed071d24c6263883a910712e4441492f8e4617ba344c4c5124518a63148688925b087402e492b864e182a314c62912531c742f749278be6249645d872a92470c9c306492189be0d2a48fc1a5123b148c2864649834a148c2bb850c8c4f01a4313864892370bbc165491992161d9248bc4c50c1924562c5805c8ce318bc33849138b6a1822488c8bb0dc9243e48385f6921b1cdc31886e50a01242e0138025116124261c2850a8b23163c2c8490790c61a2a482c5a31207139c28c490189ce168c28d46dd8c1222ec36e48ff849201f247ec8fb0d49230646085ee91f71cbc34448f991d21822373c72f0dcd16462c8805c917f17bc2d188be91ef22b430548f58b46182a479c8e90c1923c61c0844691df1a4439c86a291db18ac38f465b8e4e196a475c60b11d31cdc473c63111cb1c6c2f748e38e3e1c8435348e18c561c7c2f748df82ba0cfa46ec60d080a182a320c06901ee190432ec7290cb9236e31887370c19236618382da91af0a0428848d58e6e18c438385ca91a70694292850c91a30ba42fb48cf89a60f0424748cd8b2a0172465c72f0e5923264398686918f131c30648c58c621cdc30548c38786123a347c62f0d1d230638e872f0d1209f2367c72f0d9d1a36316868c917f182c45ec71b11771ce439b48b9914a1c6a45bc71f0e421c2a45ac4970bed22ce1cc85189163139c28046998c621a62457c57f0bfd22b6390873c915713bc2f6488b91161a22454c42f0eb9229e33086798e0a19e2452c7390ddd228e1f6805c9143139c27f489f817e1122448c3e51121227613387370e7a18c431586870d461a5413d834701ba0a4a44dc22703bd2266287850d07de163402e489789d2154c29f489589d2156c436853d0def1cac39c86f6912713a42a1489187ce17f2447c1e305b92236373888b8e5e1c72444c2910a361a5e34b88878e1e1bd2375c107091118b631686ea910b06d41484883896e0172440c30b0b0921fe2a4854f04420f9c02e46358c821876027861d0c6921f62cd851a90f7185c00548798016013c30b87270c6521de14888758e3621ce39c86908b0b161c2c2805c90e30cc4305486f8aca21b617c85f490d706dc0dc8869801601a430d87290c81219e320806890cb17cc431c62b0e6121862f685ef0e261ce438d485f86be151a42ec0c50895) (ReplayFast.packedGroup 6 0x18bc134832105ca044251dc18f0c52239a464c73d0d1609ec05384488c832324429425384661902088c27b05960d1450583470126044412980b30c9e190a51cc411132528de32282ca946b12cc2244a33856623a2322c6450e8528c641c8a2f88ae2162516c4571059128e25384a30c390bae13482ea9193168c438471791921c5a515c43108661862514c7eb144f115c3f94a25886e187a511c321057223ca510c331036a1e1a50fc4c70bde22f43aa4a1d831e286250dc5ef10b1286637388fb0a02267413e4a1789ea285621a8664942711844154a118b5623e2507c46110511e363c68608920f1d5439e88ed0f16241c3f94a0d830a144a4e7c25906890bae175818b04f126c6443873f10e124d62bf893513b617f24adc437086a03c4434493784b2173249ac5950bfe087410a85110a9215341bf8413126d24ce3178742920f1d54198829d036a26243c348ef84a618d2456c3311109227612c82ad0689226e327865e90ff0cc4149486b89de16ac45647d3870a20aa3dec4ef107d1e9e2d5883e8f470acc2f747a189ce1c4a3cec0f310f11e6e32786368d431ef400b8013002a1a82371c2590dc51e5e32b86428f271d543c8c6650e751e3639e88ed0f1717bc3c4c2a905421f9a38bc2e50e2d1e1e13782908f0707cc43f478185560aa43e9477f922a01741c385108ef3091c12581828eeb07cc50085488ee7059c272476f89de256a3afc75f0ed7213c2ad88468ecf166c29e476382ae04223afc84f0eb2211a3adc4e70ab613f23acc4e909f91d2e3a588490ab621023aac3310c1918c642386310fed1d4e03b85c08e9f17442ea8546810f021c3a6c46108ca1f52043c7e108c6209a014c08700511d2e2aa8565107d1d16084848c8e5f11943ed4729889604bc223472784221522390c9070be91c160bf87048e330a1c142821d00591c5e13482ad031e09e2387c547042e153a382c21303511b8e137831d054606d414888ef068906360c688a0803f1dbc00f46db8ebe1c3a36cc7750e091b563b986e28da71de436d46cd8ed61b62362c75b0da91b0e3aa86d28d7f1d3c36646bb8ece1b12356c7530d851aae3ac86be8d431d8c35d407d8e9a1ab201bc74b0d55008601086a0805300a401b40418052010200bc01700f9005600a807c8027004c03e401f8f3a007a387c791003d1c163d1801e8dc71e8400f46db8f4e007a36cc79b003d1b563c6801e8da71e2400f46cd8f06007a362c797003d1b0e3c3801e8d7f1e2c00f46bb8f26007a356c781003d1aae3bf801e80e701cc00f407180e2007a01ec03d003d00ee01d801e8d431d1400f407580ea007a01cc039003d013e350804e80171a8400540698db601a2311c6db0c451a7e36d86be8ca71b6c32946398e0a18e2312c7050c49188638286208d071c14341461f8e32187a34dc7190da519b638c866c8caf1c6432b464f8e32193a33ac7290d7519ce39486748cd71ca4335464d8e521932333c7270ce517b639085ec86b71c841ad46658e5e26c2331c72f0da9191e397869a82fb1aac0be41498d560522322c6ab0d3d101e371840682471b8c091463d8dc61b621efc70f07bd17b638b85ec88731b3421c44078d8a101a1efc6c307bd0d6e356835a82fb199c0be41498cca0522091c663024501a632380688c731914034404f8c7a013a31bc637009d189631c804e8017189400546238c46002a310c6210015187e30f800a853f0a7c44e442d806621aa213c4e7139d034e01880d284b7020c12d40b3804602ca0c9c025032506560128194873700d41cd4373804e0dca1cfc085084d02c601180b0805f00bc49a438d805e24ca132c03d073d010e017838c806f00dc02140c9811a10b2015c02b0191032e01580ca819b00ac066416b81160992044c08902d5010601b8040872307f444d41c1807607021c4c02f071105a60448168837f00ec0df41c38076070a0dec03b03790e3e017838e871700bc1c541ab805e0e42016c02d035506a601681a893270f8c4c94315805e0c5230bc00b032a185c39386689417059c15783469413134c24348ab8e6e182a38ac72f0e2a22aa206c5df081a179a1d0c3a10b911bf638786fc940f09e4345c7210d151be639786f8940b16042a383e30a151cb6396871c9407055c16d4a018af615f402e49ff8b0a17fa4fec1eb05b118fe31f8068847312ac18085f6846f08e411b829093f70ce44fcc4cd0c1927de08f827a8c77013c36d863a93eb15542fa49f388c2207a4efc9df0b9127c62d188328c37186c00549ef845608a414846b18e521ac24f6c18105b127ae24b85f28e5b1cbc39685f493d3084c16c49e7836e13cc28d49e5898e25b24f1c1f305b11ce61bc850a89c3172427085f28ddf1ce437749e18b96277e2fa88cb0e1127761c1850a90ff0b8416c812710fd24562c689148de71c84379851a8b2f09bc19882ca867b016402b859686770cf403b833a91ef23dc379488b911609e24edc4bd097601724ecc05900b60c424ebc4250b3615542e449cf8bde22e428e49c385d220524dec2a3136709bc18e829093631c542f64889836a13bc444419b8336143247fc03b11fd266e015802f08951a360c7868d133518fe393863e8d1b1a3413c499386be0f1a4c0c02b005e11324bcc12d0891239e13482788e3f139c4db46d18e421b42374c7210dd1)) (q (ReplayFast.packedGroup 6 0x2a96186830f00b9228e2ff85fd061a0c3c451492d8bfe17f4286813112592a8e184830b13b601741f785fc95431cc42fa4a9f85b60854170468d84ce0be43464a9d85d21b8a45bc5c9116e17ba54dc22f02ea077a4afc1a50a19242e373870890f71ba434584ff0d6f17a413c46b189da09ac2f6469185fe136e2b885f4888313b4135866486a3159427385a310f618241a885190d22261438583a189b617221a8c5a310f6182427385650742100435b870b0e121ba446584fd0be60d443d183d90d6211041b946b78b4621ec3048401074200d43058a9d028e139c2b280850b92189c35b890b09fa18b439984db0be5242e200839b86a20e6a43dc5a309ce159439e873b0e7e1ba44c288cb0e1a228427e890b1202257c2f985f5010a082c0b683d9024218ec337886d03250e862d184e70aca21ec304873d0e7e1ba438683a109f921ee2d1887b0b46159454d83a30b912a6e01a85a309ce159438587090e0e1ba446588bb114213f448585f30bea182c105836d02422a7430e8a9a90f7139c2b280850e161c2437488cb09fa21ec2f983650f6e12442234a9d8b46159411a822b12021bbe37785ca953710040a388669533213c43ec4ef10f92a5e00a801700712a46267891294770acc51d4a8d86ca111a542c42f08ed23d639d88f494fb05bc0ff81e08b9b1734399417382e60652462c8c50e55048e077812294ef0e941ae838a94e710bc4354a6d92a2299648889728b9b1c342e44085810a1732466c82508b620c22d4c5a90c15164e2c988cc94c316743054a2784d20bb451344e389c60d1a521c2b714fd28ce25582f30bed28a617889818ada17d24afc9010aca257c45047d38fa629f2498c447120f0d7c1f1838a919311843fd48ad864229da36fc6df09c91f4e08888590fa6227622b88388847108c1ed85c88fa704443fb8859056617bc38e88fb0fee216415982e50fa50cbe197886682f705ec53047bb8d1609ea3d5c8cb0d251bd62da83990dea244a2e6c0830b991e8e35a839a8f0b10942e6462985ca227221cc7430c5e2a42175c629090d044608884390fe60a7417547518aee142a32ec64f01650bae177826905d60cc441a865d12610bae3f982eb14e620ea21cc78911d2044421c87850ea21eac198860d11ba13342f78a4305de1c7446589b50bea12a446444398222115c21c833114da2994416443982221d5426382eb066217bc3b087bb08710bae19882ea8223044448387a30fe60a74088873d120e1e8c3f9869504d222b23d1c73d11da1e8c542490784d20b0c4838a2902221cf44768a8d02221cf448384c7098a1a2c13482c314661e244c087ec952b199c0f04a8b89322a2a549c84b09d2210a548c321151f0b945054a8d8f461fd2519ca3302212a2e0778476822304443aa462982ae1232015c125014200aa088c11104d20b0c3148a298fe6215c1988a2894a3191c3524a29898e20ec262829d14a22602314c1110c5228a43fa4a87836a17bc43a87868c53131c2628269058628a43f687890c522602514c2b30bde09a438d8873115926062598981088e11242448487014e0494050810906be0f8c13d807900d60b8c1e385850c05103e134840e822304443aa84c7105a115c41d49f78afe180a207c2ed13ed0d861ee861c84a70d84207826482231d545148a870996133412987b70f1e20d4159811084a7132c266846908ae0cc414e887105ca094a544c57f0a212a1e22c846510692a1622b87ea950707542a44a8185e217d410182c8831b15c40c6487f84de21fa53fc32114f129f640588070fce1e24137833110ef06d443b85ee94f70f840644a7985d229de0b3834694eb1ebc0098017002a1b0a539c33114d929c61c2844a94df04ac0734a6d892e131c4da89250c1924c625289b50e5622ec22b89310c1929ae1de86c1009e1dec00547d39476211c134827b014e11843e9844a94d3047c533c62904f5293e00a86ac919309a438e871b11f6191c45d88e70592182c1068a4e8cf3005436a42eb88d209a41778a4311921cc4395868b0d3222ec47382eb04f60b2c164860b0c1a061c0498233099a03dc33086790b560782464c26905de26d42488a6711921832521c26905de290a533c4d91369290e11c87310e561a2c34c8a428f371e6c0594a658f6e1d742348835056617bc21cc26905de1c7438d88cb11f6191c45d89b504720b2c30684a9099a10e2531c5ab1095298629b81e094bf0e142894a5d889220d252dc385088d291e1bf8446887309a4175827b0c4a024c33080f68013001400484388cbb12944da872b0d3222ec16582c90c161834119865c8a7714ec0f04a27815e09fa32ec4cb099a289c25289b50e621a2c23482ef08ae1e7c3e488670cba0a741348a4704f602ac07b4a598b46201252bc6010bfe16544414a5589da13ac30d4a53886210cc30d4a518d0e21cc4424a4f846618d2129c2690f3e1f24129868710e61a64149879701320b2a129c269148e09ec055879f0f921e5c12986928f2f0a4c11b879701a5094e32382cb04a60b22526c4df068d229e07b88a703c113d621884f50bd923f647e827a949707a42a44a4985ca058c1a34a4784d20bb4522c0af04f500ee00b80130075290e13d81130595290623287e2947f14fc1ea8542947b160c28845678ace108c2e441118bde1c7439288fb0c8e) (q (ReplayFast.packedGroup 6 0x1ca41f8821f00b926fe0a989be958b03fc16f4a958e4a18bc38d88730e3a191c46582e904de234455e8a290f0e0b2c16483dd022e15543198adb02ea2a520a1c47b08ea050c5624b4f81b201c25a6c1fd04b529ee2048a7a96971cec4384b4981aa01c25a3c5bb10162d161a88804924b21c44928abc9687199439d8610935726ac4a14b3d843a0b6259dc5ab10052c5e492875495df16ac0354ab584de1fe254bc813031e1fa253cc057098526fe0518108935f0a9418e8a78934701440098a969323139c27e496b862a123c243812907da130a4b2c051002a005c00986d892c3092c01dc051007525660e287d2822309dc08848ff8abe25aa2dfc051024a01722dec5bd00f616fa3e5c2b315691f062748b168f7313bc4b2417b840605ea3dac17f15dd015602888fe8077005401d40518f961ee402a89bf0f6a014452d87c0927f0cc43c348ef85f222ae14d89a28e430bbc39047d18996244a3e6c0c5057a0a1a3e3c2ef0be91f161938af48f67139c49f47af82fe00b23d6c3070c051d260c7888a8d4307cc2a44689818a0a222f2c31d12c1136e150827a80a301443e8422b868e0d34115825a85e30bec2fa416d89da05b427f42358b6e182c11a806c840f0bc426d408d8dce13f2045c9af0c1501fe103825a80df0cac306406d89ce146a029c2b90bdd014602987ad00a201ae19385e480a3014c3d682a3132201ac036806f16821a8403f859900a61eb41518327067e168c2d581b50f8e1f142bc85470a921f2c1e185ef00a21c6c4398af50f0e1ebc46c87b280ff014c3d68327011a022c3e6807f0e92159434487c68efb16743be474980a61eb419387490f8e168c3bec8ab12e91d2602987ad00fe0c9c046808b0d131a2426ec6130bc501fe3e680530f5a0a8c193877d00fe1d242a887cb0bde1c7438d8725119622ec31785f30bea27ec49188dd024212a426e82fb11de0d2a344c5990bcb182c39e84e71375014e02987ca80fb125c4938b4080a72cf43e38b3b0b320a9c2f7871b11761c7437383270efa01fc3a4805509ce16d42db85ab0f8a179429387b500a61f344ac89fb124618fc52682fb05fa18ca029c06b00da01bc5a086a10af2151c2a483c300a21a24244405180d60144029801903e60422029c06d00a601f408381f49683131c49145e5811a022c2f285e10af2184a59fc5790bf92cf62d18b3b96521f2a59cc11b068d2cde133827a965707d45954b3585fa228e25785f684ab09544514b338ada17d410385ca9663067c1444b2f865216dc30543fb87f610142e44b2d8786121a595c5c10a912ca615388ea964f08241a24b258ade17ca270c73b0e7e232c38684e096471b241cf493d8aca24f2590c49d0be52c7e56f8346963b041c24649bb930a263a485c9d7094a1c2446589ba86df10941b785c9121613f249fc4a5127d2c6e062844896330c1c16c4b178aa614f258ac81d09ae2052589c12f005e006c0654b1194a20b22587c1f30a992c261438283025a2c22586c283060b0c0c182805c96170a1c141850d0a1e04b41f78b0984420172583c1f105b209342a445a9845616a2179c5f30bee15ac1798632960b0b6c1708131042a017231ec63d0e812c0e1f8813100b9289621a8a2496030c242ff4aff8b0a0c3c3004afd889a142414446b78dd21a2c35b850092b315bc4ac4a4d949a13642fb4a4d8e6a18bc5264afb8c16237409e822d10cd2be601380250a092bde02787030ae52aae2f7888d12a11ea655584888d7f1ea400a801700261afa57ac26705360a42451c2570c69003600688a2954700345514aa5801a2a9254bc00d152d164e00685929553003455449ff801a27fa496c00d1259295e0068a568077003401d477f801a1dfa49ac00d12691dd600687748f0700343c14073801a01ca038c00d00e100e6006803880eb003403a403d801a00f24edc00d13b524560068914940300345004591801a1642441c00d11052266006889880bb003402e4585801a1612440c00d11011a3614e868c95e70f8c1e24af1824e0422577c21303e9222e1508267111617ba475c32711d52bb622b86da95d70624135827c95d316ac3054ae7865618d2572c4f109e6187a571c487082a151a09ec13b027a1832570c25905f2278256fc8cb0d491cb639685ee95b708d456d4add82ee05b413c4adb84520d12559c2730866199243cc09110f1266e1838288802312742fb400f85ea09e41028344801b0044007800d13360034007801115652b66336819495af100428c4ad583e2153a569c62f128d2b46126833e959f0be4193826705361cf43a1868b0d2a18bc13c8291038e2b3617c8344948b0bdc522494785360c744a34acb84f61a2c3988940959316c431f433986720a4c0a2c1450c192b1e1ec85f2958b024c07a498185fe2602561c55113512b06259844c957f119435f4a4986a60eea497c887125d0c7e18f8a4893f30cd44fc4abd85d217d219bc19105ea09e211bc337046e182a55dc1f10a912ae61938290956f22ec4a44ab5831e25be4b785ee9567115c36a499b93361b6a334ca2b0cd2064a275c4eb09da1862377c4ef0b3609640da86ef0a35099603c82648e431c8413d414d81ce038c0a68168956315e42a34aaf86a2007a556c7130e552aae208848c82a305440b4496b832225aa554c5830b020172553c0c50509) (ReplayFast.packedGroup 6 0x20644ac87f2981f0f8c1af8388981b168c40b4c0b9032201c13482ca9813088c02e4c07904e242c4284c05909e155442a4bc980f2264c5e4497b84d225ea600c7d310392fd641c87e508be21623d9c7b317ea01545cd810705a6180c5ee833f15a201ec11f807306ee3002601c5ab0c2130065fb86130bc614a25ffc99306be01d2528c2cb14a222b254bca970ff12ff6150880a97f711245e28b9a926724cc3aa4bf9857a0a125fbc3a907d203225fac7b3173605545f9cbc508911ece18a87b317920cfa5e7c6d9155e1b4a5dec1b510f91ece19d83150636093411f848d090e0b4c3018be306ca1ecc5de8bcd898a2f3a3d9c4dd098a1eca5dccbcd17ca183439e88ed0bde2ee25f8caf10c052fbe09389be92a3211c427895110a92f3e5e78ba2978b02845e24bcf88ae2f425dec527179d1ece3de87b30c1a1cf439d86e91196253c3a58bbc929f2114426894f10a52fb63a585f497d7216c3b58be510c62af23d9c847107220ac42d876b0f652fa61a8885097cf115c41b4be58ebe216a5f1c3a907d206aa46dc3e90bc50c5e02c805b062d01565d38bdd002a01545f08bd511b52f862838be09393067411148db80aa2e6c1698603174e264c24384c506360d945e888db1392216a46dc2a713a22f3438d88db0ebd01565d38bdd00aa00525eec15d02aa12225e3c4650fc924ce4998a42971f1d2c5ee884480ab2f5403b805500322f1c5cd4055974e007402a8b8f0a0e2f8400a810502ba122c4c983bf03e60e242a485210b812f861248bdf83da060a5c7c055174e00741b2838f062a010c1f48b8f090d2f76426855310a52e3e0ae8015047e2e3c30182d309192e3e58784c506362f445c7852708ae2e8a5c7cb8f179d2ed642d8bb50e892f6e3f7883f17b32ba45e5c98709ad1d1602987f680ab2e9c5e583a50e8a141c02a899317aa00540ae8bd5002a05642294bd78fa61e2c40c4bd5849a09142a44055890e057400a8055048a060a3a2c01d071e0c545e480590e892f4e26285010dca22ec306889c97a32edc42c4bcf89ba14aa5e6c6e50c5a22ec391860d14352f2e00e838900b20f8c3a28bc982ba0554245474580321d125e3c449178b04940844bc38fa6206a48dc26912352f063f9884b10ae09642cd855513c1146e277851a977f215c429884d0fea267e2cd84ef133d2ef627e85f3094a20ba5ddc5010eb6200c0c787f09773212c421875b10ad2ede425884310ae2ba4488875a976b22343af4bb38f4e182a5d8c62b10951f2e3e5885a975f05ac26e47cb90b21fdc423876b0f96202a5d6c8450fea20241a0c26706812eae42a862b10911ef627387bc975307040c14ba780f601e419f4ba58c2a17f2536c85310b621345368844974720bc41c883114da20ca5d0c8c9100d2e765ce8806973f214c426884505622aaa5cec805100620041538aaa8d7f03fc24484d5002619e400984570db6112406184650d7d2abe55786ba958b0fc42a3492f8a9215ec500830515890cbe497806c865b0cb419745af8b5e146a5c8c01517212e6e3d4899309192e662598a570bfa15fc2c98127025a1ea424689930899269e2f185dd04760844291816a90df269c437450f8a46143a5cbc85d018a11241f689db154a2e560d0828a8f3b03bc3ce4b93847e178a5c8c013002e1b4a5c7c41502ba093400a4b8d8cda18da5c5c25913c12e261c384469047208c414895310492e1e2dd82610bc11b7636e84e4959316cc5644b85860e1eb414280c10b212e0e24e847a8bab17642ea822290f3122424380ff077e01721b0c3270a2a13c443c420985f21a9c398873d159a0d1c436894104122bec08d836093fb0c244fe4b818bfe17f425d8aa490f30be414d82670c161cf439d87430d161a54465862f05220a4c4a0886d001e09ec56e811f07ba21e2315c5ab0c561dba541ca8305912a5618e8a9483df07bc00a486189de21825bfc2df02aa042a5bec60316f70c2c184805c96f318042fe830b0b252dde1da863493430a0c4d082888def13a44a9855b0ded2c9e1078b2696eb1cec5b9c6470b2d2dc6085805d02aa0c240f382d896df0a64143878896db16e42dd801296d7151c2a682470b72280a581c0b9089101460288b02960b01445824b0d80a22c32585c05116150036028800c954701445514aa580a22a922c9c0510b252aa60288aa893ff01444ff492d80a224b252bc05114ad1dfe028877e926b014449a477580a21dd23c1c0510f050056028801480270144009401780a2005a4edc05113b52456028891494030144500459180a21642441c05111052266028889880830144020405d80a201722c2c0510b0922060288880885b10c4219842c96d315e42a54b6780a212d4258805c90c309a41588860961303145b040eb8c6e03ac321495f843e0a2233cc051002e19e2287c051034a257c28783ef16112d961938854852b17a414a4b63864e0a4a54ac2a7152a17ba182c05106092d86553828716bf0874098831696bb29fc56f8abc96b70c7454a4a4f80a216142a44a0380a2005c52746ed80a22a942c489dc8d1f05745014341853a06d4273818f0a021b9437688730ce21a3c14881cb068209e25acc60f130e01b25abc4b109192d562a68547048e07d25a9c051002a004c00b86aa8c9b193432a4aff80a22bfc2fe4b5180a20e1452d850b0a1e)))) (q (q (ReplayFast.packedGroup 6 0xcbc61f852707c6010c51d844896c30bac1df8077156a12240ad80a50ba62eba55ac0f90206174c02e432f8a5a0e9419782eb062a112426a8489024a24464df8452865f038c48885990b762db42dc8015140619e435d82b9036a0cba488c0e30a5a2a5c1c0844917d228ec26283c112212a5e18a854694971f4c40c878d103922c63e9881910262a5c3c485ef111b22344584a238b762db45c88a0316a6288c33c49118a92292c0f78a7503ca24444b24a7580ba07d405e80729497031c05f805d14961b4c35686ab14461b5251dc48716ae1232488c01314062d4c33c8a750d760ba451d46e589122fa42df80a10ba7292c03842d7978a0a220fcc2671569038e07188490ba624445b0838f00b60c5424680590ec600640fc852700aa06fc0ab84d30dca17f42e882d696c32e6c51a8b5782ae2f12488c0e31092174c483838b0086123402c8763014228d23a6c26505320a2c3c443ab9032210c42588570ab61d54488875884cb2ee42f78ba10e3a1b9c5b740e384ca13141b2874d0756149c3de8c1b01c62d5c49e8be517ae17bc58d80c505322d825abc943092230b2071c365098a306c3de838d071e0c546168059091a24f45f28763137e17bc050829901c51d361b289070716010c609805907da2d5c3b1874d127930b642c87cb1636227260dcc1b178e216260dc93d17ca1e042f74c198fc2116441a4be58e3a1c6c37388bb109a2dbc3064bd188c220325b7c33117a1250e423884f10b62f944318942909b206c5b7884c97a3204c3ad88148ba7121c19d831484cb25ac5d985270bb61ef41b2833b0922111413287310e561ba44c288ed11762f9458a85d30f4e21c25d9c90707160fb42434ba18642206a5b7c5ab10e12a1e1908814927b20641988bd090bf063c404484989660e32372c0130211176e40d88570fea0aa418e8a868ba71d6c280884b030a2dbc2f7433b890e2fa403c899285af176412742d388ae20c2132cc190bee250c4e1423f8b4616ac424412b8be61ef439887330dd21bf427e883f0ece210202ac33b00aa04ac16b88830612295c30a82650676217c49e812b0a0e015416b8883061208fc00b835d06be134c16942d784ca04ac1bf83790a0e0cec42f835f00aa0fb437282d6847f091411f822285af0c6c26180ff025e123c5ee84c517410b4e24782d705a6088c2ed85d28dcb0cec132885f0dc923d62478129098504ae19d82650256217e1af854d17aa217c16b848f02ba306a095c05502560cec47a8883061218542ff48f580aa04ac248831b06ca2e3c3de8bb317a6214c47a885a8e97210c42584e90e9504ae132835f067601540958b67172630b2618c2a1100130b602a812b09661b9649e8613187a0cfa095c26506be0cec02a812b11061b945c9c1eb0a991b96095833b00aa220c1f681ab0a4e09941ae8365061230d418d8245047e088c0c286e515df210c42c884b15de1fca372c7bd113a2f6c2808c330dc904ae095896a8ba717541118b930ba625a620b80168257099402a83ed03560eac1b2815d02562f5442f85b9002d099619d805507da30b42228b67187630fc6208385186225a41324be188c221624b4c33b00aa0fb403d8be100e6041c052845112d1310602a8c2d07da30ec61f844506760d942598b6709220c6c6208c31188526de4238855136e216a621cb8f17a22e745d98b9e987f148c293838a987730ec6168c3f188524f60ae893c988730ec2954c41860a2f74109819d05be04140838073067d30fe1c2852e9877015461684b318760e143098c3d04cb30d4132833e987b01ec5fb8b92987701541f6838b075229dc61684b30c262e4c61a4c398a9a15241e085990c162e4261ac33f02b205742294c2d80aa0cec1c6802f0a0e0e942928521185930c65ea81eb0a9215341e085c095c32b8442b4c2d986230d45ea8c2d18720f042a682d7091d30e65ea8453186f05644d14c35863630d45dec85910961fcc5de8850986b1e2c38d8c339176115c6114c3187da30842618c2f8c2a0032570c84b0fe6214440385550b362b82616c47f0a8e10542e04877855221da615c4630fad30a641a8455104d309e2698014984b30842614c2390622ba441c4c21825e04c41444c1f830601ca60ec80f107204443fe4c1b882a005a543c81b10ae2a1c3fa4c1991a2204a5c9c24d17252fce22989bf091d2f4e5c78bf2927b01e40aa8993091d1d2e4218857127a21420e4c4d3002d04ae262831b02562114426885b10ae29b427485270fea18ac5dc81c917a504ae26284910636130c097812b17662f445dc874b0532149c073878097671ef42f987310e561ba445d8be509fa2eca5f9c6e7119617cc4a74bdd860a0a2202acbdd00aa0cfa596cb2d0dd600f601c803d08a52f260098bc88f67303c3d9838897d32fcc244405597aa0152581c84310b22fa442b47b380b62d5202ac0550f660cec581837f070a2e6c08386c51793118436a4bbd977a261e4c38ae8960701543d9850706762c0c5e48c0909a6005c0098aed95da1b52604c6eb17fe121a581c07b048a08fc4c98b1d091a01cc16980ff06fa3022208c01308222c723a6cb030e99305e2fb84a5106227d4419490b909e216c41c882b121621525d0cba11826183439e88ed1306301e41a884b180e215a60ac28b178a1232609ca1310b12c5658a87e89823) (ReplayFast.packedGroup 6 0x121c26986db0b861de403946db8c26269c5d785e30f6601ca362cb1d161e1b6c22a86c48f6708f40c147a980421eb402a832f163a1b8c3d48c13047e301c24384c50f570a9c47c47a9961e01d42e0c547025617023c4c9f50e62261443e46e38a0e14941c1830517ba0b6416d85bf03d6079c36a86ad0d9a267c00f432f87c60c54182850705b20b6c5ee81070b7e07ac0f38bfe85af01e45e240d58f562342010c0d500420b5c259802f0a4a14841978c2f18210cbe2598c2f08ae307216bc0210922035428382d70a42148c0178445065e20643f9885711a21cc434a86e48bb72c5c468432f89221e242488289050e0b8c14c85ef0e3a232c2fb85da85af008416b885910a2168c42b881909220cba320c819065f24e446842d78042124406a85070f5200bc2228b6705ae274438e871b119622ec371881b0c82216a16bc2d7051208544e888ed065e1cc439e854912ee166454b47a98a0e0e1429287a88f630acc47c47a989221ea43c4c7890bde1c7446586e317851ea61f68c248dcb06d44de46e38bee07d617482f90ff1040e2fb85f313861554468881680431b8c06a80210bfa180c08182e303ea206442588590b5630a41c38b9b154a03a440382690f5107d637180d5004217f430186e5070e2a9430a852303e91ea61908753946e21c2372c1030ba51b8e06a80210bfa1b8c29186148dc717f430181030a0e14bc2e8874f0a92303c10a877f025a28d2081c5210c29008606a80210206148429186e518261b8c18981f58fa607d43c546e581aa040c2918521004228c42e986e39032212c3f985ab1362135a2e9c45713e50e962d582d2821318342d58a868207040c01080d517f60422197c23f0e461c6c38688bb109a182c1988815136e2032189cb1b010d0b5e16b88588213042418943178aaa172a189cc13047e2ca460342d78f9e1ddc40e8855152a216a084c525062e0cbc5df82d717ae22f408442d78a4a0e1418b850705ae131426983131246264c14c873b182a232c37242d7874a141c2448a9d05ad0cbe40c833117790c5e42a8859109e267c3fb4313898a28c411f88f910a22f0440c82e910ad07d645c8b1483df0c7440e4103804201e44c982ea8043040c06a81ef0042148c29081f4820703540f783870042148c2838103156a29d2081c07703820bac2a28a750206060c03841f5814607d419784490ba6004c5e486c483eb16642dd8b6d16a62e44501867910e20ae447441ef81aa00842908c0f0f66151c2a685b905d607ba084c7890fa61ec43fc881d06260be41938a4c804307d406a8507004204241c380a30ea60c5c0098449025602f42e9805d0a8a09041114317862e2122051c3c115c5008601083c11411008606a83830a4a1d4c0fa8507014613140108c010fa63034525402185060a2416080c1016e017401081e513ad028e1c18753074a141c2448453014600e418bc1ef13ad042660783890f66151c2a6812b00b2006408480790b810c4e4918777103a2a5442a41f5862e035428386e307120c4c18b8753113e2bc43d481f4909301cc01046e3862e0b8c06a8507074a0e1429285db0ea62a7437184d3062607d422880130256121405280b710911b8e40c87f30dc62142424c9d10f02115c4244a9d89122fbc229475380f21d4c53ac4d5091107d64eb81ef042a07d24ebc54912c2307c2e04965859207860a080f6806f0b3c165823103c1008633c801516a6259400f8021006e2a524dbc9d7102d21263db875d101e2d6c41941f580e607d238cc8190fe62a7442846e585c60c5c1c48525182e2efa06ccb8d0325035606c884901aa2e92245c2c10e31042608481ef082a122a2e9c12b077e0cbc2a481e514e904ae2a382470a99036606c84d501aa04ac29480d91606134c38f85d307020d94372844916ce11fc0f2854c8dcb134c38f89b70dc91c7e009871e936f13140f285490b320a9c2f7871d0dce23e442384e7136d1c7e4b28015155e2e42372c05d018e02f4053871f03f21b9238fc01516551b96039832f0ef2061415389d10e3a23ec13e8809168e20022e9c38d071e0c5402c805b091a1d8c00c8b5481c706ec0c140d981aa04ac0718b030a5225ac1c083a506ca1b9424884b5088a2d9c5f9845307822dbc06c89a303ca1524125819700e6035c2e98a40832f065c0c145d38e3e1cba06cc07701b217042e9471f8e3e1c744e84b6f83420a24171821513a2152438e871b0b32232c45d85f7152f206c438885a82d305a4070475380ee170455a46e5890e0f042248be90ea61b9238fc6e711961c7c40b89b5100904ae06a8b8f06ca2a5c24883ed071a12d44a18a770f7a08fc5e9873b0c1213145f983b30256213254bc33b152d2cfe14d8b9c952f0d9418a8487144713145d18a3108ae24f219dc33b17362d5c22440e38a56035606a884901c630fc29383e3008628ec51a40e381c614b406a8849167e180c2e88a97070228d4552812d0622085452748b18c8a0b2236cc2ef059d1aae15488f8865f07bc2a440d581c60d9419783ed071a11145b3838b187e0ea435580770db2288c241854511622dbc03880a50e3203541604b6f833a2ea2511ca2300e2040c247815b82b60292511c1e90a991b663098b6e8d57184c5b785bb16da16e400a86d30db21ab435586d514460ba415c832114992dbe39385e2865f)) (q (ReplayFast.packedGroup 6 0x3360f189390445028e0f181c88053007c1af848d05d6010c01480ff00aa028c066837500ba0c1416c81e30422056c00b40cd898a01541b2852d09a6005c13080e705b20b8c18282bf0f660fa41bd85e30b32182439d88cb1046233422d882f117220da051c01f06be1234175804300520d9405183770a4e28c4262875f1091028e00f835f091a0bac0218029098a028c171836502a1028e1b28029182614b407f84c500aa033402e83e909a6005c13080a30bc50336262826302b6005c0f180cd0445056e20584150bc505463d982bf054e0c9c5dc40e783c6091c46d805c819b073412780a38b321eac424402981fe131400d850706f20dfc291837d00520174269801703c6097c1118305019a2fdc16981510bc61144070859917ea1e3430486ab100e2b3c3f9404385d6028c095801680771ef43d9823f0c121cf439d86e911962fb44a7401f8076008419780550086039c00f80e70076028c2e0805500421ab402140e780aa008401d8043071a131419781ed01ce30fc1f18b1d091a1b5436182d50542152c2cc86e281cf07b402a80210076010c1c6815b065e14b41d480e6871b2c3c24286c481cf0d941c683e316f60e3424282e103d607c42a2805d025a039c5b0841083db010c262803b00420cbc02a89e303da30fc1f18b1d0daa1b0c15085ef0e3622ec49186d283db010c01d8021065e01542ec415b808600ec197802100aa028c0f685230a02007e1c683e3071a121436284c505c207ac0f8805d025a007c0ad8410803f1b5400f86c28a031ab42e0401f803e1b4c150899683db141c021803b00420cbc02a850103da17640f989ed0305176626285d90d5b121416d45d9963a0bac2a38b6b0daa1b0c36985990f611406021803b004201540f68521071a0f8c607838d090a0b840f5897900b90e3624682d50a9907b6021803b0042015429783830146170424286c501460b840f581f10d7e0172021c03b00420154243848910f20f8c1e081eb008630fc16c81eb020a1bac10e89d68087010c197803b004221e40f58489020a121c1e0805506ca0b64375821d01ce1e0c3bc801481cf1b5436186bb0d5a1e2c0c7888c808700ec01085070086148c24383c10912041443c81eb0dd6275a021c03b0042121c1e08489020a21e40f5854912c2141c19786eb12c61b543c5871b117601cc3698327187100ee073838d0076008402a87891472123417581ed0a02149c021860315460b542e885d9184e06ec127450183da00843c48a39091a03fc01d832f0a5a180c262836505c60c2402e838114621404403884b0fe61adc42145018f161c7437387bd0f1a227c59d8501031e16ac3f841ed80421e2451c82eb071a01540f680e70db630fc02d832f00421e2451c899f09191ece423884f1172216a36dc03b065e00843c48a3905d60e3402a87b305b227b438286da8f671ef43e584c506ca0b8c44f875f109622e442b478981ce00841c6803b0f7a0cbc02a83651766265429381e705b20b8c18487490f951d7e3c5871d0dce1ef444f8bbb10be14023a4c71f175a22e43a440e780420154197803b071a039c51c82eb174a13141b28a6d0ebe2fb417181ed85b207b4613475f8e621cac37488bb0ebe1cb611f860881cf0d944ca81e705b20b8c1848b03173a2cfc07342bf9096215c45c884281cf2e3c3968b9e807700841978507071a006401d85230a4200a43c4860306120c2c3bf899502a2303c066848d05aa060c0d684c5057e039c5fa8bb1138e1e2a3c4c507071a00ec29180210f1228e417584d317ee184c3d9499f81fe0c621d2c3a511f126665fb87b28f13121c4ca899303ce01ec5d4403b80420e341978055174a141c3c48607132a28e4175803b0db7134c36d403b8376134c01d4995890e12241f180ff00b9181e0f3896305b206b417186cd054e181c2f78bab0e461c6c44388bb132a2a62303c2a70bde1c74391871b11da232c44388bb0c0e1ea611f892a8c0f1f3c3bb87a51016213c42d86070a351e26283852f07061e242628a39091a03fc02e81e705b20b8c3d4823f0f1a2b823c4c4870912264c07f807b00ba07044b146cd909621443c48856871b00841978c09098a28e458e86d50d861b34150838c92ef017418486028e93212c41f88030e921fc246ac9730b3a23524b1c1e703050d0642387f70682202a35bc18f055a16ac35b899892730734127485f90be1fd2303c6070ff22152303c607041122f637c853e8ff30be44fa46c583e60b82197c02100aa0cbc36283ed088a2d9c18289e917b91c7e1938bda8dc723e436946c580420cbc02a8b1b0892031c05f86c50702021a362c30500ba0b640f38abf0da90e3650886d2865f008402a832f07da0e3401783050a420b6c08386e2865f1b1401087ad008601541978b1d06ca1c7c2938aed161e121c17584c509a600540f682d905c61fe444f82d30d5622e64b1875a8d57215c3fa85ab0d550b4e169884a913f210c3f787a70d551ece00a86db0ef208f42f1471f8d8a00843d68055065e2c741b2852b179e2c3c5c785bd090e0bac26284d314da1c7c0f681bb049e0b641288a3105c608fc3d98bcc909b08d431a4849864e2eda3fccbb510b11ece4f08b648f53216c42a87f7109e30142cd8b8a8db72f7c00a46c58a0e008402a832f163a1eb43d485210a460e2402d83e90d8a) (q (ReplayFast.packedGroup 6 0x19144bd436f8aa60dba3a4c5e7081a0322396c65b01ed1c464688adf14fd19c60cf8b0a829f19c43884133981e04ae09587b50a990226099814f011116f62de882e8e1f17b4104470b8f760822375c39f00ce096a065c0a1024a032a371c3f107d6179a36dc5530ef91b560c483d88da703a45b946cd90a6168c42d421b847e166c42742198432086c14445cd8b9a17ca361c331101d1afe41885ab10711aee0d385108d6f104c1e3451d824e01721ecc345068e089c09b88a6874b0f641d243ef89de1d9a147c3bf1589040e40781030f0d035e28e828f0e2500e606b803887cf12cc30085fd060e2a941f783e714761132354c6a915d11ab644086008d57115c23287d68d2f13143aa45858b0a180a33cc5a308ae20ca320c457101d181e0d082828bb3068402e45d7854225322eac1f3030516f64198351106d152e04b80b2890715ec2414245848a0b6a295ca9b129514a608d822a8a03062401b44e591fe218c34844dd849e182a129c9bf04a6114a228c57d08a1130e3488632895f0f0c3874483877e2c3a23fc3bf025e017222dc31b05c11146181826303d6068411144118d92104219dc3290675105e4dd873c8823219c1cf816309c90bc60c6886305e1102e0f489c88803031c22443fb8102020c1a543f388560fca1f4caa50c050eae18282db05b203fc1c742f18ae20bc21d4c4cb099a219c30e81b389560bf42fb406d836616dc03643a587ba13f21c7c1eb00b90e36392862f0e3a232c17e8b390bed0e2646586e70ade2b1c4c84035806a00cc28e437b8602228a1bac4a916490d7610987ae86772cd4573432f87fe292218ac2670cc90bae2d5881485ab0b540d3888313ed0b5610e857f033e2a941df8b5485a721c440742bf8dfa1cfa156c4af095a18ca145c3fb08021c2c4c287b884cb0bbc13482c884bf093c462886c84bb1be429e424f864e2162108c7f3100e0ab40da84d704ce1a5c55c41ed8f5a069c44141cd924e182a0e4c1070dd62a7c16d848f16ce04c41f284c28353004c33c41098b762aea073cb3d0351033629085d280ab016c53c403b85b60b7c12281f68043005c082848e803f039c0108315003e0fb401d81c9097229dc5f980e700420c5400f83ed071e00ec0e4848f11062f8c53b805506122e4c08281090a5616f420b801704ba0332084c0e700420c5400f83ed071e00ec0e4848f020a220c1848be314ee01542ff85d102120b620e4c0e7004200ec4b541bb857e065e17c880682b70cc40f7402182b600841af803b003e0d740cb41ab8c8221620cbc48f025224420adc15b003e065c44183090c2a295a0cbc01f07da01540cb805d01fe2c120cbc01f01ce0fb453c415b8a0e039c01d801f07da1484607838906ba123c094810500ba056c1848a570bae174408485d482b7039c00f83ed0a42303c01d88f4820706d43f540e7803e12cc5b3803b07da0154073815b14ee14a429583a906ee008408185bd153e041c241810508a62f3c20b89a303ce06ec0cb410382062d9a0adc0e7003e12cc5b3803b00aa141c1bf8021065e040c3038a9f020e00f2081cb9309062a7a073c01f09662d9c25a803b07da12441b280e714ee040c1af837717e62e4c4a1884913a21c6c45d894902a31184412410983c625a2081c03b003e0fb407384b316ce124402a836500420cbc61f8b05020e120c01e8b9303ce250c16c82e30e91039e00f84b316ce00ec1f680550a0e148c1bf802101ce123c0838105007a079c0c181c10c2601ec4cc40e789062c12021c2150a9900ee084804301ce05441b28103098a2e8c22b803b10b1040e1bc85d31851039e0848055003e12040738883008600a4081815107da056c0d5852715de131444e89d30145056e021815106f230a4021837902a2174a081c309111d039e0a881090086007c24084c507da124402a8365098604c407381031746115c3a5410386f20b6c6098c070e5a1cec465810317cd039e00f83ed02a2130c098812f00ae0424021801d09021314248805506ca039c0d589430a4e00b458281cc81cf134c5fb80430052007c1f68151098604c424084c500aa0de407382dd0476091c26e415182a2007c2598b67088a010c1bb837f02121314248836502b6304c1d58265053214b40d0828b05c6028c39d88cb08c2208a0adc4c506ca304c1d582651862283c1508b3b1356200a0a8c055003e12045b384b300860dfc08484c506ca00a40f182dd05c60542084c043003e11fc09580288087007c02a802107da1204582402989a6135400b401f803e0d7c243801f06be006c0148043091a0bac5f84043803e0d7c014804306ca04240ad852906ee288a0adc01f00520d7c0218109091a006c3b1805705d62bc451d84c5003a0d940e4852702b600b40e6c74d1279072600f802906be010c246801b0ec6042402c833b0355056e5f5881c82130dfc1bc84c501cf28c42e9881910ae20d425285da81470424304403b9096210c4288553007500a600f802906ea0dec61484c513962272014c01f06be123407f8977005100ee425884310a229943ac40298052007c1af8043091a03fc17584c500aa0d94073852906ea00ec02e82e301460b62073c01f06be010c01485bd091a03fc17584c500aa0de41bf837d0a5e134c02e801704ba03340f1824f05c606b436682a7074a242a014c6130051) (ReplayFast.packedGroup 6 0x69c46a85108b4f1eb449e85928b4b169c2d245e3849a30da0d9c5f10366218a26cc4d91245156e1a682510bc506ce2f881b30ed5053615e814c8367274438d88bb165e1c7446585e70fa227ec0d9855a924f0bf42558956875b0e741d64635963e17da2f3c56f0ac220fa2e1c4d509a6004a206c5df081a170a27bc27109ed156e2ad883f0ae218d22adc5630ab6179a489c9130b6a2b5a268c2a104ce0ce201ec327007901be268806e921722142f4898e914325ac4938afe88f712cc5d2422d880a08b431f433b966a11ec319833b1592182a426c38910990da652a84ff09fa06241b442059552143205cc449148e02e2026c04d04091c9e14d890a82171c9c42c40bf85362282038c0bf00e103ee07d80708203040403840b5816a01c205cc0b900e102de05b8070820f041c03840a1814201c2047c08f00e1006e00d810a8033006408546cd8d9a19c430547378e6e2572338c32710b5147e52d808681fb03f403840bb8ce202ec14243f987f2147a4a3c12f13b612cc05f8213128d25a624b89689217242c57a497580ee055247ec8fd154d243e1518267121d22064b583091102276c2fe496b8c0212f44ff490f831e1322357c90f04f1132610482f9140d0e4635786b30cce18fc30c804f0722132421b8a8a8fcf0c9c40547df825a087414083108b2b2de44ed85951601092612481c08f77168c3ef40178fce202c52c87bb064e005a0e4c1c90fc9250e1db8b768d871b0c41c40a5814a01c234fc81d04d2202a1ffc33118050496183899b05be02840928946865f0ffc0ef867b0d3e01a4268832e8f2714843c9433d861e0cf247fc0c114dd18f631e847691ab12fc301400d928615fc57f88af001a04c447f40bb817601c235ec595113515a65bd89f6877b16e42dd801286d3186c1b4861c86e31524209854c86d71b14491408589ce0dac1b88027130a10bc48085a3120a17b401a860902ee1cec39f86630df21c345428475010a02741fe861f0cee1af41de855311aa225c49d8390840b1ebc2b4820482ab0b7c16c8155067d0cf619e85fe92d3131c4d640bd817a01c24b1c7f70dca20724b0c1f305bd257e2db83330c15253e2788a14875b0ddc1d641ab8356215a286c50d0a16069c1c3805c8d571aac60c494d843e00b2496c59d10a11e6e41a849d107504760c4800515d609e408e879a83870af40e140758afe17f428583ed125901ce2e3834c80e301d403980710025251e1838b7f1631250e18385ff0c0222bc2c98595025230840cf803a88f712b42b085f285530aa451041a988f60f542f9403d8562082200bc1b50c161ec439e85e913750056193829b04ce1c2a009c015002e004c01e8b9112fe06a20a6c0c5029924f60638afc897f0fb41448c21088a12fa021c0510262010a3c5c05102621444021c3ed06be010c02e4007800e024c3c58a8507fe0ef243dc87b154124e645d8b40904b04a4412493585be0b640aa8ad083df0c9c0f7476b8ed6216a497c07b02d5228613388a091fb0c141c0885c9063248c19388310e79228617288fd128d0e662a88990872f0e5c1cc8868840b22842e5816d040a071c06c472788ca1c9a27bc4f70cc91c2e17c870a924f01445c0491180ba164c4ee490b8d2a0822390c8190e42201a47fcaa90a22069c0cf8b5507ca017247ac4b3098e20420e1c03f0a4a070a09cc13b02720a4a393cb1b0fc90a9615287e08afb15f439385de9137069c286452b8cee1af4295458d8a420322179c89b01610ab62c685e0837b28a415682f2830306040de48db81ee0b3a2acc21303ed095e12b85590b95233644c81a300b922e617d85e6837706ec42b48a780a2257a451c29b054e201a44fc19f0a21223e0d38a3c83c3078416748838bd60b2a431c84b1086156c42b485f82ca0d1a181cbdd0606084c16f48498b36277a1b7c4e906dd20c634a87b2904b0d7416f47e38fc620ca411c1eb0afa15220f3c1e705bd207e4e787f6900716742a984e9057f14f415f860a8fc7167441847df864e1ec23e1c599011507260e487e28f2313bc29f46c584ce1e421a8c813103a205c1a8881a83931f7c1a887da80f3008408281c90d8a01c2010c07700f200823dfc8550aca211a3ccc80b10122d1440046358ed21e643e186348bcf1d943ca87bf0c69091612282de80530f0c01485bb15a909062f385dd048205aa3eac803103e11643ea480388aa30aa3f8c9150a151f5e4c387b88f97154c4ba47bb85360a8c3f347b3853625321bec37d0a151ec64c5860a890707cc3d8892f0b72005408282df09060c123d8c5bb03e224ba147c28f00b91e4e2c589dc8e1f067c2ea436180ae069c44c41ed8afe07b400fc511003e143211ec26705360d8411e4021878600822dec60d0c120c6c2cc8782847b099c193829b0e1d074e2de883883a309bc3c941c3834a19c40e981d1047a070a1b0c36115711ebe2b4819111410bce51482f282d300fc0b4410f8032043a376c5210dd91e3615e8b968f1710bc5c1421b8b8a086a3c4cb9912690d8601983608107020c57d410f96e2043a334c0250cd11df613b89588e4309a439046d984d21b620adc2c302b50cbe1e8832e8ef30f445244767888a2c4a3b1c35f15e5014611080508ebf15fc28645a58b4a219a3a6c3290b6e183a3a5c093006d04ce2bf850b02661432322c32110e2))))) (q (q (q (ReplayFast.packedGroup 6 0x155442440378ebe00dc35e857f0a1604ac03d83e3181e276c1f4403783da0b5200fc2770fa6007c0e2805f004a011432388cb05de09a445a87c70bee08341ee862500c219843328081006e00140b781e0803f007c42c88fb11960bbc13b85f717fa103a040c8cb05de17dc02f864704ca246c0b7846f006d007e46587c705de17dc1ee805f041a009400f80450c8e09a41908265123605bc08b863b0e020204332846f0efa00da040c20d09f614dc2b9403780be232c3e3820d05de17dc1ee8045004a18ec33d86370cda1894330864704d206544a98037013e03dc031814106a5017e1348081008a007c46582ef0bee1f1c1ee88fb04fe008c02f84f9023e086c47d82ef11ce0a8446582690c8e2a041988858810323ec13482ef04fe232c2fb811f09221f1c05388e7008a191c21f809701be080c54082cf028211bc07b865f0c9e020206fc097087e047c24883dd014e008c3128651010302cc15a8a5c80bf23ec13482ef04fe232c2fb811f0046239c02f843f012e020406f80b28103232c17785f70f8e0f74022864704d2192c328865b0c4a1a441018a81108e0b3c19a846f01ed017e47d826905de09fc46585f7023e1f1c1ee802311ce0114332805f056a02a43cf884309d6130a02fc2690cca232c3e381b30a6223ec177827f0bee047c1ee8023003e0114323805f0f2a211c57b820315020b3c04984f309e2188431186610ca219ec0bd80110165017e46582ef0bee047c3e383dd0046011432382690d221104312863b0cc2194433d874b006e127402f401f808a191c47d88cb05de09a43e385f713ea26041ee80810876007c250817311ce09fc01186250c76194433d80df0e9505ce00f864711960bbc4fa89810bee1f1c1ee80450942009431d867b067a11bc33782690cca1df40b9401f84ee256400f821f11961f1c2b282ef0bee26044fa864706a9007e46587c70aa2159417785f70922020421d88fb04d220ec421801f14b90206465804507321dc441a81bd0cce196c1bd885901020bbc2fb87c70c8e23ec134877d066609fc21f80ab00be19940bd82ca8733020446587c70aca260417789f50bee191c10f877d06ab0ccc08b86d9067a05bc56c86768667009446587c70aca0bbc2fb83dd130227d4022864704d2189431d80610cc219bc33d8665032a0cf404f816f12c9017e465837b05de17dc3e3864704d210fc055866501ee050402f421f91960bbc2fb87c707ba26044fa80450c8e23ec13488e704fe0ad4011811f0c4a18ec31b86610ca219ec3a5843f0156199402f817b0f4a2b920bdc333066a05ec46d405f84ca246c02f817a8103232c17785f70f8e0f744c089f5008a191c47d826908d20044250879b0eba1e3c312863b0c6e194433d877d0102239c13f82b50e95020646582ef0bee12843e383dd008a191c1348081043d0d4e53e8264867b0bbc13482cb0db208c453e421f80c2199210dc71515ed02fe3cf877110d102062378a2502de1b62030c20d171a05ca02fc06301ed011602287b70102232c4a084910892029c05f401f814e09fc0c2801e808b232c4da87c911f60bbc1348045087e136a022c26905de127447d80450156136a022c2690cca232c3e3806100be0114323821b0cbe19dc07b817b0db1086e13486650ef61d1c572417389f605ca10bc4911351085614d880a824b17ac23b407590ba111c2258729008201c402e839d075d010e01c80a4801721540058be11056216c42c846508ae1f9441c8043108e01d458d849110ca0a6447e8b0880eb202c5fe886e80870e1452d885d0922202c5fe89b880172164509800b0c2a21640218847113a0e142f3844d018e164c46b86048087002c30a8859145e20e445080430c5a1c8c3a284650f1a1f92021c83909f221644a8836508ca21743f2400b8016207430a885910162ff434f82e5145e20e42f7871d0dce23ec4a2827b00ea029c4b5878913b2211c0218ac108f60d941cc404390b217bc38e88fb05ca09ec05384490896010c4ed8051042a104a03ac84f001618544058c0110b22ff434f8a2f10722074172885500ea211c555899d14cd01d60e284f9173220f442782e50eee1e9410d898310c21c743918437086a23ec386888704ae146c56e8616805f15fc4578075151217f43c58525005d002e30a800b109e2204518400b8c2a216400588470b2a2272005c53110aa13e4005880b060e0cf42ff860107e2017410f88a7042e2c340928b1905be0a641f3831b0bde032c3928353057a18bc40f400b84ce002a1a9c2e308ae0d4c41c400b856217bc38e88fb0e3613a416187cf0eee1e94389800b012e10dc219827b107a20e4171835389661802005c2b1155613a42f7871b0e260d54391870d0e3a1be447d855312de06240c88623001619ec35983d106a62914230837287a3108c1e885a086a713a431d86370cf6187c1a987c10b4315042d081de8d5b1ab42fe43eb803a104a1d3c4b30c050e0e03685b7065223da070c3a701c101ee3af857f0256142c3b1838306f201ec3da8412875f0fac1d744138a92153420983c48ff30c9c46287f8927b02dc05244398872259a46ac21b10a91d2e05980050e9517e62fc85e793b60c342f345f98bf2164c063830f15f917e6223838707d1179e4ed81a70512276c0d384bd0b26111428845a78b2a169c4ed84b30bf2) (ReplayFast.packedGroup 6 0x5fc2ac45098c9a034a10fc2670536248c418836b131a1cf439d877102f21a2c331847708ea026409f835905aa197c2c5821f01e90c6609883188987196c0de433782c60cac1a3432587720ed4261422b8e361e84392862f0e3622ec38e88fb085e0e6421a84370d020cd419c8651064a2074172822b04f6059c0b280b2864b131c30485b50ae50c2618481eb04450ac6583815484930ac419b422384c6088a10fc2f704f502062268081070e14241f441af83c22c8a0b6c5770a9224242a38a7b134d026e04d833c80f720ec232883d00f61ffc30c871b117627ec0b685a50fd905b641d883d0e3622ec4fd8b2f0fa2099433e87250c5e1c7447d807b0ffe0ac40e28327064a099c491800f04b6248203dc83b00f605b204ac095049101ee41d8a2d107620f419382a701b601ec4088b1b10ba0fb418285250fda16a410f84cd0b4901ee41d82a7107601ec3ff883d08ae1184232882d10421f640a687ed035e014a019c8dd04de00cc002833c8a4b03145fc441b8c060b640f589da821f12f4087432593aa20ea18ec327117d0a4e2928292843f23cc41d41c78ade07820b6c4650fb104de27389130859046619282a081bb05b4138829080f70c74172883b05621864392862f068e09a438e88fb04f6046406e8629068a003c4a286470ec20b244bd816f026e024c11383d901ee197c330866d0436087c0ca841b0b3e01ea06ec2e504d220ec1588605063a186438e871b0e4a04e447d88730c5e251413d89b30bca003c1a28adb038e024406e85c68c33260c41d4617803e24a2302c83b056217bc56987248be719f412d45c781a6096c34186588b53274441d41a9893e06a223dc7170dc906a636b873103510d364548398837306e4191829082731c94317871b10e60c9409c83468277171c23d834502760d322d2c71b11760c9c46e8b2f052e21dc14a82730cae034a14bc2b9036a0a5a271c2a704ce1c7447d827b0e4a18bc38d8873001e175c50581ed0122197226cc2a7064e13643a1862f09c5168606088988b1f120c596449b876a126c23a41af8e3621cc45d871d127e06bc019441384da03d2149c1a314bd05860b0832b0d51092e19384128493024414941c191761ea20dfc1bf038209241258782804f009c01184428b17024c08980f48ae701bc3a682a084870cd43d14181848606021afc35f0a1502ae05580af09850fae10989da83cf12f42c8410f8976276c2598b7b021e079a159c4bb13b612cc0f483ea831f0acc0c745198a4e10ac1d8414d807e0af458d88ff0299144e1068684831f063c46044fb895212ac25140bf817e182a073c70501cd110619381b508250c3e097830f0509075e0ed81d708810ad60ee82b489c31ae40de411f8a4a025c2c9811e87ef03144ed85fb079d0fce0da828c879f0af45ca43bb8c06088c4ed43a1969202921a1c4bb0b1e0e041f94287898a131c4b8883a8483031415e81a5050d03261208749125e032217fc38705fd0c5e3b983cf07ee118c0f083f0851b2d044c48ab88517031c35d805c84ab1f7c288423782c60952118c01d0059000e001814789de168c14586090e7a1cec4c286f90a320ff41f740038b4613844b980030dfa1be43998709074217ca001c2290462051c11b86c10542168c1f7879100061cc44c288ed0ede0a342f740038bea17cc090820107a611ac0f08003077508c62d1860b117e1cec39f88cb0e1a17d41a185ca845313bc2d182290e7e29842d4823109f60c5a114c5a30e1a221c2e582290edd0bfe2c585128317062c17f888a8acb1ddc2d587688a7706cc2f94537925a212a28dcb4f014913ee45e870889e711f423c8399093207b2278c16502c61cb40de44eb86ba152226dc2f710bd13264528873121508f614d82090d2a08f2261c2b50379128e13281bc817f1cf42f486f280c3018405f403d80c22bda018c03100c200f223dc03100c216921c8c03100c20e42220c0610062250a1b4c06100620da2116c061006208b2216c06100622132211c0610062243a209c03100c21c9a208c0610062132219dc03100c20cea197c03100c20cba026c06100990476030811c872f00c40308396802b00c40308014881f00c4030870a81b3018406c423d8062018411e42558062018412a43fb806219a21f8c03100c210421d4c06100620ea2196c06100620cb21f3c03100c21e72104c061006208221e8c061152903ae030803101d50ebe030842c873300c451240838062020a1bdc03114a50d560188a2a86a70184251433d806201843cb43398062188219ac0310c350cce018806112b50b56018861e856b00c430c42a180620184433429580620184321426580c200c431f423780620184313421f8062018431c406980620184034421b80c21892106c0610c75013e030804e83db018431b41e180c218720dec0610c6505ee0188061127505ce13788188283216440c8843006b139c0e8403380c200c4323826f10e21d54198887f046e0ce4202879700d2026c04c867b0cca165c16882010a7500c63cf82a7006600c42f787230e36221c43982950069047e52f81a313b5037e030849713d617dc23a8477041e0f5408a8af6813f16ac3eb8357057d018603087c8812f0e1439440818bce11341c38aa5051101ee2a988b680c3018415389d111c60fea030c3270f9d017e2928b50808b)) (q (ReplayFast.packedGroup 6 0x183c39e873b0e821d0c34a86630dc218bc03180d100ca08940098859098e0ca430788350e8618bc39e868b1032212c27487e100021eb4183868913b6084c4ba40d190b2131c194860f0e76198c3a1862f0e821b8439e86950d16206427480d10fc220d442c8ba700021eb4183868907d62c62000c4c70ee2201c451836b0002136c1cc81ec81a3019c3b8806581b6059c3b98463035e0a3c1a3834b022a04944f7406390b2131c194860f0e761be4331873d1032212c3b8849109321eb410d81ed100e198424c84e900c611b4358826d0bd9018e031854303b20e6427984130bd9001607884f910c620d4077881910b2131c425855f0aba13a43b8855101a20edc304873d0e761a2c37c854300ca124424c86030f5a086c10682e3100e194433d81df000a09ac0b7827904fe0abc05940659096131c304873b0cc60edc03288190ee211d423c80ed086e059418440ed90960edc26386090dba1cec20e86630df2209c23c854301d207541d38b7b05bd0346078883501de206442c84c709f2218c425855f0aba154c3b8855112da1cf43a189850c5e03cc13a86dd02f606bc1cf86c70d96099434d80ed08ce0cac068814884eb05940b184a282f70e8c48140f38ee2124424c86030f5a08340f082e3100e1a14150832b02c60cdc1a4829d04b503c6531885881df216413a885906420b0c26384f910c6212c2af855d09d21dc42a886470cc603bc0788539086a03cc24884710c060b8c16640f190b20c842638771109615742af80ef0c1e1cf437c86630c8e0b0c27c8863095e13a42a8854307ce076c0ee849109321564279860303c20d3c07882c7058a0a840bd835b07ea2a9441383cb068503be3318647098e16c42d985350a6603bc24c81e1054203c423e85eb05a103ce23b80f3168510d62f5847305a10f9e2a1847503ba10d42ac40ef8b6216cc299847901e203bc25143958692076c12d43678cc6191c54580ef11050d6e2ae855f03da078427482c9059614e40ed81dd01e20f9c1cc82a106ce0e541ad417b90b22064190855f0aba13a43b8880704d205ec2588647059225ec29a846f168512c642c8275103105ee190817b04eb1cec4b3417b84d2191c33182c912f605ec0ee843507cd03ce40c827501e512be42588510aa6210a24dc84b0aaa2142247c4ef15b616ba246c4ef0b5a22ca244c1a30445038e403845708c2038a151c42f155a0042026c2a705461fca024c2270099011e0248046800309ac00040038aaa000a234c469098100662348018803711a400d43c988d20f221e2c46907890f2e23483ca821b11a4086407b891a01ea243c48700f51216244807a820f041c03d40fd81fa01ea241c4b100f5120625a807a88ff12e403d4425890a01ea07cc0f900f50f0e240807a81ff03fc03d4105820a01ea1e0c4b300f50efe25b807a8723135403d423d878201ea114c4d300f508061e1807a826b0efc03d40458aaa17142cd84250b921c2437c800b04521c1c45d8609099a1f4409a8791008a080427d85cc809b07f41c84047808e013208ec32704790006000811c81af229406b436995f20da2003c49d000d010e021881887e70a8c1f9445b93a220d2213c523119902062f38080815710bc24d4023804602aa06cc3070b4d009601280d88607016c18143d98e8a21621d5ca4110ad0e9e25d88f08633160c44d41998c8220620a8c1511095063e5e8881882bb1cbc421413588c21dc207ac48f00f5038e3fe89090ff5037e4288785104d02d60fc88a31032201c3aa82e51062263439d87430c8e18bc60582c909b60d1404c81fd00f305d41ec4055807202d2028c2e51161010e21388128053066407140218b8a215c41a8859094a008440c81ab0bb60c8417488d1080a16dc26f84cd0e621cac39a82650d2a1a64317867d02e61b941a48b4d0591008641a86ab10ae1714010807b10b22d0442c84c7085e0b0c25287710a621cf439d88cb0cc617dc59a80df08ee0b8c17d837509ce03a416d81bd0bda091432d809d01ea04d419f402190ae20d425288590042065c2fb872b117600a4028824f0f8500a626285c3005216f430681f1020e116a010c483004200a408380b70085008624180510b1e0ef402a802080a3063c0288b2d02ba01e402a831905b50146350877503e6208c07f82df00a221e203ccb2d02ba015418c8078831f163c241805502ba123c1df83ab060a01e20aec0ff031e041a03cc8cf048a230c0ae8012804301e4082802102b90d064fd874d04c90c2626180f4854b0ecc23c416982d22c6a147c2a7054909f612d82d50d0109b61368324811b0d9404640b5816a02920c7c4af051d05760ae8159091e11fc05240f38ee2206442580f301de0c920b4c85d07da14943e6878d060a2d7a080c85b0b1621543f288590eee0a9c2cf8847097e202c1338a1b0e3a23ec37c82490202029c061818f04fa2bac13d85910fee061417182f7074e180c03d89db0612088c42781d509d2199421b8399064a07b42ae85408203112c42c810106ee284a080c85b0fca1124087844b06ca12f425d858b10aa12fc2cf8039071602940808169068112fe2cf884710b22c6c42e83070a4a12cc1b284bf0e8a0614446459f90b216244848a128b17171400545738bce18022acc3e709e508de0b2823689e713cc24a847883af14fc0eb853c82ff) (q (ReplayFast.packedGroup 6 0x293a0b1c1070909049629184d70fe503de48e884280c721741bf885d16360fb42348c210252067c02a404b850a0a240d282c0800b2164031883502fa0014421884b0aa2298c0ba8125009603dc42b8613093612940ed826103b2058a0edc83514c6212c421812501ee215c0ed8523094a184c206826303ee05540ecc2e303b1076e421852303350766127808a82c7148c20685df049a091c16c40f789de047c30a85230336013c262815712da098439d86f901d603dc23f83bf0bf601740d181e3044503de301807b16f60ecc1f085430bc2075412682e081d70f0c083860306fa2dea027c5230336013c07f810706be142c21383ed090d013e291848501ea11fc1df835f078e1adc02e840904c60ab2025c00502fa018c0ba812514c620d442588190662071427788430ee215440ec88710be21cf439d874309ea17b432386f9156618bc0ef804b05c60b9410782e70c0617fc403847f077e18540d2805d0b8a088c02781d5147d012e19885970592012c0ed820303ba155c16a84f101d6132c20f86dc809710cc16482cb03b6080c0ee835505aa19f437f865f04b615d41a4804b02c603da0efc5f10aa212441ee84a70bfa180c30a82e30b8a0b24101804e83b3215c25281aa824b212c092883482eb298c0be81178fe6093c0da8116823f2de42ff83bf16f5045e02687b0822b007c5a540d986fe142a031c005109605f40ec806314c625243a1862f0e821cec37c86630c8e1cf434a87e110ae210c3b88551049e036440c86e50fe6090440388a30c8a2bd43d984db05ca06e4593831f013206dc1a282c90a7204542fe86150b8a2424027825b104e0f5c33e839704ca132c203411589de1dc424883c1023e131c23a8827022a0ccc1cb83d7080d036612784ef10ae210c3b8855101b2165440388a30c2a136c59388850b8a013c3f983cd147e2dec0ea86030912276a031c1d910ae001442180db00c6201c2f3817480c7018c08b824f1415045e0ec88571096001442181170452059c3b8855103be084c1eb83c1098e298c36e4063844a20640ec885704ee036c2a886a31176212c4f283c100c62df2112c84b055e059c1124229855e059c2e286150b2a2064112c32105ca1aa208bc1d910ae15442488ba5000a05f40ec8117100e0f743b885c503be201c15781671096093c354411787ba215c421855101b220641908b810c2a0894114811702422942114c5c50ee208a4107804e84530c843b885c5044a013c456820316210766002884302fa212c3b885630ac2076424884ab03da193c11480db02e908a621d884b10861dc43f08229100e13bc4a4873d0bda152c00a41d990960014421817d03b21f84114880712822adc3954229909609043f98a63049e013444441d989360014421855103b1089606d828e83b3036c0d7c909010d05f600288430aa206bc0ec817d010e05d42f388571212126a109c2e305f2180c42b41df85ea0bdc02741d98d5606be0d78835000a210c2a8817304ce201c12080c501b2215c24d89090c262174064c38717ba141c0d380c8835f2164002884308aa209c53185e91096093c1338ae9100e1cf40e18985131e1fca0bfca630c11013e02787030ae905f6133880682eb147c35540198bd6131c31e8608800b05d4133884b000a093c21d8859100e006435582bd17b21fca011c3bf00b90066011881909f2218c2a887ad060e212c0028175049e10ec1418285061e01dc0bf80cb02fa01741df801b003202da0bfc2df048a05fa0bec27304e20a1414188590ee20684109819d0fe6055405b8225069e0cd45e5817b93f62374150407780ee05fc4ba4175849e00140ba885914c6008c425855f02f6132c308873d0e76261437c8b5910b210c42198a6310961dc40db82d50cee2a6c44983fd0f7105ee218843309d204942af877102f61334308873b0df205f40db82d50a5505f62668b5882f71dc41d789870edd05d642c8023000a212c2af84e90bda1cf457488591096298c43584cb099a13a433286f10bda1bec0928329054219cc0bd81df02ea1dba0bdc2a10cea13a4449894b06ae1ee2092c4c714e5008e002884b0abe1574092802280c31dc4150806103c20624513412590b2132c26684c7024a212c27487710642298c574873d0e7617b427a86470df210cc0bd81db03ba01820bdc2c912960b9c2704157872208a400940518662014449140239096154c2ae855f000a049442c84e90ee2298c1ff83310e7a1cec3a18b43130a191c317802304ee01ac0bd815706f60d5433f81bd05ce05941ca82c882af07740ab417b93ce0fea011c4e907fe1cf427a868b06622d0c3a1855f0aba1dc4403817b06aa008c0de82ed00cd05ee27481dd0312055e0db817c829311643f04125858605ca08ac3ff06621cec5a183670c8e285c21b81bd056a0b22068c1570219001627c8863106a212c2af855d0aa200141e080d101e71124077c0f101de111a078c48716ae01ea077ca3913260b5c24240ed878201ec14380e916ea1832068c3c10c060b8c42587ad00ca2dea033c80711462cda032c3c110b213a427c8771074e111c4138907090e0a1c1148391002608944b687430dea093c451862f04ea0d1a031c3c1109625b42628287090a0f8c015844e800b13e44318835109621642af855d0aa61dc42a884c701de03c400280670652) (ReplayFast.packedGroup 6 0x228c000800b0c2a00ac3c4859500be08fc00b811111f209ac26288f5044100ae00d88a3000213e421d800b0c2a1e242ca802b0642010c13482e50efa08a439e873b0e861a2c323862f128a09ec007846512f60b2426d816f032a024c33786530165010e00d88c88057205440b859d04d623e41e084c5044100060158001108e006c34f8215101620741728a1b0e3a23ec13d80a710b225140c482490016171460081c50eee112411583c0800300ac00d843b0086000445180908003000400d8043100e00ac40c82e506420f0422480a700ca1314306873d0d16019a032c3c1088e0ddc22480f3074e12140748bc5014216fc07c864503d205d2021c01b114623a45a080430036228c4be404380020f042238377089200ac07983a70036228c24280e9178a02842df80f902a607a412a845303f207bc52782e30fbe0e4c2cc8183035a1d4c021402b805621642f880648057000400d80a510860e9c5bd802b1102012430a84c70af209340f580d10e76139c40388a304ce0402068c60d0636106a015c001014a006c4258a930056131c4b6873d0e861a2c34a862f098e212c00288070ee2228c12784db04ce1f141b5800f086e298c0db8325057d00ae00d83c10055030e273836a814b274c5a0800100360f04024802b814a111c0158448814b23c42248b7b01860952024c3c1110218542bc860300ee2dea000cc130002006c02480d11146006c21d8091898e2064190880705ca248c05284390e7a1cec3a188310d2a0d9c317809104c20c7c28440d18036000402488a308c2287c406404980020f042248447120e03c2000c5f101a2006c02480e101ba210c04380db100e220430a85791146093c5a082670e7600041e68b7b049a07ac2738101943a28643f9818504450006451880716821d0c31782670e7a1a2c007843b09ce0002070c049003610ec06e8827108600144258a93010e036c40388a3049e2d04133873d0e7e1d0c345862f001e00041b683b5084212541ef40dd8036228c4748923098e01262f8804901a32164032c465020101261e080490722055c06e84c501a2210c002884b152605fc39e86e9010e006c40383c10892111c061836504aa140c1718b7b03220f3403240dd878222040f88615050e15e409a8b7c81a3006c45183c112fa0122052c06712721a1a03bc13500f601c610181050779016e2f781c10e3501264988486805700ac0774039825a049c077844c8037006c55284bb1636037400dc04900ee016c0628289114201c41e089db097a12ec30a819d0896006c1bb8039014a0344086845302960382024c05b00e222842f383c1009209cc30a816503de17bc38d88bb118e2f1a038c14100b709cc2f8807101b60314292868900b60d740c2810f0782112c1b281d704fa04044b18875143509f63de88c7121a1c7a0ebc31b163207ba087cb1b00e301c402d810f0342276a087c071089103be03d8a39090901c603b80ef078209f4024827300e22f1c47481d680e311141e083a7021e251c4d080710a4e0e741d6842907920d8a13ec04904e6002c11f826a81df031c024827303ce03bc2f7871b1176075c08542558c0209fc301405b8ae6016c30a42298452002a0f3c2850f5901de18989db00ee161c45085e7097612f41e08615010e031400d885d120e04ac344401b93fa07ac1818975174e006c1e2828680ef0c4c2f384bb097a276c1e0804904e6021c062827110ba0e2c03b85ef03de1c6c45d8873118e258a03bcbdd00ee0c0a0d0c289033a0a240d0848a83af131c051414188021612076c2550899012607680490c2a2282076c0491142216407680c5163612441e089db0bf60fdc5a084c70fe61cf439d86950cc605043728818828307ac181893501d20a945b440ed849e216402485790b8a17e43b882730fc2059c07683c113b62d0426381fb0e7a1cec3a186950c5e0d2c0b2817302820a344a789ef07e610dc0db827c82cb15e415988a10bf6276c22889a1128e122a076c7ad07d2180c0b9881905c622b435286a30c8e22ec1658b4101d204d403d40498092216206ec29d154901260f385370bf2210c428884b064e298439d86f9112e1d0c31786630e7a1a5437486db0fe6200c1d9800515261dc4139843b0c2a03b430083c113b601243f080c5079d01261dc83b7076a059c231834b0eb20374024837281db0c9c3b882e3060e0d1c19b881902ca075c07641e7855a0f045a0873d0dd217e4002884b1086079c140885c83cf0ab41e08b410e8618bc39d86f913b6079c19385f9108609cc3f0816706960944186884b000a298c3c8806b03aa1fcc0d083ba855b17e4139832710962ba43a1862f0e7a1ba4002884b10862c6c3f08167068e0b8c3018591018e1134140c3650eb102060da87f280b716242f383e90102180c02c805b05021dfa14ec3a7010d0a1e1de8b68850b180413fc5910c2901de03b801a84e70a3c3c6804c84e30c341e7426d8ed621b442d426b898e23e2130c095016504661918118849b01744ed8449025a180a123c9e510b108a646383c10c2a245c110c5fd0c020884243848511221472112c23d090d084e09a854c840703fc0fb8775020d07de100854683c71b4c03d41df847212ac36f41dd8a8e208c09a805c83b713f428284ed041600920ecc7370c15067e07f848482fb04d424341758b32)))) (q (q (ReplayFast.packedGroup 6 0x78c39d4081898a028a03fc579154a0fa423f860700b900fe0178859002e006401188191086139c0b9824f000220d43b885c50d561154413807f0c1a074439e87430d2a18bc4d9887f0dca06e40db80cf0fe60dec15e803f0cfe03940af803880ff00bc00088350d56216400b80190046206442184e702e6093c3b88579098a137c26584cd0146013c55283e90d4e1cf423f834b10e201741288599081607dc05b827109d60a22027c6950bda0ebc4d94049877e01da023c0a3090a010e23f805c805f005c2e28001113a010c22b802e8087000444e83270032000400b889d13a615e4305860d0b3213140fb86a102c611fc0ee401b8996133400d402f88b60c9c153871d0e361c9445d88730c5e203c16987550dca257c4fc84050066099402340238af201c418387ad05be11fc1df838e8033000400c8835000a212c22a84ef005e006400b80230b1213e403f873d0d16010c40c81730092201c45187d305ca09e40c280f68093006403f873d0086206401180170d2a162448f80488087008c00b801910b201fc39e86950d16013c40387c500860202027c023002e0064425885900fe1cf44c28125000220d4027814880ff0064030c85914c61372027c5890f5a11fc1df805d034e16844cd404782ce19f401c4043811e162402785230336055c075824505c617ec45580ef1419008e0008019106a00144258a9300461154017c001106a124c2178859098e1dc400b85c5049e18340e8836b0e761d0440c88070cc61be455984f70dc20c1c0558a8508ea03a41dc83b705be0cd40ea83f10b6614fa011c01910b2212c4218a930002001441a877114c6116412784dd004601ac39e873b0e8610c4219843d0dd21a5437c862f0a061e440b781ff06f60b541fd86550cee0a6c3d98af501a60c7c54d40238046201c42c86c509b9008e42c8843002e000426e806b0e7a1cec3f985ed0df205cc3c88307005e075416f80ff019601fc0d080228033000400c889c805f0c1c15e8bf9170a0a0c06083bf0bb1006600084570031006e03482750d0a00e200cc6bf1651005e000800b0c2a005c0488835003215fc00685fd100e124400d82c3011e10bc263821e8037005c30a80190afe17f44578131001a02440008c11005e0c4200cc0910142000441a88510ee2005c298800b1086018400d8493085e18244e2873d0e761cfc00c809d0dd21b444c280850cc61c344808905088611d42b3804702ee010c089835714d5006e0308091002e14c430a800b0036027c40c83210169027e00b8615013d018604888430142000441a8851002e185400584c5098e132c266801b100e018440c80a3014a11fc0cf40a596f6005c30a89fe81470efc0be406189ce0c84438826905ca1cf439d873f0bda1ba434589850c8e1c3421884330f5e24041648567045e0182050c09110a2168c005402f843a00ba048c00b0122028445188ea8143000433c800a813f1ab423f83bf16f627fa048c0170c2a002c000801b098e115c4f887aa80372bfc23f83bf154a27fa00bc017000a214400585370c2a212c00d80910e7e1c3439d873d130a000441a84ef0ee2093c55984ef12ba051c4d2809f13ce090a048c24710e2023c40c401b802e212c277800b0a6e0014000883510a21dc4421836f028e006c39e873b0e7e1d0437489850df21c343ac895509fe269443e879107de1f2c2e5825702de0e6c11b86b50cd619cc33a81e106a6064c54d8779015e0bdc091401b8016006c00bc0010016115c00b408f96f2047c23f859280ff0c1c0f3407b917621cc49588dd00de2cbc5b18291052a06dc28b8515069a035a024c6e50fe5010e26783fd08e900e61a5807f068d006e11f84dc802f1f8c59440018002005c01c857f0f12242430a4017802e216400d8807000200e42bf87890c2a010c40c826905ca0c8402489670e76191c16481d50a9a15241b885d101b2142c1c383c48093006c00b8807008620641728269000200e43c486150afe21641e089f713b203b41bf80490fe60c84372811700cb1a4c2cc8647150501262bf8523084e1d7c0cd80fd0256121453d8b8702ad010e00080390f1218542bf801710b2006c403804904ce0fcc3f985230ebe142c0d1838713b615a201cc01710b2006c4038005109600e440c82690642298c43884ef0c8a0afc39e85ed01d20ecc23983c100f500e600b88591096006c02188a30071010e00b801b042100e600b88590002165430a8a63000a212c27785890072279439d86f90a7a006c403852301b2066c047885913ca1d0c317873d0d2a1a2c3b8824f15ea136c13381b7001e0c9201cc043000100ae33381bc802f000400b8589121200ac509801b11462392015c0650056000400b85890036228c27c83c10c060b8c4ec85ef0e3a1c8c392809111f6191c443862f10562074600869f128a0c7c0e28523088e06143af803901de213c02e80e9091e12340fd82cf052a05bc56c4091803601941e08001002e162430189d90e3622ec04884c50722055c05183bd0a9207941264091890a121c093825280cb000400b85891212284c00d80011146005c03285ef0e3622ec2c484c70c1a1824050831b0b3203442de882316f60c2c04840a180ca27940a840918efe281429180e680cb000400b858900870f043018b8916f500ae00080170b12006c07140178036) (q (ReplayFast.packedGroup 6 0x148c2bb875101b20e1c021400f8136007c39d801a801b00642e28023001e023c40587f705f2014c4ab84ab0952023c38e88cb10da1c6c4398723110e23ec3fb82f912ae12443bb84f914b620ac13388ef031604e40c3803d091a0032007c0230fa6018c00c85ef013a1c6c45d800f010a1c6c45d894902a102162908b50801f05b42cc85bb0c12182c26284c70636003c02780311609018e03f81f500ed0156240805c8047027400c80851192006404e808500ce006404e80851426006404e80850c2e063c0118085070e0dfc02180550aa2245403e806280ab02141c3837f0a46066c3a4826300ba03ec02a80868087148c2bb8043084e066c1de80fb017a146a042c523070a296c04b89150526297c02e8519039e1b8a033c4610109018e07f848101dd01862488ac28047148c39487f0803300bc051809d0031006e4fd809b0ee209a400f887106421d5434986a5080a2a3c207809506790066017809b032e21644038843004610ec03082c3003200144258a63015a21b443d84e5112a1bdc398872b0312261445d8235065e25b200cc09b032e201c3b8843b00321cf439d87430d161a54465862f0d220dd411c821b0ca2093c0338a0b04c100662e2885901361f444fd80190d1a21b443d87310e6a06444c2862f046a099433e825b049e2b3200cc5c510b2026c3b885710ade018c26284c7009e00c424284910902250402e87310e6a2a7c4c2862f063608d400c801a80c715bc2b8855113f61f443a68609068209d41508599037a018c0ef8735083218bc2ad40638d220dd411c81e080c3201c04d881900c216ac08a40018002018a05ac00108d102ce00083508043000401040af80020eaa056c001037502ae00081c88153000433840a7800206aa052c00103a5028e0008b02814300045c7409f80022e8204ec0010c25026e00088568133000441b40918002214a047c00110b502160008828810300043fa407f8002206a034c96d0c561cec54d88bc80c30004273880710ae1dc440c8269003e0bbc378873b122608d44fc829500d20a84327867b00c201fc2fa872110f61cc43958a7d0bda1a6436c81130a9501fe17782690ae201fc11c84ab0e562b2c357869902261402030c00110ae201c40c82ef0ee2018403f85f50e4221ec39880a903221ba41b4407f8ae2071a030c2ef04d212ac0568aca805f000403088451002211c3b2802e80f717bc47c89a90e3a11ac12e4061800201842f7871d0dce246438d88bb0e46221c3cc800b09ce244c4fd86cd11961a4411c842c80ef13644ab40618002008c21d85ef0e3a1b9c465891900c2216c405801f047201444a0826d103a124424b8031090a055c000871d10b6007c40e82f903e20b8418d84e280c300042f7871b11761c8c443871d11961b9c27380611012011c038c9fb124e04da030c5ef0e3622ec4fd84650bde1c6c45d8723110e139c48988730e3a0c542f583270c16026c2eb40518ade12a44d4404f890615ec03b40498bde1c6c45d8723110e08d438e838909ce1b9c46580470e4a18bc024813d06560e3428980388093139c4898235026e01a417e86850a52255a023c5710bea082c27f40438bba29ec2a3403f8a9215f42ef823b02d500de24080128047000401b8023160500de000802310ae201c41a84a512821cac45d802100c1008e45184570ffa20bc41c8001106e1d742f7871d0e461c6c4658887117621cc3488239004500d61808a6912ad00c607f8a0100e100be2f788ed0061008e26881368033000442c88570ee2093c2114017890e08040b1401382ae003e1128485020a004a006c1e1041a0464150866f052206c40ca4001801e000400688a300461dc442c8835100e131c2498b41085e099c22c883106d61cec14681790cc611d45428359013204fc19c865901a5003600c8035001e005c2bc80010c92003401f8859106a131c2498b41085e1cec331847708ea116407483b30fc21534558874f03020ef42dc80370e1e0c1c46c868f0bc611540178826807f00fc00b8019006a000416180cd006d00fe00c8035002e15e400086ab0ba6066429086ed0f5a0ac418c850b122207cc1bc812900a900d60078001008600fc0238859106a210c263842f0069011e0ad889d054e09bc4e8807b0e35010e0218859106a210c40384c7085e030a021c9cd113900fe00780190002008c42c88351032131c249842f16820c1c39d866308aa11dc22c882701d21f8446c8961048a237c19f8159005f114c1ce893c8047000444e89cb00022274263800f8032003c00b8579000200fc011802f100e228c42c881905ca0444291819b02661d7c2858793030a068c1bc842711ce03f4343804711761a5a011c579001a00dc290874f026a303c1f4888f0085003e0178843000220d442c80190a62093c01188071146099c027803f10320b9430680510e7a1cec3a1868b0c8e18bc27388ab148a003c2cb8ab30da900fe00b80190af2012400c80170af201c401f807f17aa237a03fcb7b05ba07ac0218602809f00bc011880704ce228c1278843000220d442c87710032005c2e284c50996133404084e7007e206423d82e5009e1a74353873d05920d14438823303fa08b42f9403f8af201c45bd804703d60b7a011c02f049e216400b80190af2008c40c803f0532013403f83bf026a180c17180810c1a) (ReplayFast.packedGroup 6 0x124438e808d088d00263de80370876071400089d1051e1c7438d89a90dce22ec48c8009108e252441f4009919617d409086e709fe011c1d28025043600240b88664801f00dc0e280010032003c4e8828f0e3a1c6c4d486e7119622ec24f84a10bea010c4238a9100de2cbc45c40439352128424f8491002b2a3400a4037806e1714000808b063a1efa01bc037007b00041474037806e17bc0368001178d00de0d981c5000200dc42087bf01161db4024403780320004049804f0062018402e82db00a21204044400f8126013c018806100ba091401b4001800202a404782a7001e010a01dc4830902024401d805c800f001c01e4001801e002c00082a70bde1c6c45d800f00470c9c33c860a8003008c00780b1007e018c0008449054e14bc24084911352154404b40238046003c0384023801e006401f80830892112c01183ed0aa20284030809106ba0ac200ac01503b5003644f800c816f247c006404b80960032000c001001900a6014800c8167192400640b184820032056c88f001901d603a800c814b02ec006409f8632003204cc2050019025e286800c804b005401240958e1e0032049c451001902465ee800c81032684006406790ba0032030c3050019015e586800c80a3031c006403f818a003201ec015016100ee0d3800c80670694006402d857a0032011c00d018a11241538216803b02740188109007e0ac40ab854501e9003e011801d001e00cc0064023801e007404e85d3001a006401180c510ba2c6c06484811229008e00682bd0045009e00a849d085e0064161871d0e3623b436788cb0cc622ec0138b2100222cd4037820f11ba0cec01e81a907b60f54221814301260bca00ec00f00c622740078019139a003404e81c3003a15dc04a803100fe00fc05b83a10779007600685210f260d84182805d01fe0304598803a801f0074007801d00ce0064048801d00c202042f7871b1176023c05488c6803b00b42e98061005a007400680c50032112442e83ed016a2f741c580570461007601685d3001a0184016809d018a003400c844908961204241838b17ba017400e894d043214b43a4402d80c2006402883d90e3a232c44e802d012101464e6805080db24e438d402d801a0314224885d09220e0429d8305016a2f7402b812912c200b2028c0610032024415385ef0e3622ec49184570bde1c7437389190e46221c46587eb105e0bc4028806d0751024600680c51636112c240848306ee01745ee819d020e0c0a030c09100ce003403080918122020c2e94095801a00c404a4091801a053444e85c508ae024204ac1f312c20c142bd8212812300340a681c50eba20bc153804881170aac0554019854e0062042c2bb0fb5020615c8080807f151c2a4803f026a08f42c689a6810705a4006407f8a421ce203cc00d111e0a2c02a844c80ef2c6c006407391a60032031c00d018a29c2030c14d001d00ce00085d28047143c00640198066018400c8777103a0f4442a401980c207bc00c84f9117e205c3b6802280c3018c2e980630bde1c6c439807308ae0182039c00d0032070c355406380c6003440e89c10922042a031c1ef013a006427c85ef0e3622ec305859902da0bac2b2802280c31b0c0814053810e00be006838514b629c402980610515008e45f85ef13821c7438d87250046232c45d862f157a2ba459383dd0079008e190838c8033018c01981ef0046211c40987650031008e01981ef00c6008c41c881d09ce0ba413782a30bde1c7438d8725071a1b9c4658647156621cc317804712a60b2416580790f0d008e019802f0bde1c74391871b0dce232c44388bb1232008a017c1ef0eae00bc2f782f1052e1c74391871b071a221c45d8145026d006641788bf0bde270438e871b0e4a0e34256801880e3115c05240638066018c2f7871d0dce246438d88730e46221c465807100e6211c3fb863109ce09bc0288a33031a263c44281e108060cb2039c5ef0e3a1b9c48c871b10e622ec391888700e60aa43f740739196008e103802280e317bc38e86e712321c6c45d8723110e20743f48813031a01c2019c07f011e027c2f7871d0e3622ec439860b13f211940194063838a00bc00682e903de17bc4e0871d0e361c941c684910dce232c45d862f12322af41a28347164e0f740f080830215014e24188f0806b120c0ab817c805f02cc3ab881d10261714024401584ee0036006802f01361dc4403819710a2216405185a31146093c133811d002a092c3fc81150c16022c208843f035a212c40c829f0922061441a87e10baa02e2017c00d114600bc27c8053011e202c42a877713060be4133871d0e461c6c392813912ae222c01a88cb0e1a221c439862f130221b40dc856b00e607b40f089e70cda0a840ca81b507f224da029c05311460c72029c8a300ee018c006876d11c2014a039c0730276046c0f04077801a02a40214063801a1f9c45f880480a700345b28208808722fc048400d91460032011c8cb146627e409b401f810e1484538838514b604bc1d8842b0169006646588bb0c5e2af45938ae90079003600680190136006e42c8835094a00840028a63049e073200cc00d113a003422b87fd01320be403b400f88ae0262006c019001a026c3b8880710b2003c22087f2801f21640078819013a216404d805f00360014531825e8037))) (q (ReplayFast.packedGroup 5 0x12ac254820d03c219ec15084cb00d100760008003001200643f08167108621642e281c5003a125c263828f049e2d0403e86350e821d0c2b8856f05fa1b8431781e10ee60d2c33f86c908c61baa00ec001038a00643f081670026210c27385c5051e093c00e800f801e008200ec0010006002442c884b000a298c3548ae9039a048417d873b0e8612a410686f90c5e1a1429f834b044e00e200cc0030002004c42188590032125c263800b004200fc03b806701060fb403080b5104a024200cc0010026210c42c80190fe6008c010801c804700043f9800f003b298c03540198002000c42c824f010620d401084a5000a298c0e64013800200240018819002a216419082e91086139c01080130fe60bc41c180190fc2290c4998167056e1a9c35286350dd2232c1d283a88033000440c800100061fcc03b86e50922035200ac001000621640028a631249004e00088591086020c000800300121f8440c832102e60a3c4d78b5d0e221a9c35183dd0ae212ac34a88bb03c206e40bd4011882e1822005c001000621644258a631355002600087708007026c000c009007a000c00080110bde1c8c443870d0e3a1be4465801905861ddc602884f10aa23544d485f510fa1e441f78b3302422a6c1e9802a80070004008805a8003004400588e5002217bc38d88bb000210ec011400180020c7441940018006000400c801303e20054030804b160e014455440158b02084a009c019002612444d4855100060004017803500761d9c03c4011802a10ec2f78003002222742f7871b1176117c00089490fb9004621d85c50e3a232c27c80010032005c00882e30096032c16d845f0636009c44e40178aee04240598031003a004c0ab80f507ca018200ac0150bde1c6c45d800300020064014801f004a010400b402990720c9c611402580060004029401f8066148c05b82ff122a014404840178002007a00ac001000602cc2bb8019058200543ea85210f2601fc04f8061014a017200ac577035d000e0018009800202ba001c009002a1ef40d9800300021e04000802502b9005600a800108ca02aa00ac0010d5600640078497000600043c080191352255c2a882e3160e05541ae8080801f013c0188061048a0b7c00981eb00a9000e001800980021aaa001c0370002002400787bd011600944208847000620fa007c0090002022c0078841063a211a007c0370002002404589a9092217bc38e88cb0bea048437381c5001e127c00a400f919617d417184910032004c12281f1126a153c0148425002d002601b8001001e1ef40048043051e0092021c7bd0002211c41f87a7010a01ea012c9a90bde) (q (ReplayFast.packedGroup 4 0x2c425849b0ddd003600180050002002c008800d00261fcc38c804d04b206d400788270a5e026402c8051012206140e5814f0b9d003e00280030002004c38c8011037e02541c2800e80270034008805f0002209c000800b10b2093c2d181d8801b004c005800500021fcc12c804d0022216412785a3001a132438380de802700442a880730162021a008c001000a028a006c0050002000c1c2855109360034007c0ad00e9002e002800110a1001600080030036000c00088590026002c0028a6312d1002e000800f0016007c3f9801310b2005c26383f30b3217a40084017813a05b2009c0030002002c42c800f002e00145318013106a093c00ac4a50399004e00088590016003c00b8a631096007c3f98bcb09b9003e0008819002a000c000885910320c84174800b0aee02cc3f9804d02e61b940da80650f61002e0008003001200643f0884310b217140b3801d0fe60bc41c182b70016125c263824f07e62d0431a85eb0e761d0417e86630dc20c5c23a400b8006000400c87e1003a1fcc15b884310b20e0c17880130586003c00080030012210c273885910960014531800b0656058426681cd024201a4254802a80170004001885914c60014425884309ce008429d800b0e621ccc26586e90dfa0a843ad853d0cea1de2010c0030012) (ReplayFast.packedGroup 3 0xf002a00040058009000600442a880330a220d942b5856d0aaa004c413800d106a216412785a30c161cf439d86d1130a232c33189e7166a06f40f686b906aa193c002849d08ba001c2214005800a0004001800d002600442a8849b0066144460785470b8210543ea8013001a303c0088033005a121c005800110b2168c24883ed00ae029a009c013002b000400587f3036a013442c824f0b4602fc3dd4013802201cc2a8800f8016000c000800d106a216412785a3002900360058003000200344258011001e1fcc02f8045104d003e00180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466075 : (runProg 6 (evenMask 217) (s2466075,get4 s2466075 0) p2466075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h32 h44 h48 h51 h52 h58 h59 h61 h64 h91 h96 h105 h107 h112 h115 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466075 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4056,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1065 6),(R u7 Z1976 7),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 (R u6 Z317 6) 7),Z1312,Z2306,Z3547⟩,⟨Z618,Z1500,(R (R Z2565 u52 52) u58 58),Z3816⟩,⟨(R u65 Z830 65),Z1730,Z2785,Z3942⟩⟩,⟨⟨⟨Z35,Z4104,Z35,Z35⟩,(R u70 Z1103 70),(R u48 Z2022 48),Z3323⟩,⟨(R u65 Z399 65),(R u27 Z1379 27),Z2339,Z3613⟩,⟨(R u6 Z653 6),(R u32 Z1538 32),Z2685,Z3861⟩,⟨Z882,Z1800,Z2810,(R Z3974 u124 124)⟩⟩,⟨⟨⟨Z188,Z4149,Z188,Z188⟩,(R u71 Z1146 71),(R u44 Z2128 44),Z3384⟩,⟨Z459,(R (R (R Z1426 u91 91) u96 96) u124 124),(R Z2379 u112 112),Z3670⟩,⟨(R u7 Z700 7),(R u32 Z1589 32),(R Z2725 u61 61),Z3885⟩,⟨(R (R Z949 u91 91) u115 115),Z1892,(R (R Z2857 u115 115) u127 127),Z4002⟩⟩,⟨⟨(R u7 Z286 7),Z1196,(R u48 (R u44 Z2240 44) 48),Z3446⟩,⟨(R Z575 u108 108),(R (R Z1480 u89 89) u125 125),(R u48 (R u44 Z2446 44) 48),Z3762⟩,⟨(R u32 Z745 32),(R u65 Z1679 65),Z2761,Z3921⟩,⟨(R Z1027 u5 5),(R u70 Z1935 70),Z2908,(R Z4029 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4061,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1073 6),(R u71 Z1988 71),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1320 u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3564⟩,⟨(R Z627 u69 69),Z1516,Z2586,Z3827⟩,⟨Z854,Z1741,Z2790,Z3948⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4111,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),Z2043,Z3331⟩,⟨Z424,(R u27 Z1384 27),(R u48 Z2343 48),Z3619⟩,⟨(R u70 Z668 70),(R u32 Z1543 32),(R (R Z2694 u115 115) u124 124),Z3868⟩,⟨Z892,Z1837,Z2815,Z3980⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4158,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1153 71),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3390⟩,⟨Z468,(R Z1450 u61 61),(R u48 Z2386 48),Z3690⟩,⟨Z709,(R (R u32 Z1611 32) u64 64),(R (R Z2748 u113 113) u125 125),Z3900⟩,⟨Z953,(R Z1902 u69 69),(R (R Z2880 u52 52) u64 64),(R Z4009 u124 124)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z1223 57),Z2276,Z3488⟩,⟨Z580,(R u32 Z1485 32),(R u57 Z2493 57),Z3778⟩,⟨(R (R Z789 u96 96) u112 112),Z1699,Z2766,Z3929⟩,⟨Z1037,(R u70 Z1944 70),(R u57 Z2927 57),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4081,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1086 70),(R u71 Z1999 71),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u1 Z370 1),(R (R u27 Z1344 27) u59 59),Z2329,Z3572⟩,⟨(R u6 Z635 6),(R Z1528 u96 96),(R (R Z2592 u113 113) u122 122),Z3832⟩,⟨Z863,Z1745,Z2794,Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4118,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1124 7),(R u57 Z2072 57),Z3341⟩,⟨Z442,(R u32 Z1388 32),Z2360,Z3633⟩,⟨(R u70 Z679 70),(R u27 Z1547 27),Z2700,Z3876⟩,⟨(R u27 Z903 27),(R Z1851 u108 108),Z2820,Z3987⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4162 u124 124),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1163,(R u123 (R u107 Z2215 107) 123),Z3417⟩,⟨(R u27 Z480 27),(R Z1454 u61 61),Z2398,Z3710⟩,⟨(R u71 Z721 71),(R u1 Z1644 1),Z2753,Z3905⟩,⟨Z1001,(R u6 Z1912 6),Z2890,(R Z4014 u127 127)⟩⟩,⟨⟨(R u71 Z308 71),(R u57 (R u27 Z1231 27) 57),Z2285,Z3515⟩,⟨Z596,Z1490,(R u57 (R u51 Z2502 51) 57),Z3786⟩,⟨(R u1 Z800 1),Z1710,Z2771,(R Z3933 u124 124)⟩,⟨Z1045,(R u70 Z1951 70),Z3158,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4087 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),Z2011,Z3318⟩,⟨(R u1 Z379 1),Z1375,(R u48 Z2333 48),Z3589⟩,⟨(R u6 Z644 6),(R Z1533 u96 96),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3854⟩,⟨Z873,(R u51 Z1752 51),Z2806,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4122 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1130 7),(R Z2086 u43 43),Z3376⟩,⟨Z451,(R u32 Z1393 32),Z2365,Z3661⟩,⟨(R u7 Z691 7),(R u27 Z1553 27),Z2710,Z3881⟩,⟨(R u51 (R u27 Z916 27) 51),Z1869,Z2835,Z3994⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4166 u124 124) u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1181 32),(R u48 (R u44 Z2236 44) 48),Z3427⟩,⟨(R u107 Z513 107),(R (R Z1476 u89 89) u125 125),(R u48 (R u44 Z2436 44) 48),Z3739⟩,⟨(R u71 Z729 71),(R u1 Z1659 1),Z2757,Z3912⟩,⟨Z1017,(R u6 Z1923 6),Z2903,Z4023⟩⟩,⟨⟨(R u71 Z312 71),(R Z1291 u58 58),(R Z2300 u61 61),Z3522⟩,⟨Z610,(R u32 Z1494 32),Z2541,Z3803⟩,⟨(R u1 Z808 1),Z1722,Z2781,(R Z3938 u127 127)⟩,⟨(R Z1055 u69 69),(R u7 Z1965 7),Z3198,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4058,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u6 Z1067 6),(R u7 Z1977 7),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1317 u89 89) u122 122),Z2311,Z3548⟩,⟨Z619,Z1512,(R Z2566 u58 58),Z3817⟩,⟨(R (R Z840 u89 89) u113 113),Z1731,Z2786,Z3944⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4106,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1105,(R u48 Z2025 48),Z3325⟩,⟨(R u65 Z405 65),(R u32 (R u27 Z1380 27) 32),(R u48 Z2340 48),Z3614⟩,⟨Z656,(R u32 (R u27 Z1539 27) 32),Z2686,Z3862⟩,⟨Z884,(R u44 Z1804 44),(R u51 Z2811 51),Z3976⟩⟩,⟨⟨⟨Z190,(R Z4150 u124 124),Z190,Z190⟩,(R u71 Z1148 71),(R Z2142 u58 58),Z3385⟩,⟨Z460,Z1428,(R Z2381 u112 112),Z3675⟩,⟨(R u7 Z701 7),(R u32 Z1598 32),(R Z2726 u61 61),Z3886⟩,⟨(R (R Z950 u91 91) u115 115),Z1895,(R (R Z2858 u115 115) u127 127),Z4005⟩⟩,⟨⟨(R u7 Z295 7),Z1202,(R u48 (R u44 Z2241 44) 48),Z3456⟩,⟨(R Z577 u108 108),Z1481,(R u48 (R u44 Z2448 44) 48),Z3763⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z1687 u105 105) u113 113),Z2762,Z3922⟩,⟨Z1032,(R u70 Z1938 70),Z2909,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4062 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1074 6),(R u71 Z1993 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1321 u122 122),(R Z2326 u125 125),Z3566⟩,⟨(R Z628 u69 69),Z1517,(R (R Z2588 u113 113) u122 122),Z3828⟩,⟨Z856,Z1742,Z2791,Z3952⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4112 u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),Z2049,Z3333⟩,⟨Z431,(R u27 Z1385 27),(R u48 Z2345 48),Z3620⟩,⟨(R u70 Z674 70),(R u32 Z1544 32),(R (R Z2695 u115 115) u124 124),Z3873⟩,⟨Z894,Z1841,(R u51 Z2817 51),Z3981⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4159 u124 124),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1155 71),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3412⟩,⟨Z469,(R Z1451 u61 61),(R u48 Z2390 48),Z3691⟩,⟨(R u71 Z714 71),(R (R u32 Z1612 32) u64 64),(R Z2750 u125 125),Z3901⟩,⟨(R Z973 u52 52),(R Z1904 u69 69),(R (R Z2881 u52 52) u64 64),(R Z4010 u124 124)⟩⟩,⟨⟨(R u71 Z301 71),(R u57 Z1225 57),Z2278,Z3489⟩,⟨Z583,Z1486,(R u57 Z2496 57),Z3780⟩,⟨(R (R Z790 u96 96) u112 112),Z1701,Z2767,Z3930⟩,⟨Z1039,(R u70 Z1946 70),(R u57 Z2928 57),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),(R u71 Z2000 71),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127)⟩,⟨(R u1 Z373 1),(R (R u27 Z1345 27) u59 59),(R u48 Z2330 48),Z3574⟩,⟨(R u6 Z638 6),(R Z1529 u96 96),(R Z2593 u122 122),Z3833⟩,⟨Z866,Z1746,Z2796,Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4119,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1126 7),(R u57 Z2074 57),Z3372⟩,⟨Z443,Z1390,Z2361,Z3641⟩,⟨Z682,Z1549,Z2703,Z3877⟩,⟨(R u51 Z905 51),Z1852,Z2821,Z3988⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4163,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1168 32),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3418⟩,⟨(R Z496 u43 43),Z1457,(R u107 Z2419 107),Z3727⟩,⟨(R u71 Z723 71),(R u1 Z1647 1),Z2754,Z3906⟩,⟨Z1003,(R u6 Z1914 6),Z2892,Z4015⟩⟩,⟨⟨(R u71 Z309 71),(R u57 (R u27 Z1232 27) 57),Z2294,Z3517⟩,⟨Z599,Z1491,(R u57 (R u51 Z2503 51) 57),Z3787⟩,⟨(R u1 Z802 1),Z1715,Z2776,(R Z3934 u124 124)⟩,⟨Z1048,Z1952,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4045 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),Z2014,Z3319⟩,⟨(R u1 Z383 1),(R u32 (R u27 Z1376 27) 32),Z2334,Z3591⟩,⟨(R u6 Z648 6),Z1534,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3858⟩,⟨Z875,(R Z1768 u43 43),(R u51 Z2807 51),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4137 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1139 71),Z2117,Z3378⟩,⟨Z453,(R u32 Z1394 32),Z2372,Z3663⟩,⟨(R u7 Z694 7),(R (R (R Z1582 u91 91) u96 96) u127 127),Z2713,Z3882⟩,⟨Z925,(R Z1874 u5 5),Z2836,Z3997⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4167 u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1186,(R u44 Z2237 44),Z3441⟩,⟨Z527,(R (R Z1477 u89 89) u125 125),(R u48 Z2437 48),Z3756⟩,⟨(R u71 Z730 71),Z1661,Z2758,Z3916⟩,⟨Z1019,(R u6 Z1924 6),Z2904,Z4025⟩⟩,⟨⟨(R u71 Z313 71),(R Z1292 u58 58),(R Z2301 u61 61),Z3524⟩,⟨Z612,(R u32 Z1496 32),Z2548,Z3805⟩,⟨(R u1 Z811 1),Z1724,Z2782,Z3939⟩,⟨Z1057,(R u7 Z1967 7),Z3200,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4059,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),(R u7 Z1978 7),(R Z3210 u122 122)⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1318 u89 89) u122 122),Z2317,Z3550⟩,⟨Z622,Z1513,(R (R Z2567 u52 52) u58 58),Z3823⟩,⟨Z845,Z1733,Z2787,Z3945⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4108,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,(R u48 Z2028 48),Z3327⟩,⟨(R (R Z417 u89 89) u105 105),(R u32 (R u27 Z1381 27) 32),(R u48 Z2341 48),Z3615⟩,⟨(R u70 Z664 70),(R u32 (R u27 Z1540 27) 32),Z2689,Z3864⟩,⟨Z886,Z1828,(R u51 Z2812 51),(R Z3977 u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4151,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1150 71),Z2161,Z3386⟩,⟨Z463,Z1436,Z2382,Z3686⟩,⟨(R u7 Z704 7),(R (R u32 Z1609 32) u64 64),Z2742,Z3896⟩,⟨Z951,(R Z1900 u69 69),Z2859,Z4006⟩⟩,⟨⟨(R u7 Z296 7),(R Z1210 u96 96),(R u48 (R u44 Z2242 44) 48),Z3467⟩,⟨(R Z578 u108 108),(R u32 Z1482 32),(R (R u48 Z2459 48) u64 64),Z3775⟩,⟨(R u48 (R u32 Z755 32) 48),Z1693,Z2764,Z3925⟩,⟨Z1034,(R u70 Z1940 70),Z2910,(R Z4031 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1076 6),(R u71 Z1994 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u27 Z1327 27),(R (R Z2327 u105 105) u125 125),Z3568⟩,⟨(R Z630 u69 69),Z1525,(R (R Z2589 u113 113) u122 122),Z3829⟩,⟨Z858,Z1743,Z2792,Z3956⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4114,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),(R Z2059 u112 112),Z3335⟩,⟨Z433,(R u32 Z1386 32),Z2346,Z3625⟩,⟨(R u70 Z676 70),(R u27 Z1545 27),(R (R Z2697 u115 115) u124 124),Z3874⟩,⟨Z898,(R Z1846 u108 108),(R u51 Z2818 51),Z3982⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4160,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1156 71),(R (R Z2168 u105 105) u122 122),Z3413⟩,⟨Z472,(R Z1452 u61 61),(R u48 Z2392 48),Z3703⟩,⟨(R u71 Z717 71),(R (R u32 Z1613 32) u64 64),(R (R Z2751 u113 113) u125 125),Z3902⟩,⟨Z981,Z1905,(R (R Z2884 u52 52) u64 64),Z4012⟩⟩,⟨⟨(R u71 Z302 71),(R u57 Z1226 57),Z2281,Z3491⟩,⟨Z584,Z1487,(R u57 Z2497 57),Z3783⟩,⟨(R u1 Z795 1),Z1705,Z2768,Z3931⟩,⟨Z1041,(R u70 Z1949 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),(R u71 Z2004 71),(R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127)⟩,⟨(R u1 Z376 1),(R (R u27 Z1346 27) u59 59),(R u48 Z2331 48),Z3575⟩,⟨(R u6 Z641 6),(R Z1530 u96 96),(R u51 Z2607 51),Z3835⟩,⟨Z868,Z1747,Z2797,Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4120 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1127 7),(R u57 Z2081 57),Z3373⟩,⟨Z448,Z1391,Z2362,Z3644⟩,⟨Z686,Z1550,Z2704,Z3879⟩,⟨(R u51 (R u27 Z907 27) 51),Z1860,(R u51 Z2823 51),Z3992⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4164 u127 127),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1172 32),(R u48 (R u44 Z2234 44) 48),Z3424⟩,⟨Z501,Z1462,(R u107 Z2421 107),Z3735⟩,⟨(R u71 Z726 71),(R u1 Z1649 1),Z2755,Z3908⟩,⟨Z1004,(R u6 Z1915 6),Z2896,Z4020⟩⟩,⟨⟨(R u71 Z310 71),(R u57 Z1234 57),(R Z2297 u61 61),Z3519⟩,⟨(R Z601 u5 5),(R u32 Z1492 32),(R u57 Z2505 57),Z3789⟩,⟨(R u1 Z804 1),Z1720,Z2779,Z3936⟩,⟨(R Z1051 u69 69),Z1958,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4089 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R u48 Z2016 48),Z3320⟩,⟨(R u1 Z385 1),(R u27 Z1377 27),Z2335,Z3593⟩,⟨(R u6 Z650 6),(R u32 (R u27 Z1535 27) 32),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3859⟩,⟨Z876,(R u107 Z1774 107),Z2808,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4139 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1142 71),(R u44 Z2119 44),Z3380⟩,⟨Z454,Z1415,Z2374,Z3665⟩,⟨(R u7 Z695 7),(R (R (R Z1583 u91 91) u96 96) u127 127),(R Z2721 u61 61),Z3883⟩,⟨(R Z947 u115 115),(R Z1875 u5 5),(R (R Z2853 u115 115) u127 127),Z3998⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1190,(R u44 Z2238 44),Z3443⟩,⟨Z528,(R Z1478 u125 125),(R u48 Z2439 48),Z3758⟩,⟨(R u71 Z732 71),(R u65 Z1670 65),Z2759,Z3917⟩,⟨Z1022,(R u6 Z1925 6),Z2906,Z4027⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1293 u58 58),(R Z2302 u61 61),Z3545⟩,⟨Z613,(R u32 Z1497 32),(R (R Z2562 u52 52) u58 58),Z3806⟩,⟨Z814,Z1725,Z2783,Z3940⟩,⟨(R u6 Z1060 6),(R u7 Z1971 7),(R (R Z3205 u122 122) u125 125),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4060 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1071 6),Z1979,Z3231⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1319 u89 89) u122 122),(R (R Z2323 u105 105) u125 125),Z3563⟩,⟨Z625,Z1514,Z2583,Z3826⟩,⟨Z847,Z1736,Z2788,Z3946⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4110 u124 124),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1113 7),Z2034,Z3328⟩,⟨Z421,(R u32 (R u27 Z1382 27) 32),(R u48 Z2342 48),Z3616⟩,⟨(R u70 Z667 70),(R u32 (R u27 Z1541 27) 32),Z2692,Z3866⟩,⟨Z889,Z1829,(R u51 Z2813 51),(R Z3978 u127 127)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4152 u127 127),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1152 71),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3388⟩,⟨Z466,Z1445,(R u48 Z2385 48),Z3689⟩,⟨(R u7 Z706 7),(R (R u32 Z1610 32) u64 64),(R (R Z2747 u113 113) u125 125),Z3899⟩,⟨Z952,(R Z1901 u69 69),Z2863,Z4008⟩⟩,⟨⟨(R u7 Z297 7),(R u57 (R u27 Z1220 27) 57),(R u44 (R Z2247 u43 43) 44),Z3486⟩,⟨(R Z579 u108 108),(R u32 Z1484 32),(R u57 (R u51 Z2490 51) 57),Z3776⟩,⟨(R u48 (R u32 Z758 32) 48),Z1696,Z2765,Z3926⟩,⟨Z1035,(R u70 Z1941 70),Z2911,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4079,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1077 6),(R u71 Z1997 71),(R (R Z3236 u59 59) u64 64)⟩,⟨Z368,(R u27 Z1336 27),(R (R Z2328 u105 105) u125 125),Z3570⟩,⟨(R Z631 u69 69),Z1526,(R (R Z2591 u113 113) u122 122),Z3830⟩,⟨Z860,Z1744,Z2793,Z3957⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4116,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1122 7),(R u57 Z2070 57),Z3339⟩,⟨Z440,(R u32 Z1387 32),Z2348,Z3632⟩,⟨(R u70 Z677 70),(R u27 Z1546 27),(R (R Z2698 u115 115) u124 124),Z3875⟩,⟨(R u27 Z900 27),(R Z1847 u108 108),(R u51 Z2819 51),Z3984⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4161 u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1158,(R (R Z2169 u108 108) u122 122),Z3415⟩,⟨Z474,(R Z1453 u61 61),Z2396,Z3708⟩,⟨(R u71 Z720 71),Z1640,(R (R Z2752 u113 113) u125 125),Z3904⟩,⟨Z989,(R u6 Z1909 6),(R (R Z2885 u52 52) u64 64),(R Z4013 u127 127)⟩⟩,⟨⟨(R u71 Z303 71),(R u57 (R u27 Z1229 27) 57),Z2283,Z3495⟩,⟨Z590,Z1488,(R u57 (R u51 Z2499 51) 57),Z3784⟩,⟨(R u1 Z798 1),Z1707,Z2770,Z3932⟩,⟨Z1043,(R u70 Z1950 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1093 70),Z2005,Z3317⟩,⟨(R u1 Z377 1),(R (R u27 Z1347 27) u59 59),(R u48 Z2332 48),Z3577⟩,⟨(R u6 Z642 6),(R Z1531 u96 96),(R u51 Z2613 51),Z3837⟩,⟨Z872,(R u51 Z1749 51),Z2802,Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4121,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1129 7),(R u57 Z2083 57),Z3375⟩,⟨Z450,(R u32 Z1392 32),Z2363,Z3651⟩,⟨(R u7 Z688 7),(R u27 Z1552 27),Z2707,Z3880⟩,⟨(R u51 (R u27 Z913 27) 51),Z1866,(R u51 Z2824 51),Z3993⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4165 u124 124),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1178 32),(R u48 (R u44 Z2235 44) 48),Z3425⟩,⟨(R u107 Z504 107),Z1468,(R (R Z2432 u112 112) u127 127),Z3737⟩,⟨(R u71 Z727 71),(R u1 Z1653 1),Z2756,Z3911⟩,⟨Z1013,(R u6 Z1921 6),Z2902,Z4021⟩⟩,⟨⟨(R u71 Z311 71),Z1269,(R Z2299 u61 61),Z3521⟩,⟨(R Z602 u5 5),(R u32 Z1493 32),(R u57 Z2506 57),Z3801⟩,⟨(R u1 Z806 1),Z1721,Z2780,(R Z3937 u127 127)⟩,⟨(R Z1053 u69 69),(R u7 Z1962 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4047 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4102,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1102 70),(R u48 Z2019 48),Z3321⟩,⟨(R u1 Z386 1),(R u27 Z1378 27),Z2337,Z3596⟩,⟨(R u6 Z651 6),(R u32 Z1537 32),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3860⟩,⟨Z880,(R Z1795 u115 115),Z2809,(R Z3973 u124 124)⟩⟩,⟨⟨⟨Z187,Z4148,Z187,Z187⟩,(R u71 Z1144 71),Z2124,Z3382⟩,⟨Z457,(R (R (R Z1423 u91 91) u96 96) u124 124),(R Z2377 u112 112),Z3668⟩,⟨(R u7 Z697 7),(R (R (R Z1585 u91 91) u96 96) u127 127),(R Z2722 u61 61),Z3884⟩,⟨(R (R Z948 u91 91) u115 115),Z1886,(R (R Z2854 u115 115) u127 127),Z4001⟩⟩,⟨⟨(R u7 Z285 7),Z1193,(R u44 Z2239 44),Z3445⟩,⟨(R u44 Z543 44),(R (R Z1479 u89 89) u125 125),(R u48 (R u44 Z2442 44) 48),Z3759⟩,⟨Z739,(R u65 Z1673 65),Z2760,Z3918⟩,⟨(R Z1025 u5 5),Z1926,Z2907,Z4028⟩⟩,⟨⟨Z315,(R Z1294 u58 58),Z2304,Z3546⟩,⟨Z616,Z1499,(R (R Z2563 u52 52) u58 58),Z3810⟩,⟨(R u65 Z824 65),Z1727,Z2784,Z3941⟩,⟨(R u6 Z1063 6),(R u7 Z1973 7),(R (R Z3206 u122 122) u125 125),Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466075 ok2466075)
