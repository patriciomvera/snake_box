import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3195163) (lf 548871) (lf 548871)) (lf 95119098552483) (lf 55531042054213) (lf 53332488618016)) (node (node (lf 1433735) (lf 14362386518) (lf 1433735) (lf 1433735)) (lf 3020251173) (lf 120410416439491) (lf 16175128805)) (node (node (lf 84023517438318590189256710) (lf 1785873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148170915) (lf 5704933443) (lf 1080994218402152652)) (node (node (lf 2214846491) (lf 16644522042) (lf 2214846491) (lf 2214846491)) (lf 4094124061) (lf 9150593986187708924056) (lf 679987))) (node (node (node (lf 172037) (lf 3309873) (lf 172037) (lf 172037)) (lf 56627600613411) (lf 8412670170696942895236) (lf 9445746396616225063072)) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 14832738501) (lf 16712081609)) (node (node (lf 17593863929864) (lf 92369177608216) (lf 17593863929864) (lf 17593863929864)) (lf 846777897163571364) (lf 121510330671253) (lf 61030076833871)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (lf 8523341883) (lf 6241820749) (lf 141304358887615))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 127008023060679) (lf 15504007363)) (node (node (lf 1220629) (lf 14362001415) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 14966989007) (lf 131407546245323)) (node (node (lf 1270046982769180699) (lf 109962437656616) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 101716906541208) (lf 423386199232135190) (lf 140203907735727)) (node (node (lf 725166411895472272) (lf 15705260138) (lf 725166411895472272) (lf 725166411895472272)) (lf 139650796044462) (lf 69825498701903) (lf 3162371))) (node (node (node (lf 1286277) (lf 1187845) (lf 1286277) (lf 1286277)) (lf 10994736874783114616866) (lf 43985364615176) (lf 15369543845)) (node (node (lf 99516339658901) (lf 17046683655) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 62128917192777) (lf 59930565189709)) (node (node (lf 4093911069) (lf 123157382692916) (lf 4093911069) (lf 4093911069)) (lf 105015911276715) (lf 123709622509721) (lf 62129789829168)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (lf 13356277955) (lf 140202699612375) (lf 3260685)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (lf 125906229436579) (lf 112713432342723) (lf 141302345490649)) (node (node (lf 1695919) (lf 15033475168) (lf 1695919) (lf 1695919)) (lf 4094009381) (lf 1053955576194228418) (lf 16712081639)) (node (node (lf 711652314142883974) (lf 15301640209) (lf 711652314142883974) (lf 711652314142883974)) (lf 837768498751226002) (lf 12470386349580669698066) (lf 1080994217999302828)) (node (node (lf 2080595991) (lf 14631370824) (lf 2080595991) (lf 2080595991)) (lf 499757) (lf 122610245001371) (lf 17249018073))) (node (node (node (lf 1220741) (lf 3227973) (lf 1220741) (lf 1220741)) (lf 6912532515) (lf 47833655337027) (lf 6778806339)) (node (node (lf 1812127763) (lf 10200743943) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 1695823) (lf 1117024664420122824)) (node (node (lf 101715094446217) (lf 116558433779736) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163456660) (lf 118761551593620) (lf 69826438291535)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 123709890977949) (lf 140754603065534))) (node (node (node (lf 110512261243017) (lf 3162463) (lf 110512261243017) (lf 110512261243017)) (lf 26391030824968) (lf 127008023109831) (lf 8634112179769926238370)) (node (node (lf 46732801122323) (lf 15033171975) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 16040714443) (lf 131407411962027)) (node (node (lf 120409073885339) (lf 123156577386536) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 122060287959238) (lf 140203773485263)) (node (node (lf 1335331) (lf 125359358771296) (lf 1335331) (lf 1335331)) (lf 34088887386144) (lf 12913153249393488019486) (lf 3227907))) (node (node (node (lf 1679517) (lf 10201636888) (lf 1679517) (lf 1679517)) (lf 129204227498147) (lf 13490512009) (lf 61029808365607)) (node (node (lf 6641530511650192507012) (lf 11274616849) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1080961228892078224) (lf 132505178595533) (lf 62129722662957)) (node (node (lf 6241624093) (lf 131953475846196) (lf 6241624093) (lf 6241624093)) (lf 855787295844221098) (lf 123709622493385) (lf 17248952559)) (node (node (lf 15235113123) (lf 16644915306) (lf 15235113123) (lf 15235113123)) (lf 15235342531) (lf 140202699579599) (lf 3211535)))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 125907840311491) (lf 123709890961569)) (node (node (lf 270353) (lf 15436128358) (lf 270353) (lf 270353)) (lf 15906218155) (lf 6241787981) (lf 16711999657)) (node (node (lf 1253401) (lf 15704342545) (lf 1253401) (lf 1253401)) (lf 29140413874196) (lf 50583239802948) (lf 62129856929871)) (node (node (lf 6375858207) (lf 128656283091016) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 120960977551514) (lf 140754200232120))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 56630687883331) (lf 6913024035)) (node (node (lf 3025491222364862709779) (lf 12080021511) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449468967) (lf 7449747535) (lf 1117024664419893416)) (node (node (lf 7969822190145161576596) (lf 125354526933016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4161159190) (lf 52232641470535) (lf 132507192090855)) (node (node (lf 6509830175) (lf 126458199326806) (lf 6509830175) (lf 6509830175)) (lf 8523341883) (lf 123709890928797) (lf 141304358969585))) (node (node (node (lf 237585) (lf 3285391) (lf 237585) (lf 237585)) (lf 11342749833) (lf 8486466157489772093574) (lf 55531914428452)) (node (node (lf 46732801187861) (lf 15435874311) (lf 46732801187861) (lf 46732801187861)) (lf 3288703017) (lf 8781650092566125297862) (lf 1071986469458690218)) (node (node (lf 120409073868947) (lf 131952670539816) (lf 120409073868947) (lf 120409073868947)) (lf 270248416591036442) (lf 999917878962077846) (lf 9372026984762366017742)) (node (node (lf 2886000675) (lf 16644833376) (lf 2886000675) (lf 2886000675)) (lf 4161142816) (lf 140202833862875) (lf 3326211))) (node (node (node (lf 385041) (lf 12080685108) (lf 385041) (lf 385041)) (lf 129205167055019) (lf 7969930299079227113608) (lf 60480052314150)) (node (node (lf 7822230220957885309060) (lf 12482723857) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187619) (lf 132506252353741) (lf 7315693613)) (node (node (lf 14832345243) (lf 116560715481146) (lf 14832345243) (lf 14832345243)) (lf 855786745484361882) (lf 119311307448473) (lf 16175177937)) (node (node (lf 55528088969251) (lf 17047683198) (lf 55528088969251) (lf 55528088969251)) (lf 42336097181763) (lf 9371954918370892693662) (lf 3326223)))) (node (node (node (node (lf 1597603) (lf 3260715) (lf 1597603) (lf 1597603)) (lf 8412526040113556504708) (lf 125908377215173) (lf 8302034753247350751392)) (node (node (lf 1319057) (lf 16107217008) (lf 1319057) (lf 1319057)) (lf 12684992677) (lf 14832738507) (lf 16175112361)) (node (node (lf 18143619751945) (lf 2031633) (lf 18143619751945) (lf 18143619751945)) (lf 99517816152213) (lf 50583239688212) (lf 62129856897071)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (lf 103915929829532) (lf 6510321749) (lf 8523726910))) (node (node (node (lf 1122439) (lf 3293515) (lf 1122439) (lf 1122439)) (lf 1035920284480454790) (lf 98531217821735768159698950) (lf 15772459235)) (node (node (lf 10403111059) (lf 13422362631) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 7449731143) (lf 495455339820105802)) (node (node (lf 1269787) (lf 16644243480) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 51682885648454) (lf 140203907735783)) (node (node (lf 6509830169) (lf 139652339056726) (lf 6509830169) (lf 6509830169)) (lf 8523341855) (lf 1826911) (lf 141304291852528))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1400875) (lf 43985364631620) (lf 130307497681093)) (node (node (lf 117108257235091) (lf 16107044871) (lf 117108257235091) (lf 117108257235091)) (lf 91882494582086001678942224) (lf 62128917192783) (lf 1941613)) (node (node (lf 2214830107) (lf 109963242962996) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 136903762043093) (lf 9372026984762097385646)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (lf 5033730115) (lf 123710025162911) (lf 3227913))) (node (node (node (lf 1302673) (lf 13422862408) (lf 1302673) (lf 1302673)) (lf 1053944578930204834) (lf 120410416455883) (lf 15504007335)) (node (node (lf 47830836387863) (lf 14227767313) (lf 47830836387863) (lf 47830836387863)) (lf 417811) (lf 8855446076609906966672) (lf 130307900350669)) (node (node (lf 14832345237) (lf 125356808634426) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 136903761928345) (lf 16174948529)) (node (lf 55528894308389) (lf 55530505150531) (lf 53332622934096) (lf 3277077))))) (node (node (node (node (node (lf 548883) (lf 3244315) (lf 548883) (lf 548883)) (lf 99517145063587) (lf 55531042086981) (lf 123710025212121)) (node (node (lf 1695879) (lf 1785861) (lf 1695879) (lf 1695879)) (lf 3288703013) (lf 129207314800843) (lf 16711999717)) (node (node (lf 118207768879251) (lf 1786001) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 5704933395) (lf 1080994218402152620)) (node (node (lf 2214846487) (lf 139650460008506) (lf 2214846487) (lf 2214846487)) (lf 4094074925) (lf 122610379350219) (lf 6577340466))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (lf 3154452519) (lf 8412670172895966150788) (lf 1859683)) (node (node (lf 1812111379) (lf 1187847) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 15906480325) (lf 16712081577)) (node (node (lf 101715094462613) (lf 98966247473176) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 120960776315076) (lf 61030076833839)) (node (node (lf 14966579351) (lf 128657088397396) (lf 14966579351) (lf 14966579351)) (lf 516143) (lf 6241820701) (lf 141304358756543))) (node (node (node (lf 40134926082057) (lf 3342673) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663433) (lf 118211393151171) (lf 15504007331)) (node (node (lf 29138736029715) (lf 14362402902) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 16040730831) (lf 131407546245291)) (node (node (lf 120407194837147) (lf 116559507521576) (lf 120407194837147) (lf 120407194837147)) (lf 136351858458792) (lf 122610110881991) (lf 140203773485287)) (node (node (lf 1008894837821505680) (lf 16107913328) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139650796044446) (lf 69825498701855) (lf 3187075))) (node (node (node (lf 1417349) (lf 1089553) (lf 1417349) (lf 1417349)) (lf 102816082665643) (lf 13490512069) (lf 1062975421309026468)) (node (node (lf 117108525703317) (lf 17046757502) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 101553310987325458780586000) (lf 59930565189677)) (node (node (lf 6241394717) (lf 125356405981236) (lf 6241394717) (lf 6241394717)) (lf 105015911276699) (lf 136903762043081) (lf 62129789599792)) (node (node (lf 12013854883) (lf 16644882534) (lf 12013854883) (lf 12013854883)) (lf 13624713411) (lf 122610245099679) (lf 3293453)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 117111478853827) (lf 123710025179297)) (node (node (lf 927837191354318982) (lf 15301640197) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686315) (lf 1679437) (lf 16175128777)) (node (node (lf 963853893275631750) (lf 15302008932) (lf 963853893275631750) (lf 963853893275631750)) (lf 1482805) (lf 1744981) (lf 1957999)) (node (node (lf 6375596059) (lf 123158724870216) (lf 6375596059) (lf 6375596059)) (lf 499741) (lf 122060556427466) (lf 17249018041))) (node (node (node (lf 1351813) (lf 3342661) (lf 1351813) (lf 1351813)) (lf 6912598055) (lf 56629748359235) (lf 6778806307)) (node (node (lf 3422740499) (lf 10201653272) (lf 3422740499) (lf 3422740499)) (lf 4228243499) (lf 5436465227) (lf 1117024664420122792)) (node (node (lf 101715631349897) (lf 117657945423896) (lf 101715631349897) (lf 101715631349897)) (lf 4228177943) (lf 120960574849172) (lf 69826438291503)) (node (node (lf 2214846493) (lf 14631485526) (lf 2214846493) (lf 2214846493)) (lf 8523341855) (lf 121510733455565) (lf 140754602934462))) (node (node (node (lf 6198790635083801870468) (lf 3277151) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11342766245) (lf 7896134315035445444742) (lf 1876069)) (node (node (lf 29139004497941) (lf 15033491552) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 14966972615) (lf 131407411765419)) (node (node (lf 102815008776339) (lf 125355600674856) (lf 102815008776339) (lf 102815008776339)) (lf 279256166205636650) (lf 999917878962077846) (lf 140203773485231)) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (lf 4161241136) (lf 12913288357932668928030) (lf 3260675))) (node (node (node (lf 1679533) (lf 11274616837) (lf 1679533) (lf 1679533)) (lf 129205167038635) (lf 14027399365) (lf 60480052543558)) (node (node (lf 7822122132367603810436) (lf 11275477032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 123709085573321) (lf 7584194637)) (node (node (lf 10805813403) (lf 16644472884) (lf 10805813403) (lf 10805813403)) (lf 855787295844221082) (lf 136904298930389) (lf 16175194321)) (node (node (lf 8338730055520019054755) (lf 139653681234026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15235375299) (lf 140202699579551) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (lf 6641602578041397330052) (lf 125908377182403) (lf 141302345474209)) (node (node (lf 401425) (lf 15704342533) (lf 401425) (lf 401425)) (lf 11879686309) (lf 7315497029) (lf 15503794345)) (node (node (lf 18143619768341) (lf 15704662122) (lf 18143619768341) (lf 18143619768341)) (lf 270245118056103956) (lf 50583239802900) (lf 62129856929839)) (node (node (lf 10805829787) (lf 131954818023496) (lf 10805829787) (lf 10805829787)) (lf 103916332548268) (lf 122060489179290) (lf 2089087))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 56630687948871) (lf 7181459523)) (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 5302214727) (lf 1117024664285675688)) (node (node (lf 7969822186296669536392) (lf 126454038577176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3355754518) (lf 52232641470487) (lf 140203907735787)) (node (node (lf 2214830105) (lf 128657222615126) (lf 2214830105) (lf 2214830105)) (lf 69823216705583) (lf 1008927827197264028) (lf 141304358969569))) (node (node (node (lf 368657) (lf 3342703) (lf 368657) (lf 368657)) (lf 12416589993) (lf 8486466157489704943750) (lf 486444291670442020)) (node (node (lf 83417800140907063963435012) (lf 15436144742) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62125695672361) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 837756402579759250) (lf 16644374568) (lf 837756402579759250) (lf 837756402579759250)) (lf 279255615845777434) (lf 122060220711062) (lf 9372026984762366017710)) (node (node (lf 3422871587) (lf 139653010145376) (lf 3422871587) (lf 3422871587)) (lf 4026925088) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 647185) (lf 12482723845) (lf 647185) (lf 647185)) (lf 129205167022243) (lf 1663051) (lf 495452590436827174)) (node (node (lf 1237015) (lf 12483436602) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 132506252353737) (lf 132507057873125)) (node (node (lf 10805813397) (lf 117660227125306) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 136903762026649) (lf 16175177905)) (node (lf 55528894275619) (lf 46734143692867) (lf 9371950412022486253726) (lf 3178773)))) (node (node (node (node (lf 873787397950718084) (lf 3309867) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526040113757855876) (lf 125908377247941) (lf 9445746397716005191840)) (node (node (lf 1450129) (lf 2031621) (lf 1450129) (lf 1450129)) (lf 15906218149) (lf 15906480331) (lf 16711983305)) (node (node (lf 17593863946260) (lf 2031761) (lf 17593863946260) (lf 17593863946260)) (lf 103916265447573) (lf 121510599237829) (lf 69826572574799)) (node (node (lf 10671579287) (lf 14631469140) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 53332555767837) (lf 8523595838))) (node (node (node (lf 1237127) (lf 3342667) (lf 1237127) (lf 1237127)) (lf 1035923583082487942) (lf 113812943986883) (lf 15369789635)) (node (node (lf 12013723795) (lf 13422878792) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 7449862223) (lf 495455339820105770)) (node (node (lf 32437673631771) (lf 139648178307096) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 51682885648406) (lf 132507192058063)) (node (node (lf 87046200935750735069642768) (lf 15034171488) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866543) (lf 53332690001999) (lf 141304291852512))) (node (node (node (lf 1286289) (lf 1105925) (lf 1286289) (lf 1286289)) (lf 58827026571307) (lf 360328107062231048) (lf 125909316706469)) (node (node (lf 99516339626131) (lf 16107233392) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526761) (lf 53331750395977) (lf 62129722712165)) (node (node (lf 1946378261) (lf 116560312827956) (lf 1946378261) (lf 1946378261)) (lf 103916399648939) (lf 119311441764505) (lf 9372022478413690945710)) (node (node (lf 11476967587) (lf 16644866148) (lf 11476967587) (lf 11476967587)) (lf 5570601027) (lf 140202833862863) (lf 3178765))) (node (node (node (lf 1433745) (lf 14227767301) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 120410282221763) (lf 16040911047)) (node (node (lf 5838675991) (lf 14228267092) (lf 5838675991) (lf 5838675991)) (lf 3959840803) (lf 8855446076609906933904) (lf 130307900350637)) (node (node (lf 14832607389) (lf 126456320278586) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 9150593986187843240136) (lf 9445818464107209818288)) (node (lf 55528894341157) (lf 55531042021443) (lf 53332622934048) (lf 3211543))))) (node (node (node (node (node (lf 548899) (lf 3277083) (lf 548899) (lf 548899)) (lf 99517413499043) (lf 97926090784102505085681668) (lf 141302345490653)) (node (node (lf 1433759) (lf 1785989) (lf 1433759) (lf 1433759)) (lf 4094042157) (lf 129207314768067) (lf 15504023753)) (node (node (lf 118208171548823) (lf 15033171985) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 5839151171) (lf 1080994218401956012)) (node (node (lf 4228128799) (lf 116561655005256) (lf 4228128799) (lf 4228128799)) (lf 4094074909) (lf 122610379350171) (lf 1859763))) (node (node (node (lf 565253) (lf 3178821) (lf 565253) (lf 565253)) (lf 56628003282983) (lf 8412670172896167501956) (lf 6913040483)) (node (node (lf 3422724115) (lf 1105937) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 15906611405) (lf 16174882985)) (node (node (lf 101715631349911) (lf 102264782405656) (lf 101715631349911) (lf 101715631349911)) (lf 828761849185206420) (lf 990910679573102740) (lf 69826438324303)) (node (node (lf 14966841503) (lf 131955623329876) (lf 14966841503) (lf 14966841503)) (lf 516127) (lf 123709890978005) (lf 140203773386943))) (node (node (node (lf 79790579942186610048679940) (lf 3227987) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26391030841380) (lf 127007486173379) (lf 15772442819)) (node (node (lf 46730922074131) (lf 1785863) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 13893198023) (lf 130307900137643)) (node (node (lf 102814874558611) (lf 117659019165736) (lf 102814874558611) (lf 102814874558611)) (lf 136351858458776) (lf 122610110881943) (lf 131407411994831)) (node (node (lf 1008894837821472912) (lf 2031834) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 139650795946142) (lf 69825364418639) (lf 3195139))) (node (node (node (lf 1679493) (lf 1187973) (lf 1679493) (lf 1679493)) (lf 129204361732267) (lf 14027399367) (lf 1892455)) (node (node (lf 117110136316053) (lf 10200743953) (lf 117110136316053) (lf 117110136316053)) (lf 1080961229026328720) (lf 101553901283135817486237712) (lf 7584194661)) (node (node (lf 4093878293) (lf 126455917625396) (lf 4093878293) (lf 4093878293)) (lf 105015911211163) (lf 119311441666201) (lf 62129655382064)) (node (node (lf 15235080355) (lf 139653412798566) (lf 15235080355) (lf 15235080355)) (lf 15235326147) (lf 140202699612367) (lf 3326221)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 125907571876035) (lf 141302345490593)) (node (node (lf 1187857) (lf 15301910628) (lf 1187857) (lf 1187857)) (lf 11611234469) (lf 5167996997) (lf 16175128745)) (node (node (lf 963857191877664902) (lf 15435874321) (lf 963857191877664902) (lf 963857191877664902)) (lf 32988906012708) (lf 46734814781461) (lf 62129856929895)) (node (node (lf 4228112407) (lf 125357748158536) (lf 4228112407) (lf 4228112407)) (lf 4094074925) (lf 122060556427418) (lf 141303956054201))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (lf 88859811084653856798556166) (lf 47834058006599) (lf 7181492323)) (node (node (lf 5570224147) (lf 11274616839) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 5436465223) (lf 1080990369708572840)) (node (node (lf 6789122479188201341064) (lf 14630977560) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34088216215574) (lf 990910679573102740) (lf 110620845065368920025317422)) (node (node (lf 2214846489) (lf 123159664394326) (lf 2214846489) (lf 2214846489)) (lf 4228341807) (lf 121510733455517) (lf 1153061708313116862))) (node (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879653541) (lf 8486430125394151096454) (lf 59380406698052)) (node (node (lf 46731190542357) (lf 15301640199) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 16040714439) (lf 129207851638955)) (node (node (lf 120407194820755) (lf 126455112319016) (lf 120407194820755) (lf 120407194820755)) (lf 279256166205636634) (lf 122060287959190) (lf 140203773452495)) (node (node (lf 2885984291) (lf 128657893703776) (lf 2885984291) (lf 2885984291)) (lf 4161241120) (lf 123710025195735) (lf 3285391))) (node (node (node (lf 918828892453732484) (lf 11275378728) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082649251) (lf 14564270277) (lf 60480052543526)) (node (node (lf 7822230218758660702340) (lf 12080021521) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 434227) (lf 132506252353743) (lf 7584194605)) (node (node (lf 10537361557) (lf 139650057355316) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 123709622493337) (lf 16175194289)) (node (node (lf 1351717) (lf 16644964464) (lf 1351717) (lf 1351717)) (lf 1017924579749298371) (lf 8265145767599913156766) (lf 3260687)))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 117111747322053) (lf 141302345441441)) (node (node (lf 663569) (lf 15704563818) (lf 663569) (lf 663569)) (lf 12685025453) (lf 14027432139) (lf 16712081637)) (node (node (lf 13745439023113) (lf 16107044881) (lf 13745439023113) (lf 13745439023113)) (lf 32988905898004) (lf 46734747664404) (lf 69826572574823)) (node (node (lf 10805829783) (lf 16644636744) (lf 10805829783) (lf 10805829783)) (lf 103916332548252) (lf 1810525) (lf 69826438225983))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (lf 127005338427555) (lf 98530627489893313900199942) (lf 7181459491)) (node (node (lf 10403094675) (lf 12482723847) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 6375989323) (lf 1925227)) (node (node (lf 7969822190145161576584) (lf 128653061865496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4161060886) (lf 47834326425623) (lf 132507192090831)) (node (node (lf 53328528777241) (lf 131955757547606) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705567) (lf 995415378645057692) (lf 141304358904033))) (node (node (node (lf 630801) (lf 3252619) (lf 630801) (lf 630801)) (lf 12416524425) (lf 1646665) (lf 59380406452260)) (node (node (lf 83418980732527781374738436) (lf 15704342535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703085) (lf 53331750412365) (lf 1062978719843958954)) (node (node (lf 981871590655615122) (lf 139649252048936) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559987) (lf 123709622509781) (lf 8855513644349823500462)) (node (node (lf 6644097059) (lf 126459138850916) (lf 6644097059) (lf 6644097059)) (lf 1597507) (lf 123710025162959) (lf 3178761))) (node (node (node (lf 647215) (lf 12483338298) (lf 647215) (lf 647215)) (lf 837765199746654370) (lf 1486230763086635074) (lf 16040911075)) (node (node (lf 1677910035) (lf 13422362641) (lf 1677910035) (lf 1677910035)) (lf 483379) (lf 8265082710607389065360) (lf 132507057873101)) (node (node (lf 14832378013) (lf 14631256122) (lf 14832378013) (lf 14832378013)) (lf 4094124085) (lf 136904298930377) (lf 17248952529)) (node (lf 29140078370853) (lf 55530236715075) (lf 1843297) (lf 3195157)))) (node (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 7822338331541218279556) (lf 9445746397716005126304)) (node (node (lf 1712273) (lf 2031749) (lf 1712273) (lf 1712273)) (lf 15906349229) (lf 14027432133) (lf 16711983273)) (node (node (lf 13745371906056) (lf 17046683665) (lf 13745371906056) (lf 13745371906056)) (lf 101716973625493) (lf 121510599237781) (lf 69826572574767)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (lf 516155) (lf 6510321741) (lf 69826371108926))) (node (node (node (lf 1368199) (lf 3178833) (lf 1368199) (lf 1368199)) (lf 1035923583015338118) (lf 118210990497987) (lf 15369789603)) (node (node (lf 12013756563) (lf 14227767303) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 14027448523) (lf 486447590205374506)) (node (node (lf 32437539397651) (lf 98967321215016) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280857) (lf 47834259308566) (lf 132507192058031)) (node (node (lf 123705863954585) (lf 15302606948) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866527) (lf 69825498701911) (lf 141304291786976))) (node (node (node (lf 1417361) (lf 1089543) (lf 1417361) (lf 1417361)) (lf 58827831861283) (lf 40136872591368) (lf 15906676933)) (node (node (lf 117108525670547) (lf 2031623) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 62127843418185) (lf 7584194667)) (node (node (lf 4093878299) (lf 117659824472116) (lf 4093878299) (lf 4093878299)) (lf 103916399648923) (lf 123709622509769) (lf 1974385)) (node (node (lf 12013838499) (lf 139653278580836) (lf 12013838499) (lf 12013838499)) (lf 6644342851) (lf 140202833862815) (lf 3195149))) (node (node (node (lf 1695889) (lf 14228168788) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 129206375243971) (lf 15503777959)) (node (node (lf 5838659603) (lf 14362001425) (lf 5838659603) (lf 5838659603)) (lf 3959840787) (lf 8855446076609772716176) (lf 132507057823949)) (node (node (lf 8117414157133615939732) (lf 128655343566906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124085) (lf 8265118743802991411352) (lf 811091)) (node (lf 88253503491431971867082756) (lf 46734412161093) (lf 436900847076114464) (lf 3227927))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277089) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 97926681079912863791333380) (lf 123710025179345)) (node (node (lf 1695903) (lf 15033171973) (lf 1695903) (lf 1695903)) (lf 7315267629) (lf 981897982156300482) (lf 15504023721)) (node (node (lf 118208171532435) (lf 15033573472) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 5839151123) (lf 1067481769849749676)) (node (node (lf 6375612447) (lf 117661166649416) (lf 6375612447) (lf 6375612447)) (lf 499765) (lf 121510733373595) (lf 1851570))) (node (node (node (lf 1122437) (lf 3195205) (lf 1122437) (lf 1122437)) (lf 6912548903) (lf 1630279) (lf 7181475939)) (node (node (lf 5570207763) (lf 1187975) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 8707854109071898132676) (lf 16711753897)) (node (node (lf 119309428007063) (lf 109961363914776) (lf 119309428007063) (lf 119309428007063)) (lf 846776247694688404) (lf 120960776315028) (lf 69826438324271)) (node (node (lf 8191210140627843104918) (lf 16644735060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1040447) (lf 123709890977997) (lf 140754603065566))) (node (node (node (lf 79791760533807327459983364) (lf 3342675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26391030841352) (lf 127008023044291) (lf 15772442787)) (node (node (lf 46731190509587) (lf 1785991) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 14966972619) (lf 131407411962059)) (node (node (lf 120407060603027) (lf 14631108648) (lf 120407060603027) (lf 120407060603027)) (lf 136351858360472) (lf 122609976533143) (lf 131407411994799)) (node (node (lf 1008894837687255184) (lf 17047437438) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1144019321196232862) (lf 69825364418591) (lf 3219847))) (node (node (node (lf 1417373) (lf 10200743941) (lf 1417373) (lf 1417373)) (lf 102815948431523) (lf 14564270279) (lf 61029808365639)) (node (node (lf 117110136348821) (lf 10201735192) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026295952) (lf 101553901350691461298487312) (lf 62129722662989)) (node (node (lf 6241361941) (lf 128654940913716) (lf 6241361941) (lf 6241361941)) (lf 102816351084699) (lf 136903762043033) (lf 16175194349)) (node (node (lf 12013887651) (lf 131957099724906) (lf 12013887651) (lf 12013887651)) (lf 13624729795) (lf 140202699612319) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 117111747289283) (lf 141302345474265)) (node (node (lf 139273) (lf 15435874309) (lf 139273) (lf 139273)) (lf 12684992683) (lf 5436448837) (lf 16711999689)) (node (node (lf 963857191810515078) (lf 15436226662) (lf 963857191810515078) (lf 963857191810515078)) (lf 32988906012692) (lf 51132995510293) (lf 69826572574827)) (node (node (lf 6375596055) (lf 126457259802696) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 999920078253801626) (lf 16711884985))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (lf 96218610196643) (lf 56630687899719) (lf 6913024067)) (node (node (lf 5570256915) (lf 11275395112) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 6376005711) (lf 1117019166727536808)) (node (node (lf 7969714099905612644488) (lf 123155503644696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4161159206) (lf 1761367) (lf 110621361578709332567638062)) (node (node (lf 53328528793625) (lf 125358687682646) (lf 53328528793625) (lf 53328528793625)) (lf 4228341791) (lf 123709890928845) (lf 140203706269886))) (node (node (node (lf 7379454313395251101828) (lf 3342687) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12416524453) (lf 8486466154191170060422) (lf 59380406698020)) (node (node (lf 46732801155093) (lf 15301927012) (lf 46732801155093) (lf 46732801155093)) (lf 7583703087) (lf 16040845519) (lf 1071986469458690250)) (node (node (lf 120409073901723) (lf 128654135607336) (lf 120409073901723) (lf 120409073901723)) (lf 279256166205571098) (lf 118761685827734) (lf 140203773452463)) (node (node (lf 6644080675) (lf 131956428636256) (lf 6644080675) (lf 6644080675)) (lf 34088887386144) (lf 123710025195727) (lf 3293443))) (node (node (node (lf 253969) (lf 12080021509) (lf 253969) (lf 253969)) (lf 129204361715875) (lf 13490495625) (lf 56631426072614)) (node (node (lf 7822230220957683957892) (lf 12080783412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959857203) (lf 132505178579145) (lf 7315693645)) (node (node (lf 12684861595) (lf 109963645616186) (lf 12684861595) (lf 12684861595)) (lf 846779546229620890) (lf 136903762026697) (lf 17248952557)) (node (node (lf 29139809902627) (lf 139654083887216) (lf 29139809902627) (lf 29139809902627)) (lf 1613893) (lf 9371954918371161129118) (lf 3293455)))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (lf 8412526037914533249156) (lf 125907840344261) (lf 9445746397716005191888)) (node (node (lf 1187977) (lf 16107044869) (lf 1187977) (lf 1187977)) (lf 15906250925) (lf 13758980293) (lf 16175112393)) (node (node (lf 18143619768329) (lf 16107315312) (lf 18143619768329) (lf 18143619768329)) (lf 101716973740181) (lf 414377900465750036) (lf 62129856897103)) (node (node (lf 12819112095) (lf 139651399532616) (lf 12819112095) (lf 12819112095)) (lf 103916332482716) (lf 53332555767885) (lf 8523726942))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (lf 783718705347707014) (lf 98531217785703672605851654) (lf 15504023779)) (node (node (lf 12013707411) (lf 12483354682) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 6375989319) (lf 61030076801067)) (node (node (lf 7969822190145161560200) (lf 131951596797976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34088216215574) (lf 52232641372183) (lf 132507192090799)) (node (node (lf 6509830173) (lf 16644751446) (lf 6509830173) (lf 6509830173)) (lf 8523341871) (lf 1008927826794610844) (lf 141303956250849))) (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (lf 6789194545579406164104) (lf 44535120453701) (lf 15369789637)) (node (node (lf 99516071190675) (lf 15704580202) (lf 99516071190675) (lf 99516071190675)) (lf 7583703081) (lf 53331750412361) (lf 1071985919098699946)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 119311441764553) (lf 9372026984762365821102)) (node (node (lf 6644129827) (lf 128658162139236) (lf 6644129827) (lf 6644129827)) (lf 4765294659) (lf 140202833862871) (lf 3211529))) (node (node (node (lf 9961593105864873607174) (lf 13422362629) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 113813212455107) (lf 15504007367)) (node (node (lf 2080579607) (lf 13422960712) (lf 2080579607) (lf 2080579607)) (lf 417827) (lf 8855378520966094717072) (lf 132507057873069)) (node (node (lf 12684861589) (lf 123157785346106) (lf 12684861589) (lf 12684861589)) (lf 499771) (lf 136904298930329) (lf 17248952497)) (node (lf 55528357437477) (lf 46734412128323) (lf 53332689952801) (lf 3227925)))) (node (node (node (node (lf 73733) (lf 3211569) (lf 73733) (lf 73733)) (lf 2751782947) (lf 8412634141899923931268) (lf 9445746397715736690848)) (node (node (lf 1204243) (lf 17046683653) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 14832771277) (lf 15369576617)) (node (node (lf 17593863946248) (lf 17046839422) (lf 17593863946248) (lf 17593863946248)) (lf 103915996881045) (lf 119311307415701) (lf 69826438324327)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 6510321693) (lf 141304358887647))) (node (node (node (lf 1630343) (lf 3211601) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 118211393167559) (lf 15772475619)) (node (node (lf 801725406134829203) (lf 14228185172) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226795) (lf 14027448519) (lf 131407546245347)) (node (node (lf 1270031589472165906) (lf 102265856147496) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 136901614182553) (lf 51682885550102) (lf 140203907735759)) (node (node (lf 123705863938201) (lf 15436824678) (lf 123705863938201) (lf 123705863938201)) (lf 105015844126878) (lf 53332690001951) (lf 141303889133792))) (node (node (node (lf 1679505) (lf 1106053) (lf 1679505) (lf 1679505)) (lf 10994520702001000833058) (lf 43985364631560) (lf 15906676901)) (node (node (lf 117110136283283) (lf 2031751) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 62128917192781) (lf 7315742821)) (node (node (lf 2214830101) (lf 14631206964) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 136904298930391) (lf 62129789829200)) (node (node (lf 15235063971) (lf 128658296356966) (lf 15235063971) (lf 15235063971)) (lf 6644359235) (lf 122610245099727) (lf 3244301))) (node (node (node (lf 1302663) (lf 14362001413) (lf 1302663) (lf 1302663)) (lf 3288703019) (lf 129207314784459) (lf 1071983720075411622)) (node (node (lf 5838725143) (lf 14362484822) (lf 5838725143) (lf 5838725143)) (lf 12550840499) (lf 5839167571) (lf 132507057823917)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 4094124077) (lf 9150593986187843141784) (lf 811059)) (node (lf 88255274378863047984037892) (lf 55530505183301) (lf 53332622835744) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d925c8c0c117212e5606f832697270d0c072834697230fbc2944b8f83f229725c6c6c906e12e2e2b38ad697131b643264b87819e0c425c2c69b0d4e242c4758b838c4a2d025c0c4e10bf12dfe0fc830c8c0718fc36745b58c06017c02d85b70b9a16d2301c07d00f22dfc30185f096ff017c02d85b70ba216d25bdc015002e19225b7c4ff15ed291645388650c822912301c6031236017c02d8b6f0c0a16da5b7c79116de23fc47d85b90b2a026404b8b7b11ce04bc06088fb16b623fa5bec1f906212dee5bd8afb11dd2dee27f833d16f32d744734b77844e2dd616b824696e706e42fd4b6f91f616e45b74b71867a04da5b7c0f311fe2db627f853a96d70b5c3b04b698ba218725b3c4ff0a212d96385866a96c71c3c3cb4b618c4e2d7e36d864e96bb03ec29d4b598ae6246a5a8cb5116b12d6e27f851296b3244c31383c90c9d2afe0dc8abe96af189c3274b558912162a5a9c4890b252d4636f8912969f005400b86490f0d2d2638f866a968f1c3c5974b3f8c4e1b7c3274b2f8b7a1e5a575c4ff0b32144a1e4c9130c4e07b448d8b49167e23ac0fc88ef07920bfc19280c115d623fc5a78b2f11cd0f2631381ed167e23ac0fc88ef11e60f240608aeb11fe2d1c4738b4f8ae615e447d8b4d91ee13fc5a5c4010a292d1e47588f30792030457588ff165f03ec5a34aeb8abe158c2b3890711ee239c0dc8aea879307b404c8097064a0ca41758373073a0cc419780f3048204b41e488e703722cbc483855f11fd2d263c7891a968f047408d8043037223dc2ba8906968b189c3264b4381f60bd41984b41844e19b259fc09b012e095c10e86a30d22245c50c890e967b13843b24b3b885e19ba59cc71f0cd92cde12083ca966b0ffc3264b3387ea10a422e4b318a0a1f02597c2eb165b03ec595c39d06612ca6113866e964f0c04181801a8dc3189c37084030c992c9636f864c9647228c430808d018a03345074b2185ea1e0a58fc5630ab223dc20088fa963b0e9c1974b1b874e0cd258cc6270db619323e2c8590f89288e0dc83d28f8f1f1c1fd8a229437286c03b4b178b7217ea144c289162b0a0c1e54b1381f614f2588c0fb06652c3e270875e961b0e9407f8b0b85da0cc2584c71f15b52c1e0d883a507a12c16065830e950b033c5424b0386ea0f32580c5e112051f6e3ed805895ff247c387891695fb2bcc47b47c38b721f0a57dc4ff15f3033c28947c38b16240a3e0c7c30f812bde217853895eb033c1874af3880219321cac3e3092e108a1c9c39500ce0e4a578c0bb02112bbe250841c95db12842114aeb80860482574c9b90ab226a2573c86110b61d3c3a6808a95cb156c2a74ae3873a0f32570c5b9159d1836306813495bf109c33f4add87622aa256dc3a70f312b6620c852895af0cf43c84a698d361a3c5344ad58e66291a569c38707952b462de8acf874e1e6a566c29906492b2e344869514d12b2616b8248958f18b4562c42f0cd52b0e31c8786953b037c0a880be94ff12bc54e4a6f8a420c9a425ca6f1135212642b88488fe300940108a7e8fa701dc3e987f08f9b1fb43e6884b0b9129be07d8a6e95830df41a64abf89c217fa55ec7850da12aee0a8859294d3223c534888a95730f842264a6f90fe008400f8a6f0abe2ae44434a6f90fe03cc55d8a6f110d2aee010801f157306e40904ab782a20dc237ec6fd00d92ad63948796956717043ce4a69804a008c5344ab18e2a2abe312866a955b18943374aab8c4a1c543364aa98b7a1e6a553c5e9154b1d343d34aa38042007c0904aa18586022a54fc4270cd52a762588796953717342a64a998e2a1e6254bc5d70f551ffe42b87fe952b1e6c25d879895270bfc1b5480190b22002548c6e514b92a3e29c84b90f2d2a3638d8796951700940108a8495131cfc276877a950f106c0364a8589fe1452541c5df1503120c2c94a7f8b32146253ec7390f5129ee2ac879094f316e42a64a778bc6154a53ac4850b2529ce2d2858c94e3109c2a74a6f8a9a17344414a6d8f0a0c82535c5e10aa529a63128650902721544094a658046008418847e980ee29943f44a67886614e425d866a94cb1f1c400813e905f2154417481990a22062531c2ef06fa0c32530c2ed0621297e200865094bb18943274a5b82f616cc24c84a50da929663d985770f21295e2ac854c94ab0a8c12f4a5387b2123423a8407106720cc42b8824949313345244a518e9e13340454a4f84e61b5a526c6270db61aea525c6270dbe1ae2524c2c70115291e3d887a6948b190c00d4a4389360a440364a3b8c7628ea520c70d139528fe24d8590947b0d742c64a3b8c7a006a51cc6430f0d28de31e8786946b03fc07e8a33845208ac4fec9fd000d28c60f68662945f0ef42f587ae945b05442c64a2b81f60cc2514c227065d289e25286ce944b18fc3c34a238f8a001a510c6630d3a084a506c00703f6283250fc305060e006a50ec6d10dae0a7424d806c94371fa43eec0590f8e1f7250cc70d0cd91f063e08006942f191424286d4942b1914323801a94270324508c0d1141f001c506c0590f82215c3ed4a0b8fce215c41e4a098906281e2f2858a940b0ec43cc4a0388821522500c401131527fe24083ec93fb01dc3e288590fd127ee3f4807693f30f941f186ce93ef109c33749f581ca14a24f9c029016a05b40a9807900d9) (q (ReplayFast.packedGroup 6 0x2d460fa838305e20c3229bc2ef06190cae0f68a5c822f045c48b8903065616944838537142a16d434a890b121e189435088f7085e19ac3858a4716a1045e29b890f0b6a01ec03c81170e161c546078c10979f08743374baf85ae1d9208bc537121e285408b88f7085e165419589030b4a2f3c4834117942a14dc48781170d36242c31286e5182a2f645d74c158a6e2abc4874bcf9146023443086710cd61df4317862512161a6c47b8bcf17012ebe04e8097084e10bc5d74bcf8b762f3a609c2d70ec5045e1958a150a6e243c2da856f11ee10bc08b877d0f12304433541178a6e243c195856f11ee285421789030b4a241c270857311ce165408b4c0f981e247a08bc45f0a7a045c300432b942a14dc48785b5013a026402d805f11f616dc27f832b0c3e15dc2ba88e717ba23da608c70b0e2a1e9c48f432b8a6e243c04e80970c1e1ecc3db891f122e0cac47b869b121618943728ab1084e2f64238432b8a6e243c48f89170e2a285427f842f0a7a19c41958798981f303c3d74c0d86ce1e1a29bc903142a1654341868f121623dc29b89070b4a23ec604c4ff17cb100428845378d06242c34489170dca017402f87090d1e23dc29b863f120601ec43288a709c22f945d4c70b0ebd2c063a187a68a6f244c58086830d221a24347890b11d6245c47b86db0c4e285448185950c9a193c1f7840103f223ec47785a51796241c29488e709c22e040608043023a14dc22f4b5195a2247a580c68314c32d444854a1f83f2298250aca15123623fc02d805f0ab2157c2db4a1591fe16d42a680f3181a23bc50a8a1f11e629161ce8b0a943f240c2da88ff0a9a03cc2a48865114e287c1f3859306c62c0448f8a3b874e2c2a50ac903123616d447f854d1812152403c805b10ca229c03e805f1822040c3c38a15148a0fa40a9890f089a28ec5d4891e9477246c2da8a3b0f4e1c2c5c24a15942a1e1a608c54d00f22194453807d00be042405985290a9a005c2a4878717fe18e4231841e981b240c60485a5120e246c2da88ff0a9a01ec03c88a700fa017c5e588e702122bc405c8c0d123e1e1c5ff85930d8e1ebc3d38c0f94760efa606c54d017201f402f8c0f07360ec460688f2981f153405c879300f601e403e805f078a06e460688f306ee0f32606cbc906e21e1c605c6cd0b2530262da88ff123615340798549013a026402d805f0b6e187c3db87b3123e0e9c58588ef0f32245c38a8bfb121e111c5934c0783be192250aca1507d22d4a602c5571405300e316871f16812f963c386cf0da212140f38be49803188c3354bff802e02e45a94bfd8d9a0dc25fdc7150e1e243c31f8912960316d458087aa97f302f40a94bf7802e111c084855297eb0e1c1874bf38c4a2fc63728af297df100428c4b2790ca229c593878697db0e6c3cc4beb89c206e43004be986121e1a5f3c4e108b12f9650f827497c70c0c3c34be1885e2aba5efc331146a0cba3f5c7eb00ed2f7607d842f0a792f6e385877a96b301e445380e501be042251dc90317862c041cd85b5114e017c02d8865120e16dc51d878705d6287c17f836311de164c1c383e3079a0c3c0dc80c111ce2d642944a3b96021e841cd85b51476291c48d4a3b8f0a016c02f85b7120e16d4453805d10ca245c3df8a3b142a05442c986cd06de0dcc1cc8bcb11ce2f560dc83cc947716d403e805f14762f2600b815116a528ee31188a710ca29144878bc91476242a5e4c9130e1a1b7404e80970cd62d443af864d084e13841f78baf88e223da580c5b500fa01ec02f805b175e246c3d887b3122e1ebc2d985b717aa1d545e4878516020daa5e4c9130dba01ec453805d10ca1e1c1758a1f060a0bfc13b88ef06da0e1c2c3830f061a03045e4890b0c4e0f242948bd987de19325eac5b5114e017c02e886517aa0da41758a1f05fe2f344778709070e104c5ebc30f01821e242944bd5914e219436486c30f0e2f3450f4bd38e661eba5e8c0c1061d2f3e51a853c960305445808786979b121450b83670b252f26209867b07d92ebe02e805b175e0bfc1cc4baf975e2f0e3d9891a976b1b943264baf8b6a01f402f805b0b66246c3d887af0f0e2c0400b81510b260dc43658488960301f403d88a710ca291450a87548b6b16d448d8bb5122e2c0447f85b90b2a2ebc302890717922f0a5e5c099012e0cf42b98b9e9793026404b85f90bf613840dc88f711ce15bc19e8b9e97872f0c4774baf8b722c0447f891b176a245c5e18baf11dd2f1e0f6864e978b1b944854baf92362ed448b85b50b7216545d785f90bf613840dc88f711ce15bc56b4bc3870e0bb45e288eb05ae2f0c1864bc591462184046869d0d221a9c485890f11ee10bc31285390a7e19bc33585050e2e28d25e1c1f91786242c47b8683121e089c21785390efa19ba5e1c68f0d36243c4858bc1844e07e41224bbf85fe2b0a5dec2ff0f0d2eee3d8891a976b2c0447f8bb512352ee64878bb796821a8c4754bb58d121a5435186a1121e242c47588f71767089c3128b3a9763244c399877a975f241c5d6c5a512052eae3128b2897531a843478917121e1c545c24ba7921e2e9638a8796974301e4453812301660422580cb010b722e825d1c7590d9d2e86567891e973f039409b4b9d8e161e5a5cdc69111d52e66386862d0cd529c60798a70972f0bb41864b65884e) (ReplayFast.packedGroup 6 0x336616082c503d5335e11a867e99ab09cc63686d099a731b43674cd18112131c36b88c304e9333e26584c707d9333601f803b0a9d332e49b89331866249a664c1a30219331e2658452967318b459c4cc5810e132c084854e997b32f4661c9eb0dbe2772660c70d0d7132fe0cf8152997b27ac5a289dc997730645924cb9910a2d144284c999932279c36f89d893e7003431c88e313e532de1d8879a996b1384021845e996727744aa8bab13c932c62678759195f02142f84cad8c8e32ae18087869953020c03f85f0994f1da43b786ce994b19143c34ca3882a11c2650c40b08e1327e0d1810e948329044e64c9d86021e1c0ef832099370c8c19483010429013e04b804e99331b7437289d6992f054c2c849f38c72104c242852b0d9e230c2c886f913e53256004800b0611324e00c81e7090e1b5a648c6450c8e006a647c52902f2148a471c5b50b56238a646c3e3081e316a46fc0150606237a645c06902a5322601580290651320e01f803d0cfd14d629a833298b71b3c4618708917f076c45f4a2983f2298a471c5830b5a230c03648df81be236e19283230532085246bc48508fe160c469c41f0a45233e1ce83ca919718e420988c7890a0fb2461c6cf05221b5a45fc28d042522ee17a839d145122de0fb8a5c91670bb4641401b9132006a457c881116d22ae43e88b2914f222445748a5913a22aa44ac8a1114d221644a88a490b721e442d485990e2216242bc86910ad2156448885490a32234428484d90da2132423c875108d2116442884481172194045483990ca20e241ac863106900e60138038805f21740174823803a208a42fc02b18b5013e013804e8097009c025404d804e0132023c08f008d01160478044808f00c4023404580620112045c85f0115004e009808a80230044045400f801e022a00dc8db003522de461801a916722fc00d48af9196006a455c8df0035229e471801a914b235c00d485b9176006a42cc8b30035215e455801a90ab234c00d4851919e006a426c8af0035211e45b801a908b231c00d4839914e006a41ac8a500350206040801a80ff01fc00d403f807e006a01ec03d003500e601c801a805f00bc00d482390b6006a041c083003500ee01d801a80b3208c02c40079046001a407c823101d01de42680768f9f21343e74811909a20e23f0c8510fc11f4642887d08f9721443e547e590aa1f923e4c8550f91202e42a880a8ffb21543fe47f790aa1fda3ecc8550fb11fd642c88348fdf21643fa47ed90ae2042284c8470a111f96422850880ef1fbc03b47e18fda01da02cc7e500b11f7e3ef80588fa31f8402c40078fa2001a3e7c7cf000d1f2e3e580068f931f240034a4f8c8e293a643c6e50c9d28d60198a34946700d45194b4f817a2d3a5fbc01317ed32163868ac698af0cfc62b4a51807e2942080c03302010b6604982d8837702440dd40d5804203520fec02303f907fe01181fe845b00d41164435806e10d221cc037087110de01b8436880f00942034a53804a294a202c0250809138e04a84e2808f007c0234045803e0112273c09509cd139604a84e481a700840694c5b851a316a55cc03f15712bbe0168aee95db00b45764af180762bc227dc09d09f5114e01f8452889700fc225444f807e113a228c03f08a1113601f844c884300b4210404f8072013a27ec09d09f913d604e84f489f3027427c44f7813a13da074c02901d103b601480ec81d700a407540ef805203ba171c09b05c50b9e04d82e685d3026c17441c1813207020e2c0990389012e01c804a838f02640e3404d8072013252ac27f14a9292601f8a48821300ec084410d80760432085c03b021508ee01e823a846f00f411b410f8076043a20ec02d083903c601480f085cb026c172421b8056086a0e1c099038508e601e8238847b00f411e4423805a108a20fc02d083d10960168424843300ac10c42158056085210bc02b042d084e015821298bb00a462e4c17892e305a1cac02d0729320e3bf82f703fa193a640c17b0b6e31fe035839898fb120c2c54c7b89061b5263cc4830d9d31de241863f0e8a1b3a63ac48309a10ede1db879898e71b142c84c7184c60b22637c19f06d531b637a86f700d91f9e3f38076987710bc61d4c6b85660ac41974c698772319e2e1879a8f9b1f3403b47e380b221343f14c658efa1932631c3ef08b131861768b1098bf03cc19947c58f8a001a55ecabd06d120a642a8828904f21644134c5d816a05b40774c5b83b6086262cc1e303c20da262bc0490af204d262ac28d06d1314e3a187ae98a31c2c3d74c4f845218c43364c4d8e3e1e5a505ca0b00ed312e1398368989307b41864c478dba268a622c43d0a91310e2f087ae98830b2c61fc21d04ad30ee61d866a987b1b943b04c3b8efa14f2381c37106d205bc50e46fd8dfe1bf2380c70100d61c0a416c857105930e632786550c52101261bc2f507620d321e1c1a1034a295a1e0c3c3010a0f0261ac3b90b8e1e6a619c4e10e1a1b743af4c31864a0c840bb80ea985f0ddc4be4c2d8c4a2bca615c2f518530e741974c2788ae17e2550c03d154130963a083bb0f51308e014802d0a513086463808a983f15642934c1d91be022a60dc1a10aa53066312862713bd1f9e42b87e6982f0f8c2444c15938a15bc4c44c11805200b42954c0f8f7e1e9a5ecc1171235))) (q (ReplayFast.packedGroup 6 0xbbc69c83b11b3a0d343cd8a950f32062c19b80570126233a02bc2ef06960ab41a68dc300ee1f844fd881b100a015c2818d71027e07bc6c24d498cc61a6c20e4d3986fa0bbc2858cb70b860ec46d08d49061e34e41a64dc58a0a14e26e1c02100460c4a6e0c0930ec5338e04a8ce29b7f13fc29c4dbd843a33ba501c563140536ee16683790fb936e61d08db786ea34426dac1af143536ce65f85909b6315bc6c94da3983e34ec2c64d9f9b46162a6c0c9d106fa0bbc6cf83b1134e0d2c3cc8d810f35367e4e88d9f12a536061568d809b3f0ec46a4850b0762367a6d7c9e90c4e276a6d6c6470f0d2b7e10e8ade9b57010c22e4da7833e02fa6d1c19f0b21201e3f088069a7705b405a80e8960b00dc0188cfd11710dee177830f069a0d2c064818b1a750cde0198035066d0b36177837b160903d638e82cc800300044b68da301ea256c4b08da7196d36a637888b69b4f16e42de895d14ae03cc685c2f51a1536961d08da09b4700044b54d8d892a13d207ac9610b3223b4458886f127a25ac1d88aa90f321e6c54a895d0b86363449182f5066233bc53c8c6b01ea087c2b189fb0fd635c43e4895907e614426d0c37717a936362b38d8385ea29e26adc8ef001e004c008885889b716644cd41d782ea04da000c1d7000225544e9839d09b535160c480a9027d136e4f88d49123a227c177837d061e28a44ee834d1a8a136c6ad8d829a8b028c06a87f30ffe0cc40c4813e89b703044d48d4515d215bc4cb804309b6117c217868313c9351629483ef083235144cb44d789ae10b422f4819832216ec4fd400180021fa61d8890511920bbc1be830f069a1e643cd8a9502b6028c6c6818b0fd100060eb83b1000220626cdc011109920663cd8d49115a23a4177837d0b861704187834d06961e640518d3a8fcb0044452400185de0df46a48d9f0a6e0de41878a29069a0d2c55487990f3607bc05182ad0b8604fc40188050fee206406a82610e3e1adc3c187e50002366c484868312193526177837d1a91367e177837d0a6e0de4187834d06962aa43cc879b03de028c15685c3027e200c40287f71032035413086b70f061f9400089191b353676177837d1a921e6c45e88f905de16f46cd89991ade24a26cdc5c10b860bbc1be830f069a0d2c3cc80c31a7534762ce8d1c9b330284283853a9b2f1c7c4f14d9589ae17fa425c5590ae624aa00fc021003e212c08e4d938832148a6c8c53706f207bc5074d8f8826148a6c1c2ef06f20c3c3e880a31a63201409f41d783ae255451489f11a6227720ebc3b11b06075c3cd82ef06fa062c1a641d783ae1e646c6c2ef06fa07d6156834a83af23244828d8c80af0bbc3c1834d0696075c35b826100ae07d409f80c90625363654a8d8b86fa1f8440282ef1b160d326c1c2ef06fa0d2c3cc879b055a36042cc879b0b82170c3cc837d05de0d2c156834d0fe236246c188e9115a1f844fd8805027e03441898513039a35c26c2c0d10625360e6c4879b0b861e641568aa905de14dc6a78379061e07bc0678d831ade36126c0c5c31b02254a6c5c2ef1a9e0c3c064813e9b13140c06485129b0316643f882ef06fa14dc6a78379061e237448c81ef01923602547c5c5151d361e2e28ab49b0b230447e8d809b0723944548d8187ee35962e08d6487ef1f9c1fb89fa9aff25a438a89649afb259c38789689af7089c4b24d7981420cc21fbc7db07ee1f126bbc4750feb1fd44fd4d758c5618a43e24d73939e1c3c4e64d718a02140c3e24d2f8fce27ec3f587c90fb634bc1fb4d6f8ace29e6198879b01e629e26b6c37517a935ae27f89b89ad3023c04982489acf0aa4158824487ef14041fb85108ffb0cc463587fd0201359653f85f89ac718cc1304d61880219526afc9d90e1e275a6aec6271365356e0c483308c67140431987829ab3191c13486d09aaf0dd40d883cc9aab03ec4904d518b3635426a9c4ff0f0535460db85fa9a9f0bbc1bd8d4d81a20c3a6a5c013001e00f26a4c30f02b60d326a3c6390df6198a6a2c4db1a87010c2304d418dce34fe26f875e9a7b07e432a4d3b855a1fa269cc0a31a1934de2638c169a6b1c3c5024d338d061a544e58715139d34c634188bb13c934be2cd85970fb90de617783789a5b1c545024c1389c2304a695c595170134a628085030f81349e5c08940905f16e40798a568873010c3f5845f08c220bc1eb84389a4b1384387875e9a4724344688a1a9a431c7c5024d1f844a08844fe4d1d89b617e21bcc3791a3707d41864d1985ae288a68bc9e709c2264268ac6830d2a343c27089e09a27135c50d4d1185ae0f2a687c6830d36263a686c13f01aa1fdc4014d0b87620cc2684c9971a0f0b5c59e4d0588260fb2166c2cd0ec5340e1da83b31435340606a87cb8f961fe267fc7c9102e098267ec4e108bd308604a80910bfd240e2bc87909057240c6104437880e001c41543df87be12b428985110192115c2478407104a20b43e08631086d1ff63fe87ea99f718ac3148625006e14445ad8401019210dc003883099f3165c67bc4030a2133d63e4883699e727ec3f780d299e3271c4dd85bd135533be17a832e99db09943694ceb8a520f842a74ce98bd217ac0094ce7873a0ddc1e54ce584e61c0a671c4df09b2286a670c97d073a0d3266fc0fb0a7d33760cf815499b71bf4036841b0cc5) (q (ReplayFast.packedGroup 6 0x391400d86e510ca1a4469e884c90cb00340058009003603e471a887d00ca22345f9885480cb393c07c8e350f0a00340058065001200ac6a486830d3a1a5436c8855109a006c71f88891caa21943c84cc5998a15342a48af11ca7021c2264cc5801a002466285d9089a2bc42a74865801a002c004884d0616219416b8e5311422a5c2eb854d0a921e9c1a08105149139563d988a105ae394e38a87609c9f03e471a887d001a002c00485630ace157c43c88571112033c2cc8bef111a38fe07c8e351c7d39361c3830c9c9718a43158a0e9c930e1c5bf4e438c3a1e2430c40f9801600240068e4310b203e4726887d1c92215c06782eb061e0024006800b1c860e1c42c4e49801600240068e4310b203e41758029004e01942bb83871c9e394c00d8e4b035204bc64f810f0c3e021c0d084f70f561a6c3478e491141394e34a8e451119392e725800b001200347218859070e0cfc4268e5185ae0f4a727c78b1c95384e3728e129c9703e42bb80090052009c09b8133037a043a721ce4b1c8621a2726c56b1845392e175888101f60bfc59588749c93223422b88549c8f13fc5ae4e37867a21a265ac137026606540e14c958d1e112a07cc881111238dc2ca806100ca16cc2db8c230ade0034004800b0ae603e442b4ba9885e337a07cc879196a003400580090f1e1e2407c868900362e0400680650b7216f445087a70f561d0c3a6874f1c8d03e64468879001a002c004885501f21a8c00d86e509c2115c4508b810b722ea43d340f9911a0034004800b10aa189443c82eb109a1ab464a88a10f06141428385bd0c4a10bc55a886310ba007429f866f01f2347a64ac06300c239242f285e7011630941cb8c89192939260068065148e2b543d587410e7e391e244808b033a164a65ac00d00160024341869d0d2a2154426801b085e32d2720c6e5003538fe71f8695113138de608887d0012002c0068889110238dc4348e4310b20e1c72088991c8e1a544464e4785d63916006800b00121a8c5bf884c9c8321f42cc8e3f111a1b947204e4380c6018417f833d072e3222720c4ff10c6217400e83871c1a2d6c2888d8903f607cc068840307f6283a71bc0fb037238da71fc785001a002c03280090056352434d86d90d3a21e459e82d7109938f60e181931c62163271dc4c70b2138e60ce83be9c6f0bac006800b0012046c19880cf073a21c417f88469c6b15646114e338bc22112718c199038538be2aa852696af07ec5ab4e2d8df61be40364e2b844e18bc19980fd0f9138a619e8e2781ca0c8a712c06900ce1c1a4fec431086627f2711c1490b2138862dd8cde9c3f0e744c14e1d86e20a3c1cc4e1b85da2fd270cc36b051e0dc270bc8bb12a938561c38e1383f23832708c6231ac7358c326482789c6209c41f41b3871606cc1e94e0f866237e41d287e69c1b193c705c77f061938266f085a51a76163446b85909c0f185c31081990381381624684049bfb241c008800f114d2aae31582f10f0528360f98a0c88af189438a84570cd520c601b8dfc88af1c543cb84b708ae00dc3cc8aab032218943728dc10ebe1f9c3e9883d1062193425b83d7091e10d42de84e29c0715642a44dfd8fba37f222bc7150c4a1b943af84570c992aae1578aaa9c03066c0844dff8c82190c4424dfd896e37ee0c889fa9bf30cc415783329bef1414214853c9beb030c179830e9be70e1c18a830d0196030c3bf82f10c9e194437786f107ea283a543c5270a5205ec5434a198c5a28626f8c011002600ea6f7c029005a14b26dcc54f09962ae26b1c3ef0a450de61bc8951076222b4474837d05de1e6c1d98799152a1c3c1a5834d031601dc40d8a6307e30734140826086f300041f88db906f134e606487c886f332dc46c8897122a0ec469c856b06f2269269cc915112e236469c837986fa0bbc531830f06f20d2c1a68799152a07bc064818b055a1fac03b87c91036358a6f5c0c91b2134e64d2837d05de37aa1f8c001196e27b46f783a1123223741be82ef1a72298c187834d07662a544d381ef03160fc44fd4def876227b448c88dd06fa0bbc4e28d39061e269c0608de09a730df4177834d07662a5469c4dbb8dca1d7a1f8c7eb1232237444d85690ada265449c80c31b761f2426e83f11a8537b63ff8d449bd70c3c0608de1138537a627f89429bcf2a644df4de5983e14a42d78de388c60f8420f4de18b4a149a6efc5af083d2d860fc8b609bbb1e5c5b1871513bd370604a8dc087670ecc6edc71d0f3137662008b189ad335a40fc89088b6b376404c809d0b6a18826ecc099013a187a3eac037006614f2023c7e70faa011a421c0591085375e2b485a51b2537562178dd38cd61df429c4db589c22e0468e85ff0b3e36d26e8c1b907a1373e1138cee9b9b18c4110866c9b970f8c6e4c497083d209e41387dd03ee30e256cc56f15b1371e21784589b8715340798b2a919f0b5c467449389be124c3af4d9d84b204e41a84d8b885237126c2c1b702ce17ea403c5570a451fa631289e48377201c0dd405780ae1fa26c0c37d05de2bd269cc18b1b15015e177837d00ae23a44568d39128616641d8834d06961e6c54a879903160ab42dc89fb1002251c09c89430b1a164c24c85b702ae362409f4d3980ae360417783b10f362aa42dc894514ae03cc198433789c2250202bc37d1b02) (ReplayFast.packedGroup 6 0x15ac3d9879080cb16645b340618b1600b626786ce80571d242f287ae805306140c3879a803b1ebc3b487aa80170abc005400d83a6072c186400b854a0f2a004c00d0016002400e88a4804f13fc5ee401d803a0194014802b005a21c43c78324803b00b44388065005200ac04588a1074e00744448325064e0dcc1e6889d037238da00ec00900160034016887100ca00a40158325064e0dcc00e801b011622841d3802d10e20f2c44e82d7067621b200ec02d10e20194014802b064e0dcc04588a1074e0024005800d004e0bdc17c877f10c6217400e8a950f321e6c1e683cb113a0aa42dc818703521edc344806113f6187c42a87c509e619bc2158878811707542ca8def10fa166404541d58ffe022e444802d10e200340058009113a1ecc0ea8ad700c2215c19a80f301f6022a3ffc009001a002c016887100ca00a4015889d064a0c9c19d833d06e6213442b8a2303720b5c1e685fb11320e6c42240278ffe00b44388009001a002c0138065005200ac1938c1111120dcc19283a711420e6c44e833b067a213442b8a2303720b5c2fd8899108b16e43d887aa8fff009c006800b001222940eac3a711421ecc4224027866203cc016887100ca00a4013800d00160024015832706e60f340d4812f10ae03ec0dc808b91120024006800b0ffe22ba030c02d10e20194014800d001600240158325064e0cec1b9884d0796089c16b88910d122262016c30b19ba0024006800b03aa211c7468c23005a21a4014802700c2018e097878f0259018604588810616018c03083991d11308e032806300c2070c0cb8c2287070e0c68d4b1587062c541864c2383263a0229bc7ab0f5e1ce43df41d5805a21a4006800b0012075445585370ae6229229bc009001a002c0ea8c23115507561ce802d10d200a401381d5161603cc7458b0283ab00b4434808b11023374444889d0af221e41ce82ed19de0cc407e84ff06ea218c42e801d0b321e0c0b18b670a6e07541a583fd07e6395e1408a0e811700b4434800d0016002472b808a9c671ccc3df408b805a21a466e808b020a01840138029025e38c42a64b378ab614a2045c08b11420e9c66e806103862cdc585408b801a002c0048e3301153a4625b866a966f00b44348029004e0034005800901e6395c097408b99ba01840e1802d10d20c2c031800d001600241cc808b166e395e2b388a4966f337401688690052009c006800b0012395c09780f3114a0e1c0168869001a002c004833f109a0cb6176830d166e0cb266ec06300c20c2c1cc8e9111420024006800b19ba22bc2eb802d10d23a6c74a808b80ca018c006800b00120e6c1ce884706d2022c3d74e9b8ac200a401381bd020a04ba748c009001600341c3802d10d23374457856105da00a401383a7066203cc7484e99902608b274bc2c7078921160328061001a002c004839b073a1eac3d488470bb617742e888449d2709c41dd837099bb3a3474988a10f660c2c031806107323a540328061001a002c004839b073a211c3d5836b0ba2337274ac3871d1a00b443485770052009c1e681a9025e03cc5854e93805a21a474685770616018c0308399005a21a41d383870052009c7448e91825e06a41e64e8f861a0cbc1208ad29d1b00340058009114935361c28d4c9d1706a40974b03873a2c0a045c2c101161d2413b4e898a5e0bb4032800d00160024079810f03360cc40d0839d06d6211a743c195021d3a0e1fd87c8805b0024005800d005a2292740c39906d500b6176800d0016002471a802d115538d61c38af4805b3a041d283a3070e00b44448c231c6a15bc4408e8310f136562dd8d949d0703ec176886310ba00746fa830d066637dc0e587c5103227ec2168cde9d030e1c0168bd51111211666e808b05820dc2016c2ed070e00b42b58e82805b0024005800d1d022204014802d0b2a2bec42288aa9d0b1a8c1a0402d870e0bb401680290a5a3a0e57a887c9d03157c6118e7b10f939fe1d38a789cfb1e4434e83409cf70e1c1768af49cf3033c5be48459bc22112630c22718c139de11b867e9ceb1c943f34e73898a19fa738c3b90662063c3cd4c1198222222737c6250f0539b61ec84749cd703fc29d4e698bce162a733c62f146939962ad81089aaf18b43c14c6787362ace2dc87ae89230e7c6ab43b5876a319a0b4c71b156505861e8816107950596247849116cd058e0b283cd02c6057c5ad416582d205945ad4e638aca1532635c2cf18d61d82546c5c5151939862e887aa8fff2a6c42241418ffe050272fc0c9061d322613886d09823003400580090b2a166460888aa80cb0034005800900ca229207cc1a5033e0db2032c06510e203e464482ff00c601841cb4cc59a5220240fe40f98f1e03e243ac42708b903e6032887105fe21d41ce800d0016002419d884d01f222643448dcf10a903e6006800900160194438833d10ae03e444481b905fe21d41ce833b109a0b5c1e840f980ca21c417f8875001a002c004833b109a0cf407c8e5d003503e607c800d0d421a246624e5d85ae339a72dc01b1cb30b5c6e84e5780c200a40138e55826e04cc08281c29c9f18a431587c09c8b159c71fc33f0f212236113824480cb0034005800900ca216c34d86a70d1e1a84446884d10aa006c432c6e5171d01961c380f91c6a21f4032888d08020bac006800b0012)))) (q (q (ReplayFast.packedGroup 6 0xf2c5ae853d096e1e6400582d50e2a090a418c2ed1dc5090e04688a310c21f6c70782f70fc620543ee883113f60cd40d6824304590ede38e83b695632ac448b8ba78f6e246a558cab116bf2f0c48f4ab196be23dc48d869b0d1e242c558890e96bf285427f8be512362d7c4854ac980862b225afc1170f121a0c7648ba6942b027404c807b00f201f447f8a151236157c5af4ee7860a20e2772c389079512be25784bb0ebd3b8e1d38a2a9dc312142c54b5f96be186276fc2f516553b760d785fa9db70fa42264ed781721632229c3e908a53b46176830e87930f2448d4c0182a20dba5e2c23d04ad2d7e2e6882a943f14ac06c857e9087210c27243c987923b4448548418b3214423e1c0df0a550f26420811700f601e403e805f0c960f2448b87c3178a030453086470c8a20e406f8d5b0d46287c47547c38792245c47d87c30d4223da3e1c62316be0f2448b88410f121004311809d01361f0c5c4877a8f870f2448b81170e161ccc36387c3123d2f3e36c8c2c96bf244c431c6df15e51f0e3e1879687931d743258841022e017c5e788ef16be0f244878457123e3004769886311f614ac53080df0c8e191441c48638eba2d7c1e486e5121e115c48f8c0110c623da600c8ff108215bc47d84ff0af2239c08b807b00f201f43c48b5d0b721e9c41587550d8e162a1e4c8410c460f225afc8410c462d7c48783c98c7e0f225afcb5f10812f3e4208623079218fc5e7890f16bf158c2ac88f717e623ea1e4c91307922d7a5e7c8ff121e0c2c32588410c4601743238219180223dc21786e5171e23ac5e78dfa9803243c353886511d52f162b78ed30a55210608b884111f6148c768890b178a245c1f7862317692f1608b884111f6148c5e2865712152f1602f8117108223ec29183e50c962e16350841e90832e1408b862300fa3b444858841122e1ec43db86a1123e241c47b85991dae1a244878b6f15e623fc36f89130c8e191441c844d0a9e040c5b988e690833b444858623178a210457e4ab18f66115c48f48638c462bca420cbc500be142c7688ed912162e1404e809708aa11c43c586a70cee109c1f488eb121e2ac448f87b3120e30045d7870d09be244c3238839013e23ac48587850c46228c04688610c9e19345c781f107f623bc3e4887911b621041c580d710c6239a76cc3e508452ac604e809708e219dc2138ab1121d3b5e03d807900fa017c2dc8ec911fe15242a687c307d220ac244858d0c8e02e441c4bc5978a3b467688695122d3b560a885909da31a744758637121e18e44898bfb8e1a2ede36e8b6a970b16d44838b850c6e18e434a869b121e244c7688916970b2e1448f8bb7122e2fec48585b5120e1b9422b890f0d1e2c3c47b4bb79216045c311809d0136017c34486a1121e23dc769852311f62bcc36c877b0e162eda5c2c11700be2e1448b86950d42242c47b8ed30a4623ec3118af31763027404d86d90dbe2ec25c2c5b5120e2e1431b86390d36243c4898ed1986623da5c2c5b5120e1e4476888ef06760cf447588e705ae3b543478b850e161ea41cd8dd09dab242c3728b3d11ed3b464858791022e017c76888eb067e1a9c47382ed1c6a23ec2918ed387ca107a768c6e50c4607e43274b85921e1d7419d8b850d593b3e1f28d1a96d3045c5b44ecd8c6e1e1a765c099012e01e4763421f85ee087c58e4ec9813a02642dc85bd0c32241a763c135026e02cc0874ec581ca149a188c77f06213b0e37c84110d9e13341f64ea38d0e3a8a760c6db0d7114d63c085349b9327e46e44ebf9306300c4be4ebd802e03aa75dc2730da93ad6192832102ee3ad275cc2ff06423ade1c7839100d93ad614e806c9d670eec3a587ae9d6309c41b482c70da1376e1538dda9d5f0cec19e804a9d5b15642914eab894a05ec0364ea99c161942753c4f30ad2185a59ac6ef16693a96180830318213a8e34687089d43009401186549c7738ec2c64e9f91ce0044009800f10ad3a761768e6e9d370bb41974e9582ee03a2746c70d12cd3a2e4da8db712e53a2671b832f0662089c07d89329d0324f44b288bb12ad38de4d88dcf12e538b62368aee9bf7026c04b8df18f1e095a6e2c2d514350f5e1eb8dc4801300246f84def801238b2543c009150d352e0048d4a99b7002466d4cd580123352672c00919c902060048080995300246544cd38012334a471c00911c501fe004807e8077002401d40838012020a01ec009007933360048ccc807f002401f4c838012320a37ec0090df91c0e004870298db00246364c31801230c2521c009148528860048a2080db00240364a1d801228725b4c82b013a02645b44d6782f605c41b64d1b8946107a66ec57101d1308e2b8812e982300242ac8ccc96fb05bc0a94af9851a09d244ec009113922de38887ea914312bc6fd489d8e161c54641885491330c8c193833b0429224631f867e9113074411648818b7a17e229dc40307f62832143c62510fa21e44408286896f14f425b853a90f3297445b8878850f347c4fd8245050e1f72440c2251ace19b243ec1f710f307c4507487181f6046a0eac0cf03a921b631f8747191121a63a187a890c70b5c5b58baf144612c4271485d889a154a121c11f04860f42422c60f0b191ffe39987a88553115c00d41d583f22df43bf8a5e83a71c7c3cc41858b3238d43c08af88117) (q (ReplayFast.packedGroup 6 0xc3a02dc2eb013a23ec03d807900fa016c05b830701760c0c4798d5b06fa017457a88e680bb026404b806280b70174485891f11d6016c17f88f30d2a244a02dc05b11ce027447d807d00f601e46ad82eb1c69016e04e805b01de247c03e807b00f2356c47582eb11f6090c483859900be16dc04c809711a60e1c1c18d4d061a0c3c0f780c9011a0cb63c7812e811b090c48388a3011a01e443080f3024e043c19683a3074a0e74479830510720f543e287c113f61f6c26a85f900f601e403e85b90a9220ac1f3858a91a7016c0778099012e01e45b488d3025927de0f68a62813b246c04e891f80ba1a7448549178b822ad2487c0e511ff0ce419248f7860e1e1a477c3a71d35027604e891a8be7078c11b41179dae08da07bc53516b9027604e8243120e23ac02e890b0d3623dc47380430372045c090811f018203ec60f88fe813b045c03d807900fa2f2c2b98d5b070e149c17685f281371664604405d9c1e017418088ef0632026c47582ff11e603dc48f891b013a239c4878ad70f62244e72e8916921f017447780c1013a239c48d8bcb11f6159c2bc8b4d11fd23be04e88e71236017419e83030132025c03c812d026e234e2b3810e80bb01f403d80791ab60bac325805d070e234c47983050432026c5bf88ea8137246c04e88e70136025c03d833f16bd234e1c382eb12360274473809b012e01ec514830d11d607b419f82570d22078c11e43c983b60852153c2730da102765cd890f0c4a03dc48f809d122e0a9c5dd83c8903f0e746d043c981ee247c5d8864e854f03dc48f809d122e234c121890703720f24046807b00f2218403e878711de356c0fc81fb070e244c2ce859f0fba207c1534913870e090c4838733079a0e6c55985fa91df090c48381b905fe23cc1bb8ae2854f0f341e982a705b1234e5ec89130dbe192c4698b9b121e189432683ef14c1234e47d809d122e2e6c487862501ee247c48d87b117621a8457e409d9736243c31286e50c9a0fbc54882430eba0f2404e87bf022e1e1c46988eb0f12148c47d8af31741234e0fc88ef05fe22ec479409d92362e6c48786250dca193454881ed022201ec03c807d022e02746ad8b8f11a623aa04ecb9b121e1894372864d07de2a440f6809d012e37ec4758da903e22c7c1138ee711ee1e3c4fb8470963f1d745cd864b0486241c3c886ad163e15bc47f88fb08060fec2cc8b2316b537ee312809b012e0cec12b8791043a1a9c58f88f7167623fa469cee90c96016c02f8dfb0d4e23dc20088fb0a4e234c0744ee997360f2403d823d1daf078c3c34b9b9736246a5acc5990dca2d625cdcb9b0d1e23da632c2ed06652e6e6328ed7122e246c7738b9a94c329842914ee780862dd2771c2ff144931966328ed78d12246a632cc65122d3b2e31581cb0c9d3196121890718ca23dc270821d07923b2c33f842708be010c5cd891a9d9703dc48f8c6511ee090c483870b0e721d0c48b89131d93138436d875e98cb1a3c48d42af8e561e641578b2697870bb451548d3802e234a5dcc01701d12d666328510850b0a1416c4b278c4a19b2215c6e90fb503de5ac88eb074e090c3c9809d01362f0c59386e5122e2e9c3bd87bb0f121a243c586a1121e23dc312822717721ca439583a71146026404b808d10c22c7419a866f05ee0be4079842b026a1f2447380f70fd52ee63448bb8964f2f0c5ac88eb074e2c9c4898bc5122e1e643c98243013a026c385871f0ef6243c34487ba978b1c3c5b54bc38c96017402f8707164f246c5ac88eb175a23bc1d38ba700f201ec03e8b2710552eb60fc82ed1c992e9e3858798964f2c9c08b83c900b6005c242858b0dae16446068cbe964f0f245934b5996b2245c351891a96f30f9c2264b5992361d7412187930c962d645bc8ba711ce0cfc2b38b690f7a2b5a5d3cb790c962d6447d807b00f201f456785b91056090c4838111022e01e45d084e10802116421385531dae04225d0c6a711ed2de63258b5911f6090c48388ff0b7a13fc5bc864b16b223ec47f84ff067e3b2c2bc88f70486241c2de8af70d22243a5acc243120e1a9c5ac8ad111fd2d6608b809b012e01ec02e805f1d5a156460f841f00320f842a78ba116b208645afc6911789090e121891a8be7030418780e511dd16d62dc8cb6848717cc47985b50f66247c1d08099175a027412188fb0ad6186457fc5b90f3517ce2f9891f178616d22f9c099175a027412188fb123615ac30c85b90f2e16d42f9891312361ecc3db8afe8be717cc5d385b48be716d42f98b5e9c1f0f243c345f38e1616d45d6824311f60f2404e809900f201f43c987b90ad6186470785f31bc2148c3c380b7191a3b9a707c099175a027430c83c90b9a1e1c5d6824311f60f2403e805f19260c1c2918839191b104c6464dc58eb21b422dac24311f616d42b5891a975b090c5d688fa906316841fe85108487246c04c82430aee20c448f8117013a2b8430c4b698132025c02d8137026a02cc0774831978620c2558c2cf1b89285637682d50ec120c612185b50aee246a121c91b1062247c121807b00f201f45b4483192362854121809d0132045c30e88e700fa01e403d8ab11062356a558c5b9156232dc4794ab187922ef2121ca1509fe239c1e48ab10b46168448d87b30f6e247c48b883111de090c1bb8bbd11e5090e1d380fb066a) (ReplayFast.packedGroup 6 0x38ec1b283590292162c3c384790992077c76987a70d4e3dba7e1c3950b153eee7dd8fc18c7a02327ddcfbb06b238ea7ddcfbb0bca162c26487a69f7f25ac7dec939178626da7ddc5e50b161efc182801908f2120c1ca841f1c7615a46f083650f0e1d4c32181df053e0b2c4f189e913b627b47dcc70d1879227644e87150e1e228c42a4fb781061f927dac14902ee0dba784cf090c313ece519832e85530aa44284fb180da11fc6694faf85fe1b4437a8c6d1e0b3adc7824fad833602e40874fab8b5a307a1d7c7c5075d3ea609b869d009d3e9e1838370875f0eb41d789fa9f4b0894391866c9f0700447c14cd194be362428c8cd10a213e8e71d8c170b213e8639a873700113e7e3bd82b505161a641714f9d85fa1e0a7cdc78706020c0c01f4f998f0a0c927cbc55b1d893e560728b369f2719fc31b86b29f23040c05f4f038aae3c0a7c7c529191e03a27c6c6090c0a148a7c5c447007d3e261c383cc9f0f190c33f873b0e7a00427c2c2b90ef53e0e00780131129092614482d104913e063a3874500113dfe40587de9efb121478e4f7b835a286a7bcc013001e00444574f77907219dc2a94f758f7e1eaa7b9c06d0836148a7b8c56d1e42149a30ac133025a05ac0e186150f4d3c3e2e98f0e9ceb1c9c73a4f6f8112021c036815509063db41738701053d3db63bb876f053d283e60f8ead02ee128c03647ed8b1a162c0a4847f00d907fe1c3800b07960c3458a8241045a1fb40ff4669874e19a43cc45798f0618bc5ef438195ae15e4356437f86a60d3c17d82fd07020dfc5074f6b960e338a7b4c20306413d9e13780109ecb251468c892a9ec719fc342844a9ec31d3c3d44f5f8eea186a7aec32117260c9a7adc6270dbe1aea7acc26706d13d5e1b28f169d571cd439b800e80b7016c7554eaf80b63aba75ac05b1d693ae602d8eb89bdf016c6f74a8780b62a1a66dc05b19b5335602d8cd499cb016c6724cd380b6334a008c05b0021003e02d800e8027016c0094ce980b633a237ec05b0df91c0e02d870298db016c6364a5180b62942521c05b1485012e02d804a809b016c0264a4980b62922036c05b00d9287602d8a1c9eab14042818a329ea7016c2d685ab00d93d460728f4f82ea149a7a6c7df02761faa7a5c29904313d26321864111493d1e31d863d11491f9602d80130fc9307602d85e50bce30725a8c7c516a21f727a2c6df18593d0e1d389ee9e83151c6644f3f96521dfc1994f3d844e272a79dc3a70661154630d861f093e13da232c5d7152e1e9c16383bf1c02065c2a884650c3d3ce602d85d7152e1e9c1de8a490a913ade02d8eb69e6f0a6479ac17b072d361614e829b0651210e2fc8d8510853cce0d885bf0bf53cc63208643109915962a485530aca04226cdc05b0026366a797c4c91e5b164c535858b1e5705c46914f298a9a3c9e05981089e4b0eec1b482c10f5d31be0d28c6e9e47149c2958569083d3c8602d85af0b6201b278fc5ab0b213c7636a86cf058209d278cc05b0022003c00988468ff71b3c78c86d28fdf1fbc3fd4f1b80b61ccc66986d30f523c663238f17857e09d278ac17906453c4e2de8ba49b4f1e140d18da69e2313141f384869e1f016c23f806d0b5204f60a1858c818f1f743e280c7027a02c2786c307060a2162785c74f0f5d348e0cd8d229e1305cc0e04f07834a3bfa782c14906dd3c0e21f85489e031c7c4b34eff833a16323e5c7cb01a51fb63f688089dfb089c11481fc9df70e2416a83ca91671f6c3ef87e7101622cc6354ef983fa1f3c4064ef78e7e1e9a77ac10700fd3bce0d080be9de312f46c64eef8d96164a776c4f70c2d3bae00089569dd3115c4b44d778bce356a2a0c55f0a910a8e5268a4b0dbe189c5da86e10ebe1d841fd84d9054635da0c6c5c70f3606342a04ecf8e3e2aba761c71f17053b06242844a9d770bd44ab4e8d89321222707c97f12f224fc432897a9c0b25e40fc893e9c0306841df4dff8b26162c0b881529bf7019c2db4d9192fe1b944bc4d4b819e0172691c0b902a52de602d87ab16f21e9a68fc923103e255a682c40117cd33ee4b4895b12ca2fcc4ac400980b6003c0044cef8c4a193266bc9691d1a259226dc4db1375334628081f3142132ee1368368992716fc5714c8d872a164c2c58171094216da5ecc17707312f2e2f48bbb8e921e9a5d8c2c70ea92e8661989d69737263c5f889e096f306845244b698f661e9a5afce3512412d5e4d789b510ca25125a6c2c504852d2671a892a8487016c1214b239c2a253258fce3512650f7e3be83de95fb13fc67d43798f260de223bc64508ed2be635a8cba8dc71b8c5ab475380b605b403647518ea202243a94827812a209a43ec02310f914ee011853a93fb00dc4fe437986160de2571c0351a3d11de23b8ec295670f946464aa18f0a324a530c88f1a45247e3138ec09237133c66849138c5a2d22450c0951141242e3218cd6920f191c75d48918e86224247dc3d91c0923ce31d8d0491d713145bc46598cb23b3a473c1db15f1234e05c8e00914718fc6ff486180b60044007801310a920e602d800f0026004464144d580b62a82121c0111a9502760f68b96813316ec29c4097876233ba046c3050f0d01f660b858a80f71dfc58e4079802a03a2031c70d0ebd016e02d8e0e80bf20c41f98d9080b7016c48d405d86fa))) (q (ReplayFast.packedGroup 6 0x32144d2509f86ee0d3284ed063213717842e89056a133021c60b9024a12f423c849837912fa25bc4bd897f212b30cc4bb509392d22594848c95912c230cc4b3508f8002260a831c58d0b16067460b8089077d41863c3858d0b1602f48454fc39f86150c7d1815121160d8c78383ef20c641841e2508d8f761dec35450638776281c0099062964b189c592508b982e0f8c04150899f16153a702ce0512ad421e4c689d7139234944ec507da0fa163a780cf0112c942166e5858a9f873f0c1e0508381be0202840c463206d41fe4bf805d12d141f680f8526a0f7181c304877aa0df32dc4ee503787c2112a817d0690ef61e243dd4fc39f86150c7d1819d203e40bc2dc85e50f4a1e8c2e885e109aa41a48378013001e40dc0a9506f833a407c1cd83ef05721dec837801707c2102c1f281530cfe05bc35485270f0e1e3c184832920ef07b483a907720f326344eb89d5190a26ba83bcc991832193283ac9e7167e2762837c139010202f48378527169e11b42b9878f0d22236c83882ed19322b04839c9791c2a24fa838c96912b2258455f8922a0df02f409c906d17c6149c5a7867708da15fc7c9841f207641aa836c96b05da2b044c0506b86720c8a834c46b093a13d2817cfc31f46067480f858b092e0f8c81750678eee1a9410b8393053d41563488e769f87150c82a8fc2a0cb0d8c3c34fc3a0ca0e6c1f790291f8541961ca902507de281c009800f20c7221442886df1971415682a83950a8616440a8836320c302041f28786a0ab41541ca9025078e0e545038c8b8b22004c0078c8b0845416e4ee89a913d6265c6ec89eea0ab0e542a1858b20aa416a80fc0b5203d416e1ca85910b160f04042904f0ba2178482b868f20b5417e17a905d89fe355a82dcc1907de32645a7905907ca020282cc78705d619344d78d53133d415e1f78841934e26dc27f8840a0ab0ae4163904d0ef61e8c1e0505393ba26a44cb89e5198630b2828c45713d9413e2108425002e322a826c46b093a109281dc06900d60e5a51bc46307c210822a1ca371e0e00442a190352076413281ac63d0cc240d2826c543146e3c1c00883bb182e162c2dc839b07de409a820c38712c540f63cd903993ba25b44aa89e519862e3a64bc78b1939150e51b8c971e0e004415f82c709aa00641cd90390c7a198420c841b0da207ac81e8c1705d60c047d1858b0272150c48590410d2a1a742b985590ad6411e74090432012411c825c97d209322ec4a750478e1a1b74560904596d624fa821c9e112a224dc63089b4a083004415f863d058e1b4482083c08a87150c225504185720b1c00c87a30ba2178427a844b0ef6242c80cd01913d940fe3de8790a07b0054293901f1f4540e681c903b8c8e3ef281cc085192e006400a8fa302a6407c81bc069205f407420f4c97946e006464b902f0c7a198481890350022053c0d2858f182e11fc139841d0da21a1434b8758a06b0c14161903384da07aa818c3bb077a0042817cc97146e0e6c1f78395120e162c0d28011077640a62dc90278f3632f27e7cfcf13c1325e00c8015192e195c211839500d236cc2c54c97946e409c237846d20521984342869f0d36325c60b8fbd002206947de8eff002140b63cd87991fb61c547ef4fbd858e0afc3684c978736325c2c585b9034a004426a82bf03d60c042c8816b1f7a40ae3cd89f09f7b06941cd85e106863b1c7de8e80a0530064211839500d2325a7dcc95513ba27944f589ef05ae3ee2813c019083a01a424b8c97992e40960d2819d0b1d325e00a8c96a0470004810c98312f225ec22b897ea03f05b40a94b3b9372279459d8996a03b11b4293501b85de2b0280cc9e3132a27a480bcc85136d40564b2895d12ce32144ac4ed79dae19fa51bca372027022404383bea02325344bd8db712c9403e36e8760a01b04cc09a817301dd402e316866ca013272c4bd89651ada24ca803c9a509fe26d2802c9a30c5a268279ecf3d12913fce4b984ff12e13fc62368fcd88c615227ddcfbb133d28de0448305146e38ec1b28ff10c7a198434c86811f993fc651b80191fe61a8420f84971fe1400e4f58af913b940067ff8ff598323fd27ffc9d7135e27544c6842f12253fd63288af912ce07e44a74ff39fe628dc1cd8ff52002131c48389f11ffe1a347fc4fff9fe640042638907146e3fd42e784c1099e022400c8fef00d63ffa800ca371fe63fd400c858b08f2120c7ffc41f0d160e6c7fecff913e13fee7fb87989ff31e646cbcd9713d13fde4eb871f13a93fd671d8149010e00642f28a0708f2131425e841f08da11bc35285491fea1ed430b4ff580da070c2938b931d8e34ec1028eb89fe73f041ca8ff1940e3f227f7c2e31fdb1eec3bd4feb8d3a3f327b4c33b1ed13fa67678ddd19793f9e4d789d5190a26327f2c33b06413b3e4f789e113ce27644da8fd11d9d3f8e7ed8fdd1fc33f7c22b8fc59f8a26ba7efc9cb0b7a26c27eec95513ba2794432896c9fb727bc4da85bd139d3f66173829e9faf27944e589b1168e277a7eac9ef13c22ce44f34fd3999624d27e8c9e1085e264a7e7cb1913bd306660c89d70c5a27527e6c23b03d521064d3884113a128de51b8fc89f9726dc2de89d09f93022404383c49f8f38d44984fc58b7a27227ddc59913913dbe1908327067203aa51bc305146e17947dd8305002a) (q (ReplayFast.packedGroup 6 0x54a82cc3c70cc2195c2a18aef0d0a1a7c82c50e183d60202831c97113520de44ad50598942352486b4c7d899e004a1e3cc7d0a860f1c2c19063034a0efa1e3c3c7078131ee4ed89e30c4a43223d0c2690022191c63d43c78a8631f4812905908161484237846d078e438487786a70d1e43c416387a1077e38043c88197033a04bc1a08593195a1b1c5f1807ea1e33d4c2d685a5073635643d3878b21e206840ce807f017e237c3c282eb0da209647408e0f21e70df41a550f183860efc09b8fbd20c6020408687850b0e02fa877c5a507361efc3d382c7077e38040cb819d025e164c3638fbf21db2f8c656807ea1d702fc03f50e38c4a2ed2870c54318fa40943998a470d4a1a2c86bc39b21a326044a98dcf13c540962509024878f150c2508de3078e178486843c798fa150c86b81a50b06418c1e350d78a8612846f190d1a1a211b42a450d1894210946e585ad0a3643427c2c2c71f0940966e59025083d31f663e83c0a1a3152c691859298fb150c63e851b0b4a12841f790d7034a1e8c3d285e10bca420426a906921c2438c8758013001e004420f90d110a143ae3c890e105721dec87580170032102c1f287870cfe0c2419d86aca1d70fbc20f86a721d33264326897913b2439e72e894aa1cb1e1c8738be301764392873c081021e0c04872c12f0681438e3d287a3183a0ae43bd90c8a1c3188c33f8c18a1af150c86b90df802e0f8c32850d7a1b6150c250841f21ae0efa86eced71ced436e043819d21b3305c2c950d78a8631f42d685a5011202141638c170b26054c3d38b4f0d1e1a2c3df50c993b62ed44f64c7d8a86128476c8aed209a28dc1ca83ef18fa43548644fc399323f0a7e7cfcf13a943562dc839b204d43262a19059872a2bb4812c0170ca319442c94fc387363ede60c8cbd0c9a3fea63ec0170ca2164c0d287a30f4a17842f284d5002619fc15c8c190ef6326482c465182e206740a945438736150c7e18c7d0ca2195c7de8fb708263c1c86490252186020c78b50d38eb2434a864d0250f4a1b44863c3610f0d40962c6836315853ede7e186510cae3ef463e8543073640947db81a52186432420690c6a1933edc0d28c7d1f86194432b8fbd204a150c1cd90b321913ede7e186510cae3ef43308c7d0a863b84516858b1dfe3eda812c6510cae31f47e190250f4a434e36883611585409663e83bd1f86194432b8fbd0cc2150c7708a2d0b163ede041847f1a921f92645ceb7064d194686990251e0e31f43288c8b21863f0c2a190d50816214404188951f6e1a84347801b08ae218286acf070736372c864d0c9099e004c78b50d39e0e31f43288c8b21863f0c2a183ef0f4a17842f289f92192420426a8dcb112221844288625114a43463508bb50035322e32885b918fa3f0c2a1839b058e0eec15f8fbd10da322c864878502a211fc6e5836f1d6e433c35086a70f363f767ee89eea19f2b3c4f84651a04a3c1c63e8fc30a863b8451687ed0b160204428808304d6372c3288895219e1b4431f886108ae006c35087e4a19f020404190cd0fc919462a18fc318fa28b4770808101063c1c2c68359007e11b41b187ed04d600f42c583ef1122218431287870d8e1e9c70886510dca07b47b6801aa04b31f47e18543072a409476a858b191643243d284cf0026108404188a5219b1a843478758a1931b4c1b2859099170b1c4fc808098fb322c7838fc30cae3ef463e83c69e2f003c8634c7da1923c1c7e18c8b0cae3ef42a183ef0826106420d8c7d1236003c42d803f09aa1e8c3d285e10ba2224436888af20d237f44308275085e0a2c3bd8be7003531f67de858d18fa054c033816b1e2e1b441e38c7d10b600ec01e803f0b16120c53587a111221ccc457886109ee006c217861d17ce37f2864cfc31916195c7de85432192069448d801321561a6c0d2800f00262292864cfc31916195c7de85431dc242ac34d8eff114a31f663e800ea15742cc864841c99173c1c64583be9b93162c2c68dcb203e4072645c5431f86322c1f782c71f7a418c4fc8dc90c4611fc040846d2156149a828c9db13e241444f150ab81be0ae415f90ab03da085c35390cb8ca2276a645c395204a418c645858b1236133c76c806b0ff5322e1ca8c8aa19301ac78e5063858e33b43fd4fc39f86418c32b90651f45431e57f8894a18b221400d884d17f62152861c00f098e3b52860ca2d2116162a85ec00d03fd2e561818b949b5726444a789df136636ac49a50bba17642f285fc9eb132e27bc4f28c3313a542f64c189eb135225b44f289b905de417285dd0bd2176257285ec2ed06f225f47f98d5712f542ee4ab896712b6417c4b250b98aa615242b388d2a13b42744f450b792f63afe75f893ea16b1d5c41c4d7d9afa25b2859c49707c61072858c98113e20de44b54e379c6e2512857c9cf139627345fd8948a0c7418c1e050ad930225ac177834ca157037c06e839321530a7c03650a792e60de44ae50a5932e26e45b789e4a13b26544e889e3186627b26d5c42f1b55007e00f8866a13327ac36e89eea0c742647e186570a86418c2098fa30f0e02f404083bea0c742647e186610cae150c1cd90630bca1e942f08c1709aa420433f909d0d361e1c2c882eb017a04e480f8cbf02de0c24194833d213e3fcc4b9896f12f6428e5ee8924a143268c4cc89851342) (ReplayFast.packedGroup 6 0xfbc1aa8c992246301c0098fb720aa1e1c2679120980f32641cd82c7058619fc7db435584aa0d1c3d083e50a86301c7a98c7d21b60f841f18fc3078a1a8c15c878722320d527e1c3bb180a446c52384c30025301e12a87a118fa436c1f283e3068e150c25083ef084a1a8434791231f852aee2e784d08f430d1c12a854309422e1460387a10cae1984341869d1a923d4c889910e8f43301c2a184a1068e2e1412a839b07de378c211841f0b4a3d4c23586a70d1e09ac3d0910f0f0a191c55d85830b0e380c1b78eb7205a3f7255dc6d3058e43342678abb01051e861dd83bd223a1e84430800f0036445e8718850980f150c2508347170a095460386570cc21a746a48f5321b6444c88b83c4a06b380c81a854ea22f0d1c2a184a1180e195c3308d49222e3d4a890c3630b25301e2a184a1068e2e1412a83ef0846107c7a986a70d1e32647e18c0708e6435660c864d13ae276466089d4980f0eec17390d52232301c3c3511985fe446286ac3550f0e19241339031053e17941ac8592970b1a545c24347868e4354209866104aa31f486d83e507c6150c250859507de44842d4806d2246449487b5127857e0ae414f51258b9a164c1b28359053e0ae41e25123a236415a890c39b0b6e05242c985b9223640aa88fc59302e216da86ac255068e435463ec3e507c61b547de89f906ca164c0d28c7ca1ab09541a390db07ca0f8c1f790d520ad43264ed89e90c4e432286ad0d522370eec2f28012a22b09ac36a5057a0ca164a729c4d1002530161dd83bd0026179439f84d0868f09542a184a11c5a415c7a98347180a442c88a865708321a1c88790191ca6445e330865704aa441615c9104a22b150c1a384a1180a442c20f869320a144464ee8bb513dd442e34c86a5083d43664d985bd139940d62ef8008980b43641a3854320ae3d4c2d28e2d04aa128460286570cc210643588d5d206a21b4173910aa06b40d41e290db834a436a81ac089010a40d42f88bc9010135763c38307060a3332602c5430942095482b83471c5a169486c839b07de378c20f86ab180a357431f886d078a1e1c183830500fd35764f89027219227442de8d5d135d30161cd8c05222a16e44369026a1b3150c82b82552222198432b85a5068e3d4c3dd911b078a021c0a781a5222e4362729d1151ca60f1288dc08920d23e12888c5430942107c235834720ae3d4c29085a504aa1eec7c29111078a06840a781a521b643ac3c3911722330c1410b50eb8f0a191c875511784d61e1c368876d06a944561e281a1034a152a888cf5305fe3adc645828d040a0dbc611c15111490d1e2a190571ea61694716825509420eec1de83470832308c343869909fa1efc7df844f223e40627dfc5e121a629243d34c2384aa150c7169057077a0d1c32b8419009e16942d681c30a4212843308c8b068604dc611839b1f7d308e2f0878715e215321a3c54320ae169412a85ad077a070c1dd8f530a4238b4250839b07de378c20f846f08d6434c88c8299051a308c1a391110d26080488b9114a223446c0468216868f0a3414c82ff04160d1a611c6a522220bfc1a3c32306de0d1c7d68c22a233434c1cd8c8b2232444488d511f8f42445e88b911d8bca1d2463a511b8c46432288cc3bd07760e6c88891130d26445413587a10da21d2488bc00f1149445660c90c8a2270eec1739104a2231a941a181371f7d434e2f0854899170bfc64550578a8609545768aef0cae1a1434f869720ae434a887cfbd04d61b4436a84830eb1434e57690fd1f7a416486984830daa0d942c950d39f7a434a886c1a10011415e2a18aed15de1a5c34f86610cae095486b9056a2170d5456151098906441e00787e4a0af0eec17384a120ae16a4036910586aa1e1a87ec9e912a6278c5fd89ec86c31c345b5435586c20d5414f50d78bc23f32630c001127e255c4bd897318c2249248dc0190ca2246c0d28012a14f429c4dc50598b061b3c26787589c5b146c716425584aa0f021e3cb2f12e5095682c83c70cae3ef433085430942435c87e865104aa1a54341869d0d36352402785210a363d4c3c382eb22020e6c1df8e0107260b9c0cb829f025e096474090f322073a2449f50d78b061e9436742558a86416432890fd078e195c7de90d70832148428d9103220a0e6c1df8e011f7e065c09782550261441682c83c70cae3ef41cd804f1f7e0d0c7008132a207150c82c8651078e195c7de9101a1da0efa86bc3c70a862bbc342869f21ad43fe3c38cad0606229287ed059078e195c7de85430f0e19447e6851b1ea615340d080bb0f4200ea328c017090a19427e6caef1c5a3f3282cd0590781426e2d4806ca0b30f1c84d8413081a0f8482c81a50a86195c2ca83ef0bc217443d187a50bca135400990690cfe3e1487dd0a116ce43964c389ad136626c461989b4a1370f042a1909b0a3614842d683c70832169482c81a50cae17843d187a50bca420426a90690cfe43ec34e8791009e069471890e5077d43ee3d1909d034a3e141df509ba0b2150c1e386610cae12846a4909b078143e618083031999437e2e88840a0b3150c86f9058a1ef269c5b389b6819f269c49c896b019e146287ac79913e143c64b980fb1249405680a8968a1df0b1c3d350598a860f1c32b90590cc23d4c2d690db077e022415f82b9182e0a7c2c9839317c6))))) (q (q (q (ReplayFast.packedGroup 6 0x16342c885e5182d46764ca89d113c626dc4f6918789c2371a8b5c9cb158a262a1a2c04d068a095a734c9291a32250a155ce51129903be1a8834d05560982067d16b0bce16340a681431cd2125c12a8355230e46740cd819318a6021c32b87870f5643b417580cf0832113427b8a6b0f7e18642b68981136e2cb449c40cf87de42cc077846d08de11ac0978619019d46762f3808700f9461e2f380871cd2163424b8c170e6644f28b5c3550cae09548c3841b233a17442c691a3141245ac007814722c201b28d1c5d122ad45ae8b587e4a33b468c8ce82550f7e4692532ca6510dd46963d587a90e9630728d1d19d06aa195c39991871412347c20c8699009e09543c38c43114a02dc18180bb0a4e0d0c2bf812d03522604581896aa33b0d548c3841904aa46748ab85e10f7e1ea480c91a18e9e30728cec355230e10647d1901f0a4e195c12a91570bc246742bf519f868604b28cec699009e407c3c38bf9017a05ac7d6812d06860c04452519b885e2ca271bc973073a38da8c3d1870ba20d5432b858b0b1a42cc236846b0c3205ac8c451999342266457b8984a32f1a7c8c9519580ce051c0408274a32726044a991919176278a8c7c9ad0b3226628c6d0b3215645c4008518787de461c420518b982e45342f287aca3132fe43c351878bc2162c7f890b29eff3dfc0fe51858caa460e3b0918185ae252a8bfc8391216320a8bec22b01fa27f28bdc64722f302cc01d51778ba645628bac599139545ce0a98f67099e163a8a7d14f133d44fe8b8847f1a3e1b44132913ea2e31b3c16086d4a2bf28144bc5111996e25ea154c00f05511fa64ee87e922210aa6430801105523e0a8adcaed08460e54034806b0b22367c6918cbf002a153c65885f122971b4c044827486ab452c8af915b06aa45be1f78c7aa2db1d2c676516b8e9645a668f8080a2cf08040f55165810a1d6489e51378b16120c2938dc9226e458e0428758a2c31d2c13286d0a2b71a4c63b863f22b6372c20f91130d9e3c7c0348747033e3eda8afd14b06aa095435986ab08c6457c8aed15d18a5457e355863f21622bfc5f188a4a2bb18fc63b88690bce1e7c44886d1057a20e28adc63f18ee2bb4211839500d61b546cf8f671e3945662c786190326054a119c74f046619fa8abc7af229a162a86fc3ef072a437c2c5515584160c828a9c5cd0a9145463dc861d032607028a7c9a508ae268257fc30114711e8657f8fa30f42149a8a6c4c9182d452e1aa914787de43228a1caff1f46149c2f3901ea2831d3c884c7bf0f5140be1be83509a3f191c7b386d086ab347c1aa902f09422bb42908f5318fa107c885846b221245048a186c7228d450e8a4807f029a164c0d19143060602fa8a4c64704d21b528a0c7bb0ef60a2c14982950da21e141939142a2131eec88487371d561cd489cc011114944263bd828b05ba4424369502f9a3e0d5489c910b0d4a01a403584970842444c2c8913b1b3e32fc00a8eab0da609d4293808905be41ec81750679b3e11fc042913d0b1a068c2e980bf20ce3fba89ec143029a419c03651399a3e0d54301846f08da44e489e8d9f072a1b1c2938b932282174c8a3d0ed228545062c6816d016a348c0c9813521da03a289ed13906aa180c235846d1a3e450420a913d0a4d45060428423072a01ac2c585d31fdd44e61aa91390e6e3aac39a87e4a2730d54301868b1a3e11b412a9147082a149c89d84832282191c3669139220e08e403682dd0591451e1ca858b228b16e4867513da26e174c89e9143800226028a0c6d11ece44fc1329106a27f01b413a80dd010144f607380df00da3564452513b8b161e842c846039b961abc39886029a3f0d5468f84a11bc6107c235911d0e662bb47a9913b0bce160c6769106a277095400e51378b1a37243a980b520cf356403f4d1fa26e11b412a83550e661ea468f8785194e1b441ca81e70a4e02dc4524d1f84aa0d5400e85e70e661ea489b86a508da11ac68f846321a611bc3c38647227238c489d83431d8e44f420a852700da407c83386cd0b2144f61f780cf93a2269c2cc80cea27744ec29380df114944ee211839500d640ec2c88215203e0c9a89cc0690846149c06e88a4a26f09541aa91370e66372c20f842122261abc36786d30b2239a42e885e10f0a096409c901f0a4e15fc81d906b1d7626041ce83529d770bb475d51378d1618fc4348dcb194d44d64d989cd220a2aa23d0c19f203d14d629a866e86ab0d543d091338b7244c64f8912f996e2602896cfc313e13a1e09b88df1d0e04ca895c98113b6254c514896aa253163c30c819320f944962aa8a9aa2470e844bc47a186aa444c34586a507de32f485b87a122433fdc50251139b96107c250858aa20b0e844be4fc393020ec47fe435584aa0d527dbc00f02a5347e2e887b50c2e31f62d28aec86ab0d541f7854295ff162c6e48087182d1e8657c89e88cf319240f4801103ca1d043d487770591150e4f48af913b50d5634587391b96107c21087a90f5e01a40358f1f0eee179c2f2815317f200540078279059219e43c343479a3e258212ac543094209541a387a107c60f9463e90db06aa198420686950d06448c57f91050789301e60387150e1e277a603c9e10e3e279a57fc39b00da05242d4859315fe42fa1aac2550f4231f486d83e507c20f8c00c83470736) (q (ReplayFast.packedGroup 6 0xde44b291e3917624f28d5d13b1f46305c043901ea2cb24fc4bd898312fe25f438a8bb698c301842268c610ab2307c8d591530a9e1e1c3de8af102461e42630d1650ae615ac630516580c2149c8b2858d0b72418656791c682df470c06786830d2a195c7169061174605ba8ecc4f7010e130483e5049a092277a0b7c6611f46367c89d91c502de149c3c78328974745c40308ba2a0c3033c32b86830d3a211c60b84c720c247128e3c9831c2e27928e2c6570f0d211e5f18cad108d438e5f3913b064d38b606782551c5a1a0c3478dcb083e108403484a117ce44ec3c385270cea471a716c255019e471471690e31b96107c889806909423c7c2f385e5227632fc7db8527169e1d2c8e3c7890f51438e0678255238a38b435391d9238e0fbc87191e192f238144bd8a9112fd438e87191df93aa25348eeca2912c9438e87189d923b725445148968a3b31a845c287b1003a372c0348f1f0f52179c2f287411f6d471e8e38dcb083e1ab403484a120760cec5f3913b0645471e35383ef238e474c8ebc9e123ab39744a651d3a316438e87191cf9176252a8e3c97912f636446775047931626b464289cca087410c4b44fd9939634542fc4e8b93222fec4a04e2d819e471432b87870d361a7434a866104aa0d541f791c70726411c2ca8e2d0b5a14847a991bb1fb23a2c4b7897712f625fc8c389729d173a2c8e5c9e1231722ec4a84e8ba39646ec1c98e81009e462c18480bd0176164c2dc85e70bca38c4007812f22c23a2a8c5c04f002a079c8a4829f05ce021415d810f03861ebc09785b91d17474c8c58e8b1289462e5c08bc3124d3f662c187af229a1d2c3658fd8a08f033c8e286570d2a1a743c3825506aa471c175869b239e15cc2ac918b17ce164409c81470612079c74090430daa411c8e9c39d23a325bc4bd8973190a25f28e7c2eb0a4e03048e78bf512ad462e3c487ab0f52462c2f385e50e96003c0088308a39f0ddc06082eb061e3a028e6c8bb1289472e8d089caa38f2f8c1808847909a211c45d8854a38b095406783ef23862bb42118421072a28dc23686a10d4e434c8e291c7133e268487189a4a38f2d9c4d789b121c626d28e2c355215247148e3899f134247264d2894310ca256a8e3c599139225245148960a38b40ec0348be700d61e1c89d832703be22628e1c0cf0d36195c57790b30cc235240348be70f0d47064bb897100ca25ca8dfc8bb128546f68ba89a0a34322ec4a450d78b32273a730c32706420cf40754be78b22367c5fc43558f663982067c0cf1c5a0d5432b8be70d021a143438aef0b4a435c4ca89ed13a213844f8898112a616541d091bd234236dc4b551bd93a222044db51a1a1f21e1a86bc35517ce1a04067868515de169412a87bf0f5646843d44be786aa2f9c34c91929f9b22ec4a94be797ce278c4f889ed0e2a46925f3c255019e38b41aa8fcd21ae10648dd83ef130226dc5f38699073a43425f3c9e3132a10bc4e88be713d946ee8698c43099a11328cbc377070e255a596c2f51659435e2ca83ef21ae43da7e6c0cf07de16942e88fcd0b4a269c4db859516cd181e07d8d0a819f0d548cb86990d02181c06789f113d2254c60189e2a37327ac4f28955044e18b459d51b7874225ba8dac56d1d8946c64d989cd00ca268a83dc79b220a1c7c83d51978c0e033c8cb51af899611328d2ca05130146762e6858aa0c30c048304609996e18244be519793e226044f489ed07621c3c87a51958d3e43f285bca05216d46364bf837912d145464be837912cd44fe05c803aa2233f7c88850a992ee16644b8507b874225ea78bc97d12de25ec8d2897e95cb068c5724d6b9f9627c25b1c19b0aa52b960cd858e8c1735ac4d4460996c625fa303cf1706aa195c5728061019e182c330860720d2182278bc3550cae2b94030841b019e182c3308f5d20d21a64340808504763d746cf87bb1f3e1c2c3b686cb1e2e16342f190fe9e2f0534854807f07260c040f54609a2a21eec7cf460780c245443688d1f20f646342c686070a4e44fc78c83a11e2d181e30486071f3d46368ca8cdb04ca3eda83dc0611a3e1b447c18895227e0ad4132852720f6336c8b9c1470b19454639b8eab0fc93e7e7cf86d0a1ff27c4855ca05078f0f1c4bb4f5d8ba6163489e81930ed21dac30e4ae586aa182c34b8657216642ac36786d50e6a367c7b3460b819e0d54330865721fe182c342868718ee2b9485891af1eb942a689e81430d9642a2572d0b31b3e4632305c0cf21fe0d54330865707de465c3589173083601848da860b089a45442f88787235e467405b80bb001e46c457281c4a33b0c243f281e703c6347c15d829f068a01b42ad80e30a4d454622691b50c16163480f8527233a156c46985528c17469c27b91510f0e46bc8db80b7001e149c30591b0a36f0c243f281e703c6347c15d829f068a01b40718f70a2a31ee48a8856d0c2d46d68d491ab233901862418060a32f465c1aa51b39ece4382016c483005945968b2901ea36345c42c4817d00da099416d829ea2a31ee42c6861d02d645428b9d0b3083a42ac36786d522e201a400a9173010e1d620b7c16f17f146be180830321da46b287fc39306aa195c87f51ad81021f928d5c08722ca178c2c651a9a34e174c8b2858ca34f120c2e7858aa1c31b445a690e10eb146966428972a347) (ReplayFast.packedGroup 6 0x9548e98c7710da483418282730022053c1b846038d161a34301520da3a6033c31f88f71149482e63b825522ba1d0c2318c430895481e8e980cf240e0c145615207a3a6481c06752098b722b3c7c15207958647f618388a4a3f73b5445251f9945a22928e9d1d323ef0fbc4f48b2513b547d626584cf0cfd47be321808ca3d30c1411ac643206608d400851d3819e195c7d181510f0e470e18288a4a0f30c1462a4fd79fae2782813c9e5132e26e45ee893aa00b1b7435d4e51a00a18b48f4424b84960b2266dc01b109a2d844424c558102020c03f90b48cf3435c4d2451f93ce39444a7442184e60dc220bc0cf04aa0bfc20b8421094214847a98eb718aa322a210c417019e0bfc12a84212386336c33c846d0a3e15643c4878f1b96107c88983250f0e3b546cf806b03be085442d808110a2020c4578ca90d2221847f4c7a91c2310bc3858aae8cf3033c20b842123860bfc1f7852701be3fa420b852701be3b1466d80cf238609548138dcb083e444c78f867920f2384465450798bbe1134469854e9c2310841f780cf082e470c66d8ec504aa149c81391131b9619e44838e110d46400c7fd8af91b553fee1d38ffa9c231ab419d903e8cf316e46cf852701be3b1417f91bb0bca1e1c33c885b10aa215c5d488ae8cf3241c33c8c991c2240ae83c89d8a04f039c8e182ff082a3adc03683690f0e099c135864899b7033c20b842123860bfc1f7856b1bc2037c66d8fe98d121e1c51c91fb1145336e20b84210ad6378406f80e704aa0d548da80cf23860fbc66d8dcb083e444c6cf919d093a173c7f491370f6e381a7f4c04d05fe241c008826d06d20c7c18d8e070f6e1e1c3568c9903ca095c76782cb197a301c3b04cdb85fe10543508eb700da3d6489b4421819e105c210846d0a3e336c6e591131daa3fa48fb82ff0d5e47bc81382031149409e35788ff0afe17847fc4fe9882e108423680cf0a3e336c88985d113e217442dc8ea5874e40aa66dc66115df106c6454421882e149c067842101be47da576c3a7204d108620b852701be10844524a37999a32a2210c0cf082e0954762852701ce037c2108a37092e105402686af1b3e2bb47528907140e3fe251bc2ff146d108657682ff0cae198420d8cdb1d6e1082576c2ff15da2bbc3544ea585fe080c008826d045e0b7c1b4831b04ad2bbe20a8a3695db0bfc20d8a379d6e01b4210cfe906d1105e0678255084212845768aef1d6e1a6c5498151082d108606782ff146e11b48e2842085cb0b9412b4a37819e09547528ed507de474c2118421209a28dc03591f50d421a9c34791f9240e44dc86991fca40f241c902cc191932193490052038b32268a900cc9913aa27648ffc94b06c2275a8fec8ab114e019445751f99daa0d548f69137120e30643a88abb055209b484c82e9180e3f3c164821d0cd947de8fc88a4a3eb474c21091f5019e09547528ed523ee1a2c1f791f9110a47ee4288b19003547e617f8a38a3ef033c12a8ea51daa47ba8fad1d3019e09547528ed507de229448385429ff33fe44f851f39362251476189b2a3e326844a18ec313453fe61d38ff8a3df241c45251ed829e174c2c751eb934247a68ba8510a3cf26444ef89b3085e19c284cc9e513de25544f5909906c140ce8198010a3a7033c8e1c2ff23893ff61d38ffca357241c04191a98d9e45c43ac50a59432278a20bc66105fe105c75b8c8b06d22a4c3a98fe984ce2292752c2ff092e0e5475b866106d22a4c64581510ea609ac133908a97cf448c7fd40cf82de38b40678ea5214a3fa4344869117ce00044bc893f1b2245de70a8956a2a300048a8918d12f224fc5b0895697cf1a3c6e5841f00d212845f3869122b6147c3c78a3911b53fa685280cf1d4a05bc7168fe90d422e146e5806900d612848ad85590b1616446cf8cbf0be200545a780890e6a45da657c089195d41868559135159e1c7c7ef4fe9a14a033c752816f1c5a41846e5841f00d201ac25091a89fc332f47678fe11fd146a68ad85590b1616446cf8cb1197e17c400a914b169d45de13a86d2a2b744ec29351378102020c03f82a8a0c338b485280cf02de1a9c1f79061226e456a8b2c7151705456e8e390611fbe3f6c8e9915988ae25e289bc5b91fe142960678ea502de31f42b58de1214a1a3c87150a5819e3a942b58de102de31f485286a121c542960678ea50ad637840b78c7d214a438e6e5913aa14b05bc0678ea50ad6378463e91ab1c5a05bc06786a7214a3f7475284150ad631f45709136a14b033c752856b1bc2037c0b78c7d082a38b48d591a9234e32b404082a89d4b05bc71680cf08421a84353868f1d4a408c75280cf02de108434786a70d420e545768e2d22ca3aec5d19063233a188c6a990a69d4b033c0b784210d1e1a84236842300d228dc1ca8aed1c5a3a942c5859122b62d3c65f4ea5819e05bc210868f0d4e1a84236842300d601a41ca904d15da38b412a903b1d4a438c0ef82149d4b2bb41ca842300d601a481d82e921c608540ed81d9002a1b548bb91590ea2173c16482a8908f42944d4416f819e1a7434186950cae38b48e1816f108e1a542d2869d0d063a04847837912f625fc630c71515b5211e2d2884718c23a943c351e5844e19c2630d1c7180e42aa0b7c16f2386106c067869b0d3a1a0c34a86571c5a31848b2d1c722ca))) (q (ReplayFast.packedGroup 6 0xf8c20483e500c232ec57686890d2a0fbc7af85590f123fac801c5e50bce1ea43a080129fd741848014f5f881208d41f183e500c22bb434a87a09b6701a46d94aed88121a543508f5f046a0f8c6cf903d07ca018434485b907de2bb48294f5f846a10241f18d9f207a0f9403086890d2a0fbc7f585591ebd3fae11a83e30b220524207806d07ca10246cf903d00c21a24351869507c20fbc7f58f5f9ebe400a81ec5e51972004a7f5d0350f0e0b741318fe986ba446414f4f5f8d121a8c3508695177a400265dc235081232ec1f185d30d421a547af8fcba09e16427afc56b22b532ee11a85d30b9e004c20483e304aa0f948b883550d121a8c34a85b907ca0fbc3c382ff20060e9c81e4409846a0f8c204858a8d5326047e58cb68c333d7c30c4409846a0f8c12a8d9f1fd217942f085d1002610243df8f6119761aa420590de96232c4449444099fd2179411a83e31b3e004c00c83e500c2102400b8591197e019c13c82551fd647da7ffc39d12f13fae3a080190d021a643d487770d953fa620491329eb341ec3cb4d258db6349269bc95b03f2250a15bc2b70cfd102611a83e307ca367c1f091450bca17842e880131976102486f840b0d52125e11986b2881308d41f1859102920f9403091450bc217446cf85e5002632ec12a84090d1a1e1c4ed82eb05fe254c724896a881332ec1f283ef1832125c86581ed1a6e10244ed89e913c626547a289a69a6f01b413182dd1a6e0a7a24bccbb0e820f94205840f0d5e01b416d84971a6f0d743c34cbb87de104c42047ff9d6e0da2365c23905911b264b18af912cd125e131824b053d0d7e26084cf0ef501866cf806122e2004a172c969136a269433c8afb126d08d636580cf07de08d43ff82e50b1616348609211147a11cc24b8c1706be28e414c8b850112485c32b8fea882f3ffc4ee42e5819e1ffc11a8d370b220d7c1ae81491b3e1b2c20b825505ca28e436485e5002247143c381e5197232ec63f84229977306464c83ef19761a9c20a806d052a0b24385864d1bbb48745a0894a997731fc20f4cb98f623092364c0cf0d961ffc11a8d370b220d7412a82e5147216e41f786c9238a486a42fcfd51bba4262364c235019e105c36587ff1a6e16440a48c7f17090b9669b8ed507de221417285e110bd0b9669b86c905c91ffe11a86cb019e09543ff90c124220c147ac47ff87de34dc76a8d9f0ffe17942f08cb9060a32ec0084cb9910a217e457885f00361b7465c888500361b74341869d10aa0d84426485f8d2a1a8434487b110a2216c7f488548fff217c3ff82e59a6e3b541f7888500361b7465c8ed5112a1a0c34e82e490bf34dc36487ff860a0da43b6c1e90f0d1b2634486a31daa221444a82e590aa300c42642358d96033c12a82e50eda28b42c5858d0fda28f40a7835f053208d43d786c70f0d08d624b8b850906033c3648647046a46ca364c497170a120c04086c90da2195c833476d84aa033c8fd876d05ca1b2c1f787ff06aa482c2f090e1114e2154457801b2216445a3ffc255019e47ec3ff885f1daa4894833c63f226d217e3ff8255019e47ec36584c717fa372c347835b0f0d1ffe12a80cf23f61b2c32b868300c20d6c561476d85ca1b2c06786950d42372c2c8835f0da61ccc3b642e58d96033c20b825518961ffc1728a2d0b1616343f688590076020403f8039010600fc0a4826b06d22af417585530d920d543d58e3d0f121e2c76380e910ae149c71a88aa8d931d6486686831b950b963ff8255019e312c365841720ce0d5490585e121c2229c42a88af0036216401e80810072442c42891870b2230343c2836910be09ac36487a910ca1e2c172884ca3a70d9c36a518790a2372c35388651099442e1f7869b230e216a833c7ff04aa033c62586cb20ce442c76a8591226e18fc606cc0d0da9442e2c48dcb06d61a3c1839136a0cf1ffc12a80cf18961b2c32b868300c22e8c2c4836b06da0c1c138807f24111ffe12a80cf18961b2c3b687b10ffd1db63658695019e1a846e58ed5010602048898d9f24111b2e8e9920d019e09543b691fb0d9648a4833922c8d97095406791d30eda47ec885922904aa033c8e9876d23f6481c90686af08d61b2a8fdc9070b121082365c6cb20cf47ec5fec7850b122ff2365d225092e48ac912858923fa0dc413582710d9601b40bb88a520ce430a914d1d3019e09546259228a217442c24b91fa98970c1462552298eda033c12a9228a45b489424b92250b1210849159223a44a1624210806106b60dc4135827100da05dc452922321850d6e183835b1b8b02046e2522ba1c22292913d227235148a68fd92278b1247f41b552258b220d7c36a4421860a1082911c1a3017d43862f3830702a23a4c861476da3a648340678255145a162c2c687ed092e120c13592230eda442c912826b029e28b451e8299244e43843239136a44f053c75987e48edb488c8e980cf0fda09ac2c6814f0b16120c90682550d56489c1b48abd22321db414f5227945a28f414c88a50c8e339466c8010a447474c06787ed04d628b412a8657244648968e18368a44728f43c35221845e0b2290fc94d0e3e253a90ecff513a9486e65e9219980e1e5a90bcc9921a948560a48398a427195c04652118b16163424b814900d9429610e90a4a41f301c56d50a593d242944f6520d819e) (q (ReplayFast.packedGroup 6 0x95428d8f531952102c0678e1904f20c1c51b4ca9846a182442385e10b0616e425083ef1952378c769904f22e241826a4c5b9243132a611a8f530bbe18242c282550d0647142098ab9019e413c13c8307010131f64a189a3133e2d844ad4b7192de25c45b7897a908f211c2f385e50c121b2411a858309420fbc5b88c7d1db2109421186a70d1e004c8b89204993f32643264c7d846a128412a8609108e0d545b885e70bca1b242c183ef0cae1984341869b1a92004c8b8859521f52dc642385e52102179c12a860906aa1b2411a85b9094216541f7851b0b5a14845b88c7d0d1e1a448ae841f1da6013c64c801700261e1c3a7867f1c62087464f812f19523b9c5a2894f13ce39744be4ee7929626344ec8ee7126132a664c82ff1a7a26344e48b8113b131f6364884716e208d47a986090bce179412a85850b060fbc6548e2d0816004c8b68c7c9953386417f8279060e1e1488a8ca908161a9c7868ceb909a006c428886510a932a61f78c7d9932437a5b8c2351ea6095430483550b0a1a0c8e28413019e09e418388a7003622bc8858854908f1b2430482350b7212844238c7d195e2dc42118ed9084a1a3c658905920f52dc663e8caf046a12844238de30d9218247a98b7100320f946548ceb1f564152675cc7d046a3d4c5b8840b0c1232a4348804f07ca148428d86c90b7227e450b802d0e1609ac2f881a3033204bc85589ef13a6265c55f893a995331f411a8f53108e1b242dc83ef196232a490d4b71846a161412a8b70995308d42c189f90da609ac0674c7d908e1b2430482350b0616e425083ef18fa16941f28dab084a45c4347921a908f1b2430482350b0616e425086570d061a6c4238cb1195e1b3c654907b083932a611a858504aa104c7a98b71819e09e470c83071951211e304869b0d06195c36482350b0616e42d285cf2352211a364c609046a16142c184a104aa0fbc34a86a10d461a245c28de31da6109402780170032146c2d685211ea6169480190690bc640d4675878722e21b2418481091c622dc2364c26305fe0db481c83731ff62be4364894f03f23aa2801c7b1200541a611a86090d2a128435084250b4a3d4c35186890b0a09541f790691fd6386417f9001a00232f2834c2350c121a5425086a1084a16947a986a3170a1a244fc8a170e1609ac7f6d0ab238d3f2e4b789411176263a5bec2c1057a19fa420c5e50bce3d840094609a0ee3f2c5be82350b0a16e4250825507de427c2db817b1fda21042f0906721920f941f0840d13e218241b682bd058219fc84e4feda13e44642ef90690bc22df48338235094241dc2db817b0b0a16e412a91310bc20db415a82c11fd9446611a90770b2a432e1f790f6a13f0fbc11a85950b9a43dc83bcfcb16fa0fbc20990c91f9608d483b8b7d08263d4c1f283e104aa0fbc8998c1d0e820b7484f828f059208746158980a13f0b742a1867f057a0a7c0f689e9167e276a83bcb7d08263f2c1f790c904aa08d42c28f531c320bfc5be84131f960fbc838868d0a8541c64f4896b13b6254c814c6df1c293f2e5be82350b060f948b8802d0026179c8a24b7d846a095406784a116fa108c728d1c5060e470a5bec5851ea62bb613c91fd1c3109e6182826706e108d611a83e304f2162a44cc153203e2df40338898882315cc76244098ad6186213ccaed046a0f8c1f280610812005c12a83ef082209e42f285e700263f2c81486a71ca140a68d18cbf00d217842f385e507de10948a185730f121e3c02687a91ec22d3415d86ad20ee095a7e5d1a3027217842068683238a0bac78b8f5f873a427a13cc41115da08d41f183e500c2102412a82788d9703ac46d42799ebe41c41f183ef04f240a40428fca84f341c41f18019002e1a7434187510b2232fc033827905d21b2a7afc3e3002e104c2058f5f082615ac3d050718b7236ac7d5907aa0cf177c2f18012a09f178c7f3c55920693eae26787569ebf0fbc2c88d9f22761e8465f8b7d1f561e3c03390cb197a326c8a84dab8b9e174c0094411a09e08d41f185910292367c57685b907ca0184204825507de38c47af85e50bc2004c88c84111b561a9c3488c191932419c3268fe7236136ae20883e507de36ac728c68f240936ae64c86ad009e3d843c4878b0f0e3b1c17582ff20e234f47e3899e88230fbc330840d0d061a7420891c5009e01b4175835d06ce0a7c15d87a90f121e2c76390a11b56439427f8e510f0544661f283e107de104c205840f193201b47ac869121bf3064326902a9ebf413c11a83e30b22052457685b907ca018420490df1ebe44642dc83ef230e40a63479028a30f2b3c82d5119881a445e3418acf217d437e2dc83e31b3e004c267907aa19b480c4e650cb8d223f8283dc3e507c200641f79055243242fc34d8cbca0cf279c5a289d8a09f08d41f18d9f0b9e004c1f2806104aa10241aa859102922bb42dc8f5f209d211e90c8846a09f0d542e685b907de413c2dc9061959e32f269ecd3d168a259a814ccbd1f9e40a47fd84571e85413e2068683207b2b3c4234f5f87ca0f841f784130816103c0368f590d22486a7acc2630d5a1e1c1ae9119053e0ade15d82b69a7b2d1469e894e997726444a789671346075449a4aed846a0f8c1f2806115da102435086890d2a16e400b8cbb084a01a465f91a31eb2414a65dc255046a) (ReplayFast.packedGroup 6 0xf8c2c981711a46054c0c98a77083a27e4301870b08da169487f446da09a1094646846d0f72187a32bc3b121e910762508de307c6164c0b88d23002e054c53b841d0b4a108e35489f0883b0fbc212868b21910e567288191046a1284098860907de0e5476c84250d1632342d4806d222a43220c8c609046a095432b81911ea6104c067841d0b0e3f541358aec883b08d40c881310826033c32b8f530d0218242c9911502a241e48e2419182621a143048235094216541f790b3083a005c1f0859302e216dc0c88d2302a629dc87b41918b26053c87b85490ac22fda0b7cbe713b904c6098816f0c1209540c8842306aa3232211ce53026208d4250816f084a064435388470846005c76c83950c120fbc64685930b52054c04391a91c5a32f2729c131046a12840b78191108e108c8268ed9072a378c304825507de32342c985a9029e01b488a875109a2004c13187511932306465e8c071f9e19b410e82c9059619343b089d8832304c40b782350942108c00b842508da41341ca860907de32342c985a90322394c0a981930c3e1ed463d4e5384aa08d4250813102de108c3048c8d1bc606442d4806d072a164c76c83ef029e445486490610f6a004c3a087ac832308d4250813102de108c3048c8d0b520e542c98017084a11b48268ed907de06440a980870326187c7298ca72351394e7e18cbc95770e1c4b54191846a1284098816f1db20e543048c8d0b5201b488a8ff882df2aec0c8816f07c604c43048235094209547298355223d394e11a84a10c1204c40c8816f07c62aec423869d002e195c2c9817102a6021c8d491c71c5b301c85b4ddd82e2164a6edc5bb146933ae027919e957706440b783e107c604c430482350b2a2aec79690ca98e325144d889b3044e402a55dc19102de44b44fc870b05b746944f841918262182411a84a104aa064416d869b06aa42cc88f43e5933a13844c242db83220f9432b81310c1208d425082551576118c235840d0d3e43f488e82db0b6e05246b38eef0f5d0b6e75985a900da44542c382791c320c1c16d4abb832204c430482350942165412a83ef216610741f0859302e216dc87b884f952e183c869419187ca195c0988609046a12840c8869d0d3642cc2c9817100da44541ad46b18c16409a2e4ceb705fe39821add20f213106463048235094209540c8806d029205ec6b3836b060a0c1c2c9908b090a120c13882db80fe1f920c8c255046a195c1f28191081a0d6c8ca4191826208d42ca83ef21ee095411a86090262128403385b7216610741f28657222a3f540a783e10bea14bc3588191180e27c20c8c75113e22b3c3cc8f430322004c13182db214a0b220c8cdc10f32064425484d109a61d8c3af85c91bb61b7442788d50fa50f9630482550d2a0074098823509421a5c8598609083a164c0b885b700da0f8400c869904aa08e41f2870b10bf2b6c4f8444f844e250a1f2c593029e0f942278c710025146e8058671085e2642227c4ed15750f963bc82dd1ca504c6304823504aa146c2d685211ea63dd422787ab003a1ebc3c5870b10be33ac716801707c60f9420585930f0e1ab409c8d2302a60bac043808503261d540988a17009a0964147828b051a0ca412b821d1bba2c9c4b2902f12f537764b1902f12f133ae7ba8609046a128442f8de31c06113c12a87af0e1600747a9852107de1ffc7eb846b08161a9c67585871fc230647fa8ddc9fc3053c0a88eb3223a30348a48d9b10c2356c648886510a133ae13c8e191e1a0c1c6754fd787de372c7698593181a326460c864d131a26bc56289d490bf182422782551eea1ebc38582350a361a7434d8413238a46ec0678305060e22bc42d8855109a198621791e489fb082c192444f9eea182411a84a1089e378c7018feb0b5a0fbc27e80cf002e0f8c1f2840b0b26054c04391a918323b3c5da841689fb3dd430482350942113c6f18e030b4a3fac7a9852104aa0fbc3ff84fd1fc232f43538fe3243113f67a9904f04d6285a227cf75046a16947f58f530a36182425082550cae198434e869b082613f4067835b0ea23f540a88587029e400c227900109a202041829033043a3f5c84c885f180e3f6c50c91e6a007484c2a550018ea2113c2688f83002221847bc8c0710b62b1c4424feb9eea182411a84a10d2a378c70186a10d4616947a9852104aa0fbc8018feb20021ffe64582ff051a1ffa801cf750d2a1a846e586090b2604e411a84a11bc6380c3518ed3170a16947a9852113f2285c88a870b04b20a3c1469069064e0bac1a8c3512156400a1a8d0ab06a2260a834d0ab211d418639f87ad0eea13427bace51046a182412a90610b4a3dd2830c2551ca2182400e422f845e459a827cf5306b61e143238e1902a244da1add11504d6161c24182791c320d6c1b64e51846a146c30484a1209e39446f185488a9700fc01d854aa09f08d42d290359ad6433a801c37713053f562c982791c320c1c8454e51882639440674aed9ea61b542c38aec99531a0c3478424908f1a5435084248d930a3c36a46098c1208d42c185b909421b2442385e10bbe32a47ea869b0d4e1a3c76c91a91f573b9c5678faa9fab32a442385df0bc2173430486c9046a160c2dc84a1084a195c34191a9222d3eae4f2895517f627aa773c95113c2089c7ea4ca9908e17842e682350b0a)))) (q (q (ReplayFast.packedGroup 6 0x254c1a7912f083a400c865806b08fe13bc5ce87bb0569400e1cd879a89e727ec27281b10bf9107627990df1d6e432c20e85d30b9e441c80182710c8e191460088a4869f033c2dc90ff08fe13bc86f8d6b1f86164c09c8c2313020e841bb8a050e161b4c12c834e9847241c61150ff8b7236a44d380cf0c4a442c4e88d6b0b82170c7e190c321fe445e8658bed1232237444d870b0e5627ec3ee815700da16dc6ac91f8a21716e420e90ff9176260220eceb705fe43fc5168ee10b162294241864704e6322420e836ea1ff3acc1358a1718020dbc4528587120d43f67a987ec9f8719142428fc2a1f73d4c83b80e7203943a683b806ca1931bd423f84ef082a16ac2534fef8122024c1e849f98b723adc17f8fef1dc228b43f688071ab227e48644fef9ea609ac7f786d29b37003c6cd4fef8b0e0dba15acfef0ef60ad436950cb9d6e0bfc1b583690292432a86fc6f5019e3b9286cd0c30fb9231e32288c6844b08943958b26a1a3024c0478227048d432e135806ca19309ac6ac8a17115d3b9637a847f0b4e129a716c037006a19ba5c4c47f094d0b461688ee4886b15a471643c987de2e240984221851a0f22002c005044210d433750c388061bbc32644b5896a39b285bc193215b05ac0e04ea78b4a3a9a649c3f3192542ae4f389cd1a2e1d7a852c2f520362cac0c480a91465427e502897ea137174c2c6485f90be27c2843c639090a3f8c77090758b2605c46f7485f93c641d44f6871510be469275ac57113e9197e32f86f91d694206317866a8a13001c284507b8aa6119c2a65075a0ea27c242acbe310a941de0738fd4a0eb217c34c898107624342834c37d05de0d2a715c6311c55418632e81309ddf04e48564c7398e60dba42fceef13c627b44f8871510bd3fe62dc87ec9673301c3cc43b98c5a1c343cb87830a02140c59c84af0f320ee45194eef9dde1bcc7fc504f874e27c2800cf530b191a5e00e86970c461a642f089e312a626548cd89b68fcb1a643f2839b200140ce1dd800f204d40064f189531fd625aa3f2c01d0bca179c31d87850fca054470c836b073201a40bd8bf789123b523f2c63d0c7646b2274c9850b32262a109d0c31459067e5de80cf0cc613a434c819f042509ee13d8370833f1a6445f8eef05260a641038c0104720d7c813801d033e1e7c1648c1c86bf2fdc503419f917e300411a801d033e0d7c61287e49fd7089c74d4a898bca3bda274ceef019e198c2748bbd0d322a24109c08d04252a2634c88bf0532081c7f58c010f460eec1de88a50f0e004c1b184810b2513a60678663177a1a6477788bf1512084c7a98eb309d12a2634c88bf1dde0a4c14c820720022a247f58c01204f0eec1de87e489d33204182836f06d205241dd903100da0b8c39f84e90ef5400634c88bf1dde0a4c14c820715da30047f583bb077a2294009873f09021dec25f88f29fd708d42c2801c9eb31e6c7ef81d321b13d1e18283710592053c0084c01860e3002777c0cf1eb23d1c31c90011dde00b47f590039f7a069488350018c720c1448382731fc211fc24186d1040e01b43ac81491f7a1082777cfe31dde22927f5c02d235212142c4858308fe108491192269ddf0c1c0a88fcf145a164c8878fbd08fe120c0368eef001d3f8e24283ed0d9e13348d44fe1920e09cc0f584830da20b143ac4f479e8e27c27eacf530a551aa617f81510d5228b27e1c43d07d93d1e7ac8fc31a921e146038f4717da3f3a7e1cf591a923f0c34f8f59019e1e1c18283070cc608344528fd51faf16342c5814908f601b27eaceb321393f3e0a88a2d1c320dac2c98f531d6605ec24c85b684f7052413d4fc39eb243f27bacf5319bb14ac66e85229eb33fe431c8c891ca21a640678f59220e053c0d28421177a06943318235917e08d41094f599ff21a640678bbf1eb13bbe0d08eee9eb318e47288c89220e198c0a78639117e285c36a8f5908fe1fb445f8f59042601b4182817b06dd3d6614c820723fa0dba777c179017d3b6675987ec99131cdc6444eb38b4e426a729c8eb0aa52176009800910b9394624187350d9d38b62d285229bf7148c29580e50afd338617f801502a228b406f86a90b5608446454c0d9c323d4a5fbc48101052f9e240801295db01ac6fd49f98b7a229a3ffc191007e154a3dccc0313d11aa62c984991d6e1826549836f057e09da301c7c9102d0d462a48561021109ee14c839884ab164c0a8826704c600fc2218394846b0a641b641918c7618f401d40cf846a128409880cf0d061a3c20f8019002e18246548f530b5a1a447698dcb0d1209541f785930f0e04e4175819102a602141a88c530f5e09ec38582e7193243a430181ed053e0dcc670862723062762301d18520e90d4609880cf0d1e08d42508ca90b5a1a0c6e586090b26064420f801702a602140438ed30f0e0bac09c80191bc6380c2d2860313f2285c385825906a1180e344846d8eae41520c8c131019e08d42508ca90d061a3c7698dcb0c12164c20f80190b4a3d4c2908de30d221a2412a83ef181a3d643ff8c9920aa0e543a68cbd1a7a421a067c255026218240c88c53003a451c12a81310c12064462987af229a1d3433d8f0b046a16541f7846d019e3cb420990f688db12845e48593083b053c3f243958026053c2c941918262182411a84a10322378c1ca80cf002e) (q (ReplayFast.packedGroup 6 0x1ddc8d2826504950716770858d171246120bed0c901024694036814701ba14940be8571038946961328f6ca33f179c2f28f530b0645b48835185a27a460e80f852aa2e7459c2f284f49e3701a40358f1aa2cf1ccc3d340618c8a1214030515d8f0e302e0a88c0b1801454632386d12293079c3c351478da21e141b8514597fa007283bc06720ed43ee87d806ca2870ce409b8251065144be2f087a69e373c6c0364eff8bce3bfa896c3bd2062004c00788aa9eaf040c01d4f1b88fe3c6a593c7a31eae164a152c719164e0a943b0511f819214ea88ed13b0a5544663128a5d0a76193288bc26b1801442e0a88082a1eb354429d50e9890a020286fc299052a095a846c0e31bc13ff627c84709f3b230c87e425382a20c1c1294f919b0a3d4a416cd2901ca3ad44168f529eff115c4e7485f80b61fb209ec13d10be4142622cc4521f13dbe7b78fb5064d3c1622b89a49dcb115c4da4ea5814e03526c6c77b1b1a1b4a6fec721146934a62b88ec4905b361409844f38fb634a47ce87c0850f1bd477241db842a077c0ed8a10800b18943ed87dd050e20b43e0883f09e616fc002426784ce08147b6413d827a27c2698c30506dd340e15f836a99a30bbc3c14cc5819e129a5f7c5a513b6278c312858b08e61ae25e7c26306d1195e0098dfc868b2dec47b431592ee0bbc4b042e1930e16f44c542df989a264209ec13d1d490ad604a808f11fa10bc22f426f83e603ba126cb350efa20c2100c4f121bd04f609e8ffc82d7100457c413d90be276c4f186250b720ad409e816b12d608044c082ef049a3d4c8008ee10b1604e423f848300da050c0a39107114a1cdc16f826f24420e6c560424d930225ac42f89db13c6189415a86a5132a16e437b8f05166a27442e185c104fa1ad44f1891911ba226c12682ef06fa0ec45028c3720d21cac0ad80770626206c1f8425381b23e42100c96b0b721a9487e86f705c2033c4fc820106e60a64176904f16161e0c299830f1d3626dc060821d166e0d120b5c13d0b720ad4352885f02d63d4c770858b222611fc874416b856a16e409e816b1302217c4ed89e30c4a1a944ca891911ba226c13e86f705c23c1406789d11ad617042e18f9512722cd412681b50cae167c300870b09a6217c846424d8fb6340c3f3872b21e905ae12990fc827b217c4ed89e30c4a0ad43528995134e1004126813d12d605ac378864c82d7226c46e891913020bbc3128783166a297c281850103e61f243ef85a301a22fba09ec24d1302269c15a86a5132a217c4ed89e31232237444d85b9047e0c2c0e589d102d60ad411f885f1136237448c89e313b61a944ca89a7049a260418581cb13a216e418a8f5d0279072e20086252186166461686f114be072c288413d819e3acc09e4315849a0c521bfc70b14090c5613e830b13020ad4352899510be276c4d3840113c6189448c88dd113608fc59a8a5f039614443c185a305f63dfa0e5ccc50a02072c0e68b270f2a12ec1bf818b1a6109364d382b50d4a265442f89db13c6246446e889b0b7209344b58bcf13a20c540b5c76f0ee21bdc0b58c6c862b0c5476c4bcf880218948618599185a1bc4668431593f225ac15a86a5132a217c4ed840113c6189448c88dd113609f41708201062a2cd4668431593f216542cc8a2d147a27444528d591e2a1da43b5814f0c3a065c70c424d934e0ad4352899510be276c4f18bcf056a1a944ca885f13b6269c4f18625218630b4378824c84a71bdc18a420184d6300410088a4827b094c036813d22e62292126c5b913f209344e885c10b86445c23f8c239846164a87fc38f04160bfc19050039fae22127e7c083091105ae759861d02d61632698c7810a0633140e581cd164e1e54395835306961f840ae8d309efb3d4c800858b08fe1d4c295413d827a3c563238e511e2a00427aec0190c8a3df278ac7371a3d2d96322848507da2d946694f0580d616945398ee11eba407c7914201840209a414f4ef38c8a12144614ee588fe241a672c47f02f201b2639c8ab0b32229a5cec3071f9e3bcc0074a1189ca11fc36a49f98c8a12147288c8907291ee678a806c89cb0bfc782806c849b033c126825389e23b92126c4e5049a094c75c4315871e0b8418a44e585fe432c75b831500da3acc0a4836f057e3bfc1e2431584d6082c14f42b5a326254c3dc82b50db2254c42f89db13c61abc3ae86f718da1bd418a90fb171e25aa18ac85f0d5e278c4ed895313f2055c312891911ba226c22a89a7062a27442cc90c31b521f7441f8225156a139218ac85f13c6276c4a981491d663b642e68a1112d607e46d48abb0629284617f8eb718e527e60a481570c4a246446e889b0b7240044d38ed913a217042e190c31b521f7411289fa900f20fc27942b592a60ad43dcc7b913c50d3e1768782856b0ad41a7455782a20c1c7e78a8306e2178c138800e8a97191c1828ce489cb27ec27280290bf90d3e42f834e862b269c312891911ba226c4db84ff218618947548aab0f060c541fd82f3142110761838fce869f254c4ed896b03f22aec5cb42b590be033c4ed89e312a61abc15a834f1302107465b44ef8e5210cc335441d886a16e46b585571f86201c87c85291ea6037c2a5864704d208146ac81eb0e6e08ea1a7d0c921960e6c3cd90c9086a27e43858b82856b217c4ed89e30d5e) (ReplayFast.packedGroup 6 0x22424188c30dae452413a4b658c5a3302588c5ad1ea637bc6a3828d0da1230e24188c2944f1eac16391b120f629247978008851f287414783968fcb3b1c37ec197034204d234bc00f00223904428452588fe289a141d01f0a49067e252858a800b001434b819f027a001434b82831622001409e869715120a0e3f2876f05061bf234bc98113c6001434c8fcc833f04f42f385e5033e04f46129106833f04f43b787a30d2e067a588cb11033e1d9c3d34b118fca04f431d863d184a1bfc88347e5827a1dbc0cf863b0c7a1a5c37f90328dfb1bf409e876f0f6a067c31d863d0fca480c04146ff877a107403f46fd827a1bf4588819f0fca1a5c5b28ce1204d1bf637f86fd029240025b2c13d162218ec31e87e519c2020a588c6390e661bcc368826b21f9203631c8e50901718e439986f31e3645cc7cf47778326407a3b4c2111ea637ea383c47900d91a9624c85928a6b35ec49e424b9342113c58841318b1a14ac0ce901e815718e47de809f8da2239c3314005827a027c0028c1d0ed227a41dd82a10bc226dc2e885b913c6276c12582ff015614d409884a30e0e3adc5e740ab93a226dc31289191136269c27f859916de2db429c85fb0f06265405581830d4a27f459f81f112a5092e4ed89e90dbe278c4b585431c2a092c4a947698ed21dbc612476984e21d041dd8c89228a1b4a357c3071819001609e8005003914d64f489d1013e276c29a82ed12d61da435744f389e614aa29ac9e90a6a276a357c52b1bf63ad4279c0c109e514d64f186250a6a10cc390866a8a6b278c312891911361abc3c183a50a0a141c5198534800b04f404f83bb077a441c0028a88838b120c0e28ddd14111da64db85a51ea627441c78b3f03da0c9c06080e509e721c449c426789063e72002c13d013e0eec1de91070e7e12a41cd89e313b6189448c88dd11361d743b787b513a2099c4d38599050627a436f8c2d132a1a948618b3f15f2254c0fb83fb044e2e3c7d28335065e25ac0559207000a058c4db42678ede033c09e8775013e0eec1de91070736276c4f1828313d213cc4db876905d60bb44b590770f0e1ddc32482671ea601b423c858a84cf0e3c133477787d60fa4602476987760ef488384a907361abe312891911ba226c3c1850517bd13ce25489e31e06265427985ab167e2be40f683f50ed225ac17686ae8ed3322c7ca91fc8d5f246444d896b15762c2c74d83cd061e02840c18a3289e728b42c588eb1cc90a0e24189f918450a0628385bf146507166368e50813f26044f189db0c4a04f404f87b5236626dc0e291ad134d09862ca858c838b04f404f87b50ba2276c2d28a731d4e459c2c589e91b961b7c5f7870b0f5a06748c1409f9302278c4ed8625027a027c4d381c5221a07420e2c9a70c4a26043b481c5188607468d689b6838b269c4c0837713a2246446e889b073605f44ca86a51f9905f631285992186100452f8c2d0a22146437887810a020d341a5815b039a13ca04fc98113c6276c312813d013e2be40be910d136e071413087ad0e162b143368995044e1a944a941c5930222ec4a981c50b72092a0bec09f13b6260459f8af913c6189409e876902fa310c0e882618b723f34125c9b71232226c3528995085e2b1c1fa8aad1bfa14fa0e8c769188626dc0f6898106ee237444d839d05ea22ec3c1834d06961414283813904b20a0412e87cf20023db44068393061607f20bec09f13b6260457c83ef13a2278c09e839b0f4605f40e286af12a628a44b58eb51b8507164db839b167e0fbc4c083770d4a26542178ac707fe0fd455687230e4207142c68dfb1ddd07161cd898106ee246446e889b1ea609f417a90a5069a3bf44058f4c82fb04f43d1839b1712260204fc981027a27a4399809f22ce1ea409e8c1d0bca16e488689b70e6627444ed89e31232237444d82b9057e22ec4a986a5132a36342178af71b161b646368d1d155a141c0ab82290f82339c52e82830fb5027e09e89e90e66278c4ed86250ede033c04f85e70bc21e8c60e8f15038a1abc864817d20ee43ec5b2916d0102160c3e1417d8ede179c78a80cf0726085c8cf806102f907164db87770ede1a944ca842f155a087416482651ea63d74125409f827a27a45e989d113d21dbc09e89db2422033c3ba87331302278c0e28fcd13d219447a98d59114a26dc06786250d4a26542178be1155a0ac404f820b0606037c47f857f0a51027e4c0896b05de0e6c4f488dd11363d4c32890f304fa356445281d1013e1e0c13085050c054846067813d0e662604621839b17132e244b58f951b87368449c4b899ada0bbc49c855b1b85092e3ba876f019e2e243528dfb0726092a906c90d056a23d2905c0ff13f9470e008801310a144362f0910d238547e68fc898c981b161460652098b7e3542903ca2f188641ec1dd8009087e159400a9203945a469657686a89ccb46947328548a3fb1474794510da25e41ec544801d0e8244328fcc9d5133e2dbc4d751f7930a261c4ac91e789fe33428f2c9a113322f844c251c5802e00641f58be896a73edc0098b52a38717848978a89003a1d048d8885ca367174454b912f23623efc54487410aba21728d8c5e1034206748d28592a35b13fc5904871837221c28d2d07b1ca546161dd854b010137266e49183a3061632125c081049601b406e852a8497))) (q (q (ReplayFast.packedGroup 6 0x1c34a86a31c2f477c4bd4397800e1a543bb89d50d42263c4d0840102d62b544f286a3129a25ec02783970f6e43dc4d883b11c2e0cf42bb8b670b2a163430d8fad037a407c0994e1792f60bd474443978eee05ac00386a30d2a1a841cb89a1000e1a844c789cb0d2a2754200806513611dde003816b15aa1ddc4c186a31c2d0e5e68e878f072d1dde0b5800715aa1a843bb840921921a8c34a86a11d0e25cc754cad112ed3a1e02780011bd63a1c4d68da512553a1e1d888bb1c0b2d0c4904deb81ca0cf42b98e868eef001c350877721ee1a543518e05111623344c68909133e25e44a589af09fe3aa44b182ef06fa1e0c418830f1a9e18bc6f54ea98d2a267c4d784ff0d42263421787b7162637a44984e05800e1a843bb90f70d2a1a8c879910512e225bc4ab8e0508020e1c75451058d4644141bb8625226a451627f91439d761e0a89ac94512ba0bbc5bf5105928628a44ad50f3800e1ddc31286a121ee1a8c8798973127e466c4b750f3800e1a8c3bb86a121ee3f2c8e687b7085e450c6f488bb162624826f4c57715ad29b619081ed14bd07660ec803c8eef001c350877714da43cc31286a3226a44146f4514389fe46fa89ac2e1196d44161bb83a1155221fc47e88c102fa2662879c97312e225bc8a289769bd325248cd89ac993737a44a24a6d800e1a540b58ad50d461a8468e878f0ace0e5c000887311e222d44b789571c0a37cc4924397995a326c47585930b1605c45768c6d072e08545368f1c9a3b43cc2a64c9b995a32342a990b9118e20ec2c6917908fe2bb42db817b19351dde00386950d4608364a588bb12f105ae00386a30d2a1a8468e816b0f121dbc3db80cf041a25ec4a689d5139627944ef898f14522be44b28401134236944fa893282d7347400386950d461ddc0b5820d12f625344ea89cb13ca44442ac91dd15ae3694499420d82d6347400386950d461a8410690c91372265c2178cb2a193295c8648e02841b001c351877702d6083489a80070d421ddc34a86a302d6306410682df0e3e281488242df85c20b7a882cac512e5083670184271226412a0b5c0070d2a1a840b5820c985f263c36f8acb88022d120b5c777000e1a5468e86a120a6450c60c8acb1c5a459c0b58991236e074a0b5c16b12fa244461789cd220a05f28b3c9d72246074a6e7c3b11b9d45264d78fc516dd45162de8b6ea28725c44d48d9d1409447e8df8970a1f710047fa5033802e04223bbcd1d000e1a8c34a86a121ee10243bb8987136626640b589ae8eef40cc10644098b4a29cc2b584090eee149a87bc55f153643ce2a490c991d620ea819c52f183246e48198ac520eb25046018990a0673cac38f9017885e2ca44a7500598322b12780cf0112d93cae4c8871f132d3bbe7fb89dc9b3b268c38f89a89a3b001c35186950d421ec43d5910d15121e9c38587410ece033c68e81310b5616b45a9819d0b2611cc7778d9d18e13bbe4ea8a4b13bd367660c8bce9a3b001c3d887a7221a1a543858c190d461a8468e8bcf041b306410689de9a3b1c2c6384bcf958a3f2a063c2f50c4a13fc326840307f619ac3368c4f086608ac51a80c713f5218e3d38d9d0f5508364ea89a110c6263a003c13d000a001c10689ed13d2464c34f8995179e27b44f486dd13c61c34316909d1a3a1e9c54b8d9d99122ec268ec6b908e6467441d8d1c979f405c4f1483b8b163cac2c9420d800e418409e883b0e921d2c883820d1dc216342c5814d028611fc452806d040e351a106c13d000e418441d87490e96441c5e7870b13c63bbc8c989b713020ddc31c869f041a265437c847f158a164c36a877f1b393bbe0038005027a46c43d587bf109e183c54d819b2326164c34f88ea979f2f3c8c9483b930241d4003906123262f3c31c800513c6149441d820d934e26dc27f8595130218e446e889b0d3e265487b842f07e614f429c8b5b031e0304560896b041e08343318eb300da2c4c02d857b02ea450c49c4ac1814213fc17780d10f0618c43e48803027e3d7a41dc639027a1e9c77787bf1d661bec4619161220d203e289839f81a2447a003c005130227b4355823f2066001a09dc83b101e07f202cd0131885001e4ed89e90db6278c38686251232237444d8c3d0a8640147e682d504ba2a443af8b65091e0f642558e6d1076203c02c87d3000e07f41cf813b05e62b0283ac58d02723d7e17a8f5ea067001463d89db13c627b454889810d6a18941bb8fcd11ba226c17a839d069a0d2c3c181cd07e20f6c0578602a04f354c4db4fcd859e1c6461e4f9f92f625fc4be870d1f3b41144bf4f7d929a253c3168943128a479c49e4f4d89921222797c06909113c6e4d98a2b12693c564e681b912692fa600c863b17d13c3e4d8870d136921c64bb897310e2249277ec9711fe6144a777d1b11885399604380170902054c2c94107a0f6399408380089ccb3f0c01d907a9ca3449c1df4e41a07612226fec4cd09920fb40414ddd810e02143aa4dc3853a0c9a660cdef0d8216a46604ce18df633826bdc8c31d66162a68ec60f153531e63a48c7899c33acc787858a9983050c2c74c89899a3cba611c43d0ac92ffe05c8bff0b2612642c64c059dc22fbe5768bd2875b0eb45c44bd3890a3b8483a8f5c979f3df4106c20d1a8d2e2631786310f8a27f440c8538813f18e404f42758c72) (ReplayFast.packedGroup 6 0x41dc174823f061616ac7a9827d09661e244fa804d07b2105c1ea8e6508a235043c282eb07da11cc72089d9131a26bc64289d69c8330643c190d5004a3c5c7168a5d06ee0e747af834b015e073477c4d4187b21e1c8aa83eb21be164c11e808502a5105e03f808301022d4a1ecc301193a1e1c0f290de807b001c656833b01160ba4353816b20ee13f41ec807f0106020400d803d10b6229c01c91830d2e13847a9875f21be1c2c8aa87af0f0a440216fc00702de1a9c063816b07721c0406781152192306420b8d41180e0b7c5628ee49a8327bc4cb89b910c62b121dcc00706761a9c0b583b90a43372c88980cf0b16103c38485211b090ee600386a721920cec0b5907707b20ee427ec7c30606037c27e8f5287b3231c732845082df031c285800702d61ab422a816f1c821c04067811507b112ce76787aa87b3326460c90af1f3e41248c5820d176a2e645b2870d1a820f6425988fb106611d2720ccad1c820fbc067841508161b64384829d05362e5467788509c8332b42b781151d6a148c294804b0b56037c6028651118e1ebc213870b155e0832602c03f01063ff20b7c0c702d609d40b74b47a2be27720b7cfb902de301c22b909e90c7301c38689ea84eb05ac3568275019e10542058709053a0a6c5ca83b9995a44da13ac16b000e1ab42b7852901be04546569137194a0c5c81f41158b4a15ac29140c7822a001c063869b02d609d443191670771218e0038d1d0f12218a1dcc0070d3a1a6c0b58b470f160ee25a3c0070d3605ac34e87a70e162d1c872851b044e3a2c330cc85129d09d608a8007018e1a6c830863904ea43dc1aa87b30f4e1d2c3a48451118e440213ac0c70c720454003869b04ea347460287870ace3e6c8768af114d509d608a80c701561c2c003869d0d36447c13a89730cbf24fc330896e84eb468413a88bb128102ae00387a70f1602aa13ad20d1c6e10bc27f8b6f179e16ec3178a8b0a7a28d433840ab8c72001c34d90610f5e09d405584510cbe231c1818301192702048804c03a31625fa1dcc04f0772300c38686dd19262dac4a04c938dba30cc8ac4c039322268c4d990cd139a13fc2178d1716b614f430080c101e606a40968f14877325fc4da89e7112e24544d2900712a2264c7e889cf0c5a1e0c0328af714ce19bc17e8c92822b300c08a8007018e1a7434d816b2132301c1dc8541084e427c5cc8c45a09225f21dccc07213e311443b88f5130a25bc4c886dd05ea0ee2622cc07213e311484a8c97980e2812622ca0512f9300e08a8007018e1a7434d816b237241d475f8c07168e31c46429048968f279c3168b46822b001c063869b20c205ac08a84e78c72347484390ed0f0e159c7cd8af10aa50456003816b018e1a6c830809f1bde04541e386b1000e1a6c830809f1bde0f1c2738715180628144b74c038d360f1c69686cd92e63fcc85143c7867a15dc07081bf1f510456063816b000e1a748e381150e2a34b41e3409f8c72198c7f1821104123c74241809f17c6020204fc759013d04564bf89b515ba273a063c0c705d205ac3bb811513b2277438a82e9140a2772174c00702d60ba435386c79a3a1e243d588630f4e46c45e582c710b90ba6003816b0d5a158c83d8549188a20ec21f843d16f21e1c3c582e90c8e390464b42e9a2f2236a149d0bf08ae3c140c6cc2d1325045600381150d4e08fc0b58777018e43dc0c684570fd226a40e5c401132d063618589ef112e236448a89a51326273c1d881cb0f350456063816b020e3ee422b89e713de300c4a841078d5a001c2b18549087a10fc622907b1fe232b43c3883b020e08e48bc86c70d9a0f0416482e905260a5419340c7822a05ac06391730eee063489089dca2e7001c8b3c3550f663b3e3d3901317610636063816b000e06343538a0b08ae3b3a505c9a9132e100465e418d82d61ddc06391671f71031e08a8007018e267c4bc89af09fe063445d894b0d4e0cec4c68a59085e2c4c498418d82d605fe4ec89dd0e2a457a063c115000e05ac8b986a7067606341aa87b314b21e9c385874b077e05fc27391e5018e25cc5f0896e818f1b945f98877117223d44c380c705aa30f2273c9b5200e3f445898936831b001c8b986a70c4a04542fa816b236e26d44f788d9122a269480389931fa210046c3864d1b8e2f840c686ef09ce1cac50551b788ae26a45f98996a367169c2c55173822a05ac00386ad0aea45cc1aa87b30f4e1c2c3a583bf032e187c26986251b762d1a8cfcb6b128545ce0b591730eef1ddc4c15173a38e459e22b918aa2b325245208b6aa26b26d44d28aeb139d2d1e5a08950822b05ac0038b470d4e04544b8896f12f210048e04115867644d44c689d9133e27247dd89af085e13fc270851308be14f430080c1008203cc08a81a9025a24c28a4c00f238544d619d8625222246b46205111936a261c5f98998a20b264c33c8c08988326744d2898509c21b942178a9108be2ab459e81ed008231025a3c16b168e21cc478897f12e624fc4b88ff3116a25e46c8897705ae2a44879c1f10c4a2ed46a983fb05f20a943e28a67160e27ea5a3d1cf237e38dc31291ac8eef45644bf4409881226348a4899e88131e4c7728f0508ae264c7ed8b6e872f27644eb89c9168e26ba0b5c0070d4205ac56a877713ca0e5c2048e87a19244421cbc777072e)) (q (ReplayFast.packedGroup 6 0x1c020869b02de1b1c0638ebb20c2061c34e86390f0e3a042bc87890ae61eac1cd8509220515e629185291ea602dc6a38207061114260988f5313ee351a1fec6c7000e0ff428485790cbf250433089448af30df417780071b6e0e6c5eb87aa8a130df417789b51326279c5eb87a70e162b1a1fec96919ae0ff20c3c16b000e01040b780c7030e1ecc25980070d361b1c1aa87b30f4e0b1c83087490a1225bc78c86cd032e15dc2a845098d3a0d543d987a70a1218e416383bf198227dc3314509a3c6255a235cc47233d0ff649e8bb712cd061e0b5800700821a6c0b786c7018e3aec34e8c031d02061c88f887311e225cc45a893f12de25dc8e090a916e2089c1fe83f316b603240688e9b07462d4440c41878d8e468488f85990fe23f2c5828b8109c218040c388bb193625143c1851315822caa0b7c00700821a6c0b790c902de001c020869b21ee11aa26bc2271e7d11ae0638ebb000e05bc020869d0d3641840b59097211e00047758ba120c618e438a896f12ee347427085670ebe249436c8a31170d05be063800700821a7434d816b238e2e84853871502de0de432f416f92ae34b44b64041818e05ac003816f0082156423586c71d761a9c7f885291d02030402e91e088d7001c0b780c702d611ac353817f204511ae003816f2192010600380410d4e08340b580c7000e0104353816f0ade189475d91e11d020ddc1e48a0c82ff169421a846b1c8629cc0c98dc88083001c0b7817f14d2031c26b8041111623344848979131a258c4d789c9085e0bbc2708fff0a122b143be85790b76374a284cfff12f20bbc48488cd11161c2c38b87af0cda165458585f9015f14cc2bc404189ae001c0b7817f02d61ab428580c70c4a1b9475d804112e621fc460895d0f063d7c548864d07b602bc0f9850880833aec020896f12ae384457ac3870f4e1ebc3c4866d204a28365e885288cdb3c1c6e440419d761b943128a690f060a947508e2d0a0a141c0208be10cd619b46e0895908661f961ce90a480832a443728ea10e161c343d387af0f160e6c020906903e607ec67f4041952207b4372862512c225642708b3d085e117c165866f008230fa26bc00702de05fc53480c702d627644c989cf136a38444b48007136a25fc1ce82ef122a236444b87a70f5e1e2c3c48bc3160624dc0d487e500822ccc26b8bde82ff031c0b5877702de001c534817f1d7618945068457113e24744dc899713a610bc3c18ac5167614142838717146a28cc2df853e94d3169408a8dc91b96367a506c9ef09233f6c65b416f818e05ac003816f09221b1c353907b01e63aec59591e08d8f1b1c0034491818e05bc0b58491000e1a9c10680070d4e478472086e5141a29a43d3870b1ca529a63d98a68941b256c5c78942892305ac35680c71d7605bc003849113b2267c4bc898d12c626bc217837d1732275c50683550f66404c3d3874b077e065c2a8857715332bd44984a0d92c6267c6c2833f1f8d12460b78007018e05ac2488a0d12e625c44b7840123822da45f04a0d8c4a2a641bb86e51d7621ec47c88bd12b626147af864d1c1a0174051815b07ea0ffc5064491936a2694248910516d31c2c5b44e53a39239043728e531cca13fc37286250ec21e0c548866d05de090449e4e8b801e2142248c9b517c2264a1d6c6a71d16222c46689d91212267c4bc894b12c627244d78fbb05de13fc3c18b5b019236dc24883ac9d171a9c8e48e410dca29a4729d177127d29a637286250d4e29a4548864d21860fec73282a51ca539965ab895c9ca7189471684ff0f060c5417e82ef05f624f447687c514ce21f490489fa9c83476c4bf4d859b0a222c466899f12f226344b189c9135e3eec27f842f05de2dbc2df878316b614f4560c62f158136168888c41220a1b9454c8c2d12dd2a663128bf323ed078e0f18863155d078e4f78c07155d05be003816f0d4e078c063816b000e2a646a0c58d0b1623ac85c4ba1a31a27ba0f1c0c702d6001c0f18ba10b4e3aec6a086a721ee36120c6c9a5031a2762505ca0b13b9361660c8783200e182c431845722bd3506063816b000e1ab42ba90bb0a822a6c21f843d091220ea5d0c0c702d6001c14986a720450a4e64c829313b22d1e4c68ba11391078e063816b000e05bc35381e321ee2a665a38cfb0c4a46dc7a18a9899f7276438a89dc968f1ddc5a38a05236e27ba16fc08722c5078e00386a70b2a031c0b58aed05be0f6468e878f03c633ec475855301e63aec595877699f7191c41d85531db613348a541e39a3a159c02683d91eba1e1c0f191371e3a02ec72941e383ce07748a881e30daa132412b82bb0eb12a663bb84fd05de1e0c8038a990c1513f667d896287b3129438442df881226a44ee8997181226e20b7c16b018e471c8c684570419031e00380c702de418427e83d909fa05bc83080c7000e05ac7a982111a8e0b7c3c584b285bf031c7a9816f20c2001c1088d470b561a6c86483d520ee1a740b582df01be105c31d8e650cc6114436c88f308e6300c5b28c44979f2f3c63844fd82d605bc063906120ee001c34d90c9013e1a7408a8ee710c63fb21eac63d19550b7e1088f991b0a198a04fd0611bde027a0b7c0c7000e05ac0b786a706760b7c29083d507b3148c09887890f550f560b580c702de0b7c00386a70676148401e8c9909fa) (ReplayFast.packedGroup 6 0x22ce75088b289770bd4595437b89760dea2fbc0910bed210e610884290f33a8443c48279d42209a30ad01f0c291e863d0852288cb15742324b9d82a22e721efc03707bd30e67508c38980b00e46024ebf80ce3b62754c64b1fe93a1e3c290788c130bfc30442a980260aa273cc6431dad39b60048f769ccb1a6c7d4469780261a5a588c639162107162f281c49237191448d4e578c5a3e92729c5e11e59392e2b6908c9c831d2c8c248638cca218a71ad0e114593846177902e9ba715548a946518ca23b826e4c1a5223536de1808f68941f0a745074d6d894a1c1266ac64719a912d62e68b3a891b123425a4d0f891a39b2682c2ff1e19016e14e805a99ff124c2034cc18122024c1e946c781a2166c5ad45f7836217dc3634c978e2e27ea3cec3a90e561e72115c7230456402a406c6f31019311e4ea8c3f939627844ef8ec9131d09d64d489ef13ba26e44f289d304ea265a617c9d912d224dc73c895080bf017c4ee4c0393a624ec70f8da097e30e6c1984b318a0e2cc25f4c2f51aad2f5e35191be8cd30e9c3c186691d352f1630e90ad0b1d2e8649b8935176e24825c3cb6707e62f7a473c8e70da902be17785f9161616ec0574b69969225c2290c52113392d6680987ae969f2cb44974b49873a2d2204fc58d0b261264244809f17d12d264ce8da112512cee2af854d0a821ecc5bc4b2b86ee0e747af834b0146395a57acb2d126507564b2894d126607544c74add832a0702560c9af145624c2330c97b0cc2272a542d1a112ed29a640f8930946325ec330c81f12650c565188661062a2722330ca310b3219844d7896315f624c419f820c8cc328c43128661067e3aec6a98e648cc31894330914512b919860c28661124928c64b8899f133a256c8e4833f073a35b449449f789fa061449b8bf3124d0c5618a89ad0c4a354a42ac9c913963dfc4e9482d97e21df45f2405d85de017240ccf05133d1b3645d89208cdb19b44b64653853201b2286cad1135103ae05a816d01d50c4e17783770f06194c28683128d8f27f429c466185de1982336ce35127519863c184ff169115f66d089328af325cc75489828a4326a456e899887730ee44b944e79392274c4a48ec313990f1e4bd89e51fbe32da1dccad113050ba61bb817c84eb10bc682420992ca256c4b18c2d12b106360c689e0830f472c4bf417f935e25744a28b61136505ae5a7809e825b2dac49e40ab8f2204b42be409f802e3d342c9405f92da255473c893a80831b6c5e2403d9ed62eba003c03d000e01040b589e10d3a041a01ec09f000e017c020816b13c225ec4ea817f0dca272c01e896505de477c353898f09c21d7c3858af4807b01040b5800700be05fc4e5809f12f60ba44d880ab0d4e0cec290803d05ea12cc1ce878913ea061a01ec16b00be027c003804102fe272c05586a70676148401e40ab93c2275437286ad129a2dac38587a70f5e1e2c1cd8e59105a24ca04fc00700be01044bd89e50156418434e8115013e015c4b2409f808205ac4f2897b192e02ac830805f20ee05ac04f40ab82d601044f2805f12f6001c0bf89cb015625941bc86a71d0d05fe2d2856b022a05fc6e580cf0946031e8ec9128815701040b589e113aa1b944f2805f000e02ac35383b9131e301c58740ab808227540b589e10dca279402f894d04ea301c5b5405f808225ec0b589e1000e031c055896506fa082434d869d1a1e1b1c4a689b100be0d541cd8d1080bf268427f837d121a234444791bd16b60324068805f16cd082602080ab12ca031c00389a102d6275410483550f661e9c1e386a7131e1b1c20089b109ce1d24284caf913bd139e3d987a7058e21840cb85510aee2a1449942098082275405580c712f605ac00391df0d4e263c36383fd136102ae0638007008205ac4f084e720c21a6c34e86c7129a02ac1aa87b30f4e1c2c1638209176e277a104c6390e9221842288cc1041102ae020800709ce1a744a68d0f02d627844e584e10156277c36e8bae8157001c02084e71a1e05ac4f089cb09c2031c34d86c720c218e4055870b0e921d7c22886d90413231c331820910a9139e00380c7008225ec4ea82e913620f1c353833b131e0ff41aa8a5912660e6c5a189b087fb26848de8c08878f01040b589e1020f47544bd40c7808226840838965018e05ac02089e512f6001c1e389d50d3a0de21e3c04112f605ac4f0890d11a2223c00386e506f21a9c4c790f7080235844d8864d03f613fc60488310a2a168c0648e4a818f01044bd810702d626844f08007018e275434e8000818f272c0638000820f05ac02089e513c2001c08389df180e1b741e3869d02dd0f1e0038041020e277c4d089d5078e1a9c61743c7808205ac4f089e5020e277c60386dd02df2dac4a6410782d601044f2897b000e0bd41d8810702de418434d84e71362027c1e38187945624ca0b7c107008225ec0b5800723ae1a9c0b790f7136105be02089a113aa001c0b5897b23ae1a9c4c7840113c21b944f2890d11a2223c27f864d151a18a43158a051ebe32dc38e818b0fd61f240518514820f01044bd89e5076205ac003810720c21a6c273902c820f01044e5897b13ca0ec40b589a113c2001c4ea902d020e031e353898f08022d62020c0c7000e0104830818702d61a6c0b7869d0a12300c62283fd0dba1c34822450982d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27bc2cc87e9101e2a4250cc9d913ae3264619884394a62d9240cc3870dca330488c4807922a200e1cf8b968ffb0e8c5c447f595da0f623e3c2ed161a1e0c282850713fa1f2433587170fd516d62418735194a293c04142fd860e31bc70c8bd9017d02b617e80ad12ba2584568896c8a1b2c3474d833122fa14e2056c2fd0b6a1f1c28688fd118226c44d689af0c4a061417683a7069e31a41988799152a02b43fe450d8f8e0bf42da850d1f8a1a848fc450d89fe1d743fa89cb237a2aac54780651b122aa420083a90a191fd627f8e9c8fcb1c2c2a545f78b7a166427f8aab0fe236243ce85f90bee17ea3e3c2fd06e916d64f289dd0c4a16d217ec02319721ec454482fd0b72179c4308d851ef22dbc3bbc6a11e390bf63d88cb90f560ef417e8d5a8b6b182c1a7450d8b7a166427f8cf900ca2a2c3ea8c210f8e201a256c99913423674802898487bf195c5688f78875b02140a7858d0b2612646408aed0b6e0dbc0bc8b9d075a122400c8276875b1214139807e86eb266418ac50d13390bf63d88cb90f562b541de8c191b0a3de4152c2ed1aa50a2677289ae83e320644d4417d800e17440be897b130607c42dc831483e31a5400385d112e216e44bd89731cbe1dda0bec17d000e16e465b80070ba21a748e3417d82fa001c2e885b513c905f600385d10b72326c00385d10b7205f4312906e82fb46b400385d11451008e01189b702fa278c4e889a706ea16e400340af8db61c3415287f5015d05f601189a703a22602011c007004605f43be81f1134226c414489e1078e16e42f285e710c20a844e5890d11a245d45ad8b6d1aa23ccc2fc85fb014213640dc8cf2851326c44d089cb12f6001c2dc875d22ea2d9c351894d073a2d6c29c85f905a2309c0b284ad108507c60be862503e225cc4bc80070b722dc20f8c17d05fa001c2dc828919360dd40f842fd800e179c2f286250b720bf44d788bb0d3a251217ec2fd075a0f7c1bac6310c5e18943be859900ca2a2c5ad8b6f0faa2db42fc80a102ca10da17ec625133e242444589c905fa0a848a442fd8c621df42cc8b5b16da14e479980a113f907c665b89d282fb008c0be897b136226844e580070b720bf20bec17d000e16e41ba897f03e22e944c141f186ea25fc4b980070b7217942f38f1905421f9449f81f116e225e20f8c97112e623c44398ff321522a4477e8b6d0a7207c4050920a8fcb25cc4b88b6f0d4e25ba1bac97312e23c34003417d86ea05f23bfcacf13dd12ee5b68a3514310dd600383750b7212ea17ec59909fe1e0c545806516b61f541eb82fd05f635442fd87c103721fcc06945799e6627f225dc4bb235a26b48c78987170226d225dc6a7235a47321bac6a3164213fc71b417d804605f44ad4289935216d4003417d97ae05f41d6899e82fb26645a491bf02fa0ce4620417d8d4e46fa057c91f0dc211d2011c023000e02bc2e89132815f008c4f1817d0c4a269c4db80070b7202bc4e8417d8976008e00385b9004617440be828912f618944c1857906290a262e885b9051216e42e88375196e1f944dc8b6f132d15e6290869522461e6a290c69513b90dd631285b90ba232dc34d89dc851332dc4f2417d82fa3fcc1444315974a25fa144c30b228505f600380230ba216e43f291e71935008e003817d004626c44d085b922ea272c447877d0bf202bc29c84ad15f903be38a89368047008c2bc80230b72326c011828901de16e418a89cf174a274a18ac625015d0a26011830b0d460002077c52112e1008e0118f5d0b720c54318862f0c5a1dfc782887f118226b41ba8b97148a2c0c1ce8289036e200c0774f058c4a02bc4e483df8d362dbc4c540af8efa166428885f9004a0f7c29c40239eba179c2f285b900463c344b940238c5a18947828f2d0d2a27244d7859906ee0e6c318862f0c4a1dfc3be88cd111624240578d510a220c3c531848f00453c163d8800f002600444428f0510a13d76312877d0b72267c34d919882fb05f44d8897b23ce268279fcb8f12a1361600780131b093cb63d887410f5105f60be80069e3b003c009801110b5361600888aa9a032e5c18781f31a010c4e14a877a82fb05f4189831592e625c485489770b72354418a8b718d362dc218ac8f1116a36444bc8d8922310c4e0be85b9062a0c4c8f389b5231e26b45c0869b130d0c4e668900709fe140c47e88c1135a26bc372831321ea193218ac17d06160c541d6c69d237d0c5618a899f23920eb46c2417d82fa25cc4b88f0d8b72397e5b786a112dd05f62dc82ef02fa28a46a98c9b996e26e2514c5b90fcb32dc4d4417d8fca397c3d887330f523c141cd837719a213fc47e887f118226b44d7817d130e28a43538c9a9e0b1a6c4054e5f8d46447a3f2c6950fc9205e28287828fcb0bbc18587830fca13fc4d989af0dbe28a46168f7d0d4e261a3f2c30b11f2266443d89a3133e28a42828f7d0d4e47dc2178be1155a1c843f248039cbe1f22077c803102e3514077459b81a2166c2894ef98dd207ec52e44bb936e269c27f8cd11301008e01184ba97131df45c448438042210a775c79320593a1e1838e869d9f191487548638eba218a507c05b141d2a9e3a1912f0c7e21a455387a70bd63b3a76bc7430f661e9c2e8863f0bb61ea40d28ecf89aa19fc41c82bf0dae3ef424d8f1096570cc407f80fd1f65) (q (ReplayFast.packedGroup 6 0x179c37f40a18142008c0238bbf0cd618ec31e831f0d361a7485086c70c5e3e64060866715d619cc4e7431f8046011c5df820f063e26844d289a317f6250a317c33d0c5e01ac5768ed5145a131c244431f8cd618f40118047177e083c18f86c78c7a18ec862431f8422008c17f81510d5218242dc831f017e03cc5b6466b80462ef4023463180d218c2333caeb22b2273a318c0670e09028634a80a08c5f0bfc35481511992182418d80be8b2f3adc03681490c110286050869b241e42fa077cc07165d028634a804700461a7428690cb073602842cb80ef134a250c72c89288b2f3bac4e940ef89fe03bc4f289330b7a2d72077c4ff0b2e16f45978b5d01dd165e4f7893b1cb22552050c33d0141143631c86f908fe45c48d48ba320b211dc2c981512355028617f8eb71d720c8c10880e100d901d60678662808f008c03a804701420fdc203843799721ec45448a291ef1101e34d90e487ef18e44018229077a3de42f28c7909061d243d386fb086d08a6401802b0a763de2050c047136201d44dc8adb0e2a1a544da404780ea008c02384ff0142223c468890d1396259411491bd070e0fcc4ef8d891e661a544f083f70e261c444fd82ed172e1e0c31981cf0f890fde050802300ea08a44e583f313be1b7468a875e87e718e440182b1077a21842f287491186120c21b87a68563200c015853b10c108a64e58ad113c90286023807500460284385822912c234cc4e982b1139e32e43d88a471512179c32b42b1870e241446488870e321c5c27f82ed161a1e0c18787eb0c5e18c469c4229804601d4050870b008e13fc1f9879304522bf417682b107ee16e42dd85bf148e245446c87d310a6355c39742b185660ac474d43f785da13fc29c86670f0508a6011870b0c961c3411489670c72200c1fb85e51aed0fde40187af0f4e0ef46ad88c3090610da114c7170e321c2c1c38cc109fe1f5458680650b322d6c06480210d8e1fac41484070b721ebc1cd8e9b04523bec1fb440796de0f5c547840687e7011c03a80a107e62b4434a89ee87e713fc38c87170e2a25b444f88e1123a16642cd80651b122c344fd869b0d3a265c4aa883107e62d4221bca4f164e1b5a1fece1904ed0b3e1c38d18856b0e8c16783d08163138455887628143011c03a80a101620ad44b6407b844e01ea15ac4ff12c216f457b869b12b102c605080b10282274c48288871b0e0ff2058c141008e2e94050807500460d245458437016210bc5b78c3b056a376c338414188624202058c4ff0faa2a2c2cd864b05da2c34627866b0b2e02c428a80c9028230841138b1d12390506176895511d2050221bc047151610dc2178b6f158a30ec15a86710b76399a21bc047014213fc54582ed189e1a9c9068997028316f41d3850c8163313c27f83dd0a1e101c21b882501fa0504058466b989e13fc3ea8a8b0c9614446c483dd0fe1028602380750cd62584032859916b621bc47683dd0d3a24f434d8959085e2dbc61d86710b7616fc0508ae28fe31f044128cfe8cd72e940118075008e19ac339869d16d62522339c6d90dba273431c880318f20bcc32b445d87de1172335c5991b1213fc3ea80650fe21bac1ee866b085e0ad4339466b8c96313c21b43dd88620f74335467389fe14e42dd853d031e36243ea8a8b05da28cc5c387fd0ce52e966208ba517ad31060118afd174b01d45d2804718821a544e74c418fe216646c48695122a2544610cdcd044e2c343388e9b074627f25ebc961165e25b2334c2ed0cd12e9634e807495fb25a465c87b11512356c514c5e714330ef43d5444f933a22f447c887b130a0f9459e8ab1036216fc2ff404780ea28644ad8afd0046268438a89a914521c5c38c869d12860b5c4ce89a1174a011c59e8984808f04444a188bd11f211542278b0d008e091a5d2c3871cd12e26301825e96e3113c4774afd80ea008c57e89a9165e267257eca1914522bf25a4c59f0b3a2ac257ec69d233d2a3e26f859d0bf128a636c86dd134618e44018c79145214ec6c246eb8dd634fa50cc6951349206665c87b1151228a46c285e70f55203e0d885fe8fd335a447443fd85da0e9c59540ad975e1d7c386894e80eb02b4011807512ca25744ad896112c625a422b896d07fa200c51a82f31ab50ff64b48599116223b44b38cd705473ccc1514075815a01d41fe42f3877a14ea03ac0ad00461fa417989af13923eec27f88070a2201d45754807946a0bc203acf3300e90bc6178853b2292200e547830702a23a4a29dc14f08420e7a178c3bb20620ef40098e8a80eb2754484888b183228643c180750b760bc440742f3815a1fa417988d1121a26c44e591bd070e01944018b5a85e70bcc403439f810a179c1ca86fe85e71b94312864d152220644d688c9120a13fc3c1839f05e614ec2d18b5a90331b945c7881922221a9c4a248198b3213fc2cd8d890faa2062403c9b5139e401c86b8806872b12141ca4807870e236403288070a251fa64d0899f0fd22692547c74b04e239043228a53890a1b5a51ac5e50056120c3a48a070b262bb41ec83650da528a61dd912c901f14e46cc89fc8fd318944cc88bd11f221ec3e3cfcd152217de0f987c687fb21543f4914f07fa27547e28cfb0f2d0ff62fb89b113c21b941fe898f0d4e2c8a2fbc5f71dc91fa642a89e51352238448e860b13ba) (ReplayFast.packedGroup 6 0x1fd47708ae11fb90a8e35382a28657155c0a88a830806178c195800e88070544541854d145a0eb464087f51d620022151c7bd008e215401682a30f0a1914323913702a22a0c76d84030ace101c2f18545001e02fc1388fb501e1101e0168d411902302a201ce3f0a9216e456789e513ee2772151c047005a0a8c1fbc3f7011a23dc89b43f7890a18bc3fa8ee10b2216e4833814904e21b5c16383f706d20bac567866c87ef0a741cc4357a26e155c0a88a83089a15242a785e300120cae1388fbd18020b5614e867285471ef4722802c853309cc48386d1090623ac3ac82c723f61522023c0471342269463089a8808f00b456182eb0d3a011c33682a312ca0a6449e42a396be2c7c14cc2271639011e5618307060a18e434d8567009e3334830848507da3f8c0238def02ea05240bc85930a8e04ba09dcd7f15b5011e31c8ba3008e1642057c22106d101963128a6c808f05246f7402d8046011c185802d133226c44d68065086e26d405789af0c4a0a644d98c991e1e1d7c5da84df09b20fec5488b6b142a2d945268475039a04ea14cc437100628d414c839f1ef102be016802300ca0fdc2034065805a26e48c78065015d0a1e394872b019b0e9c63489fb0fba06dc1c583cc815f0e9c4d889af0c4a26644d688c111fa21fc56785c30b821e6439587eb01421e047aa8b1c81431e0c28882f905ee3a0a032c02d13720e9c34a8eea805b008c050802d015e0cac032899f103247c44d44065865602bc050802d1832008c0328cb90f622a24514800f002221840098d9b0cae221441a8823044e1664201406586560284023802d00460bfc16a84ff1832139c143833d06ae16641518d5300ca33e45ad87d507f60294568891d12aa24ec066887886af27747e28e4712610cae35180ae85ab27947ef8ace850f306414382a30b322d6c0608bc706490a8e5688cc2850f27244ee8eef165d02be050802d18320a1c05789a1134a268c2748942815f0a1c01680a10046011c64c8c1909fe143c1ab81c9015e223c468890d139627544ef894d237a47ac1fd8d5305f21f245b58f330e2622da057c50f18320b5428784c11932306417f82a3067a02bc24542a389820a8c060832b0649143e60c89e1139e19e448a889713ce254411384039aa60be417b8e570af219ba1abc4ff050e00b40508047193230641ab833d0916143c44788d1121a27548f583890716100c1fd87db1aa60be417b87c08a1f306426082d5015f13fc3ea8a8b0b32143c38685110ebe0fec04a84d9015d143e27f87d5126a24444a7838907162d745a085bb0b7e1c6486c89fa89d31c345a044c192962fec4eb448b8916272c4a68d191265122e64c83df05463064902850f07f60b5427f87d514ce122c3868dc1015f3ccc057448b9e2a147a1efd1ff13a90d5e143802d0142008c02382ff11b60304151cc1905462bac16aca4116822522151caeb13950a1e02382d505460a1c6db42d5805a1a9c85042a389fe011c19d802d0142008c60c82ff050e3f94191820b0b2e1824034814f1f5a03ac0e18c5704ea0c8c060851314da13a213ac27513b10a1e27f802d0142008c64c8c1906920a1c15188871192273c52089cd0f062ed47ad876105f20bdc1fd860314a90a8e0118047005a028460c8c991d6e122c14382d505461a9c0c642a389fe0a8c8f584010d4e263a151c4ff0faa1a9c1514315945a400a151cc2d11ea264438682a285ab13fc8ba90d7219a1c3454587d50b3224143b085a315f20b541fd87830fbe313c17c87c8850f27643538275968e27520edc99f134a26a44d18041128500b6011804705fe00b410981db100620643d88ad5194a2a242dc85e7001e21845b786a110b5084e17f864704e60b147d787350022053c1b782871d6d076e023802d00460bfc33581db081232bc0168023008e0bfc050866b07be076c1ab8eab081205441e2800f042638641b584c10b2a016c171877b062a1e2c13a88da86af10240d28da717fa03041ab8ed48813054460586ff0b250f7e351802c86af16545ad8314858b1cdc1388fae83b732942da8895010201fc1ef402d8142008c02382ff005a200c6528807146a0a641cf866b001e195c34b8d8510c2188c6488835104600bc61684ff03b50a664018011206214ea0edc85b0d4e213416b90f30c9d00b60508023008e0bfc01686230c8a191c42a87bd226e07c40a881db0702080c2cc8299058a302c5498caf18de0f12162c15105fe3adc18d847f017e33242c942999f3209d60608b5a8407088410a82991801076e0f886a704ea10245cd89d4805b0284011804705fe00b413981db1fc207ac101823b05860b14381420380460bfc7f2838f0722016c50e8cb10fd907c60f889a083b7008c02380a1005a215413981ed040608140ed84e50db2126c527870b165e279452e89dc805b008c02382ff06ae00b41908327067a03ac1b78a9304d609c41e28667010e01fc783875901b61c16292806c805b3adc1c7847f0cce44dc0a886730b2600b48d4435780460bfc1ab821504420a6c14c910f06d10d5e01182ff0676082c333913702a219cc5088357005a17c48d48c6f0dff11fc75b46738e120f6451f435782a20bfc3f6841d0b260d5c23f87b88ccf1214317870907b2128c7708d9f199e17c2317c48517463f8c8b890591919028634a80a0863f))) (q (ReplayFast.packedGroup 6 0xb43db861f0ef615dc36c86190af212b47fd8c2d03a9184601684fd0eb21ff443f86110e16201c48388190e6a222a308c4fd0eb21ff448386110fe20b8c14b829505162af4445490793ba25b4461cbad12a91fc601688c309a613b48a48f791e3a36143f88860918700b443f87b70ef622de30c888b8af2222c25647038e0615dc30b488b874e1e6487d8ff68c333afc63646118ffa1d6427e802d10fe10743db814f088640e430c83410216069c30887908c3300b40a78577037a18640d38eb301e638641758f3a90ff16e42e785d31ef23c746c28b6f10c121e6171828b052a0da240ccd9b22922e0c4304807810e110c3ad47ff961222123fec6a309f91fc62008dc68c23184484d47598d2a13f2381c61d216e1632013cf791e3a361443080271d3d13f601684fd02f91b5631c826b1bde1b5233cc5771c7e1ab227ec4fd0b7240f2144c289136113f601687590e06199c3f8830702a210743c3839b181610241b98679018202fc0798b0b09f91fc689b8645090a3b842d3842518b6231c6fe84508eb31d643b1c69d06b51d6601686390ec616a47598def222a09ac8878fc10906161c2429147083a02043ac47638ec600b23dcc02907991d8e7708a2d0c72469c2c687ed1f822b0c1b386fb1b891c0e9078a0a8dff053c84d46799da213f2339c3071585110e174814f083a108403f42e9810a021c1ca42758f1604da016c02d008e178400382750ac6434c2a68427087e10f45bc87b10a1200241dd88031886107438581851f8232643539201155e05bc4f04275805a011c13a87b1221909d6174802d008e17840038673146a09d41a28c990a121c0c86986090dfe19e44758443067a32742c9835923751c0e2b38789021244bc2668a6a8cf31784869854d084e110c07991bb073614d433c8b0b12c919e6616899317322642339c02d008e178400385091a820ba442e83bb1006310c60c870b0582311c6b385b709322a7c3394509810e28bc1de853b1bb90ba601680470bc2001c7e08d4115da1a7433c82e90e060e7c42e42e9805a011c2f080071a822bb433c8d6d04ee0ba436385090e5f32046004703958600ac1b18a828dff178486986090a9a110c7ab46798bc20eec401841d1ada1b1c174466d92ca25b477489628c5f224c46a89111435180e44588cd1212286a174cfc10f0e0bfc8308a20830b00fc01d8552808f061400385b9008e1a5435082e88b6b300c4c142e9959e260c70f89e51352274c44f88e1123a265c17489dc830b011c35081848a8f0bfc3c38667007e054420485e31e82003c05f831b07ef340c1b742878a9a1524081843d032202346664185830a0bfc3c3828707ee151c4d489d31276414c2cc81b9162e14222a3c3f7050e061417f87870a8e2b84016834505fe1e1c30485970c92077c3c78c308b2f0fac1f486728af315e44c6454795c2142631e863b005a165c3ff43f7805a061417f80470d2a199c65285b50b72177c2f18acf13ca26a44cb889513ba3e0c6168eab04e21b6460083578dfe1b4a143c02d0a8e061417f87870c46011c2b3833d0d2a0d5c8298ffb23e23fec2bc84010a123fec2bc84e7185a430c36f86f111262354488828707ed15e64c78f2b170625021abc2ff0cce32942da88db01ae28da0c2c0470a8e06144aa896d070e0bb45bf8520830b18bc1ab85790c060e9c0c28f010f3106160c28933161224d2335c66d12c10d5e5708547005a159c1ab44d789ae24f2317c547008e1a5433c862f10f623e445e899f125226144ad8d371be518be0168695159e16e46a08c810c5e1c0c4b289590cd630b436c89f88e070bb41c38b7f16bd19e6023866715c200b42b38d410a92153457688eb020604147d0803b0b2619140a48fb08ce742e42c945b585fe32946568787081216d4040807f10b919b61768e7e8cd7199c682915d10b1199e1828dac8c5f24c473d89628a8f1a8c02342a38a921534151843f0a8d18262a4854d11d60a622bcc99d125e39ec4b040478af2011c30491c68af31a9c34e85790c13011c57080068af327944f791b713b914d6585895a8a1f25bc609893e85270fac2c84047805a011c28785670ac642fc14985350af20bfc1ea87870d8e2b842cbc02d234a35022bcc5970af2180e4d08b091345165e79e88ef12c115e66039093030a2e8229ac02d008e143c2b1869d0525147e13b836c8a1f1ef4023802d0a1e0a4c28f85350b723eaa29ac5490a9a10fc21e85350a8f234c2a2c5931d1a163229ac38106ae40e228fc0470a1e1a9c149450f808e1ef434d90bf1a9200b4830869b0a92153423a88eb15da164c0a4815111a601b40c88ad7094a1e1c1828a208527416c13a8293180e30fa274c9e71322304c4a74403955e100c4ef44c198fa2692203c9cd13ce264455f8934880727844a686db16d50fde4ef8b83129d0d5e1d3854d01e62c2c29a8334865713142c942a38a9215341f3829991a6164a023c02d008e0bfc6568ac30f0e329489b855702a2102454185e3001e3a5c1388c011d6e0e3c23f86730da5011e02381f1008e0a8c14c86450c8e44dc7ee8ae1181632045164299808e00b414c85630656100c046913686570c1c1954299808e00b414c856707ed0a6602382a3005a100c1ab82990fea101a245c29b043511d62a488eb0b15101e7ee8ae11a81100e15180470c5e) (q (ReplayFast.packedGroup 6 0x5ae01680650ba2001c01387b30f4e1c2c1aa83bd096a19e40f281e90e9213242618c1919322f142d385a91d6605ac2e481ed0416193c07841e9877a0eec78e914910c22f847bc41e58ba21e9c1de81e90e9213242618c990e022f147598209070e164c1cd836506b202761e582cb013a0a7a013c1e500ca00b42e8800706aa0ef41dd87b30f4e12d414a8255004d0a5619e8a5883cb00b403285d103ca001a12ac4c90403164c0a88363054a1e1a0f4c3bd07760e6c6ad8f7917863a7a0f2c5d106aa1ecc3d3869d20c2078c2648fc10b2605441528dfc83c70ef41dd839b1ab621847f58d9a82fb01ac2d387ec80cb00b403285cd000e157c2a6854103c605f417f878707d2079421f86a703d20d6c17f8787195a102489b41e98f0e2b0c5ff86c683cb00b42e6800705fe15042af847511d6169c2d48eb30b263adc0a88e61040a00fa0f1c5cd0abe15342a087b70d421e4423a88eb0d2a1a8c759859304aa1824092861f09da1dc43bc8edb1fd21e1a0bec02d00ca1734003855f0a9a15040be866d03c610fc21e82970ea20d1401f83050f0e07a40f2829507361a9c1004295860a3d1c1b48371052a485214bc0f30cce44dc2ab828b85da2fc20f1c065005a17340038541084e05f4145920f13ca078c4ee428b805a01942e680070a8223ac2c981510abe11d4759825502fa109c33391370b2e1b5c3858adb13ca2abc4ee417d8b9a15042af8fc102fa0a1c21e82a30ce600fa0bec5cd0a82157c23a88eb0b523acc36a876280cb00b4032817c83e3065c30f406580ca1a840f884fd05160a5c84c839b16710a5e016842505520d5c75b870900ce445c14b43578b4e11fc8f68ed51d2e0f1452782bf226e191436b42a9884a0bfc21d86470c8a44dc0a884090b9e174c1548e97057e0d5c1fb44258c72143421d86fb1d66139413886c523da0f12145c4fd03e20bfc016842505163adc1c7835b0b4e11fc76a861d13ca27744aa862516821c2c2a58ca5112918761d38acf0b723f5c89b87e50f31186631686ba88773ef488783c51d66174c3f6427b88f6129a100cb391fb907c603282010d4e09ec1cd81f11fba0a2427f87991afe0bb41c38783172e10ec31281f9129909ee100839b005a13f4308827b167118464f2896d1fd6255213dc639073609ec7de86fb1d663fe43cd427b8c7209ea2c7c9b912da2f0c49d44fd8d4e0192256c3f718020c14040427b878a174c670910f1d661bfa100c27b084a01943538fdd074e2b3c2dc8201167110ee4ea866912c50806138841d0402312c1b491370f0a12145d386d684031074138820100b6285c2564201883a3b8451e80810402191c66c854a84f71094032802d0d4e08ec7ee83a7167209ec15485cf083a10ec1828c4b04e6191c10081ea887713ac2e7913708762e9c63a44ad8cce0202212c69b00c90b1631d863d01010a9631d863d010509ee2e9844284730c1c55b4201917e09ea032c02d00ca05f20eac259059103c64d7898d13aa466c4a540af9976275a032c4fd005a1edc3ac80af04720bfc032873705820b1c1b48eb709e2169c152870280cb00b427e87590ffa08e417f80af01e20afc0ea820109e21dc475b84e5224e07b40328c191ff615e452f84ac840313f401680af04721d643fe87b701e20afc0ea8f851c4a0804152c5b9054901964f289a9132e2774358833d00c9080615f82ff040230041fb8e6105363acc30b861d0aee42da100ceb706b2016c24d858e83ab0b1410982010c8a3adc600808081e30224228802d05163adc27881d50b7203c4152cacf20a50a2e17f8a9306d205240a882211cc108e605787fd09fa1d64145873704710a2e14585b90ffa1d64567890681e309c410082a5108e451c0a880f0854b1bd4636842502923e9c078428b815e1ff427e802d0eb21edc14582bf120e184482687711116134c0448451010a347c46386d10102188c3c28151145a30042ca8373054a26845b8895a854b242415289f70802030405f80f3147625946e3895c8c23241c45b8f84851702bc04484510ffa13f40168759083a075482680f10473222c48341d58f6e1c0c759826305ba1dec164805b18b208e2078c54b118e0202057c7fd0eb213f401687b710fe03c417f81d50ed60a2c1e2841d0e06169c2d48eb7015e1722145c767019e1dac043880708a21d6c0cb82130402231c7218eb700fe445c75941d5805a13f43ac87fd01e221fc0ea84f109da0a2c1e2800f002600444308f8321961ffa145ceb705fe053c37f836f0b523acc110826b179239820eac2ff0f6e075414583c5083a21e4381877b0b4e16a4759829785361722145c2ff0f6e021c14581971c86187c2d385a91d6615dc3c78bc90b920814365428b829e0bfc43c8a931c320dc43bd83911d66290c8f641d58426080430c8eb721961dec4fc83c505c6445c03f40f1805a13f443f87b70c2207543b583c5010e065c3ad8e430c3e0ba42d4857701e2199c5ce807e83ab184401684fd0eb21ff443f87b7078a241c0a781971416390c30f87f11d6615dc14b829505160dbc3c286d10af212b47fd8cbb1e8a0752505c7fd0eb213f401689070c220f140d0814f0ee21bfc2ca8eb3111609ac36886230f0a3b3c1b780c106e627dc768895a93ef242415284011da22d9c4ae42a5935e0a944b14909930e0a944ac47f1920e) (ReplayFast.packedGroup 6 0x1eac2f0851e8aaf4184294451f9e2e061c82486dd179e05ba286c5e5154913f627e875f09c242ba27ec6dd202e26ca272c701019d11d62f28a80875b466c217877d16250e5e8218c1920560e5c32f894c872f2d044ef8b6112c90d5e38789b3181226421aac97f127e2edc4be42d5804e0b5406742e58e8e1b5a04dc02700be026c2f383bd18a60d548f78203829e0ef42f3808507fa0bfc2c6839715da147a04dc0270d12017c0138475013616e42f085e50d221a0c34784ed05ca005c1838151001e080c1fb83bb10063d841b982390f161e1c12c8357064a188c06080d7226a0eb464c84e5080d13b600c801108961d3c48542e580be026c2f0810f004e1a3c348804f0d0617942dc847509da0eec40180811ec219043c4878b177a403417280af03b60eb64ce8985157e24a20edcc99075a076c82043ad83b60eb44b141db9bb2076c4a081f912b113b600982431b0a452478e801b007e22446ec888489cb1af42398ed50b2a2d6c7b289ac865b0eec7b0409b804e47bc013868f0d0611d404d84e50c820cb4455885110b622bc20084ff18e61442272c4750136009c02f84c109ca004c32b883922923c7400d870b0e863b2444244e5804e020c64681e88137009c02f84c1002a0544516800f0b26120c23c809a89830eec785449f893e13e223ac05f004e3b5c3d985d106aa1e9c55283bb0e1640c4009800f110a006c36e847489171a240134357815632045fb405f804e1a24013868f00be009c08b86370c7e0d5a17ec08500fe0c1c1fe4117804e1a2408b42d5894632a208bc02723de009c5de811700be1a4434184e509160b54260814f05fa01fc2428d9f0fea1b3c067867b118d130600780130981139601386830d22045c02f848b09ca0b56436874704e21b5c2c4848505aa12b2272c5d31b56003c260c8391b36006c385869716d5122e02f80270d1e1a0c1ab42fd8346069417e43fd87fa0dc21abc5b9230d045e02f8027011247d4348811680bf009c344802700be18fc31b8c990c8619041ab821b010201fc00d8895113a11d63488b6b1b350d5e013805f0c861904043808901060f1420e405f804e1a2402f4297852e2692046c401130e2bec49340658892150202fc027011a017c1ab86830e02033c0f4806488db27bc5b58954875b267c1708a9886af120c3a28d7a811b009c344808c856f053c2a2417d84d61bdc368408d811a05f20edcb3f06ad05f602f802702fa086c62a86910d062ef410b870119321a3c1d6878708da053c1b390b5056e3acc14f82cb03b63d0c569896883b71d842228d3d03b6100423a8996856f3f5c2c5829f07ce0ada236c21b18aa1a443418bbd042e1c042c9858d07ce3acc2368263224e0db21d6c027177a05f43418c990d1e1a441b9878706ba164c239848b075a3d0c3b0918114960e9c4f5448b888a34f40ed8401132e264c23ac70f132111166af89dc875b0eb43cc896c875b0eb43cc89ef1c2625521d6c79913b905f604680270d061a4402f817d1db20eb42228a2d222e003c02d886c888b10ec38587470026366c34b8b6b003510ee641848518b50eb617488f700fd017e013868900bd086e0a8821b14590e5e640858c815701a463f409b95da16dc13b817b180102361828a39004d017e02f8fc9004e026c31f80ab011a054410dc6a51791026e01386830d22026c1d683050032009c5de839723d2086c0358aed16a90eb601386830d22026c1828027177a0e5c00891e9091621b21cbcbbd0759026e02f9065004e017c04d83970b26163424c848907ce0dd4236409b804e1a3c341805f0876053c0a8836501363b843fa8a168877009c347868300be164c2c68499090a1fd42db8fbd02f22e7403f809b830a026a212c3f717390e5e163875686eb0b0c33f405f804e1a2402f42a582f616320f4c44513fd02ae013863703d1023601386370549017e01381e500be02ac20e87f5191a0cb41ba8c7701190dd6013805f083a0cb40f28c8d01561fd41ba808d811a2bb462a8f8b07da12642db8d6716fa09da1bac41d088621b41adc01300220612055ca2d0b1a02ac196c6410c860612055c787060a3e2c85c405f804e017c05586410c86107404140ab80be079401380ab065a10741ad8445007e3a1c51c435b83ca009c1968089010e01945f38c8d07d90cb63fa8c768157017c01380ab065a01921abcd6113210cb6044808717ce162a170c2ed12c502ae51687451dc2152c041405f83ca009c20e81e9004e1a3c0f2805f0fea1654055905b072e2b3c7ed82e1105a0dd2154c77d176902ae20e81e5004e110c43680130135017e013868f03ca0aa43de802706ae3f5c3c3858d00ce0bac17f8e3d1f5a3174348804f00be0cb4055435780ca009a154c41d03ca009c2218ee10d1e026e225917f0e8e361478e86571ef2026c8a442a5804e28b40f4c68f03d10a5e38789a284ab35cc4e9405f898202bc02f89cf02ff25844a48b611391017e02f8c2f15a205fa0f4c6430c82228c44a801b114e2144692885a83cb1a0c01340659d0e1e1a016cb8f1b35009e032802d0ba2001c1aa83bd0f661e9c524870b004e15d43c8869b0d4e1a840b584eb0e92185c30f87010b52033c0e0812b08e105ae1de83bb1031009e01680650ba2001c3d987a70e160d541de83bb096a009c0b58a89086e3c748a48be110c1)))) (q (q (ReplayFast.packedGroup 6 0x10dc295445391ae1b4c04e8529086f030475d8bf5068d0e063238d1f0f0e238c04e81dd1be2148a18ec49f031203c403e8cad0d4e0cec3c8808b0d3a001c2f285e708a20c743d4870b0e96003c0098f1d0cae1a5c587801a831303c403e81891452200c3338381086e1eac3d4802b056216e42f0870b001e366c0098d5b0452006c43282f10d36375478e4437870201f40c484370f4e1d240f144378bca078a1c0c07d0312199c4018a2901e20bfc3c38ca51586188c1c084370f5200ac158870b1682366a21bc8031452114c3d385d1086d114e385874902d510de1cd85e51d3e003c32b8e5b1b3506260c482c58ba2001a0c4c07d092a10dc00380f11d023aec03e850b07361e94162856f0d361e4470783410222406c02e833102b6028c0c48d0c858b3a0475d86ad20c22c44162852a886f127c03e849508a610dc75789030095127e2f087a70ab2289c68e44958f561ea401585e70e9621846cd88bb1e31114e03e8cad01e2404c21b856f000e179c3d283bf057e114c29185271566420a229cf530b56160c47184f90da61e14229847100b60a6c5374437a02601f46568451086e18e44658be3192510de07886ac863b32b42f387a5077e0afc18e83f51b96027436943f5918e1f0c040431d9ea6160c471851d0da61e1414d8dc281e31a8c03e87330f520e6c56a85e7221a1a8454480f1197210dc78e88611b36089c0948e9b1ab504a66cd82ff0f0e188c8cd40f180fa2b542e886a110161ccc3d4839b221a2a2409482bf0572363436c86f718da3d4c04e90770a4614ac06085730aae15f424a8921171e248a04ecdcb0cb21b5a03ec07d010e02242f28a890f561e9c1cd8a490e16130c2648fe70b16164c7a980f104020d8c1ac83650e021e1c18e8355013a0e5e2b98e3e813b34ec24f856f202a0e1c04e4355867643fa18ec70105ce0a7c0f681df042e19241c0804b063a15bc650431d863a0c6660c831918e10c7660c89e1190e275218ccac516822502078c07d0bca2a24259407d81e201f43aa87a70f5244bc2f38013001e00447bc8885077e2184009800f0022006c3868c8510b61a6c353816a80fb03c43ae910d00fa15cc71f8ad70d2a0c645148afd068a218400980111b36452444286df171d0c66886807d0ae61a5456b8e3f0d4203c4094870b063101f635080f100fa28a421b88610026003c0088f1d110a18b48cd86a31b3501f6351807c83070efc3d2819d0b2647142a2407d8d2a03c4094870b0d4201f460c839718e104a652387a90bce0efa078c07d054204a43508c250e823cb4523912f0b721a54351831d0ae62b5c3d085950b5613d47c286d91c2e306418c8e37030603c218ec07d02521a846128741225e3cb415c86a30d2a291c2dc839b010a0c743c3835507ea38945fc861d0182147c2ab457d926225e459689ae8aaf24cc4d88b2d12f5147e24a86cd124912564388da115090fd63bd80cf09ea14ac24a913a86ab0a841fa431d8d461a541508b7b05260c741aa83f58b2a16ac27a8f850db2306471b80f1072e19840c1cfcb0c9a0fd4750842f150a38b48258aad15ee1c847658507241a14fc2fd87c903061faa1cbcbcf146245aa1aac5230a5644ec3c783eb0102122481d8c9c863b2dec1cd831d0b2a16ac27a8f850db230647e580f1068e40247548b8f150a309c4a28cdf12410c76295913b01d20fac797431998322f3c70b42938cb2033a03ec5a5022a174403e4129810a04a43d387a9225e0eec26a82930ae638fc56b849f1d763a04162c0c117e90a4e15c83bb07360a4c3c382c50ade1e4424f86a7062e0d02162c3191e2e0d540b7429387360eec15c8397058a1c04149856f0f22127c35387a106820c6c18e91271ea50a4e31185b91e2e0a4c28f8187148241243868933157e263a1cbc3970f0e2f8c17580b7093e15bc33943978c462dec34d8f170d3a147c1aac18714824124386857c82531c2c16382c10f5617841cb8573093e038c06c87910252030456b8e3f0aae1e1c17583550d361c0406785230b56161427c8471084e331c00c830906da0dcc900830f155e25921aac4510d5a4184291858311e602041828e8100ba0d522abc453058a1c0435680cf1eea11c403584f8893f14a42ab84e4872f0b04163870b0b2e127c3c383970ade1a6c3c88701019e3e3c18b8528872f127c042870b058e2d3415d82c10b2e1eac2f08451009a1e1c3d585e1072e0c6417f830501021a7438080cf1f1e0fb43c7858904ae3d2c1b64319809a1a7438085c90676095c067820b06323f521cbc16f05fe0c141cb808111e6104c2c485830a5613ee74a836c82df3c5c28f818720921b74316816e893f1c2c16382c10b2e1eac2f0849f0d4e021438582c7169a0aec1608597058a1c043d585e10f0a127c27d8293181a0da41b885890d4a331475b46a59d2a033c2954293858a01343c280850b920cec12b81df0416020444c8f53052517262f08ebb0ce5127e229804b0d8e1c042e4856f019e11c424f85228b9313ec3c286230b72147c3638c0d06d20dc4380839720563adc2c484a707de2be420345978f5617842dc82390b2e1e1c5f182eb016e172435386739e2e0ddc80a8b031da20e745858f1b0226332c497461da34614aa2e4c3410f2215bc3568f170a3e4184824852b0c5a16547ec459796f61a745bd869b0c46) (q (ReplayFast.packedGroup 6 0xccc19a878105f20e94145c9fd0a79070e60c89e1122a225c49b89b513ce254407d822706660cd472b866f05f20e9417b89fc81e302a403e87b10f6603c42b9828b1006199c158817303860cfc763803905c317943a4848304ce164c322910a838701f405480f105721ec41458667062a0e1c0e1811105c22754709894c85c3199c15888030f621ecc5ab831d0dca0b845c7894085c310bc5d582e112910c76178894b0056089c1cd8e9a85c3138421786e517562c3c45688e91b361c5c38c8a0905c2165430043158562200c18e8d5b0c8a17943a48266838701f43d985730152199c158817310061ec44f089b51fa227645d58951067e3b1c01c85e50e92120c133859302a2324201cc00f002600e20b9c1c302e63d3a158c087073d0a2e15c901505da0e1c3808573019e2832114c38713b2279c1768af902532e4418740f1815201f43d887b301e208fc094866705620c541458229110e232448289ad1392258431287c68453200c1148927130e256407d82ed06620e6c015853b1e3908a640184e104522394454892b126210bc3128ac50e2e1c6417086010b2a28241cf8e9e85c313840d887eb0fb2011422f422989c2200c0dc82e104520ef43008f790b2a2822170c0fb07021b9417882e117e200aa1c0c0fb03721384401838105da180455183310b2a0e6c5048e350a76004c017883504190e060dc88b110de23b4106431d90060c7c42c8d5b02a211d218ac803126e26d44b480fb05da0cc41cd802b0a76003c009801a85630bfc1aa87871ea61e241498522825301f43d887b3193204a444788d1121a24cc4f089cb1362263c140c1b9041b13846ca85ff0c022cf42df8b48825301f43d88c990f6604a480a838705da083482382ed070e0a0443b88b911ea249c4c38991131a03ec3868331061e1bac61e875f074a032c26c8ab085031384031893513660bb46428b0f01f6101c3858c670661083660c891511b2225c49b89b5132627644f386e315f20c3c1ff80cb1c1a1e0c3ed816f83e62cc2094c07d0f661ec407880a90252411c1aa8f5302de249c4c381b901f6046c06087890a4d05be3d88c9902de30cc4d9416f86aa3d4c3d887b3190a2c3c38584070b720c5480087af06b236da094c915112e24dc4e789b513263f444ec80fb0a7a14fc6fb8e2105022ab2078c0a900fa1ec4078812902de0834145c9331362259415880fb0515083603e87b3041a27244b0886512910836106831d124225144a58941127a03ec37282ed06622c3c1cd8c50863b0b5c18e831912b221944c6431d924621944984319844e010c123420d900617942f382f11ef23c745d98d9a82df01f409487b101e21ecc80a8c1919320f7c591816f171e1c3427e8940825302a417f8787041a200c3338ca5063e0864094886084331794204808282533de40948f1c841b01f43d880f10f663264106894d1396341c4c7420d8c4603c40b7870d063105be4d99017132103c64f089b5132627645d989508153001c03e87b10f6617842f285e70f3e03c415c81110a1608640b786a71d021a6c75d818723c20e74808820d11761894372886b115a3d7c19880a90f060c741ed864c84330ae42b989cb12ee25848d0869d1392189402e80c1079214a20b7c2b90ae608640b786390f0e238c29380d901c60c246f78d1e82df15cc2dc88d7070225fc0b7896e870315cc1c088d70b723d7c09c85911e3e16544718b810c8e1914769885b072f0364294438185723aec088850b13c2236444b89b512d227643128e9d102e141c18ec377061e3d7c0ad8d0084330ae475d85730b7240541c38219063a1a7418780c10a4e34ac7e5431d863a474215cc5731d8a039419e8f9105710c7617a83770222142c38082b9202a3d7c18780a302b603545228ded0fe50ae62b980cf13e908662b981870d3a1c0406789f50a5240540608ed082df2e042ca915a81e301f43d985e1020e01f43d987b10bc216e42f285e70f3e03c40b7863911c636c410c807d0f661ec42f081890b7217942f3879f01e205bc31c88e31b621e1c175837705721b643688259073a0d2a15cc81f126624ac4728867124e0e74270842f0ebe1c5c59583d708b105be0c482b902de0c744b9897b124a1a9c49f80f7844e03dc66f431d820e207c49988bb0d4e248215cc1891b221b9453489c882df041c0b7821906ee207c499892b11ca219c4548e9f1262248c15086250bee38320b7ccad08a205bc10cc97312f625bc5d4892482df207c4938e9f1ebe04e469583f51b961642078c07d0f661ec42f080f0820f26b45a7897681e303c434e869b1e2e061c0b790490e1a041a078c0f10d4e08640c490471395086678b881f1fa5062649b89cf103e25fa078cc19030e31140838a850e1a2d0449f881f124101f607881890d4e01f4514880304321eac3d4802b056216e42f0870b1e3a37547bc421980fa199c4018a2903120e5c353839b04321e9c87e874906aa003c74f801310ba356c5e188ae843316e42f085e510c23a7c7bc8ba91e3903c60038189072e01f42f285e70ba203c43d4874b1e323a7c40f865681e306241cb869d03121a9c03e87a50bce0efc24f81892026135415f82b9009a0e0418e85d101e2114c10c8d910afa1b9449b8b2d13690866026831d093e062403e878f04ae07b410c829b22c2188c327857c892b) (ReplayFast.packedGroup 6 0xbc10d8ccc803f00b400f863f0e8600bc07885e50bce01f441c903716fa1a0c04e86d081e31d0c31f8c5304a6194422588911cf20b0c82a407d803e00bc0168a250e8618fc2f285e711c613b441c852b227602dc874402f805a009651287430c7e199c401830705c2320c01c8394803f00b4341802d0d1213940168689004a007c016802f0a4614a464c87011ea6030407882b9067e03641c9807d1472079c0ee829f05ce022404284ec80fb0c243c3864100fa2162078c02f0a4616ac2948c8f004a007c01680f104a6046c7c78d3b002e151208dc31701be1e1c51c8641082d03c601785230b2a009408a802d0b721a440c48c9901e100be3c7801e804b00b4344801f0236009415c833f0f1608a2012c1150236085c2918f5304fa14a40608c99003e00b4017833b1f1e34ec183841d0b261e1c1cd8473015a0a0414581cd004a0aae70d8960839b386c4b1402589c21d7c389862306922ed4643802507fe3fbc35e8259039a097c600881b06e61f8c146c1b707990a2e70d89668503386c4ac402fa3de0d045de80df0c82215c00d8835104600bc453885b050222ba10bc02d098247bc00f85730f1a143451487a70436004c7bc86571e3a3a7c64c8ae7003620d40178280823700b48f7801f0f1e14a4060811b05720cfc06c8217051621044288cdb10b10a2e6e48e1b10b1085e3c5801e8237148c2c28f530a5200b48f781150d220d0418b80df071e0fdc08d419185fe322c1c7828d06dd007e0168683003e00b434484e4803f00b4341802d0d22007a086c107161e249c40f896e803f00b4344801f021a064404582170a46323c2948c99031216ac060802d04a6022c083807d068e237c155828b056302143d7819d0a8a164c00c864107ce4152155c4ed16a637fc20b874f1e1619041f38374842f06440168689003e085c086808b193206243c487ab0f4e0674385859308e60a8e5b590ab1496252a145c70b050f1d7c5b58336842f00b412991830b5a16ac10b42538e9a2d6210bcb530e9e1e243d3401f805a043434885b90322022c00f8523193216540c480f1820e03c416b8b3d1cba25ba00fc02d021a17942f3869109da16e40c8808b042e41dc46f8cbf0236020401686410e9e0a843c48f61058619fc1f385910b2a3d4c13e8189020e007c58285fb0bf206c40db8ce2842f00b42f285e709da085c129800f0f123d841c987011ca23d4c24a425382360c2404086410f0d06460168683005a1a24086819104a600b434891ef01160a1c5de88df0c82020408d42879992179c2f28287060e054400780bf07ee0eec06e8e1c850f00b48f7811b07761e247b0411b8bce17942dc80391d3e195c08d8f1c84a71e4429187a3181a0c1c17f8f8e832300b40c882198e72291a0c8c191043200b48f7808b04a62ef446f864111463cc4453801b10b6214416b84e10db61d92129c78904510436045802d0ae604343488c8f0bce013c7188ec6845300b4260850d14521eac818821b2292004c6cd8d5b110a2d8400d42198d2200b20c8c10d011600b434486910a4616ac0c88bbd1d72237c31186410c8607b400d8c8710a1064629480c1193202b470d896112ba22c443788ed12460a044ac410d811600b42b982b90d121a442948c99009e030409686fd0f5e1c2c08680ac825b05cc763411b957e006a086d0ab0ebe1d84096918116c20cdc4a440f19a4e2522054c5230a5216ac47180d90c8a301203ec05d20e500e62f285e7002500b6054807d0f6200b42f0855914ae380c284842701e200e41518f03050e1a9c00492010776310c3858402807302a401685e114ae01f43d8850901e2380c21380f30ab21ecc30482b904a600e47e0869d032233343c3841305d62cdc060811b021a259208dcbf509ad02b670d89688073380c2ac80ad166e030401c40f19006199c1708008807300e40788e1b12c903c670d9090815b0f848894039845225a2016c02d0d3602a40168fc100fa02b44018ac307e60ac417082ff1e3a0c541c3869d1f820ac440187b305c21ec456183070026006c17f83150072043c1758d9b05ae0c6442b857302e62f4409740ad805a01f43d887b3015a27844e589df131e1b74270869d13c22ebc4a640ad805a1a7403e87b10f6600b4056901505da03c408d86dd1126235448889b31322253c21782271d360e8c1d28b290a361c5c71587ea8237197c16b8361139a2cf44c8410d85da0e1c8308a0c81e326d47e889e712a218b459440ad81523f0403e87b105fe0ae43c3863b0d3a0c7c363810d153900b607880a900fa1ec43d980ad1006199c158811b062a0b8417888610d2e1a9c016411b80fa02a43d987b101e202b433382b110060bfc15c86a70f0e3294311821910c2003c7bc8e9f1b36324441a882301f6089c5a083350e320ccc1d2878105ee0be414540ad8ade326405682b90d4e480408d8b2312c9046e60c811b0556253c432896685571c345a0893d038733bc1c3812985da04a208dc9d91e7e25a2056c3450e0215bc05680cf1f1d02b664c82ff0d4e1e1c0e180ad111e234449989cb129a06e416b82ab056a2c1c0d987650712338a056c04b183215bc08d864907d2328426980ac8237012c0e481df063a25244908945129e06e407d811b173202b4060842709a6328c645431d844e2d0438c870d1126244449a89b301f6))) (q (q (ReplayFast.packedGroup 6 0x1634226819b14d502e63a580e8813b007c04e801f0bc2174400e85b9004a265460e89d113c626dc4f68803085e13844c0845f232608fc17a839d1232226c2fc859d0b3e3bec3ee87d7066203ec0224025804a007405c85a50b1623ac6e98172845310bc07d8b131bee30ec3be87810a0e1c5c3378a2b074a28ca05cc173003e2744012801d017234744c0855b039b207c49c40b982e6007c00e8025000a02e20b9c01d003e001480c413189c2018a05cc01f0f7e303c28487ab176229247df84c90aa6156c14c409fa1b60efa012c01f004a027600e8004804b007c00e85e12031007604f8681003a009404f863f0bc2314c04e86510e86007c88980b90b5a3d4c6368d59030a2f8c346912a817304c4629409f803a009404e85e1013e09a42d28206813f009400e85e118a602743289113040e16948928a730aaa0684141409d8e8618fc2f084c104ce28bc7364025804a1a0400e802502e61d343a781cd0bc208a400f80b91ea61c2c31b81090cf6394c2c3809f0422198c36c809c845318dc3c3858b0b1a453414580bd23063e2c5b141cd8c6e1e1c05c85e11f820c1c0e68184804b00742f080250e72310c11480850d1a0ad2114c01d0452009439c82e7062a178412943158b560c5432086770912394a18acc4309aa16b42f0867f088e46242a242e7804a08a400e8739188617842c58dcb026108a6012801d0e72007c2f084c1145e39b422485530a92156c4698f270b1a40042d581910d1a41c20e2c14d0a8905ce00e80b902e5009600e80b9004905ce2f080e8817317848928a731ba602e40cd8449088e294401f807d2062310a012c01f003a1784114401d803a00942d285d114e628247708c53033a112c26a8890804b00743a18173004a04245884025803a00940e2826998a6042409841c5803a28943a1863f004a17942f388e313e6112c8bf8109016e14aa0b9c01d0e8618fc012817318a61e9c3288207038a112c44884d505861a343b7819d0da240041348236840f1d0c0744173803a1d0c31f85e50bce05cc10387430c7e0b9c242844b1122135415e886905e31dbc36842e78c7e0b9465382bf10d1081e2f285e709da007431f874311c605cc012801f092e112c00b84851b6610ea0eccf5f130103a63d3801f0f7d02ae320864300fd00760ec8025003e007431b86810d0e1e1c08480ab0b5a16ac2d280e90e9a16947a9878705ce1b643318769040e027c05e830885cf1c2c2d2809c81d3007c16e87af056a17cc5a98bf906563e4a055c01d021218dc3c386870d020764012801f0b16163405e8131230614ac29187af02861c2c145807f08f601b4055856d01d2084433186d913da2dac4a9428b803207747a6849b0cc5042632e80ce803b0764012801f02121ce400e868d0f4e1dbc06781310b2a3d4c13e828b077e0ad6043819d0a8a164c00c864107ce39da145c7390f4e1ed400e839b056a26dc4f489db1302189c17a87830a660cc2084c01f05161694084801f03b20a2c2d28c0e85bb1d3c607428b803e0764012858b08e6372c145870b13d227b448f89da851704c43d741d983b21a0400f85d10b720a2c2ca8f5304fa307415ac2a11136237448c8995136e27a44e889db0c4e2cd42fd85f91e6606dc689428b803e307414582b51a36033a15ac5e50bce13b41458081003e17440128a1f0f410a2e00f85d103b21a342f38025002e0a2c6fd912a8517033c7d18e2502a508ce467894083b3007c2dc85d103b208c62ca899513a22e044f641d983b2007c60e41d98bca179c27685d1004a007c0ec86410c6e0a4c3d08a1f010107663a785e50bce13b42e88025003e08c43c380ab089607648bf4231804a007c2f286b30e0208cc067844b07ce44720ecc0b7017a1872055c017082637ec1844025804a02aa0b9c5e50bce20e2055c01f02e61ce4340868d0156130400e87a7077a1ed43b780cf03b23d4c2d581e90462190c14585871f9e41c4155c0df03210a2e33b877509a2441a118c1730e7202ac00e83bd09821a3441c8231098a4372118c1730156415c00e41e98c8207a400941d98ede033c340868d0b1616345168dfb17ce05241ac836503b2190c7988851175a21620eccbe71072320c26284791f0e01b40ec8f6c815705cc00f85e50bce13b40558f530b0608c460e828187761abc04042318e7219046e4803914fa098c16e876f0592033c33e83ec8157179c2f284ed0ba205cc00f8231183a007c61280810ede0c1c0a88ed5019e0fdc2448dfb015508c60b985d1003e372453e876f019e37ec32087870a560bac060802c82e7007c0b984c1046218dc7e08787060e0a042d28c0f0e9a22940e6c01f03990a063c382ff060e007c860858d0a56148c0a4836301d21eac2b687be8463007c359817309820a042d28a730b1628b40a78f49051613b4118874d1ce50a2e1af91068503007c0b98229981e04263858108842f1d3488341cd80261efc5144173803e307400f85d102370eec8a04109993202764ca89d1161e27b2017c9e90dbe276a016c96b15760c3a00fc01f0d1e00b200fc02d003e12d42f0855914ae380c224844716f21ec4017807d0e86289462982eb21f202ec60883c31a3e05cc08486910f161b640278137018241fc70d82ab0502341c49e407d907612242a280691a4500be01685e11c06111c224855923de) (ReplayFast.packedGroup 6 0x744ed89a7023726540178401168a27a2012c025029a007404d85e10236401c4f389d912fe189c590411b803a0094013811b139a1a3c00e802713221a444a782d719322cf208dc025003a009c2f0809b023616e40b98025003a0746347802682e71d3c0b981af135e37644c341af873a0bd40bfc4ff0f060cbc6df862315bd05ce4b78dd912f1046e00e8025004e268c08d814d803a079208dc99f0db6267408d868f1309046e2708691175e250a012c14d004a27b408d801d134e17844db84ff13a2179c2dc86370d0a15ec4ca84e10f0e2d7449c8687009e05cc0d485fe82e70c0c087812f062e3b1a08dc01d0bc2046c0a9c98113d2276c31381d1134d0096012814d93d227b44f1801d134e16e42f089b709fe14e421884331232226c25d412d85960752012c025003a178408d89e912d626044d382ef025a1a144ed412d936e02a627f86270f0502760bf89cc804b00742f08025004616e4118809c813f0f944d2409d8bca17842f3874f004a00743df87a907360b0c04e86370cfe112c1f38591027241b204ecebb013a0a2c4db8d53134d027627687850612125c00b844a804b178404e874f2031007e11c8592803b009400e801f00c71a2c002402d9d7600b201fc7e911d9009601f85d1003a29cc2b48025016a3782012c025007e1744539801d1bae16945048ee1013e007c03183ef22723c1c629803f003a007c6eb8c7a80c7018c01f409f810a1d2c04f80810c8e04b201fc01f007e02a40a683ef003a106463d40a9807e0fbc00e8419004a02a400f8c7b0bca179c007874b003a18fc51288e3016e4072054c01f003a00fc20c80a922de053610380248153007c012803f07de007420c840b0152179c2f28c1d0e96020468f86d913b633bc4f140a98bce179431f874308c645fa01fc025007e081c05480068173276c55789e28153007c012803f015205ca055c087090637fa054c0b90049027e042880302a500fe01285e50bce02ac04f8f530b0606bc054822f0072090c008800f007e22440a6422f804a160c0d78f530e9645b4471805b053618fc3228b95029906be7a985ad0c722c446f78d470e96239a054c09f0152007c04f8585015617840128c1d0e96238c3c286450c8e02046648437017d02a62d58025003a15c429480d904f21d2c471864701510536012801f0d56307404082650c8e0c04117412d80d2019c62d8709090a45a204fc5e1015600742918571003e027a055c025003e200c60e409f930226dc5968938804b00740128dd70e02033c0128063886a0072012c01d003e0094096806313da02ac1f78419013e276c60c8bb48157007c096801d00c63ad449c8981103e274204fc01f003a0b74205809f0b5a02ac1298c168157164c0d7814d015632ac03f41af8b26094c7db409f813e455a031c12d004a00740318685000d018e00e8455003e142c64c89e913da276c13189e30e1a2d9403184ab035d098e00f801d13b625ac4f489ed16c21a4c4a94239898a0f9c2a2412d803a007c09691950d0a0072096c025003a115400f850b13d227b44e889db0db604b44f1870d0ebe13640d7c627176a0a04525412d803e1304607870b0e9a441c0a7859308e6292a012c01d003e16e4012841913a204b40d78eb5127208e42ca8b728473007420c801f13d227b4295913b0d0a11cc36e8b6513c506be00f812d1302307415089d113da237444d80250b7200744b582ef047216547a9827d06fa098c0d7893884c710642b88a0c8473007400f8d930ae209b449c412d803e17844db89d1003a009420c812d1d6a09ec279412d803e30741dd801d004a106411c8c0d060e098c0968f8e84f716142d58f53003a0bfc0c882ab071e0fdc28e82798bce179401c80111809098e2c1801d077609e423388f2825b007420c85710a52160c2f385e1003e0eec13c88f30d3e11a45c9812c8473009400e84190a56364c2b88d3b0b22098c00f87bf0471098e2f385e5003a00e40078283091108e600e8419077608e416087a8847308e414c4025803e27a44f689db0c4e05bc012801f183a0a844e889ed11ba226c2dc801d1d6a24e413185951ea609f40d7c5f90bf606d40d78ce284c7009400e8eb5003e24e42f089b70f860ad4131801f04db26042f08b2d136d098e00f89e913da278c38687c320ee276c36d8c1d07760bfc380875f09a6098c1b883690b12129c75b426384c609b4036827b11490ad67a4878705fe2cb44c04025803e27a44ed89ed0c4e00940b7c3ef1769009600f89db12d627a431389d1183a178400e84550a160ad47a98701004a26041be816f22820e4c5cb81ed224d00962c1801f183a0eec0128c0d04f21c2c3a7878507da2a7c4f142b5803e276c4b589e913da27442f0801d08aa142c15a898116c2254c170816f93b627b436d8627136e237444d89e315f2193c386849307ba10140b7882485c31a4c00e42b5803e27a44ed89ed0db6307400e83bb056a0b84160829885c3007c04e8c1c856b189c11c8ed504b211cc35e428191f620cc68742798b0a3d4c13c82808533148c29585711a7613ea0b7c62702de3342145c6230f0d0a0e034841519b902761dd9108804b0eec00f9108803b009400e809d000d0096012801f100605ce0b9826985e6441a133cee10b16163423f814318da44f20b9c7490906293c17040e99dc2)) (q (ReplayFast.packedGroup 6 0x14013802501320034057873914061c2c0f087ab013606147af8139003e1e242a4400d800a0074013868f0132009400687ab033a098400e800501360264012800d0f5606742c68aed1e6a164c23980870a8a006401387a70e723264385809f01560bd41cd807d0306008c3488214801b001400e81d10019027e4d2809f0ebd003600e802501721c2c00287b11932026404d80270d221e243c586750152013c3c382eb001a11cc2c9883b032604d40868188801b3264151800d136902e60028099004a02be043801d0562009a04cc099000a007404d807d077d02a64d280a908d502ae7f9897917ca25ba054cc9910f623e445e899d1332268c4d2899f130a189c3888bb5041a0ffc0db844e8133001400e802700fa00943d587af0f621c2c3a6868f015d008e011809901521a4456084e90c4e1ae2054c33d0652030428984ff200e2c3c4c34099935a07545b340239346269448f899e800b001401280a900fa008c0559107017229ac0d0809881570074015874909062a0c50480ab028e2bb42db819f0ff502e603e9107023602a44e880231302001401280e901721ccc13380991236113410181cc8173046c2138025181e1c2c05c40e98046260417a807d220e046c054801d134e001401280e90c7224e410b843d1f36352c4b5411b8152008c4c08005004a314c3a1863f154e0e6c3df837705ea0d2c12c82f08153008c002802500b2001403e910713a2008c4c080a914d604140e640a98046260417a802506ee0e741a68139003d008e03e80250236008c11882688047046c002802301521cfc1008c42804700140128c0f0046021c3a684c9099a42742c981510ac9008e0128c0f00fa008c3aa411b800a01f400e811b04d21d242418a83005628d4527814902a20d9411788a48237276c00e89a7000a009401780a9010e08dc08d89e3185a26541038565002a086a08dc02500fa001400e89a713b602a411b8087191a07a410d80150aca046a11bc9db087e046a118c749101a303a100c02504023f04240821a845f31b450b421b80fa009400e8083145a2bb413b86a90e5d0166644805881d30bcc00e8105040629ac0748bef0899085e00e85811a39080e0828e6283ff2a144e541e18342067400f8a6a830b25dc4be897f12f23b244b7417f801e0d6a054c00500fa009400e821b04060d6a011c005004a01f410d8537077a40c40098184800b009400e80050152008c3a187a702fe07843df417f800a02a4012801d0046314c32887430f4e01f40bf87be83c3120c31f8ca682ff18fc3a1868b0d1a1dbc22586d1112203f60f082368153001403e8025003a09a43a48483149e281c2c98aed0292054403688a50c8a149204cc7af1c661eaa006c9e701522762005c7df0fb61f2411880fd1bf1001600e800b134e27444db89e3045e27a42cc800d0c962d9c04c800513d9026661986dd108500364f4862d09fe166446e889b13b6026439180a116ce20dc6878a4a8017009400e89d1136e27a44d385990a6e0e6c005830b001a26041bb8b5b136e237444d8b2d05ea0d341a5863302b6028c12e87ca801b002c0128537073600744db89d1134e166403e8f33077a441c254823913d213fc2cc891911ba226c4ed802f0c4e028441b87eb16ce058c67c8d0f0fbe096c35e400b8cca00744db89a713d213fc4b5800b13020bbc6688c29073a189c31a81fe801700744d389d10b3225ac6c489b709fe166c55d80251e66246446e889b042e1ce43d7839b05da3a6c0bf8b15001a002c2dd8d2e84c7190c46d425382921c1a101c203029e090e00c8544847318dc5de42178f7e00943d3807d1452085a117c433045d05966e08a8b0ec21d7c0b28ab084631f9c3e080fd096d08be2dd8dbe815f003c05741db932a10044ed41d5933a28044e440af8cae004c0088f1d22922214764801a80fb009400e81d5004e026c785874f057e291c3d380af00fa18fc7de86d70d061e243fa849b0e1215342c680671a4501f60ea8025015e007401380850e9e026c78582c3029a1e9c044807d017b1e242a640af804a021400e81d5004e1d3c04d8f0b0586053404480af192a2242057c089003a0754013874f004a3c2c16180850136053403e85450d1e021480f80890e9e3c2c16180390f4e291c27686910102013c3c580bd0c2a236c0c48b6903b602ba0eac025045e0eec4c08377058e303c3d3839b05ea0d3409c823103aa001a118c3bb05860b1c04280890a8a0534003422f8f561ebc3a087be840f005c61141d58c7e1dbc7de41af873a25da04cc9e90c5a13fc2cc891911ba226c4ed8d5305f20bdc05081730fd627f404c41738b7e39aa0a6c0170c8219fc1f38dfe807318dc7b14025803a17842f285e7004a361401c8f79001e00440a680270d0645246398c090d1e3c720a6cc1d004b00940a6801d004e1a440b98f2d100617842dc8207035e26d472e8944835f00742dc80251006053401381731e5a0754103801d004e1d2c0d7420792ee42a44bf868f170225ba0eac01d029a009c01281731e5a26943488943100639744b84173803a009c31f874b0bca178416182bf11221b5c3478ec0829b00742f080251006008c00e85e1004a200c2dc89b7134e260427f89b70a720e742138dbd1121018e1fd887d167d009600e80250916018c002802480c70094340802500c6) (ReplayFast.packedGroup 6 0x9762a685631db5096e251852284b3148c29384a30ea501ee17f815507ee0f14549401b93ca004e00289be8023441c007c25b1f060044007801300f6006c1d3889d0f3101ee3bb80130022003c03d86a3109901ee12c800f0022004c6088f7904ba45243408861085e096c7c1807b165109760078011002609646088f790d12218421786a31756366a12cc68904b1096e002882a84b3009c41542538f221a8c3de424d8a52128460f42438b3226a211cc0051311064e1808af11f16064a11bc559067a02f40728e5484630aa45f2422f8c2e187c115c1750381086e02d817b0c8a12841f186c900d90866209852b00b6198a10bc901000a2472107c5591d5a149c0c2819f1e4e178c2a4420782120452101c6e51c2908062b58de083d3001449641e180ce16ca08fc1b901f6047a0edcad113550766305800502190746589892c839b0e9c70f41cb937a1b7c4e0410d821a266a0ddc0c10239067e0c28ab9010e3c9a0c9c1a30a9106260c18f26830b15646dc8a568307021c0d18ab91c0502ce2948f8f0166005c52b91af0a9d06064f882ed13ba0e1c18681f90d4625520bfc573072d058e0b189f082e71b9c215416382c6115400e89a913ba2474470889f13de0934372864d0caa1df4315862903f6284c28a4163870e26a44ee86a312aa07e47058a5e82b3009c4e3415393ca089c632414d834604d20a0c78507d904f64df89bd08ae270a09ac5ed000a17c208dc0050279043627f89aa81ff0a244dc40f1802e043a074c4c3099e187a05ec0e7067a15cc7a8813681731df48cd40af8a9a04140bf40ab8d22009a054c78105f20bdc29e817313f9026604d89c680c7009c4ba40598bae2cea01dc3871a2100e61c383a71d1d00ae0028974801315242a785e90bd602ec01d80090e962a82011c7490e86113200ec9a903962772006c1db134d0016002800d003a17443d980270f4e1c2c76b82190d221a0c3478c99004600ac4f389d91596264a015c01d000a00340138ed70ba208643d987a70e161a44341802319321a3c5b5894f129637644a0402388d62692006c00d004600ac00285d1001a2c043d387ab0e96441c1de80068057001401582c500720014015800d0ba2314c71c8e0100b2211454d4059800a00ac4c087b513da39744a98039220e26dc00680050ba2314c00e89a70d261a1c4ca89db1812165477f4039800a00ac2e88007000a00ac4c087b513da003400e82f5073a1d2c72e89530ba21ebc1508377134e237444d86b50c7e1a1c7de869313b6076c36c8f5f027216342ca86550c9a0d2c0e7877d0c520fc428b881b01461f3a015c00d100609a2011c0890046021c1df802a8047120c3a480050ba2293c76c85931de6442a006c023001a00e454489ec807300340118087000a174401c8a9701721e9a01cc01d134e26dc27f800d004614344f489e30c5a01f444d801d134e27a400680230a1a26dc4f1905d05ee0be41a488dd0151008e011809913d200143da89ed001a021c2e8805902a200e405584271732278a011c0050f6a27b44f4802313c6018c5fd895280c7226c00e89a713d2003400287b513da26dc01189e320ba0bb44b582f513020bdc17c82eb0e1a1b7425488dd16ca186412c806313b6083c05e838f015d02f600e8c011edd02a636e870d0c3205041158a151711018e677814119ea343a012c18102b206ea011c0050ba200343a687af073600744d389b709fe1ed44f684a913d2246446e889b0bea1e4c011895305ae009417c82f705a2058403189db0d0a265441880bd0fbe03fc6fb87c880c71b7437080631689009600289530ba200343a687af07361ed44f6801d0952269c48c88dd0bea0cc41978a2b02c603fc0544023800a00744d389e90f6a03a44f6400d804600142e89107001a00940f08a96804b008c883800d1452260417a801d134e26dc27f89e9004a355c4f14025803a269c4db84ff0046441c0068a2913020bd44f480050ba21e9c39c89ed06ee1e0c31388cf13b61a1c4a9400d8046441c00680990272053c0ec400d93d200744d389b709fe00344c0802517d2278a012c00d130200144f487b513da1b7400e8377134e26dc27f82f5073a1e0c1a586b701e100360868023220e0ef40a78005003a27a44d385d1004a0032086c005003a008c88387b513da27a42e883bd0dba269c3d7870b01e32dac4a980e98d0e1a4c4ed8dd9132902be00285d1015d02f63ef87db0f9221242e58d8a817329242648fbf14d6164c2b088d2815f3acc2c582530b1902ae224803881530b5c11181bb07a1008e00285d10046027c055801d0152269c4f489b713c6417c4c040aba1de2a5a054c0050ba2008c1dd87aa813f1d3c3d340238046026409c81d9004600143da89ed13d21b742e883bb0982310c4f1870b0c5a1ae4239919d109e109c5cc4099800a17442c6801f0c1e152201cc0050ba20d445354023804600744d389e9136e278c27f862d007201f659089808073008c4f189e9000a1ed44f6870d0dba18b400e89a70ba20094792902705da1ae44b5847323663ada012c9e30c5a0bac8134023803a001404280890ba213043a78f0b0586053401c8152801b090c1fe4005800a009400e8027001a1d0c3d38c53013601f470080bd003a0014013868f003a00140128027001a026c078400d800a00740138683003a))))) (q (q (q (ReplayFast.packedGroup 6 0x25d2152c361133909963d98243077a0eec1324233846625ba141c4e1175e251a136cfcb1c6e0a240e8c42f03a1090e3d987ab0f521d2c184411997c6329403f40dd8ab2015e32e8c8e808f1bec00281cf01ba015c08c824304da011a121c6830233046402b86f301ba073c37d863904da2f8c1ea807f17a616e412189ed13a2269c4ca85991701090e2068fc2841f090c4e9411982321bcc06e800513c627b414189f08233001402b80dd039e1bec211863901da12145e9844720ce2df417240578232001437981cf21621a0c02b411980ae1be437d8ea280af001437980dd039e04644f789ed12fe25a434e80568233001406e81cf1bde04641078005026e15cc2ad89f113c60a0e4e88f13136d046608c8005039e083e01382828233001437980dd039e1bec7a982831b62083c00283c71b62001415289d3137204644b642a5800a34b44c189771e2625ca141c9f1130234b44f1426d84da03b631c8be307aa01fa06ec6f3000a073c06e80ed13da27c44c089e30e2a001450289f0828f051c03f40ed8de6001406e81cf01da0f5434390b084db1214209826c81db037437d8eb301da01fc77085b9039e001489840ed81ba1bcc0e78639000a1e1c34383032161037637d8eb301da005406e40ed8df63acc07680dd81ba0792076c0ed06022b0a076cdef0d06009c7258201040e03b20e7c1cf0506026a0e7c1cf0b72001486742839bde052437d8f530b22121411bc1bd1585073e6f78149039e0a9415541cf9bde052453a81bd0df60ac40e7807f00b605e421241cf8562120c2c9817102a201b423b807e837b0c140e740ad8bea0a0c7ed405f80be0f5c02f89e1015a270c83089d90c4a0f220cac61b0c42176c27b413781c616b429340ad8ae614a406083f90159043e072833d0ae6013c05e8b9f05ce065409b817f021e37ac181841b1c4e194c192417f846e2e2a09bc2e7067a15cc5cf819502fe3e5408741339b962acc68d86ce822f0a0c4f7405f80be25a41fc805f12d21a3c19e83db0aee1a44027868313b2264c08b89a5200e100428a80c1026e04cc0de810f002a0c0c46d43db87b60a0c3de43f98572270a02fc05f134a0f6c14187bd138615cc1facde107e7030470d405f8a160c2c14189ef1386017c348918c87b7045c14189ef136a0f6c2bb8ad1139d0f6e34189d915ae25a434882ed1c92254208bc68f0506159c1ed8ad70d22013c08b8237867a159c76282370c262e7a08bc567020627bc7a189c3022e360c4bf43db8ace27bc348918d23de040c47b8f8b0a9216e43bf410387b619dc081854e87af009c4e142dd81ca32d2098c56f053503be34880ab0e021a9c0678005022a215464c80ef01fe0b744f589ef13ca04c44cb42dd9932301c16e90ab161e278462683f3122503be07789eb07ae27ba1f9c5b9084e380a1f6c55904a50fa61d3896c87cb2b444b041c5838a164c8458f8e838b005c04381c487bf274c684895487bb27bc4bf89b50c0e24da1edc6410c8601fa1ebc997190a279204fc7ab154a027c1d7c3bd00210b0e353867884770b0c11d43a3932e2f944ee439f8cca0e5e09d896c872b0bb41d3832f044e251a01cc2ed00710dd63db837483830704115c0e9098608aa1c9c1c10703065c2a841c18aa205d40e043759d0a1e421b2c5e91ded0d864d2892917d626121afc7490e9600421adc62d138105a6270816908710d663be8989128e466c4df4351938e251c4ba8dcf137d02fe05f807e84bf097c40d8811091905d62a8806902ea3bb21a3c005128d0d164a786df12950cde00289bc8663001c4af432b92ba257c2de800512d90c7e4b6831d800a257a0ebc0e103ad0c6e5f5896e8633069409a431786020c0c03f40db81b601fa184c5db06110c562678134861317740084307895a0fdc0f381cf860e01fa08cc99713de138449d898306fa0bbc185891d11c2227c531830f1bea030429583ef08c2116408c8429085a17fc29887830b1e073c1d7429b8f221a843de425d8e6a1cdc00842158eba11b44aa84b1175d02263e283f90fb9020e17f836e80f70bfc03d8a25010501ee17f808904e20fdc1b482c711a601ec19383230cce1e1c12e8215053619142ac806b19da026c243425d81120bfc33387870a9e085414d86450a8e01ac2438cec80f70bfc1fb827106d2234c1dd8085016a05b4075807b0ab2329452b85cd0cce28da041c2ff01060c84191822106d20dbc0ce83090021020e17f8317044209cc19387870c8a01fc8bc80b506d60c5400881a504ba020a18ac087062a0f1218bc36906de0b140ce88d300220c562f48bcb0f1a1532184c0b502da03ac0aa85590bbe3ca2179ceb70636149c250852885e3038c0bd852685cf15cc19e80e502650b865598ef31ea63ab216ec993131a115c4c742c586de0da40ce83c4856b274c5f589ee81bb15ac15485271b1e037403f42b19dc228b403f42ab84e634c2154cf211ee50a8e07385b10a4d064e31b8ecd17c6064a150c93b0e1e24d214dc29b0429064e0c983012111020e0d28c1a81031c3c4f6407f80fe020c04080108287050c2c842998e7a1cec008428b800a26aa144caf512f50a0e00289c2850300144e2422b8456185a13dcf531a5109e62f585e9002109b67a9911c84d300cc01a8c6484cf1e5c159879a84cb00442ed8bba84c3404c3d484cf0f55) (q (ReplayFast.packedGroup 6 0x8e44da89e1126e264c1d68be112a21a744ec42398aea0cb42af828b07761ecc18487a704ca1c2c0028239073e261a11cc575065a157c13280050ad615dc3c981d904720f1c1d789de878f32144df439f937e26ac56389c0851715d4121828b073e0cb41b283b9800a004c4e183b9138108e62ba8238877332144c443af93222f7449a43958f660e521cfc28b0aee00140158b2d12590d963d98cb906c90e567b0836586121eaa145c55f05150cb63d9809f065a0c221a2c9691cba24f2062c64d0a2a031472741ad8e7e0ebc3d5419b8b72380a017c02f193206b4350819a86670f4c165877a86370ce416e431989423b4a172c3ab0f7106b601781ad0395088e3d88cb906ca02ea0ddc0cf022906b664c86a3000a330c1d38223037606b417280270ab230641a28227165229c419a41bb88aa072c0028cc3074e001466182e5004e2b443cd81bb0b7204542d29084860700144e0422384460b9664c8689005d09262ea85d9002108c62f185df0021088e4ea86df13bd06fe2d78c1e8377272436f89cc835b26cc36f89ae8337264436f898c82d305a40cd801482d344fc0cd801680cb2ad43948e9080c71a1c08d402b860625fc031802b12e21a3c4b7868312f21004032823082cf131c18c402b80c61a4449f802b12ae0ccc031402b80c600ac045c6910d1e043a015c06302d21a24045833b0d0624fc4bf82d70bea2494285887311e222d44bc8d911f3a2ebc0d984b1035a00ac1688167104e1f7402189fb04462dd20b3c06309ba059a015c02b039906b61d281ad07a105a603181690d1225fa0b4c92512ee0194031868f0635022e031808b0d2224fa045c08b124a00ac031868912fe25dc0e68e58816322043ca81688117018c347896f0d1225fc492887311e222d404586910d06260c0e6893f05ae010c6c887990e361c741248baf07a2058426e8f7a80cb02c403289710376255c70d80c1040225d20ddc0b100c601944b8856b0b2a06ec762819300c601944b880b1037616543478ead1b9606fc4ba41bb80c601944b880b10ad61a4449f82e50f66260c344897f0b2a06ec34d8979008225f456785b912ea3b846f0837b995a01fa0ddc0b100c601944b8856b0d2224fc4b7810f124a43c4021897503763782172c06300ca25c4058856b0d121654347896f0d2224fc172810f124a06548788361808606ec29341958ad63ab41518e07093a0652199c68312f21a24101897e816302c44bf83038d12018a180c3f30a4d05ce2b98bb8816325dc01589830b3e167403180b102cf1a3c4b740b192ee1384180817300c621cc47888b50162059a180c45512ee1c6c287869100c501962cc806482e7170c40740b189c22ac405887650e3a1f9c0b9406580c61a3c03241678d0625e2032c06305ca25dc0b3855f12ea17340328549088e074417e416780c61a440b342fd862e1e1a0b3c96f00c61a0c49f897300c625dc344897f10e623c445a897902ce1ecc4c185a30b42364454682751f3a1f7438e8c3513f5059e4bc893f05ca25cc2858ff30802018c4bb8de9124a0bf4344897f11e222d428a816700862b245998d4309ba21f217ec0c50a290b96031868312f21a244bf8691127e080c4ab406392f6018c172897e80c71a5403142e5805631844c1424b8c7601fa031c02b05ca25dc12580630ad625d4173cde1022a1694871424ba0420b944bb87b700c6260c1258ace85cb0b941dc40a981520cca172c06312f240844c1897b0d4624fc1138aad084e2b8470142a5866a20bc56742898f6619e2141c2b9004d09d637481f71ac109b606080be849725d42dc8ea683cf170c76e41e39aea193c32681f30111074633b8eda837f155454d85cd0b4a2b9483e419983463e020cac4f7097e17542a4418f9a9e0dea0bcc7930af105560a582fc81bf2f340de407f81be01fa0a2c14500fd052e0a5807e81b3036403f40d781ae01fa0a8c15100fd02de05b807e816b02d403f4017802e0552085c0170215005600a815482eb1a740044165931208a4496414d874e379a097c05f126d0026023800905ca1bcc07840f781ee27844b48feb12a103de6f3861081e3271c4df8395073d00f602f8969126e39ec4d24009808e03c400484db05ca37bc0ab86f30db218e434d878705d6257c01e892d1cf60a9201ec05f13762c14532828318d625644a0838305ae00f206ecce90a9102ee13c8a19001d015e3858c668047341c4c440098d36011c6f786f90c72015c3c38559191e061420980bb182200240f38f1100461b5a02bcdef008e015c06e857301c6013c13a8def008e03742b980e31e9d03764d58359131207444df405781e2011c6f7869b01ba013c02b87ab0f5216e43858749062a05340cc812f135605944c7892701ee25020b2cdd5137d04be0718573025d015e34d80571bde037402381651c6e0d64136416585ca18e40f187490f4e131c86386d680af37bc2b9805681e30b946f786f90de61ecc078808b0b6215ac34d8341037e0652078c26504861ecc0238def0df21bcc31c826102ca06fc2bb869b009e05d40ca85d7061217743d28179057e1b5c09780f1090d059617282651d761ecc6f781570de61b6473e855f0f2607643d985751c6e0a240c38fcb0faa092c2178af70a7a16e4257818f0f4e1c2c0b242e58d3a011c56182ff0de6270c4a382d719ce) (ReplayFast.packedGroup 6 0x1c3c4e340239386045c341820b0d2226ec4a38c99004502f619e8573017a0b7208bcc07022e08ac00282188457218c4f24219937e1c344e04117980e045a105c68f180e045c3478c0704160c0c4f5420b8d1e301c386801a825300144f7886313ca1a3c0778c990e0204a40dd83de82530014077809b025200aa104c55f0a82153c2ec903283e30ad44cb41e98c7e1e1c18b8485088e0b540a041bf837e084454385290646104c18b41bf864a0ca43c28219062d049631e824a81e324f40f480f112ba0c744b683e9037e1c2c4af86891afa18fc3c381250056026c17081bc824b1e1c175896d0002157c53c40f1924603c44ad831d0d1e25b456889610ad61a244af868312d23824092896281e303ec285895f013603c20f4c1e9004e257a0f4c93d12ca07a40f889630d4225a48b2831e83e324f41a081e912ca248c4ac83ad12ba156405987910d5a1dbc067895e83d3259411389230d362564021869516ea25a20dfc79307d21e62095c12b1381067e4b6819593ba05960b289ee830f040c2af81870a82153c2ec81d11e4e06fa0c3c1870abe37920c3c04d020606541f08de3033e01a433b8186832b157c02681030166323c33b8447030f01e405b8786809b040c2af804d0f22065419d85af0d5a074433b818683a3157c2a0854f0bb207067939033083e14a2026c55f020601342a0854f0bb218147938e2e825305ac4f7404d8abe040c0948f8d0a52148c2af8f210f1601347948087010a07440c386ad089a0d541058019005608f412b82cb19cd061e22382fc8253040c6f183e10b5e127418b81290baa07443c341298abe0a8c52b8add1c85040e2af810315ae0cf40948ec51f2a039430986050b5e39946f18e028253040c094869d0d06009c0c3802b128e22ec4df41878d061a7402f8013004e2efc84c8c07128e0b5c80789c08253004c094809b138e061c08186910252017c0e0809b128e010477189c08383026c4de41878252026c00989c7030e26f20c6cca501ad061e04d805f02df115c4df4129802604a401389c7005604a4013805f0742379a094c02b00be004c348812902d739744aa41298206157c56b833d0d22013c015855f1a1603cc0944103811a017c00981030d2219b4176816f13ba265c4f283870dca05aa0b7c08d0026040c348866d05da157c73f416b8c4a0c3c0b180c10c9a0fbc59b4103811a017c0098103005605ac1bc83448207040c009808d00be05ae4ee896d02cb080c4aa41038abe023435681030abe35742238ae10a910496020896681ef18fc6ae40f19dbe00aa046c55f0d3a013c02f80130d0604943c5812901e202341038009141e18c407b816905520e6c0e6815385220db2046c683002603c41cb808d02ca426431c8237070e0bb4209815282cb1a0c103814c82a7312433140f180261a0c01380f0825318342a641258d06157c34e8013024a2a6c07841258abe1e4409281290b72154430f84bf0a8104a63418013072e004c34e868301e62b3c0a98954811b00ac8e38379072d004e009808d0d2a017c34e8683000a04a44df800502572fec4a341298606004c3d981e90d361a0c34a8265048605d431c82611f7a04a2046c01303d21a6c3d986830d2a0234132824302ea18e48098fbd06120e4a046c01303d21a6c3d986830d2a02342eb812b077637740e0412b83d21ecc79c408d80261a0c00289bf00261a74002894700261a0c34a808d136626d47878bb6811b004c34d8005131202343d988bb00560a2c3858ac4811b004c3418005011903a61d68934811b0d6c4df40598e32325a009c1e90f660594074808d052a004c344874f0e9a0c241c987aa802702343d981e90f220cec074805902ca0cdc00286ad0e821cfc3b583090022187c0cb83650586004a046c0e902ca07a43d9808d0e721d3c3a6839502530c240088087070102360b281e90f6602343d582c702521cfc3b581f1002104a63d981e901d205941448393010e08aa046c16506121d2c3a0808d01d2306402c83370252428464f84010772261a094c1e918320cdc64c8d62811b03a40b283090e820a2402c87b303d21e44356824f0e96306416082bb066e165464c8701011a3c8414f83730c9a04a480a408d983242840c68209011a2ed2074c12b02ca03a4184874b0e9e30643858005168226fa095c6a7068d03a60f486a70f661a3c3508791047205943858337030e09940b583bd183213ac07484cd045e04ac02f816f08e1061e3d981e90d4e1a3c350816504720b1c02c870b066e0efc0cb861f09a6061c6dd805e84731ecc3d541658f6605942eb87a682cb1ecc0f4828b02ca08e419b87910676001416180130d1200ac4e1832d9cba251a161c02b0c4a19945908359135508e60b287b303d21e4419d829505161a8434781870f660a2c232418780560e7471b8377030e0f2c16b8e0482cb001411c89bf065a1ecc0f48239051600141d786a305860eec2eb89ab1202220c0b289c287771eb48098392875f1ecc145802b000a0e7e45d8946865b1a9c0f486a10f661e44145802b066e00141a0805f068a080c4a3428b8f521e9c1dd8308847308e43488346847300144af8ed7066e001434489c316c227020f4c55f05160e6c11c802b03d200145a189aa83d315dc0f4423985160ef41dd80110f660c243d3873f0e160cb42ba85770abe))) (q (ReplayFast.packedGroup 6 0x1462d08cf6807f00fc474891900a21a9c47a4051920224640c08027012604541f7809111fa01bc038805300e6014402a8a61011e0254217845a8127085c04888fd15a22412048c03f11d22464049833b0121024e48c803f11d2066406585590126094a065c181019624620ccc199123201bc038805300e6014402a818114c200fc47480130f6e247448a869d08ae180a0ccc919030229ec0654181807e23a4348891882df12945ed87988197009c480403f80de01c4029807300a2015401f90d114c100fe48c803f01961a2448a40cb8eba008c6e040938f26085a048c8ed012602441c383d2807f032c11f803f0126023c0b7821d048d05be48c8a250d1e0bfc47888f50c7e023c04a845f084e19fc448837f003905ae205852882cb18fc223867f0a9206642a740cb8d062462059c26b06dd007600e8691003a02cc34e89dc8167271c0b289ef0dca279431280b3019601d46b140cb803a1a440598573127627942b789970a162ba444f891d02ca08a44f740b382de271a03ac00500ea277400e816b13de060437280b3057215cc348896d03862792059c00502d601d40c085a51ea616ac2ca8217033e27744f7893b13a6142c00e80cb15d226e435381c104a6378c19d80b2819706e4372827d003a08fc47080fb103e260c1aa896d1c36180458580cb09b2137c1d288b2833f001449d816b13de06042d289d30b2a06e4347899709c218020c0c00502df02ac00e416b800a0596351801c82c705441b74075800a27c4002869d0039011e31c804700e9056631582fb0f05050e0bd81770286121405f412b8b4a1bfa08fc0d90a5104664e1809b07b902e6347802713861a6c00e802702de26f2054c12b137d0076054869b003902a648380a90d1e0072054c0a905fe471a054c01d017204642da81590172007405481190ac60a6c08f812185e601ea08fc6a103ed02a600e80a90233271c19e802704f603945668e26815326e44aa89e513ba007405c89d3123a227c49d80a90d4227ba054c0fb044e3f34054401d823224ec4cb80b9003a26e44aa8043023e274a08cc119021e25b409081630c9606020b1c521024302e408c810f12da255400e89d3132e26e44f781f709c20b5c09089e5044e10bc5e089dd0c7200240b18c630cc5058e4aa82d703da0912090c119021e25b40b281aa8233007405c815903b226a410786830745026607281be803b02640278119003a26a40bf896d0d06086204cc04f023200744d4817f12aa2794113896d05da386c060820b166d00762858099033e142c0ac850b003a32f44cb89c703d2058c4b64119823202e410a81211275046649d899702320744213869512aa010c05c816b13a5074608c85590172274c4cb893b12aa380c2a781a31e4e14a41f781d113de13846a141d18ab2153c70181a31e4e14a420d9033170904662ac811903a2380c2a781a31e4e09320e8c11912aa24ec4cb804303a23ab42d589c683a3109c22e8996823304640e0c5591c06153c0d181c08233255449d8997008602e44e98427023205ae67e89ee8233109c3448cb28173255408c899702d627bc3db82070d1215ac4f2822b021e24ec05c8695054607ac0e88427196507ae27881ea845725b40b589ef0d2a086646189dc842b1a240ac420782b205ac34489ee83571a0c4ee419f8d06471a0cac0d90a4d05ae0b589dd040e065205cc9b901722f744dc419582d62774341815882d706540b5802a832b065404c8115138d06561f7875d0dca192c11581f70c7e2ef40cf41198d1e279434d81190f6e25542fa845513ba27bc37286251b5219344aa89ef05ae1b944f2891d113e238410c8765042a1c6424784e3107a20fc3f387dd03560e2c1e941198d421a6c0ca896d0d1e15d408c41eb8b5e381a08cc95513ca27744f78a9103da2e0c38591c703ee1e440ac82ff194a08f408c82730a9608ec0f5419d833a005211ec2ff0c8e0bcc03f832684730bfc08c8273143a0aaa0cac69b0d420652117ce5d005508ae67789e483ef008c4f581f712aa27bc36e821996d627ba0fbc69d03ed081e10389c68417317c0c241f98dba2cf20fbc0ef138d07c61a3895483771e14321864100fe098a0dac1bd0f0d04a62ac8c1f063214a2090c20f03e1045e8148950819f1e1c062c6410c8601fa058c2d30dda2cf2011c1170d06008c09481170d06008c00284450162189c38080cf19321a44105870f0e4e1c9446c8897122a04bc4c98951008603144da8b3f168a2cd40fb8401134a06ec2ac82550a52030463481210fce06d43ed40c581621c3c08b8023000a1a0c38080c512fe026c0dd8ad104a90316058870f0416264c297811700460014341844519321c0406281bb092103163138af3052d02c608b8683004600142228c990e02082c34889e71322253c4f5871d0e3602c44e681bb052e026c200802b018a24d408189b306ae16842d18cb70caa171c0fb862e818b2644200894f1222224c46a8043018a26cc2e688750a8103162008c0909fe16842d180c504ea1f6a058c023000a27ac08b8683088a1a4410589910e02033c33285f51a2e02c42ca90cd1d5a26cc29185bd0ae6101a0f3cb3d05a636d2058c9e7000a27ac38e894f122223540fc82a11702079c05841f993ce20b44d1894f057215cc4b3852903f203041888c868047270c01180131382) (q (ReplayFast.packedGroup 6 0x30cc5878beb00b22704385892d109626ac756804d018e0f6424c86cf0c8e191408f40598c4a1b941008b3517c206c40db80cb00b101362ac8ead191e16ca005c0091336000c19d86a71312002c351804d138626ec5f5892d017a3e54072841104a212842d9817b0651002e3518003137a270c005801301520072005c9ab1386029c004899b0d4e26244dd833b000626f4312842f17322b144e0870b00162fac49680bd01ca094447f83291f320bfc178828e801700244cd86a7131215cc00540a988ae029e34889be80130024048c6a71311015e35189c280770ea439587988013000c4de86a30d22270c5f989be8007000c34d898880071a740488155003a1ec44e18683137e000c4af8009013224b44a3804316ed002e5f5892c801302440aa801d0f62270c22a869d128e0b5c00989bb03f2270431c8683137e002400590b30cc607b4446400b8122055400e87b10d3a270c4a382d7002626ec0fc89c10d06002431c86cf0e16304a001c09102aa00743d889c302a624b400189ab0ace1a744a382d7070e386c06083d303521e2c7324003800602440aa801d070e2e5c0f6852f05da1ec44e1800b133604345b3878307de188c331869d0d060024054400b8122055400e8e1b01821ec44e1801313761a7456c8947131200ec60980571701000e0a982ed02aa007400989bb110616742cc859f0d3a251c1c181470ff20bb41c38e1b172e2c3406a81ef0006029c005415382aa007400989bb01221ec44e182cf02a5055604881670f6e05544e14183874e3faa0b3c0910f261a543de409181221a544e14091812200740aac6830299050e0158cb9035a1e9a048c6830d2a024205dc9ab075a2bdc4968573021902464df80911386270400989bb0d3630cc4c440918d0605d44df8639028602445e5874b017605520a1c013137e050c3d387ab0e9202141de8155805622ec0a9c69d128d050e0ba89bf1356004c31c85b902861c2c34d8dd51311050e3d481670d9d05060a081bc825706240c24127996e20bc685411b83060612084c09901b218ec51040998ae60cf404c40f98d42013c05e40c780d60782049c17f0ab2064a043c92b157e261a042c135002243bc3d540798b4a01e424484bd010e3c2203cc5a5018d018e011807880c3227c447871f112500fe75b83f6803f02140a78063003203e400f82ff07fa06942c983eb0f0d007e00f8005021216e4085401f810a053c07c8109003e001400e812b00c2018c043858d0b2616b460b8093007e15cc0e381a707361e647ac8689004500fe002801d007e14a2085cacf0039024e00e810b0ae6020412987910f7a1a24049401f8462007c701410981f2053c04281090462007c0028a7701e625ac8278b0a81f3018c17484850c8a367c7a9826b222a0a7407c4109800a04ac81a4081824e048c2944063837a018c04087870c7e046a031c14f00c6400400281bd1c3202041358053071e04ac0d0801d0786199c05f803f818200fc70d83e480c702040de81a5034630340318d9e810306f404382b7034a053c1b8876d02a901e604089e880c3042403c80610389018e0a7836b1c3211fc210814300d9018603181cf142e01841358f5280c7104c31d8019021201e40a7808507fa0bfc03182292001018e0318152845300640428f5304ee14ac5ec80f88213053c0428fc102123d4c8008d9f034a065c29581c508f61214036827702ee03e20e2cfc1046e05520cbc413046e3e8a084c14f0212104c0de823721b63862084cfc1029e042470c878505fe1a740a9c2350cc60a740a94109800a0074095814f073606941e1858d0d061a5416f8b111eb101e608d81a5029e400403c810900c614a42c682290342065c09581c50d0a33ac342857e838b29dc7668447037901e60a781a50b1a4004114851d02361a1403c8063009e0d0c37e4079829e163428e85ad00f22ee411b81c4845316ac0c882111d72018c5c9421982a2164210bc2131d6e09ac0a88082842b0a046b5420f870a0a320cfc19f012908362d0820b82d602520f3cbb3131100fe70d895c806300c401f81e680b300c401f805883c700fc01881e2811300fc0188088840f00fc1144025806200fc012400b806200fc0054201807e00c410640cd806200fc06640a1806202820fbc031007e2ac20f5c031007e2f7a0ecc03f00621f320e8c031007e39d20e1c031114106fe018803f1b6906e60188d70831f00fc018818e835700c43e4419f80621f020ccc031007e27ea0c0c031007e1faa0b5c03f00621f9a0b4c031007e1f4a0aec031007e1f8203bc031007e01da0a3c03f0fa1047601f87de819700fc3ee4095807e1f6a049c039159e3f7c2de84e68073257401c894480e71dcc164407185ea260201bc1690a9d00d61a5835302ba3512019c31701ca05aa018c8dd006e22b401988d1006a00c43448072806f00cc34888d0806701c446088dd0066199401a80371c5a188c316862511aa23340ba86710e16024447087150d2a2362048c7a90f4e3ef413c403391ba00cc4668035006e2ab2047ca1d04e60a3a019c69d115a00d4018803311c21ec4039cb7511b100ce01a8033163501c646288dd0cca01c401385a500e646d413488b080e7009c10080c1006200cc08e88a880e3001447088c90b7a00cc01b853e80df051c05f405586562582029c0850589) (ReplayFast.packedGroup 6 0x122c001407b8a160004347850b00f62584047892f0006026c03f408f802e0074047856700f619aa047c50b0062000c04d8085996e00aa03fcd81005501ee03d80558d06015203dc50b0002005c28581d51392007434489cf1632000c4e6809b03d200ac02bc031196d0156285800080a7026c0014001802e009c000404d857a03f2024c0490252191432380d880930124099811b06bd01260098005009a3ab4035849907b21b3c8b8874904f200440828a56806300c40014043819203440cf4031806200143de86a3008600ac002801d00621ef4024868900a5010e01880050f7a007402186891fbd010e002801d074e00c43de809b00aa074c0214055803e16e487e825d0cce01ac37b8ef301be085c0a880551c320e6c5858e1b01e609b2029c8bb1fbd013e4e58039136101264a480391289010e4e689b3007316f400b801c806316e4018801719e200742de8043015a00e436c86dd0dca26cc7e28683000e037c5614039815a00742de8cf10b7200e400386910d1e25146838986807302b400e85bd19e200e44d880ff0e2a012201cc691006600e2024c0ad0d361a741434043802e007401885bd19e216e434486a10d461a540038027135e01248f940318b7200c402186890d421a8c34a804f0f561e9c1de873f0109013e4e585b919e2026c2738049803e43f4333825d0dee09ac77980df0da6058c7788312808726b42dc89cf0086272c00b8cf110aa1a6c4c58c85139a2b0c0ba80de808716e434886831292272410189610066027c678403385fe1a0c347869101361e1c14980c503761e3c29440318b7200ac1bb801719e2007400383a10d121a447ed8d111291005e0028002802b012419c81d7063500264e28003802a270c004894705ae000c4de86e50002004c4dd88830062136c5b58baf09be00cc00b892c80672dcc51181b31ba20e2406582b30385005e0008013002a270c00189bd0062266c26d882d131200244a3820312be0cf434789bf152207b400b832105fe08ba00bc009128e000c4de80151386080c4af8001002600c44cd84db105a262434789bf002e0bfc45d802a802f000400980151386000c4de86e5006200244a3820312be0cf44cd84db105a262434789bf152207b45b5870b002e0c94070818d0c8e023a018c009128e000c4de80151386080c4af8001002e004c01880bd01ca0cf42b9804f006611bc714832511b614b411081df14b500c60048947000626f400a89c30406257c16b8001002e1b9400989bb110624b45b5870b175e2cf426f8c1514460ddc01582ff194a142c1b98389071604744148c3903da0c84193823d01ce01fc11c819d1895005e00a89c3000626f437280090062251a00ac009128e00544af8003175a26f200ac01500561a244df8009073d005635089890d1226fc00087b10012251c1a48c25028616e413c89ab075a02ec56b892c800300544e18689001200041a8401580020024196802a800302440218003137a007400489471106005419e83a7002e266c000807b1356014c4e180b9186a34444c4838907162a541db820d1811000600e80150006002400089bb00860e9c19e89bd128e0dcc1c783911d6e34444e187b70d12014c63684f1137e157c7038b8302de126438582e304e21b4a00bc015067a000c00480011376010c2b58121002e014e4d58009128e000c4de86890d42079c4df4017808600744e18ee30299005600180011376010c4de801d002a15ac3c887b71386115c77189be802b000c004804305fe005465688da802b000c0048043000226ec00a8391003a251c4de80c1002e24b475e81b50c7e26fc22b89c30f6e1a843c889890abe0eb44d540179336000c4de8001137600246f487b70172040c4c4810d1695005617f832306420884041805301d605b400a801701ad010e00189c103960074004894700ae26fc34489c30063008c5b540018bea0024021802b000200c44e1800b133617d400480a701f224b2053c01d008636940154043808602464af8003137a00245d6894680870074005899b0062000c4e18689137e015c4e085f50012010c2b78131067a04840ed4043803a00c44e18689137e015c02189c080af00244a380031d8626f2021c2ff00060074005899b194a06d4656807f15a204a44d54031803a00244a38003137a115c4df82030d1e257c4c484e10012013c00e8003137a1b94005899b0bea251c4418043135633c459780f50e36043c018892c8087000c4de86e50012251c441817f008624b2022c71b0331010e02184e108be2c3c05880f5084e12e40cd81be8017007400189bd0012251c441800b0d1226fc3128da9044a2e0c86187290199002e28585f509b6002400189bd138602e441689888013029c005800909b6004c00e8003137a115c02b400b800626f434889bf0d46270c00589bb0026115c00e400b8d46270c00189bd01221b94587800b0d46270c00189bd0dca00242cf859d01221a444df86a70b2a08fc441870b00461c6438b80a9135601142df81f7167902a67568c1f030a04cc559917a808b138421785ff08be06c402287d90301002e353811100121654348800b13560166756812b183d002e0488691137e220c35182071385002635180a71386000c4de86e50016257c004899b1df233bc1f780911386000c4de8457003a004c4dd86e51106)))) (q (q (ReplayFast.packedGroup 6 0x14c01b8019004a00cc00d80290c96006400b800f002615ac00187b70d461a8400e817923e610bc4898967129e2b5c07440338052192c0078033002e003c011804900ce3b9a024c01b00522e0c22b81f08037005c00d801700b20064027800f0092486202cc00f002e012400980588093006400b89b10052192c0078049002615ac00187b70d4600744b286a1129a2b5c0bc893301f600242d283608093005c00c804f00ce042a014c029006f019c05c4029874e1e4c00b800f16721e6434a8eee8033005c007801900b6088c00e8ffb0092003c02d8223003a005c034921f00ea277c3928727074e006403080530ab200bc60c8a79043e0b4456782f90b72295c07983350c9e193412083d102c200a401b40758092003c02d8223003a005c034921f00a6089c1d382a480d3016c111807a80b7019c007801700b3483c00e40498032003c351803381de002200cc0530ab200cc00c84131b1e323c29480c100b2026434d8695011a0124294806b01ce0422024c0990b660014024801c80b3156401984130a52323c31d8bbd1771012600b8e1b027500ce7e08032807b16b40044033801200cc8bc85590a52005c83040338ab2005c52b854f09961a6c22640178d06005c007802e802f1a0c3448017001e1a3c01980230d22027414390ab12d2045c4ec40178012014c344800f022a005c272403380660022007c00f00a500de0448198803f256c29a820f014a2f5406a87ef0201003e333800f01a20122007c00f0cce00f2007c049194a0d9c01b80df0e1601640078d67094a024401885b30f2e01d2007cca505fe0124007852b0a4605b40b9400f8816104c02d8c6d0102149c007866700d2004c00e800915c20ac2007cca505fe2ee406f8e3f0d5a1d143a3800f003e0022040c667006e037c2b58009003e0c5415840698f7a019e002800880b7037c3608e230011012606f8059016a329417f80490d860db414e805b00ce103c20987670e11019e295852302ee05ca024c66700b2037c05a803d8012038450b403781be0164333803d006e01240a280b480931564647806700d21914205841307c60f840e091710a9e152409b80e31ee2037408284cf0bdd00de01e866701be016401b806d019a012404080b5837a2e340da40818cce00f401b806d019a012423e8f1f0011012605a8ca50c8a11f48e94037807a199c2ac805904d600dc2918c1f01ae1e140de83e3222900de02c8559007a00dc135806b009238643c281bd222a285c10d83e70b66153c2a48209010218143c8404980b2156401e8037071e09ac035866701be0d746528ac301b203dc0a585b306be031201bc26b06d20db43c281bd222a285c1f38036807b156406f80590d7e039c36186c1141e1e1c5de81b506da03ac0368c6d1bde00f406381410a5210f422380c11a76012470d866c818f156420583e1030e15242c280c6807b15642918c1f08160f8469d81870a9e1524091803d207d03ae0338d6704b1037e02c854b01be038400440e7894a096a070c27104d6007c87e8f530022131c71d821906ce329206fc0590a96002406c878514a606f206ccca502a20dc206bcca5016a0dc202cc05906c6199c65280d182a2002202cc059001103162b580030cda0dd435080c51bbe047a066c55904990166002801f078a016415f80831d6e11fc78f40598cce007c002839b1f920f1474b80d10b1a16442428237036a031431f80590ad6000c1ba866c80b3007c0028135019a0162068c005003a199c2d28f531de606d4183863f00b633b42c1879b0062156452b85491eae23ac066c6a7068204c2064c17b073103162b98194813b02744e740bd83620eac1e640bb8056260205cc01d13e102c632382a6814b02946bc40ad824a196c57740ab81ca41aa01ac889006902a617a83771856339c1a5821d0259029e1c38e9b05da42f204fc6ef019500562b880151a51026e74c818080bf3b2c17b832e80ab3b2c116403d8e9609e2013c213056100960188ace800700042b583f50005005e2b585a5022a065c6c78fc102a1002e285800b002e157c001809b153600ac079800b0026342c00e401780aa142c02f809f0222000c01386910a16002c009809b00560734053803d0616005c00e85f521ce1b9417a84ff06ee32dc5028f5f0b8a171c38e802502b205ac1a58e5d079e08cc404827f03fa3582053c94506ee344204fc0030a16026c01582f50016004c0e6802700be3974348892114562512048c01300f72b6c00e405f8016004c048850b00be046201ec09100f601540058013012219b401e869101e100f602a89630016004c2858091007a00741f4801712b221bc2fa8111020625744af8c09151a026c2d185a10056465c5028cb71ebe1c742e3802503ee0f3a048c50b00fd005e350850b0016004c00b407b80f600ac048800b002600742fa8d8107420ecc7af8a95004a3e22048c05f1b0224da00bc6a70171002e00b800a80f7142c029400b80f6142c04881e500150246048807b003a142c005809b0056073455480a7013e26bc17a881f1ade24c2053c09b039a00ac00e898705ea207c6b78926813f01ec2cc801d0016142c04d81cd005610046b28adb076a144428c87810a060ddc1a6834b02b60ab409f88010331024628580010a16024434480b880af015c00e40918a16023e055800280ff) (q (ReplayFast.packedGroup 6 0x206c04d8097005a38341f887831c22056c752409786fa0bbc3788097061e0c340ad826e8137007405d837d00620b3404b802d1c1a030c0fd8042812f1bc404f408b811a1bd406a405f874e029a028c3b1012e2a5402f809a8043019c0104045876e0b940224021800e007c010802901721b9400e803105da39c41db8d4d008a022406580430a060142022c199008a29fc6dd402180ce008400280b90162008400f8005005600bc06e80068043008400f8019000e02a400e808b0c4a430c00e8d4d0062012473785030a0204740d581f30619022e3788089871a07ec7064079811631b40644021803a01e401082ed0112027634680388113158400e800716fe02041be809d0175008600f802309fe007400382ed17ea0d3c7268aab0c5207ec028802080f3006c05a801e80d301a403c40359a5a025c68582f5076200d203cc079011e022400840d78b82170c06b40dd8d162b2c01240d780ee026441080d681b7157422080d98102152206bc3d1050a0f32005c00b0e5902762a4854d088e02747ab40d580e20024064c0c901120972066c52b1b96002203cc07900dd032604580c919aa0342064c0750c8a1b3a057c561015d011638e8044818f167c2fe40af849202ba042c079010a01ba03ec07d00fe01b2043c089010e023a05fc02b017e02e2062c02b00320e740e980b8818302042a6404f809e00e205fc1d3003102de3438006816b39ec00e409380662b44011402f80ce00bc04980b9000e1a04058c0010157012c3cc40a985da0072017c64b005d028e768801c813b190c6ae4099836e06c4105409380561b74014409180f601ba004c5910011023e2c68008811b16ac004408b82920022044c14f0011021e2e98008810b173c00440818b9a002203fc5a9001101f62d3800880f7169400440798906002203ac485001101c623f800880873a840f140218042010a035c06b032101be2c5800880d308c400440618b260022000c0011b2d0176000821480b7000403e4059800201c202bc0011b5d014e00082da805b0004016400d80020032027c0012321012e000904e8093000455d404780024142020c001232500e60008952806700044e840318002226a015c00113d100a600089ec804f00043dd402580022652011c001136d007e00089a6803b00044b5401b800224e200cc00113c5001e00089da800b000403380b9003616e400480050e16097416d8bed08850016000806713a2269c00c801b017200242e185c10b72166444d800513020b6c1d08377000e007c09c85930b1a007423f8aed039201b40ab802303320ab4038834a804720040dc813f0146144a00fc001130201c41a6401d800202e44c083a11506164c53a858d08fe0c5c576806d01b601bc77a8011078202a2003c00113020ddc03380b90742063c4b54005803a007c1588007000a2bb40648a75037a0daa00fc64701623354139830502fa052442f836e800b0ac40038aed019229d40de8004803b0bfc013821315da001c2c9847f21963adc00240078292001c0a8400595060fdc53a80050021006e0338acf0171006600080672069004e634826702d5003e0008542801705a442940078c8a3bcc3824005834a06842c98ce5017d000e7ca84a10156243c75b8f36800300dc007802b196e000400180308003019c00e800f039a001c29780011d760064005919712b62fd4738801e80030014000801b000a019c0118029008e004a011c01d001e001419d8013039a009200dc00505060022002c0050032000c005868f00362664018808b0d12021c4da401b8d12019c00e8009001e00ac502812703d2008a002c009000a007400780190072021200cc003001e00640888107009200cc00c8111068200dc007802b05ea000c019804f009601044e786830035012e79e8b1c8083000c007804f139e00640888033009625240158c2b043a014c4e6804101262722029c5590c7e059417e404f806600a434480128037252400d89c88093019c001800b133a01244e5803312920064098898b00260eb44d640498d12000c0198949139e003c0158377035e3442019c003005200cc033804700162672023c00307d900ce001800f00560cec4b08019160601740898a448053019c001800f00ae00aa00dc041139a07a400440198006006c00c89cb1292003c0158e5d0d12273a00dc003125e002c4ce8573067e019c12940198006199400781fe8027002c007802b000e250c45d89a0800f019c00c40038006023c001800b1286003c0158377002600741d08007000601fa003cd111349000e0078013003a15ac00386890f6e1a8c3c88003067a073400d8025801e00ac17a8e891a16355471b4003800e1a240018013003a003c01583a10f3616e41984007800e15ac00786a70d3a00ca003c56b00260074007802b00520de4003918d1a6a259c31c80091bc216940238d8f0f0e077405b4007800e003c0158013003a0e840148025009e04bc0078b430055009604c8013003a003c012802a800f00a40038009009225144da804f801e08ba024c56b022a106c2d28d8f1bc2003c08185cd1b4603b403c403385ce0022014c009001e001c2b582e6800f1a6c007802b0026007434783a10f3616e4003813c804b181c490401b801e00ac009801d0abe005e17a80168033007400781270055005e1d88a78801f) (ReplayFast.packedGroup 5 0x16400b8b2d0045005e1d0855514f1005601980bb01720054008c067007e005c00180110001005e05c80bb07421e6c02e855b002d000e03380b9004e000c00c80b08007000c01080278176000c34c804e803300240024003800602e400c80b9012600dc001804b017e009c0024037800602e400cc04b003200240e9802a800700dc00f8019000e1894001802309fe016a001c0030bea02ec1bb8019017214bc01d8acf00a61ca40ec818b186d00de05d80c5000602e465b85b9006d000e05d80c5000a000c02040159b4a006a001c0330006006c40f80ba800702ec05c80330742000c55480228007005405d80b900fe017c0018dcb00a632dc3c2870b0b72010a01ecc3503a10086041807d00e200f4295400980120124028807901660022000c0510106000403a864101a20082013c051011601e402a83f700d601a41358026807b023401e8061008e01b2010c06500420332041c0510f0d0006067800080ff3e5c00040038006000203ec0ad000101ee771800080eb2bfc0004015802a0002038c125000101be18b800080d7020c000406580d60002030cc8b0001017e7ca800080ab3adc000405185fe0002007c00f01a501261c78000808f08440004045977e0002004c07d001100fe000807b2369002600082ff00f20022008c00101ca15c46948529007a0234205806d19160814068806a801300240088071007d010e030806f02e2334a01bc00100f6024403a807106f63c8a00ec07f18d9003e1858001806e1e4c00e800f0cca010c000400f80ce003a016c019005a02e2007c00f017200a400c802d8e2a02aa008c087010a0042007c067017200740168665001e010e325805e805b003c00e80b900321a640c18038804f00f40364021807a0234036400f80ce000605c801d000e012400080290dca0224022804b014602947c4815f0085000600e8007001e02e400e80070062006431280010046012c17686690a0a13bc0f54001803a0004010855500f60c02009ce7100a1000603380070002011c024801d005202e437283b7006602f4101803908ae1a4c0128b0f0e360604409805511dd0006019802700020074003800f975a0272000c0490172007400380210a1600640168349002600bc0158001001e38343718a4b1eb607cc157825f1899004e024801d0eba02e448b8c6900262eb470681fb055e05ac40e82d900962b4a009c75d017200c437886ef002616e40458079011e018401e807500da06f470c839b055e2eb406b40138dde1bc436c89170f3a1e5c00980990e16025406384d3066500b605d8d210c4a007401880bb05de0df403282af076a060403b81990fee))) (q (q (ReplayFast.packedGroup 3 0x8c00e800d0096002c025801f09fe02e401580570062168c3c1851505f2009c3f9800e80171ad400480bb00b20ddc7af8cb7140a062c2e281f5001500c601880570056007c27f80070f322b3c39387250b8e02840c04027817200f40554021800a001c00080030d16158400680d90182112422381051eae02bc33e8021005600bc5a2402180060a6403380091a3e3d9c1e08072803b1a2c001400580020014015800700061a2c0068b248033181c05d401780061cc431f80810aa619fc469804d011e0074368401580de1e1a000c0030d02019c00040118d1a000a000c01100061a2c00040118172004400d80bb002a) (ReplayFast.packedGroup 2 0x281438e80128017000c00286e5016d0026332800580ce00b4001c0290003000c34080070002007c002800b0036003400e8025001e008c03380b900120062006c0010006002c0028007003e036c0128011001a003e015802f15950036001863f002e111c00a400b800a019c05c8001000619943ae81110042)) (q (ReplayFast.packedGroup 1 0x397401c400780ce001c0228003017602e411f8a051ebe32dc38e871b0316057403b8805102a00d2003c00500f602e4001800900b202ec003800b047e) (ReplayFast.packedGroup 0 0x19c00180010172018c0554003800a01ec00180bb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h52 h58 h59 h61 h62 h64 h91 h105 h116 h122 h123 h125 h190
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u209 := (R u210 Z3333 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u148 := (R Z3509 u208 208)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3443,(R u1 Z11 1),(R u1 Z11 1)⟩,Z872,Z1707,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z309 71),Z3920,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1063 6),Z1889,(R u116 Z2674 116)⟩,⟨⟨Z496,(R Z3997 u45 45),Z496,Z496⟩,(R u121 Z1251 121),(R u57 Z2072 57),(R Z2800 u126 126)⟩,⟨⟨(R u7 Z688 7),(R Z4087 u60 60),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u62 Z1491 62),Z2275,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3550,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z902,Z1743,Z2487⟩,⟨⟨(R u1 Z370 1),Z3938,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,(R u70 Z1949 70),(R u116 Z2690 116)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z4015,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R Z1317 u122 122),Z2161,Z2818⟩,⟨⟨(R u71 Z729 71),Z4117,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1538 32),(R u62 Z2346 62),Z3246⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,Z952,Z1780,(R u121 Z2528 121)⟩,⟨⟨Z421,Z3959,Z421,Z421⟩,(R u71 Z1152 71),(R u71 Z1993 71),Z2729⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z4036,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2196 u59 59) u171 171),Z2841⟩,⟨⟨(R Z786 u96 96),(R Z4135 u45 45),(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1582 u91 91) u96 96),Z2390,Z3317⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3900,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1027 u5 5),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u116 Z2583 116)⟩,⟨⟨Z459,Z3977,Z459,Z459⟩,Z1202,Z2028,Z2759⟩,⟨⟨(R u6 Z647 6),Z4055,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1465,Z2256,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z830 65),Z4154,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1670 65),Z2420,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,Z880,Z1720,Z2467⟩,⟨⟨(R u71 Z313 71),Z3924,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1074 6),(R Z1901 u69 69),(R u116 Z2678 116)⟩,⟨⟨(R Z521 u91 91),Z4001,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1263 u91 91),(R Z2086 u45 45),(R Z2805 u126 126)⟩,⟨⟨(R u7 Z697 7),(R Z4104 u45 45),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u62 (R u32 Z1496 32) 62),Z2317,(R u116 Z3095 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3635,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u27 Z913 27),Z1748,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z379 1),Z3943,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),Z1958,(R u116 Z2694 116)⟩,⟨⟨Z567,Z4021,Z567,Z567⟩,(R Z1321 u122 122),(R (R Z2167 u105 105) u122 122),Z2823⟩,⟨⟨Z739,Z4122,Z739,Z739⟩,(R u32 Z1543 32),Z2359,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z187,Z3750,Z187,Z187⟩,(R (R (R Z977 u28 28) u52 52) u148 148),Z1789,Z2537⟩,⟨⟨Z431,Z3963,Z431,Z431⟩,Z1158,(R u71 Z2000 71),Z2739⟩,⟨⟨Z616,Z4040,Z616,Z616⟩,Z1428,(R (R Z2217 u105 105) u123 123),Z2846⟩,⟨⟨Z792,Z4140,Z792,Z792⟩,(R (R u32 (R Z1608 u28 28) 32) u160 160),(R Z2404 u45 45),Z3321⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3904,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1037,(R u116 Z1835 116),Z2607⟩,⟨⟨Z468,Z3981,Z468,Z468⟩,(R Z1215 u96 96),Z2040,Z2766⟩,⟨⟨(R u6 Z653 6),Z4059,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1476 u125 125),Z2260,(R u116 Z2890 116)⟩,⟨⟨(R u65 Z837 65),(R Z4159 u60 60),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1682 65),Z2425,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R u65 Z26 65),(R u65 Z26 65)⟩,Z889,Z1725,Z2474⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3928,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1093 70),(R u6 Z1920 6),(R u116 Z2682 116)⟩,⟨⟨Z527,Z4005,Z527,Z527⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2809⟩,⟨⟨(R u7 Z706 7),Z4108,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,(R (R Z2327 u105 105) u125 125),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z928,Z1760,(R u57 Z2503 57)⟩,⟨⟨(R Z391 u137 137),Z3947,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1129 7),(R u7 Z1968 7),(R u116 Z2698 116)⟩,⟨⟨Z576,Z4025,Z576,Z576⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),Z2181,Z2833⟩,⟨⟨(R u32 Z749 32),Z4126,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u27 Z1547 27),Z2368,Z3295⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3823,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u116 Z993 116),Z1797,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,(R u32 Z1174 32),Z2005,(R Z2748 u125 125)⟩,⟨⟨Z625,Z4044,Z625,Z625⟩,(R (R Z1453 u61 61) u157 157),(R Z2221 u123 123),Z2853⟩,⟨⟨(R u1 Z804 1),(R Z4144 u60 60),(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2411,Z3327⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3908,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1045,Z1847,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z473,Z3987,Z473,Z473⟩,(R u57 Z1225 57),Z2051,(R u62 Z2771 62)⟩,⟨⟨(R u70 Z668 70),Z4079,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1480 u125 125),Z2264,(R u116 Z2897 116)⟩,⟨⟨Z849,(R Z4166 u60 60),Z849,Z849⟩,Z1694,Z2433,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3522,(R u65 Z33 65),(R u65 Z33 65)⟩,Z896,Z1733,Z2483⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3932,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1100 70),(R u70 Z1940 70),(R u116 Z2686 116)⟩,⟨⟨Z538,(R Z4009 u60 60),Z538,Z538⟩,Z1303,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2813⟩,⟨⟨(R u71 Z721 71),Z4113,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1533 u96 96) u126 126),(R u62 Z2341 62),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3668,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z948 u91 91),Z1772,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z405 65),Z3955,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),(R u7 Z1977 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z580,(R Z4029 u60 60),Z580,Z580⟩,Z1415,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2837⟩,⟨⟨(R u32 Z758 32),Z4131,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u27 Z1553 27),Z2382,(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3868,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1004,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2573⟩,⟨⟨Z451,Z3971,Z451,Z451⟩,Z1186,Z2019,Z2753⟩,⟨⟨(R u6 Z635 6),Z4051,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,Z2252,Z2857⟩,⟨⟨(R u65 Z821 65),Z4149,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1647 1),Z2415,Z3353⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3916,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1055 u69 69),Z1880,(R u116 Z2624 116)⟩,⟨⟨Z481,Z3993,Z481,Z481⟩,(R u57 (R u27 Z1232 27) 57),Z2061,Z2785⟩,⟨⟨(R u70 Z677 70),Z4083,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,Z2269,(R u116 Z2904 116)⟩,⟨Z860,Z1699,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R u1 Z16 1),(R u1 Z16 1)⟩,Z873,Z1710,Z2462⟩,⟨⟨(R u71 Z310 71),(R Z3921 u45 45),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1069 6),Z1892,(R u116 Z2675 116)⟩,⟨⟨Z504,(R Z3998 u45 45),Z504,Z504⟩,(R u121 Z1252 121),(R u57 Z2074 57),(R Z2801 u126 126)⟩,⟨⟨(R u7 Z691 7),Z4089,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1492 32),Z2304,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3613,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u27 Z903 27),Z1744,Z2488⟩,⟨⟨(R u1 Z373 1),Z3940,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1113 7),(R u70 Z1950 70),(R u116 Z2691 116)⟩,⟨⟨Z556,Z4016,Z556,Z556⟩,(R Z1318 u122 122),(R (R Z2164 u105 105) u122 122),Z2819⟩,⟨⟨(R u71 Z730 71),Z4118,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u27 Z1539 27) 32),(R u62 Z2348 62),Z3247⟩⟩,⟨⟨⟨Z161,Z3696,Z161,Z161⟩,Z957,Z1783,(R u121 Z2529 121)⟩,⟨⟨Z424,Z3960,Z424,Z424⟩,(R u71 Z1153 71),(R u71 Z1994 71),Z2730⟩,⟨⟨Z610,Z4037,Z610,Z610⟩,(R (R Z1423 u91 91) u96 96),Z2201,Z2843⟩,⟨⟨(R Z789 u96 96),(R Z4136 u45 45),(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1583 u91 91) u96 96),Z2392,Z3318⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3901,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1032,(R u116 Z1828 116),(R Z2592 u122 122)⟩,⟨⟨Z460,Z3978,Z460,Z460⟩,(R Z1210 u96 96),Z2033,Z2760⟩,⟨⟨(R u6 Z648 6),Z4056,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1466,Z2257,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z832 65),(R Z4155 u60 60),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1673 65),Z2421,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,Z1721,Z2468⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3925,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1086 70),Z1905,(R u116 Z2679 116)⟩,⟨⟨(R Z524 u91 91),Z4002,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1269,Z2117,Z2806⟩,⟨⟨(R u7 Z701 7),Z4105,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u62 (R u32 Z1497 32) 62),(R (R Z2323 u105 105) u125 125),(R u116 Z3096 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3641,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u27 Z916 27),Z1749,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z382 1),Z3944,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1124 7),(R u7 Z1962 7),(R u116 Z2695 116)⟩,⟨⟨Z570,Z4022,Z570,Z570⟩,(R u27 Z1339 27),(R (R Z2168 u105 105) u122 122),Z2824⟩,⟨⟨(R u32 Z742 32),(R Z4123 u45 45),(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1544 32),Z2360,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z188,Z3754,Z188,Z188⟩,(R u116 Z981 116),Z1794,Z2541⟩,⟨⟨Z433,Z3964,Z433,Z433⟩,Z1163,(R u71 Z2002 71),Z2742⟩,⟨⟨Z618,Z4041,Z618,Z618⟩,(R (R Z1450 u61 61) u157 157),(R Z2218 u105 105),Z2847⟩,⟨⟨(R u1 Z795 1),Z4141,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),(R Z2406 u45 45),Z3323⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3905,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1039,(R u116 Z1837 116),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z469,Z3982,Z469,Z469⟩,Z1216,Z2042,(R u62 Z2767 62)⟩,⟨⟨(R u70 Z661 70),(R Z4060 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1477 u125 125),Z2261,(R u116 Z2891 116)⟩,⟨⟨Z840,Z4161,Z840,Z840⟩,(R u65 Z1685 65),Z2427,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,Z892,Z1727,Z2477⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3929,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1095 70),(R u6 Z1924 6),(R u116 Z2683 116)⟩,⟨⟨Z528,Z4006,Z528,Z528⟩,(R (R Z1294 u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2810⟩,⟨⟨(R u71 Z714 71),Z4109,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1529 u96 96) u126 126),(R (R Z2328 u105 105) u125 125),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z931,Z1763,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z396 65),Z3948,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u7 Z1971 7),(R u116 Z2699 116)⟩,⟨⟨Z577,Z4026,Z577,Z577⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),Z2183,Z2834⟩,⟨⟨(R u32 Z751 32),Z4127,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1549,(R Z2379 u126 126),Z3296⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3825,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u116 Z995 116),Z1798,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z442,Z3968,Z442,Z442⟩,Z1176,Z2011,(R Z2750 u125 125)⟩,⟨⟨(R Z627 u69 69),(R Z4045 u60 60),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2222 u105 105) u123 123),Z2854⟩,⟨⟨(R u1 Z806 1),Z4146,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2412,Z3328⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3911,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1048,Z1852,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z474,Z3988,Z474,Z474⟩,(R u57 Z1226 57),Z2054,Z2780⟩,⟨⟨(R u70 Z670 70),Z4080,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,Z2265,(R u116 Z2898 116)⟩,⟨Z854,Z1695,Z2434,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3524,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,Z1736,Z2484⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3933 u60 60),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1102 70),(R u70 Z1941 70),(R u116 Z2687 116)⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R Z4010 u60 60),(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,Z1307,Z2154,Z2814⟩,⟨⟨(R u71 Z723 71),(R Z4114 u45 45),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2342,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z949 u91 91),Z1773,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z408 65),Z3956,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1146 71),(R u7 Z1978 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z583,Z4031,Z583,Z583⟩,Z1416,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2838⟩,⟨⟨Z761,(R Z4132 u45 45),Z761,Z761⟩,Z1575,Z2387,(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3896,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1008,(R (R Z1821 u44 44) u164 164),Z2577⟩,⟨⟨Z453,Z3972,Z453,Z453⟩,Z1190,Z2022,Z2754⟩,⟨⟨(R u6 Z638 6),Z4052,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1459,Z2253,Z2858⟩,⟨⟨(R u65 Z824 65),(R Z4150 u60 60),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1649 1),Z2416,Z3372⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3917,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1056 u69 69),Z1883,(R u116 Z2626 116)⟩,⟨⟨(R u27 Z484 27),Z3994,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 Z1234 57),Z2062,Z2786⟩,⟨⟨(R u70 Z679 70),Z4084,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,Z2270,Z2909⟩,⟨Z863,Z1701,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3446,(R u1 Z17 1),(R u1 Z17 1)⟩,Z876,Z1715,Z2464⟩,⟨⟨(R u71 Z311 71),(R Z3922 u45 45),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1071 6),Z1895,(R u116 Z2676 116)⟩,⟨⟨Z507,Z3999,Z507,Z507⟩,(R u121 Z1260 121),(R u57 Z2078 57),(R Z2803 u126 126)⟩,⟨⟨(R u7 Z694 7),Z4102,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1493 32),Z2306,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3632,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z905,Z1745,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z376 1),Z3941,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),(R u70 Z1951 70),(R u116 Z2692 116)⟩,⟨⟨Z559,Z4018,Z559,Z559⟩,(R Z1319 u122 122),(R Z2165 u105 105),Z2820⟩,⟨⟨(R u71 Z732 71),Z4119,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 (R u27 Z1540 27) 32),Z2356,Z3257⟩⟩,⟨⟨⟨Z162,Z3701,Z162,Z162⟩,(R (R (R Z973 u28 28) u52 52) u148 148),Z1784,(R u121 Z2531 121)⟩,⟨⟨Z425,(R Z3961 u45 45),Z425,Z425⟩,(R u71 Z1155 71),(R u71 Z1997 71),Z2736⟩,⟨⟨Z612,Z4038,Z612,Z612⟩,(R (R Z1424 u91 91) u96 96),Z2203,Z2844⟩,⟨⟨(R Z790 u96 96),(R (R Z4137 u45 45) u60 60),(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1585 u91 91) u96 96),Z2399,Z3319⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3902,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1034,(R u116 Z1831 116),Z2594⟩,⟨⟨Z463,Z3979,Z463,Z463⟩,(R Z1213 u96 96),Z2034,(R u62 Z2764 62)⟩,⟨⟨(R u6 Z650 6),Z4057,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1468,Z2258,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z834 65),Z4157,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1676 65),Z2422,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,Z884,Z1722,Z2471⟩,⟨⟨Z315,Z3926,Z315,Z315⟩,(R u70 Z1089 70),(R u6 Z1912 6),(R u116 Z2680 116)⟩,⟨⟨(R Z525 u91 91),Z4003,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),Z2126,Z2807⟩,⟨⟨(R u7 Z703 7),Z4106,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u62 Z1499 62),(R (R Z2325 u105 105) u125 125),Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3642,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z921,Z1751,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z383 1),Z3945,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1126 7),(R u7 Z1965 7),(R u116 Z2696 116)⟩,⟨⟨Z574,(R Z4023 u45 45),Z574,Z574⟩,(R (R (R u27 Z1343 27) u28 28) u155 155),(R Z2169 u122 122),Z2829⟩,⟨⟨(R u32 Z745 32),Z4124,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u27 Z1545 27),Z2362,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z189,Z3756,Z189,Z189⟩,(R u116 Z990 116),Z1795,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z434,Z3965,Z434,Z434⟩,Z1170,(R u71 Z2003 71),Z2745⟩,⟨⟨Z619,Z4042,Z619,Z619⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2219 u105 105) u123 123),Z2849⟩,⟨⟨(R u1 Z798 1),Z4142,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2409,Z3324⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3906,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1041,(R u116 Z1839 116),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z471,Z3983,Z471,Z471⟩,(R u57 (R u27 Z1220 27) 57),Z2045,(R u62 Z2768 62)⟩,⟨⟨(R u70 Z664 70),Z4062,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),Z2262,(R u116 Z2892 116)⟩,⟨⟨Z845,(R Z4162 u60 60),Z845,Z845⟩,(R Z1687 u105 105),Z2430,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,Z1730,Z2480⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3930,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1097 70),(R u70 Z1935 70),(R u116 Z2684 116)⟩,⟨⟨Z529,Z4007,Z529,Z529⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2811⟩,⟨⟨(R u71 Z717 71),(R Z4110 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1530 u96 96) u126 126),Z2329,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z937,Z1768,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z399 65),Z3951,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u7 Z1973 7),Z2700⟩,⟨⟨Z578,Z4027,Z578,Z578⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),Z2185,Z2835⟩,⟨⟨Z752,Z4128,Z752,Z752⟩,Z1550,(R Z2380 u126 126),Z3298⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3854,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u116 Z997 116),Z1799,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z443,Z3969,Z443,Z443⟩,(R u32 Z1178 32),Z2013,(R Z2751 u125 125)⟩,⟨⟨(R Z628 u69 69),Z4047,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1455,Z2250,Z2855⟩,⟨⟨(R u1 Z808 1),Z4147,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1640,Z2413,Z3351⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3912,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1051 u69 69),(R (R Z1874 u5 5) u45 45),(R u116 Z2621 116)⟩,⟨⟨(R u27 Z477 27),Z3991,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1229 27) 57),Z2059,Z2782⟩,⟨⟨(R u70 Z674 70),(R Z4081 u45 45),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1482 32),Z2266,(R u116 Z2902 116)⟩,⟨Z856,Z1696,Z2435,Z3413⟩⟩⟩,⟨⟨⟨⟨Z35,Z3545,Z35,Z35⟩,Z898,Z1741,Z2485⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3934 u60 60),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1103 70),(R u70 Z1944 70),(R u116 Z2688 116)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z4013,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,Z1309,Z2156,Z2815⟩,⟨⟨(R u71 Z726 71),Z4115,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 (R u27 Z1535 27) 32),(R u62 Z2343 62),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z950 u91 91),Z1774,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z411 65),Z3957,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1148 71),(R u71 Z1988 71),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z586,Z4032,Z586,Z586⟩,Z1417,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2839⟩,⟨⟨Z772,(R Z4133 u45 45),Z772,Z772⟩,Z1576,Z2388,(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3897,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1022,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u116 Z2579 116)⟩,⟨⟨Z454,(R Z3973 u60 60),Z454,Z454⟩,Z1193,Z2023,(R u62 Z2755 62)⟩,⟨⟨(R u6 Z641 6),Z4053,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1460,Z2254,Z2859⟩,⟨⟨(R u65 Z826 65),Z4152,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1650 1),Z2418,Z3373⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3918,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1057,Z1884,(R u116 Z2630 116)⟩,⟨⟨(R u27 Z490 27),Z3995,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1235 57),Z2063,Z2791⟩,⟨⟨Z682,Z4085,Z682,Z682⟩,(R u62 Z1488 62),Z2271,(R u57 Z2926 57)⟩,⟨Z866,Z1704,(R (R Z2459 u64 64) u176 176),Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3472,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z878,Z1716,Z2466⟩,⟨⟨(R u71 Z312 71),Z3923,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1073 6),(R Z1900 u69 69),(R u116 Z2677 116)⟩,⟨⟨Z513,Z4000,Z513,Z513⟩,(R u121 Z1261 121),(R u57 Z2080 57),(R Z2804 u126 126)⟩,⟨⟨(R u7 Z695 7),Z4103,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u62 (R u32 Z1494 32) 62),Z2311,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3633,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u27 Z907 27),Z1746,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z377 1),Z3942,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),Z1952,(R u116 Z2693 116)⟩,⟨⟨Z563,Z4020,Z563,Z563⟩,(R Z1320 u122 122),(R (R Z2166 u105 105) u122 122),Z2821⟩,⟨⟨Z735,(R Z4120 u60 60),Z735,Z735⟩,(R u32 (R u27 Z1541 27) 32),Z2357,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3706,Z163,Z163⟩,(R (R (R Z976 u28 28) u52 52) u148 148),Z1786,(R u121 Z2532 121)⟩,⟨⟨Z428,(R Z3962 u45 45),Z428,Z428⟩,(R u71 Z1156 71),(R u71 Z1999 71),Z2738⟩,⟨⟨Z613,(R Z4039 u45 45),Z613,Z613⟩,(R (R Z1426 u91 91) u96 96),Z2214,Z2845⟩,⟨⟨(R Z791 u96 96),(R Z4139 u45 45),(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1586 u91 91),Z2401,Z3320⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3903,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1035,(R u116 Z1833 116),Z2606⟩,⟨⟨Z466,Z3980,Z466,Z466⟩,(R Z1214 u96 96),Z2035,Z2765⟩,⟨⟨(R u6 Z651 6),Z4058,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1471,Z2259,(R u116 Z2886 116)⟩,⟨⟨(R u65 Z835 65),Z4158,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1679 65),Z2424,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,Z886,Z1724,Z2473⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3927,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1091 70),(R u6 Z1918 6),(R u116 Z2681 116)⟩,⟨⟨(R Z526 u91 91),Z4004,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),Z2135,Z2808⟩,⟨⟨(R u7 Z704 7),Z4107,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,(R Z2326 u125 125),(R u116 Z3098 116)⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,Z925,Z1754,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z386 1),Z3946,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),(R u7 Z1967 7),(R u116 Z2697 116)⟩,⟨⟨Z575,Z4024,Z575,Z575⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),Z2170,Z2830⟩,⟨⟨Z746,Z4125,Z746,Z746⟩,(R u27 Z1546 27),Z2366,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3757,Z190,Z190⟩,(R u116 Z992 116),Z1796,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z437,Z3966,Z437,Z437⟩,(R u32 Z1172 32),(R u71 Z2004 71),(R Z2747 u125 125)⟩,⟨⟨Z622,Z4043,Z622,Z622⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2220 u105 105) u123 123),Z2850⟩,⟨⟨(R u1 Z802 1),Z4143,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2410,Z3325⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3907,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1043,(R u116 Z1841 116),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,(R u57 Z1223 57),Z2049,(R u62 Z2770 62)⟩,⟨⟨(R u70 Z667 70),Z4078,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1479 u125 125),Z2263,(R u116 Z2896 116)⟩,⟨⟨Z847,Z4164,Z847,Z847⟩,Z1693,Z2432,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,Z895,Z1731,Z2482⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3931,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1099 70),(R u70 Z1938 70),(R u116 Z2685 116)⟩,⟨⟨Z532,Z4008,Z532,Z532⟩,Z1298,(R (R Z2142 u58 58) u170 170),Z2812⟩,⟨⟨(R u71 Z720 71),Z4112,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1531 u96 96) u126 126),Z2340,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z945 u91 91),Z1769,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z402 65),Z3952,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1142 71),(R u7 Z1976 7),Z2713⟩,⟨⟨Z579,Z4028,Z579,Z579⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2188,Z2836⟩,⟨⟨(R u32 Z755 32),(R Z4129 u60 60),(R u32 Z755 32),(R u32 Z755 32)⟩,(R u27 Z1552 27),(R Z2381 u126 126),Z3307⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3866,(R u6 Z261 6),(R u6 Z261 6)⟩,Z998,Z1800,(R u116 Z2570 116)⟩,⟨⟨Z450,Z3970,Z450,Z450⟩,(R u32 Z1181 32),Z2016,(R Z2752 u125 125)⟩,⟨⟨Z633,Z4049,Z633,Z633⟩,Z1456,Z2251,Z2856⟩,⟨⟨(R u1 Z811 1),Z4148,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1644 1),Z2414,Z3352⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3915,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1053 u69 69),Z1879,(R u116 Z2623 116)⟩,⟨⟨(R u27 Z480 27),Z3992,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1231 27) 57),Z2060,Z2783⟩,⟨⟨(R u70 Z676 70),Z4082,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u62 (R u32 Z1485 32) 62),Z2268,(R u116 Z2903 116)⟩,⟨Z858,Z1698,Z2444,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3546,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u27 Z900 27),Z1742,Z2486⟩,⟨⟨Z368,Z3937,Z368,Z368⟩,Z1105,(R u70 Z1946 70),(R u116 Z2689 116)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z4014,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,Z1312,Z2158,Z2817⟩,⟨⟨(R u71 Z727 71),Z4116,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1537 32),(R u62 Z2345 62),Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z951,Z1777,(R u121 Z2525 121)⟩,⟨⟨(R Z417 u105 105),Z3958,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1150 71),(R u71 Z1991 71),Z2727⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4034,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1421,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2840⟩,⟨⟨Z778,(R Z4134 u45 45),Z778,Z778⟩,(R (R Z1581 u91 91) u96 96),Z2389,(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3898,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1025 u5 5),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u116 Z2580 116)⟩,⟨⟨Z457,(R Z3974 u60 60),Z457,Z457⟩,Z1196,Z2025,(R u62 Z2758 62)⟩,⟨⟨(R u6 Z644 6),(R Z4054 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,Z2255,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z828 65),Z4153,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1656 1),Z2419,Z3375⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3919,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1060 6),Z1886,(R Z2646 u123 123)⟩,⟨⟨(R u27 Z493 27),Z3996,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u121 Z1249 121),(R u57 Z2067 57),Z2792⟩,⟨⟨Z686,Z4086,Z686,Z686⟩,(R u62 Z1490 62),Z2274,(R u57 Z2927 57)⟩,⟨Z868,Z1705,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
