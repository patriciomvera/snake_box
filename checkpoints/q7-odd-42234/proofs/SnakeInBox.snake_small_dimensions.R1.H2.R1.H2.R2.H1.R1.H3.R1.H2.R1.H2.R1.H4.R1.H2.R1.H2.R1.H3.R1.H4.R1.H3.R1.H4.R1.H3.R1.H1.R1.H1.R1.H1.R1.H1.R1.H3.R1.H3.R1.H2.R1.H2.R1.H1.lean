import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375425) (lf 286739) (lf 286739)) (lf 7315234859) (lf 58829979607107) (lf 1117024664621449384)) (node (node (lf 954862087519273109) (lf 3375485) (lf 954862087519273109) (lf 954862087519273109)) (lf 12148170915) (lf 132505178579145) (lf 9298240007367613317292)) (node (node (lf 8117414157133615939732) (lf 123158724870216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276715) (lf 122060489179290) (lf 140754200477928)) (node (lf 125905424130211) (lf 1441185969645944864) (lf 9371954918371161129118) (lf 3260675))) (node (node (node (lf 1679517) (lf 3211601) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 1053962173398212802) (lf 130307900137643)) (node (node (lf 101715094462613) (lf 109961363914776) (lf 101715094462613) (lf 101715094462613)) (lf 101716973625493) (lf 51132995625029) (lf 140203773485231)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 105180088500219139439820828) (lf 139104127525053)) (node (lf 96218610196643) (lf 55530505150531) (lf 1153045214564942032) (lf 3162383))) (node (node (node (lf 1812127763) (lf 3375461) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 14832738501) (lf 59930565189709)) (node (node (lf 10404368998033204142098) (lf 123156577386536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639541) (lf 14899789974) (lf 132507192074449)) (node (node (lf 123156108132504) (lf 128658162139236) (lf 123156108132504) (lf 123156108132504)) (lf 139100905971885) (lf 139103053717661) (lf 141304358887647)) (node (lf 101716705222793) (lf 125908377247941) (lf 1053967672365564066) (lf 3195163))) (node (node (node (lf 10182836931263069331474) (lf 3457393) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 132503030849709) (lf 14966972615) (lf 139104127639781)) (node (node (lf 1946378261) (lf 131953475846196) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 52233044189211) (lf 811091)) (node (node (lf 15235080355) (lf 139654083887216) (lf 15235080355) (lf 15235080355)) (lf 4228341807) (lf 15101321435) (lf 141304358969569)) (node (lf 129204361732267) (lf 110514274869385) (lf 1062977070778040516) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 120410416455883) (lf 1925227)) (node (node (lf 1252017190694215698) (lf 3473789) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 837768498751226002) (lf 1080978823360118984) (lf 62129856929839)) (node (node (lf 4228128799) (lf 131954818023496) (lf 4228128799) (lf 4228128799)) (lf 7010609527555859234970) (lf 53332555816989) (lf 140754200363192)) (node (lf 99517413531813) (lf 5033730115) (lf 53332690051105) (lf 3449251))) (node (node (node (lf 647199) (lf 3359067) (lf 647199) (lf 647199)) (lf 4228259887) (lf 7315497035) (lf 129207851638955)) (node (node (lf 101715631349909) (lf 125354526933016) (lf 101715631349909) (lf 101715631349909)) (lf 828761849185206420) (lf 6241820693) (lf 1144046262788145326)) (node (node (lf 14966579351) (lf 131956025983066) (lf 14966579351) (lf 14966579351)) (lf 4094074925) (lf 123709890977949) (lf 139104060407996)) (node (lf 1384489) (lf 55531042086981) (lf 1153045214430625952) (lf 3293455))) (node (node (node (lf 10403094675) (lf 3539301) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 1695823) (lf 68727060930661)) (node (node (lf 120407060603027) (lf 131952670539816) (lf 120407060603027) (lf 120407060603027)) (lf 8120639529) (lf 6510256201) (lf 132507057856721)) (node (node (lf 3422855203) (lf 139653278580836) (lf 3422855203) (lf 3422855203)) (lf 1135011022429913244) (lf 9298167940976811278492) (lf 140204310388927)) (node (lf 8560081976655523119240) (lf 1026937276964839618) (lf 1603340847750594596) (lf 3178785))) (node (node (node (lf 117108257235091) (lf 3424627) (lf 117108257235091) (lf 117108257235091)) (lf 131953275027628) (lf 1712209) (lf 139104127639725)) (node (node (lf 6241361941) (lf 109963645616186) (lf 6241361941) (lf 6241361941)) (lf 136351858458776) (lf 12765570287955625000986) (lf 2023651)) (node (lf 1351717) (lf 69823216705567) (lf 15101321423) (lf 141304224686305)) (node (lf 102816082649251) (lf 128107132035269) (lf 1062977070777794724) (lf 3391797)))) (node (node (node (node (lf 145140366901257) (lf 3293509) (lf 145140366901257) (lf 145140366901257)) (lf 12684992683) (lf 129207314784459) (lf 61030076801067)) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (lf 11363464596172608782356) (lf 6107603027) (lf 69826438324271)) (node (node (lf 6375596059) (lf 119860995244116) (lf 6375596059) (lf 6375596059)) (lf 846779546229620890) (lf 68725718605901) (lf 208915598770236)) (node (lf 810742502202319010) (lf 13624713411) (lf 6510223393) (lf 3211529))) (node (node (node (lf 1695903) (lf 3277149) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 100344827939109294114947140) (lf 1062978719843958954)) (node (node (lf 828746454143238280) (lf 136349643374616) (lf 828746454143238280) (lf 828746454143238280)) (lf 1396149973103820822) (lf 120960574849172) (lf 62129856716849)) (node (node (lf 2214830105) (lf 125359358771296) (lf 2214830105) (lf 2214830105)) (lf 8389107741) (lf 139103053766861) (lf 210015244632158)) (node (lf 128104447402149) (lf 117111478853827) (lf 6778806307) (lf 3227925))) (node (node (node (lf 12013756563) (lf 3309933) (lf 12013756563) (lf 12013756563)) (lf 62125695688745) (lf 7449862223) (lf 68727060930605)) (node (node (lf 120409073901723) (lf 102266661453876) (lf 120409073901723) (lf 120409073901723)) (lf 8120639541) (lf 5704851481) (lf 141303419314353)) (node (node (lf 3422904355) (lf 2064508) (lf 3422904355) (lf 3422904355)) (lf 516155) (lf 53332690034767) (lf 1153061708850118846)) (node (lf 1400875) (lf 13490512067) (lf 128108474425541) (lf 3309861))) (node (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (lf 434227) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 12684861595) (lf 125356808634426) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051482) (lf 122610379350219) (lf 17114800375)) (node (lf 29140078370853) (lf 140200551866527) (lf 140202833862815) (lf 1157564759124345056)) (node (lf 837765199746654370) (lf 936859236700815496) (lf 136904835899593) (lf 3359031)))) (node (node (node (node (lf 13423149193) (lf 3342667) (lf 13423149193) (lf 13423149193)) (lf 15906250925) (lf 129207314768067) (lf 131407546245347)) (node (node (lf 2214797333) (lf 3539327) (lf 2214797333) (lf 2214797333)) (lf 101716973740181) (lf 6107586579) (lf 132507192090799)) (node (node (lf 10805829787) (lf 128657088397396) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 68725987057741) (lf 1711436585126035516)) (node (lf 1368103) (lf 15235375299) (lf 141302345490641) (lf 3244301))) (node (node (node (lf 1543675923) (lf 3342687) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 15906480331) (lf 68727060930667)) (node (node (lf 50031738724379) (lf 102265856147496) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 120960574849172) (lf 1657386792661942320)) (node (node (lf 123705863954585) (lf 136354475212896) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 123709890928797) (lf 1720444884026638398)) (node (lf 101716705222821) (lf 125908377182403) (lf 15369789635) (lf 3211543))) (node (node (node (lf 46732801122323) (lf 3309935) (lf 46732801122323) (lf 46732801122323)) (lf 7583703085) (lf 16040730831) (lf 132507057873125)) (node (node (lf 981886983952629915) (lf 123157382692916) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825541145) (lf 8120967193) (lf 8892402629997261095088)) (node (node (lf 12013838499) (lf 138554169589866) (lf 12013838499) (lf 12013838499)) (lf 516127) (lf 69825498701855) (lf 141304359002361)) (node (lf 10994520702001000833058) (lf 1646665) (lf 130307766132933) (lf 3162411))) (node (node (node (lf 810733705035423890) (lf 3473785) (lf 810733705035423890) (lf 810733705035423890)) (lf 483379) (lf 123709085573321) (lf 9298240007368016167116)) (node (node (lf 14832378013) (lf 136351925076026) (lf 14832378013) (lf 14832378013)) (lf 105016045559979) (lf 122060556427466) (lf 141303956300009)) (node (lf 10773132750418941878306) (lf 139650795946142) (lf 140202699612367) (lf 3187075)) (node (lf 1417261) (lf 1663051) (lf 136905372803241) (lf 3391803))))) (node (node (node (node (node (lf 548899) (lf 3408193) (lf 548899) (lf 548899)) (lf 3288703013) (lf 12175256455500821782594) (lf 1080992018976014504)) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 132506252353741) (lf 1957999)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 1810525) (lf 1153058410315186360)) (node (lf 99517413499043) (lf 1441185969377509408) (lf 1843297) (lf 3293443))) (node (node (node (lf 1679533) (lf 3277139) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 1679437) (lf 131407411962059)) (node (node (lf 101715631349911) (lf 116558433779736) (lf 101715631349911) (lf 101715631349911)) (lf 103915996881045) (lf 51132995624981) (lf 1144046262788374734)) (node (node (lf 12819095707) (lf 123159932829786) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 123709890978005) (lf 140754468831452)) (node (lf 11275657378) (lf 55531042021443) (lf 1013431976714698912) (lf 3211535))) (node (node (node (lf 5570224147) (lf 3391845) (lf 5570224147) (lf 5570224147)) (lf 16040452267) (lf 15906480325) (lf 59930565189677)) (node (node (lf 102815008792731) (lf 125355600674856) (lf 102815008792731) (lf 102815008792731)) (lf 466985) (lf 16510599318) (lf 132507192074417)) (node (node (lf 1335331) (lf 131956697071716) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 9298167940976811344076) (lf 141304358887615)) (node (lf 128104984289417) (lf 954875284611965122) (lf 1876069) (lf 3244315))) (node (node (node (lf 10182981046451145187346) (lf 3482023) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132503030849705) (lf 16040714439) (lf 130307900350669)) (node (node (lf 6241361947) (lf 136351522422836) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 51133398278171) (lf 811059)) (node (node (lf 12013887651) (lf 138555109113976) (lf 12013887651) (lf 12013887651)) (lf 4228341791) (lf 123710025195727) (lf 141304358904033)) (node (lf 102815948431523) (lf 128107132035271) (lf 1062977070778040484) (lf 3326251)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (lf 7315365933) (lf 129206509478091) (lf 61030211084331)) (node (node (lf 87421443301523) (lf 3506557) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 1080987069898670284) (lf 69826572574799)) (node (node (lf 6375612447) (lf 136352864600136) (lf 6375612447) (lf 6375612447)) (lf 855787295844221098) (lf 51133398294605) (lf 2072701)) (node (lf 125905692598437) (lf 6644392003) (lf 6510338129) (lf 3482023))) (node (node (node (lf 647215) (lf 3391835) (lf 647215) (lf 647215)) (lf 7449485359) (lf 6241755205) (lf 1071986469458690250)) (node (node (lf 101715094446217) (lf 1245208) (lf 101715094446217) (lf 101715094446217)) (lf 846776247694688404) (lf 12544200348022960848916) (lf 1144045712696787118)) (node (node (lf 14966841503) (lf 136354072559706) (lf 14966841503) (lf 14966841503)) (lf 4094074909) (lf 121510733455565) (lf 1153060608667254972)) (node (lf 26940786663461) (lf 11953868503918762827842) (lf 1859683) (lf 3326223))) (node (node (node (lf 12013707411) (lf 3359083) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 5436465227) (lf 62129722662989)) (node (node (lf 120409073885339) (lf 136350717116456) (lf 120409073885339) (lf 120409073885339)) (lf 8120639513) (lf 8120967253) (lf 141303419347153)) (node (node (lf 6644080675) (lf 1917034) (lf 6644080675) (lf 6644080675)) (lf 1135011022429847708) (lf 9298154428528259072156) (lf 140204310257855)) (node (lf 8560118005452542083208) (lf 1026937276964864197) (lf 1603336999258325028) (lf 3277089))) (node (node (node (lf 99516339626131) (lf 3473779) (lf 99516339626131) (lf 99516339626131)) (lf 131953275027624) (lf 62127843434569) (lf 139104396091621)) (node (node (lf 6241624093) (lf 116560715481146) (lf 6241624093) (lf 6241624093)) (lf 136351858360472) (lf 12765570287955624935450) (lf 2023603)) (node (lf 29139809902627) (lf 8523341871) (lf 17114603743) (lf 141303956250849)) (node (lf 129204361715875) (lf 114912455598217) (lf 136905372803301) (lf 3424565)))) (node (node (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 120410416439491) (lf 13355938164705535475786)) (node (node (lf 86871620378770) (lf 3408255) (lf 86871620378770) (lf 86871620378770)) (lf 11363446580124630417428) (lf 5704933443) (lf 13503521126143666798638)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 68725718605853) (lf 208915598639164)) (node (lf 1026915284316102818) (lf 15235326147) (lf 12986944728738600452128) (lf 3227913))) (node (node (node (lf 1695919) (lf 3342685) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 828750302635278472) (lf 138548666662936) (lf 828750302635278472) (lf 828750302635278472)) (lf 1396146674166186006) (lf 14765695124) (lf 1657386792662171728)) (node (node (lf 6509830173) (lf 1835104) (lf 6509830173) (lf 6509830173)) (lf 68723570810925) (lf 139103053766813) (lf 210015244632126)) (node (lf 101716705222823) (lf 125907571876035) (lf 7181459523) (lf 3277077))) (node (node (node (lf 801725406134829203) (lf 3342701) (lf 801725406134829203) (lf 801725406134829203)) (lf 7583703087) (lf 14027448523) (lf 68726792429645)) (node (node (lf 120409073868947) (lf 109963242962996) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 8120868889) (lf 132506789224625)) (node (node (lf 6644129827) (lf 2080894) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 69825498701915) (lf 1153061708849987774)) (node (lf 58827831877675) (lf 13893181639) (lf 128108474425509) (lf 3227943))) (node (node (node (lf 117108525703317) (lf 3408249) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 14832345243) (lf 1523770) (lf 14832345243) (lf 14832345243)) (lf 11584825526706189451290) (lf 122610379350171) (lf 2040055)) (node (lf 55528357437477) (lf 105015844126878) (lf 14967070927) (lf 1157564758855909600)) (node (lf 1053937981860438178) (lf 1044945627757707400) (lf 136904835899561) (lf 3408183)))) (node (node (node (node (lf 368669) (lf 3375437) (lf 368669) (lf 368669)) (lf 12684992677) (lf 981897982156300482) (lf 131407546245323)) (node (node (lf 3825410069) (lf 92369177608216) (lf 3825410069) (lf 3825410069)) (lf 103915996995733) (lf 12470404363979179180050) (lf 140203907735759)) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 68725987057693) (lf 141304224653533)) (node (lf 2751782947) (lf 1017924579749298371) (lf 141302345490593) (lf 3260685))) (node (node (node (lf 1812111379) (lf 3473761) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 14027432133) (lf 62129722712141)) (node (node (lf 50031738740763) (lf 109962437656616) (lf 50031738740763) (lf 50031738740763)) (lf 466997) (lf 14966907031) (lf 1657386792527724592)) (node (node (lf 123705863938201) (lf 138553498501216) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 139103322218701) (lf 141304358953199)) (node (lf 101716168319113) (lf 117111747322053) (lf 15369789603) (lf 3227927))) (node (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (lf 7583703081) (lf 13893198023) (lf 139104396091627)) (node (node (lf 981886983818403986) (lf 125356405981236) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639529) (lf 8120770585) (lf 9445818464107209818288)) (node (node (lf 15235063971) (lf 139653681234026) (lf 15235063971) (lf 15235063971)) (lf 1040447) (lf 69825364451407) (lf 141304359002353)) (node (lf 10994736874783114616866) (lf 44535120437257) (lf 130307766132901) (lf 3195179))) (node (node (node (lf 954848893111279762) (lf 3539321) (lf 954848893111279762) (lf 954848893111279762)) (lf 417827) (lf 132505178595529) (lf 9298240007368016167084)) (node (node (lf 12684861589) (lf 138550948364346) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 122060556427418) (lf 141303956299961)) (node (lf 10773348923201055662114) (lf 1144019321196232862) (lf 140202699612319) (lf 3195139)) (node (lf 3288703019) (lf 43435877294147) (lf 132506789159081) (lf 3440955))))) (node (node (node (node (node (lf 141841429446674) (lf 3440961) (lf 141841429446674) (lf 141841429446674)) (lf 7315267629) (lf 12175328513094859710530) (lf 1117020815994978472)) (node (node (lf 1677910035) (lf 3416479) (lf 1677910035) (lf 1677910035)) (lf 12550824099) (lf 132506252353737) (lf 69826572574827)) (node (node (lf 2214846491) (lf 1638472) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 53332555817045) (lf 140754200477880)) (node (lf 125905692565667) (lf 1441184869865881632) (lf 6510338141) (lf 3350935))) (node (node (node (lf 13691617436) (lf 3391829) (lf 13691617436) (lf 13691617436)) (lf 3288719403) (lf 5436448843) (lf 131407411962027)) (node (node (lf 101715094462601) (lf 119856968712216) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163571364) (lf 46734814781461) (lf 1144046262788374702)) (node (node (lf 14966579355) (lf 125358956118106) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 123709890977997) (lf 140754468831420)) (node (lf 11678318759) (lf 46734412161093) (lf 1153045214564941984) (lf 3244303))) (node (node (node (lf 5570256915) (lf 3424613) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 15906611405) (lf 68726792478797)) (node (node (lf 120407194837147) (lf 1376296) (lf 120407194837147) (lf 120407194837147)) (lf 466969) (lf 16510402710) (lf 141303419363537)) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (lf 851282596235411612) (lf 8265136760400524181660) (lf 141304358756543)) (node (lf 128105521160329) (lf 1026932878649893058) (lf 59930162520101) (lf 3277083))) (node (node (node (lf 86321931657363) (lf 3359091) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 16040845519) (lf 130307900350637)) (node (node (lf 4093911069) (lf 138550545711156) (lf 4093911069) (lf 4093911069)) (lf 101716906541208) (lf 52232909905947) (lf 679987)) (node (node (lf 15235113123) (lf 139654620758136) (lf 15235113123) (lf 15235113123)) (lf 8523341883) (lf 140202833862875) (lf 141304224751857)) (node (lf 129204227498147) (lf 114912455614601) (lf 1044961022799544484) (lf 3260721)))) (node (node (node (node (lf 13020446866) (lf 3391811) (lf 13020446866) (lf 13020446866)) (lf 11879686315) (lf 120410282221763) (lf 59930565173291)) (node (node (lf 10268893331) (lf 3539325) (lf 10268893331) (lf 10268893331)) (lf 29140480991253) (lf 1080987069898670280) (lf 69826572574767)) (node (node (lf 2080595991) (lf 138551887888456) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 68725718605909) (lf 68726792364093)) (node (lf 125906229469349) (lf 97322144410151951708749891) (lf 6510338081) (lf 3547567))) (node (node (node (lf 148439304618014) (lf 3440987) (lf 148439304618014) (lf 148439304618014)) (lf 3154468903) (lf 7315497029) (lf 1071986469458690218)) (node (node (lf 720660063086346376) (lf 128653061865496) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163456660) (lf 121510330671253) (lf 1974385)) (node (node (lf 1318945) (lf 138553095848026) (lf 1318945) (lf 1318945)) (lf 8389107765) (lf 139103053766869) (lf 2089087)) (node (lf 10920724719606218145800) (lf 11953940561512800755778) (lf 7181475939) (lf 3178773))) (node (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 6375989323) (lf 62129722662957)) (node (node (lf 102815008776339) (lf 138549740404776) (lf 102815008776339) (lf 102815008776339)) (lf 3825639465) (lf 6510256153) (lf 141303419347121)) (node (node (lf 2886000675) (lf 1966192) (lf 2886000675) (lf 2886000675)) (lf 1135011022027194524) (lf 9298167940976408625308) (lf 140203773386943)) (node (lf 8560118009301034123400) (lf 179225630408775) (lf 1603340847750348836) (lf 3195173))) (node (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (lf 131953275011240) (lf 62128917192783) (lf 132507057823949)) (node (node (lf 10805813403) (lf 119859250413626) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 12765561280206010400794) (lf 1859763)) (node (lf 55528088969251) (lf 8523341855) (lf 15101321375) (lf 1157564759124410608)) (node (lf 129205167055019) (lf 128106595131529) (lf 132506789388489) (lf 3473717)))) (node (node (node (node (lf 11275534473) (lf 3162443) (lf 11275534473) (lf 11275534473)) (lf 11879686309) (lf 129206509461699) (lf 13355938164705535475754)) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 5704933395) (lf 140203907735787)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 53332555767885) (lf 1711436585126035516)) (node (lf 1026919682362613922) (lf 13624729795) (lf 141302345490653) (lf 3178765))) (node (node (node (lf 13825851550) (lf 3211615) (lf 13825851550) (lf 13825851550)) (lf 7449468967) (lf 13758980293) (lf 1941613)) (node (node (lf 828750302635262088) (lf 139648178307096) (lf 828750302635262088) (lf 828750302635262088)) (lf 1396149973103722518) (lf 14295793812) (lf 1657386792662171696)) (node (node (lf 6509830169) (lf 128657893703776) (lf 6509830169) (lf 6509830169)) (lf 68723570810909) (lf 123709890928845) (lf 210015244501054)) (node (lf 128104984289447) (lf 117111747289283) (lf 7181459491) (lf 3293461))) (node (node (node (lf 1220629) (lf 3211631) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 14027448519) (lf 68726792429613)) (node (node (lf 837756402579759250) (lf 116560312827956) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 8120967241) (lf 9445818464107210014928)) (node (node (lf 11208532131) (lf 131957099724906) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 53332690034719) (lf 1153061708313116862)) (node (lf 58827831894059) (lf 13893165251) (lf 130307497681093) (lf 3424553))) (node (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 12396644407632502292552) (lf 139104127590605)) (node (node (lf 10805813397) (lf 128655343566906) (lf 10805813397) (lf 10805813397)) (lf 11584834533905444192282) (lf 121510733373595) (lf 2089207)) (node (lf 55528894308389) (lf 139650796044462) (lf 17114587355) (lf 1157563659344281824)) (node (lf 1053944579064430763) (lf 1044949476249747592) (lf 128108474212521) (lf 3424567)))) (node (node (node (node (lf 147339658756124) (lf 3391821) (lf 147339658756124) (lf 147339658756124)) (lf 15906218149) (lf 1053955576194228418) (lf 131407546245291)) (node (node (lf 88520954929301) (lf 98966247473176) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447589) (lf 1744981) (lf 140203907735727)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (lf 8389107771) (lf 68725718556749) (lf 141304224653501)) (node (lf 3154452519) (lf 1613893) (lf 141302345474257) (lf 3293453))) (node (node (node (lf 3422724115) (lf 3490145) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 14832771277) (lf 62129722712109)) (node (node (lf 50031738707987) (lf 116559507521576) (lf 50031738707987) (lf 50031738707987)) (lf 3825639465) (lf 16577716375) (lf 132507192107241)) (node (node (lf 88521290514584) (lf 139653010145376) (lf 88521290514584) (lf 88521290514584)) (lf 139100906021037) (lf 139103322218653) (lf 141304358953183)) (node (lf 128105521160357) (lf 125907840344261) (lf 15772442819) (lf 3277079))) (node (node (node (lf 46732801155093) (lf 3408241) (lf 46732801155093) (lf 46732801155093)) (lf 11216124826914795126824) (lf 14966972619) (lf 132507057873101)) (node (node (lf 1286173) (lf 1474612) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 1794139) (lf 9445818464106941382832)) (node (node (lf 11476983971) (lf 136355548954736) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 69825364451359) (lf 141304359002337)) (node (lf 96218878664867) (lf 114912455614661) (lf 128108474179749) (lf 3244331))) (node (node (node (lf 954862087250813074) (lf 3187075) (lf 954862087250813074) (lf 954862087250813074)) (lf 417811) (lf 132506252353743) (lf 8855504637150434525356)) (node (node (lf 14832345237) (lf 139650460008506) (lf 14832345237) (lf 14832345237)) (lf 103916399648923) (lf 999920078253801626) (lf 136905775456441)) (node (lf 95119098552483) (lf 1441185969646010416) (lf 17114587343) (lf 3219847)) (node (lf 3020251173) (lf 58829979623499) (lf 136904835670185) (lf 3522875))))) (node (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 113813212455107) (lf 1117024664621220008)) (node (node (lf 2080579607) (lf 3441021) (lf 2080579607) (lf 2080579607)) (lf 12550824083) (lf 1008921229322191048) (lf 62129856929871)) (node (node (lf 2214846487) (lf 128656283091016) (lf 2214846487) (lf 2214846487)) (lf 102816351084699) (lf 68725987057755) (lf 136905708339384)) (node (lf 125906229436579) (lf 1597507) (lf 53332690051153) (lf 3416479))) (node (node (node (lf 385055) (lf 3424597) (lf 385055) (lf 385055)) (lf 3288719399) (lf 5167996997) (lf 131407411765419)) (node (node (lf 88520954912905) (lf 123155503644696) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163571348) (lf 6241820741) (lf 1080995317913600174)) (node (node (lf 12819095703) (lf 1785946) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 139103322218715) (lf 140754468700348)) (node (lf 11678310562) (lf 55531042054213) (lf 1153045214564843680) (lf 3260687))) (node (node (node (lf 10134659219) (lf 3457381) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 102814874558611) (lf 128654135607336) (lf 102814874558611) (lf 102814874558611)) (lf 991289) (lf 135254830006422) (lf 141303419347177)) (node (node (lf 2885984291) (lf 138553766936676) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913260) (lf 9298167940976811344028) (lf 140204310388959)) (node (lf 6789194545579406164104) (lf 1026937276696404162) (lf 1603340847750594628) (lf 3359007))) (node (node (node (lf 99516071190675) (lf 3391859) (lf 99516071190675) (lf 99516071190675)) (lf 97318457409704) (lf 8781650092566125297862) (lf 139104127639757)) (node (node (lf 6241394717) (lf 139650057355316) (lf 6241394717) (lf 6241394717)) (lf 136351858458792) (lf 12765570287955625001034) (lf 203416228479026)) (node (node (lf 8338730055520019054755) (lf 139654889193596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705583) (lf 123710025195679) (lf 141304224751841)) (node (lf 129205167038635) (lf 128106595147913) (lf 1062975421309026468) (lf 3375413)))) (node (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (lf 11611234469) (lf 129206375243971) (lf 59930564976683)) (node (node (lf 10671562903) (lf 3359103) (lf 10671562903) (lf 10671562903)) (lf 11363464596172608782372) (lf 1080987069898653896) (lf 69826438324303)) (node (node (lf 4228112411) (lf 139651399532616) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 51133398294557) (lf 208915598770268)) (node (lf 125906229502117) (lf 13356277955) (lf 6510321697) (lf 3383707))) (node (node (node (lf 1433759) (lf 3490139) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 828750302635278484) (lf 131951596797976) (lf 828750302635278484) (lf 828750302635278484)) (lf 1396149973103820838) (lf 14765695172) (lf 62129856946225)) (node (node (lf 6509830175) (lf 139652607492186) (lf 6509830175) (lf 6509830175)) (lf 8389107757) (lf 121510733455517) (lf 69826438225983)) (node (lf 10920724719606218129416) (lf 112713432342723) (lf 6778806339) (lf 3195157))) (node (node (node (lf 12013723795) (lf 3457387) (lf 12013723795) (lf 12013723795)) (lf 3288719401) (lf 7449731147) (lf 68727060930637)) (node (node (lf 120407194820755) (lf 139649252048936) (lf 120407194820755) (lf 120407194820755)) (lf 3825639449) (lf 8120868937) (lf 141303419314385)) (node (node (lf 6644097059) (lf 2031736) (lf 6644097059) (lf 6644097059)) (lf 1564735) (lf 1826911) (lf 1153061708850118878)) (node (lf 8560118009301034107016) (lf 113812943986883) (lf 130307766132963) (lf 3227941))) (node (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 1466419) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 10537361557) (lf 123157785346106) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051498) (lf 12765570287405265141786) (lf 16510632114)) (node (lf 55528894275619) (lf 140200551866543) (lf 140202833862863) (lf 1157564759124410592)) (node (lf 129205167022243) (lf 1044949476249747652) (lf 132506789388457) (lf 3522869)))) (node (node (node (node (lf 13423018121) (lf 3195211) (lf 13423018121) (lf 13423018121)) (lf 12685025453) (lf 129207314800843) (lf 13355929156955920744490)) (node (node (lf 18143619768341) (lf 3473791) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608667668) (lf 6107586627) (lf 132507192090831)) (node (node (lf 86441664369572614550798358) (lf 1736788) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124085) (lf 68725987057749) (lf 1711436585126035516)) (node (lf 1026919682631049378) (lf 15235342531) (lf 123710025212065) (lf 3195149))) (node (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 14832738507) (lf 62129722712165)) (node (node (lf 1269787) (lf 98967321215016) (lf 1269787) (lf 1269787)) (lf 1396149972701069334) (lf 120960574849172) (lf 13577312605488510795824)) (node (node (lf 10625756950164884652056) (lf 131956428636256) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 103916399665325) (lf 139103322218709) (lf 1720444884026638398)) (node (lf 128104447402121) (lf 125907840311491) (lf 15772459235) (lf 3162391))) (node (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (lf 62125695672361) (lf 14966989007) (lf 110016382146554406048989228)) (node (node (lf 981871590655615122) (lf 119858847760436) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 6510157849) (lf 9445818464107210014896)) (node (node (lf 11476967587) (lf 136355146301546) (lf 11476967587) (lf 11476967587)) (lf 516143) (lf 69825498701903) (lf 1148553160883421374)) (node (lf 58827831861283) (lf 113263121064130) (lf 125909316706469) (lf 3457321))) (node (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 132505178595533) (lf 139104127590573)) (node (node (lf 12684894365) (lf 131953878499386) (lf 12684894365) (lf 12684894365)) (lf 105016045559987) (lf 122610245001371) (lf 25233924152)) (node (lf 55528894341157) (lf 139650796044446) (lf 14967070879) (lf 3162371)) (node (lf 1053944578930204834) (lf 1044949476249731208) (lf 136905372803273) (lf 3359035)))) (node (node (node (node (lf 1417373) (lf 3178833) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 1053962173398221003) (lf 130307900334283)) (node (node (lf 84122774184073) (lf 102264782405656) (lf 84122774184073) (lf 84122774184073)) (lf 103916265447573) (lf 5704933397) (lf 140203773485263)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 68725718556701) (lf 141304224522429)) (node (lf 1324083581899038754) (lf 55530236715075) (lf 141302345474209) (lf 3326221))) (node (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (lf 16040468655) (lf 15906513101) (lf 68726792478821)) (node (node (lf 10404224882845128286226) (lf 119858042454056) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639449) (lf 16510599366) (lf 141303419363561)) (node (node (lf 123156108132508) (lf 1867876) (lf 123156108132508) (lf 123156108132508)) (lf 139100906021021) (lf 139103053717709) (lf 141304358953151)) (node (lf 128104447385737) (lf 125908377215173) (lf 15772442787) (lf 3162395))) (node (node (node (lf 46732801187861) (lf 3441009) (lf 46732801187861) (lf 46732801187861)) (lf 97318524526761) (lf 16040714443) (lf 132507057873069)) (node (node (lf 2214830107) (lf 128654940913716) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 52233044189259) (lf 9445818463007429755056)) (node (node (lf 12013854883) (lf 138554572243056) (lf 12013854883) (lf 12013854883)) (lf 8523341855) (lf 12913153249393756454942) (lf 141304358969585)) (node (lf 102816082665643) (lf 128106595147973) (lf 130307497435301) (lf 3260715))) (node (node (node (lf 954862087519248530) (lf 3219847) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550840499) (lf 123709085556937) (lf 9298240007368015970476)) (node (node (lf 14832607389) (lf 116561655005256) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 120960977551514) (lf 141303956185273)) (node (lf 99517145063587) (lf 1441185969646010400) (lf 17114587295) (lf 3227907)) (node (lf 4094009387) (lf 58829979639883) (lf 1117024664621449416) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1a5abc6290a012d561388a9505762d4e44387f505612d4644a8732969f00240268ac4969b18a41894b4b80a203525a4c6490e1d2d1e341862c90eb21d443b8b45912a29da5a1c34f0e652d06026830c967f225459ec87710ea2cee16386f696730d6c59bc2c714752cd614486ee966721d443b8895108d2cc65948806965f0b1c596ca2f14352cae44b86b91653218c43043db87b606ba593c2830ddd2c962f68a4c96471bd425f4b218dea1d3a58fc637158d1e963d2802c963b2b7c158483d907e20f258dc5b7163309fc3774b178c721c3a58ac00901a62b12589c6f50ddd2c4620c8991060e1402587c6490b8d2c3637a84c29617140c5824b0986461c4a3a3c7470c551e1e3c3888315292c1e37b864912ed2c16517871296071c4c0ba8b01911a1fbc147488f911e224442d4aff84fe0c3257ec07501692bee534871295f31c3c534873095ef25dc37b4a2f945e221a4e6c5bf13992bd6138828e95db01545764af38d061d42578c06f05552bbe173807505d52bb61ce84b495d72b6437746258c4a0c4a574c6f30e012b9e354862a95cb01741494ae386b6211c570c2af15bf22543fac8770fe927760ba828f13ee277256ec2c10ded1e3e2a78a310f1e223c4234adb862e0bc2432c78f10ca1b9a56cc0070012170256bc3150e252b5617080b495a7096c35a4ad194120ac2567c6850e612b3616f8702959726dc2e44ac98a4e1c9a563c5ad0b912b1620e850095870d545034ac18eb61c924f7c6f513dd2afe3ad872290131704377478d8f1a202255ec97515552aee13c82b092eb25d44224ab988e61aca55bc4730d752ad615781ab06f92ace2a784f895630d441584aaf8a2e1c3a556c7690e55262e4c582b0955718fc3884aa9862a0a92553c5ad154b18dc2e3477b90fe1dea3cbc79700592a8e13882b0954304bc1ac8382953f016c1484a9d862e0dfa54dc2d1153309cc18b828e8f2b1e5400e497792ee21d23bcc3a70b8d1dde3bc8776952f18fc3874a95865a1c4a549c05d052121662e389771089100601686930f5220dc42c41d383a6075c27484e7017202f420083fd131d1cde1aa8736902b21f440a4349872210d41e443478692007c1a34a918e4e1c94547c541147d2a364408a8b8f1e223c4c04a89809e024a543c43f08761782542c9c308352a0e22083c2950311041e44a7f8aa624aa4cdc533133529f60398539097129d60d081ca8fd329d43f4459b8b3602ca53dc3bf097129e610d802494ef0d6c3994a758f0e29ce43986f694e30b843824a6f8de629b615c870494d71c3c534c9f31101271e34a89c68d6f18d435b4a67910e1c3a532c32d13d9211e1ad87348f17211c399878b112d298e0c685ef0bc51eae2db86ee8f0b00b43c287aa94c30c8c1784a5f8dda18b252ec0d30a01296e379870494b3153c39a4a57871e0f5a52ac66d00491f5643b87d494a727cc4204a5194961c4a527c88f0f1e21042e54a4d877e178251fc671147d292e4ba87ea93fb1d444fe87529493091401a4a47948a200a4fdc9fb0ded291644287e8948728cc3984a418ac2130a421c885108528fe3398024947b1bcc2614a3b94661cd251cc5f70e0128de1dd84ae8fe31fc444888008f131e2443a47bf90fa1efa51ac7331467223c3c78a3190e21bda517c78910ea1bda516c5fd13f128ae095837894531cd422887328f4700b406087a30f8321fc3e04a278fce28963c7888f0e69288e19d830c9443223c3c7885b0d69287e34d847d0db528761e0802494370c7438947d78f161f5a50cc573142f105c2804a158ac213ea509c3b5095d284633b802494071bd45014a0f90e6283644288829417141c3c388830e2528264c487e6940f154c39a4a058a9e130a501c56b098528063c7888f0e6527fe29184fa8fdf1e343f749fd8afe1a7401a49fb90e622143f48292904b221441249f985be1c1a4fbc9a10fd927d643889f39122223a4f8c87510ee217a4f7c575098d27b628387128fa721bc3e949eb85de1fde3c787f693d3198439249e78ada169a409c86f102526d64da87e893cb1dac38049e38f8a1f7e42b87de93c309cc191828e93bf110401249dd874e172a4edc06f0965276624886e6938710dc4e149d784e2223c44a878f0f121f9c40087f505220dfc04b82b093ab08940ec49d38bca178c221866f004927462f285e308860f0a4e7c463139127360f78632939716b431f86129097224442549c9849200d24e3c6f10ebe1d3a4e2c43909fd270e21c872293830bf427d49bf83be0c3a4dec37106de00d24ddc5bb0ddd26e634d875b0e9d26de42189b5910a21ca4d9c28f136305a42f349af8dea0dc42bf8756935b015414949ab81fe0c324d4c30d134f04ac27d49a581a613ea4d1c5c713431e2c423499f8dd218aa4cec5e70bc217cc0c8498d800a05dc4c6499b8a6200924ccc33f130d265e3168633043e265621c80248f2f1e8c3bec01d0efa1e5a4c9c77900b21dde3bb8004932316f420c8630931f00144c6c01d0eee21f43ca498b90e2262644887f0930f19a43338024930b105c4c1c57909f126061b2873292ff19244bec32d0e210f3e1e78413073525ee002802d0ef621fc3d149798f4600b24bbc70f12eb1e2444349738dce1bdc432889110e125c61c983910c5525be03784b492db0ee425a496b80ea12d24b4c0ef0049) (ReplayFast.packedGroup 6 0x1f0a636c365056131ae487825b156d31a6630893898cf0ee41cd4c6588aa121a320c5c912f219043be4c6386d20d9c3cb4c6185aa1bda62fc0630f021eca62ec0bd131d316e139881a98b31bc43a9484b9016212c0e986148f771eec3d24c57982e315640d8892944f0d54513885698a71f044bc4c51912a1e24627c6f7189b0b2416088b690af0c5c42b4c4b84f20aba624c1e10c5d311e25a838f0989311649c85071255310e2be857f0069310622b846107e930fe0068397098930f61a8831d06f9265e0f78996987711c4236879698730d441784c3785960b2444d4c359182135445d4c33824a035a618c67b004a0f042f34c2f8486091c0b34c2d83de2f243164c2b979218aa614c03308ba309e319883703e1123622b848c984b04d42c94c23915e2d7c44d4c1d983a30864ad863f1291307e09280d4983b256c60c894898372dac31f85c6983316b42e34bf797ee255431f8942982f0d9439a4c1589ae243a609c8f304f230461b282ee981f11942c08c0d805e1aa2605c5bf18130a043774c078d7e1b1c3154c058b7a1bba600cc011807300c26a84db114d300e48084d91141300649c88b109ae242a5ffc3b107e12ff614086ef02b60a925fdc2a7055a0a040c94bf985860b1444d4bf78c7219244a04bf581aa13fa5f9c93109b222a25f8c00b02c6106c3194bef97da15242574bed896a03f42574891841a18b2442c391076a21ba434c007050621a243fc3230c9221ac43eca4b0e2121de01080d490df18ac41b868090db18b42f3882b82ae20aa435c17513c121a6037886785520a9c10d819290af09cc1668175051d20fe1a882c306f920ee2f88706906f18ac1098632905f04d416c83849057083c0c8482992e216dc1e0841b0c55208e2c9883b0d7520761388bee8fff08e45f6401d8ffe00723f1c7ff0fc500b641b802c800b20dc00247b5906e1ed23cdc8570f351e0e42b87828f03215c3c047e590ae1f923bfc86f0efd1f3e43787ce8f7721bc3dd47b190de1ec23c9c86f0f25205e43f88168fb721fc3ed47cd90fe1f323d7c87f0f5d1f6643e87d88f6f21f43db47a990ee1ea240dc88510cd1e7e442879e871b22141c6480d910a20aa3fcc8850ff1045e44881169017224441447fd90161ff23e3c83f105d1b9e43686e68f5321a437347a790d61b9a24dc823093510c640d84308f3f2074218438d901a0e3208bc7c7022d00b63d4802c8f371e9c016401d8f3e00723ccc79900391e0e3cd801c800b1e0c00247818f0200123bfc77f0009275e15f89d695d701445754bcf8b6e2f3a511c27f14452dfe2f88b9e93ab1bcc5bf41fb83f627525b4c43516d12fbe371827b02f217225f6c20d04d12fae09a82cf06fd2fa607f854d17cf008c1a64be5882e13e25f1c4170c612f862b984f897bf223c3994bdd882e18aa5edc6d708b21b7a5ecc41708cd218e2f98706909f218c4274bd7802602d2310c62109fd2f5614787eb90ee1faa426c88510992f4e378875097a3077c1254bcf8cc618ac21a85e0979b220c4394bcb824a0c325e4c65d0cbe00925e3c9870e492f160f3830a8f431e840164bc3842607ca5e0c6f50ad61d4a5dfc51b066a1c4a5dec237046a0aba5ddc5590e692ee607482908f3b007441b879c976f18e43884bb591fe135448948618a0e244241dc86110c620ea5c6cb8d0d652ece2b084be8ef71dec0024811906e204252fca5f0615203e437880e976308a411382ae975f07b41854bad809203bc03f415d82be05741854bab8a0e1c3a5d4ca690e21220e44288830e212e9e107830a974b07bc1854ba387a213125d0c27f06152e7e3798706973b0ecc2f04b41850e2d025cdc3d1097d2e662ba8756972f0b0446a4b938de62e4a5cac5f30e052e4e2fe8706972310541cd4b8f8d6a2e363888b8b941a217252ac3bd0bc1265e189830b01e2265a33dc66f14a919e633c80230cf52e2613c836505e12e1e010801f0cf92e162968727170713ec27c821f170303c44e1802496ff049c1bbc12b09850dd61bb802f06e92df64608937127a23bc12d835506f92dee12181f296f326d41474b738a8214fc0124b6f8a7614f401241bb837a06ec1fb4acd8042008c1a249fd863a23d2390c27906a20aba36ec5f915991af637987210ebe27f45b9823d0d3a1d7c590856b0de61c8451c86dd16de1b6c35e88dd1266241451f834315222dde264891690cf219c3734b738de61c845b9803496eb06042f14b738de615fc5b846bd8de61c843af86bd13b32db44d1c69d06de1d42390c57d13711af63af8a390e422b04335865b0c6a1bcc38085f90d7a2c842ba856b152209c44ec89a3062e23ac47484c911dd2766478831704e6276251cc6f314711c863af87210d361a7437980350afe1d4c5b8c127098527762f585e88e431d7c37987210e011b7636b86dd0ce2121a390c75f0de61d44590857d0afe15ac2ba85eb0bee17e45b7831506e608f436d86350e42196c5b384b304e2276649f89a396d6268c15e891713ba24124d1cb6b117622fc45e83a7134627625b7c6c9090e10f43914b6d806a26f42bf875296d716b44a547a190fa1e824d1c9a310d52da61c8841c96cf03ec51f4b658eea1d3a5b1c273051d2d763ac8b5c96c31bc43af870096bf096c35d4b5d8de21d3a413c877104d211643b884496b70d6c5aa4b5985ca)) (q (ReplayFast.packedGroup 6 0x32ac54c8895182d32ae6558175182e153c2ac8cdb19b219dc4cd8b8299b32e0c2998a3f19b1336e17687250e462b3429983450e4a085c3918533062a1cbc2a781750d060bb466f8a4510062fac1be8cdb04b633743f24cdf8e4a085c3918533062a05c40b581750d0609cc26e82ed19960a4402c805d19b633743f2825b0d0a1a341be88030ff20bc417789e38182278c0ed47e58fca22ba66ec5eb0dad336e3f288a899b3261c4a186851281335e2f8870095331fac54c4ccf9302333c2ab8559112a1fac66584dd18a5335604482b099a711c42c94cd1821a0ac2667c25d0e6232ae44a8cab113129b6249831f8b661ea212ec6f314da0c7c2a78b83133614cc298827305da0974341872f062e1f9444d8ccd80ba2fac608ca4705211f9637984c3097e023c04680d50a02116c1ca841d001a1e7e4c385158b7e0794316425d89ba0c7c2ac854f1706266c0fc835504ba1cca18fc3550e6a0aec44c878d11261fe444a87eb062e0d5426e8b6307f60c7c12e43fb862e04bc1bf431f863e09cc0fe8c1084bb22543f58ccb11321e3444987f904e60d5418b8c5306fa0bc41778b63052200ac01d814701821f0c3e287cf0efe1f943c1817b0746097428a83fb0c9611c43cf4ccb84e60c8463ac05f0521314e44c878d11261fe444a87eb04e60d5418b82f105de0a441be803b018208946294ac7956a2b1c63a895099930a4407082f0998f13644594cc58f821f6c0ed82f30076030265ec7db12f132d62db86650bcd31d61768c75119e24844b2852d05aa1c9c3918b83062a087c66289490cc232f41a24c75996a31d448e46418b5a1a443204c75917a0b5463a85590aae037e37b887310f629143fc878d04e60d5418b80de998b05d43f48b62998705d42e64cc1912a1fac65fc29118e701542594ac7956a2b1c4a84c6591321e3444987f9112a1fac1398355062e31ca563c2ed158e2e144904ac784e6137465a88bd18ea153c2ac8557170614c44cd8a6f158e245433b8355062e32fc6328733100a200c3f587f905220bc4177803b01c21e8e11887a2997f0c5c1398895112622643f587f90f1a037e14882f106fa2fac1bf803b01be093c0318ca38f621e92563cc750a9e2e0c4cd85330a622b1c402889518ca261c51f89191946246a632c6f30e4a0c5410b835506fa1ccc12d8683123628e436d8c65097d2e0e3938b830e452b1e0ba88450fd62d8c18a87250e4e18d42998987158e246263ac27309ba0d5418b82cd18ea1cd2638c03b18e132d6176852d0e4e32d43914cbd81e203ec27f84b7197711745b44cb995da0bc25c2c52d0e4e1c8c10f8b85196e03ec01289c309fe012460f4cb78a5a12ca65ac21f096603ec1a24ab5956a2372652c2d514652ad655a893299471a144c04aed8ffa226255acab512a52b4626688b4956b2b4455a8aec992b09cc64a44a585261b8425285ca956b2ad46518c16991711cc6454c83892612543bb4ab591321e3444a87f50fd609cc1aa8317059a2ad2576c8bd15da2df626588ca95db22fc45e850509221bcc2a9827306aa0c5c39a8895112622643fa87a90ff220343c682f105de139c5f580bd0176054c1c5877b0f721c1404482b905612b466418ad112762304491893111b22bb4652893895db09cc460893d05da1bcc38282b915da24d41aa8857062e289c3f38a450fee27cc40182f105de1ccc5be84e503a21a0c32d88650b5618b2576c2b904e623040ba893d0b5a2bb43f98893182e0d941588cb38a9e020c51e4ad195a22372658cca1103632be24c877e995b0d54653c2db14752b464a98c83194e2b4416a8ca5124a154c6544ad195a224944a285530de6305c382889511320ae4655c7eb0fea1e341aa831706fa2d8c0d58c4a95a3289c139854f0aa624ac3798705147a0ae4041835515a2215a653cca704e6254c641849d118622fc2a98355062e1cd444a889311321fac3fa87890ff21e3417882ef17d602e405e8cab189e232a655c31704e61bcc38282b906fa2d8c1488203176205bc03181db0fbe1eca653cca7118932a637b89f5182d329e4a98c831946329c4498c16994f329c49f8ca90572296c4a74ca982ea16b41398aec994f0b5413986f710e624fc2d6817515db210c52285cb15da0a4a652c2d50dee21cc5228856990724cc64189531947154c4934a8b951621c2650c5b3092e206a641cc831942259449e88cf11ce0b5413986f710e6291426a890f077e12d402a8317052132866418c9711b931466288730993f17942f0821d032132765438486992f0d5464b87349937232c63c895c9933096c1be4c97912a1e244a78c611189325618f8c9382e20a3a641cc8312a120be12d882e9907320c4a98c91924e323e2a98932990f19846438c8d96e61c8a641c8dd1266254c13986f30e02305c44a88970fd62ca46418b73190e32324bdc499092e02ec4bd4c8d8bd625344628c8512961a14645c25b0d7132264aa8473120d321e33b85b70e4a086c10885e70c5a18c41dc845f150932162f58c7708e62532641c6f30e0a0ae43808c81896612bc02a85d905220c543954c7f84e6211c1b28317112a22643f587f50f1a2ad655a8b6298fb03fc2a24c7b8f1a226263cc25b059a0df263bc5f1120931d644a889311321fac3fc878d18e70a441788beb06fe037c01d810518e303040318c6f8f62) (q (ReplayFast.packedGroup 6 0x24e44658c61093e24aa634cc6912652df61188b7c98d3313451980df06ca1cd451485590dee2efc1918873141a2c24388851919c131861b28bbf093a0d9466840df81be22543c48c6118d2230264bc5e7105618c2630c0df192e253c44a878918c2348264bc94f01be22543c48d3f01be225464b85530a9e1fac13982ed194a313469588be9a8b1f640ed4d378a1234da6a1c3551a830c5c5f54d3f98c22332652cca501bd34f61668c6481bf037c499463b88de18ec3594d3b8b7e1bba69ccd2f096534de05c84e881bf037c60b4d359a5e13fa699c12509fd34c63cd87ca9a5f03bc024807881bf037c4a74d2d84e60c5c5f582f10fd31fe440140df81be25442a9854f04e60bb469688bf189a1fa46954d2d85aa1bdc2a7827305da21cc52289271a5714b425784b309f613e402a80ef009203541c88435052200c418a841d1a53261c394432184e60c8206fc0df12651e8e139829105e20bbc02c81110f45037e06f8c170aa62444265892a97731984394432186422ee2692c42f0ef9348e3ed81da99b30e5422d83d681bf305c6918d250aae156466c891d05aa037a66cc5570ab213741b282bd13020c5c66c4d278cc2179a692c4cd09b2247254fc27306422a7a655c2731955348e4658d21899622f268fc3250e2208041774c6d84f231b268ec3551a31097612e88dc9a3710cc2434d19863a04d41bf4d1784f2281212ec25d12a534562f88ae890c3145c430449f86ca305212ec933093e09741b28c15124d344e1df84b4999303e405a4c158a0e154c5848a690e6929fe28b8b09110227cc2658a7f0e69127e66488cf059a127c66488cf127a1374139825d06460d445df8c150fce1fbc4c487f7111a0bc41778b090e22080428c87830f8a0ac40868041018130564908bbf04e60c8c148886b1292344c44388810fea1fdc1788c150076018c3d687bf056204340604d13864609cc14880551612344628184b2982b015449084b5077e3052664ccc91265343e139832316121c4421789eb1a16038c07482f11a1b0a443f587fa9a1714843c188309a131fa41484cc9893e137412e83651992342415c8c4d14b6232a684c27306462efc6848735112a224c3f58a0d0ff22d8c1488b0905e20bbc0fe8147007614643cc879d0f061f3c3f087c502f60304555802703b534265df8273064615642ab8d09110e22043f587f713e60a4417882ef0e6600ec3d14ce184e621cc4388a450ff227cc5b182ef0e6608246704cc9857a332426e827306462efc6858cc184e60c8c58485031a12330439a4bbf84e60c8c5df4cd189ba09cc1918d0b09ba09cc1918b090a32342439a889511261fac3fa87f905e2334424d4d0b910e22043f587f713e60a4417887350076156406087c30f6234340314d098b0a2c22664cd09156b0af41398323156a2efe5df888711021fac3fb8cc8956b13741398323156a1cd444a88930fd61fd450687f905622c24178810d0a32126a55ac4dd04e6342c5068ab49a1b155c2ac82730646342c44388810fd61fdc4f9829105e20bbc39980570f45342e2ab855904e60c8c58487110a3227ac3be879d12f221446858733112a224c3f587f909360bc2685c27306461a44118868d05de195c3fd87eb10d527ae13989ea9a13137448e82d50dee09cc191887310e2283452287f913e62c245df82f10e6a14642ac849a9837182460d4d0792ea1c42682c5b70bcd340e30681da9a030efc2f44cff8966247267ecc0319f70efc2574cf996c632540b5898e99ef0ee4257449b84e63254148878300761f1406040038002000c24d449f92a609741b2849f1265006e139888711021fac3d487f705e20bbc0a9861103b6006c0b880c100b20a5267ac27306461f7c514889511261fac50687f91996325458482f10a3a33bc3df87948fbf09cc191879b0f421f143ef8b090e22147428f879513d7325410089eb0fcd1f7e139888711021fac3fb8cef05e1127e13983230a2e2c2444087f713e60bc417787330e6a1564462888709ba0c8c15e82310fd609cc5b18c95052233bc0b5849f0f8a1ea43ef8cf38c22076a678c05f05292df62ab855916fa145c58488870fd6137419189790f820af4677c27319960a4402c80c084bb097446e4ced899a2272675c7270e4a19dc4cd4ce98b6216bc3bd425d84ba24ca673c7851072157a672c9370d0a24d212ec25d12a1338e26688b28927124c24a877a999b16dc2f14ac7948a2ad63798a058fe6224c15887350106281212ecac7156a09744a94cab862e333212ec25d16fa0af46554ce184621e5a66dc0b705e1333e3c487fa9957137412e8b7d199e15642ab835519561ccc1398317199a33661398cd90fce26243fb82b10f7601041784cd984e6332c14880590f7633643f947bb85622ef43dd808899b31fe417887a305dd333e26e8c17195722543f58c95199609cc44c878d11261fe41aa831707f60df417882ef16c60a44127814700b2030454cc7c30f8a1dfc3ef87e594da076a12ec25d057a09746678cab04e633642a7872f19b62a643fd88050fca1c9c18a82f119bf02dc27d4cdd8b1a0dfa3f2c68305da14c42998317147e1f944cd4cdb85da1a0c13987250e460c54566853316c60d143f38a45042e1fdc40182f1016e336c34187e597d60df412d87e499b71b5c36d85f7090e114c2804cd984ba) (ReplayFast.packedGroup 6 0xaf4071842f0f3a21443cc87eb064609cc43589e10522195c0b5803b0c1a1dfc6588a6d1a151ff62ae855b064609cc5848d3309c2144428982f10efa1ff44bc88991ab91f7e19182730fee27cc1788d5d145204443ef4a938c921aca537c2ef0c161cca254c273064612a414848c98a22144c63147c99102202c27342d38ffa2232127c0bd0172018a0a9cce11936093c46688c905a6153c3b382730b060bb46b98355062e0aec45f855b0aba320445e84910f921f9c52287f713e6219440182ef1aba1ccc0a9837d12f21a1412c8d228f930c5c1aa82730522332c02e80590f921fd43dd82b10e66022444c87bd0f1a1e6c129837c8f930d54402889506fe357455a47b7859e2a4a169c31706aa09cc39a88930ff20bc444c878d112a1fd43f5858305760a441bf805501c200ec0828d55117a017409b87c90f6e3352127cc9b04e6338454c82d312be0d5418b82cd049d0b4e4a687670a9e0bb46b98a6f05a629144018d5099031d9c29b8d55147a320404e85a499031d9c29b8d55147a169402380f500f10b4e13989270ab615746408cbd1a920d5418b8d4b05220b4c402880100b21fd44f987bb0e6532f61398317052201546aa4c818aba156c64a82731902245c2488355062e352c5b18805100620040b587a90ff227cc1778d5d0e66184465e81da990309cc3b38c8115d135ce29385a50e461c9c07b821f068935c625984b50a6a35be1ef8d6d871e0f126b5c52309651fb63f689a1163d320629b8c80963f05d458f4c9b993623126b4caa71acf294c5674c9b859a09cc64d424f849e352a3d3c9a10f4d359659486b29ac7240c26789149ac3133c48b4d5f920e133c48c4d5d86ce356e3468732942319d45084d59874e2a9a6abc4cf1235355629b84b29aa714dc3934d4f8d0a1cca277c4ef09ce02f405c850b131d264e4c98794995b0ea43258cc2993732b46a78d5306aa326a6a9c6f710f61e346a8c3651a95353e166827312ba0d5418b86f710e621c452287f913e6325454d829105e20bbc514873302d6044401d80e1046200b43cd89790ef61f843e281db19420302656c2cd195a0d546a58c7b0e6932b6656895c9a9b1bdc4a74c9b99360c5c127c805100620043f587f913e632545b182f1049e0bba6a5c3171931352642b89149a8f215c4924d438a4633ea64dc3171935163e2c7837e9a7f0b6468e4d3d8a360c9c3894d33864a34c63288710846b08ac11a81ac9a5b08243884d2185b204d41c14d0d895e340e1c88cf1886a0f12670cce111b933be26a88d299c3006c4a94cd18a5a12ba662c4c9121d330609a806298ff015425b4c15807202221b1c36312f12efe03984b2956b34c409b401b803624ca3e0c1531a051626139850309c212cc17880551a1909763f58290849f28a4399816b022208c406fc9790d0a348a00dc273049e0c8c00d80df117a145c584888711021fac3fb89f306ca305417882ef0e6a28a43998111046225e43e082bb19dd037e127832301be09cc1b28c1504ba1cd42a78a3d01060aec1588b5513121624400837e84bb127412e401b849e0c8c06f8273177e0d9460a8ab50a2e2c2444087f713e60bc439a8a290e66044413988810fee0bbc11882f1110e1fac016879b12f21f843e2801b092a124c060816b19e12ad660a8ab5122131c62f185e70be20f0a169c2d31525292e5258290977f093c1918273093a31fc2a9855906ca331415e8bbf1982221c44087eb0fee0a4463882f0998b0b4c66082d3195722343c68d1898ff12741b28c151a7a1cd2632ca451409314e5068a04958f0154688424f849e231254fc2cf19551e7e05880b301ea04fa12ec2bb18c9093e06f827304ba1e7c127891f06aa0c5c1668a990aa615642ab8ac70de6332c6298981140a1fe43d14a99859a31fa127c2730eca093c54c8355062e0b3412d837d100a200c40087eb0ff227cc1488b63192a0bc439a8733145203840b581110aa61a343428cc512f12a66139891b125233442a984910a0a0d5418b8893144e206c3fc880d128616ac17781d309ce07444aa83f90cc218c2127c4dd153e225444988990ff21e3469587eb04e6246c1aa8317059a0fec1be829116c60bc41778c95049e00ec0b58a9919dd2a7e26e8273153e305c2ac8355062e0b3412d873306fa1a34342880510061fac3fc8c9505222d8c17882ef007603840b589e2953f1374139891b06aa0c5c16687350e6628a43798a05148a1fe466587a28f3f1e7c4a8849d01be09743b28a9f19c2225444988990fd61e346908d2b86aa31e618b8c789a431fe4139892906aa0c5c166837f06fa0a445b182f105de3254099824f007605ac03187ad0fb21ddc65081da99c3097406f876504e633441aa8317059a096c39a837d0a9e201451e87f501060ac2668cac312512a7e12e80df153e329644c878d1a852a7e169876506aa09cc39a87331452154c2ac8929062e350c696868d100a1e6c3f587c5153e0a4402b80c08f3f25441b284dd093a1e7c69e87328f3f137424e82ed0d0634f429687350a9e13e427d84b3095e10d41c88d2f00e601a44b480d5006200343cf8b6898d3307c27f4c61896634bc27d449f9a6613e206fc0df18d2232c15e849e96fb19642f04a7f842218b224fc939064609cc24f8365123a29fc28b8b0911021fdc4f982f105de1ccc5be8734893f)))) (q (q (ReplayFast.packedGroup 6 0x1c3a737c315052d39b64d0888912fd39ae02384c49cd32f341bf4e678b02130a732c3930791398e06984fe99f311cc1d386b319f2171a730c3930789397e1c98e1c9cbb01d42594e5b8cc60edc315846307352e8619d8ba099e325c4678483f81fa2a0c004807a8fd30d4413c883f0fd20bba72cc1ef0c61394e15482a501f6394a72bc27f054a0ce619b83390049395614085bb05520a942f185e501f6110c729c21f004939461b781ed0d421d5c374862c9ab707b418582490c5908a61148d5a864f1c3c389864f064e1e52727c6eb061a0c4c07f82110049393616f82e10029392e06581009c9316ec2f34e47888a03fc0124caf892e32ba722c27f1b0d390e07680d49c8338f429e8b6f147e38fe19e87249c7b1c9c391833f147d38ee4c383430e4d38e625b85df055538de42287eb19aa172a71ac4850b41337609480928b0b33742c2871299bb22343c68cdc9c670a04718c283001938be3998a291bfa08ac4bc4e2d803a214c32b4e2b8b8a3352714c6f7136e2a9a713c06f00ee035a6c8cd9109f5389613882bb055d388e07d80789c4309643cb4e1f81fe03cc1874e1d88860f1270dc4390839386637584c49c2f10d420d4e1581e20352709c20f03e1384633987249c1f03cc06b4b79858209c45bc86f6946b0d6c51a4e0d854e0aac16f81929c171d743914e09865a1c624c6c3a907462632703c7670e0138161af87969c0713e4700c4650c5537fe34f85790ead37f6084810b0e6937ee11e82689bf31d5c35f8752979b28344014233979a1bda113c233044e0df2693c5b71a4d125613e8495103537de19d82aa9beb14343894d859b0a0dfa649c329192537ce1b7830a9be30ca4147820306f937be28b8b089bdb1a543ba4deb8a2e2a526f4c7cf02f51e1e3c388029bcf1f4c0cf4de583da18ca5a8c7f516a1378e12483789bc307b41b783129bbf0cb41ad82710576225444c8ddd8fd61fd43c6828f055e06ac6edc32d06f931d61958c74953b0aec1a88a9c9bb3020c5014dd7865a017428b8dd09bab17e41724dd38e0a1c042f982e49ba30a443f588871529373e37487008927124c4bc4dcd8d1e1e82089c36d0562044c39a4dcb807602fa698c3331a6137261b68dc7810e0ac26e2c63515ed370e1c484029b8315ec27c43fb86a60fea5ddc369177503961c180e506f936fe34585570e6136f61298bbd0d6936ee2b287529b730c743884db78106130a6dac17706520a3a6d9c36b177a1cca6d8c1ed0c5936be1ad82ae9b5b27cc53b4acb82ea2b2c37b4dab825604941874883910628126d4c5af0b621dda6d3c2e30e0936965448da380620f5a6d0c32d052121f643e82909b3f096c41f4d9d816a02c408d813e9b37047c0564d99824614026cbc3a90746263a6cac8651101364e09f8119023e13ea6c8c45d09fd363e0918372823f047c09f4d8d8dd61c126c5c6650cc600926c4c2e11b0f01d41534d85862a0aaa6c1c341068600924efc7250e460d041a189de94f31c9439185e301fe29e26c0c33d067e2dcc01284430e452e165c2852d0e4e1c8c19e833f1aff110c0124d7d819613fa6bdc887108a171a6bcc213062135de375830d062608441a64d75861a084418949f18d6627c437b4d658232168a116c22d029a07625e1caff062209045e14d51831a178a6a5c5ab0ffa171a6a4c35b04e22d4c4be4d238b5a1a142e38d0f95a633e6421885c8f4f16b43d38b1e82630cc4098838499eb21143f585c919ab1b8c1474cb18a6e1c8c393821f19620094665c43f197b16842d4811f027932c607d8d548757109c1d54c9b81f600924c6c16f131932561998c818caa1c42631c5b104ea206a613c503095d0e7e090809285670ac411982b280b70cb416787eb108a0a5c147805b00ae1b8c13a85c90b96194c32a839f131d2a6625984b501fe2872537c01307e529b62ed85dd088d28063768c2693d7134448549b5898a118452b486b88c6295a410c4db11fd1ff61ce84ae8fcb156c39847df8ed21c8a2c4c49109d112a6023807889371da4393431f801e23120d6c9b50521054e0a381fd03b5037e6b288888053052c0bd400f82a6338400781ad06ca00a2015ca01110100a615e831f064609cc01480df063e126c3f3802a89372c2428687de80570c7c2548b08805300a4015855b19e90c7e19182730b060c7c24d80df910e22043f587f713e6278464a82ef05e23574399816b0222037a24dc7fd1a1d0c7e2ad8a2914d2343a0d6c00f06ca06b415e832304e60c7c44388810fd61fdc4f989e10522325417782f10e6628a40b58059022208c43d2802d0efe1f843f2431f864609cc58487110a3a147c4f5879d0efa214418f865710d61f9c3fb89f305de0bc43998a29022208c44bc431f84e609443f58a6d0522016467c42518ff6225453741ad857a246c19182730b0606b444388810fd61fdc4f989e10522325417782f10e6628a40b580550076044411887a5005a1dfc6b587e11252076c272831e835b246c1918b090b12343a007c32304e62a641b28735112a224c44b8a0d0ff22ca458487111a660bbc178864f0c720af43f5827306460a444f0816b01c61f542c187830f3a1df43d987e11042076c013802b0d1a0944116849b0a1a093c35c81ad001e11d254cc32304e6160c1b28735112a224c50687f916121c4468f82ef05e2) (ReplayFast.packedGroup 6 0x27227f6c7cf0f313fae20c8f52971f096c5c74cdf94360bc42818cde94170c7468c8a0b10053fa601283c1095d3f9e481890d1556241a7f2cf590965394e0c78e530bcd3f8e1e984c09e83159c7a04fe182be05640e44fdf850200326e6c6911b993f7603882a69fb714342764ddb806600c401280d7082e35fc1358679044135fe36886c70441349625984af01f635fa373c4fb09f2032c2088024840b09c419682bb100a1fac1488055100628343c68a950a061b9c25184b31229039e1968805110e22546ed837f12fa2a541028e2f01ce34927ecc37d148e0a3a7ebc6f3097d2f1619e8bc49cef14dc73b4fd5952219c47e84fd38bee2d827e8c7250e4614fc6c141f5842207d27e7c1810bc93f365068a1a9f97096c6904e9182fe0a92464c7270e4619c63388d828fcb21cc4388a0d13e6357474888c90d161f92464c3691a6623243d083269d2321c44f98d5d10e628346998735145215743d089791d220c9a0a6c35102993f260f58034999f0d5437b8ccf05dd3f1e50887289f8b168c36785a49f870c4409180d69f831a9c3ab4fbf827a168a7dec7291f770cfc7dcc33d00493ede3938723067e28427dac3fd0f2d3ece0188c0c9f631d6c7d78a91067a2dca7d7c75b1c793eb61528aef055539063b48e409f571ccc51484009cf3082c73c4daf858609ec0cd8dae9f53035c0128123067a3e9e0f1830a9e9b0c147a64fa585720aa46264fa38d2e3e8634c80349f3f16f47cec5bf00193e6e34b80349f3301a42594e0f86220c2c0918e0e9f2f196c3174f958a5e14ac0124f9380ea03e42594e738b5a39ca7c8c21b032d3e3e3b18bc09f1b360c3928f8b843a0aaa7c4c443088a12da6a8c18d1aa217942218e529f0f0d6c4b04f858b76068a7c1c35b05613e063748f48829b0b1c0a64f7f8b4a169c21e8488829b053437b4f7d8ed628e27bdcd8705523de610d8f7781fe0d2a7bac21f043a0ab268ecd1d1ee72f346dc4f718a2e2a5a7b7c6ed0dd226ec7b6c5b900193dae1a8814c9ed3261c3164f67804a266c20684f89ecb117c7b1c50113de13e47b0c0f31e0d3d7e2618f5d808e024a7adc36f0616090c3ab4bcb82562f2a7acc5350a7200927abc52b09fd3d561ad87389ea718c4315824303e13d3e3158f4f0c5d1ebe3d787b89ea31a54615862f0ea23d3e2df8f4d848207c27a5c5310a66360c5e34e3b9c761c8a7a4c3bf19f617842f28bed088a3d1e10e80249e8b17842f483f70b76004c0c84f4388b60e5420d4f418822009429480c509f53cfe1438f3d850a0032783c1211e0d3cee04e8f3981ea04f279bc63911bd3cd606583109e67079c3164f3187a612fa797c4850b4536f618e8df49a8b004c0e34c4b865e09641be42278f2a1e643d087cf103a36f20a6c87b0f1a21c44c488730ff2283418e8279143636e46998c4b05e20bbc21780e30c721e54113814d1a89372e27684e70222372a796c69b0e9d3cae13086da9e5302440064f27824e014a0e0c1c100293c961718bd69e47114c68d4f2181160032721c121009a390a78fc4890b413c7667088d09e3729a44234f1994d2305a78bc27911a13c5621b841c9e270aec5584f119b2a1c3a787c12706e53c3628084f901e60352785c01f0a993c2647b864911e13b5602e8ed49e0f013406a4e5b8ea6396c3a74f05913a2344781c2c506a23462780c6491dff2a5446d4efd922e3bee4998ef9899a22aa430c861122614344914ef787c20f942234ef5874e2162779cef10a0213e4079843d0a993bc6229843309153bbe1a4850109f203cc220854c9ddb023c2614eeb81f60d32774c57d1dcf1a7c3a74ee587e60fd421d83c89cbf18d43158bf6839b08f40e64e5b824e273a691c247006930fe430870e801f06a400746a58c6e348a18fc72d063d006e145801a880f16f420346a38dd230fa2a3c6a300661a922a1c5430042151a277c49109dd003e396800e863f0a2c18f401b8e5a006a203c4071cb5352615d8d4895970b545654885872622125f8c6ed17e1375e1678dd699270b346494c2988ca30a272cc5bf1cb10eae1c483aa8f8308043e04c678b72319a2eac5d51cbd384e0ab8e12873f01341cf4ee38322179a770c36518953b7e1708b7e95eb0aec57a4edd850a1bba76dc7590e013b6600380789daf17ac5b04ed5864621f2769c31d1b3d2b961708b9e857f0afc5724ed186b6275c4234ecf80ea3b3616e82a89d970c8c3884ec98966011c51e4ec785c62e7a762c35b1c493b0e506897c9d830cb443e4ebf96522d7a75ec15703253aee19d87289d7305d45bc4eb783de18b275ac07505552aee1a88aba9d670b7403a8bd69d630ec42574eaf874e145c42c4ead865e1c420a2c5b1028a1722640c32519013aae42185c69d53002403c4ea795f61cca752c5f90e0d3a8e52282969d430d7c39a4e9f85b61bda326c64d0f292f7e3428bdf15a53a76161817504e20cb4580897c9d371bcc3774e998aa6211a74bc65b0e4526c631a89b09d2b039c1bf4e9384e20a42748c5130a221df2442c3b911093a3e1988e8d8a3e1c4a745c78d07093a266ef88469c43094c7104e878ad6168a742c68d06d61cca741c18705553a06197837c9cff106427c4e7d84b60e1251ac2c7146939ee1cb83d69cf308141be4e778eba1c9a73ac0d3062139ce31f85c890b3192442c4e718a1a)) (q (ReplayFast.packedGroup 6 0x425e1a4906717c200d284ac4cb11dd424e4a4892112b6243c4b38961127a16b475750699c2a1ca243bc34910ee13e48348374a0ff03c478350698e8a1c8a43bc34909fe13e42a7834f073a21dc2ba9068a0df259483f88e6a0bf012482f4877805e21dc11e824920ca1b6c2fd85f70e8a41ba829cb6b12a61cd444a8893108a28345528bf720a52a964a38959154a257a848cbf70e2130864b38c21211225d46dc508f91de133444f508d923e132c49d5089983a259a83dc8fb11ca215c4664877878e0f2c0048876a0cb0fa421d83caa07b10ec36d4bf58042008c1a5484187be0e3c1e341b5836a421401a8bf5144a41944204a258b76177483d484197ea06d44209085006a0dbc80c82fb0e522da427c854f01960a1411e824104920d3c1ce8a25211239b65b5908d0bf239b44a3896712b2257c39a8637207939b65fb8e6d0e6a22544498845141a171c388832d11b539b64a488e712c239b460e508d92a2254c39a893f112a211482850898016421c8448e910c060eec012908b83060882844c5f70db610ec1e250878dfe1be45fe4a2597ea406417d8729036a2da427c854f210a00d41b7834f073a253c5128b3712cd28961638b3b20d621c45128c1c97eb06d48428bf5006942160959083824613ea840c7710e0941fe4a4895b1a96258283ec93d09b222d269fcc7b1a7d40b65fb902d128d2fd65fa90658b7e41d25fac02f1082001c8329018908306d40058bf5108216ec2ee89bd20f600d4068812b09fa2da420881ef078618b42f686a8a0f70a1412289c983d2059a420cbf5036a002c1a7839d07920d241e3843b1cb20fb427c812b006a0dbc42085f7139241ce2a7906996d6254c49f8735112a21142e38bf7205b256431b895e908304ac01a823d06de292442089c98e520bec27f48419cb22dac2a7834f129e27242fd8205205a1cd444a87890dee132c15c81c70ac205a44208930a05b25244ad902d12c127264e4906e8d4b24fc462894d0d4a252a5fac00b000e2fd42e883c90692008463484f897eb06d483483df17ea17742fa85f10bda41cc5b49075006a04ac83a803520f3049c260507799c2313c47c5075849209043165073869e13e42a7812b006a29241208167050215d44a98735112a1e2462788cb11f241c600788e297eb002c1e4834920ce00845fa48418a9e172c42089f30e6a0d8e1b18920a0df180436d906d8ac21dba835c841134227cc43c87350dee2592834c00b0786008421a8bf520cf04ac09184fc97eb001c5fa5065a0be12ca831cce111e541860c18024a0bf03bc06a505999c223ea553c947154e257a530c27314c12a9e5538958836b06d4019803120b2116c22e8b2306f5417646288f318f2237282dc93311e623746a088aaa0b306d4018803313060dea82bc3df097d4156663893aa0a7171c3879037a06e245281ac57909f906d60198285036a364418290350b7617742f79042a06b06d400590350bee0f1421a8be0a0a32dac2e58c1b11be05d446350358ae640d281dc957128a306c4b15035836a40d46c88305001613e4204845b082e0f142fd800b078a0a141ce80330062001c79884c109661ba404981a500ea059c0b4894f16d6313437b88731086172c49f50358ae640d481d504f92ca413680e8920a08f411c4b3504b84ce41263b786daa08f2594467894918422b2c4734e9185be3a42822c2df05492dae5b5893ea08706940b350358bba16ec81a504182ce17d40d241b5836a40fe019803106f140f652985c6a0770d245f050398ee61c8a81bc5171261376e15282ab05ba01ea4ddc95f12ce25646b48946840b245449089191ad2246a0dac2850af208140da86f1137615e410281b50de20a140038d91060a0bec06584f90dde102422f815b1cc21d3c2fe8dda840b08142048fbc840b13f417d8728836b0a1410285bb0bba40dc6c883bf07820c1417d80cb0c0e059c01281b5044140de10285dd0b7615e481ac285006640d42fa81a502ce0c1427d503580160f0c21a84f8a067236467788e2a05f1cfc3774205840a0bec6c842058af2081430085ff07d240bc2d08eeea05f15e41428d9107760c1406584f9004a117c0be874f04421ba40da81669e7340bc47142058af213e439f87750af20a14018834f073a102420b8453069236446b583050dde168c79c896900ea056c0968221049a253c81782052063257c4ac89471a970b44714420597ee16ac81889a11a9608141688382a06321e456e502f91c2237c46d902d858e38a2815c0cb09f640a62bb8034a04f00942088c2a9e6b0ce479a5025824e04841895023848a0de2810c9510a1a249a80fc0b510c6006280ec4cb12790d8e265856112790d861b08362a037131426184611cf538461a08e109bef09fc6fb50199b222da427f50179c660aaa80ac52d19d61c8c3308a1101e203ec809cd9109fe2da425b50118db61b5411c820d0bde099a807c2d1145e25fa806c02f00621a9a805c4850b4d35462f78d50a01338cc37750078dda0aa2802c96b00ea12cc2208b731b06400e0c482aca003023c01a4c5d817231727ffc2db19313ff63ad8fd49ff702340294d0f963e18dc68742d385a60bc27fcc34f18f223ca7fbc323176d3fd625a8bed00f13fce2ca84ae9143134c26788a09fe30cb41bf4fef847a1b6a338c7230ce2126a4e4c4650256) (q (ReplayFast.packedGroup 6 0x4ac5fb90751f3625c26d1c36f06e200d42bc869b08cd28961bd81b5088243cc2568f95224e44cc89e91430ba20efc88f8da30bba17441bd81b5088200cc11e8a25001a0bdc0698053162a12f43775143836a43cc8938441226644f4256837b073a35bc2968f950a0645048a1911f0dd2451a587c94912c22c3c4b351479f2a44a41248c4909e212fa8a1d02d129e3ce46789030a27b17bc2fd83c4a26744cc879913d228545161bc90f1825643c28a1d1330c01450613f833920ce083c0c1913fa13a0c4289ec3bf0c0d44ee32286910f2d44ce0da90f30a5a44cc1df8523224e1dbc89c8da3a252368c1bc51398066427c7f7513790e6210c8285135873e1302899c1b508820f141f48d6f224e43cc29685230ede3fbc8945131850a0652897c6ed0b7e441a896c417006944a61bc812702561302893c1b521e614b4291837b06e2449c89485ef0eea44ae2ba9103139e2c82894c37b036a43cc1b89127077e0064291852f027e12b422085dd20ce0b9c05a8c00a24f06d4892c44121eb35bc8814bd98af21a7c5ec506784fe419a879c1b506f611045408a830ba217741f485f50bda43d48928529004a43cc88fd07503ce18b431884170d5143ce293850321e6447c4a850f38a4e09fc19c8e5722020aac3b690f305d544964a79123926644862658916a23f253c6278873223b2834887ca95221d43fe3b989dea1ef266c19e8ceaa1eb30a40da42f786020bdc11050f38152169a614c57521e50dee0da90f50ba243dc83a837b001621dc6148be3825600d21bdcbe321ee43d42e8907521fe04ac1bd511b89e218ac23286a8a1ff2f8c87b90f50ba241d40da911b077e43fc1bd812707ae130288dca8307be41e41bd4be3a1ee43d42e881b517c613c43a6862a9c631bbc6058e3097c743dc87a85d120ea06d437a86ef10ee43cc7ca84c3024e013c5f1800c90ef002420c8876a1e743cc541511989ae228a88bc91d1216132449c51158a520092889c90d2223135449d50bba22242ec38750f7a1ee15d41ba51018ac21534719910ca1ef06d487b9100a2232c24887c8e1162e237a886c0fd01fe0aaa880d0f5036a4434887852f077e43fc1eb9100a1ff00c487f510f836a443429790f5077e17448788b2319b22c4c5a58500a21b06d454183df164644342999100a21b44342949100a21b11042a680f30982049c280837b00662da2885c167001944264758921063e23525f1c1e5006a16fc5f1510780a60032882ca1b11e135363c48d4ca2071bd42ba84bea1eb43d41ba4fef84923fba880d0fd09822da409390ff80660dea87ec4c11e0e140287ac57521e943ee16f8602a1f340b43878a2b110e200c42285c711e2250c76988c2a1eb06d487a90f780120e4443b50f5836a11041e290f387be2c8a515d02d145543c6018812316d21402876c94512c621644ae50df95ba236a842cd8316692fde4a8854f0a060d3c2b0854d01fa03e4678894f20762fdc15c85fb016a30da43bc8770a0133c65b5870f110e21142e3893e9457210c506870f154921de079812301a906d643b81b50ba241d46788a2b21d9419e19c82aa836b33c484281b506f133c62ba90ec836b419c8428cf110ee06d4124907521be43943748d0307be3e6425990ef9eba1312876ccf110ee06d473f90eb934a0032833ccf110ee06d41a490671cc613e486f90e521d3119401a50e78bee1aa2872c62f060a13fa86fc24912e20032678c87719e2174483a90df025615d41bd50df90ee33c42e890752107420c5f2cbe50069437686190dd078533c6678908506f621dc8428cf1130a00d2735d09709f533c60da887721be092483a90bf12e233c4374800d07be39ac25950e384ba225251dca3b21c323f447381ad8dee09cc0d650df8692419c85f803509f230a42328e6500463d3a86ec0231ea542fe1248c491e9d42de80c909d81a6003243bc1b510ee177484e90bf216e426c86dc9a5216213e285fc033048208f45b48e6309fe003417d80cb076e42fa86cc03508ba398a7fbc8f912ae258c4ae8ff711c5300e7cc8c02a15b259485686f695e30a0c57850d791e609cc19182511d9543564a9873511262834869c93312a243463898517219f24645db891aa19b313c83850cba066431c39a88950f122b744a750c9855a417c27f50c792ca431648784d5127941c647c896520e2232a861c43507220f0a860c87310e228344f9873311fa256c4b08ff711cd427684e8374a17f088401250bd91f6259c18f88e4a17723d431c88f6a173256c31c8960a13b15d484e50b780622da48334adb84e62b6a85acce111f942ce49088b509a6259284ec4fb09f2048c5b4906b80660dca43bc877213a06d480c80d3216213e417d87290606421483583791bc600cc11e800d07620e4c2b0909f1d361dbc36d85fea0d70dbc83550b187220032857d05f196d42b616088e6a157240c26a8930a153429425950a7a0be35aa852d05f203134fe4788949118624c44548d3f182d428e47a88f111f238a447b50a185ba0a9a84fc3e90876121a84ec8772032048c84bd05f096521de43b9096a13715cc01a506b930600d243bc877069206d41a7824906de08f427f84f901a60bec181800d0e520e4c832839d20d6153c2b09052a0d71b6c84c906ca07741ac8448735112a1e2437b903aa1331be4377487790ee) (ReplayFast.packedGroup 6 0x253c892c4cb126507de89281f7230721048815139a272406483b84b2a303117c5b4517f84220aaa8b9c08b0c0107de89c9019096615ec82f408b8116452c0fb913d0bf610d41e39163a2ca32da0fbc1f70c0a0f7c045914b1d2e1ca435f9173077632dc6c180fb068a145410891631ed145ce8a59172a2fb353444a517b8122014a8b7c32305e5458e3749159898a44b6023800ca08f16fc7e4862c8117411c0fb915908822a042568f95228e0f1489e83e9225a00bc8b1868322de13d4311862720c638c48bc86eb001a014c433808b05d545e61408183208545be8bb800d019e14042a7812922de0a0c02951778b7e07943185163a25a1dbc8b386db041a085410b862d0dda44bc155808319c2458c47c512d8ede3e8c36d820d04c244b43175159a2b244f42fd8435078e45d68b284b2a2cf03140679166a2b318141ef9159093e0d24259857709f603bc8b6cf07098145660fb8fa303ee18141ef81b522e60eec2599165082e45b42df862922b200d40d1802504c2092a8b9c3c90692008427f862b1e0e45c637484c4a2df338447c8c5111f945b63168fc922d245ae0f08034a2d343a40125167a2be00928b2c4f920ee13fa8b1c869189a313c4388989156223ca8b0c4fb12d201248afc5150019457682f82aaa2b300841e484b321d301b40065047a1ce15d48a74f1786a20bd2434c2711e2d07de434914b22a6411c8a183c900460d2427f8021183e001c0fb85fb036a068c0928573006a1c8c35f90e8a2ab0d8c4b25143a03232dc83bc12520bd411e434914b22a6340c1e283c709fe008460f8f7b809232da434d1430ac221a26d1cc0305720ab46264a5391f225144ab89630c7e305c5298c18980740ec37b914d10e6210c8aa4869a286153c6d1839d18060fb42fd8b6b22ba457c823894f22b241dc37b8e5d00ea0ae47bd88691fbd411e8448503208d457e1ce854f22ba2dac54083c90692411c01084ff129e456460f8f070dee012415c80b09807340c1e283c7004211047ab8c1f1806253a823c965208e39741b1515da2ba41f44b2515d929e456461b86f6a2b724e445884cd123945664398871108627cc4a8873522ab0d948aa50899292256c4b3908912ea2a5a8abc3e90b4145564788c1b11e9450e8a1914722a713e489c8348a2a3068c0fb824aa2873bbc8a785fb12a22dac1ce90570dd644e428184ad17b2221c4228789228624fa8a7cd03078a110427c514d86aa23ea8a5c52d1501451e2918a80a287306c2e5895702d23e9437b513989f239ac899c03116d143a6368824a9b47368c873c3df220541ce48c84cb1269368e68183c5078e1814010843b08823d5c4c18dc109f2035401a869d04c61b6c5fbc73d15d52f668828713152e27f2361c8fb127623946a088b286f73c1446c41b5836a11041bd86c317b20e441c990e921e2368c2ee85eb17ee41cc8738378a2532534342894aa1cf08f417b8e9aa0e7140c1a7899b004a032c07e850120ce254c2a787351126283488789509b470dec5ec90e921e20e4c1c783910d8606d4220839d1b46148c256852d1f2a0ec48398bf722621dc430190e7037a296a873c34f20ce452473682fb0a9e1402839c1b51b463e541bd86c317b20e4c87490f1071e148c89885f9047a44e484c8a2505ed368e1bd8bd921d243c41c983910d8606d4220839d079617dc2fe8bf71b46140c8399132a197158c2335073867a0de43929149144a42626d1c34f1336009406590730a012fde6d186f122512f66361837b036a11043a18bf717b217442ee85f318e23e54865911e97b32fdc0da84410d861d0c1bd8d6f07920f147ca83e903ce2f6488f85bf21ce13c47eb50e78c5e0924873846514bb29740064bd986de0dc45ec803497ef1b0c1bd8bf70ba23cfc74d5131a1363f5a865c36f0de209ac17b86ee97ef06d422086c30e86140c1ce83c90a5a44ca512c27f22611d0e2f585f707891b0e1bd81b5088228941c8838f21d243c45fb85dd0766432c4cd8527067a33ac8a480350d86123c3b98da30e86119a361ca2506f643a48788bf70bba06d4865899b067a452401a838f072215cc36150cb944a2fdc1dc83b30bba0dec87490f107260e440da8441219614a40129143228d4526120823d0441451e2b08501060a0bec110823d06f1450e6d1850106062c4a865c34f0a9a032c07e850120ce153c6d190ca8d87140418282fb04421b4c3614bf786f628945fb90e987260e44318907512e20c14280812b21d12fde0da8bf7144a0e3c1bd91432206266c19e85270ee61c928a1c1b517ee140c1ce9133a05a33c66788950a1db25144ab85ad21d9368e1b7857900692fde512839307220dec0da8bf71f2a3e6c6d151298a020c0c37751278582236a6d1c1b517ee28941c785230a5a43c4881876f22720de25fbca2507260e441bd81b517ee266c6d18f9b83ce18c26d1cbf706f606d44cd852708820f2c2fd9065144a0e3c1c8839d067a368c8948241047a08840b4894f16d624fc2e589a110f2245c74f84cb11812fde0da844107960dec5128391071e41946d185fb0a060e745fb8eef0a0214a4182802513223e6a361cd7f04423fbc36190f388ce00d27cdc2fb060a253c5b59129127e08f411081690b96268443c888912a23a7c54b88c697ef0dec5128391071e41946d181b508820f2c1f68393073a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8486187730bde2acc82649db97ee276c04584fd0e461ca45f091572032450c27c8b69006242ba8abd0c32349429662690dd0dee21ec3c69157214a22e28abc31f116e0d547ff50a586b63ffa4edc08b17ee13f4391872917c2174485285ef1c060f5c4ed50a58e461ca45f085dd0ba2181c35f8c070c5a430c1088c3101f632da5f0c3df0bda276e8d8877289fb2fdc04584fd17c2276c2f685ef22ba42948ab9062a2bb022c4ed85ef0bda2fdc4a7915d21862ace559917d918a43bc164917ca2bb25941b1915c93b72f8427e8bf7011642a44ed51b588c20f5a8d5d12910e2469e4f99161a3521cca852d0a51ad5455e72e8c00a0ff41fc4b249db93b6455c1e1515da18613e28abc43b2366431c866d129146a253a864c2b9055941fe47e8961029a259a6b2cf0709f5276e2fa894f12a21db48ab8d65219a27d44ed4d658eda455c1df89530bba41fc2a7857322c2211c5b482b9112643245068d64a0ff0f7c2ee90570dd613ec83f915ca34344a452151618a9e4554870d1291486253a86ec8f7063e238284ac8f5063e237a7e4c04d00193cde79b88e09f4333844774f6b86a223f270cc8fb11de145c4754be189fa00c45b4849e8c4f338484a44fd8c4e022c2e88be11ed613f2313c08b0ba22f841e084fd0bde17b42ee862722ce469a313c02f034a127c70183d70c4e469c0678121001a38640b34f6b9c063e8425991a100692f8604584fd0bda174486190dd0c5618c434b849f1f91276e6268ce111de234447e8f6b065a0d6c2c244fd97ee276c04585dd0ba22f8430384fd0782380c8b083d721c21bac71991ab009e13128d5c289006a058c0af9047047e08848d58bbf0049438687080350966467403691a1004a189c11f82209c07105c7014be1a36a105c5f051b597ee022c1de85f5236a45844ed85dd0ba2418c71982a505560bac0388067004a00d40f08d22a36f3f2469151b597ee1db48ab4e01882e38028d9c76d0ac2168227ed0c3078643743158631233a008400384fd00621aa28d8c56120fd407612d87e89ed7211c6c8c8fd029a25824edc34717ea2fdc04585dd0ba23dac1e18e33068e2fd48b089db1c2a36448704f6b868e2fd45fb876d011617742e883df077e17d44a8915722c241fc4a78e330ae6153c1a386ef21c212f401a919d09ee014c07d806706963dac1088b469ed72cec61b8f6b1486407283fc4fb20fe13028b0c03122c2469e2bb84faa2af15848ab510b882e158c27c50e19a463f240064d238c5a348c8854bf7811617445fb8729234e43848d780f116962c4a8d7c4fb09fe15e45b451a78aea469a8d6c2ef021e03028d3c98501162fdc39487230ba213ec27c80f1086a3c1c01282111ed21cec82b91a6a357005c17481c69d17096c745887a9cfb39f446241db85e60bc411781daa14f03140124bf7a14e15ec27d808b024200c45fb83bf234f0f5c4f750e18af600c45b484f89b8315ec0188dc109f610d45b4869522cd429e5fb90e10aca429c27d5193806a03248a9d18d0049438637a90e1036a1dd4871c5750ea543865fb90e3130a427c04585dd0ba21a54316915321c213ec39e9010a1c31a5482390d321c230c28a9d0e30d2a06d45cc50e3a1522fda7efcfdf05cd3dae4758f6b123543868c68034a1a7032400647478e8e13e26b2c31521a52fde2ba86f509f2415c8614b099fda05e251dc25b118507de13c881a811707dc8a5808b1476127c68183e90e46464c3b985671aca13ea51dc1f722962fdc8a98b09234e1ca473583150a9e35ac02a91650822360c4348a3b11f225944718c170576438a51dc2c7147643848d4c36511e5469e8a981f722960d248d2c56109f1454e5fb81f72296022c2ff83df22a61c8c73585750ee5454e8a5834922e213e25fbc1f72296454c2b08bf6a3470bac4334bf783ee452c8a9808b22860f241a4802109fe40e406a8bf70e452c3e28b893289fb03547e4846509f907de0fb9147161e159c8a784fb07d23592587c1f70ac22c3a8d0d19d0822411c31681e122d1467631582430c612c3e0fb914709f239ac1a44b09a28e15948a784f909f60fa41a485a3023239aa0fbcb090aee022c0fb85ff1612464c587894ea1df305c4794b0f8ae600d41ef91710776153c1ce90ef09663e5427881e1189218c434185ab058e1bdc521887310862c3a877c573006a43bc8ce854f03c218b434182c71486254a877d19d004a01cc03b806d21dd467637485bf22b143be02a8035233a1bac877519d90d200348238c2f02d20b1c59d8873148a0a4c46e517195020f241a48021004613fc7838c1f000e45c47a951998d4231228b9c1a102cd3036823800c9613022c0fb91732326253c2ff8eef07760f7c60685030a5e12b47ca84bf21fa130437486eb082e46648ce803503c218b4123919f001a02345849054a33f05f40b3519d805e0244354915e96132374584919b90e62cea8ccc18905560c541088b3b0c5a21cc4388683141a27cc389919791f626044b35195827e02b28b0c02f0d52459a606c4f9082e12cc7358c0d22c1464e0459191a1ce17fa584ca0d161223ca8c7c8f7161223828c6c6a103c218b28c5c0cf001933c63248eca83ef022c816839d03ee140c67841f7a27207da8c4cc03129d461e15d8f38837b0a9c0de82aa83ef07dc1ce834909f215848c2c54f040a) (ReplayFast.packedGroup 6 0x1c69f85ef0bda00646e0904b1c821ca419e833f1862476408f807f0a9e0b9c05a90b3129e2cce5998c4ea09717442ee90b71a7e17bc6e0808b239a32ec24f8285234a15cc84f876f20954776065834c9b83022c14286ef1b8247342bc85650e7a476e84f904aa39b0a1427c91d916d2078c01990429a7f022c85b8627036a473469f90390e520cf42b091d89a7f174414285dd1a7e475c8ec8cbb093e476c4e4c5731391476e0d0909aa3b313e427d8435019600928ebc28503c60c2c8eac3151b76474e16391d18dee21c44f98953239f44a453b4d3f8ba2177430383bd1a7e153c4a9912918a2253a69fc28509f213ec5b480cb006600940d28d3ea39b022c2e890b7050a2c4a6ddc95712ba36ec4b150b7a16e022a8e5ce630019472637791c1850e0032839c0251d730cf4394494192ae250446f8eb9118d28865678685144134fe0f18166974f30bc3534a838362092a540c94d0dfb0cb45db46ab83de0c4a313c08b036a09fc31386ab088212b47ca8339174e419a355c6270966397404586ab0dfa06d45408d03078a453c7ab86f30ae60f5c1cf84c48dfb09fc2e885dd07821bbc37e8e5690830f0483346ab8116189c0da8e5d096601dc03788410d560eec60046ab84fe1aaa420c627011606d425988411506340c8d24a8389662a06037807704fe0eec355484180de01dc13f83c10d570ce401288410615189e04581b50c4e11045408a8306722bfc0698d3e8c4f022c0da86271cc63aec1ce86ab07920f1c01090730bee003472c91c1062a47165b5902d127e171c4d08889212225428e0c27f0616055c56b51b38a2e246287cca0d212141ce355808b1d7606d43138e6304fe0e748e2800d1cb213e424f8573006a07a41858315127e41cc4a88abd957a306a839d07312ad412e01a89c9185e08ec36d46ab811609fc2e88e9b0d5527264e480348d5717742e8808b036a189c7318ebb04fe43e42f685ef0786008c21d91c1238a471c27c857320961aac617800ca0971dbc808904b0db646cc00651c79cc6451a8e2c08b036a189c8d251c18bda06d465c51b38476059a8c1c695204d43e60458ebb036a189c7318d3f078610ec87c91b3228e431c894894f22e313e48b1c54f22970b1c52151479cb2003287fc62b233a1aa287cc08b036a189c7318d3f197141c64b18e31923e133c4864dbb976e221c3c48b3b129d34fe2ee827f077a0ce4833830b15fe25a4420c1e30019189e13f843506920ce42ee830b15fe419c069896903c642c2045c08b1b7642a4420914b0e461ca43b38627159a0f142fe90628c4f2104854914b0e52360c21a9163108242a48a5808b0e520d0c6c184350c4e1c8c37f83c70bfa42648b290ff200d276e670909521ba23c445c88d10d0a343a420c08b108242a44ed85f70e861104681917493b721048549183011617f46dd907120c636ec838808b0bfa2104854839d228e140c2568f951a7e25444ed8b6b21f1276e2fe8951073a45c44ed4d3f8dd61bf48e0821b054d276e4a98847112628343b88a711c6216ac69f885913b5451e42084b3228e46f28b8c54f20ad451e420808b09660f7c3798c0b22b141c604588411ad642a48a390710bee45c2838c8411ad642a48a3907122e3340c8b250719b76022c2fe91bf011621046b5806f00ee42a48a38e5d07d232f437c91ab237921068548dbb01160f1c2fe884120c642a41a48a812349210604590a9078e17f42fb83c9004221041a48a811b7641c437484f909fe45c45758c1ea0e30e741a49070a34f469c4405071804600845fa90710326055c31891c38d4a254a8cbc8950fea3c4a854c08b0bba17446dd9197215212b48e185eb0a4617cc46e90b5063e23ca8e1d00923831bac37e82a8a15342a404585f30bd636ec8dfc953236346c447951bda2ca40645b491bb8062417a8d8c31f11b942a68cb808b0bd617446dd91b12372127c85451b9a33a380c57351b1811617448cb91b116d200c485451b18de638c28d5cc0b0019465e04585dd0ba231c42f890c31506174401086271d3541c63139165055536ee6dd907121ce460e68183c5088245d28abc93f118a215c46e50ff82b6219a838c08b036a17c465c4dbba306022c2f886f10ba22a0c86185dd18e2008431386ee9853245c587cb0f12a12b5e15582a505c201ea313c4ff093e2d2a27ec6f10ec236ea045c08b09fa2b5c2968a830bea17b4614862721fe41c2313c5270a5a43fc3139108a1ff149c87f4ad7985213f404585dd15ae17b42f78a83095a455c4a74f199e32286a8abc5230a06455c6708b3b11f645764398a0d17ed455e2818e3305560aa418a82b90dee21cc50690af8e26254256bcad7129d2a365468a1a95af30a427e8503011617742e890af150612b47ca8ad71676450e4398a0d22032fdc4a84ad7a0fe38cc155821116761e248d58887112a18b456b8683232d42be2ee83bf0bea0fa41ef84410a061db48a19101215e130407e80470a9a01ec04e85a6a287313437b8873141a2fdc85e50af87d20f7c220910120ae1304375910d0552153417580a30b4d30a60da84fd011630a41df8cb89fbf0a0c7ef4cb98dea440c5cc846307ad2fde3898ab3863a0cb446849fd8e261c3c4fe863913b7286c47b44fd929e2fdc04584fd0e461ca44ed8ab30782360c3b985ef20c52f8665c89809567)) (q (ReplayFast.packedGroup 6 0x2ce43b28722967306c42f5815d0722127c59c84ff07260bfc2a7838f073a254c37984c5073e2ed413f909914e12ed61ad8e6c967315e485b8034944b0bf45128220836305741c884f902ba0e4400481b1167213fc24f906896572cac5da4b398aea05741c884ff0362002460f80ed07260bfc1ce8b3918421db42ff83e9076216a48c24c2182ba06c41c8839305fe2ce427f8009183e007c24f8e1522ca153c005839d1aee17ec61081931b46253a6bbc15d03620e441c982ff09fe002460f8b39004244e41e54c21984223f259ccb390a9e254c4a7912922952ce61dc83910a9e17bc8d2904f075f45f447c8963123a24e428b8f18836305741c884ff019606c46bb849f036a2ce42bc80351f5e17fc30083af004a0cf412f872b0e82270259cc15d072213fc06581b11aee36ec1d78b390bfd380e46a8175117912f64ab894512ba18dc25e4dc18e520ed47dc4b3982ba06c46dd83af076a390488b854f167241326ddc15d072213fc0659073036135de1db9072836315d40d84c5198a235fa6b3c33906153146512830a897b255c4a2895d1ace30620d8c1b102ba0e441c982ff09fe032c24f854f036a0e7462885ff075e2a9401283151aee09fc25e830a9aef253c5b5902d1aee2254825906e9aef21143c485c721bd31460ae839107260bfc0d8854709fe032c24f81b507660ee41db86070ae6009401a825f13820c546dd91a5224506c683681b09657132c26789009507237419689509393236c4728abd11bd27060ef8a83044112f60ef909a836305741c884ff093e0e4c17f84bd019606d40d8827f13820ebc01283390616077c10684570069270613f854f036a0e743028573006a098c4e0830b062a0ce46e089c908760ed436d86830e62224c5068fe71abe133c48a8abd123d06c60ae839109fe127c1c982ff097a0e740d885fb0df341444a741b18ac205741c884ff093e0e4c17f84bd0a9e06c418a839d144106c625e90c70c0a032c2a781b50362009421d8573006a098c37c86da8363153c1328457006a077c0d8822088af115c23286da944327246e082c706b640ea4e0c1df048640f401241b18362092c37cc6832296253a25ec0cb0a9e00242ee83b3077217bc1db8019004a15cc01a81df04c2088419c82fd00fe43ac2b0909f023e1b6c25e80ad0d0642cc628873112a2238c6ef88ca85ff127c701919d006905760ae808b073a35dc7ce83150df213e427d90db23b2270421a8b6905fe0cf410d8743006647142e885f320851be67ce83151aee05740458627036a153c65d8e6309fe127c17e82ff1f4e0cf439187590df21d943b3909921d600340b085470ae600d4125824d04da17f44a98b2b22521cc444b889916521e348188a210d7218dc4818473126140c64708f8705760df2595c95b126a32244aa912916561cc27d3c08b1f3a35dc65d84ff05fa032c24f815d0c4e3e9c3788579006a43ac85b8315073a461c2fe89512122221c4229030a30f2f9c1e250eb8ba21bba85bc6f10ebe268a7d3c08b02ba3e746bb8cbb09fe0bf418a854f073a3e9c85b8aa596d627248948731112a224c4228a0d21222a9285bc5d11d353e9e6bb808b0c4e05747ce8cbb09fe032c5f387429f3b35dc04581b51f3a436c8ec82851f4d3e7665d849f23960a148c84d7781163e746bb89a509f213ec37389c101a2086c20b800d0b7e46da6bbcf9d011606d48f08d77067e0cf48e480249aef3e740da808b23c2472c85b81b50116478431384f7169a0d2425991c101f635dc37750b7836a022c8f0815d0c4e17442f890b72186470427b83130f56079c6bb80fb15313e7604581b5174a3e748754307860e18c27cec1b501162e948c391ca9a4718c418386ee82bb057404581b51a4647848f191df1f39478e0da808b02ba348c8f091cb02ba06d40458d23230e478672c84f70d55477e8e58b4d8dda13dc5a651c9886a472a5d2c28517493e7685b8435216e13dc35591c10626079c0f6802501f600347ce90d8a35f3cfc186518789ee470418650b789fe0bfc318502ba1fe13dc81586ab850a1aaa815ce0323921bac18981e703da40ac0124f9d8252014a69fc57b050e034c6f090d89a47057404581b509f213ec373841703ce348c79f830a9a47079c06889a51382086c7ce8d228467099c36d415d846642dc69f808b036a461c65d84ff093e05748d785fb078e1ca46c082ff0d7e1b4484d91cd8342092a8d7cd3f0c4e0e744a78c4f10e6210c5b5893f11ba172c0ba88c482bb022c8c38cbb093e42dc14281b5232208cc0ae913d0046189c04591871976477427f49c99292256c55e896682bb34fc313808b230e32ec24f90b7050a06d48d7830b02ba20ac0b289c8a35f0e744a0c3151281461e119808b216e0a1469f8627036a0e748a791d90bf6078c1858315067a2502828cc4f10e6210c818c95120a224fa4a0c93f12a22af44a04233811606d43138d3f216e40c41198cbb093e461c2b09038a30f153c142839d1376461c848831523230c2c0f4909aa30f221c440884513e63074825d1290e6108ce142839d23b2078c1858315067a253c79c9187046540c685b8d3f011606d48d780d12062412c2fd8d03130600d434e81e90342098c125504b9a7e439c30250319a7e46426e0c95712c62af44a24233a05a08cc8184d3f8116189c2e885dd216e) (q (ReplayFast.packedGroup 6 0x22c11482051dde14a41a48d6f013a43f20d8c32d11c502760ae8441011608a47328349079208147778529004a3e6c5b583cb1ade140c0da839d098202744a78a2b23350276280839f001617ec0d1894f127e06c435f900b013a300c4a89137189d17465078b3a845308a48548391040a05741c7850101e645b2114c22921ce08a4045815d08820f0c1c79102845317742e8808b040a0574220822918e20e3c7eb4627867209fc56b422997a20574114899b0a4e11a619e877319d508a6102815d088206d41148025019603fc1868285050e42c4280444988320032114cbd10ba208140ae81b504520f7c1f483b31442151c224846709ea2722224c1b502ba17445e882290766288431382050882140c58a83b320ae0034375895112a6078c894830b062a35843894229836a0574102808b0882007c2a690c307862f442e88f9b13920344004838f1b46160c28184dd0c0e41c48878229110e44a43c490ac8453151c8878887111222043c48b2913e642b442387331f0e08a401a825f23aa2702114c733022a112423384690d72157c114878510712f46045820502ba11040da85eb0bde17b46b490c3078637e4005838f1c9e311c0d180f301a200d4012869d04c22f426b4c5dd011608140ae84410bda430c1e18009071e140407980d1004a368c6b4833d19d61b3c35f8ad51afd368e2ee90671cae01ec05084c09ad3022c0ae84410bda430c10283c30a0203cc2a68025071e002c2f78503036a068c0d8868312a235846b3ca9511b9358644388810f1227cc53b90ac92832a5446f41b18a0203440d8894117a200d24a0c47d219506c6369826121e5022e4a0820502ba11046ab894102ba3e5410281b50772022c4e480d30de606c26abcd6f1fad300e833827f041e359a4a0c15d0882250460190f498d31a544b84c478d361d543678466980725040da83bf077232e24a0c15d1f2a081422081b51282300c6b785ff0c020fa41d8808b188e151c4e480d309ea034425f800d08ce1ba4375803503c606848cf4c479f2a288437685bf213a35d2601c94102ba14b47ca8205036a17441dc808b1442475c84e89c894433e6c27a8da292830574291852d1f2a14bc10284410a0628846b784bf0dd225041c883b121fa3e6c4a78b3b10e628344a8870f180618fc8554c03920e135449a4ad583be43ca4a0c20502ba11045108d6f097e1bac374852d1f2a06d41ce808b0c4e44f472780d309ea00347cd81e312820c2a510c15d0a4614b47ca8205088206d42e885dd077e17bc1dc808b13b6140406980d11cda1bac00681e302ce06943b7803323b5276e27a8cd91c9e12fa4e4c501154a35d414390b086c717ac2fb83ca848708443184205840a05742788441073a090c2ba857306c627242f885fd1cca43fc8e149c986c615844dd49bfa23223fa4ddc9050e872ddc499436382ba13cc0da8f9506c60ec46d1808a86c7057429682050aea090c27884410a060e743a18d6f1cc231a48ce895316d6153c1b1474382ba3e5410286f309e606d487583b901162a948e044bd917a246448a8d0f11a90ebe4ed90b486c7412c5158892848708140ae84f309e2110428181b5073a17ac2fb85f90e8635bc73083cb00320024005852f095a3e5429685230de615dc8988c470dde467412182890126047c56a424383be09fc4a8830f062a24fc3898abd1392221c46382bd02ea38da102cf9d0aea05741218dbb075e149c510839d1376153c1028363097a25921b1c54f09960d8c49889371ad224d24ddc3b31656445a484cd5712110ebe1d781b502ba13cc121899b1aee1be4510894f0a9e0d8c59f90ee8df30cf44df43af82ba090c293899b0af215ec3ad909f006a1a74795424394423e746dd815d09e6153c2208503036a0e742b0854d01fe090c2ba83af040a40b487689bb21121c3c44089f30996339439843af8766431c1d790c7129e412c4498a0d13fa42321d7caff20660aec870424382ba110451085610a9a03fc07e801f1f3a36ec00584f30a9e140c0da839d0aea090c1e590890bf6064c1d79063219246221d7caff0df1090e2b08573213e15d46bb815d088228842a680ff09e6153c0da85ef04860ebc8aa42438aea0c3c11c82432091294e6b08904944328840ae85230a5a3e542568dbb07620ee47ce838f0a9e140c1ce91031f5e431c5298c03057218140c482ad062a43bc4498a0d17b244447f34faf8a9e0e748638a5318063e9e16088dc944306d40ae84f31f2a14b46dd83b91f3a0e3c2a7839d220635dc0ef830f062a28827cecdbb07260574278919d1aed36ee0ae81b5011611042798e4f1b760f24736cf3f21d536ee2798f951b472a948e08d74954b0a140f1831283633cf4875415d82ba00241c8839303622ce455284f896731ca439184ff093e426417e8e14954b15d45528b390a9e05741c8839305fe44e42b0895312a223cc1b2831d21a935de2b9902898d315dc8984aa58aea2a9260fc91f19c624ea552c56102ba0e4427f80cb1672153c1c982ff036206d41ce8c1f154a1bcc6348d770bfa424c1ad90529aef0e748e14c69a1d6254c13f8847112628344a889331843237419690d0983f0e4424f909a976b46cc49a4aa5873a0ee41d883b5004a180c12f854713820c545524b3982ba0e4459c81b1001217dc2f59175079600846344b398362) (ReplayFast.packedGroup 6 0x276e06589db04fe443427d49db93b60d3c27e4a1f9f2a13ea27ec95309fa253a4edc0cb09f6032c4ed850088ef16ec2dc85ed08ee26f42bc800d01a6260e28086d199b2440a23bc6e90aea37e2234d0d9134905760ae873f02a9057604585e708d217bc0aa882b02ba064414284770da20814065902f06251b460c8882b0da20dbc17d89bd04ce40d434d84530db51b461428f0b062511de14286d108ed05762f7882b02aa086c0c28d05130626f40ae49839506260a0aec82b0aea0572507c5791e59166618684f31bf111a60aa808b0bce11a42cc873f84fe2c4a2ccc7630bde20ac2cc81911f2a0a145f486d1a05e0c2a2ccc5ef1056086c0c285991a0a1cfc3a2836f06e2003437780350606104c28044698116179c2f7815508d2063c0c386d1067210f45078a1f06de0dc413380350d361b6a50fc15504fe0c4c27987498dea37e2368c27f0792032c27980250dde10f4368836f0e9208ca368c30b0eaa1a740f944698bde055441584690da206447ca8be908ef0a14188830b01960dbc4de802504ce1a6c23b86da8da317bc4158155042a086c0c28a2b1a0a16641b78371001a00d434d84130db611546334599905606d4279815c88d317bc41585651b76085410d815d06de0dc450f803482bb0c2c3758df882ab022c0ae81550b6e179c5f1840908d241242cc899b17720cfc0128411238d16662db821b223e28845dc44698b6e17bc35f882b0c59102687b872282ab254c4a786d102ba10242fa81551c0240e20aac15502ba149c2cc8f6e88130554368815d081240e4234899a8813149c75d90311cc905564a7815d0116179c36881550302062c4cd872320721ca419f8025081200342ccc561134910267dc840d0b3229b20aac15d0116179c5f186d12252151c303882b20a206140aa899b20721ca419f8c4d04da009437b847f10e2111c4f98409168640aa828c5e717c6064410d904f8e5233ac29387728da305742f68e41218e1b444a74b37a25a406a368c15d1c8217b43688e011d751b46368815d1c8217b42f78b372063153c5994b378b7616e459b4e65934a3dba59bc00d1c022692368c6d102ba39044b285ed21891b464a785ef011605742f38be3105639940c2815513361c8c39486cf0d7e1b4419f8025088e1024815834f05f613ec2a78b36a0570a14189824b1ceb034401a4e658bde057404585e717c639042f6819104361ca4700c52d165534161438e7497c73aec0c7899a82bb40c42db815d1a0a3804732907517c5399670090ff083213c4208902a9a0b022c0ae90311a0a16dc8248e65228e413c208841703de061431686e7004a1aa483a8e1e9ccb0a1c0698f2b134a140488f90750822105c0128e650069413e045800d209310641cd862b08c643fa818d03112a529ae5358732a0873e5425b446784fe034c23389a4a07b0f441cd503ba25a12d2819ccd9097d40c60ae90cca05326947f3c00d1f7313ec27c80cb081a00927d7c50307f213e27ced12914693cae06989a51aea0c342808f951b7603fc21b854c9e17032c10243cf879e00320dac82b036a06420aecf0b02ba15dc2db8db10d2e00d2785c15d0b6e36c434b85ef011600d40688f0b04fe179c0c7818709f614043d58f411f2a104420c8e4f0a9a0034732c1271cc93c2e2db86971b6200d42f380d10b6e20ac4c886311e161044373882b1e160644012828501fe0c42785c21b030a47041884e6d9f2a36ec5954e6581fa014a71bcdbb0dcd36c634c8db09b77149488a4da3869e0c3a34bc4170d2e18aa0aec15d0bda1584628894e9ad309fc00380d3134a01bc233852b1ac3063c8334cc592d630020aec94f0bda0574628c90509aa24ca623cd751f292f4610d8f9482bb05745bdc08b15ab148c257415d82ba17b488b815d0bda2caa541c4130019297620980349457008c7854a0f96f640424e4c9210f0b331449e44fd989a313c3c4836288cf140421b833907932bfc188824103e50d8e46e80e712a105760ae89a50116469427d80cb06c609fc1e483cb9ede1bba1e4c6e90bce063c0c38025081a00321b1c15d09f6032c2f691a519b217bc04584bf0dd21bac2f3882b040a0c2c1a7895106c6253c16386f710e621ec506878d11ba39e44be4363929e254c16386f710e621c443d8a0d13e61e343998917145223747478ff1129625f46fe913a840b086c1a6415d8bda41c404585ed0a4a14a4012815d040a0ce413f818f0dde0aac2dc85bb225a131c66c8a5c840b17bc2818205110e2a0c38942298a02034c0f181df001a0f5404e42058f12313c4a741b584360c3a0aec6e90bce05a40c788dd129e2a0c5bc409d806a0344280408b813a0814045815d088208a441c83ca813b08a40ae84411ade440c0458229069205742208205013a14cc6b790fd011608a41a4815d0882081404e8501133641947328d6f036a0cf47cd80d106c618042a38467006a097c4e04363811608a41a4815d0882081404e850101a2266c19e83cb20ca35bc0da85fb0e4a1afc56a8c50813b022c1148205036a02741b184fd1ddd0d8e3c2808b02ba1104114809d06c60f240048e6506920814281839d1dde140429480d5006243fc84489512252469c5ec48398de6415a3c2c08b02ba110411483cb013a17f41b18e6506920814281839d1dde14a40128f9b0d4a422204ec15d0882)))) (q (q (ReplayFast.packedGroup 6 0x39940358605022a05b44a8854f1b8624cc46282db177a23cc8d4831d0b092ef64628e9f10e6283443889f3177939b632e841109020eec29584469ccb197c7ca8a1f12d212ca729c4d9113d2ef61ad811502da153c3998683177a39fc4d2915f0dcd2ef62818f9503ce18b43768bbd062a42ba71ac33904fe12bc5decf9503ce2ef43174dc38a4627fc71a8fc5221639fc36386bf01da0464045813d208e12c40ecc069001905b60b681d911892ef627a83109597196c20884810a62111a450c4110902111a42acd830e5120d602482aa8d270ce413f8671861a0c2c0658aca8abf2644006416d822a05b4338912282db228408a88c5122e254474f912505b621c44c489f310e628344218583122e182435684dd1d1e35341ad873314521a4c0138bbd0abe1b8c0b688348d2721c44c489f310e6210c673869302262154371816d82da1df26a6c6551d5915662ab855912f21df428d83310e25329e21785c69597079c01249cb90f61e344398a0d06623a5438948a180d624fa338c5270ed23a5a320c411088d095612a8e80866b0cd47464617841e3af2226ce8f1c09045608a894a82db0ea432985c6822b045403588c502da07661ad8ca682db24fc5b584dd1d3e21cc0b6895103b2245c89285270ed219c20ecc52d1c623f520b6c63f108628344268e7318362a5c555820702da10ac075879d003a1f8440c844d1396185c348831d03b111362268dc2822b252c03588a116d6181446288dd127e2b2c0ba82d50c6a190c37b808b10e62914320891711ba231416a893f02ea0452320c52d096e1ca402a8e6e822b1bdc43889f310e6291442181150d1e353439a835f0c82017c19582969a9b1a3c34886f710f61e3443889f309ba1cbc6a68dfd0ab20dfc49983150a4e2ab208ac6f710e227cc5218733022a0d742a784dd1a9a155c49985270ed238d2718c6c71c03022c25748a192a201ac450894a972f148c71a48a1989e21cc42188c511ba24fc0ba8e72904321345068a971f5e272a1b1c8a11042228a0c0c06f096d01ae035895282ab3804729406b929e2d0c0358b970cc216dc2f3836302aa38c40c0818b1ea6266c5dc87230ee6104401280f113362852718cb4300d62e5c33085b70bce0d8c0aa8e309ca7063c4cd8bb89c6319848278315214a380610d86610b6e061c6c184111ea532264aa893519121aca5cbc94f06c605545a3d129168d2e3e2fa8b2a968f0b1c519916082ab01ac0aa8a11067e14cc065836319d628543b947df909e225a1b1c94f00d609442f68c5084a319ac29387de80d70944035836320fd2a2e28f851d0f2927c62b084c086d70c745c7406b929e0dac1b18251168627c42fa88f300d62cea164c071055901ae5cb895110e227cc54590ef08a21cbc3418871131227cc43987f9141a09e468f806b0c6a362c332870f01ba38044a6868d118a245c164851d02261e5a035c27910e2262443987f90f1216dc82485e70c5a18ac5a3818f030e0744208831505ea003401280b7050601ac02982a701060ae46364b9791e62e5c37b82c9118935362658ce693e30dac1b182511686181c0c689f10b6e32d42f38d8b1c022cdc718818d0b6e179c59d863510e628346dc4b3791d2133c47549f193e2353431a85e70b7616e43749129130222543c486f705722cdc8034d4d92a227c48948b970dee0ae44c08893141a1c4438783150a060ab415284af22ca1bac5958cd9176527c647484cf09b623ac4b5889e86d70d8c128836b0bea46c24d8ca45141a3b2c4d889e086d70dac1b18b431a9a21a42db89f106ca23744a88873141a1e241918ecb0c6a2d1a6a6c36311e513f64b484b686d70d8c12884fd168617d426e836b13e22e5e8948a8a93e31bdc1b684d5099e2e5c257852310db0b0446c436d8582234a1b5d12911f623a447b88f511a218e416086f713e2290c860847308d60db41b58ce689fb13f485e425192a6253c5a1886d04a219642db85e7031e0d8c0c385ed0bde3d4c20880251c02353445e84cf1175353616488f306ca3532700c077208535367a98411004a10646a688950e6a153c8698e6d09f521b61b182510cb217bc436896311c623e413983230b6e0d945a388cb057a35325a3c7fb112a0bbc39981d1168d21b61b182510cb217bc5a1886c986b0c8c13982ee90db313c43889f311e616dc4c0868310d92cce04a808884a3254c4a88b3306c617b42f7894f04a21bdc61b82c9117630d426788bd18cf148c72e425190e61e2450688f3129609e41b2831d04a21c425a1c5d901152cce1b185ef12a625444a784fd989e21cc3c48a0d11e623744a5836521ad0d8e0aa85db06c6198c6c584fd019609fc19c910d0c420c4227ec15506c619944a78635058e1bdc4398a0d09fa259c4be88e689fb18d416384fd0dee21c44f988470a9e1b9a27ec5030dee21cc506870f12a10d8e1b184fd02aa17642e7894f166619fc21c844512a644a48b84b3384fe008c729833704260ae4185834f1507254c4fac6f713ea29b6894873286c713f41b14a2193e6276e423895286c7276c1b1895d12c6255c0d88bb686c70b1c37b878912a60d6c1b149db910e22043c489f3215a44a43998b3b144113f60aa85db0bde17b4336867b13b613f48338e5700e20baa27ec54f0c6a13f45108c4d0dee2ccc43989671d86239a510c35b12c9) (q (ReplayFast.packedGroup 6 0x1ba42de8f4a889308cc035869504fe157c010801f01961a4c74a8de106e243940f784690891157e119806b1e4e09942af4f2781161a548c180250dd2104432090e50d9e1d422afc233011601ac34a86051142009419c85150abd08ce03582330eb627c2119ce5304662caa75ecf2712193ab60df80b49d3b023400642339ca628ac03586950bf63e741198e9d01fa03fc807862d1d7a0bac1564e9d945601ac8c1854d1fbe1ba42088f50846717ec515806b1d5a08cc7ef802105d63a727efca2b00d61a548c1854d0dd216fc208862f1e9a2e627cec5fb1ca601ac7ce8a2b1f8a1a547fd80fd01fe2fec807862d1d7a3f7c155500f8dda16fc0c9910c9ff728ac7e2918306961bb42df819305563e9e033800c9f3b01ac72985fb14563ab47ce823384fe44345158695230615343748481134608ca7cec5fb1ca628ac756827f00d61a5488691830a9a1ba42df84110c5e07b47a68dff1bf23dd62bd80349e9b1d147a685009e9715d4006808d0985394e03587630d2a15945904e43a2ce0c141b94e018a5a38022afc1e70926157a035c06b12a50456083813680d701ac49f8115129d161e4c3853307bf2664393411587be04542c388ab09a6245c6b58d2f0ac227fa702c8751155319e7028c671145381626984cb114d319e26c84d3122521d626989168f4713ec261804d1c29124e0f38d0487d314c47dd8724822b253c08a83e922520f7c43a88dc87d30fa44a7447f8a621c8a1f4c3df07d213742498c67062a11fc4c3899901f612cc3d1447f822a11fc3b984930e460fa223fcc67062a0f7c1f484dd08fe261c4cc8e050f4511fe03581150bfe319c18a849307be0fa426e808b08fe3eec56a87a391ba245c8d488f305a209cc37b8d0910e621c402f8a450ff227cc4c0873514521e8a66dc4111f75319e24983e9022a319c3b9872698cf124c1ef83e91a5204ec63388dd235223cc168831704e61bdc684887300aa1fe466d81009c0b01cc6b54ccf862e06b2633c01f0ac21b9a249c3df07d20454296899b0a66149c7028315067a124c44a87891f4e1bda249d1611c861a3434588dd18ce0b44499891711e616ac37b8273199e2eec43984a51036051c2494e43926e132c48d4e05822a0fa429387730a662f1a6edc8ef099623aa6dfc45f0d51319e34188dd1ed223cc16881d1062e09cc66743df87be253a310c0cb0c423a525ebc2dd00e204ec5eb447f88fe19021efc3e900d604542ff860107be0fa408a877313e244a463391631705319e4f891290a62266c6c1872504262cec43889f314da45841a78ba093e33d2c71d43df8a4e158427d8dbf18ce2b541ef839f13e136fe29391a506923e742b0909b0a4e13ec8d2816d0822360c42a8669130e25a406482ab02fe00322acc5591235353641b8bbc998f034c1438ffa95bb3dd47ca43e987d2254a2c3ce531265156626988ae8a3707bc0b343e9822a01ac4a783e9127e25344a889330ab22cec324887310e228344f98d4d0e1e1cc46df87350a32146c3468e048ab324cc4a88b3b0c9221cc43c8a0d1652353438785870a321acc346855890eb21d456e4b0792d6331a1f4c1150eda01ac4a785ff160e376c2918c671ad612bc03b83e919792c1e2b0811500d6253c5838ddb929a24fc4a8900f11b92c1e08a876d00d6253c2ff8601129a24fc4a88b070a06390c4d2827f212213ec84580cb0672376a583c2c7160d03d607a80f7054d390e2d285a107c627c472184faa1371bac5cd8e32913f227c50d88b2a12306240bf8dbb2051422e292847f0b412d9e5b38722a11300fc0314d1b8db6346c3174ead8326056c0ab8eac822b04544a9507f83da3412839c285062127de2e589f715e941c6120830ca0df077c18550138a5a2a4474b8723147e2d9c07890129d473a8c439506d97921a6462444a590862914252881a95b32b6414386eea0d30aec1485065933613c42799050a0a73eec3955051867a079c7cd86ed0621410e18b82d106f93a36477827311b104564a78e8d022a17ec82184d5126601ac827c523234a340c56a5043822a17ec4824e8d9d1a253a81ec44d00193fee0348ffaa0733c1c66c84c084cb197c1324c7f98fe140281ac13920bd331656a8cc4a0630cdc0c4827f05491de63bc890489fb3e5450f84f9082213f2817cc950f293fae2fd8b2a9f7316fc34b8fb900693f1600585bd1fd53ee634c904690db45741b6c6f706da13544364faf82fa07941104f358b7a106441b4f2d8222339a795ca1b11e53c9e50d88e8966f286c59b4835850620d2785c4111cb13b0e1438f2b1e4e00d2756ce95082218c274ec025067203f41564e9584fe3cd40124e8d822a17ec5294265866e09940f381890441045608a894e9d03034c1438f2b14320c4c737c5771ccb07b401a49978b7e0a144cb444d850e3caa1aec35d089931fe72c909c822b01ac08a893e977b3e54373429783ca422a0b6c5bd083240f208ac11502da0a5c296865b1c010a5e08a816d052e18d432f8bc916f623144a88e9d11b92dee7ca82db80ee12ca14bc2db022a05b40458b7b118a25447328ce111ba23cc0ba82d50dee290c43988710d06283452289f30e6a0d3c5de832d18fe0a5a732c933011625ac729c4d9115506be00881ae9b87394c4774bbd8a063e5438981e7062a297a16dc06b0c0a04540b68e6d0a9e) (ReplayFast.packedGroup 6 0x244006850102b2186c2f34e6b841e2642732c3e3168601b43038b2b09fb13f4729c18b196938c60368e309ca31bb42e982a49c870f4c8814b578b6e2d5a71ad04723260032718c06b1c331dd45904837882e20da6fccd8b16f536de2af89438dea250c3a9474b862e34221f1c3e30e95250e12484b1139e3d9401a43e387c62542478c94d029a23ca1f1c06b0dea0f8a23bc943029a23c21f1c47700da17fc03584c322060f8c6cc8503167621cc5068d7e9b3313ec2d18f0702760e7a6bfc70f0e260c747844d4d89f604842614d3fa002130a5a4c94d127e30a45a44b0f8a5e14ac562c4c322063c1c1e88ac48d8f148c735447780da1dd2204c6f51e6109463ad901280db01b44a7415d8dea0dcc5cc406d80da01ac12884090aea0572204c66b08110576035806d04a211dc03586410d8e057223bc6950cb2394434984768e930dc481e4477935e00d2204c75b0811057623b815c8db719bc33d80cb143d1a4e2db869684a301ac2ba825086db245c5878f2a84a301b42f68b4300d60db433582510eb61a4c55f8ac1142e266c29882170436121c2f386db0dd216e434e8df9006a10746cc436d80d60db43a44cc5823200d2436c8f3063a21b2623c4370a01301e34a865916f50db6035864100da17b40358763165601ac3b1806d0bda444c0368b43176a140c2f68cc500d61d8c8ae836c976b13ec25b812320bd2dee2db907516af18b470985e68ce7266c3398e3e969b110c2574b35882e3532349c75b0d2a196c349874e80db01b44a746bf8dea2e62036c06b00da19062ba864080db01ac2ba806c889313cc623406d80d61afc224806d135e2c1e37a8b9906de3cc401a44679456119a036c06b0d8e022c3b1806d095e2caa565c6f5152f40cc27c4a7f976a2562036c06b0ec62cac363808b0d7e01ac3ad844900da14ac7ca85030c0a01ac4d786f517320d3c53f896b03123d7c8334a7f858e1bdc4398871141a26244a58a7f152e3bfa53fc06b0dea23941388db70561285e01880330d360dcc3aa4a0f8012002c1cc8b349143297420e486d84f20bc2224c4490e9701ac39ed1030aea1bd4373ce5b0985190637a8df9225612c62ba812716191126036806b0eb61d8c2248b3b10e628348468bd91c3240dc5da863f1b711126718806d00d61d6c3b1850308922cec4398a0d17b24232224c06d00d61d6c2818449167621cc5068bd90ec624ec363808b160d1126035875b0d8e022c3b1806d06da21cc5068449095e42345ec8e19206e36e431f88df126a37bc48c4449948a28342818bd9128e23ec472893b10ae23342fd84d51d790db662785fb06d908ce1b78997001907864398a0d1b7221cc506897d11a101b603586951c8601b20cac74b09f501b603586950abe01ac2ba86e70d9e1124045806b0d2a01b473f84fb0c822282036c06b0eb6254403582330ec61b9c036850310d901b6035875b04661b9c1a38449011617ec39e85790af63ee40ca8a0f05fe00d4736800d03c2009403684b083c307846bf4a0f8af615e47a88f948e7b112473686e7011601ac34a873d1cfe13ec450d1670e97417c25b473d80d61d6c11986e70bf61cf23a3c04909691b9e224806b14fe3e543738d3f05fe15ec7dc800c8d271a4c3a342ff8b7a106417f4449889217ec03586950abe1d8c595459981a62d5c6824449846601ac22485990e8f266c55f459980d61a542af806b046618142cc8747189e21cc50684490116228401286f51f8a1fe434a87630e9600347dc85bf0af618b46fc81d1069e25444348bf71c320c74177474b81921d2a39ec5030e791d1e2818233189e21cc506859922011cf68a18c4e8b3308cc2248605011601ac2cc875b1596266c82945998466112403586950b323c9c06586f50e8e15e450b806b0e8e15ec2bc86950e8a399431686ed0625166603586951b762fa439e8599141e285e4de87508b3301ac39e8695142e00842088f0b230618bc3768f4d0b31285e035873d004a032c3a3874509e219c43768c068e8f01ac6fc8a1713791cf634a86e90dd61a5c31589bd086e19c2224c06b0d2a29fc224875b0d26283c3a787510af61cf42788abe8e7b42fc01a4693803e1a543748f6904222b02224c06b0c0a2d3453f86950a2a06541a38a2b0e7a1124507874f0ea215ec8a4803488931a5401186e90e8e1a5c316918d08321a4c22480348e7b01ac3028b4d145629fc1a386950a2a06540118d7f03c21cf45bd85791ee92dee8418df88e7b1a54374873d0d2e39fc27d916700692d3634a85650ec612143a786db0dd2224253fc06b0d2a079c316862f082e26f43748b4d1bf108ce1198a7f179214bc16d4a7f8466022c53f85fb19890a6614c8c0494ff08cc3028e6d14fe2dec0124a7f80d608cc302808b1cda1a5471a8a7f095e3d2c3a78a0f1f3929fe3748a7f1ca53d2e03586950a2a022c7a58dff1bf23e762bd8f5189e2466401a4f4b80d61d1443b896f0019394e37486eb0c5a083c7d6423380d61a541198e438d8e157a41ac6eb054d157e2ba8b20889315ec3aa42338abe007c035869508923f140108233106a3ee42bd916709f520d6869874a8abf394c2af8c668e9715d427d455f9ca63fac0358695011608cc30288a1004a14542af86970c5a18ac8c68211041e10640068835006a15ec27d46938e96390c27d455f80d6))) (q (ReplayFast.packedGroup 6 0x3c3c37887069eeb3c3c0288b609e1f394c37982b912a2254c61491a91e560dac50682e110d22812785c39f09850176167805d04bb09740734f0985762812655ccab11cd394e0288b9e9ca30124077807a9c2b0b8c3834ddb84e6375a655cdd711690dae479895112a624cc8d488ab19563caa136cae900a301441b5826d12871d644a18b5c948f417452391569ae7236c31b88de95d72bac3684d6595a622da368c0090da21402136c0511ca609b261cc6611c2907865ef81e10e3e39425efcceb08fe360a136c05106d609b45ef87671ae52f7e02886f31872418c136cf0f00a20dac13686f30986262c25f839508b6107401085311ac920e631b8bde88571d94708899b11910dae028836b1e120dac02889511bb625344798f0b10720dae1b58e5300a10dae6ed895311e601441b588dd08560c7a1b5cf0f12a224fc6ed894d0c92254c47988c504da44a41b54f0b9eea17f47854f75927e237446282bd10fd3d9626489049ec31bcc54b4f51a1ba25827a6c3d307a210744c54f4b848a069a7a0c8fb123e259c49d88b311ca453454f4f27888a1a02604c5bb18113c3e215805084db376c1364f0b80a21bc45874f098de217c45874ebd88a610cc2444e538be23532718c2e100e204ec80f4e158b6e179c8248187164e003241cc0510de620e461cc5fd161d20e602886f31bb6180c2618b232136262c1e983d11cb61bbc37f86230b7e30e48434623a25a219a215c5fd1a9909b630180510de612fc1e883d32136130c41c8c0b0dde262c21581a3225a188c3148375049609b46fcc215042e0aaa06fc0df0e1d376e02885f71a9b1bcc587cb0f0985243648f890d099224ea653c00901252e661b288ea971f1bcc5208b0f897e33644c54ac588b6262a52ec52d170511fe33a847e93e329044c5c4f91ec214023d1ce7f231613ea169c279063a36e41a882d280a301444a744b18cee06142f341e193361c6c0aec18f0bcd01460368051096201ac0f0815d13e2181a1e5c8f715a622e20f0c06d02ba181c03581e100a2262c258415d80d607840368051079605745a184b1201a278c5c746d188be107227ec00b22a22972258c06d03c201440ae806b0dea2e6425884fb09f22d5c3d186d0896301ac37a8b990a6214cc258860716ae13f2258cb210e3e266c0c584b093c714b40ca415d80da01440ae85ff00d6278c4f8c4fb09f2117c3d1c6f50f45278e036805102ba17fc0f0806b131714c42998eff09f91e8e2618f07004212fc1e8841c8c3f0d444c544b193361bd45908b9909621c6c30f415d80da01440f0806b02ba13ec37a84c309623c1c3d18b870e5105760f085330a6201b402885ff00d6057401984fd8dea2b120aec06b02ba00d4258c6f509622e620aec06b00620572209c0310012104c06a850080a3078403680510c0219842db8b430bce05544158631082213f439ecbb909f6086c078802489fb078403680510c0201ac2db866117ba2d0c2f38155105618b435086071336086c0c28ceb0e7610aa028c1e100d601445a186610bea13f4729899b1c162caa028c1e100d601441e5c5270eba2e0a028c06b0796078439e8b8309f613e439d86230c361bbc39480511a9a385239ec06b07961a8434f806d0bfe07844cd866901161cf44f8873b181610ae261842b1307024401a473d80d6260c39e422586fa0dfc112810513c5260e0f0852d00d60f2c39d8869058e376c37b88711312130c0418ab0885705b400643e38856329a1e5c06b03c201b42ff83e300d62cec4388989058e21a41e5461fa2920dca1f1c9f10dea415c0b684c31732302c787800d0506013437784fb0a02187c4cd871f031245221e5c6f509862e64041834f056107864a883e300da260c30381e100d62c3c37a83ca98732fd420e4b0f80da260c0f088f3189e21cc50687f92176140c27d80b7063a21a461c43cb8812130c84d8b4f0795260e03586f500d601b40f08e31201a37e437783e3161e17d44c14df983c20f8c2fa806b1c623dbc77f8df89c6301ac37a806b0eae38c4258806a9c630f8c2fa8b0f00d62d5c71886ef13072b2c29489829c630f8c0f08f6f1bf339ec5a784c696af00c483541e180d61bd403581e10d422c3c1f185b700da38c43038f091d79078658783e316ae07844a84b57968600bc5ab86651cc907860358b0f07c616dc7188f09168637e43758f0b0c6a176c6c5852909f6417c0788fa50556078437b4f0b8b6e179c315862d082210641078e351b7613ea6fcc06b161e0f8c2db806d1c622d0c3ab834f16f637e431a85291e1639fc37784fb00a246aa785cc4f10e621ec506878d1b7223dc45c88d1065a3ffa784c69f082e20dc6dd84f897bb1a7c5ee4e659b763d0427c4e3180d62c3c1f18b431ca617d46dd8e7f22160f5c8814b0f961e01b47328f091e16181c1f18b4300d61bd42618b4f1ede1bbc79388731c624232793d09b189d38c65068c291e4e2e6c0064b4f809a2d3c280843709f52c3e718806d1cca3c24353802f1e16181c1f18b4300d6065437a8b0e9e4f1c3c31a85e7030e42ea785c3e30bea2cac718806d1cca3c24353802f07c601ac5a181950a5614bc2fa86f51e161bbc4c1cb4b13053c2e2dc8e7b083a3d8a784ce3100d63bfe2318f649ccb01ac37a83e31cca38c403586a10d3e3af65a185b702da130c37780350242) (q (ReplayFast.packedGroup 6 0x356c01a4afb95f6211a824c21f06993e7e0f690751a0a087c4e24e6f8de6369a557cf1b155d2e564a88b950b0e1bb47cf80d3209228641888e6f0b312e565ca8586a0cb17f438045878b0e0fa2824c71f1f7610447314b958de61bbc588c285050e003420c8b11130e1c6c6be4b1185fe41945884407880e1dc43798b951ba61bcc3d58287050a16dc66b80190e0200345a18419073641248558d8b01f2032c07e8501097602b25cac4070ee21bcc5ca8dd2a15716dc8dc90cb09fd101e20385b70cc23eec855872895c32b8439950cb8196362a2a6c4f90a02032c2a650c9831a411285ec9f314d91ce689487388c4f09fc1e483110046007c30b86269d4b034c2cc90bd0a011a5e16f8ea488d3034c1bc803508d20c343498696a18f0c5457d50c184661886845803489270cec3108493001918864cd8ebb0cce188285ec411067127163408f27138942e620c91b92092467488d8eeea16719b452a50b18042007c33f49d3803e063c4e94e958672009406583c898ff19b41de89dc97c70b845ef44078b6e198c208919d21fe46e488d840718fd2f7e13f83391cae0a9c0c780710049269e13f8bdf067611fc85789a70e3614c4299899b17c62b5c72b80d31a0a1bfc51181df228a17a24d3c33b1d76284433a867701963a545118bc303d2269c1bc50af8b6e19845f190ad8bce022c2f150ab9336079c7cd911f09ea0c3a854c2331bfe421c01a50a5865230ea84fcd7503e520be196882e9e8b3d142f085e90436083c25885b91a0a0032129c35704a60e0a84acbdb1c7942462f58b7c8af715ec846c3710ea511fe3ac8ceb08fe3eea1f4c3e90e45422e1b89086846708cc14380d31bc1421e06886ab0e9300bc2bd90850e9138562fe8e14a10b106404e42338d4207b411985bd21071064319506d94563c9a339c7650ce638f2835c8211125417601780d109f6140421b8be91456153418880fd1d86417420e800b03e5417620c81ef0019315e13c8c56a0a7063472a823b839e072c11d81a696fb16dc5be505185be218a064c0c902011c262fc8708a07b128c1484b9585c62e5262fc2bb15ea0a440b78c5ea06716dc32c907490db1d942f5886ca03f00240058288a03710fc245405d865a0172193cd33064d4056009919497bb033c5ee40db800e036a658c7671961401633490509fb716f48974faf85ba40127d4c4911fb533363498ccc9dd31bd47744c87a02a321a464c7691c222dbc4644f8d9f764212310c62100493b0e0698ec29eeb1ba48bc4bdd97ba464a06dcfa901b52f6e2938bda879309fc1e44f639076407a7a8c0231f192f0e13f8bc2801f0a2c0074f138eb6285a601c02318053b5625691bc9d2315d47b14e4784e23c4a70bc52f177d37ee00f906c84671a841194d9984e645ba43bc8771cfd34961408e90999b087c6924c2d8dd2406a5c1c5bf18592d262b08b48896316ec258483f895a20fa4a1c3911c2d1a4e10f8e468c37198466643498cb21a4a136c03b03b50706028861b1b3209b44a186f303820ebc58786f309861c1c4c58e4d1de20d241fb41c180a2186c6cc826d0de62c3c3798943098612fc383870113160f44778841117060d241fb80a505ca0e7c0e081bb09f6266c38f871b1f5e08840068629009e1bba5c1c6f30b6e198463886ef009e056414449438ece149c5c143af8b6e19840aa85e284db36644a1861b00a209b43b38ed50de62e7c26184bf161e0b8c17083d107a637ec1d74f4d927e245c785c93319f325344a58cf912092bb61aa898115da2b6a76aced509f63bce3798f0a9dab186c29886f3098612fc7a68b0e9ca722d454f88e699f318dc67c4d998c361d946cc852715921c8c51f80f109f5366630d876500a2366451c8bda9b331d945c14bdb8a6214cc4cd8a3f0e4a085c5c7c6df17b6121a436cdcf10d9250e4a1861a90db11fc3358a788c37014443686f30c362d24380870709861dac15c80831b32394c2db8b8f21361bba729c953225223cc56fcadf13013666379861b0986020c43680510e021dac3838b49097e394c2db8b8f0dde013c14481590bca178c1ee86651b763662729c8690572394c1718953217a3d4484a8ed50c7235244684e5392a221a47298ed511a223dc47a86391a913b568948981232e2372729c92111ce23f445a90b91da9186e72986f310da014430d8e4d098612fc7ba8ef3161e262c1fb909b07a61eac5b44adf95be31b26fdd0331315186e3798b0f0de621b40288701098612fc1e983d11eea1dc44c590330b6e1bbc027800d02b2057c2f285e307c2199430d8757069e37ec0e48951185225347958bcd20b940ce5a78b69083a3dbc8194ddb9242239c4b388fd127a376c45a50338872178272ac1871ca9403e0c682df1caa073c0e58263034d1c261718708a0030aec162889c9fff061c4e84ffba33a384c3184feb85c220ea7efc5b90bc13cb6080811d028121b64a888f310da24fa5a4c6f310ff130c25f87611cb521b643f8b490b06014426e894d0c9236e444089f30fee2ba43b0895323522534423886d1aba28a47964fa585c21c1a7cec6f10ec21c025a4cb4910fd3c3e08d813c96931dac136487f92a23dd443f8f0f05c223cc4998b49115622343c68f0290ff3dd478782b911e6253449f88dd1f3a21fc17188c49f3b23cc48b893311ba376c4554f0f80a2) (ReplayFast.packedGroup 6 0x12fc2618b9507a61f8a35cc6f321221eac1d98f3e89fb01f42fc8ec710da005c80783e7903201720fdc4bf098633644e241e18de616dc8488659218636c46918d770a010176489893b114e23641ad827100b901f64a981fb03c201f40e0854f21de22643c683e7129912361fa83f30876122a1f3c933235223147e588aa83c3254c0f081fb00fa07042a786f320c60b84383894d21de22643c688950fea46a446288f30586096c6368383010604b426283e7016507864a981fb00fa07843018ae520c5078603e81fb0382153c8778905112e2ca400c848d06ea15dc37989a714e20b843b88b9f1686302461c81e1129a151c894893308e61acc35c8635049a1ca442a83430682111c09f84fd016a44b405949a780fa07ec4828b771f4107ee03e89bb0de628b445b89a70382153c0fd49a791fa3dac4908e53127907ee43490ef112a1fac0fd88ef1226229c46c83170f6d07ee0fd90ee931b2e6445188d51a8223aa45bc5fd1d8d213616288a283f722643c681fb114623544758135153920667b289be8ba70d6c29888d888cf14c446a44079eca245a0fdd1a91156237454f88f282a3119c7b0407d80fa1dc420385d3205a24cc48b815112a22abc37984bf09860f4c1e881fb0fc70e7c3c2c5011e2a13ea0fdc6f314e207ea39cc6f320c9189e1388caa8ba7101c03e87710de61c0438285f10572254c313854f2096224c44c8a0d0f1a2544499835b184209fc6048a710dde22ac2dc85d3185a04d48968d848c4f1bcc3808b430be212fc2618a9719b228ac28080cb01a60e7c0128f6f14e2111437782851339054648b8b6b212624fc8948f0a80fb101c379807d15b20542206cb6b1e9905460a88efc880744a4825889707272ca4351894a856f0fcc1c98ee4845b343c4624151922e101c03e8151045a0adc4a9854f0de61ce4206827f0676100c1528627032613cc10e8eba881b0bdc206473985720b8420646a3929a23142e7c63715a5103649f912916d6412c449894b092a225c59488950fd621144a686371aca172460c827118ea263215bc6f3097e0f4400682b703f6100e19d8bfc85ef0aec16188b6856f1bcc17081fb83f6254a116c933127e2dac4a9912919f107ee1ad84c301061ce48948b5082a3101c03e8b6b05da1bcc26e82e3173e17f44a9912905ee09fc19d8bfd21421bbc822800d0d4601c40c483870106266c74a8f671d76108c2a786352096173c44a8893112e1fd44268b29191218541ad894d0d6a1acc12c844b080620643f1822d03f6054415b42f7880e01f41718b9f0bfa254c3798da70a8e0bdc206800b072e1a8c25f80830a9e412c37cc8950fea0d6c39c440d8dda254c2a385c102b60594206854f0ae615dc82580351cf6225426287f501061be43c2899b09e61c7c38d91491ae91e1627f8bad019604fc05a81c3239a0d3c39cc53111b91be62a7904b112a1fd45b583f909ee173c1898533069e14c2299cd7311c114c615d8aa2881b12fc2618a9707ae023c38f803306f20c2a17bd12905c62e7c2fe86f31b4e2dac3778285001a14c42a785771aee412c4498897109a2ca417b8635170e1c6c2e78c8900fe364c1fc8615016a13fc0e881c3036e0c0c12542f785c61034299899b09e601fc09f86f904be3ab417b45cfa252412c4498897109a2ca43098c888a630a1400684bf09862a5c1ca83d5011e00d4298899b1f1a1c6c280825f0606270203ec07d122d02060c585e880fb01f42dd85b9134e101c379800d01a61ce42a785730aee00d40408ceb05ca374c41d8b9f15a230b42e780830e520c543c2904b112a22643fa878d12660d6c5fc837f056204d4138889c99d71bcc2dc85bb001a034c39c85730aee00d4376808d185a014c5bf85f119ae02ac5688e6316d23bc41fb40818de6101c03e85b90b76003406987390ae615dc01a854f0dda269c2f988630e020ae41718ad11cc6386c0404ad193361c7c0ef8d048103034c394833f0102014c0418ceb15a224f2675d04b112a2ce413888dc96731fd47c14739897e130c5a7845b0a0101f648b807d0de6269c39c82e510762c767b289328e73101c03e89a70de61bbc142828719d6153c2b98b1d0a662844298848b001a1ce42f883b31e892c7637986ef050e0a14006826f134e2ce431a8a11019613fc1ca84c50106254c894894d1eaa0d6c44a88970fea2ca41588ad3057622da39cc07d00321bcc3778287050a269c6758d770a9e09bc20385310a66266c7c684f300fe047c0ef830f1ec602b41a782b901062c7439c89529673392c206cb390e5210347dd4ceb8de6003425f84c3172a0e3c1ca808f193e13e428085310a663e345d6813f19d61bfc7b1407d934e01f2725c5e10e520edc7dd407d8be61bcc3778287050a218c380800d05c601f45ca85770282024c262838f0bc2284438e871b1c952e5625f84c3072a27161cf8500880f1bcc203827f18161eac3778c050926003474080d31d4a28642bb80351bc607b46828339066e10444e2862e880f245c5ca870b1266145c20385bd0b7e00344a98f9f0b322fa44d24f9f81a628642a7857715f600d418a907e880f101c5ca870b0de63e7c82e906d9dba00327cfc2871f3d41762038b950e1624cc85c863520da39fc557c9530a9e2aba7cfce8101a6286482e85771f3e00d282ec0d31432269482e8be920da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40ac1858313042e47724cdc083137e00348968e81050e034c0468ec3057609c41a7869905620c543f98a45131b12ec455447f80b615840e080a50de62a5c281898d00b615840e08fd719b2140406986f3152e36ec11480a5137e003427e89910c6618d4341895112a60d6c23f43e78ac23f5c37986d51336189c1e887e307ce00324cdc6f30ac202947eb8a9719b2140c2948dbb0ce626364a8895306b626324cac967128e257c466883912b12636536911d112525d634c8d051e792406816912912a21ccc4498897141a2ca4388832d11ff359447048a784e231521c9c3931111219e46e8a811295218e858904890430744125474997521cd20cbc21d032d1ae672784fa8cff26940f481df1fcd19ce2db81e71b1618c22cccda70c061c022a6c40d132a178225dc2710f6d11fe3998893141a25f446e444d8c722502215cdfd06fd10362f2821d0bc10fa613882bb1ba10f9e14387aa86db00bc018908482a30b8c43140a58ece149c56483e91f7610fc2d0405b8de6016c2ba81c1014a440c26183d307a2396c3ac875f06d600d41b782330d7e1134341800d0daa40b404988b7127e2534462895112962b4c410885c814b1bcc02d80a50ebe190438040a580b615d40e081510de602947b08503220607ec1f3836d19b20f541708bfd0a020bec65c436d8aea440c26183d5010632e41a788dd16aa2542052c05b0aea07040a8836b014a00d41b782330d7e1a0c206436b806226bc1b89087201905462ba86f30eb22d743a9857b139e3f5a052c05b0aea0704379847f0daa3d84515836b06da029421587490069029602d8575038211fc7b08a2b06da01f40f980a51ede05445f48d0488571eac6ff830314310f9e2ba910303f6130c1ea8e9c86db11fc2ba836f0466113403e8f6f01490dae02d85750de617cc76381fa857f25843248948856f008400f8680814b1bcc36a86ef04fe06442f18b43133901f6222867e80bb239413888e5057e22ca02dc05b0382153c03e805d0856029415b85f71392211c4498a0d06da254215bcae5056d029603e80a500b90ade46288ab18520b641b540a58de61a5a02ec05b038215cc2a7807d0de601743b280a514720adc5ed85f920c50ade3938723159a28fc07884ff141e107202ec05d02b6416485a8ce11e3a3a2445c415b8bf23b1a02ecddb1e8201744238893113228343c68bf70a2e2632052c05b038215dc2b9807d0eca3a5c4cd84f11bf600d202dc07d00b617dc37986730e0e029413f8e4d05c21bbc1f382b707a60f4402987e315b225442e0854f0aee00d40ad84bb062a0ce424083f7073a29fc4ad8abd129112ee13f8ad701961a62029c27f0dde26fc00680d31d4a15dc25d803500a60a7c34c43e785c209fc37985b7181216e43f1800d0ae615dc06980350d320ce414e8c7e814b016c03e86f30bee1c1c33983e705ca166435c89511266254c052854f108e224c50689170a2e21b2052c6f30bee1c1c3398eef098612fc05283d307a20fdc240841d0a991ae633985f70de6189c2b985770d721b5400685b90766327a36ac5bb1db91ae614380d3011a00d402980650cf61a645f482051cc62da44ee4699a0e20c42313c4c3097e02341e88f6f20d9166602d86f300fa17dc38383e705ca19cc35c89bf0b32153c2b985770d3200344a98e81069e25444d386270a2e1cd445e8ddf11a91a662de84191aee1a646f246279d0200d41a781ed0e6a431c68245999dde130c0b68e9c80b7016c234423f8dbe1b5411f826689fb0e5c7eb4469903224ca0a8c5bb0b72054400641e183c2206426888a683c32064480405b87ce016c379807d0ce60b8438385eb03c2254448b893f120a0e9c499894b1ee225d460d41e184fe26fc6028fa710cd016e4e4807d0ce6016c02e8ef9122d016e48b893300fa19cc4a8851700b6153c2cc405b80fa19cc02d89510de63d8425f84c3145633640468501019600942228441138217ac7b785e080b70f9c03e81e108d213f460f8627122a228c47f88d51c0621341ad805b01cd189e2348ef900b913f603e84690de626fc1f3895109fa153c4d38627117a3a2446a4a9f801a023426249a791823a2446c46278a2e16664238893141a359a27ec6f31ec212fc2618a2b19b202340478fa3001a14042de80cb204d11a63b2858687cf01f41f38469124224f437985f913f23b1c51c87650c4e259a234c46909fa1bcc03e85f907ce27e47638a390eca1f8c02e854f0b322704423835b134d27065b589c111b911a6379807d0bf20f9c4fc8ec7137e28e43b2805d0b3211a42a785730aee26ec740828701a600d41a7824106221cd418a8893141a1c4c28b89a6937700340498ba288d32e5400689a517d211a22cccce3123d11a62618b95001a024474082870b3211a41208d0487cf01f42fc86f313f201f42fc89bb07ce259c49e89211d8e189a1f3c07d0bf21bcc4fc83e694ff3c6c389871114fe18fc81b49c598161bbc752800c87cf0f9c03e49c184e20cb41ad82bb140a2834522881b207a1c4a1f3c5f91d8e26ec1f349bf850a34ea4ddc765212921b63878a95128218fc46d44fd80fa17e4379886d1d8e13f4490893d12ce27e4313c62711cd13f603e85f91d8e21b437984fd145a1ae43f1854f108e01744498a0d06b6269c266889d1bd622ca4d3c8a3123e235419689d68fc7) (ReplayFast.packedGroup 6 0xc2c0ef8034879f15d43098a4b032a0efc2578aa71f2a140c36a800d0b7210342fa8977189d06160198195077e3dbc1e7840d030a078c1429040954f14b44a84a4b844a292c4a7487790ee13e2533c37101a235d24acc95912be251c6a588e49497278c281852d205a2544500cb3d14cd278e2ba84f9032a12bc43bc40916d121b642a8b870cfa2d2c2af475587c20722363d02d108628343878aa68abf21546c18f8a8693157c4a841fb959a1ca20cac34903f615d40ca85231cfe27fc3aa80510d8e39940678665172a0032363c5750eaa1b1c0ca47558aea06540fd8523130a27fc1198e748abf253446e88f319e224fa1a4d04f032b15d40fd82250abe1a5403688770eaa06542db865906922df44e98bcf18d238d450f4755806228bc2978f950a562f2428a84870db2083410b821513222bc4006419590ee157c3aa822500da07ec34a8575032a14bc7ca8bc910da104e28a8033082e104c006862f140201bc709917e90ef157c3aa822500da07ec34a857513c61afc43b8a4b07ae21b409389ee94971a544c284170a5e3e547488bc908aa0daa436c1fb0aea1a5435f886d006928be73f84f909f610440628bc922cd278e2db8659069232742f1862d0db2384c131882a832b39fc8a7819490db21dc11e914f176a14bc2958bc914951d560fd85750d2a2ef42bc89950dd226f43ab473d831e32d22bcc69f082e27342bc455f8aea157c37a8b0e8abf07ec2ba8bbd0db6157c39e869f0c411cf611281fb0aea2ef436d877516ca1d543748b3513791b6e29686691d71157e2ba81fb04660144350802f044a157c3ba852d13c639fc8a783c10e7a186a368c6e505e10b4e4a882d311e50dae317820d0db107ee2ba81fb0a4613e466c86f5176507ee112894f0aea1bd458786db04fe2c4c565852b0dea14b47ca8575044a0dac03686d11cc225ac0fd46db8dea15d45878225159614b437a852b1f2a140c2ba836b00da2e6416386d1145e21b2368c6db0daa1b4400685b9077210325cccacb0a5a444a1b5c6f5044a1dd41b5912b0ea51b4606986130da2140422986d9041a085c6824b958b7606142f14acb8aea2b2a5c2ca11004a1ca410d85e290af0b4442b4b55850a00d40f489bd06152d4e87c887296a336043934b49989a342258ac75d14b92b765228a0d17b241ec4a34ad99662367a55ecd9f11752ade46c88e1156e234a525c4870db1215e1968d088fdb1fb442b49cf931610743c280211e0d161e099837e872709fc8338337041e0c42112c5870eb2254411285870ebe1d6437885751fae0dac55e89cf0fc6102431383d114fe38546638035205a003449f836f03d20a1435f830b0d060c543ef841d09f2140c1c98718939f08942ba8a3d0b0e1d643af836b157a1bc40fd8a9714fe331c2818a4b0daa00341dc84b500aa028456c894b11ba18e44e74ad987d22382525cfd714962b4625a8ac980aa2aba55ec6f1046626fc2bc8034955f23741f4c32d07d1292e1c7914e948f2534507cb5f1189273e13882bb065a1c1c5a189ce865f0cbc61d45798af21a7c20b8b350a0216f484e49cf895e12d42818055149638224e2c8ab143224ca112c5870ebe1bc42ba8051044a29fc38382e3147a353405084b5077e291a112c57500a2161c3af87590ec21bc426e8a3d1a9a1c1c041839f13161f8c15c84fb143e140c0fc837b044a23ec4af893b116609e41a8813505621fd44028fcb153a23344fc88e486f716dc7a442258de21c1c15c8a3d01060894477827906a22d4c6bf42258c121bc438382b9155e28b45078881111a273c4e287f70f1a23cc1bd8351065a3fc461a8a610266051c01d8224955f3bc43788707002a0b941fb909b073a1bbc2d5894d10b224fa551ca1f1f2a34e2524c00900160a2460241cd96ae0dcc52481cc948f25344798351148d2a0603484b494ff397403a82e115ba0b844b5808b0e0d283e882918f0c9223424e2c869110e22343f5878d138a0dea4e7c869110e22343f5878d0c8336841bd45878de219044e78587215227442ba874e93a31a7c4de49cf8aea36da2eacd030baa18ba468cdb91c1223422eacd030baa18ca320c6f10c8200c4019857918b21d3c4e791308d4f0b7c818464193a21904353855e8c831904574474d86e61d340918501141e1e12515d15711e527464e8855e944b22ac50cc4d712092746378824921c527265c28cd0938b0cb414749c193a2327c0c880230785104e28084f901e6104a07ac0f5027d269e3fa853093370de484f8312932b079c32f862c9203259c1ad89948c27034c30989a48fbf00845f346d39bbe1cca23fc5ad0d0a11fa364c1e30621184e6238b148a8f3264467447f8c261f7c39943e799ca24f2114c3bd1f75029602d8b49014907063b5870882c3116c1f740a580b615840e086f309863f5c052822902c209fc377839707ce0f4c23f89510a8e254c49f9129239e41ac4a5454784fe271223fc6ef0f562d3c7b743e780b615840e0827f1fae1bcc54b8cd90a4a14a46dd85010672034c56b8183001908a6379856109863f5c3b58f7d0e021c1454b8cd90bd617e46dd8501045207ec05185a708fa1b243698e7b144a1bba0b0c05b0ac2070405286f309863f5c1f3891711ba11fc1e983d11336151c56c800d050a1bbc0b28161204a269c1a78093116e24044a949a7850a)) (q (ReplayFast.packedGroup 6 0x2e5a036c0cf1f2a029c04e86950a5e2f2428a8f350aea01b400686f50122130a036c09d044a0654053806d0192033c34a8f950a5e2f2401a847b082e0daa067c09d130a03242ba80a70d2a28bc01a40c98aea08940ca80a700da02747368695005e033c2978f951792032479a82611f721ba436c8b2309860f7481d40cf8aea13ec04e8233005e425a064cbc922a502762ba81cb0aea02744f18f950a56065406483b1095a450405380cf23021a7434d85011316331405683e11d21033e2ba809d13c63e54295819501920ec42569141044a029c03680cf08f62d5c3ab86eb12b237e436c40cf8aea02744f18f950a56065406483b1095a450411280a700da1e1406a802f21e2033c08c800d0eae3acc14081831eea07d415540d58762273c3c284ad1f2a14bc09f8b4b006a02b44ac826107d61b62064c09d12d605b204ec16d069203542978503013a3b540ca83b1077e15d411280a700da09440a0801305ce00c423d80c9158a0fd2173c785139e032408c80ac813b03542ba80a705ce460434e869b01390b9e0ca80d5077615d41a482e7160e06521a4c575032a21dc06ac0d502db15d40e540d5895e3e542978225014e01b406a867b172a10340b0ca811ed903560ca84af0a0605b406a8575044a029c036825102c21a6c0a0801307ee1b1437a874d0ea505860ca84af0a0605b406a8575044a029c036825102c2050453786bf024609ae135850082c30654053803502c22a04786416d81aa15d41128195014e01b40b6852b069203441b882e70a02393c3a9826b0d8a0fba1a4c575032a035433f42e781a20dc4727875682db13e427d80d1006a058623d816081ab08942ba8195006600bc257852f02da03540048b4f0f0a417c06481cb832a1bd43f140c9827e032206ac16d095e14ac297802f006615d411280a700da3c3420e83990a9a08940ca80a700da12bc017857502da3c3429780d504d6140c128814114de024c4f741418282253a0b6c0a70d3a0dbc35f415f86de2a920a0cc4f15ba21ca064d01505ce02ba053c0c90aca27fc05380491ad5029e05380c90aca148c27c8411032a350c58a89ff016e39fc4c2815f0282422c00681191816169439d91670c6a0b4a0a0c1410069057e05380c90aca27fc0ca8d43162a148c4c28e7f028200d40648565162a029c2918985211606541128d43129e0b1c1a486f6828300bc3508747001a16fc23c40c9814e06540b683bf0776057c2ba81cb050601bc06485790282188420980cf22f5104e01a8be50d3e104c7ca4621832a05b41df83bb02be072c05385750192050411286a10c421ba45b2414182821a02064c0070a5a1e8c06441cb832a05b40af83b1014e003437a8c0a8283087c10e8af0819301bc29688551b063e640a080c9130d057e2ba815f014e065411281cb0dea1024261809110d918865ee918d143d15e61198620839715d40af852d1ef613ea0afc0a70aea057c2bc8a4a82bf08940ca816d077e15d41dd83b1014e1b6c4b7908b001a01442df8977129e260c5918b1307c2057c0e58349189d260e4b7857514cd072e0be82e9039525de8538a1e92df1b6c2ba80a7044a1bd4436c0350d422d9236dc19502da15d41dd83b1014e14b452e84fb0db60314090898722ce1cec26146db8aea14b427d816d032a0eec05386db003e385c55146db804a1b6c06a416d90da25bc0b649598d263e2a0b6c86d014e065437a816d235521b62ba84af12b2065443686f50812260c261486d90da3fd21a4c873141a0d22436c575095e2564053852d0a5625dc525848b10d9299e37a8eec949700c420b8f0c92ef029c310c5790c412566053852d044a1a8470c486d80a2065425a83f7013e2c323a3c02f04660352363c2bb058e238a23cc021003e21bc3408419181906ce2fa8fce81a7012c00640a7832a034c291856513fe350c58a84f90cf206cc5b4808b006211e422d85a307ea03b409e80a71ad506ce56a80d38d8e034c2ba81b30dea06541df83bb10da1d1c8c0900d15d63c32436ced50a5a13ec27c913310d9228613584be8e8f08945b246c781a6065411281b3073a0efc363895712ba25142d686370e8e35ec7fb46c7832a06cc1df839d01a61d1c450850316d61b1c43986f7205a25648938d7b217522860ca81b30aea21da3a3c1b301a613d676a8cb6836712bc0698575032a01440d98ef109ea0fbc135c45b072a1e120d9c5750a021d1c0698575044a12bc2968f0d201a38620c2d00d02461d5a069c57501a606cc6b4826b04fe3e5419b8a670c26061401a426b8aea06cc0698195077e35a413f84f909f612dc068826b00460cdc3098185114109ae4b484392052061c72441b381a615d40ca897707620eec525867903663e542569140836706541dd8339076209fc11284f921b647641e7841d08be078c0c18b650442395c37481b304d5292e0ca897707760ec42ba852d09f2102420e497781a609fc2578f95066e184c5338575032a19fe20480348c270dbc83741b38366467a1e7c67f1be5034e112894f0aea292c0ca83bf095e3e5425a83cf030a034c03485011de2116c1f783f10bea00521e7c19514960efc25a80550aea12bc5538613079e18d479b82c104e23dbc38cc5e702d227ea1e7ca4b032a0efc2578aa71f2a140c1e786eb1f02299c2fa8c4f137a21cc5068719062a) (q (ReplayFast.packedGroup 6 0x153c0fd83bb0ece1d643798cb7131615dc02a8d2f197619c443489b512c224f447388fd1ed60c5c608888e936b43bc44c878d06330c64479467196223eec338885b8d320de203cc6f300d227e47638079196e14b4630853382523d7203cc0691d8e1bcc4fc870703f60ec415c898511da216c7eb83e100f2007c2a084b31d92388c8968f5d005e09a47f085410e521bbc2df8b8680f307ec1dd885b1fae3d0c3798f31073e0ec43ac802500f23b24048804f006a26d438f869906e901e61cf808303f61d643b386f3001a01e4259871f0e3645dc3648533225225dc3fa889513de412a4dac6f31e62020c3ac8767000e3b24048804f006a1c6c6ba86ef0a661704624868312ee1fd444a89f092ef21a47c1485b81061d643b386f30a9e04a47ae80930b0212cc019871f06f22d04434853321de1be659c88948a67258449e88e711fa3dac72387f1111d07ee4bb864c80d3261447685f30bfa26d47d787670eb21bcc37c8b73095e12cc4c1807300d2020c0128443076a00340fd853312a507ee4df81fa8a67216c29989fe90b744a43fa8b448a6744a44f185d30a6636b442d46f98eb21d9c37986f9098a12fc041808d011e153c4e789532252412c44a88970fea2ca44f189ff0a66174a4ffcf870a622382299c5331571278e4f188d28a6714cc4f1c35b0a61273e00f89871c02007c4c38c330b02117480289ce8df3008c3ac876719b235bc54084af0e361be44ff89e312a527fe8bb8f9b072e00324f1d129127e29dc44b8b29129a24cc482894b08e618dc35946c9850a1b2237cc0231ade12bc38d8cd90eb21bcc4a989cf2252278c00583d708c228f404186f913e31cc44f7c9810281278e0068289072e42624e7ca4922ee00324dac5fd130a1d9c4e2497792ee260a4c5ccb70a5a34d24c1c6f313052616379906515d21c146d385f305be19344bb8983936a28f24bbc8f912df00c40948a571fad23e67ae80930966002429f83c491db17e4450c76515d1193637984b51fea011c0048a3d236a1312325c64b0c992246393866916dd223e18b8d410a8e385445a487f82ea192467a406d927a1364036486190c224b449d8505123d21de2b48fe290db1d9c433c7250e460cf45b748378b6a206a12ec32d04b91e8e3498fd08f0f362403a871f1b061e161dd84b88e9b2b4c44789808e8f00945088a548db715f4591406b80a201aa362c00b02fe395453a803507a63b9235fc723087e16a234ec0ff09651a062f88f808cff054400c865f80ee0b847c980b48c7b1d9c39287230a7714ec6c1462184fe0a9c72b80771e8d187e2db86610c3e118c3548cd92339187e2db8cd90c5515ee4238a6917ed15d624e80a48acb1bac28ac56b10fd1406196825b0f0e0df2173c32d06b62a540738ddd111907c659184c50afa15fc027800d006a1a845f8416d8d3e0f5a0a6c5b71b16179c0c781871ea610dc01241418a5a14dc476855311dd04fe7358fc4820f004c2fa9052819f042408382b080db397445a405180da02940678565027e0144019869f082e140428a405182da1bd40f880cf0eba258c17388f906a209e40288035029a0504041808f0fe62ac40e6c2c5116101460f880cf0eba0b9c47c827906a2258c3b1895d027e159401786a10eae05043f988031da6232c028814d01062ac415c82c5039a22c40098b0e85cf430409f41f1827e033c2b282e70aea00cc34f850103e21d3a2bcc65f11221b5a2bac2e702d915360c785e282db033c2b286f5178205b401a812714810b9e09f82e7082e1404067856500661a7c28ac1f1019e15944f84501882e1a7c0678565139a38dc2808f3521390b9e09f80cf0eba43040a68083058e0b9c28a827906a22ac40a087f28a2b033c3ae90c111e50b9e16388fb0dee09e430f414d8dea2904067413f929e033c2b2814d0a2a04fc77f8b20827f053409f80cf0aca2f0417380348283033c2b281408a2b0534067851522562f021e7c6450c8e1e620a6c94b029a1bd40678763027e15941e78185006a1bd406785651c862c3a1e7c0cf027e0534068803522060f4c1e7876300da2424067910308b6469428185d1162d0f3e0678565079e2f04173912a8a2b033c2b2837101a215ec35c852509f50f3e067875d12a10b4e12d819d156a0e0a09fc0cf0aca04fc0b6cbc104922c8209fc13f129d053637a80cf0aca05b209fc0cf0eba1d8c1e78951027e0b4c0a688f4827f1bd406788f704f20b1c09f87f31562020c520413f91ee0d4450687f9027d0b4e31c80cf0aca0b4c05b826b220504fe0678565027e23da1e7c94b019e1d8c4a680cf0ec61d744a8851504fe17441e745158ba2219a1e7c0cf0aca2c5c5db8503062a0f3a23cc5ed090d107648f88eb123622f4209c31d1da62f3438a440da21a2b5a1eecb311f950dae6378060869303443c24327920a322c462423386a208ca18cc35120b50b9e093812304d627ba130c0d5056107c620b86e9106e18cc525800703e1095e6998a8b064d09463ab8ded0ea508ce48988d51a82228a112c0c105e507d610781f28397096431e86b4835f18f412b86b4832b05a402a8df6819f01b405280ce82db228428040cf819e253a09fc279027d050650687f9027f0c7466f40d586a223ba067d12500da245a064c3190ef9029e12d81ae813b0934410406d832a029c03685650ec6) (ReplayFast.packedGroup 6 0x2ec63e4870e87431dec1d0877c947309fc18843778c5a117c318405386ee1bcc13f81ed0d320c2c124839f14720aac02982a6975b18b431984390835014e019827f137e1bbc262819313d616f402980230836312251cc27f0d321bcc0248c05137e00321bbc6f304fe2eb430b81ef05561bbc2de800d225a01241868a3906ee00d251cc6f3006228e41bc4bad8de60c2c1888b5102460e7c01a8a398afa130a453c8a7108d078651c81e0853f0ce414f8a809753110425a469d80e61a725d1cfbb0eca14fc71e4b9985be2e4a5cbc76715d12e563b38950851b0a342554b65916e3d925a8c3110616048c1bc4af98d42310a3edc55315f107f65a084b319ee43a2088cd5d1452353c17882ef022207f43ed8978969f07bc8394b4b8a0e1f245d541b3877e06ca5a2c3b107dd0c2601181e306720c225a0cf591fd12ce608d85a2943b178c2f0818f14392cd603b853909652cc60938756964f319c8ad49eb843a064a1b1c363116227ac48e4af18aa6244a573c6eb0549067e0cf82ae905f031427f46b3923a1434495446b952a2f34417436184f21acc35a846b17620d846e3897895af004c56b4a23942e295a4d2c44101fe1522362c3d10d89219e4058880820f0b7408342378e6208dc39a47db8fb61dec05e81da88e711cc28380de8df700d42b78ee68b3b15b404944fd90ce284429e833f0e4d124e2f88ac5077e1a0466b8e4d07ee167467d44438b6e1984201c7230bc2110453c42138e4e14f45e341819a8e22fa03dc11b1479019e5ab875108ca1d4a026c04d0886100a026c067067609fc86480150926060403d800715ce1d9c37986ef0f56084c063804d009228441538df71d761bfc2eb8545087a0fdc616421384fe0cec18883c9003e008c10985451d75110e221807b0de6060457387590ece09fc19d8af1008e275430b8379062200cc0268e66892701ec19d806f15e2063c5b984b2830301ec0048007014a2ce44d28e630302124c65d444380f6001c13f833b144601246018e0c80f701ec201cae70ece019c77e407b80f63aec2018a1100ee37dc2ef84b88807100c03d8ae71d761d942218b4d0cf9110e16d8986881b12bc259844312d1100e03d8ebb15ce1d943ac806704fe0cec33482130cee1a9c188839f127e28f42a7840312a501ee573875900ce09fc19d871b1672383c03d8b730a82083c0f182a5001a1bec59386ef179613f203dc40d02ae083c006807b01fa2cc415385b90df61bba03dc00d00f600941538e0d08821bfc7ef4ae786761c9c59a8ae7167314b40524b3586761c9439384450bb609fc0038b31178e00945e180491ea12cc600f80fd1c192b9e19d87250e4e11142ed827f1c1e084c5b98025081a03f40ab8e0c80cf09fc19d82e11c8a0a9415380a500e2019c58a820f004a2b9c39284450e4d2b9e13f833b05c20a9c0388e45014a019c58a82a502ae083c3ac8b27005e07cc4c3800d0b7a00940188765081e2b9a593c27f01ae1a641bc8afe962b09fc19d8fc317411236620848c8bb709fc19d87250e4e27a4508867701e644340c383c88593176c16446458c922eaa31bc9030c6e241a28ec51d0c8a1c3a29dc75d1c1614ec3924b118cc216dc64b4b0f82de32bc40d4269843209a2448c89110cd2c1e27684290e1d2bae16880e695bb14345824ad7890a17ec1fa489193322242432c86511022a52565c5371d2d09761ad82bb04e20972562c68110752ac629b8cfa954f007c0f38f68954b19947994aa39542094c852838495171c1438385f90ee12a0625a84410965264e51f80771aa91b1600982dd011e0234362800c86530b3412d817506b6211c1388ae3112a3f640cd88450fd61ea4194832b195a0a4c2d7899294df1bcc538465f85c2197c534c0751b39299e7b98c3c94bb1bac03b8e3894971104155910d095a1512517c5a10b4e03e409e42438d2603fc2de824294131a4c07f85bd0bce090e2208391048600924ffc3b9096e1a4c2f349f1896612d41e0854893df2c9c6048b19001a0ee40a68cf693c71bcc25784b3130619c47ae89cf8aee12fa4d3cb4315a9266e379865f14fe25ac72e89858882152218dc01f0a91032618d80c892ef27cc74c48f986220c2c0918de291db0d6c7b548b58066099a447c31d0e291fc62b684c28d8715ac2d046719306295c0188f5c8c8335d4775830c8af714dc5a84091908e0d6c040c9a7112901e643480910a9e28f4041807917ee140c259805500d225dc504808080f301e444340918122015425985030af502464348069108e22543f58081229a1b0a040c8690c8101a640089f3100a1fd44238cb31f05012e26284bf025223e2023c6f300d21c1c15c89f91d8e26143b3875911da011c02583bf0772260c04084b312de3d72040c39f01062dcc38f871b03162e542f1861b001a1bb404880810d32266a040c081127a22d447388fd026a2a743f88e46810344a453b889500f31fd44bb404b80d226142578b730e360202023c6f300d21c1c15c89f91d8e26143b3875900f212bc25a8cd11fea14fc5b980551a5e001c00480470096456451e86ef1e86153c2e0900510d226d449e88b511ce23f409a831718222a7203cc0691d8e1bcc4fc870703f626143ac82b90ece23b41d883bb00f2131451e83d30a9e19c42c089d5024a223c4c5cfbb235d223e4da89528ce3)))) (q (q (ReplayFast.packedGroup 6 0x1d86350866101da019c0b682830cb218d42f88861083a254455988d1111a1e34499894d099223a2350c66101da019c0b682831b16037432c86350d4217c4430894d121a24cc45d876111122234594878d05ee2adc12d8b5f0b222a8a45cc8dd190a38245c58a468ec338245d588d68d4316dc37886ef05061bc40b685b7050a3cfc64f838f07661a8437dcc43097d1a8607686630b6e00cc3508bf11382327c80f83911bc917663788b6c8acb423401a416d82da0b262f8837a82db1bc40768d8b0cc616dc5898bed13060ee4027800d03e2058c7a1816d0c65019e37d87610de2362c32c806719ae15ac5f342838bb22af42b2828283fb14e40fe42838bb21bc48288abd05020a0c0068d8b059201dc4b642c98bb21bc445c8feb00320b846c58071173e02d407b82c8917319840768861157a09fc32c863517f222bc20e8bf91172254412d8a67211d22e646688b894170d4450548cd919a230445f895f86a2282c44d48af92be24dc47b88af06a2282c4944abd8bb21bc43d546fb8de21d84604837106de1bea474cabd11d130360c3816698131d843788c590ea21a842b74bc3923e244447588a31416244a2ecc5b7178630246c586610cb22cd43b88ae90bb22fb231ec94d11e6249c46288ab1266096c31e4c098de6198407686590c6a414460448bb917622f2604c951142a2c568108916942b1c3c446878d129a23cc4f1ced3118903b607686651b16278c8918f951c2e33f24f1cd8b13c6385c50a49e381da199450a8f9519f6278c6004a15814a253a076ca150cca36ec0288d8b0cc219642b084fb01da1db42d24a15942a199433189691ad6029250ac6651b762852107c0fd16e614b4037820f16291286370870f0942171a28ac6f10a29294600c8a5114dd2fee6818bfa8fb7141c3ed4bfb910a38743154afd85862bf25f4c02f16a1039e161827101cd2f565e3833d133232325e3c7270a822f1a581c34317f5039e0ba80e695fb0cb41388b0294a30b8472e865f0b3e2bf2147ca51051d039e073832d17a92f460238b32934f029438384f500a21c144d385eb0ee12d9e33c860296233e5425784b320320eec4b44ab985be29fc03a8e5d0dd642845e882a88cf3029427a867916ce17f4045805109ea2b54499902d162212bc281870f11122ca44a9902d2252241455c894c96cf2d9c27a805116652d9e5b380a497470d6c196874896cf148c37985611d8e27e46304b338ee22ba2588c4f512a12c0668385cc95e30d6c4734a7992fa0cb48008b009413366c26144f589ea02924fbc93d18d6233a352c0fb04360a8c1a244f58d4a13d466849bb83f62532352c9c90a5a07ec257839d2032032c4dd80470d492726028895293770f045088fbc91c3272405241f386221a640f946779f6e2dcc33b8e3e91b71d9c27e4245848a069245dc4c9117522861a78c5890ff1a542b58b2090d70b3417347fb859a25fc196887f110d1ef628685008ecb134448247438e02375438247398afa1a6c590461f8d3e1a8401a45db91c22fa446d414d8d7a1bcc0fd85b70cc2053405285db14121d643b3861f0cc216dc66c8b1110d618aa30fc4bf098a04a4607858108ba18aa2edc6f303f6176c3ac861f0f5612fc262828319b9053633086f303f6321c3d587590e7212bc3268bed009a053239cc5b70772260c027800d02c6024c318862d005e36fa381c00b00121bcc1e884bf098a04a44dd46df8e721d644a946bd808e1bcc2f98ec71c0e3bf2061c0c3179641e4186440387fe3ed20fdc40303f6245a201c6bd114217dc482840311921b7c24e876503c11b7e201876514dd100e20188a10bf229e449387bd0eca237449f88c512a60d6c13883a70e0605d42ae88f30dbe28ac18b87fb0fce27dc17889890b5e02f43a14a9195e22442543c9270922245a0fdc1fb1142100c3b286f314de1c143de854f147a12fc05084b3096a14fc6b741fb8eca22842fb84031faa07ea513c4d71155012e25f84c5009604a47ae84b48f7b100c49f88a10bf217dc35e890511ba23144a98703144e23ca3a1c35b0de636bc29887050f020b943de8b328e073904381874294f31d9480980a493bb2a4429b8b671aa91c0e3b28ba315211b7e3f58a2a88071d942f5866b0dbe100c37487030e461c9407f8217004a110421e89dd037208fa201c66b0bd61d9420146df8cd617ac3b286df18122a1c53c4c098bd61d946e74ab784b61ab455b4be991a6356446a4be79efe008407c8f1e977b17b48594aad8a6e2ab231ec355158631ec69042139c76084c349863c94132ef45044be58de21d6466b42c98592362a5eec0711991123624684be97b7002c2dd8ffe978315a41eb47478be23fac37486eb0a9a1d1c1a18bc08ae31d9c31e8571068628425ecc72318fa1c925e7c5bb0321292e13386d893d3292c1a08343142227a2525c75d0ae127a65b78e0a93bf292c39445db8bb6198471d89e913be03fc0a645718e4a1c9c33b8b6e8a9b19dc2a6456f8ade15c25e1c6f316312f061708fdc941316dc33089e90e4603fc012821b141231c25dec6670e46270c2208b108e8f17c43a345718ae200d24bac9750d32058c8e04bb58bae12da5d2c94308be18b22a3c32d0c6a19646c5896112fa22343c68547069e2e9407886aa850f16dc4df87ab193e0a1c1dc800c97671c1c38285f70ee1) (q (ReplayFast.packedGroup 6 0x71c126816d0d5209a43ff862e82db40b40b68967058a299a0b6d129058a2b7a088c0a31ade0e3c29a843b17822cd451e8f0f0b45028e379820314e20b8457280a31cba25ac03a859f0b2a14d47b18d568147080c3798a710ece0b844a68515022205447188019014a05b447988ed12a62544144805d01460d2c0c3818f1d3a009420782e70d0618bc462831d03a24072173c95114ee22643c6831d1d4e3b4c173434b929a080c3798a710ece044471880a502da1454476895312a20a2402e834b05c216dc15285e71c66430c4b8838f233a3f5c2b486a886970c541a5818f196a0844861862f0d062c54753416d8de629c43b3894d0a2a02940b6828912a105b613f816c8513254c58a820586b644a41028a6a8223044410186f314e21d9c48b8905172a24fc05286f3129a0e9c58a88590b562c62088c51512a623cc379820314e21d9c13c8917014a25344828355172a0c74144893f124e2a8c58a83a70c9216c42d7888115f62c044f987f702210a2649f8b151de90a1e5e68ed284071bcc00482030ece1662101c9510012145446e894d0de6254c15d80dd03d7192449f40dd84e20d6c629897c80132534379815100121bcc7038515237e03742b08a970a46029206ec0dd050e254c226828880131bcc0a88019129a00243b386ff0146020c28a820312a6145446e86f312a246fc1ad81eb16b611342818cf7068d080e28a80a501b9028e2cd84c280131bcc0a880190a2a1c140518a4109861fc42628c2d0a9e15a466c8a5707ae00d400586f9001204ec0548597096a080c2f3899d04361cac06e444d92a2081631c894a8407284406e4009929a145405685a90a0603f406b80090a6e3d648df81df040a18d403388631b46080a102c5e7040a3e6c187895112a6412c1a788930406283422646f9891210fc011899c81471bcc38280a30df2153c7bf85a708aa3f5a37cc8dd0a2a1bcc0418705057209c44a986f9108d2af665383d6956f19246dc4aa3924e36f448b46bf9f7612e405486be94fb25444a68a7b8e16252c58a8b1691af029446a8e7111ad29e64218a0d0b8e1c3c1ce8c2694eb1d8c526c6f50ad6280c72d84be8d8b1bd462184091a7d04e616e8a6881630f441e980130d8a02c40598fa7027205fc53a8034942b0f445a246e78dce2c8a4fbc4411cc110ae1af842a92db25b454a49c19cd21c4a4b6c5030a6712cc2578671130614cc7eb45d98ebe42dc39c85d8925f25dc440474f8ec6268c2b7874e8c7f24fc31f894a921b14d4259483784f620da475c8eb0242001a475cfc90242035a474c03f1981234622083c4919b1da456548bb86b62baa452c55d1d41220e02a8d128f7b302c00647a38bd627923b0c3bf2036122c52685e900462f3a372c5b713dd1a063408cd68dc316e400646b5930612d2350cbc70f4638ea03cc6f303f6056c34b85f92002279403c44a582de1294631451d83162dba1aece8f0a3a1e541ae8dcd0e65129637086e50949199667485c90b8e05bc1d046239b1628722cec48908aa15a425f4547927e24144a889171d5e24ca280c75917a511b6642893285a70b0c16941f180a207c220ec28b1691078624e81e080db01b44b243cb859a14020c2c12503090f0e719862286132d9c03540cd85023032037c28506110036037800c818f031c006407f819a0032032c0650019013e027800c809301240064037806e0032004c00900fd035e00480d6800f001c06b4093800e024a1b9c8a3114a37d445942e7917e143445e42839c0a253a119c0730a7229ea02ec1fd00ce17cc3308ec700ba307c02e80670be63b1c77d80670be63b1c31a80ed050607f402e84690e061bcc4888913175622343c68233068e23aa02ec66112a20a0c03386f30be63b1c02e8703068e21a47ce8b9f12a60ae431a82e6868f3cfc3d542e791da2acc441405d80ce17cc0fe8f9d0cc22e7c4a982b91d8e1bcc14186630c6a16dc17385e502d2017446e83470f550176472891f020201741388c64868f09bc53c42e78de60f0c004838f1fae167426241fd80ce17cc14180ed1b16198c32c85b7011a1bcc763864d0772260c0fe8bd10a7212cc3388f5d0ada3f5a0fecb131b4a07c2046c5f306f5019e33080ed00ce0a0c3328d8b0cb218d404680dd04063e1c4768af102020b9c46782cd12fa151c4448b2903fa27da173c66100ce18d4141828986b6080e4a8895311ba07ae6a4832d01061d242a78a3c81bb253406e895103d6239c49788cf12420af43de41eb92a20bdc46e8271118a2c54173410186b6259a06ec35b12a5023632c86610506019c6c580dd0c6a03b4046810107663cfc0b6c5b71d35040614185b70be2327c2f281591d3503761df8681158a335c1728a7d0ee102364a8910920422852033c6a10de21d8432c82830e0e0b944a680670cc223744a88ab30c6a03b40b6886111a20ae420e89330b6e21a414781690bca22043fb888916523b0402a83470a86362c08080dd0d062acc31a80ed11a222343c684c911d20ecc445883d10d23b0402a86630b6e00cc20d86330dde07ac12081f105121d5c1f0808d0a9e02b409685930d620e1206ec86915660a3c31a8ec100aa253406e8609171a0f2c35a847108da080c3be879d0fc204041118153186a3c5c087897882031bc462188bb0eae0dcc6c7811d020122ee378869f1a7d) (ReplayFast.packedGroup 6 0x13d2249c04d0e8e15c4236c63d12a511ae2db861b0cc23fec2f08943077a0ecc0198e130445117e79f86ee87e310f41f84403896612bc03989871b810cbe03a87f0861302844c1416d8de63f5c262812902d90a7e241829e85b3076425942bd85860e1214fc5351979088e316863108be106a0ebcc2f0d5104060118445047d00ae015849d0202075c4a6802b093a0816052828883af0294496402b92a2075c1028953006e088c2498ac505c600ac1ad88df0da6231a015c94d12a600dc14f835b00561bf214fc49311b9088e4a68037123218e41ad8733112628344be8edf11ad08160b5891283af254c4a680370b0605ac052891f1222246431c87da8203254c08081d38a1a08144a6410192a6127401b84dd02021ccc4498a0d14f9067627a89271266254c01b85050aa612448258895112622643f5880d0f1a139c1ad8271057a2b8412d819d154237c463a840282d71dc434040ab8be20efc5cf80ab096904c600682a6810f12cc4fb84b4806f44a44a9803712a21bc40438eda806f252c01b816b02620b8c0e9416ba252254c37880871f4a2372098c8c5129a252c34386892252254c28a893300a20c243788683065a2a541e582cd110e2204446834f0fd6202c3c68e7d026604bc3d288c500a2249c1388af5192605ac3ab8403195e153c2734037806e44a44a6895300a218e428a893306121bcc4558131118a11ac46e8223111e075a111c94d2252254c28a893300a20c24455846b11ba1bcc446878d1da6075e58c88f2826322ac098912905be2e4c4d48904806f44a44a985151266021c01b8ec7115604c416f8b93143104c60438ec7115644a44a98051124e145414f8932806f2534894895300a2249c31c86870d12145449983090de6021c462825b02622b945cf88dd05720cb454a87fb079609c45338881111a24fc1ac828f11e6202c3c686d50b721e940b58171070a00dc657813303ad04c64a688c52252254c28a893300a20c24455813108d62372098c94d0c7244a44a9851500a20c24098841311e5074e37980870e0d04c6894894d12a61a0c4d788ab05b2096c31c851512660144379808702621d5c59184c3069e0e5c0498fcb0b82200c1118a0d187d04c64a6912912a6145449981350d120144184854f03a6222c446883d0f1a30941c28aa102620cba0e9c94d0c7244a44a9851500a20c2453d81d30e290c264998507124d074e2be8c430d0615943a286ed0eb225444d78051062a0cb4186861316aa237471381d31c190a7e46e894d0de6141c184829f162d0c2646f8a95053f0b3c445888d107a1e34341832d026a3fc41c2834f0d621d5c2a78592844709fc378870716260a7c0e941d78f36100c3e280bf09d9074e2cf84b50bae0aaa08bcca5158503263b387050a6e15ec6a986bf1961021e89480870be2241418486bd12a61a0c28087590aca23cc1a78515129a252c499846d118a032446e8a6f144d032612d831718f21fa4403860b1d7d021e4a983090d061d642b288f3127e021c4a68e6f14de23744a587ed1189021e4a983090d0614045ae8c4304461d642b288f3069e153c378851509ea19fc2fe870505ca3bf47e88635199a1c9c281894d1296249c49988ab118a1a1c09a825b1f96208c401880108e21fe440681d3019225e405d8087022d074e13c87e905e2075c4bd81d28cff0c244a985150c06011c234454782ea096c18b8fd8861324348948951129a241418485f30032254c02885150de224cc4a589270c72141c26b88b916ee22ac170867f14d10c26486894d061244a44a8890513522dac4a9893f124e22ac28a89330a8e141c42c839d096a25ac56449a992a6145426b8932921b25344a585f1205a254489485fd0d12254c49f88c500a2145449389330c8a221c444888d108a2ca43c68e7302e62314161825b16be2a8461d8133066239f2073c35b01cd22463b3889092031bcc7eb84c50ada329a431c8630d3213ec27f845d0069218e06889a886670ccc6968cd48fff34bc32047f18dc2063c54c84b5054e0ee471946e185521b84156426d80c600041364761877e17c41fb83f308aa1d82395c68b0ab6290a37cc31516151b8637689ff1c6512c65b983410961167e2dd86e0896315045b98a11031e12c415586ed1c66166e1dc85e689632dcc0c78541142212b425845978cee09fc2cb8b730a5a1c6c0c789df055612c62f384b10dc1165e13f8ebb142219d403b8a5d20ce2ed4377456f804619d477145658dea2c843a8836f18850d2e2b785648407134446a411181460444101834b0b2a14d429c8a3d1fae12a46b684b48697044405184af09660d2c1c783c500423b6489689828697028c25986f31fae13142b68f5c8407028c379834b1fae13142b682031eba2432226cea91db245621a5cae91ae2028c338811101461932088c6f302222ba487d870484071bcc7eb84c50ada05b67ae8ca7078a12d2088c0a30de604447eb84c50ada16547ae84b282231d9c37980a30a2a044438389f9057205b4281853504060d2c1d3c33900a50d2e28a87670de627e4816893f16d624044a982e7a39e09a653c889284071bcc47988ed12a6254413c8fcd140905b625786710965044605181111fe612d42578ad50a6a3d0c51e80831eb21d9c28a86ff0de6005c7af8031005e180c45583d70d4e062400588f3034e))) (q (ReplayFast.packedGroup 6 0x1f44139881b0052003c4a9406b813212745068323003a1c4c765842f1a622914145806b038206a416a8ce10642160c68541c180d608945068ecb0c920c8c3898d31176e1fe41a9406b85da28340c08ecb0c6a192419187130a06026424e8a4504e624ac4a2806b0d7e33fa04cca0d03020ccc00e86ad123a095c3ec87bf066a259404c83230e263b2c3fc8a4504e6003c14182950946016408d881b03820bc2199c099141a00743568ecb0c9234c41918bb70e261fe411283331242003c1a9c28301c6366411781471bd21f72141ca0d1d9619241918713085e34c45db87f904e61e0c3ce84e10f8a1f443f0881b02f608bc0228282866708945068ecb0c920c8c389842f1a622edc3fc8a4504e60cd412b879d0f7e1f643e8822f02360a4416a817b00020a0e0a391ac8237283419a83230e263b2c3fc82730946016440d80c1021e046a112ca0d064600743898ecb085e34c45db87f9148a09cc5b1829505ae03a43c1879d0f8a1ecc3f0826d0946016440d811b12a607061b383690f82089208dcc3514c207043e04099941a0c8c0c0801d0d5a1c4c765842f1a622edc3fc8a4504e613746fa85130d6624843c1879d0f321ecc3f0800f01322d8c14a82d704d9026650683230e26144c765842f0ff209cc3468646803b06043fc8a45141a0c8c139805102363b2c389842f0ae20b444f08291064208243c1879d0f8a1ecc3f0801d01322edc117803b066603046fa824f012a0a0a199c02706a6054e0a98c34813324a46fa891a803b291450686f10ae20b44191871306423b2c21789e10412007442987990b06127468580990666148432b4099941a0c8c3898a450de215c4168832104e63b2c21789e10412160c24e8d0b0f3a1f843e887830f660a443fc8bb704da08bc271881b013200a474586f6845f0c8c13982f11b3208bc0a9457186a215c2323c4e1103515c6506811b0e1606040288ecb12ba19244a2828b05da3fdc2db86350ff230d40e8862d0c621a7c4a182bb13610f3e48d864912290cce50683231d961c4c28983cf085e1fe419182730ae21a3440d411b8236052e0c0894e8237046c50683230e263b2c21786ad0ff2291413982d11536206c1488321066638ac0a587991c5a16cc30682f300761dfa2b8c5b50c8e15c208dca0d06461c4c765842f0de2160c02881810ff22914139811b0d660b4454d8291064208242518d0b0d1a1e6208dca0d06461c4c28186f10ec615ac50185a502363cec2594715922a143449246fd8b6e1a5431646f180a206045228a0d06461c2c13987130a06218462282c1197d15c63fc8ca10c1a15c2346c4e3195e051c6cc457198ba0bca290ca45064609cc1688a9b1c562c3a270c2091fda00a20c0c181148a2834191827312a6272428a90690e261c2c563886086e71dac2fc8ae88383009c060418189c214842e18181122e14840e085c3148a0a2c8ab41c189c20bb403c4181948a28341918273093a37bc3db8df5014a291450683230e16060449181c106e514865068a950e16148424e80a516291486506897d09c21ab413987f906aa347c54a842f14c2038c52282bb0f3a214432b89e1186a18343e8814702f606a400e88330037283454a87f906aa2984071897d085e09cc00d881b0b06138c29044e1941a2a543fc835514c2038c4be842f186a09cc68f8a45064615c401d879d0f321e543e887e10f621efc4a6897f09c22d8c16780631b7a128c06080270f82206a270c14702f62a54071835505160bb40d490dd0dfa31e40a98801004e1a344f980c109c21cda2b8c291052a0b340a3894d0f3a25fc2b846d398d20f1235fc055052a05a485685e90b6e3b52014c5c500511ac62898b048d17008c00f854a8d0f140c57b467f9f2a11247798d748c7b0ec475484b487e325ac25784b517da0054006802507a20fc2305ce9d220d0eb61c483ac8b2712cc25a8243078915c63e8817a8a031bb413789b287bf0f7c39140a78f321e4c053442581fe03ec4178419220d088e00585bf04450ebe10d8c9a827f16dc856813f0de60144377815901a632dc25a877101161c02144d09d09fe336c4314205840a1dc45378efc840b019c4a980a5122e08144a682890e62224c5068951075e24fa144c9170d0a25445439021124e24fc3248289075d08164a68067122e254c052858307b2254481088c5124e24fc2ae855b0c920ebc44388891102209c594880b15a62d7c34687a112f2207c23a83a9084a3ea45438204875f1924810870e85132ec4440880b046f13a4324870f110227cc44388270e621cd411b868b021e25e440b8205084e0e8c202420590b212ac01d8ce880cf019c015857083a717c402e85b7075d019e052895300ce06744a8828903a62544102892885132544144891a80cf16dc03385f10bc617840c781870b260ef401283b3207e140419c80c715fd1406015819d0b6e019c2f885e10b260054280862d08c611641fa4593814a250c87f450191e607444a8894d063a4074462402b833a17c401585b70a02019c05285e30bc20ef41d98be304463fec7098033128515ee1f080ac8a03067401585b70be2019c05283af8bc6178441583bd0766088a0cec5f1075e0294249850111ba23144a68917033a252a2b8c2e516fd14062db861b0cc220ac2f08ba50c61124e2f88b96875f17c40268493075e) (q (ReplayFast.packedGroup 6 0xd6c17a894d06b61ccc1138907115a134448c422786b622543fa853104e222643c687eb1be2225c594884513e6224c1d28915114620e423f89d71b920ffc1fe832b044d0e961388ca1092231d440d85ad0b6a22a44818085074a263a17ac8df0f16176a0eac51512a623cc62e82f50c1e075427784ed0aba156c287879685eb145447988ed05e90e9628583a508de0ff421844fd8b321d9c379851503f6369c538895309fa46c22ccc7670de607ec2cc425792a21d9c3798e070be217f439f8a7111ba14543b386f30e0a0ae412b895303f60c7c47988910e8d1cfe39f89508e8f24fc462894d11ba252c1388175163e1e9c4248a870fde26b46aa473f8a2a1d9c37987051c0e17f42f8895303f60b94026821311da24fc462894d1072252a03fc07f06190ade8968a3c82cf19ec336402984fe1bcc2dd8187137a00a45d3875681eb106c31740c180a226bc13f80f50182002c2df81ef132e27345d6862d048a102c15b906102cd030606080428e6f01441b781ed1c3e18bc21b85488ae315c404385bd0b7e07622b8c73717f615c430f47378a2a01445f784af004610dc793862b233a1a7c6218035011e28f238ac6f30da91bc62dc873e8dc316e41c885e085030a0474140298b6e00a2077c27f07920a9c18580ef00920dc406b413f80b2017c4c740ed81da04fa00ec52d1a52032c6be801d10c51afe7a183d708c618aa35cc3d517211ace4a4895b1c522582346cea30ded036e29f8b730a5a3eec06d86c88cdb0efc0b08b24844714fc5b9852d03ca088a32bce29126d048600982dd0242397209cc6f7136e1732090cbdd027102ce08c81210165014e18a831d00a623ca323c6f315e518361ca860c8c4712c467d460d87aa43fa2f2ccbd027a3a1c3b645c593262ab22c3cc17196631b22b8c96f1305153618e87e8865f0b8419745218de629c404c878689c736ac2c04493808e07ec249876101560052136c5f504d913862fa8cfb04db0604508826c872f0e5c50a81c517fd128e03a8b730e3e11aa204c57d0811127e019869b14950c6e011831a890f16dc311446b85ba400a224c71b177e261a212cf21220d0fbe8a4906e815702ac3b0436d80ea0b740c686e0847f08fc5c788b5090d0cce1e0833283770efc222843d03763402056ce9d0159057603b859f02ba00921b4c6a50bcd0d9e2f68d0086a704a4544434b8016064a1a4c5bf0c610cd62dc85bb1f4d0cce33685e886470ce434c426b9aee09ac7eb412b825603440178d7709f609ac29589cf20f21ae2095c12b06da10642de849f1f2a079c7cd821f1b550c8605084b485e718fc387412b864203440958a1f03ce13ec0288f3f1aea2fa434982f30dd218b4341852d062a0d3c28189511d4e254a179c0d102563cfc50f8b711ae904ae1908f3f025604a422482f3093d0c8679f8031069204ac22480d1203212ba179c0d1061a35d420886ab084a009216bc32b0b0d08de11b893e81cf039c49f42d59eb22d3401240e791ba23140738950858343bc4a942958bf60fba0ffc63308ba2eb2057c8eb0989010e7d38e9d015d00b63fc82791302305c1b28c6d1b66044c22887bb005a010c02087e110362e2417a81ff19e508de28684910c922ec4387888113e6202c5678236813338cc03a8098808b15a402242838ea22c8483a8c4284db34040c58b7284af1d9c47041618b760582117c40f004908967a1886e841308244bf871484133c0438742018c9224c20e0c8dd145a24120c0c3bf17d9055625884b707820ee46c1901682a71d8c3a789a30d360d2a0a5c59f096d046e2cf85e4821f17d47c040e99fca01cc5a040e380ea3b3c0c48fe4818316f458c409b8c36026c2a686610bc23fec235843521862dcc42a409ba15e055204cc3b1096901ae00684b2807f00947ac8a36805301742f1402785c601d46c38e5d157212d434e8984803b106479f401b803a254c5068ecb06461c4c217803f041200a43fc827306aa30d4530814701c61e743c1879510a220c4035881b09c6320c01381a9003501ae10485c50c1a195a022c56d0069009e01f8a0d1d9608241918713085e1e743f087990f9e1e0c3e287f904e605ec55581db008a0304013810f02a5015e7e484c6807f29141398323052a2d8c01487f9141a3b2c389842f01d2015c2e1803f00d61e0c71687c50f66052c16b881b0c1a0bbc179810f00760264060406b948a0c8c5b182c1141a060413987f91a3e00741b28964807f29141398323052a283438980e90a063b2c02a8b6303021fe4251803f0136080468f82f3021e138c06087c30f6201aa04dc03f094603a4281842f00aa1e0c3d9806b80c60b5c67f4057948a09cc1918295141a1c4c0748b6300ae128c01f806b0136018a035ca0d06461c4c765842f003a1fe413987ad0f661efc3c18c950402347c4a482f306d2138c0604057948a09cc1918295141a1c4c0748ecb085e2d8c0c0881b00d60b5c02b89451b5240ba035c273141a3b2c31f8609148a0c8c14a806b127d02666fa806280d72834191871301d23b2c21787f904e6325463187830f3a1f143d987e104da076c286811a80531fe45228a0d064609cc7658713176e34c42178099093a01ac289802916c60a543c1879d0f661f8404d826c805301ac3fc8a0d064600743568bb71a621c4c765842f0a261e743f0822f09c6) (ReplayFast.packedGroup 6 0xc401480a300b202ea029c039056100c601486f30f461bcc014805b0ed629c402c805301be01ec04980310ada39ec7eb40df898a130c2b48e7a80f7016c01485150ed6014c376849d014a249c3798a7100b21c2c081807b006600bc73d8f5d097e0aac2a783151bea2884440407b8ed601ec23e80de82071dac3798a71073e1b740d1870513ca1bb40528515053a185c0c98311003e08543458375197a1b0423e824b01bf39ec01a89011e51014e06f805900b600a43b586f30dba29c409f848308fa00d40818053108a05c40bb83a716d61de449f4177805214544a9849d014a249c3b5813f0906037c23e803502061bcc0b88e71141a1c1415c88f311da345a0b8c05b0052127405289270a1a1bcc3b58a710dba0164385863f074e24140b88893141a134444f4171805214544768953145229dc479805b00521dac37986dd02e208ac118854d118905c631f86090d5a1002029c05b0052127405289270a1a1bcc3b58a710dba221c6fa805305e504fe06f805b00521dac3798a7100f704fc2b6807b0b4d04fe01a8569145d037e017803300b600a4379876b14e2016406f854f1fae2af426140df805214544a98847093a0294493850d00b61bcc58c81d511e502ee3b288aa80b700a437980bb0ed61d0c01480bb0ed6016c385851512a61c2407340bb91ba016c24e894d014a1274014851512a61bcc1048061941a02ea02dc0290a2a254c3798575124e14343d1894d00b6018444080c193e6473a02dc05900521bcc3d180a3200215d4493850d0a2a254c02d8bf710d223b46294061962e250202dc6f30f4614542db805d08be18344804059893a072c38580290a2a016437987a3093a016c033894d1c2a1434381806117ee2c5c1a3894080c31bcc01485150e16127402c87a300ce016c70a88dd110e1fac455832d0975016e3798a2d04090166385849d0052016405289270a1a016c46e8a95065a221c3f58060817709c41ad8f0880c322dc4c6405f834606941228247132d016e385849d0052016428a80e712a5016628a86f3145a3df4102402980be25344998f6500b21bcc51689330a2e00a4389888d0f1a016c7f58bf9115604d473e405b926600a402c80610de628b428b8713111a1e344448b290b1a162c02d8a3b057a230a02dc649141d00a602c80610a9e426c3798a2d1266016c028892700be1c2c18a831d11e63d6c01480bb0c8a19244448b29099a162c54980c1184502ee02d805900be018418e88f3062a153c84d86f31eb624fc014c6f3145a3fac37885f1002a12341e9803500523ca451e406192661334455805900c224cc02f805b00a2249c379870b0176037c322864911122ca47b28e1501822b4c46240c185c21bcc34180c1006d037e49f80bb80b22b9449984c918ed018649980590516016c02889270a2e23cc26484cd01761924328864f1b7a12444438881104e202c27384e91a6e02f43c187990f66203c03083ad095502ee02c8933099a23cc28b849d0de602ec40c8a2d0826226a05dc05b00a2249c47984911266145c24e8c3f1102202c27480bb017a34dc4448b29110e209c5a584cd09920164145817701be04fc0b881d39c421aea06fc51702ee109c23884ab01be1aec030822b194505de225844f01bd04fe02c82e1027e24120b8c9330b22016c028892709222d2c225847111e6145c24e8c3f1102202c27480bb017a34dc0b88795187620546d4885907121014344884a82e3016c0288933093a30fc446878d064a38841a88380827f1bcc41d893e80bf016c02c875f14de078202cc8dd00b2016c0288927092224cc28b86f304e22a5419682bb07d2375c4438889111a0a3c02f88ab0f522ca43c681690b563b5c0a8894d118a39f41e5825b02e204bc1ab8c3b1eca17c40e985e3006e1ada02cc93300b6014449388dd040624fc28b894d04e219142648649065a1fec15d83e91bae089c443888b120a0a3c462805500be016445585b10b5e21143fa883d02ee3c94332813f025a084c669422780b6014449384911266145c78886491299084e3dc85510aaa25e404482b28407237402d8051124e12444998517042609c410142138ebe014449386f30b562dac4e386950a9e310c2b282830ea2090455986350c661c5c1fc87c88407016c0288927092224cc28b886481c300ec07080be80b7016c58e41d59f9a224a02dc93300b607542fb8953093a029449385531df62b944238893141a37d419688dc83ab254c24e80a5124e154c03382371299016e499805b0de638544998b9919d9016e4a9849d00b6249c28b892f1529074e02881d28397029449341af9d523872064c95104ae13f406482f5044e32c448284fd035e080c44e41af8ece1bcc382851512a60ae447981fb0ece084c01b8981112a225c5948893101a1fe41aa827915c20b7c27a892709fa0e943d4814f039622b4451889b19421d340d7863b03a9072e3b38213129614544a982b911e607ec3b38213006e260444a87f51576021427a8927112609e465083a50f5216d43bd8897165220343fc8361039618ec0ea8916874b13d454342f58192254412b84fd196223cc48b84fd062e09cc17a87b711550bd63b386f30e0a0ae428a895304e60d54632422793762542064c95104ae13f428a89530ece07ec379804d112221b447088db019200dc31a89272002))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc07a8127888a10dc31740f5803a12cc70f86f3004a03d422f8f69132a221425a40f5803a009460186ed178a12cc043c3890a910076379801d06060c140918c05010e427402480c7025612cc09382f9130e14fc81f80f4824f007418280870de60c0c6028049024604ac25980c7213a049c81f85150a92102c7c4862e824f007418286f306063014043909d0092031c091812b12a20bec4de8953017618bc31a8f89004a0874155838911ba32445d140bb8836250c21b84b6811b1f6c499401d803a021e37989be803b023400e86f3010e30142de830113aa04ac3198391072a10542578bed096a3f5c262844d137a16042ca80a11b19021e79f86f308be021c314831101762f547dd871f086a12ba05dcf3f0de6117c04386290622023400e80bb0fbe0dbc6218f431645021e379845f068e049c1b8836f006a0de43a282b70812021a1bcc12706f2159217cc75917a9049e1bc86f308be3cfc81f80bb200a2dcc1d38035024e3f6c87489871a520be431743a784821a644cc862e817740fc3798f3f011a00741c483a713aa02ea1d3cf3f03b20b64883831b024e0d3442d4389874a25421bcc9d502550236379827f180a26fc58c8b1b0f7a441c093808d02560de40f382f91c190de651c862f1f120ce2095c61f1bc502363148a39067210dc21a84b6803b01440958379003a090451c833908223d5a00ec6f3137e00744a8812b00a20de46f1838909fe106416c808d074b016446e408d8de626fc00e8051011a14ca1c4c0510de626fc00e85231f2a3cd44ba8693189213c451e84bf1d3a3364046c08d05ca2eca1a6c0ff0699089e2df8226870b0ce4310438197561c4419688d886bf00a40648933099a22ac4a881fb129a1bcc49f8f651a1e3854462412f825e0d7c1bf437b8b3e05521bac87113e6254c1b0d1a9140d0d5e5b9816285130a2425943499ab62d42195c2d11b690c9e195829082ab12dc0aa83c10bbe2152192c65914c5024e32c85b70c5a2c943158f232021014e2df8eb6807b00f4029402d81263a7a000ca2904f200b400087ba81570c742c2873501563c6217fc59f0bae21020a5c4b10782052a17ac07521410b562dc859a859b1ca452f81e716e50af63a889c3133d07c634a875b0cb62b040f887511f760cfc37489c3185509de13b877e85672e6c74e40578b7e16f4314845d08b6015c51c42b199221cd206dc54101b5098e0f38b6e822b098c08a42a18c7e36e214ec485145d05d612d8cc302ea0f6c5af41639d62058a06fc5f501bd0a3e758806a813b21ec3c68871131221cc3fc835101390a2620181d8813b09e418e8721187a0bbc0cc809c84f7194c3be42638f061f2a12ec53500460b5425784350691095e509806a848f1d8c0f042459bce1e920a2c14504f60aba11bc953046301444934227850a146a10acd2f075e0c420d9c5bb036504a60948b3882c712bc25983bb22d100765ea852d003a3cfc144404f96261bd43ab862d060218b43158b7b02c633641dc804f098d072e28881ca84271bcc28187bd0965046e37987070c9a12d4150811a8413005437985f110760efc1f982e507a24024102c59f1a25080e38580c903f6188c3b0401d8a5a007438e82fe83fb115c78941f186e20dbc01a869b0cb607f44dc845d03e218ba0fec65b0dd218b40f8c2f90e49078637a873913b1075645f8051119d072e4168887160d04261be81090709069609b838483470cd4803419b92661bcc7f5832f080d02ae44c878d0b1d029e48b802912a21d6404a807d127e25343798a6f1cde1c1446e88c51db60ae430183d9014e201442f80ab0d06191c2b28ff88157096c46e8917005225443ac851500a2343c4a58ad30c6a1c945ec8315159a0df42b28af91141029e46e8271118a24fc0ba88450faa1fac6568c9318ea029a03ec515126601f448b802912a22f947b2407d8a2a24cc05588ab00fa1d643408a18815702ac3798151118a0cbc46e894d0a2a24cc5f287590cee321c4798037062e2b6419340ab865e23743798151118a0b344a685151266014449389510a0e2a541968887111222343f58b290f1a39f42c880ab120a291c6458635006e16dc0308501162502ae28a832f0de60544055407d8a2a24cc02889510052245c26b890518ee2e7c67d83bf06f6344c7a48bed063615242dd859f00fa06ec0c8c1911a01062e49f86f30e0a369c17088c515fa23720bbc5ed077e121409f83f7031600520b8c50715ed04fe7ac8cfa82073eec5dc851d0c35024e438898913e621cc770819b005901ee3ff84b300f612d203cc95300b20cb401486f3012601e4081854f098614cc041850316b5040e0148059065a254c04989db112628344b64093814a228c5488ed080f31c2c02c86f30bfa1c043b88953065a0a2c03c808d12a61c2c37985fd0e021dc403c87031e7e024c1a7903f13aa02ec58887e30a9e1d2431a863f01bf062c68040bb806a16042618f5d073e12cc25a89a50d3102363818f3f0de617f43808771011a26fc0498f4b207e275401a8fa304c607b405d85fd0de63e4466681c90db20f941f59159096902ee89f869909c63f2426140938ffe12cc25a867f00f711042a480f3135501861e083b9077e014437981fd0b6e1bbc35f81f080b314544a980310de601642818061152901664a98c7304b900c648b802980b2) (ReplayFast.packedGroup 6 0xac0208933001200ac023804100f6007433c892712a200dc02c863f0de6016c70a894d08e6234c13f802680b700ac023895100f6002400e8679124e016431f8bab11ba22343c68889109e2ca4004802b008e010403d801d0cf2249c4a8805b006e18fc5b586f304fe28b435380bf1912185445581d1058a04d4040831506fe0d3c046c313030a389a040c2df003a3494077405b803a00dc4a8863f00b501ee004802b003a011c4a8863f0de6056c34b85d92002037202cc02b008e254402c815b0bb201e202dc08d12a50166004801d0cf2249c01b802b008e2544138828b008218fc5b586f307020aec196888901ba21f4594884f00aa2a0425a84b30a9203e402c80bf078a3b1c6d382e3071e02d464484bf0df606dc0e186150e821d144104059801200ac02080470de6102470a83b1137a3cfc03d4041808e2544379837302220f6402c81c08057245c0528927003a00245b586f3092200a44a880c903f6013401b802b11be24d44aa8271099a206c456885d1c2a32242648636805700a44a8801d03f600dc026800906be2372004c009005600c601880c880570104015800908d1010600480410d7a04ba020cb7f00560024172804d025d00ae02d800900560204379812712a201041db8f3f0daa1bbc74e8c2c80b7002437981511fd606444a8805b122d00ae37981510a2a1e8c01580a281030204010816300832f8c00481fb014a249c17689171266237428280a712a6154c020419183f605b65f2819c810302040b1c009025f00c44a841278052002448b40818de6054400481fb0daa02042dc8e9d185a2f94015408194220134052899d0ade0cf42a28728801300743798127001616e41dc8cf717da12d402a812f065e054464f85f10bd60064004816309ea19dc50887590dfe179c4a98081016627540da4081803a237400580d70f3e06d4041834f010229b20b1c32f0a062abc4a8412f824e0ee425a8bed0b721bcc58c8ea8824f1bcc36a812681bb254c37980dd11b9049e0938f3f003a04bc89684b302c6007c07f81f282c704bc8968a81004a3584097912d150200940b184b51d3a3cfc379816d21d61bcc5ac416d808e25441d289f082c704bc74e912d1a26005c25984b51502049c79f801d0de62d0c4d3867f04d61bbc1c98f4b047a175c0e482e4825f049c79f801d0de628f4262910708c2003487481d907ae1a0456283bf0be2124c7f9812f00a22c440b582090cde037a097ccfb063615240dd82f90321049e38a80491f92344c35a411584e2317a05fca81096a0f141c7816c803b02fc00e80c8817f02fc4a8801d8052007448b410d874225e2070c8d50576119c16b803d17d6018c044c7af0111033e0678359138102fe00e810d017e0384052804d12a60bb446e8041924e2a1c020410d8eb215944e88af918b10386379854f01c2058c4a940e1803a029464840bf824e013400e80a5124e140c39483df062a3eec3ac842312a60d6c158835b112a22643f587f50f1a02fc48988d90ba612ec2878271057637c408a837e817f22643c688950fea1fac1ad85090a0a23542338271057637c44eb8291025e1df43dc8c14808309c415d88470122229c57188951126053c3f5880d09d2139c020810d07161dfc3e180e1064e02fa0b1cb5d0eb227443a94127930e058c1ef80f3133207ec093861d061e09244e882250d51049e0b1856503f6007433080a5009a049a112c46508c63f5a0b1c661003a1d6402681fb014a049e4938953191e245c4a689270922237449f89331dfa0ca45b288c481eb12cc25a83b50a91021e23284590b45007607a801d0de626fc0b18087024e031c121412797da007c01086f30b7a0ec41dc8391071e05b48ce84c5097e385c0398fe50df6023c2328580810f058c37989bf01ea007404380251502049c11282439e7e189422f42258de626fc0b18087004a2a0409380f5180a16f41da840f04fe12bc35c899d233a3d5c7548b731eb200d40478a3d15f2254c17d8c0e824f012460285bd081e0c1a043c1630de626fc00e81e7010e12bc25982250dda3cfc1c88f9a810f1bcc00e8163015e0cf40f38023010e35d43768f3f1f36264412183950a92131425f89010642165438240878de600740b180af067a0cdc0f38023137e0bf40938086815f079c185830f0dda3cfc7cd8991072a02ba0b1c6f301ea007430c82f90c3a333458c845f061e058c01289871792362c4a883030a062b4437983b1071e044425f84f306350c0e37984af09660ec41c78d2f0222131425f80a115f242020b1c01f1c3e103207ac6f301ea079c0f681630dda09fc79f82d905f200945f683b107720e3c37d816d12a601cc2598b7317f60bee0ad80e685f311145a642d98c5625c42078bed00490ade2578bef088a10dc31541638de600744cb80f503ce301415b82d902c614ca15bc01d056e0c3407a81e701fe009422084b501ea1bcc00e81e716e60adc60287bd0c810ade07a86f3003a265c60281e7018e01240128ba90de600744cb8c05009212ca07ac01d132e1bcc07a81270dda420c79f4127980a427418940f5803a265c37980f5024e089660280490625049e09386ed1e7e18cc1c884ae824f03d400e86f31c3e049c01282b7043e261c5e48d8b06160c3c37688eb044a131215bc99714be18b419c8fbb0dda16f4024864081eb)) (q (ReplayFast.packedGroup 6 0xd4424e8029004e21a4379804712a2006c4018a051a320b5c4a98051124e141c4f683e9110e220402a87eb0fee2a0425a8a61078a02f41c38c5f127d00a6013800910d200ac479802906a20bdc0188d15129a237449f8547118900c6013802900620024479835100a2249c01580590eb2254446e8507129a0f2c4624029801223cc0188051124e1cb4013886900b21b7c4a880291566141c4f68887111a1fac3fa878d00820d4446a82bb0522033c070404180b20024018872d0dbe009c4a88ab300a2249c4f6888d0f1a221c3fa87eb0bfa21a447986f317263b1c15c8f0513c20a440b483511c4a391c61e80550332020c12684b50eaa1312018c027006200244798ce1008200ac01885fd17a101060048031004e23cc67088b7001200c4013895300b202944938553136900de01388dd005600c400488f320b6201440187eb003625440238015009a1d84515402b801207ec4a8802700b200ac4a9803702b621a4800806900f23c1201bc0310056009c004906280573f4c5b085f90081009e01b80270056148403e402b8de600dc01382e1107629c40158b6b00b2002447980a5124e245c014849112a21d644a9855318ad009e482802716ee0162013c03705c200c4379865f0e0e01d453f8019037e029c01382ad1c661a7407a403780f62e6401b805b03f60824052808080b7005401b805b040605b202dc05b00a2018202dc03102d6019a01bc02b00b20024479893f11560d441628b99118a00dc0fd89510c7e34745058236806f252c01b894d07ba173a015c02b122e016c77c8058810325440498029109900ae01586f3145a016c00488f305922fe4046808b04f207ec040895112a623b45028a0d180a084c50d408b8de6016c015808b011b38cc84d83d106a61312045c02b0de6302c1478031180a1ef425a80a3016a0c6c4ac80510116023205ac0091eee3832051c00900b61bcc0158a2d00621a84296875908d900ae02d86f3005607ec023814d1816180c05f87070532003203dca2500b100ae015800900b600c452d8ae905be010430180ed00c3028c493402b806200ac3b8806100f60102030c2df0081016e01880090de60b8402d80610cbe1c1c03a832f0e0a1d6403e8019037e0ab45fa859280fb01d417086f30e0e00c432f800901320fb46c382a91ef212e2030c05b00c204ba02dc05b065e245c02c86f300b63fac7b2405b80b21bcc02d8e1500fa101c053c6f31b4e128c72e407d8de60b840188a8a80b70024479895300620b8402c8ae514de01f43b888ed0c06016c13c80a5124e154c42388930ff220340538987122e141424884e718ae0fe42d590ff0c5618c4232909b03a2185c55482ee814f007c0388b028147254402c850717f200c400488f3115e257c1438a1a812725440148031001223cc1a88bc2811b00c459940819fa6010203ec0310de607ec5d9804080f700c43798047151501be402889501ca0e0c51488a5156901863ac8a6e80b714845284059806224ca026c905006201044a688c5126600244798351009a254c03e860300b220143f5915715ca289a02cc25b001223cc63c8d2111ba2b94455404d918a0b0c00488f306a201044a6825b006224cc0268d2b1a422374455819b0c062b92026c00911e609e40344041803200c400488f303f6254401480410bd624cc48b88c5173e3b5c15c8953009a09e4281806910d63c0c46e899b115501060fd89510052245c0fd8019006201044cd89c480832374018800911e6010452d875f19c1010600488f303f6254400d88930fe60ae4172804d0b0e140c4a9875f031500c601886f300b21dac38282b90081016602d80590de628b4828811080b7016c02ec2c31189016e4a6800911e609e4064851512a601a44f14059874a0322020c76b14b61bcc7be800911e6032428a895304f20d94502804d141a140c0048f2a8057145402880090de600ac020804700b214cc18d805b017e3c9c07e84ad0a92193421b8c0b0f7a16f47a9405b8be6018408d4059808e1bcc0a88570809b12cc25783090a65010600486f3008216dc02e806116262fb425a85e702b227bc52480d2808300ac37986031db61c1c2b880bf05ca0a643de402b8a2a1bcc4e3875f0d2a3ba404987511886090411e85d51a362fb45e4401d82ae07d2004c009127e00ac00e80410bb2254c02c88c50586252c347869106b607ec00480e712a2013431f8b6b0de629e43f98803112628146d78255108e09f42a78a3d1fae020c15a805b134222243878503096612bc72e80770ce23d7c1cf83bb051e2754037802480b717242e381ab070603946fe810c80b301040fd8951009a0074004863f0bb2254c5b5835b04d21cca026c04103f604ba020c059003a00dc015804112a201344a6894b045a237202cc009127d010602c8009126624fc00e800916d60104015863f14f2217402d8051124e1c2c02c80370de6141c5d58887108a171c1ce84af096a0c6c02a83e900f610244de88ff00a209fc58983f102ca023203dc63f0d46322202dc01d001218fc0208b6b12a60b9c49f4059808200740048b6b0a2a03244a9893f0c7e0b9a020c03100561bcc02c89170052254402682e512661c143ac804080b304bc4a6801d006e00ac004804d097a24cc0538041814a249c2488009009a00745b5895311ba154c453402b8012) (q (ReplayFast.packedGroup 6 0x7d488680f3030e00aa11fc2a70556063405a41e98b762dd20e0c5ef031a298c17f85e8823f0f0483385dd031e08fa066c07516260bfc25a40c7961a1bc437a82310e8a310c2be81c1018e07a406640c7953e3e9c6019107018e009477b8a08808739545ef80430482008408f42418566130a11bc6f51f0a2c6200eca390d3200720cec02f003a2fa20b2c19d02ca00d2092c12501b108ce259822d846608b42574233837a41dc0df422d99762da48dd81ba844b01ec0048e92808f1bb479f83d1008d084e40687f91a6e02e436841778dea102408d89bf137a3eec1ab86690599059e6ec8aba827f04fc1198166827f05dc09f866f06cd08362f085e70bea20aa104c4911b2a37d2101c13b0316168a0ffc5bd05b107f6011855e83f7007c33941f589ba15220f8c4dd0a95001e26e800681af137406b41d189ba150a0e6c4dd083d070e26e841a8383137421040d989ba03620dfc4ff124d06f627c8926837713ec49341b9a13a249a0dbc52b124d06d62978926836313dc49340c5818a249a065c0cb124d03460688926835714b4493419d8aee249a0cdc567124d06662b1892683231584493418b8a52249a0c2c527124d05fe292892682db148c493416b882e249a0b2c573124d058e20c892682b7104449340b185ba02c2046c09901190566010829e82af167424741558ed227720a8c47700bd05362588154820310f408041358676165a097c0230725026e2db809a824f415403f411b8a7e28da06dc28501b503362dd80cc82231564041410d9abe024a07fcbf300bd03d667788d881df2394168807e80573a74015400980121b1a076c0092345039e00485e481c300241b1406d801201b206ec00904a1033e00490a2819300247d640bf80123ce205dc00915dd02d600482ea814f00243b640a58012232a051c009127102760048772812700244ab408b80120ba2041c00912b90206004876e80ff00244b1407d80121dd203dc00911c501a6004860680c300242ff405f8012251202dc0090c0101460048604809f05fc8b9404d801a020a020c00900be016c027869500fa01fc020807b01023002020c07f0d2a017c03e81e100ce016c0278041009a16f463486b880830144430827f135e1bd44de80350eae37842a780b700c2010459e882c809b15f402684551645013634a804f00be01f403f806900a2016c2a1857d00a61bd402686db09860f4c22d912d078e111c19c827f20ce0a9c0de81b90db1020e03588d1096902064d7805308120a3c39b803480ff0024033805b009e1b1c4a88a7300a2249c506893314ca237203ec04f00b6019c0288927167621cc506807880f701a402f804f009a3974090896b08821b4a03cc93312a2141c795406180a2249c621806103da378418a862f016e1c4c1fc886709d501a600486f500be016c027804d0d2a01444938069006600bc82380790eae153c03d81ed14be18b431783150dda16f41fc841b1bc2008c3ef80b70092064c05d900710c20ae4275882d0f8e1e2444586f70e26258a03dc69500f201a402d804f00a2249c004895100f6311428382c70dee0274477407b80ce2cbc4794079801201a4019805f0d2a00bc82386f5009e01441b79075217e16f44a1841b086e10cc7f78745098612bc74e8b2680d31bd434a8c430eae01940348b71006901a6004805f009a1a541e9845b08aa181431786d9041a127a032cc431645017e004805f0c6a016c027894f00a2249c4a885d11b722eac477405f9792013c34a8067135e078436686cb00ca26f401a805f132e07b437685bd018e0c4a032c0090dea15f479884bf0986300466c83d5139a3a7202fc695135e1bd402d804f00a226f401a875703da092c0ff863300be0e541c8829500c9019e004894e80c3310c3a28bae80b7196c560875b1d2e016c32d81f10d2a014407f8345042e08440fe8f690b7a2a147cb405b8cb61d6c0f886951c221c9471d8d83057a10dc7a740298052397202cc009058e0732026c04d009f1d8c43f404d80b616dc34a86590c56013402886f505061d6c027806100b200cc4a18065856e2caa02cc6950cb201342db862b00b21bd40288c430eae01944a18c0680cb1bd434a87570cb201342db862b16ae016637a89af00a607b401a8c4300b1013e34a85b70dea01340328757009e0c04589404f8dea1a540328757206619642db862b009a384c2f185e70bda013c86140658cb21a542db862b00a215f44a189c50bda2df202dc0090b6e1a5432c862b00a224e402d88b10dea0a0c3ad813512c6311403280670db217b460040678012196434a85b70dea0a0c3ad8963009a08e41068c4304ce1d5c192834f11c606c416789c080cb014421984530d9e019202dc5b70d2a1964315804d00b601862f6805100c210cc22980658dc2106a030c6d904720834133801307ea0fdc1e9894280b7002449c85b70d2a1964315805112163c8c02d84c9123a0adc414845b0db5016e02686590d2a1d6c8084059882a116c74e84c6809b196437e404787620e6a020c051124e247c4308588806f0e7475540319e7e01fa015c065220d00a64b5844105ea3b3c7d783391ef1009e02a807314221ca425681610e31006e258872680130024014840700b1002600488f306a200a4379801b009a054401b401b804e2374014804d00b20aec00488f3062e) (ReplayFast.packedGroup 6 0x12d41d884090d8a070c8cc4021801a006404c800500ea0aac350801b0a6e06ac5b985410a7e02740c184b503420ec474e9107024a036426081190af5003600d84b116e60064076800500361a8438d8223003200342de80210dea02345894021800a006c35084b1035614dc03380d3013a07140af401b8296001600c801b1ffa04d4002807501323ad40108b73030612d41d885c11625008604c8075038e1ca40fe867c800b001400d81351ffa00640be8729096e0eec1d880db0cf9001600d8e77026a3ff4118801907b2019c069828b093a00842818b730a7e07e45b584090dea016c245808d0dde1b9c7e8854f0c6a087406482a50dee06a41cb8873001a210c406814301fe17242e381790fa220441d584e70932125c0024021803604d404180188037006401080750132355417a8eb50036185c0b480bb035612d41ce819d1266254c5b58a07149e24fa0cec34f174223b205dce5d004300640108d55003602ec0becb7301db12d41d880db9c6603b205dc021096500be0df8cbb0375008600c8021005e06ac05d806701a6036c0afd07d012728cc04940db951e12b40d580770236009413f80db041e0fbc064800d0bf60f4450a847b039a00d41cd8bcb0dd212fa05dc06701a6254c89480a5126500be010807700ce034c017822d0dee21c44f9806d01270d84499408f8e4e05f4394402180ee006408d80250a6e12bc14783b11c66008404785c501a6019c00c8ab10a6e12bc1ce8b470d65023e0f186c917d2001a010c537095e046c0128191045a1b240de839f10ee2da200dc01b00420272032c28312a500be0ce8eba803300bc5b9853f0962024c334801900ca069a00cc02f16e6024c33486a1096214fc2a081ab0a6e02740d38075017600640d0896b1cc2340c1e28ffb02be3ad404786eb1411068613f8bc503ce04bc5f4903f01ae070c0d0415f8b7a3e8c6158f69082a45aa049c02f096214dc03380d302be3ff40d3896b073a024c26a890482bf00bc258853f0a822dcc0d5853700ce034c0d3809500ea02ec4b583c502be06cc1ba86f6836724f4460802d11dd057e13f906702be04ba0d3c02f0a6e2712076c2ab03060aac0c480ec805f052c0178e77039d033e47783e7130100ce65480ce805f019c06981cf0b8a12bc1ce81d70d66019c72e81d7095e355403b85c5002e034c39482f91c3a017c005838f043a086402586eb019201840e481a7234200cc017854f03663efa0ebcd5500ee3f1a0e7ce5d1389071e03a878482970b6c694413d9b060cec33a83c102960da425b408785361a9425782571a0616fc31581d71f6604f4043406592d6340c1e2838f233201920e2c65b04461a8438f8b7304fe0994064820f01d906b62048613137a310c7e0414d835a360a041c7270dea0a3c04180b517f9020e7fe8082826b12c44f4814d06f604d403b8a1110aa1ca41e08368804319ac2588855029a0dec394802100460a8c61841ad823627120d0cfa31f2d0676393817d947e02720acc76902b1057e0ce80d681a701647d7805c81770d0423540a58aa6290a04fc5e702d21a3201ec03d00c5024e49a86571261020e37a811b011a017c6c181890556016e02d809e80bf19f4143405b8ad6102408d848b0dea020c02d80bb142a024c06980a5043e1c7c02f40a58012237402a857f08122d540338ccf11e5024e0068d8317f9020e08d86f50126020c6c18189011a28541e88bff038a0a9204fc11b0eba10243ad848b0dea130c04f809302423d7c8068b30813f019c3ad86f5098612fc1e8912d02361d74204848b013e426c6c181830191027e02d86f5098612fc1e8912d003e015411888dd001212a4667808f013e1b1400383f702be0e740674093803e1bd40498083098612a489680130d8a02840be81a104be071a049c3d10c7a004c5ff408398861bd412f829503ba034a02fc11b050e10241188cfb095e2afc259872910aa0e741d88055062a3eec46e81c30126017c00481ad019d017e08d8287096612bc1d882310812070c0498729042e086c1088fbb10aa2afc3918cfb003e020c02f88f281271bd48bb82850485017e02f88dd07621bd404987ed014a0a5426184bf20ae12a41f080a1039d0a5637a8c430e8a1d048e680d381a62022143c02516e612cc07d8728850b15fc621840923322be482383568507281c0d5872d013a296413ec7230e4e087c0de8b81037509ae0b581bc82631bb42df85bd026109a60ad863084ab032c12a8b83037109560b185bd0c55094637685bd03720c420fdd19d006a066c0de418182d607ec0c04045808a34fa0f9c5c70b9a16c41038b08836710fc2444199804a032c0dd4181831605860b581990379043e0ad81bc81df1a0c7b440df82da33ea03fc10f0366344c2fa8f490b7244b4261854f09c2167c1df84af0a06037c894873111262834887807f01de290a06fc4e10366344c2fa8f490b7244b402483bf02c2167c37684af00aa060406f81f31406254a0f9c953046223740fa80230fbe01640f988691d82254206fc4e10366344c2fa8f490b72167c02486ed00aa0efc257863500ce037c2f4834d02d2002446e81f310d227ea126c04507ae122401a8b390981092e0dc81ba84930f5c52b82d5096a063c754418b82fe062c0124243a25a130a0c3c7290d4a12da015c96b077238cc4b58e5d0882)))) (q (q (ReplayFast.packedGroup 6 0xe8c1c685cb09be0a32013c4910dee21cc43c88251652009c1d4850b02720654255404792a644a451a8066804f207c013403d84fe0cec75d8263069100be0178066807327cc4c48a291d0a22941228ec4801b0614006815b10a900be0028a52804f192c23a81d280330634034400f8b6e19840c08185001e07ec0ad8fba802f06440c2800d0376056c0658fbb1a51003e0c28728801b06440c281bc800b019c00b8019001a001446e80091a260154434802e801b00140068009002e006401383bf1a4e05a446e86f70cee003c39d8873148a1eac13788830525009e00b800d003219dc002800900722dcc2a0853f0e3e3ec446e86f51a2610240d689bd04de009c045403999f6005a007c5b7154e2dcc2db86610e520c547dd83c1096e015404f400d802e0034002800f0cd600e401e83bf0cda0d9c0c3826d19c2370a01ec039001a00f48628005001a0024049403d800a002437b8953007206ac00b800f0cd61ca443889f3007a153c877403d837606f407890388073005c007866b000a0064592866d06ce1bb4689811b09c220ac10a402184ea09da007c005001a002400b8953013a003c643867700fe44a446e831f11de290c052854f028209f2007c005001a002400b85c3093a254c04e8c870cee00841aa803904e60c5c007803d00ca225444988990fd61fe43c68a9b052237c426c8adb05de0b5c0a3817b00761f443da8062807b28cc0674039800a003407a402191de23d447b8685014a290c0d5854f04f9005e033893f00420014434800d0012005c46e8231093a011c30486f710e621ec52287f90f1a0cac49980391036126424b803d11e500e62d788f306320d4418b809505ae00e2023c021000a21a40068009002e2374118849d16d6011c02486f710e6291411884970932127443d878d11e60c5c54d829102de1e043d98a9d026623a2024cb6b12e5011e477893501aa0c5c6848b790dee05bc439887110f61fe440d8ca113121e3456d84990eee098454e80b90f5a025c844403d862e2a6c684816f195e1ddc3ee87ad03b61364127403995b602f408a40319d3a2c32010c067002e1bd400c811b08123eec4de802117aa05dc4df87410c3e2c8c1e880308043046c7dd84090dea3ec4118805f039a011c0d64019801a314200bc953002e0034002849d0032028c0108009007100860108005003201ec00b88f3062e0d540d584b300aa00f42a78735112a1fac112403d835612bc1d884b30466046c0dd80b720be01244b480c515da16fc0f280ee803300140048a33000a003400b803d0032211a01ec03d000a00243c7403d804206ac25783b10966005c119811b000a00340dd80b720be01244b480c50b7e0794047886911da3da418a868317c223ca00bc95300ce2cfc00b8e99001a24ca00bc021001a00140d5803d00e612bc00b84b280e728dc2598fbb00e6023a01ec1ab17aa027432d872901063eea01cc55311e60d5403d8317108e021c08b88951126226404887f504261e3401c803d07f6022200cc0090aa63a3449888ef11b2006418b86f710e621c443d87f913e61e34178904306fe02f42728e2f19d2316a010c95300ce00140048a33108e0034647895300ce001400481ab0f1e0082045cd2f1d52262a043c22512ee1f9a041c15b037e012e12a80d11f450036006801b8eba2932006c537001a006c0258769090a16a409d8a3f0e45012e00d800d0106012c03340838a6e12cc25783b103b201cc08d80250106261c2df81e50c6218b41bb81c3032206ec7d9905e81072f5451b84491f79006e0aa8067001a14dc00284b3095e01cc0258d29130e006c56683450422018467b85b70c620ddc0e184890322168c81a81ba80c3340c730863080b700244fa404b800a00248e840338dee030443840219a1a06f200dc5371a523eec14481ef04b9003629b800d00361da42428cbd0b5203dc24d401b80ce003400285371aaa01546978021003621a400488dd005f342418b88f28043001467d84af07620e7408d80090d66008447689f480433eec79f805f1af21ca200dcd2f003603ec19e8ed906ad006e6948b4f003e0d5a00bcd2f005d00360aa80670a6e003400d8d55095e005c5dc85b70cc233dc1e080fb004a084431883770385005e02a8017000a022c59d887310f221c44218b290fae27cc010831501f63b647c8806104762374138841c8043001425780170116002469487290c6a3874005838f032e012c3758061047623740108949121e25840ba88ce8043211c18f854f11e613040618f5c8037001400485370036355402a84af0782008418a8fbb10d223b459d8d0910e242f44734021803600146aa8d2f004223b400288691aaa01540048b3f14da239c3a588fc804314dc25783c119ee262c79f903f0d32093200dc005001214dc6aa8055095e006c1ce80bf0e520c541388d0880372e1c0d7400d800a14dc6aa81911a5e06ea002c0051b0614fc72e800c803324f41aa88ee801b00340a68004801b00340028d830a7e0d0c3ae8ccb0a7500360028d83023627140028d830236001400688cd1b06199c29f813d06860cec0438d54801b00146c1811b138a00146c18159000a0cec4768d830a7e04f418a806701a612bc1ce843b12a600cc536854f1132168c3c6812d06fd001600c80050d42003403a80210462006c5b9853f0e36) (q (ReplayFast.packedGroup 6 0x25e45280ba8127143438690ce80f3242431c810c8033002439e815d014612da00bc50d015900060248017000208c400c86f710e6283403c850d166d01e600c8916802f00240498079002e006400082310dea15ac84d86f710e6283448b850d0f5627f200cc079002e000404980c50dee21cc506801900121bd45018b351682008c0ab80cf13fa140c0948096819f002437a86e480330024049836d002e1bdc4398a0d00f2397400c850313f90316049801700f20efc37b8873141a33ec00485031eb21cf44fe4093802e01e400086f710e621c4506898902a2024c55b88f2815f3974004409382ce23da041cb530ded01b600480751a2500b61008936802f0124004802d002e000437a80830ec615ac0368093097e2cd450b867b04922d02049c001005a01bc041c02d002e27142f680931df900b60578083000200b452940af8012020c00b8001046202ae0028b2a813b354400440838012005c00085ed020e01e409f84850ec608c42b586c32016040407c809c80f3000411886f710e6283403c406f81c201b62b58763015d005e000804114ea005a016c0090ec61bd42b5896b144612fa00bc001046218fc37b8af710e6141c50682a111dd001e0b88932800301240008d910002001c479894d0fca1bda000c9530d5a001c00088ed11e6020c18e8279005a245c2868df504122a3444087f7002e1844609402d801204fc48284db11560db401688c4800f23c44a988f3063a001c48b88ed00da160c0c8806f11022004795837f099e140c0968f2f120901b6891800780120004003806c810723cc8d480ab126500660048b35090e00640418068800f037c0b68e5d000d00661e080230b6e198c01f8009143a00642f34093801208147a4408380120efc67d80831a25023e04280071389021600483bf19f6344c062808381260572037c8f306ca09e44f98989058236cc514811319cd000602489530dee21cc4388a0d11e600043f2893f04f20d9418e8aab002d000600088f30dee21c443d89f30f1a254c2c1831d182e10ac4c0835506fa11441158ce68003000447989530dee21cc438898913e624fc5068c8112660b040378d3d177609e46d985570f2d00060418085010e023c37b887310e227cc4c4873317761364000406d91e6002418e88ed0dee2cb4439887110f6272c2818a0d13e61e346dc837d06fe39e4217877d1c5e01b2062c1b7146d03060db8165021d0156145800980ce0024024404588120112004c0c50012015446e8231065a0302062c04911ba09c41968009160a2b1c42b40c380fa00aa060cadd122d015602a8066817f06440c5810f033102f65d5870f0a1a244a05dc72b00ba1e5a044c4d3011102e605b81e7031502de0078161006902be242829d13ce04747c740ad8a0e244a053c9c50bda344c1df8cfb01fa0fdc240809e800f05b40c88006814b132c04440a3836a0092049c5031b8900ae37a8ee90aca26f457c8092800b0014015409f800a07d204ec00503e1026e00281d080f3001403c4099800a049a04bc00501cd024e00280dc81230014816408f800a4532046c005014d0206002808080fb001403e408b800a22ca044c005123d021e002893a810b00144b34083800a23ea03fc65504f501ee08481a480e700144a38bab126101be329851915ed01960db865d0105018e32a8711040e172202fc3310d610176327851115ed016e31685790dae08e4133404b81962f24025405591ba01244a980090dee1e2445d4049800a2542023c4d3115500f625385c6807306f40b1824a8037059413581bb01a200d2003c1bd0376336489a400580ce001400d8006805f40344d74027892a365a002c0052245008674c8912801b16b432181730b91001e0338005224224cc0338953000e009c00688c9001218243568e4111da21a400b80091461005e4f98989114a36cc7d5400d92a6001c00b8027001a001437b88ed10e621c401089f313121b8c4528a7714523e0c1578db311e600040a787a5129602142d9877e804f1da40c2819104f900864398917092207dc479401791920022007c0d1033606ea006ce41000f019c003800d237e0034003802f002e003c2db8661000a17d40f480470c36110c2f08acd0e3e1a941d98b8501ee381400980ac801b00bc00b8007001e19844768005013600342fa805d0dee21cc43889f31312254c53b90ef122e157401088f2801f001c4768027001e016c4a9402791da254c02e89f4801f00bc00b800711da041c02c8a82800f005c01791d30cc216dc01e80271f6604ac01c800f0cc2001c5dc8b6f0a7a2f1437580ae800f16dc7dd833f077a15bc00386aa808f1ca428e85e2807316dc33085f514aa040a013c5b70cc22a9c3168b6f041a08a45dc401780ce0b1c4a98017000a1bdc43889f311da29dc37b887113e6262443988f3122e09e4089802189a6000200bc953008e005c017894d07b2160c49f80050dee21c44f9884714ee1bdc439872b10e227cc74288a50f4a204c4bc887b0f1a262452289170e5e0f3401388dd04e212940108c750a623b1401c8ce9010a0b4a013c72f0dee21c44f98e850e5622943d0887b0f1a0124462825b01ca192c01340498e5e1cac37b887113e63a1445287a50fa625e43e6898910e6210c3c481a909a601bc3578259028a20740cf402189222094421881b0042) (ReplayFast.packedGroup 6 0x194412d887b0f061e343e5807a802300040058005001a18d403f809f00a2016c07f80f5020202f42f383b7218603bc72c8078801f027c1188191011a003c0bf818b015e03d404d83ef01722d4405080f703c613042f3838f01dd003e0c8809f01a206ec00785a50b42032c2198453015e03d401280350152026c0ef80db04410036006802b0022009c50040118016003401580050002027c1e7850d00760f6400982c7160a0c541058011057e1bd42b58f5b0089004616386f710e227cc00888a5066200b2009c02b001600ec0488635000a000400f856b002500ee00589090c92358a009c6f500a2004c12080530d3e187c4de80b30d55007e00582bf001a00ac00589170a1a00040488635000a0d6c59d82c7139621c458289f3062a082c42388a50e66153c3418053003e2424016ce850175007e028809101aa090437480cf01d2397c0778071045d0036000800b000a007c500800b000a08c40158917011a0644000809f0a06147c068800f0b4a168409d8ebd0866114c0578025006a077c1859023047a2cec439887113e600b401d91cf001a075201dc0390102089a016c05100e2351200fc231013e18d404880bf03ce027400f8348805700140058001013e01d4071803d096612d47f285030a6a027406c80b90c2e280404880d7018a0184091812b076218b431786e900ae070a014c1b7036a02e404d8024800b448c014800b000203e403a806d000a12cc25a82c700d206d4281810315ee18d40734029a246002c03e8001013e01d401484b3096a00ec16384410c6a024401686f7015e02e401588710c2e254c4f983491d32007e2df82508017000400582470086021c000809f003e002c06680a48087002c00082470085007602a81f280130074004410983820022066c0cd0011041e0988008820b08fc0044005800a0022027c04f0011040e17f80088203068c004405780ae002207fc107001103f63de800880d701ac00440fb8de2002207cc36d001103de19a800881eb2f7c00440e381c60022079c59f001103c658c800881df3e9c00440ed966a0022074cae70011039e50e800881cb2f6c00440df870a002206ec0551611036e6fc800881b3256400440d7825e002206acbd70011033e41a800881930f0c00440c784ca0022062cc03001102f676680088173419c00440b781920022057c339001102b672b800881572bfc004407780ee002203ac0750011028e1558008813f09fc004409d866e002204dc18f001102060c1800880e30624004405b831a0022028c2dd0011010e004800b0462000400f827f019a005c1638af7160a18d418a8009000209fc00f80510016010411b8231019a026c37881e10dea2cac2f68043018e02841408e9c803f000400582470092002c020863f0462007c01dc00900ea12cc1638686803f18fc2e880bc80170124000800b003e00ec4878071099e01fc490403b80b6000400585c30d5a01c403f82c7007501fe004807512d603a41e08d6080e3016c00f800b0156002202dc01f00b600f4529405b8016007c0408b2b0012000413f805100ea25ac72e811f036a19ea028c00905ba06340d1809c803f007c4a9404d826e042c0828588803f002c163801f00da170c356803b922e008602a86f710e227cc439880d141a20943c4809500020bb4248850d1ce237d410588a51d1e0d6c514835d1c5a072c21684290956372c01d836a803f007c000800b001212142f681910406189c3748bbd13a6009200fc00b00da4134005806d000200840048081020e09fc00f86590b6e033c02580a300b63e9c2128fa2803f002413f801f0b7216ec19a81b90c15007e00485ed177a274c19c8025019601c414083c880170124005801f14a5002e004801f058e1bdc4398a0d0016000403a80af001209fc2818f5905e60cdc4ac8df903ce0a5c5a88349009a0e646fd403d801205b472e401f815a007c01e895307b21ab4008c2c70dee009c43c887115ee1f5c4f9863f0c1224fc1638b05012a2294198807f0f220d6c4628fab002208d4399403d8012007c005807500120b1c000827f0dee21cc50684b30a063d6429c853505e60cdc0f3830b16a22fa4188903f1bf6035c0e140278a1a245a006c949141a210c31f895b183a12842d6800d106e009a00fc00b0002031400482c7000209fc37b88731086283400f871305e60c540258699017228e200fc00904fe140c00f804b016d007e49f863f16d600f448b400b81aa2cac05680d50016002403a8001096625ac220809f20ce0f1400f834a801703545958009015a035404080750012000413f84b3096a06d40db83c520ce009400589eb1bf201445c740d592a602b406a80d900430b1c37b887113e6449401040d9858e000437b8873141a002403a84b312d6140c1dd82f30672027c833801f01e62d3c0c940d58002448c062c00900ea397425a81b5036e0ec40129067030606e409740ad818a02b4004800104fe038c52940ad8012000413f80c501c602b2062c0c516560024000827f0051034e004827f04ca012c0c580b7837e02dc0ad832281a306440de40cf8012012c06740c5a24a0312067c1ef169e16fc19c865d04d103160048121122d01be0378efc81630b2c45540ad80122b5c2fd80b080030b1c000405b8c5618b402d815b02d611e4808402980520022051c5ed1739))) (q (ReplayFast.packedGroup 5 0x1be40824007809200344a98007001200ca003c95300121bdc43d878d10e227cc00388470aba156c0058011001d002e00380090dee21c44f988470ab615742a9887b0f1a000c005801180ba017c742835b18961e5a005c5b700023e1c49b8733002e1a0c5524007800e002a007c0050221002e48b80030b6e0014000809f001607b400780af020a356c03b8d8a801f16dc33182688017000400d850315ee18d40018005010a0304014883f003100260038003000a000448b800b001e005405a80110012005e0768b408023008c04d80ac801f000c002808e8017016c2f78109066619ec03b80b88013001405340038092002c1188003000a000404f8009001e18fc5b58c3701061bdc57b831510e614344218917016e05a42e4893e801f000c0058001000a027c589800f0b7a16fc50180b50191002600582310006001400080410c7e30dc57b8009048e005a004c00b008218fc0018005000230dc37b8873141a1c4418a884304622dac04f80b702d200242e4839f140601ca005c00b003a2dac31f8003000a30dc008401d800a22ac43a8003000a22ac000809f09b2136c499890501da00fc011809d03ce02d45a8830b020e037c83a40038006002e48b8007800a011a001c00b00060074002800100b21bd41188af70a06001c2b58153096600bc7af401d8dea000404f8b13000a16f402c80fd1a222bda001c00b000a000c00f4011803a24fa001c93f001600140588af70a061bdc4398a0d0e2203ac421849d0352000c28880108007283438883150a0600040d4809f0036000c34c81ed0b5623e4319804f036200e200fcb6b127e016400ecaf70dee140c4398037095d000e506871101d6210c2e4806307c603743c180030292206a008c7fd0039002e0f5863f00160004002809f16261bd42de80fd001e3f94501839f01ad003e02080c280172534005800d800a0162005c6f710e227cc31f8001018e002c31a895306b63a6439989330d063d6402981ff00d5002e31f894d0002001404f80d3018e019402580af004a0c3403b81b51e590016024800100160014006801100fe0b1c57b86f70a0621cc5068711062a009c00740138b6e1bd4078400f813e08c40c8800f01a206ec04685a50872032c07a80250152026c051401180220004002800d00fe002c00f806901ca004c07d856b0061007e0008005001a004c37a856b0c4d004e000800b000a003431a800f012a01fc00882c700262c1437b891710e621ec3c6880d0416160c00f864f06621e0c3e5804d04a6254c37b887113e6025a00fc00b001a170c010896080270b1c00285830016025428685110a261c3448d88bd1676) (q (ReplayFast.packedGroup 2 0x1c0018005013e2c4c00580f30209002e0018001013a001400b80988013000400382310006001404f80090016003459d8873141a003c18a81051ca202ac1b889bd1eba3bf443b80e0801f1c4c0498710801b0014003800900dd002e00080070026000a004c00500b200040038003013e2c4c08180f3096e) (ReplayFast.packedGroup 0 0x3380050012022c04480090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h27 h32 h44 h51 h52 h58 h59 h61 h64 h91 h96 h105 h107 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1067 6),Z1869,(R Z2695 u115 115)⟩,⟨⟨(R Z473 u66 66),Z3873,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1251 121),Z2049,Z2805⟩,⟨⟨Z682,Z4105,Z682,Z682⟩,Z1465,(R (R Z2328 u105 105) u125 125),(R (R Z3099 u108 108) u122 122)⟩,⟨Z875,(R (R u32 Z1611 32) u64 64),Z2432,Z3323⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3690,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,(R Z1904 u69 69),Z2736⟩,⟨⟨Z556,Z4020,Z556,Z556⟩,Z1309,Z2122,Z2847⟩,⟨⟨(R u71 Z723 71),Z4122,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,Z2351,Z3204⟩,⟨Z925,Z1699,(R Z2482 u108 108),Z3382⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3775,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R u70 Z1949 70),Z2759⟩,⟨⟨(R Z602 u5 5),Z4040,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1379 27),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2891⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4148,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1525,Z2374,Z3245⟩,⟨Z994,Z1736,(R Z2537 u115 115),Z3443⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3829,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1193,(R u71 Z2002 71),Z2784⟩,⟨⟨(R u6 Z638 6),Z4059,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,Z2280,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z834 65),Z4164,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1545 27),(R u107 Z2409 107),Z3296⟩,⟨Z1034,Z1829,(R Z2588 u122 122),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1076 6),Z1880,Z2700⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3877,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1263 u91 91),(R Z2060 u72 72),Z2810⟩,⟨⟨(R u7 Z694 7),Z4109,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1475,Z2333,(R (R Z3104 u108 108) u122 122)⟩,⟨Z882,(R u1 Z1647 1),Z2439,Z3333⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3733,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1118 7),(R u6 Z1915 6),Z2745⟩,⟨⟨Z565,Z4025,Z565,Z565⟩,(R Z1319 u122 122),(R u44 Z2130 44),(R Z2857 u115 115)⟩,⟨⟨(R u71 Z730 71),Z4136,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1492 32),Z2359,(R (R Z3209 u122 122) u125 125)⟩,⟨Z951,Z1710,(R Z2487 u108 108),Z3388⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3783,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),Z1958,Z2764⟩,⟨⟨Z613,Z4044,Z613,Z613⟩,(R u27 Z1384 27),(R u44 Z2234 44),Z2897⟩,⟨⟨(R u1 Z800 1),Z4152,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1530 u96 96),Z2379,Z3255⟩,⟨Z1000,(R Z1744 u66 66),(R (R Z2563 u52 52) u58 58),Z3469⟩⟩,⟨⟨⟨Z451,Z3837,Z451,Z451⟩,(R (R Z1213 u72 72) u96 96),Z2011,Z2788⟩,⟨⟨(R u6 Z651 6),Z4078,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1424 u91 91) u96 96),(R Z2299 u61 61),(R u121 Z2936 121)⟩,⟨Z845,Z1550,(R u107 Z2413 107),Z3304⟩,⟨Z1041,Z1837,(R Z2593 u122 122),Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3639,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1091 70),Z1886,Z2713⟩,⟨⟨(R u107 Z513 107),Z3881,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1292 u58 58),(R u57 Z2070 57),Z2821⟩,⟨⟨(R u7 Z701 7),Z4114,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1479 u125 125),Z2337,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z892 u66 66),(R u65 Z1673 65),(R u44 Z2453 44),Z3352⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3746,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),Z1926,(R Z2751 u125 125)⟩,⟨⟨(R Z577 u108 108),Z4029,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R u27 Z1345 27) u59 59),(R (R Z2165 u105 105) u108 108),Z2869⟩,⟨⟨(R u32 Z751 32),Z4140,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1497 32),Z2363,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z981,Z1721,(R u57 Z2497 57),Z3415⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3816,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1170,(R u7 Z1978 7),Z2768⟩,⟨⟨Z622,Z4049,Z622,Z622⟩,(R u32 Z1388 32),(R u44 Z2238 44),Z2903⟩,⟨⟨(R u1 Z809 1),(R (R Z4156 u51 51) u115 115),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2384,(R Z3259 u125 125)⟩,⟨Z1004,(R u107 Z1774 107),Z2570,Z3495⟩⟩,⟨⟨⟨Z459,Z3858,Z459,Z459⟩,(R u57 (R u27 Z1220 27) 57),Z2025,Z2793⟩,⟨⟨(R u70 Z667 70),Z4083,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u61 61),Z2304,(R u121 Z3026 121)⟩,⟨Z856,Z1576,Z2418,(R Z3314 u96 96)⟩,⟨(R Z1051 u69 69),(R Z1847 u108 108),Z2687,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3670,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1099 70),Z1895,Z2727⟩,⟨⟨(R u44 Z540 44),Z3886,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1298,(R u57 Z2083 57),Z2836⟩,⟨⟨(R u71 Z714 71),Z4118,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1483 32),Z2343,(R (R Z3184 u58 58) u64 64)⟩,⟨Z898,(R u65 Z1685 65),Z2469,Z3375⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3757,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2755⟩,⟨⟨Z590,Z4034,Z590,Z590⟩,Z1375,(R (R Z2169 u108 108) u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z772,Z4144,Z772,Z772⟩,Z1513,Z2368,(R (R Z3236 u59 59) u64 64)⟩,⟨Z988,Z1727,(R u121 Z2522 121),Z3424⟩⟩,⟨⟨⟨Z431,Z3824,Z431,Z431⟩,(R u32 Z1178 32),(R u71 Z1994 71),Z2780⟩,⟨⟨(R Z630 u69 69),Z4055,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1392 32),(R u44 Z2242 44),Z2908⟩,⟨⟨(R u65 Z826 65),Z4160,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2392,Z3291⟩,⟨(R Z1025 u5 5),Z1799,Z2579,Z3517⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3862,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 (R u27 Z1229 27) 57),Z2042,Z2800⟩,⟨⟨(R u70 Z674 70),Z4087,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1456,(R (R Z2323 u105 105) u125 125),Z3083⟩,⟨(R Z866 u2 2),(R (R Z1585 u91 91) u96 96),Z2422,Z3318⟩,⟨Z1057,Z1852,Z2691,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1069 6),(R Z1874 u5 5),(R Z2696 u115 115)⟩,⟨⟨Z474,Z3874,Z474,Z474⟩,(R u121 Z1252 121),Z2051,Z2806⟩,⟨⟨Z686,Z4106,Z686,Z686⟩,Z1466,Z2329,(R Z3100 u122 122)⟩,⟨Z876,(R (R u32 Z1612 32) u64 64),Z2435,Z3325⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3703,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,Z1905,Z2738⟩,⟨⟨Z559,Z4021,Z559,Z559⟩,Z1312,Z2124,(R Z2853 u115 115)⟩,⟨⟨(R u71 Z726 71),Z4132,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,Z2356,(R (R Z3205 u122 122) u125 125)⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1701,(R Z2483 u108 108),Z3384⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3776,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1152 71),(R u70 Z1950 70),Z2760⟩,⟨⟨Z609,Z4041,Z609,Z609⟩,(R u32 (R u27 Z1380 27) 32),(R (R u107 (R Z2219 u105 105) 107) u108 108),Z2892⟩,⟨⟨Z792,Z4149,Z792,Z792⟩,Z1526,Z2376,Z3246⟩,⟨Z996,(R Z1741 u66 66),Z2541,Z3445⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3830,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1196,(R u71 Z2003 71),Z2785⟩,⟨⟨(R u6 Z642 6),Z4060,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,Z2283,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z835 65),Z4165,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1546 27),Z2410,Z3298⟩,⟨Z1035,Z1831,(R Z2589 u122 122),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1077 6),Z1881,Z2704⟩,⟨⟨Z501,Z3878,Z501,Z501⟩,Z1269,(R Z2061 u72 72),Z2814⟩,⟨⟨(R u7 Z695 7),Z4110,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1476 u125 125),Z2334,Z3158⟩,⟨Z884,(R u1 Z1659 1),(R u44 Z2440 44),Z3335⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3735,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1120 7),(R u6 Z1923 6),(R Z2747 u125 125)⟩,⟨⟨Z567,(R (R Z4026 u51 51) u115 115),Z567,Z567⟩,(R Z1320 u122 122),(R Z2142 u58 58),(R Z2858 u115 115)⟩,⟨⟨(R u71 Z732 71),Z4137,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1493 32),Z2360,(R Z3210 u122 122)⟩,⟨Z952,(R Z1715 u2 2),Z2488,Z3390⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3801,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1158,(R u7 Z1962 7),Z2765⟩,⟨⟨Z616,Z4045,Z616,Z616⟩,(R u27 Z1385 27),(R u44 Z2235 44),Z2899⟩,⟨⟨(R u1 Z802 1),(R (R Z4153 u51 51) u115 115),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1531 u96 96),Z2380,Z3256⟩,⟨Z1001,(R Z1745 u66 66),(R (R Z2565 u52 52) u58 58),Z3472⟩⟩,⟨⟨⟨Z453,Z3839,Z453,Z453⟩,(R (R Z1214 u72 72) u96 96),Z2017,Z2790⟩,⟨⟨(R u6 Z653 6),Z4079,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1426 u91 91) u96 96),(R Z2300 u61 61),(R u121 Z2938 121)⟩,⟨Z847,(R u27 Z1552 27),(R u107 Z2414 107),Z3307⟩,⟨Z1043,Z1838,Z2684,Z3566⟩⟩⟩,⟨⟨⟨⟨Z187,Z3645,Z187,Z187⟩,(R u70 Z1093 70),Z1889,(R Z2721 u61 61)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3882,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1293 u58 58),(R u57 Z2072 57),(R Z2829 u51 51)⟩,⟨⟨(R u7 Z704 7),Z4115,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),Z2339,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z894 u66 66),(R u65 Z1676 65),(R Z2459 u64 64),Z3353⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3749,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨(R Z578 u108 108),Z4030,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R u27 Z1346 27) u59 59),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u32 Z755 32),(R (R Z4141 u51 51) u115 115),(R u32 Z755 32),(R u32 Z755 32)⟩,Z1499,Z2365,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z982,Z1722,(R u57 Z2505 57),Z3417⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3817,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 Z1172 32),(R u71 Z1988 71),Z2770⟩,⟨⟨Z625,Z4051,Z625,Z625⟩,Z1389,(R u44 Z2239 44),Z2904⟩,⟨⟨(R u1 Z811 1),(R (R Z4157 u51 51) u115 115),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1537 32),Z2385,(R Z3260 u125 125)⟩,⟨Z1013,(R u107 Z1777 107),Z2571,Z3501⟩⟩,⟨⟨⟨Z460,Z3859,Z460,Z460⟩,(R u57 Z1223 57),Z2028,Z2794⟩,⟨⟨(R u70 Z668 70),(R (R Z4084 u51 51) u115 115),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1453 u61 61),Z2306,(R u121 (R u107 Z3028 107) 121)⟩,⟨Z858,(R (R Z1581 u91 91) u96 96),(R u107 Z2419 107),(R Z3315 u96 96)⟩,⟨(R Z1053 u69 69),(R Z1849 u108 108),Z2688,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3671,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1100 70),(R Z1900 u69 69),Z2729⟩,⟨⟨(R u44 Z543 44),Z4015,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1301,(R Z2086 u43 43),Z2840⟩,⟨⟨(R u71 Z717 71),Z4119,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1484 32),Z2345,Z3198⟩,⟨(R u27 Z900 27),(R Z1687 u105 105),Z2471,Z3376⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3761,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2756⟩,⟨⟨Z596,Z4036,Z596,Z596⟩,(R u32 (R u27 Z1376 27) 32),(R u107 Z2214 107),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z778,Z4145,Z778,Z778⟩,Z1514,Z2369,Z3242⟩,⟨Z991,Z1730,(R u121 Z2523 121),Z3425⟩⟩,⟨⟨⟨Z433,Z3826,Z433,Z433⟩,(R u32 Z1181 32),(R u71 Z1997 71),Z2781⟩,⟨⟨(R Z631 u69 69),Z4056,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1393 32),(R u44 Z2243 44),Z2909⟩,⟨⟨(R u65 Z828 65),Z4161,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 (R u27 Z1541 27) 32),Z2396,Z3292⟩,⟨(R Z1027 u5 5),Z1812,Z2580,Z3519⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3864,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 (R u27 Z1231 27) 57),Z2043,Z2801⟩,⟨⟨(R u70 Z676 70),Z4088,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,(R (R Z2325 u105 105) u125 125),Z3085⟩,⟨(R Z868 u2 2),(R Z1586 u91 91),Z2424,Z3319⟩,⟨(R u6 Z1060 6),Z1853,Z2692,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3616,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1073 6),(R Z1875 u5 5),(R Z2697 u115 115)⟩,⟨⟨(R u27 Z477 27),Z3875,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u121 Z1260 121),Z2054,Z2808⟩,⟨⟨(R u7 Z688 7),(R (R Z4107 u51 51) u115 115),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,Z2330,(R (R Z3101 u108 108) u122 122)⟩,⟨Z878,(R (R u32 Z1613 32) u64 64),(R u44 Z2436 44),Z3328⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3708,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1113 7),(R u6 Z1909 6),Z2739⟩,⟨⟨Z561,Z4023,Z561,Z561⟩,(R Z1317 u122 122),Z2126,(R Z2854 u115 115)⟩,⟨⟨(R u71 Z727 71),Z4133,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,Z2357,(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1704,(R Z2484 u108 108),Z3385⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3778,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1153 71),(R u70 Z1951 70),Z2761⟩,⟨⟨Z610,(R (R Z4042 u51 51) u115 115),Z610,Z610⟩,(R u32 (R u27 Z1381 27) 32),(R (R u107 (R Z2220 u105 105) 107) u108 108),Z2893⟩,⟨⟨(R u1 Z795 1),Z4150,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1528 u96 96),Z2377,Z3247⟩,⟨Z997,(R Z1742 u66 66),Z2548,Z3446⟩⟩,⟨⟨⟨Z448,Z3833,Z448,Z448⟩,Z1202,(R u71 Z2004 71),Z2786⟩,⟨⟨(R u6 Z647 6),Z4061,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1422 u91 91) u96 96),Z2289,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z837 65),Z4166,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1547 27),Z2411,Z3301⟩,⟨Z1037,Z1832,(R Z2591 u122 122),Z3548⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3623,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1086 70),Z1883,Z2707⟩,⟨⟨(R u107 Z504 107),Z3879,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1277,(R Z2062 u72 72),Z2815⟩,⟨⟨(R u7 Z697 7),Z4111,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),Z2335,Z3178⟩,⟨Z886,Z1661,(R u44 Z2442 44),Z3339⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3737,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1122 7),(R u6 Z1924 6),(R Z2748 u125 125)⟩,⟨⟨(R Z575 u108 108),Z4027,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1321 u122 122),Z2161,Z2859⟩,⟨⟨Z739,Z4138,Z739,Z739⟩,(R u32 Z1494 32),Z2361,Z3211⟩,⟨(R Z976 u52 52),(R Z1716 u2 2),(R u57 Z2493 57),Z3412⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3803,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,(R u7 Z1973 7),Z2766⟩,⟨⟨Z618,Z4046,Z618,Z618⟩,(R u32 Z1386 32),(R u44 Z2236 44),Z2900⟩,⟨⟨(R u1 Z804 1),(R (R Z4154 u51 51) u115 115),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1533 u96 96),Z2381,Z3257⟩,⟨Z1002,(R (R (R Z1771 u3 3) u43 43) u51 51),(R (R Z2567 u52 52) u58 58),Z3489⟩⟩,⟨⟨⟨Z454,Z3841,Z454,Z454⟩,(R (R Z1215 u72 72) u96 96),Z2019,Z2791⟩,⟨⟨(R u70 Z661 70),Z4081,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R Z2301 u61 61),(R u121 Z2943 121)⟩,⟨Z849,(R u27 Z1553 27),(R u107 Z2415 107),(R Z3312 u96 96)⟩,⟨Z1045,Z1841,Z2685,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3661,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1095 70),Z1890,(R Z2722 u61 61)⟩,⟨⟨Z527,Z3883,Z527,Z527⟩,(R Z1294 u58 58),(R u57 Z2074 57),Z2834⟩,⟨⟨(R u7 Z706 7),Z4116,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2340,(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z895 u66 66),(R u65 Z1679 65),Z2464,Z3372⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3752,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2753⟩,⟨⟨(R Z579 u108 108),Z4031,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R u27 Z1347 27) u59 59),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u32 Z758 32),Z4142,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1500,Z2366,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z984,Z1724,(R u57 Z2506 57),Z3418⟩⟩,⟨⟨⟨Z421,Z3820,Z421,Z421⟩,(R u32 Z1174 32),(R u71 Z1991 71),Z2771⟩,⟨⟨(R Z627 u69 69),Z4052,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R u44 Z2240 44),Z2906⟩,⟨⟨(R u65 Z821 65),Z4158,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1538 32),Z2386,(R Z3261 u125 125)⟩,⟨Z1019,(R u107 Z1783 107),Z2573,Z3510⟩⟩,⟨⟨⟨Z463,Z3860,Z463,Z463⟩,(R u57 Z1225 57),(R Z2033 u8 8),Z2796⟩,⟨⟨(R u70 Z670 70),Z4085,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1454 u61 61),Z2311,(R u121 (R u107 Z3037 107) 121)⟩,⟨Z860,(R (R Z1582 u91 91) u96 96),(R u107 Z2420 107),(R Z3316 u96 96)⟩,⟨(R Z1054 u69 69),(R Z1850 u108 108),Z2689,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3672,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1102 70),(R Z1901 u69 69),Z2730⟩,⟨⟨Z554,Z4016,Z554,Z554⟩,Z1306,Z2117,Z2841⟩,⟨⟨(R u71 Z720 71),Z4120,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1485 32),Z2346,Z3199⟩,⟨(R u27 Z903 27),Z1693,Z2475,Z3378⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3762,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2757⟩,⟨⟨Z599,Z4037,Z599,Z599⟩,(R u27 Z1377 27),(R u107 Z2215 107),Z2886⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4146,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1516,Z2371,Z3243⟩,⟨Z992,Z1731,(R u121 Z2531 121),Z3427⟩⟩,⟨⟨⟨Z437,Z3827,Z437,Z437⟩,(R Z1186 u8 8),(R u71 Z1999 71),Z2782⟩,⟨⟨Z633,(R (R Z4057 u51 51) u115 115),Z633,Z633⟩,Z1415,Z2276,Z2910⟩,⟨⟨(R u65 Z830 65),Z4162,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1543 32),Z2398,Z3293⟩,⟨Z1031,Z1826,Z2583,Z3521⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3866,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 (R u27 Z1232 27) 57),Z2045,Z2802⟩,⟨⟨(R u70 Z677 70),Z4089,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1460,(R Z2326 u125 125),Z3087⟩,⟨Z872,(R (R u32 Z1609 32) u64 64),(R u107 Z2425 107),Z3320⟩,⟨(R u6 Z1063 6),Z1860,Z2693,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1074 6),Z1879,(R Z2698 u115 115)⟩,⟨⟨(R u27 Z480 27),Z3876,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 Z1261 121),(R Z2059 u72 72),Z2809⟩,⟨⟨(R u7 Z691 7),Z4108,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1471,Z2332,(R (R Z3102 u108 108) u122 122)⟩,⟨Z880,Z1640,Z2437,Z3331⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3710,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),(R u6 Z1912 6),Z2742⟩,⟨⟨Z564,Z4024,Z564,Z564⟩,(R Z1318 u122 122),(R u44 Z2128 44),(R Z2855 u115 115)⟩,⟨⟨(R u71 Z729 71),(R (R Z4134 u51 51) u115 115),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,Z2358,(R (R Z3207 u122 122) u125 125)⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1707,(R Z2486 u108 108),Z3386⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3780,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),Z1952,Z2762⟩,⟨⟨Z612,Z4043,Z612,Z612⟩,(R u32 (R u27 Z1382 27) 32),(R u107 (R Z2222 u105 105) 107),Z2896⟩,⟨⟨(R u1 Z798 1),Z4151,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1529 u96 96),Z2378,Z3254⟩,⟨Z998,(R Z1743 u66 66),(R (R Z2562 u52 52) u58 58),Z3460⟩⟩,⟨⟨⟨Z450,Z3835,Z450,Z450⟩,(R (R Z1210 u72 72) u96 96),Z2005,Z2787⟩,⟨⟨(R u6 Z648 6),Z4062,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1423 u91 91) u96 96),(R Z2297 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z840,Z4167,Z840,Z840⟩,Z1549,Z2412,Z3302⟩,⟨Z1039,Z1835,(R Z2592 u122 122),Z3563⟩⟩⟩,⟨⟨⟨⟨Z161,Z3635,Z161,Z161⟩,(R u70 Z1089 70),Z1884,Z2710⟩,⟨⟨(R u107 Z507 107),Z3880,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1291 u58 58),(R Z2063 u72 72),Z2820⟩,⟨⟨(R u7 Z700 7),Z4112,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),Z2336,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z889,(R u65 Z1670 65),(R u44 Z2448 44),Z3341⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3739,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u6 Z1925 6),(R Z2750 u125 125)⟩,⟨⟨(R Z576 u108 108),Z4028,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R u27 Z1344 27) u59 59),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2863⟩,⟨⟨(R u32 Z749 32),Z4139,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1496 32),Z2362,Z3231⟩,⟨(R Z977 u52 52),Z1720,(R u57 Z2496 57),Z3413⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3806,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1168 32),(R u7 Z1974 7),Z2767⟩,⟨⟨Z619,Z4047,Z619,Z619⟩,(R u32 Z1387 32),(R u44 Z2237 44),Z2902⟩,⟨⟨(R u1 Z808 1),(R (R Z4155 u51 51) u115 115),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1534,Z2382,(R Z3258 u125 125)⟩,⟨Z1003,Z1773,Z2568,Z3491⟩⟩,⟨⟨⟨Z457,Z3854,Z457,Z457⟩,Z1216,Z2023,Z2792⟩,⟨⟨(R u70 Z664 70),Z4082,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u61 61),(R Z2302 u61 61),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨Z854,Z1575,Z2416,(R Z3313 u96 96)⟩,⟨Z1048,(R Z1846 u108 108),Z2686,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3663,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1097 70),Z1892,(R Z2725 u61 61)⟩,⟨⟨Z528,Z3884,Z528,Z528⟩,(R Z1295 u58 58),(R u57 Z2081 57),Z2835⟩,⟨⟨Z709,(R (R Z4117 u51 51) u115 115),Z709,Z709⟩,(R u32 Z1482 32),Z2341,(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z896 u66 66),(R u65 Z1682 65),Z2465,Z3373⟩⟩,⟨⟨⟨Z368,Z3756,Z368,Z368⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2754⟩,⟨⟨Z580,Z4032,Z580,Z580⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2168 u105 105) u122 122),(R Z2883 u64 64)⟩,⟨⟨(R Z761 u8 8),Z4143,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1512,Z2367,(R (R Z3235 u61 61) u64 64)⟩,⟨Z987,Z1725,(R u121 Z2519 121),Z3422⟩⟩,⟨⟨⟨Z424,Z3823,Z424,Z424⟩,Z1176,(R u71 Z1993 71),Z2776⟩,⟨⟨(R Z628 u69 69),Z4054,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R u44 Z2241 44),Z2907⟩,⟨⟨(R u65 Z824 65),Z4159,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2390,(R Z3263 u125 125)⟩,⟨Z1022,(R (R Z1795 u67 67) u115 115),Z2577,Z3512⟩⟩,⟨⟨⟨Z466,Z3861,Z466,Z466⟩,(R u57 Z1226 57),Z2040,Z2797⟩,⟨⟨(R u70 Z673 70),Z4086,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1455,Z2317,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z863,(R (R Z1583 u91 91) u96 96),(R u107 Z2421 107),Z3317⟩,⟨(R Z1055 u69 69),(R Z1851 u108 108),Z2690,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3689,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),(R Z1902 u69 69),Z2732⟩,⟨⟨Z555,Z4018,Z555,Z555⟩,Z1307,(R u44 Z2121 44),Z2846⟩,⟨⟨(R u71 Z721 71),Z4121,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2348,Z3200⟩,⟨(R (R Z921 u3 3) u51 51),Z1696,Z2477,Z3380⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3763,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1146 71),(R u70 Z1947 70),Z2758⟩,⟨⟨(R Z601 u5 5),Z4039,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1378 27),(R (R u107 (R Z2217 u105 105) 107) u108 108),Z2890⟩,⟨⟨(R (R Z789 u72 72) u96 96),(R (R Z4147 u51 51) u115 115),(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1517,Z2372,Z3244⟩,⟨Z993,Z1733,(R u121 Z2532 121),Z3441⟩⟩,⟨⟨⟨Z440,Z3828,Z440,Z440⟩,Z1190,(R u71 Z2000 71),Z2783⟩,⟨⟨(R u6 Z635 6),Z4058,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,Z2278,Z2911⟩,⟨⟨(R u65 Z832 65),Z4163,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1544 32),(R Z2404 u43 43),Z3295⟩,⟨Z1032,Z1828,Z2586,Z3522⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3868,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1249 121),Z2048,Z2803⟩,⟨⟨(R u70 Z679 70),Z4102,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,(R (R Z2327 u105 105) u125 125),Z3096⟩,⟨Z873,(R (R u32 Z1610 32) u64 64),(R u107 Z2427 107),Z3321⟩,⟨(R u6 Z1065 6),Z1866,(R Z2694 u115 115),Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
