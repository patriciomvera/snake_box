import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2443930 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473717) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 136350717116456) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 59930162520101)) (node (node (lf 253969) (lf 3440993) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 138553766936676) (lf 129205167022243) (lf 129205167022243)) (lf 8486466157489704943750) (lf 68726792429645)) (node (node (lf 47830836371475) (lf 3506559) (lf 47830836371475) (lf 47830836371475)) (lf 33538930286629) (lf 16040714443) (lf 140754200232120)) (node (node (lf 12684894365) (lf 1916935) (lf 12684894365) (lf 12684894365)) (lf 104466222637210) (lf 6376087579) (lf 3178765))) (node (node (node (lf 873787397950718084) (lf 3408193) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 116560715481146) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55531042021443) (lf 1892455)) (node (node (lf 927837191354318982) (lf 3457383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 139654889193596) (lf 11611234469) (lf 11611234469)) (lf 128106595131529) (lf 1135037413527748780)) (node (node (lf 10330428896601853558792) (lf 12482723845) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819308711) (lf 1761493) (lf 140754468831420)) (node (node (lf 12819112095) (lf 12482723857) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 1024085) (lf 3227925))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 13422690376) (lf 26940786647049) (lf 26940786647049)) (lf 125908377215173) (lf 1071984270166769830)) (node (node (lf 10109040946669330530323) (lf 3359091) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 4228243495) (lf 129207314768067) (lf 140203773452495)) (node (node (lf 32437539397651) (lf 917509) (lf 32437539397651) (lf 32437539397651)) (lf 3825541145) (lf 119311307415701) (lf 141304358887615)) (node (node (lf 270361) (lf 917521) (lf 270361) (lf 270361)) (lf 1564735) (lf 8523603999) (lf 3408159))) (node (node (node (lf 368645) (lf 3424597) (lf 368645) (lf 368645)) (node (lf 8560081976655523119240) (lf 15705227350) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687948871) (lf 1117020815994978472)) (node (node (lf 83417800140907063963435012) (lf 3195259) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62125695688745) (lf 15906513101) (lf 1007715)) (node (node (lf 981886983818403986) (lf 12080021511) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 999917878962077846) (lf 3227907)) (node (node (lf 93469629776035) (lf 126454038577176) (lf 93469629776035) (lf 93469629776035)) (lf 1144019321196232862) (lf 1144036915530088606) (lf 3424553)))) (node (node (node (node (lf 548883) (lf 3359035) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (lf 6644359235) (lf 1603340847750594596)) (node (node (lf 647199) (lf 3539297) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (lf 1477224663142154308) (lf 13429788191944442740780)) (node (node (lf 10268893331) (lf 1089543) (lf 10268893331) (lf 10268893331)) (lf 11363464596172608782356) (lf 8781650092566125297862) (lf 8389615707)) (node (node (lf 2214846491) (lf 16643981319) (lf 2214846491) (lf 2214846491)) (lf 4094124085) (lf 14698504347) (lf 3293453))) (node (node (node (lf 303109) (lf 3522881) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 126456320278586) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 1612349146651181126)) (node (node (lf 401425) (lf 3342701) (lf 401425) (lf 401425)) (lf 12685025453) (lf 8560262138234951729288) (lf 62129856897071)) (node (node (lf 101715094462613) (lf 14227767301) (lf 101715094462613) (lf 101715094462613)) (lf 12752191654) (lf 1794263) (lf 2089087)) (node (node (lf 14966579355) (lf 14227767313) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 8389304397) (lf 3227927))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 117661971955796) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8412670170696942895236) (lf 128108608659625)) (node (node (lf 10403111059) (lf 3506547) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 1679437) (lf 1076488969238724782)) (node (node (lf 10404224882845128286226) (lf 16912449541) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11511308765289616048152) (lf 188022797295686) (lf 140754603065534)) (node (node (lf 88521156264080) (lf 16912449553) (lf 88521156264080) (lf 88521156264080)) (lf 8523341871) (lf 69825364451407) (lf 3457315))) (node (node (node (lf 630829) (lf 3359063) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 139652339056726) (lf 1400875) (lf 1400875)) (lf 113812943986883) (lf 131407411765419)) (node (node (lf 117110136283283) (lf 3342715) (lf 117110136283283) (lf 117110136283283)) (lf 7583703085) (lf 5436465223) (lf 2039929)) (node (node (lf 1946378261) (lf 13422362631) (lf 1946378261) (lf 1946378261)) (lf 34638576115739) (lf 136903762043081) (lf 3326211)) (node (node (lf 29140078338083) (lf 138548666662936) (lf 29140078338083) (lf 29140078338083)) (lf 4228325409) (lf 778273) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 125356405981236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1614019) (lf 130307766132901)) (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 16644915320) (lf 3288703013) (lf 3288703013)) (lf 119310502125765) (lf 139104127639757)) (node (node (lf 14429642899) (lf 1089553) (lf 14429642899) (lf 14429642899)) (lf 103916265447589) (lf 62127843418185) (lf 8255135803)) (node (node (lf 2080595991) (lf 17046683655) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 1024091) (lf 3244303))) (node (node (node (lf 1351813) (lf 3490115) (lf 1351813) (lf 1351813)) (node (lf 15503515811) (lf 138550948364346) (lf 15503515811) (lf 15503515811)) (lf 112713432342723) (lf 1612349146650951718)) (node (node (lf 1450129) (lf 3342703) (lf 1450129) (lf 1450129)) (lf 15906349229) (lf 1486230763086635074) (lf 69826438291503)) (node (node (lf 101715094446217) (lf 14630469637) (lf 101715094446217) (lf 101715094446217)) (lf 12752044182) (lf 1794195) (lf 69826438225983)) (node (node (lf 8191210140627843104918) (lf 14630469649) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 6376087639) (lf 3424537))) (node (node (node (lf 110512261243017) (lf 3162443) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 15705210964) (lf 92919941079177) (lf 92919941079177)) (lf 47833655337027) (lf 136904835899593)) (node (node (lf 29138736029715) (lf 3408249) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 7315529805) (lf 62129856946225)) (node (node (lf 102814874558611) (lf 139271) (lf 102814874558611) (lf 102814874558611)) (lf 12416524441) (lf 1540282755446259734) (lf 141304291885304)) (node (node (lf 3422855203) (lf 92369177608216) (lf 3422855203) (lf 3422855203)) (lf 11732696719070832476190) (lf 122610245099727) (lf 3227941))) (node (node (node (lf 1679505) (lf 3490135) (lf 1679505) (lf 1679505)) (node (lf 1342104577746755618) (lf 14630649946) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 127007486189767) (lf 129758144315562)) (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 7449731143) (lf 25233924152)) (node (node (lf 270365) (lf 14362001415) (lf 270365) (lf 270365)) (lf 94905178124558541550665754) (lf 119311307448473) (lf 3482023)) (node (node (lf 55528894308389) (lf 109962437656616) (lf 55528894308389) (lf 55528894308389)) (lf 4094042145) (lf 6913040483) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3309887) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 136351522422836) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 129757943210148)) (node (node (lf 1695879) (lf 3539301) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 16912449648) (lf 7315234853) (lf 7315234853)) (lf 128106595147913) (lf 1135037413930598604)) (node (node (lf 13745439023113) (lf 11274616837) (lf 13745439023113) (lf 13745439023113)) (lf 103366442524836) (lf 114912858317001) (lf 8389500989)) (node (node (lf 6375596055) (lf 11274616849) (lf 6375596055) (lf 6375596055)) (lf 4094074925) (lf 6107602973) (lf 3490067))) (node (node (node (lf 188423) (lf 3293509) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 119860189937736) (lf 26940786663461) (lf 26940786663461)) (lf 125907840311491) (lf 131407143297191)) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 129206375243971) (lf 131407411994831)) (node (node (lf 7969822186296669536392) (lf 15435874309) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639541) (lf 186922681532436) (lf 14093884496544365527102)) (node (node (lf 270367) (lf 15435874321) (lf 270367) (lf 270367)) (lf 1135011022429913260) (lf 6376054863) (lf 3162395))) (node (node (node (lf 237585) (lf 3211601) (lf 237585) (lf 237585)) (node (lf 128105521160357) (lf 139652204838996) (lf 128105521160357) (lf 128105521160357)) (lf 56630687899719) (lf 1117020816129425608)) (node (node (lf 29139004497941) (lf 3506553) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 14027432139) (lf 1657386792662171696)) (node (node (lf 120409073901723) (lf 10200743943) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 14564384919) (lf 3162371)) (node (node (lf 87650737709102135901454371) (lf 116558433779736) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866543) (lf 140202699579599) (lf 3227943))) (node (node (node (lf 1417373) (lf 3277149) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 126459138850916) (lf 129205167038635) (lf 129205167038635)) (lf 127008023109831) (lf 62129722662989)) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 14966989007) (lf 141303956054201)) (node (node (lf 10805813403) (lf 15301640199) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 977398781112287384) (lf 3178761)) (node (node (lf 99517145063587) (lf 125355600674856) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969645944864) (lf 6913024035) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 138549740404776) (lf 99517413531813) (lf 99517413531813)) (lf 5033730115) (lf 55531981545509)) (node (node (lf 385041) (lf 3473761) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 139653278580836) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 68726792429613)) (node (node (lf 10256524826167014998022) (lf 3539327) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 31339638464533) (lf 14966972615) (lf 136904768684216)) (node (node (lf 12684861589) (lf 1917063) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 12765696389844702937114) (lf 3195149))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 117660227125306) (lf 11342766243) (lf 11342766243)) (lf 46734412161093) (lf 61029808365639)) (node (node (lf 1187857) (lf 3506535) (lf 1187857) (lf 1187857)) (lf 12684992683) (lf 8560262142083443769540) (lf 1957999)) (node (node (lf 10330428900450345598984) (lf 12483338298) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819308695) (lf 1794261) (lf 17181941948)) (node (node (lf 14966595743) (lf 12483436602) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 696349) (lf 3277077))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 136352864600136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377247941) (lf 130857387475110)) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 981897982156300482) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 1089648) (lf 50031738724379) (lf 50031738724379)) (lf 8120639529) (lf 118761551593620) (lf 141304358756543)) (node (node (lf 88521357631641) (lf 1187952) (lf 88521357631641) (lf 88521357631641)) (lf 4228341807) (lf 52232909938767) (lf 3522847))) (node (node (node (lf 630789) (lf 3473749) (lf 630789) (lf 630789)) (node (lf 8560118005452542083208) (lf 14362214486) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98530627489893313900199942) (lf 131407546245323)) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703087) (lf 15906480325) (lf 1007667)) (node (node (lf 981886983952621714) (lf 12080701492) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638710399027) (lf 119311441764553) (lf 3260675)) (node (node (lf 1351717) (lf 15704719384) (lf 1351717) (lf 1351717)) (lf 4228358193) (lf 1144036915530023070) (lf 3457321)))) (node (node (node (node (lf 548899) (lf 3391803) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11880144576919061954627) (lf 1603336999258325028)) (node (node (lf 647215) (lf 3228003) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 138553901154406) (lf 3288703019) (lf 3288703019)) (lf 1477220814650114056) (lf 139104127639781)) (node (node (lf 10671562903) (lf 1106053) (lf 10671562903) (lf 10671562903)) (lf 11363446580124630417428) (lf 1712209) (lf 8389615675)) (node (node (lf 2214846487) (lf 16644104312) (lf 2214846487) (lf 2214846487)) (lf 4094124077) (lf 122060489179290) (lf 3326221))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 15503532199) (lf 15704997946) (lf 15503532199) (lf 15503532199)) (lf 97926090784102505085681668) (lf 1612349146651181094)) (node (node (lf 663569) (lf 3211631) (lf 663569) (lf 663569)) (lf 15906250925) (lf 8560262142083443769480) (lf 69826572574799)) (node (node (lf 119307280507029) (lf 14228168788) (lf 119307280507029) (lf 119307280507029)) (lf 12752191638) (lf 1761475) (lf 69827243663455)) (node (node (lf 12819095703) (lf 14228267092) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 8389304349) (lf 3277079))) (node (node (node (lf 79790579942186610048679940) (lf 3457353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145800) (lf 119860995244116) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8412670172895966150788) (lf 136904835915977)) (node (node (lf 1237139) (lf 3539315) (lf 1237139) (lf 1237139)) (lf 11879702695) (lf 7315497035) (lf 1144045712696787118)) (node (node (lf 10404368998033204142098) (lf 16912523388) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622761) (lf 1540282755446259734) (lf 140754602934462)) (node (node (lf 1335331) (lf 16912621692) (lf 1335331) (lf 1335331)) (lf 8523341855) (lf 69825364451359) (lf 3522851))) (node (node (node (lf 9887797121271134814212) (lf 3408215) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438747504683) (lf 125358956118106) (lf 32438747504683) (lf 32438747504683)) (lf 118210990497987) (lf 130857723322570)) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (lf 7583703081) (lf 6376005711) (lf 3080313)) (node (node (lf 237595) (lf 13422878792) (lf 237595) (lf 237595)) (lf 67624193450027) (lf 119311441666201) (lf 3350935)) (node (node (lf 55528894275619) (lf 139648178307096) (lf 55528894275619) (lf 55528894275619)) (lf 4228259873) (lf 6376005665) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 128108474179749)) (node (node (lf 1695889) (lf 3424613) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 16913350780) (lf 4094042157) (lf 4094042157)) (lf 128106595147973) (lf 139104127639725)) (node (node (lf 14429708439) (lf 1187973) (lf 14429708439) (lf 14429708439)) (lf 103916265447573) (lf 7583965261) (lf 13946306041455445753914)) (node (node (lf 4228112411) (lf 17046757502) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 745501) (lf 3260687))) (node (node (node (lf 1613957) (lf 3178821) (lf 1613957) (lf 1613957)) (node (lf 15503581351) (lf 139650460008506) (lf 15503581351) (lf 15503581351)) (lf 117111478853827) (lf 131407277777095)) (node (node (lf 1712273) (lf 3375473) (lf 1712273) (lf 1712273)) (lf 1433647) (lf 1486237360290627659) (lf 13503521126143398363182)) (node (node (lf 6789122479188201341064) (lf 14630821978) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 981902380739608722) (lf 1720444884832075870)) (node (node (lf 1318945) (lf 14630920282) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 6376087631) (lf 3473689))) (node (node (node (lf 6198790635083801870468) (lf 3195211) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 14227996756) (lf 128104447402149) (lf 128104447402149)) (lf 56629748359235) (lf 136904835899561)) (node (node (lf 46730922074131) (lf 3424633) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 630853) (lf 62129856716849)) (node (node (lf 120409073885339) (lf 1187847) (lf 120409073885339) (lf 120409073885339)) (lf 16711622825) (lf 1540282755446259734) (lf 17249059068)) (node (node (lf 6644080675) (lf 98966247473176) (lf 6644080675) (lf 6644080675)) (lf 12819325103) (lf 140202699612375) (lf 3309861))) (node (node (node (lf 1286277) (lf 3539287) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 136354072559706) (lf 129204361732267) (lf 129204361732267)) (lf 127008023060679) (lf 130857655943338)) (node (node (lf 6641530511650192507012) (lf 3473789) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 7449862223) (lf 25233924152)) (node (node (lf 4093878293) (lf 14362402902) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550600218) (lf 136903762026649) (lf 3514795)) (node (node (lf 55528894341157) (lf 116559507521576) (lf 55528894341157) (lf 55528894341157)) (lf 11806195463340117327904) (lf 6778806339) (lf 3391789)))) (node (node (node (node (lf 1335443) (lf 3326271) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 138550545711156) (lf 56628003266595) (lf 56628003266595)) (lf 46734143692867) (lf 127558718357668)) (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 17046683760) (lf 7315365933) (lf 7315365933)) (lf 128107132035269) (lf 1135037413930598572)) (node (node (lf 31337759301653) (lf 11275378728) (lf 31337759301653) (lf 31337759301653)) (lf 103366442524820) (lf 114912791199888) (lf 1711436586065690684)) (node (node (lf 6375858207) (lf 11275477032) (lf 6375858207) (lf 6375858207)) (lf 4094074909) (lf 8389353549) (lf 3522835))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 125357748158536) (lf 31338833174565) (lf 31338833174565)) (lf 125908377182403) (lf 130857454854342)) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 129207314784459) (lf 131407411994799)) (node (node (lf 7969822190145161576584) (lf 15436128358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 14564368581) (lf 1720444884026638398)) (node (node (lf 2214830105) (lf 15436226662) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913244) (lf 8523604055) (lf 3195163))) (node (node (node (lf 368657) (lf 3342673) (lf 368657) (lf 368657)) (node (lf 128104447385737) (lf 119861129461846) (lf 128104447385737) (lf 128104447385737)) (lf 47834057990211) (lf 1117020816129425576)) (node (node (lf 46731190542357) (lf 3539321) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 13758980293) (lf 13577312605488510795824)) (node (node (lf 120409073868947) (lf 10201653272) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 14967038103) (lf 3187075)) (node (node (lf 11208532131) (lf 117657945423896) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 140202699579551) (lf 3309863))) (node (node (node (lf 1679517) (lf 3318163) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 15705342052) (lf 102816082649251) (lf 102816082649251)) (lf 7896134315035445444742) (lf 62129722662957)) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 16040730831) (lf 136904835801273)) (node (node (lf 10537361557) (lf 15301927012) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 1117012018962530456) (lf 3211529)) (node (node (lf 125905424130211) (lf 126455112319016) (lf 125905424130211) (lf 125905424130211)) (lf 1441185969377509408) (lf 13060754226330580041762) (lf 3375413))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 139649252048936) (lf 125905692598437) (lf 125905692598437)) (lf 6644342851) (lf 59930162274341)) (node (node (lf 647185) (lf 3490145) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 15705358438) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 40136939708425) (lf 13429734148748914294828)) (node (node (lf 10256777027746147745798) (lf 57349) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 33538661720085) (lf 16040714439) (lf 1153058409375531192)) (node (node (lf 846764701413228692) (lf 917511) (lf 846764701413228692) (lf 846764701413228692)) (lf 104466155389082) (lf 14967070923) (lf 3244301))) (node (node (node (lf 73733) (lf 3473729) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 119859250413626) (lf 127004935774371) (lf 127004935774371)) (lf 55530505183301) (lf 61029808365607)) (node (node (lf 139273) (lf 3539303) (lf 139273) (lf 139273)) (lf 15906218155) (lf 7969930299079227113608) (lf 69826572574823)) (node (node (lf 10330428900450345582600) (lf 13422362629) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12416508055) (lf 1745091) (lf 16980476092)) (node (node (lf 10671579287) (lf 13422362641) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 1024077) (lf 3162391))) (node (node (node (lf 1630343) (lf 3375433) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218145828) (lf 138551887888456) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7822338331541218279556) (lf 136904835916005)) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 1053955576194228418) (lf 1144045712696983758)) (node (node (lf 50031738740763) (lf 16643981317) (lf 50031738740763) (lf 50031738740763)) (lf 8120639513) (lf 1761367) (lf 140203773386943)) (node (node (lf 88521290514576) (lf 16643981329) (lf 88521290514576) (lf 88521290514576)) (lf 4228341791) (lf 69825364451415) (lf 3359011))) (node (node (node (lf 368669) (lf 3490133) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 136353804124246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98531217785703672605851654) (lf 131407546245291)) (node (node (lf 99516071190675) (lf 3277179) (lf 99516071190675) (lf 99516071190675)) (lf 3288703017) (lf 1062963875027697860) (lf 811059)) (node (node (lf 1286173) (lf 12482723847) (lf 1286173) (lf 1286173)) (lf 34638710399003) (lf 136903762043093) (lf 3285391)) (node (node (lf 29139809902627) (lf 10201464856) (lf 29139809902627) (lf 29139809902627)) (lf 4228358177) (lf 1144036915261587614) (lf 3506473)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440955) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277955) (lf 1603340847750348836)) (node (node (lf 9961593105864873607174) (lf 3309923) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 139653412798566) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154248) (lf 130307900350669)) (node (node (lf 14429659287) (lf 139269) (lf 14429659287) (lf 14429659287)) (lf 11363464594523139899412) (lf 5436465225) (lf 8523833435)) (node (node (lf 4228128799) (lf 16912449543) (lf 4228128799) (lf 4228128799)) (lf 4094124061) (lf 745557) (lf 3162383))) (node (node (node (lf 1122437) (lf 3391811) (lf 1122437) (lf 1122437)) (node (lf 11745419427) (lf 12483166266) (lf 11745419427) (lf 11745419427)) (lf 97926681079912863791333380) (lf 13208364209366475784230)) (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 8560262142083443753096) (lf 69826572574767)) (node (node (lf 119307817394327) (lf 14362001413) (lf 119307817394327) (lf 119307817394327)) (lf 12349390998) (lf 1761427) (lf 69827243663423)) (node (node (lf 14966579351) (lf 14362001425) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 12839492371139302883356) (lf 3375385))) (node (node (node (lf 79791760533807327459983364) (lf 3490121) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218129416) (lf 125358553464916) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8412670172896167501956) (lf 136904835915945)) (node (node (lf 1269907) (lf 3252619) (lf 1269907) (lf 1269907)) (lf 12819243183) (lf 5436448837) (lf 1144045712428351662)) (node (node (lf 102815008792731) (lf 17046683653) (lf 102815008792731) (lf 102815008792731)) (lf 12416622745) (lf 188022797295638) (lf 140203706269886)) (node (node (lf 2617548835) (lf 17046683665) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 69825364418639) (lf 3178789))) (node (node (node (lf 1286289) (lf 3424599) (lf 1286289) (lf 1286289)) (node (lf 1342097980676988962) (lf 126458467762266) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 127007083520195) (lf 130857723322538)) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (lf 91882494582086001678942224) (lf 7449747535) (lf 25233924152)) (node (node (lf 2214830101) (lf 14227767303) (lf 2214830101) (lf 2214830101)) (lf 94902964506261946789871642) (lf 136903762043033) (lf 3416479)) (node (node (lf 29140078370853) (lf 98967321215016) (lf 29140078370853) (lf 29140078370853)) (lf 4094107697) (lf 663585) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3244351) (lf 1204359) (lf 1204359)) (node (lf 25841275035683) (lf 15704948788) (lf 25841275035683) (lf 25841275035683)) (lf 1630403) (lf 130307497435301)) (node (node (lf 1302663) (lf 3457381) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 17047568510) (lf 7315267629) (lf 7315267629)) (lf 128107668906183) (lf 139104127590605)) (node (node (lf 7895918115861830975622) (lf 10200743941) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973625493) (lf 7583965257) (lf 2072701)) (node (node (lf 6375596059) (lf 10200743953) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 6107603021) (lf 3293455))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 116561655005256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907571876035) (lf 131407277777063)) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 120410416455883) (lf 13503584176538181550126)) (node (node (lf 7969714099905612644488) (lf 15301640197) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825639465) (lf 1744981) (lf 1720444884832075838)) (node (node (lf 2214846489) (lf 15301640209) (lf 2214846489) (lf 2214846489)) (lf 139100905971869) (lf 8523604059) (lf 3490073))) (node (node (node (lf 7379382255801213173892) (lf 3342667) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 136353669906516) (lf 128105521160359) (lf 128105521160359)) (lf 47834058006599) (lf 128108474212521)) (node (node (lf 46731190509587) (lf 3449251) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 7315497029) (lf 62129722499121)) (node (node (lf 102815008776339) (lf 1105937) (lf 102815008776339) (lf 102815008776339)) (lf 16711622809) (lf 14967054551) (lf 17249059064)) (node (node (lf 3422871587) (lf 102264782405656) (lf 3422871587) (lf 3422871587)) (lf 12819325087) (lf 140202699612367) (lf 3162407))) (node (node (node (lf 1417349) (lf 3391835) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 138553095848026) (lf 102815948431523) (lf 102815948431523)) (lf 127007486173379) (lf 1941613)) (node (node (lf 7822122132367603810436) (lf 3539325) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 14027448523) (lf 141303956185305)) (node (node (lf 237589) (lf 14630469639) (lf 237589) (lf 237589)) (lf 94905178115550791936065562) (lf 136903761928345) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 117659019165736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969646010416) (lf 6778806307) (lf 3457327)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 139650057355316) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 55530236715075) (lf 129757741613220)) (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651620) (lf 138555109113976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107668906181) (lf 1067481769849749676)) (node (node (lf 18143619751945) (lf 12080021509) (lf 18143619751945) (lf 18143619751945)) (lf 101167217803412) (lf 114912791167120) (lf 141304224653501)) (node (node (lf 86441664369572614550798358) (lf 12080021521) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107765) (lf 8389353501) (lf 3178773))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 126457259802696) (lf 26940786663433) (lf 26940786663433)) (lf 117111747322053) (lf 130857454854310)) (node (node (lf 1812127763) (lf 3506545) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 129206509461699) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 1916933) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 14564368533) (lf 14093884496544365527102)) (node (node (lf 2214830105) (lf 1916945) (lf 2214830105) (lf 2214830105)) (lf 1135011022429847708) (lf 6376054815) (lf 3244315))) (node (node (node (lf 630801) (lf 3375445) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 125358687682646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151012419) (lf 1049465172316979368)) (node (node (lf 46732801155093) (lf 3162491) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 15906480331) (lf 1657386792661942320)) (node (node (lf 837756402579759250) (lf 11274616839) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 14430036119) (lf 3195139)) (node (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 17114325167) (lf 1144036915530088654) (lf 3375401))) (node (node (node (lf 1679533) (lf 3375457) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 15301738596) (lf 129204361715875) (lf 129204361715875)) (lf 8486430125394151096454) (lf 68727060930637)) (node (node (lf 47830433718291) (lf 3441023) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 13893198023) (lf 140754200363224)) (node (node (lf 12684861595) (lf 15435874311) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 1117012018962432152) (lf 3227913)) (node (node (lf 99517413499043) (lf 15704850472) (lf 99517413499043) (lf 99517413499043)) (lf 1441184869865881632) (lf 1876069) (lf 3391797))))) (node (node (node (node (node (lf 286739) (lf 3178809) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 102266661453876) (lf 125906229469349) (lf 125906229469349)) (lf 5033746499) (lf 1603340847750594628)) (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (node (lf 1053944579064430763) (lf 15435956326) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120437257) (lf 13429788193594314162220)) (node (node (lf 10256777031044682629126) (lf 1105925) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11363464596172608782372) (lf 16040845519) (lf 8523849851)) (node (node (lf 1302559) (lf 1106032) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 14967070875) (lf 3260685))) (node (node (node (lf 172037) (lf 3506497) (lf 172037) (lf 172037)) (node (lf 11745435815) (lf 125356808634426) (lf 11745435815) (lf 11745435815)) (lf 55531042054213) (lf 61029808136231)) (node (node (lf 270353) (lf 3309933) (lf 270353) (lf 270353)) (lf 11879686309) (lf 8560226109437932765320) (lf 62129856897103)) (node (node (lf 84122774184073) (lf 13422862408) (lf 84122774184073) (lf 84122774184073)) (lf 12819161239) (lf 1745043) (lf 140754468831420)) (node (node (lf 12819095707) (lf 13422960712) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 1024029) (lf 3211543))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 10920688686960707141640) (lf 139651399532616) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8412634141899923931268) (lf 128108608659657)) (node (node (lf 1220755) (lf 3473779) (lf 1220755) (lf 1220755)) (lf 91277957943850287122169894) (lf 1053962173263995074) (lf 1144045712696983726)) (node (node (lf 50031738707987) (lf 16644087928) (lf 50031738707987) (lf 50031738707987)) (lf 66524279021593) (lf 52232641372183) (lf 140754603065566)) (node (node (lf 88521290481808) (lf 16644186232) (lf 88521290481808) (lf 88521290481808)) (lf 8523341883) (lf 52232909938719) (lf 3391779))) (node (node (node (lf 630813) (lf 3539285) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 138552827412566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217821735768159698950) (lf 130307900137643)) (node (node (lf 99516339626131) (lf 3309947) (lf 99516339626131) (lf 99516339626131)) (lf 62125695672361) (lf 1695823) (lf 203417839222834)) (node (node (lf 2214830107) (lf 12483354682) (lf 2214830107) (lf 2214830107)) (lf 67624059232283) (lf 119311441764505) (lf 3293443)) (node (node (lf 55528088969251) (lf 136349643374616) (lf 55528088969251) (lf 55528088969251)) (lf 4228325425) (lf 778321) (lf 3522857)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 130307766132933)) (node (node (lf 1302673) (lf 3375461) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 1917040) (lf 7315234859) (lf 7315234859)) (lf 1477224663142137864) (lf 130307900350637)) (node (node (lf 10671546515) (lf 1187845) (lf 10671546515) (lf 10671546515)) (lf 11363464596172608667668) (lf 7583965263) (lf 8523833403)) (node (node (lf 6375612447) (lf 16912539772) (lf 6375612447) (lf 6375612447)) (lf 8389107771) (lf 745549) (lf 3211535))) (node (node (node (lf 1220741) (lf 3424579) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 136351925076026) (lf 127005338427555) (lf 127005338427555)) (lf 97926681115943859833552900) (lf 1612345298024710182)) (node (node (lf 1319057) (lf 3309935) (lf 1319057) (lf 1319057)) (lf 15906218149) (lf 1663051) (lf 69826438291535)) (node (node (lf 119309428007063) (lf 14362386518) (lf 119309428007063) (lf 119309428007063)) (lf 104465954029718) (lf 1794243) (lf 69827243532351)) (node (node (lf 14966841503) (lf 14362484822) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 1826911) (lf 3408153))) (node (node (node (lf 79791760605864921497911300) (lf 3539273) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 126458065109076) (lf 101716168335525) (lf 101716168335525)) (lf 1630279) (lf 128108608430249)) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 663629) (lf 62129856946257)) (node (node (lf 120407194837147) (lf 17046741118) (lf 120407194837147) (lf 120407194837147)) (lf 16711622837) (lf 188022327394326) (lf 141304359002361)) (node (node (lf 2885984291) (lf 17046839422) (lf 2885984291) (lf 2885984291)) (lf 69823216705567) (lf 69825364418591) (lf 3195173))) (node (node (node (lf 1417361) (lf 3473751) (lf 1417361) (lf 1417361)) (node (lf 1342104577880981547) (lf 15705260122) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 118211393167559) (lf 1071986469458493610)) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (lf 97318457409680) (lf 6375989319) (lf 25233924152)) (node (node (lf 4093911069) (lf 14228185172) (lf 4093911069) (lf 4093911069)) (lf 94905178124558541550665770) (lf 136903762026697) (lf 3449251)) (node (node (lf 55528357437477) (lf 102265856147496) (lf 55528357437477) (lf 55528357437477)) (lf 4094107681) (lf 193520355377184) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3277119) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 12080513076) (lf 56627600613411) (lf 56627600613411)) (lf 1663171) (lf 129757943210180)) (node (node (lf 1433735) (lf 3506533) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 16643981424) (lf 4094009381) (lf 4094009381)) (lf 119310502125705) (lf 139104127590573)) (node (node (lf 1253401) (lf 10201636888) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 101553901283135817486237712) (lf 8389615677)) (node (node (lf 4228112407) (lf 10201735192) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 8389353557) (lf 3326223))) (node (node (node (lf 73735) (lf 3227973) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 117661166649416) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 128108608413863)) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 129206509478091) (lf 140203773485287)) (node (node (lf 7969822190145161576596) (lf 15301910628) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825639449) (lf 5704818709) (lf 1720444884831944766)) (node (node (lf 2214846489) (lf 15302008932) (lf 2214846489) (lf 2214846489)) (lf 851282596235411612) (lf 6376087583) (lf 3522841))) (node (node (node (lf 7379454313395251101828) (lf 3178833) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 138552693194836) (lf 128104447402121) (lf 128104447402121)) (lf 56630151028807) (lf 136904835670185)) (node (node (lf 46732801122323) (lf 3473785) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 893005) (lf 1657386792662171728)) (node (node (lf 120407194820755) (lf 1187975) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 14564384967) (lf 17249042680)) (node (node (lf 6644129827) (lf 109961363914776) (lf 6644129827) (lf 6644129827)) (lf 17114325179) (lf 140202699612319) (lf 3211559))) (node (node (node (lf 1679493) (lf 3195229) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 139652607492186) (lf 129204227498147) (lf 129204227498147)) (lf 127008023044291) (lf 68727060930661)) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959840803) (lf 14027448519) (lf 141303956185273)) (node (node (lf 499741) (lf 14630838362) (lf 499741) (lf 499741)) (lf 105016045559979) (lf 1117012018962530504) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 119858042454056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969646010400) (lf 6913024067) (lf 3178801)))) (node (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 10847144907794660253702) (lf 109963645616186) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 55530505150531) (lf 1062977070777794724)) (node (node (lf 1695919) (lf 3424615) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 139654620758136) (lf 11879686315) (lf 11879686315)) (lf 119310502109321) (lf 1135037413930401964)) (node (node (lf 10330428900450345598996) (lf 12080685108) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366241058964) (lf 114912656949392) (lf 17181941996)) (node (node (lf 10805829783) (lf 12080783412) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 696397) (lf 3195157))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (node (lf 31338833174537) (lf 15705112648) (lf 31338833174537) (lf 31338833174537)) (lf 125907840344261) (lf 127558852591782)) (node (node (lf 3422740499) (lf 3539313) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 129207314800843) (lf 140203773485231)) (node (node (lf 1269787) (lf 1917061) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 14295802005) (lf 141304358887647)) (node (node (lf 270365) (lf 1917073) (lf 270365) (lf 270365)) (lf 1135011022027194524) (lf 8523604047) (lf 3277083))) (node (node (node (lf 237573) (lf 3391829) (lf 237573) (lf 237573)) (node (lf 8560118009301034123428) (lf 126458199326806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687883331) (lf 1117020816129196200)) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 14027432133) (lf 1657386792527724592)) (node (node (lf 981871590655615122) (lf 11275395112) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116994424494424216) (lf 122609976533143) (lf 3219847)) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (lf 17114325151) (lf 1004422578034032798) (lf 3408169))) (node (node (node (lf 918828892453732484) (lf 3408225) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 136354743648356) (lf 129205167055019) (lf 129205167055019)) (lf 8486466154191170060422) (lf 68727060930605)) (node (node (lf 47830836387863) (lf 3473791) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 14966972619) (lf 140754200363192)) (node (node (lf 10805813397) (lf 15436144742) (lf 10805813397) (lf 10805813397)) (lf 104466222637226) (lf 1794139) (lf 3326217)) (node (node (lf 125905692565667) (lf 11275206696) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 59930162520133) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p2443930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa40138025024a1ebc3d8876d0ede1ff4411830b123a2e641e083f7070e0d9c49083a715ca1c1c4a6475f83220d9459c87bb0ebe1e9c0008905020d2f565b58b02977716fc39d4bb98a5224c21b2c1c106ca2fdc4a24b23805600a45a24ab18882185a1f6c34517a90d960e080fb07da0f045cc836512391e3e55887fe86cb0f0409f833717e60e1c1b28bb887db2fac0e0819101f62eec1f6894d0f1e2c3e199802b004a0cdc1a0891d12322c2411586ff1272195c492890d961e116459188a28f1f2eec487890700461d3c4a48941066e0d0448e891916122e641158223044e0f7c1eb893901422484273838f0f1e1ddc434889b161e2d7c2d089290ade249422c854915a216c4498478f80be24340008905103e0fe4171808d0f1e1d7c3dd859102950fb607d819103820fb45f54b338d4a2c4e2f88628961f084c11586570ca624e4492893508b21fd62f8862e8fdf15bc58943ed97760cdc1a0891d12322c245cc8c09045624e4109891d066601844868003120a23dc47d88fd0eee1db43b7881f10fa202c44f806307da0fe44a085bb05c61a942f7850f011a18ac3c786e50ebe2c3c1b74765970a24a21f6c3870632081c49a894104e317c4352862a80c723f43b7886d11ee1ddc43e881f00c6017c4868001120a24840a48b330f721eec3df84e70eb61d7c3b288570f1e1fbc04686b104e20fe417185bb0bde145c163c4590a9109c647f87710fea018400183ed04e20b1a5ddc027004a04943d687b10f661ddc3b7877111ee208c3f1884b17762e8448e8bf3180e303c4a64c11845618f25d0c02b00520094584834f04261bfc5d1824917422492607c13f070e2b94490838f181b1c8c4a44c07804a009c09287ad0eee23dc3d8876f1046301c1fd4c0b929a30262dd8736977704fc1fb83fb180e25343a7894917760e3c1eb8920980f017c4868001120a1cdc39a85cd0b8a0aec5db4c0597ae1f7a5fbc34517ed300e39a8c0191ee2ffe3bb88cf0dd52ff62ec8bfb8d821d1a5fcc4730c752fde013802517a92fd61158b7097e700a40138025024a0c3c5f8cbdd0f5d2fae02f81910002241408387a70ebe1eec0a58beb12592fbe16b80a097db1dbc4404adb95b623da5f5c5210b1a24a25f4c44f0c512f9e1a7870097cb2f744104be38f6a2f863b988d90ddd2f7e2df85ef09da1cca5d1c029004a195c5d14bdd91de1ff25edcb750e652f6628a894097af23bc4484bd58dde04945e9c8d917a3221c3da4b598dda1a945ac4bcf978a1bb25e6c8f9103d2f2e3768bc98ede234a5e3c8df0f712f164698bc391aa208a5e0c65716bd2efe39b84f30e692ef61c3872297770e1c1c78bb9870224825dbc08d02961e3c5dac8e30f752ce602f800116712ece33b8b0097632ea43fd4baf8dde2d5c39b4bad8a9213c43994bab8d561cca5d4c77711ee1cda5d3c70b0e0e24841eb894c84870d4c1218918974b0eb41c04ba3849224625d0c48b12322e7e22c822b12712e76450862a973714e44944b99869e0caa5cbc7710fc52e5634b807e972723445c8c8ef11d92e3e2b28702971b0d4c5c34b8b8aca1c025c4c24915e32bc447b4b8784560cb25c2c02b004e14e25c1c5690df92e062da873696ff24640148025163e09225a1cb430fc52df6586830696f70e241b748058eea20125bcc85f0eda2dde46886ee96eb2d5c3774b738de2234447787fd06152dc61a5832c96df1dcc4324b6d8a2a123c423876d1122182a5b5c53916d3225445d886296cf21945b2c88710052d8e477885e96c31a94247873516aa21125afc3590e052d763058b5b95c220025acc73516af233c5aac8f911ed2d4e33b893496a318a45a7cb05119d2d3657686f09697234c46a88b696932c2c0a54b4788ae18a25a2c5f10c152d0e45d88d696831d6c3f4826c967f24843858948967b243400189051677023411087910fb323343ec4b3982921c440a54b3786de2cd63bb88089667243c48383d507a60282598c777119e1bc2597c2f1165b00a4013830a9657093458fcb1f0fc52ca622084ac964f2c843f24b258c8a1bf2591c48b16431dcc4264b1f8ee2235c3784b1d8d161c8258dc56f0df92c66230854909e618a258bc86d11aa23f258ac4730c7d2106466884096272494588c4590915170e2e184610a912c3e3f5826c961b1bc4575caeb0ff92c2e3df87650fde09b2584c34f06592c1e1788395060d2c1647c889a9607109c3054b018be2182257fc61b0c32138c2224af78a0a2bda57ec6c30a0a028257dc2810ce52be6112864d0c7d2bde16d80a095eb084c0f04af391362bc647c87dc95df137438f4aed91222bae47788d0914322ec4504ae983c61872573c3db0bb61d32572c3d707012b8e210860695c31dc444a4adf95b621a256ec3d70e992b6e3bb885c95b3187430b865304152b5e3fd8ad58eee2b4e4348548957f00340f98abe95a314c42978020959f0ec455d4acd8cda19cc15884dd00fd2b2e1eb837e95931e3c3c1c06b0ebe1e0a563c75b01ae2b163ac800c958713043384ac1801a2afe035875911be1e0255ec89b0c512aee349869100fd2ae633b8ab7873a1c6a55ac00d011a1d74471878e95671e3c0464ab18ede23c2557c6e70dda230447c88ce955b103c3354aab8a5614b40104aa9845618fa553c5250a4e03bc0108aa583f20c72551c0ef0639) (q (ReplayFast.packedGroup 6 0x2c24109824686cf2514031891506ce3092482c3550e0122561ad87008ee70d6c37f4367928a000437186e1005600a40138367112a247418587fd0ee6200244ac94500021b841b388950dee1bd4031891501f6243c483802b004e008c5d38539125203bc09c805704ae2c2244ac02b0052217c43187738eda1dc43ef88950c16250449a8653174224621b3c0010dc625140318915005600a40138367109a247418588030ee621943818573173521364a28063122a03ec01580270e0615cc2ba856d12522494496853910ba1ddc43488f707ce253460785bb0a921cec22784590d4618ec49c43e780c624544a2874f16c225221b3cc1d128900064a283670002018c48a83e718250fa660f862e87cf00ac0128c0480030d9c4a2800107d20cd448c86530c9a195c49a8939124a2504591889111261db43b788b511e22ae44a4874f129a1a9428a86dd07ce2b421f4c33300c624541a4892d0e0615cc2ba8bc31252249442f876d10fe16844a4874f1282253428a8adb0b760fa42f7480796aa23aa1a4c063122a04162b68702800324741b3894500020ccc5dc86f500c6245407d890f120e00a401280231612084c4a0810512320bac12387df0eda217c4488c2900ae04e40778764820b1bd44864001928a0d9c199891d1772018c07d8029004a0004482810516121e94109875b100e0d244a082eb048e1f7c3f2876d0ee622444268c29124a1e5e3cb8940985319443258c16984f015c09d813902fe06840e24bb980c62454381856d177224b21b3c94506ce018c48a8c2586aa308e01580250e0230162ba8bc3124a2f6642f876d108e2f642474bc38ae61d923f0c6750db50d9e4a28bc306ce247403189150052009c3f085730aea24a44928b85180a1684432876d12921dcc43f874f100625044a6830f0a2a2b6c2dd83e50bdd1f8660e8c23125216844a4874f0fc21c0a611cc1d0e06308c3a787e192821f844a64b3d8eee23dc60447e181f600a4012832b065a0f041098ad10fc224644928b3d0491308e4a485910a4624c2610c8ef0fbd2f0e4a28063122a03ec496856d183a14844948c050eda211c01580250e0625046108bc2980b00ac0138c0498431f8460fc2130659307603183551229306e2dd8c0918332c5c2a44bf791aa21b256fcadf0a911f8e47c886886cf0d9c031891506b603ec5fb87010ae624a45c288630ee21f8a5fbc36700c624541ad80fb121e241c0118bb90dea2fdc4a68b9916120f7c109890d0fc2015c09d813902fe07125fbc367177203ec60786f500c624541ad80fb121e241c0118c0911ee1ddc42e8b85125225040778ad10272150c25080569773018c48a835b177225343a789490e062d862b98b609773018c48a835b01f6303c3818adb8ae624a45c28adb18112e9e3f08ba384262c225d0c029004a2ce21b3c92d00c624541ad856d0e020d9c4a6874f0a4225245b0c5a112512ce6175824c86cf24b4031891506b615b438180fb120e008c5cc8b090782084c3f0892512822d841b34b0f960a223a3f0c6510c961f845d14ad18ca6193449a893916461a9444a87350ee223fa40bc1b302751f8649c87e112691fbe3c988ad102d1ed622c862880c7018c4a28345004e009437788d90ee61ed44084797805600945dc476b811a1dac3cb406381f62ce403187ef123a0cdc3f7891d0dc600a4013802515a11fbe3f78b0f004e00945fb87e38fc6212c5d047ef8dc600a401380250fde247419b8ad1861630643fe47ef920e008c5cc8b09069e2e9c4a4874f129a1c3c386892112620eb418c81db15a1090e1fd86d30bdd018e59c806301f6090c3f78b0e981b0e541b847ef8fde306a404c5150bdd1fbe6068b991612084c1a08919045624e41e087ef12921d3c4a0894d18122d8447b89250eee15bc42e87648fdf0f043f78921071e1684494856f124a116460e87771012226c1b886e50c5d30760158025108a122a3f7c3c1005600941eb894d181223dc3bb884510ba2e143f78928981b303460dc337123930361998703161224341a08918921b00ac0128bc10c9a2494486893887c7226c47c8844848703ec59c80ff048607040138025024a1ecc3b887e310962e8448e8bf307c60e1c6064b3d805600943ee87e50eee1dcc47b884d0e6e151c24543e3873a2fca121c2430df207040128027024a1ec43b788230f5a1ddc47b832b07820fdc604894d0e9e0f5c4a4838f1241090e0e08025004e04943d987710fc61ec43b7888110461eb43bb88f70052306c48e8bf3073a25243a78941129a16ec39b85ef0e660f041e483e30a1e1a941958b3d0485306e014802517322c241a783c104261c0c1fb838704920c64129891898331db43d78810982f24e460acb231269304e1998700981f0f045cc4b618056009428a8b60980f1db4602c85f0a712fde3b887b310212fae1e0832a978724945dcc515091d2ce64968aab167224a259fc34f0e052ce62c68bb8955714844964811838204923f3c3ad0e491f866028b228f771dd43f347b98d5e1cca3afc8d50fc10fb60d782d707c10d9e49c823115550d965e187e080c703ec0138025032207041b2875f00c60fb44a2406396721ee43ad881106ce0cdc1a08b0f123a24645848b990456084c49c8063129a0f5c3a78b3e80c70f04387806312821a942dd873a86cf04fc371806100be) (ReplayFast.packedGroup 6 0x35160d783e09a871bb45a7862e9a830c7418c818301e934fe1c78a2a95ff2bfc019861a9187230c3734bef80862fba69ec3530dfd34ee1ee87489a730f7c2ed874a9a6f163451c4b5b83e22d6c6494d3593160282699c58b082e1312698c5f115091e3646f878c96b72d6c1834d2f881e1312696ca730ade28e2587c629161e181a63bc6e718ee1522695c7570e8d348e09a844f1a452ffe5ff88689a530f043a64d278cf60ba436f4d2585e20c1a691c0fb0a9d34861eb833095a723e465a8ad29a3f078c5804d1d8cf6182268dc74f0e8d30f63838c3c9a3319d468bc2eb0dbd224644888ef116a317265ac0b3015a113c22c8cb49a2b0f041974ceb8ade33aa430c8d510c1224e46a88928f6323543d84d0f9a1e23fa689c2eb07f5212646a88489a2314a44d74d0f914218a2686c6d307f5342e35b87469a1317c433b8b729a0f1a8c3364d0581920e02681c4591a0315243148cff914221ba67ec0b3015a255c04984ab095a10cc2404b319662226a67dccdf104933e65998c7f0e6d33de4cb8cb3133d33d643688f099e704d44cb4cf18c9a089431e4cef87820ca2676c6450c7921b646a886d0a9133ae3288b2899d31a944e14ce797c21522594c0b3015a2ca2672c3430de5338e227854899c31b7466fc8bb1171337622c8cdb8a2a122266cc4170985335e09e899699ab191c5584cd38a4226ba668c09300e2007c0ee84c30ce132862da870d19412d9610386490c3521964328b650611333e1e38734999b11645894ccb8d1626fa664c6a508b2331e60c8732991f323c31d4cc58036007c2994cc38c92185a3c8c7910119330622c854e96a32d443754cbf97261baa65ec08d0f2622b43d5810299770cfc3774cb98d6e26fa624c3471892266a65bc6eb138d22164438884996b12944d34cb3815e02b41ad8573194932c60f18c38995f0f5c3a44cad8fc621f2655cc7f0c6132a628a86a50e661b5c47bc8f7194f23e44594ca581de04f25e5cbcb11e1328e3528ca198021cca64fc7530df9327605780ad021a326e1aa813a992f325c1fd47718ee219d445c8c3499330f0464a86d8992f0f0464ac6a30e91324e0f88b00992315b444a4c8f8d461cca646c2390db1322e32286cc991319d43034c87816602b4642c4730c9615a42554c838ad21c0a640c0dd061531fe47e889f91aa227a63ec1f1060e2d6c5814c7b868a1bba63cc06d1226043408880f498ef21ac47788c297db04ec4cb48d397da234a63ac04903e22ce2639c2eb049531c622784a498df0d544cb4c6d8fc6233a635c08f00da31a6066815e98cf023c4ab80cb022931962a68be197c221c2631c34d027931860368913018e03e262fc3d7076d317617586d898b703ec5cc4c59816202b41a98b2a98af14c40ae4c558b5e1a8c3a34c5386a60cb2628c3870e49313e1ac86fe989b06dc2f74c4b90be1822624c0b1015a0ccc5954c4795da1822622c2310c85310e118863e988307044044c3f878e20a60e083f68eeb1dd44144c3d8b761cca61dc1c1023d30e61a78318986f145436b4c358a2a1b7a619c4590c5d30c605880ad04560972617c62b137530b611c83f498571094303441d883a11442454c278cea1c92612c953121e028c06980db1581308e1c3831898431d3c38f4c1d8376036408f4c1387820cc23aec8e30eb9303e0e083fc95932b240464c0b852e0a441fe4c0587c6122255ec4590a2a1b5c45988f915792f6606c83089787037429c4bb9838217ba5d3c6a31743084c3154b9f86722e6e1788389060d1e063c0806a96ff07c45814b798c9e0d1c4cd4b73884e181a5b6c2f50eb52b165b586068eb71d6c5624b6181ba0c2239cc3c70e71214646f88508777103c26d844a87730eec03c83b8864b076c192831c965708ac1324b1189c2137c30b4aef95de130a56dc33b00920492568ca690aca2962553c4710c751ff661087fc921b0ce4377485f95da1baa3b6c2230659018e000806306cf24a45c2885f0eda091e46886ea80c7091c000806306cd212e60087368eef2f2437543e79176212a031c001048e018c19c891c80c70ccc0318915120e008c553436786862462123c0010052009c1b3891d048e1b8c5b9424780020f9c123800106ce247407d8521125a1bbc46788d10eee1db447b87fd165e248419583c107ae302a123c00100c624541a88919048e25023cbc6750c2d1dbe118832c86cf1dbc1b3800100c624543cb86ef11a2235c3b6877110be212c5c289290ae224944868939000203ec196821304562dfa486c02b004a2c423cbc063122a24b42b5892500021bbc46b877110961e5a426cb6311a11dbe1b3800100c6245407d832b07821bbc46888d30eda1dbc42f8823170a24a40778137063606cc1c383f687cf24a45bc8b8486cf018c1a689148693084c31e4247805200941758b2a8003018c48a894506ce0ccc611894500020d9c370802b00520094123891d066a24641a486530cae24d44928b6d12810d2607d894506ce0ccc123891d066a24640318915069224b4381857507ce2f0c492894d10ba16ec3bb88690a922e7c1964247928a0d9c1998063122a03ec48789070046213437a824715a224b45cc8b09121a309a568c0fb128a0d9c199884d0dea091c492802b004e0094290892917b214e2123c029004a2f04614891912822244175876d0fbe))) (q (q (ReplayFast.packedGroup 6 0x190c24a866092df0e54385867712be1e3c38d496b808a010c32149678cd623e435048e983ba23a24b1c35513a5257e0f88b0692b70d544ef495781d2255618e831b055a08324a5c56f1267192c381491385e20cd40f88306921715bc483c6510e0523e633582a50ce523be0e0834107f923a6150820a91cf164451248e583de2c02471c821116a36341fe402192860082470c92f11c1237e49588de91bb252c46e48d5928e2352466c94f1199232e49f88ca9193249c46448c7923e231a462c9171189230e49d88c2918324dc46048bb923622ea456c92311592236499888c8143244c050488b9226222a43dc91110f500fe016803e806b242401a481d80462072164c0311b2d0a7e164829e80af00b402b4053805a014a02ac02d00a90136052804c80970294025404f814a013a026c0370099012e01b804a809f00dc02740a19216028200cc0190141005e00b80a0802b00540504021930e0082470c9730041237e4b7802091bb263c01048d593160082466c9930041232e4c18020919325ac01048c792c60082462c95b0041230e4bf8020918325ec01048bb92be0082456c967004122364bb80209117255c010487b92aa008204bc0970041025604a8020808b011401040438086008201fc03f004100d601a8020903b241c010409981320082020c041004101ae40e806a801b2074006481b903a206a3bfc81d0efd023643d808c8ecf21ec3b34787915a1e1a3b4c8ad0ed11d8e45687628bf723342fd4761919a1d823e8c8cd0fa11ea646687a88f4323343d0477d919a1df2443c8e3111521de471887690a7238c42947eb91c61faa3e7c8e30f9d1e7e471879e9063237c41847e991be1fa23eac8df0fa91e9646f87a48f9723543e547c391aa1f0a43ac8ef1185102e477840a853b23bc14e479b91de1e6a415c8ef10e9202e477880a8f9323e43e4479591f21e523ccc82b0f310676415819c818320ac060480f9056203a3dbc82b0f6d1f0644387c08f17221c3c54871910e21c20ecc8bb03b11c4e472871291172384389483191ba1c4a417c8e90e2520b647387128dcf232c37347f391921b9a3e5c8c50dcd1f2646086e68f8f231c37345fb911617ea3e2c88d0bf5102e416840a8f8720bc20547c19062102a14ec7f3053907663e481d88f371f1c0ec47998f9607623cac7c503b106763e1819c8f271f040ce40c18f3603023c5c799018102363ca808c8f0f1e4c046406b8f1601aa3c2c78500d51da63c3806a801b1da400647678ece00323b1c76300191d863b0800c961f17c4587475980521d626a1c5f11a85307619b8c1c8e731c3c39c470586ba1c126a9c0451aa535763238d5c9b170d746c54afd808a2bf2176c0a905d9038e01380e283eb00a40fa41f7805207da083c039020d040e01c8102843b00ec10e421f8076087a110c03b0441118e01e846288cf00f42334465807a1192216c02b085910ae015842a809b0094026404b804a012a28bc0ab0a2d013e012804e81c3009c0704dd38e0e2ada6e8c7070e69373e3288c829b2f0a846cb429f81620a7a64ec56d193931663268c588a3b02cc28e4481808a120223dc04508f511fe022847e88fb011423e44498066112202bc03f00ad147e059851e8a3702cc28d40f3805e03ca07bc02f01ed03d601780f481f300bc07c41c7815e071a029c03f00a5072605781c880ab00fc02a4af7808a2bda08ac04102291116019844485df02c41774211806208420e2c0af038908d60218234889700cc22544478066111a226c0330899083e018820e841b00c4106420b8062082a697c4db1a5d0eee01983ba9b9b194c38147598be217dc2fc800d03ee1d6446f87cc853f0a7c1774dcb83820cdc1fb4dc980fa0efa6e3c4790c85371625f866a9b8712fc35c866a9b8312fc28448ed91da1bba6dfc051027936f6109844f0c7d36ee33286189b732dd461e47ff91aa1ffa30fc43f0c3d36de346866b09b6185a476c8ed11a136d60d483809b6709e41bf478d8f1a02326d8c4b70cd536be15282849b5b142c2f74dab85320c1a217c48d091e10042174da98b821cda6d3c17506111e26035887b0f1136962e285489b4719d430e48b9917222ec4414da187ce12326b9cd730dad367e383871a9b3b17c452647ef8fde02326cdc77b0ebb1d74006483990f620e241bc8cd106d20d647188349b33195c37f47058cae15d43824d9783ba083a6cac0510265364e22784aa9b23077c1bf4d8f850a0dfa6c6c5ed0dbd362e0288575027523b647788ed0e35362635b874c90d321a43754d878cae15a43824d8585020dfa6c1c2dd1b03084c12e4d7b8832113c6bd4d7f836617ba6becb4f0dd535ee28584a4994f194c37f489b994e226a6bcc657190535de32b870290d3233c47c88690a9935d636c8d738e3635c65c888b49adf10fc30b4d6d870a0dfc0be8acc9ad719d436f469b8d1619b234cc69900fa1a6a41ec8df107935a65278d678d6e29426b2c6090c1a17cc2154d6384560ca26b0c2310661357e03d80790d393576238863e979b2f344344d5b88b235663758c6d0aa1355e2e787369aab0bac1e383f498d30dfc1c183d518d1354e1ea8af69aa31b8c5be4d4f8b7217bc6a6c4e90a91352e03d807d076d351e1aa810d1a9604ec24c8d470e01352e0bf81c51a9306841954d478ac20cac196874307d9) (ReplayFast.packedGroup 6 0x399450d8a6715423a1c37e8573078e0e244f48e8b9812372c744c77512053a1e322865115322a2c742ccc9148939967328e83952a3a06345871e9ccb380471e8e6513da283c50683c7181223f44818bf70eea15242a68e81133a258448e86fd0dfe15cc2b7833313a628240e080ff08aa0fec1fb85930b1e0a4c16f8ac89d0319143288a1308b2282273fc2eb066a0fd2732ce011c7a39944fa8e0712061dd41e3833507120fd41758a629ccb0bc429a8e3d1cca27dc1e383350712302473ec8fd11f6240c3ff880b0eea39d618483711b960fdc0b380b90312052c07187a10f7939961788e65123225741e38389181223f447d890317ee1f2c40587750a9215341b783711b9610240eb8145028e3982739c7ab020539a647d87329ccb0bc429a83c7066a0e2460488fd11f6240c3ff8bf70f96202c3ba8d25061215242a683711b9600a40f280b7007a10240a18e649c8f141423d4e378c8a18ea715c3691c0238f47158a1b153a280c4718aa09c5738f47158a1d143239cc5064e2b8bfa380471e82f11c562a7c4a68991140a29a419e86ef11a2233c5ee88750fc615242a6840907122e7c18481e303ca02dc3b38a950f8a1a2c22c861d0882291a715ce011c7a38ac5008c011c0d38b62b884a29c57380471e895b11fa2f247158e7914e538ae48187751c6e202c5ee82f10a6a0f1c19a83891b960c241b8836f1a4a0fd40a18147039e07b416f8b4181c62d043ce4e0981da150a4adce3d1c0d091e43a824686d338042ee8e3d06c238ac1b48a111506382453f8e0712061dd41e383891b96277c2b9895b0e0138264fc88e39c1239e21b4c5dd06c238ac7008e3d11c638b47008e3d1c8e380471e8e75143a27b448e8961133a28645078e690dd6328446888cf105621d43f18b5505ee0be42a4854d0e6e13c40cb83cd06d21e442c184070ec139ee1e783cd159139e619e86ee9ceb380471e8e75153e281473bc91315d6243273acbb1140239ce70586ef1ce30f1c59ecb3d119d238e7008e3d11c6391e53489f517622832471ce3d11c6391c53b4e6581c61d8c3d148e39c7a238c7328e2d943638b45014e658782399450e89ed1812363647f89030eea337c391871f070e19d450b82eb1b1a0fe2732c3c105e239943e488750ff623ec39b8913140939967388e65140939c62fa85f305e20f045d8894d1322244c19a83890ff62f7459a882106e20dbc1fa814705be0b943b087ed04d939be2b9890491c738f44718a1d13da24744b0899d078e302447e890112062fdc44287750a9a03ec195833312c603fc0e085ef1a9e0fdc1fd838b05be1e3426781770f0139b607d832a9cd31b942f985f5078e302447e88fb11fe2fdc4058cdf1cd21522735c147158139a64ce8961123a1c8c38f83870cea0dc41b78a17028a051c62e876109e20afc3c848e39c7a0bc44718a051cca399e43a8e369ccb257448c82f10a6a17cc2fa83c70712302447e88fb12061ffc405877506e2372c0a1814713a21d6c2b9879d0e02038c19983089cc70bac54d4e618eba397e3d381029cbb1e843c248e39c7a238c716cbb11541238e71688e29cb7145424648e39c7a238a72cc56f1c8b192c37e4e2f8156029c2f748e397621c7c3918675070e0cd454d82eb11c538ae7228e2b1c3638bc3888a6b13ee283c53a8a6f03e23964539833d0712354272ccd1b05b61af41ef89b39366006400a8017111938be7178e3b1cb227cc5058a5505e20cf437788d110ea35a43a34e599c1e163472bc93112ea26c44fb8a7303e20cf43778e2711a139563e488cf121938be7178e3b9c762932729c42d1ca3003441d4e2f9ca227cc5058a5705e2346c7178d698be235a2728c58d13ee283c53a82f11a3638bc2f88a6d1c9f1adc5374e4d8aea2412725c2f110e939262c68a5a9c8f27dc5d88a0e9c8b1d2c715ce2b1c35390e70981489c831d843de4e3f86aa1bfa715ce3d1c56384271ec70f0e2229da715ce011c5629645268bb113e538ae7158e3b8b1a29aa71cc8711202381a715c58d1c5538de47d8e069c6b21d447d4e339c521832718c2f11c5f1b9c40289129c5b2f744894e2b9c0229dc5d889f69c5319d438f4e2785e22f7443a830b1a4a17cc2fa80df01ae0e443ad859f0f0138962f888749c4721d42f88a5e9c43283c2d88a0c9c3f292c2d88a489c3b298435b8a5e9c37288470cc58d1449385e52c8e158b1a29da5d8c3c71762244a709cbb5156538465058e0f8b1a283a706cbdf0b3e2b22705c343067227b2704c8cf16aa381e1e3873692270e244894e058e1e1c345124e019c02380e2da85bb14b5380653485b114ed37fe2c88a729bfb17642ed80189bf713e428184aa9bf30e3c1fa4df7850235b26fac5130a1e2b226f9c1a902bd37c62c88a769bdf110c30e4ded85aa0b640f04deb845e190a6f4c09f09fe19cc47c82829bcf1c2c5154de589f214726f1c9e51a2e27426f0c70914dd377e2c88a6e9bbb27f44f181c106820fda4c5c98b151d376e28a80490919376628386cd1baf026c2f245e1806200bc18e45dd8bc202742ee4dd5813202542f24d978e161c1c5194993835a04524c7c0ad00ad262e33b8a7a930f164453549838b22296a473c97b11ce1c6c1ca897f8b22283a4bdc7090e1628924bbc0ef026d25ce2c8888c886f103c21b896692af006c4ab44958c7a)) (q (ReplayFast.packedGroup 6 0x52c1b8445b867a1bbc4688bdd05e227344c8894d07120c2406e80d7173e079471388cf0fc60f0c1e285291dd229a42dc854d0a92040c22d8e9086030c045cd8f091c162802784c33517353c1e21385389e0b0294054824c9e070aec16182448f8b1bbc4678b550e6e16fc2e0873511a22f74773880b16c607b40f281f100520bc42cf8ea10f122acc43a86b1057e1f14202836f060a14e2774cea115653b865e4880c97370e241808b9b1dd216ec7708f031a493b862bf830117363ba42e085bb078e3b8439a81ed1e0a3c0e40288db1e053c160f28389078e0bc42bf8ee70612035c782880d06e20dbc0a582bf16153c165e48f038dde3bfe2948a649deb106430e4ee98afe381c770c8fd0ffe389c77382f112061dd447d880b078e0e241c883f506e20dbc692830905be3b825cdc2f10afe26644ae8a01078e0e2477486ef0e6a1cdc46885c10b7e2f744058ee706120dc41b780d717610c0618083351735384e4cb8c9d135d2e6e1808e131dea3bfc3988b9b10461c8c1c38f018bd20fda77fc3011dea2e6c47e8e069dfb109c3064ef59dd607c470385bb1dea1c7a77cc3b70e453bd677a868b1df13bee2948a629deb14a452e4eeb9dea0f3c7754ef58afe3bd277cc52914c13bde32886fc97371ffc5cd4e13999e0c0477b85bf0b820f1c47e87ff1dce15fc481877507120fdc1fa80a705d626147094ef78e66240c3ba8ef7079e0e4277bc57f06021ccc77ac8fd11f6202c48187751ddd3bce665871e9de315d47224eef8ffe3b9c17883c707120fd4692830906e20dbc16f82e503ca035c5a44301860216ec776c52913e93b1e06e8dcb17ca0c22180c95d123226641788301078e0e2439b88fd11f6240c5fb880b0eea0dc41b78dcb057e274477483331de21c042b689f50f9615242a681d709e210247634ee992061dd447d880b11fa1ffc1c483c7123226642bf8d2507223bb477443018e6623f45fb88fb10160c041e78eef1de30ccc1788389066e0dc44e881910e0215b42a689f49ddf0c041e787331dd7240c3ba8391871206e41fb43018e6623fc66f88fb10160bc418083910e3e3bac33a828b0db227fa776c39105e20a34775c3c706dd3ba647e87ff1dce23ec40582f1078e0e241b88ee906110c062d187330afe0c0447d880b11fa1ffc48c899905e20f1c1c48371061a3ba605c814b1dc71efc2cf876886033b8c199873311f6202c47e8bf7123226641788301078e0cdc1b889d10e0215b44fa854d1d4202f472f4ee38e6623f43ff8ee71dc62ef46924ee785e20e4c772c0df06113b8e47d880b11fa1ffc4ae899905e215fc1e383891c260c241b8836f01163b8606b81cf1691384e481877511f6202c47e87ff05e20f1c1c4837106de0c241fa80b902960ad4709495b86d2256c3878e7c9dbf006400a80429dbb01241254ea78c36185c0ed8ea69db72ed43f5826d06ea02e40a54ed98d1e187276bc049091d3b5633c85130dad3aee0f885f119261ac475d4ed38dde3b4646888db17ba202c3ba816785e20f1c1c481669d9f07c4766cb0d1a493b0e5eb8e9983e218324adc95b06d13a1e1aa89e89ceb240c3ba88fb101623f43ff82f1078e0e2473a495b92b639f62918a5892b7148c4f9895b0b762ede2948a4897630afc5db416786120dc41fa8dcb07ee02e40b382df01c61e843c8495b85e215fc1e38389066a39f439b43699d320da4708480f901e240a1b4ce9906d2385a471c68b15290da674c83691c7a3b0c4ad88e30b6a292c53a8bb11d0d3a862d1859f0f05395e19e8e2785e23a825d8c6e91cad238e4718ec292b7392471e8bb112b616d45258a731c4e3a1a765c38906113b1e55980bd0eb9389e2da85e91d8e07c44d8897512620bc419d80dd1c4e0c2c3d787fb15b61f2451c85f10ad239145364ec79d7e27725d8cbb114aa3b162c68a72976323fc66f88fd176216d45258ec514d63b1c322865114da29c451c86a51d9314547154ec78f621bf42b6856913ba28e406e85e915b53b1647e87ff12252ec67628bb11d0f3a1c5354ec592061dd447d880b11fa1ffc17883c707120cd41b88d2507ee0dbc1fa8b2d028607940f680a705be09b43f8858f0f113b0e4f98ec18b1a27da75fc56d12093af61e38343175d3aee3058ab309aa1e0a75cc7a9020d1a1e343806b11513ade70586ec9d6b159437e4eb3937225f45644eb191de0d544f54eaf8be21f22756c219042e2ad2755c1e3173d3aa630d86171d4f0abc1054ea585d60fd2751c10d06553a861c88e9f83da0c1a74ec24d049607341104e9b907a20ca74cc52106d13a5e17588ee9d2b145447f8e9399be38ae17586dc9bbb2a3c28a8a3e86d30da47158ddd1c93295c2c68a749bbb385c71e8e011bba3924743ce8114dd392670388fd17921bac2c68a549bbb3a0c6ee8e49149137767008e3d1d0e3a0450a8e811bba29ba71cc41903c6186a6eece811c0238f47498e39147e1bf42ba83c7071230247448ddc9c73116471c85489d27380471e8e391cca1bfc19982f10dd215242a6803d089e000471b86a30e6623f448187ff0f961dd420483c707120fdc69283091b9606e40e980b71cc13a463b187aa9d1f1bfc1aa85789d0f19443228e87147229c46648a6c9d1b2c5c3994e878ca23a1c71c854908b2163451a4e878c8a39962c68a4e9c570da47008e3d1c56) (ReplayFast.packedGroup 6 0x3bfc55588fd11f6240c3ff877516813d6e1e38e7f871239fa5a0c80b0e1e0bc41e38389066a0fdc1fa83091a4a0dc41b78e27037e0b7c05c8b4095571c3c1e38aab0e6d3bfe7ab8efe9e9f13dc28d4eff86760f1c38782f10e6e1cd45df85b50b8225d44d88a7107123d4c77f86ad10461e1c3ff87bf17b20c24068814a811714845334005800a3004500833501153bae30e8e7591d219c20b3c8e90c31022e0458005180229547628005011630045008a550e1e3baa045c0051cea3d3c5008a731eae0cd438789c5131214d4481877511f6202c47e87ff05e2389c1e383890722059c1b8836f1a4a0c240458143028e2d060f28b409eb31d541804f5792061dd47a94f558a261b727a9c3c71ea30e246e54f4f9802001273ac005180214d42bf8a010e1e0cd473a4f4d82e217ba7a5c387184d001638780051c0d3d2641585829e8f01242454f45899e17ba7a1c2330c853d0611683289da318ec53c4005800a16d47688f238a4629ca77fc2f10712372c1b8880b1041396e01e80371cb625a2768c0050b763c6c7968ed087270bc41c94ed18b763c8c19e8e790b7e170429a870f1da1369e3238bf8976317d42f984d71581116e178830906e20dbc06b81951761001638780051c0e16d44ba89b113ee292c53983c708b5001638780051c0d25fe345872487270e4c6d340058b763bb42df85c10e1e25fc2dd8eff000a14a44d648e7891a2692002c59f0b4617042bf870f05e20cf44738e7911a22f744058b2f0f022f1c1e3845b000a052c79fc38906e1116e19e8e7911a22f74387845a9e7b07941854ecb867e32ec06e88d117ba3b2a777c68b0c392f66178839317b13a0e1788e82847b08f43184ed3809612326c6c8d7114218c24bfc9a912da295419e8ed291cf0cf477743018602239c4bf88e7060216846c64f3b872e1c6c147836e9e4f0f1c7904f2586de0dcc17c814a9e430e3c4144ef7933e005400c8017118d2cde756862a91cf0c0459b88e71be12aae2908e0091cf2cdc1808aab066a2cdc18088e7155716444fb486d88b221b2473cb3706c20c046cb83c70b4e1644498897513623c843778a7311ce1fec4028b5511ea3c9439b48e78b2226c44ba89310b4e3ce4178839506c2349471381e515562774793873711f62e4440588e706e20dbc26b8ef69557164455588eb16aa302475f8a5a955716445554f398b222eb62d08a4a92a3293c3528a52896312c442a806b12a2003259bcbad166e39f205ec191017a052a79bc197031a048a79ac19b0b722aca799c2bd04d93cc65da814a9e5f05d4795cb0d06112cde5d68301078e2cdc29189f29e53005c45d4b3786c2365c19a8b36976f005c46a4b37976e15fc17883950b4e3ca4555c5a705e20e5438d85a5166e2aac39b88fd11f624043ff880b110a2cb4692837106de07947178ef78f123bda555c5bb15563cac796c52113593cae2dd85a71e4a3c8e29089709def3bdc3f88f229e5323c447587ff166a2d546928e2706120dc41b787350e6e079405c82bf0b822d22791c08704d92ede19a896d135224a42bf8bb70b4e3c8c793c5bf0b820bc41ca8f2511e223ac3ff8b3516aa0c241b8836f0e6a03445d84f258b7e170417883950e36169459b87830f122acc4538f250e6a23f447d87ff10163bdc1b84f2585e20e5415f86ad06de1a1440687ff12bd2cde1788b36976f26a449482f1072a2edc2dd8c0911fa1ffc5fb8e270612169c78b85a51cbb39740714f239cea1cda790c2f1072a23444678bdd10162d542d383710e6e16942e08ef69e3f073c146826c9e3b1e940814f1b8b763c6629089f49e2f02dc2a64f158a1a17ba789c027004a2042788c10d02713b6e76d8ab29e1f200c5e881209e1b34947138f0b83ca2b02784c0bd0a993bde1788e2706121da405c87bf02953bbe5868e56975b16841804b379c4e0a3c59b87fa96172eb40f28b0a975b0bc4773830901ae052a5cdc5cd17590da6278854886030da41808b9b143936362918a0a9737286c4f683c70e1e2e6c6c687369dc710a45644e91942e1a945094b9b8b7614a45064b1d884e122a4adc5f50be61d72312c5bb0a990c06178836912b60c045018aa10c4a27a419d83c71d051f160ef82828c4b280c19a870f140615fc3128a9d078e3afc5338c0911fa23ec481880b0eea0e4477746258e1e27244c686ef11a22f741e3845b8f8a2e7a180c95b05e20da4180870f140a2a5422d89eb067603743128bdd10421c8c1c38b9a8c4b0c24185838703e22c74541445b8e1e2a5450286e10c4a2a7c19a838905e2116c2ba8e45151a3a045418e2916b531f606f80d70f021e143ad877d042e0134124445b948e31f422d46258e1e2a54502833d0dde23445ee891308b73a0454143018602281419a82f108b618944f58e8387123b1a731c5751ded116e502845b153e27344c8894d05e2398c534862513d603741c483c3078a070418487fb10062f743f188851042353c47785a30b3e1e3417287808c4b281422d8a9f06aa1c0437f8575148e18940f88e339d062a0a312c38905e2349440087fb15c2337c5cb87c90c4a2a0c2138e328c4b191454d8a8d05d6145412286250db9398e17883891d7e27ac06e830917ba20845cdce6311dd116e4e6894d05e215fc19e86ef11a2236c5ee880b0eea3b9c71383890612035c771845b0722)))) (q (q (q (ReplayFast.packedGroup 6 0x3f562f386d6991b1a942f887070cee23f447d88ff1126227c5c88cdf1602181c5918271191a1c6c7768297039a134c0bb87890fa6374c0fa4fd38f063f3a44dc6a50cee0b0415c827111361b627e8c5d90d821d327e7c4ef03362aca7e6c22b06a6098a7e5c0d105ea0c227e4c65500a212a27e3c017003201027e2c5c90f713b3e19e8ece9f8700bc01985429f83037465d8aeb95d60c227dfc6ab08aa331a7deccbf0e353eee0e981f69f7303ec6324f0f804e00940008b2d1e1e24527dbc7b710e53ed633b86de8d0b135c3c486849f1b035c7c64fb38b36167473d4fb1828e050c0714faf85c60fd25b0c33716c13eb615883b69f57104c27e847a96cf2d9c29c4fa98e661a945424ee186de3b843764fa78832033c29c4fa595c21f1a776c0ab1dd93e8e38783cd0d5a1cd25cac69517293e8678281f113693e7e3458031006618727cec2f101ae051c3c54f9b807a00e42a74f998f1a3e5e3bc804c9f2b2b1c3c04f93885219e474c4f9189a62b027c7c3891d4908ee4898a6a80af015c11d85a10b22282c2918a0e9f133d7c7c0c5a70b4a1e027afc3971eb319fc38d4c8d84e219dc6468b0099f30aec161824a8d6722c4359423b80ae287450d8f59142e08ec2da85bb1f110fbe4e989631ed908ee4f682eb078e1c3c4ce89610e6e23f447d88ff12062fdc4058cdf0eea3e2c4e98f81066608ec2418515131e30d436e86750d461ab43558a150cda09a467c81b303720fbc7af879106de28343d482f91f1b040c2a64cf998a20fe211dc333078e0bac387873712061dd47c589d311fe337c47d880b11fa227c449899d12c2247450489331eda284c50886a51f0a33e42f88ed504e2317436e823b0cf62d142008f8d03720fe41c687810eb60be43e54f8d8a1e08646fa8ead071a050417c83709f030f1c387873712061dd447f8cdf13da0bac4ce8961123a0fd41fd838d071606e47c08515186a1b7433a86a30d5a1a943558a1514262acc336878311d219e450886450c313e061e3870f0e6e240c3ba89ed05d60fec0dc83f507160e347c589d311fe337c47e875f133a258448e8a091f021b742898df50f061dec026824b0432284c4b189329f0326744b0891d0d5a1aac7c08ab31d0628443c186790dbd3e2e1a081c107f53e265068529141d3e1e33d86d89f0b17e410b862a9f031a8c3528a1514261a2c32381670cd937c620784db088d015e0028df100ad3d8e0e08ada9d63168452c4df18b422964180c5231be1015e0028a05139a26444a6830115423d6454d8389066a0bac02b8f63150607c4489880117ba337c5cb8821049a091447783fd1d620fd402382c113d606cc0df85eb1ebe1b7c53486790cf61e0c79a4f6380ae281454d82eb066a0e247b18bdd10423df27b1ca05066a0e2469281e305e20c24067805715363c6c52c8f6313d63e0441188491f0a2a5434586190dee19444c7810d0ada04e27c2ca69152a1a2c30c861d0ca2191420c8a4719ba2a327c1c45909113e0650282eb1efb17a41fe4057940a2a6c17583350712015c54181f1122620045ee8b971042091475883f51db7084c6774d7f8efa1e1202bca0515360bac19a838900ae20043fd8bdd19be1f8c41088ef07fa3ac44f581b31eda263c52385150dba1a8c7af8a690a92113c22c8e371519015e5028335071234940f182f10612033c76d8a591ec627ac54d82eb152a1a2c30c86f50dee194402b898f148e209c09e8515110a35fa02bca05139e23bc1fe8eb113d606cc09e8f6d00ad3b6e5028a9b05d60cd41c48f7d0ff62f743f1882111de0ff475889eb036615cc7b68703131e291c322813b151a03ec0868edb14d13df65028a9b066a0e2469281e311c63df27bfc77511dd3df62908a690c32187432886450832291c54685151ef711647bcc5491eef39842444f758a26135436b4ef583c63bd27b9c4510a913dc62918a769edf075c1364f6d8aea241a7b5c5a113e53da6671863a9ecf14544f84f658c32187432884449ec70cec5b0478f8f1e0c2278dc5211e33148c7004d0f8d5e115c68787b89ddb02a436e4edb88b21542760cbf70aa53a0e0558df48d0b229c3424e618fc62112555c6450e05205e2a8886f07ce396a002caab000a27cc40b85b50b763bb44fb4e25866e3a0a40bcec10e1e0f1c39b89030eea3d4c178838911f6202c1b7837111fa257448c88171dd92c2e09c813b02fe071240bcbf705e21524784854d0f9610240c881d71cc100165558f1b155600141e389ff0e1e0bc439b88fd11f624044818bf7110a1dd47a989d10ae60d54585898f13e2145440b8f18961715cc1aa8933120e27ec71289f895572aac5854e278c962fe2585c70f05e22c2c7b083c707120cd417583f51046208440f87ff10162d541848d251c4e0dc439b8735177e05a40f281950b6a1ab44ba89b11db53d865298b418b1a29c2585c57f168223f447d890310161dd47ad8b0a9ebf04342b6813a926715d44994c9b821a15b464d4f5d8aea192c77fc3550e053bee204846496171ffc38782f114a60f1c1c4833507220fd4692837106de389c16f8b0a968315fc38782f11682381c2e083c707120cd4175873507ea1ab441188210ffe202c71383091a4a0dc41b780b902d207945a44e078e1e381a5a0c70f078e302477d4aab8a462aaa40bc54d0bde03ec40b4aab8a6a) (ReplayFast.packedGroup 6 0x9c4227893b0c96129a86fc1c11212008c6e583fb07320b8c74150dda17224ac86b892f0022003c00985e1118e070406e8021201624444848023110221f444487b116aa1dd408f80fb01fe0cac1e08dcb07f62eec1cc90db85c63ba286cc6e30e65435e0078011002642e4495858d21ab14a444650c7a172168449550b9802600440078021218e43544a790b9118a148449781c10b76148c44690d70bde14547e1856f1191435e440887d17ee2d542a690cf17d703ec5f550d58026003c00890c721722314290892f0bc2231c80581c120ba23743a785230e0222342b785b1124e435444085ef0a2a250a86acf9f126e004c008800f0ebe2fdc163893b217e22ec63a8020a1a70f24868c3cb1591433e38685c50e6d431e009800f0022235486388c50bc2231c80581c1219e1bbc46d877521a2237419583c120e63d441c388ad0e460f5c3aa50d1a0160e745f59072a19f003c00980112186433629088e0a193402c37950c381f60044007801320161bbc46787e32185431e008800f00261784463802f005a406c2b3892f121a233c3f1812d026603ec861cd492177148c4464d498b621532096c073025a35240e2501b80e600bc0169014a017004c008800f0666402c46f901b11aa178419c88c6a0370ccc0098011001e1784463901b217301cc017802d0ae64052805c3330026004400785e1118e406c805894f218621ac85d90b89e2315b478850bb8022003c00983330bc2231c039802f005a0cd448d90c9217542e6199832b01f60434312892ea01700440078013066642e44a385e1118e0cd419b891b122e42fc461900b218e432c32b88c8a01701cc017802d07be42ec193900aa17701d401680312175432e7cf89370be20cac19480fb021a084c49784591ffd4326193813303420712861c011001e004c19985e1118e430c19a88baa18742e44a38333218640b2863c333205943162d088dca1873e7c49b8013001e004485f88c30be22d8c5eb83330cae249c2138b030bc2231c1818538a183168c3c050bf805a00c47e6c64d1f9942e6199802f006242e281cc02f005a0f04193903907f1428e196864301f6113c23c90a2a17b08ac6b190bba15e097285cc339216f0c7448f50b58bee17e43b050b38d7a17543a650b1831a063c39b50af859a0bba807c3dd201d42b616b8234a157070406e811ea1530bac1ce8d74a14f0fd438d90a597222082851c54f125d428682e88dca13f01cc00785871be542761e08828a1370bd443a4c2d85f6236c3ba88d117ba004c008800f11761ba4109909b078230b284dc32906624266086835e985b0f5c4918389185a2e7a84bc34b0639424e1609092a12b07540e68306a1270adc1fa509186960ca27cfc013001e004482e88dd1f3e24fa847c91f005e00c4800508d8daa0ff2845c02f006242261d6831ea0271d243a58507202601d4008809b03520e1438f866505093a7e1cc8e9ea10f0e64183908585220fd2841c39b037e41ca840c27f070941fe6bf804aa0fb1f440fb507b89de18a283cc2d10cd941de13f83d9070941d614283829e1707b47854ee587363b92839c6ef178a0fda838c5cd08aa1522837cc6d058d2ec64888909004618345d8860aa0db16bc3a3506b8c9a1c0a834ce290c0d1e3e3c7871aa0cf14dc244506590661de402680dd08553d661d18f58a0c710942678488a0c31444564505f98da153a82ec0130022003c82e897290271da4409505d8026004400785a120b7148c46f505984fe02827c4c70b1f11415e2d7874c87230f141c8503781f6043481b50558e1e0f3c6d45053867e3f025ddc6ab177505be1fd816f07e941460bb904f82e20fda826c6ab0b7e1cca7dfc5cd1f7d412e0f98399060d412616182991591411e13f866c999f1c3c66750458a6e0c2a821c6ef11a941060c68ac8a07f11cc49d503d83e2311e62386eca07703ec81cc1b3026540de2a6892ea06b07041fb8823179231ea819cb21104d40c60f889111212008c7c99019160540be2f985f50eb540b603a802d006240ae131826705960bba814c1f1084e2d9c18550278ada40961ae8700a0470bac12250219fd222ea80fc2eb203b1c1c3528d749e2300bc0168f10a0370cdc46250198be617d4560501783e20bac7f2882307e9405609e8139033e07127a7c033005a01dc2548f4f0959404e05086bf127d404631e86430c9611ea807c3df0141403621484211581402e0e28132a0131a3c346807ea00f0d6c802c0ef0635400e16f82c51e060fcc0f19001870e0c7a7ffc54f19ff33fc31743e387c612327fec41509ee12027fdc45f08c22ad27fcc3b3076a01fa7fbc3af076201fc271871e90cb037443285389feb10342404ff387020a8c1c24ff18dae3fbe5a586ec9fdb0e041c182d31b5d3fae10386189fd30e7419a81f11fc93f9e5eb88b49fcb224c3ff8fe38c123f8637283069fbf0d3c584832901860f5408a4fa59f4a181a7eec2070d1e1a3418c831d030601fa7edc5f505e61f2a55fc1eb157d3f5e1d186830e3532362fa82f310e9226e38386770be21a946468733113618a444f88b71fa9226e3528707191a1cd444d83c10e6617c433b8fd7116e22d4449889f17922e445808607164609c438d821309a605dc14b8fd30dd61f2c4e282fd133a3f661a783289fa700f47e94fd78e0e1a9464687330cee)) (q (ReplayFast.packedGroup 6 0x402c4888909004607042d882410b8635242a482c701fa03fc22f88c91d5a438c440875f048a0bac0104241801e004c00880d311be148c446812d005e0d3c46388bb1f3e24dc4358bd7192619d42c88fc311ba1be438f40d38026003c008812d005e0d54462834f118e431c4978f9f126e22ec2f8900b01ba43843d7884710d621fc44e8f470382232408f90e30a8e16bc2dd8629129e1a8c788874c806303ec198402f9f3e24dc0098011001e22ec2f890c7125e235437588d71142233c3f18b1911b61dd446c8bd1172e23445eb812d201600bc0188dad0b6216f44468523125631f4462835f0382406c18f8547070e047c09188ef01b6034c1204dad9f3e24dc0098011001e17c4863892f11aa1bac46b88a1119e1f8c58c88db0eea2e5c096900b0a920b1c2a6845f119236b446f8523111a400c48b85711f85400e7cf89370026004400788bb0be22444484802f0046045c0e080ff01fa0d7c2c9858f1d5a18ac5d89003159136b6009800f0022235437588cf0fc6431c49782c71192152422788d9110a235c5cb88d117ae00cc016853518fa23142bd81c11b5a1292871c12d006600b42a485ef089e142c25286fb094d1fbe3f783d09dc703fc771419d828a0f140ce4ee38b8e153263ecf9f126e004c008800f117617c4096900b06aa0d3446a88c70dd640f40f888d1168a2c0c5ee8c7c97630b940f7824484833e7c49b89111212008c17282df04823b8c5d8501ba18e24bc7cf89370026004400788bb0be21bac46b88a1119e1f8c58c88d117ae236480589111212008c2a78d4301fe03f410c8ead156610843e088530997181c26584b29e8f11642138f4698fb438426a842118fa13e480d50e19f3e24dc0f88bd717ba324c5a2830f06160a6c1cd90c4a18f14a4863508f8712423a86ec87511a1435e1e0874aa1970e241788b5aa18f003c0098011111a14842c6892aa18b3e7c49b89110046135485bc42109f21e02851c113066141e607e8ffaa07f1ca402b502d8b9a1ee2814c89b0041404e5fb8624a01f08d416c90789f832ef418445e183e240a43728b0289f3242401182f505e61d6a096c02f006204b44939013216d04b60098011001e04b446a8fc1205a22ec80586f311ae337c46d8775119e1f8c2f0894f207e24bc27c844f0a9e428c07d893b065611c480744f980260044007802105d600cc0168077094e142c36f8e2b0cea1a8c465851b00ea004404f84f909ea1d3433783d7050540fe0098011001e00841758033005a01dc81f84a70952142c2b58e2b0a3623143518f8b09f234a281fcf9f126e004c008800f089e11bc239900f11860ca41098d428bc3004c008800f025a23547e08021205a22ec8058f9f126e1bcc46b8cdf1142431422785e1166640fc47050c5806600b4253850b1c561a8c352863b127517860098011001e04b446a802120163e7c49b86f311ae228446787e3089e2ccc2a7893b01f611c419590390bc142e628584a68bc3248c008800f0026178446383891f8204b446a8f9f126e402c016803107821bbc76788db12361dd413382dd07e940e61ea83d30141404e7e080130022003c09688d5217224ac8058f9f126e00b401884270de6234446d8bd716c62f743ba90131236098c115826711860b742f88b03180e037418289172072432a85ec3d30e99428e8058f9f126e153c6a1906581f6307a810c5c50a993f060178031216e3f044a14c7d9f3e24dc210842903e22444484802301ba419463e82950499406e7cf893703e22444484802306163a7c06e8c7ca0273e7c49b81f112222424011842716063a6437285f50be6135c29c8ee51d3e3e527e0d00b00260044007812d11aa1bcc46787e311ae2e5c4688bdd1f3e24dc7e088bb0cb607c41758913048a232c456821306520f541e980a10d72428a7e0d00b00260044007812d11aa1bcc46787e311ae228485c892b1f3e404c46186591f820cac1948f9f126e17c40078213044e18ac13886a3129e1d342d781ad206e02842ec89929f83004c00780112026230c46d877511ae22847cf893700ea00bc0168031078242bc12e8213064e09c44a783d712460bc41c48fc107ee245c0d98d94a02701d4016803121793be685f9020825b00440078013217224ac096894f218a178403a80730e9e3be43a783d720253c461e083d71c4a248a096c011001e004c2f088c7217224ac86388dd20361c0437f812d118a3c44195832d0782084c86b88c90cae192c85650d7801e004c0088f9f126e070406e90dd15b6246c85f88c3004209c4452877521ad43763d8882321af2ef46e54f118382037480580130022003c07d811f0f5a1f8c312855911c104b600780110026431c46e901b0e0242e44958911121200bc01680231e2215d4096892f124e04cc2dd80fb0c4a167c2d1886f17ee337c440871f004219d428a8c350dae17bc17482e30d5640c60dc8ac8a037003c00880130bc2231c7cf8937217224ac017802d0042435c49790dd122e406c2ba812d0dea249c099902d084e03ec45d862510d62f5c5b18e990a7219ec06b81752061437686b892f0b7642e449580130022003c01085e1118e402c06e81c10b4643742f790e1023e3edc31250e18026003c00885151192142c2dd85e1118e402c7cf8937006600b407d80ff06560cb41e0821321be208c5fb889f0a92) (ReplayFast.packedGroup 6 0x245a48fc00f122223544458abb076a247c37688db0eea0084007804300822dc4198832d11760f041a682eb1f16231248fc333068a0c6c07588c4922f1a8c352896b11852446007804300822c22484c31b063e0d64106484d8b9e0f2c39d48118852108455f43a39632117c25987c080e717c403b8073025a0e8a27cc54f09de1532039cb0111ca01ca1d1cead1566091414a8782825b0864781862a814303fc2a6818f023d01de0f7807383ce2b02017c53903e2008c210830b061e1b9417a81770c121d8414d8784805b003c021804105e23484456402383d60bcc1854013909a14e2008c0dd0065003e49f800f002600447cf8937025a00b448b834d118e0d4445d81f106aa235480586f311a22f745cf88ad005e24ec011832120721ae4321863d08e21982011c00f002600447cf8937025a00b448b834d118e0d4445d81f106aa235480586f311a22f745cf88ad17ae00bc49d881100e601dc33a8dc301760284011905a81771aec8234023805a245c009800f0022402c096835511aa3e7c49b835111761bcc4688bdd069a231c27c894f03e22e7c45688d9110a233c5aa88d7172e24444848023030e042c0ac8331070206c4109838703662ec41228d51061e0b7c06f8e0c80ef3e7c49b81f11222242401186090c1a1b942fa85f30a463a7c183830b12560e6c2148f9480e7003c00980111f3e24dc096802d122e0d344638351117607c41aa88d520161bcc4688bdd173e22b446b8b9700e601dc1c0815f02160cc410983a3048901de00780130022223427c894f070e16d47cf893700260044007812d005a245c1aa88d5069a231c27c894f06a222ec80581f10de623445ee83070dca40f433a830f017622343868b9f119e2d544158911121201dc39b873307960f24351866b095e130c2c184e702ea390a408c00f002600447cf8937025a00b448b834d118e0d4445d81f106aa235480586f311a22f745cf88ad09f2253c4678b5500e601dc2d78811111a37cc38683810e660e1c35183070dca40f433a866b09fe130a408c5af00260044007812d005a245c1aa88d51f3e24dc1a688c706a222ec0f8900b0de623445ee8b9f115a233c3f188d7172e2f5c4088387061e0c1c29186e5125640f4305903701be4314198891b84262ec2408d09f070113e64a1800f002600447cf8937025a00b448b834d118e0d4445d81f106aa235480586f311a22f745cf88ad07ae233c3f188d7172e00bc49d82eb048a232c1098c2d0d6e190c198892f0e9a113c07d85af0aa100b60e0802c85cb1adc3a4402d825a00b448f82e52116248c847900b00260044007834f11aa0d2c45d86f311b61dd41fe83a385d6250a172c0130022003c85040d38e361b8430440759fae0e8c6a8402d801e004c008802d005e24ec80580750ebe2f24821800f0026004446f8f9f126e42fc45d802118ea23242b7864b1e9d01d6411807505ca034c19883c11b95034e08b82fb005e24ec096822b01a60d7a172c00f0026004401688df005e24ec290892f2186251c069c0d3128501d60078013002200b446f802f1276045c03a88dd0a4224bc47e8523111a0bec0968387071222b4172835f045613e419883810bc3069408a44f987820f5c867894e85cb003c009801111be04b47e186f90e45034e0098011001e42fc74b88ba80eb004c008800f01a60b94478807511950b96017893b01a6402c0098011001e2f248218f9f126e004c008800f1df101d603a807305f61c541df80130022003c55b8dd30e121c2c4a7888d115a0f5c5728acb2166056482c40d39f3e24dc33b8942805b03747cf89372016004c008800f005a0e644938bdd1042234440888bb05ca23ba016c0dd1f3e24dc80589110046034c0f8802d10c6219c570880506160c3c372839b12363e7c3058936805b037401685388067109c5b585e0805b402c06e8f9f126e034c0f88c7d0f5e04b417d8117046e0d7c017893b1222242400980110046003c21484270842232427c830b10022b846d6892f0b461e0401686f920ba070446e811f01fa1d6c38f85f50cea1822016c0dd1f3e24dc80580d303e200bc49d812d05f6045c11b835f0026003c00884271192192c63e88b50fbe00cc01684ad0a16250c7cf893703e200bc49d900b05d61b7412283498d460d226d6c64b006600b42398569095113e6488802309f2430263ecf9f126e24440118b6317ba0c2c187839b0a72246e21490b681a7402c48d881111a223645e880d29023004c008800f025a0d4c86488d481a703747cf89371222008c5b18bdd18fa3b944088c06805f003c0098011025a00bc1a588c706a623541a888c501a624ac7cf8937201608dc37588d116c623645e88bdd01ba249c63e8ee5180e3e7c49b89110046204621484270f061dec027881098fb03747cf89371222008c29c8429084e108427c87790f02013c0dd8124924f0e640f9830e81a7004c008800f025a00bc1a988d50dd6233c3f18523111a034c4938521125e151e22c82418b621522069c0130022003c866800f00260044291888d025a00bc1a888c503820d4c46a86eb11b61dd446c8885119e1f8c1a588c7201600cc01690c31a9216c407f85490bde164c227850b094e09540108c1321bd00be00780130022034c46f8523111a3e7c49b88bb025a00bc1a788c703e20d5446290c7125e))) (q (q (ReplayFast.packedGroup 6 0x2f744a980a30122023c487809320e215243c8844f08a22ca43218ef7045632344cd8761067a07c405b82f506152ca649f89bb136e1bac4678b550b76079c4688bd7134e10cc5b188d7172e0f9c3f1811b135633cc39b83c111b22f4407d83310656084c1158333069a266c4cb8c630092092c06783eb0249046e07d80af015a109c8388539166e033c0ba899f026a265c08d80ff0232123c2678b290dc21c1c3878b031396268c0f190889653254c051890f0e6e1ccc1e082c506622acc109822b0f062ec44cd4ad383ce269c49f89bb086603ec56986ef119e2d543f188d707ce2e5c4688b630a8a024c59489b70b76323c4d58cf30e661a8c31d852508f533ce048808f01261c34665c5231365323e07d8953015e02b4051890f084e152429c844f08a2033c0ba8f17026a265c08c848f099e18fc109822b133601dc1244b29927e26ec21980fb15a61bbc4678b550fc62ca44e587070b761ccc5f6c6a31ed12ca666581e7127e26ec21980fb15a61bbc4678b5511ae2e5c4688b630a8a024404780930c2e10645948ef7166e26ac21d847b0122023c049852313661c342e28c8e966f02bc0568539019e03746794b298c32078c30b841901f62b4c4d380af015a01c47f5820113362ca44d584450a7210340678135132e012412482130c7d2ca621d8cd695a702bc0568ad2886716ec43441e78b761bac46787e30a9a24fc4dd8b29166e1bac46787e316aa235c5cb88d117ba2d8c5eb864f133602bc05680fb03ce0ffe199834717d9079e07d89bb0b7626dc0f38997015a02bc09a80cf0276193c4cd80b30122023c0498ce3069a129477b841903e2437a0f3c0fb1376270c327899b0b7626dc2418953016602b4051890f00e203fc07e8ce3094a106421989ab0896152429c83ff02ea079c37086070c1619e403b41e79376254c051890f0e661cdc35186ab0c86084c0f344338866124c83c873b0782358466b50798d46190c1188cd78a4e222a59bc93f165216ec4dd80b3015a01c425584ad089e10342258ce7016202bc0568091011e024c1998c49132e04ec09e80c301de222c1188ef704ca0cf44cd4b29927e26ec05980af015a191c59484ab095a26ac2278419166e21ac4388b6311b214e437780cf0666312466b4b378b761522569c333027631244cb493f92a602cc05680a3121e16ec37588d111ae233c5b188a116aa1f8c49f9079134e2b4c4d5854d0a92113c22f8461196a12ac20c86550a72266c4e18f170d4a1ccc39d86e1032e2cda83cc7e3058d2b4e2208ad2927f16ec37588cf0fc641e44cb90e3015e02b477c82c70a9a32d44d380fb0a7e24fa83cc6eb119e1f8c83c90e380e2152465a90e18822112a83cc6eb119e1f8c5aa895301460244047890f0126149c29185251df2153444589b301fe03f40e590cf19420b147fd4c6398c6265c870895301460244047890f0126149c29185251366222c2e290cf2042072c2a483cb079241e2870c5450122023c04989bb0a4e148c2928c671366222c86783c11ac1318e05780ad18c5437e30586e50615433624084130cd543263ed821ca18f192435050c5875a0dfa0f3c465107e210c3ae876b03ce0ae412250c3865a42b419550bf803a03d285bc2810ce1422e18e83190306422a850c319213f0ea41d5807ea11f0c7418c86190c36060c271908b856201fa458c76b116141762dd87330a9213c42324b5f8c9a2d7a82dc2f51581416617586ed16961b62721c583032605ac721504395760ed4391503991261ffc7f0860a845308a431e50378bd241ca81ac735177e42c415d8ab2a03700ac014860ca01718f431d846d04620112804c6011fc1400e07480f102bd3ff606589929ff3265c00b8019002a23127fbc329065a06ac08a4fc3895a3ff425440f7818e03da2aac2130ca626dc32689bb0cae269c4e18fc30aa93f7638888748aab1bd403780710ca61a74350872304a61bec68d87490aaa317e037806d18bd1556048806f075a088c141831d0ce6105c063853d0b0a15542994fc38cea17c43518fc29f8f0c740638bbc9f8718ac44f88b7186d3f061a281c10dda236c3ba8f9f98a20fda7cac9530146243c392838713863e461fb83fd05723d3e1748ac880eb07cc03a4f118802152277cc091011e024c29185490b6226ca779c6f311b61dd40e08c0b119e1f8c29a895301460244047890f0126100477985270a4a148c44589b3039616c478b81751f213bce20086f311b22f440e08953121e047c09280fd090a134c215883310761d6c3bf81e7009d3b7e33a86d11c1b1c941c383fc801f003c7fb4df7801e3fe26eac00f1f8d2e560078b949b5b003c8044d6d801e3f726a0c00f1dbd31f60078df6812f003c04b4c75801e375204ac00f0129010600780408133003c04c4043801e010a022c00f008925ae007896a985b003c6b64bbd801e350256cc00f15b101fe007807e959b003c5664abb801e2aea567c00f159d2dae051890f157f03740e08927024a3a843bd804e929f16844e5859f0b460ce45b18bdd157e14e4200894f067216844e582f51f812afe5b18539084e26dc2d08ef31395253e5de89530146243c184830f05e62044729494789c6111a4a1c70d0b8a1cca49fc571026924ee26d84c285530aa41774937868a40d2497c17d02b924ae351864292470a841414917801e) (ReplayFast.packedGroup 6 0x243c0498ef718c20cd40f88133006603ec06b854d10d621bc5eb8b970c1609142fa895b0fae08828a5ccb300ae448c4d151498b4226aa8a3cce9137537d66fa89bb228b33a46175143852a0a6c1fe50ed8b6a43b28a0c091011e024c89dc58d21d937d66fa912c9e2b16fc78a510582ee1e0a6fac9c7185e1a8c37588db0eea236444288cf0fc623445eb85fd12a6028c48785450b76046c4e186ab0d5a44ec8a0811703820d142bd85ef0a6a144c36986cf07fa0fec0bb83cb220a37d441a82971ac945064d3811b0b7630bc35186eb119e1f8c46b8b970146243c4cb85711356168c2cf8549089e18ec321864f0426266c1a182eb1762092c89fc783227b1dec026513b89061524227863b0c8608ac330513998b2266a67bc20d063130be67b83c12272271c37588d71142233c5aa8c2ea15703ec08690ab132d438e2f8862a985f0244047809321c6024404780930b7621a43998ca101f61b844d983312252084c6b08c2ea27333dc1e389a3078217f44a980a30122023c487809319fa26ac89c88fd112621843ff8bf7225a189407d8b9906563bdc199835506a6265c4cd80dd0b3e00ba89cc091011e024c89c90e3935e44bc29490e2a2731ca4048808f00de024c2dd8c3d0e66272c38689b3137e44a41408385218a162457d86cd18b208c489bc21103c144b689b89ae99fb148467e50e3936634462da873299fb023c29185270a4a31ac445838503be0ca41988355022933de89689bb0be234444e39137135e16ec39d88fd1206224c3d8875f0ffe2fdc44f8775058e18a4315844f08c2117c10989a7135e26ec2f880b3015a438c4d5856f138633f425286570832266c30582eb03e23e2c67b50e3934e16ec2fe895301460244047890f012614d431280fb0b46438c58485751dee265c19b910701fa167c0398b6aa26f024404780930a521484898c9b30b1a26aa897c091011e024c38690ec9a23024404780931a2144b6048808f012644b44cd8c59138e344637588cf16aa3442896d12d11fe337c89789cb166e44c289ac06f00da0c6410681db05020cb463480fb0a5218944d7513383b60832897d12d11fa2f2467289c712061dd447f8cdf0122023c049912f134644cc1c383ad1dee0cd475289c2a2671c9433a913198ba270a897c08f01221ca41b083e1046e015c89688fd12061dd45fb8b99138603ec1758f8b0c4a384a896c091011e024c688c7350e761c342dd8d11136544ae33d8780a25314c4297888a88fb104c23e4c4990fa17ba5bccb7918912ba633a8ae8a24f0b0c55951258b8a0b1a891c09300e2148c293852509862bec44551218b3a166c3c14437887610da88fc737032e153288ec0af015a01b409e813b018603e288dc6451dfd44666008dd0a22f254c051890f1e9f0b8c7a751159972190a889c67f05d21b62888c6170c3a096432f510f8cea19aa886c6450dfd442e22c8ad5108944261cf867f11d9441e07f85cf0a990da6279836897371f8c5aa8b9aa20b254c05183c907962aca881c201063d2ce6024834116711e5e20c8796a1d71ccc35189bf0cda1304875510183c6092287fc70b071e1c6a87ec4eb09e61b5a87dc6ad156543e61418672a1ef013c0924aa98c922aa287ac2eb193332641fa50f385d60ff2878c3e1173143be20b84c30a62222a876c529136543ae140888aa1d3109c689508da11a17ba873c31d01862ef2872c58d136520a61a28828a0f30a541fa50718cea1b44392838707e93cf619882550655344e3758aed0c15335e2f683fc991f056c1c14b378cee270a3ccc9530146243c3c287810ec21fa4179826f0f312b4e83786ea90b3216428b493f8b5e340a2fdc71f139510ce28a84270dae3f9c30343ff98fe1cd210acbd710d5079e71a90ce823724fc4dd81e7134e10cc07d8ad3023619244cd83ff0de6236443882150b763dca10acad3086603ec49f89bb023619244cd83ff0de6233c46b83e7172e270c0f389a712a602bc05680a30122023c48780930bf6033c05b8135132e03fc0248b29166e1f6468987611dee085406c80dd0f1a3a744d582e70a861e0420c85111dad318e2928cd6966f079c4d3893f13762b4c08d89c3086603ec324899b07fe1bcc46785fb0b762ca405680af019e04d44cb804901fe02dc46b8b9712a6028c3c88215166d17ee569843301f624fc4dd811b0c92266c1ff86f3119e16ec569843301f624fc4dd811b0c92266c1ff86f311ae2e5c4688bdd138617f40f389a712a60244047890f012626fc6318d131dee323c3b085fb017e1f241848707070e25fc4e54d138fb203ec4a9890f1a26265c07e80490ec208541758e9c98c7079c4d3893f13762b4c08d89c316522d5421980fb0c92266c1ff86f311ae2e5c4688bdd12a6028c6318b37191e267c689899701fe01243c8821585c208541254d13815e02b41a6813a991f0bcc79e4c6392a6028c08087910d5a0f2439d4b37886603ec49f89bb15a6046c324899b07fe254c487875d0f4e2cda1ffc0af015a0ffa59bc1e7134e24fc4dd8ad30236270c5948b550c92266c219895301461bcc46b88db172e1dd459b80ff00921e4435682e10e760b041254b378206065c0c58d1296531f8c838411b927e26ec4db86eb119e2d542dd81e711a22f5c4d3843316c6235c5cb83e70fc6046c4d58cf30e6e1ccc16286a3032e)) (q (ReplayFast.packedGroup 6 0x2f444688bdd12a6028c48786750cf61c941c38fcb212a070484690931b9613bc0cd8fd30f223fec75c8c1c836f0244047809313560984351847d1dee06dc33a84ea836f087c4dd86eb11ae22848718cdf0be22dcc36b86d90a1e0adc0db44eb8dd623445ee8b6318a203745e18605061d11f610f89bb0dd6235c66f82610d463b5445085f10c52438c4d588db0eea236444280a3121e0bec23e86750cf61c941c381c1211a424c7e085a31fa511f610f89bb0dd6235c45085f10c52113c87189ab19be1ba408b80b3015a2c045b986070dae1b6440a89a7083210842878291047207d425287cd0af620f42a2846284c326ac10f89bb0dd6236c3ba86e9185e273c2fe85f1022e02cc056847d09d6267c13086331602181c0f18419094e129432d857b137e15743eb895b86960c623ebc3870e3a42743a4455d812201bc04980710e4a19b433583ad0506007c2ae46338dd217f410f8117016602b4048806f0cea1c944df83ad0cda19ac14183bb003607742538bbd0696196a130c21f13761bac46b83e70dd217f42f880b1015a024403789a70cb22dcc5818515084e26fc33a81e31dae19b4392899b075a1f1413044eb93561bac4688b6301ba13ac78389a689d7087c4dd86eb11a22f744d5847d11b22f4424184eb19262daa275c4831356087c37588d917a223445ee86e90bfa02cc0568675137e19ac1dd84a70cb608dc5b5447d9356087c4dd86eb11ae228437485f10122023c0498071089e18bc314821305861a9c4df82e108fa120c23584eb1dee06dc33a866b0abb14a426141b7843e26ec37580dd11b22f444a980a3121e324c58081f31d423ba43bd81b721ed11f64dd85f10126269c23e910f16e513ae2fe80b3015a01c4275846b0cb6112c2ab84ac89d715745b842e181261054240421f822e1f5c4d3895b043e0b842758b790c662fe25bcc7d7134e0b8431b8b7897f302cc0568643094a2fe42bd4c5583b62ef25fcc2310f3314b4295888a8c6717f403890e089d718d4319911485c3087c4ad87d7134e30bc4e781170bfa32e45fc421f985e273c65c87d7134e087c4cf8c590c9618f42fe823120160d3c0638954843f0b844e39139185e273c4df86b70fae269c17089c70c9618ec22789c3190e26bc275895b1356087c19d81f10f321b9430488990f76408a3ccc0dd06161fec2d087e3139615242d78d1a85c330bc4e789bf0d6e256c4d580dd0fae269c10f81170bfa1ba419f8bf90c9e266c4e181f10dda234446b88db17ae2f745cb8f9321be0c3c640824508420a4c37282f105ea0b842d1879897f302cc05680710c762fe4236857b089612b24adc9bf0a4a30bc4e786b70fae269c04980710a46149c261888b0ce6077c5bc47d78fae271c10f89c32272070428a80a3121e0d0402482eb229a092c3f28b970ebe2f445908825116e049476b848d11de3e2c36f86dd02e6109414d82c51fa522c63e2866c8faf30bc4e788b1138614540e083450de6236446d88850eea17bc2d787d70cea26fc35b874d07823e7a3ebc9c30a2a0d1437988d9110a30bc46b8cdf0dae1a8c36f82e31a2e266c46d877507ce08ac321844f20c61f5a458c9c30dd2145461789cf139619dc3ab81c1068a1bcc46b88d919be221436b8c550bdd22ae2908ef9135d20562fa81cd0c111fde45886b48faf1b7c4e786210146243c0e082e90bde16bc87e874d0d6a0f04455910507ed13ae61789cf0cea2cdc61089ca843f30bc4e78cb9228e269c10f89c718b2266c0248c2f139e084c321844f138614548a6848d0b5e212468d88b7139619dc68b421fa28e269c10f8049068a084c0e086f311b2236c5e88775024603ec19883c107f60bac4e1421f81260244047899b229e3bdc61789cf068a451c4d382130c42254c051890f03821bcc46888d711b2236c5eb8bdd19be0f9c5e888850eea454419880fb023e048c60e80d11a0a0b0410f87d70fb61f543ec895b0fee20548a9819b07a202341c48b9f09e613bc27583fd181612241768f750f05454e051890f0bde3d14243878503e6182a682cc2f139e45440e08117011e01b47a883f713460e1c1c08d0502be14a408a515187820f5c7a889a2a29f0d141098b71069603ec19483c10dda070446c88db17a21dd408f83f7019e0e1c18d514784262de68a389c716f230bc4e789c3228e271c37688cf11b61f8c3ba9115229603ec19883c107ae268c7a881c107f6267c1758b71133544566179115139d452e22784730a9e26ba8a3cc2f139e192c65c863ca25b1ac46e882c121c5111e2a18525088d40c663f873a9beb0cec7094c2fa25a16ec81889972296269c8a78df5185e31648a3514f9336270c8a6c0490682070417585150bde2204441875f1092337c1268ed70c0a30d28a5cdf5185e1a8c8a591470c96149c805514b985e37d43518091011e024c4d5858d136633a44dd864b0a62402a8a2c58d226b44a44d95031985e37d43518729228a26ec62c89bf229626ac81885a1139540c63948c2f0d4637d48a289bb18b20d544e189bf2296266c17586ad0b7617f4048808f1266269c8a690310a9a03ec5cc83e1075a44d2818cc2f0d4637d48a289bb138614543948c59137e452c4d5899b05d61ab435585bb12a6028c487886f17ee337c4408c350bde168c2cf867b206145364d5842712a602bc0568091011e) (ReplayFast.packedGroup 6 0x6dc4cb87010dfe15d432e8c5f05c9155661789cf08fa1c7c39181b7132e0d7438086ff0aaa317c19444ef88fa204c0db89970146243c1ad8cb3112a26ac2ba89a7084e1454277831d03c63bf444b8bd7164222d42478d17186a167c2d1804b05d235fa277c47d036e265c61789cf112a15d44d38515196626ac213835b0e3e1c8c40980cf062e14e427788631336337c68b48138cea204c59b85fa902711f461789cf0e9e2cdc4e544f98e162ae223ec08f0122024c0db8997102602bc05688b1138e1f5c37588cf0fc604cc07d810d135e35244d9847d1dee0ce446d87751386148c27c854d135616f45f480df133e19d433c85e91f29267e0498091011e11f477b80df138e1bac4688bd7133d2fa60db8997015e204c05688b1026604344d789c70fae1bac46787e301f615342de808f0122024c6a489b30a4626ac27c847d1dee0ce446d877511ae337c4688bdd1386254c051890f124e3ba42cf85a30bd2179c1718d6b1f2922c64e380930122023c23e88130dd6233c3f181b7132e02bc0568c611162148c290813b136626bc07d8d48916314f4630447d985e273c40989c708fa1f5c37588cf0fc623445b181b7132e0244047806f01262fa438e83ad17f20c7406780ef135614e420c84270b1a269c4d98529135e30c4195832d137e1d044584c31816602b407d812b18e2153a5fccbe9036e265c4e388130dd6233c3f185fd016602bc0568091011e024c0388317026604f407d810d135e35242a789b3089e148c894852f17f215dc0ed844b094e445432d4be98fae30bc4e781b7132e271c40986eb119e1f8c4688b6317ae17f4048808f00de024c038831b0e4a0c6480280cf0cea1a740f189ab1e0e2c042c689a7137626cc35b912904620cb432180fb22952dde0ee820c9027271c37588d117ba204c4d181b7132e02440478093069a0d4477b89131335204e19989c7185e273c37588cf0fc6235c4508b9711a22f745b18bd7138606dc4cb895301460244047890f01260d341a883d71dee266c0f882eb048a26fc109833101f604344d78d491366148c4d58f930a9a00bc2a785af0b7a035c3a686b7137617c409682171ff50e9e40983a695832fa4252494f88ba18a242fc2810cd911f623e87d68acf0e1c7de40d3873a07c47f488f1169a034a23ec9c708fa269c0498091011e217c77b894f13361c7c3918675070e159a4a7c1b7132e0d444a7499f81ae254c051890f0b3e14dc306860703e607ac2f98ac0929f024c048808f10be3bdc19c899f1862253c5bb4c31985e273c3918c5f18c630761118328929f033c0498091011e3bdc19c81b7132e26ac88e812b065a084c11589bb129e350a4cfc0930122023c42f8ef7067206dc4cb80af015a365409e80fb0ad61bb44d788d7119e337c3f184f90a9a16bc2de8c2f139e0ce44e187470e961a8c1e08e291daa1b64841911690bf270c0db8997015e024404780930e3e1c8c33a838710be266c1ab899f135630746ca831d01f604340fc89af225226cc3758c6d1a91307605880ad0122023c049831704ba088c8a24bf9863a07e4894499f86ae15c40778dbe90bf30bc4e783430dd60bac46b88db19be1dd464c447d938e270c28a871f0cea11f44cd83431fde345a2b3c33903e21bb44688bd717ba3f8a23ec5fd138e01bc038871f0d3a19d44e185150122023c049847d1356159c77b83390dda235c66f86d70d461c8c037806d22460eda2b3c47d135630bc4e7871f0cea06dc4cb80af015a0d5c077813d0266159c07d89af1546078c3758c4b119e17c43f1854d137632e4836447d90be06dc4cb89c30e3e19d423e899f06ae2dcc77e85f103c630c44dd447d884e145419c86ed11a2235c5eb8b6307ce123c21381b712a6243c5b98e991e0e17d42f982618096035c6cd41b78fae06dc57088d70dd6271c130847c8abb0d3c37f447d97f230bc4e781b715c2235c37589c711321dd40e0871f0e4611f41c383f707822014048808f00de01b40498ef7076e30740f8855d1335307618780dd19fa26aa2aecbf9185e15744e74bf9836e2b8446b8c2f139e1f5c3a78cb696f316444d942ed87ee0ff415c82ec96d7120425241b7836e270a455d149139506de0db87d7939618ce048808f012616842c88ccb1355087e3ba8f8a836f30bc4e781b7138e1d3c38f82610cea087c4dd8c2f139e024404780931dee324c580899b0abb078c1a984ee81e7149c07944ef816202b437f87010aaa0972130cc2f139e1d3c38f8c2f139e087c08b85fd069e2f9c37f82611612155432e90c30ade13ae00d8c5488fb1d3c08b83330dfe1c0419b8341133e266c2aa8b0904c3156463341b7868a087c4dd86eb11b61dd446b88a10be206dc13081c108fa438c314821309d619d4392838707fa0fdc17583c12122266a275c21f137617c458084eb0c0d11f60db821f13761bac46d8775119e1f8c2f881c11dbe2c0430384eb1155098637588db0eea024404780931dee098423e81c11dbd11f60498091011e3bdc13081b7043e26ec37588cf0fc6235c45085f11602181c23e862f09d73bcc669447d843e26ec31388aa84c306dc29a821f13761bac46b88a119be17c487186291daa098464986070dae1b6440a84010a2a0adc21588330faa0872130c21f13761bac46b8cdf1daa22842f8862921c6236c3ba88d9110a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f744a947998f32024c048808f01623bdc44580af015a01bc59b8b7d05e21bbc4d188d1119e236446d8bdd0fc62f443ba89c317d20c3c06780dd132e31a44d78c6b025e04cc1a8899b04160bac48783fc825f0244047809301f604bc3128d49139e26cc6178c6f83b644a2635c071134e02cc05780ad1a4612aa634c0930122023c0588ef700e2269c05780ad215615ac09a4b7d9386024c048808f01623bdc4458b7d17d32cdc37480930122023c0588ef7036e26dc03683870712268c6318be9003607ec0ee81db022e31a41af85291fed2fa65f48c638126024404780b11dee0e244d1863313960e1c0db89b700de01b48948c6912fe0a125f4c0930122023c0588ef7121a235c66f863313960e641cd8387166e222c0db89b703f6266c6138be892a72084477488b836e222c4db490f8396024c048808f01623bdc06b8953121e06e42f485491f1a113c3d38c430eba117c4dd488b83c6222a618c071134e06dc4db8b6b86aa3db23ccc9ab18be1e62434c6e10e651e6603889a7036e2ac44db423d80e2269c0db89b7016602b404984410a4215c45b540b1847a31ac4e380b10f311f5e07d8868816308f41998071134e06dc4db80b1015a081c32a8266847b08f40db89b700e2269c2208c5f18c6187211ecc6b138e26ac0db89b700e2269c11e86550de6266c4e188d111b60bac5b1877518be450461887d71f4e1872618c9af18d6271c37988db0eea233c3f181b7136e01c44d38647137619544cd89c305d602443098201046a31bc1a690c31862319a637c9af132e15ec7c58cb5078231b6018854e98cf0c6c194838707820fd23ebc31d063e0d341c388ef132d08f64d58091011e024c11e913b135d08f663589c713561bbc46787e311ae337c2a281b7136e01c44d380b3015a08f41a6834b0af6266c25587d7089e08042a486191386179c68c423d9356271c37788d116c6233c3f18071134e06dc4db80b3015e02b46338c6d040208f42a4854d089e03ec2538fa7026531b60db89b70c363e9c18e4c67935606dc63389b698d706dc4db8071134e33ac1a789ab1eda319e3eb8c59803608045de47d78122023c04991448237148c22240a3882214842224071836e26dc0388c5918be120c3eb871f0eaa028c32286190a42046a630c5bb1ef5316662f89bf18b2028e4dd89c30a2a028c20c807118c226bc22c8489108a1f8c77c4c618a4201c6051848300e210442224c598146120c04980710d6e2ab433584450a46130a59bc1b7136e222e62f8618842f01241a0824c8237024c293852508f6222c0ed863e8147028c0db89b718be185a051c1b7136e085c4d7811b138e194c32289c3133626ec22c80a318be1874100823d0a92116428a8091011e024c43783e7091a01244cb8cb3225244c211ec091011e024c2d891348147046c4e38217135e06dc4db8c59036e26dc329899b0c8a26ec22c8953014601bc487861111d2082c0ed823d160a1f8c2a4854f137e16e42de80fb0cda1a8c31486310bee3ab407e8c6f065908f60db89b70c8a26ec22c89c30ca6266c0498091011e1844037820b003623a428a80af015a01b4422848d0092265c11e88a310e215242a785b101f626cc29180f902661bec09a423d88b21454422848d116626fc33686a3047a1b7208dc217135e120c0db89b70122023c03780930dd22cdc324899b18c218444df8c67139e16ec08d857718c63bdc1058e79000a006c46789a316aa42dc6688cf321d5318e0db89b70402318a633c09300e21adc336866b03ba43ba630c1b718b226da62fcbf9137d2cde0db89b7166e31664df861d17f306dc4db868b0fad2cde37484830cbe06dc4db8207166e085c4d789bb0126024404781b7136e1ba4241865f040e3bdc37588d117ba096412981e317f2273c6178b9f134530be1eb832897f316ec83786f28f330d0c4cd4217842e270a211c10d069a0cb210bc1b7136e1e644e386530c8a14844dd89ab042e208c45b84230a8a266c0498091011e3bdc6fa85151c262fe402487b3172e0f9c24682eb0dba189c12544238a42266c0db89b70122108c1a78c9d18aa080411a90c3065231e41e0831b070e3a92612c6a91dd1085e3cc89c7036e26dc32982170847266c2a283411c25085e3cc89c7036e26dc32986450a8a148461788490ebe1ec44d589bb13361454709834f193a012476b8423083631540f18201049a092486182e7042e03ec612812098ab2ef4873801b218530be3d889ab0a8a2fe64cd80930122023c77b8e1301ba3d8a3ccc7770dd214545fc86750f32273c3aa871f139619f433f8c2e8f332fe433a81b7136e01bc03687d70e4a1874294879918d608040ee83b718be0e12617c091011e024c87688fd0e0e413444089530146243c2d385ef0e661e0c85890fa97f322dc28a86330dae272c0db89b70d4626fc345866d0c3a07743cc4be991ae2e5c051890f05d6345c61a824d099e44fa59bc0930122023c19c8ef68f1f1c2c1ca878e933f194c2aa48b18b7e1ee2455c0ef10c70d5c18e4813872a1c6a2aac57309df0d74381447d852e0a4c12241b788fa30bc4e781b70e9e1f5a0dbc47d036e265c73788ab0126024404789c309de3bdc61789cf0e460e1c4098555133607c443183331fca208c45b90f490c7270c277855500de30bc4e7847d0e3e01c42fe869d0e46) (ReplayFast.packedGroup 6 0x14944708e0117021ccc1e086a318fa2982577c5212156299c84f909d11ae2284293852511c2148c6f9867514c219b485b86a30d7e1af470e8aef002e438c3a0821321970e140d283309be71484531909f2156299c84e88d719be148c52d8971125a149c1eb837f070a0ec46f9815f0e9a061c35186d70db20ba417185931d0542ae29090a18a46260a84fc5210a4e1494470828114c1427684786eea1231b043a685030c85423e290908f06722832847c3330a42149c29288e1211e0cb47fb80ef207e422a847c22321170d0c4fa5079853641e2842c297210901b6036908aa10701b4850506f80da423a007c06d001d37de0368df69bab01b46ea4b9580da2e526d6c06d1b5935b60368d6c98fb01b463e401780da005a00ac06d0029006603680189bfb01b46fe4d4780da351a6a9c06d1aa530b60368c2c95fb01b457e405380da014a02ac06d00a92bde0368af680ff01b403f4acd80da2b3255dc06d15752b3e0368acea0db07cc580829b060d418e2388640a08701b403880150032005c0228640a07f1494293831d03f2010281ec181200939561788e54a0630ab41075017866a0c1a7fdc38502fa057a7e7c3511d453f1619b8fca9f830abc18f4bb780da00645db4d3580da17542eb8d349f4f1d743c182f30c653e7e3a489af06613e5603682071fd6186c271908a9f1b2dd48674f8780da427a793cf27214a43fa7bdc06d0c96129c251857500a53dde0368abb0cd93dbe03683b1075e0de403f84bb0b153ca603680191e5126de036832d0c7e26dc31e4db5835e36d27b1cf770a9d3d7e352903104e13cee78385310a5e237438388cc9e0f3be4550870914ed3be6383870d14e93bce54c870715353b7e3708c469d7301b400a8019123d3ace338866b05aa0a0a756c6bd07be384a74fc89513a939e61748f869c2701b400b8015003222b26fac2d3050537a6516871114e1366e03690430e3d364e45188711a8316ec1634d238b76332225ec4fd0826130a0a0c01f097a0a1206ac64d0c7903063c1875d01aa05040604b158c9e2c5268cc111066134160fd8dec99fb026c04f847b19e7007408a4ceb8d861d32635c1a518d533a6213848899b7191c31e4cd382a60e0a668c50f0dad332e1ef83dd1ded32e62888425091132de02b8a06996b06e47414cb3846618f264ec87511f61cf2643d0ff100e381a63cc4c108f52c3e2138459161d31c651381f113dd31be5168677144d31ae064815c98d3109c66d4c6380da00546ea4c5f8b42293a61dc5f10c0d13d627a84d90a3530c61138328980f037419b8c3a97f307140e3817f00a204e25f7c353070a077c11a4be984d219ca5bec91317ca3e3a553c3dd154d2cde2ec86bd0e8d2a9e35f8748939f116421385151eee0b1a4e5c2db0d91271e35e8a92938701b400b8019002a23724ddc4a90956137c22549b783562bda4d7c2d900e301b403849ab80da176c6fe8017002a269e02180410661268e11b903e8d8f01b40bd807e8d8b1b1404f86c6933708dc02b4997866a405a03bc02900ed2046014881092a700f47fd49238e163cea002c7290009222e01d8eac90270cf481e47c592723aca3ccc335219518ce19a8e9e8bf71c2c7af45e18a0e37a2191c70b10250b863868fc4851f00f47e7423d8d6e190a0dbc28f1edd04be16887c48167077449140b180da005c00a8019118502be5538092815b03242f0409380da005400c801712d50246500822b1511023e0368bee80e3005c6a0406f95421894533406d836e26dc03889a70f3219444e389c30caa266c17580930122023c0588ef71c161bb462f88db0eea01b44cb88ef070e0e7439289ca80db06dc4db8071134e1e6432386550162317c037806d1356110411e861d003e082a036c1b7136e01c44d387990ca2271c03689af0bf6273c32a80930122023c0588ef71c161bb462f88cf0fc623445ee806f015a127430e81e304162e7c0ed89a307ae04bc19840ad80da26bc29a81b7136e01c44d387990ca2271c2fd89cf0162270c32a8e0b0dda233c3f188d719be266c05780ad223a02cc067813501f60c8c2a690570d46179c71540b3836e26dc03889a70ca2271c05886551c16191c37688d116c602cc056853908320b84252406d836e26dc03889a70f3219444e386550162382c3768c5f11a202bc056806f00da1484086856b135604d406780f9180e006c20c820b0c3917ee0db89b700e2269c3cc865118be1ca43aa86330bf51e660498091011e02c477b879906720cdc4e38c31132d1e660498091011e02c477b8071134e06dc4db80b3015a1e644e38ceb186226ac4cb80dd12a6273c44589af0ad2321c294912f095a26ec4d9841919d216d44dfcc071cd1222e4a989cf00e2269c05980ad11161f8c2dd89bf1b2615224a9c799138e18cc4e5874f12a5222e0db89b700e2269c3cc89c719d626ac2a280930122023c0588ef71862265c06e86331396222c05980ad10ba1fec29c8c81061e1064178838718c6186c25389a312fe006c00f81dd09022b2c365900a937f06dc4db863313961e644e380930122023c03889a719d626ac3f189530e9e1be44e78625137e03ec2c68bf913661864637832c92a706dc4db863313961e644e389c30126024404780b11dee01c44d38ceb135630c44cb80dd11161bfc3918353070e266c187890f85d6)) (q (ReplayFast.packedGroup 6 0xccc1965029a0522302669cf8719a5470e0d581a50709470622c848916421fca8dfc1f1066a0922598cb3121c545ce00b9172a37b19dc62551bb8cea0eec3358a9497970ce45e58ab8a3730be43e451b78c9207ec57f51b5868646ce17591ac8f2f337c1f386d70f2e12228d8c1bf038241fa8d7c81907a132d665a83faa35b3fbc61a51ab8c9218f2735c1431cd546a61a18ea4a34f0eec25351a58bb6176403851a382120d7a8d0c06b233f22a4344519d82160d7a8cdc5310129466651b85150de62d2c715518583520e146da82a3050937f64f48ddb15312f3e5e785d91bfa460e3a1873f1356157e11983312306157c6f54dfd979e17642ed8dfd022200541ee8f9e9bfb2f3c2ec85db1bfa1d241ee80929bfb2f3c2ed86c30d6e37f48b088ca979f14b45e791990e9a46146b0852b00860cc28ccc3dd07be1d048b080930a5602625e7cbfd0e96463c70583c107ae0f741ef8ccb1c26458400a88bb00422f3c7c7519791e62ada8cac6751c19464e1cd83fc85db07041ce8ab905d946461138330a31f0f741ef8018a31b089c197518986a246228c5c3df021e0cc2831c6c120c546261ef918782160cba8c2c1132281460e85183311a3245048bb8040a1470f7c8515181873a0fda8bfc351131e04d28bec4791aa60f4c1ea8092a2eb45c48ba517b935e18fa8bcc8850bdd45de23b8642a2eb06bc28382db22e7005400c88cca2e3141c0d782db002d45be35d86b918c545b63e88784a2d7044c1ef8d610a5614b404a516989823aca8b3c34b1ac5459635b88caa2c70bac6ba51618462005c3608dc6a2bf006400a801711c10e361c68e82a2bb1d5c3a5515b979e3b328accc6307ba26bc3a6515784ca098c15382eea2ab1af43a65153869630c28a8cbbd01ea453e03c820ca2970d1c0248bd38de62f4c090514989ee11ea8a3c2010639451611983dd0651450636086c318c5417e82f86eaa27f19cc47c812ea27714bc29888c2a2731dcc44a85750cb92f961fa8be5060d44d61aa835300a536ce1d78db2a263195c2b783530e0544be1a5806ca2530d144f151219fee088c0215115870e0e245728a28a1c3078418c90a185460a1a6b8cc351ae243fa7d9c3dd19d53b8608581b09d9f07ec30d4ecd85d63e2a75ec1f90631391e31e8e470c7d388e100861c9c3b1c4446888cf17222d5470e8e230d5617243994e238bf63eca70ec8cf16aa3e8c4688b910bf61c4439b8bbf0b9644845594c678d7e29825f5c05309490476290811d2142299a577c3dd002d1ad613e8016823b1ad4290852314b62bbc51187110a4e1494470811d14d22fac50682f106720e2488a8ee104d207825f5c52115de288c08e8a690d6a387437688cf16aa3c6c703411d8d6a148408e8a5d0a46296c5778a230e22149c2928c67141a2fac70ec52121c12fae29085250a4e2bbc511852314b61c4408e8a5d14c61ad46338a0d11c21bb446c88db17a21dd47118ebd070e2fac18e82231c392fae29085250a4e2bbc511852314b61c4408e8a5d0d6a319c5068387019e03bc18989db03820fdc5f5811e9d7b2bbc29086b50a4a149c511852314b61c4408e8a5d18ce283484e872515762982711c5210a4e1494470852303c2388c1c3909d0e4a0a9455d8287013e026c6f682d30bbe1d32711c5210a4e388c1fa82eb13ea0d2c18e80ef1fed388e1e08329069638761a689f51d2e276a633c8e105e20ce41c48e2303c209a47678ecd0dda27d440688d106de21d41e085f114be298470e9091047a18f4457c64f08f51ad62908aef1446078c35a8a0d10730ce45868b9e8d6b1484293852511c207e44fa81db03c6047452e8a6315de288c2918a5b135a25c4496853506863af437682eb03c6234446b88db17ae337c5cb877518ce1c9433a860918ba1b7c3068b010be63c0c2768515099a1ad42158839115d319e1758311062e319a75ec34305d61c441e386ed1d7a234446b88cf11b6172c2e48bd719be2d543ba8fa30e6a0fd40b7878d20e20e2c3c086df099a1832711c2f11d9e1bb44fa88d1044a388a870c333068a0c7407789da9d9b2f24486411d8a422bbc51185270a4a238408e8201141a07ec4fa833d03c6438439283871d990476290811d21c21c92891c1df050e027c6f6911d8c8618f4323847a823b1484870811c9bdf1b0c3a4411d8a422bbc511910f141a37bc531833900f205941c382f10a46296c38885270a4a23840e589ad12e224b429a861d0c3210642208a37223a07841348ee114d2145437988d111ae23645ee880b07ce2214184836f06ea123c24483c3028e113c08e845314be08f432186c3050d04763ad875d0f3a0a3c071811d0bdd3b861e38ee09bdf1484293852511c22e546f7861d0c320a8c22081e1223b1ba488bc2310446197a88ac2230009443e88783b3076a37ba887d09d220b2e5439250fb83b60cc2875c383034e057a84fc3d3002d4276078831e95df148c2908aef211f260c5334aef8a42298c5778a5d213a236c3ba908f0a4e14944708523213e43ac0ed81fb13ea0bac8708725070e0ec41fa88ef0782276c1c283310216057a875d0eb21e943de32380aea1eb187422190ef8e4a43b61d883af00fd43ae29090e18d162982855c7230e3e0ec45ca4def80fe2e546f74df389ba1a82577caef213a233c5aa852114d2148c52d870d0a4e) (ReplayFast.packedGroup 6 0x29849338c08a4eb0cac1948041045a318a939ce89187d49c622f85488e7b31fc39e526f84660cc26eac0151baa01c4198526da4ce1cda935c3c7144d49a61e38a30a4cf0f1c515526583e2286a931c01711954986291844aa0eb0f4c83a4dc18baa1af46e0525fa42209e492ec66d0ce212fc36652578eaa1c8a929c1ab18c5494661e8a22a49f0bc4829524b944229640028a0aa2b70d148ad5247869a0c72910c75317cd45d600c8017243944664768a929917027c1f044b5a442492c9298c8b0a4612d2645c97f075e0ec41bb807f09b619c225ad253096a0f0492b91190a62322c3288435119a23743839246991744640d7922124a6484492b84b5078248fc335850722ea00644e187071916493a88cd2572442494c9088613249612d41e0852f0a6249448cd8099119a237425d923f1eca191c5db80b100421a9488c525b9f0e0c7a929c52324a5495e1eb924aa4a7492c91084b507820eec905853124a2494c335874522ea141c00c92570ce249661bb8724a4af16bc224809911ba1c1c92492558c961b32929c2db155a025a928c58b06fa19c2927c015248d492e2919221249612d41e0852f249a195421f86510a6222ec46a8021246625fc1c38df71d6e2f148d4524da47e4934222524b896a4884291924a95d728cc50e86ed05e22baa907ca7f153e2a749078a88a4970eec905924b243e0eec00c844b249b01f4759524b85b619aa923c8cd0b5e491a924c8d510962332923c73718022352922ca850d4a2a3a921c51f0a1149063658092a46f48dc518523f89b6103c222523d94521a94516523b945e2a7c0028a18a47328bc50c82f106e148de0028a1a9e273c4c48a52358a5e14c4919c8dd2463168446f4f3f85e23cfa917c05714653b2e1788eca965f2cbc490522d9a5e103c04c522b98e2281a249c493081b103423d5229819204527c1c89715c22c8446b86f1148629947c18a88a44f0d5c18d5225802a0082911c0412185488625a85310a5e232a90fc52f0a62026290ec0151195486e54a870f145548660f1825c9a7f031469f4de79bce2a4a90bc52f0a62025a907c89b152d126e6009212889b126c26f844ca39b01ec03e83bc9bf3124c2068448896b148c25a801f1bf247343099207241e005c0ac81af0b1634bc25d8281088a19b432386cca41f0b5c906c27b03c1481e1ec83db002d47366fc84b5003e0eec2248493240e47324c5c98b1525481e0d7909ea39b42dc8e6858b02b2005c16d83d91bd647d654a8a7b15262a1444d8a8ea3bf477c8fa4df9896a4834249849d241e184c32386550ca2481c6979211002e06bc90880170356158457786cd0cda077c0d583c1065a1d54199871f23e6485490988fd12062f243ba86f3152e28045178a9d05d637e290acd970e1e28c2909c7370e6a472435291caa4230b6c169866ca41f12d400f844b0776482c03d801b02ba162c57785290bc947d68fa8aa0a41b007c22484450c26136c903d207241706bc0d3858aa40f005c047920585a60782577c3df15dd47ee61980571466289c514889b145934fe0bd815c9867015c51844b58a4612d2606ca69151a30cc52345d185e2303225ac5d1013e027400f91fb0c2634fc25a84bf0a0213fc7b28445093a128432a920507c1004e00986eaa40b006c1e08d2b0e4a37dc85081e1064e0c84904920714a629549028eb6a41304e409d817f01f1481e90092051d6e28bc4f38e251431481646d8775142a27f473f8a2aa40728a45098f5113c148065168a171c4a27928ffca53142e2f0c4f24d3f8ba2027c04e8d3f07c147f602b8a2a9a7f47ec30985d1013e027400f801b078217548fb813f02ba01ec03c817b02fa05e43928f65088a0c7c24e84a10926126c32386550a121a8c35e828703c2084c1938321027634fc54e8a99140627a4705915a9a7f2a4475b88d11016379c46b88a118be18ac3728d3f06e228aa8fdc5d1013e027400f801b08960eec03d815d23ee0f828fcc5a1149947de2ea858aa3eb1c1c54951f39d622a828f8cc5f151547be18c831f069a03d22e8c5230ba13af61ac8ebca3db0d6418c51e5954216ec53351cf8b7629728e5c5bb14bd472654d85bb14c517468e783d7003e0f048e486510c26191422291cb09b616bc2e890b723ca1c941bb81e104262a3c5428a950d4a1cec47e889f0c6228fc8f5c45914c147a67448ecca3cb16bc5498a6123be19441e08eb10e6e23f45fb854923ca479e22c8a3ea3cb191462f51e3950e116452051c9a39e0f5c00f83c10832112c1dd844900fa137c85b84930c96195c36291dd0b5e472454987e70e4a08441c3837703c2084c8f18a8f14f63d7c54251e39536281454191bb132e28728e4d1e10b5e47228f0cd3114f547268ef898b07823ac439b88fd112647228efc7071529473e29191cea3b3445c0f051cf87ae0f048e785d109fe42dc8eb91dea39f47641eb83c1239e14a48e584930936191c8ee84bf23bf2a4c5308a910dd6233c5aa8eb10e0e30228eed0b70d8a14228e5c5290c260f5c00f84452396136c85b858b0d8a0df431a81e0a3b3148c8ec51db8b7629928ecc3d7077642dc8e991d78eaa1c7a8eac22303c1474e54991d18b4229428e7d1cd096a43ba8e6c58b06f21c928e5c613003e111426d84df0b1614241be847f0c6e07828e4c60714f5471e1d8807ea38b))) (q (q (ReplayFast.packedGroup 6 0x486c8f08a8f158a49147d488fd17ee227c31591bb8c4a297a562c419150629648dd8ac4a5db49ec08a4f658a463d926ebc09f1bad40a604b8099012a40a2950c89b144d47ee1198328a3eb28149768a1c9ecb26fc5ae811b0892195c32591fb023626fc224864b0cae112c5ae83bb00fa01ec8e692f1041a077433891f4937f148c979811b0ca219143098b5d096a10647b2923f00f601f4950871f0e4a1bdc1db831d019e26fa97bd1e314c526fe90d8b9918d6162c2d78a95248a26fc52852f58d4a18c2979c52302361944322861316ba3d94950861300f6194c8e691fd25e314c49714b5d82364bc45ae86450c96148c22452f19842046a972ca7913f6244c50952838dee1d225aec52302361064941844b08920eec32b91eb25ca2d745268a57149e294c977c9f314164bb633b879896bb4ba42d08a811406286c2f881f116ba244a972c07d0a624b9410681dd0ce2474a973d2a514cd4a0e08d86131eca12d4328923f0a624b94294807d08324b9c51a8a4f14a6292422c85151ec6294407d92830ce14b9e20c92e925ce4bae2d08a98a5d3168454552e78b42291453392df08b214544238f6316c603ec94e835506554b9603d91cd25c70c7c18c835b01e94b6e1d992daa5c31a9466752df9516299c54c8cdd14894b761c7839d140d4b6e29891ee83873a24667411b8386475c08d52d99d463152094c32902520cc296bcb4f0f694b561e38a1ea5a701c4631832e823714a408d4e5f8dd6235c1f38e5ea5a314c4891524d945a001450b411b8386046c92652cf81920102966cb2111794a8e1e38a28a4f706b493d51dba3b62a7a93dc1a50b15493654a8de724f53636667925114612d3654f8a8d148e29a437584591b19046e951811b096a148c6e1923f249a2d343388d6102ae06b42c552a38236070c29192a082bb0ce450e411b8236070c0ae86130882191c32a92a3257b492c2d08c32a5470c64199852925464af454f52a1a47e1114926866b0ce24a7c03d801b25420274366411b82ba4734966864702354b368e681c302ba046c22086550a524aec951d1f30dd6233c5aa92152546484c1a183c713dd4af695192bb953a4aae2d08a54a547485437988cf16aa484c1e391eb9462467e2d08a209cbf2a1451f8ddd23d612222c2c37509270dbc0c9814a8387057495e871f0e4a12d429185290a62070c2c2892f10ca16bc2ea873f09264aa472f84450cbe4aac6a54e5f8caa10fc6fb8a911d6e233c3f18e5ea2470cc403892b90085397e53088cb0a9a4aec00b48658e9a34bc2c545858a46057430984b521662d3432a843f1bee219433585850e99219695a89af002e468a0e1c15d257a148c29884b50bae448c04a874d1b124a8c29486a30a461c941c387150c2617f425a84190caa10fc6fb92c10ce207842c48213038625144c489c5145e28045448a55152e2864175833505e221944f3810b036206cc1fe882310c21ffc44f85391dce18ac06b859f0bee3c320e1c1871d6e382c46788d911b61f8c4428775259a045c08581b10366070c962807f1f360a246a78e5f138225045168a531dd20f0c8394e5f9d6e236c3ba88cf0fc6235c4508cdf11a22f7470592c70c561b9495f8e5f21e627ca72fceed0026467c750854d1e2e397a966ceb711b22f441af832b01f64b345248a0d180e276a966ceb711b22f447058f1311b61dd446787e311ae337c4688b6323fe1534964919f0bce4b2e36e82950dad4b264ec8e9713e5467e77692b10b3e179c035919f0dad4af625a92bd0bae4572963d0f313f53cce1ba8f3306e14b164fa90f314c54b0e37087b4a58319a413b858b029e01fa951d23f254619c2943c70b250d30165218a8914ca2a5c28a8459180a18c2891c5d70136027430985230a5214c43a680950d92191c31a844503c201f489152bf965a247295ec523096a14c48e990b3257a1afc9429216a57b005c91889c2a57703ec95cc22d06614ade5278a49058e28d295acded242d4abe06e8012a54b16845244b4da47e493494f801682bb2d3438f875502ba148c1dd92af0ce212d495252b3a2da07d2958c17500254abe5a685310a46057404a91d7013602741dd84b50bae162c3a681a51ac21b22956c6d905d627e20aec523089601f403d83bb0a620574335867125423aca955c34b24e905765a6871f0eaa2d3429183bb0a62112c03d815d0b1616bc38f8df90a5212d42ea873f25522a4432d86eb119e1f8c530854d01f63cf2954c0931bd625aa953c0c300812d3625a8419252e148c298844b08920eec03d807d0cd619c494f8eb303be4a8404e8b4d0d9a4a962eb92a2969b14a435b864f169a49f4951c1570b154a860ae86b50a0e162a948ca4d2522295a94fc66b05aa19c2814c015138602c400b902922e54a7652b8a1b178627a294dc09b0d9909ce35f82730cd94a666c48dc305ca175c39f823d0cda0b440494b4d9866015c91d8a2713de48ac5038c6f0c1a0cf45a652978a46474a94acdd52453089c194833106a248a2949c20306314a46529889b149d4a3e3ab87489a5f1404697528d91a24a2e405836ca51328cc5508a1d1b2e4a1e1ca8374a50b1ad43364157834a055c19881df0129468e198832923460102941c12f06614a0669f831ea4ff299c54582c7148949f61988329069a3ff293dca9124f31bac4678b5524ef) (ReplayFast.packedGroup 6 0x2d548308e070e62484a830c8cf16aa333a820c2a514621bac5148a2d0d4a233c5aa852924a140b6308868d00d9407e2fb86289e77403c79d822d24b92ba65ee8b9106462ba45834ed38efa3b4a342c531115906660ba8684831f06640c74f3b83be403a647c39505e20dba57ac0571451063e0c781228acf183c08d449b86760482152c8c30cea1844152868d1b5a05940a992290936195464783870ace2a2454b8a9f153a407c50045679c163adc46888d711b62e445ee8cdf0eea159c4e6894d13222a345508a05143a2a6c38d8d1705d646a426786e30db20ff431982c50d4e41022b3c8d719be23445c88d9f1516280c54c82eb0d4a1b6224dc5292452059433a849b128a26244e28a89152e2a7c54e8a431432299498086a50e0e374c80e88f311d60ba41718cdf16aa1b5c426902d20c1126e91481530cea126c5468aa1148e057450e8a69073a1bb447688d7119e22843f18af50b5e0b1a24dc5671516291450d8a9914ce1a944868459119e4be456a85af0e5e126a2b3c1530cea1c1c24d85af0ace3cea24dc1530b16198c3338c2d0782126a914c1531f0e323e64785af1e7714c4297838307020a041e08f3b2491323e2c5866707052bd6370858b0a523cec3338af518190a9646186110cea48a429482a500f62a44298852323de0e1c54a91df0dd623444678b9116aa1c6c8f289a6854b1a7c7c3925b210601e4152834d191e148c07a531ba48a1cd2914d1df118619d498d86550a522a54990869f00f6137427083bf263e48a42d789a711f62e4498e8a92a45314c42c581590a5e0df49149262a6430a94158931f8a520dfc54a83c1248a2a4497c86eaa63b2adc50a531b8cea2a549228a910a52477c7058bdb2392179c7f85319948a168451a5317948a1164533531591d219b2461d1d71185427e1ea909ea62701041965311a35227f2985c20b055a23a41bf48c3a52e4c2c98788c30a5e233629888cca61742dc140930b097612fc33681ff00fe1b340a9921124594c3e297930d8a622352461d2970236230c30e82010a5e14c489d89bf00421bac25d85890d4a233c7c38b5507020f0479d873491874a5c37588c30a5e14c479d89bf050212fc2c4930c91874a5c08d88cf16aa18742978531137e12fc2c488c305024c36916866d24221b32461c52f0a6226fc25f80970082230c01086cd0d4a19b439a88e907823cf2985d0b70502078425f866d05b21b32984c11b0c392ede00a8bb6a60f14bc8cd52f9919e2d5446b88a10e6a374437092f8a0eb41d41c0530597361f12981c2ad077d4c061ce8a18a5ff025c36452fd8a2a28d297dd2451529479e8f38630a4c71b1423f850924c54be65338a450f6a2a2a670cce111054bce8a689e8a5e306e4559411b8a5e046a96cc35525d94a6662e8a029d87478476152818a0e1b2a932d1e71a01490650a8e9913f924be4979280a3bb282c0f889f2a34723645e88a1514a2301c4f14ec3950a2a5451f8a61248a37e66c987b49a5f0dec3384ac584460ca412c81e0934f491439946c782b20e12309c503188912d628185070c85113613a81e08237046c25a85230a6234bc1dd89a71a5e148c22586c70c261124250849d00f60eec2988529096a113438f86f7158a49ec1954ac581f207148d1444d8a46184c4328ec31a5e112c03e86c70892195c108807b1bf20eec2268531023612d481483bf0702056456251a3827a04541954ec38c26308494b4d2f8a46184c298811b096a194491f8d2f134f42dc4d34d2f8c26148c29488650ca2106494b871f0e9e28fc5428a61152a37746304c6b947e348c5474ac5870236442c391dd16b92196322864b0891184e08d8c6b0e4a1c7c43285230c260eec2988ac50cd619c44df873f1a5d2b1663591d70a62184c432811b18d6232c32d87250a460eec25a8ac51d8607847d4c259185d3b0e111865a98d7148c30983bb0a62046c6359296980b499450148658c2630148eb8523089601f436384490c9e08446fc83bb0a62046c25a929910ca232a602c6130a461b1c224864f077614c408d8419252e42dc46a88c71182237401088bb0dd619dc76188d0918b025c04c80952481184e309849d0a4614a42bb46138a6212d44d388c50c26148c3238c049cbf4bac5294d2f86f6162a432c8651a5e36448488b5c8c271b1c2988649096a184c02191a28c27046c39285230c8e48fc30984b5216e475c697cac5070a07842c386350e99231646285310a4648cc29188c51a5e301691f8fa90235231629186c70a6234bc222807b01f2106460288d5007e237c4638041012a004c06e81c5026a2312602cd2f0c26148c91f811b216e14a439284b50832475c562838503c2161c109874d0d46397c6024d2f8a46046c21f90ef023612d429892331f5234bc63e91d2a4c32a3c87989fc9a5f34bc2c4922d85020e12363c5230d8d21960ac85d710c948368fc8a809f5342dc8e94f65a25a2b22562c37b04f621948fb8ac498d742dc91946c7823612d436387e723a642dc91a4b5da41a005a562c5d7002d26fe85b80990cd64a7c36646c789b60eec7c3861306fe0e0492d815b0d8e09e413a922c823726fc7b287250236352c930411b8a463d944df811b0e4a0ed46fb84db07661c7c37b8b5d096a112432b864b17323f6407d8c6b042644cc2c592d9063a16bc6ec80cf227e)) (q (ReplayFast.packedGroup 6 0x1bac11b90c90b4629429bdc2a50cb6345493c937d0cea08dc55d816526fe4dec37590c98d4a234446b8bd719be22845918b0118763bb436c8f7504e207ac0f982b70f1243229bdcd1524f2116c9be85f126f64e065679256a6ff17c450b8e91133a24743758c4b11a2235c5eb8cdf11421b6476a8271052220549595055867e1c3c17890551f4641348298c81052e3ba29bdca1713ca28b419f870f05e22aba734c4f50a3613ec3354ac18e1e39a4274c70f1c95116e22d8a9108b62a149bd8387054a196c32c927908b62a3c922805126fa19d450a8c890a4600a40f9890d0672235c46788db15822cc47f888a116aa1dd42b5803b212602ac5998a6109d229444268ee8a6f30f24741445ba4f2345422d8a8921bb2a5c9bd875521ba2b3c38f50dd8d4a17c450c8a2f1c6b1c3c1788e35199d116e93c8d150afe4dec1c390dd26fa19d4567852308b60a9432c865b24f24de437586a500a2235c66f88a10db209c41a88d82a6fb1d5438f8d1488b726e44be8a13149e4a8c51483390e1e0bc43768f2b11a2233c06f8bdd10162d546678737177e116a86ed37b24f234543aa871f159e43729bdd2571a294de60f18c89142620e45144c898be2312a560c6a511a2235c5eb8cdf11421b5c28585f10d4a3224560537795761c929bac339142543765438a17145a17c4375870f05e243729b9c529241d49e693c8d1515224dc63aa8d9aa4f3345429487551b361c8c1d6921b24f14dbe297807b266e0ed418c831f04aa039c0bd891f0b16199c0f053638e4a489c9a8c0eb15754cee28d84a4a3ab0a048ea4d159a2a4d8a998c2ff0c15483e2978531224144b614081e09a2b148c152920d054a196c9078d1523e24dac89686eb11a2235c4678bd717ba337c4508b55266244b454c86a51daa286c19c89c9131a25242f886e31dca41b43c0852923ca4da439d8c4d109a0f243c6533195321a9499d87329a2b47c4906936b225a2a6437586a511ae233c4508b550fc609c4109852900de479407d873b06963452896c89b0e0e27044a089850dd62344467912d16aa1ee45eb8b23172217c439987370d4a1ac44e08a9926a24cc29b6ca9925c228c20bfc17f03020c6a9b5ca531136295a9b4ca631136299a9b3d1b90f010e8e1d1875aa37346e43ad5343841a07749a1536584262cc29b1c52323e54d8600382f7039e16129afc777153d315e62b858aa6bb0bc43e5535b8a46293a9acc2ff00254d5e1c4833907e94d5651182f114194d4e2dd8a36a6a31a0c62582971b3d4d3e7038a069cf702ac05289ad08b212321cbc3971cf54d3626b8686a697438c1608734872f1a0c1cb8d9ea6930c8c8f55169803e45a29a3c04b091d4d1625d90b6a687334c9a0c4bb0ce1334e669807ea1a301040218b7090b70f24868451780d61e0c42d8516989b1abc23086288a2f2acc28b8c4ca67f168454e532f87aa0f4c5db40d3867a034a97cc04d049944b646888d7119e2e4434088a116aa4cbc89692f8a67b029c05483faa67714a48f2533980ae289a794c0151e514cce2748628a38f4ccc6d991c6a66f37dc3924e7b8b4e39ea42bc8570a2d4cd67c3933387020dfc0a99326a6631a04868532f8d060e7c6cf52d78b7e4b5a996c5a113514be62df85c125f22aca995c2190d62438a994c4d70c0d4c9e13c807e8d032f5c34084d318754c9601e803b0c5d4c8e358932187921cd298fc4bb09c9322620c8c8902354be62d3878296ef0a845bb50d18b56434296bc5c11dd14a2621486810c0d497606f839b061d3aee3578eba919b03ec09148c386860d144e842a5919a2a7c152856724ba1a2c461861d1466078c8888839143949764668a94a22344444bf48cd854a233434591d6a4a3254c3145111855a1a2c1008df709763aca466c8cd152141966678a20a0c3337c6b6ca8f1bba1b5a466c77711fa23326aacccf140d2336466921b24ce4c6a466c2a5118619d434586950c2223348418333225e2a449228d54919b0a944618b950762054c34592451ada19542948a91119a1b845428a3f0dd64b5c53048cd9802233498d4d6d854a230c3458675152249147058d558dda235c66f8b4d951e31744fe48cd87820e02152c5671aaa2334152834b1ada2a52152cd55119a195455082a514661c2c54d8a9f151a26444a689cd0ace287454a82f10a521bac46888cf1722202c2fd83230cea19f48888b4d0d461aa4353866d04d24a24647819302d62b225a6c7e3148e2a345348b4d20ca33027bfc0fb065923366aa8aa1054a2a7c54a922f140a28cc54d88cd06660d3437689eb11b60e3c1758f7e919b159c816852f0c3a080446650418b5616a43c04d558ace49446aa9041069635b2820d0411aaa19545218a89152e1a941528a2f153a48542b38a1925f214a4532845924ba23f447d8bf7113e2e4440587b50c6217e4109906107820cbc98ec0fb19814be61998ccf15d223ea6aac2a5208228bc54e8a9714024974481877525f20ccc1c78d54a5f341041528a2f000a28649288567205a14bc30e82012619497682082a5145e2a249708a96a4a34104548524981fa254a8b1c38f22c541865178a9d152e27144a28a91143217ec19185d1191e135c33a816b04d219b43388789097e1fc436682b304d935b61038d6d0c39410682082a520c21baa914c1090081418690a8529119e) (ReplayFast.packedGroup 6 0x1c7a0fac1f5152207fc2b381f5054a09b43458dc50c3a44444e3865f11d22b0c33686710d7e12ec2948bb709020f7c29185311cd223545f581db02160cc24e3c68b0c3a4e6c0fd8659a2d24c32136c1f5054a09b49cb41ff83ea2a440ff865b054a1af435f86590a5e14a429893ab258119660fa81ff054a09b635f86bd273e2eda0ffc1f51522196432d81f5054a4e5c291852f0a6223540ff921903f24dbc55d41ff8e9a0f0452a8a2f143238944f3805103fe027c25f939505de19cc89f8351016609720ffd3b526fe1d320fac1f51dc209b49d092ff03fe4e9410092b50d9107fe4e382a503ea3b842b3826d25fe07fc351852f0dd6235c66f83b700f64e8c2c5817d0e461c943a086750c224ad41438ac5169907fe34b81ff0c3909b62948523138e0a940fa8ee10ace1d1c1368f8f0cbe43445ca86110d2a1c74870831f0b1634cc07584f509fa2faa868c5310a5e1c9430e82010622488a7c7c5310a5e4342136c2a50e9a0f040fa86eb11b61dd41368e0b14563e3c4fe426d854a271c0fa86eb11a22f743a683c11dc2159c2fe82370caa09b45158a15076e04fc5cf807b00f234cc0f1809f243e0a1c8ec53bf945a4ef662e89eea7772e7c50a4f8f951e3e3c50a53b99442281c60389d4a747140426250e18e4a2e5430890e0876f2e54392861d055a0eda870c17b063d1dde0e089e2856b081c84b426d8dd61ddc4688a2b101a208c5ee8a1505e20ce41c48b9f26ae42141b681cf056a07dc13687e90f993b8632d81f5054a14c4294852321c24e8477092ff03f24e8a97fc5310a5e487c97f4ee194561bac46d8775119e1f8c46b88a111a22f745eb91e114f62a144de8981127a28545288a6105e23b8419c839116320f0c8368ee8a1c3148c29485310a5e1d341e093b921a34edc868834b03f2088c87053b994563b8450a538594a6285c60389e49dc30bc437588db0eea233c3f188d7114223445ee91e1151e2a144de8981127a29445308ee10672421c58c82e327094ede1ee874ca76b0f7c3a64ee1a6ae28520fac9c703ea196c34582a50ace187488888e90ce212ec33686bf1586371432f84f50a4614a42c4848112fe1c7c5f582ad0e82082c03f801703023b829b3cef7173e384a0fac9c703ea159c345939b0c3a45a40f1820703f61bac4688bdd0a6222b45cf88c683eb0a940fa86bf0d7a271c9b393ab9b361d049d553b18976315a9d5c52906964e449075367854a271c0fa85290a6214bc960c6bd25822aec331858b029e05f494a87410e454b0635f86bd0e3e1c943a08d4b1e7a318c02092c115892d261fa83f7056a06245a453298226318a0fac2a5138e148c32c852f0a621d1c3a681f524322aec48f81f926dd4866864933697d3134c99441f58dd623445eb83c10a6214a4297871507ba0f7c9d8867515761a4c38e8165215e07d49d58be906660ce49078a11142601442f8921897d3059437588db0eea23445eb88cf267a2fa437282f705e228444b08a0b123a1824303859f210a10849b34be9901621d45f493b3942217c450953ab944e259451489a11442281c2f881bd06720bd455741f58dd623445eb85310a5214bc11b87290afe1b849d581f50666483c0288339243328444638609044648620fac6e30dd623445ee92bf02ca236c3ba880b17ae14c4297933d17d2284450588c71dbe167c0e590850f0a1f440fa4be987120fdc79581b3019e061409f858917d20db29d8c7250cda371435a82a3050507d65088a1303ea2c029d7ca27145217c455753ad8712285a9d5cbdd17ae1b8c5138921145226845108a070e260ce42cf906d1dca1da29d4ca8f1c5627f29d3c34d02294e962988501243e162c100892ea74724bc95a858b0a021b229d0c09d01361b226e2c6bd1b892fae2bd8beaa73f0f7c8ae539d8032005c919c01524654e6e1028ed8a73317dc2fc875d12a63cd42a44dc1813e12fc9ca86730cd60a0c346801f0a3e3704294847ea72b12fc47c49c7a72a1d5c1529397138e4d6e3a582db26b54e5e69582a492cf12fc4b353958eae0a943a5874705b6148c8e993938d7a48c68c783df24614e46969810b1e794e3e56682a307794e360d081ab027548c600a9230a717235c486538980f6315a9c3c3431cae4e161c88ee8991f1c2c6475383a4224e0633680b30c394dfe1ee8bb692bf0cf44af4e7b937239ec4d2537d802e0064460537b947629e41638a5ca6e3293c5248ccd14694d6e1ef89c2a463005c918527987b231f404b51d78e361c2c8f550dd8ba61d1a864c4bb0cd534561ed92070032005446f4aeb869a0c6a15bc8a119be1aa487182b70db10a9603382a5153e34543aa8a9515062a342f88991139a366c50e815d121a23445eb871f0cea2aec22d8c4718760594519838915d639f482ac0d71021019e152806714f6019c1528d1520aa284453c8a7d0d4a29fc3aa890d119e2d546678a2708b6475a82ad3711a29019e0338a9100ce2a2493c90dd1a2906f62f881bc88b72b3c39141bd96022044303406780ce2a1493c80671426116c4f0833f0dda233c5aa88d117ba34549be935b150e24e44be89b920aa4e045144067854a196c32c848324f2116c9be8675046e4dec50a8a8f26fe14d437588d111ae23648648bd711422f4403389e318762ccc19f81bd01b21004092842b009e1dfe3bf883aa6ff)))) (q (q (q (ReplayFast.packedGroup 6 0x346c3a7865d27ae1d2c7268ead27a94f6662e89eca40348045294ead8e960f7c16d83c11d5a1af4665918f15de00547fc8e2511bd4f5e5618ba303ea1d3c3a58d1b1b364f564e5920b8a021d3c3a5871f1abe482a561cba303ea2b0c29493d0a7a7044486153d18ca6194491193c327972bd49cbd22f0d4a015c51189ef143e11642dd851505d64d4e56a88b30db949ae39181ff1bed488e3298567069e14c42979223040231648a3861d01d62e5280cca2d15362a1c53e870f0be24062561c52915853b0e5138a11150629344ef83c71c49347e50f8c1f94124b5471289d6958707d49e58657158649ac53c4ac383ea4f2c32b83531d862b0c60f8a29149e2a345098a5f239628f421385152546381c71288fd12022784430884917ee221429c8d1f091d307e2f88c6114d2291c52c8459084e14546348f63108a03ec5828c1f181931862f886a5279e4e5c9a984270a2a318471a8a22a72f28349cb8a08a6a7287c9a98ac0a79f28d45248d9326e14f2e7618ac3174614a49c9d33921a72bd481dc5f1249632dc02b922f12422684511896513de48ac35285bb1a02117c230903b070e1c9433a93bf1fce324a81dc2eb066a16ec35285a30b3e40ec5ad8be50cf6434a81dc6e305ea0bcc399876111fa1e1433d8fe49d872b0c0fa8ec30cae29f450b8a870be228b454d870f05e214a480cca632392478c63b4ec3950e2b0c5168a9b14fa285c4ff870f1c6317c47184d1f8c4a17bc067804720752b0e0fa834f158628a45438a4f151a29e438783c71a3e195c2948a3d14be472c90984270a2a23f4480886110922fdc4428539091e18942f780cf008e03ec08c81b30266278268fcac303ea2e8c1a785291bfa2a12561c1f52032195c2948ec31586406429481f50cae14bc2248d1f24d7289c51d8a8324d629743878ac49a3f2e8c0fa83590cae4e4c68f8a231442287c9cbc5bb139d4e4e2f88a69148e296421384590a2a3d8c5ea80fb1bee0ed45cc84bb2415347e2f886a5199e23f4449889f0c56084c5848fd903560f8404f851d26ba19d43488d1f225d4d7698f93369587406429481f506b2195c53e85f103ea2e8c5298a4114c6478c5ea8ac31bee0ed490584bb151d482e9058c56a6b70abc18c5019a03207d42949231a5f628ac54a91e1199e23f45fb889f0c56084c58490e181f640ce3128a60a03307d45d185291b361bdc6fecd9b0a6214bc870891f0d222aec38e806d0636076c0758ff69747148c5d14dc181ae40625d1d1f10a46370454981f5272e19449ae85291b8229143298a0314ce11645d18a1b14620e246fe93cb215137f654c82eb13d237f481988eea1531d1c35e935a9b8337048cf4ead8e961d1c5538eac9b8307d49cb865323a63dac0fa8ba3272e4d7429493c90e16397c2b3939327961bdc6e086a30d7e1d0435e832b25a6043c2978ff70082076c30e8675215137060fa86510e9a37041ee9230a79707d437a835527961afc3a086bd279b0cac08592d2a79707d41aa86530ca2263c3a68dc107ba0f7c631801524114e4e3a58747154e4e4a9e4c5a114154d762918ba303ea4e5c32992bca59b4b342464d818cee17c438590ff11e24d7447888931766078c4798cdf113e212433b85f11412145461a8459091a0b7431780471b014e5e2919396a78f11646c98b32a78b4d74478539783ea2e8c2948f99a72e120c32b9289146226344e48a991502280c5338a1b180a17c41788913066a0bac1c488010ff62f745f28b9711421f8c41083c50786093458c88ef1f314a2694491f8a7330f0c9cc52898cae4bbc72f91eb0cee17c432b90ff0e1623c44498bb30c0e4a24210889f0be24c943e582f905e227b44ce85a300ed4bbe52992ef14414e5e32e8353272e4f068fc92a50b42360e6c18a20a3eb4f0c6199029278247d454153c3a49a2a6a9e0c89b000a28429daca990d4a2a829d5ca7d0d4a2a0a94dc09d25354e7e5188a57154227a450d939ba4d238929cbca81184a295a99dc04501324cea5d1c52317454df6329834f26f94dfe00b9224974707d45d18653069e474c9bec567205a1874298852f26df080491143e387c618a26f3cde7152a4c366358a609a832fdc6a08a489e77194c2b3834f205a14c4297861d1e7608040208b08a54f4a9c4aa52ff884e291a5d1c52917454b7e6318b0895872e6407d8ac2a05340a451950e19e762c247ec81ab1f1f48441f04ba383ea3e3c5408a57184a195c5d18a92984b299c2f88a99139226344a48a45084e273c96f85b90b7a211c4228bd7160a2c0c3038ccd053230925d1cf8f150207d45d185310a5e2374950809d0d7a4382950c34f15de2e647ec927503b6042c62a4ba395322a848f292150d4a1ccc47e8bf7113e01bc13880fb17453e3e7c791d0a3b316845294f8f83ea3e3c32b91eb23b247e290ec01526f947661ac92a50b42360e5298a350a2a19dc22c90ff11e223cc4498849113e337c5d9848d0fea30d40f180471b053e3e8f591f91f1e3ac48b4c5a10a5e14c43858a5313e6237c33b91630d461d341ef8aef21c312fc9c48966a1a3078c067831ca0534a845164f8fa3f24dac44d92ea9dc30d3c89c85310a5e31547fb81db20512fae2d08aa097ab109c18d8319019e078c5ea4b4d83b6010a562c45918352b0e7ff89c784260ca2136c3df15de463c90e41ff8d2a) (ReplayFast.packedGroup 6 0x35c29888d5039607ec0ee8a010cda04b4351925090a32a5c1c482f114aa299454489c51312251453f84b301ae0c2440087fb10062f7457088a10fc62dbc4108b190a720e444288b010cf61f0c774485183e6181415b8ee889670e2425988010ff62f7457088a10fc620840de8b190b3e0e4433d87810f1a1f0e35490930c5512ce1c482f1061234940f981eb20aa167c1c487810f0621443ad845f0f86208c1c884b3114618bc31490930f831a9c55944b390e21f042a485b909651f0e22f8bf7113e1f0c58c84b290ab47ac0ff92bb0afe07fc8e98c610eae2cf42d090a915410e8e06b859f20da07ac82a806b0f0221541d14c618eae295c6308e71071e435c49b501987921ac439d4e719492282c52c890d0e1e39c26fec94513122a2452a8a6514322a7c8ed82f107121c3c1e38e0711fa23ec5fb87cb101618942fb85f92472168c05e8f091c81360e0ff8a90967b1ca490a83c70b422a745338a1b167a2432630ca5514ae24a44d48a0b06720e3c385890d05e223b44688bdd1016169c18383090b4a0a643b487810f7e1e8c3f4936101c6098605c8f32840b168450d41ff8a52360ca0281ff040a40ec56190d304c2366c630835b1bfa14bc9b184490e3a37dc1da935d0976315c04e851c98c3360ca0281ff040a40ec56190d327ba0986824811720324ffc5608a29127225f45278a132546472c51e8a790e1e268c9098515084e23f4430884917ee3f6c29c848f1ee60982560d3ff0d4a31848e78a3b1422332451386e11581406680c8a16a1a71a2c30b93f50c3141261f485790e060d4c9e5503b958640ec9f893dd2077360ca028ac320762dac734c68b0c2e10fc734868b0c2e1c7c30c84350a622d347fb913506a61be447484ab0d3614147fa503b83fe360c561903b27de4ce486993c2a07708140ff8d8307d240ec514893912fa26e45278a5f14264fec4f0503b87d23b0c907903a87d3482c516420583fe50146c18ac314d22964546894d1322273454d82051ec62a0c2f883e9148e168c2cf8459139e109c63485b90b7a211c4228bd7160a2c0c3038c0d209233321f4cac3040a4fc41f44f638d16444430c43e9a7ba08160ff8d83280a2b0c917940127de0fa4345820487d307fc54d8ac3245e50049f78a470a2a29a4546845906ba296454185f1084e31a47b1884501f62c141f4540583fe2b0ca02940b020a0d741ad91fca81750140ff8ac306aa1c0c2ba8a95150a298490d8c6a901f0f1c667880f1e7d4c4e298852f28122d340fd9312a81314bc57f50b98832011c22790b8a80f3b344f6461f8e3a187c6fb54058a524f7429481ff23fa483e1a9920ea807082430c540194b23ab451953ff94be318452e5019945a0bc480c520b878e4802756ca69129a26444e689eb143a4fec54d41ff9b062b0c3a786ff069e360c3a78ac31c7e3ab46c1874f0e96346c4e581ff2416346a9ead3d514193a1e52b8e871435360e2948d82a7fb137430b536f840e256a837c20120dd475e06e88610ffe2f0c71c830ea24348fc73a50678cea1b5a6c1cd8320ce2b0c8eb936ea0cf44845188a1b07120bc452b8a67151627244c689491b062b0c54c8e870e064fec4f48575148a116428a852f15fe078c83388230a6223745a681fb0652280c1e08e7ea0cf1ffc424906706194fee1c482f103820cdc7128b61078a0f0c3fd880317ba1f8c44288211a9e0ff455982e91d41448689091f0a7f31d4c2ae42058c2e186491f820503f63aca9b7c34f1f2a14c4297936f15fd44862d09120a7e7345c17491b0a24344846c18ac327e614c429788df27ef080457f53f3a242360c5618a5114162884385852f15fe4fcc4788ab70cea185c9fad23f253f4a7c0598670a7e7078c3ff8b07066a27cc0fd853111bd4486561912127e244849eec34f27b94fc62ba835b0e05448689091eaa7db1d4c69e5121a2422b0c02b93ed27df15d427753ed9b2e16849f5ca4914b2282c4ec83c727d33d4c7448c08a7cf0d6c7b65121a3d6360c8eb85a12241475e1a78f6d27b944861c78a5312da26a4494870b1b06282c1789121120e0d541a989d92592208c41087ff0f962e447e285f70bf21d6c7c45121871e294c6c18ac30aea14c42978a5122421be4756cead0e8d448646f91211fee4b240ed88210c322e4433a91d6a7c70d747b65169889e142c251401186760042879ca4d1416294c4b789f29b07360c52b916927c63a1e54c8a311d0e0e241788333038203741848bdd06a620848798a02a2d3360c5408a5715861c0c8fa89e922d24f1629493dca3eb2a2c2b68575184945a65188a1b07120bc452b8e2501ba0cdc1e0830910062f447368c069b074f141a791f927ce16848fa8ac30e0615d42b68a21149e29245288d8322d14f9e29493dd27894f962d08a4d06a64bba9e2d1f1278a1c2c8cf53c58b4228845268a0b14a617c49e28ab8a3eb4f948f8834f06a647d29f2c75315861bfa9b5d36b14994f8e1a78a1aa7c3381c27488faa7bf0ab403f53dd8a6214bc7fb8b4d17794f5e062817b01e94b062b684ee9747254c2a44ac38a4607d65d181f515864b040ffc74f03fe1c8c3a58d1b0e3e14bc3458b952746272c0be91f6a7ab288c5248e2513b54b069eb8ac327aa07d42948ba30e9e346c38f87230a6214bc6a582b125821a729edc1f117c94f565618ba303ea)) (q (ReplayFast.packedGroup 6 0xbec6ec805707d24a9452e8a6114ce194c560c68b166a02cc33643e98f320bec02b86e11d0e17c42d790cd07d2068c560865321a631ac54a4ac195062b0453e43e985f6015c7568ec307d2381c3298cc911fa240460f886117ee22147348b851f3638bc9fd89e2a19b0bec02b86e11d0e17c43a9930d27964832743ca211492296402b93eb078e068c5628a348f33175c2ea85f10b5e4334743874f246a1e645138a2b2672384a91aca5d14c24ce48af47998f321d3c2f8923526e6398c9e59339147e37744fe8a8f08b20bac9a983dd19294dce3a78aa723c148d600a8019002e230474088ca8f331d3c3cc92350be24fc499c89e3130224f44de93faa6731a2c35f92110e9148d600a8019002e3fe443d8035103a4fea743d0cd0bae175417d85a11d0e48d2986c5a127a54bbe2d089c2a19b175c2ea85f10dc216bc5288a4d274a433452b92c58e9e3a02866c7fb14a61afc52482fb16d64bf451a92b708b221ac4378b9107ce2adc244867508324a141398ad88e0b0c0c3828a290b5e43349f08a8ca41723ec70350cd8bae175452785a115161d3c0588aa715093e6600a8019002e23244e788c098cf1afc52847fb802a00649774705860616bc17d87050ff6288c5188a2d1f32319c5198355219a4f447b690d3143e486c66450cd946628b45188ac103464e4a633cc6714613e66516870514620bec6338e35272e4e4c9e88e69145538d61a9937298cf17542eb874f1c262a9c5154799a5124f543cc47fb86064f0438285af05f61fec866805718ce068c71a8a6314d24ffc38793d121a64c3271ad3e11536291c54a89cf15064f4486941a38aea014432b8dfb0bca06b40d18d8a98cf0bec756920b0d4a38d23fdc30327821c142d785d50bae1fec6338a670e9e457c5538a6098cf319c1aa8b6b246a1d3c71f93cb0ace4b147cc8459058e340443986a30eea1d241e083dd1cfe3ca2962d1e31a021a8c3a48a8f0d164e0a91ac9c307ba3d0491a4c6785f6319c3a78e4d1e1e3e648cfc2c717ee220443783e719be11644e78515136a167c38f848d0bde19d499c8c349f3323245538a3e9193005400c801711913c3e53e8a41084e0b1c8cf886a98cf0d545408f9923ea1c0a3fdc3030e0a175c2ea93c105e216bc9e9874f0e460e1c3fd89db03820cdc5b08bdd2512208496247fb98ce1d3c17893d527ba0cdc5b08f0f0ff6200c3f188851f3638bc9fd53d58e3e1a2c5474c678e9e0bec9f293d522be0f046338748a7cb1d3c944879927ca4fc64bc8935136a4fec4ef53e59cce20044018ae11142221459193251c5e4fec9eecff9154e278a3ccca7d13fe38a43cc53d3929227245338a99131a4fec4f453c18b5e0bec52993c114b21c3c1e38e0727d623f44818d410eea28d473f857506aa35dc4f953c18e0a4f0452b53cb86ba329a9e0c74f0bae1754528852f154e0054977c01711bd4a261a98d3d0af21c0269ec6571a79467e5eb9068a19b4f845504e6787120bc45b0891313a11c168cf8e670b42175438582f10b5e0bec5248a51274a1c145b58a3508b231da382ca530e2a4f9452692ef0cee4f047d292890aea1c1402884190e7e12a425690cd2787138428d53a58bae17542988993273214bc46f5399802e2bbc95c4e678b421c2c17885af1cce29629c8c45f18ed4d8e47d8cce8fa31e043c2875b0fa2035c184830d066a07da42ac3c51e7d0c0e0ff8a8906062a442f88a2f14aa07d417d88550b424d8a6c1cea1096719ec0f98b00860707fc52a85a103fe2a245328a2f05f6215452184590afe29544c489c5128a07d454b8d8326c6109c634884717ae2d8c581853901ae05d418184b2a6c72a748698a7ea4271ca4909515982264562943d153250d41661a1905883cf1c340f3533b80364f4a8d8c0a72361157e1ee855ea30b06bc8c250dd8d6e43741728bfd0e8e176c047864301260b4c339921109ba12f255fc337157d00be5c2802e8a2f38bc28b4ba3814e2e8a99cc02527e50bb619b82eca5b701e496d52fb813a4e928ccc343233140d605490349d8f0cdc7634d478aea351a6b2d01b1ac94b4601f933aa50f0d5c9c851638e16458a407c70f101d055e0d38156a36300948d8455f8d86157a8c2c09b230926ae2ec89aa93470bec4d1421b8bf2086a93cc52f25a146de00f91b697031c345c0517fa2fe04da75cc0171d711e3e178878ea4e31afc93c52518c424bea90ac2f1250d174638585d08283027c0a04ffd8ab63ff249dc40f1275483e3c187811566086c3ad50d78f023ba43ad85bd24e1415636e90498bd60fea81dc2910532302c2f586de9ce30f140dc907296df1bac4688bdd173e078c19c88db0eea0e4446b88a117ae0bc41c48f2b01be035c4b889ad125a1f0c4a78a5d166a29824a7d06d037a07ac33c8ee90f021a9c4a7875a967b029c05483fc966b1a2c30c485590aa07fc561857f128a26244e28a8914aa299450c8dfd152e0bc41c493fb13ce360c73885a3167a1b842f885f70bf229fc34586190c2e078c20c83070ff6200c5ee8b350fc62dbc41085390722035c3b187bf02964e6491c4e7194320ccc19a8a0100a24c3c630cc1d04460f748ab4ba3837217ac5d1421b8d52086c3154b3d87120bc452a8a65151227144a2857f10a21a2c30c861703c6106421a83071002200c5ee8b9711422dbc41085390722) (ReplayFast.packedGroup 6 0xcb42ba83d301f627648ab83371a5307040238122984b1cec1e083530a5e0cac60e853100810dce03786e902561d3c38f845b14f601bc374812b0e9e1c7c22d8a1500de1ba4095874f0e3e116c33a837314c10f8e3d887ff157d0dce5288373104622dc5478a850e9e0f8c6128d150bda1c8c1c389fd066a498268acd1713f930963a78d3d147d2c3e17186d887c71d3c1f1919e90a300f401c803b1ffd0f8e2d78b0f0d46346a1b9d1e1112621843d887ff150a2e143a78607084e28fc2138c931a7a266455f8e4d13a101be374812b00de284c5088a1b142e226c50e8a1511aa0c0c68a8ef680df21443a9837314ce2a2c52b8949131a27249da8a8115322a848f285f10b463094680844b08be1ffc5fb889f07c601bc13886e301f6084c7268d3d065a27a4602833319012146374812b10a22a4c18188d5138634561ed8bee91ab23540ad907697df0564916930690a3168442844ef8aea195c2774b9d8d7e411a428c6e90256294418186590a62214446ac6bf04fe49c42608672860712fc35e830290a31fec0ac852f245a237a32cc3d91a29112e2f88d0108c222dc47e859f203221343c68e790f010f8e2f8873311fa224c7ed87cb0966167c82d43739d621684948430395f6487a139c32b17de0cc2135c2051415087e39b873307821a8c63e41ffa6d229720ebd36b14b1068e385870f154104ae09581d7143228bc5448a5503462a7c03381ff0be2168453f8a911ec62a720ffca65153e476c5448a550e1e0f1c70388fb11fa2fdc2a486250b46240c3ba857f08be202c52a8989138a25142cf887505f20bdc3ad87610f021ef41c580bd06e60a2c13583f90372254a0d1c12b03ae28645448a55034617c453f8a91267e07d6345911126123d8a0d1c12b03ae28640d18a9d03fe49ac0fa873f15221a2c90c41f58256075c50c81a3153a07fc0fa8f63152107fe09581d7143229540d18a9d14fe2a5c5448a65043e16bc0ff8333069a0d2c4f3857b00a628042f3852f04e6290c22c84271e8e01247c1884f07c6181c3ba86a31a5241c2139c1f51376120404e84fd09ee315c256807b089507fe09581d7143216bc54881ff04e60c0c32c88510e4909ce6cd831d06362ddc6fb871d2681087e09581d71432068c54e8a911b36087c3a185d50bae34d4139834d0a62264c93c421f83ae04ac5448a1914aa068c54e8a65152e29fc54889cf148607d446a834d0696279c2bd805314020bac29789bb089e12042a4850510e634a410f48d586061964392831b10a32aec07593c48cb30ed49d88df686070f7c195810b278907fe29781ff060634fc2c58531097e2354577927486074c3c1ef8c1c83ff0c740fc930e83474aac095c1ff0b5e075c09581a3149e297c5148a13173a284c74292e8834704ac37081ff0b5e075c2f881a31446281c5138a2b145a0c0c5198cc9143e19447b191ea864b1d3c6cd41a3825617c437081ff0b5e075c6ec8dd71a8a068c192885127a23d8c5308a950cb249b2428cdd71a8a16bc52e885115050c962f887531a620c942ae86511e76379a0d1c1ff1416081402b93b3142a4f4486981a31cd137660ff85d50bae39446ec4e858e9e366c93591e09ca307fc2eb85d5069e14c42979275011e0f7496f4dd994164ecc50a8ef70b42286c3a79338864b1684540412b83fe16bc0eb812b14be28a45098325173b375c5468d4510a3381c32cc8fd17ee316c3124325949e284c2d08a8b0e9e366c542412b83fe075c0958a23140e28b41818dd7146635143528fd91732084c07d8625173a21ba181c34f03fe17542eb83031c2504ae0ff85af03ae214432c8dd71a8a04ac5068a6914c63f6470386a5042623f444f862a825707fc32c8dd71a8a37647288057069e3f645cc82350036077c192899301d604ac5f387030ea6488c7bb92309ca319640ff8dd71a8a0d4c60e8e51173206b490f8c629ca3375c6a283530b5e28749a788fd17ee39b43124e4181f6404c47e465983fe17542eb86591c821d3c506915f1d0a0f748a94e418b5e17542eb874f1c8249ac7288e85a4d60d3c89c93c49ca31d3c2ae8d3d25123c3c94383dd1f3139062ea85d70e9e3bdc5538a149b330d646cc465983fe175c2ea85a1143619644e1485183fe16bc0eb8a0b10a2375c52c8e0711fa34c46a08a351a8a390452693d1069e2dac7ec8b9920de08d410390e69c83375c6a28a5314b20f1c2d78f5f1bfb084c7ec4d3194b207fc2d78e0711fa1d4c9b58d41146a19442ae485183fe175c2ea87fb0cb30d3c181c3dd04e73d0490b41d783ae2a2432c8a910be229fc5178a5506060bec2bf8dfd0baa175c69a86bf04e64cfa32cc1d714aa28bc18182fb0afe37f42d085d50bae34d454e885115221afc139c68b250a09cc32c4c6b86a24632428c1d714aa28bc181857f05f637f42d18d3510a20ccc19a8a0107ba30c2471c8e315051c1632b86fc88132d844f543e996c2277a0ebc3030b5e15fc38286e10dca0fa44be8a4f1272297c5148c6b071234c454692a31c0e168c47e88fb17ee202c312854906e20dbc2048f09017a075c7204d318baa175c3a780b11a6229e499c8a849a632a9c6984c6b87d247c260fc6e115423a1454c4799885a03f472843e98f3217c437085af05f60fa45118a33144e28ac5168cc9143e19445b58e6923d50fa63cc8dd70be2))) (q (q (ReplayFast.packedGroup 6 0x1c54374812b1a6202845418a79126a25e44da8a5d239e4eac53e8b7f13f20bac5d188b711fa1b6439d867514f60f048e3852f268a30325d1c2eb066a168c3ff8bf7113e15247c28c8111fe240c66f87750dba1b642cf91a120f2450c31983c905ea2e8a640c461109a40643998ab30dc618cc7504b7f96fe23f439d83c106a630742978c0d8a6223025bfca5d0b4626d44bc893514f22fdc9bd86250a92195c07d846106a61c0c19585750782277c39d83370382441c481859f1e9e1dd41fd48e18b7617c4680845f08c2224c5fb889f09663e4c6c185a30c4a4cac7c28785156608560808760814334c41b9806f014224b44d6897114be29a453185f10d4a085428a84330cea19e433d8b4511262dfc4704b45916e1b7417192d7164723f445b8881181a17ba470c4270a2a17c444987ff10922c0c634848f03d6114c2d18ea10e4a1e043bd83870eb63f1402542158142298c52f837314d21a94698806f0dd204ac10a8823116e23f44708a6113ea0cd417588910dba19d42978b230782412439d4b23a38e145e9a2851691c328dc10a88fd11c222dc41185a314d216fc2e08a6314be1a9476a8971135a24b47a786dd0db217ac33d8e8309de0f244ed833707f523865318a5f14d21a9439d83c106a6307429785178a62238210aca6314be29a43528971135a24b4449875f0ffe227c259821513ea0cd40f882eb1f263e145a2824d084249743c187810ef61d6c02682f51901085651b82370cae4fbc4d6892d07c6276a050cd3106e601bc374812b042a145c49c897d151a16ec2d18b2313f60cd417580a11c1a220445b8e790b3e30d435686ab1d85383621381f1112640e47a58efc814327ec17581f1066a2a342dd85a3137225f449c8e0d1046220447e859f150a39e435686ab1d0e3b0c304888f112e22643f18bd10f7620141268f0f009a037405089271dd13c3e4fd8335137225f449c87790ef61e343c181b907324b1a761c67b0d9e1f14756c1b90bdd3a1e54686e1043e44ea73cc8fd116e0bac2dd884d0e761b7462e83c90cf63a0a706c2eb03e20cd444988610ebe1ffc5fb8f93005e09342a480d701ba01343bc877b205e3e9c5b4c4010c152c8e54685bb0b4625f449c8237164614545b48881116e23f42cf85ef0372303435686ab0f8a0ba433d8c34981b1cec1f586dc96d3109c449886110922fdc5e18539091e3dcc06b804b0ef240bc3ad81eb16052c8e54685bb147a13bc73c89e08a2f08542f88d3106e601bc374812b10a2145c5918b690b761a942d189cf1c1a2db64408e2f08952da6606848316d92c8e5c28b6916453836449875f164638344cc83351f41383644f827104262fdc31280fb1c1a0f8c4e88e8586aa0cb2706c33505d63a125b6c5f110a21c541b0857f129a2734502833505d63a1441188b716da16e42de8e0d0d522acc743867b1d413a1e2f38d169c1b0bac19a88910dba19d42f58e0c96db0cd41758e85110207c42f888510b462db435486a71d0e324c7c984b30d9e1e0c97885ee9d0f223c44c87e30f761524313824496db168c19a82eb1d0a22dc0f885f110a2224476a86dd1a0219ec287845f0f061e043bd883116da1f7c435889d025a09342a68ab301fe01325b6c875191a2db2742c1f10be2214444988610ebe1ffc7c9802f1b06093406e913c8a2f17c4698821510a20dcc28b8e85110230342dd86a50b46273c7178925089530362f88851129a273452389cf122a16e42de8847108a2f5c5828d83181a449c6664e8590922fdc44f8915148e18941388de781f6379a48ac45918d1145e2f88d31042a21441b986e90906145c44088b709de3a142dd86a50b4638bc22580011cd22452742c2370be221444a689cd13d6037419b81c11d0a16e42de8e870d522acc3c68779009e04943d78bd71b053a1e2f888511daa3f5433d85a30b7a16e43c0878d05c6179c36e4e8593d639e673480fb18a614bc1118531008539a66038fb70a99145e241823711262fdc59184ef0a2e189435280fb113e438c6f3c21318a5145e4e683e313d50856698837300de1ba40958a87239217c428b89ff03e2379c16382151605379e19a91c90b4627044a08a9b150e1c546f3882311fa2a3c72892130e761b8c7349079269939a60f8833519262d6c447889907321f8c3dd88050a92167c64086270f0644f48df4e518782471c2978691268a14c40104de783e20cd42f889c1130a250444988610ebe1ffc5fb860b0b3e00bc312842101ae037407d8fa713ca1dec1aa804d065a084c8df451786e634c48e485a3150e17c44e08941046e379c411888111fa2a3c28b91e314821524213859f10d621bc5eb8b6307ce181c5818bc309160a6483f451786e647245438a9b203226144a0806f0dd204ac2418e510e761abc27789e50382372c7a283990a2d394632b83c106a61c0c8e3832b0aea12ec93d85310229379e11b89c112822fdc1638a4107c6195c9f789e49a630dcc374812b1492293c49489a912da293452c8a530b761a949e784831a6227cc8ee833505d6224433d8dd9104622dc47e86dd109a406474181bf2325376635288910cf619e417583350be2224c3af889f0c1604b45998c4d1f0a1004215883310761e343ad806b07960bd41cd8be4912322446494d3194a61a942dd8657184a23f43d8889f04e2084c1a987030652) (ReplayFast.packedGroup 6 0x28541e0868b0a62471c2979345118d000621680a107de23f445b86e9025600043fe879717d51ff643485150f2e1b741758a048003028421683ef00de000447e8beb0ffa30f454c47fd91fa22dc41187fd119a2a8450289eb12c70e7474b48cd916e3bb447e88230b7630f442690190b3e2c8c2d18949140626344f4850f1e9e3a0c1cc88ee8ffb2b1c61e87fc800310b41f788fd014201bc374812b000221a2428c6751102208c2f68725070e4232000c71511fa22dc41186e90ffa214400085bb140a27ac62e82eb1e9623ba000c8b71dda220441185a3119a0cdc0e08e690bde3d1401c800101fe143c7a791950db1233647e88b713a227ac62e873b164619d44f183c10a16471c21f931e90a324944b489f1148e275c19a8c5d05d616ec426901903821b742d191431d051ff677685fd022e2334563833518ba0bac2dd884d0e6640642cf86dd0b461b84371850f10a202343c688a70d12018431987fd184910b605083ef11fa01bc374812b085a258c67d8a090f2e2872434ca9b23921cec7288a8e885b01bc216848310d215e44e3c3531b991e6628a879890d30d74241865326251e5e2dd88691a0510b6037823707de23f444086e9025638d408b8797085a217458287e3158e3e6c5d1442d8dd204ac03780a107de220447e8e350f2e0d7456385bb0e661cec37083c1085a21bc45089c70c551eae5b58a44885b1ba40958797158e16ec80c884d022e17f47cd8bf911462c846a086250a92118422f87870f221eac41b810301ae14e42cf842c97f33e6c08b8237158e2e8e2dd8625109a15243998e2f20321184370808d0f0e18ac3ed87ab043a001c08147999e9e1b723cbc37327c64c62202cbc301fa32021f7c0a100de1e5c3cc8405143a2fdc2dd82c7141224744b0899d0bfa2e8c4f683ef113e3e141758bf70b76152422f8461058e18943af886103820d0407e910719c2222c729824b023214e25d1cbf70b760b1c50486510a92113c31280fb1c6a0d7402885751b163f242558bf9087e027428d4ac796d6291a202c89f01421e5c3cc8bf700de17f46068d311746101422c8cc10c6203ec1098e84880b17f46988ba317ee3e6c4308b850b46227c6ed88490ebe23346a0833505d63e142cf8405184a2b1c29c4ddb88be407a612c7790f0201340f6824c880b227c3ff85fd080a10b4612883b05ea18cc0354d4196d639ea698cbf71f3621845c2889f0f62037419b81c1180e2f0c092859f01fa101469882c715b616ec5024d318efe3e147294ba390c216845fb8f9b170a27ac4ca89d10b762e8a606cc0d00dd1dfe027877f08591e66050806f0dd204ac3cc8cfb86e6081266bc4591bb51e66374812b00de0dcc0508cfb0bfa335c501879917ee0f5c1aa8b6b06564c745224799913e3e144c689490f6221844f4929d01ba0704603859f080a2b6c3cc4cd7913e1ec4698835d27c6335c5224d3193d2301c07d83d706a60caa67dc5a10141335e22c8631042630ba612c5fd1ca63e14466cb6b13e1101622f84050c511e5e3cb8bf700de23340508bf71f3621845c28797184a227c3d8806f0bfa27948ff9385239227fc07e82c71e223e14640c59f1ca530963cb806f1c6a2fdc466d1c9058e2dac5204797814201bc374812b06e64baa32cc5d707b61d2a050c06f0dd204ac5278a0b14a602844118881116e23f43cb86a70d4a29641b9865914ae16942d3839d119a32044f9833505d6335c68b48cd92da26a44948a3525fa30d47a781b90b7a17ba3cbca530f2e27cc17586dd25fa2dac4f982eb0dba144c62e8a0b0bfa4b241cc839b073a23323cbc79714b2196461289d90dae4f8c97e4c258382282c19b896d12520dcc52b86592226460436c86d70b4e29441e082e31d06235485981870ff502860378a5314161ffc5fb8c25014132069f18e34984b1ba40958a4f0d4a29641b9865914ae1aa460689f305d60cd41ce8c2516d628d461a88bf256e1dd47be4c2593e60bac1ce896d125227649648821104a2e4466f871b0b4e1b7c37185e70a9a18cc07f8e82981b194c71a835d27c64c4a5bfc3cb26f11e5e2dd8c24814301bc374812b149e294c3ff80a114b2350451a87970e2a19442dd889f141617f45bf89f3066a0bac7c28c0d16d616ec4d4892913b20704640839919c20e6c4664ce18a2633847a24c819f8a0ff440f8b5515aa213480c8952981b31744598a5116aa1a2c39d8617078210fc8e34b7f80de1ba40958a4f014229646a08a3512c713bc71a48cd935224a48d0479794b2282c52b8753073a30f4481877516d634f496440a194a6282c1b98a570cb202842de85b9073a227c4b689a9125223344ec879713e60cd417585e908951e5e32993e3146a4bf422c87b50f2e1b848cb48cd8b4a0e7419b81c10896169c7a7444b8db233ec1fe40a186e6196452b839d17ee0b1c51a80a113e6317445f877516d64b22050cbf7058e0dcc52b839d0896169c05046598cea294446a8dc50cb22fbc3fd444b913e2fdc174867f1aea1b843158de70a990dce3a790aa8143169411b8a350f6226a449487830ef6013c1eb8b6b06a62764195833703822332037c37300de26744b0891d142628345058a112766285c50e8e910b76340405085a30895028648e899d17ee227c312827101f6084c629832d13da258c9958f85220e4922037c37300de)) (q (ReplayFast.packedGroup 6 0x3f5652c8a47143a28144f5801115052fbe1188c451ac20ca428092d88d8f14c435c852f18fa0262117c6c70a621d4c0008bef2086192c37f90cd08da231411786cb256a407c7ea815306fe0c4498150cd8c7e18ec16c86caa087410c859c52f08f5410e28e86c702362fbc34c85310a5e00044628449219a1b2c80f8fd5256a054c2c4837f09ca4f7a5f7c53100022fbc29789bf0c9634bc0228c7d0d76005a697d17b255126fe23d92a90d764e72363d0b3023600042988d2f137e192c29788c5045e1b2c7ea92b506fe0ebc8628210845f18f411781df0d8e410a4dfc0011a5e14c4859811b0a3a14bc23d8449118a4334365901f1faa4ad42c48c81218a26fa866c6432552077c36350b3a14a000224bc703092e0992697d1c70d2212ec3928d2f0b1542961a98d62a0c331a451f4fb794ba2a0c8e785489ef718fc4d7863a9d1f193423d8af920c1046e29480010c8a046c1f78e638462487a08dc00102361d4c7478e630a6219147db900b01362fbc3654e8f800219147478b2497f311ec8598afe82370004322811b013a027c1f78bf908e243dc27d90a51ef610fc90f90ed1b214296112921ea0ff140427e863a97f314c42978b4d28110fbe31e85050c7d046e000864502362fe432290b102a62e541f74bf98d1625fc30b843f21d9046e000864520fe2fe408d90a497f314c48588153172a186430b8bf9081a42ce5a6863ea163162c69984db27f942963458b352242185a83fc0010c8a46dc298852f20c311ec021863ea0b70f6c1ec88cc9f33416c6318f98a0b70d4c6184f839f0627a2823ca8b15022a6450d88911405367e1c0837f02a6056c5bb92e2900f1c1c39b88071b3d40e6157820ea03f3f541c25013803e3aa27eac53104f63f2629780969f6f14c408a92789f4f09e46d686709f330d4c629808f065507fe0ff8a5e9f0727844f2889b13bd3d1e85883f69e77186c15786169e1f1d3c770c3d70e953b4e16c86729d8724f44c089bd15913a1e49a8979136a2b2218bc10d06aa0c5c7514e8581ba049226fc4ab0952137c28d410586b6041273cc7cd03ed39466e589d89c6b195c9604e0da80e274a6f3c3cb1d05366650f8ec913dd362e03891569a830d4c6bb4d3186a6329a67dc3531b0d33863bb8ddd0bdd334e5478a3f13c645344fe4c3187a630c2640c72509ca43b2606d06111fd2fc65f88c0697f3185c392843921d900062948000977b0ab410849bf855e0842471c2cf04c91dce15883be8edb04343b6445b88b61c7a18bc08f065901be02080430659000618b86e9025601bc18b8a61062e29a452f80010dd204ac471877303fd238e471811b137d2e8e85288ee92231ddc930431780021ba409583171222474c1d685178e9e1c8a18bc9110a2e000418b81d723be2e8c54a898b248a16ec39988ff19be1684563d29915310c5e18b80010dd204ac1d689110d8a145c1a7831903fa07740ed8cd3218a0e0c58487e709ba0f0484f858701f61384284844f0a9e21bc5fb88a111fa2a549228beb239e2c4c8e543178a2e0004374812b158e1d4c5d1834f2186255489c90e7015a2ddc18b838297471d4c5d14ac78a6200044888517158e2ef25f5d2450e752ef61a790c30a5e4a9a563c6e902560eb41ac91ed0636080c56390750fce13749eb84e10dd204ac0ac852f242e161c277926292231ba40958911060723541818bbd260e23325dec8d5002e481c5f74ba383ae0d646cc870117d615e2488c5170dd204ac0008911003626fc3a98ba31dc2075c1ac8bbd17d622520ebc1d7149d2fae2d091f515012e8e374812b0002145c48889bf0ea607e477049bf8502006c1d690c51d7a0e0c0a98abb25c6497c9a149118002238e298852f1221145e00086e90256145c1eb8b9901f60d3c6178213137e1eac29888e30a5e4f145a692a120de2dac2ea856715ba18743518675150a479c451889f10e222dc2a791e308b231744f84ad9840244b24dfc34f26fa26fa563cf8700fe054c83a49bfa0de238e1a787ab0a62430c29780408a2f1dcc374812b0002145c8e947738dd204ac00085170ee51f861ad87968f57194c1ac8f948f2f3e1c841831b041203ac03f4773869e4f143a98f3b0ee5145e08d83ad069e488c83787e7172a054c7f6411b8d161f9a050c61d02361862037ca6111aa01bc1ed830322bd01be46a90b317de457a000c00125ce000403786e902562984345897f0a5e145c876400180de1ba4095800101422a1446a879707b602c435e84bf15f644ea3cbc8d521662fbc05840a18dd204ac8f880a10d8a1a2c2978531137e12ec87740a181422a12216c3f507f60e1c2f687e10e490286345866d050244ea000c6e9025601bc000842d01421e5c2d087aa919b01c46318d20918f16bc56e47ab8d461eac549486987323a0a3fec3e71da61e423d5c3d70a6214bc63e88dc8f2f02842d086e9025601bc00093b5085b1a8c1b9879715364914345842c8f2f0dcc35185fd0d4a4944471842d885a19ac336923f04f20a0456c442d8d1619441f7c617087e43ba0b3cff305090006374812b00de00041b9842d07de22dc05081670b42280c7648a9882cf01bc000842d07de22dc41180a10dd204ac2d08373140629143d5865113d22a641758c5d11de19d41c38167159500061f788fd00de1ba40958001143a16ec61e873b1436) (ReplayFast.packedGroup 6 0x2e1446d877507124fec1c88e771e5545ee37588cf0fc6153407d88d116c62e1401e88db0eea235c66f82b3150e4dd4509838905e24fec1c88f2b13c23c5c6358cbd13f6143c2788e2a875f1bac46c88851c5e236c3ba88cf0fc6235c45088d117ba2f5c1d7854914be24b44b8894f941a168c19c838905e22e7c1c88f2b03c6035c4a78a5d0d1642ce9848b34929f17c44a746858452148c2e98ad70b5e235409586eb119e1f8c511854d01f649c429786849cef3c5c65e4deb845223542e9852315ae04ac52785230b5e0acc2e98a4911aa288448f86eb11a2233c46d8deb17ba1f8c3ba8e76923f0f7435f85d3243249f4298852f045a247a73bc459146a26a44948a0b06720e241788b9f06120e440f18f1712a607ac0f28a4d13e6195459a4deb919e29242d78ad495af39dc2e98a650452235451786bf0baa16bc11983dd0c8642cc2278a7f1bd6280493e8a1915ae244a6f5c22904661afc31e85d30bae17543278dea9cef1bac8bd82290ba61afc2d788cf0fc639dc94883ae9cef0f7446b83e70452174c35f88d50baa4a6451182330c8618f4859844f14ba31a451b864f24fa39da94cc229119e1f8c35f85af0a924a462278f42a2f708a43759291089e45ea948c6bf1e8545ee2d788cf0fc6148c2e98a4922f61542859ccdb216539de5328a0d1cee27d24b7ca55144229345058e7713e508a6948896f04522a3a4b7c52300021b0c3228cb284534a4453d8523077e28ac000822913fa25bc94c8a1492df0bac178838903e20cd44b78be515260f043a78deea543148c5285299869e4512114c64d04514a4654885d314c24a262eb85d50b5e1bac46787e30a9a03ec1ee9278a2f703ec8bd51c78a2a115461a91c70bdd4a1e9438a150dd623644428e2f119e1f8c46b88a111a22f745eb91e114a224f44c08a6114f62a1451593bb0b460ce41c482f107470e8c795528785662a3c50a83610dd623644428e2f119e1f8c4688bd70e52294449e898114c229ec54285a10b4615242a684b308c2167c22f87811d8620c40808c8d0eb54a1697e8a529bd737ac90b4fad8e463eb438f50638456418a941c285159549c61ee92b89f4326747d08998a4df1afc9db4c0f981e2752931ca8116262a2a767c6551d9d46461ee91909e77191c79d5231a74248c27e0d3371bee3f0292fcd4b0e49497632d8053094d49563ab8f9ea46b287c5138ccd144548c60d3874c9db3082476c52238bee4e422c2c2690b0947fe1a6832aa3eb2a145308a3f199a29ea8f3cb9500fe1c941568618a38f06e47a74aed8dd62bb461d519f86ae3e527d6cd5f1f59003e007872284531b0c1145197986a28228cac1c113bd464e209863aa2f70f7493751658456455a5beca03150228c45be8a1aa2a307c41c482f117c93fd67fa84dea29302b4198513d866a274289dc5d50bae00626c5c015003200fa5a4c1cf01722d22471cd8b135e238a893c56f1781448665685eea22717c455e511188b214549a950258ae64092830cabd151d410e9728a288e0b15bc3824b1b8ca22c6a819c6bb0451259e35c89669ef711ec7bd501f95fe3aa4105807d088937261158353136e358a63ad07f08263dea462d15112a9196635d8672877f00040218c75013a175c1ed81590cb236243a783bf02b20f6c4624c75808600046e4853118e937261eb8d610462450461792830c7931d602183d7000231d46e485d5119a451437b8dee98eb010c0008c750baa23343618cb2a023280c9798a449bd7007c00b847b0d8637aa7f9c9f3146a29347b7d14d13b1398e11e88ca9cc30d6c499449786b2125a0bfc17f038937262988001008634cc90f80191b3f45940494d3387b233aa697d2c914a531d6021800117df11345ea86c719d600625eac6c108ea18ea462c09b02cd161e28185070c750ebe2a48a6280870ebc02180010a5e14a42c388c517aa026c0d78385245a077c365901097ab005c13d83850d8e0b6c325847b1bd5231629485310a5e31d4021416782ce0e12272c2d105aa18f21d7c0430002398c25a437d942e294c53e89e513fe0044520422f80f6372208dc4bf06f9010e08d822f0086000413a91d306fb1ae457d411b823608bc00084e50a52010c1e0823107de1934322864b04ea162c1be837903c21c8c39286f7055e0cb434e821101f6138446286a30a12113c5288a95075e398481948c5952a294453d88c50e6a23f45fb9032918b1b845ea8a3e845f487c021c11b213e0004021852f0a622312021c0430a5e14c42948095045d26fe297853108991b1e7bd808f15ee18f2021c11b0002427c021469985b61b2a272cf6f05021c941c181531575010e29884e50a5e0104462804308b61bdc19643bf9fe60e041c281df077e01ec69943bf9fb20efa272c52f089b010c022863e875f2a3c8308a7a84eb140427e8c44845f14bc0009217008a25ac6979255137d046e294822f0002046c23885310a5e407a08dc22f0236000429886c70a5e026422483af0d3209d45f7914909fa13947c38d9e84eb046c000822f0d8e1a6429784490a6202645f7914909fa13942c5815300fe09d41bf9303046211325f7cbef00010ebe000822f0a62046c04c904309fa162c1d783ad1b3f3af46cf43afa1de193431b83af0e461bdc19450ef84620fba821c22f0a62000480fcbef01310ebe1d7837b226d)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x337c73190710992144c68a8df726dd206611481271bd62b0c54282b304da139c9508a2b1d261bac46b88a107ce32f404e91e114f614c448a859f147e232c1e08c610c56084c40c8333068644a44fe805122ad206637588d71142376c4688b630b3e26f45c288db0eea337c82882871e9e10b2143c8d116c6167c5c288cf0fc62f5c5e485bd1ce20a1c2a6881910a2040440a875a98c326f437584e70d52398c1998343225227f45d3c05118c2487a465c74d174e232a749c9bd0dd623445b18b8511b61dd465e8a1506720e2434285a30722167c2f48f908c3f081c30f940884db1b24136874c8c3f081c30f895a9cc7236c3ba88d116c6175446d8775037234341434deb94c2148c09382b307ae08a456e93a11cc62a1435186eb11ae22846ed8cdf1dda23445b186c909ce13ec28083610e2a1ca42bf8a51127a260450a83390b4637ac63c86751d261c9464090ed099210fc3cc8a3e9d271bac46885a3130224f446b88a117ae478453d84b30b3e483c3c082f510622aba731c3ad218a2e940a9815b119647bc0ef82a185420a12428c5e710a137ae37788db0eea233c3f183d70b7a06e42a680fb032e487c19883f7070e36426cfc20706ae0c6269ac4611a6931e67768b850db21b5c2678f4e824f049c5474bef87be2bbc8c79224824f049c548428791b2221446787e30b7a15340c585ee824f049c1438d9f068a0ce47058afd13a50a1e2988c7904520acc2978287243e02545f742878a4608c410081e125b60a1a6cfc12718f2148c37788d111ae233c46d8bdd19be1f8c3ba8a51127a26044de8a61145628542d193fb0722278c57e89fd1cfe395c1e18ee91d060da49d44afd955208ac633918915f9319e11591aa824f0acc1148c67068a0ce41a18d9f07be28544fe8bf5024e318a6cfc3330e9a1b049698d9f22ce0cac08589d09b3f382c6cf89d298cf148c63c822905661bbc46888cf17ba1f8c633917507be28ac5288d831cc6298453d8deb142a459c4fe915b13c639de08591fe9cc71bbc46787e31b060f7c3a686a3030e236c3ba88d719be23445ee83c3127a298453d8deb142a459c4fe93a920b219ec74181bf02ee49826f5c9bd127a244c9fd89fd13c6367e11591889b0700f401c854f12e1319e29186ef11b61dd446b8b9719be31e411482b309ce1b043a683c1267a28ac5288c67024e32f44fe893d05d646a48ad90510b3e0fec1c3838b13c61e143c081b9069a1df43c6831903c6093478187990099049e291812703f2487a633c6ef11b61dd499e84e711a22f7449e8981142a0bc41c8908721b64d5a093cbf50456425c4ad834b21ce049c154825c97df005400b809317de1a8c3238c669a6b16e42a44cbd807a00e482f897098f308a429182b315ba0f5c36088cd02b22e941c2816703be358461780fb02160ccc54891a30de531ae11283ee98cf005c5db801911923dec01086eb0a2a192446b8e931e51174e521842714fd0ace29182b30ba60002159c22924de0aca46aca0918d22842416ca21144e31a450f42b38a522984114926f0565206637588d116c62e140bb878105360a5c62542b38a4615142e9881902560acc37588d117ba28ac41681e32776080490b482d8452485c95a874d05ae4812159c22924de0aca2eacb850baa2aca2ebc82d275d0ace2e985230a8a175c40c812b0136027c114857f150a0acc9db8531135e0f74465c329274e0cc2159c5450dd6235c45091e1119e1f8c58c8f9b11a22d8c5c28bd70566232c943481991aa2a4411490bd05aa1a8c46a8c67151e1bac46787e31f36236c3ba88d719be0f6446a83610a8a0acc04d809f0e523bb42de85b9011a206456583d1070a0e1c94a931098cf1bac46787e307b2153407d809b013e49e2465c9bd151e29ec50a85bd1b062aca3d3c4f5234d175e291822918ce4eda2ead051267a3d3c3c1838b07e9174e7d982298a4617542eb8229227601c400a8017008a174c73180008ba7175c2ea82290a461fec97782290baa175c00b913b002a174c010468585e2243419c838911a2233c46d8e7120a62f743f18775061215342a480d708c232f408183c30f4e421c75045d3845234d434285d50bae02c437588d117ba233400b80152276174c90e88cb0d1607d49b381e32165174e29185d50bae1fec4668e13002e44ec00a887b006a318c03885d322be16bc2f888cb18d63bdc6cd8743066131ae37588cf0fc6152423088db0eea235c45082f106720e243e18e7695af3bdc5b88f288d0b08a4342494f80e208f48ba4685a276175c2ea83af802a005c6cf422984520ebc29180010d0a0b9435f82330c7a1bdc8a2491f807232f2369c64d20651a1629180010d7e175c2ea85d305ae0b4c363823d0ce6192c63c43af8a46174c1d792e70a46174c56b822911aa4a2409543af9bd62b5c3428229123e148c2d788d50ba604ac37588d9110a38bc46d877511ae22844688bdd17ae0acc1d7803d0da6297c496894f14c51b4e01e83dd0dd623644428e2f11b61dd446787e311ae337c4688b6305662e142a680fb24e245ec2308fc918d61b4c50b93ad05e20e448298cbc98d70ccc8c68e0a8da7168c1598c6b07221b4a635cab3197a07042cf8ea11e9e0e2c1fe46d381f606e41e280ff0bde0fec4e986d50da631ac9ec4fc9816a3f2273bc6eb119e1f8c2a688d116c6) (ReplayFast.packedGroup 6 0x151c5438d4917df03ec5c34bd5869e263c6a480fb173204ec5d3d38d02fd2dbe2b98b4f8b1a294a56bc42717ae2d8c77e8ac1a1a214e2262d07f098926ee0978ed292df06b42ef451988da10d4253446980fe2e546b744318862006423485188bcb1bac5a787f48bbf177c09385e4854b049c15245198a32129a4b3c6eb153924be5388d4914c507fe0ff8a68922b358c11589b685bf0b7c1e18f8a91ab191c30b48cb94ee1644550483981e20d6c2b9903d027920be2918000905b0d7483547fba2621f460008e168813366c54a432f8fa203ec50e8a3307120bc44f5800114b210245ee8821066e070454d8ec707fa0f04175832f045628123e8ca1d14660e241788e7d13d62fc420447a78636420c07882af00fd1a1640885388bf71cfc3a081b080cf049c03385d78a4200022eaca5925fe2a0a209c01926fd0eee631807115ad024e6c483dd01250c0e3248fea85674d840fb425f87ba1d2a114c6c30e8d049e29182290566049c00083030d6e097c71b80930a46000423883ba84bf049c114852300020c0c12f83bf0566104a2b3d0f31441104e6c4809307be12fc9c489668777148c000864517aa0fbc57f853116990e8e3268c4e8607097c94b4287882611ea12fc229024e1d3c3a583df0a46049c00082291a361adc3a78bfb056645d20bcc80b1e7d049e294812682af28f476489fa824f0acc1148523024e0c0c0ab812b1b121adc14384bf272a19cc54b812f0c86113c2388a431a5612fc3398269078228bc2918a5502f2097c6348a1923ee211c1788389027e4a2a143c127060608a4291815702560acc04941798ace29fa0abc1270452055c0bc86bd1a5507d62fd904082f308a4159852302ae45742978aef07be48ca0abc12702ae05e43458dc482f308a415981270606055c12f86bd0e9a148c0bc8ac303ea0a1c5118a6314ba283452f85f116dd0a1e65e82b304be139c38a87290afe0eec37588d116c62e1446d8775119e1f8c46b88a117ba2f5c46c82290566097c35e874d0782139c2bf85d7050e270453e8a17275a17c419c82f10b460e8c5cf428789ce1af43a683c104be1bac4688b6311b61dd42eb8b8511ae0f9c5ee8ac30d0a267450893b3122a28241438333068a382c5d389d2850f1af43a683c109ce0a1c33a8dc4850f23445b1859f11b61dd446b88a117ae0adc61d8e630baa108414390e28d0b0ce4178839126ae421c99e90da8baf2e144dc8a8726ea284c2cf868487771bac4688b63170a233c3f188d711422f5c65e89a1145228b45138a070b3e0ce425985a300d61e043c4882f0bae323417a90d70eb61aa46ed417984520acc093830302ae097c35e84bf0e9a0f040bc86731446283413491f706720bc43788389027e4a3212fc4bf0d7a02743398531016624bc8fb41f594421bac46d877511a22f741e08a0b12de1f440fa833905e20e249ab81e306a20c241fb82dd04be099c06781b3064e01442bb917e82f3148c09381570d7a08a418184bf0e9a0f0404e82b31b864e543398abb04d237d4059853123ee3114497813f1a7e05e422784710aee1bac46888d7119e236c40583e70fc61dd42a780fb22fe480441681f511aa0bc41c4836c83eb282c7a889d882af049c11483030566055c511809315861bac4688bdd077607d459a8eab14190eee29181571492049c1148a630566024c52f86eb11b22f4446b88a122be0f7c3a686a306062b0c52e85f121c618a4109844f06620ca407d810b24f615ec4ed84f50776301c2518a0d23320d2c4fa4157824e08a418182b30f4e055c345871f0e82148c04981f515862cd40f1868b21a6185c21f8531086a2d3437588d117ba25fc8f39367029e06048cd81b1065207ec8ce47d1944220e45054157824e0c0c3d386a304520acc04986eb11a2235c46788db16c6337c3f187750ff632f45c2815707822fbc3a083df1dda366c70980b1199634d42cf83390d0b0e442d18f4f26ad055e09382290566024c37588d116c61fec5c28cbd11b22f4446b88a117ba0c0c3d38ac3119614bc2408ac11376289c4da8a7d030e1bac46787e31a6a235c45086a31bb623445b18b8511b61dd466f8bdd02ae12ec331919b03964cdc3928a11070e0ce417885a3173e1a1463c903b09ae1f424ddc6a30a463334871821323160cc4194809501f6042c2bd89bb24f613d425d86690cc60eec0f084a303c62e7c99b8a08937748d49dc89bb0696014a560c2b318c649e2465c2290566024c058852f150e055c25d866323364cdc51489b92086284c60e93fb06a227820abc58b029e055c55d86708ff7148c09382290566024c37588d917a2235c45083030f4e1a8c56187fb149e29341ef90e31ad24dc41098629089e14bc198832901f6042c199857b13b234a44dd47a784520acc0498ac30a461d342978bef15de0f7c24080b10dd6235c1f388cb158200543fd8d8b11821e9c48a88c8919719cc47c8df48127362435b83df0125159e34593830ace2b02181c303024d21460a5837490330f7c8c7801500dd049e291812723a5187e10089be824f2a44547812714c109b60b78cb4824f148c0938deb150a08a41598ac304da139c95086eb11b61dd446b8cdf197a26f45158e9310324bec3a683c11196214430f89fd18ba3d2c8d4461f8c3e49aa465c3432252467c4fe48518d521bac46d877511ae)) (q (ReplayFast.packedGroup 6 0xfc4e1812716f100fe00c8015002e00d47948021176e0d0c37988cf0fc60a9446481271366151c08e4035802e006400a804500e200fc90e82ef016210142e3817f036a45cc00c8017002a00b40108bb70dde236c3ba88d117ba421c40582fb024e26cc11b8035119a22b49b3871107123cfc43a830901721d6218bcbe119810bbe324863e82ff08dc0108c81176d00fe0da9173024e26cc11b8021176e006400b8015007e270c37583bb11a22f745c88709067200b41ce8ab7201221d201fc021176e17f400b8019002a00fc03886eb11b61dd40bf82fb062e1c9481c82ef04ba11342e381b522e6006400b80151ea21e2a177c2ab05dd0c5e00c8017002a05fc0108bb705f61bac46d87750bfa171c01f8071070e40c4154880304b905fe0108bb7002e005400c86eb11b61dd418b88df007e318c77b881d070e20a47fc835701de05fc099482980422edc2e38828903b3bdc3928eb922e9200e6e5844d86a23fe218bc1b522e6049c4d98021176e171c11b8019002e005401a8c6300e2233445683bb16e21c4419c802d07121bbc46888db17ba21d43ba93670612421c18b80d708991e4e5ca86970d160ec46c7478b919a22b22e3c3c11ba911363ac80b0880b08dc1dd43af8d2243220dac015002e00640da86a3008a01c432180b105371a9420941b585360ebc47e8bc903690ebe631807118261cea14dc019002e00542dd85b5208106d601086eb176d05e63888145036a0f142e380ff02f21e4a0a3c2f1028e03f40688fcb0f16200a06cd0210b8a3a32037c70d0b8a3322010c0d900420c5c05840218536232400b8019002a011401f802109be036409389b3002e006400a829b119215bc2c688de8043006400b80150536232432888c10cae3ca431080d9024e01bc2ef8b7911ba1d3c68d874b0d920f0400b80150032008438f87231b3619d41c389971ded036614d88c9002e005400c802122e60ebc05886a5002a005c00c829b11920ebc06c80b0875f192c22640d980de457c8b985bb0c420ebc39988fd113e03621d7c019002e0054386882f11190366037915f1bb618842dd829b1192005c00a8019004221ec40e803518c601c439988fd11f623fc449886117ee337c2a683af16123bdc20288c11daa32342598875017e314c196875b1e520ccc1aa878103e232d406c8ff8880b005c00c8015008a00fc32884df0ade237c00090e4875f2324037915f002e006400a8045007e207401a8c6300e217c42fc921d0ca2137c2ba856f1ff2237c2028b091ded0a6e037915f002e005400c8021053602c41d791730b761a9445dcd930f6a1b8466443af802e005400c8021053602c428a806f0bbe457c09389b30a8e21bc66f897311ba1d3c68d871f0d46419a14dc017002a0064241806f05363a3c45d429b862e45cc037915f0b760a6a18bc019075d0a6e00b8019002a0a6c46f8021122e0c5c399870d21750c5e00b801500323a54010429b802e005400c802100de457c29a858d111a049c0219173115a16ec48b870f1d2a1cca037c0170032005403783170ada3fe400b8019002a148446f8c6300e22c2477b80dd004215a4464851510f620741a98f2903820bac0248adb0f661ec466f83e71046220461a8ec9091a23bc76685ef09ae0a6c162839b1fa50c5e00b8019002a148446f804518c601c42b090b3135623345848317078222b477b8e251ff142ce00c8015002e14a40228c630bc61582640c33907750a962208041054a01ec03e869508d2335430e865504161c9418890c2854b026404a80970882011401f851b25a2129c2b78647054a130c8ba868b0c3a320494f505f80f209e47bb50538032005c00a8c091702410686a915e9a6f1d4c3804d1f948e14d468f80431a6d40f611880c299370d6c64d8ea3034205fa713c515229a3b5c42788490eea22dc76687311d9132162398c851c4e13ec8664d0580a612b223bcaa908ee08ac32483ef18ce34642268d611a0a4ca281dc9b1024e2732803cd8b19ad348e3838d229f932a842da8a749f2312f43354f7b846226de4db8328918b14bc4df82311c8d030e4aa80c311893b4e2978531089a08947234ec78b1a29ba755ca45084e2a02749c59714a139f67838aa1276a1cca731c83310761e3403584f1259538565168a27166628a2709c70d14dd37f6949807e9beb15cc2a14dc19b824d7a6f5c6792255370624185d515062a6c4498a59109221844e68991129a14546f5848f151a37d477e8b030cf219ec2d18dc10a7137d602381e303e23f345024deb94b218846e2c0011c29370e08692089b67067c0e34d8b908a1f8c2a34b1584562c526b7c1f10cee3f926b4c7ff14b22d841788a330086385269fc45308ae2ad2588c4a9095a13dc588851a88c71004231423996021b6440a829104724aca694cf391c9133de2c68a56893312644c74cb597ba21d4646830f05ea1d6c1cd878097e3193437f4895912a2e9e2c88a9884b70d54077857311561c0c129825b06522e9c09e4bd58afe331244aca8f06aa16c42fe8bf116de22543a78a9b0e1a32d447e8bf717aa2d3c665d00701de32f66fb843d0a8532d639b8e070e660f0451686a318fa36cc1d68cf697e32dbc5f84c618c9a37225f8c4ef14820d5444a906b0e9e2a1c8f18a9b17e217c4386886f158a22841e08dfd0c5d2fc61aa84ef1482) (ReplayFast.packedGroup 6 0xad268ccd190446304a68cc65325820d4c6bc805504ca455c1668f411a320252875cec714a1363e3a78d8e91c72aa432992c108e608ac23c8ced00aa0d4c47146598b1a2882169c2d31e860a1c32c461385ca1adc68581af0bbe184c2f050e588aa12223f9c2f10fe533fe22c8cff058d264e19583291326006c11a481995de206286dc5b51495435e51d8a09143e27c47188a3ca1ab293451089f3149e38c450548c991922832868c3c7144943263a481af0e8d043e51982f1143901060878040a17b28ac3888a6ea1770bac8cb48d38dd6234c40450b38bf221d40ea862ea10328b45138a1f1c4e27ba83ac5c51c0d0e361e183c507160e32833c3c700323a247c55061a4de304c93e4d39966e2a9c69c80149c43283471085bb024e2872815c44f20c10aae1ac82070606099c15582072055418e00f93f6a0c31a8c71b5053a53e41fc49d5041835e177a81cc653189d40c6227810514c61d3c05891e31c6e18fc16c90d3219a027487842ef849e0bba575c0eb15d5404e807833081cf039c04a46978d2e500a805c0fb01b140263a78ff98e961d249d0851b8a0e177a28cc51908da146c27d8e369fdb4a7c759d0ed12fd23de76488f7199d351e00f84171d6514ce32b8001069e0c7462a80c71a8e14ca234c65108d13f7e28181ad00293e661a891869c8f007c723430186022a82794c1fb0c3614ec4e34ef78c2e186494f88e91deb24ec280866c9dd70a0430b8e95127642da206c3ef0c7e391c2069012996b249c1858023061e0bd41cd900c87db0cd40f885f117ae2f74649860b124e0c2c26a84210dc632d201ac3551d46108c1f680348343006c621900b0a0a1b2a0cfc1a1033e0cc275ec64f27d93ae635393330dad3a5633685010ce1371e35c8dc69d1f14ac2948e8d8cda19cc26e84c2982714b46094e7d842631ca733c3d3210139761a793c4991702746454def85d6345c33a803e865f37bc1a9832e9bdf44c452c432f8a6a371429a89331bde163453b8043065d37be05884979cc2195c5fa91670456439c0d5820307c242bc16d84970c8108e6259867b0471005e9ad80169bab29045228a3b113628f26dec3c12149364e35289429b1f2ff482d8c6397fa318a640c35317e1318e3a58def1833176c00a4c138a5602525f0d1df134d2ede73e8a8a97530d3c837820716f2430c59f855902292de61a790c3013606ac11a8fd895ef15b437d856518b219142ac90c287070a041c14adb8bee21d2471d1570136238a4e1c5270a4a02542208ece936702b408a819f0309265e30c86170412110c03f42af855e0832401c6b7100608f24a7c09f0d7243e225ec4dd097a253a350c2af0d411b6e45c86da92e7406c49a495792f61c6a35dc6b90d76005204cc5310a5e025204bce050e65025604a8099012e00524a7c6630c7515f62a185210af9136626c866a922f36c400a48df8b2e296246eca550b2e29ca466c12714b523264ed89f5146e29240088a5c91832e9c53848ad869a3a8a446d0cf162e408243dc5c51832433a414c1eb000e008c18381731cb920761ee83df20c60052401c12f0ce51fee633847704562aa457b81ab06591e9e39982c50e6d1e2e32a8ab08c2b2e5c1f38c731b7a122a226c35313f9111e1ef801487d30bec1c4830707d2399c8ee423b847627da1f4c3e91499104e0b181c703090a9639d84470e6d0a6e5d4887c81630eb4058834f018e0c6a07ac2eb06820912058c0b10e9e0eec1d687e705360efc152834f06320c6c07a93d700f6357c1c183810cca0a043338b770782104c1ea8f990a5610547ef85dd0a12084c115851f089a171e7328a6c889b38043fd8f611ebe38ea223c70d0d4a29c2152c2a50fce1a5c34583ad05360eec9eb9075069e3162152c3ad053f0d3c18d429b8fce02c41d6829b172a1a5407887a721121be430a8542853711343f383ad0b8e0a7c3c58447053601fc34e80f10502242214dc0b10776138c27085230536014c15286f70959111e05887e70cea1d3c22385210a460a6c29282a50dee391c54a91e1150a49145309061147d111e55d869101e2111a3c5c3ad05a2077c6d7890901e22aea14fc0b1053e0eec1d686f90dea15bc18c87a700aa07745bb8691050a0b4413245c7875a43141c181a7069e0c6c2919002893327845438c41147911363f383ad00fa0d3c3d344138132025c04a8020880b225453e43bb875a0d6c18d80eb200a0efc3f38abb14de0d6c1d69005075a0d6c18d80eb0b1a1f9c55d8a50854b0eb418c831b12ae2ddc07890eb21890a6e1d683591d7a4a4c18d87a701d203c43488fed02be026c0d382852189085e6fd84de81630eb439140459c8e105431f403f842e3bd476b4035820a15b464d8423021a095c24c8560803316d4703401787661c8200ac1b522e6005c00c8015008a00b44a780b0805b318c0388c130032005400b802d22e600fc386888d006a14a48af4035806a3ca40108bb7005a45cc1a186f3119e2d542dd829b0e7500fe0108bb7006a3ca41a1802d22e61bcc4678b5520a500b60108bb7007e1bc401688d0807f00d4794802106862eda016c019002e005401f88c10be2049c4d982a51dee00b443a87110f150a963108413006a3ca40108bb718c6005c038833121860f041a6915b1ff105fe3458eea807f005c00c8015007e237c09390e4807f))) (q (q (ReplayFast.packedGroup 6 0x84c02381f117121cda0c8ca990086101450b81910c7f00047b044058aea010c9f38a7d1996000444a8a7083230bec2a2857500862dac53e83551cde35043a789ff153647240f8924d02122a3c3a78a9b150e149404a8191050219d438e852316020dfc44783c116aa0a92084c01b0212430a0c8c09505023a5433686cd213e3d02070ccd5088238245ca4043808620b42b9876f01c221743f183551266263c73980fb0a4624ba021c76f120a4724070885d16aa2a6c5298e07145a010c5a040e18322389c482876f23923f3437a80e114fa1d4c2028a171cc2389c4828a9b0ede298c1dd8a2d21a61c3c1e38e0701aa306c47e8a7120622fdc07d902081c3389c7e686f50ede06442028a53120a472450b8e6114822a6c5318117084e2dbc29c8a710b46397c02180d5145a1c3c1e38e07183623f42278bf70c7618fc3128f170d7203844d7879d030e3c727e6c191080a294c50b8e6114820d6c555906b14fa263c21385391cbe033c80a8ef1876a0c6a202ca1706b61dbc53185730a462aac2028a7083230bec0c88a7d12d63d843228e27120a2a6c021924d27c61d4c86980d492d715cc88d4191920a2a6c3b78a630322294c2b9882d06aa24cc4c78e7301f60424292896b0a4629c24b5c70d1a9203645fb86a311fa25ac604823119dd39ce195813b02724e3407681c4832306442138f5d148106463b78a630a6a0bec4828a9b022e26144a0853901ae47242c68a71008628b4926870f05e24eb41e38e0709de306c47e88fb148211445fb8fdb101618943b18371032239ca713ce271cde397a713c355221a29f43b78a631c4e22545388d9b01a9389e7cf8e6f14a6241454d924d06e62d02482cba7024e29c45b789049bcb191471f4dd58b2229c25d3c12714e21d3c5d3476f86aa04343b78c129a9706bc3634cf18c9631ae2398c4318252f862b78d36937f26fc5fd8c6b0cae049c06a8c4f17c214840ff4c6b86a603545fd89bf024e31ac0ff8c4f0e0615bc5f0ca9517c2375447e889f19e229f46918a7899e349146668a8498d71d4c75a4be18b762f82627c0d5152526fe06a81270c9a26fc5fd882d041f053c2b780550aca1934107482d8ae620b25fdcc610001083e1a9822b1f9a2cac72382a7041d2fe632689bf8ea6313a00bc3b30df61bd400b46cb9c4a285230fc6450d2d035629180d50c3e14a41aa8001024e010c2978531012a08c419683290216322c23d86992551187e2918001024e010c73084ef23f913162138e26829f0d4c83540d58a62148c000812700860354322814f172a479c39286190c3e352a0a7c5230002035432286cb21de14a429184c501aa0004365864525da26fc858814f0d8e35824dfc52300020354365801f0c8a2fe40938dd703411b2e32289be81ab148c00084c5024e010c62b80d51abe1c940be858b0a5214bc6eb8095250233c48fe40d5824e148c0218c57098a47f429180010c9a049c021852917f626fc63582250d96035262bc5231cb9147628e8de5013a315a5fdc1270136375c62b4aa586b22a92262c1270a46000477884c517f61c940218e5d1a953bc609385230002010c32691fd17f61c7c37b8c758a464f125fdc5230002049c26e84c50c9a191434e82b10e461bdc9ad8523024e010c8fe44c597f6464c2624bfb8a021b2c9d1809b18e91b264368b22845308a4093921b06e7148c1df422994de38446f0874f0d9208a411b844d17e108a685e8de11c222fec3a786c9045216bc1b98a7b19a61634722856f14a12fee85e8e111bc21d3c3648bfb151e02c450a87490d461b8c7788f9f13fa0dcc6e18a7b116e07c43ff8723070e405a7cfc35d17e12fee85e83d71c2108a63a58bfb04520f6c00a4de19bc22a4a364ce11217a1d3c064c3d71dc21d2428393a10d923e7c16a8acb070a0ec4064815e9c23384c54a4dc3947e3b244fe4d6f850207843088e9495f30edc609835515f21db44c74af98ada148429683551b85219e19a8ab9073a35bc478455798262be42ab906a876f148429483b71c21176e2c68a0a876f176c290852918260edc70b901d1c7643e443389d9250a436c0e085ef10fa2d5463083530b8e30741e082a490cf163421389dd01ba14e443387b7180e03ec1118c52a03b14a4290901d1a5143e61db8fd51c7643e44ec90db13e6453452950f98b1a277400889f6a03b028c290852921d53e0e7c189ea9ecf19fc1cf901c9c1b345489e89d29a2b0cdc1a089ec8bb7304c29485210bb6347c1e08ec715de0f5c69c85d90e3e1d1c33a86a31f5a103c9008d15117e1dd470d90f31c19345662e8f671a2943ce7a88e7f13a13fb62908a509d8f14a4747c5211a5139d660986b51d1d176e296852b1cea176c2ec8ffd224539d629085290e96347e3a78d289a331af435f801498c7304c5fe8c631fa2460c67580150462428a5fecc1317fa1d0423ccaef08f231125fecc1317fa2bba1dbcd1f146900fe28a82eb1d9222dc3af8849007d028e207868b1a32191429080011cea3a043a78c130a5614b4051923f1dde23a474a866d09861b3403d809b05b6057c91683b68147304c345817f216e028c6a5897e9ceb148468c8d9b0dee31646094d19881e1484471c68b0c2e2cd4869923f016239d2207c6531a32238c3458b350c2e10e42078fec91c71484528852111c6000476350f1819e) (ReplayFast.packedGroup 6 0x4347fe80fb1826072c290852b0bee1d3460e927522821af450a8127217a278c2f0833f05e21bb446888d9130229bc52889fd127a2b6c7ce80dd255e452c2ca8e528bef304c0e5852107820f748b085f7024e27742c689d88bef049c2fb8ecb1c1d17de0938a0b14961c441c482f1067225b44948a4f14a61bb472a8f2b11a2236c2fb80d117ba1dd43ad8d252352421c73c4cbf8ab2304c290810d18b2241c52a81271d89241e4838af8992f322c1f082db1ce92dbe4f289d11cfe27522f0ca131512293c4f09115249e28a2135c68b0bc204ac53a8a570b2a1a2c66a8a9d15161bac4678b5511ae337c0958dad02ca19d41358cd509461a2c3ab8d3885c32b74518426b953229d44e4898d12923c1c55093b504d60b8465f86d88bc31484251c68b14ce335454e84a313d204ac53a8a99151627244c689491b5a059433a87570a7e0d1463d88d7119e236c2c78cdf16aa1f8c3ba8b890b86352407f8f4f192e1b62251c68b025634a466a868b0eae19d46d6812b176e2a745b790a914ea03b425186a30e920f041eb83df1462177c27f85e10ce60774134924714361bac1c482f111a2202c388836e8947299c54c8a9d1bf20ad450d86eb0672233c7f887e315aa142c93f844f0ae2110432a84a29bf3280c56383431fdd2dbe54c8a9d15163c1c5b74df1813e026c2ef926e99ab1a2c09585271a512ede53a85b114cd199e0108667138e15a457c4b899f922eda57ac565138d26ee2d885150bde164429f48f394e229dc5368a391a46296a293c0210ca6149c2928f2901291e3e50780051449183e3998e072479008634580210c1e23cc0958f070cce19d43a98e6f1636148457a878f118238042928527012a087c47d88ff1722337c4dd4af59cde14843c7805715ea2e249264cbf87963d3a4d9c04313c923ce010868b0256232a3c7ccd514cd1bee80f84111d51183e095868b1a510086345812b004234a229fc1c113d100862908667025636b43458675197e14fc2b985270a4a14ec04a80210c1e1bd437d88f30e8e1d247fb8115273213fc1eb913e8c1f0254333812b1b5a1a3434586750c36383484781dd0f1e3352010d08f1182008466a453f8d1632fc333812b1b5a19d42938525012a37c4307853f0e060d5484788c119aa00844d98df587ae31f24d9c3b9136637d41ef84129beb1d34198913f09fe24ea6f8cdad1be203b46fa4df18a4a149c65f8667025636b434586751bf214942938095211e3354460802111e604546f883d707824b744ab88f111ea2fdc3ba92031c4e16c44fb8ecd13b9389e2c88e09858e28e26f8c7490dee0caa479c09b07be1d243a686f7132500860b286a30d7e1af45778021030e382496e897b1c1a37c46b988f31aea02ac28a85130a1e00a44b48f4e9c1305349164df9812a199c0958dad0d1a1a2c33a86fd0c36383484781e303b6077466a878f0d461afc35e874100420cc48e192dd11e637c650b8a0f142627b44e99007141123ce4ab88f111e61ffc66f8d25277d1e3e33984c3013a13fc0e38add0772058c0c280cf0b22283c3c78a2499ab2a645458a751406291480389e8997f2dac328856f175311040298fc293772adc85d89ec912b08040f047e18a4e2252333c6670f561a3c346834f205a01b48378b792186032c5d480950fc2105c65f83dd1376418265fc28300421af43394c1f950e28a453689fb13c2300e1759066929f16d453646678d160d3c81693f88a632a645508a67151629d40378a44825704ac41781b502561914093868b27f104ae0da892f024e1a34294812b0a6214bc04a8201046201b40f0834d0cce1994976911d19160cc2095c5290d16049c49781a302562a645508a9d23ca1fee6518a8a825714a4345892f0cea04ac37588d11722148c282d0ff23d504ae291812a84d72a849da8c02836b148c34581b525761a2c49791eb024e015c3458127183e09ac28287fb0a5215e23fdc68b024e3af460f45058ea62c92135c26b0d1624bc09392bc84d706d460f81270d1624bc0d1868f04d62a8454e84ef236e1b4c28287fb0041141625f894e84d71a2c09385a114aa1d4c7cf41b58d1609ac093868b183e24bc0d1868f0d1a32fc5508c33218e2aa460890330a0a06d49cf87fb9552113c11583510ff6299c60d83c11f3132fe3458675125e32fc9a44c1f824e1a2c4978c1f0a4647c466a81a30cea4b747de4cd595421bac4678b5526d9307e291892f0a5204aa5d3caa123ca2a2c9da8a67148a307c6fc4b899466287c6918a2296df328c5504b4181ce0c6a0d1c1a31b2e28c2580d22d22e22bea497c92f1b5a054c04c922d050245c433984ff213d24be6d68153013248b42c588f9897e427a42ec0150d7202ba401c5450b6224bc8e4463f91f2200a021c04310ba18fa562c10d06aa263c99d8c9b241124ce54c87091de624be0938a7090bb2174482c52114c5217642e81090086149c54d8a870a8a29048e4852314e21c342a38ac5151e2fdc1e388fd145a087c44ac525012921765d38e6e886f03bc92344059d8223f21ddc5730e0506466f88437128e19aa084c1090e2a0d54021859114e2049c5f0800082132a640c88a630212285c64883bb0e9e00d2084ca991c9a1d3c54d819114c638d44ff833505f615d4021882f14e21c342da810d06aa2dac084852106560cb49048a7d0782)) (q (ReplayFast.packedGroup 6 0x15b436541738a4228b46a28a1f169a27bc0b98a291446375c6378a329baf049c512900713aa394c7374d45969a05cc684cb6b0ade1104328805309ef12b425484f7181f4f0c5584b4d82e6194c4e38173145621ce293853b0c2d0856656854682e728a45138c71042a049c51281731ca644c450f8353024e28942f890250e0227542b28a230b62151c68188730d4628ac3ba85910e9228c41e087231b360e1c6e58a0682e727bc10a8127144a31c45148a2d169a287c32e81730dfa3ad42b98a23200e27525a6cc71169a27547378a2913de05cc10a4b4d945227bc10a817313de0d0408b8c710ade28b41758a27042a049c5128a2b17ce34e4503922b14462d342d88723070e303c411875f0ffe2fdc126830f023215324c9cdd71a8a264a682c3531a6d085663882150cb3148c512421594661c342da8a29145a1a9439988fd113e31c4513821513aa379c2909131246908565138a2d145240a45188a330b6a1c34352873311fa227c47f8cdf0b263b545fb8c71124226844b2865913de4efc175932b1f0a148433d86dd14463a0c3c28d491bb60852638c0011c352d9e50f854714451966519882f144a28a45b388fd17ee19642078a230a8e13bc50f4659945228cc4178a2516ce23f444f8a2d0d4a289c70a8271089e084c63885210cb131c61ae8a29246a01442ba865709523fd404f915698df148c5128a29145a27bc17586a516ce23fc66f86dd1b32142c3288b6b0ade11046824b679c0a16d43074b4d945a28c441e886713de2d348988e1a969b28a45188a2d107a2ae4478889317ee287c6848a21144a151c5a64aff95fe42f241eca310346049c4bd47ef8dc22fa2233ca251462287c5138921134220f45038467145e2d9c77e81f30b3e1fbc8604b67944e24844d085a30fde37aa233ca1f0dd6235c1f3883d140e289c213892112ca4ac400992af01ae2d9c74c86071dfa40bc0f9877908ce012c288848e96cf289c33c867b08cd20f65128a2b146214d441e86750a5e112428e483d945628c45128a1f144e3bf40f1852f0a6a11246cd81271466287c51384270a3a2aec38e831f019e03ac00989d5145e47b484047ef8a6a000450f8a27084e281c41e86751d321fbc4f7483d940e287c5138427124225943928387107a182c372902f01ae2d9c186483d8a6a000491587ef8c9a057a233ca1f1342248428a8a25024e28cc3c1877b145628c451384270a6a259437588d7119e004c1f38b550fc6119c2478b030c0e19d429784490a3a281c0f892af0095147699b935d00f612ec28e44678be217cc3708781107a40bc634904d016e189423343e58cf607bc77e4173824e289c516823705d639e46388a0702e628c4637897b277a35d445b838711262f245d98ce503c630e45174173940e28b417582370e5224844d089650e2a1d3c5178ce506862cc446b88d911b6084c10c8cdf17a21dd49df86dd1daa19ec287826d0fde0f041f283a706520cc40b9834d01f6047c4ea4c71945a0bac11b8a270be2188419a8c71112231bc518874f145e196c67288d111ae2f5c66f8b971142182c36e8d99049a42e43144e798e5228b451385f11342259435386a91cf228bc67288db0eea1fbc1c38eb9073a204c6138a309d7328b435386a91cf2289c2f88a0712ca26845168729145e339446d87750fde0e1c1a186a30eae3ae46138c469d7325944d0872919ca236c3ba87ef070e23644428bd10686049c512892103c607bc18c831f069a033c4ea915b03820f0408f874d032e16bc3c685931e8a1e023f7c34305d646a41fe818d0fdd39e60938a251ca71d3c2c88a309c6b15a43258b3e9bcf28b435289ef05d624844b2857f012e23f447f8903113e337c3ba932b277e1b742c98ecd0cf6379a713d10f04021f8270cc6811ec9383e33d839903e63f8a6abc3cb1aad37e63569320997f16ec5a6c52114452bfe093921a932f36b44cb4aef8e9e1d22562c2310fc1241e2f88cfe918b145454c46fba64a483a11cc06904711b2e3b78ac48a0b1c5428240c9824e032224bd131092d18fe3f086fa8bef17c475c4595835248c22b5c6b70c7d058629488c482bf14a476940e98d6e19aa04ac0e9012905460a8809482ab055404a411182220252072c0e50129056e0ad8094819b033404a40c7818e0252062c0c50129032e0658094816b02d404a401d803a057a00dc01b02c114b600d815e822b006c08a44139532280c59c8a4482c727644ee859713d103e6290852d182614ac0b1832d065649c41118b4d15de469407c8fc7026e263c64d8afe826f11bc2b5856081f3304c0b1832d03be0cac57784130b2a0f7c29683d70782088c29080f9038a17dc09981370ad6263a2fbca5113c61b2c51545959b5a3a52209c16306560f7c296812707ae0cb46099271234a2bbc2958b4d0a42165418c85f715fe11bc2b0856b01ee104a2cac163065a304c93891a506562bbc1eb83c10a5a14ac5a681df044608c4290838703060c741dc87150bc216542fb8a55143228bc4838affa22e2bfa483c46f0ac238942b589e68bef373c57c4595942a2a3c2ca8e0b0dda236c3ba8e7f13f917861358e948b2b281c4f78a2d23522f144864163982614b4093811302c60f5c61781df1ff636420b1ccbf0ab2304c290810d18b2241c2fe81630a4228840938e1882c7044c296812702c6) (ReplayFast.packedGroup 6 0x43aa4dec4a9194919667ab801889532a3c3948017095219644de8a510ae6327a4dec5350952474a434cd57162e441a32cc9e309521ca400b87531c3619644fe872909521d4c549822910ce258c2d08a7b104620945288b1b0ebe212466f8a3f1bba37ba32cc72909521d4c00b8237089a1bfa254d2450d46391400b80d517ca49147e489e30eee29bc2da89bd127a260435586ad0c4208a44fe805305d60d0432c85210ade298459f8a15095229ec59d8823110223f447785ef0b26355c4344b3b83e21d7c5fb8fdb048a3b8c59d465993fa278c9228a3f19a629ec32c8ce09f93005c5f28f6986aa0eea00bc017248a19347b48f2901aa29bc325864514f6263c7e485730ede29841aa8ac51ce60ca407d83c111192b065eb8b631582182a7e4ca6f0b6a334a00bca951e521d3c00b8e6f1ed13ef62c68a509ed33ca45f2c0d521d5005e3518f290e9e432469d801509ce2bbc1eb813b1a3630642d780d5002e34c469e864d23c22f9438f86751ed2084c129912f09923e7451f8fbd127226e44be8a6d14be27840e084991106222466f8593186a3d3c0cec0ff03393ef667f8a609f3b29045438cff14c53da67fe8c5297cb1a8c57783d70e9e3eb200bcf290d462bbc1eb813b1a361d3c69d8c19078216bc06a801717ca3da47ce8a15151e28fc7de89fd14de298480389e29f7b14544f090f3038245e44134f9d8c8a3eb27b4cd1b0e9e432469d80150a0630645f385791c4e19747b2cc450fc12f963288a7a802f3ca43518aef07ae04ec68d874f1a7630641e090c90bfa3d943258be5069e2f9c2b7801718aa0834899811516112f9650a8e0d05e22a3c4fe81f105d60e245f24f659a3616bc6694f29a52e3ca2233c35b08cd32966528f47a4a22a327a0c16d0f893ca66ef8a929e3b4ed45454f15821a3a8c8618281213e04dc8b884ff0ce53bce32286169da715942948f3897e30d4c3a98bf09d97193c595426181c6001c1304ec59b2631fc13844f7888219442b784f69d83193c60845c98e1a1aac2e48bda9d7b190c19886c1088d2c36586830e87b31d1c3a483d918313ae602b83bf02753ab65508a831536219c50247c18d521f0274fc2db24a539e633b90fe9cc725547e380c7229e42fa72ece9314dd24fe577874b0d4624fa729c9dd01ba292a722c64d182138e605d87e1216e0a0413a909f002a470c6b04e1b8aba28526d4c3cb1b51385631782c30c51379e1e58f469baf0d348024d9988ce096c4c74c198bb23062676cd6118252d5e3778b57128532fe8e885910a4629ba652c1271bbd320602b813a98930d440868b869757173c88f446781de15cc2334b7f96fe06942964b7fa59e069400e4b418f0237ac0f9860c8f731ee4357907a95571abc5a345cb8b960f2c39b49d58c064112490c7531c89184e86e86128c3f2dac322861f069e3e54234906f00a601ec1da8519168120e627f90408cb3185444144a98c8a15bc22084a9095a11c460740e18ae603822a8c34f129620b42b980ef131e119e09c8839194a042c0e2442f8fc205ce1a7823106522c2409ec1ab022904ee5168467144204f451981730276163c32c417388ce28842c98658827b119c5108173024e28942c88a310e9e1c7c33a8521144616c472c8a1f027a15cc4ea851502e607042f7888319be345c64089ee827b05cc2338a21024e28942c88a310e9e396450f8521144616c459286fd144e19344f78613229a3a7c7d6413b88ce288409d8a1f027a10bc89889ee885f27540e081730c96252c4908965046e0bac0298521144616ec1a78a07085e154428585ef0dba22043518bf71ed115460b98521144616ec2b7864b0956113c29187e10a9208c45fb863d11fa1a8c04b442f85d6070445e88bf110a1dd42f788ef1d9a0e645bf413d82e6119c5108355129504ee2338a2102e614545d5813b027a20b42b9842f1a8a05cc2418d990a2a27bc68b86750d5a1a8c49089a112ca31bc5598a270f0619145558ced0c320a241ad848583b6082a217c17308ce288409e882d027614544f78d170cea0bac2b98bab0e5224844d0896511121dd41aa8e6f15561d4c5138c6f0e4a0f2c0dc838707f104f609d846714422eac241817313aa015409e864d06a645943698a2a827b14542418921134225944f78d991a2e0124356813d1112213c6a2848d18de398c217413d8682012417581c10f6e1eec3ba8125167223bc8a183050e320e9a09dc46714422eac28a89211342259445b88bd11261d7c3ff8bf7110a35147a7813b13aa070465f85ee8277120c2338a2102e620b42b989ef131e0d543b78cbf1556288c2f78a270366329409e813b140e48ac06780fb066a093486f84850aa12eae24186ab1756366445988bd110a05cc5948f15144607043b789d4975716fc28a8173105a14844ea8a2303822ca4624446782e624844d089650a6a16342cf85a30b4247ac512812701aa28b45198bab143e2f345138467111e225c5eb8893110a22d46388529144535162e08eac98df14547a787990dbe1ab46374c718fc614542dd8b290a922c8c2f791c70d5a06e4637c78d1bd52f3632290d2975705cc7ae8127146605cc2948a230b76192c516853513aa31844f78e5d140e39a407d80991886358422783c10a922f347664615868201245cb86151c722ce25a6c5cd175505ce0b98c708d97)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc459c43ffa6561ac41e483fe895313ac64b8fd884133c1c1df81a2836b250c53041638b6a29c2073c65111c6058c0738c6b0a31060632880210411039e073816316d6014c46580010369058e5b588e31c1a039c0b18181077e06d672e8a92830304b4254813b18661a5c926416391c6039c3288163000206d446a809918861244490416391c6039c0968163027630cc925800515bd058e0738f0716d6238c328812d198a0824754867519aa36b420c843502a202d40658e6710ba061c1ea8385070219941c381811c6e06c422785af1c1a2cec0b18a1b15bf165c507416382c61ccc3d38ade9677295c5248cf50e352b7e56f871b11e22fdc8eb899513b627942a986ab123d2b7e53389e915be2f0a0b1c8fd11f62e4438d816323ae295a471c0e70ca24fe2465c65119091a5e1c78f468a33194401080010413186430b88e9087e10d47c840e781ce082432890eb08d32cd434588e90c2e112677a8670853f19445c142099d72039e328869708d20ed461c86510d2e11a403d93e700a608040738519167e0d3c5bc90c30ad233ca073c6510d2e080423483b501cd063e59a868b253e185c49d843f086a027c0598f90825b063c09686511196185c30c843f086a238c2248209040237dc23480e781ce0a7a224ca05031e04b43288a9511c6232c30b843f117a3acc77b84490001238e096818f152a22f48f948cb831e04b454a88bd0d1604ac79c8aa0917b1944652868b15610f961ea8014825b22f454183e5151a28140968a1d152a2d6c4658899192619d4471813b15af1c945de83b10fc20a045668e951c35238e096805691972814541812d143a0f9454688bd031e2a545ad8a9b066a07c43dd88052046244c109813b0ade232c1c390ed061e10f4067854291971c943498211225a1f8245ec7d107cb22f41f28a951536063c325812d143a2a0c50287e11eba08c44f583ef119604ec1c4890f1225232e1408e39159e34ca45ec12d140a063c224cf5d153628744f58e17077e04ec1c48d6910463a5a1f2c12d143a063c55087531d5a3964224412d831e04b471a818f025a39841a7894b1cc504b60c7834f025a2f843e8412d87ca2a0c0c7812d0ade1f42096ca0515360bac058813b14d22a340c789cd129a26443e88ccb0a463c6c3f089eb14ee072c0e0834105be164c2f78f450a1e04b44118ecd071a23ba096c5f10ebe2fdc44f82411a92117c07e8ab500ee04b216fc88111122fdc3ba82411dc6352416f924887cb0d3c0c785691a6e02c454a80350a42304c2758b091fb2044c64b418f831e0c1618091f2831f0c1450e83e513d6063c45e88cb1cc61f42465ca4711c6281245ec305143a02c47138a95179a1f42182c3e505f60c147ea8e1723e60efc0008bcd01a90c1654a8a0507ca27ac19d8a4700922b5c45e8aa10d162a6c46581c1109e1edc3dd8775024a2ce41828e96917b2b5c50283e513d60cec17d8a470092063c53488bd0cea232c422884f0fc61eec59d8a8d0a8e3dc259dc645081a1864109910091970f944f58a47031e29a45028a9b0a2a335c59d8ed6917b1c5456b8a05148e0f944f5818f14d222f45908a9b0a2a232c66b8ed702562cee59d8a8c917b1c5456b82fb148e22f454d88cb186e04ac351931501412b5e5238a0507ca27ac471ca831536175678d914c8893346c6cb43e587ca29646e28a4707ca2a6c28a8a9506aa28147588aa109e6385c1df88e30cea14bc22485d491c72a0c52c8d17116e22d46e08ad71439175628e922e89e7191447143e5931e119c7b48e6f148e063c5348a0515362a543a9851505d61c541f28a8d0cba128c22c852314ee38042a3935310de1a8c1f3866d091223a420c8eee87cb2a544c7857306aa063c3f08525158a39cc194810b22de311423d827515f6322a0c7c18f0a4229620c7c18f0a6a1b2a0c7c521140a27ac1a08a59148e01244e6894d13222a6c54a851523e6028c54185d5229a3b5c423884f10922f5c3db87bb0eea22dc1f2818f18e63b3476482c109e63ba27f1c80915353f360e08341024518fe20682310c7d3d5e29287e105023e4474a8f569cc70d3c0b98e62834f069c2964fc98fc20a04566838296b7281419a8a9b15062a847568677073a1b8c5ad4f918cda19c428084c29eaf08bc6994f47878e333c002890313da1dd47524e1b9bda1b3269dc6a309523e4431d4d3386fe0f541e980149a370efc7834ca58ea62c6a55ac0ff01fa2ad2167ce4516560b3c8b24b3b88323bca40ec81d21492c9e6528cda889b027c04d85df1a65005e5938715167611342548017024e1d4c72c91f2802f113400b8b270d4618f411887e11cb92c9e22680170d462c9c3208a9299a720748b34ca588821f840ed861a988328dc62089da993f34b462089dc96772c9c22680170d46190459d8b2717cb049c6944b3b947e005c7b48b3b13c5190668d8aef0e9e0f740d786ff002a0c84281864096771a8c2268e4513fa2a3c28a844d002e1a8c0248341162f18ec31e844f04262c5a593c4a915292c5e24689bd964e31ca37ec74f0df9113625486a31e8e26f4549874f1a36113469d8c18889b29842548f47024e29bc4de8a93002e1d3c37e844d0ade3ef2226ca8f09523d1c5428b17024e29bc4f189bd1526005c3a786ff147e401c2264b1789523d1c4de801715261d3c37e81270ae6) (ReplayFast.packedGroup 6 0x265423383958b1a26a219ec335036d073e59c89c8836f0cf44e289c100b601740408083010a01640db8e87046e02a405381cf133a3e843ef87e5172e1d7c5ee8885104a22dc1e689c9122626841ca845a839f0cf44e289c100b601740408083010a01640db8e870152029405581cf0426092c3f28b970ebe221441288b7079e3ed44e443cf8152029c6cd83958e9e0fec7768e2f0e6204b20e7c33d138a192c4d289c1014a02ac1ca87e50ebe2c8445b848d089e073a1cac33d138a192c4d28f0503c60e521e6c0a901563ed21cac0a9014a029c0558c391fb20d3c5848387078206ac0cc844f091a213c3ba83f2867b016c02e80810106021402c81b71d0e0cf41c383718dda2f1459e433d867a02ac37888d719be345c4e0433d8cea270433b87251391073e4958eec836f191432389a5036e27044e280a9014a02ac37888d719be2e5c1f38f05091e078c20c8d6b0c3906de322834313890666321916f0659053e5388da514c5043e087812d825a073c0a78199152a04b40db8a830ca60cbe2938619057b07ec3f041b7867a2a340cc812d046e17c40db832f148e148c5348459153614544c889cd14ee380415e85471a0206e40e0886f0d521a9c3fe433d8a4206620e7c12d06a6073c0968a950da606642b785730c9a01548b243238ca63e520e7c1990ae627ac0e08a8d0ade291c29a8ad10aca073c15eca771c02151c6568fe2839f148c0cc41b7860206660968c610fa1064e1c982ed036e2a7c0e78bdd072a0bc446a83090326281472b895f005205ac59c8b9103320c8a0e7c5a7046e0f3c0c941b78b4e2e44191870b09ae064c0148b3905e2001411b8580832705ac5ee8393173e2a5a0b5c3931672202c5ee8b910e160e5417883231eb2135c0c9853502d615fc2ce81b71a4a0c3401387690f121e8c3f88261067e37fa0dbc16b17220bb43858f590646135c59c859d00521e243e982f105f621d44cd8ade82d70bb417d899b036e0f345c883230cee1c2c7ac880b02d506de1c98f2303272e4459c8393039e25141768a5503ea1fa45e3870b0b562a7c3d083950646202c5ee82f113460f3c18680d7032621d40db8370839f1e845c882ed064619dc3858f5910160f3419e8a59134605ae1e7816b242a0af40e7907d0fd90f3e0148b9106461c2c2c2433d879a00a45c883230cee1c2c1ca84d71eb22ce44058bdd05e216ac0fa8789178e1fa43e982bd03260c2419e81f7000e073c249419397221c2c2d5832310160bc406b88750296064c2e843cd97221c2c1ca82ed0646135c7ac8b3910162f7417882fb1a4a0c34199833f004e05d470587690f121e143df87a30fe2098406b88750ba20f040db89911ac642d454641b7879a0f3c0db88508ba3323c2e888cb036d1e865c8870b072a0e4c176832309ae3d6459c880b17ba0bc42bf85970b3a237452c89290ed21e243d187f113461e84692830d067e09823d0cb910e161674191858589ae2ce41788580857b1c2c1ca82f106e2485415e8f1e8b0313e443a443b94a619dc52643b98be22972176c591024e0e4c6ff833917221c2c09385a712621c541ca8d2905da261c29a832309ae19d459c880b17ba0bc4583830905321e243c287810fe21e845e38a6f04c23f2c5748443087616147c842ed824e0e4c59c880b17ba2e44385839505e21644539893112be169c1918fd709ae16843c187890f0a1fe43f887a106720c2413086ed178a0bb21c9c39317220c8c1dc8dd50cee261a27cc29922da2b7a1dcc3930b022e440938a8309f22a6a1c9c58107260ee40938923152a049c000812d0ca621ca491c3b90b021c540938bf1025914ee2c38d4a87730e4c5c8871505f60c8c33a8d290ae614ec57486170ca638321c9c581138e04b40938dd517221c2c1ca8581138e04b438a81271a52149419184d70cea0d8417d83b91672202c5ee82f11eb2377c29087e11be2072c491833306aa2cb4184839315d2033c3c484430fe23e44799826903be09dc09f836f00fe0f040c28db30661248e3f0812712463a547c8881908860ca40ed861c924709a40ef8cef06dd112613484489197021c0a545819722202c1e385d102d6374c26b8c8f05e2248c59c8bdd0e160e54465802701721e243c287810fa61fc43d08bc716762d0455c85811a4a0cdc07185970296021c0db88748b03073c2c081f69683294c5b089b28b0305ac1e382fb06c208dc9268e7f1e3e207c04386ad16aa052c2c0873896772e446e984d710160f1c2e8816b05e2248c59c83950e162f7464788cb004e1e143d087890fa602e429a80e3066e2c1c4d18adf10e9232e184830d066a0cdc01481cf13661e2455c88ca967316844d4859115e3148c4d84adf8c023eea4a6c423215a3a8a490c5250129238e05d801491ab04b4502833d153d21762c980fd0df50c163758b4b0dbd043e08783049023119474d842a881317d417b87c8821f043c3aa8408821f21745198755153e2a6c50e815d021e0e244088a590dde23444678bd717ba2e7c1848a951d022a0c3f189cd129a2644291811d1e3629dc71e81751e2e1f2481786030b1e2d02465c7d303ed20465198389153e1bbc4688bdd0612035c7198a33153e1bbc4688bdd1dce2e7c5eb8a9b139a25344c88e0f1022167c3c0902f20d121763aa845b1529034e33b80d28d2f47ec9e64519999e)) (q (ReplayFast.packedGroup 6 0x2ae37588d917a20d1401d8037007200f46a1812121e225e2033c06713120f444b8803b006e17944bc8751015625744c28581963e31ca055c3d112e216044b085e512f202ac4ac82b5019e019c3a88989006e00e45e940ab869602aa3a8c33301f21d522f2c067131200ec01e85e48b0316044c8812712ea0f444b88067131200ec01b803d0672350c376897911ae2e5c1f388a10c621a8c4c08521182625b42cb898d0d3626140ee8c73166a257432a8e5a8da700ec01e92f48baf1bac4c4458180ce26241e88581023a25b22c0c72900ce00f401d89890672350c4bc875105f60f444b880390dde235c46c88a117a2301c4c08959080a015c4b286310d46304c140869a880b0d44055406787a225c401d8037007a16044bc84051322019c4c282711146229459087bb237e2574290835312da35e4634896880cf019c4b04585959a0a049c745818b022644202c1270e9e10144ba458180ce16144b0895d066a261401d8037007a1a943188af318e5019e01d803d00ce26343a780b1130a26444b286a51956333a033c58113220f444b886210b2216844ba896d00ce0f444b88565167d16161e8897115ea25b420785a113191606093859112e90f462c0897507a210162c8898c87a30f444c484050b0a2602202c9850b0225d42a28039007a1d3c4c88e01080a364a2c2c03b007200f474089790be23ffa2c0c039007a049c4c88581131216ec6ac45818c4220ba28ed1bf12b90f465ff8f9a879b0d3c73180c321850b6e2a48a5a85a71634524421599160f8416d82d2829b25ec3888a7481531b8431540a787b60e040a69376814b0a0413c8155029a12e403f408586620cac1a8900e81071adc722408180fa04ba02ec059004a35fc027405b80b2009401b8ac880b3029c4e2858100b226c40008585135a02a44cc83cd1c5e220442491311cf5016602c8591139101662c289ad00b20f3481d89c1014a38ba02cc51d0b0a26b4040808300b6021402c805d0b021f1405389c5015226642eb89cd0e9e1c144d2821507a1175e28e80a7138a27042c289ad0102020c02d808500b201742c087c5015226640379131134917463a78d3c8b0b148428ec581014e14744e24581815226640538c6113890fce0a8807e87a316c471743cd8b6216ec81d439586960dc20e7cbe30245029e05389c081571db460940a5814a220a053c6eb014e02ac46c88850bde0e5481d858d0b62073a1cac8d7014b337c1f38eed0d4602a44cc80a501561a944dc822b0c863044227864f11cd0dc632a8f94836f22ac0fc87e081530e544e2834301520204041805b010a016402e81b70f8a0e544e289c10d4a3fbc77641cf9e5a26a2054c9c101520fcc4e440a98e2a02a40e78395138a0d0c58f41cf933a0e544e283431e0a078c1ca89c50686029405386ed06e223641c38bd1063e0c64067834d039d02a61ca89c506860204041805b00ba02a405380ab121a235c46d83cd19be1dd40f88d17167a0fec1c4868907a2206c4544395836e0e5428ec9a9000216344d84395872a2bc2249c98f08cd0e561ca89a50102020c02d808500b201740db87c50a4226b46c58e7a872b147481d83950926272428e89cd0b021a8c57783c1002e1d3c05480850106020402e805900b615bc58d845b1b361c8c3808e87134226741c3833305e24f6a2c0c493139214744e6874f2076270411b8eed116e1d7c2c08e4d132a16344d4856f17ce34547d0458196360e5228ec0810106016c042805900ba06dc3e289c1046e1ca43528eed11662d5428e89b501ce148c45e89b1045216d44d3451d8102020c02d808500b201740db87c5092627244e086a51dda22cc5aa88b7113e1d7c11b85fd04e2084c28e899d066a3e8228ec0b11fb226841e0870f0e69124e0db849313821c54040808300b6021402c805d0f8a16444d8903b024e000444d8ca51369124e24989ad13820204041805b010a016402e81b70f8a269469183f2892706dc2c885d713610fce2c8903a836f0214041808100ba016402d81b71d850cf63a780e6839f04944ca41b7836e073c4e28343067a26d44e080a901560f3437681e311ae186466f8d6a867b073c4e2833d139202a40558ce511ae337c7da89c0839f0cf44e480a9010a020c040805d00b202ac02d89c1039e3a1c33b86df116a2e4473c859113420dcc4d841cf867a27241f981b7138208dc249898f0a3a26a44cb846700f626541a081cf167a4cf42c8838f078226c499a89a08a3b0cf42d089c889274cb459386b711790fce4e0899d067a272405480a7073a0cd40e783fc879b1bb45a18f04867b0cf44da81b70d160f343f383cf966a1a2c30b929f09b64cda1e6c237036e0cf44da83491d0211a4093875486933a043a7834908d2148c07384f286931a2c30b8b3501623d8c829433d836e08dc19e89c506920ccc19a83410e0626744ca8575131e05841e64349867a27144e08349039e2cf41c383ce839f06dc05480a5104620943af8cdf039d0f3e05480ab0e4a19d436f88b70ebe32c47824349938217f411b80a901563e845cb875f104a22dc59e8f4b0dbd0cf64e081b7015202941a186ed11ae337c5cb81cf9dda0d2412541b7836e073c4e241b7868606da0e7c1cf036e0ccc11b864b131e0cf44ce80b1079a14bc63a85231b36219428e8abb0e3a2baa1e6c9b10682) (ReplayFast.packedGroup 6 0x1d7c507839d066a0bac4988b29011a1f6c5d68e6f13ba01247e58c731d3a073c3528dda84e729bc29d8a6d19aa34c469c8aa713ee296c4e785af1072146c3a286a3035a06a45388b9904e60bac77b91110ca228e24e7cee1139d14ee322853b1a1520e63a488390cd514ee29d82e4921f2c6c073487394e608a422d8a7314e208a47408d9b141e381409d812d1a72184c52d8a6d10e6292c73789dd0382273c2d7890f0e0a28e428a893e921f0e244fb890f0475273e553874715be1d2a49fd121058d21ce5388a7304523a045358e05025a184c5368d3914b62a9c09d8d9b141e24c4370887313ba393451c89cf127e16bc56f8746960f1e0468b4af787ae00f2579c09f0136177a578c7690fb20872574d1591fb1104e20989e895bf29a435e844695a30d3c8a34ac9812a2de46794abf88823f0a4e2c35b13892ae683c826c956b148489392f695671a8c3528aef025929a694d83e0948f126445c8c368263110448586511f86150c4e18130939740243a7825f139643224f5c6750ce2262a4e6c1f9212d27261eb914915c9271607791470fc127060ed831c93731ae433948039006298a216c8510859097e2ef825f00291b6e36d85ee936b04ec1e38f5316dd04e607783570ae2014481f8138808b1f842908231008926c60778357040e0c724d6c9a50fc126a63518c66826304c402949a5844a391a2a0c20716be0d645b285410639111e1ee84469347388c3f049a1a53e18724cec4410f1605fa4cdc8b7110220244ca8c3493334d3c50e4997871a0ff24cac1b910a126463ac81010eb526362b8854293130d141a189df036e27e24c3ca0f218a28924c2c017152113e6196832b042613e24c0c6a9161d25f653291db0b62049c539497b84421f643b449798ae627824bace0914d91d8e3b187be92e30e6c827496d950e17c453e49699b3a293a1dcc3b914bd13e61e084f892cb1d6c1e84961884e2c0c303829911b9257e3ac83d08e7b17c40f344f98e7a438a02cc05909f1217602c885c85bf016416f4037806e016455a47c1806e01643e0495d806e0164637495980b200dc638495380b200dc70c423980b208e21c6c037071924ae02c8dea90530164414492380b200dc78543ed806e01641f6491f806e016469f48e780b200dc65a47f780b200dc3fb48e1806e0164806468580b200dc34248dd80b24aca136c03704d9235602c8037238d232e01b8c7883eb01640fa48bd80b2247a3ccc03700b21e6237dc0590df522ae02c803716891a1e02c8686914b01648d048a3806e2db2445c05918490f8e02c83e290e7016401b93fa90cb016401b8dd890b700dc02c88e090a300dc02c8f4e907b00dc8dc439780b200dc1cb41bd80b200dc0de481d806e01649c3481b80b22afa40bc03700b2216a3fec03700b239aa3fcc037205d1f9602c80371c39030601b805901810e9e02c83a68fa700dc02c8e428fa300dc81a402f806e01640174077806e016403b407380b200dc039428f80b20a3a3ddc0591f011e8602c8f888f2301644a9478d80b23f4a3c4c0591d411e1e02c80371e191e1602c80371d751e0e01b80591dd11e0601b8e828edb00dc02c8f348ecf00dc3b3400d806e00323b1c0370ec51d7601b875c8ec300dc3b0475b806e1d6a3b5c03700b22aca3b4c03700b21e423acc059006e1e323a8c03700b21daa369c03700b21e1a046c03700b20232333c0590ed1179602c878880d7016403545d780b21e1224dc0590f050f4602c8780839f0164445414d806e1d6209ec32d027a0ca2090c749070a06a428d40ab96123f641ef811480cf19cc27f8e8c807b053441e403b9086119201ccd9b1c2500de01c8989006e25641a28120806f00f401b895d00ce25f446787e31892360a01bc03913120d0c01c89890dda235c5cb803b006e31cc4c2403d8bae00e601c87e30156360a01cc7ad00ce25f401e89690c9600dc01c81cf12c239841a789591f9a257440e8bf90162125a0e7c1cf12da1eb401e896900ce25f401c8c071eba25620e7c7ad00ce25f401e89690c9600dc01c91311ed225747e68958807b02ac4b881cf132226142418039007a16ec40b41cf930a120c0558971007200f409389750b62205a055c0ab0b1a14844b640ab8a5225d2033c3d112e202ac0338621007600f424d85f1130225e433381cf0c621a8c28e89910d4a261228ec7490e8e484460c449b807600dc99288a50f76073c4bc849b0a3a4c940e7897911462c84055806707a225c41a98d8712d20f444b880ab00ce00dc01e85e489374c940e7897911462c841e889710156019c01b803d12c2126c67d835912d217965c58b1d12d9126e0558961264a073c4bc889d17ae019c1e889710c420d3c5f385e5171615a40f1896d160625a20e7c8a50f760f444b880ab00ce188401d8037039e258481c895d093609240f185e599220d3c5c58c548937019c1e88971015640e419986ff15ee1c020e7c8a511462f440e7896d0156019c1e88971006e00e475f8d3112b2257406e849a839f1eec055806707a225c401d80371d6a2e2c3298333130a31cc4ae4121806e00e40e081ce81572624055899107a225c40338d39130102ae1e889710156304c2f2812112b917961a8876c82430d0c09040ab92b202ac4ae83470243048437840ab92b202ac4b08cbb0243235c45086d31309))) (q (q (ReplayFast.packedGroup 6 0x28e427789dd14e202ac5258237004229ac498812d0d4a0a94447889711322d545e88805199e206c09d80b1141d0a961078a71025a1a940558a4b147213bc4ee85a3004229ac2f8823712620a945078359016235e409d90d11c0a38046678f5f193a23ec47f82f705f2337c560823911c10a96352859f0b460f8c25988fd11560f4428785e7054a40641e587588097083c53880ab1496167c2d1804b004229ac53685f1046e24c428a82cb0e9e04b49e386a514b610cc96086750cf624ac4ee872511560e1c44987ff1092227c5818c6904e20734229835c8097083c538802114d629b42f880ab149608dc49886571472109c28a85a30b3e0b2c3a7812d0d4a10cc33a867b12561c9445585d7070e224c3ff8849113e1df45818c69091e09c40e6845300960d764b08fc50eb50b2e10786e910e6008453580ab1496109c53885f10a2a29bc6cd845b141e1c7c391813b05e219d41c391c11876296c44c9027100a2d844ee420f9a5202ae05589dd14e220b4536835d05960084535820f025a4f1c197420f81562774538802114d620b453685f106ba0b2c812874f14ea19dc1078abd065d083e05589dd14e2008453590250e9e29d433b85a70b4a0d741658515105a29b411b89310d521a9c107852114b6116425e85bd0eb221443bc8c3500964b3225ec51508b217bc885848d0372127e025877d0ed1083e0108a6b0cee24c4440888317ee337c61a88510a42296c2de82c6815702ac3828a39041e29b425e8359171629c452d8515093e04b429d856d0d461d1c2d781c1127d15b65388021222629aa25ec02114d6083c53685f101561c1451c8a0f06a62e2c3808a7114b6127c09684bd192a2af429dc02114d619d433b871f14e912f622c8515004229ac2f881170dd20f0422383d709ce04ec19b8f511046209c44987ff1092227c44284b317d22f642468e15193e16f402d420f8156045c01083a3041d02ae08b84bd141e0d648938055015619348b38b2b059a4592055c4bd141e02ac28ccaa50fc102ae53684bd141e045c893852114b6146453a88f30a4a025411180aa8a3329c43a7849f025912f608b802105f612f41078a6c897b148452d82fb004229ac2f88a71093e04b43a78a750cee0d4c89882cb1b022af409d86a3185e0f5c3a682130b5e33fa24fc02114d64f1c8988a38865f148452d42cb8dd228e46968d7681c3126c3e040218dd2008450780e1147219449f3832f00a60b2c696844116210cbe0108a0f01c228e4155c6511782081c133849f0c3503860108a0f0f5629c40708a6d0042283c16589c513ba07044fb80490682148452d8cd7109e1edc3f08125019e2b42139c34f20de1f82070c0e1025a008450782cb138a2774241805504e629c428a8645055627dc02483410c2a2c5c3d9874118b63f32165c27301c2347c096402184e60384096874f14ea2eb4070812d004208a419782cb09790cbe3298083065d12f64ee827301c204b4538874f14ea27dc029896309ee208c4128a390ebe212466f85151bdd0b2e010822904e60384096874f007a0bec4cf84bd0c8a0b2a25ec7e10a4a3bac1408527097a26e435b8e8c881f1a8c82b402181c204b4139874f00423a3c52d439396d615b44e385210d9500862078a4b0042110401f840f149600842208a3908320bec13980e1025a29c43a78a7514da337442382ed1bbe04ec2938f56807f19140224021881e292c13980e1025a29c43a78a75004219147798f690cea277455b8337038223d43ba8963230236f44fb4021881e292c2a282fb04e60384096874f0dd200844ee8393007e28e4696813087271a8c00b8df10a4e3d5c9c0403f84e603840968a710a2a1d3c53a839d1ae619d430b803f0ca627da010c2fb04e603840968a710e9e29d44cf8b6b13ee28e45378df100420b2c30e813b01660e4c33688b50d463b22207c27301c204b43a7840e81c30384394875304e50b2e0108f568553103c5254267840e194c1ac826304ce0b2c1548c38881f168453a4349983a1f82070c0e10692194c1038b3514dd0d2607080b121a238141a48a5b1812240c3ba813b14e227dc76689dd27ce124c51c851911ed0d2607080b1027629c4394840f13ee0d2451c88f7002e14644e280a28a3329c400b86a509e629b2070c72901c20ede57c8349881e148407340e1876e29b432280e10d46005c6db868b1a7503861db8a6d01c219146e440e1876e29b432287291c0229c44fb834904521ccc47f8cdf1d9228e407384f701c2014a1dbc7291c02296c5078a710d4a0edc4fb82eb222228e468480e6876f1ba45388a5b0e5238042fe823706a6271c1db89dd0a32220447e8c9f054a292c1e08e6d1cd114664ee8337038221843d88bf710da34b45258e53178604942cf8f110efd0ede53886a514b61ca47008b6b117628e2139c273076e34c4487851914da19142ae863e8a3309cc0968d3113ee29c44878a390d4a20e447b813a876f34c4139853b14ea243c51c8a7113ee04b475f80a313ba005c1db834f016244345c58c550276078c28c43b79d7e34c4139890f076d20e629d90ab14e914ee6988273121e14ec75f8ed317ce0eda29dcd3104e6243c29d834f221a23ca29dcd3104e6243c51c812d13ee29c438a8a0f0f1e14ec6e9867514de3d5c694453b8e0e296c4758b551aae37e4478889f0ffe) (ReplayFast.packedGroup 6 0x3a433685210a861f8429280ed03be09dc03f8643096e11ea19dca99066a22dc3af8bf72046084c321844f0a422edc2a48a6681171554501812713d2022c1398d288117291454c812700422a2c803808b1a5109ce2aa8a03148a2a64462827314361914290840d04263a9c20c896b13d2012419d89bd1dad09ce322827317c915560938d290ca617ac0938af514ce2edc52286530aaa49fc5fb8881024e008431fc9bb153117ae3f091b70a4226920b5c16b22c627b20b5c16b116a1752248c5eb07f90dce0be8b7e8143028401085b10142260a177c3c106dd097e42883fc8257035c06f89648143049c05087150ea502ae3828a5e814316bc177812b0142342c70040a182560bbc382880304be04ec365863f024e04b405091cf078e0e3c38586ff06663c9c05589db1f3e27d2095c0e7105e3802073c2ef0b5e273a050c12b1de6028459280e72219097e1b985af1c021d2c3a383db04be1af4177c70514c1039e38b81270a464a7c000923f01ce124417747178b5e1dfa365c6750c7e16bc40186770e0a298452e86cb0c32185c38b877f9c021d1c94f86bd12751c5e29192a48e0b16ec2d8812d024e0082365c5af14c20dcc700874b0e8e0f6c35e825e8c7f18fc700812d10061b2c33b91cf0c8a20ba365c803025a16ec70085af0d9604ec561864d0c9627d451b82eb1ae11b2e7008f19077d18fe09385910041185637588d715da0adc269842b132220ca2eacc5d186e27c22b6c56d02c517464ee8a25067e2f622b6c6a5129d14ee71e8e0514650a9e1a88265a4520cb20ffca6703fe1644466426384c60a9c13244c586a236fa249c52114950fb61cf914311d9025601086eb14e500860108a6e80972f9c2ae8e6f0ade1594217865c8043004404a8a750e9e1c8c538804b13ee0bac008809514ea1d3c0108a6b070e0fb433a86911bee283c0f8833508a73f9441188b719310f3666283cc87db004404a8c2114e90cbe726865d1c7d0256537871514e2012c4fb802105d6025401e83ed13ba0cbc4b188ef1f16283c1c383c107020dfc6c28b77063e24849eb432f8e2a34a4538804b13ee0bac0108a6b0cee209466f8c351472345c28580950dc2208c449860708322fdc1f680530dd234b4252844f0bce152419743ed88a6208c02589f714e20084535867708a622dc68b82eb0bda025438b8c5d0d463ce438a803d14de0fb41fc44539e7202543708a71004229ac33b804b13ee224c7f48609141e078c1ad8aa288672ddc56540958e2a34a402589f7004229ac5388867141e02540d3c46701de0d6c2b9898f077603162508542812b012c4fb802114d629c44338a0f05d6004453786771262277406286a30866345c61a8513034e0e3c09d809511321dd47c583c10e9a3ff45cc41a797461c6a04ac5250a6a0e1c1cf83a10bae20dc6b281e3063e03c404a8fc9034e3612219c2eb116a22fc5c887751cf23e2c09d83ed87820d72062c2eb22c631746ba813b117e0e1c3ba85251f160f041c0837f1b0a031413c8908815719dc17590a6802304b402589f7004229ac0088a4b015608a47838e0514e202c450783ed14da1a94448867515ad0fb67028229009600841b243e38b7e17042d285a712bd0d7663e87e0815729c40088a4b025a012c4fb802114d602ac53a889b14da1d4c4338e59141e28e44c784670baa2772152c6ab0ed502ae010804b0022292c15280ab14de0d741b2c0b11c721f843498231050244da1aec04b13ee008453580b1141e04b453686a5112219d456b8a6e854b012c4fb8341066a2774507820f8ae6332c24940ab825a434409d804b13ee0bac0108a6b126202ac53686a507fe333c47f890319be1dd462e86dd0cf609b2055c12d21a204ec02589f705d6008453580ab22a2283a055c0111496012c4fb802114d615441a789dd1296175451c40338eb224ac68b40118a6a0044694402f9da64882008c02f025a00440588035016204ec53889dd009627dc0108a6b078e3b3440f8b55098a28e471a92e114d900460968a710042012c0178a6b0a6a27dc4988a0f002228e401989dd1ca602ac6788a6c81570bac35283ed11221ebc410889d116a19ec6038e971d9a4cac36e819707361e02019c12d00961dbc1aa878f1e2a29ba008c535009627dc0108a6b0906004436589dc805f00845358535025a012c4fb89311c0200bc51c8427015629c428a8a6f041e283c3c781f10022277466283350b4600cc06b82cb0cea24ac15287f90d46182c4498b228597345c7f38e98854b0d54336866b082e48a492c832a841f00845358a5b14e24f1c536804b13ee02c41a78e63198a04ec4aa88f701d6031c3518abb082e19aa055c5351a5100be7008a5b0a6a04b40178d2914da29c4352804b13ee008453589310156283c058834f1c0a183c72084f881571a942d1885b114500be0968a5b1c0214d40108a6b009627dc3258f5d13ba0a94199834f141e083c72981f10b3e03ec53880ab07820cc410990230fbe2f5c5b18bdd005d02ae02589f71d9a02ac40f42a59eba27740968e010a6a012c4fb802114d6083c07d8d2914e20d0415280b1141e0cb419581f104260f0481183651d990a9602589f7027643448f48e06841f38044ee8a5b0a6a012c0108e691cc6283a025cc61009502ae5aa87e317da1cea025ca6d041e012c51c85d1041e)) (q (ReplayFast.packedGroup 6 0x1bb44688bdd11b61dd45eb8e0f11ae2e5c811822101a619d46288a8a88a72a1c11b81f1066a179c2f68453151a13dc33a86770d9e2a2c3928387258e208c40f87ff16aa436418344f78a2a17b426782eb03e20cd411b893909ee05dc1cc806b107614c441188b707f6317416283cb0f0114c60f8833511261ffc6b28e990a6e239a27bd2c71fca208a229ca8705d607c419a812714da1644545874f0e3e1c8c33a838708a50b2e54382eb14f208dc0f8833509ee0b2c4008bdd19be2e5c46886dd1a2e1bb478186750cee135c33d8a8915161c7c39290710e9e0e1c54692c70d560f2c0b887c4859713dc54382eb14f207c419a89390a621b7c16588b70832134c4498bc91fca1824376817707321b942fa85f313aa2a242eb830b0ec2293c06780d112f2150a298c1f1066a08dc33a867709ae19ec5458531116e1d7c8118725070e088684982208a630bac0f88335046e1b7468b867509ae19ec2988a890dda235c5cb90231e063144110c939258e0c3c84a816d04421f642eb45318cea1c7c39290710e9e0e1c1628a8d258e0c3c35583cb1e8113de54382eb14f207c419a8823104a207c3af87ff1792337c5aa9023049a1bb436e8d1705862a2433a867709ae19ec545871f0e4a1d3c1c38a8d060e0c3c35586e302ea36a402d44dd8d7e306223cc12714da3994543847913c213743a78e81002e1d3c58d8a3d0a2a42ac5148e810382049c53689390b1e164c38f87230cea2e5429083b50156297c4e58a130db605e4273885089bb049c2518a6c88f3049c53684790947164454544798e9e39ba235d079210a3222143d07f050d10761748f66881b085404c82311fb10ffe33e8a8e877b157c60c433b97fa0d3c6308b991fb203e481e42a38d6e362423c8c1284ef0604875424982962ed43b54181824e0602104c2d1046906d632e86131f5906460da812c81c303ec27c404b88ca10842f986068023012c0088d28809700440258bfb1d720d3c0088001009608240708aa115263184294809914ce398c118832916120f040858c1b089e0662045c1c10b760d040248ad510fa1f743d688451e8a022c092841d01fa03fc0ba81cf00ee0922098c21f0fc104863ac88568023148400881211406193402593ec8243012c8f28011153204840708a81046e1d4c72c9010802304c4501804b01c22a045508a8b0a463c1c1ff80110be23c7409089e9129206447c2852114ce31346ed803701b1064645088ff171104c68988523009614c42b28d04824339bc025875281c30384291804b02624fe4025801104ee3b1c5338121148a2a8415181910c7d0a8e025801115423b1c13b89e91436196451880e11526128c7ab40e19d8e09dc4f48131024215e459f8a1b01c234a213bc04b02621d4c71f4273877e34a210bcb5512850646440887d17ee2d546d2902b128504c67638121009619145d340e180962a840708a568243012c6528121069e0d4c02580571a520efc5184121809619443a986fe81c30efc9cd813a810715bc098404b8242012c041812700420384641913509ee33da070c08302422dac070804b17ca15bc8988ba882a30ad4861412195260384545804b0106120c0938a9903221a8c35386a904e6320c2b48353226a0d3c0908a3107ae37d456e89ab1bf6085c13f907708d62b2c0a8822f0ee6130c33742738106012c070818315162a640c886a90d4e1a8c2418be50ade44c459f8053024228c456e85251bf6120410b4191950203845458a99152617c40258083024e06445db8a67030634a42b791311a022cfc0298e0d089e137c10b915507820f5c5be41838aea3bfa070c1271a522a4c35b804b158a18f2025ca930106192c54580e1024e012c37b8657140619445408df100da286c0c1813b007a38c20c1cdf1024e0f5c6178235198a36449168f5702fa1dca036c12704e630e418e806d03060f5c6178b99046a2dfc916427396ee07f47ec87410ce619b426e86a083fb076c11a406d824e30e418e8183239a4e3c1de806d0d7a0a8c66c867081c32a4c02586f701060384609852b0a4207f439f87410d7a2ba419541fd8cae192c3288df50a662ddc0fe86731be619b2070c0831532192c54586570ca2120c07086a30d4e1aa40908a3107ae31f460941219406286c19a8a81180a0bac1b0838912262df44008bdd078a2e5c4108759049a3a5c7cb40e18106195c5018a1b066a19445408c0500961bdc37a8a9905d6192c5458949208e19ec070813b16fa0e2448983c5078620045ee8cdf10421b741fe81bf0f01038617585f11e2a30bc029821320461f7c3ee875f17ae2c1445b860b0c5a35ec36e404b809634e4549404b8106192c32b804b14620f5c77087491ff204842838665050225bc809404b8106192c54581270042195c501865115021c447188a1b00963922045c0491f99020e0418a4501c22314093853f011606460938e8e81172edc49f8a6681072a4c5458be501c2022c5408a99024e020c8088521176d03860938d29152614845228a9903222a2c462812700422edc5339317127e151c0df81b910d621bc5eb8cdf07ce228466e848d0b1e10640238467143603842aa84a30c3a280c4748d071d91038654589491502498c25980e083232a6452288c5024e2f9441682730ae6280c4c78a8108ce286c6028a930d6e064419d8d170cea) (ReplayFast.packedGroup 6 0x10dc66240b387d628940108059141e15d40b8874d07ba111c5378d0b047a34ac31e847109fa03a4339868b0e3a02cc4ad866083ef463c23a864282e3236c3ba88d719be00845398059141e24c435186c10d86111c00a91671cee27dc4ee8e2b22b60e3474b40df86721bb446d877511a22f74032839b1dca037c58682f305ea004c213841b02e21d6c1fe87cd05d607da270cc1304620a046e38d3289b3081c5b2830309c644ba262c197033615321f9c6a5119e2d5446b88a125860fca224c059141d1096493853909a610841e8876105ea3b9220fcf870886268a1f9c6a5169a11643da86310bf22bc21f5ce4f15b90e863a886b286e709fc616436f8fc21494112863d0c8612d4457436d869a2e949eb908885b300845398343067227dc8b38a0e859707c481142bf9a6609e61b9838482834c9c7c840a584fe09e40528015096e05041f942b389c213620facfa30eb207d211dc02114e608ec1a189f684773ce411d802114e60d14130c1b713b909262f887b912a508ee0108a730672283a0c4ce7713b904960108a730be2312c0f1839d141e0e3c512839f0742226c53b85f1004229cc38a83870dd6234446b88d917ae337c45082b717a217dc6948319063e0ccc06780ef13ba07040928189030e400c572418997d2016a0b6c37f070a0ec45bf40d185aa0b64733837f06e60cc205cc37306fd0166178838914e20d8405c90d114ee03441e183c50782008453983390ca623445ee8309173e2364442893102da0bac174818913ee16bc2dc874d14b61a8c02c8781080a174202cc02114e63fc449884d702ea016443a416d8712194c46d8775004229cc19c83fd0bd205b20c4c3eb05d2052a0b6c65311a2062406880b906c2434453b83c3078a00845398bdd173e078c19c82f107120c2446d8775119e1f8c46b8cdf101629c417d893107fa05b40e0823b13ee18cc3c086dd1a2e19d41248a6d179e296c30c8f170c8e135c51c8f730f0d0926178863306720e2418482cb0d4e1e7c3f5881d04c108ee1fe81c113ba05b42fe8931046e2bf4536823b05320a3436c83750c7e1f0211dc7810dba1b7c1658bb50f9e0aca0c4c0d101720f0c1e2802114e60ce417883890ca623445ee8309173e236444288d719be29c44988a6b03e6052c0b683eb0f021b7c3008874829724c40ca40d186c202e48688a770ca623440c98a7507860f141e0802114e62f745cf81e306720bc41c4830911b61dd446c888511ae22841f38cdf14e224c43708aff01a20ff460582eb13ee052c53581eb031216bc0ca41899b120624536419582ea13da0c4c9f7004229cc498874d24de455435180150c56084c578821d1f3217dc3ea85d11255052e1e08b351dde195420c8a39101214542d784890e9a0a3c0ba86a30cad034605c83eb004229cc19c82f10712194c4688bdd061205b40c98a7506c22bfc1e183c5173e078c46d877511ae0f9c66f8a711262034451c814b13ee08ec3198b351dde1e0432384410dba29b452586a71039052e32988d106c207044ee81b3004229cc19c82f107122f7418480cf119e1f8c1a884051b2a296c07d85b90a9903464988c350a2a0a6436e84d707a2199c2f2875910f2229c27885ad19d21a2205cc02114e6194c4688bdd173e078c0c98a7506720bc41c4830911b61dd446b88a110162f5c5388361210e0fdc1fa8e7f13ee065417186e115fe03445358b350d163bbc324865514da28e405c844906d902e60b681890172052c3df8bb50da61f045a340d1836605b41c482f1126207ac0688f1f06da062405c814b0f7a1efc5e387610cce24ac20f860681a3033c49887f10fda1fa42f2892b0c0e10a420f842514961d8451c80d113ba15c426241958712008453983390ca6236c3ba83f705e223445ee830902da421c5cf880b06de2d2479f416987120bc441188210ffe202c184836f1e7e0afc0ca80b902d20922329c021121a29ca268c6dd0db20a64268849a8b7315142d78a250712008453983391c02243473885b911a2236c5ee880b0eea29c432983c107861db43a686a31efa28941e1802114e60ce41788389121a23445ee830914e239c417481750caf29c40108a7312621e0424d84d71fe1194e0108a7306720bc41c48309173e25c484383f51ea20b8c04687f10ca602e478f836c8ca71d643ce89310f06038a31fc0b91e6117ae0e089dc8aeb00843778a728abf233c3f188d719be0da487e8d4d1fe1155629c8a4a895b2a340938a6c890b29ac0938a8282531bbc4678707173616a44af40ed8abe03b432389c30aaa04a4242856f06bd12162208542825303b4220898c81db270c2208f3b0c8e186c2aa848519b6357455884ad01da04a46d684470d3112b632389c308823cec30d8555090a14f46ae8053181e12b22afc647158a26da2aac4410fc2080430d45018ce219b494d8501135d14de04691ae8a6719d46d688ed01e24002298c5f10fea385457844f78f0217ba267cd4512b9121e4fb81271409114e37688db0eea235c45088d117ba0c1c7f082f30f86087431542cb8da21f040c6c3f5031a0ff2012c02500520932110c3471db9034e53c81f1066a08dc49c8a8705d60b2c267845315121bb446888d711b62f5c5ee8b970eea383c811824d044205dc035883b01a6204c74c86e50be6121c4ea842a81a708dc19a81f1099e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b3c53b802114e601645128c7d09920e1c53883390dda235c66f8981119e1f8c45088d117ba24c4566866b04d209fc25b84b9002a02d40c38ae714b61d342d7802d0abe1524525879108be168c17985f9212a07640f486fa82e3099453b8a7100b228941eb8171004229cc19c86ed11b61dd446b88a114de29d44988315072e1a8c68c818708361b9417982f50f8618ac31482130f22428c52d441b804229cc02c8a2514ea43b426488d117ba29bc19c8931060e106c0168a4a88370a644688bdd119e3b9475788a4872f29d45378171062a0e5c3a68171004229cc19c86ed11a22f7418382991e5601645128a7521da132446787e314de24c42d7841b14b6488c78b81750bae22940f587608837016451283b1183209fc7bb4397804229cc02c8a2506721bb446d877511b2221446787e311ae228437282f305ea1f0c56e85af072e0dcc60c43979262296c2a4908d03721e4218ac67504fa0bb602c82ed144905c633a8a6f14ea0164512838702e20b64176c0a71a310b661c3827d80b228941bf866b00b228946c280a515c9099679c8261805a29ba0d6c2f50ec1067e0598a6c805b00b43f0414198260a0474a409795962b7413f8c18805b0084539802d0dde24340d68a0e805b236c3ba8097005a05040b88a0e828305040108a73005a0f046cd8a7104c227748ad893713ee0e1c0fc819f0e4909860108a73036e27dc8d483871bad06b60108a7306860d1413089f6833f2aec38e909c82e301641eb8a248283025c016802114e629d411d86ef15ee236c3ba88cf0fc629d411d802114e600b41e0817114da04740cf8a6b0be205041238a2505e2283c1c78f2107ee40dc4ee81b30a9a25d42b8834d01f625da0cfc8db0eea234453a823b012e00b41e0819f144a0bb45078201086e3c844ee419f803e008414092070d7a019c6954141812e0f5c0164097805a0f040b88a6d004229cc53b809714ea3c1c11d8b5914e1025e04b8021024b1d5422d4097804229cc600802d078229dc29d802114e6302408e402d804229cc0a08a6b02e229b404b8a7504761bb446b88a111a22e445eb802d033e1d3435190e314e2084c33b8bb303c604948968956833f0084539814114d605c4536809714ea08ec37688cf16aa23445c8893114ee3c1c34088b1023a3c6c604821f072e289204bc19f1e3602540cf8171119e2d545388a7714da1a9404b8c7d1b0a48b494d83b10a59067e132819f035a283c0a08a6b02e229b40108a730a421bac46d8775119e1f8c46b88a114b600b453885f1039645543a686b50d46199458c818721c61c941c38e770f86277474b8af084cb00845398333068630744fb419f835a283c0a08a6b02e229b40108a730dd6235c450802d0e9a1a8c68c90e304260784194819f06620c4418a81a5030a4dda0d6c17114da29c43948715028229ac2f8802114e6072c49880590672243451288d7119e236c63e8d8511421dd429086a31a320e1c5898a5b030e1f0c23087910da60bd438987c8828305c45368141144a016450782010a42296c13281ad14e109963458264835b00845398a75007a08ec29986ef0c3a235c20c844107ce337451c4141835a05c400f8c7d0502361491686bf1a3205f48e18dad0282110c30e81fb03fa0cc20d6c171035a289463e8d85245a05f494d852c835b29dc0b88e3d035a29d4135844904cb080499b84431ddd06b611d802114e60d8437688cf16aa148452d90d1181100b60168d85245a06a40c4c17d0a5900b601686a30b5e05c453681cb144a29c40f2873f1a32137452d8189035a29d20c4c02114e624c411d86ef11a2235c4678b91032622843f187a1141e376c3ad854d01fa06220f2c5072536178a0d6cd9b089100b600f806703ba31f4512802d09fe19ac0d6874903ca2aec38e909d0891079633a8a25004229cc53a803d04760e3c47641ad8a421772016c01f00ce077c13e817114da00b40d6833082e302cc0b883c1004229cc53b81e50dde233c5aa87e3023a3c6c2a4873b089e1a8c62241e5804229cc1998231065a047478d87d682e3358411880fb06520ccc0108a73023a3c6c63240b382e234a40598a2507ae29bc35b835c816702cc1b0826502e202cc1de841b1ac208c425a896e82e302cc1de8af305b205c419881ad1fbe45043214171804229cc0b880b30b5e24c411589f709ee07941a689dd0382140c538857505d6456c46c88db110a1dd44cb85ee8a0713dc0f2834d13ba070417d822b13ee084c0b88715016616bc4988a710aea0bac46b88d911b62e5c442877501ea3d141fe8c0b02ee0e9a0f2c22b13ee08c410982d9004229cc0b880b3077a2bcc52d85af1262283c486805911ae233c5128b970fc64c2c3f08a4b14e20bac12281e503e207b453587930c3a186420c8647002628e42cf8f73025513de16c802114e605c405983bd14b616bc1f5cfb906550b6605983d704cb1d0c3098a6e83ef07dc132417181660084539817113ee08ac1a282d913ba111c3a2850303ee3114153417180420d0c53940b3804229cc059822b13ee0d0c059822b13ee084c1f58a25004229cc538805905d6283c2ba88d711b605c45cb87750e9a09141e0832103c6308c8d4441b8fc234a2059ca71004229cc1f58a2500b2283c059833306860d1416c8fb3065a20644fb89dd021a1b040fb82a703f2) (ReplayFast.packedGroup 6 0x84c0a88a0f0ca6233c5aa8021005a041c5369323116236a41e08af106620ca411b909883e717c419c906d08d607cc17a87311a261d742008b12857700b40a88a0f0ca6233c5aa8107012a28943948a6b0576380417b8735078229bc3458c13028231f406886cc85ef00b415d81070ad90aee0838a6d004229cc0168ca314e1041e0a88a0f0ca6233c3f18b55012a2894016872905760f040838e010e661a8c17b8a6b18ce098466282db2616113c7a1863b14de1e4c3238eef247e19aa17bc02d0e52041c7008a5b05760f240108a7302a2283c32988cf16aa36a44688bdd16c60ce449882f718ca2e6c64687590ed210943d480d701ba040a083c2bb0782041c4ee810d19d9041e2a2802d05760f240a88a0f0ca6233c5aa8da911b222145e888d117ba24c40e08bdf0ed61da43d4810705ef09845254107980e1e2408383991f890aee0168151141e194c4678b551b52236c3ba8095144a302439a8bbf14b61a8c16c89dd04c2008453989310576292a16cc10d182635848be8c4485770ce40e08dcb07f60e6415d878285531d641f185a71e8a0f420a8c26105520254512802d0e5200841d69256812b00b4394802114e605441a1834513ee277404a88cf16aa381c2028e00853b37dc5758dfc85170f1c3e883f1176a126c1458f24831b08c46094151804229cc01683c7175e0084539807707160f1c39489311c0217042df85e90dde233c46d8b550eea333c1fd82bb0ed61e242494077878e2dd481b8e06805b036c0168a0f00ee29ac0c68a2503de37dc34a838714ee0084539815113ba0d140e0857511b61dd41fb83c11c4e29c40f489f7040e3fac1a590e71e79054653b802d141e01dc53581ef04fa389c07cc0b3069a03e466280cb01ca054213ecdf70d2a0e1c0108a73087218740f18207062227dc1a186ed11ae236c5cb877514e20bac8d48edb048908ee5759104826f22b4223810d0bb204da0f7c97f14dd07a60108a73068a1bcc46d877511b2221446b8cdf038200845398931033f456c74b83c1071a17bc2078e2a831b00b4507807714d629dc0108a73075a389c53883d715ca0bb49eb89dd0dd60ad4881908911ae27dc0f18b9701ea052e1098331139214ac967407780ee036e1308d2880ef0984525802114e606344ee8c7b11b61dd446c888517a2235c45081c1068a00b45078a77126201dc1c383ad1bee0ff41fb8a2509920ae41e083c5016629b42f88a711d2e0ba44fb834b06560ca407d8213023e18bc0a580db0f1901de613826114960084539818d13ba31ec46d877511b22f444688bd703820d140168a0f1262067c0f18c0b063e033c08f80130c0e10a4210887503a202fc2d1807711b9004e3018012833f0084539827d14ed06360108a7304c2292c0168a0f14ee07a40cf86eb0b42234446b88db14ea337c3ba823b144a0eb416c82f706ae27dc538802114e624c41758c5d1a2e46a41fe818d058a0f040df89870f0209a40f7829c85ef0c6c075937714dd0bb61a683d715d62b945bf832a85b3008453983330632078c13ec0b3191229b211dc1e904c2292c0108a73033e00b437588db0eea233c3f188d71142337c4688bd714ee24c40598a6d14e217c461d8c890bee2604214842104760d0c4fb840514b6102443a85a311ba0be4174875d0dbe1dac2f684c507f108ee498802114e6098452581e9033e1bac4688bd7119e236c3ba802d141e29dc0598a6d1876108421488d719be29c44c088a10bee17c41a6823b05ee0be413e875d0b460f443b582e9031908ee53b80b314da17c4010824714e5067e53b819f047609840108a7314961bac46d8775119e1f8c46b88a103d200b45078a7705130084539859f126202cc1a68a6d0512296c21188ad04260f042238b3107ee0fd483c84e7037206fc15d895e851302cc536802114e6167c4988b1905120b641e0832b065203ec109854d081e2cc216cc3f520f241441e8875921260aec5984289837213141fb423b94ee008453980b314da17c40168a0f047629d4199826114961bac46888cf0cea24c42d187e7144a29c4495827d9582102414441e9804229cc130802d141e29dc1c38f3914ea07a41a189f70166256c53681e3184e32220f4c02d04c23ce453a8a0f070e00845398a4b14ee24c437788d117ae168c2cf87250cea29c413e8a3905b20e2c0f4935114dd0b660108a7314ee29d401683870e4a19d41308a4b0b3e168c37788cf12620e9c1e88409004229cc37788cf11a22f5c498819f0c0e0a26210883c84fb2dcc77e91b50bea0a5c46e419f8be2067a0f4ca0f144a0a242fe9089244e2ddc89989f7041a261c472920714da1b04238864283b30bac8ad8e97070e0e3461386de82e3456c1b18e9682cb134c215402d94ee067c02c8a2514ee0f5c53b802114e6099453a8a6f02e20ce437688d117ae0764176802d05b21a2c53585f10c120bf443a402d85da00845398059144a29c419c86ed11ae337c4c088db0eea233c3f18931005a0bcc17a8add012e16bc52d85490a9a1e440dc819707ed00b6176802114e60ce437688d117ae3cac0b2802d1496035c0de8a6b0d1609f20b2c16526ed076653b802114e60164512826514ea29bc538817106721bb446b8cdf1302236c3ba893121da13240ec86a31a321b5c36c81870a1e214429b897083b3016451283b121da)) (q (ReplayFast.packedGroup 6 0xa418740e181aa022c70082290dd200e44d388ff19be1f84064838712061dd40ef837706520ccc1a983551221032600b87250cea2a3c62e8d6d226227f2045c74f019100de07086750e4a0e1c26b86e91e1e00e4386857f016205442908e010116038c35286ab0d5a3a4453c8a3d14be034c2c9867b02c627ec3e284510b9600dc47e40e389ae1c3439988fd113e164c0718a3b124a282451b8a3d125617c46ed87cb1fb60bd43ad40e38e1a1ccc47e88ff19be2fdc29a85150dba038c53c8a1314be055c1718fbf1ee600da071c73311fe337c28a86dd2596240c3ba88fd113e1ffc4368a0d125a29741dc8ec905c60f4433390e31a1e1f543ac87a3043a0f2c00382f303d6372c071830c81c33c3c37480390e1a15fc058814b02a214840458e0101c228dc6548a5e81c31c340ba80e10d4a1aac3568e91127229e451e80d30b26163c22889fb006e220445b88d4806f0d4c49c8bf71fb6153407d803718a627847b4857304ae39ca070c70d0e6623fc66f86d70a2a175451d8a3d01b20d4c07041758e1a331c0b1c6a50d5624e453c8a3d0b26163c28a8da510de2fdc66f8881099d022e37480390e1a15fc53e81631282285c52089b312da2a1c687817514c6053c7ce8d03011621ac1618c8d10d22bc20bad1e31209054663083648297005c2908c0d01e7005c0c8400f8dd200e42bf80b108b61c7c00780170cea357c2908e011cde03cc0a583c1151e05445308125128505461a983488297005c374803902961cea079c56f01e6150a0a5c8ff19be005c6b6412591fe337c2ea4059827628ba01cc12d153d00b62f48582804300840168039141e099453a80b31c2201640928a24823f0ce482541078dc6047a060c6e10b46167c5b9842721d20a6495781f10f121a1c3bd8515268d02ce53880c114d60084539872904ca00e4507865311a22f7419c8059005a1b8c49888310166047c49540b3816629b4498802114e600b43718039141e0ce4132865311a22f740608a6b0e520164418888714de2f5c70788d9110a235c66f82b7012a1dac0c381b91a32041c7a283d1023f05d41cd8308820f00e45078059118e289207ccf4d17d20f42060c7290072283c02c8265005a29bc4188a7104ca29d434580c113ee099453a868b0072283c32988d117ba00845398059144a0ce401686e312621c941c390ed060e0c2426481e302ea2cd41e8865505320ba48d68a388183099453a8039141e194c46d877511a22f740108a7300b2289419c802d0dc624c431982eb0e4a0e1c87683fd099206fc1e84039818227dc53882eb04c2008453983430dde235c5cb8039023e099453a810714d6052c51281ef03d209f407c89dc82970eb484482ed07ae2b9488181e302960912083c10713ba17f40108a73018227dc1a186ef11b61dd401c811f04ca29d40f48e97144a0e1c2199088820f008453980c113ee00e40598a6d04c2292c1a186ef11b61dd446787e311ae228408f802d0dc20d34923831b03c60e1c1448c88818300e408f802114e60984525826514ea00b437186e1126202cc84b834b056a29b40f1831b14d60eb43758d130852289446888d711b610845eb88a114e2347408383c106d60f14195832901f6084c871879b01821f02083c02114e600e40598a6d04c2292c08f82b514d61bac01686e104ca29d484b81e306960c6c1d68aff14e2236c3ba88d9110a233c3f188d719be43a451c8151070e322410189cd126208ec1a289dd080a296c69a826f07f21b5408385ee84df06cc6ca8d47245108ee0108a73007202cc53682611496047c15a8a6b0dd6236c3ba88cf0fc6235c450834b06360e1c84b81e3191200b437082890bd60fda01cc02d0042099401c8a74823f00841328a75005a047c01cca770eaa00e20a8c3ad1bee1a4457f411f819e00845398261005a02cc11d89dd27ae0d140e08c7b11b22f4408f80fb02a227dc13782bb865a13ac861415186962dc40a88223082e031a137c31315ca28940f48a70847703ac137826104ca29d40168a7113ee0bac0108a73068602cc5368a4b0dd6236c3ba88cf0fc6235c4508cdf069a1b8449882bb14b6331458c90c301f615342f4810707fa29ac1c3823a85770d344568423129a0f5c22381df15fe1af47bb426f880a00b40108a73016629b41308a4b14e21bac46787e311ae228466f834d0dc224c452d8cc51632039420b815101f633042a68a39020e0e54535415196e2464419583d710322bfc35e913e820f168c2cf85e70b7a214436f86dd0cf61e243e040db8936216204ac6a719a100b606d802114e605445078339012a00b432988d1119e2f5c5ee8b551b52041c53688b126461dac3f582bb0be20b6c17f82f303d61e54836826e85ff00b40108a7302a2283c32988cf05b624c44688b551b52041c5369323057617c419c8d4305ee296c458876b16c62f5c3e482f50eba1004305852105fe155217bd09b0f210b6e0108a73020e29b415d802d02a2283c32988cf16aa1f8c4688bdd17ae1c5449883150e6e1ccc651862700460bdc16d40238be20ce4179802303d6205483681751a261354343431585760544507865311a2323401687291c020084539810714da0aec0a88a0f0ca6233c5aa8da9264622c43b487d90ed6236c3ba88d7114223445ee8bd7067224c40f982f712e21cd43c2821c85ef) (ReplayFast.packedGroup 6 0x4e3473b4125808604b4007813b00221d4c2d08de5149a19dc64341098aa2151421740ff92aa2b2486140f3801e3202064c0c91eb5038607080ab13f628f44f08a87229a11e453c40e1824e003c09d80e113ea283451b89db0712298c84782eb1d2e1d3c41287710e3d03860708a411366049c059854710de0f9c22c800f02761c442c880110e9e27fc50b8e31009229f42468e811bb9038609380b30106049c059800f02761c443a780e121ae3a0451f40e18b62151c28a886f127e337c0e0871f0cea378a045c34f0e9e2e2c045870081931a940e140b183ba0a82057c56f0ca22afa033ca091d9227b2007c0670a46003a01fc07902fa4a0a007c00f007e023a051c1df04f23642047c02101071644008403f87ae019c3a78aef1e1e058c22d85210d82146c4b78d612309003e033800f0fc100de4fa8a371d92298a007c0ad00220084096870d00ce02bc0078f1b0a4200fc04180a3006e0a042f0808f0d3500de00b803681470d4c4cf813c806f04b44d388ff19be370c547400f815e019c0568011004200dc0a880170a42318406480450146010c09e86f7001d028e05180b11c51032603380ad002200dc0a880af0c9606841f783d309ca0afc95c40b194c204b438680450dee402c196403780ce02b40088021025a1c340588521226238042ee80ff11fa227c01b801723e902c609680210b6a02bc0568011016204b4010870d01fe03245de912d021203844fe40c991fe337c058872501e60322084c3b106f22dfc19840ff843e269a070c0af015a004405880e107062ef489640e1815a00440588021025a1c344d388ff1206337c3ba80c9070e03841c283c1142a372c19a8ea513650386033852101c10326064806681e744b43498210815f02b400880b1004204b43868067042608c40ef82231e36148405780d1043e140447d88ff0cea2b3c4158cdf1b0a0e0c1938321027e160c25786730d4603cc27c92ad14f903ce50980d313f503460968a7b151e29847628a84815f02b403380110a4217740ef81db0462007c85580af010643d4362847f0e3a1a54699851f098e1422057c0670a4e1f841408500807f03b401f40ad8b220082051c017024a03ca047c0d10d99022e2ac82ba805f00bc008406784e6019c0c88a5080cf0efc03380b101fe0084045808f015e33140568109030605b4577812d169e120c2c68929149e292405188fd1b2505b607f80b11c1a120c1df802107820f5c0968e010e1a1cdc47e87b10b8e3c4c0ba8f6082130efc010816d07820f5c084812d05a621ec0bf91e282db03fc05883bf15de04b4700816d030a0ca41aa817f06f9061607f8373046905fe35285c682db0084169870d01b21ccc07d88fd06560cc45fb835504264dec1be8ec50b8d02b61df8067198a02bc04780ff0d46034411a80ad02120cc419483550af21bf4065929b19e504261df802107820f5c0968e010e7603de47e8bf70b1a4ada056c0ff077e019c66280af01a208d4047818300a602b41ea8d53002a13ec25584a70822032c0c290c281a30f4c06840ad86620efc06880ff011e060c02980af00ce02b4916838102da43b40658ffd082210c47e1929b0df23b82057c08f01160efc0338021198a03dc0bf812d0bba1c340848f5d015e1a8c0d880fb01b20b4a0d8c08f077e019c66280f702fe1774045812d02123d7405786b901fe014c19583310c72137c0c2c6f908b502be659863b015e11b40aa80cb070206c41d881c882ff1adc3204109877e331405880ff00421ca470085dd1c7604241aa837d0b1a27cc7b78a34821305fc19540f7877e019c047802107820f541eb86c7025a1ae431d844f10f60b4a047c08b00ce042422d80ff0c96263c1df8cc5016200843a786f70dea04b42ee817f065a0cac31a863707aa023c82f8b0b01ee071c0c28abb1b6201fa0c2c07b0762147c2848417019a06120bfc0cb082a105c0bf810b033245bc193866b0d2e1a44921417f81f61c3446480ad19e603640d586a307022b3c335410981fe0efc0338cc5021205fc8614109877e019c662810902da05fe37b845a82130efc0338cc50196022c07f83d502120cbc679416d81fe0efc0b6832904fe08d2084c3bf00421d3c096870d00ce331406580fb011603fc32e848301620f041ea921319e623f4084889317ee30a48dd81758b1a028e4f98a0b149a29240f888648117019c05880ff077e331474084690d161bdc322900f065a032c20b841102fd019e05880ff077e019c1c9808b08d21944051408b82ea363c045417580ce02c41db4067877e00847de81750ad233c405880ff077e019c0a08c1310be427c06881630d99019e3498acf0422304c2958281225a361484f8acb064e11bc2b081e500cd03fe1398c6102c603fc0c8c3bf02ad05d60588af882c71d3c22d808a81ff318452782730162282c5298353077e008409690eb0e1a436c352845b0e6623f447f8903113e337c3ba80ff1b9a35045268a3521c613e461b8ccd042619d452483290e4a04341e083871ca103fe86d8a53149e1a94010870d0e66240444283530dea03fc6bc92c1250a2ee44ec40ffa1b6294c52786a500421c3439989030eea240444288ff19be23f45fb892906a64adc52484ef0b8603644ec80fb01fe070419b859306563d141e0842c82af1634010414b83720f2c1fb40e3804e))) (q (q (ReplayFast.packedGroup 6 0x14c00b800f02760bc41c4808f024e02cc070808b0e2202bc48c89fb13a227fc4fc81c102f217c43f987cb18ee164c442882308c23d1412f408f801e04ec0968e071d1226d2045c06d005e38340298017001e04ec09380b301c21c44057808b01062a1c7188a7c8117278471889de8107003c09d83890e0a00bc0e08e9702f22fcc2c98823104e1d7c3ff8bf7110a410c2e182411e8a117c2a680fd1246073c07a406d80a6005c017800f02761ba452f8a0d13b627d453180c9071200e474b80e1104602bc3ff891314b9005e01a81270166005c07b8e58802f049c059801701ee39ba00bc0450c8a00bc00787e1158a04f437b8613036a005c007813b024e00bc00888c1131605aa01bc193241500d6079802f80da020c062806d005e020c277835b1eda44e401b8229001e0004010808f0b4200443a7812d0b6a00d406889a7042623f45848bf721c1020e01b802f01060004875408380da0d6c6cc406d80da1484045803701fe26fc875406d806e00bc041800f045204b404580a124da240444288fd17ee01b400b80d5004203fc0828a3d018628da082ca61224a126207fc08b00da015413340d586b20c8c4df40a18142313c7014083824e02cc04180370116005c017806d06b21d3c653871f0cea298438280c3147a291c54340c3a3c21c1493240ad824e02ca045c08b0022168401b8a5101861d4c082808b01861d4c017800f00220d3c056855d13262b0a061c15f011700dc06a802f001e03fc3a7812d183e00dc06a802101fe1d3c0458e27018503fe045806d005e1574713865c811700dc00b80d500da00bc07f8be70af2022c09240ff8e9e0492036c02f00da194407f834f0aba242c000833d1a5103fe155806d805e00dc54280ff0042163403640ff806e00bc093800101aa0d3c5f0406d80da023c2b78be701ee030e01b8017069e00bc8f08229001e04b42da860f11fa227c315821316123f640d58521022a03fa047c03714a101b601b912714a100de047802f00da000401b80c3064a34a2061c0010042003c09d812d0b6a1c442c689d914a60f1c0e0829b02c5023e1a7800f027600bc036800100421c4401b8d29011e030c0a78d3d0e9e04b4700860f02ea03ec5b88b99044e322c5348fc7040604bc280869119b219ca0bac8fd17ee4084169414f80020f32061c00f0ca2063a047c03700da00bc000834f1a52003c6bc8dcf01160aec08984a9018501b601b802f001e023c893856f00a61484057834f17ce03fc09e81db03be08b418e8c3901e22b3456f8b99022a4a6c3a7806c811f1484007813b011e366c3a7812d0e1e00dc0178f1b0c1e24044428499005e023c0ba80371b361d3c007813b025a1c3c1ac83231e36183c47e8bf7029e05fc96a8a3b1ebe084c09e87e0829f366c3a7812d156a148c0a7417f8c1e23f4480886d110a31020bac08f006e00bc713834f0cba03fc381853d138204f20b9c1270b2202ca0b6c59102c3148c010408f805e20bc047415f824e020c05941098bf6346201bc03708ce03bc0628519131d0316077857306b60eec062846681ef1d3c0414037806e2f943a7835b19223a040179139021203dc5778e771a3104263a789ce81ef2bcc0d78745002a13fc14e86910cd503ae0df8994806f00dc017882f004213bc007803504b604b42da800f02761c3c07b860e806f0d6c017800f01d620bc084820f006e331455d900f16f23e3c7ec4109834e34a2075c00f006900de0758ef0805f00dc01781090c8a38d47139063182504960968021001e04ec2c6812514a5042601b8521021200dc52981518a52055a084c0370ede0422092ca3511ee27ca084c109006e00bc374815101aa00840af8125067600e2092c0371c6a04920afc15f006d054601b815102bf0d642ab4151806e00bc71a81090a5200840af874f02a1057e01b8529004238d486e8151825a04962c685b51fe504262908036820b15945f34037805e1ba401b80390e9e003c309810914c100de084834f006e05cc63a80210fc20b4a01bc729020a0424017800f027639842a8803711662d54092864521a6035400b8e010e710496084802f020a00dc45b88491cc2003c2a88a4913ea28dc531813b14ba2984634844f02a2311435188f6806f27d47308a37001e154453182eb006e30d435180170cea2f343368b7702a230e466283af1bed0416017800f06b20e8c3a784970212041432682d302be0082082c64d224e26b2017c109001e04ec00885a1024a00bc52480a10aa20e3c4ed8a63188221fc4448b910eea39e474b8a5d0a8227d2017c125020a19344c78c9b005e148419d4105820a0d3c2ae8b8f06761d4a092ce35002216840848a49069e252a084c109024a34a42a2810902c205b43228b3f0c3e15e20b6c109024a00845a7810902c20494010800f027605b4325817513b20d3c2ae874f025a125c60189f282eb04940ab416d8a8a04240b0812500421c142bc8b5f0b1a3fca0b0c109024a00847de81611b35058e2f7858d25f905863a7812d02121514730835b001e04ec09280210e223314630898f02a2005c4a180d911fa03ec5fb8b09173236941198c8b07c2113c9c686f5219905466308e6106b6003c279895501d6039455d84171a8e4a7c1d98c38824b04243828545001e049c1a78c571cc2049406a8d9b18c20584206898f0dea) (ReplayFast.packedGroup 6 0x299c0628317086a2912064c10b0109031601a80210e123c1c04586b7011e2a04135861d006a00843848f07007a022c68c86b7011e2a041358041015e007c156820b0c2e094c7d440af803e0f6c2958e7708221874103900f185e0c444e44041806a00843848f0701161adc01e8d1907b6023c540826b0d7e02bc916804106620cac11a8255049e1862020c035007a3c1c0458d1907b602bc9168040815f00d401e8f07011634640d28155006a3c1c04586bd007a008438486b71a320f6c0478a8104d642dc49d90fb0c39023e06280c9006a00843848f0701161adc545803d1a320f6c0578001006a3c1c0108709070e022c35b8a8b153a24cc68c81870d4625243888ef90dc2042c08989e914ce023c59888d111ae233c46d8bd711421f8c3ba8b190f861d6404685370fb641cc8d4821d037624ac40a40c9800200d401087091e0e022c35b8a8b153a00f43518333185e084c6be90e2818b00d401087091e0e022c35b8a8b007a34641ed8381034a02be00086a3153a0cac198833326c9029633680a50cd502860008756811f000401087090dde2a72045c035007a3c1c1eb807180024a3a021c0010eae0b9201ac127034600d4297815b0502010c33988f91859010e01a8127034614bc0ad8043125e162485b4043824e068c01a80710a5e056c140858913d6010a038c00100721c1c54e40438afe010c09381a3006a0564499852f02b61b8404587070dd6235c62588a103c644b46f6821300e209c408d8a8a811715fc0218127034600d449986a30a5e056c3708aa120b246f424381e323a9020e000896680872a043838484806b00d409381a301322bec47c922c806b049c0d18035097e19a4331838524220f9201ac58b024e068c5808098805f0ce4795401780022a7453391e517fe1522008c0011521003e2b88abe800b04743f08d4904463dfa000c02f001e04ec00080170ad2350402b8017000a16840088001005e003c3a7829f1a723eb200bc03500010016000802f001e04ec0028043002e282c52782f107121dbc6308cf113b2383496489f3146a4a1441188250ebe1ffc4248cdf1bde0fa2021c01714a50016000802f000a120c57c4035805e2be2002c005002f148400040058c420004017800f146a15a46a0924b000a1d3c69c8a50800b00bc50589f3066a003c0088a510302159a000c02f001e04ec00b80a105e2001400080210e2200d402180831492387c0458a3516d613bc86a408b949e003c09d800100421c44374845918ee34a46648a5112d24b1401c4035802e003c09d8005000200840508035025a16340574035802e001400080a1006a022c68f8d308117005c002800100420b4c007813b01420e2400b80050002008438882f10e0a020c5298929149e27644b48a4d03820cdc0bc86e70f8e1f2c402877515c2228444083090f8612cc0ca4083802e00140474035800200842c6802f000200845a78e0d1492293c4ec89f30106401c13b8a34800b005c01a800f000a022c3098a50800b0284007813b025a318400240358156318401a40af949227641c480ae818718cc3c040a1805e005c50580a10157049c2c680b2814300bc7108a0d002e282c007813b025a381c02b88fd17ee189407d8b8d011f00040ab4017805e005c89880a1011e02ac5068a171c42282428a80c3025a3a4436440c3805e285c28a8a0d1c42049c0598591127e00440e0874f204a274a055c08f002e02848988237005e003c09d86e9015626cc9d68a4114c6200c8f181c1015e00e409380b3118237a40bc85470e9e24fc435886f1a6214344508a7d216614c2057c70f078e3a2a055c00f02760bc40478017014244c4055899f015e04b429180211c06381c47e88ff11262fdc44f8cdf182a030c2a392d50e7a28ea061c6a5146e0ee452e880f15563b540a2814312b902be00b80ab01164092055c00f02760bc40478017014244c41a980550156049c059808b1a6202bc06189db125a310451b83b914ba0cdc1c481c1110222243ff889f0eea3f1418381ff1ea20e441fe81e303d60f041e182dd04ba2acc48f82130c59030e38882f1018a275c4928a3b01860cdc0bc85930712488c2f886790cf624ac0a3887518ee126c3ad889d08c2086c3b540c58e2214542a3893f10e246542f887f281871c4417889d7124a28ec19b81c102f2164c1c485f11f4a1f2c63b84d31046118412f40af802e028407340ab811e005c050913102c2003c09d812d0e1e16d40bf865913ad023e00b80a1005e2a1c0478a12814344c44168055015d023e007813b05e2005c898802f0dd2023c02a80af127202ac52f8a3d13c2126405083890a2a0cdc0e088811106222401c84ad033a1ffc4248cdf0eea11e40458593240629e41e08c95060e30dc76a860521ca1e62057c3530c9a0b3a050c00f02761c3c52f89e125464fa2047c00f02764094416899f127202ac52f8a3d14f21454045812d078e381c29188ff1202008466f888510f6163c2c98d4508aa257200bc0171cde00d4045c12701ee02ca036c7fd0b05005e017800f011632dc036802f0116274c0e08a1713da005c509891d0e0a38340298127016603842c980af14224ecc0478823104e1d7c5fb889f110a170c77182410a9a3d1422f80fd0df6073c5d8408f85d6003c09d88ef070e0e3c28b8010811701b4382802f1c1a)) (q (ReplayFast.packedGroup 6 0x1234244804725961b747ba91b105c6016e40485b70b66164c02d4047808e02b207ec0ad007a282450980e7142e057437988cf0fc6151c50688d9110a235c66f845701fa011e50a8233008d03f628a891d25961b7417180670b6e14843b587891415019e28a85ef0b1e03aa023c053015a00f45048a1301ce057437988cf0fc6151c50686a3142a011c0fd861c80a702b401e8a091426039c50b815d0de6233c3f18547141a235c66f851513da08a403391b50d46285433a80478cd6047491f403d81ce057450b8a13123a02b40e7804701fa04544f682eb007a283437988d7119e236c66f8b970fc61dd4125824d0482352410c86271c56317414c826d0b26065c3c0403d839e039c50b80fd022a014c4f6804702ba1604109810d007a1584609927118310456056820f01ce0574028865513a6070437988cf11b21f8c4428211141a388412091690bdd03f60e780ad041e03f4028821113860452108cecf1825073e05680e7041e057410886f301fa195411388d9110a233c3f18a0d1c4209042c6844f1416129c2b8850b1772274a07ec0e7142e057437988db0eea236444288cf0fc6235c5cb8a13123a02b44f682eb045a283471082411a92170c22f85db0ae2274c0e0915b11de3b8c2c980fd0bde3d141c681cf0b2211f41d3422d815a089e2b185da842302b4073820f02ba084411386ed015a235c5cb8a15045a08ce2c8826a845b285c4f682eb01ce0574056804113da3bbc0f188e9048a19b410990a31a3108a64f68a171a2e38ac33a86a3142a19b428e88e91dde0282113c0ad01ce285c107821113da283475b88d7119e337c3f18241089e129428584f51a2e163433a8a15008226745054211815a270c2ed420f8882176a0fdc1fb1825082e37780e683df108c16b88ac83d32ccc63f8d92835f22dc4ac40658b7606ba030c06500c1000e179800283cb05ec48841dd95fe49da0e3c07d1f81029642f80a480f301e47d3401b8afe006a0e1c57f0a59054e2bf84c28043054c01041bb897e00820dac4c1004106c625d80208133026401041af8d4a228a030c06104710096012888a8007000c41441a78052134206fc57f1a51017e02f80de83470ce47074127824e0bb20d0c3bd054504ae013812a833b100440841958e1a172a06cc70d01b1064601588e0831f00a446e41898a420dba0c2c64f19a5060e1ab837083031a3ca01417f86ce04920bdd129002105e66cd803482bb0ce405440b380a2193c0bc40a9816628340548e2106661bac46787e31efe1532059c34513a6101470540a98a8a3884705822b26ea02a45698a088153382c1159375042615147108a170dd602cc46b815d11423a440548ca28167049c0598e0b068a274c02883330dd6233c3f18d4901f60cac1ef8b0b0ae2176a0bcc22b1d96098c8578d6282eb286c19c80fe82d700d454c87fb01fd0006000897c82cf00042be41638002174a0afc00122b9056e000925c82b30004997415780024c020aac0012471053e000923a812300040484147800212520a1c0010aed04ee000835e825b000450041258002251208dc0010ea90456000857a820b000454b40ff80022a7207bc001148503d60008a6481e7000452a40e780022862070c00113cd0356000865e819b000454440c5800229fa05cc0010cc102c6000865a814716d404ec5290041023e00092ba811736a43d387588083164450d403f850e18ea01ec46f088e0cc200ec3d7024e007404d8041066249c4168837f01c20e1200ec011024e0f5c00e803d014630bc01f8381070e0ccc04e808a807f049c1eb801d007a028c047803f03ba06945bf8b5d00f605ec848925b013a262c00891e113fa29ec4098a148117262c01a9118807f00041eb8c1d06a23ff4045403d82ce031405c401d87ae049c198803d0456088c0b38595019a00fc00e403d80020f5c19583330662084c04e8127016602c411a81df007a0e140d48add0d462a448f086ed11ae228431584a281630f5c6b087e1024e02cc7498a92813b0f5c0208331013a36445658ae505a236bc058861d0822033204ec3d700820cc404e81df05a20dec0b3409d87ae01041958331013a0ac434f84e301ce358411580f301aa186a073c12707ae0e142ca803d01c305f4070409d8082027407380f387ae0cc431a807081cf000402083d7013a3cf41c28331024e165401e8235013e495204ec3d7070a05f40208331024e027411582230b2a038600e80cc813b0f5c1c280410662038404e80e70b2a26bc2ef8adc81cf0f5c020832b1ac2035430c409d87ae049c04e809f007a08d4360858715b903861eb83850662049c073803d01c2027c7e8823481cf45ac2ca40e180020f5c92a40d586224c2a020c3d7024e010413c837e808301041eb8127018a0b5456e855b15e50346208861c818b059c142807916fd01061eb8127011e09ec020408fa38600f2020c00115260104045c7571dc10106000812707ae028c617833301f616bc60c8dff024e1bbc46787e30a9a423a01ec37f03120e1201ac0351bc2049c8ef403580021b8401a80211e0e00f43848a9d01161a8c68c86b707b62a2c0478a8104d601040578a1b018a0cc4109862b11424e2a062c001006a00843848f07007a022c68c86b707b6023c540826b008202bc50d8a9d003e03244f4833f151603ec0d281130702) (ReplayFast.packedGroup 6 0x3a5c16f88230bde2fdc2858549089e056a125cdf700fa038429080f5075a01641c38039078e1c3c9398c0880fb03bc03e4033818a049407b824b015a041428a825b01ea000404080cd0be211642a38907127e164c680886f17ee0b0c0e081b90d4e337c44080330979096e0d0809a8497016401c83c70e1e148407a8001181223f44818bf70eea30fc0708437069a1f842a681db1efd051e339827502a5029612e801100da098471381468137026c0524147818a149408280ad1bae03840e081250e4a4ddc33a86930d2203c418f831b0a42078c1a58001025a44cc5bb825b05d62724285805904963b3441188251126337c3068c5d08321a8c2a18673028e054c27e815a84c3004412fc11b1b35097600881679bae389c292872526ee251c078816684b717bc45c8d1684970f0493e874d0d46112c1c686da847f272456583d71b220b446d7420d869608fa01fc0e90d6e00fa036c333041a01b411f88c2840707e4125413d827a1f82036c333047e080c077807d00d9094e1a18a0480fb10f44c6406d8406389c077833312aa02e47bd843700fa44cc5bb820d03c601ec0b0811d065a0ca407d83c1111a043c223806d15763a52036c2fb23c201b46258988840708341998df71bae0c6c18c80f100fe080c461420d9c4e0ccc10680fb04a610dc6eb82ad04ae44cc1964253866603841a08252841b083412b812d068203840778dd70ae232f212bc333047d0836199820d04a704b411fc5210fc206dc09ec2230279083608280f7018a0ccc11b83410172038421b8dd7055a08342908f7b01ea033422c85f11ffe153c11f886f0a2a3682126c11b0e45092e1118c1d065a09740d582cd07c108ee2f886a7168d08e6118813c846b1c342da8bda846716dc3b5422d970205820dac1b50cd508a635682a480a31ae402841b18cd606c403f42278b2203fa108c021070602620ddc75b125501460dd866a801f19540768051001d05d601a80ff02ea2f6a0fbc34d0f2d07be92f8444837f0eb48628ba527ae0c6c18f834b16ed05960c68422822b389448980e1080a04b2089c1bf0372257a036c09323c2027c07580ad00222a3c530811502ca235c46788d900da22843f18bd1110a0ccc1a58d4904823c4c53d867b0cf2044c3bb8a8513c6065c6a7845f10b90596008817b0de50456008834d0dd601b68f080ad11a2233c3f18d4901f6018c195844707ae139c53d8aff0fc609046a4882b0b6219ec33c8875150a28ac05f845f0812164c258806c813f03ac08a816501360f748a981ef0022230c33a86f311b61dd4392838703c9026e04d809f0d7e39d208ac09301d604540b2c98b014234e208ac675014a02b42908fbc8227278c8ad89fc814b148469c80ad014a1af468c8741214639dc089832b069607f411a836d003e077c338815300f6072400d8108814b30643a68447022a19aa049c093151e05945fe80eb0126029400884470d820f7c1ee86210cea02b449e81f714c20c0c87b85b113fa28fc1a180fc83ef111c360893d00222ff41e08621015a29ec33d867914c21bac2d888d7119e2e5c3f185931a92090424d80fb089e1dec5fa8c4513fa0d0c8ad80fd13c601341a68e7d03ed05960758165014a024c33a821104620ca493e8ceb0e4a1f9c18890a103c1084604987e104173ef405641fb8b1a03ca0e7c13d01960cb20b2c3bd1fa233ac8b58014814b3ca4049c0eb0cea1adc0408caf07ae02945d280a081031adc33680e9015a184c05081a1082e0594223809302a6020493e416581d2045625b933680a7163c02940fd8de623644428809037214547a680ad0b1e236c3ba88cf0fc6235c66f87290482115446a87990fee0b1483840eb815a176c01e80e702ba082c50a86b7119e1f8c056811d0fc209042278c44807b039c509803d1422285c08a86ed11ae228407586a704222c4a075c165142e00f450880e7022a1bb446d877511ae337c4688bd701fa1c549d9891d015a03ac0fd8c470c0e1b7c26685ed07f60ff460581ce83f703ac50b803d1422039c08a86ed11ae337c509891d0cf219ec0fd81bf093606e43e0820f8bda1b720fdca17007a284433d867902ca039c08a86ed11b61dd407e8715123a02b41fd83fd039f0d8c2c983a681d7059450b803d1422039c08a8a132766247405682e305d6073c33c86d10daa03ac59881d515e2039c08a86ed11b2221405685b70bdd073e17582e901ce1bb44688bd7188e181c0e884d30b26063a033c5151012019c7a681b9039d059607381150dda233c3f180ad142605942a3822682cb07ec11480fb041e1a8c0b2420f815a1c44503803d1422039c08a8a1303172cc41098d2082cb02b43888a07118e02b450b803d1422039c08a86ed11b61dd446c8885119e1f8c4688bd72766284c48e820f0482117c2c680f90316065c12140f98d521a9c3e08759106a059461d867b0d9e03e2114c0ad01ce045437688cf0fc63524113420f841e02b2113c58d023a282a108ca13015a1184107ca0d0a42176a0fdc03d01ce045437688d1276621d20e7c759125630d208ac0a901cd03f602080ac80b7185c30e865511d1011e28a86d70dba011c22b80670b6e135c029c59310a1011e28a86dd05c64b2c715848d09123dd48d8805a807b039c50b815d007a282437988d9110a235c1f38cdf0a2a02b4029823701fa)))) (q (q (q (ReplayFast.packedGroup 6 0xc1c09681e301220044003c0ad0e221adc3f0818903c2362413482ee800700c400d801901d602b429a815d014a000c5138a790e220bc41c48a7d0dda3cac46888d7119e236c5ee880b19be1f8c3ba8b9f0722001c004908518160a6414683c3038202541ba86d30f463ec2004cb9f015a1484004400b83a60534006875d05d622a43e086d91eaa1a22004c1d3126a29742d882411e2e05343c883c31cfd001e3888e548007029400d815d003203ac05686ed11a2233c5eb8bdd10161f8c60b80030e220bc41c481a5023e0c242fa815b016e352429083b88007006c00c80ad01d600c40ae80a50dda23445eb8c1711b61dd446c888517a2233c3f188d711420f9c66f8bdd0a6a28a451685f10346070c02b8521144600242d885930b86034c003800b03d6086c76a8f850c12017409080030df63cdc36a826c80af17c403e40098a6a288c02b85b11a92151c2e180091e2e18547a58f2a838728b4056853505e60bd4290805680fb011c354807c80af288c1208d490b26151c02b41a59c9603aa03ec51500fa08ec090415b8be61c443b387f102b63cca0c5c44f045608f20adc58f0ff902c658a89fc814b006c0ae80190dde233c3f187e1023a018e05682411a92113c07d927100c500c605280310fc2148400c81c70502007c00d83d71bea2b2c9168d190d7a43b456781a5090210f485b8331065613d4111813b016238b2052c0110a42006c0ae86ef119e1f8c08e8019015a1f846a480fb014a051e05683d70662077c6c88385076216540e140a582ba1bbc46787e3015a09042278d4901f61134031c2311d7900c63f085210032006c07580ad028e00c409280c501ea041400080f7014a033435b815b1f562bea018c7e1028e148400c801b015a057408e86ed119e1f8c0e28241089e056c13086ed119e1f8c0568d4900c603ec2d88535006228f42f880d30315071e35b8df4838b02b4120844f23c6056e11e86b7044a02e431d41478022006c0ae8019027b1bb446787e3023a02b454785b11a92018c0188a3e826716c40184121822604262c985ef093608ca07cc1eb1a2503c637788db0eea236444288d117ae344c30382fd2119034e37788cf0fc6152422f88db0eea236444288d117ae03e426281b9048502ce0758333066a024461740a58a2a151c22c85f1127e21ac680858f17ae1aa435384b3022501f633c8c2a80af170c22f81bb0c2900c656980fc8033043c05280190906006c0b085210062039c062805901ea0f1c17880570cb2079c07085f100da0332018c1610e1a3c6c3f0815d023a01f43778057119e2d543f187370a9a0f041118030814b043c052811b08b5029600d801909060d8478d801100fb058438687e10396057408e86ef11a2233c4158b550fc62e6c3d387370e662eac6d2854d0ed61da401f80630eba210405f84650c4621d201fc009080e1f4a010c0210701006600d803f021e14840b0870d00fa049407b80e701ea031402c83c7003221ec47d88ff08aa202c2c98cdf1e7e163c0a2895d020901f60b0870d0fc2057408e86ef119e2d543f18d111702369435192d5089e116462292a2807f043c03e8521007d01f629087e11e360584386801b02ba1bbc4678b55043e2e041e0811d0fc6408407d8da5089e34443518331188a084c1118a1504c228fc4fe890701a501be25c866a80db0d44059403f82c203d408280f7018a00fc03680cd08b207a2036c1610fc201b447e8bf70b8a011411880b906a2358c5c383d501f6154c2278199002101b62e2870d1286087c4c2403f8fc2007c07a8161020a03dc03780cd008a08c405c81cf04b24754008403389b643b2017c6e3005e285200dc06d006601f41d983b51c4e006c07780a5015a1bcc46787e3086e0d3401f80fb1a92047201fc32b065a0f7c89981c504a204ca00dc52100fa02941da81c9015a37dc71383ad006601b401f843d0de6233c3f180f11b361a4404087e1023a083400d82411a92113c07d815b02120aca078c77700da00cc03e8df7014a02b401f86f301e223645e88f1311b61dd444288cf0fc6120c264838707fa047415c84c50b62353c2f78053024103c6019807d070e03c446d8775235208340a3403f80fa02940568df71c4e0eb41c3803300da1bcc46b88cf11b2236c66f87e317a21dd4789813d0172071c348803f023a098c2a389d714823a5c4f841c7849602b20a3c93713a104f61a5813c814b058403e83ad006601b437788cf04be2d5429080a481e324dc4f2407d9bae01f4019806d0e4a4ddc4bf86750d2203c40e3831f063614940f1834b16ee0abc3798acb11a2235c46d8bd719be1dd44b9814704c632244ef8a7d13f207645134263950e28a44fd81d913c1051e05686b7028d08fe0a98672838f097c03e416784ea26e203ec1671c4e08fc077807d0e4a071c34e423f8a421c94106867500660934713823f00da1bcc4688bd711ae337c4b988db0eea278c54789fd03b228aa12ec593031e0a4460585ed03821b7c4f2422d845a043a0b3c16704b9098651d8a5d0a8e29e212ec24d1bae00cc03686f311b2221412e80ac84971bcc46c88850496298212ec11d049716c467040a5952a298493390ce806701b40088d9b014a0e1c1d68df71c4e1c7402c80330a4210f407a807d049602b400080810fc2072c10680cd01c207040828125025a) (ReplayFast.packedGroup 6 0x16ec35686ab1252019c00d83b10421012e600800314fa006408787150096037407ecca1013903760878a531282046c4018a630e661cec37086e302f20f040ae8a170dde31942d188d101f62f74198859f023e08ac343881313fd012e0018a5302a2012a053c18d0289012e351800314a6250408d810f0e2a200c5318e07145a1bac02588d7119e19d426b8b970fc6029c2a485a302ba113c343864305320a54109822b048a27fa025c6a314a629f44a086210dd6234446b88cf17ae2e5c3f1859f0a920da42d1844f0c8618ec109822b13fe02e41a184831762126c41f804a81633bec571401980320042017c5a30b3e0f4200cc6eb119e2d5400c810f005e491408d8ccf215628aa00cc6eb119e2d54087802f248a333c515810f005e02c492288d711424784542862b042600640ae842302f5006600c86e3021e00bc92288d117ae305c54788cf16aa051c53d88d719be2a148f088a10c56018476a88db0eea2f745e48155142a3b9406e83cb07921cbc3c08b2281bb2fac5dd85c110a217a41fd4019821e00bc4688bd7182e2a3c05888cf16aa051c53d931b0032035c50a40b1821e00bc54788d117ae305c5e4814714c229ec54285a300c900be37580b1119e2d54017810f24ce0372058c02f016103765c0809c816330040ee810e805f046c8558715000600bc08d80dd014e043c528815d142a1c9c1c38a7b0dde23445ee80e3119e2d5446b83e717ae2a3c06b8d51018207c40588a3e81bb00bc00187150cea055407e8a5102ba1bbc53d810f142a233c5aa88d707ce23445eb8a8f2036035c0608b15147d035e5eb8bdd034637e46d4904d0f05029e1d68720805f046c85581470236000c0b787e70e4e0e1c87684c914f6057437788cf021e28544688bdd01c6236c3ba87e316c62f5c0ad8a61029618942d180dd151e068c49580a7005e1e9406b810282df051c001867502aa29ec0adc10f02ba285437788d9110a2f4446b83e719be23445ee8bd701fa08dc0ad848300da3c4c40d89e282b7298480d8a3f151e167c2d18c690b7623520aac3ad0499037606e8fc50d0a2c320a6cb5714c5051e0018a5080771c3437785c5194623444678ce710562d545cd8d570e6e37e401d414588e6190a09fc64f1229047619b8335023a038209ec76b0eb2126c4958429187504ce3b588530ed217c45eb8c8d10ea0bdc00484210996102a090c3c905c61f0c0b78f55074d0476036812c807f075410e403b8ea200fc01d410b93e6477481140fd951e004475b8e0b14a223445eb8bdd14f628544fe92410346204c0f88f9308421b942fa812b0615006600183c10031029e5aa8b9b1bf2355c7614095875a138203ec75900b7214449586d880a729e47688643045602e2018d16717ea06ac10a401b957606c200cc8ad037d001e3b580d70eb9000e00d8003000e014c00c844101da00443458e811dde016c3c5866d1a321afc3a081fd06520cc4085813a80331484003800300a604140188019019a1a2c07b80f500020b1c43783e719ba106430b861d057a0352029c0030062046c7404031800e004200cc68b01f9001e00d800701d61ca40ae8003012a006422080ed00621a2c777878b00b6078c33686ed0d46346446888d711b6061c5ee8cdf172e1dd45978b9f145228b44f782eb18ba38ac122850f043214dc55c40318006006c0ae800701d6025400c89c308821bbc46888db17ba1dd451582f107120c2406785430ae2079200cc0950036001c075815d000601f401880190dda233c3f1811d0a421bb44688bdd165e236c3ba88cf0fc6202c056812107121c445cf805d001a3cac0f18b351dde035420c823700a628f451b85b104823c5c053887480a71bb446d877511ae0f9c0568515014a123c2448a5f08ae014c24f412196ce28a208ec0eb015a0bc42908a29143e151c9aa40fd8a4203a47d58ac50479029e2fc87908063148400d80070032057437788cf0fc629040188a62814b04cc05640958036001c00190ab014a110407680a70d162e7404a8eef0f16016c68c874103fa432a053c003000e0294076801b015a057437788cf0fc61f8408e8d4901f6051a052c0032156006c00380eb015a057403e868b012a34643a087e1023a43d405382810ce248b448685b103c60e1c257813f11a235447a440958d16217c3f0407d800e006c0ae813c806302b42d88547127203f45434019800e006c07587e1023a243446787e300c5002617981ac800f000c087811b1d0242ac51583c7003605745ba822c8007000c0628007019a17c400d801901d600c402c838905e202b43888125020a148407a88750f961f1c44e88b5101a2b842c9805d096600241e18e150d52086c0aa845f1daa1ff2004c5f110ea227400440538382014c1fe405d8e22051442a40098f02002433c892b09361d643e08461162500262f88875116a22742fb80530dbd001e00d801901d6000c0188059071218840048333066a1484096809101ea00040088007047a20342278bf717de152a004c0190062000c02c80c5003603ac00487df104221ac00881050a4237c402e81f11cfe408c1e082131b1208f47ef833080bb000407a86210122338c11e40078d6e148407582f104563044003823d0c9e0b247d58672801b0f0c7d740098c42006c00c80eb000600c402c838905e203145ee880b1226)) (q (ReplayFast.packedGroup 6 0x46c08780f5000234046cd846101ce168c032889317ee227c259862504e203ec109802f11fe24044818cdf110a1dd402991c50095014e1e583c90279012e0328bf70c4a167c449804b0372351408083fb0daa06f2025c851041e0fea017c84d203204f200dc01902363a0400c80230236043c0308023000603cc2c6807d11fa1ffc0118053018a000c07980190236006c22d80e7021e01641e381148037012c03e88fd17ee23ec011805301ce031400180f30032043c07a85a30c4a3f6c07d801b00d20f1c017805880d303ec40580e7024a00bc02c8f3f09d23c2405e85f30ec500be35c81591ac2026200dc0190046043c01783c1078e006c02c402f8046000c07980530c4200bc03e88fd01ce03140828069021d012e01180010053012c029800301e6006408d845b0051008600c811b1d02008203ec0190042008c08d810f0096018439a404b8046043c00c811b078e012a014c0e700b238940708405029d008601180c5000603cc0828019021e1a8c3528053005e00a447e8021021e046c00c802300c2039c00180f3020a0544034c75f019a03d460d844f0c86084c1658090805f039c0668105023a0cd419b80f702c604b404880e10a2a190c202844f01ea00047bc4029821e046c00c802300c200a401740618e1e012e22d8058805f0064011810f0d46000c017802187820f1c02c81fb0037417c00d83b1004100be39b810e8053039c08286ab0b6a1cac398845b00b20e240b48f008047046c00c8e810052006408d810f00061c54029815d0dda234446b88cf17922f5c5ee8cdf16aa305c03e802300d200bc53c8a110b46012c5ed873b1646406437183cb0b3e143c3b5808d0f0218cc42881a70fb60e64229404b8dda23445ee85a311b61dd446b8cdf0b7e170402586e30e5e421c3c182e313023d54452404b8b8216fc2d188db0eea233c5aa88d719be4c8c2cf8e8710a24b2c1cc8490805f1c54001810f003200a4029815d023601f401180690dda23445eb8c17119e2d5446b8cdf17923b5402586ed11ae337c76a88d117ae305c46d8775119e2d545ee85bf0b8200bc2e085bf0dda235c66f88cf16aa333c4688bd7182e236c3ba88a114264ecc598806102421e0a034c15d046a1bb44678b55149a027406e40238dda23445eb8c1711b61dd44678b5511ae22841f38bdd14a629f45438a170be22cc40348545012a2f6c2d1901900461b8c3f7906d0bca1a1c3ed8813043902562f88b5117ba2f5c2df80950dc61fbc060810720da126c343883f08c630ea04ac5f116a22f745eb8c8d0e6a4c8c14781f30b46167c3c640698be2294c37688cf16aa235c450880314c64064626806880fb000c08780190052014c0ae86ed11a22f5c60b88cf16aa046c4a88e9100fa1a9453c80d70e1e116c514407d80a6043c014800312a200640ae86ed11a22f5c60b88db0eea233c5aa811b14fa2a1c03e8e0708b628b203ec6b10d5e1704398846b0f0501a62c686ed11b2221446787e316aa23445ee8bd71006298c16385a30b3e01a4371906d01b6052a034cda90265014e12f80188053006408d8e81005100ae345866d0cd623a491f8eee80533004015802901fa043a025c73b1646168c1e583c90a1e01f2015c10f005202540258019023600ac49a8a5d239e2134399873b1b361b8c1e083c902ba28443778c650b4623445e480fb17ba0cc411589f901862c8a015c0190236043c3758bc91b36057401586eb11ae337c76a88d116c62e14029873b0b460f2c1e4807c80a71bac46b8cdf1daa23445b18b8511b61dd45ee85c11c4200be06b81070e5e214482a402b8b7e143c5914029812a012c00c811b021e1a8c37588d911b622143ba8d9b02ba014c01489351422028c7038a27005600bc174839907fa0b648ca402b8d5a1aac04587590e5a06e46868d4480531bac46c888511a22f745eb80690cf61b3c6a282290f12009e01580270052437c48e40698dd6235c5cb88d117ae2f2435686ab0d46406c05385a302260f2c396875901ae00bc034899b14122c540a2891b13d9029e37588d111b61dd42e087310452029c17490490609029e5eb901b0f11014e3518d9b0dd6233c3f18621014e29748e78fb71c0e113c6228053090600ec04c40a78dd623445b18b8511b2221435686ab014e02c433d815481631bac46c888511a22d8c5c280a70b46233c3f18bd717921ab4355811307961cb43ac875101ae00bc4218a0d00d215240d780b120b9044e37588db0eea236444288d117ae1ab435587370fde3b7c84281130485029e39580d71c41025602580190236043c0018a4d014e419406e809502ba042611a809c81bb24a452486eb0b76213446888d717921ccc39d8bd717ba337c591817907923b54287815d14161dac0d181070935029e0018a4d0096006408d810f01ba1bac35686ab0d4624a438a88d711b2236c66f88850eea029c51a92850212351433d86790da225740898f4d0e6205dc1fc410991b2221446b83e719be1ab435586a3125214548da8c351a8a27cc17482290456101443b864313b2113c0e08cb911a604242d6873102ee24da06ec6ad0d561a8c4948a490dd616ec46888d711b2381c5eb8bdd19be221451080dd146a3b044f98d9b141647740d1811f02ab19e4367814b822617ba08fc3431a2e144c76f8d65011620ca06ec6a320be) (ReplayFast.packedGroup 6 0x9042d8845f10ea034c17a8ed50069018e0b980178006009c00b8a8b14262a340358003151600ce2c8809c802f000c01380130dda23445eb8c170602000c00c86ed119e2d5446b88a111a22e445eb85f1002e286c0338da90b4e00ca00bc6ed119e2d5446b88a100c61f8c468806f0a42005a037c5a700321bb44688b910be22f5c03388cf16aa235c4508da9006501ae00c91cb14be1bbc46888cf17222d542d385a51fae1e9c00c87e316aa2eac9824017803217c443a8c8d05ea000c00c8aa11292299c00b8bab0f21019e00c86830e360a5c30440278006009c033806f0159009e03380ad0b22019c009802700421bb446787e30a42000c0568a6703160902013c00300d61bb44688bd717ba009c46787e300ce03ac05680130a6a280c54986b701023a645e78003119e1f8c3108a670482157c269844f033a18ec24180b88103000c0758a93180a02b433a80e9095e2f3c001801910562f5c53385b1048232342c185931e1224ac3fc8b690eb501f6001844f0d6e233c3f188d1101603ac5338fab0ce6152413485af1b120f04170801905e22dea035c06902e6019e087801302c21644001806b0026252454086ed046a17242da88d7119e236435186ad19be2d544428a9300fa3b04033407d800600642da8131246d019e0338a4480a30144471406b80d601d60b0801280df1644540406b8b2201a60018a988083004c0b080030081004e0018013011d019600c8de68027006400180131416293452b8bcb14a5004e001920d02ba01a4009806480d300640018083119e2d544688a99129201942c680ad01ae043a030c0991b0a0a040b3909e8067006412440138dde23445ee8b9100ea018400980190065018637788d10dca0182009c5f50be616a4009406580060812031c0190d624d2a030c01917ae2d8c5c88c8d10ea3f5c2d582f503224cc429c40538032173c42581971ab5012e1d28f2e806b01ac1e8883b0eb610ac07c40338de2234464680190dd623445c88fd70b56091c17a819126b2344a014c0190dde233c3f18b55175604a2011c051036a11ec62280988043000c5494019800600d2005ca630b8a05347c68ce718ca0b1427881970741002626d81528007000c0148019015a16340108003003203ac0ae86ef11a22f7402592bf11b61dd446c888511ae0f9c66f8023001217f40568715149e294c0a3868b00c23cac18380cf03c63bbc59a803314421c441c88adb00c607bc250849d0caa39544f98d2f05d618cc1fe800b036602d4029813480c72ab421a86a3008e28d2019c009166a3bbc345801907ae03440318d85006642da031c0cb06623cf4807406180120e1c4bf404b804200640ae86ef119e1f8c46b88a1004602b42c6804a80a704345ea404b8032008407582f10dca00240568003149e28841eb8a510d162e740258a4917aa352407d808506620cac09d824f04aa2cd2025cc13028237d400a86a31742428a016c2f305e21b942e182f70ed214dc31787d9235200fa011c019015a1634011402b89ae22941cc8daa8047000c0118a510012008400c80030d161adc0748da7247e330c0154023803200840018a531252057437788cf0fc600240568a490b6202942a48a35089e191c6b3863a80130064004800303f602b2004c023003202b42c9800300320084075815d00c21bbc46888d719be228446787e311b222145298a4d015a2f5c1f38929149e2f740d18057001229245288bd1005a1b8c02580630936014c0c38d1915ba37d404b8c19070e2b3c8768d5100de4774088919080c7132476a90ed0d46025a029c3d70ef61f048718213185e0cc407d810d13b204ec0e08123046e013a016c8d111ae337c45088cf0fc623644428a53149a02b45eb83e71252293c5ee81a300ae00245248a5112d2236c3ba882b191a014c43a8e5505ea00b40c38087011216dc0dc8d1901e23d1404b83d1070e1d6c1fb84030fa500b64688c8d0b1e236c3ba88d71142234441583d109362f1c3ad87c10292438c589845d080e21443ac802d05820fea004cbdd17ae29340d18a4f12d224a405685b11a9209042c980d301f6117c8718ed50426175c0048d21009501860118003149a000c010815d0032294c37788cf0fc6235c5cb80ad14a2018411e844f048206845244061842608ac08540138256004c185405392d23954510404b92d23f74510402180060084014c0f3004702ac00c4021803202b4001802100461a2c6cd825b17aa37c4014802f201e012c1e780d500a610fc6fb897e80a7268476c84170506032c33687410661012e1d68127139100be15a820701a2031a014c25b0d6e02040748add075a13fc6da85de804300640568003004216345264021803202b42c680030032008c37588db0eea235c66f88cf11a202b40108a210e22163c2c98a531b360bec20480290342027c04d8a4f12d2322438e8abb10ea078c18c8aeb066627640b8825c805300840018a210032008c37588cf015a1c4420487e311ae22844688a53125229242d882411a9200a4527896915a62c6422f88750c2a0be40dd4029815a352407d8241089e018c040856b17ea105c15780c70e3a0c7a011c0190006082a010c01900060eb41eb8127037d006e3128aaf017e040a00cc11b00323a0400d80230051006e011801b019a03142f88021000603cc08281250032))) (q (q (ReplayFast.packedGroup 6 0x285200cc0130dda233c5aa88d719be23445c88041003228340098a1701d628740a88091123a000c63386a31ba206244a18161141616a440b40198026010437688cf16aa004c0758a1d0006319c01686a31aa9004e00c805d010e069400c805d010e057403c806f0dde233c3f18b5511ae2e5c66f8069013e004c001862102560544094804f0ed21dac3d487d900fa00d41758e9d0116017c024801b0936135c2888d1680371bbc4678b5502561f8c4688bdd073207b47f0801a8117000c0ae8013003201e403786ef119e1f8c5aa804f00fa01a4094812b02a21da43be836100ea00ec0268647022e04ec7bd809880fb319c1158aa91aa6113c6364079813a00640b4805d8032008400c815d0026000c07686ed119e2d54290806f00ba020435b807d1ec9017602781611286433c35183c106ba0082027c003004e03fc4d48cce80970f5c021801c807b041c0a9402d98ce2aa46a98476805704a40c640198b220584056810f02ba1bb44688b9123b20e745ee80e311b61dd44678b55025201940ce400d8fc2171407c4007811a00b2001c003015a057c001803d015a057400985fd0096013c04f808500d2021c48688d111ae233c5b18cdf0fc60084135807900de170c2cc8007070e0e241cc802707ae01c46c286a31a3203240c380d30316232a003c04f00d2000c01e8085121a23445b180ad0096021c03c859900de233c3f185c30042057400988db0eea235c4508cdf17ba027c2fe8729000e009c1eb80710d4634640c388cb00561b943e18018800f000c01e890d11b61dd4468880b17ba02b40ae82f1018e0174006811d061217e4003404b800600f40ae8013015a012c03c804f010a01a4013806f121a0e241788f2b11a2235c46788db004202c45ee880b07ce1f8c3ba826b1fc2017400681e30c3a10642208075028e0c5c24585c3016e046445e4079809e000c0468d390041013e0b98002809700741eb80ad0a4a1f846fa8d85245a1af4083817d02a601e2012c129109a05443b54003800605d40474003821e0094001815d021e148437788d7119e236446d8cdf16aa2f443ba8f13009e012c08f80690262021c09a81291c5631742d191430f01012e11b815d0dde233c5aa88d917a23c4c62f804b142e282c2d28145083a205c050404b8276057437788d917a23c4c4678b5511ae22844688b9123b202e405e86a50142044c33e83c10652084c31586310dca012c094878c809f057437788d917a23c4c4678b5511ae337c087808b0122021408f80690262021c04481350252051474285a30eb2167c3bc8799009d022e62f93c902ba1bbc46c8bd11e264764050811303361bbc4688b91119e2d54094819c8007043c0018025801e05b40b8400f82f2043a001c00f022e057408785210116027c048808500d204c404380350dde028400188d70b3e0f241e585bf19be2e5c3b587590b463b24012408b82ba069c084400f82ba004c0878237035a022c007817902e3057437788cf16aa06bc0ae86ef119e2d540b881a7187905c60c88a628117057437788cf16aa043c0b8808b035f3a4461e8a0c811706bc0ae86ef119e2d544688b91017a06440a881b1036624e48e5808b0f7506ce0ae86ef119e2d54029812907e506c651e86a5187906460ae86ef11a22e4405e88cf16aa24b42d38129026a06420d7ca87100629045698a62835b057408786ed119e2d542908fcf0782025c09881a78b422542012c02505ce126a0d2c0ab0101068e1e081588343191c635419d817a065e2d38191819a1dac2d2849a831b17242cd895e8317135445241898cfe1b64149806280ff02f42d485ab093501e603c807e82f70284034417981ee056a0bac16d012905c607b806f010a2b4c03a416f8a42023a022c0ed008905ae0b0808e82d316340434163802a11d40cc410b82be02b2016cb3707b2416c26e810a802f004c00b809480330064016401b8032006a001c00302e9057e001822682b7000c0b541598032212a047c003011d022e00c808a803b000c00e4071800601c2021c0030085055600c828a81bf000c06f415180322d320a6c0030b09052e00c83ec8293000c209414780064c5a0a2c019116104f600c8baa826b00646d4413380324c8a098c0031e3904ae00c8d56825300646fc41278032183a091c0031f05048600188c4823f000c29f411d80322b6a08dc019048d045600c87a682270064651410d80063aaa085c00302bd041e001822e8207000c563410180064ed207fc003246d03f600181d681f3006410f40f780064792078c0031cbd020e001808281d3000c8f540dd8006262a06dc00325d5035e00192e881a7000c94e40d180063632067c00324d1033600c904c818f006472a40c380324422060c019173502f600c8f588173006455b40b580321f22058c01910e9029e00c8c08814b00645ef40a180322d6204fc0031291026e00c8732812f006439a4095800603fa048c0031435023600180a08113000c4f440878006295a042c003151502060018aa080eb000c522406f8006299a035c0031501018e00c871a806b000c5014027800628c2009c00300262a0400bc59100e9004e0018027002e02b425180030032005c07580ad004e004c29a85f10dda234446b88cf11b22f5c66f83e711421f8c4428c1700c62a6425980210142015c69c81ff0b26) (ReplayFast.packedGroup 6 0x234054810f1ed61bac46888d7119e2f5c66f8b55001a014402080f1254a05dc2dd80a7022a0f2c1cf8b0680a319d402880dc80670f5403f401582da006c011800500ca01dc618822b0dd60f041eb83d5119e043c00a8b55012e1a8c32191d108ea004c914401b8b2200140468033015201e400d810f02da3dac03d86eb11ae337c063407b806605b40118005011a02a403c80b9003602dc03d8439087e263c0a180d5202a022c04840c78b42294c4a88c5c816f00cc002808d015201e433a80c5013102a61eb8ee1195e01fc28d401b82da006a03cc16d005f168407e401b800a006c05b802d016602a41c38079008219d430e923f0872474485b8090800300bc00040c59c46000205ed36f000102e60fb8000815f02bc00040b79b3e0002059c183000102c64d8800081531e5c00040a39bae0002049c437000102460728000811f3f1c000408ba0c60002001c003031d01fe73b800080fb2b64000407990c6000203bcbf5000101968b3800080c73164000405f8846000202ecf8700010166841800080af2554000405581de0002027c3190001012e1d4800080930eac00040478622000201bc201000100b6103800080470d34000401b86ae000200cc001083e375a009c00103f24752006c01912810016009800d000a0d14044400d801a00140098026801b003405680df002f06dc000401382e6003600280131186094c0138017003600b40068023006e01160b28000806f422c375817f11a2233c5c88b550fc6030409e81f48047004c002834313dd00360028013002e00b400d802704a600dc352802321161bac089817f11a2235c46785cd1722337c5aa85a9001a205c04b4023800a004c019802680370d0c4ff4017800a004c0b6802680270004002801b0026005c19982071f8d004e000800500360ccc022822b22ce2fd46458e9f03560f840238023002633f40cc8020808f001400d8045066604fa022c3450245006e000801b080a01b4115916717ea322c74f8643082a11ea009c013197d006e00b810f0dd6233c5aa801b01d2036c97080d680831bac5c98062807b00d41a38088806f0d0c4fd402d868627ca013c3430069005e00082570009004603a8369006a01a4175808902923b8c0248221039a33e44bd4005802e004401380050006024c01680750dda233c3f18c6300de01a401b91b5006900de000822b22ce2fd41ef80fb2282153c2278642805b000c00080930e5218840c280350dda235c46d8cdf0eea01a408182eb1a2e00b42f683fa805b13b41e283c30fed008e000834b04562fd4202917700aa080c08840178022009c37688cf16aa020470380a301ed00460b9816d0dde00442cb8016802305b401b8001000a00b40b686ef11b61dd44678b5511a2202c33a830300222a541ff8a2b0e3229442d583c713fa0fd403283f7235225040aa4011800a19d400886ef119e2d54087809d00461a8c068403989b20002018c20d0001005e494801680332d4c4b9401380620002008c005005a03b400880ad1d26000405686470d6e06046db8cdb0c7604bc238846d047d0046002802d01da00f437788cf16aa004c4688b91152a2d8c3b28a510b5600647038a610182173c0084013800a00b40768039007a1bbc4678b55002500f600281a1005900e6002803900590066002802d01da28cc00c8a2c8073000432380990462080466d8dbb112900de37788d11722141200cca211446030c00c402d82da1bb44688b9123f21414012c67701e1005e52c80171441002e0058a9a802f1f9452940138b2e296451090751491001600980ad002e05a400b80250026009c044811f0de6236c3ba88d9110a233c3f188d719be000403480ad005a00d41a58004805b027c0cf4025802602b400b809f010a01a40468025005a01d437988d7119e236466f83e70fc6221402385470d460084037826b0a3900b6056802902d1009600b808500d2027c00980ad00d61bb446888d7119e23645eb8cdf07ce2284442802500ea04846938056804b1f8c0568169000202b40778139069a009421b895500de076c7bf8d488053000422080ef1319009609b8000802f05cc009c013010a0204067817a8027164408780170025006e4a89064802f027437688cf16aa049c40186a501a1004e514838f00ed004654781f514a10036352818880070bec000c0030c42003404a80e702ae04140088333066a0cdc09680e1080a004c0598d6300720f0401280c50cee00044034013801a0164006810b001a039c04a8011066a04b419b80e1080a00e400080368023003400980390022012c0014011800600340098039011a184c0084013802e1ca4009800d004a006c0a7808f000605840228525158a1f8489682811ade1844699803d0ce10096001800d01ea04140738125012a192460886a30052016401680f300fa21ac5fb8b9111fa01fc012402d801a000c3248c110d4600a402c822b1552354c19880fb01ea03640b04029801a039c04a819326c5006e0068010802705bc006c0130152003200cc1290051003600986ed119e236c5aa8775003227b400d802d0082283400680130082283450b80eb143a1bb44678b550252024448e8a0b0b56030c014400d802603ac50e800d02c1010600980910a42282c2cb809c805b004c0758a1d142e02444cc8d5525ba1cc48d4401b8026)) (q (ReplayFast.packedGroup 5 0x2485b40038006001c04380ab000600840018081000e021c006808918f6233c5aa80690252001446d877511ae337c1a2806b013e047c2c68135019a1d6400c801b002600d400b8e96803704a406681350ed60fec1748788803301a404f81311daa168c02d40078006008400a800300d6006405680850be2003404483450dda233c3f188d711422e5c4688bd7013e00142c7801b000e00c403780350482164c6a48ee30b86117c08d80bf00e5006e00180208033003404483450dda233c5aa80810262026c29080f6800705b48e8859102da0014001801b0082005e1c38060802b0014290800d0fc20a04118823902ce44b40238d3280270f04032400382e6000a007c16123a1000e001800d0dd623445eb8c1711b61dd446c8885119e2d54461800d0246043c0e0813502960294154813302522a1a001c00f015a165c018800f015a08dc00689d9087629344b48c7b068a166c62388d1119e16745eb8b9100ce000c0e880b4801f00c4017400d801a001400780130172005401386ed11ae337c081802b02620084019868d006d0056006800f00260054043858d001e00340098039010a01a405980750dd6235c66f8981046e02b404e808100de014c1f94015801a01a40588029004e00d48d980748027008c0068005002600ac040801500de17140248159004e0f041f54015801a0014009802b0102008c0348ea30782012401380a1008a0212009c00d00d6003c0348117015a020404e806f0106235c46780c119be2e5c4508b55004204a409587690efa1f640098027006a040c17581011d3a46d402640138046001411b8013002a08ac0198c3102c60a9a00ac00f001a04c404290e31912073410e400f801a003c33a8017003205a2007c017000a008c04e8015001a02b400740198032001200bc00d00d2027c00280dd00d6005c043803f0056020402480270dda17244678b55025206543ac859912550126006800500560204202806f0b8a013c0ad403f801a037400b808700d601a404f8117015a020401f8027006a1bb417588d7119e2e5c5aa8129013a01bc060812b0ed21d643be892b2562109c30292f8807f0034056808101ba005c043806b00d2027c11b809d00de020c46b88cf11422d54060812b02521da43ac87d912564ac408685ff00da02d40988085007e438a00bc0050046003402a80930146012c02481610056020400b802700ae44cc376814d00be233c351821700dd013e0d18064806f02ec35d8916805700741eb807f1a3201c2012c1950055006e01291f8801b164400d8023000a003400ac099006e08c402781e106ee0ca2006c005003600cc00a816d008a) (ReplayFast.packedGroup 4 0x42c88002800300040b54003812a00060048005003a0024002800107ae010a000c005001200740058009015a000c0068005000e2f54000868d00ba02f44e48209159500061eb8001201e01c41988d19015e032a005c009000a00740048005011a0f5c7708caf0fc234640d4922c8013002c00680090102000c01c803d0de2235c4678b9716aa1f8c0108069001a00e401e8621000a0d84003801300de00ec4a184830021002e0048021001204c4040800d0112000c0038c7b119e2d5407b809a8013002c0048003001a230c199802d011d002e00483330006003400288c3005a02f402c83870886368c02040098b22003c004800b002e005446f40178006005c004400b800600240038621002e002c00686ed11b22f4478988cf16aa16740618024802f0014009c099046201f2004c10f00261bb44678b55001224e452f8a87025604a406181968013004c00686ed11b22f4478988cf16aa236c3ba8885002e1a94004800d1b72276a00bc00d00122792009c003000e004c54a8003000e491437688d1172216ac0018007119e2d5446b8cdf151e24f40c480250139004e0018fed000f00340028521000e1a34609805d00c601f41908d84801304cc0a281c1026a052c1544007813a304c0a0801f018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443930 : (runProg 6 (evenMask 217) (s2443930,get4 s2443930 0) p2443930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  intro h32 h44 h46 h48 h52 h53 h58 h59 h64 h91 h96 h105 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2443930 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,Z4045,Z880,Z880⟩,(R u1 Z1644 1),Z2548⟩,⟨⟨(R u7 Z285 7),Z3760,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z4151,Z1048,Z1048⟩,Z1798,Z2770⟩,⟨⟨Z487,Z3885,Z487,Z487⟩,Z1280,(R u71 Z2000 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),(R Z3969 u53 53),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1477 u89 89) u125 125),(R u46 Z2280 46),Z3372⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z924 u27 27),Z4079,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1701,Z2594⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3789,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4167,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1841,(R Z2805 u120 120)⟩,⟨⟨(R Z551 u44 44),Z3911,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1353 91),(R u121 (R u105 Z2093 105) 121),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3987,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),(R u48 (R u46 Z2341 46) 48),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,(R Z4109 u120 120),Z963,Z963⟩,Z1733,(R Z2645 u123 123)⟩,⟨⟨(R Z391 u41 41),Z3833,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u7 Z1127 7),Z1895,Z2849⟩,⟨⟨Z586,(R Z3931 u120 120),Z586,Z586⟩,(R u32 Z1392 32),Z2158,Z3246⟩,⟨⟨(R u48 (R u32 Z758 32) 48),(R Z4007 u120 120),(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1534,(R u48 Z2392 48),Z3462⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3710,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1000,(R Z4127 u53 53),Z1000,Z1000⟩,Z1763,(R Z2699 u120 120)⟩,⟨⟨Z442,Z3867,Z442,Z442⟩,Z1170,(R u70 Z1947 70),(R u57 Z2923 57)⟩,⟨⟨(R Z631 u69 69),Z3947,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,(R Z2221 u123 123),Z3321⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4026,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1584 u96 96),(R Z2431 u112 112),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z4051,Z889,Z889⟩,(R u1 Z1656 1),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z296 7),Z3764,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4155,Z1057,Z1057⟩,(R (R Z1820 u44 44) u52 52),(R Z2778 u53 53)⟩,⟨⟨(R u91 Z503 91),Z3897,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1292 u58 58),Z2005,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z688 7),Z3973,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1482 32),(R u105 Z2320 105),Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3619,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z4084,Z931,Z931⟩,Z1710,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3817,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1097 70),Z1849,Z2813⟩,⟨⟨Z556,Z3917,Z556,Z556⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u121 (R u105 Z2102 105) 121),Z3211⟩,⟨⟨(R u71 Z727 71),Z3993,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,(R u46 Z2346 46),Z3425⟩⟩,⟨⟨⟨Z161,Z3654,Z161,Z161⟩,⟨(R Z975 u52 52),Z4113,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1743,Z2677⟩,⟨⟨(R u65 Z405 65),Z3840,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),Z1905,(R Z2855 u120 120)⟩,⟨⟨(R Z601 u5 5),Z3935,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1399 u27 27),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4011,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1543 32),Z2396,Z3483⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3716,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4131,Z1004,Z1004⟩,Z1773,Z2742⟩,⟨⟨Z457,Z3872,Z457,Z457⟩,(R u32 Z1178 32),(R u7 Z1965 7),Z3052⟩,⟨⟨(R u6 Z638 6),Z3955,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1440,Z2257,Z3327⟩,⟨⟨Z850,Z4030,Z850,Z850⟩,(R u32 Z1593 32),(R u48 (R u46 Z2439 46) 48),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4056,Z897,Z897⟩,(R u105 (R u65 Z1675 65) 105),Z2580⟩,⟨⟨(R u71 Z302 71),Z3776,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),(R Z4159 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1827,Z2787⟩,⟨⟨(R u91 Z516 91),Z3901,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1306,Z2023,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z697 7),Z3977,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,(R u48 (R u46 Z2332 46) 48),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3629,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z939 91),Z4088,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1720,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3825,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1103 70),(R (R Z1875 u5 5) u53 53),Z2824⟩,⟨⟨Z567,Z3921,Z567,Z567⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u121 (R u105 Z2109 105) 121),Z3231⟩,⟨⟨Z735,Z3997,Z735,Z735⟩,Z1517,(R u48 Z2383 48),Z3434⟩⟩,⟨⟨⟨Z187,Z3661,Z187,Z187⟩,⟨Z980,(R Z4118 u53 53),Z980,Z980⟩,Z1748,Z2687⟩,⟨⟨Z424,Z3859,Z424,Z424⟩,(R u71 Z1148 71),(R u6 Z1921 6),Z2863⟩,⟨⟨Z612,Z3939,Z612,Z612⟩,(R u91 Z1409 91),(R (R Z2195 u44 44) u59 59),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u1 Z800 1),Z4015,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1560 u27 27),Z2419,Z3491⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3722,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1029 u5 5) u53 53),(R Z4136 u120 120),(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1778,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z466,Z3876,Z466,Z466⟩,(R u57 Z1223 57),(R u7 Z1977 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3959,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1451,Z2264,Z3335⟩,⟨⟨Z860,Z4036,Z860,Z860⟩,(R u32 Z1601 32),(R u57 Z2490 57),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3611,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z4060,Z905,Z905⟩,Z1693,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z310 71),Z3783,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),(R Z4163 u120 120),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1835,(R Z2800 u120 120)⟩,⟨⟨Z529,Z3905,Z529,Z529⟩,(R (R Z1317 u89 89) u122 122),Z2038,(R u46 Z3178 46)⟩,⟨⟨(R u7 Z704 7),Z3981,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1492 32),(R u46 Z2336 46),Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3639,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z4104,Z952,Z952⟩,Z1725,Z2639⟩,⟨⟨(R u1 Z373 1),Z3829,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),Z1884,Z2844⟩,⟨⟨Z577,Z3927,Z577,Z577⟩,(R u32 Z1388 32),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3235 u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4003,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1529 u96 96),(R u48 Z2387 48),Z3441⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3690,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z992,Z4122,Z992,Z992⟩,Z1754,(R Z2694 u120 120)⟩,⟨⟨Z433,Z3863,Z433,Z433⟩,(R u71 Z1155 71),(R u70 Z1935 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z622,Z3943,Z622,Z622⟩,Z1416,(R u105 Z2200 105),Z3317⟩,⟨⟨Z814,Z4021,Z814,Z814⟩,Z1575,Z2425,Z3501⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3746,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z4147,Z1039,Z1039⟩,Z1789,Z2765⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,(R u57 Z1235 57),(R u71 Z1993 71),Z3097⟩,⟨⟨(R u70 Z661 70),Z3965,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,(R Z2271 u112 112),Z3351⟩,⟨⟨Z873,Z4041,Z873,Z873⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2503 57),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z4046,Z882,Z882⟩,(R u1 Z1647 1),Z2551⟩,⟨⟨(R u7 Z286 7),Z3761,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4152,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,Z2771⟩,⟨⟨(R Z495 u27 27),Z3886,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1283,(R u71 Z2002 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),(R Z3970 u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1479 u89 89) u125 125),(R Z2302 u41 41),Z3373⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R u91 Z926 91),Z4080,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1704,Z2606⟩,⟨⟨Z315,Z3791,Z315,Z315⟩,(R u70 Z1091 70),Z1846,Z2806⟩,⟨⟨(R Z552 u44 44),Z3912,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1354 91),(R u121 (R u105 Z2096 105) 121),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3988,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,(R u48 (R u46 Z2342 46) 48),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z4110,Z972,Z972⟩,Z1736,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3835,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),(R Z1900 u69 69),Z2850⟩,⟨⟨Z590,(R Z3932 u120 120),Z590,Z590⟩,(R u32 Z1393 32),(R (R Z2169 u110 110) u122 122),Z3247⟩,⟨⟨Z766,(R Z4008 u120 120),Z766,Z766⟩,(R u32 Z1536 32),Z2393,Z3467⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3712,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1001,(R Z4128 u120 120),Z1001,Z1001⟩,Z1768,Z2729⟩,⟨⟨Z443,Z3868,Z443,Z443⟩,(R u32 Z1172 32),(R u70 Z1950 70),(R u57 Z2925 57)⟩,⟨⟨(R Z632 u69 69),Z3948,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1429,Z2251,Z3323⟩,⟨⟨Z845,(R Z4027 u53 53),Z845,Z845⟩,(R u32 Z1589 32),(R Z2432 u112 112),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z4052,Z892,Z892⟩,(R Z1661 u41 41),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z297 7),Z3769,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4156,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1823 u44 44) u52 52),Z2784⟩,⟨⟨(R u91 Z506 91),Z3898,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1293 u58 58),Z2011,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z691 7),Z3974,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1483 32),(R (R Z2326 u110 110) u125 125),Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3620,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z933 91),(R Z4085 u53 53),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1715,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3820,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1099 70),Z1850,Z2814⟩,⟨⟨Z557,Z3918,Z557,Z557⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u121 (R u105 Z2104 105) 121),Z3225⟩,⟨⟨(R u71 Z729 71),Z3994,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,(R u46 Z2348 46),Z3427⟩⟩,⟨⟨⟨Z162,Z3656,Z162,Z162⟩,⟨(R Z976 u52 52),Z4114,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1744,Z2681⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3841,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1142 71),(R u6 Z1915 6),(R Z2856 u120 120)⟩,⟨⟨(R Z602 u5 5),Z3936,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1403 91),(R (R Z2192 u41 41) u44 44),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z792,Z4012,Z792,Z792⟩,(R u32 Z1544 32),Z2398,Z3486⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3718,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1006,Z4133,Z1006,Z1006⟩,Z1774,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,(R u32 Z1181 32),(R u7 Z1967 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3956,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1443,Z2258,Z3328⟩,⟨⟨Z854,Z4031,Z854,Z854⟩,(R u32 Z1595 32),(R u48 Z2444 48),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4057,Z898,Z898⟩,(R u65 Z1679 65),Z2583⟩,⟨⟨(R u71 Z303 71),Z3778,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),(R Z4160 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1828,Z2788⟩,⟨⟨(R u91 Z519 91),Z3902,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1307,(R u48 Z2025 48),(R Z3129 u53 53)⟩,⟨⟨(R u7 Z700 7),Z3978,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,(R u48 (R u46 Z2333 46) 48),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3632,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z942 91),Z4089,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1721,Z2626⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3826,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1110,(R (R Z1876 u5 5) u53 53),(R Z2829 u53 53)⟩,⟨⟨Z574,Z3922,Z574,Z574⟩,Z1375,(R u105 Z2112 105),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z739,Z3998,Z739,Z739⟩,Z1525,(R u48 Z2384 48),Z3436⟩⟩,⟨⟨⟨Z188,Z3663,Z188,Z188⟩,⟨Z981,(R Z4119 u120 120),Z981,Z981⟩,Z1749,Z2688⟩,⟨⟨Z425,Z3860,Z425,Z425⟩,(R u71 Z1150 71),(R u46 (R u6 Z1923 6) 46),Z2869⟩,⟨⟨Z616,Z3940,Z616,Z616⟩,(R u91 Z1410 91),(R (R Z2196 u41 41) u59 59),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z802 1),Z4016,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1571 91),Z2420,Z3495⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3724,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z4137,Z1034,Z1034⟩,Z1780,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z468,Z3877,Z468,Z468⟩,(R u57 Z1225 57),(R u7 Z1978 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3960,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1452,Z2265,Z3337⟩,⟨⟨Z863,Z4037,Z863,Z863⟩,(R u32 Z1608 32),(R u57 Z2496 57),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3612,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z4061,Z911,Z911⟩,Z1695,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3784,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),(R Z4164 u120 120),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1837,(R Z2801 u120 120)⟩,⟨⟨Z530,Z3906,Z530,Z530⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2061 u112 112) u120 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3982,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1493 32),(R u46 Z2337 46),Z3410⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,Z4106,Z953,Z953⟩,Z1727,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z376 1),Z3830,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),Z1886,Z2845⟩,⟨⟨Z578,Z3928,Z578,Z578⟩,Z1389,(R u105 Z2145 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u32 Z751 32),Z4004,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1530 u96 96),(R u48 Z2388 48),Z3443⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3696,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z993,Z4123,Z993,Z993⟩,Z1757,(R Z2695 u120 120)⟩,⟨⟨Z434,Z3864,Z434,Z434⟩,(R u71 Z1156 71),(R u70 Z1938 70),(R Z2883 u64 64)⟩,⟨⟨Z625,Z3944,Z625,Z625⟩,Z1417,(R u105 Z2209 105),Z3318⟩,⟨⟨(R u65 Z821 65),Z4022,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2427,Z3505⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3756,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,(R Z4148 u53 53),Z1041,Z1041⟩,Z1794,Z2766⟩,⟨⟨Z474,Z3882,Z474,Z474⟩,Z1269,(R u71 Z1994 71),Z3098⟩,⟨⟨(R u70 Z664 70),Z3966,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,(R Z2272 u112 112),Z3352⟩,⟨⟨Z875,Z4042,Z875,Z875⟩,(R (R u32 Z1612 32) u64 64),(R Z2511 u53 53),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z884,Z4047,Z884,Z884⟩,(R u1 Z1650 1),Z2560⟩,⟨⟨(R u7 Z287 7),Z3762,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),(R Z4153 u53 53),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1803,(R Z2776 u53 53)⟩,⟨⟨(R Z498 u27 27),Z3895,(R Z498 u27 27),(R Z498 u27 27)⟩,Z1286,(R u71 Z2003 71),(R Z3103 u123 123)⟩,⟨⟨(R Z682 u110 110),(R Z3971 u120 120),(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2313 105),Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3617,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z4081,Z928,Z928⟩,Z1705,Z2607⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3792,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1093 70),Z1847,Z2811⟩,⟨⟨(R Z553 u44 44),Z3915,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1356 91),(R u121 (R u105 Z2098 105) 121),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3991,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,(R u48 (R u46 Z2343 46) 48),Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3652,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z973 u52 52),Z4111,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1741,Z2675⟩,⟨⟨(R u65 Z399 65),Z3837,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),(R Z1901 u69 69),(R Z2853 u120 120)⟩,⟨⟨Z596,Z3933,Z596,Z596⟩,(R u32 Z1394 32),Z2170,Z3257⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4009,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1537 32),Z2394,Z3477⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3713,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z4129,Z1002,Z1002⟩,Z1769,Z2730⟩,⟨⟨Z450,Z3870,Z450,Z450⟩,(R u32 Z1174 32),(R Z1952 u110 110),(R u57 Z2927 57)⟩,⟨⟨Z633,Z3951,Z633,Z633⟩,Z1431,Z2252,Z3324⟩,⟨⟨Z847,(R Z4028 u120 120),Z847,Z847⟩,(R u32 Z1590 32),(R Z2433 u112 112),Z3514⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3593,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z4053,Z894,Z894⟩,(R u65 Z1670 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3773,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4157,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1824 u44 44) u52 52),Z2785⟩,⟨⟨(R u91 Z510 91),Z3899,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1294 u58 58),(R u48 Z2016 48),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z694 7),Z3975,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1484 32),(R u48 (R u46 Z2330 46) 48),Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3623,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z935 91),(R Z4086 u120 120),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1716,(R Z2617 u52 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3823,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1100 70),Z1851,Z2815⟩,⟨⟨Z560,Z3919,Z560,Z560⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u121 (R u105 Z2106 105) 121),Z3226⟩,⟨⟨(R u71 Z730 71),Z3995,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,(R u46 Z2354 46),Z3432⟩⟩,⟨⟨⟨Z163,Z3658,Z163,Z163⟩,⟨(R Z977 u52 52),Z4116,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1745,Z2682⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3854,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1144 71),(R u6 Z1918 6),(R Z2857 u120 120)⟩,⟨⟨Z609,Z3937,Z609,Z609⟩,(R u91 Z1404 91),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4013,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,Z2399,Z3488⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3719,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4134,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1775,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z460,Z3874,Z460,Z460⟩,Z1186,(R u7 Z1968 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3957,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1449,Z2259,Z3331⟩,⟨⟨Z856,Z4032,Z856,Z856⟩,(R u32 Z1598 32),(R u48 (R u46 Z2450 46) 48),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3609,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R Z4058 u53 53),Z899,Z899⟩,(R u105 (R u65 Z1681 65) 105),Z2586⟩,⟨⟨(R u71 Z308 71),Z3780,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),(R Z4161 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1833,Z2796⟩,⟨⟨Z522,Z3903,Z522,Z522⟩,Z1309,(R u48 Z2028 48),Z3158⟩,⟨⟨(R u7 Z701 7),Z3979,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,(R u46 Z2334 46),Z3388⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z947,Z4102,Z947,Z947⟩,Z1722,Z2627⟩,⟨⟨Z368,Z3827,Z368,Z368⟩,(R u7 Z1113 7),Z1880,(R Z2832 u53 53)⟩,⟨⟨Z575,Z3925,Z575,Z575⟩,(R u32 Z1386 32),Z2117,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u32 Z745 32),Z4001,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1526,(R u48 Z2385 48),Z3437⟩⟩,⟨⟨⟨Z189,Z3670,Z189,Z189⟩,⟨Z986,Z4120,Z986,Z986⟩,Z1751,Z2689⟩,⟨⟨Z428,Z3861,Z428,Z428⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2875⟩,⟨⟨Z618,Z3941,Z618,Z618⟩,(R u91 Z1411 91),(R u105 Z2197 105),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z806 1),Z4018,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1572 91),Z2422,Z3498⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3735,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z4138,Z1035,Z1035⟩,Z1784,Z2753⟩,⟨⟨Z469,Z3879,Z469,Z469⟩,(R u57 Z1226 57),(R u71 Z1988 71),Z3095⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3961,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1453,Z2269,Z3339⟩,⟨⟨Z866,Z4038,Z866,Z866⟩,(R (R u32 Z1609 32) u64 64),(R u57 Z2497 57),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z919 u27 27),Z4062,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1696,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3786,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1079,Z4165,Z1079,Z1079⟩,Z1839,(R Z2802 u120 120)⟩,⟨⟨Z538,Z3907,Z538,Z538⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2062 u112 112) u120 120),Z3199⟩,⟨⟨Z709,Z3983,Z709,Z709⟩,(R u32 Z1494 32),(R u46 Z2339 46),Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z957,Z4107,Z957,Z957⟩,Z1730,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3831,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),Z1890,Z2846⟩,⟨⟨Z579,(R Z3929 u53 53),Z579,Z579⟩,Z1390,(R u105 Z2147 105),(R Z3237 u59 59)⟩,⟨⟨(R u48 Z752 48),(R Z4005 u53 53),(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1531 u96 96),(R u48 Z2389 48),Z3445⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3707,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z4125,Z998,Z998⟩,Z1758,(R Z2696 u120 120)⟩,⟨⟨Z437,Z3865,Z437,Z437⟩,Z1163,(R u70 Z1941 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3945,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R u105 Z2211 105),Z3319⟩,⟨⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1578 91),(R Z2429 u112 112),Z3508⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3758,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,(R Z4149 u120 120),Z1043,Z1043⟩,Z1795,Z2767⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,Z1274,(R u71 Z1997 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3967,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,(R Z2274 u112 112),Z3353⟩,⟨⟨Z876,(R Z4043 u53 53),Z876,Z876⟩,(R (R u32 Z1613 32) u64 64),Z2541,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z4049,Z886,Z886⟩,(R u1 Z1653 1),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z295 7),Z3763,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1054 u69 69),(R Z4154 u120 120),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1812,(R Z2777 u53 53)⟩,⟨⟨(R Z500 u27 27),Z3896,(R Z500 u27 27),(R Z500 u27 27)⟩,(R Z1291 u58 58),(R u71 Z2004 71),(R u57 Z3106 57)⟩,⟨⟨Z686,(R Z3972 u120 120),Z686,Z686⟩,Z1481,(R u105 Z2315 105),Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3618,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z929 91),Z4083,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1707,Z2613⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3816,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1095 70),Z1848,Z2812⟩,⟨⟨Z555,Z3916,Z555,Z555⟩,(R u91 Z1365 91),(R u121 (R u105 Z2100 105) 121),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3992,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1506,(R u48 (R u46 Z2345 46) 48),Z3424⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨(R Z974 u52 52),Z4112,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1742,Z2676⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3839,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1132,(R Z1903 u69 69),(R Z2854 u120 120)⟩,⟨⟨Z599,Z3934,Z599,Z599⟩,Z1395,Z2188,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4010,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1538 32),Z2395,Z3479⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3715,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4130,Z1003,Z1003⟩,Z1772,Z2736⟩,⟨⟨Z453,Z3871,Z453,Z453⟩,Z1176,Z1958,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3952,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1438,Z2253,Z3325⟩,⟨⟨Z849,Z4029,Z849,Z849⟩,(R u32 Z1592 32),(R u48 (R u46 Z2437 46) 48),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z4054,Z896,Z896⟩,(R u65 Z1673 65),Z2579⟩,⟨⟨(R u71 Z301 71),Z3775,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),(R (R Z4158 u53 53) u120 120),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1825 u44 44) u52 52),Z2786⟩,⟨⟨(R u91 Z512 91),Z3900,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1295 u58 58),(R u48 Z2019 48),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z695 7),Z3976,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1485 32),(R u48 (R u46 Z2331 46) 48),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3625,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z4087,Z937,Z937⟩,Z1718,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3824,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1102 70),Z1852,Z2823⟩,⟨⟨Z563,Z3920,Z563,Z563⟩,(R (R u91 Z1373 91) u123 123),(R u121 (R u105 Z2107 105) 121),Z3227⟩,⟨⟨(R u71 Z732 71),Z3996,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2382,Z3433⟩⟩,⟨⟨⟨Z164,Z3660,Z164,Z164⟩,⟨Z979,Z4117,Z979,Z979⟩,Z1746,Z2683⟩,⟨⟨Z421,Z3858,Z421,Z421⟩,(R u71 Z1146 71),(R u46 (R u6 Z1920 6) 46),Z2862⟩,⟨⟨Z610,Z3938,Z610,Z610⟩,(R u91 Z1405 91),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3291⟩,⟨⟨(R u1 Z798 1),Z4014,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1550,Z2401,Z3489⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3721,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4135 u53 53),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1777,(R Z2750 u125 125)⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,(R (R Z1213 u96 96) u120 120),(R u7 Z1976 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3958,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1450,Z2263,Z3333⟩,⟨⟨Z858,Z4034,Z858,Z858⟩,(R u32 Z1599 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,(R Z4059 u120 120),Z902,Z902⟩,(R u105 (R u65 Z1684 65) 105),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z309 71),Z3782,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),(R Z4162 u120 120),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1834,Z2797⟩,⟨⟨Z527,Z3904,Z527,Z527⟩,Z1312,Z2034,(R u46 Z3168 46)⟩,⟨⟨(R u7 Z703 7),Z3980,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,(R u46 Z2335 46),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z4103,Z951,Z951⟩,Z1724,Z2630⟩,⟨⟨(R u1 Z370 1),Z3828,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1881,Z2843⟩,⟨⟨Z576,Z3926,Z576,Z576⟩,(R u32 Z1387 32),(R u46 Z2135 46),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u48 Z746 48),Z4002,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1528 u96 96),(R u48 Z2386 48),Z3439⟩⟩,⟨⟨⟨Z190,Z3689,Z190,Z190⟩,⟨Z987,Z4121,Z987,Z987⟩,Z1752,Z2693⟩,⟨⟨Z431,Z3862,Z431,Z431⟩,(R u71 Z1153 71),(R u46 (R u6 Z1925 6) 46),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z619,Z3942,Z619,Z619⟩,Z1415,(R u105 Z2198 105),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z811 1),Z4020,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1573 91),Z2424,Z3500⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3743,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z4139,Z1037,Z1037⟩,Z1786,Z2764⟩,⟨⟨Z471,Z3880,Z471,Z471⟩,(R u57 Z1234 57),(R u71 Z1991 71),Z3096⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3962,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1456,(R Z2270 u112 112),Z3341⟩,⟨⟨Z868,Z4039,Z868,Z868⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2502 57),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z923 u27 27),Z4078,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1699,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3787,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4166,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1840,(R Z2803 u120 120)⟩,⟨⟨(R Z550 u44 44),Z3908,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2063 u112 112) u120 120),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3984,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1496 32),(R u48 (R u46 Z2340 46) 48),Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z959,(R Z4108 u53 53),Z959,Z959⟩,Z1731,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z382 1),Z3832,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),Z1892,Z2847⟩,⟨⟨Z580,(R Z3930 u53 53),Z580,Z580⟩,Z1391,(R u105 Z2152 105),Z3245⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z4006 u53 53),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1533 u96 96),(R u48 Z2390 48),Z3446⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3708,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z999,Z4126,Z999,Z999⟩,Z1760,(R Z2698 u120 120)⟩,⟨⟨Z440,Z3866,Z440,Z440⟩,(R u32 Z1168 32),(R u70 Z1944 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3946,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1427 u96 96),Z2214,Z3320⟩,⟨⟨(R u65 Z830 65),Z4025,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1579 91),(R Z2430 u112 112),Z3509⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3759,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z4150,Z1045,Z1045⟩,Z1796,Z2768⟩,⟨⟨Z481,Z3884,Z481,Z481⟩,Z1277,(R u71 Z1999 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3968,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1476 u89 89) u125 125),Z2276,Z3359⟩,⟨⟨Z878,(R Z4044 u120 120),Z878,Z878⟩,Z1640,Z2547,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443930 ok2443930)
