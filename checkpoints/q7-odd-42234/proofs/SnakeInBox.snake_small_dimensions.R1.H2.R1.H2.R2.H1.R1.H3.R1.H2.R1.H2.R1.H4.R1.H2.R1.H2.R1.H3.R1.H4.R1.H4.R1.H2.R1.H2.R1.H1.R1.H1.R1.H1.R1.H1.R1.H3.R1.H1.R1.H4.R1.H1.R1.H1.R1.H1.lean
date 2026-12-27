import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249067261) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1187847) (lf 12013854883) (lf 12013854883)) (lf 1564859) (lf 121510733439179)) (node (node (lf 253969) (lf 3244321) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 98966247473176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 112713432342723) (lf 15772442787)) (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 131955623329876) (lf 11879702701) (lf 11879702701)) (lf 129207314784459) (lf 68727060930605)) (node (node (lf 981886983952621714) (lf 3539315) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279021593) (lf 1080978823225868432) (lf 132507057856689))) (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 1106006) (lf 99517145063587) (lf 99517145063587)) (lf 12819341489) (lf 139103053766813)) (node (node (lf 1695919) (lf 3522857) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 116559507521576) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 1612349146651181094)) (node (node (lf 10671562903) (lf 3424599) (lf 10671562903) (lf 10671562903)) (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (lf 14832738507) (lf 1135039063399170220)) (node (node (lf 14832345237) (lf 3506557) (lf 14832345237) (lf 14832345237)) (lf 105016045559987) (lf 981901281160872082) (lf 1859763))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 11342766243) (lf 17046757502) (lf 11342766243) (lf 11342766243)) (lf 4765294659) (lf 52232909938767)) (node (node (lf 1812127763) (lf 3211577) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 126455917625396) (lf 12684992677) (lf 12684992677)) (lf 44535120437257) (lf 132506789404873)) (node (node (lf 10330428900450345582600) (lf 3228003) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538930286613) (lf 16913350780) (lf 33538930286613) (lf 33538930286613)) (lf 7449731147) (lf 132507192058063)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 8117540287063797563540) (lf 2072701))) (node (node (node (lf 368645) (lf 3211543) (lf 368645) (lf 368645)) (node (lf 10920688686960707141640) (lf 14630920282) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15235375299) (lf 193520355377184)) (node (node (lf 46730922074131) (lf 3457347) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 128107668906121) (lf 131407546245291)) (node (node (lf 50031738740763) (lf 3162479) (lf 50031738740763) (lf 50031738740763)) (lf 99517749035156) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 725166411895472272) (lf 14630821978) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021037) (lf 136903762026649) (lf 210015244632158)))) (node (node (node (node (lf 548883) (lf 141304224751857) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 10201653272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564847) (lf 122610245001371)) (node (node (lf 385055) (lf 3522851) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 10201251864) (lf 129204361732267) (lf 129204361732267)) (lf 7822338331541218279556) (lf 55531981545509)) (node (node (lf 7822122132367603810436) (lf 3359055) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686313) (lf 14630469718) (lf 11879686313) (lf 11879686313)) (lf 129207314768067) (lf 13429788193594314162220)) (node (node (lf 4093878299) (lf 3424633) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 5704933443) (lf 132506789224625))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 810740302977712260) (lf 1106020) (lf 810740302977712260) (lf 810740302977712260)) (lf 17248542881) (lf 1135028616763637916)) (node (node (lf 270353) (lf 3309867) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 126455112319016) (lf 7315267629) (lf 7315267629)) (lf 113812943986883) (lf 128108608643239)) (node (node (lf 18143619768341) (lf 3391835) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466531) (lf 1917028) (lf 1466531) (lf 1466531)) (lf 15906513101) (lf 62129856897071)) (node (node (lf 2214846491) (lf 3408255) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 186922681647124) (lf 3080313))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503532199) (lf 11275477032) (lf 15503532199) (lf 15503532199)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 82814444134824463330082835) (lf 3391803) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 1477224663142154248) (lf 128108608430249)) (node (node (lf 119307280507017) (lf 3457381) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608782372) (lf 139654083887216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 100949364644900102929465414) (lf 140203773485287)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 990910679573102740) (lf 208915598770236))) (node (node (node (lf 630829) (lf 3375385) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 15436226662) (lf 97318121824421) (lf 97318121824421)) (lf 46734143692867) (lf 23622975520)) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 13422592072) (lf 16040452267) (lf 16040452267)) (lf 8560262138234951729288) (lf 131407411765419)) (node (node (lf 102815008792731) (lf 3342703) (lf 102815008792731) (lf 102815008792731)) (lf 12819259543) (lf 7583965263) (lf 62129722499121)) (node (node (lf 3422855203) (lf 15436128358) (lf 3422855203) (lf 3422855203)) (lf 16980091061) (lf 136354006204568) (lf 1720444884026638398)))) (node (node (node (node (lf 1335429) (lf 1157564759124410608) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 12080701492) (lf 55528894275619) (lf 55528894275619)) (lf 17114325151) (lf 999920078253867162)) (node (node (lf 1302673) (lf 3211559) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 15704719384) (lf 102816082649251) (lf 102816082649251)) (lf 954875284611965060) (lf 1603336999258325028)) (node (node (lf 47830433718291) (lf 3375445) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855234388183685070992) (lf 16107044950) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436448843) (lf 139104127639757)) (node (node (lf 10805813403) (lf 3539321) (lf 10805813403) (lf 10805813403)) (lf 33539064422427) (lf 5839151123) (lf 9445818464107209818288))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 25841275035683) (lf 1917063) (lf 25841275035683) (lf 25841275035683)) (lf 17248428193) (lf 6376087631)) (node (node (lf 1319057) (lf 3309873) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 138549740404776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 927851487757353094) (lf 131407143526567)) (node (node (lf 31338296188951) (lf 3318163) (lf 31338296188951) (lf 31338296188951)) (node (lf 1482805) (lf 17046683748) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 69826438291503)) (node (node (lf 2080595991) (lf 3539327) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 121510599237843) (lf 25233924152))) (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (node (lf 15503581351) (lf 12483436602) (lf 15503581351) (lf 15503581351)) (lf 97322144410151951708749891) (lf 140202699612319)) (node (node (lf 14161191059) (lf 3277117) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 12482953274) (lf 3154468903) (lf 3154468903)) (lf 110514274869385) (lf 136904835670185)) (node (node (lf 7969714099905612644488) (lf 3424615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608667668) (lf 16040730831) (lf 140203773485231)) (node (node (lf 1318945) (lf 12483338298) (lf 1318945) (lf 1318945)) (lf 11658900734477227884572) (lf 1540282755446358086) (lf 139104127525053))) (node (node (node (lf 1679505) (lf 3490073) (lf 1679505) (lf 1679505)) (node (lf 128104984289417) (lf 16107315312) (lf 128104984289417) (lf 128104984289417)) (lf 55531042021443) (lf 6778806307)) (node (node (lf 83418980840616371454885892) (lf 3342663) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781505959783715651750) (lf 136352864600136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1486230763086635074) (lf 1071986469458493610)) (node (node (lf 120409073885339) (lf 3457393) (lf 120409073885339) (lf 120409073885339)) (lf 12752142502) (lf 101553901283135817486237712) (lf 1657386792661942320)) (node (node (lf 6644097059) (lf 16107217008) (lf 6644097059) (lf 6644097059)) (lf 139100905971869) (lf 12765570287405265141786) (lf 140203773386943)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 13422878792) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 121510733455565)) (node (node (lf 1433735) (lf 3408169) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 139648178307096) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 61029808365639)) (node (node (lf 10256777027746147745798) (lf 3490133) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3557187603) (lf 14630551642) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 1135039063399416012)) (node (node (lf 10805813397) (lf 3391869) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051482) (lf 14295916739) (lf 811059))) (node (node (node (lf 188423) (lf 3326217) (lf 188423) (lf 188423)) (node (lf 10846892702916925472774) (lf 16644104312) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1153025970829394080) (lf 8523604055)) (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 116560312827956) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 1044962122311188646)) (node (node (lf 10330320810210796666888) (lf 3473761) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538661834789) (lf 138553901154406) (lf 33538661834789) (lf 33538661834789)) (lf 6376005711) (lf 140203907735787)) (node (node (lf 6375596055) (lf 1106053) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 121510599237781) (lf 17181909208))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (node (lf 31339370061863) (lf 14228267092) (lf 31339370061863) (lf 31339370061863)) (lf 13624729795) (lf 1144036915530023070)) (node (node (lf 14161240211) (lf 3309887) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 15704997946) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 1117020816129196200)) (node (node (lf 972865490711117960) (lf 3195245) (lf 972865490711117960) (lf 972865490711117960)) (lf 103915996881045) (lf 14966972615) (lf 9372026984762366017710)) (node (node (lf 10625473221738958618640) (lf 14228168788) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16980091067) (lf 1540282755446259734) (lf 139104060407996))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (node (lf 1044931881915957384) (lf 16912621692) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 55531042086981) (lf 15772475619)) (node (node (lf 99516339626131) (lf 3457353) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215841098488869093392) (lf 119860995244116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410416455883) (lf 68727060930661)) (node (node (lf 120409073868947) (lf 3391859) (lf 120409073868947) (lf 120409073868947)) (lf 104465551376534) (lf 132505178579145) (lf 141303419363561)) (node (node (lf 11476967587) (lf 16912523388) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 12765570287405265141786) (lf 1153061708313116862))))) (node (node (node (node (node (lf 286725) (lf 141304358969585) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 1105937) (lf 15235080355) (lf 15235080355)) (lf 12819325103) (lf 121510733439131)) (node (node (lf 385041) (lf 3277089) (lf 385041) (lf 385041)) (node (lf 1342097980676988962) (lf 102264782405656) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 117111478853827) (lf 1053968771877191842)) (node (node (lf 117110136316053) (lf 3244363) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702697) (lf 136353669906516) (lf 11879702697) (lf 11879702697)) (lf 120410416439491) (lf 68726792429645)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 1405154423310975000) (lf 1728595) (lf 141303419347153))) (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 14630469639) (lf 99517413499043) (lf 99517413499043)) (lf 12819341473) (lf 139103053717709)) (node (node (lf 927837191354318982) (lf 3162411) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 11274993704) (lf 7315234859) (lf 7315234859)) (lf 98530627489893313900199942) (lf 1612345298024710182)) (node (node (lf 10671546515) (lf 3473751) (lf 10671546515) (lf 10671546515)) (node (lf 12148170915) (lf 138553095848026) (lf 12148170915) (lf 12148170915)) (lf 15906480331) (lf 1957999)) (node (node (lf 14832607389) (lf 3539325) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 1744981) (lf 1728691))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 10200743953) (lf 127004935774371) (lf 127004935774371)) (lf 5033730115) (lf 69825364451415)) (node (node (lf 3422740499) (lf 3277113) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 15704948788) (lf 15906218149) (lf 15906218149)) (lf 1477224663142154308) (lf 132506789404841)) (node (node (lf 88520954929301) (lf 3375461) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 17047568510) (lf 31339638464533) (lf 31339638464533)) (lf 6375989319) (lf 132507192058031)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 990910679573217428) (lf 25502392428))) (node (node (node (lf 630789) (lf 3227927) (lf 630789) (lf 630789)) (node (lf 10920724715757726105608) (lf 819217) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8338874188302428700867) (lf 23623090208)) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769540) (lf 130307900334283)) (node (node (lf 50031738707987) (lf 3211631) (lf 50031738707987) (lf 50031738707987)) (lf 846776247694688404) (lf 5436465229) (lf 1974385)) (node (node (lf 1335331) (lf 819205) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 136903761928345) (lf 210015244632126)))) (node (node (node (node (lf 548899) (lf 17249050873) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 11274616839) (lf 1351717) (lf 1351717)) (lf 1564831) (lf 120410684874907)) (node (node (lf 647199) (lf 3178789) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 119856968712216) (lf 102815948431523) (lf 102815948431523)) (lf 918844288368394372) (lf 59930162274341)) (node (node (lf 7822230220957683957892) (lf 3178833) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 819286) (lf 132503030833321) (lf 132503030833321)) (lf 981897982156300482) (lf 139104396091627)) (node (node (lf 2214830101) (lf 3449251) (lf 2214830101) (lf 2214830101)) (lf 34638710399027) (lf 5704933395) (lf 9445818464107210014928))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 810742502000967812) (lf 15435874311) (lf 810742502000967812) (lf 810742502000967812)) (lf 12685025441) (lf 1135028616360984732)) (node (node (lf 401425) (lf 3457325) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 15704850472) (lf 4094009381) (lf 4094009381)) (lf 127007083520195) (lf 131407277777095)) (node (node (lf 13745439023113) (lf 3440987) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466515) (lf 16107044964) (lf 1466515) (lf 1466515)) (lf 14832738501) (lf 69826572574799)) (node (node (lf 2214846487) (lf 3441023) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 1531270608053633044) (lf 25233924152))) (node (node (node (lf 79790579942186610048679940) (lf 3244303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745419427) (lf 12080021521) (lf 11745419427) (lf 11745419427)) (lf 5570617411) (lf 69825364418639)) (node (node (lf 10134659219) (lf 3440955) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 139650057355316) (lf 3288719399) (lf 3288719399)) (lf 1477224663142137864) (lf 136905372803273)) (node (node (lf 88520954912905) (lf 3506533) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782356) (lf 138555109113976) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448523) (lf 131407411994831)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 52232641470535) (lf 208915598770236))) (node (node (node (lf 9887797121271134814212) (lf 3408153) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 1916945) (lf 128104447402149) (lf 128104447402149)) (lf 55530236715075) (lf 1859683)) (node (node (lf 46732801187861) (lf 3162439) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 126457259802696) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769480) (lf 129207851638955)) (node (node (lf 120407194837147) (lf 3375473) (lf 120407194837147) (lf 120407194837147)) (lf 12013854871) (lf 5436448841) (lf 1657386792662171728)) (node (node (lf 6644080675) (lf 1916933) (lf 6644080675) (lf 6644080675)) (lf 16980091053) (lf 136354006106264) (lf 141304358887647)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 12482723847) (lf 29140078370853) (lf 29140078370853)) (lf 12819325103) (lf 999920078253801626)) (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 131951596797976) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 13134568224772871192612)) (node (node (lf 47830836387863) (lf 3391829) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 16643981398) (lf 1466419) (lf 1466419)) (lf 5167996997) (lf 139104127639725)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 34638576115739) (lf 6107586627) (lf 9445818464106941382832))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 16107044871) (lf 56627600613411) (lf 56627600613411)) (lf 104466222547104) (lf 8523604059)) (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 139649252048936) (lf 11879686315) (lf 11879686315)) (lf 1035937878814244998) (lf 131407143297191)) (node (node (lf 31337759301641) (lf 3375457) (lf 31337759301641) (lf 31337759301641)) (node (lf 33538930286643) (lf 15705358438) (lf 33538930286643) (lf 33538930286643)) (lf 1695823) (lf 13503521126143398363182)) (node (node (lf 4228112411) (lf 57349) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 121510330785941) (lf 141303956185305))) (node (node (node (lf 6198790635083801870468) (lf 3358995) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 13422362641) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13356277955) (lf 139652943790286)) (node (node (lf 10403111059) (lf 3309885) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 119859250413626) (lf 4228243499) (lf 4228243499)) (lf 114912455614601) (lf 1117024664621465800)) (node (node (lf 972865490711134356) (lf 3457383) (lf 972865490711134356) (lf 972865490711134356)) (lf 103915996995749) (lf 13893198023) (lf 140203773452495)) (node (node (lf 2214846493) (lf 13422362629) (lf 2214846493) (lf 2214846493)) (lf 12685107381) (lf 12617996332616565440534) (lf 140754468831452))) (node (node (node (lf 1286277) (lf 3522841) (lf 1286277) (lf 1286277)) (node (lf 792726454291169416) (lf 16643981329) (lf 792726454291169416) (lf 792726454291169416)) (lf 46734412161093) (lf 6913024067)) (node (node (lf 86321931657363) (lf 3375433) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 138551887888456) (lf 1450033) (lf 1450033)) (lf 1486237360290627659) (lf 1062978719843958954)) (node (node (lf 102815008776339) (lf 3482023) (lf 102815008776339) (lf 102815008776339)) (lf 12752142486) (lf 114912858317001) (lf 1657386792527724592)) (node (node (lf 6644129827) (lf 16643981317) (lf 6644129827) (lf 6644129827)) (lf 9298010295745849426076) (lf 1558297154224275482) (lf 140754603065566)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 14227767303) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 139103053766869)) (node (node (lf 1695879) (lf 3424553) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 98967321215016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 56631493189671)) (node (node (lf 10256777031044682629126) (lf 3539285) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959840803) (lf 126458467762266) (lf 3959840803) (lf 3959840803)) (lf 7315497029) (lf 1135039063399415980)) (node (node (lf 12684894365) (lf 3416479) (lf 12684894365) (lf 12684894365)) (lf 11584834534455803985946) (lf 14295916691) (lf 679987))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 10847144904496058220550) (lf 16912449543) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 140750240481440) (lf 6376054815)) (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 12080300084) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 1071984270166769830)) (node (node (lf 10330428900450345598996) (lf 3490145) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661834773) (lf 139653412798566) (lf 33538661834773) (lf 33538661834773)) (lf 7449747535) (lf 132507192090831)) (node (node (lf 6375858207) (lf 139269) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 119311307415701) (lf 16712007896))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (node (lf 31338833158153) (lf 704529) (lf 31338833158153) (lf 31338833158153)) (lf 14161600707) (lf 139652943691934)) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 131953878499386) (lf 7449600047) (lf 7449600047)) (lf 128107668906181) (lf 1117024664621220008)) (node (node (lf 1269787) (lf 3244397) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 16040714439) (lf 8855513644349823500462)) (node (node (lf 10805829789) (lf 704517) (lf 10805829789) (lf 10805829789)) (lf 103916399665325) (lf 12617996332616565440534) (lf 1153060608667254972))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (node (lf 1044931881915941000) (lf 17046683665) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 97926090784102505085681668) (lf 15504007363)) (node (node (lf 117108525670547) (lf 3490121) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795126800) (lf 14227898452) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129206509478091) (lf 62129722662989)) (node (node (lf 837756402579759250) (lf 3424627) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 941365585509941392) (lf 132507192074417)) (node (node (lf 12013838499) (lf 17046683653) (lf 12013838499) (lf 12013838499)) (lf 1432179320012783646) (lf 122610379350227) (lf 140203706269886))))) (node (node (node (node (node (lf 548869) (lf 17249067257) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 1187975) (lf 12013887651) (lf 12013887651)) (lf 12819325087) (lf 121510733373595)) (node (node (lf 647185) (lf 3293473) (lf 647185) (lf 647185)) (node (lf 1342104577880981547) (lf 109961363914776) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 117111747289283) (lf 59930162520133)) (node (node (lf 117110136348821) (lf 3260747) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849705) (lf 138552693194836) (lf 132503030849705) (lf 132503030849705)) (lf 129206509461699) (lf 68726792429613)) (node (node (lf 2214830107) (lf 3375481) (lf 2214830107) (lf 2214830107)) (lf 1405189058262892568) (lf 5839167571) (lf 141303419314385))) (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 14630838362) (lf 99517413531813) (lf 99517413531813)) (lf 17248542909) (lf 139103053717661)) (node (node (lf 1187857) (lf 3195179) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 119858042454056) (lf 3288703013) (lf 3288703013)) (lf 98531217785703672605851654) (lf 1612349146650951718)) (node (node (lf 711652314142883974) (lf 3490135) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170899) (lf 139652607492186) (lf 12148170899) (lf 12148170899)) (lf 14027432133) (lf 69826572574823)) (node (node (lf 8117414157133615939732) (lf 3359103) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 46734814781461) (lf 15168323762))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 10201735192) (lf 11745435815) (lf 11745435815)) (lf 5570601027) (lf 52232909938719)) (node (node (lf 5570224147) (lf 3309881) (lf 5570224147) (lf 5570224147)) (node (lf 15906349229) (lf 131953475846196) (lf 15906349229) (lf 15906349229)) (lf 12101424440460528091144) (lf 136904835915977)) (node (node (lf 119307280507029) (lf 3391845) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661720085) (lf 136355548954736) (lf 33538661720085) (lf 33538661720085)) (lf 7449731143) (lf 140203907735759)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 972894631594852500) (lf 208915598770236))) (node (node (node (lf 368669) (lf 3277079) (lf 368669) (lf 368669)) (node (lf 10920724719606218145800) (lf 1187940) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1613893) (lf 193520355377184)) (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 13422477384) (lf 11745452199) (lf 11745452199)) (lf 7969930299079227113608) (lf 130307900137643)) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366241058964) (lf 5436465225) (lf 62129856946257)) (node (node (lf 2617548835) (lf 1089636) (lf 2617548835) (lf 2617548835)) (lf 12685058221) (lf 136354006204616) (lf 210015244501054)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050865) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 11275395112) (lf 29139809902627) (lf 29139809902627)) (lf 2089151) (lf 999920078253867210)) (node (node (lf 647215) (lf 3195173) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 10201366552) (lf 129204227498147) (lf 129204227498147)) (lf 954873085387358340) (lf 1603340847750594628)) (node (node (lf 7822230220957885309060) (lf 3211601) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686381) (lf 15435874390) (lf 16174686381) (lf 16174686381)) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 4093911069) (lf 3473785) (lf 4093911069) (lf 4093911069)) (lf 34638710399003) (lf 6107619411) (lf 9445818464107210014896))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 810742502202318980) (lf 15436144742) (lf 810742502202318980) (lf 810742502202318980)) (lf 17248526513) (lf 1826911)) (node (node (lf 663569) (lf 3178801) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 131952670539816) (lf 7315234853) (lf 7315234853)) (lf 127007486189767) (lf 131407277777063)) (node (node (lf 31337759301653) (lf 3490139) (lf 31337759301653) (lf 31337759301653)) (node (lf 12550824099) (lf 16643981412) (lf 12550824099) (lf 12550824099)) (lf 15906480325) (lf 69826572574767)) (node (node (lf 4228128799) (lf 3473791) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 1531270608053633044) (lf 25233924152))) (node (node (node (lf 79791760533807327459983364) (lf 3260687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 12080783412) (lf 127005338427555) (lf 127005338427555)) (lf 6644359235) (lf 69825364418591)) (node (node (lf 10403094675) (lf 3506491) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 109963645616186) (lf 4228259887) (lf 4228259887)) (lf 119310502125765) (lf 136905372803241)) (node (node (lf 119307817394325) (lf 3359079) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363446580124630417428) (lf 139654620758136) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448519) (lf 131407411994799)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 47834326425623) (lf 141304224653533))) (node (node (node (lf 1286289) (lf 3424537) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 1917073) (lf 128104984289447) (lf 128104984289447)) (lf 46734412128323) (lf 6913040483)) (node (node (lf 83417800140907063963435012) (lf 3211591) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 15705112648) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443753096) (lf 1071986469458690250)) (node (node (lf 102814874558611) (lf 3408241) (lf 102814874558611) (lf 102814874558611)) (lf 12819161239) (lf 7583965261) (lf 1657386792662171696)) (node (node (lf 2886000675) (lf 1917061) (lf 2886000675) (lf 2886000675)) (lf 16980091037) (lf 1794139) (lf 141304358887615)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 12483354682) (lf 55528357437477) (lf 55528357437477)) (lf 12819325087) (lf 990912328639266970)) (node (node (lf 1695889) (lf 3309863) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 136349643374616) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 1603340847750348836)) (node (node (lf 47830836371475) (lf 3424597) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959857203) (lf 16912449622) (lf 3959857203) (lf 3959857203)) (lf 7315497035) (lf 139104396091597)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 32439015923739) (lf 6107586579) (lf 9445818463007429755056))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 16107233392) (lf 56628003282983) (lf 56628003282983)) (lf 140750240579760) (lf 6376087583)) (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 102266661453876) (lf 11611234469) (lf 11611234469)) (lf 1035941177416278150) (lf 1071984270166999238)) (node (node (lf 18143619751945) (lf 3408225) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638579237) (lf 131956831289446) (lf 31339638579237) (lf 31339638579237)) (lf 5436465227) (lf 13503584177088541343790)) (node (node (lf 6375596059) (lf 1105925) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 117112149942421) (lf 140754200363224))) (node (node (node (lf 7379382255801213173892) (lf 3391763) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 13422960712) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 122610177917086)) (node (node (lf 14161207443) (lf 3162431) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 12483067962) (lf 7449468971) (lf 7449468971)) (lf 128107668906183) (lf 1117024664621465768)) (node (node (lf 972861642219094152) (lf 3506535) (lf 972861642219094152) (lf 972861642219094152)) (lf 103915996995733) (lf 14966972619) (lf 140203773452463)) (node (node (lf 2214846489) (lf 13422862408) (lf 2214846489) (lf 2214846489)) (lf 12685107373) (lf 1540282755446358038) (lf 140754468831420))) (node (node (node (lf 1417349) (lf 3162395) (lf 1417349) (lf 1417349)) (node (lf 1044931881915957412) (lf 16644186232) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 55530505183301) (lf 6913024035)) (node (node (lf 99516071190675) (lf 3408201) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688745) (lf 139651399532616) (lf 62125695688745) (lf 62125695688745)) (lf 1486237360156401730) (lf 1071985919098699946)) (node (node (lf 120407194820755) (lf 3506545) (lf 120407194820755) (lf 120407194820755)) (lf 11946737814) (lf 132505178595533) (lf 132507192107241)) (node (node (lf 87650737709102135901454371) (lf 16644087928) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 1558297154224209946) (lf 140754603065534)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 14228185172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325167) (lf 121510733455517)) (node (node (lf 1433759) (lf 3457321) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 102265856147496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 61029808136231)) (node (node (lf 87421443301523) (lf 3359063) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840787) (lf 15705260122) (lf 3959840787) (lf 3959840787)) (lf 14027432139) (lf 1080994218401956012)) (node (node (lf 14832378013) (lf 3441021) (lf 14832378013) (lf 14832378013)) (lf 11584825526706189451290) (lf 14698569923) (lf 203416228479026))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 16912539772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 140750106263712) (lf 8523604047)) (node (node (lf 3422724115) (lf 3522869) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 119858847760436) (lf 12685025453) (lf 12685025453)) (lf 40136939708425) (lf 1071983720075411622)) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 29140480991253) (lf 16108044400) (lf 29140480991253) (lf 29140480991253)) (lf 5302214727) (lf 132507192090799)) (node (node (lf 10805829787) (lf 1187845) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 121510330671253) (lf 140754200363224))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 1187926) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235342531) (lf 6376005665)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (lf 128106595131529) (lf 131407546245347)) (node (node (lf 50029859676187) (lf 3309933) (lf 50029859676187) (lf 50029859676187)) (lf 103366241173668) (lf 16040845519) (lf 9372026984762365821102)) (node (node (lf 10805829785) (lf 1089622) (lf 10805829785) (lf 10805829785)) (lf 103916399665309) (lf 136903762026697) (lf 2089087))) (node (node (node (lf 1679533) (lf 3178785) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 17046839422) (lf 1400875) (lf 1400875)) (lf 97926681079912863791333380) (lf 15504007331)) (node (node (lf 117110136283283) (lf 3539273) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914660876304) (lf 126458065109076) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 120410282221763) (lf 62129722662957)) (node (node (lf 981871590655615122) (lf 3473779) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 1080978823360118928) (lf 141303419347177)) (node (node (lf 15235063971) (lf 17046741118) (lf 15235063971) (lf 15235063971)) (lf 11732696719070832476190) (lf 122610379350219) (lf 141304359002361))))) (node (node (node (node (node (lf 286739) (lf 17249067249) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 10200743943) (lf 15235113123) (lf 15235113123)) (lf 17114325179) (lf 122610245066907)) (node (node (lf 385031) (lf 3359011) (lf 385031) (lf 385031)) (node (lf 102816082665643) (lf 116558433779736) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 59930162520101)) (node (node (lf 6641530511650192507012) (lf 3342667) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686383) (lf 139652204838996) (lf 16174686383) (lf 16174686383)) (lf 129207314800843) (lf 13429734148748914294828)) (node (node (lf 1946378261) (lf 3408249) (lf 1946378261) (lf 1946378261)) (lf 1405189058262794264) (lf 6107603027) (lf 141303419314353))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 774711505958748292) (lf 819207) (lf 774711505958748292) (lf 774711505958748292)) (lf 17248542897) (lf 995415378645057692)) (node (node (lf 139273) (lf 3260715) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 11275108392) (lf 4094042157) (lf 4094042157)) (lf 98531217821735768159698950) (lf 131407277777123)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 15435874404) (lf 1532083) (lf 1532083)) (lf 14832771277) (lf 62129856897103)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 186922681647172) (lf 2039929))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 11274616849) (lf 127005338443943) (lf 127005338443943)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 3422773267) (lf 3359035) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 136351522422836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477220814650114056) (lf 136904835915945)) (node (node (lf 119307817394327) (lf 3424613) (lf 119307817394327) (lf 119307817394327)) (node (lf 93089501971846011145191444) (lf 138554572243056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7449862223) (lf 140203907735727)) (node (node (lf 12819095707) (lf 11274616837) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 990909030104334484) (lf 25502392380))) (node (node (node (lf 630813) (lf 3326231) (lf 630813) (lf 630813)) (node (lf 10920724719606218129416) (lf 15435874321) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 42336097181763) (lf 193520355377184)) (node (node (lf 46731190542357) (lf 3227973) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (lf 8560226109437932765320) (lf 131407411962059)) (node (node (lf 10404368998033204142098) (lf 3309935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819259559) (lf 62127843434569) (lf 62129856716849)) (node (node (lf 2885984291) (lf 15435874309) (lf 2885984291) (lf 2885984291)) (lf 12685058205) (lf 119311240331416) (lf 1720444884026638398)))) (node (node (node (node (lf 1204357) (lf 17249018097) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 12080021511) (lf 55528088969251) (lf 55528088969251)) (lf 17114325167) (lf 8191345281055680184474)) (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 126454038577176) (lf 129205167038635) (lf 129205167038635)) (lf 954875284410613892) (lf 1603340847750594596)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 16174686377) (lf 1917014) (lf 16174686377) (lf 16174686377)) (lf 1679437) (lf 132507057873069)) (node (node (lf 4093878293) (lf 3506553) (lf 4093878293) (lf 4093878293)) (lf 33539064487963) (lf 5839151171) (lf 8892402629997261095088))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 1916935) (lf 1368103) (lf 1368103)) (lf 17248526497) (lf 6376087639)) (node (node (lf 1187977) (lf 3211569) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 136350717116456) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 128108608413863)) (node (node (lf 18143619768329) (lf 3539291) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824083) (lf 16912449636) (lf 12550824083) (lf 12550824083)) (lf 15906611405) (lf 69826438291535)) (node (node (lf 6375612447) (lf 3506559) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 186922681532436) (lf 25233924152))) (node (node (node (lf 79791760605864921497911300) (lf 3293455) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503515811) (lf 12482723857) (lf 15503515811) (lf 15503515811)) (lf 6644392003) (lf 140202699612367)) (node (node (lf 12013707411) (lf 3522875) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 116560715481146) (lf 7449485359) (lf 7449485359)) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 720660063086346376) (lf 3408231) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363464594523139899412) (lf 139654889193596) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 140203773485263)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 11658617006051033448476) (lf 52232641372183) (lf 141304224522429))) (node (node (node (lf 1417361) (lf 3473689) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 16107044881) (lf 128104984289445) (lf 128104984289445)) (lf 55530505150531) (lf 6778806339)) (node (node (lf 83418980732527781374738436) (lf 3227975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 131954818023496) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 1071986469458690218)) (node (node (lf 120407060603027) (lf 3441009) (lf 120407060603027) (lf 120407060603027)) (lf 104465551376534) (lf 7583965257) (lf 13577312605488510795824)) (node (node (lf 3422871587) (lf 16107044869) (lf 3422871587) (lf 3422871587)) (lf 139100905971885) (lf 1558297154224275530) (lf 141304358756543)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 13422362631) (lf 55528894308389) (lf 55528894308389)) (lf 17114325179) (lf 999919527894007962)) (node (node (lf 1302663) (lf 3375401) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 138548666662936) (lf 129205167022243) (lf 129205167022243)) (lf 56629748359235) (lf 1892455)) (node (node (lf 10256524826167014998022) (lf 3473749) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187619) (lf 17046683734) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 139104396091565)) (node (node (lf 14832345243) (lf 3375485) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051498) (lf 14698586323) (lf 811091))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 16643981319) (lf 56628003266595) (lf 56628003266595)) (lf 140750240579744) (lf 6376054863)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 109963242962996) (lf 12684992683) (lf 12684992683)) (lf 1035941177349128326) (lf 1071984270166999206)) (node (node (lf 31338296188949) (lf 3440993) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638579221) (lf 136354877866086) (lf 31339638579221) (lf 31339638579221)) (lf 5436465223) (lf 132507192090855)) (node (node (lf 4228112407) (lf 1089543) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 121510599237829) (lf 17181909224))) (node (node (node (lf 7379454313395251101828) (lf 3178773) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 14227767313) (lf 26940786663461) (lf 26940786663461)) (lf 15235326147) (lf 139652943790238)) (node (node (lf 12013756563) (lf 3277119) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (lf 119310502125705) (lf 1080992019110232232)) (node (node (lf 972865490711134344) (lf 3178861) (lf 972865490711134344) (lf 972865490711134344)) (lf 99517816152213) (lf 16040714443) (lf 9372026984762366017742)) (node (node (lf 2214830105) (lf 14227767301) (lf 2214830105) (lf 2214830105)) (lf 12685107357) (lf 1540278906820018198) (lf 140754468700348))) (node (node (node (lf 1679493) (lf 3195163) (lf 1679493) (lf 1679493)) (node (lf 1044928033423917192) (lf 16912449553) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 55531042054213) (lf 13060754226330580041762)) (node (node (lf 117108257235091) (lf 3424585) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672361) (lf 14227783764) (lf 62125695672361) (lf 62125695672361)) (lf 113813212455107) (lf 1941613)) (node (node (lf 120409073901723) (lf 3359091) (lf 120409073901723) (lf 120409073901723)) (lf 12752044182) (lf 132505178595529) (lf 132507192107185)) (node (node (lf 11208532131) (lf 16912449541) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 1558295504352788506) (lf 140754602934462)))) (node (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 704519) (lf 95119098552483) (lf 95119098552483)) (lf 17114325151) (lf 139103053766861)) (node (node (lf 1695903) (lf 3506473) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (lf 56630687883331) (lf 1612349146651181126)) (node (node (lf 10268893331) (lf 3408215) (lf 10268893331) (lf 10268893331)) (node (lf 1482931) (lf 131956025983066) (lf 1482931) (lf 1482931)) (lf 13758980293) (lf 9298240007368015970476)) (node (node (lf 12684861589) (lf 3473789) (lf 12684861589) (lf 12684861589)) (lf 11584834533905444192282) (lf 14698569875) (lf 1859795))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 17046683655) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 8523603999)) (node (node (lf 5570207763) (lf 3178809) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 12080414772) (lf 15906250925) (lf 15906250925)) (lf 44535120453641) (lf 136905372803303)) (node (node (lf 10330428900450345598984) (lf 3195235) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538930286629) (lf 16644915320) (lf 33538930286629) (lf 33538930286629)) (lf 6375989323) (lf 140203907735783)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 990910679573217476) (lf 140754200363224))) (node (node (node (lf 237573) (lf 3162391) (lf 237573) (lf 237573)) (node (lf 10920724719606218145828) (lf 14630469649) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14161633475) (lf 23623090256)) (node (node (lf 29138736029715) (lf 3391811) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 138550948364346) (lf 11879702695) (lf 11879702695)) (lf 128107668971721) (lf 131407546245323)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (lf 103366241173652) (lf 8781650092566125297862) (lf 9372026984762097385646)) (node (node (lf 10805813401) (lf 14630469637) (lf 10805813401) (lf 10805813401)) (lf 139100906021045) (lf 119311307448473) (lf 69826438225983))) (node (node (node (lf 918828892453732484) (lf 3211553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438613270563) (lf 92369177608216) (lf 32438613270563) (lf 32438613270563)) (lf 97926681115943859833552900) (lf 15772442819)) (node (node (lf 99516339658901) (lf 3162443) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 15705210964) (lf 97318524526761) (lf 97318524526761)) (lf 129206375243971) (lf 68727060930637)) (node (node (lf 981886983952629915) (lf 3506547) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279119897) (lf 1080978823360086160) (lf 132507057856721)) (node (node (lf 11476983971) (lf 139271) (lf 11476983971) (lf 11476983971)) (lf 1432213954964602910) (lf 122610379350171) (lf 141304359002353))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x206463289cb188a0c4c18a89cf07b20eda40cc05f137600a401380011366200440687ad13f627bc4c289870c7220c441389a5116a1f943f082db0e56023c424869b1032272c43b834d06a20e2c0b24c6f8f5a308c3f24c6d8ba215143f04c6b80521a6c4e58bef17c531a639587e098cf20c44d287e498cb0fa421b4c63861e10ea630c32706e5317e13189c698b700ac0138c5a98bb131c4e3849d0492279a62dc5850b553166415889c97470f645d14c57890a16fa62ac6c70f6d314e31687e098a31cfc3fa4c4f8c461f4a5ffc7af17f31f1c5f9c98717e3266c4cc48938056009c5f94891880e2daa40ec6330fc91a6e18f837286df2ffc13142d1912e098a11dc30f0879001609881b1021e00144ed89c7045e07440938029004e08ec4f98be906ea0ddc4e58313064e0fd44e7836f06a222d441388f50d360b444f3469b8d3600ac01286c716b2124c25584c713a50dbe4de8023077e0f144fb880b0f721edc3ea87d7087a1b44297830900fe18942f342d180be26ec0148027000600044d98351116620c4463891d072e0b4411c88911126206440e88771096059c5fd808e847708ec117805f000600044d983f505ae08e4448881910ee05941c9838d17e2272c18f836e847708bc02f8003000226cc5fc8c4f0476224440c8be910ee272c18a8164989f2fe43cd87af130a20c44d2894d123a1e645fb831300be26ec00089b317d20de44e58315139e059420b887713f620643f188490e62023a45ec82f11792fe66228bf8989b244c4138c4b930e1eb2624c3eb00fd311e61187ac988b00a40138c438f5e261c4cd88b5069931062d58c3f905a246261ec827187725143484c3990161ee261bc691186b16ac619c94912e6245a618c34d185f2464616c93d117530ae47a8c299336244a613cbab117130963f18c23930a30864d389a4983319b460c4c1f8d9e27bc37c89e2983b1a7c60dcbe11309306601580290d2230265e087ae921326244c5896e914f229c0b3482189361a7a34ec66d0d211a6e4da802309eb0cac1948020868f260c449428190161eda002c281045e04c40d8810f00be26ec0148025000226cc00289f3068e099c44b88991062209c4d288b50d36273c0b2832709ea21dc1bc853310320fd420b884913f6023c16c87e28d372fa460889ca8a930c541a64347845e30341658be91396017c4dd8001136615240478849103221dc0b2831518160d1c1cb86419062231a2a4c5330a9113d619384f506f115264de89b506ee102c20480a2800b04c40148025000a302227ac9bd136a105420980a2800b0b2c4ed81310362043c02f89bb000600044d98005011e21244258819103a21dc44987b102ce08f44c28831123a25dc4d2858d045e18bc2e8869d0d361f844fd840d06f20c4c3ce4005836219040028063906226143d74005859606c4031806100be26ec0028001121224745fd816710ea21ec40a8821115a241417d872709ea1522320c2cb00be000c00089b3047a224440c88770f62059c4c2858d0c8220c448e89270ba2305e29e85ee982b1bdc609c8010fa5304618a8c0f8052009c1a64c0d87ea0dda605c2f303a20efc1e289f7101610f2604c26717ff2ffc44e4c07898e300444f4c058e561f8a601c4c7180320b447d4bff905626343d74bf7894217442a3869e97eb24844c589aa97d7203c3db439590960e464c188ee850306c4168828107220e541178131021e018402f89bb000600044d98beb02ce276c5fb8347106224745fd808f17ea21225fec9d3093a131a5fdc58d0c8212842e843478052009c459834717f32fa44e54bf785a2018400189b3047a22445fac819114a0a0a5f9c5870b552fc60148027068e2fbe3d78bbf977e22d25f6c3e908792fae16880610006229e43d8821114e0a0a5f4c31f06e92f9e4008be587d21f52140c06100be000c0008165050221ec4b288a697c70c541e2834897c3269c4a64bdf8a5601fa5eec4770d212f6e336868e97b30f9403f4bc98a422f225e8c55b17a12f5e3aa855b01452f5614b86f497a71cdc37a4bd185de028a5e7c8030fe52f3629182b900fd2f2e29186149793148c3e94bc78f460ea43084bc588ca118a5e1c7450ffe1fca5e0c945177f266c4c34bbd92e6254a5ddcb910c2d2ee606e85a8976f166c3d24bb5876e073c3084bb382f218425d8c405076d2ebe20b83b6975b26343468bab905625225d4c4770b4d2e9e5cc891c974b105c3fd4ba3864e0eda370c6e10fd61f525d0c6790f492e7e39c87f4973b2064071881700192e6e07185a8973320c44884b9790622e5648e85d097271a84117837896eb003410c8b749723167c2ce8020971f187c03f4b8d87c62dba5c5c32d065e00825c4c6ef0dea0b14291807e970f105c1da4b85864e0ed25c1c7510e9e028a5c0c84916ff01ac41ec8191079204e409800c96fb19fc28486f296f719fc340802096f303ac5bbc00d16eb01ac409899310752dce423899312152dc64a6869e96df1c4c388807e96db141c327860c96d70c841e983b696b31e845ac4b6989522d9e281846296cb00340478817132a21225b1c849011d2d863e18b5f905226725aec79d0f5625dc4d3898496b7115c22a86ec96b3092435c4b5784420d825aac1030b89152625086370ad215225a9c17b001e01fa5a8c02f019a064c0bd809100fd) (ReplayFast.packedGroup 6 0x43c63989fb0f5a103434d89cb0052009c4c38827116a0d34189837298e71eb44c38827116a331463989ca998b1eb44c28831134a330e5dd869a9983127434f4c8f8b2e1e9263ac61b0fb131ce6088cb9139d317612489e70f52261c413894519c130ee42f899310f9302e29c8c8e97fb00ac0128cd6913b0c841e9835c90a30c3c2194825811e20944284769913a23e462e400593b6043c00281310ed22ff44e5837b138e300e01580290f6e330462a88f513ce278c413866d18752ff608789db000a04c43b48cc51062269434d840d13f62eee1fa8cb4918f0f141cc47698052009c3b488c71396202c402880f197227dc4fd89ef139e18e418a83c5199e0d3c4eb88b50bba209c4e9893511f715bc33348c78d360fd440289fb0c7232d44d2886f906224cc33147698f761da44e5837b138e201440786c713f627bc4f389e30c7221ae3928cd317761f823b4c7bb136a00ac012869b17d20c7c1fa82eb0a922014407842513f627bc1ae8cb503ee269412988310d8a23cc66c45498056009463b86c713a6300c4f34005804a009c08789db000a31cc65c89cf0a9205043b489cb1972273c18a8029004e00941a688b3116a22ec4188827105a231c44c88f5123231d4661822f138e0ddc13383f518160e623b4c9db021e001463987b90f6e009409380290d362fa418f876907ea1034204822f106227ec4a68ccd138e098c44f882d11f62ff44f386c519d6274a2a4c029004e21ac4378827105622d444e88f918ba1522676c58d0c5e17ca675c02b004a225c44f8831105a269447d87e50b9e131a639c80b100a32e44fb89fb139e18e467589cb0d362fa41fa822f196a269441888971166250c6394ce799ce1eea675c029062a0f145f188b3116e20c441488c7134a26741cc839d0fc21f141fa827d0e461bdc1b989eb19d31e843774ce7900a27ec01480250d362fa418f83f5084a08bc3f2835d134a09ac41882d1138d33960bc861699c7279c670ccd313c5337e1fa869a99bb244c4cd893499b700ac01385ae99b3274c66bc56f099533561ef87d8994f05e41de48a187d21f5a417c82f1141320e39787e09137262c44d4bbb9842250a4ddcc3517b90016002810f13b626ec4f98bbb07ea329c6414cd3805600a434e4bbb82b6320c1c0837f138e272c4de89b50d362fa4204840d081609044fd8bbb0145334638a8794977726d401187a9130a20c44d287e50c5a190c4f589df0a0e2eea664c7151909327e206869a937700144ed810f13760fd434d89cb19720dcc1bb89cf062633441c687b7193e0dec66289c7106225346644cd18052009c40589f7078a31ac1a74cb796be22da4ddc9db000a043c65b89bb13f620142068cc50d360ddc41889cb129a0dec3db8cc9138d300e664849d18062552667cc9718b532fe5af89149377043c00289db196e049c65f8cc5106225344d289bb13960dec4e38ccd8f6e315436886cd13ce274c4f789e3093a332e3928c078cda1a7a4ddc1b1021e0c7c5f4869b0f7208bc20487b71992271c66589e70d8a274c0d8802b005200943f289bb0b9e301c1304ccb938e08bc014802517fa23ec416889f13760982664c22f04921b444f389d313c61274663c66d0d45331609388f30ed2272c1bd89c7198733043db4769928623cc44b802b0052009418f8be90d361ee411784090f6e33044e3826117fa279c36286bf13a6278c4f784cb0ed21a525fec9b500560094011869704a6006c0fb835d06c20f9c08485dd17f93306015802518aa1b445fe89e6997f00ac014880b101e27dc4f786390fca2694418894313c61be434a4cbd98b6275a65dc66d0e4a1a8265bc025004e0504437882b113a23e44348831134a32dc62e89cb193e21ac41388b5005232e44e7838f069932e62008c6098bf092435b4c5d805600a40128be9045e1edc62f826318ba274a5d7c327175d32de40289fb196b18e43f249bb80be26ec00089b30fca1f8c3258643059e21da659c55b0f2532c63f18caf934a32b64188cab930a1ea2654c7530fe5329e1bf8373063e272a641c027004a320a652c24917d115262a489ca99471f84650cc211265327e0148027004a05041a88c8d10d5327629a84f099370bac0514c99905224da64bc9190f8e20b44d04b999732269264ac4930d3d324e416898f0f59324631e8667191f14ec3f04c5f805200943688c5e991b266c45a4c8b988e1f82644c56f13dd321e4cd8944990b1c5c03f4c838f5a0504640c98f18ff24f44384c258f561c946124c7d890e16fa63dc7ab18f320a44c44875932621d263bc6d10f7531be3f285470fc5311619083b690ef023c0b388491033265443b40058362043c098800513b6074440c83f5081a10044fd89cf0c7231144f98c6f13ee1f944d28831112e22cc4798911128631cc63ac02b0052009462d87b913ae177413189d3138e131c24e8c5513cd31ce20089cf101e27bc014802517c6272c5f48c5f005209244f389e318e31be45ed4c6f8052009c63789cb062a0d3463388b298df202c3db802307d20c7c5f4835d087a07dc13582bb044d311631c8c6e903300a4013881913e61a6c1b9837713960c4c1938329139e31144fb83c5069a31ae45b8829133a1f1a622c9bd136a202c21b843b0f6e0fac16f826d06221afc12948199032311463089ce988b31ac4fb481982b6)) (q (ReplayFast.packedGroup 6 0x24ea723c01d02f2361a722c4e514a9390e39c87fa9c832fcc3e54e3f8f4614245be83b30c2d38f637c868c9c731be453248299c5620a453a8dbb900a34ea414cdbb14f238ac3d489891052267405980b1081a38e271dc3c50f8d38e66db84329c6f043c2ea4e3580e201b43144e33882e1fd2718cceb126538be37b8e2d0f21209e41389990f8538b639c8a6c9b7736ec04a80910c361952715c0950122196a709c0b50166384a714c7ab1c4f1be46a74e2597c2265a711c76b1c43269470fc9a712d538763af86ec9c370efc2194e198206056270bc0b3016210ec21e83f5077e1f9470ac1190f8d384e3ca87930dee1c8c708c7c31c1f04643f04e0d9a9e1eaa63dcc7b1339382e3928df29c1310045284e078cc61f1c702cbf11269380e19487a497ab1a045ea4e018dee1f526d0c4931b4137ee06e8dfa905725c441589390cbd37fe39187f49bfb03f41b14dfb88ca17126fccdc90f4937de10b8bda9beb1c2c05a80b31be21c8c3ca880914ea37ce65787e09be302d405987930f9a1e3a6f7c0b50166202435f87929bdb1c943f04deb812601bc00f867f0dea1e946f4c3270531379e19482989bcb1bdc3464395872a023a6f1cddd1bc332643d44ddf81d20d326eec56f0cbd376e4d58dd9931625426ebc70b0ec134f669e87ae9bab19e43764dd38e1629b26e8c07100da18aa6e7c18b0cc537364008d3a9b9712742b785d11063247441889330cbd372600d801d0d05371e48f899b12f1340e68189129b8b161424e84770ba22e9c2d34dc3816a02bc04a8a0500e2270425b848f09cd37066d58a6c9b7f055c5224dbb9b7602540488d3b0cb536f605880af02ad36ee04a809100e201b432d88010c55326664c89889b730fd43f24db7877e1f1a416c82d1232365a677ccef1b2d36d610b869c90df21bc48e4db38ffa1ee26d8c3810f5d36be67589849b5b31346cb4c938baa324c4924dab816a02cc39c870b0f2136a6087869a9b4f1c8c3c74da5877e0d226d1c5850b4d3686391869e9b3f167c0bd4d9d8c3618326cdc62d0e461fca6ccc3bf0fb1365e2c285a89b2b07543334d939a0e1a3a6c8c0b3015e34926c7cbc10d1d363612786bc9b17093c35c4d8980e201b42dc86269b0f143430b4d858ffe1f4a6c1c6830f49360631c87e099af11dc66b4b5f96be251a6bfc3bf1afb0c7c1ae4d7b8ade1daa6bcc56f0ee535de05980af04f535d624e86a29ae702cc057824904e535c61ec8a509adf11d43464d6d88d612542634d6b8b1e204a6b4c4650b8d359e37b87d89acb16242c58b769ac71ff43e94817932a205a5c0cb81011d358624e856f16e31dac4b589a716e1357e2c28a5c9a7702cc0588d3a9abb03941a54d5b845e1a826acc31514a1355e36486b49aab18b43084d53907601aa6a2c62d0c6635126a8c4010865353e5b089889a9b178c52e8a451a9716146a4c0e90b51351e23b868c9a8b18345304d438632204a40ac46509cd204e40a88129a8312742e84d3f8f5203a469ec98f187e16a269dc40d087534e6074834a9a6f139c52a4d3588ee1a34699cc330b4d34c60478733109e24c44b34d2f932623fa696c4550a3e123a695c1f706c134a62cb8610989f20346938c490e2a313a693c7d70faa18946644d25849209e2624c3ed1891348e3a18d21849a1ada68fc52b091d347668c87170e2a2e3c03f8d1b87da1f5a68cc7d30faa0fac5c74d1786f634560248140971f18845c74d138e8a15dc3c94d11881a1fda687c3e906bd343625686b49a171c8c3f04c85833a14bc6424d09861e10d2683cbc10f5134161fa83729a07209c49a86629a03275c62d8cff9226209c67ec9870f5133ee31c8cf9995e1f9267bcc790f5123e64b988f899eb12bc35e8723196133861128cd9863e0d82639c4530b7d26ce11786bc929318bc33148b59852261a435c22f0d6d1da633c86b4800327cc0008c728a9308bc1ba400193e60004087802b0052009c01285491016203c4fb89ef1972273c18a83c5069e22d445c8827105623d44a48cf519b1152600289c3100a203c4fd89ef13b618e467087ba898b1f0c08ccc21132d00064e589f3000a270c08789bd136a008c26287b30002201440789fb13de18e434d8be910d61524214805702ad00063b48005000226cc08c838510be264c45f4cf58d8a338a262c4c513b51da64f9876918e532f6418894d0d4531ce00289c313b600ac01287b70f72178c65e89d31226245c413882b11ea252463984ca997b178465e4c898e722f3a3b4c9f313b61da44e580051386043c4058805101e27dc4fd89ef0c72338431c802b005200943dd886b13a615bc2658cb911ea273c41388b517c521ae36289e310d6279a639cc73191133ce31c8cb519e32fd42e84ce7931624823b4c9db19ce1ee400289c3021e17844eb876919b533be5d385d099d7269c48e4ce793b600144e1810f100a203c4fd89ef0c72339c670c5e10bc6275c4e98c5b173315bc48a8c990cbd1da648b882b0ed1131600289c3005600945cc89fb100627bc3dd85e10bc6275c4e98c5b0ade244c41388f5126a13142e7865e973300144e1810f19be1eec2f089d718b62e6465a4ccf845e2fa2666cbe1128531ce35f8ce298bb07440ab4005821e00144f98c7307020dfc4e389cb18ba2fa2662c08f07f6235e426896511ad31ce4ed800513e6) (ReplayFast.packedGroup 6 0x1f343dc44899b7612224d2c477098630ac2d349158dfa1a3a244ca5d172223dc2d8861b14b237045368a710b0a024c4e0809500e229f43af86391c261f343d98e171356269469b898b134e11945ad8489122a248449985af0bc6175433181291489385e5c88a691b8229c43928d8114b9384e5c88a691b8229c453e87250b6223dc52e86390c3629645f687e1149a26ac4d2898b134e24544998d4d1d9229526ebc6030f4937463fe87f29b8323dc4048dc10b6223dc30d8a5914ca202452e8b9114d229f46eb86390d96371452a48f791ee29c453c8a5d1052374470987b314da322470b8a7c9c2729e47168a7d101e18e47094e9990061ed26e8c8f714e220a452e8b911d323742756c80f0f293a6653c8a6514d219b47618a55093a3a64756869e9d871b2c7404ead92a2262c4d58d8114fa38b67168bce9d331c8c5e78a7d101e385e31c8e1691ef2e44534882911ee1c9476d8e989c7308bc35148f794ba2e445348a7911ee299433686f91c7239142328b618d1a251e5b089469c732e44534866d0d3e253c4cd89991c71391605a80af092612747224e3d8cda38f271cce3914f13aae6dd8a7c91ef29e46e88a5d172229a441485e10bba291452a856f093a3aac3cb88f71d321a7c4a7899b133238e247bc0b3015e1ecc71c899d131623dc4a884c90d4601241178ec29c7338e43e14eab972229a46e885dd14aa297424e856f0bc229144148ecb1d5a3aac34f87251db7201453e4ecd863e0d7a756c49d1d323ab2765c94d12a6269c4b9893311e6248c26485d7025e19a2416c0e9105a268274cc7230e4a1fcc53e4df5864e0de25c8ca6d10523b6c7658a6d0b623b6c74c87a3138228145c8861b00e216742478a5d14b216147668a7d0c7237d45388d370fca0fd476ec24f06e134de05a80af135626944c589a7124224cc2e88ddd092634da74cc5b11db63b34536867910521e9427a85090c2e3a6471f87cd0f6d3b6e53686790b6220a403680710c56165c3d284f50cf201bc03885090c2e3a641d98e3f17a61c8276cc98b122a169a76bc6f908ee1f0c65f85a69dab262c48a4ed387661e92766ca650d7e29c47668a790df201bc03887210d8a295453686790b62024c03689c1140a15bc315859717161c8c768c76b1d9f209c4b64ecd8d8a295453286bf14da29742d888290c3629642c284770b4e244c4cd89351d923b2e3fe8e929d9329c453e8ec78c723772762cc330d193b0e13c8a489d831f0c5af868e9d7f262c4a34ebd97221e92436c98b10d93a5e74b8ebd09e93aa675489ac9d7b116430b4ebb900a1ee275cc80f0f713ade3cd85a89d6b1be46658e250f853ace4c588f69d6306343314eaf81fa0d7a5c5c7a50dda1bbc2848b8a9d5b1a7c755c66d14c93aa65de869e9d4f201c3f94ea58e923a8e20687fa9d431bac1de4e9f8e4a3a765348e9b8cf229b274cc09100da3a5227ac9c1140a13d274bc09100da0c9c74ac32b02f53a4e3a487f29d2319b437c8d469d1f0c9c3d24e358dee1c8c3774df188ee16ba425c0d3076d16c64148a611c6a16c453a8df114e2212c746ce4d14f9212e319884b1c1629a2425c69714ba16343198de3140202946f987a90e5a1cac4c38989130a266c4c589a7125224dc4d5891d0cc61f940d6808f1096260c47785d10bde11242524e8b842e0d32744c49d1d0f174434f8e85977a248a740c0b5015e281404a84eb09da120c25b406380c625326f8ce811be13a0e61187e09d03203471a4df18b6229d471a8a611be2370453e4df18c6621246f94dd7816a02cc04980951be2375c3ca4e7f816602c41fa843a8b6339fc2d887b8909302d405988489cff202c71a4e7d9996376c3f24e7b8df2353a73cc1511489379e05a80b30dee379c3c74e778f5639d61df8bf89ce720345384e718c66378a737c97312e139b624e8e6b8ade130a734c3210f49399e2328e658f5222d42d34e63864a1e92616c6331be5246648c8c2d0695398624e8c069cb71c9424e8e5999e21f825f6c0b301622fb2729c01b003e16826f7c84b011d353e6a787a89bd712742eb4c1d983a1ea26e9cbf30f51362628984f091ff264c47f84f08b63298405880af00da01c431386291b12396c0a785b09277023c426896510ca045a424c7231ba516c62d8884914ea177452a8a5d0b1a18bc6dd893b1bd6202405a80b314d212742e88925127a26bc6f78dd39ba61e426f7cd0b14f937ae6f78de78e6e29b249dca7d0c5e1634049806f13822814538856f0cbe24dc49a893b1316266c49e8921125226bc2e885ef0fc21274277872314da29a433c8deb0f4a1bd45c5cb8b1bcd21264248e5314f921265228a5d1cb2262c49b89ab109139664c487a8909332d431987e105b6163450080a50cc6197c0ea8c0b011e21244ca89011cb2261c4c2899b134e24a448e85ef0ba2144472fc44909e1396e0878e5314fa396c3198a01014a049c52e858d0baa247c48e89251336269c49e8929126626bc2f986630cbe32d43f081850352302c16d8e5d811e21344b2888303b1396e7298a7d0c66043c5228a5d0b1a175448e8925134e24f44c289af1cb229d405980b1196a0fd4405843a9cb302cc0588cb51caa0fd452683e90865395e18f87a49cab0dfc3d64e5390523932728c9370cd1393e1c08d91149139364008d109c971ea453a4e49927a))) (q (q (ReplayFast.packedGroup 6 0x21c27c0c5070abd3dfe31f8f149efb32843334e419c821eb27bdc19d0c4d3de602881589eef311c6c04f758dca185245bc98b116d3dce0c884369ee3259c3994f6f83920eda7b6c58d15ed32163ea8c850fad3dae386870f00fd3da637b876c9ecf2dbc3ea4f65851e0ed2423c847011d3d8e2b086669ec31324265844108fd3d7e1e687c69ebb18fc3f24f5b81ca0f341a54f3185e63cc2421c06b1262210a7acc6431eaf16342e84f558f2e1a327a9ccf712dd3d462b78e231b0125c63b9866712e225cc49c4f4f838610ea7a6cbf1123d3c7678e876a9e9719b457d4817902e00327a4c2f9107b01ac41e88ae99d333a41da4f4780d611ec41f88e79306239a7a2c3bf07693d0e1df80dd069523964ca88e49e830f643ea4f3f8da21eda79ec0d10f491ef636885e30f793cee3688f249e73124c2ec4f37819a064c0854f3583f208aa799c051029d3cc60e884329e5f08040ff83b49e5b38843b64f2b80a2178c0ab4f298dee2662793c1190f8926664cd89990f893c962f187ba9e470ad41da48d78e921fea1fec7270e52023c46b83fc96e715c45b9808e9e430a5c1da495386420ed2425c32f1095251639287a90cda261c4c6899b12e625144b889530d1e1db4350820b05e63c7e11782729e2306f40c881e092a31194490c56109c924763b6820b05e609ca438caf7064e32e44388b0314b228741b88245123a2c1c1248afd045e043c49089511dc62c024a8c3271972043c1b8822f04922bf44388b0314b22874122891d160e2bdc4908afb1976253c4cd899912a21eda70fc3bf0f89254657d832706e209b421a83bf07b22c1437c87c49243203c7888b0113561c9431c898b124225442ea87970d41253670f894c9d7b09b421d491d900a2472438c87115ed2dee2828462923b1fd43fb855d039a028a438c871160e0c9c1b882451972043c3d48987130a266c4d38999123a2dec0e281cd175e2e8c3fb83bf160a201c3e28b0117071be457d4b7b943a29640518b7b0ff62e0c57f4b7b8c5a193c2ea89898b1a2be2438c32706e2092457e822f1972043c3d4898d130a25cc4d38953123a21c4571849d0d461e5c2eb487193b2296450e832719720dc412282411d7a1c8c1248afd0e4a2c0457f830f1e3e2ae43d3810f0d9e2dec54385e906fe263c49e8871130a269c48e8989131624dc4c3899b133218e42ec84931e42074409f8667008e15842754f2194b2276421d8433101a0efc1eb83d5160a1f1403f86f70af21e3a5bdc6cf064e32e41b8824504820c3c78f811f00a22dec13d8b89051e08aa78fc3d316d610cc1da80d3038a06441478b7b01463c7c03f870d0dd93af6193837104922bf4120832706e208bc50e89d90f5237cc4c6864312e62be44a986a10cd63af278fc4fb0a0a01fc01083d702da0eda78ec7c51e372fc44b64f19845e3c5e087837697130ef41da819517111c6e1e984328e331c6403e871a9bf303646fc4f1585f2023c42388ac91d7264c4754f138d1e1a54337847a9e23203c4028b01160e360465a872507ea2bf4787c24906e13c3612783789e1701ec03c871c9e13165c30d87d71a523c1e30682c5032a2f2403f4f05893a3c0678087a89e071eb4780cdaf0bb13bfe4ce89371d621f1a6c5c67d1b153bf6258854d0ab61e3a77dc6250c4601fa77cc6370cce3bde29b85d09deb10941b84ef38f56306c3514ef186c20d740cf81089ddf102c09083729ddb14a42bd4d358cda34d2775c99b0b0e25e64bc879c9dd312ec32f4ee788ee2b9a64dc043193537d620b8df49dcb1d1c20c87f49dc71b343db4ee188ee2bb276fc7471db710743fa4ecb805e00cc2e24ec9959e2b345698ba98b0e2ea2753c41f0fed3a5e29387d29c5b149c3c84c27842e309c6fb4e179472028a709c66d1665371e0ca8614908f264c4234c27984e0d226e0c4550a1936ee59085dd15cd333634f8ccd0d1936ce017819f199134de3ce8dc70ba12e2e01780330b8d23be2d88a79091229944778a710df229e44b0cd4f14e923be53488ef14fa20a4489c73f1d4d23de3608de691df16c453c848914ea299452e80a5137a18e43d489871312266c4c58999126e26ac3e387c30cbe198c6c08cb5031a0abc37c870318160b6c41dc06b0e6620ec440c99312c116c653288f71052122453a85b114ba186c52c8585016a02bc3d48e651102261423284770bd2269c52a84e5123a124c2e886391d1922065348a5d0b62186c52c8585091229d43d48e65130e26244c2847708e2266c4c589a7122624dc48e85a9110218e45c58a7c9103049c50080a50ba2175432f86630a6e06ac0c584a511de260c44081d8971716c4414809300de27045028a6d0cf21d243f987cd0dda18045c548f7891229d447b8cad995a247247bc5b10c36122452e882914ea23dc2f48a590b0a02c40578dcd14fa18e43d485d5130e043c4cd89130b5230ce06e814e972b0c541a44b918b4e30cc34848f794ca296447b8a7d0cda1a5c2c280b5015e02440368a05012a1ea4732898d130a119423b8973134e391452a8953123a139435185d7096e08bc087801d0b3a116430b8e9702f6105c1bc48f78b0a18e43d48e65130a11944d38e45172912266e08a71172229a4532866d091229742d888f70c3629642c28093138202540388db314fa1d7c31c87251d0e39142478a6d16b6) (ReplayFast.packedGroup 6 0x33ac6108e490fca1f841fc83f71fda0c546088fe7154e2a845238a0b15462a942c685d10bde175449385450b4e16a422180b91fdf19c45b24fed9572283c5258abd1576161c2e885a90cc617cc2ea8545031602ec0948b6310b203b27f3c7ad130a30843f283f707f21f844c78e4919d6261c49283151fce289c5318b0b163216342e889270bde151432f844f0a223fae5b18fe9920213c27f3c7ad130e323418a898f1c92085c1a483bf086e3f960e886629fc716342ea4fe1871a17ca7efcfdf0c6618e45844fdf962e18bc5924fdd85121bc27edc54f0ab213aa7ecc29717113f5e4f98a3714e62d1454a86630cbe075c0ea8fd58ada15a45c04fd3820a0f9c1af4fd1870201241334fcf838607827e6c2e905da08227e5c24d0d793f2614b8f6b0ddd3f1e7b586ec9f8b170c2e384830bd53f0e05085551f831bd44da82989f7f1b0435a4fbd8ab215542314fbb812e026c32a4fb98a9e15fa7dbc559096d3ed60e4817a9f6719f433d8fa89f373e6c59e4fb18ade01242644faf8aba1d7c7d6c09d0cb53eae018802f06c1195e34083230f49194e32b809f0ca53ea604d80970cb53e9e3bc877d0dd93e962cc867f0f493e8e0e681249f4319ec35a4f9f86be0d94191822680af02bc02b4f9d82b2137402b4f9b8df22ca27ccc9f514ea01fa0c0c1010b8606942cd81809e6b19fc3408020976f17140d085be94330c945db48299052186450c4ba388aa12145144a1580360c9450a4a419c761f0c37c8abe89ab1adc35e84d50db528f61e286f9144a32dc3e24a398082010c1bb4a358c2a28a4518c07b02f528b602280430d7928a637689b50e41289610b8be29443272452485970b8a2874232866b0d1928762cb85c50b8614ac50cc5fd0c3a26d403f4a1581fa28461b0835f141b0b041134a098356211a502c5dd14071b143dd49b98a12118a4dac6ed05721bd24d3c6ef0dda1e942848205065625624cdc21517b500864f88020931727744c5498393b2260a4c0c9f9130125fe4fa897e92fb27f44be497b93da25ea4bcc9d512f125de4e6897692e727144b9496593d225924acc9e512b125064e48940927f274449f493d93c224f24cac4011745028e4e080a292632704498492d937e24b201fc02d007d00d64db803491b7008c46d499380623cd202bc02d00ad014e016805280ab00b402a404d814e0132025c0a70095013e053804e809b00dc026404b806e012a027c037009d028e4dc80a2803300640514017802e028a00ac0150145008651a8020931728840104983943a00824c0ca3d004125fe51c802092fb2904010497b946200824bcca19004125de508802092e728240104965945a00824acca29004125065068020927f2854010493d944a0082498ca05004124b65018020813302640104097812e0082022c0450041010e0218020807f00fc0104035806a008246dc9b50041026e04d802080830104010406b91b601aa006c8db0019219e46d88669073236c41c408f9262023a442c931110921064b2884090472594411481f92ca207a482c9651209214e4c188529037260c40d488f9306223a431c98310c5216e4c1885a906f260c41b4677932a19da494c99512b124064ca8900914b2654452488d932a223242cc99510b123564c988d49147264c451485f9326217a444c98b1111249e4cd8978909f266c42740c993360322492c99b125123264cd88c8910f269c443484d934e2132422c9a7108923764d3892683eb23740fa48cf91ba233a439c8dd10e5238649e892c91bf24f4492445192e61142158c97305611e764c0879c915725fc3ce488992f61e72443c9770f3921564be879c8cef24fc33b4853928219da228c8e108a1213e46f8450856322ac15841f5911207d2426c88703e9032642a80c8908b214c064408f909e023a420c84d011d01ae422806a907f20fc0354823908201aa006c8230019207e40f800c9037206c00643fd8e4a0ff2760c6f91d8133363368ccc990b02c46424efd808a3bf26fcc0d71bf1391e2cf8e469a3b203468e4ef38cda3bca761c5dd1d8534ae1948d2a9e1b0ca47864d238cfa348a5ebc04517ad0bee05582fa97a719e45e942fd81560bf20ecc0a903b103be01380ee81e3009c07842f981560be210dc02904350876014821c823700e408d41178072045a11cc03b047108f601d823c894700f425144a7807a129a252c03d094911f6015847c88f700ac23d447f805611fa026c0250099012e012804a8ae302b42b8404f804a013a076c02701d93cd615a8f349e83202c7a04bed90162fb2776c0b51dd936ae3ff8daa9b231b1c6c84d1f8066347a2bfc0b50afd12de02284b68963011425844b3808a12ca25ac04509691236019848c80af00fc02b4581816a16022bdc0b50af515f605a857c820f00bc0834109805e0422085c02f02150c46059831080a700fc0294055807e01520f0c0b103c12f460228bd0824b0104092410d805e0432116c0310459094e0218252891f00cc247448b8066122a248c033092108ae018822a844f00c41134229806208a2788c0b11e213cde0178f369b83147c6e04d2d806634b27cbc3271e1d3e5602881569f27141c3064f918a0e1bca7c7c57309c93e3638587d49f17141c3764f8983be10f27c3c55d0a9e1e4a7c2c78d0aa21e527c1c5070cf21d2c37648718802)) (q (ReplayFast.packedGroup 6 0x339c7648da31b2e17cc2f784b908e203ac071902e9dcf3f7c7738b0715f62a844eb8a1b15f22bdc55c87e5042e163418a89ab13523afc6738889124a19b433786710be617bc0b1881b120640942e84ee79fbe3b9c5858b1716122aec3f28587202226a2773c5851fce2c9458c89df1446297c5528abd0fca085c4d589a920163b541bd8a8b0f72178c77385a69fcf16147f389e3144e2afc59883150fca26ac4d489af1daa339c44489251c92169c6cb85d1089a17bc32f85130976038c8154fe78b0a3f9c56589cb141e1f944d589a91daa339c49285a71b2e17442ea85ef08ee11e423880b9204d3f9e3d38fe70fca3fe45594fe7862a16144d589a91daa339c4448925112617442f7853d20293dee7f387f71fbe3dec5678ae1139e284c5278ad5156a2b4c56885871fe630a44928ec90b4e365c2f985ef097211c407580e3205e237c67589af12661f943f08663035a150416d8ff102c940be2e885d5202e06c44938165062e206c43c4ff3959e2b4c2c38a4f1426247c49a89a90ba2175432f86630fca1f8429b81ab05b6209442088f1121e21ec81685f312563b5476485a71fe612e423c87250ae140b60d580c1030a05927f9cacf15a6161c76485a7097211c42524e5f82be058448f89350cbe198c288853503b230ec43e85d31a5e397a7bdcfdf1ef62b2c55c8abf1396283c5258abd1576161c7f98c29124a169c2f985ef08ee11e4238816102c6409c2e888df135e1f943f083f7072615045b189270ce2205a813c53d202e249c18d9006a043240c27850178cda19c480b4ff395722aec2c38a4b141e40827bdc3151fbe3fcc5838afb15422bdc582821715f2163450d8a5713ae3dec6438925124e19b433786710be617bc0b08163102e206c48190250ba2237c4d787e50fc20fdc2a08b62a04b14f480b84f108ea145434a500d8fa61f5c1f68b6e9ef72be42c689d914b23dea7f9c3151fbe3fcc4f18aa7144e298c5988b0b163216348068c29124a249c2d38d970be617bc22380e901c6058428990270ba24094815c53d205311f447188eb102619d4252502791be33ac4d789330fca0fdc7fb50258ba2175429e84bb0cbe24cc61087e520470fdc49d500d8b1a298c5138899123e24d44d485d50cc61f9408781d103560fdc7fb843b06f604bc1bb82f3045e09927f9c3151fbe40342c38ff31566408c61489270b4e19b423b8aa9201e2a7a811caa31416291c2c39021923e24d44d485d50cc61f9408781d103560fdc7fb812708761edc3dc837706e6179c16f86c5203f0ca41294ff39fbe1e9c7fc8ff29ef7247c2e885d50926043c1b987a10f460ca41958a39203a31243eb8f7b086d40765e484630a5a14ac3e950198dee1f4a7fcc587062a406448f89350ba2175432f86630a6e00040d58ff906f630ec2f9892b1daa40544444c3b8356057c0b181d91876045a7fcc0ad0a6e00f410b8587203a19bc33890151222246c46e88bd0be617bc5ca815f02c614447fc50158ce219bc336803d0b4e365c23b80e32029407605682170b0e0c5444488ab0f3a24ac61f88bd0be617bc6cb8b9502be144407483c103b2406e4118882a033161c18a8c29124a249c44985a71b2e17cc2f7866d0cde19c423b847901d603a40718161202e174467589330cbe198c29a890583b213c44828882a02f00f429e9015894a404e00688f09fe7085c2c389dd162e2c5452e8a5b143e404449a89a90fca0fe41fb8ff706f63fca808c3151852249c2d3866d08ee2c34572900f8d8a1eda806cfdf164a2a945918b090b0a40341bd8a8b0f6e1ee42f18ae708ee403c48f89350ba2127458d86bf1bba2c7a807cc290b4d40362c2821714c2278452f8a2313be402c44c891f126a26a42e885d50fca1f8408783f907ee15144128377121e08bc12f826305e610ec21a81d11892199c2878767097e15c2805c31518523234493834d172a19bc33880eb01c60f044098d53201311e42d3500789e2401640d89029fcf1fdc7f35003957a18bc55d500195f218bc57b4fe79ffa3f7c7f34fef8cde3fba7ffcd9716153ff67ef8b4d166227ec51f8a7b15662b8458b8b07164a2b2c10b858d0f520df418a89871cca30a46468925124e11e423885a9069217cc33880bb030e3fe61e08b769fcf3f9c58189f313ea29d45578a3714e62cb45908add16962c4c5638587062a3fe44d589a9135e3b5444489251c9216a433786710be6198c05d818701d2204c0b08ffb90fa07627fcc3150b0e085c3f287e107f20fdc7f9837b1fee24dc49a8ed519ce222449285a90ba219bc33885f3017615145b24ff78b0e197c3318c0b1082220c0ec818503163fd62f985a91daa24aa7f9c7e51fe624dc49a88b71fc324947f08b949fe71f941fb83f9062a197c3318c0b03a22d8c21b8901077e31245ca850f1166237444385ef0cde13c27f3cfe7159e284c5278ad315a2161c3d48c2d130e26144c78c29124a33ac6108e490b5217cc2f785d50fca197c331818b017606c40b2853505b63fc640c8b629fcf3f9c7f68aa715422a6c5518aa5062a16346578a0b138e291c3f283f907ee1ea44c3898f185224944938e490b5217cc2f7866f0ce2197c05d853516c93fb61be8ab9157a161c3d48c2d130e26144c78c29124a33ac6108e490be61f940b083f71fd93f9e3d68987130a263c6148c8d124a) (q (ReplayFast.packedGroup 6 0x42ac2cb861b17162782855c21717de2e52854c6f708ca1a52851cc87209b085c34a504187da31245e4852d0c2a428c2e34f9d8c36165c5c59040936300044d88b05169e165c7ce903f8c722c527cecb2f160a2ac47ce837b20993e765588b05162a085c18a8f9d196a0fd472f87b9152e17745798049207e0d3445c88bb18b231fc1318f19027940fe5828b151cbe2a5c3dc85dd15e601243db8cb507f20fd410b89f714ee28ec06f90a9077e2e5445c8c8d18b223e481f82631ada302c2b79079168e1afc59c50a9886e10d40e882f304ce227c853ce490cc53e765588b05042e0c544d589af113622dc7248b95069a0efc33180dd156229e40e890a7152e17842e28f9d0f7d429e0e88135087a0bcc13349b1871226c453e8dc7160d26c64d890a490ef0b5443b4f078fae1f4c7838610a14b276452c8aff2057403430f8621205526c618a83891362371a784c5551b8126c630d87d7077e29747158d291cfe056c65a89b10731371e30d87d70fa60b142cb8b8b1e12371c0cf807f17921854851c0cd1f69371e16285970c362e2c2e185c70bba14b4245807f08aa371a850c7370d6926c646789b0a13f085c805509d86fa41c618a9070a1370d3484cc7970b4a1a4284bc7970d1d42562b584caa127111c23e509188ee2cb21c6c587062a0dec0748d491222246c46e88bd0be60e341a54ed988ee3b62847c37b186303a46188d48993b17cc2f7815f02c60584596844f0ce2205c006887f120e07643328511193942362c4858b1025422e6ee8a928b2b165440d5089842e19b46fb8c83210f1a445b1851b16fd42164928dfb0f2e17ca841cc87042e19b46fb87250d22146c81890818e1201ac4af44a7809237bc26484cb07221104253507f94ce28ac5c04dfb990e32343488dfb069941f62c98926a0f707643345079846a08cc5b25077908e238a83ac56b0cbd41ce0e88438a0e30f041098348a0df23ac471506d8cbe41ae59e856f15d93ff62c289ab135e3b546738ffd111141a666e85a6972f2e5c4c250679c92197a832c7251947328c6ee50638346189a830ce311bb9417e5fa87e0a0bb249c82dc9a90fc141662ad84b0a0ab2bb44ea8a55205d40de59e8a7113e240ba7f0c00d11e23774252485386fa1f941fb83f90fc21e5c3d68985131e33ac72485d10baa40c401e844d0d3215147f08def041a214a764c92719f9000632983891d92000481b8b2ea0930bd43b8503793ca2786532902f1651000632983891d923f7c00089e116462b245a58b1515622d3c2c68da5042e41624f0c9e114c3277482a49e1a092298481b89e0a09f0fe41fb8b80a06f0c542c68887130a40dc3d48aaea08b1e841b95037862a1634443898520ae36961be87ac94c33f7c81b8da513c32784530904e9b4b36948225059930e26144c78c8d124a33ac6108e490ba217547f087e49b4b415c1be87ad1846369282bc9f514ea40bc59f4da58fca0fd410b8797062a416482d8c8d124a415c81780b1016629d421c837d1b49415e3f289f506fa1eb44c29057131d416e3f283f90fc219bc3368797123e24d42e890310a8a3dc282cc7e5167e0df43d68987130a263c646892520af33ac72485d11fc21752000cfdf0002277458a905594ba40bc58750538252198a000c00120a327845308b23209f40bc58e504381de207c42e483d907a0bea42bc6bf0f6d00062c687a710ae0fd40008ac915622d3c18a82172085413672f8a968003000482450258a2213c2000c3f50b1a0c548129045206e085c1fa87a7000232d242bc85720922b22825c10f06e5412652689cd205e2b0a823c16316ed215e42b8ab1208b2724820ca49205e2aaa42bc3150b1a1e9c10b885720822d3c821ccb5135600044445041862a16348209025924e26a48125041842e1e9c00090258fca40da000c6710cde19b42c689ab13523afc67389250ba217542f985ef007a00040b19005a00a409272fc5e10f71215e18a858d10ae221c4558927126622cc46f88e10baa085c18a858d0be617bc331838d069e04a472f503b90b620fa7f0c1b7206200f41fb87e10a8a210444185f30cc6057c81d4857842e1634336885716721ee43db8a050bc21afc5798a97168e15bc1bd8049207e32347f0503f913224d4133866720730bcc0e8843a90af19c43378217062a16342d19039191a24942f9815f02c60e341a78b95004e0dec3dc80ef0bc2215c5038812a07b15bc264503b871a07641bd8b94a07319bc336858d123e24d44d485d10baa06dc818865f0a6e3dc481bc9fd14fa40bc5a14f71807a0fdc3f09033011e37747b850358d8a1ed2819c03d07ee1f842a28395094940c605680a90ccd40be80686250c4640ae5b78f7b98921f52764cf7b07ea103476450298cda2b5c3a48ad8a04f2c2c3178b18a023298400c8015002e24f27fece490ba23fb432f4ff98baa30ee61d85f29fe711f400688e891ff23fc4714fed889a14dc2d485a701c612ec28b90289fcf2b94773c5e30f713b267ef8ec91dce3ff43f289ab13523b546738c791fda3fe4808858d0ba217547f98aa11fce2c0a7f9c925112616a42f785a70172112428984771fe540465898fe715453fe65968fe7154d3fce01e90269fe30c544934fed954a2c847f3cfed0f593b267ef8acf15c2273c5098ad5156a2b4c56887e51fe6161c4d58c29124a) (ReplayFast.packedGroup 6 0x10dc17987b9028e0ddc597822f213e226412f425d8f5a261c646812713ee29dc51d90cf172a27dc53b87ad130e32348388a3b024e433c87183f707f22614610898f1c922784860863d108e354c41990c507ea263462c8c29062a0efc8418927086a07c4179825d0b4e11cc02650cf8f5a261c646907113c2263c72489851842083486b90cf07f20fdc3ef90c0a107161458a45a5936200042d29082a1cb161458b508394fa27f48668d1916de2d0a2d2c5a5210539fe31c8aa28b4b169473f837d14ea27d48668d1916de2cfa86ec8251bde23c4431811701c612947ccc4770b55169673f83150bda420c86e85a50f5a261c4c68985131e323462c8c211c92303c4f09071069a03a47cc8a63144e438c1fc83f7218218f4423883310fa22b46a981d90cd215ac2b6804d05f6099a860d0c121d5438e18a87ad130e32341a680e901c641c44f08c0f131e39244c28c21131a316446487e30fca18fc31e90df218a211c5b1883310fa22b46a9881903b2059c334839f0ad615b40f6804d05f609727ccc315191a303c3b3900b006e00ec1314767814e02ac13345a5a1c60fd41fc83f714ea27d486e85a521d21f843b3872b1a3a2d123b3d0dd0b4a43a43f08b2d14e628dc4f983150bda211c7cc88b9116622ec5d58c5919d630fc63f8e490ece16142e89015110d1d9e3208a73146e2d8c40c808f12ce2254423887d1bde27cc18a90ed0ece01941e090e50b12162c0b3881b04fe0e72872c8870ce219b411e873305ee097a3b3c847121620cc86890e521c2197c033804d0ae21d9c13350ed81d603a4875c1d90cc543a631c8b12a1cf08f412f50e581d237bc43190d1211e075c2c5811b02753e665398a7513ea27cc18a89e120e22e541a68d53077e03a42878a95086e10d40ef8f99057e3462871d0dd0b4a32d458950e188ee169c3cb8bdca1bf0b3c16c825e8b4b2cb45398a3714ea27d44f98315135626a475f88b7213e16941a650dd8bda00a410b820d04262cb43d68987130a263c6468c211c9227845318a27219e435c3ef83f907ee3ffc862c7ad130e30a486250d78f5a261461087e50c7a18fc3f18987191a27844648c29041a00a418a90c321ae16242d390db888e249a86bc81f103621ec6f7816721ad16963cb85a50d261bdc68c50d785aa0e7a43bc2110f5a261c64689e111920c5486190d7068a21da86bc7ad130e30a469e85af211a11e46a950d1908e354c23c85aea19f1eb44c38c8d13c226146108c290fc21f8c31f863d07ee43164238def1aa611b4861881aa01732346438315042e426c80550c38b16038c69e446d8b1211b42d34877873221dc1cb50c190fa211c7ffcc0b0cbd39fe86190cd1cfe18e452e89dd219e346273fd08306f63ffc2448e7f148a1f4c3f287b90bc61bdc86289ab14aa085c75f90d49fff0c548418fff06f6430486b90c521ba250c4a58ceb184230fc72487e507f20fdc868858518b617448188887007a151434c844d0ce22d8c819881708ee038c2d550d78faa1f4c1f58b8f21b227744f2858508ee37142d390db185227c4869c9351bb9430610b90c521813ffe866837b21ae3ffc31c90c794ba27748674fff86f6435c3f089ab135a3afc45b8ce71cde431c3eb83bf1ffe0d3c06e90d3015e02c4522814f021e42ec52e50d38dee43743dc89e51a3a2a3459585e30ed615bc5744fff842e0d0c76a8ffea18f1f844d58ce71daa3afc1bd90d70912431c86e8b0b0b0a316c86950dd8dee433434a868f08ee43645b78e13201e2bb286cc9c51dce2752863c489219a085c86350d78faa1f4c1f58489171e003c0118011002626dc4e287b90bc627544c586390fc226ac7fe8ed5219311dc6d150c3a106430c864863921962974868c9dd21a1432684190d7218a43242448e7f0fae1f941df89ab116e2e52864d08321ae1bdc18a90c90fae0efc5ca8c2711722eac86c900d13d21edc36290d513a943663db868f0d2a384c23b86c515d9432684190d721b21f941fa87d12192161421b843503a20afc3318b8f126a008c4db89bf213d43263f283f5219142ce1e183c12165436e68e885713d1436637b90cd062a26ac4d489af1d7e22dc7248c0f0d1e1e5c818900b136e2dbc51750d78faa0efc5ca88b9116622ec62c8ceb184239243f283f50cc6074421d82f304be08bc1bb810f2176432a86ac4770d29430e10b90c3218b279453290cd2189434e2e8803d1ff9434686690cf96de2c3a864c7d1086a0afc86450cd8c42346a865c7d50fa60fac24490c993ba2e3a863c9e5218b2dbc59450c38fa61224860c7d50fa60fac4f28b8ea06b178c81a50bf8eda1dac17a8fd4a17b1a0414686eea17716142ea50b98b0a2222841c9c9149240ac55549e1862a0f0c075834a936300044d889e121062d3a85bc1c3087142d600c8015008542ce5b1808f16fe259c39986fb0ada1dcc17990730cc9420e81f9082a1630d2c0c38398936726cc1315083960a2ac48418b2ea15f20644528283073a02ec0b350ad8092132a841cb4b0b2e0df43d6898518421f8439187e507ea261c646909d131e39244fb838921560efc1e18b4121062ce433c87a506520cac4c08509136a1bd414c90a585ba10d24f0c9e12149421e37d856d0ed5415e10b866d1bee1cc48434f9d83b219924f0cf9d13c20df482b49e19f3a186c3eb83bf20ae))))) (q (q (q (ReplayFast.packedGroup 6 0x45447ad88b71dfd454618a83c51c7626744cb88b70c822e541a580df02ce0e74150c1e705420a0a095c639093215948a787e1135622dc7598ce70696132409585d8a29f1cac3978aad0d7e2aa28a6c545229717642e880c5022d45163d6898722772fc471d512383e60004891913b228a0dec8a4d12b07ee0fe41fa87c107121ee42f0912f148618e489c5147869e450c0775145a2460dec57b863914ae44ac1fb83f907ea1f041c49138a28702e42c885d4a2832dfc2368b62a27f1be4789513d8d6e1bbc16f830d049e0a6289dc001071207cc891837d06f643a45398a3707ee0fe41fa87c1227338ec4cb89a11842392487e513784260d3a89ac87f16c607642b28666a2473f9c1fa91230152029c0558a571cbe290c52d8639206224dc436889b027e3c64132512387ea17b4894886d1136448c8928039006e00ec09f81d108760bcc1325125878a0c5445b834b1eb62e5410690711c76265c4d08641184239241fb83f9062a0f148925133841a0a0a891c8b7078a0c541a585ed1c762684724912b2246062c331863915ee44c63dc912f8bc22a22891ce3b134239244cb8c210c820fdc1fc846d078a22dc5ca820d062a0d2c8389122a25b176450f4025804e0094002813c825f04bc133512b9436397c5035129933a38ea7f3ce3b1fce2672893c3f707f20c541e2863d224544962369123a15e2d8a7f3c8b718f228947f351218996294a1ffc3f707f20ffa88fc03d00723c0c51b511d972a41c488dc20d16ed44662c880c10ba90ffe3d68987191a41c45bf8b630c7a0ffa0f8c1f10479445e18a90710696208c05d911590f6059a7f3c7ad16590ffe4d5893710fe0ffc5b14f9d97de42721ffcc0b1f3907ce2f6831500020f147f389fb147e29ec5598e3b133a265c4d08ed519ce1904724910906f62c5c2c28da31b2e2e6c444844701d60ffc1cc839703e6206c43c81670c7606a433143ff87fe06ec7f6c1ad0cc50ffe6cb80eb1b46111c5cd8585062a0ffc169839d02ce21e443a8863103621f408b867103b2175c7f6866887ff0ffc46c8885011e444e0ec8ef8a21338ec4ce88b7144a2cc27f3c0011fce4422888c315133a265c45b88890c820e641cb81f3050601941098167221f038c1a7510b878a210443d8e3b062a26744cb88b70c82442c1cc51099c76265c61087e50c7a18fc3f183c5062a19041cb82d50732267445b8ed50bda336c5cd9109148e282c4208b6310f6059c075834f0b52079c81c51099daa1f9431e863f0fc60b5465a88b7062a4422886c0eb069d44265cd85ed143e296c4208b6310f64422885c31513c20d2c0718166a213059c0758fff869e16a410690389737162c5cd4fe780023f9c7ff4855977a2152636c64b18d9441e2a285d0a20b192c6788c829fcf0fdc1fc83c51c7626744cb89a11daa22dc6738c211c923f9c8828a0b138e291c3d3831508da211c5b188bf070e03a46a4834f2072084455351059416271c52383f707f20c545ca89e10696038c6109105042208644d851038e062dda7f3d10306f638ec4d08e49132e30844ce88b71daa3afc1fb83f9062a0f1466d846d1fce290c5038b63151a085c1a780e3220d3f9e4cb8c2113423924236899d19ce22dc76a8ebf062a441410b90e1069e038c7f386390b0a175481880392045441e68b90991111441658586390b0a175432f85d1110e00e47f651039c76268472489971842267467388b71daa0fdc1fc8315078a303c5ca89e120e20d2c10680e3220618e42c285d5206200e44d85103943e296c4d84fff9ffe2abc880cdd31c7543fe141839c9fff0fdc1fc83f50f820e2471d8997134230847248fff06fa0dec51b8a7321d243f633187e10cbe074429d84370876211c15e887d07e6060c0ec4fff9c76268472489971842267463c88b71daa0fdc1fc8315078a2e544f09071181e0d2c10680e30f5a28dc53989b184ba11b631e8ffe84bb211c2368b628003000412e89b0a083186c3e987d70b2e410478350fb9faa197a87cc6790d7943de5628725158126c64d88ac8a1e3211c5b190f1207234f2878c0e701c211b66a9846d102d345e338866f102d26c652689cd20562b0a2d2c6392175097600089b10b4a2ac45a7825d152e43bc68b50ed9a9240e62c4858b102d345e074831506f643b45a590f1069622ec63f88b3184222e462c90f307ea0dec3db90f715e6012468b903904cd43de36286cb162a2ce45a390f58c7237b2878d0ef06f603a418a834d117631fc4598c21117231641df90f121e732d458a50f187ea10d421b82f303a2097c78c813aa1db0dec4fb8a77147639544c3900b165d42ce0ff829884bb2ac412e837d169642cc0938a7714760c5487687b9162a178c31c858515e62cbc10b834f01c643c448f89a90ba2175424c8cb520470fe481150f1990e30a487050b3956209741be8b4b06820efc4fb8a7714760c543dc8b150bc618e42c28af3165e11dc2d58911122e30a46758c21110e39bc49a85d10baa32d43f0866d093206dc1fa83f721650976558825d21df085c597425da1da09745ca50ed917630fc4598c2119d6049c53b8a3b062a2c5431c8585196a17442ea87e1110e0fe41fb844d165e151434c90dc84bb17b4558825d16960efc4fb8a7714762c5431c858521da1f944d4909f165d43b658a858513ee29dc51d83f5086a) (ReplayFast.packedGroup 6 0x2ae45258a0f13962a6c8588a81070a26744d08ebf1c9244243f287e107f20fdc3dc8abf0bba11b4331865f156e2d8c04781d70ad637744b38b7f0e66439e382899aa16304c472f8ab8856304ac15889ab18f23fbe3d48ac6856304ac56380011596292c50789cb15360ac41c087ad130e263c63c8bf11c9244244d1ceff120b1f941fb83f90f8e1f0c32f846d078e14645c042b1958e374c5638a4b141e272c3e387c3078e0f2488487e507f20fdc6f089a283e726744cb88dd0be617bc0b183930a823fbc4444131953604c44d589a9135e3afc76a8bf11c921f1c3e19109077e0f1c1e489048263439c5638a9b03e604c4858899d133e268472489b108da3b545258a0f13960fd41fc83f716c644248958663078e2afc0e88137042a1c1421d85a905e640e413f82b0a163439c5638385a16226c2098d0e703e62b1c52589cb21fa26c44d48bf10f8e1f0c1e383c9070a04c45bf88c0a1fb1f041c483f507f20fdc85889971342308472490fca1cf07cc54d838121ce32bc4d851398a3a15ea873cdd307ee0fe45258a0f13961f1c3e183c7079233dc49b89ab134507ce0f98ac721ce44e44cb8c21136144e654d81f3158e439c3e387c3077e0f1c1e491090fca26ac4d78ebf1daa3924482c9cb1496197c28c8b7f121a198c0e88a0f086e1024205912d0a662afc52089050ae144b652680150032005c4bb50e79496283c54d87c107120fd41fc83f7216226744cf899713423afc76a889b1842392487e846d1bde211c1a3890b2212198c3f0865f03a210dc21d83bf05e644ac55f8069042a1c1487082b10ae209fc39290e6a257198c0eb865f141e292c2368b6313963f545bf8ac520ea2adc892c6cb0f6d442631c8abaa1fb292c5078abb0c7243f2858c3f707f20fd45258a0f13960e243e387c3077e0f1c1e486f7086e10d40e8813116fe2d8c31e8663126630843f08c830e461cac5608ac3158a1afc33c913c83e71eb44c38985131e2fc46108e490f8e1f0c23683c7079207cc4d8ccb51575268e2368847228221f428c907a920b438423b8703041e35942d341f39496283c4e583f907ee2d8c5bf81318e062afa095c001025604c455981f3160e268c8848ab283e738ec4d08e49132e23744ce8ed5164a0c54884858706f622247ef85ef0be6057c0b0844f0cbe14d4482413182560e2400087c103d607cc5238a0b154a18cc8a88e3b07ea0fe41fb899d132e268476a8ce7184239244d88aa121622abc72f8a7f0cc62a8c0988fe2a1632a943198a0b148e0dfc87e49b18c66161c6a490fc83e704ac00081f31fbe454a0f9c1eb06f604ac00081f31362168c8a449b183d60df41bd8001025607cc85883f707f20fd41c487c1146e29cc89c41f387ee0fe41fa83890f8238ec4ce8997134223746108e4903e618cc3f089b114ae286c87e49b18c663b541fc83150b0e22242f785f30a82113c0af89058b4e198c32f8517120907ce5118a5f1fbe43f20f5c12b062a00041e289b1148e271c5058aa50c66454471d83f907ee26744cb89a1116e339c63c88dd184239245ca834b0fc21eb455781eb1542397c53f8663154604a47f141eb8b0e038c44485ef03d607ca4d8c12b000226c48a88e3b132e3084885ccb5161126c645e89b122160fdc1fc8315078a303c5ca90710696083489286331c7626744cb89a119ce23746108e4922563d6c06f86332062198c2888129007a44b2895ce3b134239244cb8c210b4644ac8b0d03108da198c7fdc84703163fea892ca2314be44a472f91251515442e1fb83f907ea0c541e287c10712442c71d899d132e268445b8c7911ba30847248c0f172a41c41a5820d0f5a28dc53991611eb6037c288c63308da197c5b18b7f102e14442c985eea2c329cc51b863321f9442e8a28b2093630c541e289b122a2288c52f8af91c76265c3208c21072e1f8c3f28c6f05aa18fc88551518c66454a08cc1190fc926c64d88e3b22a226728aecafd0e4a2c024d8c315078a38ec4ce8997134222dc46e8c211c92303c5ca89e120e20d2c10680e3136218cc2c387e10bde22242a0844f22b627fe278890700d627fc006515b8a22197a4d8c0e31c76268472489971842267476a83f707f2288c52f89b083e715042278b64825707cc0958ab3160e456c4d1c37d06f645745a648bd917a268c71d515f836203040b3515d9cbe2a628adc12b1566442400051598aca12642645155836e06b409f4bef878a42ac59842d385a60a0a453cbef069504ae0f980010256229c8aa5157802e25028aace7f22a5229e8a788a706fa0dec8589153a2461f92898c01712fd42c631c913121d1229e2f68315078a229c18a83c52161229e71d899d132e22dc3208c21172a41c41a58399072e1f8c3f2820d01760b5431f88a6a1633d7c4ce8997116e19048585151916e289457d4f5b9ebe32dc7ad514f95ee32d4891d13b135140ee81d80ee825b0df48a2412b83e617b400083f907ee448c5509101155e1edc3dc8e5f0bba29fc5518a9f0c7204ac0968f5f03ae04ce85389a0825b282c5238133011e259c5b18639138e0c541e28e3b133a265c4d088b719ce308472487e120ea2dfc096834f04322a9a096c12d026e1764333849d0ade1cca099c639093215948a787e113563acc67384c902661762095c6391416291c18a83c502562104047887b1152)) (q (ReplayFast.packedGroup 6 0xdf472a8987191a3574608898f1c92263462c83850fca459c01b803b04c6085c51351659aba459286bc44d0ba13fde1be90d70f56261c4c78c8d1c92304484e90311fed45a6125837090a739544c78e49206226146758987124a32343f283f90fc20c542c689270ba2214c33786992065459e818916587ee0fe487d5149811e259c4068b2b20ae1cca899c193019a041a871d0b1209d36263f283f707f20c546c4412b8c7204ac589508f98921f62095d03f0c7204ac551438d8ade1dac3b882a905f104ae095837f0f5a261c4c78c7f131a31640438385071a1f8c7ef837f119218b418a861b1a52056c1cf8399077e1f6484780a9014e05041a28766a11f0b54316861b0b2e18346948b8b0c7218f431f8a1f14ba2d8c4528b0f050614245b781e302de262a83dc80d14650e361c2837f0f5a261c6468d5d18222634737863d0c6600043ef838d20f6288c89e880d16fe2c7c8438b18a0f70dfc6ae8c110c36165c5c587df0c7218f450f8a5d227a20345bf8b110a1e15b46248d670ed51dbe01e8037207a285a095c12b010d19de077834c825700047ef8639162a0e34316861b1a52056c095438d815a02a483d8a46825718e45518639143e0df46d28987191a30444c78e4911920e1431c863d0c7e0c541c687e307320e7c1e182d502550ffe4068b10871b18e431e863f07ee44f44208883114a0c544068b1102620f0c5ca82b1a2660e7209ad0dd000e19da043c315000204d404387e50fc20fe41fb82b11562291c5058aa5155e2a842c3880d155a1cac89e89011a7e0ffa158c7e507ee0fe4158837b211e1f941c6876e85630ac45828b0306fa203458087ab130e263c6468e49213a286c52b89d71fef1f941fb83f90fc21cac4208883062a44ac6c4d16107860d2a158c7e507ee0fe43f0831505622d2c5908a3714e620345a2872b227a24041ffc5871fee24dc49a8ed5111224942d385ef088e3622158cda521c6263c7249030810f18cc31f863d13be288c52f8aa516462be45908087070a36941ff82b1131e0fdc7248841110620340ec8b1f1faa19a2876c7e10e4a1f941fc8987130a263c4938ceb21d944ae0ec8fd50ccd447e3f087250fca0fe445988bb19d6221c876ce490ba2199c226856f2065435e88f8a1ea19f124c7cec4c914a5021e31e863f22560fdc04342b186fa36944c38c8d18223e7209ac5ed062a000415881350fca0fe41fb90cf1562291c4e38a0b155e2a841bf8e5501d220344c3898f155a323472489e10696197c1e08fd4a19f1f941fb83f906f61dbc847cb0513ae295c50d8b031caa0e144068987131e2c046468e491aba43ea3b7c37b0fca0fdc1fc87e1062a03a48b1876f169627cc51b880d168a1cac89e8819219e0f041099071211e22cc2c590390c8209fc1ce806502cd433e51b89f306f603a40938fd7126e3b5445b90ed10ef08341a6476f86f603a48b18e552256263c724846c826b17b418a863f0c7a04d45588a47138e282c5578aa106fe39540748987131a30a46468e6f0b5e27841a5834d07822034556876f0fc621dc553476f8c7a18fc1fb87df227a211c7ea8b7f115a146c17c876e826b18f431f85ed062a0dec86b8b0513ae295c50d8b031caa0e144c3898d131e32344648e6f18b239244068b011aba45243f1872d16c63f5440c88a50cd2433c1bd831501be04d40b38399073e0d1414181ed04c5452650d8a570c7a18fc1fb87df108e45226aec315078635728a4ca5713ae354c8438afaa1af0dec0749163229217b41bd80e922c643a4043c0e906f618f431f83151caa44ac4c38087191a435c1a65163815a02a40538669028221b449b51498c7e18f41fb90e9225703a41bd83151caa0e144c3898f1852323463f8c11069a08348788039006e04f2158c00105622ac45238a491392282c5508e7f0fca1f841fc83f70e462034556872b0e4a2aac4238aa910fa19e48958aa31daa339c2c28b9b20461752728c56f0e5a1ea4423898d106623e402584c88563000415887e50fc20fe41fb87231ca22c1452c89d914ae286c581837d101a2c0457f872b0e4a1eac4238afd18f221f433c912a9ca345245398e51206145263f087230fca0fdc1fc90e3169627d453a8a37101a2d143958725167e211c59b887d0cf244ac76a8ce71736408c85d8b12a2570c5446589370cc607640c183c3030a2dbc1ce827d0ddd438e3f283f707f20df41c283ff1b4a261c4c78c8d1c92304486086630cbe28ec0ec880d10fe28cc2b68b7e856318e41588af6a19f0d3410b8afa8563000415890cf015a02a4539907b8cd2394664c8da485630ac483d80ad01523942867c6390bda2c4c4ed8a1f1f3b0df486790e2856341ec7ce82b0a0f731e46d290e89f3b18e458983ff86fa1eb45df89e0856324dc31c82b100c201a45898a1f06fa0ffa1c2c37d1f390ac61fb86390c7a18fc58a89db143e04ae406884702562c42098cfd520f504ae7ea887d20f500060958001159604c455c8a9b05620e144d589a9135e3764724912aa0931cb4824513d87f20fdc5b1512b97e2292c4e587c70f860f1c1e4910922562aec331865f03aa14645bf8a4b141e1edc3dc85dd156e37742b28ac516c61afc55f8ac10cda127411a86a2a257397c54050fd8cc6197c0ec851920350e16095800115960e1415850b19816151426443858262) (ReplayFast.packedGroup 6 0x39244d488c91356339c45b8315162616142e890bb124e11340878dcf10be20648af8fc50782084c1ce834f04fe2e726e7c4b90ade015c2f28c5d0ccd2876043808d195e2abc5818b1314e628dc4f989a90b0a427c596485f90fe23b47f084a487ff167c19587a4811b023431c8b13011a18e442f8aa2811b021c18a83ff1b9e2d2c590808d166e26a450e8fb3924e28863368b2c943b1634589408d800220340468b4516262c844d483150b1a249c3358a9514e629d44fa89f3135e39244d58ce70baa043c510901b1f66177c50e501b935e39244d489250256406a510c7a30b3616645108374a0373bec14f8fc49fc326bc72489ab19ce022c8894fc58cc6197c0d581d90ada406a046cb21155e0004406808d166e0c544d588b706f635748388b450e4a2d145398a3713e626b473789ab19ce26a4589858d0baa249c08886750ce63f1440982f51aa615b43b8408d955e2c8434b808c9faf26bc118ce491bb902365a289ab116e0dec8388a3713e626bc7248ce7113626a418a8b130b1a175449385d1022211347e2808d05ea3f84106823104bd3f1609389af1c923f5a77cc1291df23f826e7ccaf010d217e6c4808687ff021c4d58c7907fe2ac46d28b4a87ff00040438caf155e20345a283ff152a186c2cb89af1c9226b473789ab1bb23afc589885f166e1c946e78fc515e215bc24e877104b21a927e2c5df0b7e11946da8b2c9b9f2a545398a3713e6165c4d588b7062a4224578856f093a26ac45b9071135e39244d68e6f19ce373c7e2866703561762844c5df0b8603747458b2c90bf2d1442f8fb39bba2bc242fca750b2e186c5c585df1f66170c2df8a1d0c1a217c07b84830cfa026c6e04fb39716177c2e18a1d01ee3eca7e2d0fd217d373e4d78e49135622dc18a83c31b9e0d2a1ffc001010e32bc4d78e49135a39bc4d588b7135220345a28aaf0b2e186c5c585ed11920ffc59b87251f890ffe55781270b2e186c5c585ed11920e241ff8fc5968a0dec8388d5d024e29cc51b8a7513e60c548448fc487ff29d42cb861b17160ffc8474fc59f8a42fc37b87d9077e31241cc850f222d423e42f8b3ea113049c0448fd687ff29d42cb861b17161c8c1ff8b3e9f8b0fdc7eb4d89935631e46d2485f8c36165c306885f0a021b7c8474385865209f634087a4825f0df4855904d077e359a095c15f0be5021e04385a300020e2409587e10e460e145578b4b13e627d453a8a3714e620345a28725167e2cdc33c812f10a62c84589858d04fa24ba510c24f12fd28763d285bf06560ca4241897e925f1f941fc83f70fc21cac420888303b2163489e890110b20c5450e911f00d20f04109834f01de00240b1914309e2247c49285f884fb0c540c183c302be2dbc2f986ef125e09f4467839c943b16341fc83f71082220c8958937126a339c49285f30baa058c81148538cf2165c30d885f0f4a0cac19490d7145904be1c487e1000220345a28725166e2cfc53a89f5155e1c8c093885310be2c841bd8b4514e60c54589858d1442287410982f720e222e4459911f18b233ac09785d494430c540eb911f1ab92876589858d024e1f9451b8a730fc22d14395913d0e4a27cc1fb83f91faa2dfc7eb8937126a3acc6738889124a17442f7844d2066144c856485f8cf2165c30d87a50c1a0cac19485091459214e406865307ff19e42cb861b0f4a0cac1948a2d0a121bd44da8615053244cc12884d514390e1609583ff15620e1458a837d14ee28ec3f283f707f21f843d68987130a263c6468ceb1c92362433181d910fa217c8a68846870b0ffc558837d000220444fb8a77147604ac0438e55070a261c4c6898f191a23e47248d5d14423f14591908910a62c52844c7e10fca012483a90e29f8b2ac41be8e55130e32346ae8385190e27dc53b8a3b0fca0fdc1fc87e11f8a29e44fc87231682165c33c87a506560ca451685090c1a18747e34a219442194a7fbc049098d28861ff8ab106fa39544c38c8d1aba321c1c28127025627dc53b8a3b0fca0fdc1fc87e1010e28847e2cb3921122cba510c7231682165c4fc867910521e941958329130214247e291330c290ffe09587e10e461f941fb83f9010e0c54000838907fe291c505880d155a1cac3928aab10822aa44418679144245247fb8aa3154a1ea42c687e507f2261c876892503b206142f951498ca619e42cb861b0f4a0cac194894121af3f0c284865b1ee3072430a4a21800220345568aab0fc21c945548679148e1c8c18a8389024e39544c38985190e33ac5108ff7154a45242c189271546435c7b8514995561f843928aa90cf2291c3d2832b0652250421f8aa31ee3263c724898519d61f943f0872b0e4a0fe42c68f710ba13fde2cb861b0c1a34a43d2850901ae0ca44a04a21901a194c33c85970c361e9419583291282142437686150dea26d455386f722660a64510825109a90ffe095800122923fdc000812b22920ffa83dc2170cda37ea1ffc7e520f60df41fb83f91b4a261c4c2898f191a33ac7248d8920620ffc875c841110643aa1ffc7e10a8a32440ec887d10be452c1ff5149a2ce41ec8a4516b84a21af28a4ce55131e39244c28ceb130e32341be87e50fc20c541ff91490a8a32442ec8129069a085c4068b2aa29339544c78e4920620df472a8987191a35746088c87070a0fdc1fc9148a2cf))) (q (q (ReplayFast.packedGroup 6 0x448c1bd8a3d0fca289c1fb83f9062a0dec7ad912910da22dc01290711332309e71d89a79c0a197a12cc31506f63d6c1e28a3313de29bc58f91511c760fe41fb899d132e268445b88dd184239241a58be320e2037c1068510806f021c000813504b2448c01b4999815a3f5202fc95d0e0d00de40787e100be00f401c8037140e28cc3928a2b1ec2285c50f856f09921764233cceb11e5017e3f287e1101e119c395805f133226744cb89a1116e19047248a5b07ee0fe41e282b1a27a22948758663030b019418a818b030a0ac41a74999878a1f14466c6f91615017e40784670fca1f843958725184e339c45b8ebf0e460fdc1fc805f0bc21ecc5218a91151e210433c88650d6a2166249914a80bf17b446685a3078a266489e885911ca017c0338f5f134239246ee8ae9042e44fa4ccca6320621be44cc893490b317b446683c5062a44f442c85a3134e085c8a349a78f76165c36b8ae91652377433c89351e52269a613c7e10e561f941fb83f9078a24dc4ce8f5f0f8a1d948188e5d0ccd23361fb83f90b460f1418a84b9140a279c533913d11ca2c9c10b86f91c7626744cb8ebf116e1904789868f069e01a40338671215d119e5888a930bc21f941fb83f90b2e0f1418a846700ae2bbc4668ebf116e339c5958217069e03740aa85c5021e11942ea87970d21233653789ef078a24dc4ce8eff226a41d43e28b7f0e0a2caa233ca6f0fca168c18a84b91ec22cd45958c83042e19b489e88e51c76267475f88891bee1a442c7870308f5096609a912306f6021c000880f026a09645198a3d144d096604381350002203c2f687e104b21cac1bd8a3d119a1f9212cc7e10fca0c541bd8f5b078a27bc537825915de012489488b71d662f8c1a590b1041a037c89e88172112119c84a49f98bb21dbe49188f90edd2336894886d116e0094531837b17c6083483883c5062a0d2c1fb83f91eb644f47ea90af20ce233212cca0513f228cc12c49f9947a1c945934259878a0c544f78a6f166a2cac6418c27227a1c0c3828b7e826b021c000813510162ac209ac087000209644058b05101e2d1c09a903f135e39244d489f9152e373c18a8f6116722cbc3369083124d406e2498fe18b0a17424fcc9ab116e0c541bd80e9203521fe2b787250ed504d681f880f168e27dc53b8a3b062a1f943f083f507f20fdc391872b0e4a2d045b18b390cf227e4579887f162a16146ee89371daa339c44490bb0ba2408c226813493f329e44fc86c50d6a1adc25584ad049e09444c08f71a16a0cac09183729ec3178c501492f8ade1dc243fc56f0fc21cac89e887f116e3acc8448473215921fe49b8ddc84b309647f08b230c66021c000880f168e21fc54b85e1125e26ac4d78ce71c923d8402b8af30ade2c542c685d518bb199c0878c5c9ec324bc4d5808704b23f8418a8b23140a2c5459c8f71165d24be04382591fc20004591887f101e2d1c31989f714ee28ec2d187e10e4a2ce458a8a050b1a2bcc497812b1bba39f646e893290ff203c5a3863310fe26ac4d489af1c9239f47eb8af29cfb0c542ee880f168e28148478b39165e160c73e487f86f6203c5a3863313ee29dc51d85a30fca1f841fc83f70e461cac3928b41104a44f459c867911d2281457980490ade41ec84488b918b223e4264887f1ec142261bd8d5d20e22dfa83dd075126e3acc8568475165d3dc62c68e7d8cda22224d9c54d0af921fe249821713650966043800110fe3f8487989ab135226b44d78ebf1bb239bc724880f21122a5c5a38315207e41ec7b890ef1b9e27dc51d85a30972281459c8b2f0cda39f48438cbb124e1a442208259046611ec3b888e30ad223ac409859109453dc681f8f71168d41ee81f85e1168e165c18a907b1b9d42262cb8315168e423c2ee9088a11f0dec83d908995e640fc6ee507b940a2ce483d8b2ea03743bc1a64fe1810e202c0004c9d9ace1db250ecfb50c2921fe043800107f20fdc50e89ab135a26bc75f88b71cde392464e880b101e2d1c7f0903f21de0dec54b85e10b2e0c5443f83c3069e03740c585c50cca11942b78af3140a2ce47f3c69d165d21fe43f82f70eda1bf4597487f86f627dc53b8a3b225621fc5bf9087165d3f863ef8f709f670c541e09136993b00040438a1d135e39244d68e6f135223244d588b71016203c5a3903f14ee28ec1fb83f907ea17b464e8f711f660f0c8778b949f6741c418a8c0f1faa44ac3b8866510fe0bcc0e88433077e0d2c5ca820d215d3dc63928b39140a373e6ee8af2993b29dc51d9071062a303c8b24a1d8712287431c880b162928d622984cf091528762cb87e10e46287430c84890c3a186c4fc807f101e2d1c3928b41167219e43d289b506560ca42848980943b1f843918597101e202c5a3872516822ce433c87a506560ca44c08509146a02367b8860c810f021c891808d155e021c50e837b21d20f1471d899d132e268445b86411c921f941fb83f914e628dc18a916108da198c1a7913d108e083410988a510fa07640c290fe943b3f9c557485f902e44f2046d101010f021c000808d195e2abc5a58a1d06f620348748b451606217c18a8b3713522c4c2c28fb290bf2c0c51b89f3135e39244d48925062a217c5908587193a249a42fc6970bda2c4c58189ab1daa217c5cec0eb1b2d217e54a8b0314e628dc4f98aaf135e) (ReplayFast.packedGroup 6 0x12b47b880429f6726ac4d78bef9daa339c7248d9720a642ea4d8ce050f8525a60f8812f159644244b449a3878e1f124b4cfef130a30845638a4b141e272c3d48987131e31e45f88e491345214e4b4873283e304bc0008ac9101604bc5648acb000207c45f78ac683e304bc5638ac910a62ae454d8acb000207c41c0880d158a1ea44c28ceb184244245258a0f0fca1f841fc83f70e4a1cac6f78863157642ec8a58117001240ca0f8c12f158e2b244298ab9159600043d68987130a30a46758c2103e226c44068ac522120fdc1fc8a4b141e1f84392872b1bde218c55d85852296169c220903283e304bc5638ac910a62ae4565800115922034562910903e13d6e33a82330d4107c654d87ad131e39244c28c21131a31644c38c29190e292c50789cb0fca1f841fc83f70e4a1cac6f78347157e07c4878820f0ce2197c3b2868e83e30bdc37e821504be07c43474853825e2b1c4298acb00022fbe4068bef15893ca622a8ef98a3e122a429c12f158e1ea40978001101a2b145658987130a263c4928c211c923be48848acb1496283c4e683890fca1f841fc83f70e461c943958ac31582214c3318abd1cba2aec2c6812a9df304bc0008a9b157e203456285a31496283c4e58acb2212263c7248985184211b44c38c870fca1f8432f8663227a15b43b281d711ca2dfc10a8f1297df44246f1486b8c2204c689985c6825f000418a803713f628fc53d8ab3025e0f145f78b4d1df20dec54c880f16922cc410b86f90f8a26744cf89a11d7e226c45b8e6f1c9237dc826868f069e2cec232866b0cde19c406e8f29160e11dc23c813101d6038c57a883510361b14026883f20460bdc391886b04c13ca62f08a050b8a2bd48338ddc9df32acc5f78b4d166228f44078b489bf704cc71d4da59c9219925f7c37d17dd04be01b8001169e202c0974d6988ce130a097c037156629ec51f89fb169a0df40978b071b4a261c8058b309a73197c0d78668940f15b428d876a8a23161c2d3412f806e2d3c000880d025d0b5624a8282825f00dc5a78ab3169a0b548338b31025e186c7ef42d5806e2d34559837d16921eac4c38c8d190e26145a785a3147e27ec18a8a0715322cc410b90ab069a0f0c06e8511164a34e46f18af50bbe0b546fd81630cde19c48214d3999d6168c51f89fb0b06221c58b866f0ce232de8a19042940f00dc5598b4d06fa2d243d58987191a263c7248c87130a2d3c51f89fb062a2cc410b834d01ba14445928a07162d04be1be87ab130e323418a8217069a0374643812e940f037c67583150b1a174444385d50cde19c43368ef88a23165c30d812f9ad204ba16ac925191a085c1a680dd041a2c942f98583210908362cb861b0b8504d60db88448263085c8878d16810f1bfc3b54037810e000409a803702622a8471d899d132e26846738c211c92203c5568e7f0fc23774391872515562a7c55486790d8a2a8c80d86b482cf147c30a4131806e021c000880f026a39fc5568e3b132e26846108e490fc237743928a9f140a2aa201bc135010e000401b813122a20f148a9863f0c7a18e48a78e3b132e30843f18a1f14b60c544cb8641072e0b541cc899d116e3ca4047884116c622a443d91110b1640e40b3820d221909fe31c8af684b71b2c3dd418586f634e2098c80f030a18e412d8af714b6287c319863916220c541e28e3b133a22dc79489970c823b5431e83f707f244f46f788190a22038c0758167073a04c413f90391036222422385a682630c5471d83c507f203ac31e83f71082220c4ce88b71e52268472481308a233ca47ff425b878a0c541bd851104b6286c0748e3b0bb732dc1a5451194ae03a48b1425b862a0dec7ad8633078a38ec4ce8997116e19045f1834b20e2176a0c2c51120f638ec4cb8c210fc226847248a071c76268472489971842267445b83f707f206148b08fb2830b38ec4d08e492062265c61087e1062a0f144ce88b71e5219047598ed51d7e0614844806701d60d3c12d820d042e423c849846d2279424e76a88e52072222484985aca11f42c42d49039227942261fb83f9218106163f083151e520fdc1fc8b010e5644f442088a511ca220c8958ddd00ce0614332876515f6085c789507b9c762684724899718421f844ce907b140f281c51987251bba28ac7b08a16a0f70f1418a88b706960fdc1fc91608a230fdc1fc83c5062a0dec7ad8e3b133a265c4d088b70c8223746108e491e522f8c1a590710fc2083407480df14ae286c580872b227a144485750678b2e3f7a754c72f09363aa464142838b1e174201bc087026a000401b880f20ce07cc31c863d0c7e18cc1e2831514b6287c71d899d132e22dc3208c2107320e5c3f1872d011e2104454887b20f6059c0328187050608341a7507b800e02ec7d98282a0cf18e43ef8b111c7626744cf8ebf1cde233431c876b0ade2b945028b0d1bee2c2a811c2f70e021db2794c02700520d3a6e7c0ab0ee1176e106912683e718e45884037826a07cc01b82b193522fc45204259893a176201bc135006e096401e80391446287c71d858d133a339c2ed425983e61f8439587e507ee0fe40438135006e000412c83c51c7626744cb89a1116e19047249031056107ce0008087026a00dc4078a3313de29bc58f91511c760fe41fb899718421f84588858d03e62caa12cc80f04b2)) (q (ReplayFast.packedGroup 6 0x440078ddd0fc227c4391897b1fd71c2c3764e598b1a468c4df89b7002600440078ca30d7e1b1c4f28021128215bc6ee8e59009224dc49a89331d66339c4928c21215a35b42ea85ef196a1f8423a811305b63faa651d1a30f42004c008800f0f6e1ad44048723194600828d8c013002212c405085530ab60c9c7e089ec936700cc016807709d226cc27651af8b0a0c4c4558c3f1a9646ae18f89cca1a716140098011001e371423b89e90b4e1afc61490d30041469623b821717213b2e19389dd1db2003c008801316e226048d287fd23561fd42ae8ecb0eaa028c0e687b7235b1ab41bb4ecb801e00440098b7113021ff48d587f50e46277476c91a523461e8c039807712ca46b4328893d0c4e163476585dd13aa12744f2866d1d0d46b64ee8013001e004476c8b71130246943fe91ab0fea1574051875113d946ae4ee8ed9001e00440098b71130246940e791ab083a028a8d5c7f10f4200447e189eca34f1adc35e86c5096146963fe8dd10fee0bbc8d28753083e028a8d2d1a71ba2468c3d180730026004403b800f12ca469449e86270b1a3b2c2ee89d51a82339c49b8ddd13e246a639c89eca34f1ff43fb8dd105de106c051874f13d9468e3d180130022003c31686390c5e27f449e87fd1ba21fdc17791a508360ebc8d180a2a34b37443fe87f705de1e8c4e0807500e601dc20f80a316a6468e2ab8616a333101c8c8c8050fed2dc64ee8ed900e601dc3e086290f4618ac76585dd0026003c00885e112e62dc48cc89e49dbf0c9c49f4b7193aa27940098011001e1ecc5b886bf00421be44d887a3002601dc316863913fa1fcc3fb87490ea61d548c84b7193ca27540098011001e259424e866d1dbe1b3401086f90ade25344fe89b10c5a1fcc3918b70936326c46ee4edf93ca004c007801112ca19b44ea849d0626250436b8edf13fa18e469b858f0b2218e4336849d137e26dc0118ea9234624dc4ce89ab1dfe198c83a87c30fc21f940ea870505b62e028d1c9bf136e008c6738dd90bb24686351811320f13b7e8d0864f0ca23b7c05151a18f46004c03b8bcf19121fdc3a387452323143405181c70c2d3b664ee87a3002600440078b8b13b23b644c0919113c9467e206919b8c5a1fda8c8c011001e004c18f8977064e27441e285852332466c4a082172322275423b8b910b4e19b448b89e917561afc826919d8df200828c8c3132321466e0098011001e1b3436880211dae27528ccc32713a200440078013063e00b401887b7100a203c4fe8021056225348a489e8a32f2e6c10c821101d6465623c847116ed46460098011001e1b144f289650cda1f1c8c3c887132d3b663d18b8b0022003c009831f12ee0c9c4e8918713fa202c3db87b91db2179c36880369db3202c3e986f70f72461c4fe83270f462e2c4ec8011001e004c4ee86390b0a1e844e0807500e601dc09385e321b246345a991910c223b644f28d35232a25ec4f484b101461d348b551958142004c008800f1a6a25ec4f491938e963f0276cc00f0026004449e84ef0bde24ac76c89e4a3231e8c329865b231f155430a518d805e00b40ee8121029d461e3d18b8b0ffa1f4c726840d0f6e1ee43fa87750aba461c8c48121028e028c8c5c2e308754626017802d06ee053c17681dd0145461e03a8073001e3e8c7e785e706ee10ec36882ed06214616081835ea307175c8c0ce850d4545fe24f84a116c945f61f783f100fd2f7e3ea87d307de0fc45ef517b8b0e35228bcc1710c2945de22984b6a2eb0edc15b83bca2e71dac48487aaa2e319ac3cf91290d1945be643896ca2db3afc45b868f22d31e641a451678a2611ea8b2c671062e22225bac21116e9458e351822f06e20dd420f8124a14319e4850515387961c143e24eb58ce20c5c493494d9d6a1be4767872522c61f842a19153007a1f8c4a681bb0cda1be46e7882511e22d842a184410c72128a8b1c6f90989458645782f8a2a71c9437c8d7b0df23b3a4a6c7250df20b5c1668cbb129a1db28a8c67b229f19f44bd514d8b1e12542eb5149849209da8a3c0df06320d2a5eccfd317b13f063d08fc0a27f005c00c8040a26f191c64150ab86fa42aa89ac7370d6d44ae01780330b9144a623285bea24302b40539120a24f1c2c59f511f8b0e17ca88bc30d0f21444e0748e55177f2efc1a54e598e56126472c51119ba61f12649c5851925443e37c8772a21b1be43b5405f9086017a884c99711ba17ba5cbc7ab0b0a2e5a87fcc3f115543f62c28aa09f3316140748f98a1f711642a984b0a1e73764878cce7211d30be61785aaa1df1f843928b32a1db39bc3b54dcf815a373a875c3f721c71cb43f150d78ece085c531485990c62162860c03d0072175a858c267215f098c16582faa13f01ac4875095862a0f0c886509388f21bec8264d899b121f82158c00112d2203c158508f893a422634f87970ba1421635f87ba856304bc5659109056141ee7ff9071a066354c821c6ff0f8540ce1e487c6a0370ca48b442b1825e2b2c54d81f112d22b141588a41046308c44d0500b926e3bfc83a8d529fff0f1c7b8c7010f890ac655b8f7105621f927f7cce71daa42ec0948d969ee3292c50789cb07ea0fe41fb8f710fc226a44d689af17e239bc72490230f8e0f2487d4f71949a2734391872515862b0433c86c50d6e1ad412782510956) (q (ReplayFast.packedGroup 6 0x1c94395884713d220cc1248c5f00961af43648493207907c639191bf131e39240098011001e0c7c19389d123561f0400080210f42476c4fe81f106d21c944c189e9236e317c6ee86c912f10dae8ea91bf130a3084007801300220c9c4e8831f12ee00040108b7112fe1e844df89b706d60df44e48b5323b627f47ae89c10e4a1cac4f4824918be1af436484931ca227524e0cb5323b627f48df89851842314c4e04b53a3aa27141b5800f002600448c6831f12ee2dc44bf837d13921e8c5c589d9237e26146758723138218b42ae91b32386028a4e0c9c100e601d403b800f0026004419391d5138a46345a98b7112fe46ac3d18e4d0c2227f4616893c86d747544e287a3171627648df898519d646ac1b589fd23ae46cc8ed8e4d081a15748c451dba35620048ecc40d0fe946ce08791b2a3af0dac4fe91ab0c5a39321b5d1d5138a1e8c5c589d9237e261461080130022003c5b8897f064e270403a807300ee46345a98369185a0dac3f04369801e004c008832713a246fc4c28c211eba000401090eb063e25dc4c38c8d190e0da28eac7a3171627648df89851842261c64680130022003c5b8897f063e25dc19389d123560c4c1bf80e91aba0d341a583bf05561f643eb880113fa47547aec3f91eb94756007801300220c9c4e88001004246fc4c28c2121d61bdc4c38c8d190e2dc44bf831f12ee26dc011899922e60da6395836913c9444e1bf9112a07b40f44ea51d38a2e368a8e7c18f1b2d0da64df89b716c6211c0098011001e0da40008021062626fc4db8023239e345c37e86fb110e354c81c80eb04220d328e8c72b0c7a1f828e7c369062626dc0118d17110e1a3c1089038a39b0e9c14c51cb802601dc2aa85fd0a15472640087d4a357004c008800f2356260271ac30305e10da60098011001e2dc44bf831f064e25dc4e883690f62261c5f88e35238f38ec4c051c58c5e377271ac0130022003c5b8897f06d21ec44c28ceb1c6a2004726840d0c5a1fd44ee855d0b22175408781112312271271ac00f002600445b8897f06d2000401087b1130a30844c38c29063e25dc19389d113fa00dc71a89650e4a1f848db8b9b13b138d6007801300222dc44bf8369000200843d8898d1cde0c9c3d08075005a00c4124827704e61b24179830313aa0a642b787731c6a1dc28e0c755014535561e28e4086d7355449e4369938201cc03a8077001e004c008832716e225fc18f897706fe27148c68b5306fa27243d1802f005a00c43d4898519d647040a7810f06d60da44ee82730b221754181862d0c5e18e4051893d13fa185c2ab87faa383263c7248987185247040088013001e2dc44bf831f12ee0dfc4e28001004207448e289830bbe27542b78668a38b003c0098011063e2e6c4bb51c3848a10241bb51c1801e004c0088b7112fe0c7c4bb87a3006600bc2e289d913ba038c8dcc7a9130e30a46cb4001802600440078001237220344c051b98026004400791ab96e225fc3d4898717e21f1c19389d1078a46aa8d4c2950ddd440e5f887c31dbf30a449386850b4d37a61a6868b0b5d1dde0eb866883d718e44c54001802600440078b7112fe0c7c4bb800113021ea44c38bf11c763b7a000c0110026003c18f81eb13061ddc4fe8b7112fe46dc3d48985131e308472487e50cc60fd40e8843b086e0c3c1ec800113a11dde20691a883d707ac4fe8de9081a1fd43fb87470e8a1ddc7a780a29bd307ac4fe85a31bd201cc03b87d32372103472687f50e8e189c32880a29bd337a44f281eb13fa00440078013063e25dc5b8897f00ea01cc4c0910306fa27241878327081a0fcc21a5103802600440078b7112fe0c4c4df89b7005a008c01887af130e26346438c8d177a0d241a582170422086407180eb13920c3c8da86cf0d8609cc4ea8965045e11dc33686a30d1a125c8814de983d627f4008800f00260c7c4bb83bf0faa26041e2893f080e3b943fa87f7086e1d140e180a283d7004c008800f16e225fc18f89770f4201d40168031237e261c4c68c87177a07ac1be89c9061e37a48da4e359c6a25ea0f5c011001e004c8df898d177a261c64387a100ea00b401891c103d60c3c6f4c6cf0d86279413989d512ca08bc23b866d0d421a344bd87230dee1bbc1728de883d700440078013063e07aa8e0c31f236a004c008800f03d71f744bb81eb1dbd46d60168031236946fe0098011001e2dc43d4897ea37b085c6c7cd8f0f5546ee0e781c9077146e603980771786193c31351b78f4600cc01780130022003c2e3861b0c6624f28dac30f04f546ce85d89dca35346a43fa488ba11a222c10d4ecb842e26fc4db802321263b2c5ee51af8cde19c44094c2f842e11dc5ee834d0f2e30ba8d1c0130022003c35f86cd12ca36d44a04ca39946008276cc7970b553b2e337867116ed396636289e8994725344b24b71802600440078b71130230e44ee8ecb13fa003c008801316e226048d18e5913b2161476c8021235e27a48d889d51bba24dc67385d10926328c869d0d313c946c63628280a35f004c008800f004227648d18dcb12f2178c4b989e50cda46ba6e5c5851b953b664ec91a310121edc36589e521a6275272ccecb13fa2774007801100262dc44c091a31db2186c2ee85e1127a27544b9858d236239644b28d41123e339c4928937135617bc27787a10026) (ReplayFast.packedGroup 6 0x26048d588d1138b11ac337869091a3003c0098011127a26044bb89b7004623444e2834d06a21e6c18c8317031217cc2fb881b0a7e40824e2c07300260044007818f01ca2e544e2893f231a05f44ca48d1801e00440098977137e008c6a9882311a2488490f8348a44326dc0118319062e204a90fc00f0022004c4c083bf07a21f5440082b0a43b004c008800f13ca008449087b1130e321c70f89831f5625dc10b898519d6263462c8e6f191a26fc01186950d1e11ac23a879906920d340c7921d130246ac49e89dd243e354c153826709821dca90fc9e5042e3234643868f0f320d3433889b70046204c3179142a43b00440078013004238a44f24e1f924227943d8898717e230a46438001005e004c008800f006211dc90e904d139a0da41ad8e1f130148764f284770026004400786f90dfa26041b48977042e2f743cb85ab01c603ac765521b80ea0044050854f0a961fec3788417053148662b084e68a93043c2a452178c8617528d9c9e50cda08bc3508cbb0e4627f43fd862d236548567d187f6a427043c682520f8c861f92906c7ff0fed481e49087b0a33f1634629c62f0ba924860098011001e314c4c1919f12fe3eac4bb837f138a0df44e489e5005a00c490789650cda1ea4906898d177a481c139822f0d4624842ef89d5093a2772490c9e5002600440078c531306467c4bf920f12ca1ea44c68bbd1f5625dc1be89c90cda00b4018837f138a48349038273045e1a8c249898f1c9200cc017815903a2277424e8669124225e2903c02f005a0c3c218920702b1483e0098011001e314c4c1919f12fe3eac4bb837d139200047878caf241148360098011001e314c4c1919f12fe3eac4bb837f138a0df44e489e5005a00c433687a9131a263c5de8e49241a177c90389d513ba0c3c24e8e3904e5483600780130022314c4c1919f12fe3eac4bb837f138a00bc016815903a22774331862d0c7234444fe520793ca19b434b802d0062177c4ea86d313ba127471c8276a33f004c008800f1f5625dc7f6897306f627248b1d20b23ae2594010919b13ca27743368fed0022003c00980010c5217744ea849d233e26048d5893d0b1a18bc74385d10e4a248c4fe8bbd22c5467e4f2894d0df227f48cf89b0a33727940098011001e202c4028981129a27f2314c6290f713fb672f85e10c53202c3144c5398a626744cb8ce718f230843d489f52412483a629cc5313fa3fb44d4891f00260044007919b07ea481a8cdc00106e6043c2d289dc98a73fb448f8c5313ea0004206880506e6043c8cd89dca3eb06fc0f04fed8022003c0098c5313ea3eac4bb80011fda27f4206880506e647d44b9837b139248340e687f6a3eb00042068371100a463490687f5238300448e091f4a41b00042068371100a09143fb87f521b315740514fed9fda0044007801318a627d47d58977080227448e387dd0022003c0098fab12ee202c3db920d025d3fb6008800f0026314c4fa8fab12ee2794909894106f6085c4e289dd242a26044058fed21b148566148c8713ca26cc87089d4a427314c4fa800113ca004c008800f1e1e48344b291b5004225341408980a42320143db520f80020dcc08789dd0b4a27f4402919ba33642ea7d5c0011f5548364f28013001e004490589650cda30a464380010da2275423b8bdd1f5625dc1a185aea41700b401891498d8e4522629c7a9130e26146108c530022003c0098031000200bc1ad897706fa2724614920924161e6c19b85a8a413004c008800f07ea10344fe9207996a262a629d207138a004c008800f241225dc1be89c91b6e26041ec89d1062a482c01680310842314c1b68272a417279400080130022003c78789650cda27742c28926a4130efc0098011001e0da43e38980a40f000401780130022003c018837f139a0da41ad8db7130148161b089cca4071834900c55d0dd947fe3a7864f0ff547f60d681af0fc947ee3fd87790fed47e61758252a3ef051c0f051f585da094a8f9c5d713b947c618c8926a3df201c8ec4ed988ee3b646a351ed87be0d8a8f5c5870b5147a620c83b4a3cf0a541de51e58a861a7a8e0c7532381478e17286eea2370a5420c83bc8427084c88d44998c9612642e851e19b5e35028efc66f103547763368964a2571b1c3dd4e5985d20ef248cc0e91232352a314c073006600bc03b85c52256165c31449b38026004400785e304b600844d9894d1cb1476e2ed87c4a3af1b348da51d5901a1f528e5c7030f8546fe05d81649ee30f2c7b851b79b5e175a8d5c033005e462630d90d38b2e171a855c6330fca17cc1fa815b076d40f64068d089fdb1edc31c90d29ca336dc1db4c53805e00b4211814e971718ec7f643cf904623441e74b71809e04f25a9c40713830f641da4369800200bc01883e906c507c61e983b4800346fc4c78e49002600440078b7112fe0c7c4bb832713a246ac000807503e22004726840d23b618b433181d106d225041b58439077e42ac4f2436b85c60c421b4d1bf131e39241b5800f002600448d581f11c9a18b433181d12396103440083270f4201d421b843b0fa20c0c14c86f312f507c60078013002207c48df8985184227f40f587e083e346fc4c28c21131a23e4007801300220c9c4e8831f12ee00040108b7112fe1e844df89b70e4607c41bf837d1392476c4fe90eb1eba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc007807513ea20143de921480eb2794009800f0022000401189fd081a3c3c4b280730c5200843368371045e0dcc1b487c11242481c779898d130a124c5de8ceb00ea1a82314c6cf236901d6391824500ea00cc0168013002201dc007876323661c844c1897b0ff60734051921b09ca177c7d1402393ca0da403989210026004400780230c5225fc3d6898d177a275436786c9194518a64f280130022003c90591d7194500c64a6802080470da44f280731242004c008800f1282008c01086f9129a27a401889f51f5628144bb89d9147a24fc65c810f0f8627744ce835b99ce1692018c0130022003c4f2802300420da44908e288047004c008800f00462502017c67704a5008e1b4892113ca008c45c898d005e18a44e8402f86d201cc4f280130022003c65c9207021e27d44d989b712e5008e3b189e506d201cc4908001002600440078031136625fc46887ad127e261c4c28401005e2fc4610837112ee08bc01140318ec60da403989210002004c008800f12e6246449f840119720dc4087822f136e25fc9038987130a2fc4610802f004625da017c001005e00c41e9835a8047279462c89bf0046085c8e591531ebe097c42188b105f60b3c16687e2936f004c008800f1f56096c4bb85dd13b227742d28ba71a9524661b480731242004c008800f11a227d47d5825b12ee177418a83c513b224644ee48d186d2279449087ad130e3234314ca251f5627321b4c92100260044007898106d226dc4fe88d1050225fc3d6898d177a18a44e882b113ab279401680130022003c0188277236a092411789d5004118a60098011001e2344140897f13ca24844db89fd0f5a26146108ceb0c5226345de800100ea10044ca83d9076a0dc4172822f1e2210dc219880d0622008412489d599762592468c9b70022003c009836900e623444fa86d110161ee42f182b11c3e24fc7488cb891a326dc4fe8011001e004c1b4807312421ec44c3898517e23084675862911a227541fa840113a20ac436786c9004230944b249d5801e00044e4c12506e523464db89fd0022003c009836912ee00042058373021e07144ee88d10b4a27624dbc001081a39344db81cd06e518a68c68629136f00042068e4d10020dc43fa82ed21b118a6008800f002600044fe920906e6043c4ee89ed0b4a24f48d5898280e724844f280130022003c4ea862912fe1ec44c38c2900e6276423b8da313b919de17691e2897b10dc2198787102101ce49080130022003c314897f0f622614610800100e6043c904837280e701cc8c680130022003c314897f13ba3eac4bb8921097a1ec44c78e49130a33ac4c38c8d17e231e44ea80010cee27f42068371233e24f420680130022003c4bf89d5139218b43278f05014609444f44677a29a049c2d1892113ca26fc4db80130022008c00789ed127a46ac4c091530c723d7c2ea900b20ea208c3cd859110262174108867691a3003c008801313da24f48d5898100023b2c49f84011ca101ce0098011001e18a44bf89dd124212f43d8898519d6261c6468bf10002387c468810f024a3e8c1b681c5037e01cc4ca8e51130127263fb87fb100e1ab436940738022003c0098fab12ee24844f2807500e6274476589fd1c9a26041f98a25086609b44e44ecb8026004400789ed127a46ac8e349ed8b1a485a468c0130022003c314897f12421ec44c28c2100020dcc1fa840d196a27f2314c4bd13aa248400080130022003c7d5897711a2260c7f686290f6627b470f8e9119720dcc4e8840d025d3a4603a8011001e04941b6809d037e094c21d86bf0621387e000800f1a670dc41ba8c2f881604924f6c0130022003c8b148d193ca004400780131f5625dc23b88d1128227b469989e508ee004c008800f234625a4826802101d6038c37e8eca91a3279423b85a30022003c009807300ee482c8eb8965004219b48cd856f11a23a4434689810dee1f4c31390cb0b0a12744d248d193ca11dc008800f0026252c60088d1098525a610b8c2f0f322f7225ec9d5097a27d45f5896893db004400780130b0a262a4b4c00f0022004c14089811f5625dc4f289ed128224840108a3d127e32e4200807512d227a4000837104a20c4470f810f0df2085c76087c30cd61e5c4ce86b519ce124c8f94e1f8e462794008800f002627b4000837306e2387c4fe90211016260437c8f511315408603987bf087606fc8fb4e1f900a47040df843a93db004c008800f2416475c4b2802112d3466c3db44bd93aa24844f2802d002600440078031097a272413b8249045e259477988d1893a262a25ec001005e00c490289d511a224844f287b1130a33ac4c688f918b2261c6468bf1190e004c008800f042e271470f8475097a2f6c34789e9204225ec8a9921d0e16260225ec9e5042e0cc437b89ed001e004c00889e513aa0954000921d12ca25a41b8822f1de612f413149698f4e1004206896913a1487600987370cf2428435b822f04be0bcc77e502193ca26fc4db80130022008c00787970f3219c43368349069a27a44bd818f2142354c24988130172175c4c54e1f93ca085c0098011001e4134348869d0dee19ac4f4897b0e6e428435b8493045e130c12f856105e61e3a468c255124227943d88987124a323464380130022003c0108e1f13063eac4bb8217243a1bdc37d86f90dfa) (ReplayFast.packedGroup 6 0x46ae31987a9130e26144c78c2d1cca24946108e4908f211dc88f87e508da197c0d982db16e5468e3eb87d307c633228cdcb6f07e21f5a8cbc2470d6d463e3818d6e83b7203c8c7843703b601fa8c7c80f061a10d246ac3c507960fec46a8d52a31b41d432f86630aca06345c0517d90023b6e3aa8edaa2c7201462a513f901a0c3c3ca50ed805600a434a50d98d6e1ad4255824f00891a1e3439168a197165c8c78d28a16b291400b8019002a25ca820c56d13b934ce3d18d32a05708bc53286c714d21b4452a86cd14e240ac3d991d8a0571bdc3368723205540be1b080d11d2140ae3508dd912de35ea810c0b3015e09ca141c44105052f7e0498091012a160c2cb85d10c5e4042000c00117bd2f660008bd8a01b00048be4fed800244fa7b3c0011ecd3f66000902e9e0f00047834fc9800240aa68cc0011a313f1e00090b49f5700048204fa9800240327bdc0011f913dae0008fd88133000404c4f6380023ea277dc0011f8d20a60008828812f000404b40418002010251cc0011471026e000809a80870004021404580020112516c001145932160008c849de3000477d4b8980022e22765c0011ed53a460008ef09a4f00046934cc980023322627c001189d31260008c489a3b000468e4b8f80022e3a5e6c001179901fe000807e96df00045b74b8d80022e32651c1a3032e0ee24fec7a30b8e397c08349e5a32e365a3c1c0010f46011401f893119461bdc4fe895920423a444f285dd12fe3b2c01087a9130e321c7bd85c709ce36cc3c187d69d9700044ac80451d2240844f285dd12fe328c37b803f1ec61ea44c38c871ef6139c2948fec93cb27f476587d7219600044fe87a3194645342e38043008a1e8474886b912ca256437b803f0f52261c6438bdb0416279408289771bee09dc4a049e58002328c49889e49d9700043d189fd194645342e38931033e2792748d02113fa328c3d18ecb0bba17843d9914d1d221f5a765c001204227f465187a312623eac3eb90d909b6171c6d9819f16de3b2a86cc9fd1f561f5c65186f7126243b486c4e918b8e067c748514d8a5a122a876c7a30e2a36cc24585c6a1b300044bc897f0f42010c02280210da615bc35e87a90e4643b44c64fab800225fc4ac8ca30efa00847d588011f5140860008ca3126227940008ca30f4627f42df852d091611942e189590dee011401f8105033e25dc3eb8fed09d640845d5898d0f52432e405897ea0431a34826866d12821b244b24fed8002328c04d87830af93eae00087a3131627f465186f7013624c47d5858d127a184430685230a1a2dbc0c985c70b86122c6838f7a9f5700043d189fd194624c47d5897b16de1c4424585c70b7e1e9c08085ea9fab190c3f04fab9f5625ea7ddc5df020d3eae00087a3008a27f465186f70f42010c49889e916de25dc7d585c30b7e040423289731caa261c643868d209a19b44a089650d921ae27d5c0011262328c5b7818313d225dc38887a3008a262c3b189fd0dee0c4c01f809b006a24b446d85df0f5225cc2be8987131a26144c7837f190e32347378ceb18fe3dec2e384e701ba064c09d89b3069a184410b8219127a2504317919f0d9217440888965093e45fc4098729210e354a7bdc0010f42010c022846509b61a3435c91dc9ec700043b189fd194624c43eb902f1d970b143d1871d1e16121c2df85c70bbe3a461aa810693fb000465189310f9a1f4431289fc9947262c0008f6312fe3a440108ecb0f52263c724898519d6308404d86230afa186c49e89311df60a7c0208045007e00d449688db0c5e3eec8cf8ddd0cc6197c4bc81d10356328c0a8897303ae3f541938e4d127e43ac4be41518bbe05427b1cecb1262188c000880b1ef53b2e3e98ecb0fb13d0e15b91cc9d9700042128a389d2300044988c4e9ca306540bd4e1f8e461af2651c1a10c4e16f42dc84e497c70ad414c49f1800227c25d3c4771cc92e7e1f4819d0fad27f67b3897a93eb06740f049f18e461c94516896493d30004021804117d127965b7897a93bb18e432f49d988f211c45ba49d58c36165c3ec8f430b8d26fe33689cd133627444ea499b97b6266c4df49d5a0f22d8c12f82a916fd274611a90df0d4104ee08985d5035e04ea4e6c215137f083c5bb49b788023e5a4d9c211062e0d324b4c40d06ed22d645a85aa814703a405149218d9a1efa45ec8bd17c5246633c874d235123463a487f491731ffc3fa4677838a0492314c6c318bd028e23b8c3512d101de24e80758b1a18bc2e840739ec61392019c7a9130a308440e402d81d20d343cd8d3e8047201c5cf4013879a03941a840118fba0ac2007c64b1905000600080130022003c039802313fa10341b9837100ea19dc4bf9207130a33ac314802d0fea1fdc0e691c0805b08bc206892113ca00cc0168013002201dc0078807014625941298ef30142124c45c40a3806600b403b825101461fec3598753117315f427340a3821e004c008800f014518a601189fd081a004c008800f00e601d433b897f240e2614675800106e6043c1b88629100e1b5412886ad0ff6028e0e680a30c9e27748cf893c8c53008c4fe840d002201cc03a867700020dc445c89f10d8218a245cc001081a0dc43b186d50d5a1fd233bc011000210341b8880524221b14314c25306d30bb43fa40758002008c4fe840d06e6)) (q (ReplayFast.packedGroup 6 0x1b9c306410d821a2fb4526410d94da19e452e8a69021a0cc43358a01014a01bc4de80710d0219fc1158931016e353452a8c73093a35dc8158a790df2463c638868d1bee0864108846b1492206c810883f045e0f343518e250f9540ae2448f1f90161f4a6bbca69093a1a0433f893100de0cc41158e8109121e843cf866b0126024404a86f70dc61a346fb84771492296481085e10b8e08bc89980cb0d4635dc1b98615177a40ac1fa9011135a483c53e4d4d94d23a0424485dd1b861b443d98a491bee1bdc37c87d314f10436740848900e2252c61f810d1abe296478f8d4d14a90d461df83509e3f01c42448e81021a357c52c894b180211dc52e856f0986127474e4d5f8f3e177463985c6821b252c6008c3f12862f841988e810cd601bc0368a6d0cf21a04534822b021a29546af85e114ba291424e856f0d4613241178049204229226afc06d0662043452a80dd14b211dc6af85aa821b178c2ee810c9d033a6c5328eb914e21ee4534880514fa25347404e9f88ae123a745ce9f0fc13a064058a789a8b1e7c6a24e4582f21852717c56f08ee1dac8b7868c9b7b02d40598e2e9b7311dc5b04c7388ae122a5a8cc87123d21de22b914c8b9b0c5470445c18c22404227ac31710ed05466de8c730b9a163c2c8879b0f2e160c0a88a6916a229943d48985184223bc31c84f5130e321c52a8c29131a23e46758e4514b21f943f082db036e32340498091012a3a048968e8b0a761cac2618a7108ca1b0c2e08a4901ba36e2745ca01014a26f45b18def102e218c108914b0d220dfc23289b301ba1702639c15114d229943d48985184218e427a898718e629546de8ceb0fca1f8416d8723036e323450080a5012602444de8095093217446f78493092a3a0435e912d04923ad4524881b06fa085c05c831906993a063d48985184218e46de8e798fca393e1fa8da89c8b043c23b8e45149a337e66f87e498e7054474e4b5182a229a474d84f514aa05445348dbd021e2d443d689851842261c614809514ca23bc31c90c914b21f8439186b5096216646394e45816202bc2c285ab01ba03a473c4b51816202bc5a84dbf995a17526dec4f502a201c453288ef0c721ea47418987130a1c8c6438ceb0baa42ec2c1879714b229b42df8465091637945ad4db986fa3a2a27ac15114d2280405a80af137a12e453286391c8a1b2436087a9149229c44c38985190e33ac27a85d90baa3a0c24987970b22163c39584e5094a11944768691041e205a27ac15114d239143d4898519d630844c68c59130e321c3648a49016202bc08784f5070236fa27ac10f09ea36f452244f5821e29a43608a710d92292431c8a65097202d405780710226044427a84e508ca3a04727848f0ba210fc5348a6d0cf2280405289bd0fc21f94391872b0d7a08bc90344f58d5e12ac27a8db906f13a063608a7114da1b2452484650906133c3f08679140202944de87230e5a1cac35e8b63049e345c4988691042e28645264e4f940202944de87970b1e1f84348872d0e56083c5b24e4582a218e45328a69140202d405980af014a26f403884eb09da124c2298465091e39143d68987130a321c6108ceb0ba217643cb85910b1e043c3f087e50e460fd416d81b709ea0de41248a490d1a1a4437b820f0f1e205c538872b16c5391605980b1015e024c04880951c9e29140ab81590196040c498824f225a09e41be8a4896a3055c7278a4482a329940a885b1244e29e20a8c63914ca1ea44c28ceb131a2ef44c38c29190e2d44522922d1d0202c4057858317be35042ea8e4514aa043c2da81509d0319b48948691244a082c3368697016602bc1088217149248c424e8a551d021b3c5388f1f197548c66758c21140202944de85d10bb21a8c84485910b1e0b643978cb52457206c914c1b71bdd2d4653287a9130a33ac4c38c290fba024404a865b245a48a49159129024e1ea44c78e49130a30844c38c8718f219b450080a5012602444de80950d1a1a4437b82ad03d240445a88a791b02253477f8703001e32d4398806b16fe243c5b181b723fa3c14917c5710ccd2d4603780710fb234a45a883df226507a63d4898519d630844c3866d140202944de858d241e27b461689270ba20b6c089811103d245fa916ca590b0a174472284650b4d48ae2e192298f5226146758c21140202940498091137a02542c1859b0b2e16645ef85d512624044089811103c6483c61682db22fd489e31c8a01014a26f43d48987130a263c63c8bf11842392477f87c31b02003c65a87050e061cc45c58b80a44b2934911c1030b85488634887990699487e275917709d9487653c894d14e1486e0479217912a08e2779c7ab1de6263424e8bbd14aa32ec3678a708e3702cc058871aa42b10041af819316d5482e187878ca4130fb45b7495387be254a903c4a511da23c440b8825041e0b3412f4ef996b63be2902c37523f20dca8fbc01d021147ce14b86f2a3bb0d841ae819f23b9478e1ed83dd00fd4776162807ea3af0b6c31c85a50b0a06dc2e885451a61473631c87e10ba2151425250e3859a438a8d0cbe119d642242e885d90e5e1e5c2c78591234142265f08ceb2111471e47089aea38314bc0d1807e8b2b164c2ca51b5864246128d9c9250bde447c3f28541036602ec0c382db108237bc5b1887b1036345c0b2831b124d) (ReplayFast.packedGroup 6 0x29a47618a71129a30e453c4849816a281452c40b59402029405a8a69109229e46f387c3133a265c4d08ed51842392452e8639196a36046cb866308da2e2c16d8fef1ff53d567aa85a6909302d4534880b18aa2fb43ee80b3016210f41ec923a816b493453887dd109229e45f6880b016a19b424480b3016210f41ec8a510f6e0ac43688a55203238ba926c095012602444248a7917da44b4405866d016602c421d85cd0f6e3b8c3658a4914aa085c5ee894314ba16144434849816a2534538880f016602c421d843d07ea0efc70a87e2816b19b405a80b30e461c944248a7114f2203c3c887930dee1b2c6dc8a54a10b1784842524b8c7216142e88f4d0f85492623c8e64a48f146433452458cda1a82921c22d0411490631987e0a47f0c7c1b84de78df229c435f8de6a47b07dc113523b8562294291cc6fd1aa548de4d58ce7217521263928a711012212291ac70b0fb148ce13d827903ee08aa918c70b0fa548b63968770a44f033c3d252258b1a190c6a0520782f234a28f0ca01014a33128b7c75f0ddd44a63f281b70ba91c6e200871aa20f11cc2d350dd82b2055c065810a9c6f38dc0ab501f86e6407c1bb509f8b0a399274ec5ef0f8613bc37b86ec9d1b440c23e4e09893a46844794d918fba02cc0588d910562382421d4e8b8b3a1e92715c1130c9a17526e6c547220d31b66758c2118d92ece2cf8bb29b7b32fc8f54dab86420d8a29cc5390a8e1daa629c5090c1930562c28ceb0ba217546108a01014a26f4336844d0fc21f94396872b036e2d8c68b811121b904360868e9c8b8311dc4ea434b86c2032c748415183aa198a086ca65021a29d40a88a5914ba1ea44c38c290696432452a434b812a1a5c4b0810d14ea054452c8a5d0f522614675858500e23a7c2e08a790b621e7c05a80af01260244273834b021e17543168a6d0d02305433f89312022034c3084c1582a229642c28c5297f72034450496188ba12da1a5ca65021a29d43d4898d177a1a5c2e08a790f420dd41b9822f040647e43678a711976373453e41e98fa610943ec4151821a29d453285c114f216c43d0879f0cd6024c048809512c2119422b81e90b86037453686811262032c07b80fd148a44b41bf87ab130e321c646868d0dee1f641df834b062a294452e815114fa293620b837283d307a453649d58f522f0434841e9821a29d4038896118e629742ef8a4509b6119453285c114f216c43cf866b016a02cc0498091012a19e453487a9130e26146438c210d1a1a4437b89d514fa196c31c8e8b03d229c48088a4d0f1d27562e08a790b6229940868a7512c2119433587a9130e321c60a868c92c302d4057809514da19e433f896113aa12dc27349d58b8229e42d8879f0b8e16fc53686810cfe24c407b810d0bd525860488093012a275480885c114f216c43cf85c714ca29b4340867f126203f489680f7148a043453a837f01ba19e453487a9130e32344d9898f18fe2614675898d177a02dc50080a5137a2fec52e858d027618bc2e8917f1b7a36ac4b0873114f936f60868a750f52261461085c114f229c47458e8c97f7275404880950ca927562e08a790b621e7c2e38a6d0d0219fc49880f7148a043453a80950126024407e912d06fe1ea44c38c8d019a185437189d50fb20c546b845c18b822fec34b88ee97f729a4532810d14ea297491387a914fa261c5f88bfb0f8535de0bc83ba97f71be453888071b7925863358a01014a26f434f86a114ba12742c68bfb093e295409d86cf20f229222e0ca6d14ca043453a867914d21ea44c68bbd130e30a4643867f0d0224c43d0879f0cd602d405980af12c217046bb8361041631c46c9869114e21bdc23285c714b22f7452a86cf09ce36843c74d779aee1e7c0498091012a037406680fd0c2229648f590108b8335dc3d0879f0126024404a8a151422296406e80cd23d617024b0ca65021a29d433c8a690f5226345de8c59130e323464389910cfe1a0449880b70f421e7c3358093012201bc04a912d0456258437c87030e0a29c47158a4904a60df451282170d222744232902b03ea11c452c85c701960dd20fac9bd014a20fc50081f50466206a815cbf11ebd07d650080a5137a20fc6a9881b11460c5c14281f49c5729a433580b3015e09ec13986cf045e2954351849d14b9258608689609aef35dc715502194ea054452e4d779aee043453a86f71a9d3ab68f087a89d3703dc2f54d779aee29c405a80b314da1ce440387909d03062c712d09f0ae1370e48685709aef29940868d5f9cf629d25b0c6f916c13536683868c821b043453246dd9bb21a7a086ce8109121e843358071021a29c474d8a690dba17746af8a5d14aa29b424e86810cfe24c40658d771a9a1b349024d77812a024c04886dd00e212247408d5f14da1a0433f893101fa44b40668e9b14d2177452a8a5d093a31cc3cf86e31aee18544a1901119d601d26a6c0b501661e3c39187390d3e29f46a2cbbd135a360236ece9b021a29c405a80af00e2296474f86dd14aa1b2c6a646dd94da043453886dd1d021ecc33580b5016635146e187909a8b04345388e9b14d2122439c86e714fa35146e28a5c8dbb0434538866b016a02cc53686dd0f1e370e37b870b1b7229e236ec10d14e202d405986dd1d59043674d810d14f229a44a68eaa9a9b370c22e84e6949b))) (q (q (ReplayFast.packedGroup 6 0x29264028e5e948b19b46dc409388b23f02036c09300d926f6087919e897f07e4113406d80da29f425f88011379280664a84e4937b26f46af8a78937b12fc0368a7d100e29c24c8c5df0b8523de23b820b0b5e23be06e8364908b0a5c37746879852321c7aa460f84820dc22d8c7a91b5e467a260c5df02063de225fc06d1a7629f20fdc739100e38ca086c01b021907d640088a0825f006c100810d83ee3a4205ac6f91ea902ce23b8b60815f116425840a58ce207943474095881a2342049c06d1d550246206837080df03741df835e80db29b44c68c59130e323404a80930122183c896806d14ea02944de80b5148a0dfc0378a49042e02bc3cb879b237a27541a4834d1bbe0abc28d8445077e03940358843021a23a44588a7908f61be402490af1fa102be0578a69012a024c048860f225a01bc524821700da29d405a8a4506fe29b44c38bf1190e280405289bd016629e47af915323963ad441f812f0f320c648de881b0df2271453888f714a904be4de80a500da29d404a80930122183c89680b5148a0dfc536898717e202cc53c91531ebe01bc52491cb107e3ad410b8c8d14020d3449380df23bd02ce05788ef00da29d404a80930122183c89687dd00de04bc5288a49042e02d4522837f14da26146758c21130e32346438a01137a0f64059834d1bbe037406f8a59021a1f648de90a90b9219bc68b88ed14ba17ac25c91cc816701b453a809501260244307912d0fba01bc0978a5107b2292405a8a4506fe1e6408691bc815f025404980910c1e44b43ee806f025e29445248a6d130e321c6fb86f7015e29e42d880b187b21f62057c0af14da261c643809501260244307912d00de29246fb82170d3a146c33680b5148a263c724898d177a2fc450080a5137a3d7c8a9894d1d6a249c6a9806b0632204c4878441138a1a7c39790570ae2075431f8666815f29b44c38c87012a024c048860f225a01bc5248df7042e01b453a869d0a36263462c8bbd016a29141bf866d13a21f740978c8d13221e6c2228349069a0abc07280df03e901be53689851842261c5f8809501260244307912d03f601bc0578e3b14f102be05980b117be1f943f083f50e4a39cc21d406f94d201b453a8a6d130a30840fd84bf1eba025404980910c1e44b418a80b5148a0dfc4c38c8d190e280405980af014a01bc4de8d251ae61b24361820b04562954538834d138a078c87580df16c912fe05980af0c7a320c3f08a690e5634943618a7083f729b44c78e49130a3084528846d00da29d404a80930122183c89680b5148a0dfc536898717e2211453c91531ebe09544c78e4918fe2614610898d177a323450080a5137a30545f6870300d6210c5bf890f112a100419381fb1e1e0efc5348687196e2d8c0ea863f0cce1f942b89155098212fc4ea86a3042208e265bc7310fc60b5c9224bed86fe2fb260ac06d14ea025404980910c1e44b41bf8a790df22fb672083bf03f521161ec81fa8e3715a4395917283f702cc0588d50816b02d452e8a5914da26146758c21012a024c048860f225a18e42c290bb196a1f8463681fb036e0b6c18a91e083f7161431c8a6d130a33ac61089871852025404980910c1e44b450080a5196a1f84493866d182a475a05aca6d130a33ac4c68bbd012a024c048860f225a01b453a80b3015e01bc05a85df14ba295431c82d517da1c6c1be8a4903f632dc0f18671045635cc1398a69045e35d20fdcceb00de16448a191191a822114534810f049235cc1ba81fb045532de0368a75012a024c048860f225a1c6c1be80b514ba18e4536898519d6177c52a82d5024e30844c688f9140226f440988171066012c8ac8cb714f232d450080b3016202941fa913d1ae210ca65bca6d130e2fc463c809501260244307912d014a26f48a9900a8e37025404980910c1e44b45368985016a297431c8ceb0bbe295416a8bed0b46049c38d4bed8c7233ac6108a01014a26f43cd8319062e32d43f08c6d0baa206c16d92288e3718e4536898519d6261c646809501260244307912d0fba02cc0588bed0e362924097821714a20d242008e1a97db02540498091225a280403789bd041608ac1a4834d03c6063c65b471b80da29d405980af1ae609ec1398a69045e3bca307c06d14ea32bc38d860f14f22fb45284d599cea1ea25f6ca01014a26f45368987131e2fc47249033120a2f7e31c8a5c94db01b4725493186be3cf408448498416364a307c3e9016602c421983f500da29d43d48985184232d452e45cd863e4612244cc870d1904362d88d66816b01b481040718b92170c2cc848a80db01b452e807117da29e46f380b5016602c421d843d07ea0efc7938cb4816b2974036807117da29e46f386391092295440789b114e101c652e863900da212452a80711016203c53c8a711bce26c2038cd9100db212405a8a59091204340388a690cda3b0c7fd8a6d00da00742cd848b244e171a036ca6914ba18e452a849d0bc2024c048809500e204942e6912d00da160c2cb859917be3a1c498850b11be1c8c4558bd51ab1173605980b108760fd465a89ab17d2376471c406d8bc202440928a6914ba18e452a849d0fba025432d8489016602c4049806d00e244b408385c70916115465c843b02f617343078d370b1a40427fdc7b91d87202c407921c909302d452c85dd1092) (ReplayFast.packedGroup 6 0x23343e152db883a005a863c293002d06063d192e903020fa48634181a5d2165c5a9859b0b32262c3d1879f15764b6c1bf837d15122a8c777824106e20dd41048b0f1fb20a3477a842708523bc413987d9029206045b752db96a62b4458585971612166c2cc898b0f46160c96d8b171002298296dcabb062a1eac01b8987130a249c610866d161a090c1b883f51039431e96d83630b66431c3ec52e98b3616644c581f70067165c58487a306e2103458b83f500654b9e7e98b6ea5cb1d543fa52e38776071c0be52df8826005a96dc7a3020a0d8a5a9cb5316153d161eb83d500fd3d0e1f183e100fd2d4e5a992db130a308458b85971612166c2cc898b0f461e7c7ef881d0fc20fd43918f6b161d2d4e96f87a31e862d4c58a4f43a5be4b6c4c38bf10b3616644c58f4516221be43e283bf1e853d163d192e30e8a1d1c8a880170f8a106c7a252e38f3e2c3c37792e18dee1f0a96fc59b0b32262c14b8b0ea5b71eb42cd859913161e8c96d8abb06fa2a8c12092dca5b7166c2cc898b0f464b6c96ec40106e14b6e0fb889ca54b0a2c1da520987624a928abd1570cfe1a044a051578dda1bcc174873b22ad01b6036920883b701b40ed51c180da47028eec06d23b9466e036919aa34701b48d1400180da0002806c06d20193fb60368fec9ecf01b47b34fd980da3f62783c06d1e0d371e0368dc69f9301b47e44d1980da34627d5c06d1f553ea60368fa89ef701b47bd4f6b80da3daa77dc06d1df5005e0368016802b01b400a401980da0062778c06d1de12e260368b889d9701b47654db380da36ca693c06d1a4d33260368cc8989f01b46274c4980da312268ec06d1a392e3e0368b8e97af01b45eb4bcd80da2f32029c06d00a50156036805497a301b45e8407f80da01fa5b7c06d16dd2e360368b8ca5b30abc1e752d78b0a2d7296ac21917b60abc1a452d38d821d0425686baa5a301b470d80150032005c02286baa59f1c2c37852cd80da187430c807ea5971e8c2cc859b06c2088402052c9858208aa963c2c306c544c603680192261385e036864f0ca2385a38fc06d1de21c7a962c79f0a5a14bc2e352c3988e483a8f1c06d23c52f660368bd923094b0616282c306c94afe07f8f9ea57b1ea44c78e49130a30844c38bf10c7216146c08f5f0cc634fc23687e523fa0b6c72e52bb80da1b1427384e30bc6014a95cc06d16de1bba95bc06d07c60f841d2807f171e1404309515780da00648ab51df80da0dd435c91df0d6d4ad60cb925a9edf073c7b752b38936159426452b18656006c5f480cb14214abe30c8614a55b1bcc37682e905314aae0368017002a006449f52a78dda4a9c37852a9839a1a6a953c681254b0b9c14c52a380da187c310900d1ecd4a86036919b0fa54a7e0d0835ea53b01b44058fc8a5372ef44d690f49243203c49052998aa611642855297803e141414d5295813a02842589293803a0492948c7550ff546ae61685870e4a46aa92dc1c524b54a3e3368d46a51b11dc261528b82e20eea8bfc6cf22fd46fe2fb85ef036a46fa944c7450fe54a1e208840f22594a160e580daa50718e46e28585135626a44d78ed519ce2fc47248da31b2e17443e187c713ba11e40c784a10e0a389289cc54b22714a062c28ed6a4ff0ac455a527d929a2b1293dc1cf06e549e60638164a4ef3fbc33149ff830e27fa93ac24304ed49ce49389a90fd138d60fb8e35045934c661088dd0fca1f842f782db0a8234c2938c751158549be28484b0a4db1484286526b8c5e197a934c6f924cf1614932d1870f85498e56a82171539498630b860d032e05ea92fc0790c55497656d86f915a9496e069817a9cd711dc735525980da00547f652578cda1a32268c4d109a614c25bcc58904222de292ac54b0a3a15f2929cd2d0c2e18340cb852b0c5549463178d36a49f09141b8524d839a459a91dc41d0ea21fd26b4c585093a11dc2b78d691a8148b6177875aa4531d3c5a052278ea22d0290ec06d002e006400a8980a3e713a42758525091d478637b86ed1f35477e0e58bd0a3b7082c63851d7842e30c28eac46509d146f6028827aa2ff014413c516785da386e0368e1aa2a31be45878739162142ce021804106f140562c29014a1530cc485450af84aa004201bc331006d1d66036819300fd1d5e3ab80a10eb13f168188fc491ab0f3446a50a984aa0ac24e6c0291399276601489d8a0ff00f48bf40378fba00da83cc03b20f140861be91bc9cbb02a472e4ba388ae2e8a80bc9e720fd113e22790169f8715747e14fcb8cfa3f2a80cc68123e53fee3a490f89f8f110c8b34f43864e2e1a79ec2e521653bce1028f4297c707e45f14ec38cf24542755c4e90a9a13b273ac06d002e005400c89649a1b3434739467781a619da739c06d002a006400b8a2c9c972abc1248b369c7303dc06d4c9b80da326a70dc0171f8d379e5828b4f0b4a2c526dfc3d90fad36e60878dbe9b230c7c0484d7387ea1f8a6b8c0dd06bd359e6578d809abf0cb43d24d5187d2475269dd1fd23193256319865e982b30a46d14bef81be0d32532d0e3245901b60368a6497db0c9c20b837097bf17645fa8cb494fb0c7c748834b0036481253cc99d17de268253ace530f4929c61e291da94db18f46414a6982060d8252ec3c50f8929662f087ba94ab0cbc3d24a5184021e923dfc80f0f7d)) (q (ReplayFast.packedGroup 6 0x1832a0fc4570f4950762ce859f0131506e7cd87c4a83325345a254179686505665793fea8271234248801d1461502e26c852509214f36267845309194e66a059399279a503c96f541184460b1aa05d399279a503ca058016a81f073c0e38d28a81b1f1456a83c5157d502ea05868127f9502e04e93cd0b2e007c00d938102f64fbc03d9409a7ce122aa02c29104114fee20c841b002d4f369fd9399003e1194696848d099e50149e654079f362d02a02c1cf25bd500e3ec83a50c294f3680c832d272e184c306817707621e7c00b8c9b05de10641048fcb04164f343658b4316522d045999401929a2cf29ffc7e50fc607cc39293b6a7fb0bbc17386eea7f74e6400f848f1a5a4fa403d801b02f6184c96d865aa7f330848778b42a7d3073c0e38612a5b7107c96d539988024e649f484db013e165c00d90cb27de170a9fbc03715b14fd69f593f385622b8456a8ad7129a2b6a9f8c32927ba0414111807ea7df064c0bd53ed8aae1e429f5c2b115bd4fa604f84012732007c00d848b00f605ec8654d75962e2cec6ba8af4a79f0ac455a8ae124c64f3a9f3c4db0b85231e18a88c694a3294435e48b5916a1ea29f2cb010b0a2c429f1c2b115b14f862c28b0ea7bf31243ec53dda6060d729d6cad10b0a2b3a9ccc401013e007c00d83f508ca123c696848d00f601f426d817b27b64eb436586c50c2618b42ae92a70f72384c4058b411f364e629d6c401013e34b400d801f091e01ec0bd93db00fa0fd423286130aba4a9c9d653db8c9e184a9ecc62d27394f3e9eb8e131d7e4f3a9ebc9ab0fc94f5670993d38d224f46561821715554f3e3488b28a79b384c59489d5167d4f2e5a68e65160d4f263d48b36a7874f0c56553938c9e1d149c953c7969a4f164ea8b30a7872d345598b312783085c4ea53bf96824ef67098f9b167a2d0c9d790eea07f40fc5a753bba76e25349dcc63916154ede31c8b0c83e707cc5a453b5893a2c3a9d9c49d15d94ec659a849d15dd384e7098b28a7334e649d587e5275f26ac9cacebf27294eae9d58b16a75b2c3c59f87a9130e26146148c21196a4eae6d18b06a75340643ab855ea74f18e458753a58c5a4e8e1fa939d96861f944d58c7927394e8633e87a4a73f1a54594539d8f522cfa9cdc2410411357e33e8d5ea733244461087e516854e5e30983a50fb14e563468b28a72718342cb848f091a1494267855ea7230f8c03f49f193e21c947618964806300c44ac538f80fe140477d528ba3c64a2a9c6c1cb038a0ef29c5c07b00fa0fca031c0632489314e2ce8c528373075433181b9027d4d2600b9348a7131be46c95387881210ea5bccbdd173616bc5bc85a6a70b2e3c1f5840108694e0e1f787170fa947b619091eca703165c8658dc10c294dfe2e380dd114d4df639d873d24b14dee6d185a70b0e2c229bcc48109ce1474231537780fe4c0c9835275844249d29bac31d110d4dce1128364a08f062c72e415f82be411a9b8cd2d09cd4dbe19583290f054db654b8fb1168d4dae1948096a6d321d40b248b98e8e22e29b3c05504e54d961228378a6c7107420f8018976f17145db8106a6c3171c0a285bea6bf1b242558b58a6bb0c0c139535b883e4d660908376a6af1424376534b803225ea9a3d34726954d568b386b8a6a719f435e87410e86005a9a8c401076d4d3e12486c3269b477c787534b839e15741779349802a00644be53478aba073c1778016a68b102c64d831f081249641ba53438e9a1d2c92c53418e821d0c92c488f911e20fa99fc73f100e1fe299ec50925594cee18f8f0ea673006400a8017131513de27b855f0a4a118a99bc3e703c14cd621f84f0a667068408453318e8e1d147f6532f8e9e1fea996c31f249d4cae33e867b00814ca67488109264f01e41134c81870201243d88c8102794c961c0804906dd4c8e35b82511a194c8615d8310a63f1534258531d84a210741b8531b8ea61d5492c5319959e2bf44db8aa0a62f0c94191897ca62b161469b531385be0c42988c80b086a14bc15f807f032e328c1db82dd065a0c44385829aa61f10d421b8309033a01fa986c6f10dda081c14c530b88221fd28dbc585236e1ea2984cee50fea1d1492c530781fe0d7a982c24906e91e1e3c3877d058d4c0e1f383e500fd34f62c38d3ca5ff4bfc30853018b2e34a497fc60d02e24bf6280807ea5f71e7c37a92f9936a3cf297bc59d0b3e259297ac7b70f72178c36b4f6587c23d92979c6d10bba1eea978cd330482010a82ccd2720b24bba74cc5dd0d963a62977c7d50fa6188c806506988ee41a493552ed849210344b4837102421e845ac8bd718bd2dde20e929087370e7c1cd831b063a0f241e38b76a5d3202c7ec515184420d72854c7d70fa6416638a900c96a71be43e14a618d6e416435c418190162982019c7a9130e2fc48a88181162a2d4c568859b0b32262c3d1803303ee090455190a9157641c66db835c8c93261c4c28bf1184243ac32490710e56191c3f0507187f23ffc8384649930a3084875898717e23ffc3f28c6f0c9241c64239070a2a3166c2cc898b0f4645444ce8c790f5610341b8824115460df41c08abb1512040c6955151a2a24ba4588515183022c542cd859913161e7c40387c30dee45442078411002e1d143f985550dda2c3a8a8c8070fea454458552eb8ea22c3a974c181162a) (q (ReplayFast.packedGroup 6 0xb849fe90f90cd61b54139820b278e50549cc547fa59a165c367947f0e7a1cec20592ab002e50ec158547d870a51f2a3fcf81217a51f420491172556109476682b0a8fb072c0e380970656036aa3dcf81217a487400a897f28ef2564a2ace7b0041505e06d8096a74719b45b053478a565154248436782ce14ac51a93470b2e16f42db861b259a1034a0b862d039e4e8c32d854f0aba51cc3dc842506ce120c368946b06be4f8a1b3c46518e61e941b386bd277d5196981835ea747505c316840d2745505e2068167268e4b342de852b282e51dc24186d127c64c0c50a8365044625eaa0bc1670a564d1c20685bd07ea51dca32941715b21b241589479a6063b32a32d34728ee120c20681670b2e10242de86cf27c614ac981946528d60d7aa3bc1670a564d1ca2ac5971e525154245547584921af2a39c80f222d51c600c946f802e50b2a36cdf902f551ae194832b013551a69cc946799fa4bdea0392f6a8cb4e946e0801528a54e9604f81c71b82185a9cccb2d16962d845a2534782ce14ac6968d1f092200742ce84db22e24e6430b8c39268e4e92a31cafb213e2cb2a30c94b175630fc4c6945f8f522c0c6d18b12a733059c29584911a3e34b41fa84652732517c9ec86cb0d8a4e52a2fc16728bb347c2ce8d2d28ab0074a29d1710c2d4e565a094071c264e52a28cb05162a427c5a553958f864e544ce5399803a45c42ce8617268f193c9b152f797e246d63e18b40a2e3065c0e3817a83d3478c1b1416783d2514c2cb91710fb20f841f183a502ce01fa8b8d45528a6503c0f49171236a512497b939907ea4d1c2418959013625f44c094510d961b14010894d1ce951464be809b0c5a51729a3d40f289218b42cb83f51e52516430a87230aba4d1c1d880190de625e433586791cea1fa44d58dd919824ce28dac41303d145c6a29940f0b2e07a497b939908ca314c5d993011a52183404c8959013601f414783a51e521f6426d84d9243a51544be945f0dde19ac33c85c31cea253401086cb0d9e44c44a0945122e21e1c5d58229131a46d46d88972a8bf25f404c809b07ea1c8ca2d8cb12261515620b81e8a2e345c434886f904161e1c010545383d24bdc9cc83f51a5a4fa4722945328aa51643f8855d003218b4246809b289a516e36586c50ebd516637686f10f3e0ec430a545585de2d6c04c54538c1a184c3cf83b10de53e4e2cf8f9300293be60e380970b3e18420f4c1e928aa4e6497b9453281e165ca2b9459003a0054865855d28464f9c77c5459a7324bdca29940f28b2165ca2d84831ec5517667c9130a8b73ca430a817b00f601e463992aca8b351549cc92f728a6503c2cb8b6d243a4e6497b9453281e51542cb8b6d003200544ac8c9b008a3fec73a866d08ca515c3f887ef28063be426d84870b8651443dc897ea8a3006400a89d50f52261c643868d0df200843678941042e44b4082911700fd3be677c94510915515e2cb860d0c223ca4a1193e6a8ab4e6497b9453281e165c05082ef289e3be426d85c3284634a420e865a977f2b8456587ab062a2efaa0ccb2d169a2d2ca0c8b36a8a734b49f4944f146250cc3068fc30aba3a7ca28c07d254d28c66968a3100321854247879f00fa4ab2a27c2ef1fba4a9aa26c97f19f225f2a25cbb3273e1832a24c0150aaa3912a23ce4512f551161938e8a9c8b167c722544396661c9459e5441a60637f61928dfc9fef2bb45558b33161e3fdc548543f8b02157aa1cc75d1ce54f6e9ed8adea86f4f7428f8cd92846184aa10cadd169a00dc56353db806e2b229e7cad1006e2aea7fbc49d1fed009601289c2a75f4fdc561539785622b82608cc11139d4bde97b8597272e4e649c08179273e18341d784170b2e1e9422b8f62a73f370422a809aa72f07a497b939927b64e5c9d7862d07ea11949e785bb273a4e7c36393bea73f501c5a187e513563afc9cf820b19b20ac4931d26315694ebe1fa84652842384c5a08f9b16864ebc9ff5417a82e2cfaa10c59715b218346e084551e52026c3648a1505614f3ea079420a72f4f6c97b940f07ea11949cb862d286e16ec32d855d0a9e4e7436686bf101e1e4418684211f3e4f3aa1bc62d1d724e72a17c4cf281150862cb85c328464e02a04c45309614f6e97b93992702071c9ed864f083a50baa01c4d90a4a15ea9edd2f7272f4e040e394230b2e183428f845528114bde9ed8d2d25ee4e5c3e987ef273250842ce9402a84f08a416354219a5a50dca0fc61502f23d8a97bd42127b64e64a1f942728720c9c97b859d283d4bde24686c50d063a3c2cf92f7130200c44be543fa7324f6ca1094391a5a1b2c246859d08ae18541d787a4a873509c69683f527b22ecc306859d12f5509e69693e9286a50baa10d3db1a5a4e64a0e861502f20ebca0f8098a7b734b49f4939928424f6ca139439146250cc306862d1e3e4e8aa1ec31f1a1d509e69693e9286a28c4a138612a7b734b49f483f527b650e4a099423146250cc30693d90d961b143688b4127e650ee18f8a10a87334b430a86130b3a50de2cf8f62a7b734b4a1a8a3127b550d6327860d286716742cf809aa7b74f6ca174a3180320054518848ea863127498a542f803250b600a897aa85720343c854299ca21f62a13c7ef0fa550869cc9420a84b082c1395423819a4fbaa10d41d083a02740508d2d0cb6) (ReplayFast.packedGroup 6 0x39d400b89591c7a0082a7ac6511a3e123c696807b0c2a3a545ec54e1801e525460494df29c21b4c929848709b652f42de92cd19c25064a7694f3968e2c5459c8b4f29e31c946b354ef843e0822a5ec60d0a0e170ca2b94bd29cb02743af54e1801e525460494df0da6494c26c84cf02ce538430e94e4a9db1ea44c38bf129d6290473d8ad4a9d72b6c71d8ac4a9cb3e043fd875129ca1a043738617293653a60ba8096a9cb1fec3a88f810f4a4daca7254e7965a2d2c59b93a316894dae195936aa9cb4964a71d16706ed5386a4a86110c1a3024a6f800f0da6136c929848709ba170ca2b94bd0dce07140de945302ae44caa6fc6c91f0619e4a6e8f29091652a437692af00f61d340e4949a98135254007816708ca1b6c36a84cf29ba3024a64d4df11ad302636a86791812532450c9414a9bf19e47c188d10ca21fac7fd86ef05ca39ca604d3eb0562508456a8a9d24c62ad492e869506fa3022a6ec6791f06347c2478d2d00fa1bcc04690c725595256232949529b7165c2c18b3f0f52261c61485a715fd2f669278bd8a9b32d7c52e54d796822b6452e8ac2a81b501c3d48987190e2fc45a0868d281953563aa82470d79534e3fd94c30c195346232948ca99f08941ae54699c2651a2a64c32327415266a4c9381295a170aa61c5571b8152ee15b8362a92b003c23294690cd65252a5cd4992702170c3289422801f003c0b3846529721e7c3d185970b3e123c2468d2d00fa1b0436786ed0de63e9c95687390ef61cec0fc90c7298610ec0ee8e90a9731194a5c94bb0a56122ca4286c1298614ac9818d1f259a0c34a42800f02ce53243bc8434a99314ac68f92cd0b7a42f4a6486ef0f422842a64c2b51f2152eea5c800f08ca532404685011a5a3ca4a4284db0d8252ec3bd86e92986170c08280fd260601fca088096a977003ca64808d1e521b0426d8501290a34b4a5c84650b86530c08280fd2975530e1588add15aa2a749318ab515ae0df4a6154c9801e059ca6494850d9e01ec03e851f295218547da80d30036411495654cd878a0e72a64c00f02ce532439d916726fa0ddaa64c00f297e136ca5c94c928ae170ca6085070cb5532e34090c70ddd53262478d2d00fa183437686f10d020a64050865aa98f1a0414686f2a98b05ac0ba94bba97601faa61c7ab17821a72a60c60d295a1852a5fcf290db21cdc6ea54bd8c22515c3ac80cd297742f404b54b9801e52be39c91eea94b34b451886f10c2a0b9492d8378801f059c23294a5001e1e8c2cb859f1a3e123c2468d2d0d9e52baa5ac7a306e152be03d94af296952de1b983710082092c92c54af9ec64f8ca578370a96b184c92d94b38d364f8a007cd1d001d08369c0820d295b0724a11546b9bf23ed27f6c25106f12f6600a8fed1c360de2007d4ad294a059c00786c10d9e52cc24394b528d62f649f154b5a8d64f8c50a8f631f460ddc0fb83610b7a04147da9380a967347c2478d2d0c2a01ec7da925b0392006c32d80a12963094c1bb400f8c5a1194794848b091a2d0c03d850f255e3ed492d80d729621b0c00754b18db20de43548a1927c552be57f8d2b01ba2cfc9f088b4801f2cfc70987a9130e26344c28c79190e23e461091210fca2ca44ea868d00520ab45a08a2f15b22c3c599800f1dfe413aa56d4a529521b3ca549253090e51ac9f19303293216f41af54ab8c1a526469654a99e52122c295860ca94f496c1b954a582ce47eca4e8747100e1fd2a51c2171591528630d8d1ea93f0c1c3c8549d8c9e1944a38549b802a05eaa4cc60d28ae525e04f8dc0a92b1e94a35d46b06520cac04c9493812e51c2a48c24505e10e861d0948186425202a47c6cb0915523657f8b0f213e2cfaa45c4571d1d522614786f2a88b115ca2254878abe0062a42c6cf09154e960e793a4a90725644ea897ea9030cb411454178f421a04a0b4f818c9e1d3c7c04489930e122459441e9864207a20b3c40102cd0eb6145897a87430eb41d082c6a8ff007c9e78fc3039e0062a3ec5fd0dda15743af547b85624aaa8fccf9123f1517e56e8e3b158d51761ae8365064a04229e7c59d279d514e3d28657064a025a9e7c01d0a12514a841d0831609445ea108b43222e4f3c01b909f1571513e76a8c7928bd4f1e3d4898717e22d049a3cac31c762b628fcd4210562445e56793ad1cc93e4618f93dc989b082404c47f1959e2c1c01b8ab886cf31346d1416782ce0d9c8fc81cf0bfa513c3f88b5b0aba00623f8c36702ce47e42fe944f039e4d1c9668f910c3616f42ff85fb0a56119424584dd09b2445c3f8865b1ec63e0c2ae946b0de2036c5f182b306da510413993f48fe3186c0e787f10c9e20a400a921d0cd625645b08020a22f073c7c886cb0d9e445c32d8fc328d619ac50882b115aa2b7493189d4a22f1fbc3f89116a68f14ac68f8e9f003e3f0c00c51f986ce059c2958a3508ca4d1c26d84dd09b251742cb861d0b7a186c9668483081a51fc8fc53998c7238428fcd47d27321b4436293c705de516c7c8850728d647e430b925b06e94f1e7c08409243a4d149f9539990220fd49e3872305de3e44a0a80151f06141c36a86170612496c0aa8f11087a0b0415b82730de608bc335947b0f524e62a3dc98d130a2ef461086a10fc62ceaa0ac97f12b251544c04f91851a005c3408f90a78f0fd47c0947b1936))))) (q (q (q (ReplayFast.packedGroup 6 0xc8423286a709b616ec7948e4529062e844bd859706424e82a8dc32107a64612a41c3210db2546c709836104160884a41551b864240644bf895912ca19b44ea941584160d82353c00f1d8a165c0b385c3020a03f435394151e520234a8e86c3297e3a3c33e80992a35547676285970b8604140b3800f0d4e03f4a0a933b0db5546e04d94708d4f003c762859702ce335491185c3020a03f4353851f255e3c4424386d92a360f4c42846a786421a9aa8dc32108ca1b4c243951923c64a9403f54158642121c353d1e300fe1a9c1da4ec59a3e003c0b38d2d1c8a3354232848d282a1b2c3628ec52032546c1df8e13280e2ca43468bab133e1f2c5a0551b86420ed40fc835c9d8b260c4b28959004226044c5866d0df23b146d15415891a003c6968e4519aa1194a8d86c12a3a5052a8dc00f091a34b4a8d86cf19aa1194722848f0a1e505ca8ed0192919518ea318b0aa82f25fc4c1894112ca02644ac8035125a260404d80970cda1ea4a0b898713aa16242c58c2917e227342d7818f0f8d546e0078cd51a5a39142329519203251a2a8cc97f0132026c71ec0971c79545e65b8b80a9431a6ca7694b6a80b501400b546b8e724e3a9fcd01901363c7e3768c090ebd1a9e14783ac801f003c35394a11e3d4ef62d28b0c8d4f003c9fc86a70d8a122c794807b0a56541c2cb816706e6496c95746a7801e4fe42cb86a7277a1b2ca478f2900f601f4295860d0c2a02347da865b003637e4050873b2a253eb60508faca77b4fe4353946b1e52122c03d807d0a56545a9ddcb4316822cf49dd93bcaa2f165ca73c60d0c2a02347d78fb50cb6006ca738df8aa270a6437855118b2e53042e1546b8d4e003c36893f527f2121c00786d10d4e4c0c50a946b0b7a4b341b2822329eb026404d8097006152f64a68ad4a8d7136c9fc85970b8654349fc848709b6165c2e1810500fe03f435394bd1ec63ebc85e543784a20dc29fcc6a7001e123436586d10d8a4fd4007848d0d8a1b44365848f00f634b468f86a702ce4fe43cf860d0c2a53d4a3553f980fa34b434d831f06e253b491e943706ba18b47d783bf0dda2d0459e941b27f2265aa86c59729824e046e0950b813e508a70ecc0924063872353c00f02ce542c3628f290916123403d852b0b2e541ca6087a50b861a9ca88550b82ce003ca86950b2a25545637387a4aa27165c794848b295201ec29592af0ca2193ca608fb52936170c6fc87512a231ecc3fa550f863e33643d281fd14215436007848d2a17136c75d55098b0a2e42a83c7a30c2a023474a550597164632a81c12124b14dbe9b787a4aa03386c92c8376a76b1ea44c688f9276953fe1bf8a90a9fb2b6c01b8ac4a9ef034c02053cba1ca4f2aa76c1cd29d953ce8748b4ca9db071430950e5a1ca2c1a901c5072405538618082c6989b431c62652018a0e4802a6fc63915a11a6634c87e0a9bb065474a4c4d8dde459c626875ea76b2ccc576906b276a130aa55c6110c2a193c6e0439d8ee20aa43b542d3873a0b4c1cc54a582d601faa4ace3b15a1303e60789caa8db1ea424e908913093dce0ca8f72a82f44c400b8e6513053f365878da315fd36be57e8af71a822b8a447c7a31f9a50721b1c7a91b5e42ea106c0e91169003e1b194a1041a1e7c3d185970b3e1f4c3ec8d2d282e025c00786f303fe3bd210dc88f0435003e1b194a1041a167c2cb848f00f6123426d9417012e1374007946d0fa61f641f4842f021605649789494a8db027404f8d2d02ce194430987fb038a3c343ad5417841a165c247807d00f634b42cf879f06c65284a3686ed0de6505c956546d86c608342cb8d2d2942167c247807b02f6184c31687a30b06059c59f87a9130a33ac587904b0ba928c67398fcb145908361b194a1041a027c0468dc10a024f7a106c20d06c65284007816728da1b4c518848727bd52460658040946352842478d2d00f6183430a8e9502f653d400d864f14621d44a52546d841a0d8ca50800f02ce3e0ca6e94df0db6515c26794c90cb508361b194a12956003ca4886d309b608342478d2d00f651b430a549186c65284007816729221f64a4c9381032a136c74a8f0f0db55246a4883632942123436494958fb20fa49f1549186c65284609436382ce52541b1879f0b2e123c696807d0de64ab40ff94b4a82f05ec863855d0c25302637682e90de50d8ea4a800f02ce3024a6f86d329c25244a7a848706c6027c04e81cd038607243af94ed1ec6505c82288110dde0adc1598438a82f027403f829901f6505c37754ed8d0242f43778f3d06ed0d8e00794951812537ca70949129ea3ebc32d80a10a0e1bb437887a10d022f8c14c82b706c616f4a604363a83253cc1b194ec8063005490e8e75002e00c49a454f59a3e123c696807b00fa18540468fb500363ebc32d94e78de2028414c5491a92a3024a6f800f08ca5244a734e3d9a0e38f2a48c00f292a3024a6f86d302ce136ca7084cf09b23e04a7a84870ca253dca4892cd0bfa3f74a76921c9fbb1d447ee5491801e525460494df0da6136c26784d91f025384328816729ea121c23285c329fa01fc67e816708ca321c71e875105fe0a24a484e3d802a38f2a7ec0fb0f52261c6438e3d0ea253eea658098a9ef1194a7b85bd29f3338496654f78b8603f4082807f0f52261c6438e3d0ea242f404c4e3da43a) (ReplayFast.packedGroup 6 0x3c24a23832d076a081c74740238046042c007816712820f8c5d9860d0c224bfca508bc702ee0eac16084d92a2a1fea26cc51f291e141c00784d90d02353462644d98a3e523c283809917b23b4c37743e39282008c085800f02ce4f0426c83e307c21f4c03f87fd0a3e507a26cc167001e4f0426c8941077e11946af941719aa2594010898112b219b437c868d1756267c3e24d5f82ce003c9e0810b1abe39149ce8ed38cf253d26afc167001e4f04011810b0aaa3a8479486c5074e1e924a0c10b001e059c3ec894125fe0a3c5c24bd9a8b63ca24a0c167001e3624085894119aa010c02094db0c2a455c6af49419282059c0078d890046042c5ec8e450c2a53d433c8d5f9da61bca5ecc6091e520edc362832f29e925060b3800f1b121366011800f0d963ca472289590d9a250435f896508ca1a9c4bb82170d3a250c610809b01320104021810b295218b4046948f00fa01ec0b38f20804713646af810b001e059c5ec93c100463c8c8598465273a147c7a193c127263354a8c4f239abe008c0b3800f09b22f649e084651e463a843ec8e452a313c8e6af802302ce003c26c8bd92782042c23292031e46391478f86ed0fd61f6ca8c4f2389b2357c0118167001e2f649e084650c121f641db832f2a31008e0118167001e13645ec93c102163c8a9e0d0190c123332791cf2321671e847508e4521653a863d086091d413c8e9ce851f273a182419383bd051e3c8a011c4d9001e059c6c48023290a147c7228a389e433c848abc7a106f13c86a35938f1a164d226c4c32d1e41008e5ec84d9001e1a9c0b38465004619ac3d083b5076e3dbc375817922ae25fc4bb93c112b1008e5ec84d90216003c3538167004618b46c48609076e54861978f62a7274e743048ccd24060e9c1de828f052a01fc0cf8a39272651228b7c72519150e9e19783a7013245ba6c4ce45011a1bb48ab897f12ee25f43918d88a9b718245d7539d8c2a0eac3794ccd865a33329c9c1cd01b53356328832f02f2446ca244bd989b2042c00781671766183430892ff0a0e0a3c66a8bd9076a0cb451c4bd9978e05dc5ec4cd589b2003c08592ff051e357c0b386d507aa0ed467494810ef60b1a26cc4d9001e4e4c1ec880d0fb5136666a862d2726357c26c94db03c61194a9086cf16864e745a08b3f0f52548ca82ce130f52261c4c68985131e321c47c8c211c92448459487e10d1a275416d8705005228bc587950515d9548e4c3898d130a31e45f888f919d61f148908b290e0a28bc59989eb161e2bb478282d51a82402c0628812aa43003c0858cd51e1218540b88d5f29b60cb40b384650db2548c784861502e211941ea952099ab003ca6d832d0216059c66a951caa3f080c1b85393801e042c0b38d5f29b613649c98f090c2a05c436980b10c5a0cb42328b412a3e506c1df9523876a0a2ca90c07f090e5232a8fc99718422d0ca69d4430fc14e4e196951d05160ed415e86d5043e1b4c26e87a5040609ca26cd4db0216003c0b394ab02ee547c26c86cf1e524e4c00b8747052208fc18282f089b3547c6af86d909b2534ca4e949f8e8e201ca4f54d38216059ca69551f801e042ca55817729b60cb46af81670daa534c3278bd8aa3b1834308851f02e201faa6dc10b001e512ca64cf09288d52fe0bb83bca9471b0436194bea943042c00792ff29070f843ec54179f06059ca6484cf0961357e0858d5f001e501633c8e8ea7f315646c6c67d1b19357e085800f29a24e040bc8d5f12f54f3659f8aed167a1ea44848d78a77f15642ae86bc9ac70cb46a6c67d280a093400b49c9865a3fda085c00f02ce1e8c2cb859f1a5a505c6a6800f1e82165c6a6848d09b61ee42cb8d4d091a1b2c6b18b410b3e4fe4a7a94070d4e123c03e86d1045a01ec08584dd09b64f34696940b0f46003c0b389c902ee0edc30983bf0c5a2d0c3e293a9a886383a4e4c59f0f464ea421781591391358e6a68597091a1b2c9fc84651ac6384c2cb940716524efc3465417a03242ca9d4c7a30f3e0edc7978607275250129fcc6c50919353600780b11a994f5613582f0a1471ea44c68bbd0d422cca6a6d0a30b2e1234247850f1a5a167c00784651a9a1b3c9ea9019282d4f568518d4d0b2e1a9c24686cf08ca518c9ea93bf929630fc7e64e3da9462ac26a6d0a30b2e4f34696940b0b3e1e7c00784651a9a4fe4a464d4d8b2e34b42cf879f08ca353480c8c091f0238f44bf4d4d88ca384c2cb8b3f280e3534a3150a3801e02c42cb86a7091a1b243608d2d0b3e003c23294db203225fc4bb8959130200844a087a90df2428c4c34ff78132026c04b94389e470f5c03f4ec580fe33561ea92a4999b0a5c1de46a7801e059c1908ec50d4e14ac2de92cd23c63c8c0f446a79d8a165c007832102ce119466a86a71fee136c2dd87b31e52122ca5483610f4a3914046807d03fa089c4bc809912b2260404d898b1ec61b1c3668e750fea008424e87230df233327fbc00f1d8a165c19085c301fa3fdc3d293a10cf225ea7fbcec50b2e170c07e800f02ce520c79494a929423d8c3538465001e3b1466a85972446059c2e19483295218b479494a120324efc3668b43161e38265358a2f15da2ccc4f58a91155638247fb54a18b2e170c07e83210c9e5282a41c1050642121c8f1807f076a1e94145828f0d051a9e0078ec50b2e)) (q (ReplayFast.packedGroup 6 0x68fd8d19074e008c295848f23f62e3c2328001291a2df415b91c8853b2bf484f8b0c80030e9c69680230a56123c2ce819123f6185c310801d1d3e11943ab817b013e000478f948c80030e9c69680230a56123c2ce819123f6185c00e86210eae05ec04e8b8f1d3e00045be82b727b1000624886cf091e007c2328e13053a518488b8001201a1e1c105869128c51d5e1d38d2d004614ac247859d032247ec30b8b8f28163a7c51a816707c252240bb87790daa1d5c2af801905fe147a3bcc3a71a5a008c295848f0b3a06448fd861702ee2e3c1f08491281628d40b386cf0ef21f5266acb37155e2cb46da8ac68ef31de47918cd4a3f70e9c8c8c0230a56123c2ce819124a52d6e2b78ae2875b510c5a143a78322059c1d691910322008c5ad861b0c3a165c23283a7001e007422a84570c2e05ec04f8f1f27290e9e0118b5b0c36059c23293bb259a0e9c1478b7c96b70eb40c880230a56523c00e86cb18e63ca4966861d0b2e185c5ad8e8f02f6027c04e94030ec251ca5adc3ad0d963ca42cb81910c2e008c2958c73291e4b340b38b5b16fa302439d877b056e00640de8432875b008c30d92cd0b2e0644295816708ca0eb43698483001e47ec35381792a320cb41458f45076947ee30d92cd23f61e84340917502f254628fdd2cd051e522430285fa875b059c1d6819123f50eb6011861b02ce11941d686d30906003c1d3946887c708fca7743a78c364b341d387a10d0245d40bc94f4874f522414786050a0e0f8c8ba83a707713c8e14394868d4f185c1f19175065e4e7a1d6c0230c364b340b38465075a115422b84830d4e2d0c59f87a9130a308458786391e4632d2353c30d16fa3e9c15b8434875b008c966861d0a56059c00786a7290a3d141149417076e0ed40bc83aca82f5204196832f17b2026ca4942299e8a0a3c6c4822927a14f2e96686f30c0a4f2a9e8c30d1e8a0b1a9cec6c5092148062958490a16f2ab45a38b2b15b62b14549821706f622f22fdcf45077106460c88d190bf5328e6518b288bf717ec0b38191216e008c29592010c5601e40ce81a3283e1242900c5fb004616dc75d81908bf706442fd8d1990163462651d3d1172117ee85b8191004614ac0b38fad0bf6123c74f84910c56007c36886c500f251f414d8ca3282d17ee01181910bf616f4966939d288e1b1c900948b2851480601192cd273a115c0b38b7d24020adc159865b038610caa23c023259a4e7424190b71f5e511c26c539d804617fc0b3939ca88f008c2fe8b5b0de20a3c007539d801e0f8ca909174a16f0644011852b02ce523c85b8803273942de01181910a561b2c24885bd0d9a31cc2fd90b71d1e50a6a8793e2a16f008c0c8852b0d9612449668c73291e17f40b38b5b16fa48047d3877b056e42dc32d52a58c9e194497280188323064495294d0a16706b48c64191a54a008c30d9445254a008c30d94290322187429581672166193ca4e9403293d42ce24190b30d864f8c98184bd0b9a3f3aa22d4071682353c59f542982ce008c2ff92cd27970c9c8ba4f239e462d0a952c19108ae008c2fe846516b64804604872300324a949e553d99f4e1f529e5c6510c5a4f2c3f0944f13554a960c880230bfa115c6049201003219440e18b7d02ce4b3430d82b705664a949c9c81108714a960c880230bfa115c604920100322df496682b3056e070c0b38fa7087106460118167001e0644295848f0bfe4b341f19175065e25ea1f1c32d05160ef20c8c02302ce003c19385ff077a0a3c9668d1e8047008c00e859d08aa115c1f181910c193b4e2f0922287c71f6430a808d0f4a0ea47284191a726008c22a845702163b4c2ce801d02ce0f8c95294ab0ca23ed4728807903224f64a0fc6d1100a10e41b587f4a7b352ac7da807b0922507ca5c52a587c64e4c011845508ae042c76981672852511422a859d08ca4a9436886c50c5a53045a194d32a1e4f62952c09d25495116a1494170da25112a0bcb41003e505c3628253247e4fcaa0bc4651682501c24893e300fa0c7c113835d077e505c3e2542988aa167400e9428a88b1b1c26cce1309b14f7611293dca8531854a4c941f9f6a1ecc7b953b3a7663a1aa0bc99d1daa3f32a09c32107a642929ecd40713564f5675f8b2927832b0c8268aaaa14b42941da4bd99e8a2f6403f5393804611541f18ed30b3a00740b39392a73b193c32887f50e8e00629c9c80f2725287603d8a1ca72718547b98fb4a54b504c30a515795d22bec5859431164d3b4e01184550b3a183401184550b3a00741f18ed30c2a0234a1450b388ca2d0c31693d91e472cfc5a087a92a0a2fe2790cbf10f8d3b4e1f1802308ae11540b3810b1e423c8c2ce8455011a193c00c801d0c2a3ed40c88e511da6534424186da9e473c8432794030046167422a808d293e0062790c16700460f8c2ce8455011a185400e8e511f6a064425e4ed3860610ca6afcab9042e2a826a6d4d50db533563c39481076931361ea8bd9850e53825e3c7331102402a4a0c5851a81147e14393d5058d0f8ea228022840f153c2ae879082171674046920318120062011c10b001e059c011820707c6512c5e3951f1d1d13665998b4315da2c3c59e9443253633021f1c00f040e042c0118f090c2a0ea40b394c92a3e1e92103c0230216003c0b382072896547419692a4840f) (ReplayFast.packedGroup 6 0x320c32f82af0e621464a4946a7a1be1b6425c87630d4e271c5058a4715621ea44c3898d130a263c63c8eff17e252745de8c211c921f0c65b8c830e0a524a353d0df0d4e378481846a7a1be1b6425c87630d4e286c58289d70f52261c4c68985131e31e4643949d177a30847248eff21ce52e46419492a71f320c82787e49a8740cc82746a78f521a9c1c0837d0cda437c1a88987131a26144c78c79190e2fc45de8c211c92334c8f887e10fca1c8c1fa8d4300f601f4287938f0d0219fc4ae8ac9152e260408f869a9a87437c353837d06a21b643b1898518421f941fa8c83131a2ef4a5c866d23e2263c72484b91a862b24a59930315be12f4a288f5d03a2211c3339515921615c26a1c985184226345de866d23e2261c6438cd3131e39245f88c79293a2572353c6d90972437c33687ab130a33ac4c38c8719a626345de91f119161cc43978c210fca350c58a8985184219b44c68bbd23e2261c6438cd3131e39245f88c79293a1a9c4ae54dba3c60c84a51c3b7076a05c4a5150df9a3a536c9db42cda1be1f8c16682d704bd53be107868b0b5e39940c78d64a9b74ee436c84b90ec653bc4e38a0b148e2ac43d48987131a26144c78bf1293a2ef46108e490f8632dc38294daa9df1ea49dc94ef0db1536e31e863f108e536c8a055058ae219a2a77c763207e263c72494c9130e321c873949d131a2ef4a5c866d23e2334c4c78e4917e212e431e94e18c7e2d8c4238b7f29b7242c2b887c729a3063433449b98cfe26e2a64c0ad015219a2a5cc2350e624912a28cb0508f25142a59d303063e100490a83b529470a3c03f54a1851e42f45be898aa93b2fc48e551f1807a00ec35146a78cda261c64385cb21ce334c4c68bbd17e2085c7af869116fe354c41f847111da1a9c84691f11035521e525837d21ad13d6280853086a31b643b1835116522aac9d3948709ea313c4c28c21293a2d0227acaab0f560e04548831f289613d48c2549d96661f843988c8313d628bc53584b9130e263c63c8c8717e239248738eff2396524e0358b7f291f243c5b18571291747f43334de588ca379400054879652384c68e9486897f0ad425f54878f5226146108aff168227ac5178a6b0662261c4c78c79190e2fc472485cb12b9350e85d92d70b0a06dc06185d1011e41fc46c831b07f525763e18eff120a4b643e346a7801608cc25186a28b9711e4381868c8897150c2e5844b094513d6981852d00010d4670987630d4e1f045358a2f13d62ca45618aab2042085c1be86f70f56003c4c38c87191a1a441a8851b15fe11c440684f5053e42745c78ad907b21f6a27ac37d0e12255c4ae884301d613d46a1834c86a3186c86987d901ba0d42a42d0d30bbe44ca353cb411c261b6425c86a70b4629ac4f58b2915862aac810837d0e0a1c0c3d58987130a321c5f88ceb27a62c3c31c8f5f00d60a0ca3ec8e908f548be487922e8d4f384c5358a2f13d62ca45998ac315562bfc1be9021042e1eac3828703130e26344c28c8717e2323462c8bbd27a62894142c9d108e20df47af90c3108620fc454881b050a1a9a82bc72f20ad51ce9a28372a8d70e04548546981fa434aa30c98d289f39bc59e906b0ed551360b88994a897177c5aa5449823e0102a23c0ff06c950a6339869e96ab165c5aa4131a7964b34098541f80922a628e4c597020a4722a0bc0df20f1502e1588ad695030df41c08a80a8070eec3728e450c2a1e8c2ce83bb076e0a5c1fa944c85730f5415c83b4a7b305c49eacf4526a30c9c9a853cba59a34a29ddc6510c9e4eea772c8071dca50b29ddc09926954e7ea248bb2a513193c944539d95e6127458a43af875e140c30b53958aea1e4296fc41525bd4e4e0bb80169aef0cbc6bb525f864e0eea633d3a718cd47ee2ce91f98a12118c376855b1e3d472696685c6a35b16748d4c6110c1a05c427e807ea32305e45d99175076e185c96681a30a4218aa8a7c597259a171c7dd85be970b10045c24b6996d2026a898c015226137ae2c28deaa22f1e8c1de50b38e7a46a2791c5070e761bb274fc40106ed34ee96687c70cc60a7c8594d2d87961f1a426c7e50fc20b6c96687c70cc60a7c69d47878b7e171c08185ea8ef345d496646a7862e08cc426448f8a0600620c8c07d24bd059e62283bb05ce0a6a011cc6d202d003e011852b0002003c3628191273a18742cb8f2902ce185c247925b0d4e46b43fd46a78002003c36280230a564e7430e85971e52064430b848f24b6122c00e817b037a4b340b386a716fa0adc3abc2b308651a9e36394b2891f000400780230a564e742cb86c5091d0e9e9ea899c801f059c0008191074e235c3fd94c30d5a1d4c94880230d4e003c2ce80190c2e07144b446a788aa347c2cb861702ee51c222ac59d003205dc30b43a78002008c1d3861b0a5612443648455001e2e3c232948d16fa0ad48fc445580460e9c30d8b8f0a5611946968e9f291252321d3c0010322008c2958167074e003c00e859d08aa185c0cb817b00fe06f43538b7d29460adc15993928d4f14ac2ce84550c2e065c00e817b037a511436193e3260612f21d3c0230322059c8c88597259a1d5c30291750d4e1e841d34757a322165c000819100464b3430b81790eae1de422b8679229d1de6a4494448eaf46442cb8001004614ac360848f98e63a3a1d3c28f2795))) (q (q (ReplayFast.packedGroup 6 0x47c431690b319ca18ac28090190de21bcc39d873d0f3e185c0bc817712ee260c4c0925fa57a4ce2672c1710346497a0f5c2290d9e18b43d48987190e30a45f89127216633945d992ff0f3e516414b81eaa8b34a2c28086f2a16719fc2848f2321661152672c229061e19b411486cf0c5a1ea44c38c8718522fc48938985184221c41e99459052e521c280948f0b3e3392a47c979007e010ca1285c0a90f0f4c190929fa53e01faa2cc32125160ed428083f50de21c8c3f1528b86424a2c03f512783220c2c1d08c53224e2bac57e8b39158211dc2d387c70b5e0d1484c5127851e01f43369126a7371a0410f832d2735449e7a2912710e1500e3cf860129114d5e02585190995449e1638d770416087c2e0897887430f6c185828f044a0b1a114c2290742449c1148b3f04524d5c56e8b4b07421e043be86f7155e2cb459b8a7313e61b6425c87630e1e3b2c0c194f30562500c0e8945927ce2c0aa2cc66d0f860d444a3899713422dfc6108e49121a19946418570a8070f9c21e535784522cfc1d094871d9536560d6866499ab0c848f1940287f72e3c1869384874334741148b3f04520feca1086d904520fec5578b2d158e3654a798c6f0b462d2c59b866d14e627cc25c8f45074226ac4d48ebf17e233548738f5f239601ac474847b088a22241898401294548d60bb91752795437e7b5897f0cfe4d5a6cac22907f62b1c5a58b2d166e19b45578a73146e27cc36c84b90ec62c0ca798351128e365476a8ce71bb252e45898585250616942e88b9b22ca1f940db907e9ed71a041968f6a9b2b24dc4ce89ab1ebe320c3f0806b16fe1cc4a4744bd865e46421fdc2291696003c5968b370cda2abc5398a3713e61b6425c876307f631bca258a9521be2b74a798b13097a26ac4d489af1d7e37645f88e4921ce52e481992072396243e0358b7f121e3652903c72f09421a7a6cacb630ae2365225ed3030fca0fd418f8fd3097a0d7c0f081bf27e20274a5850df98de0c848f194db0d4e141c39d90df28b10fee1148b4b165a2cdc55786d916060fec56e9207128e29cc4f984b90ec62c4c9418c830cda0d445398a3713e61f843f287311a8626744d08ebf1c925142903c22929e5251e8738705128d0fee19083d329e6481ca6d8b6b076a14041fd8177052a19fc7918018a40f2c0c5a58a7313e61d8c1fa87e525062c4a353c415082644c21fdd01902f225fa1a8c703128e172a114c6d906a21a9c1fd8aa704521bdc385870f1d962cbc9f38abf06fa1eac4c38bf114ba521c56a422987f61b641a886a718de08a430d8de1246a548a114c3fb154e1a9c1a886d92a422afc158837d15aa1eac4c28c2107420fec5539521157e0df43d5898518420d4435382b115aa1b64637862d240e1c8c3f183f5045254969669300aa430fec1a886a7165e289c53189e30db231bc3d48987130a263c63c8bf1184239249dc8eff0fca0fd4a6d890515a95316146941087f71a9c62786d906a21a9c1fd870f1d964f9c15894c5290e2b5aa62c6d927ce0ac437b866d290e2ad48108a9ca90f05c41eb9350a7cf4b342cb91c9020a4f9a1fdc3fb0db20d443538c6f290e2aa4a6282b115822b5c1be87ab130a30841d054c59672279c5158a67001e33f4a258bf1151e0e043d58985131e31e46108e491dfe1f941fa94db120a2b5aa43c7630db20d443538c6f07f6003ca438ab1298a0ac454e94e19e8a1004a1343a18fc21f9439183f5074153165238a0b138e12e43d48987131a26144c78c791dfe52745de8c211c9232dc6419493053e472403f54878db20d443538c6f07f653843d48763097226344c28c591842521c3f087e50e460fd41d093eb131a2ef4a5c866d23e2261c6438cd329890e866378f4529460e841148d890f420cbc98086ed0a123d8aa70c7a9260626144c78c211c921f941fa8fe5097953164c38c8721ce52744c28c211906263c7248c791dfe524aa50cf5f170139fe96687c7051e0efc67443fb8db20d443538c6f07f64eda637c70d0a0215e424386190a610fee1a886a70c5a0fec38792cd27961d64683866d1bca434a1fdce7f195e1ea4007866d0db20d443538763130e26346438bf1177a334c8f894b9294231bc3ef869f207e439ca4e83fb11b318e452d43fb8a8606ec04788d91a860feaa59c31d20fd31be336898d177a47c44c38c8719a631645f887e318de0ac49f59487156a439c7af863f20ad31be3f18723131a2ef4a5c866d23e2261c6438cd3131e392431693ef259a0a7c81f94c918de2fc425c949d29c152867a292070e461f8c1fa9427864e528a903cf450c5a481c1d09301061a0a3c85e942687433d1496690df04520c341d053ef9a52314ca3490d3298a4fba903c62d23c60c8486f9207260218e4a5050dfa59a0a3ca5986f08d4f1b6486f86a7164e347459c89e71456299c25c87630f52261c4c2898f18f22fc46108e491dfe1f0c3f087e508da1c0c38282db29251a9e68e86a6a46b3d0c91a551d8f52263c724898d177a261c6148e650cbe145ca90951caa470ac456a55218e5e547e29b869eaa3b2e3c2d486630cbe0a7c74054b38c0a0eeaa28c6630cbe47f4423890b0ae211e428c868ca723528c7b293909bc340343ec46a7a1be1b6425c87630d4e278c5318a27165e1ea44c38985131e31e477f8bf1184239243e187c70fc2) (ReplayFast.packedGroup 6 0x527461089a31ebe4e3a88aca6713ce2bac5938afd16722b043d48987131a26146438c2917e223e461091531ebe1f843f282db222a354c44087330a8a14ec9465115a31e1e5c88342ad8d9e0ab45748afb0f52261467590b392822c2a156c6cf04aa1d8c33682ad12bb2bcc5828ac90b82086490442ad8cda1b3c3b187a9130e26344c2898f18f2321c5de8c211c92334c65b91f1190640c48598871184252745f88c29190e19b423b85c11a8e0ab44ab895ca167514457149579ebe08446a9908d110e24a619e85aa853b3d14a1341eb806a08a43678763053a255c51d8a7716722cbc5798b0503d62b7c3368ea90b821ea41568985131e308472487e5227a24a483a870892af0a7401a82290d9e42cc4ab8a671456279c5758ad70f52261c4c2898f17e2308472489a30fc21f9416d83f9231a1f1a859c3310d9e278c5318a2715d21ea44c38985131e31e45f88c211c9241d44ae4957866200d433687a9130e26344c2898f18f2321c5de8c211c92334c8f8903112ad35964d18d4292af52745f8895c853b08a4367829d15e62c143d4898f1c9226146108b2f03d62ce433685c1055a29dc51d80350ec63aa43f0873120ea1c244ab88471a0f47f4331429d845200d43678d651a0e2bac57e84770539359619889e314c6289c3d48987130a263c63c8bf1184239243f283f529b6143c4ae4d07806a08a468387a9131e392481888710cda0cc42e087a90052261c4c68985131e31e45f8949d177a308472491f112b9341e11480350d9e1ea45718a53142e19b43b18987131a26144c78c87177a30847248cb7190651425bcc477190e30a45bc488b8b5e169c0758d64806b00d4a7943a18e1e0e820f3c28f1aee087c4bf4035806a2ca401a8b4103ce00d4114888b0f51283e2cb85be9117384c4c38c871bca1b3c445898717e22b6450789a38e0a268a507c985184226345de898717e229ac51789eb16662b64a4e8cb70c7a18fc8198b8091172614610898d177a261c5f885970c5a29ac51789eb1666527465b888b259a4f2c5d9860d235205c40bb897b00fe13e400b8305047e341c5619153141d341e11090d302064d9a445c88b053e2614610898d177a261c5f88a6b145e27ac5998ac3293a32dc507c63d0c7e5282445c3db073f08946be41e7806a079c59441eb9a0e42ca0f3c03504521b3c0f587a91682384c4c381e71c26261c6438aff0b962614610898d177a2fc46148331253e18f431f90330f86336c5358a2f16661c14a8b41eb806a384c11486cf0f522d044c381e7130e321c57f85cb17e230a41c483310f86336c5358aed26ae1f1a0f3cc8718522fc43e38aed15fe2b0c5ee8477068a16ba01ac0350dee079c6a78b2e83cf00d4765870f0dee18b411486cf03ce165c96693cb0c1a064c79490d283cf1ea44c38c8717e21f0c8594035a7724a1400781eb0c5a08a436782550ec624b401a8b3915e62c1433685c10f52261c64390b3055a079c198920883cf2c145798b390cda17043d48987190e42cc156898d177a232423b8adf14ee28ec4fb85ed0c7a18fc732879b0b16222c0f281e7248a1f7c398839f072e21040c49114925b165c96693cb0c1a14043ac90d2806b1ea40f58987131a26145f88bbd184200d43e387c3055e283a01ad28503d618b4114892d006a167c308860d02de4bf201ac6cf06624a7c31e863f130e2fc499e90330f8e1f0c1df82af0e0600d2947c6811e464a3c00b529f930e2fc45668acf15ae29149cd87c6925b07ac942898717e24cf4316892d0f8e0c941df94590a024a7aa2cc3250b3e185c066835ea7a3082c477533d803e19fc99e492d83d6261c5f887c704521b3c19887c327360f2438182af077e18f431f8035806a236e1919150806b2614610898d177a259401a892d11b6545a9cdc703130e30a45668acf139e293c9abc4770b5e063c96c528f8e7a532a942c1eb04524a3c5978ad50f52261c5f892851c762afa947d28f207d368633f850908c6368477d528f83d60a7c114928f0f52261c4c6898517e22ef46108a0f8f8e1f0c381863d0c7e339471d83c91582292c4e58a0f2a2d33964e78ab51426293c6728ad6a51f1ea44c38bf1250b089492fcdb71af9087e10f828d058d48264fb8a3b16722bcc5828ac90cda11dc2e087a91cca08444c3898d0b16162440d908d18521a1c47c895b106616bc38480e926ad449e33f8509136907ae31682290d9e07ac37b870f2a4a1ea44c38c8717e24b8459790b396722bcc9478b0483d707ac9dc4dab8a0240620f5c62d216608a40f59525051e36ac59c87a9130e2fc403e87c7077e4f446bb821f12c936ae3169525051e4e6c316952507420a3c14f90b31b560f546bb4dab92ee00d446d892d130218f431f87a9130e26344c28bf1293a2ef46108ce59ebe545a0f5c2290d9e1ea44c38c8718522fc40f58aeb15fa2ce423b87c70b4e16bc1df80dd2132082c1a28dab158107ae11486cf0c5a1ea44c38c8718522fc44c68bbd224e261461090b30cda47c40f58ce525fe482414b9284a4131e8c3cf86ef0de61c8c30587e307ea0ef2672c7a9131a2ef433691f10c5a42cc6728297052a4a1492f862b0a02185c0bc920914714a162cf903f131625dc95e8982a4bf06840b886170a0e46444bb89831302025c92f5191865e4644942801499cb1ea44c68bbd0cda)) (q (ReplayFast.packedGroup 6 0x2fc43748e3b15951ba601a8b31167619b45a692850f52261c6438de5131a2ef447b8b79251a434c0828b430dd20f94496528d8b2e19b430e92cd07ca533c5a18da1262d4a1601a88f716f22b845988b3b0cda2d3436c82b124121ea44c38c871bca434c0828b4318de4c0c374cecb0dd148c62ef9222a41300d41588597169e2cc459d866d169a1874966830d07ca1ea44c3898d190e2fc45de8de50f862d0c37b8da1142a53144be48f7806a2de45708b4f16622cec3368b4d160e1ea44c38c2917e238ec3e388f7159546a603f9115844a3e4247bc3bf21be1b3c47b50df960e2d343d4898717e240cc5988b3b0cda321c2e589fb14f60f1c6a988eb0f8626345de8c29130a28fc36c8ab3097253bc9e28471211e08cc18d8f5b198e440c2a285850945423e846937510252de601a8b7916862ecc8478c531e8a25f43868daa96f300d45a78b4d1ab200d45988b3b0cda2d343d48987131a321c5de8de5168610049a88d890c06065c0bc8da114710a165988b4d0f52261c5f8866d190e172c4c68bbd18b226145658a3f13f629ec8a98b7915ea1b3c55993c3042e0a1284dcb3b0cda187496687a9130e26346438bbd1bca2d0c4ae8ecb051e426c1dd48f795ea23dc2e0509b8c0a05e4a63897c8dd3165c30685011a52314c00793ef0ef61ba486994690eb250444be508f9766314c4be8297065a36241dd81c702e23b2c9474e7f865a0eea353c1710c2a155435383b69b3f0b9c1db4d3b8c1a367c3094d27850e0ed2672c61b1a4e48c43e98cc91b6606549c090d299ab1c5c1f587da995f321c646909b124d2956112827291df372452a4865a1d23714589484d867a22d201acd1d006907ae5c7861f03d52106568831515751e1631c8ae4855b2094478844a8453146c38441eba01a0e7a01ac1eb167e08a4367803503d62ca45998aed161e127478287a9021e26344c28bbd1842331c3f2822f18190a763828d9305561f120f5c03504521b3c0f58597053a27cc51b8a73166e2cb45788b4b0cda3aa41568add1626127440c8841135626a475f8ce71bb22fc446487851bca463c84785d9134640cc3c3873116fe2b1c5b181b1118d210624e866d1d5229cc51b89f30fca0fd43c2891f129e39fc2ec4819893a4b3414f8819135626a44d78ce71bb22fc4724908f0bb21f1c33187310356463240cc49d0cda3aa43f087e51eba1cc43c28841123e24d443290750cc6452c0eb904e8c1f0ca43074785990e2fc48c78d64855b0a7411486cf15e200d45a58b37165a19b47548a73146e27cc0f58597055a26ac4d48ebf19ce37645f88de5231e25743c28b130f0e423c6a082d5158e1cc42c88f5f22a620fc6a9881b108e078c0d3897f273e3eb45d94785a59a1f1c387830b077e079a156c29d03d6165c01a82290d9e1f843f2872307ea0ab40bc832f097a45d47d692cd273e23bc0e68e390bd6283a156cf6b0b2e437c4bf870f1d9614249669178853b07ac2cb803504521b3c2f6829d13c6298c5138b2715d22cbc3d48987130a263c63c8bf1119230846758e491dfe1f946419075109a0ab456a913d209e20641e387c50dee0a8c0078b0b0f0e35047828abf0f36457ca6642ad853a2cbc01a82290d9e2ba40f587a9130a30843f283f50fc21c8c4c38bf1144e298c4f1898f1c9221342cb88ef0f090a76657829d055a07ac01a82290d9e1f843f282db0f52261c4c6898f17e22ef4724903119aa339451589e716722b5c7ae9033134641d48a04ce5931e3924818898d177a261c64387e507ea165c3368de50f0e4454641866d131a2ef48f88987190e334c5f887e5293a359455a8ad122a63c140db8ce499ab40c45f887e10fca0b6c69d8c870fc21f9416d83f50cda334c8f88cd5222b2c5424e8f051cff3c646634d3b9456279c69d8b3899ab40c45f88d3a853b32bc0f5803504520a7459c866d0f52261c4c68c87177a37944ae87e10fca1c8c1fa8f6b130205e41979175259a1e124aec5970a1236840b8861d0c290a760f58597006a08a436787e10fca1c8c1fa87a9130e2fc44ae88ef05391e162cb86cf061e1e1450785eb1e8a10cc0a690d2853b1f941fa87e10e462fc44ae8597061e0a743c2c70d0a024abc29886f107561e1421a495da59a1c3c73f4957815a029c52d849d099123be0008f2922f23b2a156c03504521b3c57982ad0d9e2b345298a1713a633dc49b899d109f26ac8198904855b08a43678af315d607ac01a8763055a2adc3d48987130a2fc4a4e8c2122a63d7c4e98a53142e320c3f087310f523264a4943a19e8a528a156c5970d9e0e8496682ad0e1a003c3c342ada59a536c945807f0762472466a800083d700d411486cf0bda07ac4f98a3714e62cdc5968af116962c0c3368ea9055a2b1c427891f160623bc578484f88ee19b46438bf117ba172c8a98f5f0422354c41f8d2f211a13cc49383191036125c42742ad96962c0c3678af1055a247c477c94116250ab6581866d0d9e2bc423b8c8718522fc45ee820b0f8e16bc1df88ee83d700d411486cf04aa1d8c0f59115055a255c5978ad522022afa4abd1150cda25748d48957159e440455c4d4384220b4a4abc66d1d5211dc2e087a90052261c4c68985190e30a45f8949d11f22ef46108d47224247c43f2870512ae350c55a51a993a6285c5298acd156e1ea44c3898517e2) (q (ReplayFast.packedGroup 6 0x2b6a000c001167e000459b8035168a1c9433680f9158e1b4c14e90e9162601cc3888b6f123a177c5818585022a4f6456e491d800203e45638b370cda01cc37b80350daa1b4c8748b450e4a01447ba87e080e72c4c01a86d50da60a748748b37168a1c94028800f00e6177c5818585022a2b7405881e787b22e3c184940303ce19fc8fc4073962643a459b8b450e4a01cc5078b030b0a02c456e81159fe2416a039cb1321d22d14392861b0c3e2e3c58185851d0e124c272856124aa15f44ee8551126a1bc47f8828f15b9000601a86d50da60a7408a8b33166a28ac53381270972000426f85df09b61ea457e93b7161a261c4c2898f0b0a30a46108ceb1c92175448e810f00e62dbc0ef8f3301ba22d423891d127fe1f848e681b7251501ce27a93de80032cd40288127276e2c343d48987130a263c6438c2919d6392448e8073000237945b7879703be38da039ca0f15fa42ec2c2810f0ba2055c24981d100e524764f3861b171e2bf414f92fc822b00d436a86d300a2045448e86f71289247648e81150e4a00d4369898b0bbe1ea44c68985177a30846758cbb262e08bc58786390b4a1f9c0878c0c931700d436a86d3022a247400780511316283c57f87a9130e26344c2898f190e2ef46758e4914022c3c2b0863918ba16924c5c115006a1b54369829d00a21c9433682550c3e2e3c14f87a9130e26344c78c871cde2ef47248dcf23e232ec50085610afa1dc432f853305963dfa48ec115006a1b54369829d00a203e494684df09b61ea44c68e6f177a32ec117891d0dee262c624861f09e9262e39287a9130a30844c68bbd197608bc4c587d8923b1c9448e929ea62f360457b498b971e1c4c184821f04e6264c5be8d8113164ffc1fa811f06ed4bf631c85a51b2e198c0c58fc4a51b00d4369829d251a0f6462483eb07da01b430f8501001e14c42b98f1f0f3e539a946c115006a1b54369805125fa1bdc94652fda5fa1f6414e52fd822a00d436a86d3053a014407c861f171e1c4c18487a9130e26346438bbd1976280411792550afa09cc2a889930de12dce0bc809a822b00d436a86d3053a03e459e811507b23124036861f0a02003c29884df0ae63c7c3cf87d3298210bc7bc4115822a07cc6f94115958a28cc4f78a6f0cda12e4397873116e6177c3d48b0103e62c449f28987130a54746438c2919d640242d287d90dee2dbc6c99257030608644ec8b7f022a2d8a5b9c7310e5e01445b987d916de077c0ac81570202043c58087a9130a33ac97e4b73946629bc25c861b16021ea44c38985131e30a46758e4916e6043c97ec5a516212dce0aa815701ba07442d786630cd211e431f8b72a547177c2df4f75935626b475f8dd91cde3dd24c8c59713214a7e3368d92a51b1ea43928987131a321c7378bbd1eeb1dac2b08a018cda1c946f28a0090932dbc3ec475f8aae1d7a07cc29d006a1b54424928d250a2cfc1f48f75044203e42ce859f13d103e607c943ca51b212401a829d0daa486c59f4849853a00d436a928d1c260fa40f58848a51b0a741f480350daa1b4c25c921b250a1f6437b928d251f082c7bac35d0f463dd2946c7a9130a33ac6108987190e364c5ed87970cde299c5158b35276e2c3454791d10fc24734715928b8e5a0e527bac3e906ba0d9419180f987d21f643888b6f0e263dd407c94c10a1227a27bac1711eea4a2a942c3e90c362e3c310822528b9486e1f481eb063e486a424c7d90dee21246be521b8fb20d7c07f8b6ea41315f427250dfa5464a8284dc32f02f235dc1db82e7051e1014966939e853b00d4a0c87a9053a00d45988e279692389c5a74f6f936a54927a3d2c125990a7601a9419053a3c665958e9f964e1c949dc8df2853b00d4a0c87a9006a1b4c25c9419053a261c5f88b53167240fc6d0c7251d050a7653789ef14662d1c59a81f3162219b43d48987131a26144c78c7917e252745de8c211c923bfc14e9207196e524a637c33d0d212fe67058b3896f34b342df495d87ea3c6211fc23f26b924b62ce859f25e123de3f1892705ae07bc90d46e9852e0822142c19903360d7a0f6cb01129a2c12077cb11129a2c5201acd1d0dd218b401a8b31167619b45a68a3f13f629ec2f68b4f050a1b3c57a87a9130e26344c28c79190e30a45f888c9177a33ac6f280ef160e24b45708eff11ee2b2c18a9153124e402c43a8b171aea3c1416a859122be204c0f694cc91ef2cc494688f6925b2d345988b3b0cda2bd43d4898d177a18b458b8d751e0a0d16117810f1d3d03be23b85c10f8e16bc10583bf01ba0d141b28aca817f02fc07748f78b2e1e1a142c035169e1ba45988b3b0cda2d3436c828515c20ac447b859724121ea44c3898d190e2ef46f28a1521a62d0c0828c6f1d963684981807f1ec60c34a6248f795c22d343d490df17f10a1636c84b9006a2acc5a786e90c5a2cc459d866d169a27ec53d82850b4623dc565821706fa40843d587030e0a261c4c28c8719d61a4458b828320563d1a47bcb31167619b419083d31ede1ea484d8987131a321c5de8de528d2196c2aa855d168625745ea897c850b0e24374803516622cec3368b4d160e1ea44c38c871bca2d0c47b8acb06fa0a1247bc7a9131a2ef419083d31ede23dc303817102f23b2c6d0928f12f923de1e993508dd3347401a8b4d169e2de457087a9130e) (ReplayFast.packedGroup 6 0x8ec1b2814b00a93616533895714a534e600b801912b1334e5948aff15da11dca464c5d981a2ba23bcc5ff0ef1303659390b315f52efe56b8ad1159a4eb46a04b9595fa2bdc7308ae296eb526c00c8d8694031fcc3ba8d8493b3107c90e49b988323dac04c4991a8ae262e2cb86112846171a4bbc4171c8525ce39c87f2821719fc284810a923b01e48e444f5a7ce01fa14ed4af000101ce20886510ff100d62ce89b8805b101c3fc85ff16d500060008b4300022cc459d866d006a2d245a68a3f13f629ec14e86d30daa09540398acb005a1bdc5b781830c4213d458385970e362a641bf8e551b26261c4c68219190e39bc26f8de50b8e44cc69490cb0cb6069c4cc91730ee61c9c78a471b8202264227ac66d0f52261c64383950632162c49344df977a39bc394924505961db2016c29d001e1c6c0008073159600d45988b4d053a1b5458387a9130e30a464684df153203a41bf802d016225ca016cacb15320dfc58380e9136628fc4fd8a7b0c3e2e3c69f85af18920a7c016908d08f22b846ae8d5289bf01cc0008b4d053a00d436986d51f922474028800f27be1f6403d84f5085e137c86e49739b322efa48ecb4916762e3c14f8b070f52261c6148acb1736049c4c78e49130a33ac4c68bbd190e2cc43368a3f13f629ec87285a70b5211c40758b1717ee23dc804839516fe354c31d88d310262d8c11b924491ef3f1485d48d38e521d9469c8b6291170a3c48e8b7d12f901ce0008b31167619b45a6829d006a1b541f48073250a1f6437b928f1b25217e07189d890731bec44547838c36165c3eb87d307be403429685230d4f530486943d187820a945ca4001806a000478c8b2c83cf1c949dc87e080e70a7401a921b0da900060398001167d03e680984a2800301cc59b8035168a1c943368001152a03e45638a73146e27cc14e81e70dee2dbc38981830c4201b41e88b030d4e2b748748b13022a1f842c8858f135626b475f8e6f17b6421c5ba46a78b2e1884980817121361a9c30a832d0a121e0a1e8c1830dee1c943368a73146e0f4456e88390b12162c1ca894318421f843168c530b06217a1cac66d0729217e5398a3713e618b431e863f0c1a1844283816b02de44c44bf82c903c62d9241cc315110e24446a441e7853a003c0f3871b8b2e186c86980b127be0b1e28094c083cf01cc59b8035168a1c9433680f9158e0a7458181e701620b1a1cacbdb13b21a320f3c0731606003c59b8035168a1c9433680f9158e0a7436a81e7058f2b748748b13055b161408a4073855a2ccc07c82ad15820004547837f0f5626146108073276e1f82039c29d055a00d403986d50da612e407c8001058e2b04547837f0f56261c646898518422cd437b871b10722bf45b7818319d628ac533872d10be1e5c3378b0d239a38ac1ca485f95822a3c1bf87ab131e39244c38c8713ce28ac6c78de50432434c9db91331a52432c32d81a71332197a41ccb6f06fe2cd44f38a2b14ce03a44d9897315ae2e341e8c17126a10ab601a86d50da612e407c800100e61bdc12a82ad15862cf442f85a30f52261c4c6898f07a2321c5de8c7f00ce2a4492b8ccb06fe075c0728441028211ec027883911d1217e3368976855b00d436a829d01f201cc37b825516de060c47b82ad0f520f463928987131a321c7378bbd19a62f6c92b8dcf0eda281c65d821104320b2c4219216855b00d436986d504aa0a7407c800100e61bdc5b7818311ee19b425c82c714de27bc5198a931caa261c4c689851b26321c5de8c2119d608446f29257055a165c8699133033e07cc5888d292196185414192070cb61b948dd8adb1fe24ffc2c8885e855b1bdc5498d93043239544c38c8d06fe28cc4f78a6f16de060c3e08b01055a11e44ec83891086451c46983d091ef19b456290f71496272c3d48d93130e26346438e6f177a1db48438cbb054a029410d42c784aa186c5c787131c2625dc5608a8f1caa261c4c78c29191a31fc1634073800203e401a86d3001e01cc709898b166612e45618b3d11ee434c8998d290f5218b44c28c2121dd262e01a80731c26000407c829d0da612e430d8b3312ef2b0c59e88f78f52261c6438cd3191a26344c28bbd184247c46658a9115fe0dfc0748d3f136640e487788ed089501ce007800101f20a7401a86d309721b5412a807315822a3c1bf87ab130e263c6148c8d18fe0b1c47b93de92e70dfc18a8f5d21d635748e891131bbe0aac86242c7951e0dfc4f38a2b14ce186c5c78afd053e03a469f89b30b5e40e48468479106a354c02781d7028101ce007829d006a1b4c03982c711ef01ec03e850109ea15cc78f879f0162539a163c29d00e64f7a156ca6f14662b145498b0115b639541bf80e9062a261c5ae8caf114e30a42c583c313b216ba039c66d000203e414e80350da612e436a82550c36187c5c7829f0f52261c4c68985190e32347378bbd1842334c8f88c49061201cc3928cbb1996373c98b802d0fc232346148543055a18e45448ad10c7e03a41bf90eb13c24342016c28f16fa00b2156c543156a18fc87582ad11ed00b6184821f051e21c448e82c712e625dc105837f005901ce3d4898718522b145808b9b00e5251655a837f150524761478d7680e729bc5198ac515262c041bf8e5501d234fc4c3879b1852323465785af041627641638d5d051e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x165c9984897909e0adc56f8e0919121b34158877f856e3824407877e909f0adc704884f0b2e3224366889726622b5244bc2b70d963824427859719121b3444b93311599225e33682b7101e382442786cd0ec64d744e78a4f15a22a7450993570e624d9c55a9263112e397c54148978c721274336804906f646844a18997112e463c8738f5f107a099a9b3c5971da54d7615b8e09109e165c64486cd26633b4c158530191be22aa4ddc47713760c4c443894312222f749e885aa937711dc1af835d01ba082c4dd528f83ee010a427c2b7101e213c15b8e0919121b3436590fd251e0ac2679c49d19e54a3e15b877f1c1143f65688acf26022b32791d0fd15451dfe36686cb0f720c7c76985e70f3e167c2ce8eef09663034283873b1e461dfc2af4c0d863e4d14a5b484f856e1b2c4f18a2715d2298c56a93b9181a247c6738bf1126e213a769c657063e543c3d292050cfe5242704cb3316824a3c5a182b70d961b3494793311652165c7098aed15b227ac5178a6b161e18e4754881905623b4c5878639093a2aac5358a2f13d62a4470491a108ea250c4cb90e71aca40cc65a8d531356339c6ec85d92972044c423535795a235166a28cc0a6632ccc15b928f0d964c5e57f8aed16522d0c58793018c72371295ac99d0f894a3e15b88030fe61d1c94487f7083e4b6c9b1942c9e0f165c30d8f0693b347e4039492d8c1a4ad430b42b7856e2cfc4ec82b7166e2cb4336802d0daa2b745a280010e9e1d44898841124362d2c94786f90b2e2c0c5899267062a24b4563528f80020adc4ec874f0ea244c4208930118a64a3c3085301856e2cb40168b4516961be456e89d900021d3c3a89131034e1c8c59b866d14e627cc3e1899d133e37649808ac7262e2c0c58990b909be1a7c18d94b2a62f2cdc0168b450df21f0c4ce8ebf18e2082c30c8f90a60300b45a286f90f862cdc4ce8ebf18e2069c18a82110df21f0c4ce8dd9133e2cdc3368a7313e62c4c93284df0d3e164483f4601971e180438994c6a5fb314ca748610a51f07149b5837290bf03ac42f50b9a1722c4a942c5570a19380603d850c93cb186c4c542b7805a1b5494282b70002200486687f30fee47e44f2922d0aae34ea4f2c8011f562e3ca4683eb03d638043d489871852321c561802b16522ccc5358a2f15fe2c3c4f28bdaa51b10743fd528b813e0074281817b0c2d4a1615b921b000124b678a892ca4535214507521b90023f2290bcabf0cda2b028fcc09f013a1d6a7c5c74f1f15467615a8b7c9edf525455d49d99d4600023fcc50713690ade7b782b700021fe491487f705de27623fcc2b7000210343fc51478a0e28a27b7c2b7005a00043fb87f305de1ea44c38bf11e321d3c9b1841f23393c665f894070f853c56a808c1f82421a6a15bc2b7168200b415b8f748fdb26743e142b79e2a000478c87230ea21fb43d48987131a321c5de82b716722cbc90e866d248a1a7c6f2822f092600d484d42b7805a1b4c78a82b700023c643a887a9131a2ef44c38bf10fda1c8c36a90dd228e314c8ce91c917e212e43e387c3078e0f2460f8f6ea39349743e1519da1de1f0a8a3c1910ea21c8c25c8987131a2fc45de87c721660f241e387c30dee307c99e90ef1edf3dbc5318b2b28c61bfc41f88e708fa111c220869e9edf3dbc92250ef802a005c8ce8958a0b708841b24f199e2a000482d802d1e2a3c6286ecb35218b2d4c59350b395aa39ec56d4f198daa000478c87fa856f0adc5a0802d056e3dd6a038d4e856f3c5401686d500023dd459c8b2f0f5226345de9013056e314c3fd87230ea2491490e8f6f845e426a15bd01316722cbc3d4898d177a165c966830920b61c8c3a89245243a08bc7b7909b058a0adc5be509ba6d60dc282dc7fb2027103c4ec4f75800200b436a8f151e323dd27bfc30908653dd63fd87511e3e3dd46298d2902ea183c04b4f758ff61d4478f92cd0612165c3d4898717e21f1c1df8f6f886606fc0de83730c2e14249b54f1f8032005400b94769e33103c20884270032005473a8e1b002e256401f80210cda50949c44f15805a1b54000840d013e1fec30785572866185ca1a81971d2a529a740c07b0a5e34ea71bc747081e1fe26ccc41b012e12f62cf84bc9b1f148430b4cd3a25a0f149554a259a52434c0e394228dbb1b744ce49d18a0e3dba4b9c7ff12e500b60168001053b201c206829d1c2e1b663a391ee89eb3b2c791429d8ff21ce459f402d853a00b4594414b900e3442016cd1d000200b414e87a9131e39244c28ceb131a2ef44c38c29190e201c7098763166629ac4f58aff161e2d047e68cd30b9616142d484770d9e2fdc55590e71a2218b43318e810cbd00b614e8001100e33945a08b0f1652168c70987630fba1ea44c38c871bca052c36c84b9144a101c4e883d32a362dac78884390f021dec3c4830d0ff200b427a86090a61274659987a9130e321c55590e7130a33ac4c68bbd18b227ac5358ac327a60df410b9021205627443818b7f00d6258c474847b088a11045fb87350d3d28965558c8d100e33945a08b2915b228945618d11193e47bc3288a15266128961be8a24829700044038ce5053a384c5948b0f0f52261c6438de5131a2ef459986cf15da127473086a30e4608bc0a58ac31c662d046c3d13b15b1052e18785970f0e4b341f2822514aa) (ReplayFast.packedGroup 6 0x333e5ca8d33199e2cba699cb9526ae07b46998e2f01de253469a863913de29bc5dc831f25064ffca6983f518a6195c1b9861101a653d2717d3d116162a349dc8df99f66360269ac31f1a662ee45ca819126d64d5c0f680ef129a18e44f78a6f25064ffca6983f50cae4cf41b99491125a1484a324d33972a4d5c60680b51e4907b60f68afa9a530b0403f4bb9863e167c2ce8d33251e3a425cac0b517d526960668193021115ae2b58b808f670c4c3cd8bb906bd0eb687e8ad4856f14bc2938794816b0adc05a83ad0b2e371c30d87b30b8634a42df8193001e2dbca8649738b0a26921d6c2b712e61b341d686d1016a1ff43fb8dd11a323f2420886f7245a155c5ca8e811bf245c430b858316662ca457f8d3515d937e66fc9160940303a4548497392e61b5c1d680b5056e1ff43fb8dd11a3243347e48411245a155c5ca8b8f0fa20afc3dc843d0bc607824b9c0b5056e0eb46e887fd0fee0bbc4b98bc31402187c3108e2ea3f71ee40a785e6a2c300742cf92850c2d38be20f92db16ea49643d19204972b1ff43fb87d31e16458225ac61f171e403416187d4875b0adc05a83ad253a2ca21d6c2b727361b448fd84b5016a0eb457e8b3b15d620663b18d1910163f2437b8e13288638ba1d6c2b7016a19b43b18d1910163f2437b8ac3075a2e545708b1715ea439418a8818972b2e543368e2f159a2b943c282ac972b2bdc94d8b94a73712d415b80b525eb4a749f151fb896a0adc8fd86d10d9a2c045958ac5166a19b456d8315162207cc9d89314a3f702d48fd8d1d166943fe87f85a6a3f712d405a82b723f61b2c56d8b2b158a2ab49f2866d062a221c4a18df70dee34628fdc4b52a464e5c15890fc896b0adc25a80b483d7202c0f588a0a2c34fa469d435586aa346440590cd07d222845c792f505864b048b0835ca3bb2bfc2d28b0e896b0c7c68c880b114214bc8ee82c3171d0d564049383171e42a205ad39b016907f601b8ac0816b1dfc0fe8b3916762cd456b82b7164e1be405a8ac1006e297436889a115d639249db8ddc816b07f405a8355096a2cca1aac1fd016a0d545995161819e042205ad39b03fa2b5c59c916115821dfc57e8b35056e38ec4ce8ebf1daa2c9c15886d115d611dc05a51618efe07f4878cb3915fa43744ce899719ce3084727cb3b161a4ffc72785a490ab10dc21e84090621206642a8cc083fb0adc3bf81fd10321b449ae93f490334e6c3bf881913fb2d1c5978af3169e2c544c8c49d2536332a40cc77f10322cac5748b3116164ee49e88d81253643c44d54819856e47ec3bf86d704aa07f43368e0913224b3414f88190df225345b08a4113f628fc5658b1715ea11ac4ce899f062a3b042b788891cde137c10887730b22205c8b0481996222d244f78a3314de2bbc0f988189323165c6948991011a102c0b58175038a3ca41b985bf0f6627f28fdd39b23f54d8e00a8958a3f747ec15b86d10efe4d8a9f3d4fd16912916a038b41148a2ca29e9cb470e4a2d3a9e8cb2b0e4a2cc29cfc09f29c94dae2978720a6c74d8c597936b16094d8e6068b49160e2cc457a9281162d4826176901ea3f707f43bf93f4912f025c04d809916e912d615b86d10b2e1dfc25a8f292952003c30684850e4216f496044b5856e1b442cb877f123a12d49cf8896896b00d494584b49f17011404d920886ab1dfc36b859706aa003c24384830e420b141618dfd112f195ca7a43558efe0adc36b85dd2896165c2e280fd0b7e4b3432b94f50cfe3e949e7850923f60d5430b82bf09b33c4421941fd863e0adc44b85970efe13643d28f8b0e323724007891d26c61a0c10181fd17d20dc466c841f020604929b1c31f0f4a4a2c2309363125a1a6a7c5c31f0b2e195c7698fa50da252a47c587b30b8a4f0e07e949100862fa27c5cf8b0fed136618f859727861c6400784d90bba4bcca2585bf0b8a285430c93f1240a04949e2c31f013a102c129837089b313649e1c31f0b2e195c7698fa50da252a4a7a939fa8d203f4a7c539ba6ba0ada9c7d491142129165a1894d03da2914577537588ee2bd27c5c7f30ea21d3c20f916724b22fa2704ce0915c1225e3bf82b7112e2cbc582936b0da23e2c5a0536b962a16145a38af3134b12742b789a49f17225c597877f199e3b4c3cf859f0b3a26049b5809f0e9e141c7c58e81228d4dae18f92db0d360dc4a5b81f7024229f2667cb47169e40fc39287e11356339c6ec8de71976043c6674d39802a34e29abd3571661225e44b82b726d64d74598536b856e1dfc44b935726bb2014688535796922c1c87286f90f86267475f8ed518e216a4998c20b01ba336244bc77f056e30343688e09109e225a704d4bd15b530366068ae916562bec9dc8dcb161530363ee80ef03da253457781f31b89225ea008b28909f1f74769859f0b3a53d44278a7d03ee34ca427c59d0b3e0c7c0938eef181a141c42789e316562bec9dc8b0b0e4a36044d589a9135e339c5f88e490b4a3ffc8198fc4909f0c7c3ee80ef03da25344f78a6f25064ffc6c083f50e464bec1b8477f856e1b347048c89109e2b5c998884f056e3824644877f15ae0adc36682b0909f382415b8c890d9a213c44b85971da64e5a44bc2b71c1232244278b310d962bd458384770cda1b34559877f1596085ca848b16909f382415b8c890d9a213c56f88972663)) (q (ReplayFast.packedGroup 6 0x510c9ff865707ea1e9434d867f039a4964a48867706961554a32861517c614bc37850fd83d607b21b4c80f06aa2e541b4865b0f6e1ee477186cb0bce4afc7e4931686d30da45ca4fcf9daa16a27e4ced30f3e13d21b4c1cf25510d565ca864f0ca20da20f5c1eb06a90da6402840d247e0da4a804f6f972a18b455a8abb157216147b78ac51f922b2c3928e5b0fc22adc4d589a9135e2fc47248fcf253a202c79f93e29f9f339c76a8ab9159249dc87e4fc9972a193c3288805250e44b493887f49f0f0c4c1b84f6f9ede0ac43668f869edf193c3289499225925066148bf1124e36dc3d94819845e48fa07cc0f9166e288407c8add16062c4c2c28b371282206468e9459168925069f48b130b0a20668c38b4a8f6b1b443da40f9a73603e47768941161a2bf456b87970c5a0cc459c881928163f246138e3b1e5626745758ed519ce368c25d85d09033193c3288805103239d24a0c66d1dda2b543368941244e18b47b78b1716222c543928e0f29293dbe4a0866d244e0cc415881ed0c5a3dbc7958fce83db07b4583522786624bac3659226a5d734743168fcea44f3e1c1584fcf965e31741e28f4d9e9a1f1a7c3c80f061e3e1c32d81cf1e9d3dbe597882d15192506327865112813bb694e8e12928320143368d391033103c3fa87511c250eb63c98eed0f1903e69cd862d01f228ac57e89e7161a2b5c2c28315075a2cec7f88889115624d44d4899d187e514440c89051671206694e8b32875b2c34328864f15fa2b5c2c2918716721ff4156ce7524762cca07cd39b0c5a0cc41d68fcf055a2b4458b89db143e2bdc58887250fc204544d589a9135a162c2c48ebf1bb22fc47378f6f162a346458586f7103232ec665876b014a14dc07c42ad9f9e0eb415689412317382456f4941a53a2b62156d18b0b0a3f3c1d6862d06620c541569227253a222449389ab123e250431682b129a63cac57a42ad86620ab4405948525e9489e316833105623caca1842ada84a4f4c156518b9f9e0eb458381ed253a2bfa7e7c6510c9e3f3c9558805081e1fd43a88ad8a02732fc3e14fcf875a193c32893ad100a18b47e79013219b4ce420792eaa02716148098ebb0bc652348668ebb0bc64a74402840f0fea1c8c9d950cd802a006400b948f1ad22562809c585100a50948098ebb0fea178c3918e87093a2bca7e7c8050ca2193c3169227253a43347e7918b0eb647628c5c805081e462c3fa5227900a489c58a9339081e37ec3fa81d12315489e4029425243a404c91387f4a75b2014a43840f0fea484e3a88afe875b18b4a538ad1275a2b3ca598ae124262a0ca5883aca42735244888c2119d6221c65a90bb0626484aa59c64f0ca252649555431862a5094a188af2a963178c12d54a78662529ca31c80f28c5529e3278651293252862069500a933103ca495487802a0064a43549390061d1c3fa4f2b8bc601443688fdb0cb607340e18f2aa91f005400c801712f152365958dc515dd4bae97587f4a90f005c4c154859e7e179c3dc547f90063b8aa3bc2bd0f21518e77182b0872b2e6c1ca545d8a5215f2a12c585230d50062c7849f1a6d4e6e5ca8b3714422e54581939b15b933462bc8cd0a7372c4c2c28b3714e627cc8c38b4b2802250c48894251fe2253c5969457273551665a694f30e4a0452a2bd009284e2dfca28c0eb0b514fa690d8b3ea737161451b8a73123e26a49f48bf727362d8aa13c6fd04322f6a9cdd0eb273550965898585230e2d2c68e8b44a367161c8d953118b2e4c429ffc7dd27fd3c569968f149c6b38d411549c9865e27223e8c7d11e814afe1f392be973f161c2fb43dd87ba2e7a482d031120946ce01391b2921f40c4487518da06246324cdd0ed133542fe6e790bea62352642df519182f24642834c58520d13c4e8768f129f1700fc7c54e35932638d2882c4a1220948a630d922893931e844e450a5880642920b3c32102cd00c600c803094a319f452847d18fa24c4295fc079257d42be19890aea53719d494d50ef803243ba84dc40b2135504e201941296d350cc5b454238b7a543277cc1cf1df1504633f947e94e30c54538471b8c3a1c6a4dcc751137129561848a54a79f0c54a6652afa79e314a38fc52f0e3d38e62cd8e38a42b165c9574b9f863e4852214c429173d3dee3408f7a99ab203466a4e37900e38da507c61b141d223e3cf888ea8071564258529781424a5a1d4c3a929b9470616291c0a8030c5444353ef96fe354c5b1929b10254fa64d48f5d273739345a65187862a461c71d52db940e11f294dc729046e1a8290cc493243148b60a29204a2e30c7c5dc87a506be37240844b95a2e2202c5ca5171816a1eda3cac7951f0a15ea8b0c59d0c2d37e60f98df9152535ae2c88d6aa1fb3ffc31c8cdb206623da80ac63924ed3f26547882d905a38ea792c5e31ef1393e10583649a6b30245f186f2999f124c2b084e281470dec051468b8d160d3a5cad35d199e2e5459c8afd164e2cd437c90dd133a3b546738997184226847248e4f15822b5c18a8b3b13ce2c349db858524ce174423690149a6702cc3cb8ed6999f2e546678d33165e4f4c564866d160a2b7c156cb4f162a40fc1564d33972a333c05a8e091a662c1c5a48b31162e2b2c37c866d062a499a699cc0d1e4a07b47048e2f01de253431c8ac5152653ac6fd8fef1339) (ReplayFast.packedGroup 6 0x46b422c83d5298a0ed4a40871918994bfe308817729d62ecc0778c5325fe0f546c48043008a28b404c86b928b7516ca5e54eb901636fa0f5cf8303d6213aa74c0a1013e1674247860ca9cf093ca2b54e5960e2bd45658ab31532028c59854dd97661d2c6298f6b013539663d294a70c0639643ae54db897a4ecc48c8019002e01149aa54cd803252f2a63c6b90d6a0bb43ae54c58d8e091c35c4d2981de27247fb848d0f4a52543ae91172826223c0b8860b076a14c469454bf9ed61d3400b5355a6aa28c2a5ec4b114621d3400b9487291e4ce490e8d3925020082a5bc6792966187c7238ec2a96703bc5d98ec2a94f1adc12681ff297e4b42a4ac6bd146207fca5f41eb8c3e3d0c5c7862116de0a3c0f5548d9cd62bb2a42c6b922ce1ad2a2cc5570aa61ad2a2bc6b70ab61ae2a1ac4b100861ae29bed37d1d961bc2a18c2dd076950a69f48a96994f0cbc6534f279e4e1f92a12c2c30455445ea0991170c21504e5d98291050e46b404c540b95aa2b5c5708adb129a2b7a0ccc199087930366068b0ca7d32a3c549894d15194ece9d68177097a333404b53ad813a027c51053a9882e1fda9cdca4129d549f65608acb159249f455f433d860e102419e538580f601e43905363a7521f0a9abcaed262f11dc57f52eb93d628bc5358b80a553278c5138a63170149b66388b30a44f203c77151d790161f446df5171860a449612282789b3f367c1dd427d865a09f286ec4eb09d214942be50cda1ba2ce2836c61724da184222bc4e908ae47ca7b7c3270826493a742c7d90a623d0a6d5ce4920d92916160822c892314b424847cb8082010c1ba41eba44e5222077c7a7055a07ac0778805080e1fdc7b7864f21990cf621d843503360782077c1eb161e0cf40f58b0b162e2c34077929d161d176e2ed87c683d707ac40787a7055a4bac3e58a4515fd32fe4079124948b1e9c156832708020dcc08787cb071229145948b430b0a16949ab891f18524022522c1eb0f9634745a047cb83d60cf63d382ad064e10041d0870d1b560dcc88d880f1dc61edc3dc835504a61b2c04c811f0bcd07ae3d382ad067a22741e981eb100a101c9089413086a09bc99041eb867a1e9c156832107a60d7c06e81eb113a30fc1ee84010f9645c41da8a451e7612fa61fc1ed164e2cd459c86f92026365a4eccb3127a236023e5c32107a60d7c200869b06aa3624a48433d8f4e0ab43e5833d100a101c3fb89d90fea193c8b38bec90cb4c3c3e8433d8f96384c432940703da3a1493393170f8626744cb8ebf18424bd45658b31067a1a3a432c7a7055a202c6df8d19171e0afc9c2484b9566475c54c47cb8f4e0ab494e87cb100a21944dc92a88f974a740f68e850f4e0ab42c2838908020c9c65c911b06aa0e84087822f0a1e4d5c5658b3b166227ec51f8a7b169219b437c9183093e12844258ab31bee250c4a58bab17c233ac61f899f217651445cd87cb0c760f2c9f7484b997210043078a39023e212c54c83bf1a9632fc3e553578c72169448f8ce718522fc449b89ab1dfe316c3e187c72062198c6c08cb525b247f416d88d49d0b1e9c1568b39165e2d1c5a784011972446c087822f1bce3a1465d53179b2e24446108b4325eb18e4a6952eba9324a24954cf6f1be94a1e20b860ea4e32ecc8d6897a99df1614677526981ea047406d4b959b322e546fa4d999372005c9fd8d9883db07b457e4bcb8e424dac5e54167a3c601fc0b8816692fb39144be52278c0a0ee27f9c3171fe537d670d92591be9462e8ba829aa2370c9c1b850fd9e762bba878c49f28513ec624e8fb09f9319ac7474f6f8ca2106c3fb4f2b8b063a3a776c59f1d1d3a2e0eb86629cf3321c61494569b9337241ff4e2f807a00e401d91829bf3106c6cc4d5b9ab6366469c89b993720cbc0bc911a9b3305dc6668b949ab710649fd841b00324d8a5cac09d0ca23664510c50908a926e63a88295137219fc28486f490cb193c8ff85070e9e2f54a1994350c2e06449b583b10de1213e0c8936a89eb20241fd91a286b70d6c49b43698fca1f841fa87231ed50d5633f8e8a855b0ab459b8a21055a0d545a68add01f22b1ca798b131606161459b8b2d06d22d2c68e943d168a037439287e11f9e26aa1b4cb130b0a441451b8a7313e6253443292830fc23d743f28731108e242c1b4893513ba0d442b8436998522fc48048d6486ab0ab407c8ac716262b745818585166e2cb4336840d063e327c14e8371021e08bc8c18355100207d41f484b506b90d565a2866d0b0a29cc4f98b4b0df20d543e1831d063626744cf8ce709be175431d907e86ab2d2c9348b44855b03e45ca862d06d21e5c3cc8eed1ab60d5457e8b0d16720ab459d84f522062c9a27ac91f135239e42d2435581f20da4776866d165e03e41b48d5b06aa19b427a884f15a913d607c83691ab60d543358b95101e0c7c77187b70f72384c36585e7257e3bbc27a865a9ab7485c1b4cb9506d22b040f582ad21e20c7c4078ee30f6e1ee436585e7257e3bbc32d8fc916650ab63278651100a0ab21b4cf6f03d60d541b4918b03d60d541b48b950c5a213c5a793d30fc226ac6738dd91bce043c6ad8be8909f07ac4278b17181b03bc585484f83d62e543169357181a37e4795884f29a6501c2624df9a1fa4d5c18f8b951f5e3eb45dc8e2f129a27bc5378df92506))) (q (q (ReplayFast.packedGroup 6 0x19ec65152359a3e2e9420b83270ea648d46fa4bb7875217ac5db43a983ba10ca16fd435080e193c3288d771c06165c32890d30b7e17ac0a680f705be4a2c51c42df813219ec88b87a505be18541d48432a86b101c32786511aee4b3430c85ff0ef217ec3d0832f050e4a2ca1a545ba51650b2a27c597075e513c241803f008a4372a27c5970b7e18647c5857d0956138a496c92d0a1a41b403d925a9443165c5d087490cf209f44dc832f13a228b49458a20a34f193c32891a6a873186430d8c730e32003ca42541d848e1aea9d0c0fd1d854e6619081e907b60ad41dd535588b23e829a6d44f133d4ca64018856979f1cfc5e74a15942a3b0a7f6c41d1fd94bfe19493a0a5cb377455b5177a2ee4372952c5970b7e171430c882901ee19fc7c541318b2e04c2948c31515b14a2e3278651003127462cb89d096e73afc63849d18c9e1d3c28389d10c2e19fc5b95223802a006401f42ff85120bfc1784f4781ee1712700c5e10b2e488c0818f470bc22d5400787ba820f165c2e394c1020e1184700487790ee003a3dac5dd0f6946662cb94ab21a5380e4028e030c9e3442701d1991c061e847538805002a103c3fa916706e1466675388050b2e4a2c32791990fe6155c9304e03a522165c701529187fe3a9c2cb928b0c9e026c281919924c14a2e5248ea7100a4d7420687f51f46538a921c40d203d3a9e40286511d4d465e3a69196a28f1d2c8a351a7896252128c5c249269908b61168b0ea22f516422c94849f974ca45084f638b3a14249304f438e9a1bd2776c045008602641d386bb0cf21d72770c6170c1a065c9454e4783d6391c32891989cb3094433d86b69c8f07ac0778805080e466497292a511a2193ca374e15803e005c25887551f95363e70d80451ff625ea6bbc67d065a005c9fd8755294d348e3aa809909563e8268fc4192521328e3a984af0d692e6612886ba83d703bc0f586790cfa19ec3d08401286e1f2c0bc846683d703bc25e81ea9403027404b832f08cd223e69180168c132d1c58a8af31732365a303ce150fc1180e159829a8aff10042bf4553a1ca539227ac60909fa17ea202c5590aba1ad20f5c40503d603bc74787a30b3a181c27a8553013a073c1de8ccd03fe1d748d34553802e0a441de8bd105de1b142588fca89eb3a3c2cf859d1ec607aa233d18b07790b7e17182df0d6d10160f580ef277e3a3c127943287630ebc761422da5022bb2104ca2d0a1228a20f5c0ef03d613d4104879f0cfa19e4761817917660ebc30b8191014213e411643af82f2363c5d9420981de07ac35f820929ce3962104c0ef03d61afc9ab8e590e82516435a8617095e2dca0f5c0ef080a02840f5879f0cf619f433c809b02f22ecc30b852104120644116c62b0536068c6bb4209880a07ac3cf80ef0cfa19ec04d81790c2e154c2ab92551766347c29086790f4219ac5c78f431aee0ad411686c70d8a1aa49588208874b2804561422d8d7609241ae92bb04132bfc9f08aff15da2ca423b8ca283d708241d7840503d603bc12784d128ae1b1c362822d0b060e94a038aff16822ca43e1899d1daa3b842d343a58e962f52116c32d1cd2183430b81910762490a104c1eb075e03bc19687a5222e10141fa824f28ae1b14268888f07620e9430182090fb20b0c1ba871d021e14a472387230abe124c57f8b43045a119c8ee4e4796861f8c4d58ce723b9223e309832d0c3e2e3c7a1828b07750ebe0f5840528663bb43d283af0135101607784050f3e19e444794b302f2363e6c78e46880b07ac96f81eb01de10142018bd128724d549cc859d0b3e025c97f539981de1b149aa81eb273205dc0bc83b1297a314c4278b7ca73303bc362935503d6185c30885210a12213c31593fd0342464404b94bca6af16742cf83a697a3521464d8bd10d6d4d5607794b71cb307ac96f8e58a56f0bbc3ae5117865a4adc30082970fb20eec0b88b6e9cb33bb47478dd78f4616743e541eb8c1607aa626c47715c9182e07784bd8d7e2faa1d3c043008a1ae2116cb3d291a2ca20f5c0ef0afe12f4447822d074e07ac626832d1cb2515c36386c50c16375c1db4e59803e347c2bf8f2f04863d14293860b095a4aea626c88f01de50cc7fb925316cf12bc5b3488f9d8603ba1d3c22d01de15fc25e888f074e007c1968c4d0d8e1b14258860b292a0ed4174875c989b0cb472c80ee874f223c077857f097a501c7fb859d1cd2313436386c516862d0459487c313420e9c7248aed08ee2bdc5808d2996b62772626d407298e2726249941d1685223e11680ef0afe12f49d9884f29b6246436294cc8aff475c246c80b18a908b60778bb329d652cc116809f01425374a748ff709a2184c0b8848d0d8a34343918b43280e1536587939916811236a758719139212342bf86c70c163cbc1da828b00fe14c42a8854d0d79182e5a08b29280e0efc1e987c726ae0e9a2bfd4571e5e3d1429885510a9a1ad2268c5570aa63632116d4eb176603bc62687a30b3a4d547fb87190afe1b14a6394a70d661d74171888f05d2445c1da860b07a63d141ea84d104f208b22bfd4eb26aa1c64626859d176615fc2588d28a83b520457f5355989a53ac5d980ef276652fc97fc59d01de50740228a2d28b64d52626cbb301de1834308817725fe50e462689c927423fdaa40cb0f24962d02626d41329d6) (ReplayFast.packedGroup 6 0x25c37381750c2d2f567018073075e11fc1048bd516721ea44c68d4d17fb1c8c7514bd58b2e186c62994a90f0d279623f8b6700e60ebca9283db00fa0c84a51841b1bea27463a7850717aa2742435c59710d5152e2b7839d125e19b403190870d3e0b2c6a9849b108d11fe1ea89e5041236ac391854b0f52261c4c68bf11a9a11fc55b8e3b159911fe3d4898d177a1c8c2d18e730f52263447c8d85177a11fc5888e61165511fe3d4898717e240cc4c68bbd11f239bc2b78bfd0ed61be437f8b0b157e1274878847f098539ce3918ad11cc22b526a6cbbd15e62c547308b2e8a9708241ea89e51b561c8c5758b3515ae2ce46a6856f0a963c722c0c3af00e608242cb8b6d0a0e3b8430c84b30b023e026d5c3af1d4527961d780730b2e186c4f2838525f90f565b383af00e654946d5840707aa4ecc6c489d11be936ae30d871329052d9e1d7807314131d4475149e58b2e186c4f28c5329510ebe32782091c060ebc70b8a09168a00b47394a099c060ebc578856f04122cdc0398e1713722b74589849d05921fe45a58a73146e27cc31685971412130c5b38465158e1e1c96685fd1b5626c2504c8f511e623e45f88ceb211224e483d85d90e4e28243334b678ade309a23fcfff14ba20fc37c88e708fd25e63399400875f01cca5783ae8ff320047ec43af8ca2193c1d787f924b2327a3fcc2090ff21ea44c688f91b0a0ebc4c38bf1190e26143168073137228945b38e8513a62bbc566907b12f24b342fe87c31b571bdc7ee497995ca285c4e98073137228943a88e030ca2193c31685970f0e11945d18dab093e4534a658979016e0c9407e88130cea0d84105869115d136ae5728ceb1b561762742c62d0ff20ebc3d4898f1c923a146ee8b109d0b3c146d5c10f193d0ebe03983af144a18b43d4898717e22d9c6d58aef156e2b3452e86f915d136ae3168073075e28945b387a9130e2fc49cd87a9131e3924651cddd15b51fe6104862d15d6378c59a479594ba152e37c8b26875f194432783ad937237d2039ce0300e62cfa180c5970c3618343088171075e2e9420b8953298644cc8c440739b560c0430c93030c36328c10487f9016a4b3430e859728ce38dc403830d0f2a0b0ca2080730e8a2dd4208843480e7201c3c983ad00e6152c930430b8616089413d4da78ac2369a6d5c3010c364f1c651c7f9060236ac30d8ea30e46328a6d5c407100e1fda4bdc1771be90c0618087f902950c061048dab04121fe42cb860d0c220c044bd8d77931647e46bb497b880e2ecc0b88177091e25ec196801709f23b125dbd4c31d450ebe1d58bcd0fb10c063fc85970c1a02846e0809d13161fe471b85970c1a02846e08e030f0e2edc3d48b41130e2fc430883af081e027486985bf2266053418091ad12f60a441df941a8ff31fe41048e03005a19443278e730ea92f063d48bc124ad39ce3a38807060e0eb272cc30b04f60b0c3c74291865a005c14893fb076938566e993469b5711949da4d4d95820f1459c4a2590023eaa3fcce030c5a2cfc3d48dab131d122670984890f511d56945946e85bf2cbc5649021156108263aa82df0b2e082446b92af29521fe250ec41f19351fe646b8a250efb1d2446b8679259a1fe45bb85ff882239ca104c7550e9219e432786510a3e08242ff8e59234d17fe3a486790bfe14242588ffb19360b94468877d0ddd17fe33c8f431f4e0b9c46842098c9e194470a87550cf21d24414851f05be380c2cb8d4d096217fc00e8509143a08226a6cd4d2909367659f8ca3a80e328a639c67b0cfa025a3aac755122631ca651c7a9130e26345f88e6f0f862d1c6bd8af298e7380c639861b288931ce2cb87550c1a3ca470182df0f0e31cc65187231aef28943fd4ca3a80e51843d48af1168a2d2c56e8ac70ade0f1478e4c738eaa2ede4008f068eab1d5432786511c2a516c447c8071db51d56701862d176e223c32786511c2a31cc33d84b10eaa1944327942c8eab1d545cc4c73911e380c328864f05be165c8d39485222e114ca60878723122cfca0387a9130e2fc4a6b488f9c0618b44478bb78c36501c5db8af1168a26c45a54bb78f52261c5f887c316cf2d1c510cde315e5223e32786511c2a516c32786511c2a0b7c701888f0cf621dc98880991d36434a447c2df111e380c32785970db61c64a6a800f09621164353488f8eaa0b7c8b585ff8b2e500c22984592982462216fca2105bd147e32786511ce50b7e16f9234876703f49cc42f18cf62d9c00c42df8ca2193c70a82df1dca165c33d8e8e85bf0bc416f85970766003c7948d9d0e310ece16f8e030db60bc42cb83b3174a1d4c1d7906d02ee38544bd43b385e2347c7018597003a007c33d8b6708aa006427e841b02ee119c9e583211e8a0c245db430187aa0c0421942f18c9e0b7c70186db05e250bc0078877229a535494542f18ca2193c70a945b1c0619443278e150b2e10642ff82f1013205e48cc8e9b0b7d0bc67018597083217fc16f86db048e1d547dc867b29aa116430a81710a3e1e9474283b30dee0bc417993cc8a3f1c642988f450606147c03f45ffa59a18642ff82870bf50b7e2cb82df1e52328c32786511aee223ca04873f290a4b447d08c73013205e490a4ca39a3e52a47948ca308a935de16f864f0ca23c246bb9409290a19eca1c8e4527750b7e16f92349947)) (q (ReplayFast.packedGroup 6 0x2cdca2f866d0db911664c3898d17e22ef414e869f0cda2cac56a8a41165d0f8e1008ea287b744c400b921d0032515469c43d581a608040bd82090c3627445ca43b1813e141c930429181a601cc4e88d991bf2156a104ca0901a505ee10080d30b2e2db4629861104122474a34817b12f6262c32b809682f702744dc817a8413080414580728403034c039864f0ca2080496686190afa0824a2582912516386c00b8015008a3fec1d8429180e6512c06985fd259a193c3a88fdd1052470416186790cfe25846fe83b0841308041488e03020e193c10086190afa0824069807307661d4441487a10cf225841d684f4876719443278e17243a4aac89690b521de0dfc6aa42918c32034c03985970bbe171407b88ef0ea220a434092a48403082406980730b2e08041489231123a51a486994c10a12140492a845900fe0ec6328864f01a601cc70184f50512386c00b922314a90a2604c82890d020c8c1f143ad848a0242180c07b00f228a4390850929f50a4610481070ca2193c0398e030b2e16fc2ef82911c2e4874955912d216a334c18a87828523034c3a882010412165c86994c108b2495428480730b7e177c70181070ca2193c27a8291019e032c20e93648523165c2df85df21a644cc1ea82910131080606986790e92147c1048200852301e45e594ca8403034c3a4867900e6380c2cb85bf21a62e84a6080cf0a120264345820109a90826328864f075a034a083c7f901a7380c59f80730602034c08382910762121c104846514490ec62cb8ea3063e530c3d2860d0c3a0ec2104d4230b2e186c308860d292e0822180c291020e034c2cb891d1d460c7c3d283b1060237248fc861924c2118494243b19d46165c5bb87530cf61ac4836892d06f2071ca4d4301820e034c6bb42918522041c069859706023a8c6e491f929864982180c3010c3a01cc14884870906041c069859716ee3a8c3a98b7520da24b49d281751e1a225a180c59701a618345db82919c062cfc083897700e6034c145c597254621aa083ce03167e165c08383210b02034c039828b0906121c148940706024b342de939903d205e410582231b262562180c073090e120c2cb87570c190a46083807301a6165c30d923106010a2e0838291259a186414583b102f20eca145c32107b60a2c5c343b1820e0c8414892cd07b6123c2448e0301a60ec4039944b26962da404d845d174a15441cf84f4891f1064693429181a6041c19085970c1a18440bb829100fa0f6c38c848f0eaf4a145d24719a82647a2148c5970c2205dc30690d30eb213e493883d305210ec619085970f4a2e943a983b08ab700647c541079c06041c59f4489883605dc8ba410793ca186ca03871901a6041c23285b7001e122403985971a3e2e94a6187530c2e4e4ca27410781a6165c083855b1d460c9c20b8dc923f21e9409290448ab7034c91a410793ca034c0398e030bbe1d5c5288ea30eb6156c2a8810694a3034c4f2875713ca187430c861b1c261c645a08b3d16524e241058bd88eaf01cc2ef8619259a2e943a9857d14a2106c0bb85fb1e8a07743ab4a519a3e2f5c00b922309c9279606989e4944b501c24449e58b2e18340398bb30c2205c41ea94c3174925de30d93c691df1944327928b002e3e2a3c1c37f26fd1d565a38ac5078a2b6a069ce0301a62cfa104cde11e161c7474a88ee81a7034c03987eb28ce186c3c187d30fae0824162871c89871074996943a81a7034c30d946681af11fc69040d38ca2193c3aa80d7098651a49c080d3193d23be6f0900d258d130e2cb807301ae48c4261445988b23eda3cac5170cbd1a2e36482471a4619f435b429d8f2a2ce20b3c4ab08c5041e27184e500a21b5206bc1670b2e041c14e84652702035c512940d0b0319ac3d2429d803a006c2cb90d3019e032c7f68d82820f059c32880730b2e041c232848328464e0404c85c31f6a39442668f0b14a21f64709940c820f193c039829d0afa059c70185970b7e434c2ef94c1020e3e8c286845922d6470c27ac6d500a6139a14ec07b090e0f520b3c6510c9e1d54328864f08320a7419084f523c60a441da828702cd13d62cb80732462121ca3484c39f46327a23fc67b0cfa026214ec29d0b2e11fc47780730c9e19447a282910132120c9ec83d488ff0a74039848700fa01ec2cb88ef229d0f562cb85bf1f76434a14ec4190ca2193c03987f507aa11fc2868f45053911fe03e8e351ac602641978179194e367c1728ef487ab165c24184ab0cf61af423182e509e90ebe3648274853b391414880988413165c243852324521852039ce0308fe0a74701847f15e22d142b783af165a01cc30d8b4b0df22ff476840738412380c23f8b37165a19b42c08af1168a15bc1ea8add075e01cc2cb8c530c1a52a45898787093a2b1c18a89770e461b7c6b08e610df2253c4aa8b4b191a30048c487d9098603741df868a92ef0ebc2cb8b670c2116061ea85811c0611fc1d78073141244c23cacb3515821e5456b457ba17a165c05085071dc2026c3788fc101fa2f8ca5d447f80e611fc39c83af0ff6107c23f89e508fe25dc1048e03005a01cc1d7873917aa187430c8ecb0af6201c3c54bd58b2e314ca54898a96cf071c3fd49e5900e4a224bbc073075e25da23fc9e508fe2d9c2c08bd51e3e0ebc03985971d460c7c1c28fa528a6) (q (ReplayFast.packedGroup 6 0x4ecc6fa4461883208040168417064e47fc7b293911bea2e3c28081770c25106659f83b3161e10643d4807315fe261c6148bf116821f1c9a38d9708b30efc20dc31f1ae1106620c802d081a1fec5f6822f0e46384c8514419876608040168d111d461d4c20c841b28e238544898ea30ea61c8c2068073063e4cec60f83710bd2014c35686b321ba367220ccdf5081a0c9c0bb841908ce093c77a441d8cfa284220dc3b3168110660bb841b076d0fce25086371fc10f8e01e8039236e287a1edc67d0486515a175c47711690a268488af0840301cc144802d14120802164cacf15aa39ac5664201961e01cc10082c9055a26e459f42c9805a38dc0168a0900e600b41d983e305d60b24946872316822cf43d48987131a30a45f88e6f1f9a2b648198209140e3ffc1ed43e3805a10641f187470ff50f8e1d989b928cd0f6e31d863725d50ece0168e4c860349549b842eba4264a32100cb77005b00b43278651294107a600a80171b1d00b60f4802d00e603bc10088d10ffa524c33c875113721944327825122d61adc36284b107fe4c742849127060230249b5950685cf00e449d424b8cf21b1c8cb420180e603bc33c87510ca2193c17582e717a23fec37a86c524dd00b60f48751137201cc90d8201055a47bc1ea81e9005a26e40398201055a0b24316824b04121ea2125c62d03d201cc90d820113720ab4016875123de2d1c4fb8adf0f52261c4c28c8d19d642ec0878c9f23862b24558909d0f52261c614858528a2261467590bb131e39246a58fc4841316144c38985131e31e46148ceb1c923bfc6cb8fe12176430432f86630a6e0822016c1e9137201cc10082ad2436103c164862d0bda275c52b8a1b15ee2bf45828acf005a2c043d48987131a261463c8bf111922ef46758eff20f621d412584a1108e0ecc2ea87971ad60f6c55c932d15422bec107938887b701cc58089b9159e2c145c18a5c8767043c8af81b7193e231c55c424b9436275c2e885d90f2e35ac08786a3238608cc550402d80e607a44dc921b160a0804156840f0ea218b44038307005a1e343c986f70ac2092c3d4420180e607a490d840f0ea226e4164862d111e19e41d98a3714e62c4c5818b45169609448b5849307b626744d08ed519ce39246cb82010cbe198c05c81ab025215a449d43dba8be0c7ca5a8ba08767223c0f4921b07660f565888b151cf62c2a1d9c3b303d219e43a8862d22d6124c6568fe0876707a433c8073081e1d443168af70f522614675825122d60ec62498f170bb10a760d5893a83d301cc0f4828981de201476d41e9967e07a4587419b886a10ec7a29303058a066c1f9424b930e263c5f88e490f8a199c1df907283d3092c164862d03d228bc59987a9130e26144c78c2919d639246cb90bb1fc2198c09484a10356411a125cb3f0f52223c4c38bf122fa501c8da4209835604a472e42018b0a174a0f4c07315fd05ee364941c820f2d6c580407380e652bc083814b00e505d617283b4820f194432794710db201ca06bc41d04960ca41bc40d380a245c2067ca4b21ae291a039c0d300e6165c0bd8487019e0a2408380d7064a1fe40f480b504120a741d8809f02ea080430892690b6e45dc1ed8052876300547c9874f0af64b3214ec0d305122822104c2090e410a26067864f0ca2035c00d80fd09860052104c2c5058637f206bc0cf00e605ec24180d30b2e195c4f440cf819e035c0698597041211847514209819e08220f4c9b908b1041e039848701a6165c3be88d70cf21d245b6940f19362f4451a86bc819f034c32780d70ca200544dc862d016e05ec2328e03020e033c14487a9130e26344c78bf1191a2ef4724829d206207a419583ff075a19ac8f883b11656278c55f8b2f16162a9c819831506fa29741e286ff12f244721d8cbc113aa0ec471e82170df22b121d8cab10df22ab20f4cadb15be07a456a40cf8c9e194400a875100e6165c33c8ba11052033c2e184cd09b61ad2144cb45165a2d2c37c8288840352949e540d7820e380c039817b01ae0804241846501a6165c1c29518840301cc243848301a6165c3be88d70cf21d245b6940f17a228d451840d78762380c069817b08ca01cc24180d7020e08042cb83b3070a02621d8c0d302f601cc24180d70c9e165c2ef83b122ee0e1401f43b180e605ec243871b00fe380c069848301ae165c00784dd0daa0b0c15f8385008609ca144cac715ba2cb45a58b3729b2495a100c6510c9e26e46cc8d5b1c2e39d490e802103d31be45e040d78ca2193c33c87491462147c51684cf01ad05ee06980731c0608040bd92cd0c32186c3be83d5289607a400e832501fa0a241d883db07c61d3c2bd43e38afa12dc27a43db81fa33821d8d1c1258d0a262cb89b913a246420f4c07307aa512c069820102f61df430d8619259a380c2cb81e9016a0ec42be828907b6123c27185b907c5123e4b08e5689131be433686dd0f850f8e01a84f5012e0894191836085232cbc6038b38851302747b184b7051213d20f4c61b0c32034c70189b913a236646fc82911cea006469c9131243a16e433680212712082c0f443d587c6034c100859707aa0824230c74f002a05d430b86e707fd11664e88df900290f560bd859701a608041ea83b11c061df4104861b07b60f8c3918459092600d41c2809688b311643d48b2d1696) (ReplayFast.packedGroup 6 0x55408186c90dba00648f9435386a6139690f84e921ba1494185807e86a71b3c3688352847f04747ca805102aa03d422b81dd047e193c02244578e3213942ff8051023a055407a810301ba0d8c2e7802d01de000436c8457061201fc2b984f909da1194295860d283207b42c188b488af1c6408e805102aa040c077800101ea0d8c13c91bd03ee010c11294330952115c9bc807e8e330d8c02886c9095a13ac2b9807f044a0c248de45cf98ee17fc08e8f9503a201440aa80f5020603742e783530db30144187857704f246f427581f70952010a2e7c6cf06a70d4c2a787a9130e26143738c2919d6194457b8af90b9e01d22a7cb0316422c4c328862f1a0513962ff811d1f2a0744028862d0db23f6c2ac854f0d9e1b2436884e508ca1b9c3d493c9168a2d2c9d18b2c8dcf429c4c746d9823a3e540ee8654847f088411f80168cab1954016865a8bff014408e815501ea16044f48f9503ba17fc254864fa38600622ffc051023a055407a83630b0227a41f491a9090213a427286cf0ae6517429387d88aa314bc313436381fe054e0ef8f78823b15440a980510dce03fc0a1811d07d216046be9491044a09bc03f843309024d142548f8e823b1b9c0a180ff01ba0c7c36c811f023a154436880010d9e054c087805106c617fc20685610c1e28e478a864f090212a427246e7863e1b6408e85510da200043678153021e01447bc943d03a20d4a36cc15302064b2c2e294650a5648c21a9c35315ee2c0c2d88af886a70d4c5908b130c5e21bc8cf43538f52261c4c28bf119d60d4c21886d916a62c5236cc7a9131e39244c38c29236e124c6d189510cd10d8e0f694190b6e3f7c1b14001805a0002359c7a9169917fe2ff87a9130e26146148ceb0ca22bdc8cf8af88ca316f42d445ff96422c4c8cf8e3124d516f62c3858516111606110832307d20d722a8c12102a601442a885bd0bfe4964254811f0b0117fe02886508aa3054c02880f501fe050c2ff94910aa213a425492590ca30c0c89245ff803e16022a8d49109024c0c03f83090bfd04760a980510d921b7408e9259095a16f427581030aa2115c62f411d8d92014493a8153023a072c0ee80971ef212ac07f84eb09d21494327d3031efe01fa0a9c0510bc6054c36492750d66027c36c83bf07d24c0c328864e8d6701440a986c90dba051492c84ad0d664c0c373836504d21ae43d094648dcf1b2469246b382a61b2402886510d651b76123830304f1193e087811d012e4cac255937909ce16742bc864e8db305140a986c900a249d40a383650bfa496408e81cb012e4cac21984ab04d21ae2359c4ad0d6315cc273465182a61b24028927509025122327c64f0ca21a2e3d48b4a8ca31f1c4ce8ce706a610c473d8b21233e2c4a218cb1f233e2c421a9cb19233e2c2a11dc6c925d9054e21885e3028a177c0a3805106a618dc400823b06ca082c016810f081a10cc13783030ca21ac4345815324b11ac65a28b21166e2cb45898c7116a2467a345c02d0f5210647ba8987265e30a42a78559102a4dea328cb4b160a2c5459187a90c5e15ea31bc40d086d08ee403823a86a710c401681470bc6043c1df83e90c6e082c1a986510d160c3c4038d1322fe2874631468b8c9e1ea49e48b4516962cb46388b5f0f8d194613580908c9f261c4c28bf119d61f1c58a919f164518de0a28cd8886305142ef85e3021e10c431b8365077e0fa4a0c87a9130e26145f88ceb0f8e379a31bc10f0bc605142ef8431041650f431b4431828e014418786cf237a17fc98182210416177c0a285e3021e047c020864f090210c431b464f828a50f2218c0510d9e15e421884e68c6f16dc0f694190b0a1ea44c38985190e33ac2ea8de70b4a07cc9368b3a8bff09e41b684328bfb028404e830304f2326c21945bd80a23de427584e903be1494260d30326e601fa218c051086209e418f8eef023e091492c84a90b0110c6249810f0b7a10c479284c08b7b043c3db84c1863e0c3c68794190b6e46dc0f69185085613022dbcc0d162d16060208221048209da2bec37f06322fba2bdc987130a263c6148ceb1c92368c03a865f08ca48622adc20b1a6a19ac348451f8b0e2c9227ac3e910161f52271d12b01dd130e3d09474891f2b745388ac68873467499e43b3960e4dd4598428985122c0a11bc2171651080615f82c5087101ce0ee843a805b08dc016807301de123c5e783b31c8e080433c88d70986107c2838f831d02451a247c2371d4e123a26ecb0509ab2c040838ed0891f123c11b807301de08040168ca928e1123e402823688c305dc8364419960a2c0473d8afa87ab1b6c35a42ad83224dac99e4237805a01cc20c8461046e3a941564237883208dc20691fe82a704840ee8153203e3ccc2f242378766118420c8073040200b4261840d1c861fec39183d50f52261c6438bf1131a39bc5de90cd09aa0f8c4c78e49130a33ac61490f118b6161426783f3091e368c81994c91c761f1c3e183c721de146c5bf806b1aa6069c5b188e9046e2afc23e869b021e37aa11bc66d248a08dc847448f8f5226345de921d165e0a449228493045e123c84d44d593ae295c50d8b05159e521c57d8b012066069c92290871ffe1be463880a514ba42fc10d44cfa1662b7a261c8d70e9219e42ff448f9cce00d2230c419040200b4230841723fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4e5a520c6792269028e5448aa315ca2bdc0518b0a946b0acc1884a319e5218340468655240614b48a34a2da33e2c5a512c58724c927c69078bf513d927a63218cf1241d26ce108800713660d240c7903a93cb205c81c84410b55274679e86f48d4f4b3435348a58fc20b6c3f242d3914a205c0b182d2937315bc768498b9486291c53987bd14a5260e20f801492ff16fc2e1852d0eb1254e19083df12a525ee0d88b2a92a74b8c4a949599fb6437249fcc2111ba42aa49ecddd0d7333745d443ef94c2116c35c401987de1f5200bc7950b4d005601891310f52261461094a12692006400b801514720fd44bd483188da397433141e993da190c82f40458b1a190c72d4031a94200c201fc7111d2d00c60f4948f002e005400c897f00424d2401f8e750e4a005400b801912fe07a4a47803f006239d201fc6c51dd900c699c93490c7207a4a4786970fc226ac75f8831267225fc00b8019002a011401f87970b0a16344c1893d0bba43744ac80311bca283a418d3390c72005c00a801924b2386c3f089a910622fa48968ff1124e24fc189840106f120c63368d3883d34ce400b8015003225fc01081e91cea20c444b93489063005c00a801912fe00840f48e750ade4ce401690110c5e20c403b41e983d24d2499c8639131507a600c81e89317005c00c801512fe00844f887e1002e005400c897f1fae00824c4c6bf214126062ee825a92ff489c92c8e1b06ee103465c8be928f525f64068f8c92f732d499c497783ea13d4785855092cb039c2d44961863e48fc34d824f0f2525468d987e0925b2be4477cd331645231e06e81030b522c1a42ec10b12f91c1e0168b1f295e2c72274ca5f005a29ea076cbf11852161c3e387c30b4e0abc0c7851b1aa6208c035885d11d2257c38388c701da0cec2748926918f002405e8e8c8e0f30a42c385a70a3611dc383453f801202ec5cf911f0a7e13c227cc4f91f61225e3928d450c721e5c72d452b891614ac2e1488fa2da4ad243ac3bf0c0d20a65a788198c662c8a40acc15123d1f2e33e8c7308fe026c96847939422032c7e54783a60a184430a877d8aaa0c0a1d3c79f0b3a167c1d3824314c11d6e31c8cb517ea3f8238cd0e5005a16f638c85bd15ed1d5e5798477165d1c6e08481a10fb51c662de89888db32b44567924b15bd1ac65a793d30fc1193e3e187c70a2a062496c45ffa99e01fa2fecca31599173e2f0859b1e8d168637d92388a9f12e41d98b071daa43942d3450d80ee2c9227cc8f319d601da12bc2170df245b210dcbdb0eda02941528257043513a68d787068903120459a44e789264752240c62f1b8a43f20d8c62f063e2cf40d88f3b15de139c22bc31f230a397c2f08a690f7609ac77a41b1967a0c7c0d8801b003e115c8c28e5f02060d849478ef488af1a0418f85ed14e906c622b8b47063e049c2c6862f13de28cc50880dd020603d458087cb1b2e10fc48888dd0bde17cc6cb8917175624446758cef2176446429e81b1022e21844808d170b9613c222bcc3909022cf418f862f0bda178c2f0845715de2c044888c211b8a2cd433c87a51ca6284407a80ff028a16845b7869b08be0fd437687490fca2d22240cb3d063e18bc79d8aef09021784273cb011b8a2cd4272c67909831b1c8c544819e762bbc2c687b922561ff459a93b116921204336892319e62ef41fa88190d45120618f8f3b15de01dc59a919f021e4c1222bc5ed0bc617845778b0108ee4dea215d3310b550d8ea2c850c8607073432a423f904a23c42c290bb0ba224ec00484a4826709e413b83090455047608e8ca5023a04cc11f83e906050c2e3d087a308c50c0e6be826b17d108fe09983e909d20474028823f06120c0c03f830b01ea16044f4842b063e0d74134840b06ed0d4e4008411086d0c2e1f4811d00a2343c799905b064a077421589e8847f04cca1e84e9237a089403f805104f204cc1f4823f01ea053494785fd09ca10aa0a7c0f513d104ce0a780dd02660c941a9835e82ff32e40bf4133823a053c06e8f3303a208fc2f1830b0d9e000409987a9131e39243318c9f1fbd04ce5a28b2116962cb458986f90c5e04cc3e1430b823a053c06e8f3303ba13a42608051047e178c185820b04420d8c13c830f060610ac4c0897f12ca256404d90ef253d10ae240842b00310d8e08e814f01ba3ccc0ee84e909820144021848106c6326c215c4a90d610d8e08e869a86a7053c06e811d1e66108c34d430b823a3ccc1b2842b2379053e08e805106a607440a780f5047e177c2f183630926139c22b84e9061e1b3c8bf830b237a007c94744e7823a327a1b1c23f023a327c2ef85e309ce08bc22b830f22fd0d4e11f85df0bc604741a9849306c60c3c8bf822f193e139e27c8b13161a139c58544f989f22c0ca798cee89f346e457d8afd09cf1ea460d8cc689cb09a42734353847e13e40a680f509d2177c2f1811d00a20d4c2728279237a07dc64f835906161496408843c89f30474799869b063e108c1af44e9823a03fc0ef8f3289cf102c1d444e5861e0d8e1b1802d08af07b4a0c91b90b6d0d4e000836286170144185835300fd0d8e2a787a9130e1b9c614865120010d4e028830f0af245fc2738481008508fe08e805102aa0d8c7ca80dd020607442ff8457047e13a41a980ef00021392274c23f08ae04747ca81dd00a2) (ReplayFast.packedGroup 6 0x3340c9895286d7260c3fb433d813a0cf215ec31f06e631940df8284853b2a6c1bf82bd053a2a941b58a9d05622a8c20685b11562393445c8d1e8b6316343178dfb1c7626744cb8ce711ba3fe21d5cbf1124a1f1c2f983bf02b60ee21b5caa3053a2a9465c810f0b610a7654d837f14fe00b41588a9d064e10045b6802d05622a7420082bd06d60a749a881710756349c55543ab9d962aaa14ec36b005a2acc54d82b1153a0dfc1df8f4507b22ac414e83ab22210fee3c7842d0f150eae1d5850115550eae37b8597005a183430a808d0cb615741d586f115550a765518639148e282c5508f230f8e26744cb89a11daa339c6108c6d1c922e6c85d88a5053a198a1b5ca9b005a0ac454e82bd06d62ac45518ab314160fec30c92bd15410fee01682b1153a100419383a115550dae40683fa857b2a6c1bf8a7f1a460af401682b1153a0c9c1b58ab107b226540b8817915563d945c78b6f1a4f36240858a3891f71ea464c88fa86d72ab473d8aa6857b2a9454d8d23154618bc1b58327153a0ac415e8ab119ee349a15ecd23100239343fa855d0caa077415e436b954a2a8c3178a9b1a460dac49b8d271562356c1588a9d07b234e26adc8011c9a3bbc6a6cca30fe934e6552862f1fca0c42693c99d126e198c3e38e3b03a20efc1888a9c86d7339c825919e86230c9c219831105660ed2188c32728620c4215ec43b086e348c15e836b2626349c3fa8ab29a4f348c01b911b1539348e2068401156600dc54e4d21860e4e1a1a1c3430b55347e8f7873f0e8a0c0c80f4d138cea249c0f786a28aa31f5c2a887d4975b0fc45d64c9b90160fa47d484f51ece1c4c64d4d039576400c31c802d159533c63178dca99c3471c2f9471b86b21c6a0ccc3e919921c5c3c081991f3d33763e990630fa90c8e1918325012d334e1bd813f027a0754a0b4cb38fee1fd4653d1f91947157432a4c9b83423cfc7cf432f865e025a258c4b1263e32ca1d7c559039a0052182c2490d863c3c98281cb23be4d04995867d0d76047c182931f00aa39641158276860b092436186bb25a600541829171075e134ca12878e94c3007c33e8a6098e729c45a14c2f969e2c9460dc7c31c0a471260acfdf1bb91cf639d873d00292ff6393951f0ed511be40b846f16fd2fd6205801497df1bbc2ab86f28a471bbc37a85230a152f6620991e697af418403b4bd590163cfa5e9c66d08e211e40158dd90b0e32ec3928ccb111247c43f081ef1352249488f85ef018e14f4803421ba84e1bf410d406f926e24d476a8bf123d601bc3e34bcf95de2bcc574894d15d52f2e58f892d925a2c6249ecb3515d624f45934bb795de2ea45954bb38e4a3f521cacc8718520e52370c6e123752eb678587d490cb3d144058864973f18cc7084b9587b253ac7a0880b23ae1c4498740fb81f6025a5c3cc531766025a358c6b116712db608f837296b7339c76a85bd0ca236ba4e8cb0715f2041c64a49319b7a1f0a142c28503c1236e14b8e7e8e9b1cc41fb87e28e4344243e146098ce641f2207c411081e00522c0c2c3044d1376202948489231e8c81743a98cf21d244e88ffa81eb03d4363824711b60ea424886790a464a645ad449181ea091c46d86c70f7619e423184910a5a13743d18325012e14960b385e689bb01ec33c89308923091c2c0831f06ba0b0c39043a98d8e1edc402824b0cf2118c0f593571cc61e9404b8b670a120234297933328f10d5e3198af486172cc43198b1881eb010c07a82478d8e1edc212933a81eb010c981852307a647041df8463023a16049c286f7048e541c07a426ba1da278a07ac6f701ea09ac1ab830b0f8a53044ce85831daa31e42d587a905110d5e5a58b2f0eae18243d48797175909ae37b80f501ba0c2c5a58af3165e1ea44c38c8704d50c2e37b80f50f8a267475f8c790f522cb4578826ba82a4352123c3bf023a03d412387a9130e2fc43e28b230eae161c732424796962c842c38b6c81eb2c0c8888b0480873b3407a804311b6025a021c0431d9a116c6be83571741010e76680f508c604742488679048e1d2c13586bd0486010c282830b06b9091e2c0867909ba1ad435e86c7048e09b41d4801503ba1044292460996962c143ab88b489bb3b34231811d0b02124437b87230dbe1d243a680150cf213741ae87a30616514a26ec0f501ba047433c822106ae025c3d283550b063f7c26e8609202616a25bac74b0e9a0052135c6b504d61af25b6cb45165a3b5c578458196da16045b78a2d81fe50f22c0d43d170e20045b68b75091a03d42c08a2d012d0ea6123826d07520052516c31f0492329499d80990f4a043c1fa84af28661af43918a2d169a2c4c0f48b20945b3f7c58e87a9130a308467587e514592e1e5b68b7507d20c7c1248ca5267650f46be814323be2dde137843c96eb1e8433d867d029e343a5b6cca5267650f40658c2e96d3167c6eb4b678cf2005488b919296bf1e8419183251fed27a62c689e888c70c7c04d852d0a5e2d7c231801f044219f453492f10f492d7e07e859b0b8d118e18f809b0a5a148c04b867b0b32118c2578099a68a4cea04bc0970131026e7e993030bfd026604d809900292d6e36f86b496a30ecc9d54a7582d61852538c2490d8629023a1c7430e8200520fdc6790e82201c74981fb0aaa4efc97c8bd294ab12b47df4a51a7ee)) (q (ReplayFast.packedGroup 6 0x165c70092f318724fd41938e8f03d60eae79a8b3c8363178c5958ebb07562b140d88b10875702241f083310bc630e45a385ed024e2d24588858d0c864fcc200832719720dc40f5810f167a12047d2809703fe0da41d589a889032c4458085a50f06247a1f0cb2b01124bcc2408b0083d7006c08f920482af055c1f08b8d1de21f4a0abc7d70c4a3d9a044c1570a5620ec0444157939207cc0ab8c29126a244476a81eb16922c440938a3316024f9446a880b168d235667585a518423bfc65a88a518da198c0db8e5c82af055c595483b901607aa0abc1570a562c047b08aef21922c42295cac5162238044bd8b1e82af07ac40589f50113178450280890f3e19ec76185cf01ee14aa044c5e11656090c5028aef00ae27245a48b47066253f40f98b110d2e29bc4f78157126a24cc46a8bf11842022404591cb22a63d7c41d8d8082af2cac4e481f316922c4434b90750cc62d640e8815691ab24d44998bf11842472c3e38cb5114a23520abc9c903e62c440ab810f1e5617525abc08916ad2d665378a3313de247c6738bf1126e26ac77f91531b0222946a9914111022d5e045873293eb2c445808da3165611dc7b08aee83d727245a48b1114de27bc72f903516022cac577847713ea2d1c0f58ac514c318e46d1891118523b546108935133a1f9445290750f8e2e2c46a41eb939227d45a38b2b206a2bbc72f8b0108ee2c445a48a3313de07cc6d181b1122230a476a8b1f184224d44ce8eff03d6241456d49f596562c444fa81b1163e437c0a649f5a06a315455689c903e62cac5778e5f160211dc58893e50d2e28cc4f78ac5042e2cf494e8b1f1b462e4448889170cde19c467588dd175617547f085ef223e03048024753881a1fd4356875326b654024e4c805081a234459e49838e922cf2404c407086d1e0e5808b1f168e29bc51989ef185203b4328475d98d60d223acc1cf17a112062408b108b3f45ec580454d864a1b5a292c597259a16fc2e19381090e1d62192c3250a4a1b44016814d09ae16da292c14d01960c9401685b70f76177426bcb4325ea2f3c4d58dd909ae2cac44b8b2689af510c7308b32864b032c36382432256177402a832508ff0f6c3db44278f423abc76143db9a4a109c99d43638492298409943258196091e121822ba256177402a86c704550426363810884871784895422d996a2c3a065c0ef01963d840a6922716822ca459e822d15fd032e91380ca821345240848d24845709248a48d2514c2042615d822a8197090c084859f0036032c07786c7029a0924195930504ea19dc11581910f05090e0778243084e091c3d08f0e848f042407786c70656462a121cc5501dd04260a6802d021203bca0386c71392501c7d087230a9a2d0a084c0ef1d861b1c016809707b6090c35b875d256e02740928f0c819703bc363802d097a44ac0658ec302121014a6385e709ae12ac93a80968213032c084802d01de11fc309933322c20c92084c0ef097a1b1c0168363048e01ec084832488ff032c07784bd0d8e00b44d28325048e00b407780cb134a0c942ce8ec3225605349298524864b12f45af8b57012d091e01684fd06c5032e0778325048e0d7c0658ca4848f091c077414d829a11fc30f8b8f1a32202c62487e9857e1e2621e8435038227d20a6c47f0c3e2e3c3c480ef005a07ac68c880b1872312415f8c55087a053496093e28fa30bc404b47cb84921aea23fc78901de00b40f5880b18aa22849f1436388fe4d543e5836288ff155c3ae9285013a11fc88b47898f12202c6e347898c3653aa3c0cb49169e2bd476b8b3089831e8c3cf84c08ea350a454c471b8e9e1d4400a44b38aaa1bb2253c9a911ea15bc60284a685db19e446887491d26073c32a93f91f85066662784b303320bb46938b5913061b2c35f8afb15c62be457e8ab90cda2b3c18a8af7093a4942259c9830d9a202420087d12345066640487b916b2260c366943d09660fa46be871b247a2fa4958814503311dee18a88aa8eeb12748c08d408967202482c442386e60dc47d1801b04a50bbe642843c85db2d642d1871b10121ee46ad89830d963f7c32985e705da108c0a381211a42005425982ef0e2a1e04624843c8967202469089830d7e168c69386cb0d9a475c21b843b18921e243c08bc9261a157c70984930966007c1298f8722ae43fc98a8c4c88470bb42d18b5913061afc366880908461f4c66e82ef0a4e407c183942a884720243dc89830d96168c2f38cc903be260c3c085a30d961b3402b880923f636cc21e42ef8b462d6440487d50fa633742108e2c85db20243dc89830d96168c2f38b591ab63f7c35f8d270d9a015c39187750ef613d47a087d505da358c39d8e1316860bbc80f83f508461fa48fd89ab01ba3f3a177c10f028e10ec1fa92730fd248dc42042ed85de0bb4690814706ed358e00a81210816407a6adc9830d7e1b34a4c8d39a6ba47bc92187450605349e5ac8c4f0b79348e3198af89a3f2c6c2c38afc99cb2b9c2c38ae299ab2c642c38afa8e3701f403c862719a90666a1e831f03321c6c7484c65822641e25b6cb170b1a2c925acc9830d7e202467280ee94ff163458e4a0b953a0c5454d40db81b6025a4c1c8090f6d048e57083151595010609180409097212c565451f8a3e2c1a32dc6c716b10f7e4028e32819b0c841ef91ed0776) (ReplayFast.packedGroup 6 0x28261088a091d692f7e0b687a497b3186c9ef4bd18ade35ec3b98539059e211a0b2c5870be617bc29f8165011613c25dcc30f100e103464f8b8f18c606fc99b4b8f881a10d25bccfd915b12d9e127804096bf5274a8b4b59a3fa076251cc63f1a0d054631f815081db30a407691ea94330c64071834c94131e5c3cd8cae88df345c347868d042211ba500c67b0cfa524225dc4bb0b4d27d63fe87f493931aa412789b582fa1e924c1c66d0ee925ee2b78b4692b747c49f7421b80d2086a4a9c94d250524ee3368bfc9263007c5b348d58c722f7a42ec02d10b9222e016888a90ef00b470e45e596d21792353c5970d4d2196191938e87531d241d4454d8a9a000207ac4bd01e920ee0b98a008fef0c7c983459d90ca53aa178c59d05e11fce2cb8bb88fa338fc07e4783864e2f623a9c7491ba918063008b688b374d7c0b6432ba53a05320bec599065505b6194817c812f05b404b417382e6025a079c0f3012d03de07b809682f305e404b40d981b2025a068c0d1012d0cae2cd809682fb0cac04b40d581aa025a05bc0b7012d007600e817c8037006c0be41258036049238fc941130d1c4654b8ab119022bca358c0a1013a195450444e195762c242708a888d332c8c3178b14887f10fc59244b5896a2a622e7c8290d6116c658f8b2516362b9c44b8b088af72af401b8ad289c303a449844dd80e22a4a21fcb1f087e2c6a25aca8507aa422a21fc87f15cd00c6402923b0fe61fdc3a78411006110c650c8fa5012d0ffe3198aa487ab18cc545432f887a0f5421b42f5969e4f4c65842b387fe0e1404b4229a1d60bd4796416f82de025a0dec58518d903f6196832e811300543a58d0c80430224562802106260fa41ae820b168a1e643ec86f71b262caa010c31301122b141f4835d0416343c3e08b450f3228cc4f781bd15b60c7418d82b30c463bc407e93f1053e0084595843f1036364c4ea895b04510ace580831301122b1468780dd168a33fc75b41bd81ba10c44008b49080206f2143c1a11de2186c07e82b512a506f63cd831313822dac15a815b171e3bc458f8b010c663fd2044cb450f360c4c5378a33062a0c6456d83d9080226544e0815b096a20045a484dd09c20acc143843303a206f47888015024e14cc58881f30cc624dc4998ce71842175445280890fc913863cd8b8f1de22c7c5808633223e24ac76a8c790b520cdc3d644dd862a2b6c25a8801169226540ad83d9168a1e6c3ec8b3d0e22538458f863319ee24ac2f944b588020f646df83ab0fa910c61f488a10faa068425a82c316de14bc38f8626875714bc21b8435033a0afc03f41598c5e05640f943a98cf226d41d4435383ea14bc3ea404786a6177c58084dd130a33ac218810f131e39246108987124a0eac9f28047023a2b142708b4903e62eec7f0837704922cd42bd8adb132a3cdc7f28f328af71a647f844e1821e4f94093802d1c9a2c7c65c862d15b630ec331404786a6177c58084dd130a33ac218810f18420eac023857b0b6232e4270831f27ce20048be875288631694218802d169116c62bd8cb909c21e8418f832b27ce260c86c457b8af616c4400840d12d248243fa45b184262d245dd8b3d06ee2dbc017457b865213861b9840d169207cc3e842138f420dd41019204808f13744c28ceb130e30a41d583530bbe2c040ef8a2d0b62011c21884e1021e30cc6cb404783062ab426e898f1c922614675898d18b2261c61483ab06a6177c5808071168a049c5378a3313de2b142d8837d163e10c4317926b0af601d46d18b9b0cc6474c02385370506084c0d5826704c60b2c49d45b1805a51349f344dd80e21ea45a243ab86a6177c5808127168e13740168b1f0f0618bc48f90bb021e327c65c83ab158913761a985df168e2c040388b45169207cc10487a887ab0b849904209930a082461088a486a7173c08f41b1820607d497792c11de1047e5778071168a049c5378a33023e2cd49d881b0823f01c45a281270f52047c4c28b4919d600b42068b1f086201d4087849312d232e464f8f0d06e6094456d8ac50f421e8c1958a390b622d1c4008e4d0ea6407426e8c4903ba0d4a08fc63900e22d143d48985184233ac3e8810f023e37cc2ec8ec30e46124c1ea47d19972337ca7e45e58242047c3e845cf80e217945a2827107c22d240f9852b8492120478784d786ee043c5a287a91be626143918ceb1e72130a240c3f519f50f8613883e1168e00b458f8127136e103456d933b0b622b121f0c7f9167909c657793b100e22d1459a812714de28cc0d8c7a9130a33ac03b8b1f005a2d240f98d410bb21e5c2c88ea90f52261461093ff114a02260db893a80e3022459a81b115de01c458080ef163e2c443178dc5165505fe405903682b300b458f407b82063362038c5e103622bbc0448b3514922d241f08a590dae05fc03d810103be01c40ac861d034609c458f84330c660fd43f289ab19ce115e03b8b1083d73ca40f543e18bc230e20bfc1b101121b5c22b817f158907ae5d1914d0dd905fe5a381b101121b5c5248b49166a2cac3368aef0bc2049c0f5817f06520c9c195802115b62c4426b8d450b621c8c58f8ba3224e2de20bfc17f0f490eae2d88ada83d7160c2cd85991622025c67983f50c1d05fe0d883ab1dde173c08f8e3910ee05fa0d8c0890bc606c458f802d01de))) (q (q (ReplayFast.packedGroup 6 0x22943f28c791f361d8c1f181b71e0a2ca438289eb178d0f8e594870525d5076ea0386f703b629fc5bc8b3f063e0f8c77787430e3e1a6ca1b8371161e043c00a824f289212bc7d085bb100e1ea45a1898519d627b458e800f0bc916ee5a08b79167e076c53f871f280e0c7c34d83711ab216ea38fcb79167e10345a183f519f62c3a210d30308424e521f1c1db16822de459f8a7f063e384ca038b0f07c600b4403840d193e2c741b8858d0b760f9491e807b0e3e2bfa2ddc437086a050c18685ba87c72d045878b79167e2d0c3d48987131a26146148bbd184233ac6588aff1a020f8c2c281bd17ea3c848e78c2a99632d045bc8b3f03b629fc18f8d59230930ae5948bfd8e0a29ac5af8b3297eb1934894471f8e3e1ea25bcca7f03b62de4a034a1da1fe22ac23b88df14392de640784bd1d72397c0778b791ca62fd40a2950e97eb0c7c10987a496f30c7c9168a1094ff2aaca038ac306fa2cfc407885703b6501c5558ac306fa2cfc4078e5f15fe52c45768e1301de16f48d28b28943b409c62e4a0d88122fd2436c31f28e516ee91e836483b72a44555837b15860c7c1c08b3f280e1bdc40787b710ae1b2c7098575247e1a6c117810f03b621b419e83d316662c3c5068aec83b701f41f281db142515d6204840b002a203c42b8eb9063e284c50e8d7d06c23e4453e84210aea16e42dd93ed0a612876113923d024a2fa2509c80f063e0f94186828508792836211849d0efe29fc8c1486da47e48f46be48218d8215dc3c546d9900e1cfc71941c58db2071400d46d9a9ee071400e465b9aa6168410c8694826b30843f288a5108e06cc09a45fd99061cbc8f245b5a3be0dc223fc4770f2e27546a382170432084484688331aa614642d784cb01d2012a164c7a917e63d7a115c2110d2103c63978820816703c405986c524222b8411582c915be0b0492e87c3134239244ce80f101663d845418acf202a2b42164c80b0166403c07840b381662b8456682c115b608ac5678ad10c72377449b8ed51b4611dc56a40b3959a0b241608adb04562b3c23f8adf01662b5223fc0f10ffa0bb456c42c985822b6c1158acf01e211fc570802d15a62b548148ad90b6a2b345d489171daa23e44ce82c916a6124c56f83a91ff627d46e88555143916d623f8ae101e216ce362921088ff2b5456c866b05822b6c1158acf01e211fc54e86c723162efc32d8acd092611dc1648ad11856368a23fc66f0ce21e5c1158acf139e293c5098ad10c7216cc2d4847f126e24cc6738c2118da16948a18cb5114a48aa23fc22b159e1e5c078825508fe2b345098a4f15a216cc2d485b50d0a119431c866f13ba158495d84931fc21b6448f8ce7135625445fe45b38c721e5c4888c2119d631b42d945b58c721e5c2d3891118523084675893508da16ce2d28cb5036e2294662447f85822b6c1158acf08ee15bc2d38c29126a277456842c1897a03c2159c679056508ae5bc80f1045612f456d422b8b660b04078822b0b662a0c1608ab5153a0dec3b180f1140a11fc56c8805012916ce07885e1210a281456d8acd149230e45708adf29be08c48e4447f95c22b340248adb0ade03c434b8a4f14262b7c92e91c91da226744d08bf10e5a21b472481b90bfa10be4ee87df094d0b0607882c1085e16d466f442f81e2281402b8055063e0d7c66c87c9141a1b1c23f4057940a0c7c12185e11cbe461402b842f1c310b0607882c10bc2397c08187bb0b9216cc2e242c181e232c416087c902fa337c2e34c85863e0dc45f481cb25251f2618f824f19090b060788a05159a12f456d856f15a20c7c2dc835f19b20efc16092cd1de22b4c56f862f0cbe24d45f8925d0f9132c607887bb0f7232c42d985c519bf0c7c97f87a50cf64f0a2d9c31f0b66272477a835e99631eec18f85bf02fa2724642c37117d231ae0e5812498d3314c2848fc3011a19525dfc59b09c9192e3258c688f7f17843df41399c6201da078cad715aa2efc0788139100a4bcc566802d15a619b4568858d0c5e3016744872323b121be317886f00ed04e60788bbf02722b3427cc5dd1d7504e656b8bbf01e204e456d8a4915062a740168ad309f22b4209ccad51d322b34568802d15a619b42c6862f1d121c8c8f740f195a22b54602819915be2b5c5708bbf0b4619b44e78a4f1426203c9138e5f13022a74541833d159a18e4024849d1a8a3aa48d08731128621a4479918f21ce35b463289ab1dfe402c65a883f108e0fd40d6885b034e044c8aa901f02720dec9498125016e03c2632cce71bb217442ec8cc7018a3192631c15d1049301656b8e0915be2efc5bcc80b16f12efe0778ad3177e2b843198acf180a2b5c2c38ad50cda318c566847720ca2e4456d820b101e3b8c53e926298c72b8456a8ad1187632fc56d4c3b8c66161c5d989ab1daa2f4c2d34c05977e2b5c0778c05159d2efe5df80ef15a62b5461d8ebb0bc62b445418adf159e313456d86cb242131363178a7994f22d4a61dcad9177e1ff461d8ab524762b446268c331505313656780ef15a61ff46a5891119d6103479f919f021e407a61dcc9b177f2b5456b8acd177e2b6c567897315a12efe56a80ef15a62b3c56684770b0e169c4888ad919d632243168bbe980b2b4c56a8ae118762b346028ad0987752c47048adf1867202c7734c058c8637125fec32b15a5) (ReplayFast.packedGroup 6 0x1d540f986068917165c1c2848b0cfe31a2245c59702da1e9443586e32a2253042ee90d3258a122a435c597056600b45a4886b14a24bcc76994fc90d705b42cb838500e2171ca6093c32922141c435927b0ca929462cb82b3070a00b4794848b295201f47d78fad2a25135e193835509ad14ae9e98b3889af165c7478385170e05e43c186152196005477c8ea089032aac8358aed215a2a421f0c4c125fe31541ed8108823f047c6cf86110c2a155400a411f82ee2ed2048cb1100e22d140488b1f005a2d2408f852b04e1024608f8071168a2bbc2c68ead166a092404883e11692120426b409195de163467b89ab1d5a2cd41248f0f01220fd49078b4890430fa4197835c8f971dac3b982a5059e3d223dfc56f133e26847378e490ed61dcc15282cf05f23774456863b17a11e3e5d98ddb19751e363648c5e8ef7323c723473f8e56191c64545499902152499246458c5e414c8cf45638c62158c32f45e58562391c0594575963e13748bd8ac481b303646c140d18f4a284424880d1264e47da2b2c66d08ee31043bd4011802202ca2a3c679064e3a3c48c817d20320a5c26892df002a4e34786441fa44e2ca4555825917d6489c1f186bf1c2626040078a2f14d627ac5998aed16862a445878639093a46844a189970d1e37dc3e2820b1afe2b0a1f1c6bf101e0cf469c42d9863e2c5c59d923f0d36108c117825303ee043c44e9183016a2db211bc58d0c8a044c2ea41558d460b6434f400f883e03147098f9b02aa2cfc40783e30a8e003c561856515da15d42f08b0f093a08dc0598ee308020cf480f911b021e08bc8c085d88aeb055459f8eb91f35003e2a38155167e3e6c007898115d9003e7cd8155167e203c0078923177a1edc7cd8155167e151c12c841f161e12740628e130dee1b34351822f0aea48fa12cc80f1cbd003e7cd8155167e151c58783e3083e1bdc6a082590b1a2a4458e87bf0bc2003c5aa4259824e055459f83e31f36203c20f86f71dc615d418f8373021e096458745478aca2bb42a38b288acb055459f8cbf1f35151e57f83e3083e3714587449b87be101c9d48745060631821f1c3e3274e2d0a1f1c02d163a18bc5874155818a384c4f585e50f5205540168b1d0b762c3a0aac49b0aca151c0aa8a91083e1f2c57687a9130a30844c68bbd130e2fc461485e516862ca465b863f07c63d7c81987c715862b640c7951b1be22bfa2b2c0c51c26107c3e58aed0f5226345de8cc1161d126e39f841f0f962bb43d4898d177a03147098b4301e2107c3d48c791dfe2d0c59480c51c2626345de91f1130a30844c389eb17fa107c3e58aed0f52261461087e5036e3c145874155818a384c20f87cb15da1ea44c68bbd23e2263c72489851842261c63c89eb165205543c68b4309363bfc0a88bfc8937107c3e587c115da1ea44c68bbd130a3084594878d168632dc4c78e4902aa29ac0628e1323e231fc4c38bf10f4e27ac7cd86f70c6618fc58e8bfd0002075c81987c70cd2063c2b0849b0e461e3c1878aab03b6345224dd1f1198a1f8a0aac41f018a384c24d85650d3e151c32f40f781ee05523e5c7a9083e03147098987131a26144c78c79177a308472491f116521e345a1841f14da2fc425c89eb0bca3e6c3b1870514d61f2c8fe8b5f031a1f1a3e5ccb714da1f2c31f8847121654123e5ceff1c4a199a3c6c0c51c2627ac2f2802d163a2c3c3d485bb8c5e16ea39fc02d163a031470989eb0bca2c3c3d485bb930e26144c78bf119d639243e382af124a16342ea8eb10cc6532449385f30356030c6a9838f26d1107e0628b3286db16345ae417b82f2036a062cf9b0dee1f0406284b902f62c3c20f8b430c16076c1b685ba8c530fd46d489ec8c171b0c314830f05c219ec77e45bb8b762cfa2f2c7031651107e0bd91ef1f350b8636187ca82f72c3c7cd84bd1f361cfc5a187231ace2cfa062cf9b0dee2bb40bd8b0f05c203143a0882114aa107c3e08b3f03b63e6c3d68985184217944038b428bcb32d41fa9044883f3e6c062874115da1bdc4078820818b2bb47cd80c5097a1f047cd84ab0d823e8439f8b43167e2c3c391817b03b63dda062cf9b15da1b04062841f0e862e6400a44d38f5a308c7ea441f8f823e6c25e8b3f0d82362c0b682e1161e05ec0ed837307ea073c20f81c716864b0c58e8b6920d903160b68aed092603141708b0f0f8205ec0ed8f61167e1eb44c28c2119d601d458e802d1686341465a40c589262bb458787c102f6076c555836d167e1eb44c2898f18f233ac63f8e4900ea009458e802d168618e45cb8eff0bb217445949031007203143cb858f0e0a1c0c4e6806b28fa27521b6c4bd1f350b8617084ab095a124c3e0817b03b63e6c36086f7141a0db459f810f161e3e6c181933f168618e4781436d941a05b440785e516ce0dc2170c10f161e1f040bd81db1f361b046c582e100823e84391873f168618e474181e90f5a2c7459f8a050c150b867cd86c11b1605ec3a18fbf0d763e843d08a0104a20db4a7b841d08ce2b0c8f78a5082f71bdc7cd824925a6166c3608f0f260a072c00a874305c245c40bd84d30f1d1d863c68f850ec108de3e08a7f03b62aac1e28315046e1d7253fd2271f351c7e15880b28bcb1d0c00a83070f1916ee31c87ad130a263c63c8c211c9240c477f907508da1eb44c28c210fc2)) (q (ReplayFast.packedGroup 6 0x3f7c43c890302c9143658b8ab316621084565821702622a641bd850d13022c1c38c8c311a92048c4888e4719d62c944de8cb88a1b2a6409886c505022d24559842115960dec5988131169e28f4059850d0bba280c098450d960e391c263cc4d1649108609884211ec228142658b4288572dcc4ce4421966204c458b842b29622d245a18c9b169e131c675850d045e10845f489bd164914360988b31167619b421594b11686326c5a78b490df2131c286879b11ba2f8458b8ab314f628fc35192450942127c3948421164a3f7c5a987210be62d844ce8513018e3afc278899b18c6241a286cb1724ce221c5838e0116d9131e37c89970f8510ae58b8b3102620c7c16c923f0d36043c2108b25233e247c6738bf1135610ac086c10d0f2510ae2ee898118722d245a985ce884303bc2cb8b7885b3102c16c929308410b6618f8375240a04340fb85dd1afa10943dc4131970e04c45658b310dc62cec33682d911e62f846ba822f17d248fc642840b0843049443242d982622b2c5598af5170e2a643718b3b063e10ac7e98b310cda2c5c24e80491f6213242638b490ac211940cc880f1d722fac5a7833d05b2107c506840b1d961cec2108a131d9a01fc2dc84fb0a6110ae5988b3b0cda2bd458b8b070e320ecc286842b123d1b8e25e87810aa712f45a1867915ea2d242b78b31162e4ba45a786f9185e165c3d28e69064614242a98a31123a541a2a9c6191da21c8c51444cb8cf20342098cb870662154c0988b4285834ba45a7413195662e1c54c837b15ea012458b8a7b13f62cc410b92e9169e132c3b181311296227c45d826704c6004c117817b1bee2cec0dcc6bf148105ee16587030e0a20f2098caf5162e2acc5c38a991662085c97484cb0dc62d3c3bd837b0662012463f8c0111be1324263846503721bdc5cc862d20ce3f7c32e88bd028204fc09882c101ba043c14787d116fa0e140bd4b9995ea2c5c37184bd15ea2c5c59d80771a824e5c2ec8b250b0609f4747832709ae043c33f85b902f506e646f8af5162e2acc5c38a9916624ba426586e303723f7c5b685d083732bd45598b871532012458b8b31180235b48ac8e4918fe4ba426586e306f60cc453d89fb0b2e2e6459d8df7272e250c1c28e8f17c219fc66381b9016e41e25ccc33117311b8e249849d13122cea265cb4f06f6012453d89fb147e2d242b786f9147a30bc0598bc718023ec426584c9167611942498679006a1b8a5e3c6f9042e0dec4a589a112ea22ec4e2868f209a0bdc7af87990ce211d441f834d01be206a3bdcab315ea2e1c54c8b310f820dec58b8eb9169215bc37c8a3d185e02cc3bd86d70f751dee3e08679178e1dec96680fd1da21c8c8934bc78b2e19e451885be976b2174a4492cc970f2e1c42bc781101e215a3c0c719160e2c5c57a8b490ade1e041958b3120d22c9242bcb1715ea2d444888ceb10ae143659d80ef0a192e6633c8e8f0e3d2e1e72f85e1162e2bd44078c3916922d0c5a78b870cf22cc437c8c2f0b2e38047479396970f397c52c880f0dad2de67698b4296cf05f474740d1863e1f2406841c7838e006a5b2c3270ef5142e37786f30aae142a5aed3d1164d2d561da8413882a104c00a4a2f822604445b241c190160fa421a843d038210a40f04815902a3f82253d3c306bd0d2e1a583db094d1b8e07e877a894f48445a143db967a0d2c1ed84a714b22bfa253c34b0f760f6c3718b410bc62d5457643db8dc62d041ed8ac3094e24d45f88a2f14ba1f1405983bf197219dc9a84a2f8dc62d040629442894f1b8c5a08a91094e2bfc3f68b0e894f0f6c5618a910dc62d04a21869716ba2aac1bd94071652085c44783cd0796129c5028aec894f29ac517872b0e5a377431f87df0c72129ca4e92ea96bb510c1a58481940a0f8602a83e087b72a44a21834b16ba01543db848107b62aaa5aec34b0f761b8c5a085dd161e2bfc3f68f1912691fb631c89dd0cc61d947f787ec890309545488aed0092120447c8939274e377217bc2f70e0235e25aacd33165112068358aed0696510c39184810992124c35a8fa10f4219f420e8b2927864c5a410c4931eb11b8e140834b8dc6510c410834b1016397c363857f057a4eba53fc58d161d10ae6438c2908561a424ddc3e9137525de785855090431b8c57f944316521b141a5814d163a2c3c576906b20d11fa63fe814d12ee07d427a8e5f0eab3bc48e087e88dc72d0c391834b081a27d215ec31f057a20842058284885f250c4a58bab184239244cf8cb520ea35921a5c7550dc62ca45a086c706962bb4a03869720d62cf40168b430e5a2aac5358a2f0f8626845f88e4914fe2a446ee8151085d29fe59e8d3315fe165c0168b431556380456182171d823f249d74755a80e0d2c5a08b3d0eaa2bb2435c7c30c6608c23aacb1d0f86268472491c5161d1b8e1a58b3d15da2d04a038e130dae09545178a6b16522d4c76087bf161d0d2e59e94070d8a2d0470994430da22d0c5948b3315562d4c4ce8ebf0d1e37dc1058ac3063e3aec64f85dd0bc60d2a2b5ccdf2a1d122e245853b89ae1864a70448b805a165c245861b259a186414f86e3056605b459a81f30a764f74769453b968e2b6c5a484dd00e229bc4f78a33158a42dc3aa8c271bf64bcc303853b03aa075c57787310ad51b8e5a3802d16923e94893831f0e46) (q (ReplayFast.packedGroup 6 0x3a42b24131a0322172084c13106aa44ac598836316864ba43098b49162e0d8c0988b4f0df2042461792f315e904263098b49169e1be459d866d162e0d8c1aa81090b2e16fc232868d129630047368af502624bcc1b1415d854a1f2c17c88ad1a5e211c278815d0c6a17d21b1c36306aa1eea1b1c61316920d5409886d116622bd42a7899d16a630e45a7435586aa131c2ee83630aa62b2a1b1c35502621b1c26385dd0bc20154198836286ab04c491384c716864ba45a78b490262177457a8b170e9e2b2c18f809b00fa2cc437c8c2f0212165c26b83550a02195c3d293c30d4e4b14528474f9662131c5a192e9169e2cec2ee8af516922c5c0988255147e29ec37c8c2f0212135c5708a5d133a3afc3df8c70898f215c2f18b3102621b445f5813117aa2d3c54c8b4916862efc58b8b0701de131a394c50901f91b8e6108f5c8d67010400a46a38cda2c2a202c4050eb11a563fa92430e9e0c0a334c6f914c5197637c85ac8c9f236481844e3805a288a222c44521b5113e34a868f08ea45a48d7818d054e354a223c4470bde3f84289844f0a7a0bc623e906f094908963d4898718522e6c7329451232904260168131244e00b4098832502121b1c07792cd0b2e0e141128acb16921b4457a856f0c362d3c30c94e115c202d43168c26844b089418f83611f4a4f0a084c02d02620c9417892cd0c32445408442f1805a04c40778e4709c619e48cb824909822efc5ef920105e250449ac85e6821300b4098832516922cc42cb861b259a29649798385169e01540848309167609ec336820b1d8118c60bc83ba8c27489c09845cf923200522b4c13115660df45a6451786763ada145c1771761074e2b486310cbd050618f87f31741019e745811112b5013e5a68b490f52261c64384030d1e1a34105804f028215bc2b485cf169a1ea44c38c2900ce06be5ce8b1680cf0cc457a84650f52263c7248b07035e17b403387a9131e39244c28ceb131a29ec51f8b171fbe01d414186630a1611ec0e984df20ed06be592861b141e0a2c2ef862d1d162a620a0cb4d16921ea44c68e6f0ed616b41678065130e321c347820b131e39246148a7b13f628fc334865f03ae074c29c8a99011e2d8c45882f92042083c56583e906ca040c4639039160d013e5a48b4d0f52261c643868f04161a344c78e49131a39bc53d8a3f009e01a42878517210e1e5433485ad0a7206bc167808f11620be48108f911595013e5a68b490f52261c643868d0d1e082c4c68e6f1852100c53d89fb147e184c10b821104322acc3e58d53107e15bc41b804f02822c1c42f908d0b5105062b78af513f629ec41f88e708ca1ea44c28ceb131a2ef42d1847b0882193c06e8141153219742ef8309141e3bc459285bf00ea00ca32ec051237a09cc364822f198e2cea0a0c7a9131e31fc4c28ceb06fe0502327d189164a01d458b4141828219741418b168c272d343d48987190e1a3c10584030b9f2b2c2dcc3e91af9100e5988e270d650e862018c090a020e822d6c7a912121dca285c4a520de11ea0d1c6710636221a0cfcc2910721a1a06dcb690346067c53a850901b50856a1b950306e506360c6818f0281043600f86810a1502f6098810d0d8a03bc21081ed063e147c05e8215146627bc5378aad1656137458f8b35128e161c3368351128224d44a789a902a23a2ca5c8a6d170108560778331042a298c58c8b27154e289c4f18cd50e4a181c3f083bf135626a44d6835f1daa37645f889251cde03747ad90430be617bc81185ad0c9e110c0af421581de253437c8d1f1636279c5338a2b01771f0c390899711ba17cc37c87c3132e30844ce8ed50fc21f94452872b03662d8c48080bb0a2611c427840bb96c216b405d8d16817b27dc5588b2f168e2c8c59c852b0b9e161c33689ab135226b475f8ed51bb222245e989251cde3f9c1488f5b0b5a17cc2f79087042a112429e80bd13fd147e18582c10c6620a44a68b1a88430fa44058c9b06032eb42a842d98b6e3f7c61f84cb1bd904363dd85e306020c7c16c923f021a1a6a180c4210601132e2de89a917e226ac76a85a9160a2d4c57d44218f76178c265430182620a042108f61063e1edc029851f0b7218b43e4896128761e4c5068425134a2fa4256835d247a0c040c886128b7304c41ed85b925ee26a22dcc7e1026114c61fa89608a3f04c4a0383db1fbe38445a0442181de3f7ca0381ed0b6e4d8c5978b47164630ec59c42c18c662c7a12dcda308ca197c6678fe082cb26bc72489ab19ce3b546d18c5b20820a0c5cd8ff31ff904ee5b487a4826304ec5a182c102621084565813b0bba096c5a4816516762acc5988217085504ee0b28b3115661084565813102762d3c28f837b18662a6228fcab302622cc42108acb02ca04ec5a78b430a3e048c2008b948a3f2acc59884211596059458380ef0a3e04c409d8b4f1866212a09dcb3b042e10ac09d8b48885710ac5a9413b947e27ec53d8b3b160e03bc28f8b250cda085ca588a9906f630c4074917b17222c5c7ef831919de244448b891b1daa11e42388eff09422f846758bab18b221cc09d89be8a1b03f43d2416582621b145598b3108422b2c10b89fb147e2c5c28694b1186629645a48b4f160e1c6437c87c3133a265c75f8ed511ba424c34794511736365c158939722ca19bc723881b164a) (ReplayFast.packedGroup 6 0xefc59b84770cda27cc51b80a928562d343918ff1110e1e744a78943119e03c434f86a10d22125c0f2821902be0b4c89e83988107312438581990af22cb40418b37010a2abc367913e810b06646248579015202145a640a987d631241ec880d0e161ce4a4f8bc9261902160428199101a3f6462483d90a1e0efc589804503322b7410b8697062a2c0c4f987630f82161485c80f9110e3fc44658081128622cc48f894f0c861a3c84a8185069e52e4903908101c60a8c85d8397036e0b9a053c6cf2415020e4068082810b20340cc866d166e2cfc041c6c104c9020658f81991641017648384f080b7264ca1286ee80b32d4c5744045839629cc26b804514be03bc52d80ab148e154c81889371d664bcc6c24045814e011453b8a5b0102020c02d808500b2017426b9017039629cc0558a47015202b42f685530cca24dc49a886f1daa2fc452992f314ae1f1c8bd8651077e106c52540a794b6072c53984d71486029c0778a5f027229ec3218a570102020c02d808500b2017480b80ab148e02a4056926b10de24dc5298ed519ce1b442f180511b46139c7f041399486029c0e58a7309ae03bc52f80ab0102020c02d808500b2017480b8a5b015221bc402898a814f296c040808300b6021402c805d09ae405c0e58a730156291c05480a71e7621bc52940a789d2072c53985e10156291c0228a770102020c02d808500b2017426b901712421594537404594b6072c53980450aa613a40cc8a6f014e40c2022c66914b60204041805b010a016402e84d7202e072c53980ab148e011453d87fd0f6a294c09c8612808b19a40e58a73033229bc52d80810106016c042805900ba135c80b80ab148e01149798a528cd3072c539880b09ae03bc52f8a57033229bc52d80810106016c042805900ba405c0558a4719e23cfc52944d78cd202ac5238a5b09ae292c35383f52675135e0558a4714b619a43758a770fba135c353893507ea44ec7cb8a4e8dd702ac52381cb091a29ca353c0a9015a154c7be8cb48cd329ec0e58a730156458c523465d87b225f21f7c79f07dd193e04b807e8c2718bc81845538c5e18e427440a7927239bc47c80a71b9d0e8e2068e4d0fea01cc65142618e820262053c7230156291c05380ad0e4a29ac53382490cf21af462f84930d923e72049c09302d904fe534822102f9033e19392dc8157154c1308a77019e29ec3fe802d033229bc05580a9015a04fc391834b13ea3744316861312e21bdc3ea8cdd00fa2f2437883a3254d184e1308a77019e29ec09f81990ff20d2a09fc26114ee06645378dcf027e25d2067c0cf14c5180631994d2819f0204041805b010a016402e80cf202e098453b819914de1c946e7896b184225bc6ec8ebf04aa32ec1178601149600dc6fb8a4f0dee3d02300cd73247d15964a68a6284c3098453794c9126a2fc45a98a6284c3033c65f8d850102020c02d808500b201742b28a4b11ea23f489d882f149e100488d92a9045e09822b2c80f0f820204041805b010a016402e80cf202e1edc36592a914a619b43008401081a29ec52d89570aca1274479822f19d62fa47ac810f14be1764316877e8c030204041805b010a016402e80cf202e4aa4336880f0f6e1b2c529923f045e159652d8957093a32f4479451d864235f491f81f704a602841728b54819f0214041808100ba016402d80cf25d5051624185be819f051453b80cf0a3a154e0e58a728a3b02ac0569211097a29bc26b89391cde19a43b944d78c9e29ea264cf730389098610b80ab014e09820a2c0cf028a0a0453941458cf209540a2838106fa290c5258a2d063e50f41f48b6f10921e94081835d0c0212fc31385210de505160a287aa84cb19e439b870b0dda1e2c28e8c4912f9033e06784c914e5033e13280cf0cf209541c0837d1486292c1f4943d257e0c7c1ae8b6f1dde12fc26b854f0d564ae227ac3e925d213d4405943d0aa206848cd44c98d8a294c132805b00ba0204041808500b24aa405692e90656296c52b906914bd099602d805d0102020c0428059255202ac53b81cb14e61afc3628a6f14a61be47678d7883971ea40a2c98f027f3924a6440cf8aca29cc3628a530d7e29bc02d805d0102020c04280592552095409f80cf113e226c600896f224211dc52b814525d229da09fc56514e61b1452986bf14de016c02e80810106021402c92a90156029c056813f045e099444f889b180225bc890847714ae4ba48878a76827f159453986c514a61afc5378679014e02b409f889f113630044b784c90926154a09fc56514e61b145298767041604fa0a2c0ab015a443a09fc0a7015202b418f8d7d247e2fa40e58361021e153c24984c911fa21cc09f8a43028a3bd43dc456580b601740408083010a016495482550156029c3d5898d18b223e406782650ece08bc105831f0c2629bc2b2835c8c2719e405380ad0e6e1b0486786bc8acb02ac05683e90cba29da2adc4830b89154e70f8dce8a9f19e435e934306e9135e33c86ad049e09440a780150a0a1bb2263d0e305f1100e58f8f5916210e865918f5916290d8e2e384650ab50d560848402851719b49c44131851619fc340817906aa04c490a92cd1e8a222a1aac67f0d0205e43d086eb0a023d141dd428b86aa0e841b185010a0e3d14145801486c740645da435581fa0cb42848bb4854b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20458c8c55163623be4b98b08822723bc591848d163623bc59187a701022c64584897317aa2b9a073cdd919ce3b5475f866d13be16146d18d97217640245fb847101ba0384073811319b22174105891491df23bc57386d124222c2458c8fdf12b62c6c25e8a79163d256e0848b19129a256a477c8ef12b7489c58f48ef96321f0447749578bce30e24aacb1916a62c7a4a9d0491c4243aa34ad23b081a1a524a5c94b0af525460cc840d1965252e590859da9d63d0429784010b3907c619081f09287028404e865492732cfc40087d71ece18de0ce86368ab315542ac83a887e306841f8835e9243184c1a38238857b0f1c274426f825639f474541c1833216e440581c104de0af248ec1f70601246e1c88612922f01ac474430186520c02450d3c3278a4a4a41dc321052e26d22e4c5c909e10afe4058e5f0382228415f8ef090574f0c2e147db8cf21bd23c4c56b0f9205f237ac74b0de905660ac8b108ef315bc4158d7a8a7b14f49b7415f82be17ca0b3c67b02cd04fe3d1813e861b33243ed8ef1061a1e222e4c9010cd114f60be824f07dd118660987d50c46312220ac5df0b910b1634086f281b70d2c59f408d882a036c2cb93ad0a1219fc04692cd051e522416291ba882b036c00f8177013a0c9c20a8466839f31ec01d40db82ee036c9e580fd082a45d206dc46101fa165c0e781cd0ef2036c04644618b2e03f404f8461039e05dc1de883b03fe07340e7837681b705dc1db91750a02333406d807e84b72c4ca79862f005a2c8208fc597023d0796724825a831324dc0f2405d924a2fc43e187c70be617bc38086ff0312112429e806b00b9243e25f86ee92131bac30949059e962bf2351c6a3161923f635384e691bf2cac0cc8b2e82bb174c2734045955225345534039807201140ae405f808a017a227c0450072113a112c039008a0892033c04500cd067e0228039033d11fe01c804508fd059601c816481db00e402280ec826b011401c813491b300e40228a2e8cb7011432d442f808a00e4217417b808a05ea237c045007211ba469c04518c9233e01c80451989232e022803916bd231e0228a608437011410d48bd8072279245dc04519a5168602285a0872b00e40228394916701144d9488b807201144a8423f8072011411f4875807201148ca454b808a00e42a54873808a39e2173c04505cd217e01c8d6a90bb01144ad4857808a3d2242ac039211d212e02280391ac9211e022803910bd210e01c804511a50f3e02283ce907f00e4487439b808a00e41cd415f807201140af483d807246ba324c0450072192241cc04512a520c602292d8905f00e40228d30904b00e495e4823808a00e48d545958072165240fc0450072468240dc0392319205e01c80451399204e022900a9013011483d47f3808a41fa3e5c03920711efe01c908c8f3b00e468b478b808a00e482b4781808a00e4868477f8072011489e477b808a00e4827476f807201148a0425d8072011412e476b807226623b3c0391209003601c800c8eb300e440f474f8072205a375c03910351a9e01c88128cd300e40228b628c2700e40228dee8ba7011401c88468acb00e40228824811f00e4022808e8ab701144114553808a210a035c04500d51456022883e89d301145bf44e7808a354a271c04520f10ff601c804507f9135e5548aa7129a2ab220dc72310e90e665fa8e3117150e5e24e8cee818b0314706430186ea31ac1b842dd8392328a169c6f50aaa148a027cb3b166219b402741cb805a0fa440083008287050c1af401987d221540e5801884cb201c01683d30642224420382651ee6077400e801b029e0d7a151c2dd146909961e9880883cb00e44528eff106106162ef8185230902ee02280390b0e1be405d413986461e8c2ef8138839710f415f8854830b0c8c3d181398206156a07cc20b1af900ee00787c2807300ec51b8a1f0f5226146758038815b3bbc01ec743264500ee01d8ceb0072287a01dc03b145603e450b86c5242200ec51580f9142e1b1451f87b7140a286c50f8639007a3f8467389ab1266203c4058a331476492c6c0876513b900e601c803d0bb2467c31c80ac81f3287c09c8a3f01f212e401c803d0c7227e209cc0f90972287c01c803d005a288c2c6862f0ede174a07cc03b145612f451940ad89c628fa01dc03b143d02ae02287c30f8e17bc2f982af0a2a062402f403b8156288c2c6803b007200f4513866d230502ae01c803d005a28fc0558a370c723c02055c02d147e02ac31c80ad19ce26ac6f68beb146502b60168a3f0c7200e401e85d8815700ec01c803d144e331c4aa88df0156288c0168a3f0c721762055c0ab146e02b451986cb142e00f401d8a27198e255446f8076815b00f401d8a27198e2ef44d6866d1c5e1634511802d21ea28fa055c6970f4e0004511858d195a4302054c4431fd1021618f8249267632948ef8a0106bd020e14b828f02e605a427f807e807f1c2c0cc880d17ca2b1c04280a9007e020c3ea40a98e1620343ea87370e1619e4376880d17923122042c199165900fe0cc870b101a2bc43ea8199101a3f645818477166e19b43858be5158e1d8c1ec8add1a3a0c540408587007e02141878887155e250c6da403f9892203401f4085808a06641ec8add0ec6312468e8081101a3f6458185870e162f9456383150a1e) (ReplayFast.packedGroup 6 0x30b455e8c750dee0f52000c13125d2313c00080f107ee43dc6168abc87ef313c97481010262000407887a9130e26144c78c87191a308472483f713de2bbc5498b3505822b6c58f881d14da0dfc7459075062a1dec96a8b2a87ef4ba40988c4f0202000407883f707a339c422740f1968a2bc459b8b210c664192000c131020201549748c4f0c36000442487d903061bdc1e889f3168a2bc45638b37165a2b74392866d1af625bc4b58ebf1bb23084a13925701e21f8c23a877a87a31ea44c68e6f07fe0f441ea8ac487ff2b3456d887f15ad0f463d48987190e09ac4c28c21131a39bc646831507a22bbc5498b3516563d74536837f0e9a2f0496a85d308ea139a1e8c3d106fe2a1443f8a8e87a342bc8758f5d23a2174c45683d10eda1dcc392856f15d50f461e884c687ef2b9c58d8b21157a2a2c569856f0e4a39541bf90af191626344c28c250c7e18f47378c2107ee174c1ce8771115a131a000cfd90f9e01b462483ed25d2313c2cb80010a024854216887724b6084a185c3d918ea2b9c545856f0eed0b1e6278fd902624ba43d4898d1cde0f54369810100aa1fe418582c7085a0ffc227442d87d610b4919444f95d61c9461643ff8f522614610856f0c6620742d688fb07ea3cc21eacab721ee35ea185c5ed07aa382c54742c786fe1ea44c38c8704d6263c63f8c8d058e2bac5938aa90ade085c02485ad0afa113a163c5ed1c160c2c6fb83fe8263040402a813109d909c6274884282634ba43fc8fd9189e000402786f718ea04c41f5842d24664e5a080c7f925d2313c138851d169a2bd459d8b170f5226344c288f919d639b403b8465164a46242cb861b02022dbc09882c717b109c61388b108a3b14745938ae927724ba4596872528da2c2a28ed2e90a3a2cdc57593b71bc51476974851d15e21e147054527836e233a28ec7251fb24ba46278991162600cc3d48c2d131a2c24737861b1af61bdc3ec8bd901620fb42128501242a21dc92d904489db1fe49748b4d15ea2c9459d87a9130a33ac03b8b1689d72d1458f8c2d1691054e0808152851b166c8c5400d8f320c5c18c8691001a51f2086c6231de2186c146810c84ef0df413b44c9a8920dd224dc67f1f7910be17d85531161108658a8b0b16a62c4216ec8630c2509e6256857709d509de10b8c4284cf0034474424580a203dc00a824504ce01fc24384ed0a4e16fa131c1211f2903de028826300fe3aac24182670482512407b426784ee0aec13c4263890e15cc276422981ce1ea4590411381ce2c8473d8b2281cf02040738b230ffa044c58e8fa9006208a48e08c4917921d4c34a422981022c740738b230ffa3ea43fc86370aa1071e4bb87d481cf071c58f808116321be458e8031161218b41148af904c62af49088ebb0f864a044ce8ae70bc61b1454580e71635098e040822915f22c240e38b1f1632098c059882d25022a2c57385e31d75098e58e808100622014089826284532c740408031100a071c58f8113154a2c6472f8a8b04522af41bd8a3d0166098e1ef87490d2908a6018880524223aec11485dd0dae234420885590ca908a6402889127520b741ef41c781021d8c38341b99006126a0cec72d045105ee65c840109924d42040c19d163e108457c808104b22a2a040c10916321e9c0ce808116462c7c25e8b1b02262a94336817b0166108457c89df13022b9c5848fdf00921274754881f085e265c47990e7231e40cc6b6877b11a64f5a0bdc19d163e044c0bd8abd097a0f4c200851c82f7108457c819d163e26045738113154a203c72f8a8b00922c643d380811646277c10b837b163a071c75f889b116e098c1338013045e05ec6fb81b91635071e084842115f2067458f880f1cbe2a2c0898aa506f62c6410b898115ce01243d380811646277c4ce89ab22a63d7c8e584e9115e258c8588899113e321c63f8c0116123f7c65a8d8122b222948aa878b0e6506760848113038e15ec0848b19033a2c8c4a68b1b08422be45028b1902120674591894d1636108457c8ae7163a19e45b3810908422be458e827d20ce3f5c1b441c782122c640ce8b23129a2c6c2108af9022628545028b1d0afe20ec1e98321086207c41dd8fd3038d15fe573856f0226042458c819d16461be455289df01662c247ef8f5112a61cac1188ddd101224cc37185d285ef0bdc78d89a289eb1cac334419d88422be49748b1c8033066440583e900324a840ce855088b311643e341c183820a02210cb190212044c3d38b091fbe108457387b50102264458d8b1d09ea15fc2bd47b59632168c6e28bcb097a2c6a0f2ced519ce0792210c10916321ed458d84211646253465f8b1e8843168c08987a7033210844a547b59ec21b142d187b70f6a043c08988ef8212203c65c87bd817a00423daca8b02122c247ef85a30b7a2c644ef85a5123e339c6148bf1126e26ac8048e8b05022c8c3e18d490ece20c43e3411392b61b1c58d811315f223bc3da8ae7125a2c243de905092b723bc3db495591a22c72496cee311df203c477811315f225544d08e49163e201460a87a715ce36ec63b48ef90162c8a3decb19163e2644084866d0df226c46cd8d6082272c640898a8b125a1ef45738c551dc62c6c4778b1e925b24b44078b1e925b044c545892d1e762b9a496c95b0b4624b24adc80b02262a2c79d8ae70f4e)) (q (ReplayFast.packedGroup 6 0x4242d180ef01ce0c2c05e835b27fe0cf41fa8aef13de2cd403884dd155a2c449d8923f10de0e5c53e8049103e08bc09b820b05a10d6e2d180ef020226ac4d48b5b17e2116219ed3ff0fc20fd4392869b15d62c34087835b1bb90c2e2d180ef01ce042408087c10b6e064479d87511f661f042db85a301de16f4073810102124ffc6c083f50d36043c2d282c116b906463e08bcf032224f46e289d885b30b6408442e3a0ca2c9a16cc0e70aea12d4319917b25c906464d589a9135e3b545f88e49176e377402c410b8696383c01d40f581de19e472386c7074e03d43d283230322042a13fcae913c6377402f427d87be20149d480cf1972157492640d18bce44aa04ac58718522fc449291070b4e1f1c234818f0a2a139c3758d2f0a7d02061e4877a806b034465f8035010202545a780d10197391c06587bc810302545a78b15006a2d1c5828b2f010209f461d827f16710b0648f8ce7185226ac6d185a908e2222a13fc0d1177e2d0213ec095169e2d1c0688035160a02f4564827f152e03a416c803501a2025405e8ac9160a09fc54b80e9162a2d1c5a7881919de124c362827d006a02545a7881909961f820f2c9ab03ca26ba13fc27f012a2d1c5a78081162a2cbc160878f16710b067b080d084ff00d40688095017a08bc06793ea82e705cc1db427d8e461da41a5424b935224944d58ed50b52061c2f940d184962d040688035160a1d5c5798b2f012a2d3c58a88191b8a205459c84931311092e5978af3006a025406882ad0101034601a8095019603442f240cb9c8e03bc065827f04921b1c53884e50cf2092c13e8931039a10141bb40d1863e00d40778095160a2d3c5a084e50cf204ec58a80d1049e0dc45f483f502421d6c249854e855b2d1c58286b9055908ce3ce8668806b2c545978233167219b404a803505822a5c5a789f70c720b8c2ee8af3273a3aa4407922715620cf4024881f10d223cc6b688d3135632d41fa901f021e17644918bbd198e08bc45d923f15910b8e75c8034846712f401a40db9816174ca8a403584660b0401a8ab10d8e120201ac255012a40fc58a823305822d3c3d3803501b619e41718b650f120042171c2330f4e02545a78b15207e00d406d8679168e1c8c12a80810ca6281457982e30742467c249810f1b1a32e40be8011287621b49e1850509ee50fa171cce7126e4712163c47b0d2100d65a382c1012a2d3c1198a0515e60b1c2cb87e112f62d1c54b89ab135a3acc73790ad26da35ec2328493280e00d415942c781023f544d782359c924712119cb4705822a5c5978095169e27dc59c852b0cda0b1c04082e315622c545d9878f135608d41198dd9240e43c446c81e885c702541638b4716722d3c9798af30a3e4192163c095169e0b1c5e785dd18ee025417193eb0a762d020bac20302ea094a171c15d16810b1e25c82c716710b061608243167229643668f3b058f02544fe42c194b202545a782c100ae004419389c9019d0b062f08eb91cbe025416093f5063e040c8c28a111a563bd2160cb390bc23ae45a38b2f012a2d3c067822f162a1e3c5a0853b16450ab64148ddc812b484404a829f8d8a1b2c3688287900a07ce0f98695006107ce20688051965047e0fb8252812b201459780950cda2bcc01680e70d322c542c68c04812b2ce440280951681040608f862d00620424080862d00623f7c07784bd0c5a00c40848fdf1c8e07cc07787c104fa004413fc4c1056507ce0ac862d00623f7c723810927721be413f83e7260614040f98d3b013e53b443641f38c5a00c47ef87c103e60c8c0ac810927721be413f93030a0203bc33c813b0f4a391c4278f831a6a1bcc2488eef218d07ce723827c82034ee408087dd1fbe165c0f986790f4a0c7c9dc810103e6091c00841f38fba3f7c31693b7016a25345f581f282031f747ef862d1c8e54942cb828f050e4edc4a681f3101e260408042878cf2143428486f51e86115213fc02d02124ee40ac894d276e1f043168e47023e19e413e828706461b141af835d0f4a1e1406e820b0b0609fc23b8c3521a90a1e077802d097a391c33c827d06460d743d2813b044207dc05e83ee84fb0ab4629419183224cf2135c1950389078607180eb11f905769b380ee826b4a4ca484131821a2c3208fcb0f021b18e43178109005a039a080c08d0b2e549413e873d0e1e0a3c89387d10de218c489c947681e310440394001800203c45b78105287903c600083e90fb23bc407882b50b7103c6000831f00020fa43ec86250ff20434627918501e250f49e1867f0dde1bcc9cf855703c20054171843281e30fa43ec810d0ff2313c68793c30cfe1bbc37993fd0ebd03361f48321023e03c40588ef1051e03341438d0e81e30c849734001a5d2313c098800107b2047c0788c4f25d21fe47ec8101026200041ec811f0f522614610898f1c9204d4778829f02ba1f344c68e6f07aa2ef41e88ae716362a2c4ef830b0e4a0dfc0a8854b163105764f78aef15262cd41608b1f09d641d40a891371d161cc40ae4135989e04c400083d90f52263473783d5131e39244c28ceb1842261c643811f0ff202c442486f7030610fc13582c715de2cd41608b2b20ea320c9128bc117b600cc232846b042208642e384e70a2a03743538595063204d208fc5970c3621240b891790e52047a1eacac521ee) (ReplayFast.packedGroup 6 0x1be48868d79059e0be21d3c3a701a62c641458ae701ce2c843d48987190e0c7c58e8a71163619b48c78bf104aa0cc44ef81272a3646141c18ad3077e230c81987c50e0a156a1d3c0d316320c7c1d3428b81a6047418f8b1905162c7c1d3cbb9164a0e9c56983d308020edc1eacf1110a10e9e0738b2113be1ea44c3898d130a2fc45de8c212066268c58e8f5d14e22c6c1a0c66d0bfa232a145c0e7048a2c82131c0d301ce2c8444e84011f2e2c64105828b1635034e0738b21157a0df41bf8aa515160d040738abd16420e9c2ef815304c6034c58f82459cf62c6207bc5df02a6098c0698051048a03dc3cf859921ba0a3425b40d38bbe1b3c069426383ba098a1d3c0e716420e9c0738b2115ce1ea44c38985227630845698b0907aa2c7c1ed8b251fbe32d45368f05114a149a1edc3270802201c65c8eef26110f5658483270802039c5908ae70f52263447c86970ec639b42d88465163a0eb49438cb91dde00540be944909364cba19fc68f067e1f121e8cad32276261c11443a7963626dc8808ad286832be40738b21161233dc0738b21133a1f1c1a091b8872f307c54540f98cda039c59083bf072e2af407c93888743063c1e743978cda039c5908d9301ce2c8419f8e0c871f1db4503885686b709ac1da433d8eb2220a196d20d1786103a185c6750dd50c1e07387ad16410b664c28ceb131a39bc6e685391dee45ca168cb19005a2cc215ec32d0dd10ace37986ef273e155c8b340fb82fa16fc2e1848701f601fa157c17d105509fe4c78e49029211b4467418998f205240c4424b8cda331c0aa892083e724dc4ce89ab1dfe197c3e187c70ece146441841b9863e2e820c8cd4d1a2105ee11e83470a2901a60348563210e1bec2b685ad0cbe0b3c31a82f902cb023c45840d381ee034c00a4149931e39244c28c211471051e12c80ee82871e4c436413b8c8619b45f08ceb11ba207ca5c92071c5617bc24f85c8815f516405741378cfa19ec0a7841c8243131490740d1880205ec1b9837107ae0714666878304a502a627891be812b14d42a08ed080bb4afc77d4059922e11f2008c011081a0044402801100b20174468903526520d2c007807113722bb2037c7eb19461edc356935a80bb016400885a31d7616cc2f340598022168c037805901a2179a02cc06f0022178c02e8ae5012a0efc2068805086a01640238437061e0c1c0a3924280b3017403785e300b202541df806f0bc601744e98ae5024e0404008802d01ce161c2d1899d132e268476a8ce716b6237472485a7239e42ec8a185ef0be6198c28981ab02b6045c5d78861057a02ca04ac06f0bc601745728aeb024e0404008802d01ce161c2d187c71c0e26744cb8ed519ce2d6c46e85a721760fcc8a185ef0a2606ac08b80a910c1017603785e30202168c090805d1e9a317202ec011100a048403785e30202004401680e70b0e168c09b80711bba24dc49a8ed519ce37645ad8bf119b61f0c02e82af1fc202546898b0c826f0efc0dc80b3078a2afc2068c9f086e0c7c0a141218202004401680e70b0e2ea44888ed511ba26742f98b5300e2200c0dc80b30f8e0e3c443947f1c261a5464440d1900a484479f86cb03e501be75d8011802204242d18beb244e1afc07780e70c6601bc15880d080df04242d1801117d61afc07780e70c66161c3659227101e0c7c037866303a23484090811f247e0fd43f289ab1352092c76a8bf1124a25042d387c30f8e17bc2898685055e09fa090c1090b4600445f586bf01de039c31986cb1afa33641df80dd0f8e2d6c4ce4089984223743f280890fc103563198c2111ba1f944528a6d0be606cc46740d18b4602cc72380e70b0e203c0bd80cb877e1f1c3038997184223743f28089914a17bc2f981b30a82233a008c101026e004404485a301de16f407381090f8249f42db8191021612e406587e1114a03444ce89971daa339c636857522f62fd45d9823e81a31c8c3e187c71c761bdc1df80b319d20c9c6c48cb9019e0a541db82531e7619da065c5a301de04244d589a91daa2fc42ba8b5302c9022608480110b4603bc09b81010f820fd49ff89ab135226bc76a8bf11c9215d45a98ddd24fa05942db40118112168c0848101026e034420080108113168c0848101026e03440088e4701ce32e40878089069607a4587408981121f042d18109020204dc0688011019e1abc35486ad049e32e47238653064e1b1474780d508be478451486ed0f8614a44ce89a10abe3b54724821505b102260848101011219e408540898f82168c084813702020344090824f04a21edc09d8f61019623bc073810f0112010425586b50e4607a458888cd09c1022668680890e46003c0f484e08277168c084813702020344090824f0f76179c15880b3064e32e410a9449028e12bc188841b0d690486084911b00210346084912b04921b1c09d837106ee1e842cd945701a204840a486dd002904ee4db80b30d8e09241fa8a0d28ae4e6c33c8997069630843f34137826e04ec62a933b0d8e1094042413b826e168c09d89ab13523b545f887c30f8e1bdc1df8ecd1afa03742d486510b064f847238439056504ee2d18137063e040408482d10fca1f841fa872307b61a6c91f82150cf2093c09d944901ce194c28284af0abe15840378c9485a30c7c3f287c907ea1e4c34d41378202))) (q (q (ReplayFast.packedGroup 6 0x450c3cb85330f3a22945fa86688527308458e8ceb016e2c6c02c857b0fc232d4124872307ea0ec487c4229816e2c6c3168fdf031b20048be8ca906d502de05b8b23045206341ec897d1639063658e80e716422c7c3d48985184208a405b8b23031a0a141838b24850b0f64400840727521fd43708ca2831b039c590818d15f22c243d4898519d60fcc4c68bbd130e16f4114838900b22af44ef814507fa2c64922887305ae19a2138c6a10d4a19cc251419f88ee19b43d485c1130e0864108819e8453016455e8ad3062a2c64336818d0b7a039c7648b20831b2c7405b8b230ff2313c58f8b2501ce2c847ef8e0a816f016455e83d101ce2c8402c8abd13be02dc0c68b25050a261c4c68985131e2fc45de8c211c923d7c5368b192396454c46584e90c7e47f448687e5036e199c2b88f0516110726452827e831b02dc38340f987961c0488840b781ce2c8402c8abd01a61eac4c38c2917e202dc57c80f913be410c7b885bd1852249c2d486750ce6078207cc5170f8d02de0738b2101a61eac4c38bf1016e03e411487c481f3016455e80e71642034c3d5898717e23dc44c78e491ebe1c9c4ef80f90dfe09c207cc0f9163102de0c68255163a039c5908059157a034c3d5898d177a39bc4c38bf10526021c7b88f5f016d021e2b68086816f07244ef851510ae0b2c94d86a10ce61bac05b83271f490a4e3b682298df22c620c6cb1d0d2e072411480d301ce2c845848f77031908a634b8725031b2c94358825317d905ee1e9832106bd01661148059027a2c940738b211646034c3d58c790662277c7ef81f280b308a4591833100b22c947ef818c80b32c241148b23050a261c5f88c8716360c7c58e8707081a327c0bd810f15a640cc7ff805903923e949e18b1923b6336202ccb23050a2614675898717e230a406980e71642277c57c8da3208646dc6f58e2908820162114c293164a2c741228b1f16123f7c1148985184233ac6d08b1b0372160c2ea810f198502e605c874e85270fa458e87f903ea20042a881a1834250f2122c3e912f908160878f0c83930a4c20680e716422c641228b1b040a2c8c06987ab130e2fc40e482930ff61ce458f86f901f21f12149c0e716422c641228b1b040a2c8c06987ab130a30844c38bf113be2c94a4e8a6d05262af432b803320ce32d41b4884b15a50a4e0738b2101a61eac4c28c2114da26345de898717e2277c8a9913b1ebe2b4c465863f06d108163fc820520ce0e12102c2290ff209144c28c21040a313c58f4205964a37b458d41f99346232a0e4c1f91b1233340e48195003507e60fc87230c5a091458d81e315a6081458f82930e362c2416987f916450b4e0738b2113be034c3d68987131a26145f8913b177a33ac4048abd21e2217c35385d502220e5a149c55d273e1962102c7390ca507e6340801f05a608140fc8f6b0526155437686530ff21bdc56980e716422c8c0698e411aaa0efc1ae8abc85271a0400f82d303fe08141498015039a0de2122c13d01ce2c84592824507ea0be459180d30f5a261461083079fbe1f9217cc68101ce2c8400f8329049e4dbc1ba85830066419c6dc424586523b7209ec0e7164204f456986d9163e0be41228b22827b0be459180e71642034c3d68987227604f455e42a9a77e0c0a09ec31f01ce0be459180d305522c243168b21081a1a6c787810f027a324c57c42f9881a20044aa42cf8ffe3142157c40d100225a40e681908553103446b8b1c828b06dc0dd90ba81f705f40a280fa854f1594429426b864e2d5413583bc85170c9c10a4083852a0a3c041801509f64a5c327428581a60c1a131c70309d106360738b2101a61eb463c89df03e505ee34d83dd038a2daa09ec2cf063e3f4c552826315ce0a14105817b260601fc76684bf0586088c06e813d278505ee0738b2101a62a941318ae700920a14105836f031a1eb44c68c591fa2143c03e82cb0416039c59080d30f5a261c64389df1632089c0f1828b1c822f6c153817a85170aa437c842e831b1eb44c78c7f031a2ffa142c0e71642034c3d6898717e2497a131c0e71642034c3d6898717e20c7c83880e71642034c3d6898717e2098c6db8ecc84c7039c59080d30f5a2614610831f04c607dc6c88b2506e20fd4885426386b24f0c241817d024e089c15d8b1d0cfe06fc2548b7a837f0c7c5068433050a06fc436413d81ce2c840698049264a36c4117898f163a31fc33f813d021e0ddc50685050de5044e66c891d02fa315c15740d381a6039c59087c104c62a941c08a8b16320b3c57c81130f522c7c1458265164a3f7c1048b0885172c64069826301ce2c845528381059e2be43d48987190e30a46ac828b1a9e1a142388bf10e061c144c289df15a640cc27388550b7a068a167c0e716422c6418f8a8b13be546c081918500f650ec569930303ee143c6c88b251fbe1ea44c38985131e31e45f88c211c923bfc4d18f5d114a1dba131cb1901ce2c843d4898717e21f0c37c8b1f0e061c14073826315f22c843d4898717e22c744c78e49130a30844c68bbd1852321c06989df0f8e0efc145868508ee2b9c08e8a7117722c6c5928cb70bfa052406d94d111950a2e2d385af01ba393c84c426385162b9c069825501ce2c844ef831f074e2c7c3d48987131a2fc4737826315a6026c8198fff0a1e154c4588b190ade) (ReplayFast.packedGroup 6 0x2cd489d8935238900c601a92e91665007e00880350332168c02c8019003e2cd41d8891119d6115a00fc0190ade007c022806f006218b405e8abb157e371456040bd8b46004401a8c39003212e42f381270502202c02c808901660c5405e86a31806043485d810f12d209b41d1410d8032161c04480b3123e339c6148925126e169c5d48b9b28a2447c3308469164e05840ec8675067902f600c80590b46161c25c8a1c80df007c008803510162542022c01f002200d40cc8286803f01640848633003e04243198019002200d40cc8587011202cc5d48c29126a377459a84dd054a2b1200fc01100320b8c46f4019811202cc00f804515c6004401a819906562bbc02c8ce500de04241ab8019156e02f4575872507a2045205ec0890166011400c801f15c6004401a806f091a0ac200cc01f008a2b8c008803506560664405828107d202f457586c70032071a05ec01f008a2b8c008803507d20664577806f02120cac02c835719ca1c943f089ab135226b44d78ed5124a39bc72485a70f6617bc0e98bd3088a144c47f92da80df007c0228ae3002200d4405840d050239344fa855d017a01bc0c8830312860abc0ee8ebd203d02f600f804515c6027e008895700690116022829f2421011600f8045013e0dba05ac37323ea10ea04fc045197e02f2022c09f0da2489c1408044813f1b1404f84bd017a0c7c3db808504923bd204fd1b1006a004457b8109011202cc55c82b1227609242cd89a917760dc2022c035002207b200fc01f008a281427c8981030216da022cae5003f04ec4c092f30bba281461c8ebb006a042405a8059003e01c40868044803f02d402c85dd011202cc9798a051d761ee4158831f021226041cb801f060207dc10181ff1afa10941b9810f024a07a404f939f0a460d2a05ac5dd011202cc9798a051d761ee4158831f0f76380405a83971286108c18081f7084a35f2086c035021a0224059858d02be1c9439589e7164e1be45a98827132e058e4d488dd196a17cc3bf816307261e74932415f9b022e7c4d589a90df21c0437f8dd9124a278c59390f11eb6057a09dc13b1016415209dc13b07de04241ee82430d8e0f821f7c805081a0fba1eec13b07ba022405980370f122ada1eec0890166292402b82b0827704ec5248e5f0212203c5e7413b87ee2a7c575803513a602240598a8515d20ff45f583e3083e0424158839702ba0c040fb80591f2235f42c6850f077e04ec1ee415f821a0224059858d02bd0fde91383f7150a0ff601a8aef15d6274c086808901661e9c5748bcf0df219b41af802d00b22014206858d104e2d4c3908dff24ca122448f899f012a112418d919f09be23621fbd22714922f3c08443ef91a22bb21efd2e90fd10f6ea13876a87af00b402c43d18cda2ba209bc7a1026d0e5e18f8a11114248121b7c0890e3d0cbe31e8ea884fb054440d4175821e27c20a6c67f2559051e5bb832e8233247c03b40cba80e004426a408d8b1a4c042ea40898196022429d814701120c9c06585970f4a02342ee8a050a4a01f420080cf1e8a05d2046c089029a00d408083270196165c3d2802d0212023433e867b02f209f41fa8119007509f6193943708cd02360a38089064e032c2cb87a5011a084c13e83f52236080c341929314b209642a6427d8112053401a802d0212319c4cb803a828f10047b78089064e3e5c307837308ce0c940a38676811309f4044836e857b1a0415e410b86d2534a068c1ff1e5e0ef49c683d7003502261cb80cb064e0224913841f101e0342044c3970f820164084851f197210043e0810901960c9c1c48c0d021616347d28089132e1f1c1df8d8929ee4d421cbc0cb072e033c25e8a05049e05f4a02834b269a1f0a1cbc0cb0dee151c00740cb9c8e0f6c13e859d006a00441cb83270196034440781ec8197391c1ed83d10b3a32e40659449064e19fc3d2845b08be3bbc200827d097a0a2c9a186ed145214a4329855e8197167401a80111972391c13e81091a4616f402c83890cee032c9a843dd932e1f1a1edc59d006a004457f43d19ca60e121d8c57516010e9e9de8afc872f167401a801110e10dbe2ce803486d702cc56e435f82122d3207dcef101f50ca62748dc2860f1a0442242f9a48e1f0a169c31f201a1fdc2ff42938f2e1a2445a416990ea399209ec79508f5039e3ec83bf26fd034e18c86ea80b3016458e40b78c7e2d5c3f04059816e2c6c09e8059157a05a459180e71642034c3d6898722762b4c1148293163e1cdc5f886790f861f1c37b83bf0dda1bbc14b808326a10a4e7ef81691646039c59080d30f5a2c944c78e49130a308468380e702d22c8c59080d30f5a26146108b25114a016455e898717e23dc47af898f1c92277c3b5865e8453101c46b416982d204f605b8b1b027a194a0b4c229016e2c6c0738b2100b22af40c68b25161205a41be8aa5016e2c6c4db80e716420a4c6554169961202dc58d818d164a08a40738b2100b22af43d68985184233ac0b4879b062a32d4165c8a517ea31b4467416981ce2c8405b8b1b0f5a26146108b09031a2c941148b1d0cf20a4c1ec8401064e26541da8d89010605a468586ec82d3039c59080b7163608a40c68b251612016455e87ad130a0a4c4db8aa518422c74200832707b20ed414a899519d6277c37b8b6f163205a413b9021002a)) (q (ReplayFast.packedGroup 6 0x209c390893522b502be7f1858d0186446445588e10be501e624f807921e1027e05786b48113201c39c891303f64c2c32a407982aa1cd2016c011005a0164589858d04b617ba038c417064e00b4038809d00f20de406b82e504a20ed41de80d9032a007203cc071005a028420b826b05d201e2038c327005a105c044807101a22fb2038c46700e20d6a044c327149901e64a18ba480e3119c14d8079038901be07e817280af1bbc04186ec808b467c58a403580221a2a018c01116962c5481f8cad0ba1007e3a3801480332cfc008c011003200c433c801f00ae0c7c3e489b4803300d400c80710696011403794070ef22cf2037c01f00220afc5f2403580e20d2c03780591016201401a9407173e0422037c0110b2e007c18f806f0f4a00c40388011003e0c9450a406f803e00440188057028100c60088089006202240388b35008a00646ee893517e24312022c62d01120404098806f00890226038801909721a5c04f82550dae006405e849d050200d408092110212027c05a804900e20224059889713de207c4cb88f32566032c4d58f5d114a174c40983c70f8d032e00c80bd093a007c140803502024844084809f04aa1a5c0388ce721e6100c0ae834a817b0a0401a81012422042400c807120ca2c4205ac0710022006426e80b5021202f444b912f0f7502f603880190972027c12a86970dad027e34b8011013e02d405e912f1872032a05ec09f016a042403884dd112e006205ac01900e21374008802d00b23aec05e912f006a04045eb409f813e02d4077802d00b2163455140ef803202d40388aad0212011483240b5813e049c34b80b501de004405a810900e200642c68059064a225c24540b580e200640168059017a163401a8b1108420404118409f824e007c008809f01ea20149088aa31b220c7c206826d1fa602d207ac09f024e1a5c077c0f5019701c42db4045808a0cac7ef409f824e007c00c849d0196042404f83f5063e48fc1b9822f021e175c67389ab01ea00d40808019130603ba07ac1c1003d03be03889d8819700b402c80bd006a032c336810100e200645eb8b2a8197006424e80bd006a04046a08923177a247c0168059124a17bc6898089016617cc0b08e890eea05542a08920817b007c03883df0021027e679801880e301c40cc8035003e12f44078ee30022057420f4071803e3ae40088199006a040425e880f1dc60cc400c8089016601640388109013e1e5c2c689db161a2c2c897810d1545027e008801f097a01c40848059033200d40808259101e3b8c3b18331013e2a3c4f38b0d03e60e5c6738301046e07dc4178d7d132e36da04fc011003e12f4038810900b23ae40cc80350202006412c880f1dc60cc404480b3013e276c585912f15461a8c0f9826f1d7e3764444839721ce463c18d831d0602139c11786a7092e331a04fc0710212016400f8011033200d408084bd003209644078ee30ec6489448f8bf1124a0e5c180822f1306278c05540718022096408c4011803e006425c8089016601c40cc84bd006a03bc008810100b216f44eb8afb15ee2bf46d78983123e339c1178bf1124a24dc4d58d9102561d9c0844071803e01c41f4828110160cac04f855103be051ca234071813e01c400c87a7006a004457d86f915ee02f401a801115ee040400c84b9013e01c457d86f9020e275c00f808901661f747a8834b0e5a1cac06580f515420bdc09287c51012472c04088a30ba632d44d589a9135e3afc67388c91c920b5433381a903560e6c2ea82a1212d049611880188197006425c809f00e200d40088afb0df21f0c70289d0813f006425c809f0195043675481f31d7e37648c790e7297204344cb89a1184239243f28e8b0ef5043604480b32066212c27487e50cd226bc72481508197032c00c84b90bce3ae2065c01909721e9c065835f0bce3aea065c01f0196070401a40cb80322c040658059170621aa065c0190972041c5808a8713ae022405980ef019626ac4d489ad135e3acc5f88e6f1c9220240808af70bce199c89581d5154201248ac90490ba5032e077801f003212e408085e70fca44ac298401f821a007c065848d06dd043609d810d003212e404480b3006a004455c81070202309a065c805003e10344688dff0196049401a40cb8276043400c84b90f82032a09dc4bd003d043600f8247003e12f4086817f011201c485b410d80320224059810d006a04042b789a727350436974834b02190496140840d031a27d435682ae821b0cac02c880b25d20064587836f08c21bdc6bd823512e902f61af802d18360162037c18d0069007e00f806f244e00b41b7406f803e00b4037832b006a042400c8101017a2aec5608897158902f6195803501de006404480b3227624d46ee848a80df007c1958035005a042404480b300de534c8918ac280df007c1958045820200d200fc01f008a2ae404480b3062a2bf400c85bd15ee40046a0891f120a249a022c7a7021a0d7c402804525d22542022c059006a040400c87a7021a0d7c524808901660464022806f0ade2f5c05e4119a42251fc1f1410d821a06649748ac30696016431980890166384c53f8114821b1f7404480b3006a518c02c863300320224059804500de15bc44b80bd984e2aea037c019011202cc5628b1122760462022c059003202240598ac1161a) (q (ReplayFast.packedGroup 6 0x11e492b448f8fe6031c2f9423997ea233a0f7c1ef047112362388908891719bc0f042d5990e30a4493892917b902e6675858505aa42ec17581a3017112265b78b8d076e056c04b93350bf112062c39008862f05c446d40d3862e034a23ec011020e1a5c1eb81511ff6124c7ab40938126130a23ac49304923fea237c21113a911a6282816688cf1bec6b74461974205b41ddc29f02cd055e0ab8ef10f9e17cc147815b0775112622485ee81270e1404987a488bf3ca41cd445d8cfe13fc376445b853a016420fc41f02ee1cf2102cb43161e190c7ea89ed1eb216344528b2915da373424a8eb5000a2a42085c28d02fa00cc5a1920f0c8627b41fa82050215115e22b85c6887f188c146836f087e170a1b7c28d06de170a22cc4d10fb5115e02c8f0905e91156227865e86df0a341cd836f0b7d113e3178633162d10fe14e839a88771d4c3a4809e882b121c20a4439863e1e9409fc17d027e10be12083008787093c18043b98c66322a1c9c3150f56229c4c283c3184216847ae90eb23a2174a126c019167a0cc437b8037275e02c43d582c10e7e26144c7863318423924645816b114a1d940d5866483271e6c1c985f282d7207414682c102d631243f28cb50c5a06a414e8b0e82cf120c0b3416f80b22f341dc416b8fca2074160828d0c5a18e40d482f502d62c3c160828d1092064c217416b85821f6414682f503522c3c4248713054a0a7c36f816b032605bc4bf80150b8e133426d93ff049a1aea217cf290b8d10b615281a884eb09cc13a86cf00a90c8e1919151278510963d086810cfe129a211c3d3080a2464209801502ee311220fc171083e3dec0bc441f853e19fc3764307860e2fbc16e43078f4219fc0bc83ba85bb0a3ca44841305ba17ea037c9190cf20c1c37682a5053e0a7420980151e8a01ba20ec72d09e9101633c874b08090fb63f08da70cbd0b0e1878cc9101a0fb213dd4af0031014602886cf24660b0c13d441b990e30a41a1c34321a910662b3872b1c46192a20bc119021a04ac00889b0867f19b4392905c834b321c5f8833e81e705c446d81a5053603cc14f805887db0fb47c4401f900e0c3c9058f85003d0e763d489851842263473781658ade378c032c63f0c7a1f7c3b8839d21c605940324411930a30843198188881f0a740d4435b8e4a1ea460e8ec91c1626342c485850b16150c31f8bbd06b5101615286ec880705c402c43ff8b1a3f544528bf5239a373448d40678c5e019a1fec33106fa06b21fbc3ef06fe2a6454794f115250fbe083837f15110f8e20983b687c309241bb43d185be0f42061c79b020e004406185d487bf18cc0f943dd8f3618cc67087e0876b10041da80cf214a10d4797860287a30ab403f401b803a006c0a743c78faa1f4c1568c48877b0dec07743b1821e1694083439b835252b402c436f9e123704a8582f4859f177c63e40e181c2090a0e5c40d07361bdc1a5836f064a0b3c0e543aba33e2a221d1c67d0cf60c7ca249305026d0e6e1b7800f16810dbe1b7834a872f2c5408c8b9716090dbe37b87490ea63a8c3be8c9e86af18b41ab41178a6e163425288ed11e224044338117223240942f8435b894623b4478874f253615921abc58717e2249474e434b86962b141a9d4af15850d2e07a8abf0f52261c1a58bf116a62b221a5c34b0f320c4c400898d177a103472687f50e46157456188d106062e4c560434b930e1034561880107ae3f644688ab9242e3baa19ec33106fe070489d8a96865719f412785b485fb332c6ed8bb2807300e43b9421b8c86086a032c4c705f90186032806080070c5c00140b58f3602d2104c63904110c46200831080af0c1c02b4325900211820fbc80103ed0c162f68626803717b400d401d8bda007217bc5ed0ca5016630a805885eb184402c417982f201620b7c16f00b10ba6281805885cb186402c42e38c3a016216fc62100b10b76302805882d705ac02c417182e201620bbc17700b10b0630d8058857f13f402c42ad8c3e0162152c50700b10a7e2848058853b140402c429b96d20162146c59700b100e6014803884371634160406180c2086a145c2f50231000e00188b2851317b41564287a1da11ba140d1cb109502061e38080832310340c842798f9a1d52056c6c1015909be388811884db05b4182426b8832040212dc4cf06d5096616f8118817b02f409d41e1804e0782128c16d0991091e220850a800b001446c4243805621d211ac07d273108c6204924e8407283414541538bbe054a0ffc6c104f107ee364828c83ef0fa41a941c7a3820eaa0d8c801036107163a08a5481070a5c04141c1928a0daa0dacc19027506b614e8140831b1d0c0c641ab835a233a0d4c60d00b1066630b8058832b1ea424e898519d642248a5872f0e620b720c6c6c305c2317c22e87a1060906065a38bf902310046008825a82ff004449c404f8022013a010c011004105ce008848e82c30044144415f80221e1a0aec01128310556008942082a300447254147802243a20a0c011155d04ee00889f2826300442f4412b80222d12092c011102104660088b4a821b00445784109802217aa083c011162504060088b0281eb004456340ef80222a5206cc011166d035e0088b2c81a3004436d40cb80221b52061c8a505cd02f601589d7213e276a05ac5ef0bee06d493c40b38e06) (ReplayFast.packedGroup 6 0x30844c38c8d18520dfc07490af21d63d746ae831523a219a42e986132226377c446883310c60f0410e92a91b2e001c2d7811b08e62dc2031c3d9080226541938d891eca270414a8083022100a603287a90052018c57f8ac3130e30a41d28aab1d6e09da031c02900c653fc561406380ca1ea44c28c21005203244c68e6f2886180408594d3130e321c671824d00c62b0a085c3d908022654788817108663dfc03f82f3055a3272064c9b715b22b0ca7f80638f5226146108f5d23a243ac4c38c8d1852321c0138aff06de2a42014c0650f52261c6468c29130a018c158810b07b210044ca83271b123d944e080c9052a020c0888403005104460bb817102f20a6c00a8b6f00fe19fc376855d081d042e26092630fe22a0c55a8ddf01d23ada064c9950192029631980a4819305c408840a5930a30840e487e480c701943d4898503fa081425c8987190e30a461080c919c609544c68bbd23a2018c0e090eb1eba184c1a380a502160dfc18a8a8f0cda0d6a085cac1242e0d6c0f78cba814b2a1c1bf8ab880c701943d48985184247440fe82050972261c6438c290192338c12a8c8d021618fc12690eb0c260d1c0528063062a12dc1b78a8e80c743dc56092170612018a1b7c31513c203a488983c10f0102965438ab915fa3574052424d80562b3a085c7a9130a30848e88987190e30a4064898d177a1f843f28e0b21ee4574085877f151e28243e58d48840b1ea44c38c871852261461080c919c61ea44c38c871852261461080c9040a18e431f94df1a064edc57b8a89108243ac1bf84b6840b1ea44c38c871852261461080c90fc2382c10290f706fe2a3a102c7a9130e321c6148985184203244c68bbd0fc21f9470590f722ba042c5478aeb01d20e4c76c41fd87b20c9c10f840310e1032624a89b7019218e468194df0f0a2bdc54480e91db2276c1bf8392819310bc24a8679136e09243f087e50e460fd435e8f0f07c243ec94a8fc080cb0194594806501920ac456a81e7932a44cc04b40c980ca2a3455f8e55130a308405881e7164d02c64db81fc80cb02c406493af040a093412a80c90f5226344c2898f1cde3084724816b07ea3c3c2cd8aed0ade019432f420581921eac4c28c21040a4e9ca694205816203243d58985184205ac1fa898f1c9233ac4c38f0f0b362b0c5768109098a08141b740c98162032426081fd049b0fdc5608d031c1507f61248679092a0c043d4810902fa26145d0936f184205ac1fa83e1252602740498723185a1322064c0b10f5626344c28bbd184233ac0b591d101920ac454e8a8305ba07f4a5c824d1c150b768e8816b29be2b4445288cf23fa08dc47d828d08c22b32064c7ab130a30840b583f50162168c16e8001097209543d58985184226345de810b01922a3ca788a8881931eac4c28c2121d647447ae85d30efe261c6438c8d004e263c7248ceb131a39bc0648c8b1a0601949db8d5d07b503264728c87191a009c3ef872521ee2c3418a8d5d0b420324222813c8193321c34684cb0f2e037c88c80c889070a341608483053e0e6c2e34413984243ac8e88f5d0ba630b43198725151e0a0c58642dd892a3c3c1f0810902da4a4c04e80930e460ee426440938f4619e4049410ba3a2042c56b8cbb1c160b5c126c63f119d042e1fa8f0f07c2537c0b69293114a069c46740a58f56261461090eb131a2ef44c38c87284e19b46128cbb0bfa1dec1fc89210df60292058c99522663c4404b810b09823d4c058410b932a44cc04b8f110f56263473780b10f5626146758c2102162aac747866b1586093481040b188020f644db8f7f0866510c77882f31ed202c204bc327132a10041ec8d891eca05f477894051092171c0008483012d0ae65768aff0b821e5c175416f84aa0f64160828d02d61f641fa839d1e1605bc57685df0b7e25fc24180fd057104465b786790162101415682dd00fd032608880c8850733ac745858d233e16840d18111000a0a0c26544038b0e24fa0bdcb6b134a05ea16fc2c105bd0c5e10b904d0f2a3c4a184c1ef06b500ae56a8adb156a2b5c392802a860f0a7c0cc421f843e0b7e1ec840310920c5c14d421f87b20b7c1568b6f00fe0a3c184821f060d100e1ec87d91092100c14f82a50dca03f420989c087770a341dd44cd81fa12ac6ab44cb8f3a1a32264c2c1098f0a342df845f0b85131616083b9103a1f7c6ee44c1950206b224dc49b0b5512ee23b82eb0937196c071883c869b190c5fa920f114a0fd44678f0f006d0c2e58886431602126c9618b9719260b6c2a281b7054d0bc62c38f6c852718241858926802f074c2d3862f00ea4714141801705e107860f082930699045e2d385a90c5e01d48cf926b0c8a0a0c25d8116897b18cc2c38987130a263c0a48c29124a30844178e49002e169c2f788a5226e110c2e442f5881e0bd416f807e896f19b43d689851842261c5368a091d921f2c33444b587a21f62258cc21114a33ac614858517ea16947f08927201219a4467831d063602e417388bd01b604a433344a9a1524e0c1e8440f855a103a015c19f0f5226345de8cbb130a3084336863f0c7a1f8c1ad82d7062a233a014d15d1859009e0158027005248844e544a78b0e5142252c67b096107f60fe8ad6894734fc54c449b89a62c4224bc647182d125633c81fa88f319a42e984e90b42))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc0254047824e27ec5d484a715ea125458b844f1676509c47b4021800e2d0c004800700420b041468063272e013c0238000809f020c5d0840b08122dd40494021800e00243d4898f1c9226146758b1700ea467c249810f004232e49cb402180da00042ef8f9503a22522004c0071686001c5658a991caa261c6148067160e45ec646837f1662018c5709397024635740108009092a013a033c0071686001c5658a9906fe2cc45a481e7272e048c03382c1051a01a4230804f0dee1f640738487189101a61608109098d019e5658a991caa263c724898519d626345de8e6f130e3234643837f13f609540348b170b1a08dc03a919f0926043c0368b3b0cda4b545fb849f00cd01b698284c307c2102c5ba404b88fe3b2480484ba808f054c16780c8804303a46f44009960e263447c89871852321c59889fb07662bd423f820c800f001c004802100962cf2010c007158a0084a7e83fd07b20c443d5815903a21b9a010c00700422cf2015c6c901ed0086003800900422cac0ac8b11008e00ac59a866d1d924f942c6800102a60b04031810a80572cac4f789b7092a2b6c57780910f522c0467c8985003b06f405c877e8013001c59e8007003a16e40048021287a0fa459580cd166a19b45888ec90b1a046c9f24009803a16e411083e9073e001c010820b287a2cac0048b350f5219b494f8985110e1bdc3ec8ef127c900760038a93158a39544c38c29003a53f44ca9133167a018c04b859e803b001c59e800700422a4c5628b2b1622007459a866d1d924f942c68583000e2cd472a898d177a2cac3369207130e3234643837f25aa2614610800102d600ac1608c4900da121c073402b8b22163403182c115b61f646ae877f0dee0a1a00ec007152639544c38c29165612540588aef1f322c02003c01d1652001c1f481450b9a049c00e85b9041650f406e831f057212e408e84bf00561ea457f8ad9161e261431c81bd184233ac70588a51eba08fa0a2c01d165200740a780070b72082c00e831f028a12fc0158ad9287a03741f487a913d62a445878aab130e26144c786390a92321c6108e4919f22bb48e888a51eba0fd43bf85d3286e0dc41b982832642093c3c98865053606fc1748166828b001c2dc8221003a50f40a2814f966653c45874145a676329404c824907ea280467a9490803b001c2dc83e9009600745468145154e03341c08b27277245ba0a2c007009600742dc943d0442002474f41359de22122025c5b9287a0c7c1f487f70b9a2dbc424804b097e04d411182c50a424dda09ac4bf029e089c33f807d0de60c1414f406580ca04be506821480970fa43fb884916de16e4a1e82d304421ea4156814f130a117461087232481007600385b9287a0fa400e804b019a1ea44c38985131e321c6108e4919c643ac7ae91d127fe19a41fa8413023604d40978300826b12fc18f85810f26084c159837682370fa408282c11091033618f8065141a06fca1b932080cb19e425f8bef08b21602025c01d0712001ca1e80dd0b720fa41cf822100121ea44c38985131e321c6148c2119d6392467190eb1eba474430986690722104c14d804b134a0bd43168e0b161a2bf42c280b91fc216ac22091cc80970fa400084830645007600385b9041650f406e831f07d2007425f802b0f5226146108ceb00962b5c94f87250dee30b43ec82c1159e46e4568404b800e0c7c2dc84bf00562a0c54e8381287a03745d082dd159e34f41e1829a805710044e0401d8b72082ca1e83e9073e0884004801d15ae1c94616929f0dee12d200ec401019a05ea004d33b194a102c09a400780122ca40048007056200ac3d48985184208b43d4898518422634737825507ea3c3c2cd816515d9001e004800700964ebc00e802ba8861ea44c28c21005500761ec8995064e0c4465c80cf1dde077c12794490cf6007414d8e8e809700240148ad90012510c00387a9185a26344c28bbd184233ac0b78b3323ba0d1465d402ba74e1f82014c9b715b10026004802915aa0ac474f849516162ba43d48c991d8d0026003800900560ac40258255024e1ea44c38985131e321c6108ceb1c92338c8758f5d23a2019408d8639276e1a8c6818315033e0d6a08dce0b161a3b1c11f40659572261461091d121d63d7430983910ba622b44c68bbd1cde261c8ae8afd120a1f84665838d08963fc2025c255024e19e424a87a9131a26144c788f9184233ac72490eb1eba47442e98833009601940888cd70f09044612487e50fc20fd439183e10d7a043c24990bb1cd62b92032cd2915ed00ae00480070052273c567806515ae00ac7054065959e1ea44c28c2123a2263c7248ceb024e1a5ca6f8ad119f222947638145047d00260038029024e1ea44c28c2123a205ac1fa8065056243ac7ae8083000212e42ef815300120b04085c43f0193312442440098f5226146758c21185a18cc3928b0d233e0ffc00482e681073c3c12483e10f4605b49ac93430126130c17f84531de24d82032c7a9130a30840b5802923a2263c72494df114a341c4674029871210044ca832700c62704616863305ee0a5404187a90e461cb4395872519f226144c788cf184233ac72481a723fa06dc00a88fb0cce467c5728561161a12b42af400780ca00a45468abf15f603a41bf8d3d000e2b540318b28800f39544c78c7f130a) (ReplayFast.packedGroup 6 0x321c61488f919c6018c75a858508fe2b92036cb0d15d616145d340698002420c5798757167219b416a89870069019e3d789871412018e3d4898717e2454c64382c90b96139c3df8ec90632090c42689d4807f00fc3d440619b0e312a027c0011852321c5978af3000238f4870404b8e6e19e402388211f7d011e39b86790d823efc52084ab049e05b414d8ba0807f03b44c3400d80022d02003c30f0d863492000c001000e0c7c006880d09522fec6a883f10a5e0c12006c3e9101a46147e9830c800f00044068047000e0c9c04b4007807e011c0038001101a0034025840d1172313c8f7834b0322314417887230e8a0ff40d38e131ac61ebc0518091130e26344c281b5124e2ef4675884114160c64878924517ee138a025c00d27c5011e0038001189e52bc01f865d05e200340238b31162e27ec5658569160e2acc091862f042e1eac1b38dad130e261423b80eb01c624946578edf19d60e542234047801a0ac455a8ad107fa01a201fc0670001005e338868e800f005c000c007001a050406b8001009e03d410b80191c9a200420687f50aba1f74006814124761fe44688d630e32040414280ef06d60dec18a8c308003001c00c800706be000418f800d0b7250f41f480d70256012c06c8725020e19b406e83e9001a050431c87e113563b546738dd929723d6c8789207007e461408d80ef000a27b201fcd97020100060038107000e0064003800d02aa0c9c06b812b00c600fc068810d000215bc33c906902023e9429e403f800e00340aa80630b1a0d7c4ca815b064e0f6407a812b007e036402381010806086c6768933124a074c4d4834c808f0f642008d89064e3d940f385df01f500fe031858d0c7226540ad872507ba0cfa006c047001a0c3c0398b17008e003418780731662024c030844f101a163401f8e1300da0fa421e8c4f1a1210a45838a0d199226ec7c286cf15e901b6006806d0b1a024c59d835f061e20340918acb124e023469b8987021e12743d791c315ea0dfc3678a9905861d82039c80d065a10347a78190807f0c3c406803f189e0914a578083160e2b2c39e840b00e6128a034c6430f5a4b0c62381c880c3019c0064047801a024c0348061008e1f74187880d00ce0bc404e8b2715fa2c349db8ba704362bac1d386cf19a2043c62491c3207a1d841fa82c3103a04c40f2409d801a011c030806900ce2ca44118afe81270c3c361880d0126312438a82b70fa5024e40682ee80d30034406870b01061c8c03483c681071c2c036830f101a1e4405391391fd64b3c3d0868112fa08c41f5829880db0f64200903c80d330b40234061989e0032023c00d002f00fc00c400d800e003400b835e801b001c00c8069000e04ac02380d90e4a035c09d82550002004400687e1135626b475f8dd91cde4914117806d0dee2dbc26f81830cda01841c7868c80db0b7c241816d05823f6477a87d8801b001c03480d7008e000425c812b01b21c9433681070b1a2ecc3c782fd135626a44d6822f0942127c75f89251cde421c49381070b1a0044189800d01ea0fa41cf8fd30269003618985a302760c5400680d306d6082c48183d908020af40ab84890fb101a60038019000e041c08085850256011c06c872501ae19b409d8001002230ec743821f093e0dac08a87e1067e03d44d589ad135e0c7418d811d1d7e3b546ec8e6f1c921bac0779009248a01847458514809f001c1f4817e8003001c06c8107025604340008101002235a2023c0070032005c003835f136e041c0238069009e020c3d1828d07ea05d49824069892a19e44db824900aa10bc034817d26de2e840dc813300da043c94981e9013a1c8c049406d936e470c03686ab0125011e24a8679000e005c1af89b706d6004406b8107027604ac08081610b0a02c461485ab01ba50f407a8315008d02c647a891f1352044204bc3d90769019e40683c70e2e33241e88d1a808f321c61489272012514424d4007800e011c0fb81f507ae019c0d0830480cf001c0238be703ea06c413c4047808e001c4008067081a1fd48fc8ca31c99011e0238067000e3934400840d0fea1574391834b07fa1f743fc923b06061c646b187af131a26145de8ceb012e028e57d8d3f1519025e048813100a6032c31683fd0cda301c9228493045e25641bc8daf01460c4c96b409195fa34fc5474067800e0d2c02383fd0f5e263c724898519d6261c4928c291c9a200420687f50aba45f400a81a711a21a5c1eb8b0f0b1a045c57f80071c9a200420687f50aba45f400a804711a20d2c1fe830319723c340e1832502fa0804778871d0fae14b41df929126fd011e00380179c9a200420687f5002e329c400840d1c9a1fd42ae923b0e363ea418181c3038e0dcc82284371de61bcc2908c48802f393412482ae8013005c58540078012001ca1e80dd008e2c1c3d489871852365c58b404b863e019406640478b7250f41f485cd020a2d0c2128b6f10923bc415a802185762fbc0df4009800e2d0c00387a9130e2494004939700c626540ad8ced162d00260038b491662008458387a9131e39244c28ceb130e30a46438009024e2b2c4fd804700c6048c0258af5092a2c5c38c8b3b0f52261467583f3130e321ca13866d185240245ce898f1c9226345de8b9b1cca23dc238863b10b9012e3d4898d11f2261c6148c8713f6)) (q (ReplayFast.packedGroup 6 0x14610b904d1432090a013c3cb043245b200fc001000a09ac0008005003e009c4f18b2f157e2cac59387a901f20b244c38c2917e22e6c3e390430a2e145402885870525013e4978270804f001400f8091004e013c1eb858719fa321c5f88eb519c6454c112404f80020d543d482090b6d009e00080050122007c5a380351672261c4c7866d190e30a45f88e49284e009c2109083173a3ad449383190486028a013c001168e27dc01383d700c1007e0008697003e2ae458280830002007c5828afb000a38a4580401f8002001400f8b2f157e019c0008b2f16561eb48a2898704b62fc48158f71208600ec33c804f16620b44114874906ad013e0008b2f130e2fc43e383bf0076261461091d102924aa4452863300c5007e00080050122007c027806787fa26dc880825a809f007c00280670121007e0008005012200d44c3801f07fa033418a804f2106249c33581fa803f00040028035131e39244c38b4713ee024401383d7003d009e5048925191a30a464385871a7a129c24081d321863994112884708e224548b486eb078221e448180a8803f0014048801f004d02460008ac91cf62b12041c37d22024c62031d4050536362414b845925bd018600087ab130e321c6718985184226345de8c8d0a562d1c5a78b390fc60a443f09427196e06ec2a1847913c2233a027c0010f52261c5798757168e420c20d82eb05aa3ad437d86fd0915009e00080050f56261c6438c8d004e26146758c211852019c5798757168e2d3c0279083162a03342d582d5037a2fd487580e30465012e1fe837f03f6092424a867d0cf60944548401f8f5a2614033801e808f26dc56d401f800233ac6108b4f21062c540de8b410cf207ec9ed8327080250141a6829b049e362452282bc800b001413d801f000a03641af810101ea035c000866d023204ec00881070b0a20e488291870fca22941cc88ce803f00140808047000200141af8119020203d406b809d003e00dc01d836b133a32e467383b0808f0584000835f021a046407a813b118e041a00fc047020e086c02540058002001455c8b050f52261c89d8acf012e001457d8aff295e2c1c0008b0515721ea44c38bf122a63d7c4eb91cb22762b3c4c78e49130a30844c68c5910e22a846af82cd02921dba002c0010ec6007c00289e3165e2afc1bf803f00a3029c1684005803e001402883fd00c6001e003805504920634205935880a300041a98ac913962b2c55b84770f522e9c4c3898d130a263c0a48797158630a45f88687177a308472483510b5e1f1c382846d031e0f3c46582b114e22b0200fc0010ec6007c5978abf0f5a45144c38ad517e200ec3e387c3295e0efc37b8b31097a024200fc005003e0184002801f00a2019e3d68987185232345f891530106321c013806681071e640734051800a1eb44c3804f14e2003200fc00106a62b244e58acb156e1eb47068477174e261c4c68985131e052400787050e062ffc3cb858b0b1230a45de8c211c9217042d7846d031e232c40b8ac114e22a6a002c001000a007c55c8b0507fa21c48808ace803f00140418abf07fa0dfc367830f151a01440538b31100e03c400f40a780022c2c4128b2e8107001404183fd06fe1b3c18780a7295e201c2068b8f0c1e4b248de8a90814f001404183fd013a029c05c8b3b016219b438c8ec88173001404183fd06fe027405880bd01721ea41648987131a26140a48395177a3084382834081730c3c3678a8f161a4edc0288585220624d44d483ec81630cdc1998c971d6d029e0008b4f167219b43d48987131a261481f9083162a2ef46108ceb037a33e47f88cb7047102760fd867b04d9020e05387a8800b001457d84b90ec62bfca578b0700022c1455c87ad130e2fc47af91cb13ae454c27488af0a2a0d1c41b84e722762b3c4c78e49130a30844c68bbd18b232344388aa11abe0b3485882fb009a097c2be883d0106002c11e8a6d119618fc41f400580021d8c058800513c62cbc8a287ad15aa261c4c78bf1205639243e3803b0f860efc1e594af0dee017c28c8b31192a0242002c0b1000a01863b1806107ae52bc709800d001e2894a5780c880c31eb44c38c2917e232340309153013a303c0738066813b1eb44c387990f360272030c0010f5a2614610898d177a27dc5a78b39196e02e40a484b6800b02c400294af0db20184006400581621eb44c38c2917e2323406580052276454c07d80e78f2e19c407340fb97e24b5c4938ad10b0e1f0c01d86f701d31cdc037400581961a5c05884b900022d3c3d6898519d630844c3903f21062c546f38397114a3ad449381bd17ea1134002823e81cf19bc80481e0819b00044db8ade819702c43b180b8819300043cd87990f5a261c04e8b40817300043d689871852336c3cd8799131e39244c2809d169e40fc58a8cf9037a12c2058c7ad014f000456483531596082455d40a38f360cd419b8c3680a30c3c028409d990e30a45f88a09124e454c7af8319048631bc2d5409790e20ff2049c64d19f206dc7824091883e4d42046c58f0b22020e03584e711d21a9c23d846e80271ea44c68bbd130a308465b85fd130e2fc48a98ceb191a3b2475a8bf506321fcc46585d704960b9c10b837d002501ce1a5831500e22b52036d4af168101a60b88ecb083d018e034806d0cda1ea41648987131a) (ReplayFast.packedGroup 6 0x1eb44c38c8d18f23bfc5f891532396139c42f821106921e5c2a98967130a3084452898f1c92023405b881a804733ac6108bf50045007e000800315922ce40008b4f0f5626345de8985184232dc67589870ec62c5465a80310b1e164400f8985184209fa00fc0010f5626345de8985184232dc33685fd130e323464389f71eba1dfc3a78211253e1a4428d801e806319b44938eb5063200045a789f7162a00c45fa87f280531c143e282ab0d1d007e00089f70aca184c4af80d325aa1c22005c79b063a2fd43f985650cd23d64483874f09e61142001c0010052002c001801f295e2cac3a48679165e0d2c5ff8e0d077e0f1437b8ad50452101c02b862d076e378c2668ae8805300040058003003e52bc3a4867907ae2cbc1a58aa70f563834096898723c22b54492822909de18b42f7858d1615007e594800b80161eac4c38bf116a6000c00f800d0f562614675800107ae2c5423a8074803f000400587ab130e321c001834b07ae00142d18ab1168219e43a4801f04b241343cb8001131e39244c28ceb0ec61a5c58a862f00ea0b643ca8493048e1ad425c80d0803f00045a083d70dee1d4c2778001124a2c542c6862f0bdd002e005800306961eac4c38bf12276007c56d87c3167a2ffc37b86790e920efc02b8bae803f52bc01d400b8002000c0368b468007000c00580010ec60d52005c003003e0014028800b006e00a404e87ab130e26344c28bf1227639bc6108f711ebe2b548e880a315d215bc53280471c1900a63d58987227600a201bc00b00a2000c00f8005006e1eac4c3898d130a2fc47378c211ee2025c04e8aa715aa3d7c8e880a315d215bc82487c3008f1bdc37f804681471eac4c28c21077603f49dc87e506d20fd40bc8e77076d011e95481a7008d02760018e7b0015025e0e7800a8123018c4c3400b8002000c3b1800d0122002c579897b162a1eac4c78e4913b9002e0008679207e002c64540918002000c3d5898f1c921d8c0488af312f6277458a409180022c540008051165e12e4158801f0c720242028c003003e01443d5898717e23d7c7b88b530f56263c72489851842261c02489e309d218cc1dc8827083a1d94a45405180061eac4c38985184233ac00089250c662884000869709722c54319858d00a201d2024c6ff1c19002e391878c8007000400f80050006002c5a78b4900922bd43d48987131a2fc489d8c591ebe2b846398001169e2cc48a989fb16922acc5a182172396154c45890b100de507a024c00b169212e46398001001627ec5988b49169e000c00f80050b462acc9cb82170f56261c6438bf122a63d7c8e5851511ce01347894047880a173a005c00b003e0124003804680930004024800a80df03a43868ecb1e8a0b8c0ef80f2808f1eb44c3913b008d002e001800b05622b540008b2f16563834026c6f701d2003a005c001003e1a5c0058b4713de2ab43d58217130e26344c2898f17e231646108e4922a6472c7af82cd09ce220405b876e80170ac4001801f0f5a261c5f8804d0f861eb44c38bf122a62614610898d18b232346438c790d2e00142d186f7001e1c0c39b806f29be2a746088eff0aa6145444a88b111ce002a026c0010f5a26146758c210562000c34b8b15207e1f84452804d04b21e5c5fa8c6d054d013600087230099024600087ad130a30843f087231562263c7248ceb130e321c34b80050b46024412c83170f2e19bc47188eb23990246000804d95be1bdc0378b4080071eb4026801f130e44ec0018007008d018e007882680c32c4402fcceb184216343218fd518da2fd445282a680a311241ff404d800600045a38a71168101260038b468007007c0018b31009200047068b2e80930004597800f0cf21bdc59587370dda13bc3d5898717e23d7c4c78e49130a308449289e30d2e18cc1dc8d2d103a17d4452805f0366158c15340038002007c0028051169e1eac4c38bf10f8600045a78ab30f56261c5a1867916921cdc37b86ed09de2fc48e5915313f63d7c27488350aa622c4273898d18b2323410b85a32162000c026857d162e20f42dd40038f56261c6438bf12396454c7af855b10f614544928c8d025a085c4e2804901a6000c13b8595237d002e10b82cd05f6097c11e800b000619c47e882c680a31eac4c28c21056218cc0e4881c803f00045648abf1c522b1400f8007813a001a00fc0010f56261c5f88ac5159249fc3e1800115921bdc00786790e6e015c73b9350802f33ac610858d241e3f545fa849905b60a9a002c001000a007c06b801702ba04ac00081190202036433686f901ea2d843e1899d1d7e3b54638884707ae47ac08040178002007c06b8119000a04ac37c810101ea04ec34b8d330f8604344ce89971d7e3b5467388dd002e0f5c2c3917b01de08ec0a08217209a1a3c00881071736111a00bc0910002007c08c80d701ea001409586f902021f0c4ce80271a660434030801700c6050200bc8b71d7e085c00b80508123000400f80d70232001409586f9020203d4048899d1d7e3b5404b80a3014e161408340a78202035c031810d02c20d0a051c155019e0c9c00c8ba1049e0a6a04bc01f01ae0404002800106be04ac08c813b0176190c083409180022d4c08c4083800204643c68067821a4a040834063892a0062030c00102321be407a83cd01d6095c0b989b70281))) (q (q (ReplayFast.packedGroup 6 0x11a035c02707fa0dfc002807701ee2a2454c80b5151e270c54686390f5219b467c8987130a31e40d283f5026a308477f806b001d01de3d48987130a33ac04980a716762bd458b913b00ee2b840518b4281271ea44c3837f01260294594800f1c260692049c0e3011e02a40498096814b1ea44c289870ec644ec0528ad7161a2bac00b80a2814b1ea40ae80a50145057656894df159a024e049819481ef1b3c07b4157826a33f20a7cbf120663d741a04149931e39244c28c210c661f84452814908da0a9a07ec06903320a7c15280fd07c5031e567807304122b42024c98717e216ec3e140398a26110c47f8fc6804f004c00c8013000a035c07a8049029e04ac01c80d901721be45a9899d004e2684724899711ba339c75f813b0b4619e43a48011005a377427780c90a1e11f410b82571e260f3448b403981720f5c5a9899d1d7e31c41088dd9133e39bc37c893b1bee495c26f866d132e237409d85a30072041c016858d19da3f1c2218889018e099a01cc56f08ce11ac01c414f802609ec02440cba2a6472c7af84e880af02e41e28f2707ea166c7874049802603d406b805701be012400c80bd00220d7c065899d132e30843f287e107ea1c8c33c812b017226dc19381411712095c15183bf0869032e05c8b530255018e0658fbc809304ac083801106be03d405c836b02aa44ec48f89a91eba43ac3f0864b049219a430980190e4643e4024885880af004c083801106be03d406b80b9000a015c34b814506d6007e03180190ec61f0c4cb8c210fca0da41fa817d003e16340a740638d2e1d8c06b80b902761bdc00c804d0cf21cdc2c686ed09de17bc495892511c2339c4d489a1114a1f847af804f12c63734399405781ea02e42d180d900ae018c00c81538712054c3e14063871200640318153932e30843f2836907ea05f400f858d01a9018e05c801902763d7c02787030e0a0e243b185a3080201ac4d58ce7014601dc03187c681470a34051406b8e061c1427383890ec629b445283690ba605f48fe801f10de01aa045c08b03aa0ca4332406b809e18cc381870514da2294194806b0cd224cca45406d926e26ac53688a500d9053e46e882f036617ca0a2c007056100060008416826b000419e413380020602096c001281501160008044824b00044fe412380020a2208dc001084104660008354822f00040ed4115800207aa088c00104dd042e000828a820b000484140fb800216da07cc001033503ce000826a81d7000412d40e9800249f2073c00103d9038e000903e806b000401a40df80020572069c001271503360008de6819700045d140c9800228a205fc00113ed02f600081248173000408c40b780022b2205ac001152d02c60008b04815700045a340a980022ce2053c001169d025e0008af2811f000458a408d800218aa043c001165d01e60008ab080e7000456f406b8c6630843f288dd0e061c14035804f120e19a40d9809701a9018e2ad887b0a2a18cc3368063126a253c4d485fd196e01b63f283291b2a19a2031c8e70cda321c0318609124e11ec115859480c724946468c87016a0cec19c8fc72441015e000866d01ea046409d836b062a44ec1e2894f135217f465b8f5d0c26023c334885b1152012402b87c502e6223c4ce89970542222432093cf030e02fa02bc3c5062a1c140278f5f132e176c3ae8641030e350a024c001023203d41b583c50276012402787c502e6223c4ce80df04323afc143404f8e0a098a024c3c5062a03942ed40138002004c59780571656013c1eb804913c62afc3d5898717e23dc47af855b10f644ec4c78e49130a33ac4928421233e25248168cec809f004c55f8003164e015c5958b3127a200046128b2f0f56261461087e10376261c5f88f71131a2ef473789e314da3ddc7af80872552145487182d70722013a02bc01300ae52bc0018e1300e60f5c1b68b0a80af00040098b2f16621d8c55f89e3000a4ee458587ad130e26145948bf1124a44ec6108ad50fca0da41fa817d003e1634055401f80ea01a47a285fb076e0a3c07e807f053e0b8c02c40138002000c009801f167238a459a8031a95e073a00fc001003e00c43d58987130a33ac5f8866d00260d2c1eb8421233e16340878927062a32e456f40318006007c3d58987190e338c00983d70f56261c5f8866d013a1f0c5a985bb1621007e0008013295e1eac4c380631681004e0008003003e004c59c8e291669004e0008003003e0d5400285a324fa004c9e9903f1915004e00083550f562614610898d177a19b44c38c8719c62fc4a4e91531ebe0d0421080130126023200fc003000a007c018866d0f56261c6438bf119c600a402b913b00da2b847af809d162e2d0c2a989670a2a1eac4c28ceb131a2ef44c3866d0ec601e42c1858d014701a403a93d480f3249c5fb807901a502763818e0c80db1eac4c3913b0cda321c5f880290006338c4c28c21131a2ef465b8f5f068218fc03640978b2613c42fa407585ca1c3422d406d930a308413f87e480af007c01887ab130e321c0018ce3131e39244c28c21131a2ef463c8763008e2b2a028c62d0331011e33685fd293a321c5f880291a062aec77f8341006f01ac8fe8093245d00c600f8003167600142d180030ec62b044f393b7161a1eb44c3898518f22fc46108eff2396454c45280230f36) (ReplayFast.packedGroup 6 0x1eb44c38bf100a7000401e806b02621b0418f832b001e1f141df806f00a607fc0a1406f810a000201ec0010d820c7c19586792142071401e84ab008221b2036c00700021b0403683bf260639042bc86f7001e1cdc1fd406d800201ac360831f065602142138d7d038a089c15d81be80d7000418f83a30159018e614802f01da2c0202bc7ab17e6506a018c0570f61001e01880070f56016e4c3898517e233ac0008c9f021e0f5c8cf811a80af2614675800107ae327c087804480ab27bc01f8b008097261c5f8804a809b011c6c8404b80020c7c6c88eef0f861bdc00786b10e36358c1298ea30d0212ca023c001020634aca1d403995d22d4c5774031800e52bc0068031000d00be66d89d68057000c1ef400b9cae0002003c007010e02a4336808f014e01cc05f802b016204143d78987131a26144938c2119d6068c3368bbd240e0c745fa92490e9a1234005402b800e1eac011c987130a321c4928001011e01cc0538c21009a02a43a68ceb063e3f4c043866d017e038c00681330fc23b2c39180230b1a3d6476481a3091d008e000831f00724c0c04d8f91084a243a003c0070006278c59893b900da1eb2003c02b000e2cec586802315fa08243d6402380462c344f387ab130a192402f402380020c7c3d5898716662c344c28c21009a2fc44d18ceb190e3f4c4f393b71b0240cc04e8cb5114a139c80b83f500d6008c2a28b3510be176476581e3021e00e41bb9045013600ba003c02b0cda1eac4c38985190e2fc46718029000e011c38c8b070346221c819831d02d1011e0038b170f56261c6438ce30cda0086000831f0f56261c5a18fd3190e0464765809d009200e4981809b1f2201fc2e68425097e008201cc001051a0b9414e839b06c60d82003c7ab130e321c6718007005500de1fa8a0d0fca18b4216402b825a2b5c5688ae10ec619b43d58987131a26144c78c79190e2fc4a4e8bbd184239240148cb7240e2b444e794df196a3bfc01b88ce804f000c3e383a123d5001e00387aa8027009c6438ce30026007e000831f003d009e000831f15b2007e1c28fa5278650ea009ce1316522fc46438b33168600a40a74007930e26344c28bf1177a3084002c9a3029d000e1988001808e000c003812b0172035c37c801f07ae2d4c4ce899713423afc46e8e49020e000401691c5000a166c00940058172001c09580d70df200142d180f50282413404a8038803f000c05c80070256035c37c8027008e1a5c07a835f002200ac00f814102a226dc217836b2276015c4b6810d003201546bd8d790cf21c8c179805b04e500ae0018011020e0d7c05c80070256035c37c8027008e03d4093802b021a006420c8f510cf21c8c396804b01a2055435a84011972080c7b584af2891012e09d80b904aa09241c390f9092601da015c003000a011c0158155019e32e41018019049e05f42349448808f000c05c804707ae03640038027025603d406b866d16a610ac4cb8335020e163444340478006001c06f4013881a3c3a001c007000602ac00980970f52263c724804707ae471404740478006001c0558013012e1ea44c78e4901c63772009c003016e011c0258012800701bc031834b008e000c1fe89b702ad01be02380630696103400983fd04923c3c1f0935b0f424c6c1548ea280c71ea40318d031396001c08c806d98f207ca031c013008e0ff44db81570f52011c00983fd136e001c0258119130e018c89d806c80c7049c031406da9be378c566406ba3a219a482184e8809b19341fc87e4808f013405b8047016a0dfc009404d809a0d2c1eb8047000e004c1bf8a9313860fbc3d4862f130e26144c78c791dfe209c6758e490e023f141d5404d800e03a40038119008e004c1bf93e8808f0134023834b07fa004a031c9851842001c0ac8188809b001c02383d706961034307804d00e20c9c7b78cb91dde512438d80150ff6001433f817d00c5013602680a900e6023c18a858d1d9219b4043404d800e1ea44c38bf122764722023c0070232049c3d489851842011c07d86390311011e003811901c604ca00fca81077a03d2003c00704f6001c1af804701ea02e434b8005028e05141b5801f020d001e0238027000e0ff41a58027008e001c1fe80b7035a0e0426082b1156a2b2c10180cf1972093ca24867b095e001455f87a902fa261c2088c8700de0ba40268bc52781011e02394af0032011c013840d100e52bc038835306fe0ff41878b8f01a603e4548830f100e052c07882070ca9011e023835f020e004403680ef01ea009c06c813b0172001406b866d00d6127400c8d451d521cc40498bf12276032c1b58669014607544374093923e253c4d485d9198e25743f2406b81ae168c09d80b900d619b418a913b078a25e449a89a90fca320c3bf828111ca267409e8ebf116e22242c8874f04221a4c1a780e5009d01b609380470022041c06c835f01ea04ec05c800501ae19b4036810d093a00641978d450e6201dc24e835f004e0e1c12a82b106d6028c43781ab13d101de45f88c10ba6032c4ce899719ce30842ec81b70fc901b600881070972035c002835f01ea04ec05c802701ee0ac4035c36b003219b43b180a302a6163406a87030e0a265c7af80cb0f8e01b41998888808f1d8c0358acb15822afc05b89cb0f52261c4c68985131e31e45de8c211c92)) (q (ReplayFast.packedGroup 6 0x3e549838115590016002800f0026001c08c801d006200cc3d48987002e012200ec001002600140758119024e1ea44c28c2119d60c7c0128697025e14cc01780b10156038c00e808f1eba43ac11f402f8002004c002800f0f520c7c012812f026e261c5f8801700760a943a591e122220efc0564025823203ec0738639041204ca009c00f000e00bc0098025006100ce01893e90702135a017c001000a003c01980d1020600bc0928039015100be0008005001e00cc0688103005e00e6000831f065650ea017c127000a003c3d48039005d00ce00081030bbe061409c807b26060f9491e8415090e0dd41b882e50b8a046408783f513e200ca007c001000a003c08c933b07ea33e407181591cf64ee201bc10b0151003e001800502321ea44c38c79190e338c07d863903e604ca002c005000e011c00780a7002601ac3d4898718522fc45a880011b6e1732007c037000a011c003800f00e602c401887a900d6261400e8096801f001402380070f52261c007804997e200ec97080b6808f000418f86c304924d3c187809904c20b8403792d31dea129201bc0050046001c01b803101c601ac0238cf8806f008c030800100460c7c7e9812f1dde040c2e6807b28760efc25f87a9049e13444c3837517e24df408b87c480470004124809925a6008a018c079070202d2012c7a9001e018ca358aaa804700042318024800b001405480870cda029c05f87630f52261c4c2898f184239245368023006202c2011c00500461ea2018c08f01c612c465a4029954e0e04546401395660e0454c400f98f210440158381138d0016002800f167627ec58b8b310cda113c2c687a901660122007c0050f52261c63c8c8719c600aa002c00f000a2b8459d8ab30f52261c5f89033130a30844c68bbd1852321c59880130cda439c38c8b07275602947644005801e001c3d48987131a26146438bf1177a30846718029006e02240188381155200145534037801e1ea4017c987130a30844c68bbd002500a600787a9130e26345de89851842004c6438ce318f20244014829d00021c3403e831f1dde1cf422e930d014200ba014c029053e0a94017c001141a358c436901b289100a6000831f1dde1cf4014879f00b900a6000930300a20e6c01b81a906ca48fc4a1811e80270a34009400f800e003c59d8b3115c22c5c33687a9130e26146438c2917e240cc014802f010a2a6438c8b072756068c0708d96805f000400189fb04aa049c08e838315ea23048c784e8801f003c04287a9012200bc03e870d053a000418f823100b21cec986402f80da02340174059885e053402c408d853e0a9402cc001063e08c421786b310d900be4c38c29005e26146108c7900b20146001808d032e01440f94059800200dc02c86770d35022606387a8810b000418f813f01360b9403b810902be117c089407780020c7c04d82e5027e0c3c24385c7010a0d6413a824100ee4f0a042c001027e0c7c04d82e5090e171c1918077857e0e6a007c00304aa001c0938383117e230446287a9110a261c4c2898f190e2fc46108e4919c6003c0638f5d2066076464882f90ba613a43a689a3164d003e000811d063e04fc2e6807b01360efc11082e50f8a057c0078485006e512434d40319eba2fc48198a8f13862a3453681f88013374c01d4007800e002401840078002001c00487ab130a33ac61080a7011e18a490740078012001c00087ab014e2614610800d019e33ac066810f0d360fd403b401d9842021c05380bf011e038c00e8cb480ef038c3f2404780020fd418f8f0f247e1a6c127810f008e284406e811080c301841e1817c80c315ac00040578006072a00bc9871852005c44980a28073104408c4009800e002406240258002098430540218cf210e4000401793ae0212004c0070cf2015c00b87ab130e2fc400480d100424b8421d402180ae008400b80070f56261c5f880cb0d2e02248e440218002005c02b800901a2001c33c80210e9210ec35b809f022a4bec064852f02bd0086000801700ae002406880070f56263c63f898501961a5c18f832b2876040c012807700c1002602b8017000e1eac4c78e49130a33ac4c38bf11852032c34b802105e200e40798ba700122caa044c987185200bc04e864916a10086003800108c60c7c04c823101361d2c03e84fb0de22f8c14c807b085d005e00380890ec6032c02b869700420bc43d78987130a30a45a8805f002e2b945d38b0a802f2b8c583801715ed008602b800701121d8c06586970f56261c4c28c7917e2249467581490f86113c4fd8b3115ea2c5c3828fe31026008467680c11079033e146807081971ebc4c38bf125c2001c05bc001063e0104202812e80c301845a440718372000202bc00700ae000c038405780ae1bdc70640ad80020c7c032835c810b2c1c0428ace80af015c0e740a583460c74121406d80020a6c110849080af001c02b87ad131e31fc012804100da1eb4051cc79012902761858b48812b00ac08c404180020c7c2028a0d10da48fca1b8677049e005414d8041039a0c1a031c28d003d015e000806d000e0c7c097805700c6073a042c6491601018e003812700da1eb44c38c29005e101403180779c1a497437c86491661015e000831f025e12b4777811d030a01ec1df83e5247a153c02b407183963832036c00700da) (q (ReplayFast.packedGroup 6 0x209c4d4800b01760402005c001000a0d7c319800f0cf20da402c400980120014003805d02020d7c06b86f90f8626744cb89a1020e004476a8ce7184239242c28bf5114a1f842d4846d0cc6174c3f6818b10fa2d62004c0010016000e003800500ba004c08080d700ce001425c801306be0174003800506d6003406b86f902820674003800500ba01840048101020e161406b86f900221f0c001899713423b546738c2118da39242d485a517ea198c094823e80270014009836b000a0d7c0838005000e0174030858d0c86035c37c8b53173e209c4cb872b02c5004e0678000801b001406b80130202001c0008005001a1d2433c808280270084000400d800a0d7c009800100ba0014006803307ea04840834013800e017400280010026043406b80cf1a660402009c49500010036003805d000a1be406b40098d2e0006003805d000a035c00083d716a626746738031021e467c08340018002001406f400780020014095400180ba00343e1899d000a3b5400c8005001204040008007007a0584288400d800a00240038019007a058402b835f0202000434b8763020e368c02f89108003001402e80d700120404003800d02c2000400c80410dee1f0c4ce8ebf1daa3d52000c005002a001c000934f003202dc7658065003600a4009400d80ba00140048101000e014c035899d134203bc7248107002249da005c28d019e016c97f800b00a219ec17282e302f200ec03f40098012001c1e1817d00e200fa004c005004a001c00a8049008a008c01a8eef001248f400e935300aa0dd41af810709260fd408788d4800f001413d805d00c2001400b80d706be001c1c4800f001a00dc08084031222265c3e191cb0e0a009a003c005002e03641b58007000a01741af81010b0e18cc06b87630166007a003c0170ec600ac002805d02820dac1af863301b2035c336800701de012408383bf0b1a1f1c4ce89971112308446e81931969001e002805d00c2035c1b586330cda00e45cf87e10c0e1c1438189ab135226bc1df83c91d7e37644928e4900961454a5c8f5b0d3e082c2ca84970d3a3ba40034039800a018402e836b0c66035c397873100721c14381800700861f944d489af17e2392413e87c68087018402e877b0102075c7034039800a017403087310e5e035c319866d0f86209c4ce899713523afc46e8f5d0fca2f6c0c9804f0c25001e002805d00c2035c3828703007226a44d78bf11c9240cc04580068073017403087030e0a3d743f280db05021dec4d081d71b4900ae002801701b200141b58763002a010c287801f800a0174030835f0c66035c33681070b1a00ac8828ce711123d5c0578d410636127c353874f12161dfc2b88cb51942115200bc061000a017406b835f01b2007c01c8101002e20e40834017800a00fc03480171776041a01fc005003100e600f804d000a007c146800f008601d400c4037806e0034200935107aa013200fc05d00c200141b580d901ae19b41af801f020200e40a08947020e00442c28839000622248828f5d114a3b54673831d063609744b280c28073001400f810106d6035c06c8039021a041c0088dc480730014030805d0202036406b866d06be00fc07781070022161441c800311121f947f7838b1c0d007e002835f01b200e4002828d003e006201cc28d002a010c1728063010a001406b810d0cda01140a381070072082c24e8465187a024a031c03f00ed0186002813a80bb001405c404f841e1654443400b851a002c97f80510cf605e422b4007809e19a2002c007000a01360068b85097e012a003c005009a0034003840126a219dc1bb826909b1016e007828d0f4900061d1800080b310c40004055a47e0002001c00303e501469d08000809b2274000404b9afa0002024c5cd0001011e4488000808b01ec00040438136000201fc11d000100ee11a80008073057c0004037aa36000201ad43b000100ce99d80008063327c000402f8d360002014c3e7000100960818000803703fc000401796d6000200ac31f0001004e1b28000801f0c84000400d87a60002004c3e50001001e00280070012003400083d307ae224420381f1097e0a8c1b2843301fe077400d400d817a00041e98401086a0a8c5c2400980020014a8d811d10e2003c04380970012005c1eb4009801e001c043800d0002029c002951b023a025c055825502460e740048036801f0004002951b10e2001c093800f07ae00141c487a91a9e015473d89870dfe1c044f18c2917e2009a007c001000e0014a8d88710f52261c63c8c2917e200ec007800911260252007c001000a546c00380250f51002600083d30086108a003c001000a546c1c48265000e029c082808f01c600d467c8985184233ac165400780020014132951b024e001c000800504ca1d8ca8d83d3024e01ac3d4898718f2321c5f88ce300124d44034803a800f1ea44c38c7917e230a43b1803b000e002444989d6801300fc0158b06800f000400283d300d22dac46d8b5107ea0a6c67c862d01f900160038013002a00a40028031001239ec0074009a95e002200ac001000a0f5c0178c9f021e0052017c003000a004c6a787a90396012a00ec04d0001005e2c38ba6802b32b40224013800a004c0008bb90029004e0028013002b016c3d4401380020c7c1d68eef002a103440387450fe9) (ReplayFast.packedGroup 2 0x7e0014003805d01ae1be400180010f86265c46e800507ae041c676815b008d0006003800500ba000c06b8b53132e237400280010e923a8c17686b1005a1fbc277802f075e0ea2001c009000a001c02e806100060d7c06b86f90c66))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  intro h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h92 h96 h107 h112 h114 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z3294 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3940,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 (R u91 Z1561 91) 96),Z2307⟩,⟨⟨(R u7 Z285 7),Z3471,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z4016,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1720,(R u121 Z2532 121)⟩,⟨⟨Z460,Z3663,Z460,Z460⟩,⟨(R u96 Z1191 96),Z4119,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1886,Z2768⟩,⟨⟨(R Z632 u69 69),Z3841,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1395,(R Z2063 u112 112),Z2898⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3324,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,(R Z3960 u107 107),Z873,Z873⟩,(R u96 Z1615 96),Z2365⟩,⟨⟨(R u71 Z313 71),Z3515,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4037,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u91 Z506 91),Z3719,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u121 Z1249 121),Z4137,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1940 70),(R Z2805 u114 114)⟩,⟨⟨(R u70 Z677 70),Z3878,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1455,(R Z2112 u107 107),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z926 91),Z3978,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1644 1),Z2393⟩,⟨⟨(R u1 Z379 1),Z3582,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4057,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1812,Z2679⟩,⟨⟨(R Z553 u44 44),Z3769,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1281,(R Z4160 u53 53),Z1281,Z1281⟩,(R u7 Z1974 7),Z2838⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2165,Z3158⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3424,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z974 u52 52),Z3998,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u65 Z1685 65),(R u48 (R (R Z2457 u44 44) u46 46) 48)⟩,⟨⟨Z425,Z3627,Z425,Z425⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1845,Z2730⟩,⟨⟨Z596,Z3818,Z596,Z596⟩,(R (R Z1319 u92 92) u122 122),Z2011,Z2858⟩,⟨⟨(R Z787 u112 112),Z3922,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1516,Z2265,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3301,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z840,Z3944,Z840,Z840⟩,(R u96 (R u91 Z1565 91) 96),Z2317⟩,⟨⟨(R u7 Z295 7),Z3486,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,(R Z4022 u107 107),Z1034,Z1034⟩,Z1741,Z2551⟩,⟨⟨Z469,Z3680,Z469,Z469⟩,⟨(R u96 Z1200 96),(R Z4123 u107 107),(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1895,(R Z2777 u53 53)⟩,⟨⟨(R u6 Z641 6),Z3860,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,(R u57 Z2072 57),Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z895 u114 114),(R Z3966 u114 114),(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 Z1623 96),(R Z2379 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3524,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z4042,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1773,Z2624⟩,⟨⟨Z528,Z3735,Z528,Z528⟩,⟨(R u121 (R u91 Z1257 91) 121),(R (R Z4148 u53 53) u114 114),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1947 70),Z2813⟩,⟨⟨(R u7 Z688 7),Z3882,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3384,Z161,Z161⟩,⟨(R u91 Z933 91),Z3982,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨Z391,Z3591,Z391,Z391⟩,⟨Z1110,Z4061,Z1110,Z1110⟩,(R (R Z1824 u44 44) u52 52),Z2683⟩,⟨⟨Z562,Z3780,Z562,Z562⟩,⟨(R Z1291 u58 58),Z4164,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1979,Z2843⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R Z2169 u122 122),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3432,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z4004,Z978,Z978⟩,Z1695,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z437,Z3641,Z437,Z437⟩,⟨(R u71 Z1152 71),(R Z4106 u114 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1849,Z2742⟩,⟨⟨Z609,Z3825,Z609,Z609⟩,(R u91 Z1360 91),(R u48 Z2019 48),Z2875⟩,⟨⟨(R u1 Z800 1),Z3928,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1520 96),(R (R Z2272 u107 107) u112 112),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3311 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3948,Z854,Z854⟩,(R u96 Z1570 96),(R Z2325 u125 125)⟩,⟨⟨(R u71 Z301 71),Z3500,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,(R Z4027 u53 53),Z1041,Z1041⟩,(R Z1745 u114 114),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z478,Z3707,Z478,Z478⟩,⟨Z1212,(R Z4128 u107 107),Z1212,Z1212⟩,(R u6 Z1909 6),Z2787⟩,⟨⟨(R u70 Z661 70),Z3864,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1436,(R u57 Z2080 57),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z899,(R Z3970 u53 53),Z899,Z899⟩,(R u96 Z1633 96),(R u48 Z2384 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3550,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,Z4046,Z1079,Z1079⟩,(R Z1794 u107 107),Z2633⟩,⟨⟨Z533,Z3756,Z533,Z533⟩,⟨Z1269,(R Z4152 u114 114),Z1269,Z1269⟩,Z1952,Z2824⟩,⟨⟨(R u7 Z697 7),Z3886,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,Z2144,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z187,Z3390,Z187,Z187⟩,⟨(R u91 Z942 91),Z3988,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1661,Z2424⟩,⟨⟨(R u65 Z403 65),Z3602,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1122 7),(R Z4080 u107 107),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1829,Z2693⟩,⟨⟨Z575,Z3787,Z575,Z575⟩,(R Z1295 u58 58),(R u71 Z1994 71),Z2847⟩,⟨⟨Z739,Z3912,Z739,Z739⟩,(R Z1505 u32 32),(R (R Z2191 u44 44) u59 59),Z3204⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3437,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z996,Z4008,Z996,Z996⟩,Z1701,(R u57 Z2497 57)⟩,⟨⟨Z446,Z3651,Z446,Z446⟩,⟨Z1158,Z4110,Z1158,Z1158⟩,(R (R Z1875 u5 5) u53 53),(R Z2750 u125 125)⟩,⟨⟨Z616,Z3829,Z616,Z616⟩,(R (R (R u91 Z1370 91) u92 92) u123 123),Z2034,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z808 1),Z3932,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1526,(R Z2298 u46 46),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3956,Z863,Z863⟩,Z1575,Z2360⟩,⟨⟨(R u71 Z309 71),Z3509,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4031,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,Z2606⟩,⟨⟨(R Z498 u27 27),Z3713,(R Z498 u27 27),(R Z498 u27 27)⟩,⟨(R u57 Z1226 57),(R Z4133 u114 114),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),(R Z2800 u114 114)⟩,⟨⟨(R u70 Z670 70),Z3874,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1451 u61 61),(R u121 Z2098 121),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3359,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z919 u27 27),Z3974,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1637 96),(R u48 Z2388 48)⟩,⟨⟨(R u1 Z370 1),Z3568,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4052,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,(R Z2644 u123 123)⟩,⟨⟨(R Z549 u44 44),Z3761,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1274,Z4156,Z1274,Z1274⟩,(R u7 Z1967 7),Z2834⟩,⟨⟨(R u7 Z704 7),Z3898,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),Z2156,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z956,Z3994,Z956,Z956⟩,(R u65 Z1679 65),(R Z2432 u112 112)⟩,⟨⟨(R u65 Z412 65),Z3611,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1129 7),(R Z4085 u53 53),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,(R Z2697 u114 114)⟩,⟨⟨(R Z579 u92 92),Z3811,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1312,(R u71 Z2002 71),Z2854⟩,⟨⟨(R Z760 u32 32),Z3918,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1511 96),(R (R Z2195 u44 44) u59 59),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1002 u92 92),Z4012,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1710,(R u121 Z2525 121)⟩,⟨⟨Z453,Z3656,Z453,Z453⟩,⟨(R Z1184 u32 32),Z4114,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1880,Z2764⟩,⟨⟨Z625,Z3835,Z625,Z625⟩,(R (R u91 Z1374 91) u123 123),Z2049,Z2890⟩,⟨⟨(R u65 Z824 65),Z3936,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,(R Z2302 u61 61),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3295,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z3941,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1562 96),Z2309⟩,⟨⟨(R u7 Z286 7),Z3472,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4018,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1721,(R Z2537 u114 114)⟩,⟨⟨Z463,Z3665,Z463,Z463⟩,⟨(R u96 Z1194 96),Z4120,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1889,Z2770⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,(R (R Z1396 u27 27) u32 32),Z2064,Z2899⟩⟩,⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨Z876,Z3961,Z876,Z876⟩,(R u96 Z1616 96),Z2372⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3517,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),(R Z4038 u107 107),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1768,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u91 Z512 91),Z3721,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 Z1251 121),Z4138,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1941 70),Z2806⟩,⟨⟨(R u70 Z679 70),Z3879,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,Z2117,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z3979,Z928,Z928⟩,(R u1 Z1647 1),Z2394⟩,⟨⟨(R u1 Z382 1),Z3585,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),(R Z4058 u53 53),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1820 u44 44) u52 52),Z2680⟩,⟨⟨Z554,Z3775,Z554,Z554⟩,⟨Z1283,(R Z4161 u53 53),Z1283,Z1283⟩,(R u7 Z1976 7),Z2839⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R Z2166 u122 122),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3425,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z975 u52 52),(R Z4001 u114 114),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1687,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z431,Z3632,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4102,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1846,Z2732⟩,⟨⟨Z599,Z3820,Z599,Z599⟩,(R Z1320 u122 122),(R u48 Z2013 48),Z2859⟩,⟨⟨Z792,(R Z3925 u114 114),Z792,Z792⟩,Z1517,Z2269,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u96 Z3303 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3945,Z845,Z845⟩,(R u96 (R u91 Z1566 91) 96),Z2320⟩,⟨⟨(R u7 Z296 7),Z3488,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4023,Z1035,Z1035⟩,(R Z1742 u114 114),Z2560⟩,⟨⟨Z472,Z3689,Z472,Z472⟩,⟨Z1202,(R (R Z4125 u107 107) u114 114),Z1202,Z1202⟩,(R Z1900 u69 69),Z2781⟩,⟨⟨(R u6 Z644 6),Z3861,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1429,(R u57 Z2074 57),Z2906⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z896 u114 114),Z3967,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1627 96),(R Z2381 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3531,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4043 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1775,Z2626⟩,⟨⟨Z529,Z3737,Z529,Z529⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4149 u114 114),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1949 70),Z2814⟩,⟨⟨(R u7 Z691 7),Z3883,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z162,Z3385,Z162,Z162⟩,⟨(R u91 Z935 91),Z3983,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1655 1),Z2399⟩,⟨⟨(R u65 Z396 65),Z3593,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4062,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1825 u44 44) u52 52),Z2690⟩,⟨⟨Z564,Z3782,Z564,Z564⟩,⟨(R Z1292 u58 58),Z4165,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1988 71),Z2844⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,Z2181,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3433,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,(R Z4005 u53 53),Z981,Z981⟩,Z1696,Z2488⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4107,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1850,Z2745⟩,⟨⟨Z610,Z3826,Z610,Z610⟩,(R u91 Z1362 91),(R u48 Z2022 48),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z802 1),(R Z3929 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1522 96),(R (R Z2274 u107 107) u112 112),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3951,Z856,Z856⟩,(R u91 Z1571 91),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z302 71),Z3501,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z4028,Z1043,Z1043⟩,Z1746,(R Z2566 u58 58)⟩,⟨⟨Z481,Z3708,Z481,Z481⟩,⟨Z1216,(R Z4129 u107 107),Z1216,Z1216⟩,(R u6 Z1912 6),Z2788⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1440,(R u57 Z2081 57),Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3971,Z902,Z902⟩,(R u96 (R Z1634 u92 92) 96),(R u48 Z2385 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4047,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1796 u107 107),Z2639⟩,⟨⟨Z535,Z3758,Z535,Z535⟩,⟨Z1270,(R Z4153 u53 53),Z1270,Z1270⟩,Z1958,(R Z2829 u53 53)⟩,⟨⟨(R u7 Z700 7),Z3895,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,Z2150,Z3095⟩⟩,⟨⟨⟨Z188,Z3401,Z188,Z188⟩,⟨Z947,Z3991,Z947,Z947⟩,(R u65 Z1670 65),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R u65 Z405 65),Z3603,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4081,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1832,(R Z2694 u114 114)⟩,⟨⟨(R Z576 u92 92),Z3789,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1300,(R u71 Z1997 71),Z2849⟩,⟨⟨(R u48 Z743 48),Z3915,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 Z1508 96),(R Z2192 u44 44),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3439,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z998 u92 92),Z4009,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1704,(R u57 Z2502 57)⟩,⟨⟨Z448,Z3652,Z448,Z448⟩,⟨Z1163,Z4111,Z1163,Z1163⟩,(R (R Z1876 u5 5) u53 53),(R Z2751 u125 125)⟩,⟨⟨Z618,Z3830,Z618,Z618⟩,(R (R (R u91 Z1371 91) u92 92) u123 123),Z2038,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3933,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1532,(R (R Z2299 u46 46) u61 61),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3957,Z866,Z866⟩,Z1576,Z2361⟩,⟨⟨(R u71 Z310 71),Z3510,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4032,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,Z2610⟩,⟨⟨(R Z500 u27 27),Z3715,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u57 Z1234 57),Z4134,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1924 6),(R Z2801 u114 114)⟩,⟨⟨(R u70 Z673 70),Z3875,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1452 u61 61),(R u121 Z2100 121),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z922 u27 27),Z3975,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u96 (R Z1638 u92 92) 96),(R u48 Z2389 48)⟩,⟨⟨(R u1 Z373 1),Z3569,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),(R Z4053 u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,(R Z2645 u123 123)⟩,⟨⟨(R Z550 u44 44),Z3762,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1275,Z4157,Z1275,Z1275⟩,(R u7 Z1968 7),Z2835⟩,⟨⟨(R u7 Z706 7),Z3899,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),Z2158,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z965,(R Z3995 u107 107),Z965,Z965⟩,(R u65 Z1681 65),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z417,Z3613,Z417,Z417⟩,⟨(R u7 Z1130 7),Z4086,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1839,(R Z2699 u114 114)⟩,⟨⟨Z580,Z3813,Z580,Z580⟩,(R Z1316 u92 92),(R u71 Z2003 71),Z2855⟩,⟨⟨(R u96 Z768 96),(R Z3919 u107 107),(R u96 Z768 96),(R u96 Z768 96)⟩,Z1512,(R Z2196 u59 59),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1003 u92 92),Z4013,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1715,(R u121 Z2528 121)⟩,⟨⟨Z454,Z3658,Z454,Z454⟩,⟨(R Z1187 u32 32),(R Z4116 u114 114),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1881,Z2765⟩,⟨⟨(R Z627 u69 69),Z3837,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,(R Z2059 u112 112),Z2892⟩,⟨⟨(R u65 Z826 65),Z3937,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1555 u27 27) u32 32),Z2303,(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u96 Z3297 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z835 65),Z3942,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1563 96),Z2311⟩,⟨⟨(R u7 Z287 7),Z3473,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4020,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1724,Z2547⟩,⟨⟨Z466,Z3666,Z466,Z466⟩,⟨Z1196,Z4121,Z1196,Z1196⟩,Z1890,Z2771⟩,⟨⟨(R u6 Z635 6),Z3858,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1398 u27 27) u32 32),(R u57 Z2067 57),Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3962,Z882,Z882⟩,(R u96 Z1617 96),Z2374⟩,⟨⟨Z315,Z3519,Z315,Z315⟩,⟨(R u6 Z1069 6),Z4039,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1769,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z522 u107 107),Z3722,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u121 Z1252 121),Z4139,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1944 70),Z2811⟩,⟨⟨Z682,Z3880,Z682,Z682⟩,Z1457,Z2126,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z929 91),Z3980,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1649 1),Z2395⟩,⟨⟨(R u1 Z383 1),Z3586,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1103 70),Z4059,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1821 u44 44),Z2681⟩,⟨⟨Z557,Z3776,Z557,Z557⟩,⟨Z1286,Z4162,Z1286,Z1286⟩,(R u7 Z1977 7),Z2840⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R Z2167 u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3427,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u52 52),(R Z4002 u114 114),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1693,(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨Z433,Z3633,Z433,Z433⟩,⟨(R u71 Z1148 71),(R Z4103 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1847,Z2736⟩,⟨⟨(R Z601 u5 5),Z3823,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1321 u92 92) u122 122),(R u48 Z2016 48),Z2862⟩,⟨⟨(R u1 Z795 1),(R Z3926 u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1518 96),(R (R Z2270 u107 107) u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z3305 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3946,Z847,Z847⟩,(R u96 (R u91 Z1567 91) 96),(R Z2323 u125 125)⟩,⟨⟨(R u7 Z297 7),Z3489,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,(R Z4025 u114 114),Z1037,Z1037⟩,(R Z1743 u114 114),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z473,Z3690,Z473,Z473⟩,⟨(R u96 Z1204 96),(R Z4126 u107 107),(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R Z1901 u69 69),Z2782⟩,⟨⟨(R u6 Z647 6),Z3862,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1431,(R u57 Z2076 57),Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z897 u114 114),Z3968,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 Z1628 96),Z2382⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3545,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4044,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1778,Z2627⟩,⟨⟨Z530,Z3739,Z530,Z530⟩,⟨(R u121 Z1260 121),(R Z4150 u114 114),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1950 70),Z2815⟩,⟨⟨(R u7 Z694 7),Z3884,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,(R (R Z2142 u46 46) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z163,Z3386,Z163,Z163⟩,⟨Z937,Z3984,Z937,Z937⟩,(R u1 Z1656 1),Z2401⟩,⟨⟨(R u65 Z399 65),Z3595,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z4078,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1827,Z2691⟩,⟨⟨Z566,Z3784,Z566,Z566⟩,⟨(R Z1293 u58 58),Z4166,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1991 71),Z2845⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,Z2185,Z3198⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3434,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,(R Z4006 u53 53),Z984,Z984⟩,Z1698,(R u57 Z2490 57)⟩,⟨⟨Z442,Z3644,Z442,Z442⟩,⟨(R u71 Z1155 71),(R Z4108 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1851,(R Z2747 u125 125)⟩,⟨⟨Z612,Z3827,Z612,Z612⟩,(R u91 Z1365 91),(R u48 Z2025 48),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),(R Z3930 u53 53),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1523 96),Z2276,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3952,Z858,Z858⟩,(R u91 Z1572 91),(R Z2327 u125 125)⟩,⟨⟨(R u71 Z303 71),Z3505,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z4029,Z1045,Z1045⟩,Z1748,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z487,Z3710,Z487,Z487⟩,⟨(R u57 Z1223 57),(R Z4130 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1915 6),Z2793⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1445,(R u57 Z2083 57),Z2911⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z905,Z3972,Z905,Z905⟩,(R u96 (R Z1635 u92 92) 96),(R u48 Z2386 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4049,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1797 u107 107),(R Z2641 u123 123)⟩,⟨⟨Z538,Z3759,Z538,Z538⟩,⟨Z1271,Z4154,Z1271,Z1271⟩,(R u7 Z1962 7),(R Z2830 u53 53)⟩,⟨⟨(R u7 Z701 7),Z3896,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),Z2152,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z189,Z3403,Z189,Z189⟩,⟨Z951,Z3992,Z951,Z951⟩,(R u65 Z1673 65),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u65 Z409 65),Z3606,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1126 7),(R Z4083 u114 114),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1833,(R Z2695 u114 114)⟩,⟨⟨(R Z577 u92 92),Z3791,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1301,(R u71 Z1999 71),Z2850⟩,⟨⟨(R u48 Z746 48),Z3916,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u96 Z1509 96),(R (R Z2193 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3441,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z999 u92 92),Z4010,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1705,(R u57 Z2503 57)⟩,⟨⟨Z450,Z3653,Z450,Z450⟩,⟨Z1170,Z4112,Z1170,Z1170⟩,(R (R Z1877 u5 5) u53 53),(R Z2752 u125 125)⟩,⟨⟨Z619,Z3831,Z619,Z619⟩,(R (R (R u91 Z1372 91) u92 92) u123 123),Z2040,Z2886⟩,⟨⟨Z814,Z3934,Z814,Z814⟩,Z1534,(R (R Z2300 u46 46) u61 61),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3958,Z868,Z868⟩,(R u91 Z1578 91),Z2362⟩,⟨⟨(R u71 Z311 71),Z3512,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z4034,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,Z2613⟩,⟨⟨Z501,Z3716,Z501,Z501⟩,⟨(R u57 Z1235 57),(R Z4135 u53 53),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1935 70),(R Z2802 u114 114)⟩,⟨⟨(R u70 Z674 70),Z3876,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1453 u61 61),(R u121 Z2107 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z924 u27 27),Z3976,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 (R Z1639 u92 92) 96),(R u48 Z2390 48)⟩,⟨⟨(R u1 Z376 1),Z3570,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4054,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1803,(R Z2646 u123 123)⟩,⟨⟨(R Z551 u44 44),Z3763,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1277,(R Z4158 u53 53),Z1277,Z1277⟩,(R u7 Z1971 7),Z2836⟩,⟨⟨(R u71 Z714 71),Z3900,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),Z2161,(R (R Z3103 u92 92) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,(R Z3996 u107 107),Z972,Z972⟩,(R u65 Z1682 65),(R u48 Z2444 48)⟩,⟨⟨Z421,Z3620,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4087,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1841,Z2727⟩,⟨⟨Z584,Z3816,Z584,Z584⟩,(R (R Z1317 u92 92) u122 122),(R u71 Z2004 71),Z2856⟩,⟨⟨(R u96 Z771 96),(R Z3920 u107 107),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1513,Z2263,Z3211⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3469,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z4014,Z1004,Z1004⟩,Z1716,(R u121 Z2529 121)⟩,⟨⟨Z457,Z3660,Z457,Z457⟩,⟨(R Z1189 u32 32),Z4117,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1883,Z2766⟩,⟨⟨(R Z628 u69 69),Z3839,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,(R Z2061 u112 112),Z2896⟩,⟨⟨(R u65 Z828 65),Z3938,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1558 u32 32),Z2304,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z3299 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z837 65),Z3943,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1564 96),Z2315⟩,⟨⟨(R u7 Z293 7),Z3477,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1032,Z4021,Z1032,Z1032⟩,Z1730,Z2548⟩,⟨⟨Z468,Z3670,Z468,Z468⟩,⟨(R u96 Z1198 96),Z4122,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1892,(R Z2776 u53 53)⟩,⟨⟨(R u6 Z638 6),Z3859,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1400 u27 27) u32 32),(R u57 Z2070 57),Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z894 u114 114),(R Z3965 u114 114),(R Z894 u114 114),(R Z894 u114 114)⟩,(R u96 Z1622 96),(R Z2377 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3522,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),(R Z4041 u114 114),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1772,Z2621⟩,⟨⟨Z527,Z3733,Z527,Z527⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z4147 u114 114),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1946 70),Z2812⟩,⟨⟨Z686,Z3881,Z686,Z686⟩,Z1459,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3052⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨Z931,Z3981,Z931,Z931⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨(R u1 Z385 1),Z3589,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1105,Z4060,Z1105,Z1105⟩,(R (R Z1823 u44 44) u52 52),Z2682⟩,⟨⟨Z560,Z3778,Z560,Z560⟩,⟨Z1290,Z4163,Z1290,Z1290⟩,(R u7 Z1978 7),Z2841⟩,⟨⟨(R u71 Z726 71),Z3905,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R Z2168 u122 122),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3430,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u52 52),Z4003,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1694,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z434,Z3635,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4104,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1848,Z2738⟩,⟨⟨(R Z602 u5 5),Z3824,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1359 91),Z2017,Z2869⟩,⟨⟨(R u1 Z798 1),Z3927,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1519 96),(R (R Z2271 u107 107) u112 112),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3308 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3947,Z849,Z849⟩,(R u96 Z1569 96),Z2324⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4026,Z1039,Z1039⟩,(R Z1744 u114 114),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z474,Z3696,Z474,Z474⟩,⟨(R u96 Z1207 96),(R (R Z4127 u53 53) u107 107),(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1905,Z2783⟩,⟨⟨(R u6 Z650 6),Z3863,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1434,(R u57 Z2078 57),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,(R Z3969 u53 53),Z898,Z898⟩,(R u96 Z1629 96),(R u48 Z2383 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3546,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4045,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,Z2630⟩,⟨⟨Z532,Z3741,Z532,Z532⟩,⟨(R u121 Z1261 121),(R Z4151 u114 114),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1951 70),Z2823⟩,⟨⟨(R u7 Z695 7),Z3885,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z164,Z3388,Z164,Z164⟩,⟨(R u91 Z939 91),Z3987,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1659 1),Z2422⟩,⟨⟨(R u65 Z402 65),Z3596,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1120 7),Z4079,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1828,Z2692⟩,⟨⟨(R Z574 u92 92),Z3786,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R Z1294 u58 58),Z4167,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),Z2846⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1502 u32 32),Z2188,Z3200⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3436,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z4007,Z990,Z990⟩,Z1699,(R u57 Z2496 57)⟩,⟨⟨Z443,Z3645,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4109,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,(R Z2748 u125 125)⟩,⟨⟨Z613,Z3828,Z613,Z613⟩,(R (R u91 Z1369 91) u92 92),(R u48 Z2028 48),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z806 1),Z3931,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1525,(R (R Z2297 u46 46) u61 61),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3955,Z860,Z860⟩,(R u91 Z1573 91),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3508,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4030,Z1048,Z1048⟩,Z1749,Z2594⟩,⟨⟨(R Z495 u27 27),Z3712,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u57 Z1225 57),(R Z4131 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),Z2794⟩,⟨⟨(R u70 Z668 70),Z3873,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1450 u61 61),(R u121 Z2096 121),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z3973,Z911,Z911⟩,(R u96 (R Z1636 u92 92) 96),(R u48 Z2387 48)⟩,⟨⟨Z368,Z3566,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4051,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1798 u107 107),(R Z2642 u123 123)⟩,⟨⟨Z539,Z3760,Z539,Z539⟩,⟨Z1272,Z4155,Z1272,Z1272⟩,(R u7 Z1965 7),Z2833⟩,⟨⟨(R u7 Z703 7),Z3897,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),Z2154,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨Z190,Z3412,Z190,Z190⟩,⟨Z952,Z3993,Z952,Z952⟩,(R u65 Z1676 65),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R u65 Z411 65),Z3610,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),Z4084,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1834,(R Z2696 u114 114)⟩,⟨⟨(R Z578 u92 92),Z3810,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1303,(R u71 Z2000 71),Z2853⟩,⟨⟨(R u48 Z752 48),Z3917,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u96 Z1510 96),(R (R Z2194 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3443,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1001 u92 92),Z4011,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1707,(R Z2511 u53 53)⟩,⟨⟨Z451,Z3654,Z451,Z451⟩,⟨Z1176,(R Z4113 u107 107),Z1176,Z1176⟩,Z1879,Z2753⟩,⟨⟨Z622,Z3833,Z622,Z622⟩,(R (R (R u91 Z1373 91) u92 92) u123 123),Z2043,Z2889⟩,⟨⟨(R u65 Z821 65),Z3935,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,(R (R Z2301 u46 46) u61 61),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,(R Z3959 u107 107),Z872,Z872⟩,(R u91 Z1579 91),Z2363⟩,⟨⟨(R u71 Z312 71),Z3514,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4036,Z1057,Z1057⟩,Z1760,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u91 Z503 91),Z3718,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4136,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1938 70),Z2803⟩,⟨⟨(R u70 Z676 70),Z3877,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1454 u61 61),(R u121 Z2109 121),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z3977,Z925,Z925⟩,Z1640,(R u48 Z2392 48)⟩,⟨⟨(R u1 Z377 1),Z3581,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),(R Z4056 u114 114),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1806,Z2678⟩,⟨⟨(R Z552 u44 44),Z3767,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1280,(R Z4159 u53 53),Z1280,Z1280⟩,(R u7 Z1973 7),Z2837⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R Z2164 u122 122),(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3422,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z973 u52 52),Z3997,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1684 65),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z424,Z3623,Z424,Z424⟩,⟨(R u71 Z1142 71),Z4088,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1842,Z2729⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,(R (R Z1318 u92 92) u122 122),Z2005,Z2857⟩,⟨⟨(R u96 Z777 96),Z3921,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1514,Z2264,Z3231⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3470,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1009,Z4015,Z1009,Z1009⟩,Z1718,(R u121 Z2531 121)⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,⟨Z1190,(R Z4118 u53 53),Z1190,Z1190⟩,Z1884,Z2767⟩,⟨⟨(R Z630 u69 69),Z3840,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1391,(R Z2062 u112 112),Z2897⟩,⟨⟨(R u65 Z830 65),Z3939,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1559 u27 27) u32 32),Z2306,Z3292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
