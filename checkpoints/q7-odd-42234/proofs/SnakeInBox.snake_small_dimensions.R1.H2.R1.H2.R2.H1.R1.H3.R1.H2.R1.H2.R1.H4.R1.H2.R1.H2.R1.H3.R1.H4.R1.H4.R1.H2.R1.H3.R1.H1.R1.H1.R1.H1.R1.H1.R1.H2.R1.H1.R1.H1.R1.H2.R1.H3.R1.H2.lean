import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1974385) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 14362402902) (lf 12013854883) (lf 12013854883)) (lf 11658900734477227884572) (lf 16711885013)) (node (node (lf 9961593105864873607174) (lf 69826438225983) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 126455112319016) (lf 58827831877675) (lf 58827831877675)) (lf 1153024871049330848) (lf 140202833862863)) (node (node (lf 1237015) (lf 3277077) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 138554169589866) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1044953874766020744) (lf 7248560164)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (lf 104465954128038) (lf 14027448525) (lf 8389501035))) (node (node (node (lf 73733) (lf 132507191877809) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 17046757502) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 122060489179290)) (node (node (lf 1187977) (lf 141304359002337) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 139650057355316) (lf 837765199746654370) (lf 837765199746654370)) (lf 1017924579749298371) (lf 53332690051153)) (node (node (lf 7895918115861830975622) (lf 3162407) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187619) (lf 1679437) (lf 128108608413863)) (node (node (lf 8117414157133615939732) (lf 1106053) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1515673) (lf 12470386349580669698066) (lf 139104127639757))) (node (node (node (lf 1630343) (lf 811059) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 15033573472) (lf 11745435815) (lf 11745435815)) (lf 17114325151) (lf 121510733455565)) (node (node (lf 12013707411) (lf 17249018081) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 131955623329876) (lf 15906218155) (lf 15906218155)) (lf 12027664488512300269574) (lf 123710025113761)) (node (node (lf 119309428007063) (lf 3309885) (lf 119309428007063) (lf 119309428007063)) (lf 31339638579221) (lf 15906513101) (lf 15638257833)) (node (node (lf 12819095707) (lf 14362386518) (lf 12819095707) (lf 12819095707)) (lf 34638710399027) (lf 120960776315028) (lf 69826572574799))) (node (node (node (lf 1417361) (lf 68726792364093) (lf 1417361) (lf 1417361)) (node (lf 252227970163572744) (lf 116558433779736) (lf 252227970163572744) (lf 252227970163572744)) (lf 17248542881) (lf 53332690001999)) (node (node (lf 83418980732527781374738436) (lf 3326217) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 16644784248) (lf 7449468967) (lf 7449468967)) (lf 14564335815) (lf 811043)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 14027448523) (lf 130307900334283)) (node (node (lf 15100813469) (lf 17046741118) (lf 15100813469) (lf 15100813469)) (lf 105015911211163) (lf 118761685827734) (lf 132507192058031)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129789829200) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 15033491552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685107357) (lf 15101272217)) (node (node (lf 1302663) (lf 69826371108926) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 138549740404776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570601027) (lf 122610245099679)) (node (node (lf 10256524826167014998022) (lf 3277079) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702701) (lf 139654083887216) (lf 11879702701) (lf 11879702701)) (lf 1486246156383649867) (lf 1892455)) (node (node (lf 6241624093) (lf 3342701) (lf 6241624093) (lf 6241624093)) (lf 104465551376534) (lf 16174948559) (lf 68726792478765))) (node (node (node (lf 1122437) (lf 141303419347153) (lf 1122437) (lf 1122437)) (node (lf 810740302977712260) (lf 11275477032) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823216705583) (lf 53332555767837)) (node (node (lf 1204243) (lf 17249067257) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 123157785346106) (lf 3020251173) (lf 3020251173)) (lf 5704818755) (lf 53332622934096)) (node (node (lf 18143619768329) (lf 3162411) (lf 18143619768329) (lf 18143619768329)) (lf 11289668610479358230546) (lf 5436448837) (lf 131407143297191)) (node (node (lf 6375612447) (lf 1187973) (lf 6375612447) (lf 6375612447)) (lf 16711622809) (lf 46734814781461) (lf 1135039063399416012))) (node (node (node (lf 11342651529) (lf 1851570) (lf 11342651529) (lf 11342651529)) (node (lf 127005338427555) (lf 15704662122) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 139103053766813)) (node (node (lf 801725406134829203) (lf 3187075) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12684992677) (lf 14631485526) (lf 12684992677) (lf 12684992677)) (lf 15503777987) (lf 123709890896033)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (lf 33538930286613) (lf 8707854109071898132676) (lf 16712016041)) (node (node (lf 14966841503) (lf 15033475168) (lf 14966841503) (lf 14966841503)) (lf 34638576050203) (lf 1761367) (lf 69826438324303))) (node (node (node (lf 1679493) (lf 68726725247036) (lf 1679493) (lf 1679493)) (node (lf 101716168335497) (lf 126454038577176) (lf 101716168335497) (lf 101716168335497)) (lf 12685025441) (lf 69825498701855)) (node (node (lf 117108257235091) (lf 3260685) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 128657893703776) (lf 12819243183) (lf 12819243183)) (lf 14564253833) (lf 7181459523)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571348) (lf 13893198023) (lf 131407411765419)) (node (node (lf 2617548835) (lf 1187975) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 14564384981) (lf 131407411994831)))) (node (node (node (node (lf 1204359) (lf 62129789599792) (lf 1204359) (lf 1204359)) (node (lf 3557072931) (lf 15704580202) (lf 3557072931) (lf 3557072931)) (lf 139100906021045) (lf 122610379350219)) (node (node (lf 1695903) (lf 140203773386943) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 117659824472116) (lf 129204361732267) (lf 129204361732267)) (lf 6644359235) (lf 140202699579551)) (node (node (lf 118207768879251) (lf 3277083) (lf 118207768879251) (lf 118207768879251)) (lf 16174686383) (lf 129206375243971) (lf 60480052543526)) (node (node (lf 12684861595) (lf 3309935) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 132506252353741) (lf 68727060930637))) (node (node (node (lf 1105927) (lf 132506789224625) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 12483436602) (lf 56627600613411) (lf 56627600613411)) (lf 1564859) (lf 68725718556701)) (node (node (lf 5570207763) (lf 141304224751857) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 136351925076026) (lf 4094042157) (lf 4094042157)) (lf 14295802051) (lf 53332488618016)) (node (node (lf 252215324504653832) (lf 3178801) (lf 252215324504653832) (lf 252215324504653832)) (lf 12148170899) (lf 7315497029) (lf 1044962122311188646)) (node (node (lf 4228112407) (lf 11275378728) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 46734747664404) (lf 1135039063399170220))) (node (node (node (lf 630801) (lf 136904835801273) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 16644186232) (lf 1384489) (lf 1384489)) (lf 12819341497) (lf 139103322218701)) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 9445746397716005191840)) (node (node (lf 7969822190145161576596) (lf 3260741) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 252230719546621972) (lf 6376005711) (lf 495455339820105802)) (node (node (lf 53328528793625) (lf 15704563818) (lf 53328528793625) (lf 53328528793625)) (lf 270248416591036442) (lf 51682885648406) (lf 110620845065368920025317422))) (node (node (node (lf 918828892453732484) (lf 139104127525053) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 138548666662936) (lf 128105521225897) (lf 128105521225897)) (lf 17248493745) (lf 12913288357382309134366)) (node (node (lf 99516339658901) (lf 3211535) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 139653010145376) (lf 16040452267) (lf 16040452267)) (lf 15638143173) (lf 15772442819)) (node (node (lf 120409073868947) (lf 3162451) (lf 120409073868947) (lf 120409073868947)) (lf 12819308723) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 3422871587) (lf 11275395112) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 136904298930391) (lf 140203773452495)))) (node (node (node (node (lf 1597587) (lf 132507192107217) (lf 1597587) (lf 1597587)) (node (lf 3557138469) (lf 16644104312) (lf 3557138469) (lf 3557138469)) (lf 12685058205) (lf 122060556427466)) (node (node (lf 139273) (lf 1153061708313116862) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 128654940913716) (lf 102816082649251) (lf 102816082649251)) (lf 15235326147) (lf 9371954918371161129118)) (node (node (lf 10671546515) (lf 3277089) (lf 10671546515) (lf 10671546515)) (lf 16174686377) (lf 129207314800843) (lf 128108608643271)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (lf 12416622761) (lf 5704933443) (lf 110016824881924623630434348))) (node (node (node (lf 581639) (lf 9445818464107209818288) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 14362484822) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1564847) (lf 123709890978005)) (node (node (lf 5570256915) (lf 17249050865) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 14631469140) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 123710025212065)) (node (node (lf 84122774184073) (lf 3309875) (lf 84122774184073) (lf 84122774184073)) (lf 12550824099) (lf 14832738507) (lf 16175145191)) (node (node (lf 10805829783) (lf 12483338298) (lf 10805829783) (lf 10805829783)) (lf 16711622825) (lf 119311307415701) (lf 62129856929871))) (node (node (node (lf 630813) (lf 136904768684216) (lf 630813) (lf 630813)) (node (lf 252227970163589156) (lf 17046839422) (lf 252227970163589156) (lf 252227970163589156)) (lf 12819308721) (lf 8265136760400524181660)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 15034171488) (lf 3154468903) (lf 3154468903)) (lf 8486466157489704943750) (lf 1859683)) (node (node (lf 1269787) (lf 3211591) (lf 1269787) (lf 1269787)) (lf 101716973740181) (lf 7449731147) (lf 495454789460115498)) (node (node (lf 10805829789) (lf 16644087928) (lf 10805829789) (lf 10805829789)) (lf 103916399648939) (lf 122610110881943) (lf 132507192090831))) (node (node (node (lf 253959) (lf 1153060608667254972) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 116559507521576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1153025970829459632) (lf 123710025195679)) (node (node (lf 6641530511650192507012) (lf 3326223) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 138553901154406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044953874766020804) (lf 7315677221)) (node (node (lf 2214830107) (lf 3277149) (lf 2214830107) (lf 2214830107)) (lf 12416508055) (lf 62128917192783) (lf 7584194667)) (node (node (lf 11208532131) (lf 12483354682) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 136903762043033) (lf 8855513644349823500462))))) (node (node (node (node (node (lf 286739) (lf 62129856946257) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 1785863) (lf 15235080355) (lf 15235080355)) (lf 11658900734476825231388) (lf 14564368537)) (node (node (lf 1302673) (lf 8523726942) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 128654135607336) (lf 58827831894059) (lf 58827831894059)) (lf 1597507) (lf 140202833862815)) (node (node (lf 47830433718291) (lf 3162391) (lf 47830433718291) (lf 47830433718291)) (node (lf 11216124826914795126800) (lf 139653681234026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1044953874766004360) (lf 6577225764)) (node (node (lf 6241394717) (lf 3178861) (lf 6241394717) (lf 6241394717)) (lf 104465954128022) (lf 123709085573325) (lf 7315742797))) (node (node (node (lf 172037) (lf 141303419347177) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 10200743953) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 1810525)) (node (node (lf 1319057) (lf 17249067261) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 116560715481146) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 53332690051105)) (node (node (lf 1253401) (lf 3211559) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 5167996997) (lf 131407143526599)) (node (node (lf 1302559) (lf 139269) (lf 1302559) (lf 1302559)) (lf 2039993) (lf 1744981) (lf 139104127639725))) (node (node (node (lf 1122313) (lf 679987) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 15435874321) (lf 127005338443943) (lf 127005338443943)) (lf 12819325103) (lf 139103053766869)) (node (node (lf 10403111059) (lf 17248952545) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 136353669906516) (lf 11879686309) (lf 11879686309)) (lf 12027736546106338197510) (lf 141302345490593)) (node (node (lf 101715631349909) (lf 3162431) (lf 101715631349909) (lf 101715631349909)) (lf 33538661834789) (lf 14832738501) (lf 16712081641)) (node (node (lf 14966579355) (lf 1785861) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 118761551593620) (lf 69826572574767))) (node (node (node (lf 1679505) (lf 8389492828) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 117657945423896) (lf 97318121824421) (lf 97318121824421)) (lf 12685090993) (lf 69825498701911)) (node (node (lf 83418980840616371454885892) (lf 3178765) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449600047) (lf 16913219708) (lf 7449600047) (lf 7449600047)) (lf 15638077639) (lf 7181492323)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 14027448519) (lf 130307900334251)) (node (node (lf 15100813465) (lf 139271) (lf 15100813465) (lf 15100813465)) (lf 102816351084699) (lf 999917878962077846) (lf 140203907735759)))) (node (node (node (node (lf 1204357) (lf 62129789829168) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 15435874311) (lf 1351717) (lf 1351717)) (lf 16980091067) (lf 136904298930329)) (node (node (lf 1433735) (lf 141304358887647) (lf 1433735) (lf 1433735)) (node (lf 10994736881380318609451) (lf 139649252048936) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 6644342851) (lf 140202699612367)) (node (node (lf 10256777031044682629126) (lf 3162395) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030849709) (lf 138555109113976) (lf 132503030849709) (lf 132503030849709)) (lf 120410416455883) (lf 61029808365639)) (node (node (lf 3394471143134332141588) (lf 3162479) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 1515577) (lf 132506252353743) (lf 8389533805))) (node (node (node (lf 1220741) (lf 132507057660081) (lf 1220741) (lf 1220741)) (node (lf 810742502000967812) (lf 12080021521) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705567) (lf 68725987057741)) (node (node (lf 1543675923) (lf 141304358904033) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 126456320278586) (lf 4094009387) (lf 4094009387)) (lf 5704884293) (lf 53332622934048)) (node (node (lf 18143619751945) (lf 3195179) (lf 18143619751945) (lf 18143619751945)) (lf 1482931) (lf 6241787981) (lf 1071984270166999238)) (node (node (lf 2080595991) (lf 10200743941) (lf 2080595991) (lf 2080595991)) (lf 12416622761) (lf 51132995510293) (lf 1135039063399415980))) (node (node (node (lf 6198790635083801870468) (lf 2039929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503515811) (lf 16107044881) (lf 15503515811) (lf 15503515811)) (lf 140200551866527) (lf 123709890928845)) (node (node (lf 1220629) (lf 3195139) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 123159664394326) (lf 15906218149) (lf 15906218149)) (lf 14430101703) (lf 141302345441441)) (node (node (lf 119309428072601) (lf 3178821) (lf 119309428072601) (lf 119309428072601)) (lf 33538661720085) (lf 1695823) (lf 1117024664621465768)) (node (node (lf 8191210140627843104918) (lf 15435874309) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636650) (lf 52232641470535) (lf 69826438324271))) (node (node (node (lf 1417373) (lf 68726725247036) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 128653061865496) (lf 128105521160359) (lf 128105521160359)) (lf 17248526513) (lf 69825364418639)) (node (node (lf 99516339626131) (lf 3293453) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 131956428636256) (lf 16040468655) (lf 16040468655)) (lf 15637995657) (lf 15772475619)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (lf 828761849185206420) (lf 14966972619) (lf 129207851638955)) (node (node (lf 2885984291) (lf 10200743943) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 136903762043093) (lf 131407411994799)))) (node (node (node (node (lf 1335431) (lf 62129655382064) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 16107044871) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 122610379350171)) (node (node (lf 1695919) (lf 140754603065566) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 14631206964) (lf 102815948431523) (lf 102815948431523)) (lf 3615931174303144902723) (lf 9371954918371161194702)) (node (node (lf 10671562903) (lf 3178785) (lf 10671562903) (lf 10671562903)) (lf 11879686313) (lf 129207314784459) (lf 56631426072614)) (node (node (lf 14832345243) (lf 3342703) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 16175079633) (lf 68727060930605))) (node (node (node (lf 73735) (lf 9445818464107210014928) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 14227767313) (lf 56628003282983) (lf 56628003282983)) (lf 12819325103) (lf 12839366271999003951132)) (node (node (lf 1812127763) (lf 141304224751841) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 123710025212121)) (node (node (lf 252219172996694024) (lf 3211569) (lf 252219172996694024) (lf 252219172996694024)) (lf 1532083) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 6375596055) (lf 12080021509) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 50583239688212) (lf 1957999))) (node (node (node (lf 237573) (lf 140754200363224) (lf 237573) (lf 237573)) (node (lf 26940786663461) (lf 16912449553) (lf 26940786663461) (lf 26940786663461)) (lf 12819341489) (lf 139103322218653)) (node (node (lf 46731190509587) (lf 3285391) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 9445746397716005126304)) (node (node (lf 7969822186296669536392) (lf 3293509) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270245118056103956) (lf 7449747535) (lf 495455339820105770)) (node (node (lf 53328528777241) (lf 16107044869) (lf 53328528777241) (lf 53328528777241)) (lf 279255615845777434) (lf 47834259308566) (lf 110621361578709332567638062))) (node (node (node (lf 253969) (lf 140754468831452) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 139648178307096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17248493729) (lf 123710025195735)) (node (node (lf 117108525703317) (lf 3244303) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 128658296356966) (lf 12819226791) (lf 12819226791)) (lf 15637979273) (lf 15772442787)) (node (node (lf 837756402579759250) (lf 3277139) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416606359) (lf 16040845519) (lf 1062978719843958954)) (node (node (lf 6644097059) (lf 12080021511) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 123709622509721) (lf 140203773452463)))) (node (node (node (node (lf 1597603) (lf 132507192107185) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 16912449543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091061) (lf 122060556427418)) (node (node (lf 270353) (lf 140203706269886) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 131953475846196) (lf 129204361715875) (lf 129204361715875)) (lf 13624729795) (lf 9371954918370892693662)) (node (node (lf 118208171532435) (lf 3178789) (lf 118208171532435) (lf 118208171532435)) (lf 8855234388183685070992) (lf 129207314768067) (lf 128108608643239)) (node (node (lf 12684861589) (lf 57349) (lf 12684861589) (lf 12684861589)) (lf 12416622745) (lf 5704933395) (lf 139104396091627))) (node (node (node (lf 1122439) (lf 9445818464106941382832) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 1785873) (lf 96218610196643) (lf 96218610196643)) (lf 1564831) (lf 123709890977997)) (node (node (lf 3025491222364862709779) (lf 17249050849) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686315) (lf 123159530176596) (lf 11879686315) (lf 11879686315)) (lf 56630151012419) (lf 141302345490649)) (node (node (lf 101715094462613) (lf 3277113) (lf 101715094462613) (lf 101715094462613)) (lf 12550824083) (lf 15906480331) (lf 132506789404841)) (node (node (lf 12819112095) (lf 14227767301) (lf 12819112095) (lf 12819112095)) (lf 16711622809) (lf 121510330671253) (lf 69826572574823))) (node (node (node (lf 630829) (lf 1153058409375531192) (lf 630829) (lf 630829)) (node (lf 216195324652584968) (lf 92369177608216) (lf 216195324652584968) (lf 216195324652584968)) (lf 17248542905) (lf 9298154428528259072156)) (node (node (lf 46732801155093) (lf 3178761) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 15436824678) (lf 4228243499) (lf 4228243499)) (lf 14027382981) (lf 843875)) (node (node (lf 1270031589472165906) (lf 3227975) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103915996995733) (lf 6375989319) (lf 131407546245347)) (node (node (lf 10805829785) (lf 16912449541) (lf 10805829785) (lf 10805829785)) (lf 103916399648923) (lf 122609976533143) (lf 132507192090799))) (node (node (node (lf 385055) (lf 139104060407996) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 117659019165736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1153025970829459616) (lf 123710025162959)) (node (node (lf 7822122132367603810436) (lf 3178773) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 139653412798566) (lf 1450033) (lf 1450033)) (lf 972891882010476680) (lf 6644342821)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (lf 12819259543) (lf 62128917192781) (lf 68727060930667)) (node (node (lf 11476967587) (lf 14227767303) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 15101272277) (lf 9372026984762365821102))))) (node (node (node (node (node (lf 548883) (lf 62129856946225) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 1785991) (lf 12013887651) (lf 12013887651)) (lf 12685107381) (lf 136903762026649)) (node (node (lf 1433745) (lf 8523726910) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 131952670539816) (lf 58827831861283) (lf 58827831861283)) (lf 4765294659) (lf 122610245099727)) (node (node (lf 47830836387863) (lf 3211543) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124826914660876304) (lf 136355548954736) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1663051) (lf 59380205125668)) (node (node (lf 4093878293) (lf 3195245) (lf 4093878293) (lf 4093878293)) (lf 101167016493206) (lf 132505178595533) (lf 7315742765))) (node (node (node (lf 303109) (lf 132507057856721) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 10201735192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298010295745849426076) (lf 53332555767885)) (node (node (lf 1450129) (lf 141304358969585) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 117660227125306) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412128323) (lf 53332689952801)) (node (node (lf 18143619768341) (lf 3227943) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 6241755211) (lf 131407143526567)) (node (node (lf 2214846487) (lf 1187845) (lf 2214846487) (lf 2214846487)) (lf 12416524441) (lf 51132995625029) (lf 139104396091597))) (node (node (node (lf 9739988966106397196292) (lf 6577340466) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503532199) (lf 15436226662) (lf 15503532199) (lf 15503532199)) (lf 12819325087) (lf 121510733455517)) (node (node (lf 12013723795) (lf 9482770506747171700960) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 138552693194836) (lf 12685025453) (lf 12685025453)) (lf 13893165251) (lf 141302345474265)) (node (node (lf 119307817394325) (lf 3277119) (lf 119307817394325) (lf 119307817394325)) (lf 29140480991253) (lf 15906480325) (lf 136905372803241)) (node (node (lf 12819095703) (lf 1785989) (lf 12819095703) (lf 12819095703)) (lf 33539064487979) (lf 120960574849172) (lf 69826438324327))) (node (node (node (lf 1286277) (lf 8389492796) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 14630977560) (lf 128104447402149) (lf 128104447402149)) (lf 12685090977) (lf 53332690001951)) (node (node (lf 86321931657363) (lf 3195149) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 17047437438) (lf 11879702699) (lf 11879702699)) (lf 14027382921) (lf 6913024067)) (node (node (lf 102814874558611) (lf 3244363) (lf 102814874558611) (lf 102814874558611)) (lf 6936804533563976614036) (lf 14966989007) (lf 130307900137643)) (node (node (lf 8264866511433774596240) (lf 1187847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844221098) (lf 122060220711062) (lf 140203907735727)))) (node (node (node (node (lf 1335429) (lf 508967238280806448) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 15436144742) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 16711884953)) (node (node (lf 1695879) (lf 141304358887615) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 102266661453876) (lf 96218878664867) (lf 96218878664867)) (lf 5033746499) (lf 140202699612319)) (node (node (lf 87421443301523) (lf 3195163) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702697) (lf 139654620758136) (lf 11879702697) (lf 11879702697)) (lf 129206509478091) (lf 61029808136231)) (node (node (lf 10805813403) (lf 3211631) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 15101206733) (lf 7584194637))) (node (node (node (lf 1351813) (lf 141303419314385) (lf 1351813) (lf 1351813)) (node (lf 810742502202318980) (lf 12080783412) (lf 810742502202318980) (lf 810742502202318980)) (lf 1432179320012783646) (lf 68725987057693)) (node (node (lf 1812111379) (lf 17249067249) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 128655343566906) (lf 7315234859) (lf 7315234859)) (lf 11953868503918561476612) (lf 436900847076114464)) (node (node (lf 2066179465188917542920) (lf 3244331) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 12550840499) (lf 7315529805) (lf 1071984270166999206)) (node (node (lf 4228112411) (lf 10201636888) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 50583239802948) (lf 1080994218401956012))) (node (node (node (lf 237585) (lf 141303956185305) (lf 237585) (lf 237585)) (node (lf 15503581351) (lf 16107315312) (lf 15503581351) (lf 15503581351)) (lf 17114325167) (lf 139103322218709)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 126458199326806) (lf 15906349229) (lf 15906349229)) (lf 15503843527) (lf 9445746397716005191888)) (node (node (lf 6789122479188201341064) (lf 3195205) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524986916) (lf 5436465227) (lf 1925227)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 279256166205636634) (lf 52232641372183) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 141304224653533) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 131951596797976) (lf 128104984289445) (lf 128104984289445)) (lf 17248526497) (lf 69825364418591)) (node (node (lf 117108525670547) (lf 3326221) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 136354475212896) (lf 11745452199) (lf 11745452199)) (lf 14564335813) (lf 15504007363)) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (lf 846776247694688404) (lf 16040714443) (lf 1071986469458690250)) (node (node (lf 3422855203) (lf 10201653272) (lf 3422855203) (lf 3422855203)) (lf 855786745484361882) (lf 119311441764505) (lf 140203773485263)))) (node (node (node (node (lf 1597575) (lf 132507192107241) (lf 1597575) (lf 1597575)) (node (lf 3020234789) (lf 16107233392) (lf 3020234789) (lf 3020234789)) (lf 139100906021021) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 140754603065534) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 123157382692916) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 8265145767599913156766)) (node (node (lf 118208171548823) (lf 3211553) (lf 118208171548823) (lf 118208171548823)) (lf 132503030833321) (lf 120410416439491) (lf 60480052314150)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 1405189058262794264) (lf 8855446076609906966672) (lf 8389501005))) (node (node (node (lf 188423) (lf 9445818464107210014896) (lf 188423) (lf 188423)) (node (lf 56628003266595) (lf 14228267092) (lf 56628003266595) (lf 56628003266595)) (lf 12819325087) (lf 12839492374438441746460)) (node (node (lf 3422740499) (lf 17249050873) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 139650460008506) (lf 4094009381) (lf 4094009381)) (lf 14295867589) (lf 123710025212113)) (node (node (lf 252219172996677640) (lf 3309873) (lf 252219172996677640) (lf 252219172996677640)) (lf 1466531) (lf 14027432139) (lf 1071983720075411622)) (node (node (lf 6375858207) (lf 12080685108) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 121510599237829) (lf 62129856929895))) (node (node (node (lf 368645) (lf 140754200363192) (lf 368645) (lf 368645)) (node (lf 31339370061861) (lf 16912621692) (lf 31339370061861) (lf 31339370061861)) (lf 12819341473) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 3293443) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 138552827412566) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576584) (lf 3342661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524872212) (lf 5302214727) (lf 495455339819909162)) (node (node (lf 10625473221738958618640) (lf 16107217008) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559987) (lf 51682885550102) (lf 132507192090855))) (node (node (node (lf 385041) (lf 140754468831420) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 98967321215016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17248428193) (lf 123710025195727)) (node (node (lf 117110136316053) (lf 3260687) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 131956831289446) (lf 16040452263) (lf 16040452263)) (lf 15638143185) (lf 1053968771877191842)) (node (node (lf 981871590655615122) (lf 3178845) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819308711) (lf 8781650092566125297862) (lf 1071985919098699946)) (node (node (lf 6644129827) (lf 12080701492) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 16711885015) (lf 9372026984762366017742)))) (node (node (node (node (lf 873787397950718084) (lf 141303419363561) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 16912539772) (lf 95119098552483) (lf 95119098552483)) (lf 16980091053) (lf 999920078253801626)) (node (node (lf 401425) (lf 141304359002361) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 136351522422836) (lf 129205167055019) (lf 129205167055019)) (lf 15235342531) (lf 9371950412022486253726)) (node (node (lf 14429642899) (lf 3195173) (lf 14429642899) (lf 14429642899)) (lf 1466419) (lf 981897982156300482) (lf 131407277777095)) (node (node (lf 14832345237) (lf 1105925) (lf 14832345237) (lf 14832345237)) (lf 16711622837) (lf 5839151171) (lf 132507057873101))) (node (node (node (lf 1237127) (lf 9445818463007429755056) (lf 1237127) (lf 1237127)) (node (lf 11342766243) (lf 1786001) (lf 11342766243) (lf 11342766243)) (lf 2089151) (lf 139103322218715)) (node (node (lf 10134659219) (lf 141303956250849) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 126458065109076) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 123710025179297)) (node (node (lf 119307280507029) (lf 3178813) (lf 119307280507029) (lf 119307280507029)) (lf 1482805) (lf 14027432133) (lf 16712016103)) (node (node (lf 14966595743) (lf 14228168788) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 120960776315076) (lf 62129856897103))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252224121671548936) (lf 98966247473176) (lf 252224121671548936) (lf 252224121671548936)) (lf 12819243169) (lf 9298167940976408625308)) (node (node (lf 46732801187861) (lf 3211529) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 15705260138) (lf 7449468971) (lf 7449468971)) (lf 14564253893) (lf 876643)) (node (node (lf 1270046982769180699) (lf 3260743) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 99517816152213) (lf 7449731143) (lf 131407546245323)) (node (node (lf 15100813471) (lf 16912523388) (lf 15100813471) (lf 15100813471)) (lf 103916399583387) (lf 122060287959238) (lf 140203907735783))) (node (node (node (lf 647199) (lf 1153060608667254972) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 14631108648) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1153025970829394080) (lf 140202833862871)) (node (node (lf 7822230220957683957892) (lf 3195157) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 131957099724906) (lf 62125695688745) (lf 62125695688745)) (lf 1044949476048404616) (lf 7315431461)) (node (node (lf 6241361947) (lf 3211615) (lf 6241361947) (lf 6241361947)) (lf 12013854871) (lf 12396644407632502292496) (lf 62129722712141)) (node (node (lf 15235063971) (lf 14228185172) (lf 15235063971) (lf 15235063971)) (lf 68723570810909) (lf 136904298930389) (lf 9372026984762097385646))))) (node (node (node (node (node (lf 548899) (lf 62129856716849) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 15033171975) (lf 15235113123) (lf 15235113123)) (lf 12685107373) (lf 16711950553)) (node (node (lf 1695889) (lf 8523595838) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 136350717116456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033730115) (lf 140202699612375)) (node (node (lf 47830836371475) (lf 3227927) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318524526761) (lf 138554572243056) (lf 97318524526761) (lf 97318524526761)) (lf 1486230763086635074) (lf 7248314404)) (node (node (lf 6241361941) (lf 3244397) (lf 6241361941) (lf 6241361941)) (lf 104465954029718) (lf 15101206735) (lf 68726792478797))) (node (node (node (lf 565253) (lf 132507057856689) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 11274616849) (lf 774711505958748292) (lf 774711505958748292)) (lf 1564735) (lf 68725987057749)) (node (node (lf 1712273) (lf 141304358969569) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 14631256122) (lf 1417261) (lf 1417261)) (lf 5167947843) (lf 53332555735073)) (node (node (lf 13745439023113) (lf 3309863) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 7315497035) (lf 127008828350631)) (node (node (lf 4228128799) (lf 1089553) (lf 4228128799) (lf 4228128799)) (lf 16711622825) (lf 51132995624981) (lf 139104396091565))) (node (node (node (lf 9740061023700435124228) (lf 1859763) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745419427) (lf 15704342545) (lf 11745419427) (lf 11745419427)) (lf 17114325179) (lf 139103053766861)) (node (node (lf 12013756563) (lf 3162371) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 139652204838996) (lf 15906250925) (lf 15906250925)) (lf 14430036163) (lf 123709890961569)) (node (node (lf 101715094446217) (lf 3309887) (lf 101715094446217) (lf 101715094446217)) (lf 33538930286629) (lf 15906611405) (lf 16175145129)) (node (node (lf 14966579351) (lf 15033171973) (lf 14966579351) (lf 14966579351)) (lf 34638576115755) (lf 990910679573102740) (lf 61030076833839))) (node (node (node (lf 1417349) (lf 8389361724) (lf 1417349) (lf 1417349)) (node (lf 128104984289447) (lf 123155503644696) (lf 128104984289447) (lf 128104984289447)) (lf 17248526521) (lf 69825498701903)) (node (node (lf 99516071190675) (lf 3244301) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (lf 15638143175) (lf 6913024035)) (node (node (lf 120407060603027) (lf 3293515) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571364) (lf 16040730831) (lf 131407411962059)) (node (node (lf 1335331) (lf 1105937) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 123709622509781) (lf 140203773485287)))) (node (node (node (node (lf 1597573) (lf 508967238280806448) (lf 1597573) (lf 1597573)) (node (lf 2751766563) (lf 15704342535) (lf 2751766563) (lf 2751766563)) (lf 103916399665309) (lf 9150593986187843240088)) (node (node (lf 1433759) (lf 141304358756543) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 116560312827956) (lf 102816082665643) (lf 102816082665643)) (lf 5570617411) (lf 140202699579599)) (node (node (lf 10268893331) (lf 3244315) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 139654889193596) (lf 132503030849705) (lf 132503030849705)) (lf 120410282221763) (lf 60480052543558)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 16174948557) (lf 7584194605))) (node (node (node (lf 1613957) (lf 141303419314353) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 12482723857) (lf 1368103) (lf 1368103)) (lf 11732696719070832476190) (lf 68725718556749)) (node (node (lf 3422724115) (lf 17249067233) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 131953878499386) (lf 3288703013) (lf 3288703013)) (lf 13758931139) (lf 53332622835744)) (node (node (lf 252219172996694036) (lf 3309867) (lf 252219172996694036) (lf 252219172996694036)) (lf 12148170915) (lf 6241755205) (lf 8781695141208057757862)) (node (node (lf 6375596059) (lf 11274616837) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 50583239802900) (lf 1135037413930401964))) (node (node (node (lf 368657) (lf 141303956185273) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 16643981329) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17114325151) (lf 123709890928797)) (node (node (lf 46730922074131) (lf 3227907) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488486564) (lf 128657222615126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503909063) (lf 8302034753247350751392)) (node (node (lf 7969714099905612644488) (lf 3227973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524986900) (lf 5436465223) (lf 59930565173291)) (node (node (lf 53328528793629) (lf 15704342533) (lf 53328528793629) (lf 53328528793629)) (lf 279256166205571098) (lf 51682885648454) (lf 69826438291503))) (node (node (node (lf 1679533) (lf 141304224522429) (lf 1679533) (lf 1679533)) (node (lf 128104447385737) (lf 136349643374616) (lf 128104447385737) (lf 128104447385737)) (lf 12416589985) (lf 12913153249393488019486)) (node (node (lf 117110136283283) (lf 3162383) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 138553498501216) (lf 12819226795) (lf 12819226795)) (lf 15638077637) (lf 15504007331)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 14966972615) (lf 1071986469458690218)) (node (node (lf 2886000675) (lf 11274616839) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 15101272279) (lf 140203773485231)))) (node (node (node (node (lf 1335443) (lf 141303419363565) (lf 1335443) (lf 1335443)) (node (lf 3557105701) (lf 16643981319) (lf 3557105701) (lf 3557105701)) (lf 12685058221) (lf 122610245001371)) (node (node (lf 1187857) (lf 140754602934462) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 9371954918371161194654)) (node (node (lf 14429659287) (lf 3244321) (lf 14429659287) (lf 14429659287)) (lf 16174686381) (lf 129206509461699) (lf 131407277777123)) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (lf 1515701) (lf 5839167571) (lf 8389500973))) (node (node (node (lf 319495) (lf 8892402629997261095088) (lf 319495) (lf 319495)) (node (lf 10846892702916925472774) (lf 14362001425) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 17114325179) (lf 12839492372788570325020)) (node (node (lf 5570224147) (lf 141304224686305) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 117661971955796) (lf 7315234853) (lf 7315234853)) (lf 954875284410613892) (lf 141302345490653)) (node (node (lf 88520954929301) (lf 3326257) (lf 88520954929301) (lf 88520954929301)) (lf 1466515) (lf 13758980293) (lf 136905372803303)) (node (node (lf 10805829787) (lf 12482723845) (lf 10805829787) (lf 10805829787)) (lf 12416524441) (lf 121510599237781) (lf 69826572574827))) (node (node (node (lf 368669) (lf 140754200232120) (lf 368669) (lf 368669)) (node (lf 2066251531580122365960) (lf 17046683665) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17248542909) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 3326211) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 139652339056726) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 9445746396616225063072)) (node (node (lf 7969822190145161560200) (lf 3162439) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447603) (lf 6375989323) (lf 486447590205374506)) (node (node (lf 10625756950164884652048) (lf 16643981317) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105016045559963) (lf 122610110881991) (lf 140203907735787))) (node (node (node (lf 647185) (lf 140754468700348) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 102265856147496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 855787295642878112) (lf 140202833862875)) (node (node (lf 117110136348821) (lf 3293455) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (lf 15638143113) (lf 7315677253)) (node (node (lf 1286173) (lf 3195229) (lf 1286173) (lf 1286173)) (lf 12819308695) (lf 1712209) (lf 1941613)) (node (node (lf 3615787041520735256611) (lf 12482723847) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860077) (lf 14564384921) (lf 9372026984762366017710)))) (node (node (node (node (lf 1089541) (lf 132507192074417) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 17046683655) (lf 99517145063587) (lf 99517145063587)) (lf 16980091037) (lf 120960977551514)) (node (node (lf 663569) (lf 141304359002353) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 138550545711156) (lf 129205167022243) (lf 129205167022243)) (lf 15235375299) (lf 1843297)) (node (node (lf 14429708439) (lf 3227941) (lf 14429708439) (lf 14429708439)) (lf 3959857203) (lf 1053955576194228418) (lf 131407277777063)) (node (node (lf 14832607389) (lf 1089543) (lf 14832607389) (lf 14832607389)) (lf 1515689) (lf 5839151123) (lf 132507057873069))) (node (node (node (lf 1368199) (lf 811091) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 15033171985) (lf 127004935774371) (lf 127004935774371)) (lf 17114325167) (lf 123709890977949)) (node (node (lf 10403094675) (lf 17249018097) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 128657088397396) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 141302345490641)) (node (node (lf 119307817394327) (lf 3277117) (lf 119307817394327) (lf 119307817394327)) (lf 31339638579237) (lf 14832771277) (lf 136904835915945)) (node (node (lf 10671579287) (lf 14362001413) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 990910679573102740) (lf 62129856897071))) (node (node (node (lf 1286289) (lf 2072701) (lf 1286289) (lf 1286289)) (node (lf 252227970163589128) (lf 102264782405656) (lf 252227970163589128) (lf 252227970163589128)) (lf 17248542897) (lf 1826911)) (node (node (lf 83417800140907063963435012) (lf 3227913) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 16107913328) (lf 4228243495) (lf 4228243495)) (lf 15637995717) (lf 811075)) (node (node (lf 87421711769747) (lf 3342663) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447589) (lf 7449862223) (lf 131407546245291)) (node (node (lf 10805813401) (lf 17046683653) (lf 10805813401) (lf 10805813401)) (lf 105015911276715) (lf 122060287959190) (lf 132507192058063))) (node (node (node (lf 647215) (lf 2089087) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (lf 1153025970560958624) (lf 123710025162911)) (node (node (lf 7822230220957885309060) (lf 3227925) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695672361) (lf 136355146301546) (lf 62125695672361) (lf 62125695672361)) (lf 1044953874094915720) (lf 7248560196)) (node (node (lf 2214830101) (lf 3277151) (lf 2214830101) (lf 2214830101)) (lf 12819161239) (lf 12396716465226540220432) (lf 62129722712109)) (node (node (lf 11476983971) (lf 14362001415) (lf 11476983971) (lf 11476983971)) (lf 11658617006051033448476) (lf 123709622493337) (lf 9372022478413690945710))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d763248b5c995310f444b4ca7876e078c0aa4ca58c121b52651c41b06d13286266872a993f17b42f04c9d8e721cb261cc1990a8e30e264dc31908f1326660989ba992f087c11d8278992b08f41c24c9389a61cd4648c7b31109323e195836a991b19ec645c4cb0bc532263ef872a990f0cb45b04c8584960e12614c781139d305e1d48856980f0ed442b4bef887a0e0a5f6c5f910b106ce0e681548003040461489d700020e4c1c889af136606cc5ef4be3810210b44a2c8f5131e251247cc22f0e29014e2bb86d280030004082810100a6277c21e8bf113660094011802106a20c741c18389073e08bc6034053804a008c010813500a623e44d9405380a6268c012802113360cac5f88397084e0e144438885184608bc33581d7122623244778be30102272c16b8245182d00060808c2913ae00041c88025004623e65e58351136e0c7460a8431073e0e244d7822f17d9000661489d7020226cc1958397070a00041c989af0367091463a4001820226cc4df8bf1087a277c21380531346008c01080011336221c09a81b311f2042c0eb8903132e244a2a9c5510aa52f8e1958be3084e0e241c1822f17dd320e1d58c1a97d30eac5f44c81861a11da638c32d080a0d9a629c3ab063211da47cc0270046197c35185b3137617a42ef48d98102236447c4c5191ea234c4bf866e985304046388c511852314a617c3f5079930a66178c13185130be1c58859185e26cc1c689af0e7e31d2617c38b10b226746078bad06560bcc617845706ce07e439e824e98a3040462889b30746305463dcbcb136d3146638810118f60e8c0918c5098f731ec46089c698ff109c6114c7b916a22a41d189db13be305433189b718fe31ec4d94c7f804a2e9a63ec8470edd31ee45489df18f32fc463bc427110d31d662f89ca98e326fc2fa8c7098e7210c2d84c71978e26fc2fa89bf0202009c01188c1116a271c4ed8c71117e274c45489df1736178432f84cf18c6272a638c9bb0c4e16ca637c78b10c531b61d1885898d70e7442c4c69882221ea633c17107d9319620d887698c71eec4414c618f9a220a62fc027004a2f5262ec7a51871316e21e8bf098b31eec62bc6db0e1d315636d871298a70e2c0918c5113660e345f389ae98a30cac5d68c0f187a10e442a874918a21cf44e54c51933a007c384824f002e07e41b3836b0832180407d4c4f8db61eec3884c1588623052626c2450e592dae1998b6a98971fc44494c49899e1caa623c24517bd311601180210269310e1798094988312e43874c3f8cce1abc2a9c553110530f61d78856987719cc2ef4c398f4e01c261bc67d112d30d63a188529867133c2f14c31896a16f2485c997121530be3a48bda985b221c2af888498570cb41f3490d93322432614c6011375309e3c58ba2984b0c7c1a84c238cc6221a610c5cf0aba220a60fc7c11105307620d839708f5306e18c847e983319d428c861c982f095c4d74c1586660e0a609c027004630462cb85b0981f0cac1ce838297df0e645f74c0d8d0a14643104c0b88162da2604c4b30b79301e12e89ae980b1cfc601c3b910a9300632f888297ff1f7444a4bfd8caa21ca5fdc8c110a52fe62f5885697ef197c4434bf5875e21525f9c43716592fc6195839707052fbe4d78bed804a008412e4beb8d1217925f1c9a31336221c442855f17c52fa618c848097cf1d2442a4be58c72186a5f1c7cf01012f8620e807097bf0cac1cc838497bb22d442b4bdb876621625ecc7bb11092f5e34385e497ab1b6c3814bd3866e0cd400e4bd1932a24925e7c3a310a92f36451887297970c7c5e4c02500460d425e3c3a310ad2f162678bb2978302045e088f0978712fc2e7855f0e1d2f06466890d02b52efe1d78bbd917e21525ddc4cf0e612ee64798bb7932a256a5dac397175d2ece2f485e097631f7441d4baf883612025d6c32b073a0e125d5c737117a214a5d4c41b10e92e9e18f83f506992e962a1807097471b6c3804ba1914e182c42b4b9f81de17025cec41700e12dee29c8b7a973717ac2ef4b9992c2265c4a54b8b8ae22e2a5cbc7f30ae202525cac29f0ee92e4e36e87790ea52e4611f873f0e612e3e3ea8774971b1b743c0875097170bdc04a4b89914a224a5c3c6ef00392e1636e8758970714ec16080709703111c44d4b7f8f6a2b9a5bec53b0c3d2dee29d887296f30f6c30d4b779146225a5bac28f07d12dce2d684b916e3128c2504b6f8dde21225b6c7e3113e224a591cb2300112dae22383e696d30ccc1f34b6787ce072430d4b6582e2186a5b1c4a90dfd1d7e3af888b10e92d86375884896bf232c0044b43801208645a14b5d8c8e01c25adc41516652d6619c833b00392d5e3b78775059a14ec0384b558fde1fb404a4b5391e22d4602e8b4f919a23925a6c7b50e212d2e46480d5118f231c0044b498de2146c3b94b478de21bcc00e4b4580122d0e02e88c71683265c4714b3f913a224a59bcb3711dd2cf619983e49677227444a4b3992c22cde4cb896a966b111c1f24b338f461e840384b318a322cbe3458618965b0cb420283e69657211c58c4b29899e1772593c4c5164b14542504b238102232c4cc88f0964323c40404b1f8932125c3b64b1d874a055258dc1170bc12c661228730962f087c1b54b1581ea170a589c173001601c2588c02b017e063c0b9808300e1) (ReplayFast.packedGroup 6 0x17d42804d938bea21626c8c0db06a1335e66b81409b171e6c3ff4d85814602846b7c117074205525dac6eb0ed92dce08b81548d6702940518bb48cb70504031805f0cba19cc32d4141810e020c0a086b30d350506031805f0282197433b865a8283020c04386b30d2a184451a8a3902820cd4423865f0c4627a44d4833716e6007269ac38b19f92dce2cb8b730b9d334e1958a2c8283212404180870d661a543098d8b19a6050267ec8a319f9050645186b31b1602940518d850282294469a88511add05063598d851146362c05280a31096183c0a08d6d0e960edc6b7c47f0902224421b88711add050645180a3014223240a08d8f874205326c6c01700321bd2669c8a310922d845c388c90192334c38b8cf699a7228c51a8a3900c601845d887ad10ea106c5168cd30c1e05060a08cfc99a7334c42a80db077628926c2c0a7014235d424e849909f935d605380a1010e27a403189a909b212dc27e4b8793d226a43768b868d671acc6ba4d8382aa28926bacd85146a28e46ba86231b06289405280a31a9e036c516839709020fbc20d886714a9362e51a8a391aea188c04380830d36360c5128d899a9e036c62d8a2c9b0f0294051838b19a1360e05180a11b053616043808300c6017c35b869b114619726c1c14f1b03032c6a74d7f87de219a6bec21706a935ee10b8bd49af312e427d4d77820235c26baca350cbe04046b9ca391ae3165c2e84d6f90e602140308d6f0542081410388489adf021c03187710ede184424f851c9adb029c05287d70f3620e2471ca491a6a249436e8d55149a238c3804d35924a292436e8d349ad7165c2d64d6583fa2122669c92514921b746698d358e86354c5264cd394923594669889d14aa1e0469a4cd3924a292436e8cd30e0135a63d9870e9acb181c5208a4914b2198c6b28a4d1acf1edc4414d658c0228d452c86071482198c05380a51a9e189c52a88b11076358e3d988829ac312e427e4d558dba354e3bc87009a070e9c1c248e38f02334c4588a549193340c5128d551a0628946a98a49124a340c5128d610196356452a8a350b2e1b744f289a5012e353c2d887011a12188c31484a90eee1e143bc805d149a238c69688c914b2255c33188830b9e1f243e284c29ac3356452a86dd014e02942f685ff0b6e28e452087010eee1de45268d2d14b2198c6afc8830f66357645c88389ab70fbc43d4d598dba355e3c087009aab18245204d538bee28e26a8c3b310a9353e2cb85ae9a9b1b7449287009a9722a452c4d4983a21aba6a3c05d0a0e25844714d458b2e21126a1c24b0e69350612587309a7f18f443b4d039a6a29243c0877914aa293445c8d029a7b147c3104d039a061ddc524878110ea295269dc89f10e9340e5248d350f02295420d8d029a5b227c4394d039a0629441f780cb124a28b41c883549a070fbc0918a49014e029402f89a91a5a34d43bb8779149a22c441e8d030e6e16dc07f80fb06b634e600b80191a6f1bd44244d35924a2924699c6dd0e0134c63e2870e9a5f1edc6954d2d9492341c52a4d2b8cc6220a694c43d14b134361ce8d0c9a4f102c5184d258f8a1c42691c3970901348631185c49a3f167446348d38a56017447488d312f218da68ec65f0c31346e20d8a2c9a2b22dc4394d118c4e218a492c9251452085c68a8d109a330cac1b64d178eee21ea68ac397145934464928a29042e28b41058a491a2229543c0886507de3432689c5990b362d12688c9251452085c516820b08363432687c0cb191d343619583669a170cbc198801c9a131b743c184ab0dfd334e05380a50eee1de46694d078f022192682c51f093e2122681c8b110e534064398a5499ff1b7467cc7790dfd24964928a4504160294050824516bf0e7c13948cb9332232a466c8cd09522d7a5a9cb5301012d0602e8b4112412ec605380a500c601843ee8bb10f5e20da492ca490dba249452687790f6a082c05280a10dfe1c44405822f03d20abc1398cf9073228b267cc25113ca269405280a1012e1c443878809101608bc242852904e60e2c67c88cd119623944a6800900ba12b419180d30b360d3c0c485ae99f30b4c4f28923046d24961058a490dba33e44568a590f8a02940508711045e1d1c13b48d1810223cc4688925046d149e3ac87530a4e141a67ec0a50146334267dc0d7069d304606d8c1099f3292436e820b014a02841cf8273045e1c443d987c514b233de21e889499eb09dc3d9822f0e2133ce31e8a3c9763029c052889f176133c63438a3c99df197c30d4ced91c60172675c65f0da5338e32f8ce299d310c423b4ce7886e11f2672c59719a9338e30c8a3c99c3128c27e4cdf94b2337633b8a3c918f23244634cdb884e0fbc23e4cd99472335e3398a3c99ab036c2d74cd3907a2932668c43d08fd333e06d834e999b1dec4314ccb81021f4447b8981132125864cb89609993125c29b84b697fb22e46638be10f4a2ff2663c87710ea195c62e4cc5873e091413d4be1883e2f82661c7e1198309243964cbf873e0e0265ec1e10ca61b42644c4d7191132ee2a380710ca61eba65cc4d50e5617943f087df023e025265bc543096d32d605180a7147229042f886d4996732bc3d387a516ba01c4658c41f10ed32be4398875083a2d72656c6210c321794061864902e513862ef84e10bc932ae0dc81c508f9)) (q (ReplayFast.packedGroup 6 0x29626e9c333071135866b085ce87c728f41f1873d11c61bac0a0884917a6146c31087591ba621b45e74d0b935227a468543e391c61bac51e814110922f4c375806100c6146c310875907c6374c5c787b09bf30f8c4244cb5935227a408e8b4686e728e41b98a510bea0dcc5288bc706e6294445a8cb49b8337ec5e9849b0c4136564548856996b0dcc52881411b2a1a7c4608cb49b2b28e41b98a510282017c031865d0bd617742f583a310ae22fc6dc8a591b2a2934479c4b918b229121b9ca3911e60dca656c5e916510dce52a8623195a296443383ef10c61ddc6e08a3d00be018c6fe865d06e629147068a2d1b6228c4199843107ce0f940b88849010a01844d489e91bf1383605280a3010a01844d489e906560e5c23b8369084e03bc44287b30f8a29245a38b5886e7188c43383ef10c60dcc52681411c1a28c46d88a2d06560e5c1b485b7165138363bb8a3d066610c41f3861502e21e046f28b87149220743b64dfd86e637a64618a4c9b8332b452c8a5506e6293405380a50146188c43188670eee0fbc41c87b3110a109c23e4da183021aaa6cfc0ef06d12d66424876d0ede146c1028b5891e728e41b98a4d028223cc2f285df1b4213545e988490e321c8c6cf4da1995a0dcc5268da109ce362a6d0c3731a0b22e452648f3947232b41b98a4d023a23cc25c8d051172291452c8de918ad34165c384d51c0523ce51c811d06e629344798b870e721cc41be884891e728e408e8a451a0a28f43218a3506e629343118da111e5341651e8cad14b2050404189a913d21f146828a489b43029c050883f1b7e33842d648f3947a28e46568a590c7a29045228373149a279404b870f0e2237046d086690cce221416f8081124a23cc3818995090a256c2604dc1947a050408e8083135227a4682cb471bf932b61b98a4d147a0504041808700c6383444f8d6d1bda225c4498a450f66370438784b90bca111c1bd8d051959383652a8373149a188c70687d71c232924707c78110c538360a08373149a382e456889299a710f444d437386e617a46694e098f162022703c76b07d938063dd87b7148a1bac5244df9840e2d1c15147598106017c4374373947a37e40a083731c021d64701849b0c4238166fd88488eb3050451e8a351bf20dcc5228e011002021404180870bca045c5128e0514921fe437187b510920c74199837b065628c4656889b145a141452c839101b61d645ec83c3069d381604189a913d237f2701cbd3109138064d489e91c02179408e8b471a99380636c8a4509721c3c3dd8dff9bb629625e9c9a913d22f4a6fdc08300be0ccc437c33702e50dce6fc8141014a028c26785e5023a2e1c6fd886f10920dec1b984769bf7050451e8df9099e179408e8b871002020c4d489e91bf637f642485e5023a0ccc19a8cad0a3600726fdc085010e21241be837b0e6a225c3fd4df98c4637de6378a549beb1f9c4494df386562122669c141135227a43118cd314aa177c08e8df3145a0cac6668df1149137ce2ef811d14aa26a44f48ccd1b6229245188b471bad378e1db847699a705042ef8df314b2188c0a08a3d0c8628d408b811d0bba289425c8de319a6133c5224cd38f761c3c41f85af1092036c6694de38db22e1c6f18a449be705046ed4df1968e21226f7c21706a137b644f87dd112537ae05380a113d2021c2808503096213626f4c0a7014a1ecc3e288390f3629226c5c0a7014a02140438d9f1b1620f26f3c0a50146109c6cc4d9d814e02943d988391b3a1e6c52287c51491379605380a50eee1e0441b87d51491378e3dd870e9bc3115c1b34b5996b20a826efc33110912ebe05280a3075e2eba6a6ca490ef235326eec8f301011ace1c886b31459376e4518ca89bb300640b88d3c9baf0ccc4244dd58fae226a6e9c51b16920f8c3104dd18f161bfa6e7c4b91b9b04042ea4dcb94a236e645480a5014610f46ccc3a308fd05060a08a551b72188c6cc80a5014610f41cb8dca9b7b02940518477111e12026cccdbd1b72188c0a08d99010e020c34a861314aa28b46d88a311afe2daa6e5cd7f08ed372608085d09b8f111c44a4dc58e8e28a26e1ca490fae20e26e0c7dd0fae29143718a489b7f1ce436d8a44828336640a080870106190c32686949b7b05046ddc639147936e66cc8141010e020c34d86390d3936de3fe876c9b670fbc23b4da38eee218a6cccd99149a33c46d98a5514b2197c31180a7014a028c04380831106221c43388630f66109c1f7877710721adc34c84770c260e5c51683f51b4536c61fa88669b3333c452c81410cbe36c46cc4db5886228c26d9c141010e020c321864d0d3136c62f480a7014227a44d484cf178a13ec08e84b1003a2e1c6d7c335109136b63da86e30e1d36ae3bb88749b5312e46b44cd78196335a6d3c0ef06d9357e08b8c9e99af128c2e1465b842e2e8a0a0c06300be050432d867d0d0e196232dc65b0cbe296466b8a4d1b421e6c05380a51abd36966b188389b472da45184da19492296444187b30f8a291439c8d9f814e029441d886d106d367605380a511621cdc41d4d9b8e8617d44294cd794b2335c031805f0cb2184432f8d671492296432f808500c2366c375884906660cd41508d630ee9366e52c865f1b33318c5224c41988213ea6cbc7770dfd2ee65dc80809b2b029c05084cf0e7a) (ReplayFast.packedGroup 6 0xb4116424f807e093a25bc02f096d08ae016822a844f00b41134229805a08a2112c02d0449399e0518e669d1300ac7444e278a6e389a664c02f19913b7610f822305453b6e1998e509db301240aa4ed78a32186276ac5190ee53b4e2c084fa9da3102c69f4ecf89ae1cd2766c1e109013b2e3cd88749d9315cc2b2883a9d8f20d42b3883c9d8b14ac4044ec38a321bac3f4876c808710c40214ec18a3215d275fc6691cad3af62f785dc9d7701240ab4ea78eca187a478c18d08f5239675487c9010223c44cc88e51d4e1e243c3805c9d73070c1f34eb7819a04ba61cc875187221da75ac79d0f3e01c2759c77710153ac659988749d5f0a5c1f24ead830e219a477c8ef01013aae2bb86ae9d5318b41fe88669d4f219443183fd07f618ac02e4ea58cd2221a751c0d707fa0d3a750c187069d3146628808091d701744c088ea9d3f20fc37f4e9d8ef6219274dc1bd08fd3a660f0847c9197232c00449539302254a74bc301169f01745a789329d2b1b6c3878845091e130263ecc7d07c93a4e02e84ad11ce253e4ca894e9d230fbc747c0cb069d25364cc894c9d1b102c43a4e8b8ef22afa73ec7491cf93a2605f818f01f93a1e0fd822a9d0b01240a64e83840207fc1f24e81809218340aa4e7f8c461aaa73ec60d10b139ee15e83e49cf31f9c44d49458b1a1b3a217c7bd0f7e02044a2842e9cef1f144414e758afe2cde59b80809ce70a7c1f24e71865a0f92735c7bb1cd539be26385dc9cd71b6c380880b0e22082c7354e6d8d0e226a735c2fb1cd308bc1394e67836e06340f24e5389462d562bb84fa968f202c10582fb04e5010e5aa8ab706660e7c0218ac31ca62d1c5608e658e8a21525a3c333073e30541c0822f048a2af40218ac3146a27f41208b47189e2b1a731c78b10c9394e1cf8e529cc31d246c94b4791522d1a6f8c74910b1010e0218ab716ab0e7c1998381045e091455e8c15023e27f451a8241012a2d545638df11cbb1b6c3884e598a2e12826f8c9fd073e0ccc1c08c15023a26f41228abd0f8a37c25aac9fd146a1a3c5aa4b47912a225c2b981c70129010e0218ac7073e0ccc1c08245157a09041178c15168e06fc0e38b6b1816225c1f78ac5115a21943c58ac0968f27f451a8095168e2d5644d87b316aa1c443718abe968f1a2c55c4043937a28d44fe8333073e30541c08241047a39743d98245157a1eec56087c5157e0c6472c8a8f0b92212c0808747168e298472f8abb0c1e0e440214e5f9186164c41d40438cc6175425c8e5f039a04cc35780430aee140272fca35137a11fc23b88b907de10242038ac510ca01c43bb858f106d2d1e3a38333073e30541c08241047a0c6472c810f00922d1c13e87ab052e08aa72cc405165a11dc1f280c3037e063414b8b47012a3964038879d0ed939761cf83330702091455e8333070208bc3888e5b8db2212272cc50d0a2e01c400e840902ca0f9a3d5c3ed07ca06445ab47a98f5201bc3d54e5786020204477893092af265c4ab4e558e021c1c36f84ac9ca722fc46088a915822aec5638d2b18461eec2138abd1ca309141c04df19be22afa727c24b07113936036806b0f59392e32188771c93186c30c82cd03222dec0384da18c5a36844334d418dde3502723c6570caa01c2722c6510ca601c2721c54f0b9d39062338457070138fe3bd88089c7b0dac1b3819b01f538ee21d81130705310e01f8c429c731f9422488949c6f00ac01785c29c6b281404a4e338bd61702718ca19012938be0e285e49c5b1a44715c44f112d38a636d86dd15e523be4cb88ee9c4f125c28f4e258c022b82711c02b03363172710c02b005e17126ffc7e7170137b63ee8e0a9b8329146c7c95b14aa188c4318b598f16293439c8de49317265c4c5495b9b1e05041f18a3d0c7a29041b98643146a165c2e480a70142188c2d6895b0946183c27d84b90b9e198c6ff495b948a0dcc51e8643146a165c31e8a410c4616b425485af12b6198c5ac8a5892b7048c4f280970b9e174435486ab0a9e06940bf84c312b6265448b81d496b328f40a0808500c226a44f48ded149a353437587e7112621b45ac4d8f86e628f43218a350b2e17241f1863d148205044f280970c461b6c6e0860f0246363c2d7870f17861c4c2e985cf05c202ac3328e1d8102042447a898f1211363e25c8a3d0c860f8c1b985c90c7a188c0a08a411b82183c51a85970146028470e8a590cc6174408085af0196363a70ec6db0e12029c0508d351c3a16b425184fd0e960edc67e4e1d914635b449287010eee34ec1f7841b081628b45188dfb863e0d326e0ca351bf6296436d87090b2e172405380a10106017c4f480870b5a128c70c84fb0e26174c26c822f0202006424d86211b8205cc706c447071137ee2cb86630b9e38646c5c4a30b590f8e6dc83e291631e3c38043e387c629144588a4d14b21eec51e8dfb0c7a29046958372916337ec4588d8b1ada238a6c5cdfb11620f8c3a18d8a9bf738343008dfb149a38341f18e1d06e5387e45288529c3b172470ac7431bd537ee1f18a45028238543dd8d4b1bf5386e11787129c2b0f8c5228a551c2a1b6c3c58e1b1c32128c37f4e1b87c6315c5224e19814e02846bc4e178db6374270ac6011c19384e19583689c1b050405380a300be018c32e88c10c0e1b526fecdb914b137ee3d987bb1126))) (q (q (ReplayFast.packedGroup 6 0xfcc4768cec99af1c0c66b83509f5717b47d4c1170bbd3e9e0ea86b09f4b08cc1188b229f470744477894a9f43073423e4f9f995a2f146248573038e1a627cec11707053e6e1f8821306993e66130825f03d208e27cbcabf1ace2b027cac3bb10b93e4e37188449f132bf452689d51ee53e0e17e88109e9f1a4c1df8f4f1f063e245714f918e022c843c18b509f132a4c7a5831f1f122b944e18a031476271453e8a3d15c2085c1c78f7315ba1c041a68f8f910e220c3e487830f0a0fcc7c6c42b08522d4a7c5c84707053e2636e89c5147a3e1e7b98adc9f0b27645288f7315fd3e0e42583a31c4a215a5a7cb4f06053e0639b88549eff04041c14f7d8c0a305a7bdc73d10a53de601c8429110615747bbcbb909853dd604f809b0d5d3dce7b486570caa3dae5998be110e93d3e7a78427087a3daa71aca3d1c693dc64e18a03147629f45708217071e3d627b7c60d182d3db618f88449ed73d2c7adc88715c93d3e7a78aa715263d6c55c4f6990e621dc20f8b329ecf10a470e4f65866a093a7b1c1d51ec3235c48c4f5f898600244af4f5b95b229f45648f5b07160e345328f5d8c1a215a7adc597042e28ec50189c31eb30c7c42283511bf61b7c37080dd01aa0fc44638ced1eaf18947aac4ab0b593d3e44b8aa715ca3d2c7a7838b07422a4c18f8a7d157229947a9c0db1bdd3d3e7a78ae09ea3244c0ea4f4f954e3d3c53e838f15253d3e5498a7d17960c7c44384290856085c1a683ef07e60fc423d8479039a0bec12c8261006e026455c8ad91e9b1aac61f862516a53d2e5728ad90cc62b227a4c2910ee13d1e347869100293d162b2856f0a013d0e14f87aa9e83275c5768a17149e2c1453786ab0d52074c0e88f3f8af615e45a94f3d81ee10641b44f3b810e020c34c4f39837a079279bc2490e693cd614f8eb50edd3cce75a876c9e6312c42e24f2f812615ac796c77514020a82795c7390e553ca62b7856b09413c9e020803d0bc13c962b784d89a4b1b8c6924f1b9e363c8e3c08b029e432c0c5848afb1e3f1ed43a84f1d838605ca78dcf1516053c6671487810dfd3c5e4cb8f158dba1bfa789c78b0f022bf2788c5730ffa3c3e047869a9e1b00b4015836a8d2f1bcc19788488d271a5c04886929e170234044869a9e132074411876c9e0f1bc44244f05838e0482781c4b509f53c0625884fa9dff1bb43954b7f96fe2ba277ec36906de0cbc1134efb8b8216f407b8e271df305cc30f4eef8f163bba77bc6f10de6007277aceef154d3bce2e1819d0b7928660a0864114313bc608e83829ddf21941fa8a929ddb0c6c16382bb0edd3bae24b84b31971285600b833114293ba639684e70e693b9e01e803f070d3b9630f8cb91dc701b40b94e87808200fc39a4cb98eda28043d8422583f60892605c217174d28864d88a290b86287425186d90dfd28762e185c10a8628663088645140201c250ac0ef14230dac1b482c9044d28363008a098e7a2162502c51b094128063b682c10ee9089615e822493fb08545d149f98dda32e200ec9d5003927c64e089f093db26f44f649e993ba27a24f3c9c913cd26764ec899c933327844cc499793a2265a4cac9b51329263e4d6898e930b27344c24981936226024bbc9b912ed25ce4e2897293eb10c46054095935202524b8c9a912e1259e4d38966807700a401d4031933e00c24a4c01f129126860168e86809700a4025404581320112023c099008d01160198044808f00cc02340959342025200ac0150129004e00980948023004404a401d942a00724f8ca01003927b64fe801c93d3287400e49e7941200724ceca1900392666510801c932f284400e499593ea00724c7c9ed00392616506801c930327c400e497793f200724b9ca05003925c64f4801c92cf279c00e408b81160072044c08900390106020801c807f00fc00e403b80760072018c031003925264ce801c811b023400e403d807a007202ec94900b900264a48008926f252449b48e192922382040c981010123564c088d492c726044b348e9931e23a246bc98f11ad25764c7895c92a3263c4a848cf932a233a48fc995123d241e4ca890691ff265447f48df932a237a4a1c999130924e64cc8976925726644b14929933224aa48ec999123923f64cc88fc91db265c4764921932e250a481c997125123de4cb892091eb265c48145a192e61682476c9710b410ca649c8328810323dc04048e991ea020202ec8ed00b9239e473805c91af23a402e400991ae002246ac8d50011233e4678008972b1bcc5ca442f8f7610ba65cc015197130e60518c389a73031c69c4cb3917232ca70ac6011c29393e19a8e4e9d030ef47404e3b874238ea661c6ef198532f645d8cbc972f01045cb4303813a0c0a5c7c6eb171d0c1604e830483ab026c0ea41d78136075a070c02301c1038e01180e286030274180421b804a086a085c0350215042601a8108846f00dc11b4239806e08e2260c0390981130e01c84c2895b009c256457d813e15f25c8c6ef1721011601080448aff027c2bf40478042011a06fc02301bd3a1e15e8e869dc322d47464edf875e31c25d7c8b5175d35b644f8d6c996f00bc65b44d9808213622cac0a70b2903e601580f881f700ac07d40fd805603f218dc0a50635012e01d804a83cb028c0f24b8b80822e2a090c03d024103fe01580fe845b) (ReplayFast.packedGroup 6 0x3fc4422847903e60bec02282569fe3165c56a883f1f363e1409189db14a6286c18f9021084e10ac21483c31e9a199c1d08117200e0e1c11781f683173dc40c588ec9eb3037406a8ced11ce231c46f8231008a09726c5c6231b15062e18f818b15163d645868ff1071a29cc7dd902d205f165c56b4ff195163d645868ff115ae165c18f902d94b227847fc8caf16662c0c811c6dd10893fc618f8fbb1ea629ca7acca57143e277c1c790049b3b0cd419b8998831736747ac8ff1150e062c8118886a057045c812502387223e3e52d83c98cbe198c8088a7a831710a42158a29136227bc4d78a27063e3fe47c78cb3195e2a143bb8b3315061b744228cff0e022e4c40488830b4a16a41a3821907921a940c58f3e9fe33d641c58d9d071e0e347f88a6f2046221a814cffb049617943428feaa04f12e462b50258bee133c2f050238cbe198c80fd01115a53fee12584d71fd53fc62138ff1110629444ec8ff9196632bc5828b330f6e2bfa7f8ca5113b2197c7248ffb195d3d667ac8217203d3d367f881d51e99408618f835101b603547cd8f851792221444386690cce403c80388ef1642236c489893119da24347e581d502b61ac41e9857b03de01141818256a03f0c7c5e4901b200a4076019803704b9406e04c809d04c1406642286dd0dc21b6c11c87d105fe096280bc6dd15fd40562cd810b025d404e5379011822e17dc2ef500f85ae0b8412c500985ba2d4a245c48b10893d6618f8a27145226bc4d889ef20120d447ac883f0b521c143bb8caea01327bc4d78a27043208447c790089fef08447c2831f200240341a58ff6a01b16bc2d98fbd095633b2805c8ef164233b47e584ab0b6540267c28883110a19a43338429200f23bc6ee8b2119da3f2c2529001119d401618f82171f8e3d62800c59b01aa16ba252c599094a16b27fbc3cd17820f2a7f8c913122a23bc7e58fd58aa61aa26cecd9d1faa0e347f88f6f14493fc67ea838d042e3fdc7f84fff8e163ff62488f789fe321d4439841d1fe13fee4388b5d058e11e27fbc7771ff21c046f38b331ffe38a27f8cb5d1bcf3dbc4d64d9d9faa0efc6f382172002197c3318ffd1fe20f8c6ce8a4d1c02186c3ac88489fe30c7c1df8ffb1fe227047dd8d9113593fc67fc8cb31b222ccc5ae86470f663fdc3db8acf0c8e2d745998ff114d53ff643983e31ff940068008ffb9ff621da800d001110e109c3118871074611ec801c1cd0d55400643a8ffb87de37ea7fbc06714da3fc45684de79106198c7fd8885084e379c7fb8ffc9fff1cf45e74ff7863e37ec1a883ef01b621dc1d18479058e3fdc5ae4ffd90ea21cc20e8b5d1f8227027fdc2171fa93fe63248cb09fef27047dd89ac9feb18347bd4ff39016202417e8f3e9fab3e3c7ea4ff18bf2177c2ee8115022205cc31085690936147c7938b331fdf1bcc14a876e9fab28a44d88fef0cbe39245ae864717c221d41638fd49fdf220c7c7c9b1145232cc54287b71ed62a0a7c2c31f07e603741a74f7191da3dc47c28f8f161d3fb60de847c9fd70054008803e9f1f3e3c7e6cfcd15893f9e095825e9f9b198c56a86670cd2197c5448b0b071e3f244ed8a5314360c7c7ed83f31fce3ed47e64fe795aa294c50d8885085223644af8e951f9b32b457c4f8f958a3e3c5444fb3845e09627c7cb0b071e220c3d98fc913b6294c50d831f077e085c7ed83511f1e0fcc0658b011f662be43758849066a0cdc4f4851b0eda28043ba877705421c1c12684a30e5a1cd427385c29f0b3e147e64fd98f1a15ec4044fb5842e1b6c32d87cf1f693e4636e87cb1f213e163218e211fb23f9c1c78a511f0a32cc5828fe9842e35527f3cfd90c863f9643b8fe387de3f6a7f0c7771fbf128c3834fdd842e1c1a7edc2171bf53f66321887710e638841df8a291f9f392420f8be116f6151430f8fcf0b893dc64768f71158a3f5e1d1860110ad234e4ed8a530d56234c3574f71877e3dc452c8e4b158d3dc67b88fcd9f9a29e25e0c2dd17813f564428427074611e2724c8771c9221ca7e9cd33157d3f364de8a35042e32cc5608d55157e3dae7b486470c923daa7b8c31f077e190c43b8e4b1ee23f327e8c56b1c4d3f3651c8de71845392e321887710e60b347108e4b1f9a066c0388b7b0c3e3f3e05f8f1c9f9b190c7e1c6010b813dc61f785eb1c66215c065838b069d23b654988ed15b13d3e57387bb15d523b64768f4f1ee23f0a7e5c6290c4a2d427e4c38f1f370c7c7cd4f7194fa2ae41c7884b063e085c7b88fc786a23f1641f85a90e053f0e5708fc1874617d442b4fbf8bc2177c26a84d10d32023c1274fbd8b32166c4634fbb8bf2305a7dcc0db14b53e1e39b8bce91db2a4c4768f869f6f085c36d865b18c23ed63818b210a622d427d9c2170db6196c3dd87030a623dd47d8c79900ba26227c3c9c5147a3e1c57148ed94fa3d3c4768ae29f1f085c36e838f0e023e3c6fd4faf995a2b6a7d6ca4314162d4a476c8ed042e355436e831f108a1c0c2448faf06a202c47d64faf87162fe44ec8a5117fa2c127d6c2170dba1c0c01387010f0a1e0c3bb874d063e0efc66b8dfb0bd617b41f783f313b2294450b8a4f160a21f447386571c8e233c18b81e704520b3c152808f0872079423e48ed863e168c2e4838f138628ec36e8217108a1c04381834d06a202c43c187850912)) (q (ReplayFast.packedGroup 6 0x221480c90af8f9e32b454b509d8cce19a451589f313664272856cb5121570fdc854c79710c9429e1fb8866a14b28b4008801500262652851c743179d427e54a862710ce218c47683f707f2427c6118885110e2a4433490a29fcf189c59088ef0102411c5a889311322000c00387910f0e14b429883030fa21ac42d98fa51fcd428e3d98a2b13e626cc63787950f022a6c5a88a9916421f3c54b86eb2081428647688ef1ec6244c2968fa6a13f28ac4f989b308564276214901996421e545a84fbf822e0e1c1c18335066e3efc7734fc38c4e2ae27a8cf7511da1aac477817f1ea12fe655e87bb158106ae80c8bf915162b1c7e1838f071a427458640b3835602cc0ad509d9efa29ca7e1cbf90316302c5454fbb81963f0a5fcd01903162fe47dd8a7ea12736c443285331f3640c40be83cc9f772aec7dd838f071a2bb47ebcf7d14cd3eee55d8fbb1fae2bb2818c63311ae25e27ddc3f5147e271c18f8db110ca3a84299863312f63f2402e4bf9a032062c7dd903114f2424c5fc8886a137181442b5099802626025fcc38b0cc629ec84b8bf9150d425e1c89095a0ce296a849c8870cce19a475489ef135e289c804c3f51b6221943159008a0df137c2ee5009863e37ec1e58885056e4022818d06f18160e3c1c69031110d4246009899ca063198c8189085a10a29ba840c57f0d5d41be8379091071a4202848c9fb146626ec754888720cb199c3348db10c563e6c5a8906516414206611908114c141be51989bb15860e3c18f83f51b623aa41e688870c5619a48374fbba032062c7dd8a7921223f5c5435091988a0e44214842b14f241b61fa8db110ca18ac8364c9f8bda327a836cea914b6419c4f789af144e41b2847c55d210f17542e780b70211419e32f86631f5629ea622c9ef135e289c214842b063e0fd48338db11d5221946fd834f0c560adc0668c4511ae33b44418911120623940ad83d104220a22833c9ef135e289c1fa8db11d5221946fd862b056e3d8a7ddd0190316421c7eb8c0b071a29847dd9067156d420e055859f0ba13d8e5a88f631641419e3318a331376420c833508d862e20f2845c7c515ed422641a872d0ede0b9c18b824b0541421e0c5901918160e3c561838d20d5327e08b8383193e0e1c19a83370b7a125401f506b94de42145278a1713ae419e214842b07ea36848338db110ca18ac83550858cbe198c7d58ad2a0632f1c2f5860514c53d8e33388ed0aa618ac7b186ae8e9f1d3c1444eb7804600840008130988b10a4215831f0cce198c35188e916423114488890916a20ab41e8815b20623ada841c9fb1efa27aa840cfbb156d41fe5308ff1156d41f608b8152a0e310a42159070a0f700e401a85d4a0f337ec7cd9077841a2d1283acf9b16a141ce2cf80b30ba141c67cd8b511642199c833506f863e3e6c1a788d7015a24440ad506da0ce41ae3cb8b50a0d3000c00385a0a0cf2454590855303aa1aba80cc18b20323f545785063834e1aaa80cc18b20323f548318887063e0fd40d783cca0c7418c832c885063e0fd416e83caa0c7281c4e38a3f07ea30b44778db110ca18bc31890618f2e33b282fca7f07ea2bb482ec38f1fb5416e18f8f85069e03540ad5019831640647ea8a7f20b60e347b78a6690b71d0c42d505b981629fa610c66b184141662ae85cea0af19ac6305055842240ca80cd0191faa29fa80cc42908563f5450389c7147e2bb41c7831f07ea36c44328fc91bf63e141a78533041a03542d38ced11ce233c422890b12061ba40ad828907a13f563138db091db199c7ea44a591de1294590418b877e23b40c58aa1136a28b454f9019151e3f3e32188731f9e21da829cf3f0d5141463758734a09f1b7454c504d95361eec54b504b95321edc54d50458f6e221280cd0191529034e4778b211f9640cc2d785ad095612a467680d3119540668259019153d410639c8c48a033221451689b520321f2c7b58a98a033221c33490448807308c54888870cd2197c442855f145627cc4d9900f0806404452e900f0cd2157c80a90410b5e18a480c44039f8a23bc5908081127a23344938327015a034c20183cca0972a7c2158429208941261078215208f23bc5908fcb208e40cc2d7504781b2033c252cced094a232a822ca2d136a28ac4f98caf19663dac3bb8a9b15321b743db8cff1a121d446b384a90aae141c4958b20a0332c84040900b119a249c4c8832720313a56214842b145627cc4d9865f0cce198c4408b2111b22a444af90410b5e23343518327025e3a540808a972087133c2f250419bba241c590890d107e210c2cd8701021604bc0e9900b02b60ab41e848cda07e21143818325119940fe37086df1195100e81f8402a02b199c33188ef164202046ee893d124e241c81f84031f9606040c290150b5d40fe15882b904b21c045d1903d8dc208e27b8c6631ae1062e476818b15de3dc453f503b8f8a2ba281ccd4f206f14bc2d84f719482272410b8caf1ed61ddc6998ae884af2bac3db8ae883173dc40c58a89161e095c6128a70a06b3f2c66a90338b32166c46550318166042a816c2fb08fd309610b838d01b630927b3c1ff05413d762158f6684af2a2412b838f16160e2c7ae4ff18bf23ea212bca89042e37ec4ed8a531f36286c0918217204210a42158f851e9a199c47788db200e0e84213831f07de) (ReplayFast.packedGroup 6 0x12447bb42ab94fe0e3c55d831f1ea6062c56c8a7f071e2aec51f89c7140e0c7c8568fc90556085c1a880d50b4e16ac42287070dc21b7c2998b44922b0c7c1a783cd079603540d78bc08cdf175c80f852b16a10aae533865f14fe2aec51f89c7140e0c7c8568fc9200222e457582ab110a30b43e1866f0cda4044565466f894a2c84474890d12fe056c33783d30b2e07d442242ab94ce29044e48a3f138e281c2138881074205e4335855b1596045c85a838711f22b9a0bcc42908563d742528ddd11d2001c5db897f0cde165c2e988450dce130a02ac18b00aa05e453e82ab184a2ae2155c2ab15710f2644384290856220c3e088e912320c7c7a08f5107e60d3a155c887055618a431289c3140628ec84f8ae085572b847ba891482f319a433389c3140628ec53e8ae315722b846128fc9215a408421485d711d23f2c48c88b903aa2b7c79f86b080ab0c7c0c5805502f2221c441842b08520aac5448a27135e27bc5438a7911722a143e08b21121a3f2c1e4839120b50f2644187bb1502289c44389b11452109c52d83a1216a29ec2cb88830f76221c21583c91089416e1f8831f1bf6416c15483d08557221c214842b11060aac1c68c25158a26ec51989fb15863f2445c8ac10f8233ec5908ffd96a214cc2978fdc8557221c214842b11060c7c1558ac5137628cc4fd8ac3071e22e456087c111d224647e48f411e9b0fcc7504f4183aa3cfc35742ab9106221c214842b063e18a41558b0b13ae285c5278a6f11722c143e087bb16422bdc7e58f4107e2084c569859706a603547ae85d087933ff42e742ab910e10a4215842711060e3c7e48bcb1eea3d344cf89e5143641ec4f589ff11720e8450990b50f76282a0bcc623063e197c334866702f2289c4d789ef150e29e430d81590792296c1c880db069e0fc47e585d7110a0f4c1e682ab05ba3f2c59041798d42199c334865f0c460c7c0bc838d184a2b144dd8a3313f62b0c7e4861b02b233ec45c8ac1203e22141e987b70f862c844948b51051214bc10681f50e05407e44085d7101214cc5a841798cc6197c85986630cbe407c0bc8a2320a7404451b4f4194a2276421383a1216905e633186670cbe188c1c78fc917963f2c0bc902113d640444ff4179884e175c4cf89eb13fe0e8408b86190706179419a833709360102095c28907a5015618f818b00aa04ac443842b085205e45448a27135e27bc5438a790722036c45c8a851f0a0d3c35483f11e7d05e6443842908560e340bc8ac5137628cc4fd8ac31f9222e45608cfb20a505e61c68887085210ac0bc8b0b11723e6c0918f409fef08341a84179a16223b40bc412b863e19a4333812b1512289c4d789ef150e29e41c880db0b663e141a7835107e222e45428f8f1fee22127c7c6670cd210a444085d711de3cfc5a889310a620c04407412b8cce19a418f838d184a2b144dd8a3313f62b0c7e488b9158233ec7c788850f6e1f0c5908f3f121a24a43588def071a0c7c066812b02b60f341e9834b1f2f0a240f7825c9f1f27ec51986670cd210a444088ef1f1d33ee18f83f319f53e3e51989bb1fb233b20bcc0db071a0c7c7e48bcb06a208348238035006604c202ac18b00aa2a245138a29136227bc7c78887110610ac21487b311722a146b387c10f762a0c4778179150101560c58055110e220c21584290f6642dc5628a35137a28cc4fd88b915823e5c3e087bb11de05e455e50b79eea220c3d98887085210ac48a8b0b13b2294450b88b9160a359c3e087bb15fe23bc57b817992261bac0bc50b5822e0e0c1c38e4f066e0934773902909aa2faa0bcc31f0d5607540bb83f302f22ccc1e8827f0edd2456443842908560e3c7e490ad17963d3435586a91436075445c8915142615ec5a840558cbe198c02a90b394c242be8088ab680ab062c02a90b1215d015602a90b1813e026c358501fa03e29ba857d0af14de27ac81050af8cc6427456989ff20430e3c10b902080ab015433190ad14de427456950ad871e3e1284ec65f2021404e45c89d480ab198c84e805500b6404c56989ff213f0e3c83850138cbe3f24809509d8852198c3338669213a2b544df89ff117223bc84f8ad09f4f3cfc7d3509da13a009c01185b2a13b10a43338669213a0e844f58f8311de427e79f89131f4d427644084270cbe427401c899f006e27ac08b83830bca0cd419b8ee709aa1c54505509d8852199c334865f11de244c0ea86b11e7e40447c1ca71117229b20c5c1ab03162a4a5c7c7c31f05175e215842916410f3e3cb89fc831706ac0c583bf1542427c5478a2b13e626cc54a83cf110e368421584292032188c315909d1542220c3d98887084e2a5442f854b187e31842ae87c90f82073454b8a9915361bac5c783ef10ca1ddc3b782bf084a066c0c8861b0bae1a6c04781c71c9e0a822ebc6eb145a26d434490a5049a1cd42eb8a1c971f1bac51689b508fa0c4418b90a5215a2a442ea81011c9e0a843b78b8f1d6a146c0b1808901da0682856c689023e186430d8e4f0a3605b40445019910e10a4215886710c61aa447683f70a5a2d4a1e7ca2b13e626cc32f86690cce198c54890190c5618b48568885215e2c844868b5107ee219415683cb079e0c9c0ad50ad945627cc4d98429213b42b459050198cc62a4433386690cbe28ac4f989b310ce218c1fb83f9213a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b62068c05503160efc06888871106109c3d982dd1616276452888b9160a359c3dd8aff15ee244c53783a115c228763758643216a23d44248337066a416c7434913877e220c0c588b9160a1eec57b8d6715fe29444ec87b30246234c57088f58dd6190c4248619066e0cd428d8e8691a71bac469869310920cdc19a8bcb1d0d234e375864310920cdc19a8e870a361dd4500861f05423f341268ee914390b7606880550b46062c16e8a89118a288453883a111ea3eac4698ad491eb29c454489dd110e109c7df8a7114aa277444187b3110e109c2d188d315aa045c64f90b5070619143088af9108e3ccc3e28b0091a70e3c5298a1b110e10a421588831f923d0446981d5122623d484788ee94430b740c588c501a201545108ae315120e3c67d8fc913b6294c50d8887085210ac4418f91071e33ec52a89db13ba294c50d87b308563d743758849066e0cd4743851b0c3219147994a2185ba2b8c16e8a89071e33ec7e4812301a2276c5298a1b110e10a4215888300aa28847c8cfb715f128864ed8a5314361ecc5108f5d96023cc63e48f5c944327743758a1910920cdc19a89e90a363cc47e6861e85bb034444187b3110e109c02a818b077e0b7445c8a851ace1eec5418a810dd6288452d83a11f2226c48388fbf9f7e1a4a838c6eb136228a432190b510920cdc19a898120b73cbc28d869b1f5f070c30f4a21831622e45428d671506220c3dd8a810dd61ecc1df812314423e4653e86430c32186c424851b018e3e0e19a898094431bac510869310920cdc19a898117973cbc26a8699038e2eca510c6eb0c86212419b83351302146c3b6861f0eea28043bb8fcd054228841e4c24d1dd10b7602a80d1110e109c0c5838f07923e447c18bcb1f923ebc34982dd133e27ac1d08fbf8bda3efa7d7c38f1f922f2c44384270c86388416e89eb1f5e0e8464f4f83831603441e48f911f06416a80fc1d511d224627d3cf1d066a187c42486f31c4d3e0e4438fa7071e10a42158bcb1e823dd48388f8311d224640ea8ffd8d5e14ac3554f839106152c2ae8c3f03aa244c47a90871f061a248564f919ffa3e9c82d88871eea0e3c67d8bcb1f9210a42158883203e1a2434290ad1f2142ce29786a8a15b1ecc63087c91172293457e8af50dd6212419b8335003a135400a909f849a1cd280fc38f110e220c18f8f83203e3dd41c78cfb17963f24214842b1f213ff61c78cfb17963f2444188870f823ff484ac033006e408610b825c8793034402a818b0792408482d838f212a2f2c7e482dd9eea0b7284ac9eb1f563eba810c18b2042416a83dc2470701416e45c8adea0430e3c67d8bcb1f92220c44387c10f763ff47d78cad14153ff67ba842908563cfc2eb8ffd0d510f261c78883110e0c7c1df86430c360f240918fc9179633ec47e8fcd0b8a40843e0905b0bd23eba82dc4a31eea10a42158f3f0bae1aa45a885331fb940867d388871eea0e3c67d8bcb1f9210a42158883063e17a47c18f91203f157461f85d5024a37ba7c8c0811322085c7da8f910fa13f360c780bf01f13e0e45c8ad087933dd41c783c91f5e3e0c5e58fc905b93ebe83d89fe85bb220c3e08887085210ac16e4f83871e0c7c1df8f831ea3180c47e4f41910e10a4215831f07e63d347a8834e87930e3c44384290856220c18f83bf0b9240843e08bcb1f9223f42f68f7513d60b761e488e91e9a24647a040d180aa03445438b0b0cbe2b843318ad305ba421231bcbe110f50b761c6831f077e18da068c0550b463f3406883910cc6197c02a831f077e0b7453e8a7b0c6f17a447e42dd81a2197c02a818b1f9218dc44282dd1e9622e456f87bb1f5d0b761c8865f063e0efc32188fd0c3605641e983cd07de21ec16e809b013204d41a5901a85bb0b7432f86430c32186c71086630cce19a42f489ff14722c8445c892915a21edc56782890a362ccc0f3816713e13e9e45c8a128c6f3f241c88cfb1796198c33386690b46062c44086371f4e280c2eb88b916a23f6456f4fa7872233ec5e5865f063e0efc7d388fc8c6f0e4404d8051013242c409a81330c6e03344ba88f502153e9e3218e211102198c33385e913fe28e42eb88b916a22b44290857b17c2345c40448fd8c8638842de85c10c361864065818f017e05cc24b8537069e024404183ef0a3e2ccc43d40d18cc6197c02a905b01a2197c0c5909f0cc6197c84a88fd14462f067d58a3691fb198c32f8fa7071e3d345e58fc90cbe188c30d81590d42198c33386690b460c7c80f888507a60b7459088fd125222e45e087b70512000c10680e106a1407e32f901f20413d3618f8f4c81a3197c0c580d1213f3d2c7d58a6481a3198c32f80d120b729c47d58ad481a342c432f86430c3618640ac86630cbe034453d8fab14b50346331865f01a23e9e4f58fab13fd03461c78bcb1f92198c33386690cbe0c7c0688885079a0f4c1f982dd11d224647d3902191722f027aec2171f21034633186670cd2197c21488810bae23a448c89290a0a388418f88b917823e9c1f98dfb069e0f4410680cb01a20a242e288cb0e9a14dc71386e9010e1d445f08d1697833e0c155cfab15a1015618f818b00aa2bbc53f8aed15760e3c15588871106109c215842911722bac3e087bb1ea62b9c52089c9063e299c1d08bc1216a2b625e0ca3f140e2b2c2cb85cf108a) (ReplayFast.packedGroup 6 0x4a651589f31366368480c862b02521f348558f8c825326cc51589f31b42406431587b30852200454b87390c6e30fc3e4855d08062a643758c490e5a2a4411785d5025209741578b4e8c6f10a421588d91f1a264c1fb87d10f122192201c7b3187e1f242ae8a990dd631243968a91045e1754094825e81a3244c0c58a9f116a0342084c65f145a26d421388810742045c85a85e5070e2a5c25c88f881a3244c54e8a95153e03445478a751542062c201838b072622e452e8a9b11a6297451589f3145a26d44438883084e10ac21487bb0f822a5c6ee8a93216a241c5488d71210e04240028f788807244c54a8a9f01a22a3c550818b0806297474a88b9153618dc469c65f0cc6234a31bca5d074210a42158427145627cc51689b3136a29d444187bb0f822a4c54b85d71bba42d44838bd1152218dc2cb90871f9616b42428f789d2b221c611865f11a74044548440392262a5454f80d1151e2a840c58a9f14ea22e454d88d308063f644428faf0cce28ac4f985d7085219a44d9904716a2083c06c90151d29100e3338669145627cc4d988810f8641242014a1d8dce08c438848d394ea28ac4f989b3110e220c21584290f761f045908ddd17a218dc8238fcb041e1b8435488030e0118de17f878f042a096481e870081a3244c0c588b915362a5455083bf0c6e29740688a5d154228b44da83bf110e220c6b384270f661eec54c83a1152e287454946379226062c53a88b91536168c51589f313662a5455081230c6e41fc32f866315262a4432188d2a0ff23b444388830d521aac2eb857b1006074c4a6907f16a118de4898a951542188c31b865f0cc62a4c54888d38c3617a47e6874e8c6f244c0c588b915362a8451689b5077e220c6b387b30f762a6454b88d30c6e2a4a83fc2151ca903463318a9301a22a42833c61b1f9a1712489c18b00aa2a2c48983f5200a2c3445f8e631611419631185c0a00b0e3c605491380aa062c58788b500aa2a2c52b8a1f13be2bc4586838f122640145634fa78d5206a43584f838af614c4404491380aa2a2c586838f161e0c7c10b83510196244c5724f6181961712772c5e90b79277636d8afa9227190c489474f8c86170202ac18b00aa22fc4ee41f583ea1d3a4eec0550316031445a8aeb20ea2bba155cea3206103164ee82ab1ec20aac02a818b1dca031445f8a84818b221c61188850cbe29ec3db87bb0bd617745cd8a83150213543758849018a3e0a772c055055627740c583a3117e3e9c52d90671dc93ede18088129f4f0aac02a818b117e0e8c4ee81231f6e197c3318a7d1f4e29ea7dbc3a31dcb36c4213885f077e188c53e8a851362220c6b387b30f762a0c54086eb10920cdc19a8ee51dcd0aae4ee805503160aac7db8fd520ca221c331865f20fd41961fa831f110e423c1c690ad1d5226ec4fd9064a11f0e346674fb7917e423c32f86631f6e36c4313907e9f6f42b47db8fd513f542b651990978c4e42c27dbcdb10cce18ac31389bb1f6d423e75483f51b6221943158627137628cc4fd8ac10f26307c7c64a098b3a173a155c05513ba062c50488bf1f2241d4331865f055542163c8880885570aac5365071813a20427dbd05f0bad282602a818b13ba3edc5044f3f813e3cfa504c8bf11060e8c83889eb14261eec5048a0aa0eb0fd47315071874622fc83888830f82221c214842b07ea3aa443288031eea407c357507194da292c4e98887085210ac5048af518c223bc830c3f51b623aa4432862b20c13ede4ee8f91871a302a4eec0550316277445a8a8893bb01540c58f91116a27745624c258b2e173a4eec9dd184a3edc53849dd917e2c1c44388831ace109c1d187b30f762c0457c86eb14aa277439e872b0e5a1324266824b049a27a4836cfeb066e04641c14a098c1a2822835c60d0e7a3fc61d488589f233e447f88ae283671abc08081b2a0bf0e3467d9074a0b7158c2ca5009874628327f8c055116a062a7dfcd1710153e4602a8f9103153ede32f86631f6d3ebe17f878f10153e461df8faf1f22197c33188b514e23ede7f88ad49f5f0efc7c8865f0cc6048c45a83a315aa3e9e2f58b9b0bba216408e8fa70c8a03e426f85c29f4f38cc7e6861a9f23220c3d98f910c820f8c322864313ba01c445f8b071ace1eec5808af90dd621245008337066a146c4f44f9191061ecc45f88b5160e359c3dd8b0115f21bac4248337066a27a4772c51b1dca31167d7861880ab01546228f9115863f545764f91988a01545438f91071a2bb4842906b110d3e466058a869ebb232c2eb4c4580aa417c02a8c45071e3d747b0cfd514f13d766228055071e425c1c88887085210ac8364c4580aa3d744f789af144e31144438c2d0cd23aa48044f5d981601527a8c6db1089288631480dd1a9d23d636c871085bb0cdc42441d58d561aa40d281d50af63d82068c6430bda170407480f30b7a38847d58685022e178424a8fa70081015602a80d115de29fc57682dd0cbe288453388f51f563d2a47aca7f14ce0efc18f865f15de0e3c7a846378c86186447a85130eba18da510c65f14422b627a0c33517971bcc4244a2182462bb4321861b1f9a244e2e284a3071e3f6c7ee83ef1a2d0b7652089c903160efc4438883084e1ecc45c8aeb1ace1eec5748ae705ba299c1d08a1d15b10b765738a4113920efc09188d311ea)) (q (ReplayFast.packedGroup 6 0x409e813907f210d429e0f582a9051142863c58a84a10f41d4542507f82123f9c838507b8f763bb2838d02720ea0fd482e8b04a0db18c43178f8ca0bf188c6d8503d8c0e40f2824c1e30da140f64598bc6a073165c53c50378c7217020ebc18303ad40b631e89c4a04f04a480ecfe7021140564608bc69fff220c6b387bb15e53f9e4608f798c0e2f1a65ec3f1069d04a60948a89021222ec4d88a29197a197c7988a7c997b2a140848f7914f632f46b38a82997b32f44414fe59ed2194c7f24cbd8bde22ec4d88a290f661eec54084cf0dd61cd4126824b1fce32f47f24fe78cfe19ec7f54f79944e0c7c1df8fe714f2165c42286db0dbe173c443842b1ef13f9e45d89b114523f3c53e4eed813e41c26bdc0a3014e0dcc3694b4b885221e63e188848cdf085c80d414182823bb20c5c02b005e26f432685c68283028c05381410dad05e632685c08257078c337412982f20424094865f10f204ac4ec8a5116163cc4570412b8cbe0424095838f1f920c7c5e48109031635ec7c282171f12406c1a88b5101b63f1446e8845008a1b7c370825d006e2d2a7f2cf691d6210747224f318c7a3922776c0a3014e1b526bdc38f0cbe085c7ed83ef16ae28d44de8ab70bde32f47588d55157d2d5e326887683170e3c18f8bc90cbe062c2cb8845042e3e2436f86e120362d2c486c039006a174a0c5c38f063e0efc0c58ab90c7a3f920c5c5fb0c9a062c36689c5147a16345f0887690f3197c5828b0710f22b441c789d314260c7c7e4890d1582085c1a880db1f8a035446688dd1266011448cc26104ba0b4c181490d8c9a3b9465684a31af62bd243cc38f13aa293452589d314260c7c1df890d15be18f47e78ac1042e3f6c1f78879108a1ddc36f86e11fba12ac5a5412982f2042448c81291436294c585838f110e220c213842b08521eec3e08ddd1642237c5e88fe714e201140f183a1205a3e62094c10902523cc453781e314a2276444388831ace109c3d987bb15fe0e8423d8af70dd611fc20f8b5705ca3bb27cdc57d1f2f01744b74b4b863e3e6c7c28351169633b27c4c4ab0f1a3f72798c31f071e2f244438883084e1f047988f89042e406c1a88fc501aa407446685d69f130e3c53081e307423f6c1f7847a825304241c6888711061f04798838d19f60c7c5e48f9b042e406c1a880db13f604a2798c64d1fc924665828b07110e27545268427123229b40f18609074211ec20e8be11c8a163436b491992322b44441838f19f63e6c2158a4b13a6284c18f8f970bae3e347988ac101b60d441069033206e16ba798ca4b13a6284c7988f889f2f1ecc213838f13aa29342a587cd0f922bd457e84cf0dd61cd47ed824d04960fbc7768feb03ba11f248cc42b14960c7c1df8883121a173c7ff8844921b2754526859715823f3c56f48fd8be63ea2337c5f31add07ce48c81d682f304240bc9014831717ec47e41798cbe22ec5858b07025705e461688850f6e1eec3e18af9031629c4304812b15aa133c08b85e282573f241c789db14a6286c32f831f0cda37745908ae311be24a4022812b158a18e430d8159042e3e5c1e9412b964224a44868fc9071e0c7c2cb8f85122a21145a89039063e0d2c06a825d02b607cc095418b871e197c18f818b15aa32b47a98ac483170e3c4ed8a5314360c7c336818b164105e632f902714e218240bc8fa915a905e653883a10c12078c44084271f920e3c4ed8a531436197c34f8ae302f22b1431c86cf0aee3f6c40883ef05f611da0bcc66b063e3e14337900102f1409e7e4838f13b6294c50d831f19f6409c57c81290ab63162813c38f19f63f244ed8a5314360c7c81381298bae04a47c650278cbe19ac56a8b298bde2ca280ac887110610a421584271176286c5298b0b160e0e3c3dd87c10bae377446f8bd11fce29c402281e307423e6417d8fe308ed3f9e1c789db14a6286c18f818ba0be04a610b878d06a21c04066903e8213062c08488bf0251241e387883f0b9d04a6084891315422a5454d81290cbe198c4838a909f5f18dc5a78ced1d2b18ac3c88862969f18b44fcc3f910cd241e2fa85dd0bbe133c26584c7152e1eec44284270746047c08e90a5132a23e619a907a8253244c54d810902522a82469c94f11cd18de1fb84038f262192094c887084e0e8c4418a2d136a1ecc3db87bb15322a5c375873d0e5a1cac125824d09921334836803e8213034442f891315422a540c588c5021204a432f86690cce198c5488a9d152a22143d98a2b13e626cc53a8403152e1f143e78a990c6e2a3c313886710c60fdc1fc90a107263f9a31bc5e90bba177c26384cb023a047c4ca90a5048e0c4421c829b05f104a64438109952a10ac21481290cbe199c331888115262a440848a5d14ea28ac4f989b308062a5c50e8637151e189c85390468c6f17a481385dc880728b439c84cf13f235042f2811d132904a653a8883085210ac54e8a2b13e626cc54a81290726368480c862b21563d8a094c4290856109c4008a2b13e62a540948a5d0742100c3e688ef1bba236c4988907008a18dc12f825d055e0c0a31bca5d045e1c341c38117210e2a42201ca5d085210ac4008a2b13e626cc54b840311de377446d893117a201147cc830300ae016c31b44038e721ecc51689b50a961f2454c86eb0e5a3cac125824d09923a1c7f583371c75) (ReplayFast.packedGroup 6 0x27b45b6c02f0056452a0d5c1ab13c22db421e8895112e1f943f1881b1d3602525b6c1ab13c2168c8ac806500d221cc5b6843d1bb622548a887e50cb21a3404a5159a2ba06ac4f0800d0016003c195899517422674033806522b20e3c4d88319066610f42128478a2b30c741a6821722b145760d589e1001a002c007832b132a0fbc43a89e907ea25dc21b8e39112a225c23d87e3037a02528adc2171a6506ae007800d00162e844ce832b132a06ac1c791599362455e3a39146835706ac3a3800d0016003c1958995063a26048ab83ef042e0d328abc00d0016003c195899513020c748ab8f53131d455e006800b001e0cac4ca898122b2120443f9156a2b30c744cf801f05f6085c1a8826101b603547e28845207e237402241ab801a002c007832b132a0c740158029228e260410b834d06a20fbc06d89ad0356078c23d837b029906ae007800d001621fc0d58994a2af078c0d5c1ab224d451e014802d228d455610b8700a2a707240e183e896db01940348b6d22a61a2c32c51538d022db28a8c895112e1f943f186830129453e667898e922b221c6168914a29b00bc015800f001a002c8a5d1330b89451e18c827ca28b35c44e04ba1974244e2883c8c118793f0636f86e1118d2e86005800d001e441c4f488b51f822e82883c00f001a002c88387490e7a1d0c4c08985003a44f610b8c26a0fb00ac014907ca257451400e51079742441c1c58d92a20f2e8488389bd0bea216489580db075226b2895c31d001e003400583a71bde2602884c7430c0e214a5d0c00d0016003c19589952212452c4de8ba1131e036c89e831d069e002c007800d225627a4195899507ea449a5d0c3a92212182c006800b001e0cac4ca912b13d2215c5d08859117a278400e83331372451c813514b8bfa38da8a4c73d139944f689c838b221200ac014913d135a182c86951478e7e451686c8984a27b44241c689b12277230489bc749179d44ae81e9109801e0034005912b13d244f45ee89c12212188c89b913aa2871cf48a0c8b510a944ee007800d001626f4306913b131d44fe3cd876ca27b2704005800d001e44ac4f49109226644f282dc02f005201a427f905b0a0544f64de85970c46003c006800b0752263c1958cd5132944ee6729139865626d289bd10900160034007912b226b27a4899c64312e544c63468972a25f1a2c4b9512d886e22a444b512ba2120194034885f0cba44a63008e36a24f0ccc4bb51258e2604147d251238fca447e2268894a2132724007800d001638844de9109223e27a2890c43d0cbe225a88fc00d0016003c195899506663f544dc511d8c4e219a88dc78b0039446680082190422445e06e91158956444e2548b44a2130034005800f0656265419989b92212278445a8bcf0e920152888c61b12e5443e2b5861ea21b00ac01481db02260532884c89d10e6376c1d1843d179e2f1c44a88150ae644248858113027e0254175847ea21700ac0148387029a0bd40ed8094a2130e8c033806500163c1479c838708fe1d2417a831aa20f17ac71b5105801e0034005868712e5440e10c8d329ebf21142e985d106460c84242855b1ebd440607a8368a1ff01b403587aea1fb1d0c28150fb897a12fc59150f98842108c0384ba590ea21cc2108423174943de0b4861ea1eb164c28050f3892a1362878c3e7057e0fb2877c1b70d9d43b636c90ad0dfd43ae2959030a1d31c04873c8410699439629184aca1c72904009801113cd2d0e1088b42a1530fec85450e18dc20c8442250d98db61eec86c870ea1bf0e741c050db8072436a86cc7bb1106156c01c888521b206d436d878b1dda202447788d912d6257c37f855b090a14a426086630af943762f585dca1b72d4486450d985be313a86bc3ad18e1435634787f1113543364578c36a193156c85dc1b51641421e0668323069d2e7679e8b9c969b1b8c5a64f2d908e3cb27e9c38d063e3d4c2c988c30282421c56289bd042e3f4c44388850cbe1ecc36690bb1071430625a8ee4a10f230c2c988870cbe421c36648cd919a0fd408490c11f22182486650c78026005401e50c1a04e04241df88cd10be431c46183f5084e432486090cca1a7078c0ab50d1833e1092867c31f211d433682e8a6ea1971f5439650c7a04e042446188cd07ea109c86490c71fb543267c888cca18f0e2c1c7847b03c629ba862c02b005e171a466d027021223340c550c38bfa2f1a856c4a30b79233630388bd178d062e813831f0212062c46683ef215a2c2c1c785fb158a333c3048a70a15b3f8c86149c58c7a28f44e248cd885220048568b0b1f9217ec4668ac4a15b109c85686c70c7a28f445b847d062e27164e28e449fa71ddc3cd8fd2a1770c5c722418ba04e062c85d8b0b218729444ec8cb315c143060f183a108fe0b14212819f0b261b5a7f1c38f1fc542fe2c886d6a1770e3c7ed842910020fc446650b99f1a175c29790330b6123361c7831f042e2f241a8909501aa3f144668845124624cc37086db2171062e813818b13b229445858bfd158542d605e80f88317409c08490b503160e3c1f7821721760c7c85f83508317062c1c7831f069e42fe065903715c5062e45b818b02822ff285ec317107142ee45b8b569e6319cc79850b9847242de1818258a16b2b1451a89bd19662ae2856c8b710ed421e326863915c5))) (q (q (ReplayFast.packedGroup 6 0x26b4094838b0016003c006910d065626545d0899d071e26c471089bd2216197c2b9914522c60252885c9a900ca019c034800b001e00341999139135a0e2c8868b13222104a689c89ad1c4226f41b8812913c245648a291730742376c21e8573221545ce1b89169914633da8a2c101022e45128acc12913c20dc432f8dda825344e44d68e21137a003c006800b17420cac4ca833313720dc442f81ab1352019c032806910fe04a41d2910d162603148b48882818b002c007800d066626e409589c91d4a06ac00e8b4b065603144ca51399c4226f409589c9001e00340058ba1133a0cac4ca833313720dc418e839101b633ec1a8834f07de0ad443d88771146278489c8ea588563a9289cc00b001e003419989b90356007409589c916961ddc1958995133e007c79f8809018b1f04062412b801e00340058ba1133a0cac4ca8371063a44e44de915922e621dc1f7812b131e32f61c88cce8257002c007800d06e245648b988730eee44e44de81ab003a00ac01483a10256078c4e0814d02020dec6b8847f0cbe32f28b9c8bb06e1456681683709a7f22ec69f51358a5214ac6b55055831206146a740c5934e267c59088ef001e003400580c50356007418e89a7133e007c82a903f0f1e1e344228ced206603741088350a2631f043338882a0ab031418e899f003e40fc42290550e01449e1ec82a0a20b003c034856b0c2214721b8c00f001a002c4f48371224d42e618682f8997b1b4c17d857710250df633b889686e344d48988864818b003c006800b06560ccc4ca89b922b2272406289e906e236c2062c0c51146376c21e865f220a22544e085730b3e17440808103135a0e8488540c58016003c006915913920df40d5801d0656265419989b900060c744d3899f003e27840629173130a2f643dd88830cce45344de80d520023e1465e90b8a2e70e7c014802d048a1d0413c51058016003c0069159139206ac00e832b132a0ccc4dc88470cbe44144f080c51106221c1cf87b30f76109c4e682450e6a176c1c351718fe602528acd139137a003c005800d22b2263c1958995019a0df419989b9063a40041a7862307de0fd44f4916d917621da8b0c3f510c94566007800d00160cac4ca83331352019c032802b005201a41d081e3221a04ac0ab814d162627042ff915886fb002c007800d22c226a4032806700d20ccc1c58ba1133a0cac4ca8391135a4434589802b00520df44e485f303c617fc4e0814d22b326f4080900122b235c28b4ccef12e50df64d4806500ce01a4005800f001a0ccc1c58ba1133a0cac4ca8391135a4434589838f136200ac014802d22d20534080811706fa0dec4e082730b3e1744186865f0cc602544b989e10c4215b444d5169a2c20e2c006800f00162e844ce832b132a0e444d6910d071e26c409f9163012a45a430189eca2d326a4032806700d2002c007800d06660e2c5d0899d065626541c889ad221a2c4c800862312e6443e887861aa2c7090421c8386a2c326a4032806700d2002c007800d06660e2c5d0899d065626541c889ad221a2c4c18e802f005600a42e1815320fa26f408089c10b36035405d8d4f20e645664b9862319dd44e6007800d001600bc01591590b8944d6007800d0016446c0d5c00b001a003c89a89e9117206aa89ac1ab226a230c4e4513586e2219c19989b922630fd489c500d91da220c44389a7133e007c44082e31b42458435545a9853a1dba1b8c00f001a002c31186271c4227b21abcc2d18a106ae0d5800f001a002c1ab89e106e21f943f18095088244c444b437186e222521abc1ab0716003c006800b063a269c4cf801f06ae38844de913513d216a44d883ab076e26544c790a901b63a8c1a8916d042218bc80645a987160c742d48845229e45a4318862f0dc21b7c1c5831d134e267c00f88610f2e1be437b8ced069a16c446389b5019e0eb44d6514fa29e218a2d4c31d22e6218c43387970f2a45c437e85a922c545c641f89a7133e007c2d98703030a45c28b9c83f134e267c00f862f0c62169437f87030f2e45c61078d12a2df1694422516d8716269c4cf800f001a007c00583ab076e26544c790a901b633b41a882111f7a21148b5c6fb0b6145a618e913922cf3f7410b91658b560d4289ac357001e003400581ab18ca21cc4ca87770f3627441cf915b13010d5e311800f001a002c0d5831d134e267c00f9135137a0d5c4f4886310ce0ae43ca914f22ca1bf42d98185069633b44da8fbd0756083c4c0516583560e2c18e8fc522c70d4489c515f8faa41028a7c8450dee16b278bc3510dfa16ca1abc00f001a002c0d5838b226a26f418e8f1710ea0fbc1ab89950742453a78bc623001e003400587770f3625cc31e89c9001e003400588ed063a274436e88450b32166c4008f170e0234242d4915f073e26c28afc9a7133e003c006801f001645541078215136a403446583ad12da263c8aec57f22a3074c3585135801e003400591350c46003c006800b10c6219c15c879522ba457c8a88882a2bf188c4d3899f003e2204171915f13921aac4768da122c3069c5a9515f801e00340059158a2bb003c006800b110e45468a891598c7225ca8a8ce37001e003400589c90cc617a44f841ab801e0034005802f00560cac4ca81ab13da1714311915113d236c48935151801a003c00581ab2297) (ReplayFast.packedGroup 6 0x36c60a85b113720c7c897835082f322ec007800b001a263c0d58995029a0314015910b221a0e0c0808179137a036c8169148a21b22ec21c80950b0e40b4366510b8cbe31dc062802f0052002c1c183810242176c33d84fb012a1b04173847e93a3443482d90d313a1416e062843d1bb6228c1c0889505ea416a4e8c9c9001a002c00781ab018a27844e883830202045c4e08f71229543368ba89eca18b10f4866506385ea464282fc47b08ee20bc4624e2180160034007897322ea27a4062905f1c4225dc311843120c5417e007800d001625cc8ba8e2120be27a283ec43b024130663e2888496ab019c00680930aca158444d8771088e0a824ecc58b106526c636d800b045e09043888c4f0f66278444d865f038e451404a868f1e0911d644f8896829b003c006800b029a27b4894899d07163c344ca8391135a180c007800d001605344f69129133a41f44c2838b1e1a26541c789b10db600a40168391135a306423a8273045e1c4c25c89d9139200bc0158157218a07343118b550d6111d6015802908ea180c0ab507d8716003c006800b029a27b4894899d1e1a26541c789b1072226b44ec80c51ca210f44e84c19801e0034005814d13da44a44ce838b1e1a26541c889ad0c06002c007800d029a27b4894899d07163c344ca838f13620e444d689d9139200ac014815720fa43140e689c10c461aac32f8663195227824ecc5ff22f1274621889b913920034005800f132a2744489414d801a002c007838b029a27647868995018a30644f0843d11520e0c8d9898f071a26c488581c7112d46ce1c580c5087a0e04454910d221622548b8c00d22e246ca885c38b018a10f41c088a90482225c44a905b8ae602526f3c6271ad530666f3800d0016003c1c5814d13b23c344ca8065086210e421d89b902e6025482d89e907ea36c468386230c4e265c4e48c1912e5416e43f800d0016003c1c58f0d132a22d442a874913020e344d6910b1225379e006800b001e0e2c0a689d91e1a26548e78981071a26b482d89e9116a379a8e7c14d13b20e2c062800f001a002c7288749130a473c00e90d9228227a28e7c38b228d472645488549e1b0314786414da39227248e789ad029a0e2c006800b001e00b4062802b06ca26541c789b1134e267c00f89d11ca2474c4c2884110860c8c190833f06822e8c38185af0a6612a43138629119e27a447391110f1e00724e8d10d018a0194007800d0016109c21e8431087227840b98095184622144f88973022e30341c289d1048a1f144c2414da39e26b41c5800f001a002c8e88995071e26c48e689e9081626e418f91d3005200b4229814d06fe09ca8e9c0c5001e00340058e510706261408b86db1a8a27028e8c3ef001e003400581ab223a27a28e7c38b018a00ac007800d001600b41c889b503560d944f491cd87de44728e4c38b018a00ac007800d001600b4869898f072247228e5c5970ba547261b589b4a1a7182486951c78c3247162b9876ca3871fb4345889aa383069c0d48886a37f226c40e8896a37b0e848ddc117182930ee08b85f3187546e61c483a1024146de179824ea36b22548d9c2f5049d46c61d081e308ed46be1178388a35b0c8c42251ab849e0e228d4c8ad19ed469e1f7840b1bf626e28d2c62310c52d065a08236a3471ac42a8857e99d7073467551a188220db28cfc6170ee1467638685cea33711241f24b6d96da27a28ccc5ed0b85465e14e83eca32b176c27d51938ab61c3a8b8c7f122e14646176876ea31f0a7422483eca0ef084c83b518d8dbe233a4bcc8d712f218d28c5c6db1309462639f885886af0d5c4435187919643228a4c12f039a1b42885c60b2215416e1dd800f001a002c306910b10b6007482d90d92291216e45f885aa30b1edc5c9518387de188c43351818f9223ba8bfc5530af945f63ca8fdd22f714bc431440387f6100a7dbc52b1f6d45e61db90d2a2ef00bc01485930bde140a8bac02f005645ce32185c4a2b3036c4d3801f19aa16c40c4852f229b100446b893ea25f1bec42251119172326a885c3bb21a700ac01490d288a30dac228836c8ab31564882c4870a0d418e6bf83e6829b00ac014845508a205327f1d12f01293e3e33290629743235c49f83fe96271a3430c437188160f920d5c0c5005600b4095c41b06d904a620283e481a3003c006800b0c4618644b940c58252188c09589c9001e00340058ba1133a0cac4ca833313720dc40d5806701a2228c6ed843d22e6197c35581cd018a26044d48fe308f926a6175831a818b04ac4e481290c46002c007800d06e203446ed865f0d560734882843d1146031419981ab003a211c033839f08f611fc43882fb061a202c15087790ee6265a068c00b001e00341b880c50252188c09589c9174226741958995066626e442f81ab003a0c744d3899f003e2784068888504a2220c4b9865f229a198c4de89f11352263c1c880db19f6333c2d983f11f1d26a61cf83331352019c0328069221a045c58991630bca18842b48094818b002c007800d065626540d5801d1742267442387b3018a0e3c4d8917322b22782062c7b3001e0034005837122e62784062914a8253002c007800d065626540d5801d174226744238129071e26c4888917313c2442c8acc7bb139a44e63a08c4ca21704a4888917313c230048855111a272)) (q (ReplayFast.packedGroup 6 0x1940059175081627d40ba81bf036e0e24117825905f60bfc809847c805f06fc090402b90321b4a00fc00b001e003401589cd005205344cf801f073e260410b809506aa0d3442088430e021c0c0178d070f16265c4ea86eb0faa1ce4820872d138208bc7af812704b902560a6800f001a002c014839f1302085c0c589ed09c20d4406b80cd012a002c007800d16d902560a6800f001a002c014839f1302085c01589cd134e267c00f8c0b12ee10c404a87010dc21b7c8be8b44812b002c007800d181625dc1f780c5012913861f7814d001e00340058029073e260410b802b139a0314420831f0e0225dc218802f012b1e2c3c089d5132e0f9c1f287d50dd60a747958973099a05bc04a402f801a003c005802f12e5062e014814d001e003400580db073e260410b835106aa2104421831f0e0216bc15c886122b103463bb870080d33aac27d402b801e00340058973001e00340058029072e26541d0898f073e260410b86db029a45540c5802b005f003c006800b13d245d44de80db06a20d54421831f22b100ae005800f001a01a44f8814d00520e5c4ca839f13021b6c8aa802b13c21ddc06290d918161e044ea8977132e10c4068802f053a1f6c270919f07d900be005800f001a00a41cb8995073e26040a68c0b12ee10c403489f10e120314127802f100b047c1c444e188620a743ed831105f220e41bc84e0805f002c007800d00520e5c4ca839f13020e8c0a68c0b12ee10c436d915500d227c401589e10742263c38480c5049e02541c4854b020200bc8e0812f01b638da068c00b001e00340148397132a0e7c4c083a3029a302c4bb84310db645543c0899700d227c401589e121b227541d0898f042e062c5ea8531018a230c23389c907ca0f9c14e816f012a152c3428519005e0344334900c805710f4007800d001600ac4f4878b0f0227544cb8365915a1f5c44a402b914600aa034c00f001a002c01486db072e26540a6839f1302455410b83a10b9201a44f08973087a003c006800b06ca1a346ed889713d222b488d4365887a003c006800b13021b6c0628121071208bc8b8871104b2225440288ad13a901a6007800d001625cc007800d001600a41d18397132a0e844c7839f1302085c36d814d22aa415c0348bd50a62269c00f802f031604148e085d51ae204bc25e81ab895a035c4694069801e0034005802907460e5c0a6839f0742263c335866d12e600be007800d00161b6c4ca898122aa085c4d3899f005e062c0348711110a08cc5f140698f7601a20c5c00f001a002c15c90a906aa27a406d90cc80d3269c4cf87cf1642250c3e2821717aa14c400f8fb50f32019e1fe80d706a900be43f800f001a002c4ce8981132a269c4cf801f119a33ec7e48fb5110900ae10b865b0eee469c43a4029818a00ac4f0843d07060e04033818b0052225444b81c722e100a6117843d005e00a4007800d00d2002c45688af035626141278c55012612e41b241ab805e00a4034824d0356226c39487f106cb165427e41ab801e00340058364831700ac4f0843d001e00340058067031603141c18381035622b43a5824d0e3e226c1b2c1c71fc506ae01589e1087a0034033818b018a0e040d589d50e7246d20d5c0c5087a0e04400874b0e3e22520c5c00d018a10f41c088a923921cf48da417985ea2252033c00f00160034062802b13c210f4728898522ae007436d8381045e0e0c0bc885f18aa12e438887b30482019c0178029001e0034034800b100226c43da87b113da265c44d81c7012a2d5434784fb0c063c12015c179001e0034005802b1b661d1c3a0912a805b436400e402b801e00340058981031600740bc878b029a03144d3802b003e00b4637886507de06241b28995215245f48aa8fdd00ba210436f895522ce12b20c5c00f001a002c4c08179029a0314400818b0e72261436d8f0d132a302c8aa89770eee10c41c0822f049e06ac17a82e71392230c2c9883884cf418c127418b900205e40a680c5001e003400589b9031625dc21882670702265411781ab21a627224dcc80102f20534062800f001a002c0c58977086230541c0822f04ce265410b81ab04b2272417d9177118604840ee847e84cf0314015802d080a0d920d5c9a7003e085c8be90a91d520964475893506060b5c16a8884831705e40a68c0b1e1a26d20bcc14d001e003400589e90356265481689e104ce45044e8898f02f226e418f8db3130241c4084821703163f4c1a885fb01b626f26d9c029001e0034005802d04f2451c122822f1b6600720bcc00f001a002c81689e113a203140338431182a27d420583e5070206fc176822f02f2399c23d847711720c6c00e82451b67313c4c24267a05a2784006800b001e06ac0a689d11fb627247108267084e10c44dc81090e8e1d0400e8bd91309099e03281e5205a003c005800d131e06ac4ca80c507060e040908267137236cc71bc9ed0bd238da133c0c500ce102c1f2847b08ee0bb445c8267063536ce18f8109199e099c6d94e21a05a2784006800b001e06ac4ca80c508760e0c080811f037e27047108f71137940b6062843d1bb6416c0e383829fb722ec0a689d1001a002c00781ab132a03140bc843b03ba0e0423d847f07de102c13389b91fb626020bcc00f001600344c781ab132a05340bc85fb0bde26f44e081210b2e) (q (ReplayFast.packedGroup 6 0xc847fb4b11819616fa390cb11148a279405380a1134a370470c8e690e821ce45148a4d0e4217542e88883097220fc2cf859d0f8213ec26184a312b21c0c10788ca8e432c445228e690e8228a405180a102021c841c583931b051c860808a451b8238648568a250142028c0a780cb02aa1d0451480a7010a020c0438721073613ec85284a3042e473a856c101148a1ce452687411452370470c80a70142018c08281030e4213ec25191a7215a12dc2e78483148a359c52486eb13ca025c4d28883110e1ecc3e08735045e459a390c72109922f4c63b8388a34f1ce45268d6714921d0451484a30962137c44186eb13ca025c4d287b30f861f0439a8b21049640fc4b88703042e377c51650ad93ca025c4d2883f0b3a220c38187c30f82083c5914e699622370470c8a4513ca029c05280a1012e269428085030972125425185cf0baa20fc2cf859d0202220c44387b3084e0b8c0d88bd30712091451486ff0e061ddc1078837119629343e08b209c33029c051865f0cc61b3c5204b119622469c311895b14823e3c52a4b11a34e290433191a70b9221fc04380830d362c445128e190db642b438191d304161c242e480a50142085c5148deb0e8e293462783b71cd1469e8d38140962321fc2e48083010e290434d8e190b8242b409186db13ca025c0428083134a021c37f87030eee0adc71a8b1114aa34ac86c8da10f2a415c3e791d580ba2d444b78b2123824202588c06100c621ec30d8b1108223f3270cc0850106021c51a85970b9e386466486191c693e3e33189e5012e26946d088631a56415c61187970f2a1f3c7c78b52a3a728b48e8c0f50b81473e381884106a146d628090f30a0546ce2518e18a34f22ec4618a5521b229328cfcc4f0e8e29328c8c4312316063c596518b872e0da28bcc319106945de20f8b3298071d146015175882239c28b8c7790ea1459e261895912be232c46c820f05aa09628acc385236e0e0a8abc01901f5452e14f8772a28f0dac1b3819b228d4526206840f00e1451e1668070a28b0b8c3318f710b2e06c42e7855d199544ce33188830b9e1574261512f853a0f9417b876e90f30b5443c4bdb8e7e2f6a895c86310ce1e441fc8ceca24b241c2e785d50f9a20fc2ce859f224944a61a286f91089449e2f585bca233151c0cf8070a21b2ccc2118876a217164c2fd86cca1f3090c39641d9917e43e423d81d900e143e645f90e7862e11e2869c3f507f62486216892119d9433645190c78fe6447a861c8a9180942ee2c988c30dad41c601380250e0d40b637c90e6a053289400980150022263a5d2c19b01f128262428a088017002c5d24b9d80162e72809c00b21f13fee00590c69d63002c7584f7380163dca798c00b1e6139260058e48993f002c64f4f6b80163daa657c00b195d3fae0058ffa9fc7002c7f54fdb801640a27e7c00b1f9d3da60058f689e6b002c79a4f4380163d0a045c00b01153c2e0058f0a9e67002c7994a1980162862044c00b011100f6005803c9dcf002c773408d8016023201fc00b007d3c9e0058f268083002c0204e8780163a1a61cc00b1871391e0058e469c8b002c72247ab80161eaa75ac00b1d6938f60058e3c998f002c6634cbb801632ea62ec00b18b92ff60058bfc97c3002c5f04cb3801632ca5aec00b16b92e0e0058b8280e3002c0384b3380162cca5adc00b16b53f4e0cf819307d13c3688c8d4e905321144318ea9091218ac3138e928d7f002c020803b12e23c343bb9133205a3f4c35f801d1fc6171427e8e23105221da35fc00b00823f4c8168f0d0eee00ec7ed8fe309fa150435f4fd3801640b48998f0d12e2404c43b84f10b8a388c0cd8b331fa5404e005803d0082404c5d989f0a027002c81690130d7617244518f0aa0c70cac07c502d801644cc78689710b7a128c8168c5d1666416e00e8cff132d40b60058f0d226616f42a284a30b821ddc020803b01ee066c4ca88770d7e140437f8fdd0db626043a089848d7f002c786808d1052165435f9013801644cc7868777011a25c44b9861b0c3214ec28f8b33031e17147f185c0a01b14ec28f4fe58c0603e27f1c00b108e00fc02084a309e21bfc398918a9fb7002c40091331e1a25c443b8f731fa70b343d68e4d096a16f42e2860306b603e2786d1331e193d7e15f91269e1b21cc43d800b08ae119c7734eab832205ca748c19d0cb216ec2db84fa9c6f0af41504e218836066443b4db3832a11f2675c19903c92db62a890ba96ab0da41b683b3044d2d0e005803f007a0cac1cb8384933f002c4cf49e18cc61aa24eac4ab09522d0a4e8c643139b21ec74885c4939321040578883110a1c3c388848503e20b7c8c3472f8dd61f5439749c19786142625e84938a12124a4dac6db11a621744d889b4937b164c39c84fc9373174c2ad85d090bb2e8c4fe885c936b3e94590825905662d424d8c233201e1c424d6c1050ba206a409749a78ba233ac097499f91763f92469c21510bb083c5a244e1873e10c476d418b84220c841a8414d887a049e1cf8386818b181c7bd40958c0e216a032c74510b900a646090c2801700a400583a11359007e37587eb0b51002e014800b072e26d2007c7e71129003644f88948017003c006800b031627b400f821900520534007800d00160e8c1cf899d13023f244bb8065215227a2032c431018a) (ReplayFast.packedGroup 6 0x29140a783730c463e3c52c88e310c533d60b883ea91c71e2c5268727915a370a0a7c8e319ea28d42de87270932128c0a786d9010a020c04387030dfe1e2c3c08a4d14921bac3798971017a03bc2ef90a51bd6085c6e24cf5829e1c9c05180a711c61b3c52086270b460214041808710c638d43c0861b14923404744414f829e289439380a3014e238c3678a410b8228d43138cf51472165c2d780db145a16b46378cdd149a238c70884a3014e028468086f50e72140a708c4a3014e028424e84fa99eb1c9c47185dd093a177c05180a70d9e29042e08a350c4e0214041808719ba33664b880c31cd1053e39380a3014e238c3678a410b8228d431380a1029e04040878cd91472177424e897119bb1bcc7084cd98b2e174c8d98d6a91c71c9c042808300c2021c47186eb0de61bc45228971015233741c58ead214a08ac67a8cd9146a46ac79d8a390bee289406d8e3516ca28c47acc31f07ea0d3a79dd0a91e76036c7ac51ab8c5e44a63ca88629eb342a479d80dd0b2e279404b89a5225212a44ea8d751eb228a2894c6d922271bfc89487029e77165c4f28097134a062c6a785b10c6218bc8894cd9810e02140418ead214a018447186f3045633d437889710e4e336267ac8e30dd6291436c80a7014a028425186ff0e0613c43bb878b042e29345148cf5106d3ab64718d018de21bcc4b88d0119ba1c9c42380a7014a02140418061010e0eac113836d07de38d430c87610ece119c43288390f1629326bac6d9014e02940508c270e0229343bb8eac99bb1bac52286f10de625c442386d9014e02940508cdd1aea34041b5820b184e1c043818a4d0eee128c756c74709fa36a441b4d018e4e021404180871a0135d63938847010a020c0438a111a0302fc7344cdd87c629443758a450de21bcc4b880a90e9a211c36c80850106018404390a5045633743c587950f2e29346808a29049e0e3c60582170e0626c42518d4b1aae12a451a85c5017a0e126abc9a5012e239c4f289030462233a6a5c3fd1d5a0d52481c9e5012e26944738ced119e240c190828b03ed340605280a10e8e09f2678c11d0bc933763758a450de21bcc4b880a90e4e1b644f280a50142025c0428083134a021c43187010dfe196c10c8211094614bc5148273045e1c4c24288c719da18c451a8cd99c6a171405f861a91c71b6447147278db21c9c37588e3949224946ab4763908e0e7c1c14727814a1c9c52c88e3148a436452680a70cbe220c3d9888718c21f14524876310721aec04380830d36176441b86f3084e211c042874723551d8e21388470db2279404b89a50eee1d8c43188650dfe1c041f78189056a14bc1f28f8d1461238e66c8a4111c629243c090ed1a2228d266cc3e314a21c9c52c872119b130d63398e3491c71c9c52c80a30dd6291486c8a4d21761bac522872714b2436452686f10de625c41f18a510e4228e432f80a7014a290479d88e30b7a170405f80bd0c3e2ecc3b0876709be20da471c6eb148a436452686f10de625c405486d913ca029c0508097134a018c51a91a70c4e13ec28184b90e8e368438787131452318444386ab0f9e08c41e781a709491c9e42f806100c61c9c4718cdd0f5e1bcc378876112e2340461a8cf1014e0284041808700c6136434a84fb0c3e469c05f85c09a031c9c42f806300c21ebc37886f312e21ddc32f86d90dfe218c2518cf11a9628e451a8a090bf634045204cdd80c2018c3d848e380c2018c37587ae8e4f238c6ba8a4d014e02943938d4b23b11c9e4718d75149a1c9c39c8a450e8e28a405380a519ba29048eb91d9946a16f42e288c90fae22b441c51d78cbe1b6404b80850106269404383cf0d521aac71a86871472165c6a79135178643f60bf8f979f2e15fa7fbc96d0afd352e0428083010e189c6a54d7599e228e432f86d9010a020c043878b1a9a1bfc37986f1141225c44318d011a973fdc5204d018a5e025c0428083134a021c313862d146a12b42e280ef12aa4294854805c91c7126425186d900c6469c4718a4d0e4e1d1c2788a290b821bfc3818781042e292451686f301de25c261ac8ab0281238e25186d91ba11c9e05380a5106e222c41e43e38e4e180447183e3149a1c9c05380a100c6469c2fa874318690f8e47183e314aa291486c8dfc986b35d424e84fc91e71d9c30c43e387c62ebc51648e38dd6238a1f1c7270db223cc37585f507c523ce52489251aa50f8e37883e290a722d443943e3948a1c9c1f186011aea1d244268a290cb61ddc3c58d008e4f0f8c05380a5014202140418061010e23cc51a85c121fa293442986eb0dde2e1c39e8a4901de1404852822b0e4e09dc7f48a2890a729144298d4b21fa293442990d9186943f645f885291e7029c05080630b46469c47990fd1499474e3138ccc91e7018c2d191a710a623cc6a551a7893212da479c0a70142140c27d871911e5380670088829c330214041808700c6197c70c8a390bba177c671849d1c6a147c30d86f3018625c26dcc1710c3d30d645a8a5490a7021c042808310a6215c61a83e31b722954439877700c2018c3d686eb073a429452287490cb628a26dccdb914b230d452690d91ef629126e1c0a7014a1ddc3c08dc2a2cf02940518ce68eb71d6c67b4d7b947219f46bd50ad88fe10dc2124db5863e36d27fbc6771c6939a630d8e349b07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x394265ac55f20b131ce6f484a51bed22de05380a3010a020c0438a3906e631cc52885f1116d31ce65a8c7314b132d64578d7a98e70dcc51c80850106021c2f788e391c638d23acc14f0c3621241968758970f03ec1b649d18aa2157c40444a591761292492d16b1b211ace28d8618894b05044928a51094a1acc3048a24894b029c0518cf30da602140418087094a33cc43b8d1b028227442fd8a3493a3165c05380a319e61b4c32f81410ba221dc1f7859713ca025c4d28609144a040c06d8ce50b620d540c584a913aa085c465818311ba25fe023813492fb165c2e785d113ca025c36d84911106221c3e187c103623dda492c607028123ce0a78df291c7029c05186cf0ce61c8451c48b7986a1b3a252cc3514710f8e10b90a4829f053c2528a4500c623cc8d380a70142140c38c84fa829f018c04384a5148a1bac376851f029e29544ad88b719c60f8a45bc4a5148a1bac49286d90e02129452286eb1492053c52a895b0eee1de468a8a4c87c70f8c51284a5148a238c81284a5148a22dc526806311e6469c51a80a7014228e42cb87391ac1238e2528a45170e23cc51a8101022235ca45bc4a5148a1bac4928a490db2354a1f1c4a5148a1bac03188f3234e0f8c05380a10246183c26784fd0e721d6e6a68a4c894b053c52a895b094a296451e8ba3124a129452c814f14aa256c451875b10e51296252814f14aa256c7008a4d117237aa3b0c36b017a38f2338c391199e036c63944a591e628d432f89d10db2238c10584a50dfe12a433888b7124a1d8437986f103d225c438984b919e122de3d988f30cbe27441f1870900c6469c0a78a5512b6029c05280a10a0638642ef8a591a02224c44d889f0e960ddc13947618ce2157c32f89d10b92053c52a895b0db2279404b80850106269404385ef124a290437986f112e202a446588cf12b2130438982e11bba36d471a87610c3119c64e885c90db227944d2870f0e22156c26081e912b2249446586f30de202a44b844a591c6197c4e886d9094a1c3c25c85e5196a2492252c14f14aa256c3bb887311c60adc37e88f3146a279405380a5012e26943d9855f0ce201643c68533149a16b441b8d2d116e1d1c2cd8a59148228a433487cf041e1292338c55f0eee197c4e885c90db2279404b897f0e2612e42ee85ef19b229044be8db516421f3c33848e391e628d432f89d10b921b643818701095612a447187130e2212e42ad84c10bba33644ac48e3829e29544ad86d90e021ddc43d88e310e536d60a78a5512b621cc33488a314b125fe0a78a5512b60b844bf8db514b2386433485ef148136d60a78a5512b628f24bfc55f029e29544ad85c913ca025c59088e912fe336470c867099b3053c52a895b0eee21cc2fb85ef144a290468288f3146a025c4d288030f1e3f2c8a88b5093a3021c3848cfd11e628d451c859700c6469c0a78a5512b6029c0508085010613f44e881010ba2197c6da8a4d1a9a1bcc3788cd89b6b053c52a895b1b6a37ae43987770f3637164928ba29b6b227c45b8a590cc62902693c8b918c9340638486d9010a08bc1018711049e1ecc3a3837f149a226c6278a5899fb127426c49d18e12053c52a884713a20e2c1c28383045e080c8db8747149a313c66eccfd14b1274651c814f14aa256c4e88cdd0eee21ec68d814f14aa256c3bb887b07de34046fd8d269a0323cc51a85970db2279404b89a5124a1bf415b82110e9a35ac2d8853301ba03544738ced119e25844e04cdd8e12211c36c86ff17460e2449286f30de225c4054820b07c628e40a78a5512b633745168d010e961e6c694c87308ae21ea680c0a501420e641394cdd91e628d44f28097134a3c344ea85ab031236d41a749d18e12211c042822f0406093c135919f1a520e0a479c3e314a2053c52a895b108e1b6405380a1010a020c04389d10946126447985c1019633743798971017a03a40778a25214a0e4437f87030eee085c43d8a2907de0d3c18f8a311a0214045d98a390e4229642238d75871209ac1c14d01810e0214041814f14aa256c47985c113a2126466e86f312e203bc85286d90dd629142518703042e28a4030822b014a028425c84df18aa08bc13b4cdd949223cc05380a11a0228e466e85010972133c5228d751b5a29326bac8f3014e028428084cf148a12e40a78a550db2029c0528d310e1e29643d9889f107533766808a391492053c52a895b11e617044e884a309be2ecc2ee80bd19ba1d1c51488f313a2128c0a78a5512b61b6404180870dfe1c0c3bb821710e621ec6968a2d116e1a642088efa9a03292447989d109460f8c528814f14aa256c36c872114b233746cb8d2c99bb33fc52648f393a2128c36c88f3124a1c0a479c9d10bd228e42fd8a4109e2128c0a78a5512b61b6405380a5010a020c04386ff0eee337452c869b0cc638045268e3511e620da66ec14f14aa256c4e884a30db21bfc51ec777179927460418085010e38d40a78a5512b617142de88c90de61bc44b880e9144a0f8c5288087010a020c07790a5072202fc30f876113a221ec18f8d2691c708bc4238e40829f053c1b98d8f11c628d43118597148a018c02f885f0cba16b48d380a7014217240438e0f14921bc426c84fb0c12289466a8a2d0b5e032c66e884700c2219c43183ef0dfa0db46ba822691c7053c51e86391482) (ReplayFast.packedGroup 6 0x364412c84a905622104421831f06460bf42d786291205018e0a0814f014e0284031872b1892132430784b70a0525c603f8a5914923314514874117621d6a489c7091b820214041808717a62924489824b048a28a44b890a5198b085c36e807f14b2029c0528fe90e0229343bb87dd0e7220da4b8c14f198a377c4b84cc5896223225e9c7091b82048c02f8bd3003212c478390630b892f4e5e98b60919316f446485c4993b1b840f48700975f10f465f4b59845e244e489814f00fe29640d58a4d0e6a1f9c6a64913829e1324701472180fe37f20d5c7dd193901fe0438085010623cc8528baf14a2025c4d28721144a0e4403f8a29042e244c41f884322aa1c0c1a683511b220ae42988489035524864aa84ac922724845228087010a020c47990a500fe28a44898a55198a21045ac9154998b269404b8baf14a2021c042808311e642940a08a410e4228941c8891314aa42a4754807f145245f447390e1042e27941a88845019a4632489c9211b822ebc5288087010a020c47990a5028221fc03f8913146228a410b8721144a0e442058cc506a236440658a3510f63f842e24cc5810e021404188f3214a050443f807f122628c42058a291082345c8aa4921810e021404188f3214a050443f807f122628c4514865b0eee248452a895b1473102c43d49219242021c042808311e6429403f8a290cb6085c5ea85310db61c8451281411482279404b89a51d5242a486c90e1108a33b402e8323118e25bc242870f0f9a38047da4921810e021404188f3214a01fc514865b042e2ebc5288bd50a621c8451283910db626c40a0887f1226210c244834d06a20fbc15c80d7019a355c68b878114a901fe0438085010623cc85281411482279404b89a500fe0efc7528921198a28e452a90611b7e23ba51cc39f014a028c51c88871106109c3dd8d0508fd28e64ad81411482029405080850106018402f80870cbe198c51c8e350c3605cc00b811d0456177c2f284e704f9331652280a5014225f63a08cc49243050452080a50142199c6308883148a1f04662873b149901fe0438085010623cc85281411482025c4d28a311ac2295475490a912fa01f403f8c2d11da18ac4904d85928e10b24bec087010a020c47990a5028229043908a251ac229548548ea913ca025c4d28d8512fa1e5402e8b5112de0e7c21883331ca229146df8b211c03074433490809b7f1f3c44282df1cb9361652a878b12fb21941f7897c9ac3102c4be4ce98af21f04404497d814a028c1cf8ce88e431c844be8a390bee36124beca35010e021404188f3214a050452086630b2e35c46118883184225f40d882e3063e35824bec5970282290433189e5012e308c44188450db61b744be91448e43180c5d78a51014602843908d6f1471349e10587009a170eb4195910099bf106c6df895b00c2018c69387ad1c02342c66f495392a624d2700c32b1e0d37de36d86fe9b7f256c43d4d1792b6345a6bdc01901f12ebe5d78a350c0235ec5228dbf149a436452a8deb916a2f1a6dfc8bf1b3638526bdcbaf201228d25d7c141148236fc5228baf14aa35ec6884de99d3e16b25d7cdbf148a22d47c38dbf148a22d46028087010a020c5d790a510fe029405183a30902102c8138a309b7f0e8c6f4887f010e02140418dbf14aa2ebc85288b5014a028c240840b146221543a490269bd336fc52a8de5916a428a6dfcdbf21b2293445f83a3014a028c23f8dc9884e22126dfc0a7014a1ecc3dd8a4d117e1d0c41d4dbb8cc630926dac39b06cd363e11383669b130cac86f4d7b8f16293439b8de49ae71e0436e8d071a371c041f7820b06cd238e0fc82268d771e3c67643738f3621ca194c0c1109105060a088c114a222bc52c8373065228d40428083010e1aec51c85e711c51aee0418085010e05044578a591c6a230452887210d76346a6b0c9e5012e2f8a68dc373029e381430d4d158542338e3fe876e99bf053c4244141865228d42fd814086e70ca46dd8a3486530ca43048372894b221c0d885d086e7129452c80850106021c0a088c106e6294266cc63110cd0dce390837311c527260ab8155017a03f245bcdc902a9129645784a48f270e0c7b28386894b0ca4304814086531e4c1948a5922420ca452c8793116e165c51280a70146174408084a50da6188c6c444a599be0ca63c988b70b2e28942528a5513ca029c05280a3012e269466c8a4d13921b4c32f888711061ecc171883910761ddc39c8dbf0e8e2914514884518421c041e7865b10c633cc2e8820f20da0204081832893931e4c45b8cd9149a165c2528a550c46279405380a5012e26942d785ad10c6363c3bb8a45107a20e46df87b31392211266ccce319b228b2671ca25116e165c2528a5519e630843c989e5014e028c04b89a519ca100c31186310c5e2d443698b210cbe1f0c4414cd9944a22dc2cb84a514aa33cc61087930d3e029c0518ce30cbe1b4c3118d8f10c6219c5228791057241543dd8cd899c702940518887084e0e5c23f4c7383fe0fb23c9c4a514aa31cc3178631116e165c512869f13ca025c4d288c3115e293452c8c2119c61f0c6798b2111de2d444b5879322fe2194680c2b1102533ce082866d0ba1338e2528a550d3e220c3368cd90f262194158880a99b3279404b89a500ba2d444b78b2122fe21e44084ccf873e)) (q (ReplayFast.packedGroup 6 0x476e2b691d98c422f5c30c91d783263d928d9c44907ca0bc444d4eb983923ae28d5c05f0c96193c038519f866e005c5d6839d017a28428c6c7730eda0bc4150517f80be004c008801512ed45c63b687710de645a617782a0a21b017c8868872a2cf017c45a8f6a80cb0ee445f8064a2c7006c28b82a297771d045dd514b823a0e228a2c0190241440e3f9889a9ecb06fc7b250c98392432287dc16907d5439626585dca1a71f1454c4e038e8e380a864c1c10c3542e60f186d4a15b1f8c449507f8e8e20f2836c441087e4292831c3170901391602f883510660c5c2c88e4517c221f2830c1c5019141667278088a06b04245465027a1b22a6a812c05f0d82078475a8838a03f090465f4fe3847e09e27f0c24d0e593f0e3138e0e845b07e485c822c9f5b0e8c1c04fa58a72147a7c7c62718dd3e2610b8a769f0f188430c819302e53dde035865c9ecf1e2c5574f65818605ca7b0c78b15bd3d7e02f80111ff53cee7e18ad89e6f0a641f24f2f9e32188430c81930a7e197278cc5610a6a165277dccc90c4218640c985430cb93bc612083809d5b11347564eeb8d1e1fb44494ead8fde225274fc2f70ff139a602f8013002a00444f44e3789fe140429e84b69c331ddc3b68f129c2b07145c54e118416309a702c04904f9380e024827a9c030bd451e4dfd823e177a51ec05f1479372e02f86911e8e004c0088dc5807e00f41c44dc39f86218a466c33d119935861288d609a9b21fc6a64055867a01526e0c74d1e3136f63c291029b0f0cdc77847f780be063c03847f58fea024c3fb41d59eea07526b6c3fd21a5233612888cc9ac321fc83f48d3804a234a4eac02513a9355e01c90fa9a9b0cf4813405590fe015269ac0371f4934c604d901e9a2f12647754d0593963eb266fc6dd22e133762b98f2e998b1b8c6984b6d813e2db2650c039219131263778f3698871bcc8a54bd38fce41425d8c39f22c5121e24390e4855b0ccc59a41f5855a07d25acc2ed1ecd29661028f5e94ab07ec71b4a5189fe158c2814a4d80be004c0088015130929266508a44805f030c0174a4580be004400a80131d0d290602f8c42947b004c7f14a35958a2c3c7b88ad494633d841a84a2d881621da514c32b072e10f41c04a2581960da24f2c33910912696066835092b70ed442c491b8666111c1c049138656045c1cd83849207005c07c4759865638f43b0801722b10ef600c8172814b2d445b640a38cce318204bc0f507620daa043c3ab06cd02161de885881070cec424407f91523df2031c49b1e5901860fd822680bf01fc52c80971146018c51283a1120629543c5807f14b20294051805f086e232423b405f810601fc52c80a50146018402f8425087a11da041c90314aa1e2c0318a2500fe29640428083010e0eb463788650c460fbc71a8dbd0eb1240e04b807f14b222b452647218c061702050c29f0edd025e0318a25014a028c0508a55012e1c841d6848111930fbc432472180fe29640438085010642946c38a5500c6289446483b70e4228a2464c0a50146018402f90ad09011c8604b807f14b2302c48188648143021c042808319be42943908a2912b621cc43b877707de0282390c063144a0e943904727847a0e02390c07f19b905061d8860301ea3aea050c07f14b2361c10b90e8812f01fc52c878b1b862932031c06314aa025c526807f14b202140418087115a370c0a080a1214905060318a5500fe296404b8a4d115a370c05280a310ca0fbc69140a1a2c2219451883ef115a459a031c0a1012e29340318a450db601fc52c895b1ada227c43987770dfe128c46440a18142256c04b8a4d00fe29640508063148a35b46e2807f14b21ddc69640a194aa28d404b8a4d00fe296439381411a22290204bc063148a1b6c0508a550f161bfc2518141148201fc52c80850106021c3908a51012e31bc3118627146a38d42e280ef12261a1c3ac49138246020c0908c5a812f021c0428083214a028452a8063148a1e2c36d86ff012e14bc637490394620fbc8b34097828229040508a5500c629141c88ea921521b6c3c586ff012e269402e89551206246c38784850959240e0508a550f16018c522865b028229041c88ea9134a025c854805d12aa33b447b8c2704221b6c37f87bf0f7a240c256848511e708dc38940a180fe29644ad80a114a2227443988f30eee018c52280850106021c852865b226e28a2194c0171225028603f8a591a6a01fc52c895b0142053e4518c64814301fc52c895b147a02840318a450db61bfc251895b0246053c02f85c5065203e2053c8f7046d02860428083010e28d44f287b30142429448d8777014d246e0318a450282290472e8809101615e41698902814f256c6ad80db0ce21bf41aa40a193ca1ecc03f8a5912b60cf451e8063148a050452086db0e1e12e472e8a351096048c05380a117461bfc404880b193a128c2548579055e094c10d84fb1236183c4ab85c90981279603f916914b1240e0318a450282290406d818b13ca025c4d2865b1746086481a904711ba07444bf4063920628b40318739149a1d6c6a64971802e0804489c1f91c791d6e1958b6080c71c84489807f14b2048c03187dd0fce1d6a481c07f14b2372c03f8a5912e21f9c3a68913146a036c0a08a4116b2048c425839100c61d0439c8a29149a085c7c491cf06aa) (ReplayFast.packedGroup 6 0x4c1697c930382122ad45559301a1b22aba97fc33525d603dc1108070a5fb063c0b952fb8ada20e297cc10915654bde27885c0985f0c7c61740fd82a605540ca80fca5eb1b8c38852f39582165c56852f1957e1b8c55e52ef8b2e2b3a976cbe110f54bae90892e9872e0d9a973caa50b2e2a8a837c4f120dd4b965878b011a4a2be2971c4310122332400b801b096e4b860368ef8a5bf332430f52dd8e06370454c821715054b6e22d845910714b661d69100a5af230c36652d58f024552969cf1b161d422e8458afea5a32c3c56392a715e14b3e9678aa0a5974b2c58752cf95164b3610b8702a5972a2c791915515414b261b3836d073603ea963c3b306cd4b165878ad50cc62bba961cae70cc62b32960cb0915a2198c57552bf96122bd46928afc99f32c1c67c8b00a57b2b5c5788de7158d4aee569866315d94ae657e8a8522b62a6a95bc23d04114ad66aa8b00a5670d9c1b683b101f54ac636e870293cb1bbc4f252af960e33fc58052ad957e33fc56052ab9fd229e2954cad119fe2b3a953c6270b594a9620a8070a5470cb47e652a18c72230c885529f80e2144c79950fba29243ea719c6451c654a76036806f08494a6e46190b8a53308cc3e38710a49f004c92750bf918642fa94bc78b0e014a561869293887211fa948cb5d083a192431e89f5086205bc947c47908fa0e840f251a1865a4682946d10f1c4e187a747ce8f0b894a2e887861f1c4e1712944c7d90fb63d7a943cd6b15914a1625784fd0a6a128290bc0712422485a7f1c21f1fc54a0e2a19210994b164c6525281864e211293fc84706d549f6111836ea4cf24c4180523d82fe34c2914c0f52331489e66484fc8d7f0cdc19a86bea3c73aa42018ff29e8f070c19983ed1d720afc15147198e322016348868f1e8e223c44588051b96211c52248058d221a3c8f1824d100a211c19a92670e6920161268389100a176c62451e3866e0044126914a9e8f1c6434786911e8e047419b8011089a478a7a3ccf70e321a1c34887f31e8e48f44b94719a44e1c646545227802e33c4913844d089e48fa913ccf1066e226c394914a8e331c6444d92291c9e499c2f24719889a113c446923d247e1c6404686ed244e0dfc39a47199ff61c6293dc335011149e608b83a1070d00363f2800ca4ef17a4872527584820e22939c211118d49c6226844f002949be2e18ef301f149b61208386a4d71d042648b2aa4d30c341395227802a1344913526789aa0102914c11f245120164028389229648a49189261007920162278804a4cb047c21d8388a497135c21d84392495498e9188848a4c3135439a525f873e485292ec43107cd496e79c847ca4b32f8443e5257978a047491852559c2a333a929c2e9107149460ca81e4a49f004400a8998a49b10ec520832b072e10e47af8384a497004c91f52498fd61fa47af52478fbe1f847af491f923e239a922c7dd115a2262921c51b2319490619583991ca148fe26a84d70022010291ec24b0dde004c3f88ecea4770054008801313e11c668f68a450e3217927f5c24d1fd6179291cc41903c948de3f287e31ff548d63f6889aa4670cac1cc8ef0a4631bbc376803c9c7b38f407d806b044d48be396824d149148b6161831aa45717fc8d585c0a4531fc43f98f5ea44f3d1c2f2522595462af42708a78a4470cc41978998a4430b9c18d521f8a8e22d490f847d08f206641dd807105820fa41f28e67036e0cec31e8174a43f151c163807103263f4c1f382e506720c6c3cd82a2a43b0ee423c847b06260664038521b8ee21db410382a0a3031f2c8c052198742305290bc0f106d148561228384991b18241958913022e3e7471d8c8d1481484e4178823059d484620c841700e1483e30d861902d2144c0384c078c1a301a906c8bf1b35482e2098eaea4131d2430083a710b1387e30087431c3d481e2269102a40b22d47b952038c9e3ad2900c21f06cd0a6e14d8012a3ff0fac0e08174a3fb10242038070a3f721ec8fcc415082601c2665c885185a332a8fbc29307c945de8bb86f10de626028bbc76d0ee60bc43ec909880bf017c8bb41d980be076288cc05f2231451e02f9146933f017c4cf400b80be002a5cec05f1739404e02f90129ff7017c7fd4eb180be3ac27b9c05f1ee53cc602f8f309c93017c7244e4b80be392a7b5c05f1ed532be02f8cae9fd7017c7f54fdb80be3f6a7e7c05f1f9d3da602f8f689e6b017c79a4f4380be3d0a799c05f1e65004e02f80128023017c008401580be00527a3c05f1e8d391e02f8e468f57017c3d54eb580be3ad2711c05f1c45331e02f8cc69977017c65d4c5d80be31725fec05f17f92f8602f8be09967017c6594b5d80be2d725cbc05f172d2e0e02f8b828097017c0254b8b80be2e2a038c05f00e12cce02f8b3296b7017c5ad51f585722e828f9c34d06a21c0c0c2853111cd47c610c8ba305720d328f7c7390fbe133439951ed80be28f40088015002601043994b73874a2dca8f5c05f0c8a190403851e1873647828f4c2c90455479e1d28f9ca3cb0b2c1b6509180be00548484e3180be1a2c3468e30a3c722547008388a293017c8a451e180be2e7488051df859a0b2c1b751dd8cc6165c3138d2b1d521aac66a88ed110e47041718d30902f1bb437789808057205c015509980be005484c4e1580be0e143988e150e59))) (q (q (ReplayFast.packedGroup 6 0x15cc3fe539b821245fa9ccc6230bba4e5e77c90b8a72b0d9c1b7833101f54e4e4248697066202229bdc0190a364dea9c8c63f00e14e0e562859715a94de619783311e4d4dc66d88a9b199a2a62996c86715662b145858a9f14e20c7c65e530d8732323a975c32f1d0d4b6e6668aaca173042455192e70b593be619592ea9dab08240454e1395462b1c6a68a8e9a5322bc85c488f8736323a1bbcd291df2384c0e4861126f20ddc58f857300290dde77c8d291c2618449bc81c925b647ac76a86430b7618e4309932d0a86128c27984ef111e4c3434d8f0b1d8615cc99487710192295415d837706fe4dc41399304a61b190c0e488910d1628640088e690db2374400e488f83923b543a3888f0d36337499486d926ae04249ae8702911f223c44890bca5b7150c65b91a70036337400a4e139df234a426f84a309e213cc27793830c7219142dd864323d612c421e8e1325b64c343a4873d27220bdc9c28ed50a324ca41d191b70c423d941c253919d8210e4734924d26054c364628623084e4c343d982f71daa4d6c0088ec30a321d2c3108313073e3d940a98e6709020b2415f82730ee608bc36c8711110a2bea9add35913d13b5614a80130de63b52986c6231d823fbc9ad8a4105d24c349bc808b20a21b6442386150e9603241bb8273271f082c3814e13a3d618e43a38e130fb61f6421d917f002604249c6c32b26ad4b6e7a0938c9c273b047f7938d087242f496d917f08ae384c084538d838a0704044833701914d6e7608fef1cd200449accc6f00394cde0648088a65b3be4694854309be41bc0e486110d0a4de400a8f5f176612da984d21106d13be6984865f087a34a477c86432659494e17b9252a61334a42a184df1df216d421e85dd0c8616ec31c842709464c249ad93370e82042490893591c254c2677c84b1087a34a43218639087216ec3a393470a864844984932923154e2e2f18f650c414e267349387802a004c00889970f023c52997cd3902e54ca619a8337011933e698a8cf8a61349c4713801126f549c604881c11c4e188277ccd290a86128c66484df09de32dc8d3801909e23be4984862124e2072432f8b5d265e00542b993291abb0c5c6ae532f8c7a0724049869b10920dec2f053099a5232dc664842709464c249979386a6ef4c549bb53879a524e0e6648cb700324dee77c8620a6ef38a437f533f958a35ac56a530980323be431092718d1649c267cc86319f13be60c981c102e53b8e8a4836c9a534dec98490c91a523b8c99f93751df2109c2589376a67f110c6944ee3a61243246948ee31df2128c3598b65241e186c045808d00de0a5c1eb887b09e213bc734937b270e1dbc36c85c1267e4e0a9c3c999084e32429bdc4471a514cfe87687030f16082c909801ca61334a47718ef9084e33249848db90c324cfc9bd88910ae600549bbc65f26ed4e163a1873d0ff94dee3b883e10c3d4cfe17b8b1f01153b5e76b80109a5334a421c8ef91dc64dec864937f270a004499f910ea70b197c77c8ee326f64e1421384b126ed4e1621c8ee321922cc47348ef91dc64dec8648439166200540088a4100822f4c52686db09464dfc448888f09de13c425a85c12707005400887030dfe1e2c00e87471302085c85280f7270342f4038537fa67e186a9becab515420c7c1a752e3961a2c2c9718af6a6f7332498493792662186466e8573234e01bc8b8533199924cc29bcc2f71e9245c29bbc88713314dd6008856b1b714dce5b2935f0c314dc69088da78662369a5cec32b072e2e741b3536f90ce189c55f8e9d15814db63fd8a44a6cb4d94559504ba0962a829b5d2eb072e14dc647931f0c394da65588b0d1a9a2a729b3cab3161e4d966a68a9ea6c72a946a68a909d6f3adc4d5536182122ad2771cee31df24a340b8935f0c320f5c43d84470cbe4cb621384a326594d7e713849701194d767c48a8ca6a3179c9a8535ba61e4b4a9acc3972671434e8698a96a6af0e5c5085355917e2f1a9a9c685002a004479353518bbe17747af811d09a201029a7c3a710ad4d3626f84b117660474045534ba51a4c7c81b5349818604829a3c109155a2acc53b8a8d268b1e048ad534396021f1457c534187620da2771cee3251a070499fd31f25ed4cf611482cea66b187c0b893339e4e3c2a771c4311dc54c8e008801ca5bf1bd46eb4ee399924c2427784a308724ccc99192df1dc6186432f8573266a4ca299dc32b19454ca62139328a673042499bcaad19fe2aba99ac8b91aba114c43e532399924c245978ee326461872999ccc92612109c2519333265e1862999ccc9165e4cc630f8ee3802a004477184b6a65f197c996c88725a54cae755887aa653221c992532783223d92992cb0319fe2c22991c88f10e54c861058272a63f02fc97e53119e262192971d0d916093be677c92e321924c4298ec221059d3be697190c91df2004a98dc1e100e14c663bd9160a62b3c4c98a4ef99df21bcc9864ef9811e3be400b928d25fa4bda98bc29904114c4e224844b00253be677c92e319924c4c0e49310a62b2c043bc8b06a62718740b793118886004a987c887110a4b043dd92c2a61b0bdc177876e9df3006c25b8cc900da3be2985c8c310713be677c93098392070430e4ef9802e3be2971c43125c613c40488017221e4bf42e0530780aa2acc53b92d51559) (ReplayFast.packedGroup 6 0x9ca016c011005927764ee93a6a84303bc111802d01160cbca10402d9cd22934009802d249d5086148942301153456a0e807101da3452a0ec6f327dd345668a808b066a4f8a68ac0131a29506665b84b7199201b4037861f188a3d9478e80170bc23c4434d94158ee2024c15053a1801a4c6c82c874106ee13c458e84df09de4e849cf9415096a1a34a0c941d0c4647ac3088f49281239a27a4c7ef1e915076006931b20b21d0427884df09de4e849cf8b1d0d1a0ddca0a84b509461704a0e942100e1508e11d8208a8430ddc25194170fde0c1c148941f84820be2a0bc011282d507607694170fde506e9f6808aa833128ca0c85bb281a47aaa0cc5c101de03dc03894170fde3fbc04554179cd229340098e179c2e0072a0ac68d196e12dc664806d0c3e21bc7fd541395aa2b1454f8c1114e12c76006931b20b21d0458e8efb096a137c27893df0c4616ec8f585dd281a5024a08cb0715aa2be45778b0f281f1eec695540d84464c32a05c21d04114f7e30c85190b824dfc9ef935b811e1ff258ed31b20b23bec27784df06ee2c74322935aa81331bca03caaf1b622a6a9add3a111361fbc9ad86f30ece18849df816d01114d6e44d87ef274221249ad927b866e49ea9adcf5f1c02049a58ed31b0c36186482c84f11df612d427985c126fe4f7c3b381bf036e4e4c58e8fcca0b34c6c006837709461d2c26f90590c464d6ca02d4071cf14d6e3a586eb280a4fd46ef935aa0b34c6c006874b09e2137ca00940306ee128c82c9407280a3b0c34d86eb2725501e3758ec3001e1a344458bd30ede0bb45225405a6ce04249ae8f670e0d416698d861b001a1d2c278940106ee17049bf80bf037e4162a01c6eb1d8617745e286891ebe49243b7873505222d62a00c6eb1d8632dc25b8cc900de1dcc622829b23193fee9a48ffaa7f32ab48b08a98a69309041c08389074a4d229a5c89b27ba1862953d3150946332430c8677255e1bfc78a883f157e4a9c574531b801a128c98d93f9269613c441753ff84460d9a9fec30d08f14fee8b08a94a69712dc664806d0e824d2c30c53f98c461d049ddce2919f14c6e0068377094613c49dd931b105e188c9de93f902124d9c5568aaf1ba31b746e853f98e964fd467c935b0db2377a9fac32f16dd20be417928d27a217029eec56d1c4d4f6615f836ca7770034278837709464c6c9ec862319f21b649dd53d9905e4a342e0868d263d4c6e3a58cb7096e332403686190c3e311478e80c310de3692006c00d06ee128c9ec931b0a8632dc2dd91eb277a1d1c18b873927e648449ee93f5103a0e5c23c53f5a7e63fbc044833126ad4f762a19211196e47ac18b8747277a00341bb93dd103a11f423c83ad19d54f762a18cb723d616ec7f793dd0ede211c9ab53dd857a3be298dd3d9001a128c98d8c450a2633243a384f10e724f7440f876927ee4fcc9fa85c0a7ef077485d53f581ee03bc9088071263a02229eec00d2636311439c84f10a261d1c66493d909464f9c30d85c10cf24fcc07b80ef27b94fce084935d17aa2aaa9f8c3f507a14c6e9ec800d26361ecc3ed87d9249e4cc4600937ea7d70e2c1c3531b801a13bc26f84f127b24fac25a937f0b824f8428c93ed27de1a6c46190bb217a4c6a9f7c5e1017a3c9a9f6c6f305361dba9f5c4b7199201b403786190c3e1db43b88f1d01861bcc15085e101260c44985869aa7d31bcc14a8772a7cf058c0b693dda7ba01c29f2c071054203b404553e38bc2212408e86f300794f8630c93d10c3d4f7e30d937f0fee02fc9eecfef01114f6e98f836ca7b300349ebc7d723514f5666493310ee2187c1768f6507114f4e1c18381007a091c7af400d996600323a7d28d0e9e4f460e1931ea697187c8f0cd391e393696424871b0711003600693d123c213c427793bd0cf24d2c25193bd0cf219d49698e27096e187c036865f277e230c1888da4a68f1f84188930aa65309341c44ffb80223fec51e8388a3c34f44006837709e2137c39c87470cbe128c9e984b527aa4f5c9ec932923c24d1a9ebce29260e4f5a9ecc4a327b24ca49a38a151e163c141c381f906d616ec07b8f1d25194f6634286890bc2361c7af88f91e4d4f5e441839721a54f5625192d2a7a732dc25b8cc90c3e01b478e8f650386005c2f0869b0126093c1c38397268d4f46006874727a6230c9de93d0a7a73bec25a84a326524d1c9088397105e16ec1b453d189e213bc36653cfa5fe03bc01e53cd8c3220bc66453cb8a8618629e4cf651ae94f1e10b8a9ea78b190c65b53c3862220e29e0c68b0d1a4e229dfc01102e54ef631c8cb6905f18649bf83e38122389a006c3770e7246fc346868b105e1d1c25193bd001a004c51e801121323d7c4cb838925620cac1f1482f8dea081c00982030fca225441782f8a77b128c9ddc84926534ca419a8337011602249c389e8a7731c6c42453b7842e4ac29dad3b50f761edc57953b595ea1f1457e53b3875e0da21eac3d527470cb49d152ada55a35ac95453b1a62a1bfa9d7c2970ee54eb624c8dd6a7572b1c6b58ad6a75315d400a53a7961237445875271839249c29d2c84906760ce4793437788620dda9d1c33904514cde42386f3266d4d4e0099352a7431a2c3f68ec0a73f1a1c2ee4ee3865a3b8a1efc1c51ebd0f561ef83d5059d4d8e7098d6b26c62b5a9cec6110eda)) (q (ReplayFast.packedGroup 6 0x5c42485c1040604ec07c4d2da8d613bc9a58d2d09464f04a37c7e5115a4f0a9a5c377269551ae006933902de519419c89e506ee1d2c27884df273e4d2c3458ffaa8cb279400693730cbe3f446dc8985132e51ac00693731fa236e4a32808b094634b49e05465a6e63f446dc9464a8db186430d853702d201c2a35ce7713314fae01e803f27d5517e006945f241d50161bb84df280927964f2800d28d31bac6eb49e58e722792a33d2b11e2a1e049e349e5801a4a340b889e528cb128c82d54638672518637790d70492004aa2fc41310f54ede4ca8981276e265aa2ec26505f14f1e9e38a88a2b72a2454f915b16014db6045808d01124db2a2dd44115814e1e20391f69cf70a7c1f641fb801a0ddc19681fb270e150c2dd91eb229239ec77154598bfa441a9c3c4f1270d500e196840525b14e1e0068c6903f60ddc2e080f701de0cb425184b5229201c41f28c2b05260a5c147816f13d202349c341fb996e07ea0a4c36d02920d9a8f0c627157d0d7e12382f883f700346648db918d20d7c39c81fb28064782a2bd3b10dba50b28f0c9ed003a27a47c789e6970f082c38341fb86be12dc037806d001a0ddc6648db9065a478420283e503f6022c15141fb865a10141f28db903f62e1aa01c32d16dd4786006837719924784a148db9065a3b0c621803f28050d7e00683771992515c3a38db9096e01bc036835f170d515e0068c69199236e4251941918864ddaa0cc08b011a0224a0b5403a7a60e241cd940286bf0cb411388e303f60f941af8380a62f36fc5a951e182de19e430e50d7a62e004a5c3c32d080a435c5c348538eda41643fe400d801a47849e28852a3c3003439e91e0a807500c09051e1801a1d0c8f04f0f81263c3aa0ac6190c3e31147888f1d0d36005ca0a8d38a7bf4f842e051e1a832513c0068749260a478425a800d0e92513c1d79211142a4f7c2dd91eb06de0884a2ac08b011a022401653df89e247842e0945323c212d427885c101ee01c407784df2832513c9ef94550d2e4fbaa2acf0b1e223fbaa19c24d07015066006802923c3513c00687430e921cf48f09305001a13c480a51e1801a1cf43a184f1096e01b426f8cc9196e513ca2a86190c3e50648f0536b875e33242518c0f0656437ca0188e326d650cc1b38f1107de1db498892aea8ab00342789106a8a74f849468e2728a3024498f4db7a0b2471c6db544f801a5136278944b87463652a24c7671091511e195839d191e21240fe8a10a88b13cc55e5443979a2b52a20cb070c4e2baa279c4f315f150fe30f8c4510dd0df6453837ca87b33344cb543b873e11e2a1cc3a11e7232a2a1bc1131ebd1afe35f8848a86b34d4389543386563e743ac413b870204ec1c454318bfe4742a17c883285a1f1457c8acd157a379c573542d96022b3c5748de7157d50ae51e8f5f070d50a63398618a84f1dec4054087a422021aa12c4ef09be13c433986cf0bc607847b2861aa8472abc6a68a9aa8432ab46a68a98a83b030c01e541195662aa43138aa2a5a340bc9685403838e500aa04d2bb1619500e0df861ca05f40bc5635401831a21ba138d05f04e211f29f2c0f30b81471e28c91c686130a4418482cea7ab0a6c76a51c58a3247129e6caa90cc62a929d3c32b010d4e8616284248e171c2c44153278c364c9c2f1534d8a3219d430c4ed58ede380476a87fca69338041c353398c36187c3458e26a66f06b40ad533190220acc404532f87a20f3416d8288a637058c0384bc9979226ca773c39f1dcd23c60c888f0a1df2ba45a68ae69b67066c6d94da59eea28fa5e6cacb0c4e2ada48fc91f04352c762d881870b590a865228c491d0d003615093c5001a02446228e270e9f144c976400d85421d3c4cf874f05424f140068377163a13c426f8bcd096a4bb268ac0bd00792f369e284b7199201b430c861f10de506434593310fde4f5258ec74f05424f141bb8ec328024dfc27884df2806501434d474f85424f143a788bb10e51d3e15093c5279a2c74278874f096e3324036932f0c3d2c7658e82a1278a0034251874110f6106c99c4b1d85424f145e644f38c4e2b9a150c2a1277a13cc33c861b09e213bc87744f3801a4c6c15084f3277a0ddc58e865f0cea19cc6d2874b005a13c468a88470de6022c99b84b50b824f8407687670ed601c4183941ea66f33249a4861e9a2b00b49de84a320b2332401685c1266e1ecc68a5337a0b2144c9f6876f05224f9282cc76d05e21dca6d2d31b054213cc58e8675001a4ef41bb94010e8213c425a905900223d7c009917f249e35344ca832b1b49416637587eb27da1dbc14893e50b812c7615093bd0c324dfc66444f3a77a19dc30c861b09e213bc66486cf036e4dfa150d31b001a0ddc82c874109e2137c58e93a1283212d42798091011e1a240e381bd03861ff49a68f0b05424cdc4238d74a66f23143b782bf057611f2150c08f00e20a8407693370edd4d363798fef0ede2d6409344f3801a4c6c82c874109e2137c58e93a1283213cc788869b012614643b68771108e1bcc52a82a1057e4d342dd93e0a69b50442e0836d0c465022279c00d2636416458e93a109e5345644189dc89e71d04342802d09e2137ca0c84b509e634542e091eb0c224fa49a64d158d0a00b4a0e8d1500d6508418382910ede0bd49f180c10bc24fbc07c813b043a) (ReplayFast.packedGroup 6 0x47ac417c33321e109c6103849900360634308854309462c7c5a491c520b21ecc96f9335002a1a34138882f231a295403582bf0cba32dc42987410a86188c2519396996f3c2443a482f8d1a197c14b8b5d11064b42138c207031a184424c9059238a005434681bd25be2d241bb91eb0c860afc15d8271082b231423e4271840e0634308849920b2471400a8b4923d60aec15f81bd06ee3c2423e4207831a0ddc0068207278a150c25b861309e247ac31c83db21e20cec251827087b70ce414983ec84e3022c9e09332840f06341bb800d0666184c1f6829723d632da0c6c2070032125c24c8271031a1862138c87b0c3e311442483db1d5506368e38207092e1264112827100320ddc20a882f26721a3478e8eab00d6063486bc749115211f44d4889490a33c149a48894905f10548e38207092e12641128271092a006c00c83772696024c047882f10a21a6c27887490e7a178408b930506560e8c9b5806b01f62842428c497003213bc30f88c11e3a435c0c688510dad4d2e96f87492607128c957801b0e7a093c6c49302a66b1a143448014905f125c00c882ea657088c043484d8ae61fea417c61f105e3c74426885111e14b7e33a8679002947868f08ae8a59b4b3478a8a98a59b3c547ee8a82a54f0f941728478a3ef0c4423e51c78e8609c286bc8f11e3909c6103849704e218627fdceab27b509c6103849700321054138861f188a4caa739c20b1df109c61038499092e08941388e7309624a9a739c2710d1613bc1038497188a37e6a3780149a330c3ca0f4271840e125c30f8415093208949f08c4506ee3fec00c8f1d031a01ac755865f0036128c1388227264a34646fc42719ce623141384e738cea00541868e729ff7128c1bb8207082a125c622861f00323aac78e818d1e6f3cdc82f87390e8e0e5c9f94f37918619d423e831100293b5618c8e73873e11da6fcd4231ace5082135c30d08ee09ac17c4dd1951e085c53c4dc597a208da5bcd21327460f92459cac128b635ac568484f849a0be23fec28f28ba0b3a20ad3ad040d0d962b285731071089662291c720b20052103c00d03f60ddc20a8207044a2d9430c937316f2332427885c11bae515c5d24225840e1054112800d06ee3f446dc861f07b60d94439889d109a213c45988491b8a4cca1b2c225289a00341128207082a3f4430f83db07de1ff45b7865f09460d94232d46b08c9371610183808ffb3f446dc89e90e864c42103c415044a00341bb887b040e4dcca36833923ed081e2518fd11b723114103868b0ffa0ce479b80128ffb265c4f487431ba20072103c7fd040e3f446dc873d28a91ff63fe820786720f941038dd68ffb1cdc96f4415844a00341bb87fd082a2d9430c861b241e517c5bc816f07ba0b246e29449113537163a18519001a3714379946127a937163a1851901164e146fc876e882b1ff4112800d06ee45dc6e28415082621cc038889d109a22cc29b93349b8b0ddc006917706ca1ff42518dc5280a4b326e2c377001a45dc6e28db9269637e637594549b8b0ddc0069177044a15ac703873d07b221223fec00d06ee21ec3fe920f13cb0a5c59e47fd86ee00343b587fd1ff600fc01e93870c3e39cc4f247fd86ca0ddc006876b044a1ff46dc861f28aa1bac4f2cdf90ee51ff630b83e70e7a0ceca2a43658e86089611289e5001a0ddc2518ed522ee0d946e290d71c0e36e430f8c45011602341ee87710ffa222c4399416a1af128c9a5853723f245dc86b92cd9ff650626e2c9e506ca0ddc00682251daa45dc2518dc51c0e21ec6dc94189b8b27941b28377001a089476a91770946471c6e28db910a61db4445887d2831371611289e506ca0ddc0068ed522ee128c30b887b07ce0ceca0c436586ca0ddc00682251daa37148bbcc430c2e39ea6e2d177108e381c6dc8dc49c0f211c30b8e06a2ef4d2c29b934b0c2e0ccc1f68297081201c21b2c225001a0ddc3b5874706c939ce42383888ed70ce473943659daa089400681fb06ee128c1b286d9108e0f941f38eb90ed605c48bb92cd13290d9626f84f11daa0894006837706ca197ca3285370c2e33241f383e90b820cec14b93ef1e1601c40f090baa1af4d2c30b8e7b238e197c1ec83ed052e0a74038819b19c6435c9ba4ce3930a0074631899887b30cec1ec808b19c551966dc876d1ac626629c3c61716d54d2e30f83dd0ee539ee19c8e7aa1af071c0644ffb8d1a0cec0b8918f26e93b5611289e5001a0ddc2518b650c32186c907945f0a3205bc14b84df09e2435c3a38ed507ca0ce404594169dab0a5c0b78b6516f20b247fd8ed50de651527fdc16f273e3fea86bc225001a483c14b89e506ee1d2c20383e518fa4e8c40f82ce844b089451c800c9a5b2a043e28a82844b4d2c3a3822488cb2c0c6e08b0e844b34b40fd800d270e3f4430f8169188a197c9a589e528ca0ce4714837709464b2c278846507ca3a0c1128293040e435c03886850cea12d4a1744659fa2187c1ee8e29259605a462283390946101c03884b50cbe005c424820308ca50bc34280130622358c17c44658cea42fc23293d2a70f0034a32833906ee4e1ca365457840604ea9a5c00d06ee07eca32934b1fa2187c0b48c4514720ce425192af26220fbc1f28293053201c400984b50d0a19d4a2b546ba76a220a9a5c3390c32186c664816909e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f14714878125ba35647078d071ba20fbc3a985a504fe211418e8343078a2a3421883e4a7df17a42ee50919c1e42445c653db823a4f562638040a78b49341c153bd872629aa9ddc0ef0b8933be6778882a76f18c43178ceca75b180c58a53a9821e00f29cfc6e50e1d4e662f284e70bbd4e5e044808b072e50aa6efcddf130947de07b91f6a7230fd418f83caa71f0e3c1c98a5ca70f18e4a1853858f76202a9b5d3b511094d8e20382c107c94d7e8fe925d866649729a5d1eb0c354cfe34590aca66b1f8c41c52c982de004a67ac33b19e9485e19983eaa427146c250876d0ae2214a8fbd1eb0b89476626384a0a34f186c30c81690a1e01c285ccb011b5a2c1a848c62320b7141430c419f82e22d9487883e70c4247ac3fe819f0a7219727f2d1eb1f2317147f285bc9eef1ff47844b3d88622cf2593cb2701193c2636984f50da132de1d6921697d70cec4ce4b7980224242417c7fd241d16a63ed85a88ffb18ec9c8471d8a321f643b646c5886647da35bc6390b7913be8fa8866892f43c48f54495841a07de190823103ed105628a801486ef01bc7bb42078cc6279a0fdcc2b07d60bbc151418d98423412006c00b0e7a002c103818d0c460ddc25181fb1cf246fc006864320de4ab2006c3770016081c0fd8e7911364f743f8871d112e46fc881818d0c46105400691d90962128c45786b6882b128c310816f2711104e00a816f0c4107ee005818d03f6190c2a187410e7213c431e8413001a12543248207092e18847b2801902e62fac5ae862309464ab45a482bd2731104e0c681fb0c862d7400582070a86188c25184df1992469c9d784f10e72177495641fb8016081c0c685430c460ddc26f81fb001a006424b862103263d940b98071036e2fac2098b490e720afc15d84ef0c721052277c4a30e822fc49b1441389be125c31081931eca00640b98beb0c4612c42518739255907ee0c6820706ee104c8f584ef0c2a43c4417884703f513be209800b040e06348f58623094618840b884ef0d8a126437586ef20b51b169d7933889df1ce40054413831a150c26f800b040e188c2518cc9234e13c439c85dd1df64cfc31f8071275e0df698a886283f70a5c1be400b8d8a1ad40fd818d0a8612dc10386c516ba13c426f862306ee128c005939f237e4ab45a482bf114621d2183cabd1ad62b32005c1fb199206342a184b7040e1b143108649003213c48d384df0c46128c183938b02e6024400588532559002e0fd8cc9031a150c25b82070d8a188400c8649060e05cc047863d09be13c49c58b5d234e188c0058b49057e32da005c747096e006c2518e29054a42e40059013271e484a183c1fb199206342a184b7040e1b143108b5d09de469c26f837708264ebc0b78b790e961fd42ba8015060e1ff25bcc1fb199206342a184b7040e1b14310816f16ba104c27784df06ee1d1c43a881d1f222de2362c1fb031a150c25b801909e213bc66482071df6188431f8f090d8a05cc0db88af0da91b161bb818d0a8607ec25b82071df6137c78486c50c7e01c46648621234e188c251816f275e4ab496488ab002a1f9444c4f09831a150c0fd84b7040e3bec31f8cc90c42006427884ef234e128c99a8173012206dc36a934b1e12214a9a5ce2911864ec299ac18d0a8607ec8d38dd6986f22bc65446c5986e1b149cf53038d9211f286bcd6b157d07ee0c6864323d6081c2a18377094607ec258800d21ae20bc0b8941906720a4c968d1fd07c9435e32191eb21ae211c37990f102e25062964c7e3113220b42ba50d7a3d60a5c9d7861508c907ee1bb81fb040e46fa1ecc6e30e2507ee0c686430c460ddc25181fb096200341ec93ba87b708eca0543d98c8647ac1ec88470de643c40b8945487b34ebc14b86150a320f6c87883d907d13e4614793a89e6f010401e85e296d3198c567482f8c420f6c878833b26bd07ee258818d23d6150c1bb84a3001a07ec3a391fd04520ccc1f383e502e20a4c9db4229a3fa0a5c3b5822904e10df68f587730c2a20ba138c31723fa0b3a103c207031a184c2a1837704e20df433986870d0a1a249a584f109be1d2439e85e11ebe2da435a865d00d606740cf9305073a3bf25b4cb6916ea2d725b4c65d033e2da26fcca85160e2abc54d8f9114d911968fe83e886fb081c35a846506ee081c1be8271031a150c6fc865d00d606640cf90d69bf311940c691eb06ee184c41784b1289d119610384650d6b22d4657446584e2081c0c6854306ee119478786b5096e469c32e801b0e921cf4035939d05463f4c98146b588ca06348f584b1031a184c1bb86b488cb09c4103818d0c22197c25193bd09324b7c82c873d08c91ad600683db21e20cec78542718e86081e1388df90d0e081c99a86b5093212542518f370cbe4c9444187b3213d3cde32f946b264937e60c6934b0d6a09c431184a325592dd62098b748d6b32cc35a48b386564b2235ac271031a188c25186b526711ade99f88b3199a50b235ac18d0a864d2c35a865d033e0664103861306ee128c35b86870d122da479b46b7a6961ad413882070cbe1adc345868d09de37e235bc4a325a21ce4a1746b5a69609c40c68623094619cc956818d0a8618fc03886b50d6e081c96f827109460c2c41c87b30cee197c44192d2a69712c410353499c1e2a6299cd315238f218c95751c58c26) (ReplayFast.packedGroup 6 0x298433190aea8ef45ec36d948718be197c8379483056630b4a0f8acaa0df199c334862711de3d8c4338cf192d606044dac57f0d610ace8088a6681a7523c36d948718be1d344008cf114a64b145628aef0b92199c33480d3164223bc6ee805700b627f410a82b311b62edc381826104b251dc2548045045e40cc4c189b5153e033c19583970b5e0e143518101025d33c683783cf22f6523c36d948718be33c455d86670cd22c844778b5112d618b42bf8867292b06043584cf1879e45eca4786db290e317c32f80d32906221461687b3283e513c56591ad03462a54a4985dd09ea33c2a49c3970656132c263924d1b0e4f4a678c39706563b04678924d27a628163788a04a16f17742ef84cb098e04749f68f3681a7523c36d948718be198c333866901a642dc6ee506f813e026c5198e73947e189c358482f8b261b6c32f8b451b2e20bca2e8e7320de230c908948b103e1f643ed8e6929230774691548f84661f3c72e547d8a661bfa837c59328ba523c8374e738b2639cc1c9947d144539ce739901aa91f0f3c34f865f29062214a46c7b32917164c4618f770f3e42f27bbc07103c23ddaa44d211065610c48c883e5290b0a5c038547b852e3fbc5a489f0a8bb1e74289863b0a9141be8bd8dbf079e317c34f86db28ba22143d98c2d1466521c2c9906f156e19b45908b5102ee3ad446190bd0ffa51ea837c8850f66197c837545d94661b6ca438c5f110206d450e870f0ab631440408d570b96251c4228327085945ee3ca917b1bed20be36d948718be197c3a68801290220bc54f8ac5278e0e3ca2e915513621c0c3d987cd0a6212a483789830cda2b52417c6db290e52144175487807200dc38954858d3e0f3ca4188850f6630b436d94651b7e317c32f941f235a41bc54851ad8db651941e78c5f042e33643818b5119da239c254895928ee3ef48d688cea9071b6ca328dbf18be22040da8e5d0e1e00dc2ad944ea90328aca3fc38f0cdd513ea0f8c50905f36fc2c986db0cbe2a3c6e88a33071e4554605917d0e061ddc551944f0f66230c85e882ea8fb182494d547b80e2505e2898548a5af14c44314cd987fa336285bcbb728ed41be46185930bde505c366879f0ff92d164008e29168a4b5c541906f216e2ff45808af311061f3c63089cf141e291c1e78d970d6e2ba46d091d5225318ac89446b78bf61ada6cbc4a31b2e002a85bca8315e638a465990b680c30af403050b7957e2c044e78a0f148e0cf4a3284ef15d2291c50789cf18c2221c44187cf216e2b3ca05cd711a8a165c0d880b50b9e435e0408d57128e0c9421644ef9a22189c6d0901909dd42de339940aa0df4b5c5798b451c5232cc5808a83216e197c9508ae90cc62b3c2f493ef20de177c26385bd0b86047401e864125fd42de6df83cf0cbe273c5078a47157e519485b838b072629ac19590d7185a507c8088acea1af273c5078a47084e22047ce870f159e156ca0f50b7957e51946df83cf0cbe273c5078a471002435c616941f159e502c574866901a602041078231126a42daa0fc66d164251e45a8540b9186164c1e7941f0bde1ddc8d286cc81a719a406950d7957e0f3c4e78a0f148e220486b940b28f318c482a8866a8ef001c11884c10e25519625587950dfd435e55f89cf141e291c440870f2816436c255862f21ad4b5e5a2946515024b5ca3b89cb1416290c19e8d591b82383c68382150a5e062446b893f1106221c3e48f8d07fd4b5e96b947799662be296bc65f1396282c5218d591b82383c68382b50c4614bc0c4805d19da25a4a3a8b8d230219b43348acd15ce17bc2c992d6a8eb155c8825465968a1f14a3288831966289c4d78a8928e335646e08e0f1a0e33146df8c19056a14bc0c490daa8cb38a46598c19198a317c3e28e5d110651c40da855b046600dc0408ddd128e2edc216947328ca2112a39c55b0b96123c260547194a651b619583971ae5519619383c71a6a12345c254619186517e0f18ca4a8bb085c1c78703095226c4a2e4983871e23bc4c1879900ae47c419189b4a8bb28743878711110622142ad81b5194234d481991aca85f164c2f786cc968b32cc5a25405998a156c6928dbd1a1230640da82df21b602047c28d84a7e716f42e286031f992d165a28a1b14a62be45808a8926862a7c4418e5d04664fcc6624b459c522d142d19405148e273c5798a991506455410b838f0eee1e5c3ca800d25ba302c4d88aad285e2b3ca2787b328ba517c5748ea900ba2824490545f9186164c2fd863927ee42ec985910b0b7e07840f1831126ea03e2a2ec65f0cc64a8457454578c72442aa27c8830e1e22146508485289b2534256542fa2aa1e543cb8777139e283c5238801285e1ecc3e6941715d23aa47da805d238219a4a24c96f210150be441942f0e1d501671494050b4638a43e292dd1ab2317c7078d07171a14bc15a8189090e252c4aa896100ba01dc882542f8972197c9f753f39832156c0da88cd17c52d1671493f3148e283c4e78af315322a0c55f838f22aa085c3bb87970f2a4b7460589b1095207dc574941f159e351419083231a962d12a0fc5c9282e1ecca0541f78c4e3aa480088eb11ce24bc467828b03ed505e46185930bde19cc85e87fd0d99502e441870f143a22142ad81b501a631427dac7cd1f694fce71493f3280b2a0496a8a96a7e7)) (q (ReplayFast.packedGroup 6 0x221c213945d1556406419583972422188c82f8f3d1e72336a40ec801168a034c6788207001a205440e8a8914fe250c0848a77173b47f41eac43107a9069e44188870f66109c0d34943944e27bc4d78da122f636fc63091d5054e47dc038481d90022d140698cf1040e003440a881d128528c68de8a8c928704244008cf12902220c44387b3084e250c0d392f9291e1b6ca438c5f1955069e67891fd2306069c114876b108e0cec772920f0eda146c7854943952a2aa410b838f23fa460c0d3831d1461207690886db0e9a317ca43948f18c2221c213945d103a294c5778ab30bae0cac1cb8b9d1286417c79e820b039a01c45d18ffd22b920764438c6122f60f3c40e8da519570f3c8bd8c611b42475240ec42728ba28fc5548f8d02ee0e5c5ce8071142a0af41108b4913cd205600686b6840f2d140698cf10cbe4a8440a92c30bd2081c3cf91eb26961fdc2e04207968a034c67888151502197c95092c30bd22b9c334866715f200341038aab02122d3c9d68ef30b7a29a4038862307260a9c43187951a0a403c1058b9c840f003432f92a1258617a4678820723fa207440f87d90fb6293465585de99e31e74289858f096a19042a44815968a034c32f88150f3e47ac9a587f70db6365c2e24815801a2d14069865f254220545448a7f0cc629ec2f486690cce289c4f789af22f636fc5908081128e33c453b8b4f16a23bcc153807099e30efc10387b3085a221240ac00d0db62d14069865f2542200462f9487291e39cc6788881143a1c3c25c8815079e45ec7da8a3f0cc64fbc51b4fb58ab606d40408ddd128e2edc21694731306211462883271aad33c636d948718be2214678810925f252045468aa9079e3aa43348fb499e322143d9948f0db6521c62f865f19b6188c8f582a71fde4a7c67892fd813e026c3588a3ea53f4b142f485c3102a03bc9ea4cf1910a1ecc616917b10ce4a7c3348b2111de33c45a8529f8cbe2aa41fc8b511642068c3368acb0bd242da739d1fd040e1ecc442842707ab0ccc8c14207a3fa197c10381a7241e0c5c14b8fef2679069e8fe91eb034e08a418b83d499b7186c35993bb0b8a4f9c97e48158cbe4fbc96242078cbe452419681a70d662d949078ee51fde081ca3d41a7a3d60a5c94f877081a72d1406981a719662be455e89cb1416290c400881515ce13cc6d08d111106221c47687950f2e0b8c8ea4815918639cc9c08777104e20544438865204a336a9c0c8c30b2639cc33c8675110629343d993c2834f32cc0d352a58c4616b4354852927024a92a05c01121314e063e693578a9e1c3a952c62316ba16bc35586a9054e43f294fc61507d546b62c78548a33b460c90592a49cff404c43d41a781a62d1440081a7135e27bc5138a79151239fc53f8da122f634446df8c610f2e475273fca790db6164c4178a2713de26bc44187b30f9a1f3ca4588870ce6502c53d41a781a646746d2919d01a620040d389fb158a26ec55d917b1b420f3ca478c6123a9260e5a78f8c905b25ac2bf41a7a33a1b6c0698b451002220c3d987cd0f9e317c6cb9487110e502c0d3882d00da01bc290879d0a26163c94f8549108e188c309898315de1aac35491c11ce9260e44384270db6521c62f83cf235a219c27783ef07ce2aa41fc8f8c905b221c21386db1b2e4e0456a86850d1239a44168a9f25f2196c8fe829d0eee31f2416c6890d0a39a4188842724220e5c19594931f3a2fc423c804b0bb220b427d41a781a6467444384270db6365c44187b3168a069c036806f0a421e74289858f253e152442386f30de2188c3108227130627a40cf80bf26ae4be24c1c6db18be521c44187cf0f9a221ca0591ad10ce13bc1f78a9513ce02fc1b641a781a6467436d8c5f290e220c3e787cd110e502c2138b450e9a20049c08aef15aa51dc54f92f9278e196c5ea87770a6212a41148983241e069c73f5477884e48441cb832b20be3e745f881b91cce33ac30d5381910e109c36d948718be45ec1e791ad09de2a54a2e8aa91f1a27e631889f8a33b034c5a28593105e46741c5839328ee19e433a88c30b26220c44387b3084e4e0431f81e1217611fc3048311205151de2c9882f28ed46765a28593105e1b6c0698c5f290e521433986790cea46744418c61110e52343d98ac522f60f3c461938102ee3e34551949782d24d7a9c0ceb527015236a4786db290e317c4418c61110e1ecc213940b2476230c188902508fa2b548d692111521467604c809d146628dc12f8597233a220aa42cb450b2620bc0699477a91a220aa2ed149065a460e1f383e502d25212069ccb301a54576153879881a7197c5a2880101a6290c50589cb15022af457c915d15ce13cc9618d110cce19a443387950f2e460c689900f07264044534500fa01e221416a82df04b1344e10786fd0b6616b40c28d12a307282c52188ef19e234128aec65f1ce7164c41788c329161ecc40f87d90fb62214526842703ba11f48c186d2905f1e74006945c860f2af4255862f060d034e5a2880101a626bc4f78a2714f22a244178a7f0cce19a4313917b1a2236fc3cb8b2111de41bc5a8896b22b920be53c85930d3e289c36d865f1b2e5174461948b1eee1ecc15394831109034e41786db0cbe2d144008d9701a60e4c8578e73258a40445384e73a91e0f3ca3b809f013639ca857c65f1576) (ReplayFast.packedGroup 6 0x2c3c57d86db0c4619148f58317082e365c707886316061ddc6d4931d104a266298ec39714294a86950882381a609c455a8b0f158e208c57886272639208e41180d304e22ad458787472755527e038949d84463be29d5c8c3158e2bec36d8a1f13be295c5458f090b26078c3668a730bde2b5c817884528ca0f3c19293a32756353c25480d929134b3c67653a38db62114192832728ca18c4676896127d2231c6e089c09047034c1388ab5161e188c4118db11541208e31180d304e22ad45878823263b219c3a38d1395e22b1c5a78afb0db651944ef8a5707ee33b44ab8863143e2a2c689870309524b3c1188325143a31548a7855d0b2e1302967cfbd2502231a411c7470ffa0c5c31d92111186188c0698ac715f61b6c2c98d2303c60774363804b1b2e13ec25c870f072e524c3d98ad72616353c06591de8b5312e462a427181a62bec36d948904e2208c2d4528b872229ca411cb65293e1acc8fe89990f3a208a2d4c747259509c60698b0f0c464a2c56391eb0c825274203879f052e16a467a8271263a266410e93a307d54a2e31180d3161e35fc31180d329120efc5878afb0db64a2c5788d971c1e2c0c0fb843124ba1dac0c981711b524faa0fbce0f0db651945508a1f13be295c854874715164b3c10b84a9136207daa44c3bf01a62c3c57d86db13be295c19e832d080a5224a51949f1e462c0c9508af110ca1c0415a92d31c1e14bc3168ba0a9472bec36d86230c8a47ac6cb8e0f16064f0c75a8297263a0faaa44c405067a0efc0698b0f15f61b6c4ef8a57158e5224a4f8f23160651943808e0f1a0e528615a8631174152260698b0f0c46383c58184050862522492e876b0a8e05c42d48998a517188c587928b29394fa625485a5108a0c9c19288c6a63b18540b893e91331336e30c85130c361acc0068cdb103e1da42e293bb0fee4c744cc549f96ca1acc4cc829f06721dac1f581c102d23ad438e549d9e46218aa4dc71d249e266414e8cf4a51718fc3fe8eb525160a5c2d487d90fb633d4927899902de526619c83eaa5170a5c2d48fef19ea26627f6c1c91fd90bbe17783e6a04b0c443ed90249c47524c2ee4cc7851e0f921b9c643198e0dcc4398c5d1c46064494554918f4e107443e50e3802a438a7e3cfc71089523600b80faa9170eac1118272810736340415485873e52063938d871dcd51ee554831f152951de46c895f28e551762138126a7df1e5c38093e7856a2192393c3350e4d4f56080822f024d4f0e28d8da902d2191430f5381868a16c24c1d0ab13054cb618a83ab082e230c23c40d38e8e034a95bc885045e109c94fc32b0701490e14b8cf519562672907c40d22ef088c9d3515da34e265a87dc08d0a3d41868548cec8e3b1bcc38e9061002542de00d86f1248541863ed93ec9eef230c5f44da98de2146c2508da91e653d0e5548db1152932ae10e8295059d310e1db81e3090120be378851b1401208e2898c42902b27b431389e68d5b0cec0cf9061002116a6378851b0e3a16a42094419865a43ec03841a786724ada069ccb301a61ab4069882f15622c2c0d3882710461ddc3cf8eb508322bb40848d1112862b0a20cca8715ee078440a84191a4520be06986ad034e32ac75a481d96ba0c5c94841a79966034c0d386ad8d5a2bdc73b8afe8d5b1ab458548158cb62a72356c65f15ee2bfc114c7c52121069e0698a87103a2a7411486ad034e2ac44178108834f034c40e82290d5a003440a81a697d705bc878934a8d5b197c95094090bd24e6408f9289216d08a6069881d153a2c2c57b86db150e293c50b89d710022b0c1148beb15da189ca3283cf0d593bce0b8833b033e30341f68689053a0042760c6f306723d0a356cea918c2220c02e8b510f9e25bc590857f23821ab25f5c81d01a608a454e8a87105f221c41788cd156120be2c9882f23fa220c44387b3084e4c2ca45917723060c4496f8bea8453003432f82290212502455882071d823bcc63b899d18861dac28991fc98ef0cec0cf42298cbe2a745858593105e230ca458f770fb21f6c1148b79156207741fa8f09194a188c99642299de608a240ec0d3001a31dc67893ad0d6e457440e4d4980ba2d444b78d48a3b31f3425f870e9a932c842bf8d48903b4844443842706560e5c79e905f06d207940dc92ff011e20728aec6b70cbe50242f482070b8603bc7dac6971e6d39ce50484ac98ef034c585800d15ee2a1c5618fb518ee2ac47398c61079e1b6c5769465149e285c4eb8983110d39ce0698af7150e2c2c56186db1f6a2bb41e7800d18ee2ac4a328a4f142e275c3338669291e2c845a78b5098ef0cb4202915d18ee517459683e50a2639cc0b7829d0de21c7400a515d8cbe50241038ec11de6517459685131ce53b063ec858909963b027dac59311863ed433c867516f21f6c9e14fb58b2620bc90888c31eee522c18b87d90fb652445bc4ef3888a110c5bc4e73988605c44ce4b45a3d6483a412c2952639081e378851b23b1034e0698bfd040d20761278386840f2d1406982070f3e208c4128eb523d620744a181091ce632ac5554e73928604243bb86db19562a348aa8a76995705a4204925c928747ac8fb80f725ed20762fd86d7032a40da103c207168a034c678800d102a20744a18109034e2aaa4a1caf915ce272c5058a43001a4eb444187b31b42))) (q (q (ReplayFast.packedGroup 6 0x34c3a583ab010e02d40cf88d121b21e2c2bf8a431416272c573885d110e44c44318865084e18ac1f7898320be2aac7338c2a91a32be4319d2c518c515fe86c878b1cde13be43186232949067e52589d314262c1c57a8aeb25822b4436d917b1b424fbc8ec8dbf23a902d60698087118a4b8c3a5857f0b9202d4277863312ea43643c58a97073e067a319c85d0db61eec86c8aef14e22a7c33386690722397462c8a531436094444282df21ae377446f8bb7008e1304a398131090a444a2bfc0d30e96021c46280b509de17dc84e857f1f52045c3428689176239a22bfc3b721b21e2c54b819f833e1a143448865110e29341f7842727f913be5758a9b0c6615fc27746338bee01247d481171ade06f434285e1176200442638013008113be57a86db160e284c4e98a4b22f6365c8548ea9110651ac4438c611f1a1ecc10384271d722aba05ac3ab016a13bc31988d112eb318c57c48d18bd21e2c63786230b8216f443280f7096a12c41f7807126f24ffa319c4ef18c639ba183c5f724520c1c258937889df292c4e98a13160e2bd457586db09de29b48bd8da127de36fc6308d4889df2bd436d8a1313a6292c19e917b1b2e13bc9148ac0816b02d42bf863310bb2be4573878b0cce19a463786a10c5618b4409880910ca0b5c1588d048c670eac3dd92b7189d15fe52589d314262c1c57a8aeb14da1b6c333866922f64fbc6df88ef12d633b42bf862d22a102d632f85f70092336c18380b51cdd0f5686c8aea816b1b6c2fb865f016a365c62c8f2f1af102d657a8aeb1b7e02d2183d229294a4a0c96c40b595ea1b6c5838a1313a6292c091917b1b2e48a441193ef20dd02962ee84c7073e361c3939454810f034c3a580b515ea2be43c580a5010e0f5454b8af915ea1e2c4e58a430d3e218c43290a922c2220c7ff88870c460fbc0c48aab0f661f0c3e084271d8218cc53483070b4617ec8188521230616f419d84b119c518ce1db81e30c1201240ab815508ee345418692df0d650f56069874b075602d457c8af50f1602940438acd10c62194441888707de06243e187c107aa29a418386b70656002c25a93ff0f610c1e56689cb1416290c55e83071ae206c40818d05164240fc9f743d587564e1c0f1860900922af46bb8154810f19cc0438a97033f2be457a886322c2220c7ff88870c462aac3d986b3084e3ae2043c67315f22bd41d5808710c63ffc4438623084e50a46648f0a814b2be457a869f04a2067c566866d0cd61e2c4e58a0b1486218c4328189014a1f0c477893112ea0f542d1863300b63eda1eacacd0cd6290c505866d13961e2c4318865014a1f0c477896b157a0c1ca0f857d1a01021e42e8086833f2be457a878b1396282c521886310ca188c1f780a5276a067c54b942922c2144c1ea8aaa814b06244058809110a0ac443c852b0149067e57c8af50f1627442f785c90cbe282c521869f0f86388a05ac0d30e9602d44688b070f763164627888909723af413890d71ae2067c56250d7884e4f5275ec6731d7923460cf88d0847708ec93448d181a6208c05a8b070f76294c50d86db0e96094462c8c4f0972156c46882710b2e19b4434497b92f618d2468c65f1d7921a6442884505be07c446840b5833e02d242ec4b50d6d021e2fd863919b6021c35b88692849067e36d885c816b034c3a5819f0db6365c6df946b110e318421380b5073e3c2a05ac82321b2284c4e98a4b0db609c49798d710b9e21140d880b521ad3c2e33985ef040e17746c3872700813ae67608ef328a9067e32f80d31046436450989d314961a7ca38917b15fa36fc78587cd11023ae454d90a9289e06bc6178aaf1bae0ccc218819f1ded3c2e36d888527de520a75cd0d91426274c52586db0f9a3ae413893ef283d3ae632f8a1314961a7c2e485ef1c4731440d18e229cdf2bd457c8da9957a13cc6374d13832a065c1b44cdb9cde4de2434c223043e1ff48d38b6528a9209631d858d0d99208e56090d9158909c656890d915a9034e659874701a507de05880e081a7034c587827115f61b6c54581f7156a208c08488690b464eac6cb83cf263a3b942e292d301ee33c475a8da9242201c47858317104921a65788ab5158e189c689886690472bec36d86730cea19e42c9924f19b6208c42ecd970d6d208e56b8afb143e277c52b8ac7205e1b6c42283cf28ca37dc19393a3095221a41fc885c83ef034c5458b0f04e2197c57d86db161a277c52b882315e207dc2d18eb915424b2c10b838f22aa33c43bb87950f2e47f4006870327864a8456b8a091a963a4a950c6850d12526a75ccaf1077e197c57d86db13be295c19e832d080a3ae4a518d97079e4eec772869b0ad615cc9508f231b422194431862b17414a869e18b95133107de1df827101a62bec36d8b0d158e189c6cb8e0f16064a84550838f03ed4a8619684051d724a840b481711d6a36a438e8998a543101492e482381a62c3c13886750cf2230c2c9924f19b62a2c57d88230cb62a8266dc3110eee3c8c3ed930a904719d433c924f08660cb42028397254d09c6659874701a64a8441185a304e22ad45878afb0db62a2c08493ab1b2e0f3c2e280f725a633c49088cdaa5a72bc45878b4f13be295c7918b0325a62194431862b11ce253c24384ad0eae12241e2884499b73ad466d54a58c0647429d5c0d30212) (ReplayFast.packedGroup 6 0xc2654d8ac120023032137c0870c8e2f84069874b16ba0c4c655800d040e190c66d800b0c9203fc31e8cf50d0a184c30886890b2a214c4239333019200442ed830904de13ea67ac0870c8e2f84069874b16ba0c4c655800d040e18f432486430c461b6c0058cdb1e6e02a46068c411f6e13ac13785e327160c2408d85191ebd3326546839114bd310614b8cf4981b292c5098a9b14da2b041c880db19aa210c7e385b3041627541678cfb052e2aba5a3cb5d10da0c4c23c49e798c62c120d9c40b16ba0c4c92186f12425002e069874b010e06cc0058af3276a2bd41db815705662d74438886d062611e445bc42726d5055e0ab82b399be359c2828d1c82af191c5ae8be102ab0c4c6aa806984160b3c13f8b9280173bcc5738af51416290c1db8123001613d430184f10bee2af49618acd0b2e1744159810100d22ccc0ef8e85019616c42549131261e220c89981b11c4501a6a0b92ec80173bcc5738af5076e0124091815725862b3415980690016365c599883f03be22da034c5bd157a35c42cb81010b9e055425c81cd00d10ace4e586230c862d7455e82a720dd055e77983b700920acc3d08b330c92077c0ab815501e6063c6068cc885670edc024800d040e0acc43d840b17c2107c289861f27c23d940a942b3876e191c5ae8be1062632ac4c2811102a6055405f81db181a2ec452641b381a61d2c1db80491cea06cc3bb8e6a8367279c73a87bb01a61d2c0438ef3076e012415981b30c06313c4f8822f168e1de45748acf0cc63dc4444810128b906ce069874b010e39d44f382b3001a3bcc1db804902463afc2de8fdf1bbe1de46208ae9159e15dc33181b31ee13afe4f38e7501a61d2c0438ef300923afc57487791bbd0ace7798049024617dc1598ebf10f6102c62c8fff0972197c9934ebf8f761b6c12886230c8e2d741538eed290e313c62085770b2a2044354854b05a63afa7efcabf215e39da159cae91cee197c15949e79cea034c3a580871de60edc0248cdb1fbe13d430184f10bee313c1178b470eee279c5f08647282d279e3dd8c4f045e317c36d89e710f52d1e3dd8b47174527c655d8d2b156d279e1db81230c462d7415387a3062632ac13989a1169227c44f38d2b1575279e83789e693e327c49878427021e0e1a837c6631ee2353c355817f03a9279e4f38acb152a33d42cb905f9eda2aa27efc0d30e96021c7798fdf08162f8420e841f00be191c289800d0a92138ca0a861f1eca17827efce7501a61d2c0248fdf0eee377a664c5950c3e186c66491949fbf3f7c43d8086a0b711846ba4fdf9cea034c3a580871de60edc0248cdb0c8e2d743d18313189e31041178f190b2a09cc2b389a10ee13ede62c8c4109723c642ca85650c424e2c784c171011939d6069874b010e3bcc66d8e751e1217dc960946a9e13034c3a5808719b639d457e8ef31cee197c7d492c09ceb0edc73a840b17c2017c3238513001a152427a887327c211b475d4e759de639d478485f71e174b044414f099cea3bcc57586db076e012478487a11666077c0ab815501e6063c0808ac11b2e1c3c7b884b915a213ec60685949e13003443d86db0c8e2d741898e5d0e1e08bc25c827309f6268478c85950ace1dc273acef315d62a6c50989d314961b6c3e687cf1cea180c2fb8ac125822b4497992a51eae3dc443d877716661c046fb8177043227545a88107164139d63e787cd0f663bcc57583b7009239d443d8b3303be055c0aa80f302022b047b88b7315a139d65098a4b0c46190c5ae8ac10f463fbc0068e7502023dc456882070222007273ac15302aa032c0e685b30d561ac425586691ce93bce1db80490c7a22ec0f18609194e3c2433a8679252a3d7a75ec6030b793ae642185ae9d4f0b2416282729bbf1eec404857718831b6c3dd8d97188134fe599887a99b7021c069874b1a7e38a420d8d0119b534fe043841b1a7e034c3a583ab13ba35dc43d87771bbe3a9c075c20b01d53a9e3808ba3107e1b7c5218a0b15ea2b9c9618acd14d244c4441913319e6388e3e18bb89bbf106c4ee8d7710f61ddc1d580eb0416087c71186d90db6377c7ef820681d7106c1b3836f065e03aa711c41b1aee21ec20cc7771a4d03ae20d887b0f422ccc3d1841901d64f8428d8b42883305a475384189aef0eac20d864316ba1924111939493bb106c680832b13b93406323949d16b9338e82d8cde99b721ec3bb8d27274d30ae2c6941693bb21ec9a080f1166523462ca84fa8aff0cac7d489131f3a1a143448a40816b081c4cc81711de6303421a8433249d021e04380d316122c3c57d86db016a2bc43a5857f15421e2c4ef8a5713ba309c10c882890bb28045a241a78de60a7c0d3482990ca0d0c414457f95e22c24587878b15f61b6c4ef8a5707563e3c94b820b18e2277455a8b4f0c6e31bc432862b07de239c1b3894f2446120c256419fa3be47aa05ac69f01a6021c5848b0f0f162bec36d89df14ae277461380b5154208640cf40b5810e2c3c57d80d31612309c4ee869f0f161b6c50f89df14ae0cf44328863056a062429780b52061067e432886307fa0d0c297916f206102d64328863056a18c45d093e919d9021e04380d3016a067c2bf88d121b21e2c52189cb15ce2a5c9618acd1106221c89888631d5242a43e1862b19da34144ab81b10ba217542ce84c28aff)) (q (ReplayFast.packedGroup 6 0x1d2c03480ff9cee1eec32f8ce280d3191c5ae8be106262bfc3bc8af70db61c0457f8af70f7601a2005c0a715ee034c58287bb0016336c54e808702aa03fc599864900be055c56182d92576220a16cc7bb0bd217047e68cee82af05dc3bb86db149e285c0ab8ab11eda166c135c6db04d503fe043800d01fe06ce32185c514724bb428993e081ff029c57b86db19b62a740438ac301fe28e455881b3056509ae5d189d50dfd06ce27180ff8016029c561800d15ee034c36d8cdb153a021c3a5864716ba192407f8be1062606cc6558ab104d60ace569826f8b2e3db2135c207133a065619b811d2732184c0644155933e021a053c0d302aa1ddc0538a0b15ea065471493b515e61bfc404880b19be359c44285290aa621e4882892b16d9065666d80a7152e002c53480d30e96021c0aa82d9133e09bc55e81951106197c961861b0bd227c20cac087014e034c0aa874b19b6002c16c8a9714d22bd44cf877715ce33a41378abd166605dc5058a430f661f0c159883f0dbe0c2456685e90b823f340cd81950c36443c30f865f0d121d944438a4d084e09aa184d13319e62ee2159ca9715ce33a44e58a0b0e02365c37f82191dca17149618fcd0c36443c34d81a31e7e42cc682426f95ce2ccc1c88af51396282c52180db03162d7c5558b5b02af05a492e40d78722036c06b883f1082249206bc7010dfe08644bd40a781a61d2c0438cdb0016055416c877704a225049da815710d20c2413785a3132a029c159805914d637dc62c839103a6035c2428135095a011c470895484df4ed436d8251132a029c02b880904de18a43508e77157d0c269da81570612303494684f113e33f342e0486981a6021c66d800b0e96055416c8941276a055c3bb82510d3e27c4053c86900b22e8c405880918b2313c10882d30a9e15f4053896a93e30c2445d85fb206e1adc51694529283034c3a5808719b605543bb8251166605dc4f88941132b1eec4348c5f174637dc776880b1f06313c108821905a62d024a0cc4101a61d2c128808719b6002c0aa8777166605dc4f886db05b2292c4e98a130e0208446cb8df7128217147728fcd03364b04568861b221e187c50491d90d361d948a98aaf1eda4c3c2cf8f5c92831ddc536870104320e4450989d314962ccc0bb885f1582265425589d5077e23ac843894108013106069874b04a2021c66d81550eee2ccc0bb89f10d3e3104434c7bb18be2e8c6fb8eed1012316410c852910d1310634f86db10be292c4e98a131b2e2e8c6fb86b704322b044bdc4ab13aa01744bd900093e31b6c54d904d145626cc4cf8a950e02202c7ec8c4f055e327448f48698a9e3e6a16cc77704a2188c3218b5d0c7a0a9c3d18e2904de27c454b426fa76a09bc18482d9157629844fd8a3313762afc0218391154633fc6748bd90bae3e0c67d8b5084df4ed454d8a2b152a2a645478de91a12337c4058c5928d63064898910510f224ac65041558016336c04380d3001a09bc71493b502aa21a457a82b315e521a69da886902ae303462085c51f9a186c32f8ffe98834ed4620877919be202428285770a924bb2620cc4f290e4ed462f8a6b15d22afc1c882d901b6062c9da8eed1ffe4dac89886a10cd20b7c9989046981b4ed41848ee51e1521a645d8cae86134ed46068ac082af2a6c1598a9882ab034c13793b51c52002c66d80870e96188c321864716ba18f40aa8af502ae2bca0aad3b504a205544ca830905b22aec4fd8a33157e2a8c3bc831f19fe3e4c5ec880919d212242eb852928990c2651589f318b221a46274155a76a47e40aa8043181a0b6662f8eed290e3164627830914d61de467f8b931cee30648008c9d09520b648c34c0d9496274c5098a6d15fa0e44a02888286130e4406d8cd5031640cc7ff895928e5055654d8155153109be006800b19b6021c069874b04a209bc54b8a69072227c41848acd18824bb4036806f0a263032620cc2b0d6e2af4608859723f62aac18f8f6d0df63642184c0d30e960944043800b04de336c54b8a69072227c457a89cb1416290c0068ee5157a036c0c5830915ce2d7c51c8aaa96bf0e4418f8ea5169633ec8988cbd1b220ad480349f194d20e444e58a0b1486188c3218b5d0c7a2af41538ae701b633540c585b320663ef425588dd19da011c0e9813484df003404380d304de27c45af806d00de144c6158c0d947250525afc08704de4bb2434c869110527c613784e3801a021c069820725da144ca0b8db709c613d442393e2932b292c4e98a13153629b45758ac1155e0e4406d831f108a3f1c1a785990b36084410c83f3119e275447386250b650c2645d8f3084df1b6c0058cdb010e034c3a582510c46190c3238b5d0c7a0a9c1378c5f290e2f8418983090f76313c62c8eed13e2263c441855b10d226545658a63154a19a406d839116963e14805499599ca198c533498f852e2d244c744f79e3216542b3876c84df021c5ae863d0c8e190c31186db001a002c66d80d30e9617241038be1062609bc27b83090f76263c4418c4f045e1eec7768c590db6521c1288869132a082c5af499598b2156c3dd8eed189e1b6ca438c5f17461c0c3c68485098225644af894d095a40044658235110a06d446c48698ab62a545468669169651dc434498f862632ac14b804318820b3c4c7899504160e4466a88431b21) (q (ReplayFast.packedGroup 6 0x2c4e44d8999887e266210ec00b010e1d2c5a08b5f04391da61898476843b226c3f78b73181a1acc30d8b1302da058c289875d0ed20224038821d06260b3c2338726981b226c3f78b7323d60c4c311886707de2ee61cf8477037206dc1c186210a3649ea5b9c0150022004c00e8c6f0c4623825afc43f0882117c22d80150022293451e80130076007436d9321252d2d6e0248d789683021c3a5800b087a024444d856d0c422cbc0c9886f279127c695a8b06913f151c30c4373913e0dca4eec7e5087e22624c6c44f16f125ee2258c770111250629c862090bb42941fa917e903f186c2e281c1263d1c86202940324b5106619d849681d7146442e4087810e002c07591bf08da38c2075c43d0015029e3f28894810f002c45687211966002c0538437010e22b407584191c52207c3a388270cbe1a2c3468da5128211b473449418ab235646e08e0f063a0cb48b78dd0904f22b4654481f915a38a44008af3148e273c55f8acf16022ba41ef94650b2e16bc3a38bc315060f3c654865f0d5643f435440a79966021c00588ad01d61064714881f1682029c5598ac50b2e211418f8a9f1952316c8d4933f0d1a1f947af40a7968222b43c08d591b82383c6839071282214bc15a83f9014e28cc02e8955095a4484504481f948e283c4e78abf159e2c0457483df285a2ab4a32859710c612a45a7914f0f2e0c94a44446d8fca46a2043c00b115a11b4005881f0e8e021c4568373083238a46cb882719521a2c34689f0904f002c21b83bf115a1e046ac8dc11c1e341c83886230a5e06241f782b512821a2c346882726ea0054009909912ce085c5d04941a1221ecc44c481f8832002c45683730e8e021c2d180eb1c52207c57c8ab315aa2a244ee8b5b1512294c4ed9467153e4f1c1c79155063e47cc3c18845129e1674256481f801622b41b984191c52365c04387811c1e341c40f862307de1a2c34688271ebe316c4a04827801622b421f831112f611e423e8f390286171240fce0f0c4642443d980d310d1021e00588ad010e11b633b9456810f106400588ad06e62c040758acf0b4638a4400887f1b2e1d1c5af8437131a1014a018b2d1cce11f4413881f10620c5c44c808708da185c2a4498d95e62a0c1e789cf148e2a6496e838f042e45546a589b10f2a2d4402e898d12aa12b4244848517861f4c3874b5f950622b41b98b01155a401454c8b5b9952316c1cb91a90d1a285491b4b41956e2b2c7e18ad481d71a1c07549f19c7239a24eec78513f915667078dc11a0e1e046ac80270a5e0fbc0c482b507ca33b413f89610ea615643ab44978c26125a4e4c5c514220dac11091ea87bf478458040eb81d64e6499f91bf0fca0f7a4ced3bf002a34f24ccc44f1cd1265634381c52731263e0f086d292832504734497b9b664bdc2e24941a2fe4584852492588923b0404548e1a6fe21a630d931f0b891c8633b8ca8844b1bc428d822489eb01ac8fb446d928601c220cd3d7001503ae343889281a711043468898814f165c48684f30c4e504451f93a2810f10dc44c8613165901a6088803c8017034c0058b0915f6021c3a5825100d22bc40538b0301d62b1c321841908da393427a8cff094617147e680f9221e187c00c900c89eb180c39085bd0a8a514c3d6833308624d8a236c00b08322a8404380d30e96094457d806915e2029c0758ac70c862c34006887b147216f42e283ef0c06032c945937c8833021c00580d30e96094457d806915e2029c0758ac70c862c2458187790db6106c1d5887b1c9a10641b38c71287e141479040eb96122c0c3da8779143e277c52b8d5503664c944058b4d09520abc18081e9126224cc463891d1f96400410d40a7801601a45788afb0db6034c5848a1f13be295c043874b04a2029c55080eb0eee2ccc0bb864908da2b1c27a8701043206cc6cb8ee50b8a3f3430d910f0d36068c79f880910261ef472b44f581e61c82236c6db04d60c8c2cd884483671efc72e82d3101503ae043800d0366002c0538aa101a62c34043874b158e03ac53980db072211b451c8868832b1e340ca8cec88db2a845398391158e036c0c58a1f13be295c311864716ba33542d98be1054e263c7de84ab156a33ec67640eb814e01a4005808701a61d2c7b580eb076e012400692ed10f601b4a0b846d09ea2722434cd5b26f906560c583511f7a1bf42d840eb96122bec3238b5d17c20a9c1898cab1ed62bc45638aa10c464004091800d0db6287c4ef8a5701d616b42d784a9019603740ca8ad71786138c7ab826b16a233b43328309118e2c8411a8e5c89c707546b843098f7e200c7d38b20832b081c0ca899881d7012481782070bee045c5b98d9d20b5029e0058afb0db6021c069874b08360eac0538d7710f61ddc075870081af03544ea406980162bec36d80d316122c3450f89df14ae021c42f874b0d3e18f477988bb18ca29cc7988aa115ae0e446cb86b7158e40bc06d8ce5135a062c0348b030ef21ed46d68b4d01ae202c0c482d3210e355a034c69f10be01a43bb8b3302ee035a16cca2d1f9d03fe321887710e6104480985450a764f842e240a7810e034c4ee874a80d322ec31e800d18564962005c08701a61d2c0538af7160a002c57f806901fe2bdc3dd8871110a109c1cf8b4682af44140aac963126901a606980a7160a002c57f8af7010e) (ReplayFast.packedGroup 6 0x44860469396a23716eca2951198dc64a62646c39b191939164618e449fb709347ed457f873615fa492c7ef12492d063418b40a2270c4ca45435b8e120d6a4a1c06b1285125637384949abb1e9c6ae5107863e4fc26a1c6ef1a8544161cf92949b070e3c6c150fd86564642710c4611c413cd63798f34a1bf22e4a4849dd915a277286bc6430b7942de2919474a1670e5c99d50af8126458a84ec523220906de0db9400a1330b3488c506f96a233b459087bf118d38161db8e048f7f1efc11a8710a0b706cc80550398cc639da056c0ad265d029605288b52071411e29d87aca07b0e74195884906d2363407d503982ae2f3a806c8c117e93ffe6958aea9a3f167c68f4fdfa88a36c27dbc20b06dd3e9e82c8a550ee5029605281571f3723045e74f959182182c7ca4bbd907a20ec3cf87fe814b36b45de8633177a02941eacaef15ce0f545784633875e0ee498240a5814a2ef473740a5977a18cc9828f9b153e1b6c5628bbd156602941378ad49f372ef43198f9a814b17d42ef85dd014a047c26584c7087200b27cdcf9b158e3e3c5844f9b9046189c86c94068c672ef47d38f9b0c653e9e0ab8d929f372ef46d582711f36198c195930f28d6109c35986970706186c06194549f370cac5de83771e1636ac1388663261e51ac2138d750d2e42dc1c18d1519d214e45dc4bbd8746055c5de4f31817e063c07d41579e62055a711c77915312d1e3238b5d20260b2c43a4229823a45620abc1570e9208a21accb5d0c92191c1d386b517c20c4c5a3848108760792114ce2306b2055c114903d22ce3e4c5508a8b1fd22c0a7c9c8011f0740d40848f6ba8423fa453b4e2382ae1d241ac81570e863c821acc15706b208a2603c6b5116a0ebc7fc841b18ca2d746038d778596477c7b5836686b30cac1ce86b5116a31942a3914705962d72114cf311a0208a457d8aab02ae0d647118a9686b308a457c8d0115f635dc1ac8af3276a42426bbcf311aed3dae06080fa9aef08a46bb8a9704522bec1148aab1a02055c711c7491a9935de0ab82291a022bd46bb8af31fce2be43bd8abd1a222b9a6bbce231aed3d7623d848108720c6a114c2291e6336b40ab422982ae1d240ab8fe704513c86a118b089e3f2c1c3dd8b0e9e1b02449ad4f0b8a8e1ec2114c2291a024c1273ac089011a022c4ce4a15875e3652468c041011a23421add3b50f6a2c0a1accd0106b2003425a84b10f620b341658da70d2e51521accd0102ae18049d685c301de16f48f58ebf0d2e51543788f0726f6146c909835906b618841638e6708ed08a60ab82291a020cac1ce8e750f5200343009209275a16f42e18a150c824bfc8ac8ef30242524c86e4ef38656023c21d824f21bd3afe31c85fd0b7939d63a48d749cd7004c9914e57975a08bc5a64e499a2a2842711c74902ad08a611481570bea17749cc811f292508a60ab8ddf045137a69808ab49bbf181c88342299a02055c1148dad0c672c1c3198b0e845334040ab82291b5636b64548ca89b572c245638f8f15e1343e1058d0e845334040ab87491aea43641148afc9b5307e401f4d97a07229ea6bcc32b249a4f4a6bbc1571aeb0ebc34b832b288e21248ac86f11a29356e8698aa09a031d0c0ab4cf98c863922069cb4901a533a630c91d70c4126663c591a4931b190477c40d781ba035a15fc43f13190a0e2b6851e843b01b428f4157810e1d2c674821d0016266445182bf1c92228c7e782510c462d74956841d1a020a9c3d98cf91b5638a40ab8d751531055e6ad87510ea6202c40485230a9a0a0c0ab83009aeb009c5798a47141e2afc5678f0d1745356e9798f6d153534f656687b515a126660438ce9043a002c69e861b133234e475581731c9a21ea69ec21d001634f443688929a7b087400588a3195d3476226889a99f3009c4fb8aaf145e2a8c5568a8d154a3c346aa4cf58122006428a81730c4133be0c8807099d3087466d800a99c7047c7af4cdb91463daa62fc52f28f9310636d8a969693024404787f8968322bc7154b138ae2476a4cac6e31e3d23869b892db280d223628c8a00857f0afc44b48158a3232e210ec21d1952002a15fc2f7132a4e645c591db1ebd087600588af04390a06a158113065635d210ec21d010e1d2c12888151c524c5415f8b0715f22acc5808ac50f6a06cc9578d090ea21d4c404880b0a9a4414140815582aa0c0215fc087102a08745a082bf0f664c54431862328b6338c1ef4815810e2d043a5800b16261ecc3f7888d102a2be473486db1cba1c3c6cb822f097228145b94815810e2d0410e800b16261fbc44687b30e96238462086b3169200440098c2b102a218a620c3770c461fbc3d988630eee42dc6158b4996923972615c0110026446a606c3ab043e0dba5afc2b517412c4e5a0800b16be2c4a5dcc3ab26112d7e0438b41057d23866d48af4857f1d2c0058b5f11350876043821d0f52003435b8087043a38a415f8b0715f22c043da8ce315de2c0458393150b46188c67c875110123f642a684871732441215fc087043a2d0447087f9011e0afa470c00b11c22666220889a91c3021c10e82bfa62a4694470421d9682021c3a5800b043a2be44cc82bf0d66226c3d987ef1cba39a45a4c22f16e50afe4cc8af923d60c4c58987b30fde3974734822f17722dcc16682bf16912dce1cf927b0701))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b7e2fa8dea9ccb085c7e34db790ee107482391d484df034c1ac80a50d121a148b3920d0c6609ba6c3ca971542409c54f4b53862210e476f426f805a10e46c388f928aa3c1c378851b1b6e09bca1f887180da01ac3d847f5939e283c5238b528e8b010401e85e48aff0ee445f8e6486b310c41ac857f06660e8c0698f9d1d0208bc6c38dd7040636ac1278f0705ce0bb41f283ed07de399c23f88bf07aa4dbc972457f916a21c4516435981a60e8c60a811f0862361c74083331f3a15fc7788727147a3b9c28a84d10c4218640b483590cba14fc2a185470aea28143fa88bf06321d1441e5059861e3ffe120827a85df0bbc1f54c078f022a625f6c86710ca1e041ef4bcb86722f2a2bfc3a71de23ffc1d38ef1180d13ae28084ff0a7a165207ec5f5022e0ea45f680fd09d6178207ec57f022e0ea411480fca07b0e9c6f84fa58c423e9430d4c078d0a1a242ec8a3d180d126627f84991c6d3ffe342868926a53bc619984431de13dfe7118a9a992b045c64a4dab807a00fc1c240d39096029c06988a9086e225c6d590589dbf11fc23c8edd832e0792069ce9b01a62b5c566884b014e3ffc1384e7d9dba01821f0c4311efd034e74d80d3075e212c053832d080a3b7c207843107c240f41f28e7d00c141b641194451a9d0f861d7832d080a0da42188c0f1e0e1dac68a40d39096029c1f080d320d9428e90e8870a0db0f84851931507aa208c688906ca147212c0538fff916a1ad45168b5d058e4a421f0c84b014e459c85188a907c224947ff50a3a2ce208c836884b014e459c1ea862706660e8c60a8f0702023dc45508afb16121e2c851865b1515428e60a84310e4e3b9c0878ce514e541b61ea884b014e0e8c60a81011469034e454843701a6225c82cc8950d1638041d1891a9fff36ac7064f6f96ca4572785c0e7021a03224dcc9e7137238324f3c92500264c4c4f3482390462af25bec7b11e162df26dbc51b1b6e484c82c939d1df525ee346897a9e234524038816903f5383651e8f5f06663832787d0f105453a06199838091b712f49cf421391b633b4022821304c136ae3468d8d8896225a681c1d30d55301e1998d02968f363416e4b2f8896279a492c925067605c48c749e782de39ec4dcc08f0d1a104c4bd40858c1a1d2404244138a36104a492c7ef053a2494378851b0ee90f8634591c30a321fb4597862106ee3c2c1f08770914b1b6c3878fd9097a12b215fc9b9098509be1bb8f0a82f3221c44184270f663b02053c179014e2c34558940915862bdc1378b0b1966279a137cad30b2e415c5768a17149e275c4438f571305029e0bc826f153a2b0c1958397014e301c451814f08362d1c1b340a7915a229499f8e31057e029a603cb0b15da3e3c58248a5915a225c99f82be82f309bc0bc883f10823dbc4528abd09e6453c57c48a584de1b6c0bcc179152e301c74d8e6e82f3229460381791d36029432f8dab161e3c7c4414dab980e36ac1388ad69b57029432f8dab1e1e3a046ba946a9e1f36ac19580a51e223c3c1d790d91ffe4ed487e8d750d2e109c4248c0f0de2071c7af8d15005e1d842b58bb90c3e29542a387709d3722fc8514179814a1a2c34688a9075e10f46c4817928552296052865f151a229454d8e9b18c62a8274dc0a515222a3c2cb868b0d1a22a483688951c02211418e8fac914b229408487451d352296345868d114a42925f3c3b317cd454619b81208567337c684850684df09bc57b86db04de0aca7efc3a524d93e4e9a78d4c84df3f9c1378f6f0db62aac7ef8af89047208c5634e9b917e0ee418c8ec90d36072474d4f6fa2ce38a2137cf6f157a2b341378aaa9edf454432f9187232a3dbc56b8c6315a13dbe8ca9187234a46fc7c991d7116a3dba8ebcde915653e4e5578ab5067a297c8ed9167116a44dc7c951bf84de46968ca91870cbe2b1c6318ac0a32b1a343459187232a4694552917f237e22a452f91db23ae3fe40f251dba82233928d2d1870d161a348ca91bf11521a3434591a522ce3fe479c91d70ff233da8ebc6b522ce22a421f889505d611f45f090990a76475630f8d391d5546961378ad5288636c28cac8a91546464421f889505d61fbc8ca86b51ff21ddc8d281e5237f0eec3068d94a34b11fc1dc865b14f1465655f8ac126322b128c3ccb3230e4b9c551941119aa297c42dc3bb0c1a216a8c3c33d232a22fc8c351958d161a3445283a3087a50aa452c43f1149464600880152321229645280a69d03183402487491e8a1a6c0e381bd1d01464600989eca30f300c0845183a00209aa8b1c5410b2945460528af70db60294159cac305662ac28a5c0dd0c5216ba7e5cf57228e2d447e580dd0b5d451e3c78219174520a6012882891cb1f2c472512b8c6e44aa87ec87f261d0d6631e8358850348cc140422d845a08aa114c0170451406634f80549b9707246e5487190e23b821adc80106b53fce19b914a881f103c87e4e559eea40620cac78f032935267ba8d4893433bb47f946ad82e21ab2468d0711ca90d6645a8358876300ec468428187620a02116c9a10459233643f88cc84530cdc11450258c864fca6bcc3971af13d1e21992a683f70cb40fd447388e650e2016c0150059372e0478f4690e321c490f4d618d1e372a3dfc33d1ac11b9e37387be9857005461546c38d8640925b9c43b16e5) (ReplayFast.packedGroup 6 0x47ac15386110c46197c9d680c710c64dcc6d28b0113e22c1c4ed8aef14e24abc3da8b4d0d56490c40581d304a63a5a063c22d0eae4bac42440c38106190c34586230d1a1a1c32f80c3002e006400884190b460a3c98a844d066e09341c0839f018d030e04186430c461a3434580c3174a409600983c9a6b239a2061c0830c861ea430886230d0e197c2d180c3079212c4006808b051e33061168cc08793188c32f85a3204a49bc147822d079140962d1844d074223e40458757051f4c544318ab3153e0c7c1474757845a3c72142c8632171031e431915a8187112496540838d1a1a2c343865f0b46020c0618ba521c60044009923b22fe00744cb894900621de436e86ff0946282492184ad1296255c2e293e10a0a1d5c3a88995050a1ee468f84c30b9d030e063902527764a340618c5aa6fb39fc80991e4a04b031ca528687204949ce24d8f24a48714bc29486a89fcb2acc7b68a9e9f9f1b74580428f9c5221145808b0715de2b547f2859f0af60a3a67accf515f13c7626484a081f313e427d80490e95031e04180f91d56128c94680c71f9e396c9d84eab8032005c2e280c1017a43b469b428fa62a4ec4013884509123694256894b129e0a3c4709311260218b447383f707f62a32147c9f1143649cc54f40f981061a3407c84a30962446c946808b0b823c7475584dd1c9a350c43d937681f31a2c147859501061a1c42885bd0b8a180c9f080f91e0a147c24d909f17623c463a5804b09f90a3e03684b51f21020e346868b1c1a1a34345844901060cb4921914905320f941478f10a4871a1ca5284b5277640967828c5a9fcb2c1c57c87b525d908b637686ef0115020e1168fe501061a2c34691fd0532022c25894971f213f9611684b500de01b40418fe4845b1124346868b112a490c116851f23fa4092116c06f045a518c045833b02e2319c17782ed1c81490e25884c90dda1cd425082ed24854dee3a08274a04b36e414c808a9fdf12d429d90250c3d33d657a8a9720ea2aaa52acfef0126146467a808d0ee23cb40778a5527b14de60e0889a972b1ecc66940eb8fda14645ca80eaa6eb347c422537390c62be29b8c8ef1f5d4d6e3f78cd2a6a7228c7b95337a66e0f429a7c9251c1941261cd8382970717fc82445bf8bfe16fa18ac6430c32186c0b48b831702111c8ba93dd1f9a45ca13ec315044609f29a0ce0f15e54cfe0b78e0c903f21a45a4881e97070f745c1887aa6270ccc72082ac85330ce4009829926260f9299dc47b274211fa7e7c8a31f9d4cce346868b174a004c37a5329953e455454453278d0e334a446c7e71cf21bac8f5888d240e29162208a44a6471bb43778088a643218c4f8531d960e337c5805319914233e240fc81f11354c3e4518cf8a61322b48635301a7f62aa297bc53b10f54bb63bc8808a5c31a2c3468a44a5bf03bc89652dd8dda2c9400a44198892106404552db87fa40c2969c6ed1bad4b2e8f586410c260a3c2324beba2062e0422383330fe22fac70652bb971a39a26f1c1db1bc54ade57f878116154ad64a092b5096200ec02084eaa56b16f432083b10b2a132427c52ad99d2147c7d2806d1ec947461218732a25b0cb4771840d057a0faa879c49b1dfd2e263ee8b88a1db11349944497a1ae16f4937849718ed2dbe19a8b6e9f5b1c6c1c24f09a1e613aa6d7c5bd0b86190450c80e90de20ec26d6c02f07112e96345868d00292c5687686231c1d03ae34587ed0a3203ac31086f11e110ed600880150075087607485c2833f18148e880f5076a067c30283b5162a003442c40f98b8a4f8407c849f04390fa65d283e890a322a4428868b195121464288dad108e4a944548011087e22547008fac90a34a9445488510d1644b4449856d1f0d36b66d782dd254a2144345808d0a2a44b47c3485180fe4a944548dad087a0e8c3438850a54f10f41d18792a5171cdc94552a591521a3471550f98fd643e240ac7e910294a8612283a724a94a668df849b23a938f671e8a10a52b146c7c352918fd61dd28fdc041007e022c8fd87330dd61fea67ac6210c32064c67a528b8fba47b2944c7f30116132477f51038892440a941c24d0e6549b67f38dd70dd61bbc376884708620e8c6d5d4331b5605c4787526985da319a92dc08f01120cec7874cc39986004a92cc2bb0545490e30b850f08c948de2b785730e553c3e78783eca4530bb4178872ca3b7476c560494182e225045b24dd989a612824a0c9411bb1488e8ea8a4117161cb290fc2f70ff548763db8cdea4271cdc45f8bcea3f700fc0208730964b134c59251f98ada15a46a151f7916a28b28f9c01500261d128efc0930122105430c42f58e621cac17a87faa3b71edc55f425784ae2bc28ebcb650c324dcc020803b1e3213f28eac7311c021caa8dfc56d0ad21caa8d2c72d0ae21cc28cad1fd08f5463e9448eb50ee13f9e7f380a4a30f0b941f2515d845229c2813caf515fa39ee371875298cf0cec63348bd853a1eaa319c8bd1805104e165822a86b32d9414c828f234e022a138d1d7155509be1388acc845329a486c8a6c81a7034c0b78c771cf60222069c08f0122104a052c0d3005a1a1c89680a481fb111c44b402d81a60d6405286890d0a09bc2fa920d204e00b43d486331cc2216400680fd045210e402588f928aa131c27d8f190b2a14fc970502781a6)) (q (ReplayFast.packedGroup 6 0x190c3208083124a03ac4f38b2f059e293400a8e690b6e1b6c00e929704163b8a1f1c3e9010603e41f18285093b1fb4008816d0c421d9c16e449781d62cbc008421d8c0608721f1c201010603e41f183b1111a0a14321862307920fa43d98415097228147a08088882b315c67a43e981f2334a1e4c01307910f8e04180f904020a1432180eb13710ec604885191f0d0b3e04180eb13ce2cbc1d84285a6b6020a100c0f901062cc4359861b040213d49dd8173267e21a434b808882e7023c49281728403051c07cc0830d161a3410091eb0c82165407c93ad050a2e9451e8013002201045e982ce850b4eb4041861123d61a2c34387ef1e92286484c82cb0dd61bc467e8da7059d03e6100828510a2031c34582010c82165407c868701060f6c3f78a19108e1bac67e82a51e210f6e346868b1cd245fc8528c2b22c10a1632080830c06170c07483e90fde28643798dae840303e4343808304020a14a5284f5277617149f0851b0a263c649398071059f1a34345808310a23c441488a3d00260ed4889429181160a44379832f07b50a961208bae851f01b40358cb90f62146ca0d428581f2031c346868b10a216f4301828f1c6239a48bf90a52052217418f8284851f020c3f78687040203e42e293e124e63c6428d85bd0c062144063868d0d163c4414780c1017a113493a428f8b7a180c2e28fcd1f220a3c045420181061bac3f392e101f20802147c06b16fa4fb2100c0830fce1bac2de85c516c24f84060851b0116080477440f98d1a1a2c9a78082818f4d4c041c0830c7219dc2fd8619018e389c2c388af0d99031e35b8083854a020c07c828f059e12d406384a326ed0b3e669832b27ba212430c8645059d031e88d86430c3618641f180c6854b0a3c07c808309ea334c1958849059e0a945a38b490c823e1c24f8282859f334c90387f10dda1c947d292ad071207049df42a581f2020c40f428f851e03e404182a519a62d1c5a493dd1f0d0a961528645051e12d425880f90106481c66987f1133a3e94956927102da393c73a42a5854a0a3c2519377010618641478e270ad20a949ee87a9001a128c39586d927610a96041930e851f1054321862301f2020c2d182a502ae0b3c78c8615090e13e42f48b95051d121e2b4849b1f490b3e1528b47059d0a3e714828f276203fc85b8b99090d0b3e07c8083054a3e1c5a48cd2854b020c15286210a0a1054321862319a61ecc98a886326390a9620a86430106481c07c93150f5247ac3118497002e05b400882a50fe2312c44d845f08ae0b3c1059320892f105430a808301f23e1c99188491e3a49ea20ac083028d0d665a49378862b0edc76c429980da143c0448172828f3af483340f981f20cb472d8083028e12d414c9315062a16ec6938ee2862b12d425886f50c310a6607c80830c86529418a414781f20a648f5864106b2051c0b892de86b30cb420682931669051e07c832d053247ac2068359028e188c42885550106125c9d683c9164e023424e8b810ace45dc78843c9802a0f221acc449198d0a662aa808301f2125c19686190c3605bc14c806f081a0d6420a86f585062e021acc35923350a6630d816f0c3214142e293bb262a1fdc28586f5080a0a6237ad1a71ede26144ca801c8aab020c07c93ad0629125e196910310921bbc3768497170225ec3f88717128239a48eb89990039125e3218c690c324eec29d90fa876300541d84147889605bc87840f98aaa190c3d491eb010603e425885b5001a051c19984471092225c37a820305264c4a0a3d10317024f743f8862125924ad207cc5550c8247ac04180f9028e334c1998447168e2d2442484970bd247f409091b3055a0e243b18293049d051e0418bea81f3155404188510c06170c0a3872119a61fe42b8856701f11c860418555028e155431186410c86180c0498595262a218c714931526522be45ad90b8828f180c32091eb17021fc42ca8721089605bc3108fa509363c0423291fd03b6051c15d84768e43440c5cb8013076a13ea2aac0830c3605a430c8b651f224f745c043e98d1a1a2c5d2801307610a161c88e8e818f39fc72687ad10de4df2061c1d11e7d020e346868b0b46020c3d9888b0186031c5d290e30022004c00e899725da4aec9e0857903fb121c5cc909c818f020c44580c30d1a1a2c3f980c7050a128c25884b51fa207f430f8623267107f669c808b065e21240fe8ffb22920a62142c0c701061fcc71482d11116030c98a87b30d0e197c2d193ad1b4a0fa4311937310c64ce41429487160e2bbc56a8a71114a1aac25f8fa287d3031c34388510106222c3f9868d09ea4eb40f282eb1122171439093e11e3249cc78883ab08fd031e04187f3111622443d98687018e030c32f85a3238a0fa2063c08305e21fcc44580c311221ecc343865f0b46031c63383e8818f020c3f9888b01861ecc346868b0d0e197c2d180c7096212d404583e923fa0a62063c0830fe6222c06187b30d0e197c2d180c707d338a414793b10a5e33d43878485095a252c4b080ff0aaa427207fd3150ea24fe498e40c781060bc444885bd0b8a180c7e683e88187190c07f887310ee3fbc16687ac81071a3434580830c46190c0618ba500224092061c0c3018e005c0778419889a48cc9c640c78106190c98a8623018e128c8e340c78106190c16880c3262a) (ReplayFast.packedGroup 6 0x1a1c3f789250cbe26ec51989fb15762adc5608ac515463ebc126909f0972173c2ea8d1f020209a45d88387151e29e41c5820d174d08762cb80a92106022c2d884a3140905ce307804b1c6d030604180c11fce22a486340c182e61a1c21f865f01822b2c10e8cb30fca22b4188808715aa069641a883b0eee15dc0d2421d81061a1c0608ab7159e2b2c0b98acd05a22b4469e8b4d25521de46aa92ed0952202c73d8253055215e40aa82b2818311b4060419788f211fc8fe9211059a065c21241a590ca1abc1f78fa0818305cc041843f05a2197c14280c1034a284c5758afd28b62c1c57a86e30b2e36846a78bc31ae20d7c35541a5843a283c5748af307be353c6b88c250d56049425f81a5247908766b8821d048e1b8c57391d315f1091e080859718b63f948e9830a843b04042cb824723a6087457c40c18cbe0b440b982851ae2040406088a3087e1a34345911f1c020bac1c38caf1ff211cc6db909908f90306451843f0816030443b428581062aec55f8ac1157a1ed43bc8d5519fe202c5a688a5055e094c4a9830082e7020c3439309219a05cc100cacf050a2b420eac4a911a635620b9c1730fe64c2432f80831ae2309408084b90356165c866843f262a0754431820107bd07565f8915a82e743340b9808326122aec55f8ac115462b140418a331376197c6d08637199a18ac473894f1ce633fa0b9c361219a1fcc9848687087e197c6128da5097231240b9928924d21cca0b9c65f184a12e40d58d711826165c1df87a9262a003414792b922b60dcc54c81730c4e28848548cd503a90dce6888372851f31241968b2d02e20a3a1b9caeb15de29fc6668e9d1aaa3fa468494a086c30efc04190cd2612197c4dd8a3315762afc5608043158a29e46d08ccd1d3a18ac6aa8fe916bd0d7e0d281251a610c2e82f8a94859f13cc9a0429194662afc978855915890a3e116808b0e6a1284176861707d90a3636e8d44850b510c6668ad484d30cac87642018dba0804422421d843a2d32123c10115ce43bc3718845045e0c741c4421d845e374a104c59719fe12a46848ae716fe2f0c15992ed167215f2103c6dd1ed9080618e90ec83571d048e84173959605b42cb87410486173c25c873282db2ba454a8fe914fd03065ae861316e9020e04180c10cee22aca2b40c181824f5c04140c18182209c041414b8b1220da08dc4870c410306428808302da0304345868d0022052c08d808323d60c2c3f2844d168e093439982f909b60b0441b411b82963f4425a80830d161a3406080110fca21440b6928d0236059c038830b115a20ec27693de82db1ce4043414b81061a2c34680c100221f94428814b0c8a47ac1859309115a10fc0438835213211f410e8f3882970304345868d1d56004208dc019010636e428f858f0a7651ba060c68d0d16020c1b9816d09464e240b684b10182020c3f2808b029612c40458687294a046a0b6c0c10d1a1a2c041816d174a28f4009804102e64ccc6f941738fba1ce4399416d818213d434693ad03ca020c0b691eb061622b421f841708f905b606085c5275a1a1c782816d27c237cc063849f011505b6224832d07060e241b0814385da0f92060c68d0d16020c1b980c10946050c9c4414ba3d60c2c146844d06bd050e236808282373c14063c44d048e0cd41c440c18d1a1a2c32f808306e603045d290e31cd2004c4cb8013076a010485286dd0f0245544c0874709fa15dc43283ef10ba1abc0e688ad0632339a060c0830fca2144060864523d6184418580c7010e22b421f8835213211e423e8f390296050c2e140f9874a012482c40c7845a031a075ca2b0cde289a063cf1d0356092404540c181063e442e288ad062210fc6d94083818219dc5f285fb010602fc81b40838106030433b8be5263218e459886b3018e03ac25180f901123d0404140f9947a004c0208bd3283103ae35b80c0818f023c3f7817301161bcc14740c1810603ac25a80c1050a031c07c833101de4d4c103815704120a44167809102da080430d8f0b019216d408d8f0904d2012a167c0111dae1fb452a91ea8523020c142935a841308243d8428581821a2c34680f9002e03bc20c801084130b341658da681f3030407584b101061a5c5a140c1818203e40418209093a334a104c0c10509081e4928496818f020c4468e790dd61f9c59890c91482488c26f87348183020c34580f90d1a004449280eb0946031c0608cf5066e0b7415286d91bee1c0c10393c7042e1e2c54d4207a1422a22060c68b0d1a00443f786eb16c2286406085c109ba13c43954201a6364d2a07cc0c701d603e410084b10946020c7a09418840312c4041888d1cf21bac3f38b312192488c26f82a081f3020c07584a3096203e4063820107b63d0404542018d1a1a2c49289e7149a385c73440f98d1a1a2c37587e705424b8474384df198103ae041885101f208048f586410c8622341f193ad040e006419880ef0b8617a4075820904d20a443f68a548523165426c8f1084d303bca064209a1324792075c92501d61ab2103c3e301f2020c10485e9040e3ed2104c3e3275a020c07c8201111a190c32091eb0c46214416781570762165414883c904d213e42db820884d333f46f94209940a13f4788808904461bcc197829506d609a410443e998ae2be2148c08f252a13641488f10859f))) (q (q (ReplayFast.packedGroup 6 0xb3e9368ae485333f9c553429181062a9a09cc1390bc50a1645d863d05b109a616382cd08f9075600a8e6a81a724bc14340c18ef634240ea8f148107020c33b8c36810f00540088013132d020e069808701063f9c1348b89050a030437582910a323b0c44f881484d3034c952826901a6020c9368fe70182021c6258015002605ca134c8a901a505ce0088fa51f0e004414c851e81a7034c043817304d22c4c993428f958a31bc56040d381060a1413481730182021c0698447170243543f1856d0ae2159c30c862117ae05a408b865d0a862e043d98333088e0a3c78882cf045e2eba134c1730182021c0d2826906e62cbc1b0811f18b6047c5eb84b9089e39b43eb87b308290ec625185b286e7336c1344361810e0304148826982e6021c06081a504d2225c7368361115a1fe21b0c71902e50bfe5578ab3282231ba134c1c50382046c5eb41a5802247ca0b9c1a502e610f48e142478742044c0ed8e850f25080631b93b7225505ce1428201034a020c0608087052210f46ea889b0f66091c73783610412055c46d8c130b2e0bfc1b9820d02e6189c6f38b4f2162219c43183f7185614c45a88ced03462c8436d8e5d046a4b3a0b9ce6907d2397425c822f04d22dcc93d8e3b02e50dce2cb8c13147e2bbc8718aeb0db6068c31b8c6f28ca21145e18631064e41ba17fc2ff15510d864dd8a3313f62aec5628aa323222b045a781a31cba3f6431b878b184e32748b089a1123d0bfe5598f8f155d0a4673c87e70dd62912134c6b31b162812100c1a50182021c10080d3888e470c0698e0c840306940608087088e0ccc8e1920b233a38345ae851302de18720d2c083050a030404381a5087a32a444d88ad0f661fe42b68201052209a42cb82fe86bf0e5c1958a2485ff38a4167822f108a0c74674838884d306940438ca9115a10f444d8b49050a31dc134822f0f66020c14882cf9c521c441674269866610f48dc891a834b0a140438ded06be0d840d2837315d5069606080871952334c3f882ff06c20d7c1d88627034a0ed46f68cd30fe210f40418268876b189c6f688e0876303040438ca905fe10f45658ae921c6165c1d88bf1037e266430d43b1a8f6408a17fc2ff1c190dce98a8d10834b00540d2436186be021c6f68083050a030456a843d1952334c3f88e6905fe2acc1b08a9f04d30e5c195924104d20e04307804b0e3e1ca427543618b2e0c7c1b042ff887a0ccc0b782ff1e1e092c72043619f9e21121afc08701060a145628abf19a61ecc848430b8dde284217fc16f08960f9a148cabb05222b12106c4bf041909a619581132091094e3bf82ff101508363308c24841300e401a91cb13fd03fe91d8011002a004c8bf90a50b2e081c4cb40c78dde08fc8d240c1810603041068fe68183021c9ad808713ba021c0498253010608241428269011e481c7978d1d0f663a7c70092791fe63e1c2828e27018e03047148f11246603fa063c093255a031c045426993ba0802129c08713ba09a422489250412023c04980870106080473688971c020bc49894209810e2774185820d010e0824041828526b639bc2cb8e29262a2114129931110c651041ef94110f6a0f145c9425385a22c041298aee8617021c4ee8083041a0a145628abb010e4d6c14842098412021c4ee4209850a0834492820906150b3e5738af515f2474c579420985a20b3c104825316023e3c57e425384a63f0c583425398261ed41298b4c8413082457542cf859e2be2185c285010e2494106808315762b144ee8291957e2af451989bb15821dec3da8ccd26de2654405880911b618ac31682b10a9a351a147c33305210a160438dda84d3021c2248b7684a73bb46aa87791a1207a44058253055e0c0474b89331442247410d42099c520824574421d9e32489a106c087240d030624d8f86810f1a34345808700262e9400880410182020c7f38a3d17a6265c945801d1686430c8528fe928150306346868b010e2e9400890e3010646440608e691c1a45fc6bc8fd521490306043868b0d1a004c5d28011018232cc00e40c1810e1a2c34680c100262e94008804100763d7c51e86870106200421e814d28561d2c1d0860f09d5030604380c0834b0044009943c81832e94346868b0022004c51e804117a6265c343923b01064644706917f1af2429418f828c810f030404380831fce1bac3f7824d0e7a1cb2053c0351c39021e06087ef0d0e020c66d91a9048e030404389250d0e020c10680a705a2197c0d280b30cbe030466d820d124a021c2cb8af9156635c40808c5b153e0c7c7a841a58fde46a466d892515ce271c5038a3f15de2aa45758c251ae212e425e8101018e316c5d8821d26023d0c54a8a7f0f222184318838f20f102ce31385971b42353c6128d71121a1aa4355854f06bd021e06089250d0e020c1068cdb087e0b4432f89bb146627ec55d8ab7157a2b145518087158236847d7890b034a12fc47780b30ba220fc68f8269151e48cc53c820f252d09a60418ac1124a2a8c83a8ac48167040405981b118b630bc54741a593f626ec2e785d5107e347c0808713176208c453c40878106030466d8ac5041a2aec21f87ef0cbe22b418880870349083698480830182336c343820d048f2b44a218c6f15a9083610680c10dd61fbc32f909f09723092106c0c10dd64c240418cdb087e) (ReplayFast.packedGroup 6 0x39c6518c0d06622d0c0a4853925ed039e073841b0289052642384a0828b22cc1328bde827f00fc20d8243005a180c08683b7009204fc189830d00e20514073824716860a04195814904c610ec1c34145883604341db804919463a14606833103b60a045a1413f807e42cc1218e05044601c41db804904f600fc20d802d01ce05146d48415027e0a0209bc0e7168500fe1db8137019600fc198827d06d100fe08683b7026e032c74281cd005a180c30685f70c1200fc3a3849707b62b8c79d86ab18b63d2a01fc10d076e04dc0658e8503b6090c0a080490476082c10f803f04f60c64186828113d226140468c2b17450a062578419002900fe08683b7026e032c74281db04860504024803f095e0a045208419898a112a140c10d17e109f609b80cb021a0edc742845517e108ee08683b71d0a0dbc2348e04826f00b42fb86030c120edc09b84b904760c64701822f04fa3154566427d84fa315455e427d8b2e16bc62a9444847711cc041882304de0f542cb85af184a189c962413f84c608ea09bc02d04fa051407382430bee180c304860d021a0edc024849f027e09ec70281f918b60d8c09b88c51a4509f608683b71d0a2fc4195845506d1090e08683b701e2077c742423b8876378a09fc49f05f60c642398083104609bc1ea859720da16c425185af09fa516c31385771e3e204209bc3b7009209f403883b700920c642c78e0309fa12bc01f402d821a0edc0248153194e04dc18a80cb01ea039c0ed813f0832126411d849d0502090c2398083005a125c26f424385021264086831503b601241db815301ea1d0412180151c6d137e8da84ff09d614f413e80708503043418a8049076e054c073849903b608ec1408040893b178c2638f36893310640868c8b09be106402483b7021a054c07a8137194e1274041802d092e126418980710b02142c9e585028933137c0868049194e0edc0a980f5010600b424b80e7026e09ec70281f9007e088c2628499250a01c226fc13700921d0426685010b0201c411183131c09127609f810d00920edc0a980f50196329c2394419827e043418a81cd00920edc0a980f50196329c32f849d1e8a1d1c3a08749092e137c34783db08321aac79d8ac489bf2b9426dcae315b6436456f449d80920edc086831503b608ec653849b0502127211dc21f0476004a24ec049076e04340a980e7007e244a24dc69501061a6a09fc049076e04340a980e701ea04dc1238b43062a076c09f84c505032ec400a413f80920edc086815301ce03d409b82471686106c653949f095e13fc27d87470b02458c29f887a821b045c086413d8a8e196209bc3b701e204460ef8eba821b043409f8749092e1d1c08883b70092044c087832b093a126c06580f1026e137c26d813d09da128c140882307c616c209ec5870b1a3d7c21c813c89db01241db8111027e043c195849d093603c409b84df09b61d1c086810109f612e424382819a5210f4340828089bf106c12388b31a2a088c136807108ee12bc92684c51da5136e24d80cb06561274086813f0e92127e24b847289370cac24e810d027e1d2424b8747022204041db80491d7642cc0e681e30935127608880f50b862ee42a194a489372ae41ed8ac9239612e45718f3b1bce394c35844978106002a243c823239609ba239cab908330f8c21285ae87c7165c56443db95d62bbc79d8c6e848f087c197841b256504fe0898111076e012409f83e3048e3d7c262810f07b5091e1db8049083104fe08883b70092039c0788137048e345409f84ff098a3d7c20cc30d1ffd091e00d83da827f3454257921100e20c4c20c410d82220edc0248741048604347af84cd07c6140407a856709323132086c741076e01247f18111021a07140ed80891d761324078850109fe14f409ed2110ed201c2088c3b7009204443a08fe3027a024409f8473242104f602483b702221d04121813d1ebe1334123921112fa0dbc1318731108e2ee2123c1110e820124123846c8487090c186827a88e70434044923109924a1209fc13d02221d041db80491fc604fc1b784151ebe04340e28089246211dc26482630e6111b6266844b8b0213f2123c1110e820edc0248fe3095e4ea2088c111076e182409e86030bee04fc024844b08e6228c236836f010610f423b826d061a2b8c79d8487048e3d7a243c083051e0df491a85650ade33849434473887a11ea236c8ad17d1112e08880830c0618241f7841b15c63cec4334111876e04f42fb86030c120404088844b06de0fbc20d882307aa447451a444b8202182409e86030bee044410590b30895044609f83b700920c643a38e050832484410f820b0bee180c09e86090202043c01e846d095e0444225446d827a42ca088c0490e8e163c08884fc889709bc41183d50b2e174451a8f712582309c57d44259e762b8a20cc27b06fe11da20ac093011e0c3413d8a4108ed0f8e1db80491d76140427f81df0a7a0506908927d00e104461db80490282044426584c7022a00f464b8f5e82830edc024814104f60cac71d810f04823d7c26283da828312e4080832b06320edc651826f2396208c96c8469028109be1378ad687b700f410f823d04f10f26041869511310f161c8832313490ed66de86dd1c1e341c62f92da86e7082c7d386d90e050d862b385730da90b6620d88b510e9)) (q (ReplayFast.packedGroup 6 0x49040e292470e6613340454b138e76091437684c90e61038e09981350156038a3edc7d90fb6002a0cac0db07221e3c58985b10ce2210c0ca4b1381b60e440c586fd078a0d540c4911494ab1ef49ab8808894f232c2538b50949b10ec0054a458ede15b43b94a3d8fd23b3a512c39f182928662219196940b18147f849eda1ae2b924f4c8b5226d279e59592148ebf1d7c8a949b99c9a21d2348c691001526968fe88b5214503b60768088933b19a49b849998d662d9404449979a2607924c7c29f293126163e7842911092606461898e92fb132425884f885f3002c124829b0fd60be24bdc6ed09aa25de2ee867b0bc216ec2ee464f81ee193c2e0497394e61edc5354967a4921db400f850d0015254e1658226929348dc8ea494590c62c3a4a0c457248124963f487eb0015238607890b291670eac45988e11be509b61368480922b01c432c83131885238642386ed0dde04dc65148b391660cac623811d24c522ce6239241216602f483e48a5839238ba445c847065e0cc49b6486f87560cac04685450a76151c9dd886f08360d9c10f888a913f22d45fa489b8f6e2c12446cadd1aaa2b7a437c32b011a15142a393bb0756223411f821f10de224639d831904e92236195808d0a8a14ec445c08911131bb478e486f96c21ea2045d24d24810226044808a811b0eac79e921107b5022e046808b001521a62a285c490bb14d43b64851a3fa10d423e482783c6209a0cac1890329209e3048314903f091439d87568fc31f843ef800a902b164c36947ad91762f8423d477f899a3caa3b3d30726c11d5e37590ca8e97020c564474581062b7a397c08315c11cae45790c68e4b0aec18d4721a7c24a8c30f471f87363e7207fc609009203fa38bd1eb29491c564659033090a16c235bc88305c6221a346c3b71835113e227800a884321dc3298eb085430ebc5ee41858a8a16f20b9c8890f762b7a043c5bd0b8215143fb4041865a10448ff917480772bec0418ada802b22a4009cead1dd638b43464011884221d2005c6b700761a5400e940b002a004c00889770016109c46691212149002e00a80110026002c5268041110a221c3d9865f12e60a840058a4d002a004c375817280630d441a6818505724532005c0150022004c005803b12ed002e34a8b79003a502c00880150026002c4f48b43214a0e3c346924f20320c7c8718031010e23343468c19249d00c645d8f7313da1b6c732400b8d1a493c00a80130022002c4f6803b1af200c201dcf5f147a00ea018c69516f2429466c801d28160e3c00a80130022259c018897710ba233448a88848c2f109c5fb44b798c21f342ad871483ab21041908323119e34d46ee87cf0e21002e00a80110026002c2d1869516f20074a05868d249e259c4a48f5f147a35e4852838f0e2e210401d897710ba40644669092807710c46e9400b907e0074a05868d249e0054009801112ce252430b923b20ae167c2ce800b0cda172ca1a400b8e121a3434a8011002600544b9800b249e12dc04380410076318c0ea8cf10d76438c38f8ea5173a25da38fc0150026004401d80410e121a3434a8617247625cc005924f18c607544b3801d20ae221c35d842711061f3c0188f5f0102251c216871997e2042235dc5fb21e9185e0098015002201047af8bb2896f1a349278013002a00440208f5f1cee33142e58bb32475007600e90e30d1a493c00a801300223b9c2138616834b23b469886aa803b007491d8c35034903fe2c987470a01007635b85c9002a004c008801d13d203fc4b9427786321d1c72f401d90fe1a7c00980150022010401d8a3d10be09dc3a0873312e61ecc441865f0cda19ac00e87fb0632230c2c989bd28ae20f42a284b6803b005400980110082259c0188a3d0d7600746158c6f1012202c295857d10f22cda13bc03b28aa0c6446185930e8e09ec13b8bbd075608aa35dc73b0e5d03fe00a801300222d0c45d899f050a3b4407f89ec8d2b1aec34a901521c51aee34a860721c51a5634680130022005434a801d249e1c6452687bb0d751c6639e91fa8d771aec91d8d2b249d1c5e7b6884512ee0c7421883888deb10f41c346bb8bea005400880131e4d1ade346924e8d5b18049aa4695917e2f3c2bf87370d2a3f9c71a46959ebe28f41d18387087a30545d6802927351a360418e348d17163478146878b2613ea33bc8b91d9519862ce86e91089185e00a80130022221c611865f0e8a48ea309c1c7173e0482308c5ef1865176e32589448bb32b1c3138b0e8b77176c0e391d48b6b03642d7459586560ebc6c48bf1049613aa2aac0cb01ea16bc563454f8aca477a2a6c08315be4f5c56e45439476020c52b453d8bfa40da28fc47309ff020c22544f58e6e2efa279cab324da2b8a276c6ef264608b404691ec89d7284405e8e3c89bf485430d861f0bb215ac086449f9596165c55d449da05e020c1f144998eee2192239cf23161d112e57184198f022b721f1c3e315711056311912687b74ffc03842818f1a1aea13ec7771bed09967f38ae4848f09145dd4243890a130211dc73f10a90526375873f2541051668785b0827f46fc28f410d838e126a002c8d912be165c6b885cf1c3a001426140e784f609e4189822a807f10ec5c5402d821a311c121802d0c06043401f841b027e13c427380e722ee01c2073c41b076e) (ReplayFast.packedGroup 6 0x2bd473b8afd0e162abc20589f51d123a140e681df0d56188c69f470b8e163db2276c3a10c062b0458b810109d92c5e7b8894089db172434f8c15162e0cac2764b17870610f458492c1162d2e464238385040645625c5c7450d3e180c58385c915822c2496080b296ab0ba491640b38d6e02ca58cc0f521652c5e60a8c792845043e089810f172d223e07986450b81222e07a888e877741ac30683bb15be020c7f3819f005248245ee930508620ccc1c08dd7111608bc77b92be92831d14584488b802e043c8ac47fb801224823fbc8c11fe9181e03d807d0fa113b63a28f2089d310dc23d44dfa49610ec398894906fe3faa198d1eb0b7a170494684b50fed0bd6573903b15e108b63a483a7017a180442c422b908e367c276413f8fc21cca05ecfe720d615fc7f380c7017a03ee1dc8e60818f230460240bd81f60ee40638017017a3f9c39f86b5048a0cdc92f8275231200bc115837709bd03ee1dc8fe701f6117c09f88471ca104fe0638fe70e7e0cdc95040fb980a3f9a063c0c71fce13b439f84c91631031e7f384ed0e7e020c04480c7047e2e4439687fb243e023c26781211c9d02f67f3873f010613d45ed83b3017a13b407d923705ea13a42648fe3011103ee05e80fb0c0e188207dcfe709ea1cfc041813f066201b407d822c8c0f02f47f384f50e7e020c798822d0662020c7f380bd1e6208b430384ed0d6a3bec78e422d89ea222c11680888c0f3f9c3038bda8663020c287813e817b0cc400b8b171fce25045aa80bd188d25067f3873f1282354258bc3b300de088c58b833124224b1a58bc06b00de03ec0a0471b873a0cac5b78e3d10921c6c8cf46b597162c5c323863d16ba1ad445a8be1058e0e8c2408479037633aa5cbd2dd01112e2e5c5906b1fcd2e561d39188962f37945c58fe724da1ad445a8e4d10ee2f845bd861f287e3d9442483a31f5a2f3a276c6ed0dde0222116c3b3162d04fe11690f309da04fa141c4d51dfd08b62b687fb0506023c116929897172e2c45a8e4a9717190c8fb4b89a2ba29ca5b9c68f21592d4e3f687ef00152c96574877915d5258e11f8bba90430e0c1c08f05002e093a363c6c716e51e4e005811308761e4a40ecbfd15711966037806b0cb2437a064c0c9011108160c98fd307ce08141514119956a0c7c550403d823200f240bc8a91b8d1046196841123420fac05f818f00811af6143892f12c642da227c44f112d1ae60f188c309011a6e1958913022e38ec7ed4613811e2d4a2acc32b087a0e042ac8683113249143f18e01049e07740fc847f1df21d64410864b0da5156621e8c5b065627745b288f90cfa1b0435e86b928de184c4a987608a9f448c3404409858e2712149ca7d081229d41c88a5b0716020c0848a77066610c4149810f07050a4e2048a7f01062a2c53a810914ee10c41c5839114b60ccc7ce8a7b0cc6205c40e869b24ba0f940b4816f0ab22c945418b8928662dfc18b829300161f849f592dd001a153c41b4b8981062a2c73b8a808ab310c41998a2718ba4d8c75a8a8915061b742ac8b7fa8660e0412582a28d372074204808314ea042453b843107160e4452d83331f3a0fbc8fe840b15121a6c4324b79906e11ac419469b8d36144c5bb469b8eee020c30c861f188a1a6c2b983dd0ee22dde3c08a82903b1024041810914ee205c311881d151235fc2048a750106042453b83330862205c40e8a8907160e4452d8f9d14f62a2c53f89ef16ee19048ee8a7896ef102453a8083021229dc218833324ba05a440b862314fe2a2c1c5839114b63e7453d866300e20c5c8018476903b22e440e4817881229fc53a839114b60e2c5bc8a7d0106042453b83331f3a29ec40b8a89081627d40b4817116fe482c5ae8b7696ff020c5458a851a5e2a0a5bbcb33164b1dac11293ea902f102453f838b14ea0e4452d8a7d01062a2c5bc810914ee0ccc7ce8a7b0cc62a146318a81286638ec90c83810016043c125881727d62c946378627096229e24b3cb311129102653a838b07222ddc45d8a8911862a144578a8b1a9a29dc5bc8a5b0666078c5be83ef080e47f42048e3b24320e04087896702ea2dfc74e8a8296ff1ff49a683331e0e4f4a4b3c3ed03fe0bb41278f0f0dd612644b34b7d866611dc5be82bb07c92df6199918706352dde52d81e314ea2ddc5bc847f08f62de416289a924422df444a8a8a96fb2de46a68e8114ed2de621e84311516353453b4b7396e627125bbca5b03c62dd45bc8481062e2dda5bcca5b03c62d945be800b0b162dd484c8b79084e10f42298a8b19224c2a5bcca5b03c62de25beca5b16ea078c21d847b16f311fc1628b778ffa29f25bac60903c642ea5b9c41d20c52d9618892928d031a0c65442eb887a376c5a088950d020bac0054b5f83c6182436b40c38d56030c3544b5b88362d1e45d887c827b21dc09e88749373108c4dc4b2b916a106c7b482d91d621e8c59543b1876213f25a1ca911526198c0418aa096733f9c571432f865e0cc404440f181e20e6c1b446838d021a0a597cb2f158d2cde7988368966b22545a48b318ae6126a597c08315712cae0ce83af17ce3bf2341c68300150cee19d8088962715bc0e3800a88272c4c6ce8b27073e0c3e122873b1ca248540e28e15248e1bbc122873b0e6647bc005830f20b24dec2728413106d2c9e122873b188e)))) (q (q (q (ReplayFast.packedGroup 6 0x162422f883689cb1ddc789839f048a47bc19b87391ca248540e2800b0fc20ba482c81ab09ca20da69ec8ad26692ee60468bb9033a197269cc6890d0a002a3ffc8351d8e1ffa69ac78115e534c642f84fe9673042414849d9862e46aa448c8c30fc2276444842838fc20a0c08e48918fc2002c18888348b73087c44841d9874a045c4f3921509aa03ba0a5c6631a4d043e98a87770716076459c832b0b7238ec3f0814b17e250cc1c0800b04964ea42698eff08960034087414b8eee4c5459c85b903b20cac71d87e1249a343c59c85b9249a4c540ec832b1c761f843bb845f0e72052a2dccb39065607641c593150eee16e438f8913236e07e46f089130e3e46dc0fc8761022e0cac698845306cd34c61b285e28b7313fc2dc4d278f022ba22dcc5b91a0211cc69389c9193208242cb833b094a34c482a8d1c9a6327241048d011932219c3188d1c9a4f16e41c581d916720cac445910104160fbc07a8e2910ce188c2e284a30e0534763c08797148e312457944a58cda1292680c781159d2ce62dc8b7707164c54603838f256e22fc7c085b903b24c545bb8c07071e4adc45f838b213616da4e4c781157d16e60ec9315151216e454f838f10b64ada2dccb0103b20e2c98a87770b7222b4461847315de27242138c23110a2b54571869b26852726577832b0e3e2b54962903911062be43d98383070204041258a350baa4ea457180f509723bfc00689c88b734c541c581d9065613fc23985b90ec229345e781131cd250cc5b2934303c62ce2526c43914992f3e19593c48ec3493438f45b989fe4c540ec87770ec216e448985e3045e15cc68792e48ec313fc0ec81170b734c5423985b90ec21ecc2b9945f16734b144414761a62a16243bb8d0f10661d6624b844a8b7322fc27a8f7d167116de7f3844a83b316e46948b77071a301c1c992b707164c543bb85b70eb201bc20b81d91a611d662dc8b771a520e4c95b9315071a22fc5e7838b1f02301c3bb85b71b124d541958d271a3a238c30984051a021d622dbc4390876002c45f8f8126aa0cac2db45b987164c543bb8a8914e20e341c98a9f256e0cac27a88bf187a1d84926843b0b6f34c469a8d0d08a23be43ac84530b0a16dc2dc92fb0a9134d61958d65044d34c645f84f5065601bc20b83171df2348c110899722b200a4275476194e22a2498a8393256e22fc1c68a9f07161d8420b90e68ec32a245388393256e0e3454f8c0f1b124c5445f8bf5187a0e2c27a832b1a4e34744718613080a1d84680c5eb104234042254d278052362447187589a3b349c5bb8d1d1a531e045354d27951229c468ec393256e36244718d0c9a27230c908847b08f2078418b807091331a0c44c4d0f8e7216244194cfd915a1f746e34cf599ea06fc00b4cf5a83a06fc00c4cd1915e3342678d29b18c351bc34147cd98c21f348c94ceb9c2a0e02657c3a10d711a360f188c30d1931b618b826910791bee37d9164982f353c2d69001222d0a466578ab3182e0a447b3886297571cf463645fd8bfa2eaa16ec6eb05b92fee2fe8bfa99cf0e745064ce1873a0cac1258381175a336e0e28120998f1a5c0444291a4260a42660c6011ef5305e60b8aa320120a4260bc5a3182e1a7c657941082930cdc0a44c1f8d660cbc4244c1785221cf460f460b8c16230460b4c1f9f362aa2062c8c101890a663358c1e85230a4466086ad053133065558de9156632be0ba8aa6994f1ecc6264c97842230348704c9583c60e8423f4c8b98be3d523a7cb330e9d157e2af82d711dd31e618c88ad087a316c63b8c83037248e263bc43d287531a631885b498cf18bc96b8d6a989345ec98b4c358cd247043554c33871e360c1a88355222a210415c915498570e3c7ee870325623ec415c902c98370c8c06a8350981b20fc4218fc6894f40fc38086ff0422129a602c6ed0dde34525f5d48720dd02d604180b494ab1b6c52a4be581de4f8a1acc1c306b12f6e1978e4897af0cd464a4bd382d6496a078c32b01e126964d291f694330ccc50c471f86561c7a5dac7e717690cde93580ee82eb459c35a40ef866a05d2044c0ef011105960b2808882bf057c044416b82d6022208ec11d01110396072808881d303a4044417182e2022205fc0bf011105d619b8088815302a40444019803205d200bc01702e9048600b81208bc7132c2fb85e2977f024c047849b26b52ef64578ead0d012eee5498d4d154d225e1dd8a6c8d2b22a47568893112e1fb42208694975f1eec56d4b5589022d5423d4ba58bb22bc25cfcb0f1e3e221216ec2dd1e8202225ccd0f914912e5e6318667169626720b3c16701110cee2cb8c2086730ce419d4b7f83c618243674a4980161fa45244b5d96ba2a6c5bf831d08360d9c105884101a221ea5bfcb7f0c862b7a5bfcac1063a2d7454d8ca30c46032c75c4041833a391c32180ef057a01025aec31d063e2abc205843113ea0dc45c588bb11462bac5bf862316ba0aec23b81cd1cce3e7496086aa96bb2d7456f4b7f863a0c7c5578b8b11462c242188371081621ec5bf87a1173a2b7a5bfc2c10eee09fc18e8b7f276a409a5c5c431081628b458b88748b4b20fc43185a50dfd2c5e2a3847b08f2066416380708e8b1a7c385c745258113b63018ac1162e04045c585c925e61a7c1d084ed005a2a6c3a28b09258231fc6128127048a) (ReplayFast.packedGroup 6 0x256e1ef871b15a200ec5fa91db097236ec472c8c115d51c6e38d8ce727691c6e1ef887f00762fec12b8afd1496274c509904b11ca3a94557871b15bd0f7e01d83df12b628148ed495b8f6e168c5cd83df12e6256c19e89e12841256e43f803b12b6412a5cdc7b7173525ce30683df80761edc1ef8ae9201a25ca4f0d26d105d25ce4f091db0f6e21fc4b989991602412c06d8add24da0a441168f59071a2a0a4f0c7b700760f7c5fd8ae890071bb4377808887bf1edc4cc8b010d3e2e748ed83df10062b3c07d87b713322c0443f8973173a476c4f0904b01b62a0c1c68f59180e2b725ced00927692e6e1168adc93c300ec1d788590d3e1edc4cc8b010bea180456791db07be200e4f088031a21266635a882f905e2b7a0a2c1450e0520be3db8adc8eb31ad4572435b86b62bea390c7b515b900ee39e93b512821cf49da803b0eb22c0a01dc73d276a1ed401d471b8be2375c1998083161210c41d18e8104061c6c3768daa8e3708bc57a93b511e917c62f885f9817e19045ce45f18be218e432191eb0c8217e416e80ef0e364cac6ba471b877648246fc45f981062c2428d882f0f66220c32f92c119d22e6a2f8cf41077617c478386f10d66146ca1f8cdd188a1c84719853d093517c616e8083161248246ba9422817f0ccc78380be8bd73c7c57c40bf9bae3d044cc81711432187c887800b2192381a052c5f10bd63cec05286230bf203ec608871b073a029419580fb0b2a492c26f8a4d1a821bb41858685017d30466088f3a9a3b12a438140bf817e186a5b3cb6705de186c30f856b00152d9e0b78b669a0317fc6308ad099872934005876904823a9a630c1170cfe3eac5d8867b00150b1621e83a103c6325423d82c5063626a488f4c299012204c15782d71d2d02b60708003015930460848c07a4da0a425e9cb07230a2c025c1d0d915b52dde37593a49393006419c48a7914e3de2224c8951126112434149b594ca036c55c497d90fe0422452c29110fe407241ac6ed023920962188e80882b1bfc43184a308291ffe16d86bc8ffb3f342e1467f8cfe37f2389c8610b590b8638982e10e1d16de42f8419256e3a6c789414b90be106495b814b0b6e217c20c92b70ffa00a469347fd90be106495b8d3108e63c4c45f86631b3634023acc08315b91cc607481528d2317dc02480f91ade076c7d48f4500151066398814b1c52521c20c8d2710be34c42398731014630a43ca8f1310021e043cb8a470d224704624862d0302219a348cdbf01461a443348c4911de18b44b589b48d2336847cb86ae89ff1a3c34844199e261ddc20c859318c21ddc789814b1186164c42f84190cbe212c41284728833217c27f84188da3230c18c875888333c4c461884b02961ddc42f859308320c5c36844199e26164c0a5885f1c5211cc39887cd083234a4461884b0eee1ff43ff8835104b2094441483590961ddc0da8885104b112c3d9849710651ffe0a58e290e62521c6148d1c8ffb3c4c3b389c910be05dc0388c690b2e340422585ef10491d9e8d5910a8eb3164c83f4731829634d2368c7591079147e1cf847e88333c4c461945f1e261ddc20c851f0d0510663bb8f131186078c32f8419139217fc42f847311061ecc2c986d70d7742f48d544198832217c225865f1e26230c425814b0eee217c04184970cf219d4239800b0622358c41a441983c63c4c461884b02961ddc20c8083092e1aec18b87ff106a0bdc64a46bb8832020c42f8473029630a478987fd0da61b442c885f300e2340410481770b2e0cec2528d1c8ad346ac5c1451f8b2651ba272c58b1a7911c63418892876320dc2c4800a86ff15bc2b4861886f3350c08e837f0dda1cd2141c67b0cfe002a0a5cf130eee1ce41418d0106f2052c04887df1a1e1dfc2c488371122217c693851f1846109c2388f8a8297052c42f8f1309921ce477f87dd08e61ecc37691d5050634041d88d291a56349c78984c90e720a0c68085930c1213e44be84a3139235ac31193f68763217c78984c90e723bfc3ee8473050634043d9837909ca048c0258d2b110a349c21389bd0d76128c4e48c1117e2301a0a5cf130e72052c1d887e12506002a1d8c3b1180e1cc442f84e5021e2ddc3c08c0b15591cc678987391a8211145e943b1872e217c0778379070607240e087308297052c1d080ef06f229341c1414b89720a0c680885f09ca043c5bb83b11a4e3adc225808308e6052c6128da10baa173c6d28035016e20fc2ce87970f2a234c02e89210e050ec6789859301de1ce43bb83b10e53230c41943b186f2217c78987b30fba1ca42398dc907110de61418d0106f212e426684c907611cc67d2844a8763040442f85d308961754041865f08e6052c78985930e72217c2cb89c9089617ec31c86cf0372330c68a903686f30a0c680885f09ca3c4c39c87771a820ec408981b9038a071c01e804b0dda3bfc39887b30fba0de423987670296220a3b3c7390b2626f446184af08f6205441e8d13058a47f486843b19e261ce46a084e50eee217c3f08f2b0e663bfc36c8847180a09341bc837f283a0c2c0058f0f180e343c46191a90ecd0a0e7898739099e35041d8811f05050ec63bb8f13114a139439c84cf2056012c6948bc50bca17844e4865f0bde349c3138bf10d52301c2bb80db0761229639c84cf114a1f843998a411a1e)) (q (ReplayFast.packedGroup 6 0x130e7ba85e90cc628da245cdb10b46189c51f8a3b0916293c7f384c301b61fdc51144c38b463f9c1fa831f06a6085c51381490459122e51d8627147e0fd418f8cbd1446122c2cb8c3b146d122e18f83f522c2211424580d50df20d4a245c31f108a458403a8073009a122c487892d02b607d4883448b863e21144f189a30dbe4384467434b8106280a17ec48909150b5e45d8f7283a70c4446181e30d7211fc84c925283a30cac48991b71f39073e2588d7b0b8506a67838088828f15fc1674107803e002a02dc73b092d015e05a8af10e021bfc105805b00ae15dc08382fd09462c345788a5713be287c10b82111516051c2548a2101ae40044658ad715ca237402381a914e6012428e41a983a617420a3c33d09462bc45638ae50c86435c0a386030cbe340c539410782ee0164251820b13be287c31186a10c522b94563917321ae06bc7728603154235ec56b89030422282405487fa80af015c58486ff09461c041058a57143e204c40482d7020e188c0c186290d5e2b94563865f21ae06bc5509067042e17b41808ad7126219942af41079012204c16b80570e02082c52b89df143e1ac435481d3039e27445398081164224d41809155041e2a8420d83ad06de03d42aa9033158d016e584870104161bfc5788a57143e041c02d85210a5e14a47ec92430d62204c4e881a905ae020449a830122aa3be45504107961a2c2437f84a30e0202d45788a5713be287c1a58217042208645458c2919da239c2bb857912ae237c02381d1158e12a406b89d51f7a16bc35086a7020e2b5c26084c315f61d0426784fd009229cc2e8c3910269130e47b81b311e5041e2e785d1020e416c261451d8bee13ec28184cf092d07464ef8a5711ce253c25185a3095a227c06581d114e6180c4f641d18722277c50f8131026a04040e886a51e7e28240d98ad7178a2bea1a5c701041602d417ecaa1035f106c0aec32b25d102d65848b0f0f1625145878b090f162bc457285a3161a295c4ef8a1f016a0cf41a58ad705fa20fc42086e10db61b7c63788650c4618b431594a514e60afc38388d10946252c4aa85c512163f0402e80cb02060fdc05d85d1035e057215fc2b5123e33b4469895702060afc2e942fd95ae1e2c2d18a5713be287c94b86ff09464eb45398c6f10ca188c316862b056a171467688e713c2032c4a78393041e12b468f8a09135a274435088ef05fa204a1a5cb0f0f1617a41a592970dfe082c251898d0b790d2e2f486db0dba31bc57d8b030c462f1477285c10d2e12c468a40b595e22c3c584878b154214742d18a5713be258c10b8219151626e405a834b15ad14761fe862d10d50d2e4ef8a570f16168c4b1821904a2458455a8ae5143e25fc37f89e110d60d2c1a3851d0a523f6492188130cca157c16b92668a3b082c12885a314ae277c50f88e71852237c4a78047095a282432f86650d4a2d1479f8135062606cc539851d1c09278631588e71852253c3508e7292ff1e2c8b08ab50db6138457d49638e021c1c43188650dbe18b431583fb1d2502d65878b090f162a848b08ab515ca2c344f08a731d5242a44dc897f0e021c1c5d186d909462bec4b180b492ff09445878aa114ae277c1c890a90f1631bc432862b0696239c61488df0d4e25fa4dccb0f16121e2c52b89b893c32c3c584878b1542458455a83b7237526e658193251ab21b7441449998dc225ce19288448f7315e43dc92ec913f45cc572460d848a09d228ec74115f5136ea1994370705006e00d86f30a390dfe1cf8bb1070634e4526837f0bc908766ef82cf043a1cf47f384db0b2b106c45a8b2b077726e409e421d875e364c42c860d043a0cac5918d89167e303a10ec3af1b261d6c44f83af133241ac1958bf5009625cc1dd865f19c216549c684eb149a115c7988bad099a0d9c471821d06ee18721ddc2cf0776220c16749999fce25ce98a842510c62b8a167c2cf0c024d541ad8973240a2c3a4b9c99915420b3c30093551612278457d913d15150b3e4b98999059d2cee2fa8baa93c31cf44cc897313c22814167c2cf26c1278653989e115162664550838d161e302c1489009059d26664cc8b3b15c92cfe19484ea96773f9c3568d7506b52c8e1d7843b167645145914b3b86560ebc1c29159065207e43008d0d08ae30f2591c12117b527860ba8ae493331d6c27a835a90a307744284973818a00a4132495b9182042228ec76f0ee615b428e475987ca111622284430015113662f903086b72c0c584835b0eb22c3c3bd8ac71c1e188c30085bd09463c52082c10502062c8a1bac8b5075e106c0f2c479090206ec71081e486b72b941ad8af116062c248e9844c86b7168c57280c51fcd00ee1ad803b1f350d6e1ba8f1300760eec1ad837510be1ecc804895b128b2e944a2495b81062b9440b88a907be0a446608a9312833cec6d8437586b60eec01d87b3089a25041ba8ae292830eec572844d81061ad45874375967e2cec44e844d0392215400583750ade1cca472c08906d11c8642386ef0dda0224185471b867221221adc71b07760d6c0418adb0e360eec1ad80830e411c6e1dd894087bf0ebc8e443bb87be0eec4cc8b0687770f7c1dd871b284608b456f471b8e3627821ddc03b18d617d438d803b17ea0e7419583df07764ed43d98ad119c2256c399824509d6303c2138c2311c9) (ReplayFast.packedGroup 6 0x219c29982b700fe007402d815911ae24ec480806502460c7c46686f9072a0d3c42285a703ed05660329075160a0fd442f831f067a0efc0bb862d02fa3d3457683cd0716230c0f184272675016e00e80ad07ea0c7c19e916110ce188c02d815b0c5a33640be8f4d200a0f34883838b0526109c0f5831902b2281c55d8c9f032e2b2a0add16107ea219c29980ad056e009403f831f11ae244437c884500f6000c0f581f5079501ee0569161056e0fd4433853300fe0094475892f11ae244418f8d07265e02e40ad807b035a174202dd161003a02b483a831f15be016c57582250b461be44228c3b25e5089683a8aeb14260efc238833d1e4245841fa88670a6602b415b802500fe0c7c560903102fa441c68081eb032f0adc0128d070df24cbc422892f0b3e167446a405ba0ea2b7c1df8471067a3c848b083f510ce14cc31180ad056e1ddc00e802500fe0c7c7548ced04224c44245822501de045c1bf401da0ea01941fa831f003a2c145368391197a0aaa00ec197003a016c1fa885f10ce10942d18a6507220aae8438d070555016e00e83f5032e219c8b080ad0b6e1d3402d86fd06a6189c3388a6686a70fd45308391210e0aaa02dc5a300ca065c8b0877707ea219c31185b7044a1d3400e805500b60c6429980ad056e0094105807f063e0e7c0778275047a02a415589eb14ce3aa410886f911ce233c422859d14c604741bf42aba2c20fd44338533015a0adc012807f063e0e4475188d711d640c4488892f04224cbc752815a803b019442f819722c20fd443385330c4602b415b8777004a082c238807f063e2b8457683531faa3aa4475892f05562a1c18c839f04ea08f495b82111a0e089499780a900390f461cf860c85570cf41288108832f02b410b806507a20aac42f833d077e2a1c461839f032d0f4615583f510be0efc4339005092e3d341e8449791860cf41c5819705250f4618f807f015a00941fa886722c214cc37c8845056e1a7c2bc834e85571a7c056806507a20aac570835380b60d4a155c06522c20aac3bb84971d8616da1e8c58b118645843bb88330fb216da155c0ad22c20adc1fa88670a66009403f831f14ca0e4465e82aa86a7085c543402b83c600ac35c4197863229340cb86d08057162c763883b1d924264015415991863252070c03d001502b618f83f506a6219c0c391610a661ddc26180231bf611c4032807f0b6e02b42d380b107a203841c8838d142e2c3454390a9103e2bdc00e83cd1f1a028c818401d91ae244431181592062056c570869f0346089430d910f0e3a126c00e811d17610f461fa886722c214cc03f89012152235a0fac3d10856056a056c31f07ea0d4c433818722c214cc0118dfb00ca01fc42280ad0722033450b8fc120c102b618f91610b6e1d341fa835307ea219c0c391610a66008c03f831f2152438446b88eb1222240449780ad03ea4cba261c31f07ea0d4c0118dfb20ea019403f8b051426458443383910a66061c2db90a90e9a235c4758ced120224bc05685a701aa157a0faccd907ea219c8b0831f0b4e0354422815b035a4e4461784c303e91746853939088e31554457868108e2020c56e8555115e3ab2238c08308e20fd474e8ade88e34584238874d0b6d15e62d39030832f11e494e819688e3020c56e855511561f5c21fc895087e11c22aac0830ba222b404185d122c216dc3eb8777002615522afcfc1108901962af91610af2019470f8f608aab1a8444940658af20194572857910be229c2aa46a1912a109c0e49391093609fc2b587708af3020c2afc065028e41d458443c9912a4a9c3f6810c863711f418d89a90126023c1e440658abe00a4032455f80ca0fd42bc86a1117e157c6fd86a7180629fa353c38d1fad157e10b855f14fd1a868b085b70e9a0fd443385331d5215e4032807f21521a844e188eb11ae22fc49789010d4e085c2af8a7c8d4f168c1fa831f1bf60d4c056838d180629f2350d1610b6e0fd4433862300ca0c7c3508fbb06a51a868b0877707ea219c311822521521d342998ea900fe0c7c012821111d6235c4978911265e3d04054815b00f610ac14493908af301941fa9075262217c456f40658d4241d435388bf0d4241d435380651fce0fd442f85790dd62fb2353c85f28b636c22bcc31f07ea01947f386a720ea15e435083f510be0efc8b08bed0eee1f5484446a78d4201947f383f510be0efc8b0877720ea2fb456086eb0faa22fc39b90888d431a9c0328fe720ea2b0439b8f9522762984350838d14f11a9e0328fe720ea0e8c460831f07ea21542bcc7370e7e225c8478a8480cb25042bc80648d430fd418f834f174e0cf46058fb91ba115e646085791f2a1cdc2e8d07515bd15e655c83f5063e29944da908f069e29f41c5823a8aab10946d8406595b621fc1fa831f21b21b6c42283e315722b7c2aa8a7d00ca02946d84555842e3f141a944c380f6056a245c6f90f16284c9ba8ad080ff122c51984c3149e155403f8ba70abe085c513455f8c0201922aad075149501fe45f807f14ae00a4601805480ff01fc2bf8a23071a289a261c3f5063e130c065834f0722288c1a9820b07164014513884b091628cc8b088670eee16dc3c5862314960c6451d822500b603a411e82748a3b016c51d44fd8f16204a261c48b14660fd42a188670c46170426185fb147d))) (q (q (ReplayFast.packedGroup 6 0x96c529832b147e026c04f84990c46189c51d8a331ae6291c357865f00f5126601592fc84b70c64859841b11724444240843b24a10276075802d144d00ae1c5809d013e00ac51183911456096c22888111495114612d80eb144e230c2a7845114ae294c24c814b91860c644428883084e320c23c81dd07de1f6c0a588648933230c0758a270a9e295c2288a530632096c44284271a2611e42c883ef093220e212dc0eb144e096c52587b304ed11464618319035e106c1118d23138a078462e8b5a84b703ac513832b0f66096c0ac8a5684b722bc21e82a5113100ae0758a2703c600ac5258eed0f66056452b88af087a441444c41598f6603ac51387b70f76291c52186eb2271018e37582450e6a1384667872700c603ba015c38b109603ac513831911861a34526851d0055025e07a8097044648aa096c5fd01dd03ae0968a370a86026c04f80eb147e04ae33186ae81d701cc03a804f00ee013402881590fea096c52780eb0726288c2a1807300ea013c03b804d00a204ac68284511cee292c32f946082b3096c52780eb0726288c4cf8a530c12078c2288a4b2176188c461838b02b2109c6bf847a88a3150c0398075009e01dc0268051025641ec68241598a8601cc03a804f00ee0134028812b1a0a182c12d8a4f01d60e4c51185431186221c32f945e825b096c52780eb0726288c1c78a2b0716150c0398075009e01dc0268051025634141288913022e1c7c3b0822f1722109c6928887110a291c32f87bb0abe292c2f9815881d70944096839701d504b62998a23013a026412d8a4f0ba2294c12f822f2036082c04d8825145e4014515832b07020e14080812d01961142299c09d0132096c52785d114a6097c11783a10a6628dc48991bb1456401451745338a8619bc29988870cbe198ca308a3e8a6701cc03a804f00ee0134028812b1a0a027404c854304be14cc386822f084e220493c8a37074237341c345338a8619bc441865f0a6634ac51f85cd28c2288a2e6c07300ea013c03b804d00a204ac68285430a66220c04c809b0266173462b45338a862214213809d0132097c1178a370ce228cc93c8a23013a026412d8a4f04be08bc04d85330266036c0808a2b06560e22338c09d0132150c12f8a371106197c4428427045e21fc128809b1f56288c09981010712177c199832b0bce0424517466f8a8601cc03a804f00ee0134028812b1a0a182e83d8a4a8ba319bc515841b01320cac80d820b01360d9c1b6839b01961a022acc3970ab232a434181e316c9096e12d85d114a5096e74d8a4b00e601d40278077009a01440958d05092e436452b412b825628ac12d866e82570cac09545fd896216f212dc12b0bfa04ac3508a4f04b622d43058a5284b704ac3508a4f0716013c03b805100ea0134039825b0fea3e04525803b0ef219c2350c38f0bfb0cac515412b809e01dc0288075009a01cc12d87f50256082c36e85fd1aa6292a2fec5fd14a632cc51d45fd809e0144039807500ee0134095820b04b635643fa412b825628ac2fe947f149d17f62fe8a5304b61ad451d4671813a027c40745fd8256096c515804f00ee014403a804d00e61fd43c085fd147e425c519809d013e1ab433845fd809e01dc0288075009a01cc12d87f50f02182c04e809f0bfa19c6525803b101d182e1c5838d144619c43058a3e8ce3425c5068a328bfb1cdc04c809b1f2a17f45118a3301b604d2299c09901360e4c09a412b809e0144039807500ee013412d867114a604ac3fa8d0707de0d9c065809901360e2c2994681826a288a338c6710256032c04c809b026a288c20d8db48ce30e2c20d8366825719c40958a528ce3096c1b683ef0b6e219212dc75b04b51836375897b099e32b49c9894889fb027404f84fc8abf28fc6d290b10cbe188c60f8a3a814b28fc52b8da52162198c0528a36892f21fc2a1425b892e294c04e809f04b613f4525425b9456157c3ab822f04b514d64788cf484b7085c04e809904b5125e24b85d1149d125e29a8a4b04a2027404f84970c1a204c0758777175118361c9838f144628ac470841b1d61125e375860d071e125a306c8bb147e14d45258251013a027c40980eb0eee106c43d8623216114d62af88b90dd61f543cd876d106614d45f086768ba305d451d455f8abe1cf4527838f0eb628aa2afc25101d6406c105832b0e72292c2bc836d0abe0d9a2d3c11f249115e604e809f083613f4529455f8196026404d8533826a0eb451144c38dd61cd49248384892f37cc515448b90f20c021e6cb0f26860fa21e5c5c509460dca1cac865174616941fc83f71332247a1bfc32b23150d6e50e823118aa157426043538dd6457a167d1a30d550aae0ee86c904cb1f6c9854225875a1ae20cbc29707d5056e1d58c70828f0c4c03840ad80e246ac6184065859e4824032407b8d6618641978513011901960a382cf06b60524132401d96ce146c19c400388e200740018065161a40145454003832e02b4012807f07ea0c7c8b08867056e14cc46b86f9122221140ad807b000607ac99b41f58da242640d6c5fb2175065e2389075003a2c240328b0d07ea0c7c4338b4f02fa3d3457883cd0722109c3468a7282b702b49c881eb00f505662c5929a803b016c00e80ad07ea219c0ac815b272207ac8b080ad063e1be403d884482b702b4012916107ea) (ReplayFast.packedGroup 6 0x10ba095ca8121b22a12075c5730d39039e1c28cdb0701038e3a384f880af2bec36d80568137020c20d88a3077500de3a086eb173100d60f185f7006a42ea00cc8ad16e603aa008c41b1eba00dc0084017915a020c1d68405065a2fcc21b809b11e2076c00c8017026e0da2052c2e50e49026e20284e8813300cc35b8da1034901e64418ae4806f12041638f5c806b164c94d81d3050500ce01a80330716029450b80e314360264505832b006e27ac1c989ef0e82022c122807f012213341f784c31a0e283a01bc035065601e444592d905921c5c501403580660e2c0528a170132282c4f9838f072227bc4f5874100920cdc1228ccf0256039a019c035006627fc0718a1b014a285c04c8a0b08321e2c1a98a12806701e404c8a0b006a27fc656865f099e038c50d80370066280c0418d39143e219444183ef0f6606ac4f7909504ba27cc01cc20b02b900d601a809b140d00d601c89ef006e00cc12f82fb006a038c50d80a5142e026450584190f16284c39c87d51cbd00d601c89ef212a27cc0718a1b00f200d427789ea806b00e44f78033006e097410a820b00f242544f985fb0d3e02645058123009600d44ff84cf0d163be201ac02b01c6286c03c85a3006600d44cd890d026604c441f817f089a218a01cc0790bf6038c50d8099141600cc01a80390e820764509878b02b227cc01683ab13d6193c0f989ff0baa04cc098865f039a032c2ed814083e701e42fd80e31436026450584cf0c1a25dc58a8a0e83b301e42fd809914160c64461859304ee1f840ee81f5038b3fb436a415981c6286c04c8a0b000613844fb40eb93ba002a071c07901c6281c1428a0281c701e40528a1702b2038c4f78393071e27ac58c89f281c7026450580eb038a27ac0ec80e2838b029450b809914160e444f9841b00fd05660ac89f3006e00cc0e2902113dd071604c8a0b0216038a0acc033006a05644f590b3019604c20accb1900f104ae3778e1480f327ec03c89ef0132282c104810b899e1d041cf824713ce350441a40d99c761f84917407993f608240528a170132282c03c8393071e27ac4f9869b140501e603c909513e501e60158033006e0974105825f055e27ec04c8a0b00f200d44cd8397035e286c501869b13d604c409980d901960dbc1f7921110ce148431388d703e503ae04c8741141502ae4578559058902960558a07014a038e04d89fe81570264505873d17f6029410489fa813700d401c85d50cc6026a052c5f501322eac505409f874a2f5a04ecd5f01c6131c077409b8696287a04cc0370072315203fc32b048a49041cc8c471c2a30141b4407b96862a5203bc29f052e05ac0b0851100e101d63a3917880e718bc7aa402b8056293c0398a3b1fce03ac9048a2680e703ac513802b149e0e9c11d88c10056293c0758a27172a150c0398a5310fe0292039c0eb144e00ac527873f228203ac513802b074e293a02dc40b0ced01462c58ec90d99013e32590be809b0594038402b815628ac03b807500e60144026804f00560ccc0778a2f0006294c03d8a3f133e1fd436e8f6d00fe28dc86284c714ae016c1bd8a4d0cf6179203fc59714760a14519407b80560ccc51780ab1456000c529809d0a8500ae04f8a5700fe28fc0558a2b005603ac51380990136016c2188a4d145e000c52988bb00f6290c92f81010266288c0f18a3b0c7a19d48ef86d32752159c2b18d4280f702ac5158431145e000c52988bb084e03ac513839f17b2292c18c807b0f4a31745f08ecc80f703ac3688a2680b703ac513839f015628ac03d8a5309fa016c4618a4a80f702ac515802b021601ec525410b81d6289c04c809b0d1a288c09a80db17fa28ca02dc0eb144e13f402d8a4b145e0c6423c847f07de47f40ee88650b221ddc13285b6813f01fc51f80eb144e02ac51588af054a1a0c07e8ddb145e000c529407f8056026404d809f00fe04040998a23022e28dc095854280ff01fc52980eb144e0e7c04e8bef14ad027603d809d1495038e08b91e717663eac2b78a4c813b026c04f88b9013a288c24c86ae813b02ac515802b0132026c04f81350d5e036c32f8a3319f228ea03fc0eb144e0e7c0558a2b0056026404d809d144601fc51783e10265027604d809f092e295c35790b1013a189c51940ab81d6289c0168a23065603ac51383990056026403b807500e6014404d804d009e086c0ac8d0501c628dc09a81330156042a0acc32b01d6289c1cc807700ea01cc028804d009e09149208c470e8238540e286eb180a49fc0ac87f5041647bc6aa8a4a81c70cf401580eb013201d4028809b009a1b6c09a80e3019623ec480836b11ee25441058703095a001c25e823718a9086e12d8a3f144600ac04c809b026a04cc067810b146e3dd43318542821701cc03a804f00ee013402880eb144e04046238d05067a278c4d185c902162f7c4828909045e247481f895d18aa1304003848504361c0a12dca23065603ac51383990056026404d813501960da40758a27073215e42288a4a82b303ac513800b149a48ca015c02b1496150c03dc1591dd900ae0158a3f00f628ac1c88a2304b6294c7ba84998cbe376c52b866320a5096e03d8a2b0722288c0158a3f0716125c52b825b0cc6027451b8a332376189c6d88a2e84b700ac6d2409d8cbe198c5e0407b81d6289c1c5802b013a)) (q (ReplayFast.packedGroup 6 0x33ea00dcf730bda20d49a982d7022228e42058e470caa190c00d829702720ce4074806907ca118422d8150827317b425884c70de2054c8cc84f7113204e427d41118bda04442318aa682a7134472c4111877e118c16b8111076e01240798b330a6a006c28186f101d201a40a945359a7e43045f045038caa006c27b85032332054c25880688a0703a42638e9082234d4c16b810881e703cc08844638c86223c3a793de87bf32b4267868912910f261cf8295866e091492a400990820c8419187030012248200dc6551c8e190c14a801a87830e3c6f7437599fe2baa088c3b702210c6e1d293a907090b663a5826e84f713342c4850084f301241d281990016090413c8071096a140c29f85bc8227044c18a419980920e940cc807114a212c413c823d27521cc213cc279058609ea0ccc4b50b02140a07dc3a51d75031e1d68ae315ca078c55c8035194a182485d8ac907c6197c311833b094a453c44386b710ce0f04350409b95c600562128c6e802302541ef8ae3113a031c0088f690d2a005484c8be116f62ed41e44015812a004400a83df15c622747b4935301f6229c43a813d0f46066418d4011818e29f404a80fb07be2b8c0088a9315be3fa456e4011914e0b641ba801101350f7e07d8adf012a229c42f878b07be109443143df87be025434a88a9018e29f47be8a6508c62a4c1c68c0b0522205c3f383c888c7180450a43df81f62b7c3c58095114e2b646e1809507be2a4c50a884b1c490f7e07d8add0bea2b7a07dc0951002153407d8a93018e29f46f2934515c503ee04a874307bd025607d8ad90e0e03ec56c88c1152602548848ade812b02541488065018e20046a640958a6a0fbc2a38ae3012a398c56f40958a6a47f407d8ad911821d2445a88bf08c6025245fc79d0b22230498587db03ba366245ad1fd0f3a10d421984530fb62146985858b0b222144005485580de0c5c14b801b267914d607d8ad911820e8c60a84310a6a49723a4c0fb15b21d245498707a8b21c1a3a4cadd0a8e2b8c0638633a68a29f22fac0c70b2b3fa453e40fb81f62ae42ca86ad15bd1656032859515c6436456d80fb20122ae22cac0fb1572212c45a8547052216547128c3c8b2b1a7c06381088023379445a83af0836004488681990279151e425854681f703ec2ca83a3241a2b8c0328adf0bea436442c873d15b5165676f80fb80ca03ec56d859515c6436474d8ade8b2b168c34f80c7109637942ca88d481f70e8c39e85a310aa03ec08080c700ca22fc60a83b3843a229207dc0651ee22b22063c9e9241203ec21283b3018e2b6a1d9d20901f61094453806515c643643198ade81f703ec55c83b9109638946f840fb81f6021453240fb81f62a4c1d98ae3116a2f9a1d9c0fb15260ecc3a491c901f62a4c46b8adb09ea31bc56f48d780ca43642bf8ade81f7339407d8ac88793005475688a7087a0f2246acbbb0a8f2b8477091f70a8e10c44d24129865a04a2047c093011e126a18dc43d162e0e7c18d4359810611941f283591391108e0ce842306d1234e6e281f4919f2f845a345bba08232b45e287390fbe16ea466cbb703e9232e02e895481cf0cd407348c781de04748ac489f81123bcc8a2489b92c204ca1bac8b51efa0dd244cd1530d31225e16985d686eb0dd463282c71c8d224e2238dad16d521b604485c090d71bac3f48774906b21b49f28b329053106c8b6480f925608222e3c6030b8d1fee37987728e6b21e4405403b80761cd23fbc093073e293464047f5843e056a3f6c2b50faf062413242ed865a10c4202839702ba39c41c082ed1cf9046e69c811b21b91cfe2db88628e6f397457d473591362bfa392c72f28111c76030876e8e2f08ec0fa47158db62af2386c6db15991c1e1d7913b012a08721cac21b02650afe0f98132805700ac1ca4033806600ac15f46c9805643aa082c033005604121abc03300560d5a35ac02b0066305a359c03300562e5a358c02b18551a9e01580331865129e0158033094d1a86019802b17c51a76015803318911a6e0198714832b00cc0158194850300ac140468b806600ac8c140c38066030a340c03300562672338c02b006641da0eac02b00660752002c03300560012337c033005644521dac02b076900c601580308c9f00ac48f460d80563f2a100c02b04010306019802b0181029e01580a68c1700cc68f45db80562faa2ebc02b1d2d17460158fb0842700ac10945cd80664b3a2bcc02b0066260a06bc02b0066035a184c03300560c222b3c02b12f109ae015803304d5158e0158ba08abf00ac4144559806635222a1c02b00663142299c02b0066332a28ec0331f8113f6019802b23c513e6019802b230113be01591f489d300ac6b64499805600cc892449780662db2228c02b194111360158d56885f00ac86d43e1806640ca1ddc0331f790e9e019903e86f700ac0199078869700cc4d042e5806600ac80342c5805600cc80542af806600ac2eb4285805600cc7c64265805640c212fc03300563d8a12ec0331e7d096e0198e54801300cc00442478066232a11dc033119d086e01988c6841300cc0158b2083eb00cc0158ddc83e700ac01988ee83b300cc01588d883a700cc01588e8810300cc0158080835700ac46b41a5805623aa02ec02b00b905fe01588e682b300ac5a84133805633b2098c0330056) (q (ReplayFast.packedGroup 6 0x105c90891ab0bf630c2015c01115c2066404d802b1572052c53e839314ca03d4445832b06fe0b244719211235639042c68b5e8297066404d802b15721a7c4e1832b011a14840a5886310ca1f5c15a83f7154e2e8c2e1414b9ec2066404d802b15720e2c0088ae11186052c57281d114ca0e4c53e832b0a8e0c6404680371ae620e43ce8adc830b0cac046864b0a8e230c85f86cd030a11543938201981221b20c2c32b011a0c6423c8a4d030a0d920e8c1e30bfe013c9088d0a829722ac2a740c7969607cc100402b83a22a9c04d819900222b84063839300562b7c461854f15ca29f404d8199071609dc01bc7b3029500ae53e833d138620043c58c6f0c5e18c431b802b0b4a2b6c4cc92410c9e10ec01b888c818f217c0e88aa70b46026c0cc89c314ca0d240558ae5018e2b7c3c58b4b040216946468ac9067612940f940c79186031a1a4ca65005a06620e8c199013607441df833d0716270c202843109c22b6c1a48adf1186326a1a4c6db28ca1e2c6378c2710ca18c415a856283a300445708a7d072617d4532409b83320e2c0088ae110be2b641a48a7d0726299412f8ab901362b7c0e8801723762b947a580b3159107460cc834900222b8453e839304be2ae41c5885f084a2b648e685b310c61bdc25487950b6e1e5c04d8adf14ca270c5538b4f026617340f3899907c60d4c0e8425f8656299456c89c3280603d496c888b271a2a9c90881f90a4228a44898ae51e9636848558ea50d6e097a1a4c34910be1094431878b15be1e543cb8ad906922ae47e18add10be10940cc838b1386219c1f785b30dee00b440f8c7915b62b946df87cd186a080ca4a869c8b6716b42d980cb1f6e3f121a4c199005a0cac1a48adf18f22b943b38aa7080a10c43f1c3e70f43399c76a476783320cac56c838b138635cc5a790ab15ba3a9440f8adb0abf1b6c3e6869c86930664195808d0a422b642d189c306922a9c3c58c6f0c5a18dc432817f07de253c9d3820b11a10d260cc838b18e210c476d820b184e2b6a0ccc01115c22a4c1c7839114fa29941a4876715b22a4c30180f30226066456f82790e822b6c36d878b1bee4a5c10c855e84f3180c079811304f1066630187470331044e0ed81128ecf0044570838b071e29f41c88a6500062a9c2188edb15b61a3456f874f8db61e2c3a5c701068e2192031c65f0d062b9444188870f66109c3468adf105e1eec0318ada8d4f17fc630434980222b841c88a6507160d248dd86f886932ae4353838b00222b841c78a7d07222994564874b15be000c1a48aa708623b6c56d8e6303c60fbc430847b236222bc17d938515c91d2e346872988621be60018aa68d730c6435c46a79572217c2128ac90693219c1a48d4e8d2b2b94455869488971e2c4e18ccd0dba317c42285a50fad0ade62f87d680731b6c1f782b7152600e494b42b78db61c0436d8ad907f6157a0f4c1e911a507b622383330fc62cc408681c30d4d02be56f8865056e270c09989610eee217c2cb874b0f021be42d8844b108a07b4057821b13822b6c3ea87390b261ca23a5c6fd10c91c4e37e87128e9332d44e88e4310111d0e2d88b1d01bd0afe6108c67057d1cc691482a28e0f1dcc3b78f0d0ada3802076c5bd0b8212d407680708a5b30d447686a0813330d404c41bb863211e45f4917903761f82277c6db18aa0b84469425b9b421aa4431886704b614b427746b192ce32a2353cdcb18e60e2234acb731c72002c27f8d8c80a7014c40446058722036c6c883c506aa0c8410d83fb0265170e2708ada89cf3ad43ed8833217a139c038850d0ae909862f785c28043008401282608beb078c1cd8405086211ec4618b7c8b87133c39c8d4112f604742f0457f842e18a435885ab0d4d154e040893489cb164c2fd946f0d061d9c36a831703ba13940054199833203e40054547872e16442c58a4d1a2514fe6ae89c48a7b0c6462144f39532036c53543b3847625921cec6ef0dda04dc18540bd80223a6c04180650b4602f209cc3f90509003609c800d073a13d454f8ac510b629c406d83b315124f1c1c68351063e13ca29ad26d00210ece2bf8139801a004409c8b0f017b49b405e83b282d705ac1f344f78d6e08220a4d1571a6d02f67f3814901790e7609c84f7001b18049aa800c8407154c10142ed8a3a1c0a101c1f31059050e21c8379149a1fa4426411ba7ea022204ac4ad0e0500368048139001a025205fc57d00ba25ba042c6011be10036300903d027218040069367066617e46eb8331074600a64128431080e080c0a1824e801b35d40428b0715f200a458087a90c020e746358e57001a250c17685bd0b86055c7b291eb0c824bfc79c84171df2227c08d82c3087211da042cebf010a1ea40068bfa810b04e49048ebf096218e429e8cc7017e4d9a014c08500510ea66008fa880530ea45028139161e00a467388a506664ee44124029805218149aa81390a6a4c140cf8ae28a6b0ea409c8825045e4b942fc8ae28a0704e427bcfe70129118e0fc824e88c325f4148445b925208220c8c19119e9035606a80dd072910468a28d1482a32864005413981060042020cbaf15bd007620d8f73065a007409c8a391c8e0a5c905841108b601046514139865a3dcc59987a11e7a03dc046845b234201848ba401d8c8634fc0b4801d21ed04465328aa70722) (ReplayFast.packedGroup 6 0x18e01b803f15be018c46180ab015e01dc360882b08f902be055803f15be230c01b8033152614fc43e87770f36317456e81e10dba11f418c915514f902ae01f8adf11860044570803315260fbc2058be1154e16443d288390632417453e40639186018c5f086510b221e9436984691071018e461806300ee31744158e9880ef16444618e45119e20c49814063918614fc43e898118b900fe0198a93100201dc57188bb028e2b7403183bf081610fc57286dd0ef220bc3808cff1106084410c803f19be1ffc5c94063815e01dc57188bb028600cc549801115c20e2c1c7839114fa29940f180ab220a018a057c14715ba00cc5498595073e00cc5498aa7063e051c56e807715c622ec4008037138602bc290865106fe20bc06b92ed11060fbc1f883f30aa20a141ab40d795ba1b743bc8cff069e1c0425180d71d1e2ae21bfc07715c600dc45d889515c9051e03b899f15c501de0198a93028e2b941bf840300ed0dfe1fe8e62828f2ef40a34077828e00cc7778aa70f160dfa026c29d052e01dc005850d215e0132204c29d052e068c005850d215e01349af437f90c60b243dd82e9a8d22b6a164c9c31106221476287350591051e40080331526270c56e877b028e20bc2018e9d199a41146b383fd05760b6c76282c982b2125c40442bb8ea61d5437485250aae226c2834147806e2b944578894828720042bb814315c6051c57282bb0066050c57181471dde2a9c17480370f1621941f782c90dd60dfc4f2807086ff150442e42c98aee00cc0a18ae3028e00dc7778aa705d21e2c40982fb10ca0fbc375880100da0b242b08cb885930b24005829d109d0ba65c18ae48593058492e42bb95ba20bc71f414782862b8c0198a93115e11c42248aa6828722ec2bb8801006e00cc549814314fa33dc5728bbb08160ccc16482bb1fd211f456e81e1241601c20a1c037073e1634057c8bb17c21eb423c81e1028d02ae45d864d0ca62714328841d1229018e0f180630da500de0198a9301562b8c01b80af15be162c22286f8815f02ac0574037815600dc56f80af95c600cc0a1403781562b8c01b803326161ddc05740ab887a2b9401b842701560ba456f930b0a7e31745fb898085d302ac21e8ae5084e0ba401fc8bb007d0d5e036865110fa2ccc8228adc85d322ec2138be108aa19445fb86d2815710f4572842701562932164c6510a8221f2055c8bb0b16160c56f8be1007d00de0198a9308be0ba42298037059210dc2208aa70016162c56f80ab20ea2b8a164cae5006e15dc22982e908be0044570803315260aec18c858b106220ac53e800b1c8a10d45719005154d0aee17d8adf102620443bb878b0f7620bc5718adb10fa1bac3b782bb138900de229845f006600dc56f80ab15c6050e3c580af88623bd2055c877081221d201fd04508422b7201bc2e9084e00dc32f86831eb500de22e845908be00cc54986d50da61b1c3948ae2806700fc56f88c30066153c5724033807e2b7c46182c90a8e00cc18c8037261620ec1ab873b06be3ddc56d842703c2306475a8adc806700cc56d82c9029602ac5328a7d079e523c0a18ab913862b241f18cf328f20afa019c2c902962ae40558a6514fa00ac01f833d13861c240a18ac907c633cc19d947918ce00cc8078d59057e14cc85586a08067270c057820f0e2600cc36f8b6286bf0c641d58478806f0eac01b435787de484443285910eee4c2a165c79502b1025e0f08eb4807f00fc5538431033100fe16482cb15ca0d7c56d837f110e00fc3368143159100fe40082cb15ca0b241af8adb06fe221441787b3169630b41df832b0d3e270c06383571572172401f9241011621bc623808d012e10ec286812100de45a43b8437f872e0cac4e1842708564904a198bf102962ae4063854b0532002c08f8ac886bf0b2416590d915c90d26457843f0e562d043f8800a85970b2419e869f05962ef456e42cb93863a7467f86dd1ab2383c0c482b518be0994099844b0ac612a419285cc85932b8c0d78ae31176267c5d48829059632ea0a1c5c90d3e21fc195839702862b6c1af819906922a9c56f8bd908520b221afc5ef0872293414190e48693151c43f814315b60e5c195838117e20664689822f023e01bc5ac83491a4a2b721a4c06d0fb61e748c7930b0a1a0b9c00542c997b21eec213842b11060e042a1822f096d050e1cb832b0bde09842678b290bc20a0c0a1943284bf217c4e18ad9084a096a0cccbf1081e33d459640ab8296097c0558d7f0331097e1f181d18ec206e62fb84cb163506660a58ab901560d7c2d740ab82962ae442f89c30c46109405585f5191a2dd45728aa715922b7c19d84a5018d052e01f825f007e0e5c195814b06ce323c77c83ef096a219443386231dca066404487770b6e1e2c28891ad15bd06665648ad9072e31c45538b4f1df2148409180e703ce270c117824b15b61e5c62a86db026605fc25e860b250208ea0a5c14b06fe0fbc9088867096a34820a5c03f15b20e5c195814b03f228a45728381084e293461188871592197c93b414b86c60224258820b007e048c1138d5905862b74378809b098a396204dc3970656293423b899703722f3a01fc39706563cf404d910106fe0d9c025814b25fe01c40448953058617ec25885bd0c4631bc56f854726161a1c01f8d12829717ec3258c308137)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b6c0198ad90146270c0cc8aa7169e3a94088414f81562b741a58adf029e2b940ce8041045e1d6c6278ada833b053c57280ab15ba0d2c56f80331e96318c3ad8ada829f00cc20d80ab15ba4d4c0a788a3027a067485940ab815651b457140ab806602ac36e8ac90e9a2b6420d81af0416223438088b90eee34ec43e8ae51e96188c61186ab084e073460e437b880a0cb442f8033075a500c1b48ab9084a36021abc78927cd0796315878710c500664568019224613fa00cc8ad1c560062055c2f7045e02ac25c81e507b22b6a0f2c39709ae1354125824d247e00f45e740ab85ee1d340198357001e09141268ae506f606bc20d81e5245a2b7c055837f86560e5c38f8bf108ee047c4cb437b80222b840198ae302963cec20c886283cb00cc17b824514fa092c11788b9035e07945328d5f0cb2089a0f2c1af0416106c1cb803300222b84091839304b20bec0f2435795b60bdc1178b4d15be0e5c01983571a4a4bd457287b3115a382c30984fe86af045c38f8c5b084e306457242f7872e28a457282d5149a109c1958385110a1ecc17b8add18322b6c26b837885ef28a457282d5084e0e5c4128aa700822b7c526832b24ca0bdc56d834b02862b8a1a5c41b0ced0c067a0811c80830e5c5148ae505aa2934213832b24ca2004822888515ba010417bc4d709850b561cb929e813b299404e8a7c8593228c00942ad855a2e0414e84fe829b003c56d414780662b646118ac8828700cc56c89c3110e19a43338b4f022342ac34e400f8066050c402808f001e051c5538447029a10940888a6507424864057891b162615ac12593a90dda12c4250411180662b640078ae3029a18ac3168147154e33f456f811115260ccc2238ccf14fa004457089c3032342a410b8133078a147494b414d828e2a9c67e8adf001e31bc57141478066003c571855515260446195800f15c6050c4028ac90cbe10f45f88ccf0202052c6b88ab8801f00cc0a18805028e10f445186b1001e2ffc0de8add15be30745498111048a1652088c01115c200cc56c88a3087a1ac40de8c1d15262b240e189f5154e0c7c33088950f66071c0d189c3032205341d08a7d14ca04447e4834b0eee1df443a83ef210e0dea134c7211091051e0a1880500660e2c0a38a7d036709140c8c43d11461bd40aac1c70d61051e019801115c20e3c1c98a9314ca10f445186b1065638ea0a1cddb00662b8c0a3824502862a9c56c8555152610f40a58e79248a2ae456e91d315bd051e0a18aa71bb628a457180031525050e8818333088e03f45c087f10016050c48d8389037e119c5b5414386662e0488187f10016111c73c824b1e1e06fc0a18bf11525050e5c087dd15be091453e803322061fc400584471cf2068c56e87b315b2270c6ed8ae30ef613f2076c327047503ae0d881b51ae101de2fe80ec80a717f4436403786661d640c883ec806700cc572803700a6197c6b1403380a6197c03b8adf006e1ecc0198a930d3e19f43418ac905a21fcc3f78adb15ba241c25f8fe90ef2451c67f8995213a148c4b48961126e25ac180857d1019035e2cf884480f3451c7f4877919fe1d444058a550366055484e405380a630dc572405380ee014c5718adf0f1601e2057c3a10666136a029c053117621cc45d8053138a107443a40538eee01e4571807715be00dc3d980331526014c0f08b3315ba3fa46b390451b7a202c4e881b505aa154c24540538eee01e457188bb00ee2b7c01b87b300a622ec03b8adf0ca62714599826915ba02ae213904480f301dc56f80370f6600cc5498863080621941fe82c880ef00dc0198a930d3e270c46180770eee20640558ae300f2188c05786d31302077475a87e115ba38a4432870115b645ec6de8df70fae0d0c8b740af806e197c0578ae50fca1a0a057cd63006d02ae40c881b11861e9462e8be10ca6078423e86d3012f0bdc0e48573001501e66d18077812e188c03b8ae30da200cc5498003154e01e405591ab080e218c42a85b680f3164c01b87b328c21824678865f00f102ae55c801115c229f41c78a6519aa210c7a94097812e2b6c2c988c316be01dc57186d114fa00dc0198a9300062a9c05780ab09ca06b488581dd01d502ae5328033152626d405540af8b26230c01b87b30bde1a5460086cc815700445708ab900662a4c1c780370f66270c56483e311b6353c4d3862f0c62040c3388604812f164c46180370f661f743f08ae503ba3004369407780662a4c3688a7d0b26230c03b887d16be0fbc2058a6517fa2a9c8678ab880ef1b4453e86230c9a271455c841d062e00cc549821700222b841c78c0d19aa32bc5324063a2321b8c3e68c191cee00fe0da86a0806f01dc01f8adf00c62b8c01588c3006e00cc549869f1386164c13b8a7d042e000c9a28aa715ba1dac8be90a9012e02ac23e82fb04b202bc3bb90e90e023f7443188410df61f5a057c22f0ed631f4199925d009a1db4378941d071102ae01f8adf04ee164c461803703c2077475a800b107242f4687846f00e2093c2868f33108e0e0204bc8c306221b1404b930a80ef018c571803f15be00cc54980770b2247f437c407787de01dc3bb806310ca2b8a03bc3ef007e2b7c0318ae30056230c0088ae100662a4c34f89c310720c6453e8867200a2a9c8fe88650a42085c854902d06aa352c38185ab04c9) (ReplayFast.packedGroup 6 0x3a3203cc03715be006456d809d06a62b2201bc01915b601d404e8ac901fa2b9400a8a93100200dc53e8bbb1fd201e201bc01915b601d404e8ac901fa2b9401b8d6700722b7207ed0cd09fd027603a801915b600cc2e4800f801e1a4a03ac0751592006456d805b15ca00dc00a8a9300662b6404e8843063e308c35b84a518421a8204ec01915b601d4564805b15ca00dc04e8adf1ace2b7437580fd081610c419989f507ca1dac02681311ac61db2098c01115c2027456f801915b600dc02d8ae500ea2b2400a8a9301fa138453e8d6715ba10c4199840b07ca0a744fa89c30eee2ccc0b083c122aa002c841883f0a960e9c35b84a5041103f656f8d6715ba006456d801500662b645dd8883184609143d9842720a2373c093409d903a01d45648037184a12e404e828d15b9027600c8adb00b6005401986eb103e1f543cd913f0212350c3b78aa7009a27d203ac01115c20054549801915b6016c42f803315b2270c03a8a7d02122a9c8de809d10022ff455c89b50782210c1918eb91eae15fa04ec03300322b6c00a805b006e2b9403a8109154e2b7c6b38079a8d22b7203ac01902162b6a01bc01915b600cc32f805b1e9600dc00c8adb002a2a4c0088ae1071e0e4453e8a65048a045c93c924b0bc900de019801915b6197c02d8f4b195a006456d865f0066016c7a5803715ba2ae400a8a9300322b6c0198ad9138601d40858a7c80eb1b7410b8c0d0e06306c64b8dbd229619ba02dc8a3219a312c22740378cbe006456d8033006e016c7a540378cbe006456d8015152600cc02d8ae5006e2a9c01c805480b7228c6fa40398dd6091451e8a4d199e049c077811f2492498201bc2e900330064218803715c6016c0198ad9007200641df870900ea2b7c03c8add0f6a4bd404e8ae51ace4dac05180d38cd202aa04ec40b1146225407e84ff05e221dc7e9813c80f300e403a8adf006e2b8c02d801515260b245728c6315ca2b7c32f87bb157200cc56c801115c2316425c85dd0bca17dc0808a65136a0e4409786a30d4a3ae478b880880eb00dc5718039003200cc32c88b9081604f4516867718721b14102405b806600dc571801900ea01e4564805b00662b64572903915b901e645c840b086e11d444a8b311fda206c7464075959200dc57180190e1200cc56c807515ba40e457288a3086e2cd407e407580662b7c00c803715c601d403c8ae51e9605ca03cc40b114610dc07e88950ebe2cc203ac03915722b240198ad9041a0f8c00c83bf002a2a4c4e180eb0262397430682df041100e601b8ae30e1200645fe8adf00722b943dd803315b22f6444181b50cce0efc3508dd705be23d201ccbfd08164d4c4518437145a21d472386550cae0b041ac4019802a2a4c553831f0db601e400c83e3108900660198ad900f22ae400c8add0db62a9c01b8ae3002a2a4c2e482c915ca04247b689851d4a028c01c859903b22b7c4af88b90f3613046b480748073318c4c28ea5014600e462c407980322b7436d801515262a9c18f803715c600cc56c935317fa2b9456f87bf0f7601e42f4809d19ae2f644418e5d042210a4215866711a501e657280331e96318a00cc0190db600dc571801515262ff456f87b500f1027600a8a9300222b841c783910139006636d801515262a9c18f884500662b6455c874d002a2a4c553831f13860f8c2cc859b01a62b9400c8adf111a1ed43dc821107660aca069c7c50dc621143878e77130a3a940518039919a51ca01bc01515261be4019801515262b644e1803700722b9475480a3225242a434e81590cd247044b6908081570b7c3504039806e2b7c00c88ad006615348d480fd0e9a07b201bc0371cc600545498033080602ac3de8ad9138600e43c8886101a500e6019803881a7056418440ab80663aa456c4037806e09440558015152600cc56c80d3028e100c7548142828f15ec84241439e82270c0bf85d705a61b9c38886e5047602a41998f0681a71e2c40540ab802a2a4c0198ad913862b745a687b503ca509c2018ea9112d00de00a8a9300660efc56c89c314fa02ac1188233006e2b743da81e50ef6094c73d8ea9034a034a01bc0ab045e0ccc21887091e8200dc0a183891e0e04720a1c333086200cc56c8ac91a562b940a1838902aa32a2055cb4d15ba3d0472e8037866610c438480330f661eec5728b81112a02ac0a18d610d1e0a7401b414386662efc127891b1c820e8444940ab886222545c08333182a0e24233824f055a023a02cc2b9127a25ac1ff805903020b3a01cc0391bed0106202832d06da0da41d58226802b053c5718015001e2b940a18adf0156052c12292410082109c0a340ab829e00540078ae502862b7c0198ad915c644c40558add13862ae42128c35018e321c5534143802a003c572814f15c602ac56e833d0066207c0a5825f01870d4c7a5401586560e5c0a78ae3067a00cc56c89c315b6030c564801515ca3d2c0a3905704be318c12d86b7084e052c56f862b0af22a9c350840506f6068c4cb8c52802b053c5718adb065602ac56e854d002a3d040a58f0701123844986401595c600cc00a40c3829e2b8c0558add00662b644e182f702862b942a6843d18b61c7c0cc811f14ca2a9c5a98b4f0c6e334c32f84ff05a20904061814b0849050e56d814f15c60674213843102862a9a0cec14f15c6)) (q (ReplayFast.packedGroup 6 0xc16245830483771cec0dd40b38cc602ca238c8410df510862188420863701ac18d430b908e0c2a007c61f001d11be30d800e82cf059c00744678a2a003a230c641001d117e324800e88bb1854007416382c6003a0b4c169001d05be0b7800e88b7143c00744598c8e003a227c689001d112e33c800e889319d400744478ce6003a221c63f001d110631e800e887f18ec00744378c72003a21ac519001d10b6342800e8853142c00743ab8a36003a109c513001d0086010821286b7001c1ad437d90be0df20ddc3ab0375109683884a688430e845be4419a25215e209cc3f7027106161d5818487bf0f7c7cf40d98e72036220ac39f198510261d0879286370b346bb40ad8bf602b206ac02301a90416077831a8003000408243ff8e8e1a421f6c6eb14910f8e013866e87b7009432743d980de44b21ebc28326a10cd621c901e83930cd40e44079873601e2057ca4d015d054e378815281e7180c079427b8e7209ea1e4c74107910ee61998758875f0e5c5e743a58fbe343a1d1d099162d0bae45082ea873b1f7c3bf41418756050207cc74701f10a7e3759290812f0e9404b404d853e01321cac65521810e06664814685270a4c15643318fc20cc204bc117012d0dee30c800e86bb187400743599a72003a04bc245242a0e1c42380ef09aa498404b85e48697188400743318e763134187c847061d0bde0f68e77050d093642386ef049a1bb417b4329822e3f7a184c975160d0c1e188883685ef04741c442f187020e5c1cf8108801b003484542e9801a1c92169c00d0e5d02d600680b480af003402b42cf801a405a164c00d256d0b0600692e2856700349b442ad801a2a1a150c00d15d90a4600689d6851b00343074287801a2bfa136c00d1609097e00688c484a70034585424f801a2b4a116c00d158508760068a9c840b003453741ed801a2bda0f2cbb108721c620e4c11f1909067e01389bb1ad626fa0c8c5e90b8105d62c586cd1302139a0b5c683186d03f671487531506455454c40c5867205aa05ec1d91325021656a92c50b9d019614e84431a31016e07e805a805343a46de908719f608441ca400d81060194281873d001a13d410e832b17ea01fc1228e40801b0e8c8a1800d017a00a41488003151d019604286ad0c02020c03280c5167648240ba9459060e012c0c881e51b12303c0e4822f023e524c86e92bf0be2067a0f2c32b24120c1c0258601187a293422b9277099615949d98bb31e063c049e741c98c020a8486c800c833f1a64049856508c63c0c77c41918d5a2cec57a860102ea0a84006878b0656396c20a4175a4121ab459d860102ea361c03281910052256c148419180523e4c14840c5810601940148191018a28341dc83af08c1064604186010d5a37ac13741578cce1a02042c0850052055c0628cc1141a22a41dc83af1671055e35686010746365442b8bdd11820f52042c5c90d3e003c30083a300520a440428a0d28962f1c084832b10b2067c0ab8191011e208407381f908ae34320bac175001d06a6321800e833b0d740d44199908e0e720c8c32b1422227c8ac41818de246320b9c26d16a905c622d828682c3191400740838106003a0aad0f7001d053e0b8800e805314d400785f90746053c00783330a6a21243008a0d00520cc20a7c22d001d05360bc946a82970ccc7838bcb023903261eb80c8828f0a44558414580ca2c3203bce4700ed050e19583850652456209ec1591fed028637980a081af113419180d682633494061c23703de001c29340798656404c07883da80eb20fc8b5403782fe19bc47f874280670514015c9990952173200cc4cb0015005692184ac80230c8c11d400f806e2b8c00c8adb002a2a4c0078add00062a9c2708632801f0054549803715c600cc00c8adb001e000c5538ad913861d346ff8ae51d520044015807910ca0fec0d28991013a01d42748532813b19a4303888280f300dc00a8a9315c642a400a8a93006e2b8c019801915b6003c0018aa71bfe2b94375801115be1f543bb876d1e821dbc2048ad900563aa43a689c3034a251c03a842d0a6501d600a8a93006e2b8c019801915b6003c0018aa71bfe004456f8ae501861ada015c03715c600cc8948ad8802300dc571803315b23a5400c8adb006600ac7a58ad9006e2b8c00a8a9300222b847548003154e270c27091bd14fa0644532402b806e2b8c00a8a93002200cc570802b00322b6c2018ad91d522b940018aa71386220c35b807523823ff435784e102fe201c53e88df17a23e640c8804480eb00cc01b8ae315ca1adc00a8a9308062b6475489c300ea09740ac862b0d5101d60198ad915ca44c427b400f801e068c32f8033006e2b8c015801515262b644e1800300f2085c03a8ae52252221c80790a91d5206946c24079802a2a4c01b8ae300062a9c00c8adb09c229f2007c65f0066003c03a8ae50d32152c00c8adb002200cc01b8ae315c200545498ad91386221c44182e3000642a48948ea9154e06944c884e1237a29f4532934503221f42007c0330032003c56d40758032053201bc01915b601d404e8ac901fa00545498033006e2b7c45c807915ba1b7409886990fc204f453e91550eee343a09ec3190e763b22098c8b900ea07240de81310632147a098c01915b601d404e8ac901fa0054549803314fa04248aa8aa70eee) (ReplayFast.packedGroup 6 0x2a2a329cac115362bf432a862320462d741d08cd514d913f64cf84fc8c2724e442083271916091c25486131ad513f616b86510ca6110427e851f25de2afa28fcd67243a197c28f4649951e165c54844fd8ca20b5c45d84fd0cae196481188450db20f243248a8317160f041d084f28cb3210418f861b155a102c270887d15061ddc8aa461b8ef2186a32bca9920963dfc5488d55204641145c9874902e312940f583c7055205c227ecabf09fa2a3c36e8f6d0c35194e22092f31536194c32ac8bb0dba408c5ae831f073e2abc542840b042e034443e4653933e2bf2328c4411051193e09683c924be193660285c08c9742d46bd80ef24bd19266a68f6a8c8f3c5457e42d79176193451682d70a322d5c166904717c2142c43442e58a26033a10cc6db0f9a325c32281f505ca004410c8d1c8a4718fc291846e8c8b1b6c0518c97108a0f84104464389fe21ea31ac2e91ced0d1631a8dbd0dba325c1a245a98b520bcc1ac43458776211419183e30b620d1495846418266255c1ad83ba842b1b743c2821484072ba473b8ae6824b1adc2cb84a51ee230944228f5704121a841938325014e1a6c10181250d5d0936195850f109209341ac4215842a1c022d4c913022e08bc2d485e48c6b342431a450fa7ea0cac28788488c7f11642be4027989e1b6c3348667110a130416f831f0d41009614e83588047009c0118025239e26ca31ecc13137d18ee0ed82dc8c7333fc84e921c8c6f21149c0870481f32b3453480f9092d18d66de81328bfb110422385fc8c671b7455f46259556353454b44cf8bde133c30840bfa26a02fa055c1b50155188625c8611888e17722d3c6210b4e1fac14145a78c42169c30846218dd6133c84f828316510a563758741052912ae10481f302b20a042558df6846f084c2a441f183e208da211c5cb0845081e57e92f31536081c557461f89521c5a30ecc970a0d186e8708dbd0a0d0c5618a80ee8c33085c7d946158896002a309cb1d0c6902f605e87d08c1f06d42a145079ace41143db89d1036a141a008c3210021183610887028a2f145c0b34607897213ba302cb6101de13561d581668847438406b40698bba177c26a842300d1144637885110ed91806109800f08bb11740b787da8b8f01ac03b45378a6e1712283c1711725107e32a8507083e1702283c5070b8116d68fc886a8a6f003c7e8846e8a0f142c28385bc89e3119c2c144dd9bee2bea100c20100e1107e109850a86db3c1c663836c86eb084c007434f896a171a124c23d01cd013e0f185ff009d070e5ba89d91929064612580e682f71ddc2da8bfd03522ba457e80870f1a1e3c4e7877710f628e41f78aad1bf644c418f8191055e0844142892902f64cba0c8c31f069e0fcc1408ea5169644c40f9418f86ea2ba208dc06f00da34fc59986eb0816070a043c1a9010e2f84205841f110e2214611865f06f611bc29b82131eca16f42e293b50236058a0b3c4b11111021e443865f0cc6021a0b1c70b208a2b3a043c1a910f611bc1bd86011a7e1e8c21a83ab0eba058c0c78167010e002c2e2819109ba13c487e82490e651806282936b195a1c2c90e8ace8bfb21cc43b82cd06f611bc5bd8cee8bf310d41bd45f18b6e344415044818de6363a155c43f0a7e484418b879f055612022f6c74704e90cbe19792010111178642386f30de223922ebc2130ee5170e6ec814e88bb05a40ed8f35029d076e1d586f10ed904560ed811487d7084c429429b8536291422e429b908e1bc40a783ea838715ec109918d001e0dec0e1829a88bb0a5c9d7844508ba11920e0c1c302c607041bd87690b85173621a8444880318a43128401035624fa062c01f0dd602843b684350756084c222800b23fa03122bdc6eb0fd215ea2e1c21300e116d645d864d10e50ece1ac85dc8537002c14d829e83430ecc84e40e582d2263c0d080e5062b0eac0074115822a17dc18a45b38a7e165621a858388920dea2bfc6690cce2204408933110f2154e2a983048afb084c1bd44c18f761c3c4228c630b32165c2cd855b0cd213022bdc4350ed915e62608c588aef0cf41c782928ae315941c88a7314d229b4a078a668ad713d44318a9e8acb093c1c88a628ac311041bd4551a86615422aac22f05a9154667183828a9f053c237454d889620522a0c9730b9914fe21f844300e114062808571236914d698f846e8a67112c224800a8a4f091409345258b161124369444f82de112c23743078cbe113c1ac86a90fc215dc183452388be01c211ac6e31a4a476411a80c282e30b6c0b844ff88be13fa28fc50506f5146e21883e5104a3d1c23c8e8324b113fe22c807080f3116403c448d841224ac36e8b850a4e123466242c9859213fc3bb88b90a3321d4439845917c114561c682048a2718a42da450f8dda0474821450d949a4a3a08dc5ed0bca3f3426a811a8a170dec9e8800e8a0f3f44713945108dd140e3018c3088471bbc9d240cf819e0f8a0a4c399065621ec9d383690846087c1118e47029113fe143877904d913f67458ac087371bbc376832b07364ea490a819889ef2b546128ac4898313044ac895f048e1b9c0ec44f5867a0e441c0800314e113966a786231cfd1316377824b19d512de2f7828321ca002a179c91305e61c7a253c44711f9125e14188fc891710dc2de4475886e0dea1dcc29d0771))) (q (q (ReplayFast.packedGroup 6 0x4ed408a41b78502508208dc3a12432209412592d32751034e013802902e2034c9da811b1106197c80893cc8237009c9da809f005210c419991bd06e2045613f8b9316d2220a069c4e1012e2ab49e68d66813f009c014817115d2095c5928a950dba455453f809f155251ec06985f70751034e4e38acb1aaa408c108859d0b3e091c14c82af1109027e218833309c20dc4573827f1cf5009e014817102360fc40698027013e042200cc117036e04545d88018813f03ac0918c7516963a94898809f038207ac33192c30e1a2d0c18f84c083d7318c0028acc83830704547409fa022197c08b8bb1013e0e844438883084e1ecc8f3948107563cb20e0d13116963a940fa8bb717f22af438a888318b251cc7b640eb87420a52013c0d302e200a408d83f1136e2a8c0758aab004e318a075caa32262048c384902b279a2a9444386b701d600120dbc5f71635034e0b8802907e2034c084860301e606a40bdc41f02cb2f8469f40d382e2046c014801b010e0fc489883a110be26dc54693cd154a318c35b8aab0d42034c8e084a50aee4d747fe883f108600c4380411b805205c454a83f11552042408d83a1052a2b9c7a786db189e22147b6822f084e49e424f411b82e22a541f88aa902120e8400d8acb01a62b9c36d8c5918c6172c7b640d38dd606a408d86bf16c23d045f083ab062a0dec0db81c119ba126a014c1710052034c0f5817b0bfa0424011816508620ccc220837104fe10048258b93153110062fe802310be18742798a83078235f410b88411d7222c4200417b82e200a406981eb0a524ed42bf913126d605ec1c082af125615c428343a7872229aa0bdc1710052034c0f58529276a15fca35936b226231d40bd82af074e24ac283457f873e102c21889f51cce05a423b876900e20bec22c8fbe8a53094438484e1226214a45a58ea5041224ac28383a70ae30e4431c8a6a874f3a948988b4b041224ac01185711f0a0e9c1a28a6a8ae318e455f452987022ab4912861d151907ae4e38ae914ce2a5455d81eb072219e2069c1710052034c2fe8109004605941f8c40b086227d4199876b24160dc414e804d02de05a40a7800b166601c4378876d0ae618fa0b2c5fd26ba384c53b8a5f151a364406d867281a705c4014839f02ca05543408c7504a244c4069838116963a940fa8bd105fa0fc41c8831f14d21b6c26043f1952e310426081f1189d0bf65308391151d034e0b88029073e059489881550d0231d412880d30cd205ec5a581f517a20bf41f8831f0c8a0e9c53443f1a09a2a5c62086611cb90e9e18f8f8501b632f41f882c485fb29845478abd19f61a120bdc0271545034e89886811106221c631904d17f2034c1578a69063e036c64b83e119aa16c4238884482cb09445338a9515760e4464b829515ce3d3c36d8bd91cba318c3e682df036a234a05dc9f51f9a0592014c17102f602ec0148f8285034d746aa425d8b8e293421c835924ed00a60b8817b017600a4043842704ba51ac33181a90a3e171c567425d82e205ec05d8029010e063e2138337199d00a64e38ae914ce095c5928aa9152a19f4a3d8391031e4bb417e8529005203361e19044817705c434480bb071617f414a806b0ae22a5c5a18c6280d7171c2f48f41149a01dc265806b039e2f9205dc68902f605c404391310176042453b86050c4a523c3488c6281771a240b88087084e05ec2d186810b8e094406980bb14d2503c53140bb969644c475281f3055e008c05d8883168615fc9618cfb228e097205dc94d004622043dd904d159a0c7c67d828101760bf400a40bb8dfe0e9c41f80cd20e602ea258c1a909620eac347c50b0b89171e1cf85e929021c9c2e381ce81a744c43478aab189e034c63146918cd21a82347c4270072333c29393cd01de451435b81a30d411a260bd8171138e299c5548a9502120e443df8cfb0d0a1a0457346859696451c36d8bd9189e1f34142842b11a61e3464e4681873e0a520bdc17113ea3f34733816502f61a042fe417b82e227d47e681651cce1a04218833306e209fc34293b501fa2e4c0bd8e228d0b27d46eb86ef0dda053a340c43108160e7c270876908ee4ed472382fb1d6628e233ecae904ae2e4a0b2c33313ea10c4205876b2416391c69f85c50962059233ccf850689141e31c8a9883d72ba412b8b25152a36f45c98d3303d6141a33bc359053502ee08180ba8ceb29fc541921d19fe44c40fe46739d7221040ca91548ce30cb4596920b1e620102337c2171fba490c468466183e2130230ec7791b7a1872013caaf151a2aac3dd80268cb30eac1a5429b8bf211bc0b7800a82ab0554205845f08b22ccc0388297062632ac14d4155881621ec69f8155075610d43b28339088a0dc2329c7410dd60f7a1d3c3a70dfd17f69c7829282e305c427ec8bb0bf90aa63db8d5519fe48748228d671726408c0f582db05520f1c35e4441957e2a3c02192aa82e3267c27e82d7117638a40b8849d160619445508b091eda3fa455a8a8b073e2e2a0b8c4fd05ae4ed4328865308822a647bf8a97152219246aa9023208a2e4c52a8170888338a445d86590cc22b3c220851e8cc311042cb851f157d19667b6861b15e62ab4627843113ea0ccc5c5822f074236b2329d2f30ca513f616b865109fa12744cf8b0915422c0c32bc6dd1eda3fa455a865589c2) (ReplayFast.packedGroup 6 0x51c18f826d0b920a4402bcf510b3616640518ea50af1006e00d806a803b020c00e402996820a945d88c9522a1004e6ed88a3087a22542b9802900262d243fc8b3106520c348828edd18ed004e451839f087a376c44a857300263ab45a98f69021a06f41d183830ec611ec52c87730a722f82014c39f1bb6016c0d9401d8052106c0b8801d161242cc0d783970196082c05d8ac71aaa2c0c03c80eb00ae1ddc43d862309fe117c6a7822115ae04dc8ab88c681d70e5c19580c3023501e620d917709fe01e205dc1af04160e5c859841b1a1603dc6aa8b030bc22ccc69f8e47057a027e1618a45013501e6459887b0eee015a014c01d154205c45848079013e00a458187791fd2015c5458019093a195a014c01d02e200a41f8936080530074584817115e2027c56380790742048c55089df0092006414a8ad7093a2bec02b87770176188c1f883a10a3221ec22b80290de21bcc9d48762817708348a386db1eae288480085ad09c612a433285da813f01e400e8b09154205c404f8b030dba1de48aa8a8b04f21d0402b409f80f200740b881a907e2027c9b04079803a2a840b88b09017601e458187791fd2015c54586570216127203cc171003a2a8453980bb158e0e4458489df07e24d8408c839f00f20a5402b40bb82e200745508a7307222c2405d8b03264a1de47f484a300ae2a2c32b8843035227342e28e4d0c9502ee00e8aa114e60e440b880bb023206a430280570eee21ec4e684b517c1027e079850302c901e606d81951e2d017e83488d280532f8420e846b0bae084c5ac8fa704e5009e5268550803b007401383a116ba00a420d81af00f2342c57e86dd005a07ac97988448053007401383a116ba05c457589d310be2a6c0148a85284604242bb8217081646f4210874515a2073435b88871ffa30fc3508031094a20fc3804029803a009c0b88aeb04a200a404f805f09c2081c068c74104f1027e1288aeb012e017a014c01d1536009c0b88aeb00322b4427680eb15ea1b6c06892f301e606a41f8817a804f00740b88aeb004e0cac1cb8b5d0052027c57e902301e21d14979826928d503c600e8027013e03c495f88b70aa903c6126850f08720d6204fc01d004e06bc014839716ba42cc20d817102362bd40ce86db108a06dc9794029804e06bc8598171003a2bac128821f005203c402f4029804e06bc10f841b22ee00741cb8b5d041642cc0148af50db62e8c4228777022a21ec72392f2804f05c400e8a6d15d6274c42f8a9b0722009c54294230212085c4fa8fcd07e22bf495c92b10f06128c0188843013e2b040d485c4813f0e442898344804f05c400e8aeb04a2009c02f810b0e8a021e0c7888680bf2bf49da8af5257e4daca3580a305be06d424681ef11a5009e00e839f16ba29b454d802715a21a0457a86db01a24bcc00e8af502e22bac36d91d9072247c4043809f03522f8402f84b5139903467b683f1155d027e2cf83f103522abc43d8cfb055e1ddc212402782e200745758a6d15360e444e9803915ea01ac5608155155e33ec4c28ea504310076013841b01a2342c091801d035e082c1958171005a018404f81eb1aaa2ba455f8aad159e198c19d8c630d6e3a9400241eba05607020e4c2e72459034600e8027035e082c0b881c901a235545748af3281e2b3a068c171004e06bc105801d01a20cac030809f039222dc0f5825703f20bc212bc0d10392009c1cb81af083605c411388c70586026c2688256839305c401381af0416007419580d100c2027c0f58397083607246aa8ae9159e198c443842728660bc41c1922d049613ac5ed809b08ce059a0e4c02706560e5c13f824b03920b541c29493084e32441bc427f81a2009c0d7841b02e2089c161809b09ae095e0b88027083606bc068822705860dfc213801d0656082c1cb8d55110e2ba432f85e5010e13aa068c01d004e42cc0d7821f01e206bc714841b041603440a441eb9aaa2ab2078d241188e022c1228427180a324c68a401d804e007403cc1af21660cac20d80f1166634fc03c8061026e08843fd8539196d04de03081370de20eac3b941c185e6118c48940c38186039e52684da80f3106c07880791a7d00760138397035e42cc20d8171003a046c0ce90fd084e06dc0e0897101cd0706030832b12a613ac5c88707070d06de20d80f7035234fa0cec3970656058c0a1c1430d2e13aa0b1c1af21660e5497f819c82370e5c19580c3149a026ca19922c81871bac0308a450b6a254a00ec01d077e009c85980cb072e06bc20d9177043e00a4061811516963a9489881f5176e046c79885230cbe318c5668abd0b2e30942d884852265046e20d84b1065d045685981af043e106c8bb832b066a0674069cf3106b2148a061d0b3035e087c014841b22ee082c0b88ae71746318c3bb865f10f6148c0d48f30803b009c0d7820b2166032c1cb832b08360074030809f01862aac5d1877710f606a422f8459154652348ab84e5118e2a92061c75b004d027e2188370803b06bc10590b3083645dc10f8029003a2aac5d187770c850076218801d0ce100a69208c47007210ec2084027813e009c014817101a604241288115276a38a400c8b4b1d4a44c4a3581f503b2198c9618bd112d22b3c0618c4e822b025c0c788871846058a069c09f004e00a406981b708620ccc8de811b06e2)) (q (ReplayFast.packedGroup 6 0x26cc40080b315220d4c54b8dbf0d3a07cc5a7805880530cfc381401b803600a40f6822d043a01e41c580db1ea2165c12785ef0cfe184408c84c709960474005843911f1036e0f68013067e0c8c19086db045a094c38180db07c61e5c13540db8026336412940798052006c11681ed00f2004c10e82532152004c129821d19b2004c36d825305223d442cd859928ca05fc64b823a80f3004c10e8253215208740b1801306460c84421825300f2081406d85b119b20f8a0b1c013049e165c0f686db022a094a0a4ccc51a4a306416f844c822b325c42290a919b2045207cc1171762125a014c029151e006c38a80f9157a052459741558eee0fbc22e925c8293004c56289bb0d3e000c1da917b21522a8c55f8155108603fc0a4815f8b3a167c053415580262b1434f89bb076a2afc0018aa300ce052655b85ef0c2204645e593da81f32a3c07c82fc81ff0ff47508866814f01740998955043612b430640679b7e1f34854884521c21294191844d0d3a174c27780a7042e0e3c0334029810600a2034c16900573ad422e40298052129c015802901f2006c07f80688287325c08d40ff992e31d408680ff0db6046a07fc6090b262a043a380490a0209da034c029005601a407cc38b0aee03ae35c8b7521321b42034c01300362be436d8ad527062c3c014802b192e21148ec84a500d2094430380fe80d3004c36d89db15124f1c68e81d4805300ac00d869f00d2172407580290bfa0e4436880f90eee1b6c3a5402998ea00a209bc5ef0b2650bc36b86c3050503ae2f780eb026d04fe0098391192e1b6c06d89db108a322c2d88323095200441238987124625641218c5505c207c48aa8d7d05721e6209bc0130c420f32034c01300d22c3c4ef8a73072200a2034c06919b231d4854802907221594534859720ae129434e4029a152336464b811b107e210436d8073229e00a4534411ba1523364a3281330776211408ac32307c64e0438140698026276c538938315f22b541c880db0db621146a783210646504c8ec8cf3095207540088247122e237402381d7026900ae550801b152e00ac2f78aa100d203ae3088119098e0c02034c013152e2a7c6df917b188226cc2db90d30e7e2e8c432888511061c3c31882b5085d00ae0098a9f13662a44324905728f2129434e879727ce2e8a00dc01b094e03cc015822d049e165c10e801b059e01a47b6814680d3230c5ba83a1015e10c41d183a48057004c0348ac5151e03ac001802a821b085c64b90a919b245f460d813307c60bb207bc4a5057d01a603480f38faa1bac79584c905b901a600d80f7022a0434079801300d22c0208cc4470bbd01a600989db0be619e4559844700d1043608680f30035043600980f715aa2c047e79383021a04560788576821b1a7c00e801313b62a249e3915520461e0c3c283210d6a1c0c2b385ab031235f207bc01b00262a7c079c73f0c462dd2075c013158a16dc319915514f245840218aa2805751a45514029805204ca00dc261003500a606d818b077616c4238802a8037230c00d821d01e203ac37587d5005103c64618319073e01ac19840eb80260b3c116824f0b2e230c02587390b2603c441d8833062e0c443d78f6d0a8a051c2368333086203ac00540f191861f8421d81dd08962054636853e81d705bc22790f10a7d006e00d80bb8faa1bac46180298e72164c1ce8f2b0eae3f844198a4d0992092c1f68eb502be00f40ee844b0395006e009801d003600a453c8abf0c664b54562405780262c3c5459345160500a6009801d00522c0454184f30b6e455442083c08053007401480130dba45545448d9710ca0fec31b8a5b00572114634832106460f8a014c5930e72230c3bb83a5268e20f400583170896077429f88148037004c54f904f15322a3c54886490b6e006a00ec73911860c6412283c9073e09dc0358723027d006e0098a9f14ba26cc6348c6710ca35641ab81330ac600ac78a401380361944009899f0035004e02b801d043a0074136801300520ab203cc3a10069016e8a583448077365c10b8c0c8037015c041801d00260a8413681450036106c0d7805b00760a1c6978885049e109c1bf81c905a9016e00e814500360cac00981af072e106c13680eb03da1eec02d824f02c607040a1405b9a560a8200dc01d043a004c156826d003600a67f482868037007402d801380ae007400d8079028a228c009843d05d600a40b54079803a02ec143807900360074127826d05ae034e69782a080f3007403c81ed003602ec1438635003a006c127822d00f207b42cb839f0db622ec5c581470ca23db410e40bb80360074136807903da1eec4cf82e9110501e600e801b049e09b403c82a1002605143408d2f050d01e61228741066e32fc52684cd0e6615b42b9856080ef0e9c54c406b83ba10ec23f401b8036015e45c85190f4e317427f8cb08037006c20d80570bd20e54859917725fe01da02bc01d00ae006c20d82d3028a00b408582f70cbe42cc8bb81491e62411c1a540578036058c00d841b005a0cac8599177066a034a00dc4fd01060074136814500360a84035822d0b920874148810b003207b403c8147063e015a03cc39f081610c44fa83331de21c9c1b88e670ed20a8a035c01904b9006e00d801d00b70fc4159401b803a08741508145003608b401c81ed07e2) (ReplayFast.packedGroup 6 0x1adc44380a7265220fc36e84a5184202f2053c0130f662acc4ed8777018a2c043c187c90062210c05341558026220c3d993c715121c2400085a302aa4ca4337883f0dbe252c4ab913282ab004c55989db0eee03147e78b010e061e0c50480090061050e08a8013000210dc34f801b0b462c1c4e98f21150a085c1da90a922fa2bf409f877710c600ae0158264827f031400f892508960a6a08ac001086e00a207dc3530b7617a45e2873f180a419206ec5bb178a17a4326409594e6032c2df4007842e403c18182590472001c370809480eb230c39c80290b2642348d5402b830e06241aa401b80262a8454f80010b46006c637802b00ab004c54f878b10ca26cc2708a8d169601540ab91310832221a02ac013153e1e2c4d98055009100ae0098a9f13662a8400d8c6f0f1621940c483ef0c462004015825f02122a5481a862b066610c492e83e50ac6147c0b78169014a0a9c54c892500e2143437580c50ed601342a285c28057004c00085a3153e26cc637878b10ca1a7c024904f00262a7c63786230bf604b45b0401b953601140098a9b13662a7c53a801b02122a5481a9129066610c403a886310ca18b41f7856307ce08540b4802b153101d60098a9f00b71ddc06a85b68037004c54d8a9f0002006c4318623005101260c4870118be0ad413240298e7217ec5ba93f700961f8413d8e5f0622002a00dc01315362a7c3bb85b70faa18ea000c0130002006c0148083058100a600d800104da0874010c01304a641d40a3801304a61384a3482ad268a0a1a00dc0130002008402480010042006c06e802900b6020c00983910aee0f5405a8b890166006413740298026000400d80dd00422bbc5838af90db6451c03a8577072229c400c82d927062884870884506460f8c014407581060452010c01300422b1454780011582006c00182ff28d21102010c0130002006c06e802100ea15dc270800305fd01d601080010036016e03a80dc8043004c000801b01ba00842bb839114e205c404b831f2706211402ac6d907910086041801300aa000400d80dd016a042c010936528d2016a02ac0010036015406ec013153e2a547c78a9a8093020c411401b803600045608013158a2a3c3c589bb0d3e31bc00190a910ca2a8c1fe804314f245f4132401b8106000406e801b027e004c00080dd003615dc1c88b890c12078c00c8113104e012407d826f0202032c2cb84870b6212e425184fb0b0e1634005841500e2066c3fb413f80ea04560098c750bd62c1c5878af9110a0fa444191471b7e06d42ad84ab1f0a1a8206ec01b020a0372086c597067602fc5c780f6820b004c2bb84e10792091437786ed020a13d206ec01b099e015603a801300022c1c587938305522c0437583c928d24d9200dc0130002361c55080011536133c324801313662a7c1548a990b4e2a4419d84a5018e51a454640018106037400081ed0036051408682a1045a087408a813f0032015209fc38b043a08141c682ad028604fc009800304a5050e00982530c4e1cfa08ac01304a60a84174824f0b2e415c7ea88870d6e029a06ec0130036000412980dd04590436000801b021a08b202ad1bd00aa051a086c21d021a045208cc7a124b904560098253054207b408c82ad073e189c0b18867022a0fd409fc1470237375c21886f12901046636d8627079e085c7e3884306420c8c66c83e30b59045600985f104a501161cf8044821b004c12980dd8542189c079873e80f3299c8de8aa88003004c0008079151e2b142bb804300062a8a03cc083003600041c580790aee01141c880dd021a2bc457d8a73022a1b6c1ff849d10890436000838b003601e42bb80450722043431381150232006453489ab0db630d466c811b108a08447e290a91b7e028c16241198002006c03c857707220e2c022810d022a189c0cf811919b230d4345879701461a7208cc627159a165c8a741158c4e0d0475c410d938e299c57383ff0db6127c0338aca81bb004c5878af914e21b6c1ff92c527062b5419d88871eda36fc053c4a50d41011618783c88003000400d8abb1002020c5638013158a2a3c7549129137642a40ac893302fe2f4446f813300062a8c0218a791ba2403c48c8303008a09641e2851d014e001c11c80a30d3a19a42ac403b90ce1cfc0aa88628003006c03c80011002020c01d8075a15203745e48075028503764208843022900ee00989db161e2be457786db192e36fc01d8645108a47c433491c1186a0eec7fe8629026500ee0098b0f15de028c421831f00b60464559874d0b9246f409f8a708003020c00d807902d600ec0008003215201d408580dc80eb20fc370807481bb004c6a29443154a218c39f877701ab1f54062400182d600ec00d870900f2042c0098aef161e4b149c18ad5146a13dc35b90e1108a0cec25284910002001201dc01b179201e4010803b06a616dc0868164807742a464b811b007601d636f807301aa01d41a8402180262f245778a89278e325c1e0834d1f8e36446068c1b01ba1b7c7ab851d00420ac406a416b803605aa0b8c01309c22aca0b5c079100204641a9805a82cb344453f405b8026210c4208023022a2bbc02d8b008233004c31e88431082045458792c515de2b5406dc8870676049203cc013153e2a546888013153e189c0418aa111da219c3cb85b7186a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c1288af90db62c3c6df802b0f9a02742e480a1160e17ac5ec860f110501d600989db03b207d44c4801100e90286461813724061b4204ec0130d3e094457c86db161e36fc01589db15aa00fc58385eb18b22f6444181b5084500fe21b803e80eb47c43cc403f8bf609dc9fb87da8057004c57c8b0f0f9a276c9a18b01079a220c44281b508a224ac2a187cd03ea2f4411a80d6803700fc03a801b002a00040158afb1516085c6138b090006027455a402b802600042d180150d3e006c03a803f18ea028401590d9150a085c5ea84a3020e09bc2f3848a820f085c8bd90a918ea168c6a580fc805742a457a8a8118de085c8be802a81430054050800081fb1b6c07dc15f00cd028600180a1013a29da050c0a1042e2f5425184370bf616f2050c003013a2aaa01fc01300ea00540008d87007e2a3404ec8c3086e113c88581ad08921b0c005403f802600546c38075013a00042f3867f0fb6230c01f409d8026006c00a8a97154231046c380750e9a00045488a75013a2f5425188c314ea26cc2fd80a114ba012c34384b90932039621b80a78cbe442a04ec7cd079e083c4618dbf22f626cc04e88450142297467980950d3a1bf41fc88648143230ca308617038502762ce859f086e091c88582af17ed02564218327094a11340ec820912d2124c12340758036005434f80010b4601d42db8e2922aa26bc1da8a8280eb16dc00a8aa1152e2a6453a90d31cba220c07e8233046237dc4fe8865171a22141e186bc807f04dc90185930d7604da014d46116ea070c8d58a4d0f3e0c5c1b2400980262c0457c865b0f062f544ed83cd090a002200dc013002a2be436d8b0f15122a7c34f8001265236fc3e6802900362c1c3df85eb17b200fc441401b80262a7c5448af9278e2f54298874d1002006c55984a30eee276c018843100ea179c8de867f0fb602841eb87fd143101d60098af917aa004c46184a313b6168c2fd81c30012012c241868709b23c9421b85f88037004c4ed801b1f921742014c01315f21b6c58787cd1b7e276c9a183cd1106221450e81b501ae150a00fc5fb0e72164c014807523560b34163883b0fc207740e240158106005200dc3f320b9005600980010036007c00a8b0f0f16000c4328ab507fa02548be8654812b004c5878003156a100c4ef8801016a31bc311878b026619544ef82171fba455425188410a3a0f041e28094802b000400d801f014e005407d809d0f1631bc838878b10ca0ff420186eb04a2168c3a0865301ca44a40d28935060a329c40540e58f1601243648acb107e38244098299094a1f0c2a9409d8b46004c400931518de0394315862d000641c4201913100ba25a431c809c81f7004c07d86eb0d3e005412880a7003e200400d80010b461e2c63790710806219402483fd0fae1b242908e0910261ecc3e187c105f60c1465c8931075610d40f9851d034602a4005843905f103ee34f8015014e007c00d80010b4603960098801262a000c83883b50139005608380e50036007c0538403100235343c5816320e221941fe817f129e058c00085a309aa234400a80fb1f11041e00980e50036007c0538403100200042d1931502da1cfc8388ea90c5605fc4a78675042e2342072c013014e000400f88010036168c34f843701ca1bac08383ab09e20dec007844b124a002c3b6877510e20a741de410780261bac34f8403100235343c58c6f20e221943eb85210a5645f44048a770f6604fc19c8cb90f6210d4222936281cb004c20188010002168c98a93110e7e41c43eb852f2599029e000801f018a029c07280130dd6194c96288830f6644e2072c013003e20049b280c5000213540728ad501f717a45bb40e58026029c0848aef0036198c0aa40d58af629346678527062a18ec0df8924818b004c4008b01255e2f4c90e8d67208a0b6c2ab90b7036a203a053c013014e000400f85a3099e2b5414c86810026200458092af03fa4872053c013000210dc00f880100362a249b28fe9089e2c0406287770bf6004c544800126523f7442084a316220f0204ec4e11559007e04e8b090826004c04e801f15e2277c5848b0f003600042d18a8b26c2085c8548ea922fa05fc4a7805b11a1007e009809d13be2c24587801b0002168c34f843700060ed48548ab51606007c40f8777151621940538862818b15ec08340a7a2fa1f5a00fc7d50af6076c00f80a10c2a153a04ec09d0036029c02280c4814f004c053809c819703543ce8eb523fa05840ef80e4818b000c2708aae814f0114583409d8026006c38480010b46050c0538b0713a63c845428aeb042e4d1485481631d52403c57e813302fe262c4a7809d03e6199c44187b3018a1ddc46840a78286029c06580fb0001032e00981090002006c5448ab302ae4ca47ee88411f9e128c1e080d501963ad40b085c482af004c57787770e7217a41ef8cad178a30148328306814f050c084801b0002168c05381570029058e894917d14fd008e1a1860b108900564328863031242a4011801514f6085c8be88cb11a100564328863215200547ee86ff14fe20fc8948c231a56129417184e8802b062429787d702fe198c4a78a090029055e85487090002168c3bb85b70f2a1f540628aa9279a29dc63d8da1017b06940bf8927126a253c00340a78026050c084801b0e124f1c56a92c51106) (ReplayFast.packedGroup 6 0x71600982708387004c43840b5802602d20dfc013177106f60098bd2821f004c08741b7802617aa0d9c013174906be0098b88835b004c5cf41a980264e0a0d2c0130bb1068e009826e833f004c7e7419d80260a3a0cdc01307d1065600982fe831f004c4f8418d8026361a0c5c013104505fe00983d482f7004c737417980260dda0b8c013258905b6009945a82d7004c9a1416980260b020b2c0132821058e009931482bf004c87f41578026345a0aac01313b5054e0098b008287004c12f413d8026094a09bc013153d04c60098a70820f004c56240ff80262c1a07dc01315f103a60098aee81af004c58740a980262b52053c0130cb9028600987a8810b004c544408180262aca03ec013028a094c384807d05920a1c00686db1c1e188c73b865f06f614143a8407d80ca01e60048069088a10b4054406580260874129805f8006051a02bc797059500ee21b847505360eac109829d026d009607485c08047230c06b401b814e220a00ac069001217340074011886e230c223910a8013019c03491fd08ca0f9c14b833900e20eac0b0800e800f020c009801b002a00042d18007016a0f546c38c7500122be457a9129000642a4754878b18de09c4432862307de147c57980110cee4b0c16c86b7010200aa008c09307710026009801b000e02d400a8dbf0db61f346c383d50002168c0048f1f110622143348011077e1a82008c0130036005400380b50db61f346df83d50002168c6c380091e3e220c33481d30cc64b1438892f904a2017c0504009802602d46df86db0f9a31d41ea917b000642a475490d904e2157c00480fb05b100263348c75237a156411440078026006c00a80010012001c36d8c7527de00ec001802515e22ad475491290266004456b803108e61c044328211004500c6034806726bd00468948ea900062ad436d93ef18ea004402b8065151610c41998031197e2c0c11787c71cb9019636d82171361015e36d884527de3aa489481a5125e05fc4a781330006168c02b8f1b091212b202bc6db108a23fc55a85a30e9a0a2c0328a8b006310c4512811f0fb600c2008c431063a31d436d817f034a05640088991090652145458057042e26c42418079041212ec62a8c57045e1ecc1c48ec1023901e63a68801034601f43ed87d31d821cdc08e91ae80cb210c1e0808503ed0096000801b002a31d436d93ef22f61f340128ea90abe19a48e0806480cf11843ce860080cb200409e86ae804b36fc8bd80030db64fbc2d183b515522ba4033802501fe21142af81a50266068c49787db051601e4218808514fe00c61cf8065290200c40054085842e12545ea83c50912086a012c00315521b6c9f7808507fa0092042c003155210c418e8dbf22f620042af817f034a068c00889350fb6120c1818ec1023a28941c4861914fd019e36d8067159500ee00480070036005463a880115422a5405b8085169e18b401d8a8c817b01a492e40b98cbe0d2a05bc6db0f9a45ec54a93ef00f636842af805d80ba4704a2440b180d20f9c177844506b202a621a834a810b2a5455086db27de157c3348ea511062a346ad917b0ac6009643386230cee01a450c40078012005457d80250002168c00a801b152e021457389cb225242a4754817f129e056449989230356000c55585c91002001c540839f086246f4a408a69144a120c08085a10162421c09783ef039a3b52012c0010b46005400d8a97010a2b9c4e58801000644a475490a9155604cc0bf80b7150202e442286d91c52147403480250cbe0d2c109935e804b220c0bc87b301520eac3ba8025069502e64e5801109060e7c2189480816f44a48548ea9017902164e58ae725862b346d0912921521adc0158da1215244a4040c83f02bd00ae252818c8013004c00d801500022a7c57c8b0f001200ac0408013010a2be2040c0131566004c57c86db0f9a36fc5778ea5010224bc0e980a1108647c42e482510b4603f43a6906909de0a2425c848f1abe168453880b1017202dc843812f07a60fbc0e684271da903f60098af90f9a07d45e881d912d22c049a181308143004c57c86db1eda2acc042c39f086252047788825182a08bc08f8e5d00161ecc9a1803182a6128c13e8b1e8057004c5878dbf15de200456a903918462c04015859d0b3e00c4559806900eb14b4311837526bd00c60098dbf0db61f344ed8ea5055e091c1088ba30e0614c403a402b8db62114870832300550026009801515f2006c36d8a9f13b600042d18a89278e4ca408492f917aa1ddc2988031001201a49af84610c0100ae0098b0f13b62b5404284a50899006e04180130d3e005400085a3003600ac0508d8718ea041c0a180fd1611050e36d90a9027f1e2c63782b710c903f600981070b461a7c63a83b5000609c486c8afd086e03f4223867706f60a7421983ab042604de19c92d081fb004c63a86db04de019e07e80ff1086019a07ed17b215203f2083c0130b461a7c63a83b5000609c4854825115ea2bec579878b18de21940c4826500921b2429086d91c12204c3d98305197224c41d584350a3a111476080a88143006c000803f0141035e98588510b220a748fe8c7c814300ac2db80151c521a7c00085a30142218c63a8ba318be1fb443240a18056005400085a313962a5c04ecaf30d3e0ed2015c013002a2a7c00d80010026)) (q (ReplayFast.packedGroup 6 0x38a40008d7315e62c0c57493ef03dd005600083990656023419a8d7308c20d642be8aac802742ac0f74009800217a4195833501560eca001c33d000300e400983490006004c00a800900420ab400081510073020c00180150026051401c82e90012008404382ac8013000c0008015002600241c5821d027a034415682b3268a209460a80af050e092c28b93a88073004c00a8003021640ac01082ac8027020c0094023880e3aba009c003001205a2003cdc90745000e041801300460024001813701fe035c003857709c2000403e80c48007008c0038003154215dc27080788007001c0018039000217f40118013071617fc21b812d01ce00fe224803b8b0e2dfa01cc0010b46008c0048a9b00aa31ba001c0070012004c011857709c2000401c807d0012000c9888aad068e355201cc003155d00c6a3c80f68027004c01881368027020c00480b50026001c018807b007217f404380228073004c0188a9100f62a544d98009016a008c059825b151e34ac44386b70c46180c3d9904b084e193c09686eb021240d43d5807507ba0132018c023020a001a009c0130212001c2bb8a310bf9004e00480b50046001c270809700720e0403b81630006004c838931126022a6c315913102724112012d13104123a540ac4023804a04dc0188025026e00ec012800901fe00040118137000e03bc054803f010606dc06b805f076e020c06b83bf0c3601440a9403f804a0204012804f01520edc01181e3000201944578cd1220a0c4c01f406581f61b6c09b831f001206dc06b884500bf066c2e58882809f03e40114025804a008c0038a970aee0e2c000805f086e013c2d189cb0139017e0128a9700062aaa012c025010600240c6405b8bde02ac3084025800e1d3c0124051886e013e7788045889e1654005402580122a6c012803b8aee001a012c0091536001c1c88a6d13a6008c34f80010b4617fc1da800315fa2abc5de833308622c24089803b0cbe009201fc6830ad1009621b946b029a220c2ca80250f6622f400540298cda10ac4434023805204dc011803182620e440034029810600240c68009016a008c00383910451008e04180230012042405a80070aee2a5c54d8a8d237a00fa011c083001202d40118029152a2a5c54d8031007f01ec631403180122a6c4d991bd0d662a32014c009016a048c000817f0046000c0e291bd034643f43318d2b28d6053435b80990f6601d4311816f029e1bc41d5815709420dec2b7849a8047002405a81c9003205c2010d38f0a2a0872004c009004203c408a40218106008400a8009008a0a4c10e813d0002085c0e6814701ba074c6ac82868043020c00a8009008a15dc09b85fd0716042454680af104a486412593a90dda134c00080cb08ce016c5b892cc8013020c004802300520194000821d002a0814461838d055a0c6413b85fb0e8e008421b8050804300541c588c3063201ac01040298012230c011821d027a0004027805e804700540048029118617f40118aa1152e00040728e77007e2a62014c0230002002409b8b750052188c9a44029918600a2011c009002a0e442bb803114d200542bb80310002168c36d8391135604c41c588c30aee0c64035869f03960ed43a5843114d61ddc3ed80228063230c18c868d0a7a078c526858b000217fc1b086d721324c2a004c06500120514150824f043a07b4000813d0006051c01881d680130194400800915422a5c09b89b3016d01e60018ab4801300542bb839100ca000403c8a6314ce29cc0988a690cc61b6c443874b084e072c00485b680f31d1c13c406580ca01e2077c6a70aed01e603c800103d6087400a8205071a0ab405585e90bba0d6419a80ef025a05840e741eb9f560d6408b91bd03ca051a055c4c709962934a424079800207ac4d98aa1026e310454a8a9727de028c0f78a8d015601e454c41ef969e3a942af41eb800207ac00a8391026229a436d874b039601e42db41eb802a045c7d591bd06b22ec40f285771519077e3e680aa823310c48de811883ab2a8c04080b31549070e07d81711cee054a055cc191cee02ac6924015810600520a8c5fb086e193a010ce010041009637880248243113c034859502a1013e21881e3009e0e848ca40d58666113c120823d00163c3c278814e80cb0044000402186320e7c5268c950bda0e1c23c806b024247a200ac00700421a7c10e813d052200042d18065000e0084000801502d203543758437089e16540ea800a81ab001c00a816900420004159807d886e165452680d50386333c2938f6506290056003813d004208740008437002a017a032c3b5050d00860418007043a01940108168809b1bac218833324ba1dac1f2816f009a053c14e892500fa0dea010c02104d901f600581571e510196003807d049e0514150800100ca07340a3813d043a000406e81d3050e01149a282ac81bb016c09e4065827a07b403280dd03a6075e81c828683a7218c311801481bb00c4164407d800e04f403e826d0f16050c0b4821d01ba051c0e9886507de10c419991bd24ba0f9473380a508f9075614e829f07561c6a0e9c16901ba13840a340dd827a302c08582ac80fb001c000807d03da074c1438007027a0004707862301b9074e0008079000e000403e81ed028e073602281088027004c2b541cb802613d20e4c0130611) (ReplayFast.packedGroup 6 0x3be206cc01b007e03460008397065615ec52683af05aa50cc2a8802f0496002c01e81c70cb100fe000801b075a0cac07380d90002006c1d6832b01ce06e400e80d10b6e4c444318623012a41c41fb803f006302d40b68bcd23c22d2c697803081b315ec00d40d180020eb419580e7099a38ec0168d0b11160fbc20b88e309864c4204ec7390fc2224472f815f06220c5c038800b0a8a11b200fc8c303ba153200ec09d0036230c00e801f01e616dc43283ef00021ce41958397098a02642758367075e254c1d2409d8036027405bc00101e6026405b828d0e720cac1cb84c50b6e21941f7807f009609ec065c4eb075d01fe03f8000816f000439c832b072e131404c810b09d6410c21683ae813f299c6888a60813b006c0008739013a0fbc90888650b1e1ddc2db87d516f1027600080990e720cac1cb84c500fe08ac0ae839d0137089c161809a81330004195839b01b1006e041801a812b00046b98aac80db000c02fd3ef0ac5017631e89ba80b30004461839700da07842218d130a4a293201cc4f9110900966f980008037009407d86db007202a406b808102aa006c08381a900a721144cc86db23b20c9c2528c8b130a052430f8094803700e401280fb01ae1b6c3e6804701022614054802903ea055400d81b711b6017c422899901d9006e21b88c3013205ac00d40478002035c19583971e7a05c40e181c911063ad43d98001072e0cac0239211011a3be42f0871c806700042fd8052805717ec0c2402580020e5c01c805d0066272c57d8acd004a2af463380b30b2e2b9c61090ab13f200a414280f7018e221c44282d10f962bd432f8af31186151c15586cd0da626040ee84e70015009600085a313960e5c1958d7321562bcc012869f01322bd4637878b10ca0fbc3eb815d0a5e2e1a012c00106560e5c6b98af3159a00a48558f3d13962b9c9618d2b169e44a461186b70266341421380250056157457a860b0baa3ad40f38101008e0e1c7c5808d04cd00ce02e80390db631d49f7803315ae016424e8ac713322114a3289f9064e04cc1f18bc312c215046e0850880b300cc63a86db00b2000434f832b072e35cc58185a327de026409f8b0880b3000419583971ae62c0c79e80b51d6a011c908808d1df201c468585e100c2027a023c00108c2084c28583cb06d500ce36d93ef18ea017401c90d91b7e011c019818b03464bcc4fc80f68067000436d93ef1b7e07bc018917b00b216dc1cb807d1186151c18c8311062e0aac04e89f90abe00a453d80010db645ec9f781330c8200ca04ed17b0db64fbc0f780590f021ddc3e68dbf156e29e4014869d041205dc1fc892900e2219c109817d0a92486c25187b3143a0254997403195962aec24f8030808f000463a917b0db64fbc0f780590b6e1ddc3e68dbf072e0cac02384372862165405780b7034606bc014869d07f2219c0c38183025e040408183871f1602744298213011902de00085b7086e16541cb807d1a260c44109800b089611d2023c0010db61f346df8397159600a434e81f507f2237c4338623030e060c0578001294a299c09781350202040c02383871f16094404e40af884e2934443865f0bf10276117826718aa079c226405d80020e5c1958039038a2aac4db8aa5156a200436d917b1ae64fbc5568dbf23b2017404c92e700622a8a04cc0010a8e0e5c1958f3d1d6a10dc2ca8a4d1a26084c2a4850b09460dcc1b5405d954a26dc55493cd1846368402e86a0812f0c6c29f407d8002151c461839700d61ddc2db87db107100e601c8065800217bc33f94930c21016636d93ef10c621946fb83f90fae12a409985a50a8100e601c8059010203ec06b80e9020e26140518ea503ea2edc10481550b9201943d9816b036e01ec042808706b61ddc75a83e113fa05dc7ab815880f700041cb80fb0db60cac2e48335063202ac03e87770e0237dc3a3820b0486386c13a4059800601ec63a80390b92016457d8ac715e22ad454581b3079e1b6ca328b4f035619044808999108a16bc2d6832705ca037a02cc07b18ea00e402c90ab012e2b9c55e8d110c4e2d3c47691290eee16dc1428c91010d025e855917b0db601940f787b305ea3d3c55d80870eee3ad46fb85a502ee12a42a08132810f00041cb832b03b6231c379876d0ede10d40ff8a4d05e101ee000832b066a00e403d80b503660c64431873f0eee02ac03ec3590bca047c3a387db076101ee63a803900b201ec0bf818b02f634445a78ea50146261402b820880f7000401c805918ea0cac19a8399215601ec5738abd1a22189c8948b4f0eee16dc476828506b222143d981db290229342fc843502f245c203dc00121560cac19a806503de1ecc17a83590156179408f800b0b1201e621a857480b3000c0e28aab15462aa40b288011b7e3444051886700b230d40f940778002088c10f91ab040100e601c80758bce10dc2e084470cfe14d202ac461218100e601c80fb0102035c07486db1b7e015406b80fb00ca01340b5406580020cac72e8885045e018e21382f080ab035c0408ea504a203f4000832b011a0cd423083590af900e601c804f8042013a028c0010382222a010c00118ea0cac1cb8021009b0004195804c809f00041958aab156a29dc0318aad009b3d047838089271900e600a800118ea0e64195808d066a11841ac857d0043))) (q (q (ReplayFast.packedGroup 6 0xcd405d854b0012062c0bd898503b208244af804901fe06dc0cd86db189e090c0f4870280932d3c02b8d10808f1f7c2c28836807b000411f85b8800f001c00d838b008e009c0158051006b0644025800101e60274048843b075e344c01e84af099226f2013c001065600d4008810b004e1f7c26b867b1a86030a023c0070056006c0248047016e001a028c099000d011e003802b0036011c024c0990041011e0158015000200ac195838b1e7a039c71d80f51a16222c9c683ef00c2092c8fc8385231e043c432402b964e0002013c0010656009a010c085072604c200ac00106560e2c6b9804d277a2a0a007c7db1d6a20e2003c00701f6006c00781310726021418c80d7010205541c58021118601ac36882770eee1ecc3ed81530056041c00a80a903521b6c016c0470cd62d8c01640478db6173c25f84bd005b211437f8751064e0c940d0401580020cac00a402b80560002010c00701f6006c00781310726021436d80d70102055440080e91b7e028c75281d901fa257c016810700f60082016c001000e006c0078131072602141958047015601e2007c00700360e2c04088010026000407d86db01ae0554074800f020e16a40518021815205c40928c22801f0004016832b01ae0144685888b02e2105c4718063110d001e00d80070716003c00980390066008401bc0010026016419588c306220c5c299853f00e2205400f8469001610a459b835c80430004001803318ea0cac461869f00360e2c03e806b10c62194311818907de008423c85a50c5e109c21c8a4d110a14cc0ba8e29012a34b49f7884513320e4c19380368067000421b85fb006616f42e084b525fd004e00085471186078c5b285330da610fc29f9211062e0892003c00100360e2c00780eb009e1b4404b8001001e001c18c807d00b2151c195801300360e2c024404f80360e2c06840498002137425180c11ae62c0a003c01b07160c6403e88c304ee1b443d9800700021b4446180130a7623241af85831499004e02c801280732a2c1c98a72804331d438a8048802b0cd425b4013a93e0002007c015001e004c5788ab515f62a2c5a7804f0db60f3c24e8ac7257a037c4224013801e005400d8c750072036c05381d500420e4c0098a80814f003c0274039801e005463a804f0072127c55d8ae715522b2c25289f9011f42ac2af4039801e00540278c7500360e2c0ea8039011e084c000879d00de0cac71d87db0a22486c04980a6811f023c1d58435014f00045268409075e23e49d4408f80024844053850b015e0dec1b782d5011e118a007c01500360e2c0078ae715e22aa44e38acb215600a42af89f901a22aea007c01500360e2c0078afb156a2b5c36d8b4f27de021c0688a73093a06cc56392bd1332033c6a7400f802a006c1c5808701a2075401c800f00de1e74109800106560cd407087d92435003e00783ab086a02e2070c249030202e6000832b066a092407083ae807316dc01c8d1101462af2007c05d001e029e0018623014e064c05c825a801f0004057800f005e2fc2068c001065602342308319096a171407183630bda08f4068808881c70004195808d08c212d42e2832f01a3116c28540c19d6a08da043c02d000100867528b4f14d226ac05181108033024c2168435069617e40bc81931d6a486a00ac019002a006c1c580c101b60004195802101a2152c21680390fb210d404385f90696064c75a40db94fe0e4c53340d1875e293405d88f909d503060e880008033006400a40bb8002338c1d74079800217a4046858f096a038a00cc001003202ac3a3832b066a00241ac85e5023e002c2a5858900ea01e43d985c900722b9c57882031b7e183c4424079800201d418c88370aea057c29d84670282523468a40398b6e2d3c39f8865034a189c8f0862b07ee3a944dd803880eb1f6403c4015956a0004195801b0716030442486970de2231c08e9481066a00541d780af0fb210d40bc81bf0f3a486a00dc0830035007607f8153033e06f482283c71089006e00e8075003603fc06b803f018901d600e80750102006c08380d702aa034434f80bb099e054c0cf80a903523514192833b0052184c15782090f962212068c10701d2200406b815501e6067c06880a902e2036a068c0010e720e5c068810b01ca3014185403982660a1401c40e583ca0d6482140758002006c03a886f00360376000839701b901d600d8001072e01d406ec721004903660c480ee81a300041cb832b1912137c2a840c389d6410a060c5b720e21cfc4328189155a1b7462f806c81433cc40a0405580020e5c19580d10af6039a01fc75b00010076041801c806300041cb832b01860d9a00ec0010062007400d875b014100c6000801b003a036402a803f01ba0e5c1958eb70b6e1cfc988818907de01fc04a83f700621a7c07280ed15162c0c24e8ac701820c9c81140ed87ee062407680ef8f6e359c82283c3057503b655f8acf021a2a0a072cac125e62bf4323902301bf266419383e280ff1d0403f40dd899e02d4066c73f262206540b691e1019a461204dc0010656495c42440558002036400d85b7007e00741cb8055032201d49c6931110c602241f7862302ce05740198467013501d6000832b0116023421484b50b0211842a4405580020cac1cb8f3d00ea495c656805507be050c79c921102e6) (ReplayFast.packedGroup 6 0x6200bc0050022002c150822d0c4e051400b800385d2000a00bc00b00aa02ac19a83590176162403a873e802b013c002800b00b601540268079050d00460028290801704f4002c0830009001e00e8039002100160058007000a00c42708046800f001c07d80150036054c00386db01ae00141df81de802b001c07d86db01ae00141df81c9036e06b438781b50ab636fc3504011807601a40cb801c8017001c008800b0106035c00280ff00762d84062400b800a03ec00a8023006210dc025844f0132024c0a7820b09e2063c020800a802b020c0028031002a050c0d68427012a015c733847d08f600840524011800a008c0028031008600ec0108099009202240088016800f00bc022803d26220fbc0038046809700ec177853308dd011e00a800524ba2cf402d8f3100c2014a003c00709c20012017c02f000e01140028021004a375c045846123f9011601f8006804b00945b780970dda053c29b4043800a02c4022403d802a011c00d803d0096001c39f8623000a010c227809c8087011c05b8006807b001c2db88650e7e0624838800500620efc39d8021008600f4317807b054e01bc0b7814f0fc21bb477f87310e5a134c5208094808f001c01780050062005401d873b010a0c6404380470146111446187e2808b00ec033806923fa485c03080ae800f001c017c005004700c459e80610121001e0418007000a010c0118e290b6e00141df886518ea1cfc318862f00d9008e0028041002a001c017803b0036018c02285330a7e01442228022805f00140178021006200ec02e843106fa146c050862301aa050a02ec005004200c42188b3d02323bc43938073054500be0178004808310cc14e8094805f008408d4007800e005e002803b004201740498031002a10c492e802f024e098c23c84771cce1b2c03b40078082005c7148021000a00ec0034011800a020401d8085013200c400a801108c2116c0378e6706f63b542168444802f005c00240418106010200bc03b0042005c6eb814b0de202b41c180a7019101062db8777000a02c401d8031004202640428081008202b423080a907d644bc14d84b31e5102c6002803b00ce0212000c2ab000102be1b68000815b178400040a9865e0002053ccc7000101060208000814706ec00040a185aa0002001c00304b5027e2a3800081331fd400040979006000204ac1290001024e0ad800081230574000408f8ec20002046c3af000102260448000811708ac000408790de0002042c08d00010206907800080ff13ac000407d87b2000203dc0030ac501e66b9800080e74cb4000406f83f60002035d4030001017e207800080bb3cf4000405b872e000202bcb2d00010156195800080a70dbc000404986d2000201dc32d000100e620680008063101400040218732000200ec53f0241005e000821f034d00560008005010e17d40028015010e020c0a18001075a10142188479014a2cf200ac087002a005a00dc001000a101405e401780020014a018107002e035c1df91bd013217d4054817101f6415c6b88883110e06c43e786a0802b00040028087075a10141968431081e026400a80230ed63ad4240836904ce04ea00ac00318ea00141df85b70e7e38a44328c5f0312017a004c001080a0cb4058400581060012003c0011a362192002c001002a0024003801b0716001400e80390042016c19584cf0322017402b90ab00621e2c63788650c460364065805d0a96015406380290b2a2b3a018ca6d07262a1200ec00100360e2c0188005000e0cac0738093003a035c5848c6f0a66188c01d401d800200c400d838b0656039c00284a7001206640038015009202040d4801d00a616ca024c001000a00c400d838b06560124073405780020cac00d838b007e025202acac1033a015431185948093024c0f186090b0e012202aca790f162afc8ed942704aa34ca029c7e9086a2802024c5330d9e188c39f88630eee0152018c0050d3e005400480070036071401884a7034500c60c58c990b2e00c406b8afb15162c244fc8c270db60f3c3c58255178602fc40940318b2e00c402980fa806327e402b4005800e002400a801b016a001401080db00b6033402a8777013e34441c98a78800b000400a8007032a02d400d838b0246012419580630e12039c2a5803101d2041c07f817101523a945a580048063000400d8049002a001c004832b0716018c0738199016a033421a87e91c3221941f7803080c702d40bf81a30316198c05981c88093000400380b500360e2c1958f9d022e1d842138bf70bc50056004801b00920054010405b804208a41c9812a8093000407a8d0b242211841a740098092002400380012482109c195833501160914340807f0e8213342c38e4108a6115439983d10f66213410586d3031e188c4428c6f161101260048251000e0714024818b18ea016c0d1859700c603ec06b80538db6014a031c0030b2e51e402b8afb1612309c36d807327de26641ed405798ea0cec01480c7011e2bd2028c0010b2a10d4221843f01420d2a024c00100360024195838b1e7a023403780ac8013002400380b500024904213808b048a1d042668c910e65002600180010656001c05a817f18ea00240d1866328d6072412d80b30c46062c04684b504261a3a004c001000e02d40bf8c75038a3a9419582510b92)) (q (ReplayFast.packedGroup 3 0x402d8003004e004c01580348007002c00180b70001001e01f8dd716de009404b86ed08c205840a7807d00e1000e00180dd0001000e01580018106000c0008007006200ec461805b0a3500060088005028e0024116800303da1b6c0a28001050e0b240068065049e165c016400180b6027c02c88c30002007c01b800e801300cc001c005001605141508003002a08b43138005002e01a4004805718fe093a00bc73f00150056001806b006210c492e87a10045000e0058011000a0a840a28015045a189c00180050016005c1508015045a189c39f805b00aa006404780bb149a023447c807e802f005400b40198fb2) (q (ReplayFast.packedGroup 2 0x1c59e925d0a360294030814f028646c48ab8052800700140a38013045a003c0028003001600440a2824f053200a4063400f800a08b40048005001e002c2678fc30541004e0028003001e004c12781450066034a009c09b0011003e0068005050d003601f800981060004002816880070004002826c8003) (ReplayFast.packedGroup 0 0x1060024006800100b6000c412824b0862017c01884e100aa))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h45 h50 h52 h58 h59 h61 h64 h91 h96 h100 h105 h114 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3960,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1505 u32 32),(R u100 Z2263 100)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3231,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z4042,Z1013,Z1013⟩,(R u96 Z1639 96),Z2416⟩,⟨⟨Z474,Z3417,Z474,Z474⟩,⟨(R Z1184 u32 32),Z4160,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u100 Z1850 100),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1370 91) u123 123),(R u100 Z2038 100),(R u50 Z2758 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2895,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3978,Z876,Z876⟩,Z1525,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3293,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z4062,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1687 u105 105),Z2437⟩,⟨⟨Z522,Z3498,Z522,Z522⟩,(R u57 Z1225 57),Z1905,Z2630⟩,⟨⟨Z682,Z3898,Z682,Z682⟩,(R u96 (R u91 Z1407 91) 96),(R Z2086 u45 45),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z929 91),Z4000,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1570 96),Z2360⟩,⟨⟨(R u65 Z402 65),(R u96 Z3309 96),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4119,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1768 u36 36),Z2470⟩,⟨⟨Z563,Z3603,Z563,Z563⟩,Z1272,(R u70 Z1947 70),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z726 71),Z3920,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1429,(R (R Z2166 u105 105) u122 122),Z2814⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3178,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4021,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u96 Z1623 96),Z2387⟩,⟨⟨Z443,Z3359,Z443,Z443⟩,⟨(R u7 Z1129 7),(R Z4137 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1830 100),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,Z1307,(R u71 Z1988 71),Z2732⟩,⟨⟨(R u96 Z781 96),Z3938,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1468,(R (R Z2220 u105 105) u123 123),Z2839⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z840,Z3964,Z840,Z840⟩,(R u96 Z1510 96),(R u100 Z2267 100)⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z4046,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1649 1),Z2421⟩,⟨⟨(R Z495 u27 27),Z3427,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u96 Z1191 96),Z4164,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R (R Z1876 u5 5) u45 45),Z2594⟩,⟨⟨(R u6 Z653 6),Z3817,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u91 Z1374 91) u123 123),(R u100 Z2043 100),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2899,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z895 u114 114),Z3982,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1549,Z2342⟩,⟨⟨Z368,(R u96 Z3297 96),Z368,Z368⟩,⟨(R u6 Z1063 6),Z4082,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u50 Z1701 50),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z532,Z3517,Z532,Z532⟩,(R Z1237 u27 27),(R u6 Z1918 6),Z2639⟩,⟨⟨(R u7 Z695 7),Z3902,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1411 91),Z2126,(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z937,Z4006,Z937,Z937⟩,Z1575,Z2365⟩,⟨⟨(R Z417 u105 105),Z3318,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1100 70),(R Z4123 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1775 100),Z2476⟩,⟨⟨Z569,Z3613,Z569,Z569⟩,Z1281,Z1952,(R u100 Z2693 100)⟩,⟨⟨(R u71 Z732 71),Z3924,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1442,Z2170,Z2820⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z985,Z4026,Z985,Z985⟩,(R u96 Z1627 96),Z2392⟩,⟨⟨Z451,Z3376,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4142,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1834 100),(R u57 Z2505 57)⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,(R Z1318 u122 122),(R u71 Z1997 71),Z2742⟩,⟨⟨(R u1 Z795 1),Z3942,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R u100 Z2251 100),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z854 50),Z3970,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1514,Z2304⟩,⟨⟨(R u71 Z312 71),Z3257,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4053,Z1034,Z1034⟩,(R u1 Z1656 1),Z2427⟩,⟨⟨Z504,Z3446,Z504,Z504⟩,(R u96 Z1198 96),Z1884,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3824,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,Z2051,Z2767⟩⟩,⟨⟨⟨Z88,Z2904,Z88,Z88⟩,⟨Z902,Z3988,Z902,Z902⟩,(R u96 (R u91 Z1561 91) 96),Z2348⟩,⟨⟨(R u1 Z377 1),Z3301,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4087,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1721 100),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3545,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 Z1252 121),(R u6 Z1924 6),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3906,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3098,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z4010,Z951,Z951⟩,(R u96 Z1614 96),Z2369⟩,⟨⟨Z427,Z3322,Z427,Z427⟩,⟨Z1110,Z4128,Z1110,Z1110⟩,Z1783,Z2484⟩,⟨⟨Z576,Z3637,Z576,Z576⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1967 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z746,Z3930,Z746,Z746⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2829⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3204,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z4030,Z995,Z995⟩,(R u96 Z1631 96),(R Z2408 u45 45)⟩,⟨⟨Z459,Z3384,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4146,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1839 100),(R u121 Z2531 121)⟩,⟨⟨Z625,Z3697,Z625,Z625⟩,(R u91 Z1349 91),(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3946,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2255,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2888,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z863 50),Z3974,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1519 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3261 u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z4058,Z1041,Z1041⟩,(R u65 Z1676 65),Z2432⟩,⟨⟨(R u91 Z512 91),Z3472,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u96 Z1207 96),Z1892,Z2623⟩,⟨⟨(R u70 Z674 70),Z3868,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1403 91),(R u57 Z2072 57),Z2777⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z924 u27 27),Z3996,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 (R u91 Z1565 91) 96),Z2356⟩,⟨⟨(R u1 Z386 1),(R u96 Z3305 96),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),(R Z4114 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,Z2465⟩,⟨⟨Z555,Z3560,Z555,Z555⟩,(R u121 Z1260 121),(R u70 Z1940 70),(R u100 Z2679 100)⟩,⟨⟨(R u71 Z717 71),Z3912,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1419 96),Z2158,Z2809⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3102 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4014,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 Z1618 96),Z2377⟩,⟨⟨Z434,Z3328,Z434,Z434⟩,⟨(R u7 Z1122 7),(R Z4132 u45 45),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1798,Z2488⟩,⟨⟨Z580,Z3644,Z580,Z580⟩,Z1298,(R u7 Z1974 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u96 Z768 96),Z3934,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1459,Z2203,Z2835⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3208 u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z4037,Z1001,Z1001⟩,(R u96 Z1635 96),Z2412⟩,⟨⟨Z468,Z3390,Z468,Z468⟩,⟨Z1158,Z4156,Z1158,Z1158⟩,(R u100 Z1846 100),(R u50 Z2548 50)⟩,⟨⟨(R u6 Z635 6),Z3746,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1356 91),Z2019,(R u50 Z2754 50)⟩,⟨⟨(R u65 Z821 65),Z3952,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,Z2259,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z834 65),(R Z3961 u45 45),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1507 u32 32),(R u100 Z2264 100)⟩,⟨⟨(R u71 Z301 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z4043,Z1019,Z1019⟩,Z1640,Z2418⟩,⟨⟨Z478,Z3422,Z478,Z478⟩,⟨(R Z1187 u32 32),Z4161,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u100 Z1851 100),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z648 6),Z3810,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u91 Z1371 91) u123 123),Z2039,(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2896,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3979,Z882,Z882⟩,Z1526,Z2329⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z3294 96),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z4079,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,Z2439⟩,⟨⟨Z527,Z3500,Z527,Z527⟩,(R u57 Z1226 57),(R u6 Z1912 6),Z2632⟩,⟨⟨Z686,Z3899,Z686,Z686⟩,(R u96 (R u91 Z1408 91) 96),Z2117,Z2788⟩⟩,⟨⟨⟨Z141,(R u57 Z2928 57),Z141,Z141⟩,⟨Z931,Z4003,Z931,Z931⟩,(R u91 Z1571 91),Z2361⟩,⟨⟨(R u65 Z405 65),(R u96 Z3310 96),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4120,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1769 u36 36),Z2471⟩,⟨⟨Z565,Z3606,Z565,Z565⟩,Z1274,(R u70 Z1949 70),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z727 71),(R Z3921 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,(R (R Z2167 u105 105) u122 122),Z2815⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z4022,Z978,Z978⟩,(R u96 Z1624 96),Z2388⟩,⟨⟨Z446,Z3372,Z446,Z446⟩,⟨(R u7 Z1130 7),(R Z4138 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1831 100),(R u57 Z2499 57)⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,Z1312,(R u71 Z1991 71),Z2733⟩,⟨⟨(R u96 Z784 96),Z3939,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1471,(R Z2221 u123 123),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3967,Z845,Z845⟩,(R u96 Z1511 96),Z2268⟩,⟨⟨(R u71 Z309 71),Z3245,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1028 u5 5),Z4047,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1650 1),Z2422⟩,⟨⟨(R Z500 u27 27),Z3441,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1193,Z4165,Z1193,Z1193⟩,Z1880,Z2606⟩,⟨⟨(R Z656 u142 142),Z3818,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1375,Z2045,(R u50 Z2764 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2901,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z896 u114 114),Z3983,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1550,Z2343⟩,⟨⟨(R u1 Z370 1),Z3298,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4084,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u50 Z1710 50),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z538,Z3519,Z538,Z538⟩,(R u121 (R u91 Z1246 91) 121),(R u6 Z1920 6),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3903,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1412 96),Z2135,(R Z2801 u114 114)⟩⟩,⟨⟨⟨Z188,Z3052,Z188,Z188⟩,⟨(R u91 Z939 91),Z4007,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1576,Z2366⟩,⟨⟨Z421,Z3319,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4124,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1777 100),Z2480⟩,⟨⟨Z572,Z3632,Z572,Z572⟩,Z1286,Z1958,(R Z2695 u114 114)⟩,⟨⟨Z735,Z3927,Z735,Z735⟩,(R (R Z1450 u61 61) u157 157),Z2181,Z2821⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z4027,Z986,Z986⟩,(R u96 Z1628 96),Z2399⟩,⟨⟨Z453,Z3378,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4143,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1835 100),(R u121 Z2525 121)⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,(R Z1319 u122 122),(R u71 Z1999 71),Z2745⟩,⟨⟨(R u1 Z798 1),Z3943,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),Z2252,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3971,Z856,Z856⟩,Z1516,Z2306⟩,⟨⟨(R u71 Z313 71),(R (R Z3258 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,(R Z4054 u45 45),Z1035,Z1035⟩,(R Z1661 u161 161),Z2429⟩,⟨⟨(R u91 Z506 91),Z3469,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u96 Z1200 96),Z1886,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3825,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R u100 Z2054 100),Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3993,Z905,Z905⟩,(R u96 Z1562 96),(R Z2351 u45 45)⟩,⟨⟨(R u1 Z379 1),Z3302,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4088,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,Z2462⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3546,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u121 (R u91 Z1255 91) 121),(R u6 Z1925 6),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3907,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2806⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3099 u122 122) u123 123),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z952,Z4011,Z952,Z952⟩,(R u96 Z1615 96),Z2371⟩,⟨⟨Z428,Z3324,Z428,Z428⟩,⟨(R u7 Z1116 7),Z4129,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,Z2485⟩,⟨⟨Z577,Z3639,Z577,Z577⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1968 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z752,Z3931,Z752,Z752⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2830⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3205 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z4031,Z998,Z998⟩,(R u96 Z1632 96),Z2409⟩,⟨⟨Z460,Z3385,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4153,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1841 100),(R u121 Z2532 121)⟩,⟨⟨(R Z627 u69 69),Z3703,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1351 91),(R u71 Z2004 71),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z808 1),Z3947,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,Z2256,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2889,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3975,Z866,Z866⟩,(R u96 Z1520 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z4059,Z1043,Z1043⟩,(R u65 Z1679 65),Z2433⟩,⟨⟨Z513,Z3488,Z513,Z513⟩,Z1212,Z1895,Z2624⟩,⟨⟨(R u70 Z676 70),Z3895,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1404 91),(R u57 Z2074 57),Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,(R Z3997 u45 45),Z925,Z925⟩,(R u96 (R u91 Z1566 91) 96),Z2357⟩,⟨⟨(R Z391 u137 137),(R u96 Z3306 96),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1086 70),Z4115,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1758,Z2467⟩,⟨⟨Z556,Z3585,Z556,Z556⟩,(R u121 Z1261 121),(R u70 Z1941 70),Z2680⟩,⟨⟨(R u71 Z720 71),Z3917,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1420 96),Z2161,Z2811⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3103 u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z974 u52 52) u148 148),Z4015,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R u96 Z1620 96),Z2380⟩,⟨⟨Z437,Z3351,Z437,Z437⟩,⟨(R u7 Z1124 7),(R Z4134 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1826 100),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3645,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1301,(R u7 Z1976 7),Z2727⟩,⟨⟨(R u96 Z771 96),Z3935,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1460,Z2214,Z2836⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3209 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z4038,Z1002,Z1002⟩,(R u96 Z1636 96),Z2413⟩,⟨⟨Z469,Z3412,Z469,Z469⟩,⟨Z1163,Z4157,Z1163,Z1163⟩,(R u100 Z1847 100),(R u50 Z2551 50)⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1360 91),Z2025,Z2755⟩,⟨⟨(R u65 Z824 65),Z3957,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R u100 Z2260 100),Z2856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),(R Z3962 u45 45),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1508 96),Z2265⟩,⟨⟨(R u71 Z302 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z4044,Z1022,Z1022⟩,(R u1 Z1644 1),Z2419⟩,⟨⟨Z481,Z3424,Z481,Z481⟩,⟨(R Z1189 u32 32),Z4162,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1852,(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3811,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1372 91) u123 123),Z2040,(R u50 Z2760 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2897,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3980,Z892,Z892⟩,Z1532,Z2340⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3295,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z4080,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1698,Z2444⟩,⟨⟨Z528,Z3501,Z528,Z528⟩,(R u57 Z1234 57),(R u6 Z1914 6),Z2633⟩,⟨⟨(R u7 Z691 7),Z3900,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1409 91),Z2122,Z2793⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u91 Z933 91),Z4004,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1572 91),Z2362⟩,⟨⟨(R u65 Z408 65),Z3311,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),Z4121,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1773 100),Z2473⟩,⟨⟨Z566,Z3610,Z566,Z566⟩,Z1277,(R u70 Z1950 70),Z2691⟩,⟨⟨(R u71 Z729 71),(R Z3922 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1433,(R (R Z2168 u105 105) u122 122),Z2817⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,(R Z4023 u45 45),Z981,Z981⟩,(R u96 Z1625 96),Z2389⟩,⟨⟨Z448,Z3373,Z448,Z448⟩,⟨(R u71 Z1139 71),(R Z4139 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1832 100),(R u57 Z2502 57)⟩,⟨⟨Z612,Z3665,Z612,Z612⟩,Z1316,(R u71 Z1993 71),Z2736⟩,⟨⟨Z787,Z3940,Z787,Z787⟩,(R Z1476 u125 125),(R (R Z2222 u105 105) u123 123),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2882 u52 52) u184 184),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3968,Z847,Z847⟩,Z1512,(R u100 Z2269 100)⟩,⟨⟨(R u71 Z310 71),Z3246,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z4049,Z1031,Z1031⟩,(R u1 Z1653 1),Z2424⟩,⟨⟨Z501,Z3443,Z501,Z501⟩,⟨(R u96 Z1194 96),Z4166,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1881,Z2613⟩,⟨⟨(R u70 Z661 70),Z3820,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R u100 Z2048 100),(R u50 Z2765 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2902,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z897 u114 114),Z3984,(R Z897 u114 114),(R Z897 u114 114)⟩,(R (R Z1555 u27 27) u32 32),Z2345⟩,⟨⟨(R u1 Z373 1),(R u96 Z3299 96),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4085,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1715 u36 36),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z548 u140 140),Z3521,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u121 Z1249 121),(R u6 Z1921 6),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3904,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1413 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3095,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z942 91),Z4008,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1578 91),Z2367⟩,⟨⟨Z424,Z3320,Z424,Z424⟩,⟨(R u70 Z1103 70),Z4126,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1778 100),Z2482⟩,⟨⟨Z574,Z3633,Z574,Z574⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1962 7),Z2700⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,(R (R Z1451 u61 61) u157 157),Z2188,Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3198,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z4028,Z990,Z990⟩,(R u96 Z1629 96),Z2401⟩,⟨⟨Z454,Z3380,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4144,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1836 100),(R u121 Z2528 121)⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,(R Z1320 u122 122),(R u71 Z2000 71),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z800 1),Z3944,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1480 u125 125),Z2253,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z858 50),Z3972,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1517,Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z4055,Z1037,Z1037⟩,(R u65 Z1670 65),Z2430⟩,⟨⟨Z507,Z3470,Z507,Z507⟩,Z1202,Z1889,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1400 u27 27) u32 32),Z2061,(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z3994,Z911,Z911⟩,(R u96 Z1563 96),(R Z2353 u45 45)⟩,⟨⟨(R u1 Z382 1),(R u96 Z3303 96),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z4089,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1730 100),Z2463⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3550,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1935 70),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3908,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,Z2154,Z2807⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3100 u122 122) u123 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z962,Z4012,Z962,Z962⟩,(R u96 Z1616 96),Z2372⟩,⟨⟨Z431,Z3325,Z431,Z431⟩,⟨(R u7 Z1118 7),Z4130,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,Z2486⟩,⟨⟨Z578,Z3641,Z578,Z578⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1971 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z760 u32 32),Z3932,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1455,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2833⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3206 u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z4032,Z999,Z999⟩,(R u96 Z1633 96),Z2410⟩,⟨⟨Z463,Z3386,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4154,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1842 100),(R Z2537 u114 114)⟩,⟨⟨(R Z628 u69 69),Z3742,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1353 91),Z2005,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z811 1),Z3948,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R u100 Z2257 100),Z2853⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2890,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3976,Z872,Z872⟩,(R u96 Z1522 96),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3291,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z4060,Z1045,Z1045⟩,(R u65 Z1682 65),Z2434⟩,⟨⟨(R u91 Z516 91),Z3489,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1216,(R Z1900 u69 69),Z2626⟩,⟨⟨(R u70 Z677 70),Z3896,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1405 91),(R u57 Z2078 57),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z926 91),(R Z3998 u45 45),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 (R u91 Z1567 91) 96),Z2358⟩,⟨⟨(R u65 Z396 65),Z3307,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4117,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2468⟩,⟨⟨Z557,Z3598,Z557,Z557⟩,Z1269,(R u70 Z1944 70),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z721 71),Z3918,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,(R (R Z2164 u105 105) u122 122),Z2812⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3104 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z4016,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u96 Z1621 96),Z2381⟩,⟨⟨Z440,Z3352,Z440,Z440⟩,⟨(R u7 Z1126 7),(R Z4135 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1827 100),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3647,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1303,(R u7 Z1977 7),Z2729⟩,⟨⟨(R u96 Z775 96),Z3936,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1462,(R (R Z2217 u105 105) u123 123),Z2837⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3210 u122 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,(R Z4039 u45 45),Z1003,Z1003⟩,(R u96 Z1637 96),Z2414⟩,⟨⟨Z472,Z3413,Z472,Z472⟩,⟨Z1170,Z4158,Z1170,Z1170⟩,(R u100 Z1848 100),(R u50 Z2560 50)⟩,⟨⟨(R u6 Z642 6),Z3752,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1362 91),(R Z2033 u36 36),Z2756⟩,⟨⟨(R u65 Z828 65),Z3958,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1500,Z2261,Z2857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2869,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z837 65),Z3963,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1509 96),(R u100 Z2266 100)⟩,⟨⟨(R u71 Z303 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z4045,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1647 1),Z2420⟩,⟨⟨Z487,Z3425,Z487,Z487⟩,⟨Z1190,Z4163,Z1190,Z1190⟩,(R (R Z1874 u5 5) u45 45),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),Z3813,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u91 Z1373 91) u123 123),(R u100 Z2042 100),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2898,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z894 u114 114),Z3981,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1534,Z2341⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3296,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,(R Z4081 u45 45),Z1057,Z1057⟩,(R u50 Z1699 50),Z2450⟩,⟨⟨Z529,Z3505,Z529,Z529⟩,(R u57 Z1235 57),(R u6 Z1915 6),Z2636⟩,⟨⟨(R u7 Z694 7),Z3901,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1410 91),Z2124,Z2794⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u121 Z2943 121),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u91 Z935 91),Z4005,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1573 91),Z2363⟩,⟨⟨(R u65 Z411 65),Z3317,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4122,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1774 100),Z2474⟩,⟨⟨Z567,Z3611,Z567,Z567⟩,Z1280,(R u70 Z1951 70),(R u100 Z2692 100)⟩,⟨⟨(R u71 Z730 71),Z3923,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1439,(R Z2169 u122 122),Z2819⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z984,Z4024,Z984,Z984⟩,(R u96 Z1626 96),Z2390⟩,⟨⟨Z450,Z3375,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4141,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1833 100),(R u57 Z2503 57)⟩,⟨⟨Z613,Z3668,Z613,Z613⟩,(R Z1317 u122 122),(R u71 Z1994 71),Z2738⟩,⟨⟨Z792,Z3941,Z792,Z792⟩,(R Z1477 u125 125),Z2250,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2883 u64 64) u184 184),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u50 Z849 50),Z3969,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1513,Z2272⟩,⟨⟨(R u71 Z311 71),Z3247,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4052,Z1032,Z1032⟩,(R u1 Z1655 1),Z2425⟩,⟨⟨(R u91 Z503 91),Z3445,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1196,Z4167,Z1196,Z1196⟩,Z1883,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R u100 Z2049 100),(R u50 Z2766 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2903,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3987,Z898,Z898⟩,(R Z1558 u32 32),Z2346⟩,⟨⟨(R u1 Z376 1),(R u96 Z3300 96),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4086,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1720 100),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3524,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 Z1251 121),(R u6 Z1923 6),Z2643⟩,⟨⟨(R u7 Z701 7),Z3905,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1414 96),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3096,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,Z4009,Z947,Z947⟩,(R u91 Z1579 91),Z2368⟩,⟨⟨Z425,Z3321,Z425,Z425⟩,⟨Z1105,Z4127,Z1105,Z1105⟩,(R u100 Z1780 100),Z2483⟩,⟨⟨Z575,Z3635,Z575,Z575⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1965 7),Z2707⟩,⟨⟨Z743,Z3929,Z743,Z743⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2824⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3200,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z993,Z4029,Z993,Z993⟩,(R u96 Z1630 96),(R Z2404 u45 45)⟩,⟨⟨Z457,Z3382,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4145,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1837 100),(R u121 Z2529 121)⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,(R Z1321 u122 122),(R u71 Z2002 71),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z804 1),Z3945,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R u100 Z2254 100),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2887,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z860 50),Z3973,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1518 96),Z2317⟩,⟨⟨Z315,(R (R Z3260 u123 123) u125 125),Z315,Z315⟩,⟨Z1039,Z4057,Z1039,Z1039⟩,(R u65 Z1673 65),Z2431⟩,⟨⟨(R u91 Z510 91),Z3471,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u96 Z1204 96),Z1890,Z2621⟩,⟨⟨(R u70 Z673 70),Z3866,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 (R u91 Z1402 91) 96),(R u57 Z2067 57),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z919 u27 27),Z3995,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1564 96),(R Z2354 u45 45)⟩,⟨⟨(R u1 Z383 1),Z3304,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4113,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1744 u114 114),Z2464⟩,⟨⟨Z554,Z3551,Z554,Z554⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1938 70),Z2678⟩,⟨⟨(R u71 Z714 71),Z3911,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1418 96),Z2156,Z2808⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3101 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z972 u148 148),Z4013,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1617 96),Z2374⟩,⟨⟨Z433,Z3327,Z433,Z433⟩,⟨(R u7 Z1120 7),Z4131,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2487⟩,⟨⟨Z579,Z3642,Z579,Z579⟩,Z1296,(R u7 Z1973 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z763 u32 32),Z3933,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1457,Z2201,Z2834⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3207 u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z4034,Z1000,Z1000⟩,(R u96 Z1634 96),Z2411⟩,⟨⟨Z466,Z3388,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4155,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1845 100),(R u50 Z2547 50)⟩,⟨⟨Z633,Z3743,Z633,Z633⟩,(R u91 Z1354 91),Z2011,Z2753⟩,⟨⟨(R Z814 u145 145),Z3951,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1490,(R u100 Z2258 100),Z2854⟩⟩⟩,⟨⟨⟨⟨Z35,Z2892,Z35,Z35⟩,⟨Z873,Z3977,Z873,Z873⟩,(R u96 Z1523 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3292,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z4061,Z1048,Z1048⟩,(R u65 Z1685 65),Z2435⟩,⟨⟨(R u91 Z519 91),Z3491,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u57 Z1223 57),(R Z1901 u69 69),Z2627⟩,⟨⟨(R u70 Z679 70),Z3897,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 (R u91 Z1406 91) 96),(R u57 Z2080 57),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z3999,Z928,Z928⟩,(R u96 Z1569 96),Z2359⟩,⟨⟨(R u65 Z399 65),(R u96 Z3308 96),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4118,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2469⟩,⟨⟨Z560,Z3602,Z560,Z560⟩,Z1271,(R u70 Z1946 70),Z2682⟩,⟨⟨(R u71 Z723 71),Z3919,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R Z2165 u105 105),Z2813⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3158,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4018,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u96 Z1622 96),Z2382⟩,⟨⟨Z442,Z3353,Z442,Z442⟩,⟨(R u7 Z1127 7),(R Z4136 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1828 100),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z607,Z3651,Z607,Z607⟩,Z1306,(R u7 Z1978 7),Z2730⟩,⟨⟨(R u96 Z777 96),Z3937,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1465,(R (R Z2219 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3211,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4040,Z1004,Z1004⟩,(R u96 Z1638 96),Z2415⟩,⟨⟨Z473,Z3415,Z473,Z473⟩,⟨Z1176,Z4159,Z1176,Z1176⟩,(R u100 Z1849 100),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3754,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1365 91),(R Z2034 u36 36),Z2757⟩,⟨⟨(R u65 Z830 65),Z3959,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1502 u32 32),Z2262,Z2858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
