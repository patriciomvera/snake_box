import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2473861 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3080313) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 3449251) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 122060287959238)) (node (node (lf 385055) (lf 3449251) (lf 385055) (lf 385055)) (node (lf 101716168335525) (lf 589831) (lf 101716168335525) (lf 101716168335525)) (lf 35738221944865) (lf 6376054815)) (node (node (lf 1677910035) (lf 3326251) (lf 1677910035) (lf 1677910035)) (node (lf 7449468967) (lf 98967321215016) (lf 7449468967) (lf 7449468967)) (lf 56630151028807) (lf 130857454854310)) (node (node (lf 2214830101) (lf 3490133) (lf 2214830101) (lf 2214830101)) (node (lf 4228325415) (lf 125358687682646) (lf 4228325415) (lf 4228325415)) (lf 14027448523) (lf 132507057823949))) (node (node (node (lf 873787397950718084) (lf 2072795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 1089543) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187765) (lf 52233044189259)) (node (node (lf 401425) (lf 3244303) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 16643981319) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197695665) (lf 193520355475536)) (node (node (lf 18143619768341) (lf 3522871) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 116560312827956) (lf 62126769446959) (lf 62126769446959)) (lf 12101424440460528091144) (lf 1117020816129425576)) (node (node (lf 14832607389) (lf 3490145) (lf 14832607389) (lf 14832607389)) (node (lf 8120639541) (lf 138553766936676) (lf 8120639541) (lf 8120639541)) (lf 7583965261) (lf 62129856897103))) (node (node (node (lf 1237127) (lf 17249050813) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (lf 9298023808194401632412) (lf 8389369947)) (node (node (lf 10134659219) (lf 3490073) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 14227767313) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570650179) (lf 59930162520133)) (node (node (lf 119307817394325) (lf 3522881) (lf 119307817394325) (lf 119307817394325)) (node (lf 7084346957107568115856) (lf 128655343566906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053962173398221003) (lf 15906726059)) (node (node (lf 12819112095) (lf 3539303) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 1744981) (lf 1080995317913796814))) (node (node (node (lf 9887797121271134814212) (lf 141304224686273) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 16912449541) (lf 1384489) (lf 1384489)) (lf 4228341807) (lf 139103053766861)) (node (node (lf 83418980840616371454885892) (lf 3227941) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686309) (lf 16912449553) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 129757741613220)) (node (node (lf 87421711769747) (lf 3539273) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286629) (lf 14630469704) (lf 33538930286629) (lf 33538930286629)) (lf 14832771277) (lf 68727060930605)) (node (node (lf 4362346521) (lf 3408241) (lf 4362346521) (lf 4362346521)) (lf 1531963) (lf 118761551593620) (lf 141303419347177)))) (node (node (node (node (lf 548883) (lf 25233924152) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 999917878962077846)) (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (node (lf 128104984289447) (lf 14362001415) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779502624) (lf 6376087631)) (node (node (lf 5838675991) (lf 3309873) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 116559507521576) (lf 12819243183) (lf 12819243183)) (lf 98530627489893313900199942) (lf 132506789404901)) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (node (lf 3422871575) (lf 136353804124246) (lf 3422871575) (lf 3422871575)) (lf 13893198023) (lf 139104127590605))) (node (node (node (lf 303109) (lf 1794235) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 10200743941) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665325) (lf 12765570287955625001034)) (node (node (lf 1450129) (lf 3522835) (lf 1450129) (lf 1450129)) (node (lf 58827831877675) (lf 10200743953) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545760) (lf 193520221159456)) (node (node (lf 18143619751945) (lf 3506491) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446953) (lf 126455917625396) (lf 62126769446953) (lf 62126769446953)) (lf 1663051) (lf 61030211084387)) (node (node (lf 2214846487) (lf 3309923) (lf 2214846487) (lf 2214846487)) (node (lf 3825541145) (lf 138553901154406) (lf 3825541145) (lf 3825541145)) (lf 114912791199888) (lf 7449960551))) (node (node (node (lf 40134926082057) (lf 141304224522429) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 14630469637) (lf 56628003282983) (lf 56628003282983)) (lf 4362592315) (lf 68725718605901)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 14630469649) (lf 4094009387) (lf 4094009387)) (lf 13624729795) (lf 1603340847750594628)) (node (node (lf 7969714099905612644488) (lf 3227973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959857203) (lf 12885491776) (lf 3959857203) (lf 3959857203)) (lf 7315497035) (lf 68727060930667)) (node (node (lf 14966579355) (lf 3457387) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 51132995510293) (lf 1076488969238724782))) (node (node (node (lf 1286277) (lf 141304157569216) (lf 1286277) (lf 1286277)) (node (lf 26940786663433) (lf 1105937) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405487) (lf 1135028616763703500)) (node (node (lf 99516339626131) (lf 3227943) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 102264782405656) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 61029808136231)) (node (node (lf 120407060603027) (lf 3457357) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363446580124630417428) (lf 16107044936) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906611405) (lf 110016824881924623630434348)) (node (node (lf 106113677893785) (lf 3506545) (lf 106113677893785) (lf 106113677893785)) (lf 11584834534455804051482) (lf 52232641470535) (lf 141303419314353)))) (node (node (node (node (lf 1335429) (lf 141303956054201) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311925) (lf 136903762043033)) (node (node (lf 1695879) (lf 3178765) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 15301640199) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744829) (lf 122610245099727)) (node (node (lf 87421443301523) (lf 3473717) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 126455112319016) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 132506789404841)) (node (node (lf 10537361557) (lf 3359067) (lf 10537361557) (lf 10537361557)) (node (lf 1396149973103820822) (lf 128657491050586) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 16040714439) (lf 8855504637150434525356))) (node (node (node (lf 1351813) (lf 208915598770268) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 12080021509) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021021) (lf 12765570287405265141786)) (node (node (lf 1812111379) (lf 3277077) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783114616866) (lf 12080021521) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 6778806307)) (node (node (lf 10330428900450345598984) (lf 3277117) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 91882494649641645356941328) (lf 138550545711156) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 58829979607107) (lf 59930565173291)) (node (node (lf 4228112411) (lf 3457381) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542169) (lf 136355548954736) (lf 35737953542169) (lf 35737953542169)) (lf 5704933443) (lf 7449927759))) (node (node (node (lf 684626317392527492) (lf 901214) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6912598055) (lf 15435874309) (lf 6912598055) (lf 6912598055)) (lf 4362592303) (lf 6241820701)) (node (node (lf 46731190509587) (lf 3178785) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315267629) (lf 15435874321) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 1603340847750348836)) (node (node (lf 7969822190145161560200) (lf 3211591) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 417827) (lf 125357211287616) (lf 417827) (lf 417827)) (lf 6241755205) (lf 59930565189709)) (node (node (lf 8191210140627843104918) (lf 3309933) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184553) (lf 12544200348022960848916) (lf 62129856716849))) (node (node (node (lf 1679533) (lf 3195139) (lf 1679533) (lf 1679533)) (node (lf 31338833158153) (lf 11274616839) (lf 31338833158153) (lf 31338833158153)) (lf 105565935485086) (lf 1135028616360984732)) (node (node (lf 117108525703317) (lf 3457321) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 117657945423896) (lf 3288719403) (lf 3288719403)) (lf 1026932878448541828) (lf 1612345298024710182)) (node (node (lf 837756402579759250) (lf 3162451) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 119860995244116) (lf 103916265447573) (lf 103916265447573)) (lf 6376005711) (lf 132507057873101)) (node (node (lf 864779649611399312) (lf 3424627) (lf 864779649611399312) (lf 864779649611399312)) (lf 12819341499) (lf 1540282755446358086) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597575) (lf 140754200232120) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 3539325) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810909) (lf 1117012018962530456)) (node (node (lf 927837191354318982) (lf 3293453) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 15704342535) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 6376104017)) (node (node (lf 711652314142883974) (lf 3408183) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8781505959783715651750) (lf 138549740404776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 136904835899561)) (node (node (lf 12684894365) (lf 3375457) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (lf 62127843434569) (lf 1957999))) (node (node (node (lf 188423) (lf 1711436585126035516) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 12885426181) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472877) (lf 999920078253801626)) (node (node (lf 5570224147) (lf 3375385) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 12885426193) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 7181459523)) (node (node (lf 101715094462613) (lf 3408193) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751766697) (lf 117660227125306) (lf 106114751766697) (lf 106114751766697)) (lf 120410282221763) (lf 13355938164705535475754)) (node (node (lf 6375858207) (lf 3408231) (lf 6375858207) (lf 6375858207)) (lf 66524279119897) (lf 5839151123) (lf 132507192058063))) (node (node (node (lf 630801) (lf 7382745150) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 16107044869) (lf 127005338427555) (lf 127005338427555)) (lf 4362592287) (lf 68725718556701)) (node (node (lf 46732801155093) (lf 3424547) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 16107044881) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 130307497435301)) (node (node (lf 50031738707987) (lf 3408201) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 136352327729216) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 68727060930661)) (node (node (lf 4362346527) (lf 3285391) (lf 4362346527) (lf 4362346527)) (lf 1116998273120764072) (lf 119311307415701) (lf 13577312605488510795824))) (node (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (node (lf 10920724715757726105608) (lf 12482723847) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356260897) (lf 778331)) (node (node (lf 7822122132367603810436) (lf 3195179) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 128653061865496) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 131407277777063)) (node (node (lf 2214830107) (lf 3375445) (lf 2214830107) (lf 2214830107)) (node (lf 103366442524820) (lf 131955623329876) (lf 103366442524820) (lf 103366442524820)) (lf 7449731147) (lf 130307900350637)) (node (node (lf 3422855203) (lf 3252619) (lf 3422855203) (lf 3422855203)) (lf 1548349) (lf 12617996332616565440534) (lf 811059))))) (node (node (node (node (node (lf 286727) (lf 25233924152) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 3473785) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 999917878962077846)) (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 1105992) (lf 92919941079177) (lf 92919941079177)) (lf 96716463925156082222497824) (lf 778319)) (node (node (lf 47830433718291) (lf 3178801) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 102265856147496) (lf 7449600047) (lf 7449600047)) (lf 56630687899719) (lf 1071984270166769830)) (node (node (lf 4093911069) (lf 3539285) (lf 4093911069) (lf 4093911069)) (node (lf 4228325399) (lf 126458199326806) (lf 4228325399) (lf 4228325399)) (lf 14027448519) (lf 132507057823917))) (node (node (node (lf 1089541) (lf 2072763) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 1187845) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557187757) (lf 52233044189211)) (node (node (lf 663569) (lf 3260687) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 16644104312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197630113) (lf 193520355475488)) (node (node (lf 13745439023113) (lf 3359035) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416605737) (lf 117659824472116) (lf 35737416605737) (lf 35737416605737)) (lf 1477220814650114056) (lf 1117024664621465768)) (node (node (lf 8117414157133615939732) (lf 3514795) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362543145) (lf 128658296356966) (lf 4362543145) (lf 4362543145)) (lf 7583965257) (lf 62129856897071))) (node (node (node (lf 1368199) (lf 16980484285) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 14228168788) (lf 2751782947) (lf 2751782947)) (lf 9298010295745849426076) (lf 6241869853)) (node (node (lf 10403094675) (lf 3522841) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 14228267092) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 59930162520101)) (node (node (lf 119309428007061) (lf 3547567) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855234388183685070992) (lf 131953878499386) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 3359083) (lf 14966595743) (lf 14966595743)) (lf 106115288703145) (lf 51132995625029) (lf 1080995317913796782))) (node (node (node (lf 1286289) (lf 141303956250817) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 16912523388) (lf 26940786663461) (lf 26940786663461)) (lf 4228341791) (lf 139103053766813)) (node (node (lf 86321931657363) (lf 3309861) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 16912621692) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 1062977070777794724)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661720085) (lf 15301640264) (lf 33538661720085) (lf 33538661720085)) (lf 15906513101) (lf 68726792429645)) (node (node (lf 87045020344130017658339344) (lf 3441009) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638710399019) (lf 120960574849172) (lf 132507057856689)))) (node (node (node (node (lf 548899) (lf 25233924152) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 3219847) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860061) (lf 122060220711062)) (node (node (lf 1695889) (lf 3178761) (lf 1695889) (lf 1695889)) (node (lf 101716168335497) (lf 14362402902) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238511067168) (lf 6376087583)) (node (node (lf 5838659603) (lf 3375413) (lf 5838659603) (lf 5838659603)) (node (lf 16040468655) (lf 117659019165736) (lf 16040468655) (lf 16040468655)) (lf 98531217785703672605851654) (lf 136904835916005)) (node (node (lf 6241624093) (lf 3473751) (lf 6241624093) (lf 6241624093)) (node (lf 4228177943) (lf 138552827412566) (lf 4228177943) (lf 4228177943)) (lf 14966972619) (lf 139104127590573))) (node (node (node (lf 565253) (lf 138554170359994) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 10201636888) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665309) (lf 12765570287955625000986)) (node (node (lf 1712273) (lf 3178773) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 10201735192) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595480224) (lf 6913040483)) (node (node (lf 31338296188949) (lf 3522875) (lf 31338296188949) (lf 31338296188949)) (node (lf 91880723694654925561987088) (lf 128654940913716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 50032947060803) (lf 61030211084363)) (node (node (lf 4228128799) (lf 3375461) (lf 4228128799) (lf 4228128799)) (node (lf 8120639529) (lf 131957099724906) (lf 8120639529) (lf 8120639529)) (lf 131955422773392) (lf 61030076833839))) (node (node (node (lf 79790579942186610048679940) (lf 139104127525053) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912548903) (lf 14630821978) (lf 6912548903) (lf 6912548903)) (lf 35738356244527) (lf 68725718605853)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 14630920282) (lf 7315234859) (lf 7315234859)) (lf 111063963566275) (lf 1603340847750594596)) (node (node (lf 7969822190145161576596) (lf 3293509) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187619) (lf 116561118134336) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 62129722712141)) (node (node (lf 12819095703) (lf 3539307) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 1531274456545771588) (lf 1974385))) (node (node (node (lf 1679493) (lf 141303889133760) (lf 1679493) (lf 1679493)) (node (lf 31338833174537) (lf 1187975) (lf 31338833174537) (lf 31338833174537)) (lf 106115691405471) (lf 995415378645057692)) (node (node (lf 117108525670547) (lf 3375401) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 105563317338136) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 1612349146651181126)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 16643981384) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8707854109071898132676) (lf 110016824881924623227781164)) (node (node (lf 725166411895472272) (lf 3539313) (lf 725166411895472272) (lf 725166411895472272)) (lf 11584834534455803985946) (lf 52232641470487) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597573) (lf 136904835801273) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311917) (lf 136903762026649)) (node (node (lf 1433759) (lf 3195149) (lf 1433759) (lf 1433759)) (node (lf 101716168319113) (lf 15301927012) (lf 101716168319113) (lf 101716168319113)) (lf 106115691389105) (lf 122610245099679)) (node (node (lf 118207768879251) (lf 3506485) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 128654135607336) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 136904835915945)) (node (node (lf 12684861595) (lf 3391835) (lf 12684861595) (lf 12684861595)) (node (lf 1396146674166186006) (lf 131956025983066) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 16040845519) (lf 9298240007368015970476))) (node (node (node (lf 1613957) (lf 208915598770236) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 12080685108) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138605) (lf 14967087323)) (node (node (lf 3422724115) (lf 3162391) (lf 3422724115) (lf 3422724115)) (node (lf 10994736881380318609451) (lf 12080783412) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 4765294659) (lf 7181492323)) (node (node (lf 10330428900450345582600) (lf 3309885) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751783081) (lf 105565599039546) (lf 106114751783081) (lf 106114751783081)) (lf 12175256455500821782594) (lf 61030076801099)) (node (node (lf 6375596059) (lf 3506533) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023605) (lf 138554572243056) (lf 66524816023605) (lf 66524816023605)) (lf 5704933395) (lf 7449927727))) (node (node (node (lf 756683911430455428) (lf 901182) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88859811084653856798556166) (lf 15436128358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4362592287) (lf 8389369933)) (node (node (lf 46732801122323) (lf 3211553) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 15436226662) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 130307766132933)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (node (lf 417811) (lf 126456722931776) (lf 417811) (lf 417811)) (lf 7315497029) (lf 59930565189677)) (node (node (lf 1318945) (lf 3342701) (lf 1318945) (lf 1318945)) (lf 136902151184537) (lf 1531274456545656852) (lf 1657386792662171728))) (node (node (node (lf 918828892453732484) (lf 3219847) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89462576903014139050622984) (lf 11275395112) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015844126878) (lf 1826911)) (node (node (lf 117110136316053) (lf 3506473) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 119856968712216) (lf 3288719399) (lf 3288719399)) (lf 1026937276495052932) (lf 1612349146650951718)) (node (node (lf 981871590655615122) (lf 3227987) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973625493) (lf 125358553464916) (lf 101716973625493) (lf 101716973625493)) (lf 7449747535) (lf 132507057873069)) (node (node (lf 1335331) (lf 3473779) (lf 1335331) (lf 1335331)) (lf 12819325099) (lf 1540282755446358038) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335443) (lf 136904768684216) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (lf 95507501207548606221221916) (lf 136354006220952)) (node (node (lf 1187857) (lf 3326221) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 15704580202) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171377) (lf 6376103969)) (node (node (lf 963857191877664902) (lf 3424567) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 136905372803241)) (node (node (lf 14832378013) (lf 3408225) (lf 14832378013) (lf 14832378013)) (node (lf 4362543157) (lf 128658162139236) (lf 4362543157) (lf 4362543157)) (lf 7583965263) (lf 62129856929895))) (node (node (node (lf 319495) (lf 1711436585126035516) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 12885991488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472861) (lf 1810525)) (node (node (lf 3422773267) (lf 3408153) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 12886089792) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 7181459491)) (node (node (lf 119307280507017) (lf 3440961) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030833321) (lf 119859250413626) (lf 132503030833321) (lf 132503030833321)) (lf 120410416439491) (lf 13355929156955920744490)) (node (node (lf 86441664369572614550798358) (lf 3424615) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35737953443865) (lf 6107586627) (lf 132507192058031))) (node (node (node (lf 368669) (lf 7382745150) (lf 368669) (lf 368669)) (node (lf 783718705347707014) (lf 16107217008) (lf 783718705347707014) (lf 783718705347707014)) (lf 4228341807) (lf 121510733455565)) (node (node (lf 46732801187861) (lf 3457315) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 16107315312) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 129757943210180)) (node (node (lf 10404224882845128286226) (lf 3424585) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 138551351017536) (lf 33538661834789) (lf 33538661834789)) (lf 13758980293) (lf 62129722662989)) (node (node (lf 35736342732825) (lf 3309935) (lf 35736342732825) (lf 35736342732825)) (lf 1116998273120764056) (lf 121510330671253) (lf 1657386792661942320))) (node (node (node (lf 253959) (lf 3326211) (lf 253959) (lf 253959)) (node (lf 10920724719606218145800) (lf 12483354682) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738356228145) (lf 6376087583)) (node (node (lf 7822230220957683957892) (lf 3244331) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 131951596797976) (lf 4228243499) (lf 4228243499)) (lf 47833655337027) (lf 128108608413863)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 101167217803412) (lf 136353669906516) (lf 101167217803412) (lf 101167217803412)) (lf 6375989319) (lf 139104127639757)) (node (node (lf 6644080675) (lf 3375481) (lf 6644080675) (lf 6644080675)) (lf 35738222026805) (lf 122610110881991) (lf 679987))))) (node (node (node (node (node (lf 548871) (lf 25233924152) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 3506553) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 122060287959190)) (node (node (lf 9961593105864873607174) (lf 3514795) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 14227767303) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568176) (lf 778271)) (node (node (lf 2080579607) (lf 3211569) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 105564391079976) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 127558852591782)) (node (node (lf 6241394717) (lf 3359063) (lf 6241394717) (lf 6241394717)) (node (lf 4228276263) (lf 128657222615126) (lf 4228276263) (lf 4228276263)) (lf 14966989007) (lf 139104396091597))) (node (node (node (lf 73733) (lf 1925339) (lf 73733) (lf 73733)) (node (lf 88255274414894044227608580) (lf 1089553) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 106115557187741) (lf 51133398278171)) (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 16912449543) (lf 1400875) (lf 1400875)) (lf 7121298999747529801888) (lf 1585318752055590944)) (node (node (lf 18143619768329) (lf 3391803) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695672361) (lf 119858847760436) (lf 62125695672361) (lf 62125695672361)) (lf 1477224663142154248) (lf 1117024664621449384)) (node (node (lf 1302559) (lf 3539297) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 131956831289446) (lf 4362543129) (lf 4362543129)) (lf 101553901283135817486237712) (lf 7584211023))) (node (node (node (lf 1630343) (lf 141304224653533) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 14362001413) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808193998979228) (lf 68725718605909)) (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 14362001425) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 55531981545509)) (node (node (lf 119307817394313) (lf 3178821) (lf 119307817394313) (lf 119307817394313)) (node (lf 8855301943827497320592) (lf 136351925076026) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436448843) (lf 1941613)) (node (node (lf 10671579287) (lf 3391851) (lf 10671579287) (lf 10671579287)) (lf 106115288703129) (lf 51132995624981) (lf 1080995317913600174))) (node (node (node (lf 1417361) (lf 141304157634800) (lf 1417361) (lf 1417361)) (node (lf 31338833174565) (lf 139271) (lf 31338833174565) (lf 31338833174565)) (lf 516143) (lf 139103053717709)) (node (node (lf 99516071190675) (lf 3162407) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 92369177608216) (lf 15906250925) (lf 15906250925)) (lf 97926681115943859833552900) (lf 1892455)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782372) (lf 15435874376) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738501) (lf 68726792429613)) (node (node (lf 106113677910173) (lf 3457393) (lf 106113677910173) (lf 106113677910173)) (lf 34638710399003) (lf 990910679573102740) (lf 141303419347153)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956185305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 136903762043093)) (node (node (lf 1302663) (lf 3211529) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 14630469639) (lf 128105521160359) (lf 128105521160359)) (lf 11806208974138999439392) (lf 6376054863)) (node (node (lf 5838725143) (lf 3391797) (lf 5838725143) (lf 5838725143)) (node (lf 11745452199) (lf 119858042454056) (lf 11745452199) (lf 11745452199)) (lf 98531217821735768159698950) (lf 128108608659625)) (node (node (lf 85837127663781805736280084) (lf 3490135) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666500304918) (lf 125358956118106) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 16040714443) (lf 9298240007368016167116))) (node (node (node (lf 1122437) (lf 2072701) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 11274616837) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021045) (lf 12765570287955624935450)) (node (node (lf 1204243) (lf 3195157) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 11274616849) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 7181475939)) (node (node (lf 10330428900450345598996) (lf 3178813) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 91882494582086001678942224) (lf 131953475846196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829979623499) (lf 61030211084331)) (node (node (lf 6375612447) (lf 3391845) (lf 6375612447) (lf 6375612447)) (node (lf 8120639513) (lf 136355146301546) (lf 8120639513) (lf 8120639513)) (lf 5839167571) (lf 7449960527))) (node (node (node (lf 79791760533807327459983364) (lf 1153060608667254972) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003266595) (lf 15301640197) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244511) (lf 6241820749)) (node (node (lf 46730922074131) (lf 3391773) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 15301640209) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 1603336999258325028)) (node (node (lf 7969822186296669536392) (lf 3342661) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187603) (lf 117660629778496) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 62129722712109)) (node (node (lf 14966579351) (lf 3178861) (lf 14966579351) (lf 14966579351)) (lf 136901614280857) (lf 1531274456545771540) (lf 62129856946257))) (node (node (node (lf 1417373) (lf 3162371) (lf 1417373) (lf 1417373)) (node (lf 31339370061861) (lf 10200743943) (lf 31339370061861) (lf 31339370061861)) (lf 105565935583406) (lf 1135028616763703452)) (node (node (lf 117110136283283) (lf 3408169) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 10201137176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 1612349146651181094)) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 16912449608) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1695823) (lf 132507057873125)) (node (node (lf 864779649745649808) (lf 3359091) (lf 864779649745649808) (lf 864779649745649808)) (lf 11584825526706189451290) (lf 47834326425623) (lf 9445818464107210014896)))) (node (node (node (node (lf 1204359) (lf 140754200363224) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 3473789) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311901) (lf 136354006221012)) (node (node (lf 1695903) (lf 3244301) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 15435874311) (lf 128105521160357) (lf 128105521160357)) (lf 106115691389089) (lf 122610177917086)) (node (node (lf 118208171548823) (lf 3522869) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 131952670539816) (lf 16040452263) (lf 16040452263)) (lf 963883583311200390) (lf 136905372803301)) (node (node (lf 14832345243) (lf 3440987) (lf 14832345243) (lf 14832345243)) (node (lf 1396149973103722518) (lf 136354072559706) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1712209) (lf 9298226494919463764140))) (node (node (node (lf 1105927) (lf 208915598639164) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 12482723845) (lf 125906229469349) (lf 125906229469349)) (lf 106115557138589) (lf 14832853147)) (node (node (lf 5570207763) (lf 3211543) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 12482723857) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 6913024067)) (node (node (lf 88520954929301) (lf 3350935) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 12482838586) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 61030076801067)) (node (node (lf 4228112407) (lf 3539301) (lf 4228112407) (lf 4228112407)) (node (lf 31339638497305) (lf 138555109113976) (lf 31339638497305) (lf 31339638497305)) (lf 6107619411) (lf 110620845065368920025317422))) (node (node (node (lf 237585) (lf 770110) (lf 237585) (lf 237585)) (node (lf 127004935774371) (lf 15704342533) (lf 127004935774371) (lf 127004935774371)) (lf 532543) (lf 8389369885)) (node (node (lf 29139004497941) (lf 3277089) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 15704342545) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 130307766132901)) (node (node (lf 50031738724379) (lf 3342663) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 128655746220096) (lf 3959840803) (lf 3959840803)) (lf 7315628109) (lf 68726792478797)) (node (node (lf 35736342749209) (lf 3162479) (lf 35736342749209) (lf 35736342749209)) (lf 136901614182553) (lf 121510599237829) (lf 1657386792662171696))) (node (node (node (lf 253969) (lf 3227907) (lf 253969) (lf 253969)) (node (lf 10920724719606218145828) (lf 12080021511) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1581121) (lf 6376087639)) (node (node (lf 117110136348821) (lf 3522857) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 125354526933016) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 13208364209366475784230)) (node (node (lf 981886983952629915) (lf 3277139) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996881045) (lf 126458065109076) (lf 103915996881045) (lf 103915996881045)) (lf 5302214727) (lf 139104127639781)) (node (node (lf 2617548835) (lf 3506547) (lf 2617548835) (lf 2617548835)) (lf 12819325083) (lf 1540278906820018198) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597587) (lf 1153058409375531192) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 57349) (lf 55528894341157) (lf 55528894341157)) (lf 95509714830349899919622172) (lf 136354006204568)) (node (node (lf 139273) (lf 3162383) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 16107044871) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728433) (lf 6376005665)) (node (node (lf 963857191810515078) (lf 3473719) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737416622121) (lf 105565196386356) (lf 35737416622121) (lf 35737416622121)) (lf 44535120453641) (lf 1117024664621465828)) (node (node (lf 12684861589) (lf 3440993) (lf 12684861589) (lf 12684861589)) (node (lf 3825639465) (lf 131956697071716) (lf 3825639465) (lf 3825639465)) (lf 5436448841) (lf 7584211051))) (node (node (node (lf 581639) (lf 17249050861) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 589829) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971885) (lf 6241869909)) (node (node (lf 5570256915) (lf 3424537) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064430763) (lf 589841) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570617411) (lf 106993846205060452603936802)) (node (node (lf 119309428007063) (lf 3473729) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607917) (lf 125356808634426) (lf 132504104607917) (lf 132504104607917)) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 10805829787) (lf 3457383) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 6107586579) (lf 131407411994831))) (node (node (node (lf 630813) (lf 141304224751857) (lf 630813) (lf 630813)) (node (lf 1035923583082487942) (lf 16643981317) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 4228341791) (lf 139103053766869)) (node (node (lf 83417800140907063963435012) (lf 3178789) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 16643981329) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 129757943210148)) (node (node (lf 10404368998033204142098) (lf 3457353) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834773) (lf 14227767368) (lf 33538661834773) (lf 33538661834773)) (lf 15906480331) (lf 62129722662957)) (node (node (lf 2214830105) (lf 3342703) (lf 2214830105) (lf 2214830105)) (lf 1116994424494424216) (lf 120960776315076) (lf 1657386792527724592))) (node (node (node (lf 385031) (lf 3350935) (lf 385031) (lf 385031)) (node (lf 10920724719606218129416) (lf 12885426183) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 35738356228129) (lf 6376054863)) (node (node (lf 7822230220957885309060) (lf 3260715) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468971) (lf 136349643374616) (lf 7449468971) (lf 7449468971)) (lf 56629748359235) (lf 131407143297191)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (node (lf 103366241058964) (lf 138552693194836) (lf 103366241058964) (lf 103366241058964)) (lf 7449731143) (lf 139104127639725)) (node (node (lf 2886000675) (lf 3408249) (lf 2886000675) (lf 2886000675)) (lf 35738222026797) (lf 119311441649815) (lf 203416228479026))))) (node (node (node (node (node (lf 286739) (lf 25233924152) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 3539321) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 118761685827734)) (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 101716705222823) (lf 14228185172) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779568160) (lf 6376087639)) (node (node (lf 47830836387863) (lf 3244337) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 11274879016) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 130857387475110)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (node (lf 4228276247) (lf 131955757547606) (lf 4228276247) (lf 4228276247)) (lf 16040730831) (lf 139104396091565))) (node (node (node (lf 172037) (lf 1925307) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 1187973) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472891) (lf 50033349713947)) (node (node (lf 1319057) (lf 3326223) (lf 1319057) (lf 1319057)) (node (lf 32438613270563) (lf 16912539772) (lf 32438613270563) (lf 32438613270563)) (lf 9445602264933595545776) (lf 193520355377184)) (node (node (lf 31338296188951) (lf 3440955) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446957) (lf 125356405981236) (lf 62126769446957) (lf 62126769446957)) (lf 1477224663142137864) (lf 1925227)) (node (node (lf 2214846491) (lf 3195235) (lf 2214846491) (lf 2214846491)) (node (lf 8120705081) (lf 136354877866086) (lf 8120705081) (lf 8120705081)) (lf 132505178595533) (lf 7584210991))) (node (node (node (lf 1122313) (lf 141304224653501) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 14362386518) (lf 3154452519) (lf 3154452519)) (lf 1564735) (lf 51133398294557)) (node (node (lf 84672462880915) (lf 3195163) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 14362484822) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 59930162274341)) (node (node (lf 6789122479188201341064) (lf 3195205) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 434227) (lf 138550948364346) (lf 434227) (lf 434227)) (lf 5167996997) (lf 62129722712165)) (node (node (lf 12819095707) (lf 3441003) (lf 12819095707) (lf 12819095707)) (lf 136902151184565) (lf 46734814781461) (lf 1080995317645164718))) (node (node (node (lf 1679505) (lf 141304157634752) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 1187847) (lf 22542605918217) (lf 22542605918217)) (lf 516127) (lf 139103053717661)) (node (node (lf 117108257235091) (lf 3211559) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 98966247473176) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 61029808365607)) (node (node (lf 102814874558611) (lf 3342667) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782356) (lf 15704342600) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 106113677910169) (lf 3482023) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455804051498) (lf 1761367) (lf 141303419347121)))) (node (node (node (node (lf 1204357) (lf 141303956185273) (lf 1204357) (lf 1204357)) (node (lf 24741763391523) (lf 3391869) (lf 24741763391523) (lf 24741763391523)) (lf 35738221977629) (lf 119311441764505)) (node (node (lf 1433735) (lf 3227913) (lf 1433735) (lf 1433735)) (node (lf 101716705222821) (lf 14630838362) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421881) (lf 6376054815)) (node (node (lf 84023517438318590189256710) (lf 3424565) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 125355600674856) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 136905372803303)) (node (node (lf 10805813403) (lf 3539287) (lf 10805813403) (lf 10805813403)) (node (lf 1396149973103820838) (lf 126458467762266) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 14966972615) (lf 9298240007368016167084))) (node (node (node (lf 1220741) (lf 68726792364093) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 11275378728) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021037) (lf 12765561280206010400794)) (node (node (lf 1543675923) (lf 3227925) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 11275477032) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 6778806339)) (node (node (lf 10330428896601853558792) (lf 3244349) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 91882494649641645491191824) (lf 136351522422836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829979639883) (lf 59930565173323)) (node (node (lf 2080595991) (lf 3424613) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542185) (lf 138554169589866) (lf 35737953542185) (lf 35737953542185)) (lf 6107603027) (lf 7449960495))) (node (node (node (lf 79791760605864921497911300) (lf 7449862207) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912532515) (lf 15301910628) (lf 6912532515) (lf 6912532515)) (lf 4362592315) (lf 8389369941)) (node (node (lf 29139004465171) (lf 3522847) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094042157) (lf 15302008932) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576584) (lf 3162439) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 483379) (lf 119859653066816) (lf 483379) (lf 483379)) (lf 7315529805) (lf 68726792478821)) (node (node (lf 14966841503) (lf 3195245) (lf 14966841503) (lf 14966841503)) (lf 106115288604825) (lf 1531270608053633044) (lf 62129856946225))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (node (lf 26940786647049) (lf 10201653272) (lf 26940786647049) (lf 26940786647049)) (lf 105565935583390) (lf 1135028616763637916)) (node (node (lf 99516339658901) (lf 3424553) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (lf 954875284410613892) (lf 13208364209366475784230)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447589) (lf 117661971955796) (lf 103916265447589) (lf 103916265447589)) (lf 5436465223) (lf 139104396091627)) (node (node (lf 864779649745617040) (lf 3391859) (lf 864779649745617040) (lf 864779649745617040)) (lf 11584834533905444192282) (lf 52232641372183) (lf 8892402629997261095088)))) (node (node (node (node (lf 1335431) (lf 140754200363192) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 3506557) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810925) (lf 119311374647448)) (node (node (lf 1695919) (lf 3260685) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 15436144742) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744825) (lf 122609909481630)) (node (node (lf 118208171532435) (lf 3359031) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 136350717116456) (lf 16040583343) (lf 16040583343)) (lf 1035941177349128326) (lf 132506789388457)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (node (lf 1396149972701069334) (lf 138553095848026) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 5436465225) (lf 9298240007367613317292))) (node (node (node (lf 73735) (lf 1711436585126035516) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 12483338298) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472885) (lf 14967070923)) (node (node (lf 1812127763) (lf 3227927) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 12483436602) (lf 129204227498147) (lf 129204227498147)) (lf 5570601027) (lf 6913024035)) (node (node (lf 84122774184073) (lf 3375425) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607919) (lf 116560715481146) (lf 132504104607919) (lf 132504104607919)) (lf 12175328519692063694914) (lf 13355938164705535475786)) (node (node (lf 6375596055) (lf 3359079) (lf 6375596055) (lf 6375596055)) (lf 66524279119913) (lf 5839151171) (lf 132507192090855))) (node (node (node (lf 368657) (lf 7382745150) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 15704563818) (lf 127005338443943) (lf 127005338443943)) (lf 4362592303) (lf 68725718556749)) (node (node (lf 46731190542357) (lf 3359011) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 15704662122) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 3375433) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840787) (lf 131954281152576) (lf 3959840787) (lf 3959840787)) (lf 100344827939109294114947140) (lf 68726792478765)) (node (node (lf 2214846489) (lf 3211631) (lf 2214846489) (lf 2214846489)) (lf 864792845361676440) (lf 121510599237781) (lf 13577312605488510795824))) (node (node (node (lf 385041) (lf 3260675) (lf 385041) (lf 385041)) (node (lf 10920688686960707141640) (lf 12080701492) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 35738356260913) (lf 6376087631)) (node (node (lf 6641530511650192507012) (lf 3162411) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 126454038577176) (lf 7449485359) (lf 7449485359)) (lf 1026937276964839556) (lf 131407277777095)) (node (node (lf 1286173) (lf 3342675) (lf 1286173) (lf 1286173)) (node (lf 103366442524836) (lf 128657088397396) (lf 103366442524836) (lf 103366442524836)) (lf 6375989323) (lf 130307900350669)) (node (node (lf 2885984291) (lf 3539315) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 1540282755446259734) (lf 811091)))) (node (node (node (node (lf 1597603) (lf 2072811) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1105925) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95509714816837451367415836) (lf 1794139)) (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 16107233392) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728417) (lf 6241787937)) (node (node (lf 1253401) (lf 3506487) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 12080185396) (lf 62125695688745) (lf 62125695688745)) (lf 1477224663142154308) (lf 1080992019110461608)) (node (node (lf 14832345237) (lf 3473761) (lf 14832345237) (lf 14832345237)) (node (lf 3825639449) (lf 136354743648356) (lf 3825639449) (lf 3825639449)) (lf 62127843418185) (lf 7584211047))) (node (node (node (lf 1122439) (lf 17249050845) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 1089608) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971869) (lf 6241869901)) (node (node (lf 82814444134824463330082835) (lf 3473689) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944578930204834) (lf 1187912) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644359235) (lf 1876069)) (node (node (lf 88520954912905) (lf 3506497) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607913) (lf 126456320278586) (lf 132504104607913) (lf 132504104607913)) (lf 1053955576194228418) (lf 16040960235)) (node (node (lf 10805829783) (lf 3506535) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 102157552558725185994768402) (lf 131407411994799))) (node (node (node (lf 630829) (lf 141304224751809) (lf 630829) (lf 630829)) (node (lf 1035923583015338118) (lf 16644087928) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 516155) (lf 121510733455517)) (node (node (lf 83418980732527781374738436) (lf 3195173) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218155) (lf 16644186232) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 127558718357668)) (node (node (lf 10404369013426501148690) (lf 3490121) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 29140480991253) (lf 14362001480) (lf 29140480991253) (lf 29140480991253)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 4362346525) (lf 3375473) (lf 4362346525) (lf 4362346525)) (lf 1116998273120665752) (lf 120960776315028) (lf 141303419363565))) (node (node (node (lf 647175) (lf 3416479) (lf 647175) (lf 647175)) (node (lf 97318121824421) (lf 12886007872) (lf 97318121824421) (lf 97318121824421)) (lf 35738356162593) (lf 778327)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 138548666662936) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 130857454854342)) (node (node (lf 6241361947) (lf 3473749) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 119861129461846) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 139104396091621)) (node (node (lf 3422871587) (lf 3424633) (lf 3422871587) (lf 3422871587)) (lf 35738222026781) (lf 122609976533143) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2473861 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3604520802b004e00940f08d87826622ec43f897b1b0b174c6c1c64f0c7a29844108a489b03306c6bfc6731af7115442a4d75898a145a6b8ca4501fe00ac01380251ae235ec3068a41147a115451c885f10c629846ba8a589af735c42238a4501fe00ac0148027004a35ec51c885f10c6298452c8d7d1482193c2e9897b12fa260443f8881110a22ec4768a13122604cc41a883103a60fe43ac8a4d1afe206c2528719063609f45164d7f8052009c1e38a31070e0da26bec86314b2217c530802b004a306c303867309f228f42d1852112b622044ce86a10c82292422f8829146935ee22a8d71948a03fc0158027004a35c451c885f10c6298452c8d790c1a290451e8d758c9e168c2e9897b10fe25644cd85211aea1a826bcc02b004e009451e85a3198e290432785d312f621fc4ac899b0a421a8427c86730c1135de1a383689ae3291407f802b004e00946b8860d148228f40f08133117622f445f887f1102220c4bd899d12ba174c3278a6110ba29642d186a70a4235d63398d7389f2182a6b8ca4501fe35c45208a3d0056009c01281e1026622ec45e887f110225ec4ce85d30c9e298442e8a590c0a168c33986a69ae3291407f8cc69adf353c6b04d6d8f0201ca47ac88711e935ae3b687ee9ad31ec44284d67940223ba6b2cd5f1069358e64b8c269ac300ac0148c669a431e146904d5f9786243a69fc64f1a7e33ba6aecbc312f9356e3cf8d598d561baa6abc5031aab1aac3784d5399de29026a8c6ab0f3e1bb26a7cd2311d935363d988529a97148451e4d498cf2351e3cf88509a8b0c4c04c4d4392fa1aa46a0c881133934fe4c08835110a285a69ec70f102934ee34487ad10b534e669589389a6f1a0c3538d358ae62142699ca2d0a4e1c6c6934d31925a1072697c3c7103134b64608885140a2012695ca1112193176014802718b934a601580251a1e149c693c5a314b1313e0148027189e2062692c9591a4728444d64d218f0e01ca68fcbd511d534760998d1b940a34664d188c09a2f1ea437a4d15922e286c49b4d13910227fa462ca09118934464ff8a011275343e387871b14a2092c5164d0d90aa15fc4294d0b810a057444f8d099416231a683c029004a092c13e8a5106521c3c52c4d05810a227c43988c70cf20572681c4471a0319fc42a4cff888e215267ec7a510a133ee19f84ac99f309cc5164cf78d0e215267ac7a710a533be015802719dd33ce5018bfd0dd933c6276807299df16b42e74ced880220d2675c91104f233a644188f099cf1ff44858a1b13d9339627385dc8f171e2c0394ce38e2633861e8881699bf193c2e94cdd8f62336e341885099b3231c50588b499af19cc4284cd593fa334e5088a0e99a321fc5078834999f183440d4ccd8c1a206261ec02b004e30f2665c60d19931c2c40d4cc79962306a662c3c7102d330e0148027068e0da41c78cc197aa242a65fc5d30d36215265ec9ad0dda32ee43f89b8997319e442a4cb78ce6181265acc3b04f1318e63188f099671a4c3054cb18ce62152630cc61122d32be19f84ae995b1e643804915910e2452655c3d119530cfc1504ca792f621fc652c9fd1009328e21c80729943201c4fe8c9f942224341b44c9d910a260264dc85f1031326627c8606992f173c64ac9b113ce25fa649c369192326044d18912991f2564646ca1112f5322e1e5881a99130da43668c8797ea2442642c6b319071ea43754c818f3e214a639c6ab18e531fe2918c7d89f21c1263dc759149931e62d1852698ef1bac63acc2913f531ce01580290d9a31c6603880698df27fc636ca0113c531ae320883498d314043754c678d561b32632c95d18c7279c5014c619112317e4fd880491d327e44744c5d989e205a62dc3e7124722244914c598be215f44284c5786923156014802706d130ee61d88f098a7148c628cc4911e5313e1e3836914613136385881498971e944294c49910a257a623c79910a531161e38c4390c6205a4a9c9f912a5310635987fc987f140c2914c3d8b5e173a61dc8831873280c4034c37900e3016602890c986700ac0128c32986b10dc2574c338a4615bc2934c31919623f64ec88fc985f0d242038364985b0d1c1ce824b06d21bc4615c90b1853286c4db4c2789ba1b32612c6ab0d95308e3af876100c1308627685d906fa10d460fc43300e530762d787fc983718343024c1992c628244a24c178dbe1b742b3878300e5305636f86dd0ace13ba606c5911819304e35687470e71304612a87130e09303e3dc80989387286c4e14c0d862e0262605c9b71813286c4754c07935a301650889fc980704340858bfa98030e3c3768bff923a2ff64f389bc97f7093c1288bcb979600325fcc0c90b992fde064836897eb220c4d84bf382120e425f8c24b071d2fb65f6898497df21fc486836697db22244bc4beb8dc21b6c38c823897b7003410e8bda8cc319840394be9913e2f9e0308be590e6224a5f1c79b0dd92f86436800c97bf036c5eec00d17b701844368a0911212f661c78bd793f62f5650d891697a72274504896a8efb26dc375477b8efa1dec0394bd188be214a5e7c759179b1044419453b8a76132a5e5c08510e2282c44f4bc990e62f1e44f8084978b20c45e1c88114252f064f68a1b13f52efe07685e0977b089c1bd4bbb81e617825dcc3a710092ede1d083a71639) (ReplayFast.packedGroup 6 0x9643804d738a2635ca6e9c1650c7137462b284ee9b9f007c28886ff0e0a1eec12d4dcd8f761fca6e5c06500ce02ac3ca87f49b930ed46e3c049026537164108dc38cf22e526e0c1bf039612aa330c6630cc136fe21b83789b3b36744864dbd9afe182a6ddc60f0c0d36e63398db6981f1eec6074db78f3221426dac449090d36ce19f84a69b630ecc4024daf980e20026d6c87f1b5727f44004da99a2620026d0c9e712b935ce3dc86fe9ae31d1436d4d6f898a17726a9c2410e0d34fe22f8d009a4f29543a78a4c9a0f32344fe4cbd8f32327e22a885293630f3440c48ef879a205a23dca5d11de11ec0938a29193e35cc01580250c2618445208a3d148a26c46774c9f8732205a23dc8ef14ba327c683847b1472218c52c839d197a28b223dc3af145a1c64389871b149a294451e8a591ac226b443f89e10f3e168c3ed847b1add341e1cc81271452349c51c885f10c6298452c8d07148a19fc6d0881a9a0f0e646834d278732049c5148d07148a206c3098d53148228f44bd887f1336349c530885d14b2168c680867f08fa1a9a693c4111a7d341e0938a29198f184440d4c9f94ba23bc1cc8a31193e331c51c886314b220341cc8127145203fc5118a1f004632f46b84cc794ba23bc1cc8c9f074628b438d8cbd14b1327e0938a29103618445228d4b1472217c4318a6114b219fc6d048ef94ba327c4774981911226dc37848ef824e28a44778a311a0e29144c0802b004a205c40c8d53147a26c64bd897f10fe220c4ac89b11a4e149a4c0c029004e0f4c1ea8a39145a0d1c1b4890d122621fc44288ed1302331c40a8d538c26354a683c1271452184440c8127145218444778a310052009c1e983d5147228b41a38369121a21fc4768815198f00a40128d0699871b6c42285dc993f29746638cc311de28c40938a291a9628e442f886314c2296433f8da11036327c51e4da7942620c26d2c44f1a01367650888ec998723bc518812714520f4c1ea880f147228b422a8cc310a6090412587990e022942663ca5d11de28c40938a2901fe29143088d9c993f00a40138347193e331a6cec02b0052009c012860709f228f4291895910fe24346bb4d279b32349a6bcc029004a092c13c4d2994022622605cc0b04f123be6bc8a3911de34bc0938a29079a205c3098a41147a36746944da397da17c26beca1b130923be6bc8a3911de049c51483cd01fe288c50f802310be218c5308a590cfe368440d8d7d1ae328f4029814f029a074c0798d71148136863098a41147a33bc3278d9f8b4625f46a086a09b3b25ec43f8cc69afb1c643898a4d14a228f46b08d23198d35e64778d4b88aa3402683cd0704f123be522812714520f343088819103603fc4778a3910be218c5308a591af235f45208cdf12f621fc6638a3c9a1f0ca413e48ef948a049c51483cd0c22206440d80ff00520094687845510ba296465e8a2d065209f447788f31102221449d895f10aa352c2454cbd8e321c4c6b78a4d14a20e2c355879f197a35826cdcc291355366638787151b2b36545284d6f8e2632045284d0f88aa11d40938a290c2203fc5118a1f005200940118d97145a343c52c832904fa23bc440893b0916014c0e9814e9a1f00a40128d0f0e1e1c5413c8a511ade29326cbc71b10d1049e08481269b2b35845264d93846a1c5c36e4d8b887e10f46c54d918d6623c628186ea824f23c40938a5d0772361e01480271b0b0d1c6504d35846a1c5c696c76d0db933e62b88d3491e328c46c388f0995f0f0c65748f1804a009c0938a5d075a291407f8d85147234b409981d3100a280c44188f112ba33e46a5885499f300a401284470716117c51a8421095612a418d83c319f1362e3c280729b0f049c52e8a4501fe361c6c58a61075a2014013802514062814441888512ba23040998d4b10aa117c4118a3498f300ac0128c7899bf00ac0138cde9b1f10841bb4d8b946228e40128027024e29741d68805140a2214460813303a6280c441895d11e220b407f88651a962154223838b08be28d42108d8d1b1628b26c6c3c3067e12926c5c029004a09e26a5c02b004a19cc34e860b09f2352a6c3c1271b0d36261c5848a9b0f29746c2c3ad004e00944028a05110a23040f08132914f021443e88a6824f04240934d83880e0fa26c0c5a30d4d314e33f8d46989f26dc50d8956824f291407f8c4f024e314c1cc88171ae628f43068a410056009c0128d830ba625ec43f89590a4e168c52c871b075228b26b9c3991031314e629860d148228f46b883a5147135c6015802710be218c5308a590c9e168c699cd430ba531764bd8a111335314e0158027074a28e442f886314c229646298a410c9e174c4bd887f133632dc3514c538056009460d86070ce613e451e85a30a461a9c6a0895a989f291407f8d71189e18345208a3d18a6317422a8a3898bb34a44bd898110fe22144898c5c9a5300ac0138d8498bb331c40b8c5d078e32fa663c95911da00ac01480251a5209e46994cbf868e28c2629c60d148228f40158027004a314c6c185d312f621fc4ac88550ce61a746b9852098a700ac01380251b0d313e6b88a4501fe360451c8c4f071600ac01480250c0e206451e84f907a228b46298278989f34bc51883470056009c0128cc7189e2904486891310fe221445d8981197e04ca6c0c0ff148a)) (q (ReplayFast.packedGroup 6 0x16c42d98bdc9c6b0344557877d1c6a2b7a720c1e1101627fc44084491276121a71ac21b156608341bb83f9086e2aec7208e349c971ab43a884df0d9138d61e081e1101627fc5028881110a24ec460848d04de04ca43ec6ad0d92174c2e5875110f91df64d68ad70d5a1df471a487d8b6221f2724c70f10ba205a723c1311c8b245c50d88b89c6b1b243a2874f0e8e2b8c71a8ada9c8716b42e78e4181920dea6fec0ab01521d143a38dfc9c7f2b8c636c74f10651df63be8abe90fb299c511809b019a035c5ee477d9c6e2b1c36380d1155e086c55982130432283c4f789c5041a2b5c3568a67144602ac05484dd09b613445618613155601246368adb10fa0e644088813078e1fcc55d87990212078409888b91112245c4c28e3f0ff60d4c39b85f3001a15dc33a877d10f538fe22a839090fb2b1c35f806700ca21f42da8e3f159620843ca487d8d7e2b5c356806700ca21f43ca8e3b06ed38fe5338a23013616e4006886d10de22440308e3d1c6a2b8a71ec655106121f61bb83f910fa38d605580a90116022442e87f51c5f1fc438787c898db034455784dd1586184c555804909a2136c71b8ac70d8e086c55982130432283c4f7820d15ae1ab42d18e2f18da38d41bb8ae31c7710b455b8e39869e1ff2636c3c718da078455d4e3590660fe41bb4e2f8c262aac5638a671446026c3fd85b9001a21b4437889100c207741d48109026222e445e88891102245c4f1839304c61f72636c399078e2aec084832902621f74377cc6d117903464f7820d15ae1ab45338a230152029404d80d115a61bbc56f8713053a0a8c120839910220f441e583d515762acc5558215043a0d1c7178adb0e8e38d471b8ac702121ff41c984b70b72245c006888910da22e455f886f1c5a136c7094e378c1a2afc26e8ac29c6b26b43644e2f815602a465e87f28ddf034456989ad041a2b5c05480a50dde38bc14e824105462b5c35f89ad1c5e38cc56d8399015602a40338065100a27ec44489171c6a2aec22a838f10a60d3c3cc8ab70fde208c3ca4e35935a38cc56d8e2f0d5a1b2405580a90e8a1d3c3fa886115c5386e1cc8395072611541a38e1a9c671ab4718c7470d9138be35687110d9238ae3a38ada8ddf2b5c3778e2b15b538b60ed80d5025938ae7158abe90e3282c4384e2b900227fc44089e30d8e38a62d18be98f3a1f4a4a5c1e1091924060798614911b2fa4042487d90662b8a377c0d115a61c44377487989ba2afa377cad70d8e271435680ab01521bbc43c87990fde20f43f948798e721cdc428885317a20b1c0fb82fb10e70abc25a85470d0619e4480877d8a6621f44b346ef95ae1b1c50789c50d5a1afc51180ab0152026c033806515c61e5441888330caa1fbc2a882d30f32018439c885317a222640fb82fb055e21e447f40d195ae1ab43778adb0e8e1e6c13089ad041a299c51180a9014a026c364877d15be20044fd89ff140a22244408885136e278c46086ed0dd61f4c3ea824103ea12cc2a585190ade0b3414c80d107322acc10f83c911ba237c4718aab10de21cc43c8e1910da22344a5800d009e1384066812e8efb2afc26e8ac30c1a2b1c28185a30fa6277c50d877c81a309844bd890d14ce288c05480a5013620044fd89ff1112220448b89b713c61bb437587d30faa0904259854b0a3215bc14c83991c5221cc4388893128e003403084e1069a03442d9836703161732714c2f314ce026c44f890512a20214195850908a60434710c34707211bbe1068ad70d5a1bbc710881115be20044fd8889136e38a45598215043a1ea44f789c514ce288c04d86ed0dd62afc27e850110a2214c17f81b9010a227c439887111f22594006834d08be1ff415785bd0e7b1cf439c85490a6538a656b8e2107862aec713c7a9193d38960ec84530915388635680a9014a0a641518241101a2b7c40089fb111226dc70f4def87960a8a377c6e5015602a404580890dde1d146f74e1781aa0d9a377c9ad041a2b5c35680a9014a1b2455f84dd15861bbc56f8e1707320a641208e210dda388e4db888913f62002710c7a915ad385e56b86ad041a2afc26e8ac30dde2b7c05480a5100e27ec44489b71c2e0a641208e1f8f521bb270bcad70d5a083455f84dd15861bbc56f8807140a221446089fb111226dc48b84d10f52385a70ec3fb090d385e37586ed0a06146c2808ac70c1e2aac70c81311c2e078470dcab307862aea70cca671446026c080810517f5385e1a38a671446026c1c88131025e06ac0658bfa8ddf02ac05480a50c1a184c38d8ac715561fcc14e82a30a061e64120839907961bbc55989bd068e0424441891d072538561d9834907f60d92709c89100c1384622388529c1f10441d98e0d9bf220d25e2cbc513fd382e2d68e0981b21732703c4dd0d912f265e488929c0b0ee44024be190de2f82701c44707f212aa700c5030be137fe5e2897c9bf737ec5024dfd8fea2b6a6fdcc9d0b9937e65098df7910227fc4024df5906237ce6d68a0e9be3104441a4def8f921fc26f6c0d906cd37ae26e8de98d92379e5e289ae9bcb13746f1c6c9192a172a6f0c85310aa15fc3428ddf810a1ed4452899713b5377615482ad0c5618a40aa81590a6214b45ee4ddb990e1b2a6ecc44f10ad258e504896289eb131c2ad84f4994710ec6514dd78ac6157c36d4dd58f76) (ReplayFast.packedGroup 6 0x140c5f6c4dd0be22fb42e54e93829e2aaa425c84b09553a461df81e1100a1a8c6a0cd4113fd3a3e1fc88349d1b10842394da39b4639aa741c5ad01b23a0c7354e8b8a062afa744c70b0e2a2b4c56d824b1d0f0ca413d4e859afa27ea741c979021222244c285f29d030ca43ea4e7f89ba172a73ec1090be539ee3cc87ee9ceb02ac0548e749bfb034456b86ad0cfe398456d8dfd157e1b2c6cd8e3e9cf316b42e54e7799820e4273acdb70fe538be55f8ad701a21ab435f80ab0152019c032867f1cc22b6c6fe86cb135622244db8e3f10a21e643f787f310ba1e526fecad7015602a404580890e8a37f44068e2e9c6f02ac0548811102638da739c8631ce3352c55d4dfd8e9e37f442e8ae29b5f36bc6134e6f8796205a736c67f0d4139ae2d685cc9cd336bc3654e679016301c3654bc18ffa2f044034e3f8e1e38fa721c06700c6390a732c79d1cc7113c4294e618f3a214272dc8611af62aea72cc3ad1009394e4118821156e2b2c727c44f1971390e2eb866a9283121c443c887128138fe5698503190538de44087f29b972b6c63fc79d10fd23063f788818f3221fe33f885081a32b5c356820d01a221fc45d89b90c322b7c4608abb18fe2204557821b156638fc1bd837701920fe42168dcb15c62b1c3a78e431c6e2aaa721c61315862afc2d684dd0c9e173c6ae88389c7f1ab41068881155e086c5598abb156e36b40648dcb158e38fc555861315862afc2d684dd0b9e25e444489ed1c7138fe55d8aaf1b5a03246e58ac71c6f0eec0848e429b97184455f8aab1b6b078402483bb026536b6106837a98ff230455d861915be034443f895912320e644098dad15660f2c1e68aaf155636d455b8449069e0e441c781090482099c1258ac715a638dc63f8abe9b6b186456f8ad701a221fc48c88c1157636b455983cd15560f2c5578813102237f41cc89e11176083435f80a91b6a2b1c0848e4301920df42168dcb15b60ca44368abe9c6b21f46364db581a221fc48c861915be230455d8dad15660f3455583cb155e204c408839912b222ec10686bf015238dc55f81e10092149c09985a301922b6c1be842d1b9536b64098399041a02a4052821b155e0a741208bc3868e25ee22a838e9183186456f88c107a20f1c557821b1565230656b820d0d5a034443f89b90c322b7c4408aaf04362acc6c789e1118225ec4318ada92f71d1c3ce87d30b462afa460c0a9014e02240438473095922160848aaa91070d3c1c848818152029414c82a304821c6c3898adb17c62b4a43ecbc3135d21be2d187d290db168c3ee46199b5a03420a1c44708be12ac2138ab681a32b5c35689ad141e0344557821b156618644bd886f07f20dc40a18abb086e2b8c3a786c91cbe20e23bec63b0bc5050e56b89ef141e0344557877d15be21f44bd886f02862aac10d8ab307f20e644038a03110625744ff88811276084c10c89ad0d5a31b4571842d156e38d46da86ad14ce288c04d81db157e0124436414387f20e6440389ff110224ec4fd8889122e086c55986ad1c7e0f1455d83f9073208340a1842d0ff62adc224838f04c61212437c0d1155e186410d8ab3041a21bc55580f306f921be0688aaf04362acc106837d0efa2b7c43e80d1155e25ec1cc8807140a221446080c90212393a436ce53001a21b4437889100c21d4472ac4db0d91394e26884fb0a4539462db8be09c9f0e64721c12f00922afa4bdc0d1155e086c559820d12f60dda720c1091c7711241c8497b87f208340688aaf04362acc30c8e3b15561df456f8a0f12f610dc2168abb156e0ef47204e3b81e60dea71ac5b91c6925ee71f8ad68c3321f40688aaf04362acc4bd820d1586186443c8e428c332b5c10689ad01a22abc10d8ab30efa21f435689ef158616b471d8ae30bce050c30c4e3b95861ab47294e3586ae1ff20a1c1431c760df243ec0d1155e1df456f821b1566084c10c89ad12f62b5c3568ac71c6a0e6443e860f078a39445618abb0e9e1d443638e5915c627fc440893b1cc2299c511809b0ba6172c05a85b1001a21b4437889100c2077c0c38455090d21f65638e350efa034455782130432086c50789ad041a2b5c3568e4f158621f45718e538e9e394a725c64f106121f610689ad141e0344557821b0432084c3be8ac71c6a393c5618aab12f62b5c0318a271caa032407c80ad1c96299c511809b10fa135c006886d10de224403086510b9a16bc72d487d90fa398631e8e5b90422b2a72ac77d01a22abc106821b158e38d4559837d086e0f7a727caab155e2b7c55983df157e012456b86ad1cb60df42ec85d71c9e2b8c72a8e330d922b6c3a288611099395626d84d11ca9393e356874f10621b242a884d11c9d397e31d8e5d899a178a72dc3f9086e38fa72cc399100d395e0f08db49cab0e645338a230136178c064880b140a221446081331caa07745ee4e55873204040974e4f8732299c511809b1ca938d60688aaf0efa2b7c1098219141e26b456b86ad14ce288c04d8e3515c61d3c36484cd1ca22aac1e08e4f157e012426d84d11cab38f4405883100c2281431d8891110a178c43788c1019221b409781010019394e7038abe9ca3183c727cabf1c0e2b0a71ac0d1155e086c5598213043226b44bd820d15ae299c511809b1c6a2aac3078abf15861374725837b0192174c2e786511c9b))) (q (q (ReplayFast.packedGroup 6 0x11f44638adf15c63bac563860501fe3a7c559882510522b5c55b8bd108be1e743d48f5f15b62b4c55d8f6790c634f274fc47d1d3e231c56f8eeb158e3bfc5558f670c0a03fc5718f6d1ede3dc64318d2e9edf2aec0f083a510522adc200834f090e34541c84f6d90a63dae56d879d1e013d7e1a38df107363d6a7aec7fb0b993c563ac8d5b1de620c26f0ca0112b5231e56388c715c63d7c7ae8f15100a11f431d89fd13f6284450d8a0f122e20c47b287450dca2b6c53380ab0152026c22f834f17a20e3c3cc83010fde3784384874f159d3da62238f049ebb11f47ae8f6788be3d964148ab69ec7060c3514f618d661ea47594f5f80c6019c77286709ebb2b4c23e88530f523c027adca1312360e427acc0ed06f124864a189209eaf327c55d4f558db62b3a7a9c0ff0c153d4611a82989e9f117c1c84f4d803a144408c860a9e871aac3ac8e069e6f1d644184f3580922aba792c4dd0ba53c564638ae308fa18ec40089fd1422283c7838f01904a2b5a75fc3cf09493a4e5088f14930b0e641d68e92918f208423e486b83c21aa223ec06300ce19ac565863b1e862b7c23e8f3490973c041b4447d90d62b3c7a18adf1e6e11f45658eeb144e019c79288c70cf22b1c300851109e22afc2f080c910a220043cc89fd13fe3afc5088a010e2224344258aaf155603cc5598ee5068e086c1b448c79e862b7c79b8f25159621ac567847d14ce029c052809b0c7616d433a8f4d0e222abc55f8851100227f44ff89fb1422280450d890d1326267442589850c5218ac3518855155617cc2bc80b7035e05e418180ff010a052444f88a301e6282c4ec8ab3118e235410d815b1c2a078a7a6cf37159619d47604f4b8a063d262f886eb1e8f2ff44c54f259e8e3cdc7928aca9e8f2b4c79b8acb0cf221443b7c0ab01521e643d487f10ede2b5a7a2cf3312793d0e79b8f45159619e47a18abb10aa050e05480a702853d1679b885f15763d0e22a8cb915953d063ac8df49e7f05245554f3d815602a43a2874f0fde1edc56b4f3b84aa1c0279cc79d193d21ae4358f3780c6019c3374f318e161c0278aca0f106121ae5658f1510d62b6c792c86115763c6e33c8d7a90d72afc79887cb1e2a2124565863b15be19e478d886a9e2b3cc456f8f25159618ec78a8f3595b62afc33c8eba9e2b02ac0548f149e67279c4f24f31903e2b5c7918adb15963cbe33c8e609e5b133455f8f2b8a063ca62d1851e9e4f200468385ca9e4b1e6478f8aca9e471dfc05580a910ba3c8638a87f49e3f19e44284f1d846a3c3e38686de9cb71d1c71b4e4382120e9473e84551c7f3a741c84c358152029c1e38c349c6f1ab43654c7787161bca450c8a1010926f628185f4935b31dc40049899be63c1a30cc7090db511f656580a7014a018c033866b0cde390c23e8989028e0e643098adf0c1e2b1c33a8abf0c76186456d88099e1e3ac230cc63b0b6a19d440489fb143626142f8850315a6396c05580a91cea1c244048acf13fa27fc4fd8a111402286c4d6899d130a1a8442885f10a321e643f887450ede186436849898c762aac78e8adf0c1a2afc56385b50cea262471b885d015602a456985030be2262c4f389bd1b6e3afc3f887150ede2b3c56b86ab1c7d38de42e870f1c6e205a4c4c6750b6a2b6c2d186a1133a28044c48e7c9e3b2aac55f86791b52212a788c717155d212e05580a9014e18ec4ce8eb10d46214442a8adb03c21e642238abb10c2212a23ec0ff1e2219e4533809b0c76047c3078613158e2b7c2da85f3130e26145088a1b132626644fd862b0d461a84680885102f2069c67c8303010a228c40589d908fa23540f14f118cf2021c5358f1102353c663cc87f09e232aac31d860d157e2b7c78c88491e223c6e05480a710c22b6c758899d140227fc40588550732111c2524f1995be2aac05580a9014e18ec7488ebb15762b6c42888550f32111c425c84b0fe13c5e3d488509e2b1dfc3f84f1388be2152788ce9115753c3e6a0880a9e1b2814785c6a91343268c4d04f09810e29ac07980ed02313c1e3a488309e0b03fc1c84f038db61bdc2654f0184362aba77fc0a7014a0f343098ee29dfb3bdc3514efb880e20d277cc0ff018d3bde6be89989deb092c1c94c098ffa09e460489ec978b200c3ac8bc49ddf35ec7778abb078e2aca779cc2914193bc60438a6b0272030408c4eef868e0e6405480a710aa35ec2238abb09560f441fc8aaf1ddb20d410d8a19122a0d92775c08b010e18cc34a4ee99436277a773c44707f21292772c0a7014a0e641d083ad15662aac3078ee381e60542770c0a9014e3b7e67f84ac9dbb201456f4edb978a200a76cc82715ad3b5e47a827c9dab1a8c41a8ed399a6266a768c79b0d661baa64cc0ff19313b3e1a383649d9303247644ecd81da0df2765c3d901e60f7a764c4cd0bc13b1e10d8c249d8b18445554ec38c2226c2760cdb71d7f02ac05487f3108a1fba75ec7450d913aee7588eb99a82200275bc1e10d453ad606c83689d67092c3764eb18b461a82444c88913da0d1c3fe4cbb84961ff43768cbb13dd3abe6a38ada9237280448d4ead940226ea755ccff09553aa622f885a9d4f0364752cca70b993a8e22788549d4302a40538089010e11cc2554e9f80ce018c3384e9d931a3a6e4d1891e9d33261c50889ee9d2f092c5574e958b5a) (ReplayFast.packedGroup 6 0x2844507902913f6286c48b83470742408c3cc89ff140240244ce8a0313ce25744868261158229045428d37010a227c44e8a0b1412224c4a3888b204a1d148158b730e2e1fbc2ca86a70d52213c329882f09ca0e441b3812300951396292852709661392815c7630eca0182814c655204f106441a5025906620c420c84170ca60182811c30306020e3a804c4671fff1a1442a4c239fb62dcc804874f1ffd2f265e48c2297cb214c232846717ca1d848108c231122224c5048a0b113a2414042832b0b321f6a810c0d508320d9a80fc82310c94076232888ca03706241b35003a00640664118b7ca00722f43e5882d10c92f9641987d32006106420b859f17c9226603089971131405e34385b50be140563fb86c8a0271d2441950058c822dc22b1c7ed0ac61fca801c7d51066105c19548bd87a2400c45e88169fb30c6c15149b793ca279c4cf48bd87a2400c4118b7d117a2dbc5ae87190e261c6c5b98b7516f2140c6ad89b9136e284450d8a0f13be3f62801c8bd16de400c43f4fcd868e04241cf83931d3a17da4ddccd3130d256e500895b0a4922f61e8900f1f9a0f44807881716ba401480783d110462df47e58b7320262bbc389901516ea22f459049af89f2180245ec5a3073e1aac3ac87d313c627845008a11135e22f44dd8a0f0d963544419883110a621441b1869b071604b280ac3d10842363c14884a6a0270f44808c61110313efe7df87d2a01f218c5bc8829104e2dc47978b76a01b35c43e9500b8ca620c2804c8310c82401e4148b70a00b0f445618a430f32400c8028b790e360cfc3f684a70fe61094211856300e540163cf8ce316e9400e4318b7920031e747ffc82716ed21c6438800c9ffb0cac5f2c06117ca24127fdc06109c222544a4c9f912913fe617a82f3071d3fde1fc8ff581920d9a7f9ca0b128d3fc63808b749fa708347e94fef8f32213c2fb84f90e053fb63cc8feb89f21bfa7f4cdb70e013f9e32088309fcb284450788329fc709041c94fe1849e1adc3764fdf9052209c5b88b771fbb19e478b4bd38b4a2f4c0424fdb846a363a7ecc79f0eb21f54419831b07f2129a7ebc42109513f5633986009fa7090414c4fd1837a063c0f54fcf83a61a9a7e1cfc30dd53f365bc871b102d3f2e38c88169f930fe44194fc78eb23f02774cee9136d3f162da8b709f871fdc2fa4fc18faa3efe4198fbd99a627827ddc421094935b63a287dc8f1f1e0c6b6478d8f1a01c43c74fb9865602147c18902929f28244a74fb78d961b4435784e09f6b0d3c22f83e89f6701bc036879088df072c0e78c1a88db11bc049846c9f63140c4008e850bed3d8e509899d0caa3d8c41a4faf88ce3eb634788549f5714542c185910fdd3ea660283649f4f199c33280729f4b19e47484fa38b461e6c3a487d29f43200c63a86f09f3f0dec1bb819d01f13e765a0840116a9305660a8f9b80661b7a7ccc5630b513e5e1d1834f08920e3a7cac71b1cdd378e2d78de29f2727bc3fe4f9189ba2d82600c24b0d6630027c7c2290db9323e2e58c8f0a45349669285229a8b010c6a24f8d805e00cc2f04f8b8b5e39fa7c4c7150dc53e1e30685de983b137460e86c917ea27ca7c2c1cb0c153a6635586ad174538e671c8e991cf93e0e504889c9f03321c1b24f7f898e14fa7bec6eb1b361b227bdc7fd1d3217c26c5ca4f1b162c9a7bcc02f0066178a791c87915c617bc56f8acf118e026c511863b0cfe20044fe89ff14222804507899d106a20c435086a310fe34040c182d70eb21d3c3b18cf906063b8603087b51122275650489d490f32b3c463847d0cba2b0c2d685ef15be18ec43c8f269d5f0d241b24de58b96325436648c189ba147c64785ca8bdf231c2f78ad3118219fc75748c188fa230432e8ac31e462b3c46385ef15a618ec33f8e95157d23066f28adb0c76231c2f78ee10e2a2b4c05580a911821db456b8f558f5221fa770cee115c53bbe3a788309dc32b3c6a58abb10c619fc7778ee09bcb17bc569879f1bc93cb619487dc9bcb231c31d8abf1ef217bc56988c7157e140c31d8f2d1422283c6f24f2d930e266c533809b14461bcc37587f70d6a2afc75885f50cfa300a6f2c63b118e17bc5698ae30f3e3d547968abf12b628044ce8de49eab3d544188759159e1c6455f8aaf0a063de412586f29ef326dc50d89991bc93d5641887450eb23d527bbc1090be93dd63fa87f30eda1f222f7c5ef104a11f26b5c0ab01521edc6b54ec18eb23b027b7cd5d0b9525f6500897c9d831374739cdff0b9537f63e98e9313c1379633f8eb08bdf231c23e863b15ae37f4739870b0e261c3c5678aaf15b62afc35687470bde197456185ad1bc917be3a386ad15c6231c31d8831142628545078a0113ce28444d788bd12b627944cd86c90d96133426e821b15862acc77f85e11556168c758886d01920124136812f0bde1492739cdfd118e20547398f6e9ceb3dd44184dfd918e37f44638e751ce63b027bac87d0d9539d673a8ec09ee728044d74ec180ce019476087930112022c3e286ff118e179c535808b0a2a131436d8e2f159d39d6463867f1ce93b064638dfd1ede231c33f8ec09edf231c7b6cdcb15ad37f63858dfd159d231e23e8821118d3a7e3cc8bd09d37280445e495f87223a6c4af48c79d3e231c56f8ac700c6019c30686709dd711547af4e9f8c76)) (q (ReplayFast.packedGroup 6 0x27c6551802093db2a6c01049e7950600824ecca770041273e537802093532a5c01049a7952600824d1ca730041265e53d802093272a3c010499194d600824c6ca690041023e0478020811b02340104045808a0082021c043004100fe01f8020806b00d40104935943e0082048c09100410106020802080c324d4030400d926a0032042c9970109225e4ec889690f7276443d487793b221da452c9f9114921d64fc887491c327e447048b793f222da457c9f9115d223e4fc888e8d7b282c35e49779416273a4b2ca0b12c923e650588f891bf282c46f48ad941622b2466ca09119923de50488f691cb282447248b3941222ca46dca0111b5228e50088a292eb28447c9418d942206324b9ca1113252496508892491b3286c46c489b9436226a4a1ca1b132106ee4a181ba817f250c05f492b928624aa461c943118525c64d1898c8aaf279c2ab420393ce080a3fec9f70ff925a64fa87fc91b727c43fe48d993da1ff246bc9f30ff91af64d386bc919f26a435e45bf92ea16fa466c9710b7d22a64bb85be914b25cc2df455792d2155a101c8db0405228e46c82029137235c10141bb919e06ea0c6c8cd031902fe45480be810b2294042489791460212030c89b00c1225644a806090f7225c030400d90f6003243bc877001921d643a800c983b1ab460e4c218066308273ac7591ce93df63558f7c9d130e8c7444dcf8032373a601c03918052fee01d8bfa9f5701147d54f4d80323d327d0c6ab1f413a8621b8ea09b171dfc6c54e2d876238b26c8c79b1b21345e3598d16a0331c646704d878742361a087c039021d0cbe050832e865b0284196433181420cc20f1c09f03c5037e01380de81c3009c070432b81420caa111c0290445087e014821e844b00a4112422180520882129c03b04a5142601e85088a1b00f4286450b807a142a271c02b09c5138601584e0809b0094026404b804a012a2d2c0a30b49013e012804e81bb009c06e500f878e363a7edc3c31fb530d642f8c349f3302ac7cc4d6b8e1235aa6bac0451ae937460198dd08b5702ac2d54515808a145228bc0450a2d13ce01984f280a700fc02945a9815616a207bc02f01ed03e601780f881f700bc07d434381520d0a1a0c0a9068107be05381ee83e3029c0f84051807e01420f5c0a703d530360228c0c8233010408c411b8082046a12ec04304b9096e021825a823b010408e44ef806613ba07ec02f01f90d16054834483db029c0f6425f8086097a278c03309e113de01984f6847f00c411f423b806208ea11ec031047908e601882389fa3029c7e84f7f8ab63dfa27ac03309e9400e38c881aa0031ddc36e4fdf83c20ec42434c4196ee303e3ce88528ae715cc5438ac308d211ac04c8fdf18fa310419f8c0f0e2222743f94c4196f215cc223900110a527be50889ef18813f8e0f484ae8b0f1fb42c387f49fbf15cc7ef8c7d0e222b0c543846b08d202642238d731f053f7e807901e9f0734045b74c7d9fbe2dd2611c39f17e52f962628704979318743024a0f87a2218c7e549c993ce2722448c891100927fe232885293cb090463e49c586ca243e500890e92bb1a1c5b8494784661b72486ca11138922f60c784a8913f19fc7e6489d8b061bfa449d0290f5a021444f8a0b112640943ab875500c122467f289fc8ae7406444e8b79067e22f45bd8b5d11220f3c57783c316420e642b98b788ee71dc43b98072913b22f45bd8b5d11220f3c57783c316420e6423a82611582290454290012032381450189e713ca27f4508890d141e0d1c5f24891917a2dec4488b5d158229045428ac3148620044fe89ff14222804507890d133a22745bc833f094e12b41fc8421084e109421181d316422df403983470742251c1b288330a860b54804902910a634dc80e49179f06021244ec8bd16f62d7440089fb1436245c4ff8a01133a280c4f389e513fa284450788911582290454285a3113a2c841a383a120021f4c3ed831b1ff2129c256842703a62df43538683201240a45e4489d91221084253831b20021f6a448c8bd16f62d748018b79067e21845be8c2307320f3c1e18aef164215ce448880113fa28445079029068e27fc500900913f6286c48b899d1406279c4ae890d04c22b045208a850ae6214c42884650d06021444f8a0b1126237c815902f106a105c030854f0aa61aa4293812502520e4c1b481f5044115ce1a3880113fe280480489fb1436245c4ce8a0313ce25744fe8a11121a283c5bc8947113a1a0c2b9857d0d421494417812906cd22761a390230f321d148148b79158229045428085113e229450589971126276c815902f16e620d438b84170fde01842ca85530eaa1a8428f87b5109e1ba41c74891900240244fe8a11141e2b045208a85204a2244504889d1fc6214c42884650d0602127f1ca41158220044fe8a11141e40944488a09113a20c41a3900913f6286c48b8a0313ce25745428799128e408c34f80850f6215f45ba85250e2204947f187009847308c803cf1f200d40be329882f00c240b616a8364984722f45bd900316f221845be8b5d100240244fd8a1b122e280c4f3895d13fa28444868a0f067e11d45608a41150a308c59083470742408c814894703a612941fc8833106a0d9c1b286530d3e0b540308891112e28244ec889d11aa02140f1857d025214924a3c80113fa) (q (ReplayFast.packedGroup 6 0x1a6c2e286510c9a43dc88b8af30c222054300870b09f230b45c750f78422085c72650699b4222fa644c67915922a3452486830d0a0d2410d8c8920d2443c579861110320e641e98bd1169e117c50f83fb12162f5449188d90722408c1f486af0d622f1c05b8870a0d3322410d867915922a34524869b21ee2bcc308881907320f4c8348b4f08be24e470e50f784362b245468a49076a036483488bb2229322633c86730692322488c8af30c222064302839907a643da88cc21b076a03641b48913193a3e442e94c898fee086c34d85c50b864464579861110320e646444c87990e0da288cc21b222f0ed41b489131a3244566e48b60a2271ccc31451118c7a16bc1a483b501b238244bc89831286245431583e506cd443e1da8c9381b2324c704510d8b6216cc5f0510b8c9a435a884ceb115f539fe2d7863d1cfd441e33980ff18352a8e5519105a1c22c92881cea3163943ee2de887495472a8c87d5101903e2e6a87fc6cd178e154c5f350fd8ed201844e950fb9e2619e45cb90f9903e2e4287bc0ff169e43d62278e77143d43ce02488a10a4a149c4a990f189661432877cea316092a8e5518c83a1c22c32551caa319064182876cb9721c319e47894c838692438478986730cf22e345ca86ad04361834300881909f20e6476489b913c2320c5c78d3d16c22e4c3a38e28a1d7183440a50e995a22a5444650e1869217042f383b71e2619e45c68a4915921ab410d880313fa348c69589750d961b341b28369016a1d443a984b7080a233470950db84363b2284bc5190d413b266918d2b0d9a3b241b44acb8f3a2f42551cf13212e418433c86850d062c345928b97172a2b2c40f8b91076e2b245468a490d7e17045b0880513fa280c6958f331b42439c5c790e117261dfc3848aa30dba436c5a750e18b461e7487050e78f522f42872c5bb12e9438e0f186a8a1c30d241db87db0fa60c9418f874b122e251470984e5080a09bc1b250df849209145e550dd8c1e177286dc20d1c29436631f90d78b3a1a8286ac20d0db92a8e551877f1ae61b6c86784ed0fea328c19e8fa71099434e36f86db21a30ba411c50cf9bae16a2866c3290909432e20190c9842e0d9284bd0610c1a205438a870b212e431e5cb8bb31a922ea284bc60d102a1c2c38a90970cf243165c990c3971e43063cf8bd0a12f183440a870b0e2a425a85fcbab0b462d9a84bc851212e39843d48ba4a17b1a8485dcc5d0b9542e649389951bba0f9a85bcb751e2e2dda85ac45f209d42ce266820d0dbd42c600f8205182942be06c863d0b9942b65d98d47175142ae3598f4aa1531c5436e50a786520ebc24250a58e162d92851c3d3103942860ae80df115e232284fc5910a29427627c909b9b6e425284bd0970f3e426640f8baaa12f207c5d150958e161bfa849c4eb099542468298804a11f160c2d4508d863e1f6a845c6cb178e1d445f3508988c611844465087876e2012842cea3169d420e3878816a10305645ee50718c2641c283fc8af112941f62aa8e12a0f7168c2925079816e18c283bc0a3013e1a9a839c44720e541d65c08675171928265658019002a005c4c8494f8652282225fc4bf0ade17342e580d30a32152c4a75073a0a22152838c3d31031416e82d815a929f138c4a2894f17c21adc285506f916e2282836c1e310f62352835c00d12a941a61a48c8d1a5625d41b48eaf0d5e1ac406d80d308062f8470990678c9a419626f85caa0c71aac4ba5061a0a23c4a82fc8d103c541762d7863d0d421a8c67c889711aa078c0bc81810c5617344be8994a0b734245e35059978e22b406e50578d4634dc326888ca0ab41541de83b31601415658283b71639414e1d583a11601287e1fd8a1ea0a319e433f8b7ea09f0d3c1c7504d8bc21314303504b8c822e52824ca5d15422b745d88afd0d461a840ee81d7208f16842cd888ca08b3354636504381ea10d41bc5041821217da81fc3ad07562b9281ec1c902e540ee1e0804904f940e604580870d2940de0e181eaa06b096438350339e262d12818c0450082181a817cf131681387e3598e1ea05719045c850258232181a7c9cf131f25407e3cd8736a03b3a647cdc74f0d913e4e6bd8b32954f1ab43644a8f951e2eac3a78b9c954700c47cd4a9f8b4601242924a9b806200bc1bd4a979d3a0e4a029c0a500a52a4e1d183a515c92a3e3a4875917352a2e0848af2950f2a0c33785dc950717840cf85dc94d3006c5344a7f880e1d6453dca6b14ef357c4194a7380de05c2537c04500861c1a2f6c5ed0725282e1038a0a94d7086c6174a6981da298e1bd837905ce08ea525c4f10bb9287e1a483af04360d9250dc44907461212508c1e107761232505c2db047128261a784490746092c1c78a019a2a12124fcc2191849008652d802093ef291c4fc49f5948627da4f9ca3b13e927c653189f293db297c4f849e794ae27b24ecca3f13cd273e51989d8935328ac4e749a794a626a24d1ca4f134d265e51789a2932728dc4cb49919496264a4c6ca27132124d6512898c807f00b401f4035944200d204cc0231269014e016805280a300b4028404d813a0132025c09d0095013e04e804e809b00dc026404b806e012a027c037009d006600c8098802f005c04c4015802a0262010ca9f004127e6545802093ef2a1c01049f594fe00824f9caa70041) (ReplayFast.packedGroup 6 0x46fe3568b2aa37b2cb43cf8b28a3772cac3ce8b2ca373161c2d451b78602413a8dac4f90a3d46ce26e8522a36313748d58f26a35f208459851a9922e2f1c88f91a923563a928d4c0d7019a468670984d310e1466e4b28bc6a31b1ac43578870a31719fc8a650f5954643d48c58b19231a2bfc8cd8bb501b20ed45308ae1154a0d248d083671216244c4918c9d2352084410b8f130d0a1a0c8d68bc708c20f9c17e8852a35b447c70491ab8b6216cc43851a981b20d241da861f23362ed48d0836712263464485892315c22a9422f83e907ce215442981b305fa1a0c5e38d09235237245b651a98366077434d815d0b66443a8d3c9131a3232744888da117ea036402484dd230a372434fc69f0a4d46868d0845f233a086c5d091a3041a17044298799234a2ea43cf87a9176634b45d751a5a12a144460a51a38e2a1c2c5d98c81175146861da80d906920da44898c9d12162f54201840514c22b84552845f10aa214c342868307220e3c81181010486467e48b8bc7114221d4709911f09a5466e06c83b515c22a941a4861f1c0a27f4695836908be21da8c9c2090571463658c839d16320d2430f918d176a464c5ad844f07f6466450f8ba1233646766808b8aa337184440a87150e162ecc4a78ba8a33334ac6808b8b232f18448ca51938c3e2c648c691931769465648c839110aa32de07f8cb6a32740448c8cd3f171546365708aa5100a27f4695918d16b6113c8c7c8771c2946365308ae108ea2a9408f917b08be45e28bdc80513fa34ac8659143140a2684108887722f6118c230884f20ad462e4108aa2a3130fec8a8517191b226ac3655057a2e2078c82b5179869220144fe8d2b06d2036406990cb2286315450289a1140633a4492885310aa1a14341918322f2245c5e3888b11a2240c7098d09223e078c0ae86a907de16742d081fd009a0cbc1395187813a028413e518589ba172c3fb8c26a3070bdc1808274a3030bf444648cf92ea173c25c88cea2f320144fe8c8d22f121de40288550d061a1442989fd1a56450c4928c8d042200a41a48877124a323410b8211043600a41a4864d223e43dc44c8bc712ea1ebc3d982fd119e12e41f383630b9d21de8bb88770b62172c8bfc4b912e921de43b8875119622840ae82fd07dd45f62e9910d09be384a8bdc80513fa34ac8a18c8d10a2214c342868308c245e648b88a1178e384c88f84d310ea45de2d980d31d49134e2d884d30b9545ce1a48aa115ba45cc4858bd512460e448bad06f016e0fa28b9c34922860d9c0698aa115ba41bc8b98918a0df0e44811906f021d45ce49283e91a160f9a8b8c8d111a6245c88f916f99f21a828b6c99b1d6145ae28c86a6a2d32e148088af8a2cf137436851658f3e2d4a8b1c15d18620ac28b0c79d15ad457e52787750efe295c3ce8a5aa2bb2e743ce8b9aa2b72d543ce8b56a2b31ab45c2515781b23c928aaca47145640461e99010a2a716c435c88daa2a303647ef914f9a720d9a8a6c5ad0be5452e1fd914983b2121a8a3c5ad11b5450e1a4840501b60d9a87acaa321ea20848a151458032005402151439e2644fe58c8bb50d061a141db880313fa34ac88e89fb17aa280c6d0892506922f44427913f080a45061b3817b07d144fe3cc8d2b16322ed41db8a6115c22a948a0836907220e3c81180af0482092c5e38ba9115a2f9c38380df16da13e4091913ea2831e6458c8bb5076e29845708aa5071e408c120824b04ce2f1c5d48be70e0e2db427c913f8b3a149289ec04904f504a6094827aa1a31b7c36d820521a144ee68488f905620fb489cc0b102b944de3b69130a26b1de437051338092149a898c7090db944be4fe8a071a5624944439122a1ff086c3558ec70f6643fa845c6ad0f5e422a891c349089e0fec891512d843630dc757512b9cc22ec2894c21b0da143d6551882116fa2c6478986730d0a1a0c33f8b8b0c1a43ac60d80ff21ea2e8438a870b176643045d450f5873a29845708aa50692086c87a8b5b20e22bfc22f8bd1072224646958ec906d21abc35886ab019621c45d48bc70e1e1e9c5d950f5869243d2893cbb30f3e2ea2892c17b1a170bf4685512386ce0fa42428fdf090e02c40bc831d01be22bc45050a181624282551caa32209448635a86b71795446e3db86fea22b1ebc4294c2d898a182a551c349154641846418c2d076e3c4c33c86850d062dc45248a8d15922e5c40289fd140a323469589a1222a2f1c450891711a2446c4ba911d223e38242e585cd0972036c0698be710ea152c0fd86a91c2a078a88fc6510c9a2f9a88ec3b721970d24865511b96e22b245468a49076e0d242d885b310ea084470a83691d5e036c06c85c50806078c5f386a9223316745b0511786d2171e3fb85c70d99322631f8be6985b43b41a48f130cf21a143418b7114922a345648b9519122e3488a8bc7122e3fcc8628af3076a03646169117221e382410b897f1306368448a8367080a384c5b0804909b21674293511781b20ed41a4869b0ca219347098403042e0db4485891311b2327468c85cf1b9212e42714c2d8d0a19e41a485b10b6630b488b50c58c22205438587152189445e5468a4910e208446848ac906920ed406c83691216244c4918c9d1a322d842e98dc909b207745f3815d08063ed288ac46110a61ebc87c4c2d8fee2b245468a490ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8478986730cfe2c8c3079053069e117c40289fb17aa48661c880ff0c09320e75c90c497b3092c5ec880280174414580800b0752002c5808c8307462c7422f8ae7165e34048088b229907414c005c64f156229d45188b0100162cbc22f8c831426334c4be891b1a02214c42a8d0d16461a148db8ae7069e0e4482790230202090c5e388a1235621d458f84cf0b9547a620081e1090d46de308834f2329320e22f8c8310a9401655980150032005c4e74c838c9e04a641a840b081220c422f88530d061a145588a75146204a4641400b8c9e2ac453a8a31100a27f45028cd3134220d44188ced22de1024205900510a6215434291b7001604a63d789d08017201450289a1140633a44fe8c8d0c9e2f1c48b808523522f9c48189db000e002c3af87550a9e154c19787b50d52174c86f8128a36f20144fd89fd140a26843278cd3106245bc41a8409081633b480288550d0a214c5ea8ab114ea28c48db90c5a2de245c8fc88d10a9e438a802cab114ea28c4231846119072f1c5f3875513a320945954005800a320c1ce89d094d7193c80249d1800a320c0028aa308be450465c8a49151a2b248f08805172a29ac48a8a1913a22152535ccb915922a34524914114d62e34862921915e5431665c8d01218a2dfa82fd07722de1a8c48b818120bd151690b80cb0cf245bc3508bc717ce21c42a285bb0c5130de5ca8df915922a345248c371bee47a2911c64f1df6370e5098d13100a370c42a4a658a6a259c0308a650019487e6fc8efa898715e42618bca835f06bc05b815ca43b06d40d58130a35f243c4934d9d842e432c1688d9d04f900168d7861f1546117c0028b09243a487c42a5221802e265a90fc3990cfe2c2c8298ccd162d487642a914114e22ab41a484070d0a1a0c90e8a13141a243c491836707d20f9c42980b11a15487633f8b0b0d061a14339914114e228b45568349080e3bec419863b0ca61a648c08805162e18347c385dd0c02032426684f906ce2c1c4888da10a3d46061a489fd1a56249475783e710a60b548c04005873a00127c1c0b101bd39de00b89ec800b3e0c30f8349080e45048f78c5b14262834487892318aa3abc865836714d60fa41f38d0110a6215410880b105fa1a140ae88c9119622bc47e80df05621ea439a88db114a001490a8ac5159a2b4438590ea98b721545f7cefb0c761ffc1a484070cfe39dc62d8ac50c1a3e1c8ca80c917dd39de23d8e7718a9316e34284071066316c77d865322820d244e8887b000200e4465839102ba246449283e8a2830d242039140a3df187c1a4840723de284c506890f1a26248c62a8eaf21960d9c1f483e71a02214c42a821101620bf4342815d1192232c45788fd01be0ac439a88db114a001490a8e0515b947be30f8efb0c7647bc42a921d1b0e297290ed1e113a220145504f83a422486c1d783b516962bbc8088f82a4370d24203921b228340a45098a0d121e248c8a0521b90aa2a145608a410c3e0d2433f89d1242a2dbc669919715dd486690a8854a42f40a46af9020a42b1a0c3428349080e27445098a0d121e248c1b383e907ce214c909c0cb1a1527463418685080e3bec419865318b62f9c44c8bc713a2214c1a484070f5e0bf43d383e70ece249c4878a6a98b70d2462d507fa0fe037a908cac11482187c5bd83b7100a47861a4840713fa334c69589251df640a41f488550ca61a148f0520f942e268435150d78ca6435a906c87d1065482e05785b90be547e65f391f9178d48263d48ba6a40f03242ef520591a62f1c0f192038b2e1a9a900c597178d47fe0f38146a3fb03247c351fb8c1a184c57851f98d0645bc67c865320da1a9a8fbc731056147d60138025024e04ba8f9c5590b5147c667c86a4a3df0d242038add15820274051880513fa280c6958da106ce03242f184cd23db149c55e51eb9226346409751e9924e3bec329902908c2118c1a484071d5e432c8f0821117ce22641f68bc711fe1a0c158889310a14766227846108c647628f3ceaf219647961088bdca3b320144fe8d2b21962f9c5e3868323b1478e27585dca3c30d24865836710f602c48efc8cb02b94776003800b0b7d47664ce88d323b22f1a8edcc372239476667c81e30d4d475e0d586a2a35f2a8c22f91aea3ab0d245098a0d121e236c49183e907ce080439a82b100b6085c0ae80d306d5316e86582cb18b6242a8d7c349080e193c77d8a0d12460fa41f3885310aa0bf48d791cca3a71cd415851af8c9e3bec50688550d061a1442984070692248c1f382fd07d2285c4d08a13121e25f4669861f19be473c8d78aad14e2225c5e388cb02ba036c1b585cd03ee46aa8d7c39d235d470606d836aa35f25f48e788550d0a214c17e8d01121e0d24757914321960d9c10880d9235e465c8e051cd8d061a143278efb1426344c8e69091162d473630f91cca3a30d248a1836701a605728e6c64f1df6284c487897d0692101c66f91cd076e2a8456e8bc71a12473c0ae80db06d6173410891aaa39f16cc06985cca39b193c77d8a1312fa337c50b89a11a26243c1a48407100a3abc8a190cb06ce2a8456e821101a646828e5cbfd11ad472634685f298b31a3462c51c78afa17c28e2c68d1ad1470e3b2876317b947065448ac5234146be5548a6d234343d48b7c68322dd43d648b91a1178d2a8e55190f5235d) (ReplayFast.packedGroup 6 0x1e7c3d390471142254c5b08d0b8092322629290f10a4d233e01e803720f62a0243bc24b10062f5c82746bd8cfe1a0c34282a70692001435e8aa515c22c6443283b7210e1f2c4fe89fb124a2f5422f8bd1204641bc1c8838f010a02e405b824b13b625d41f787350f691af643b863b0cfe1a0c34286790b820d24002882120a22a345648b0d15e6183c1db90870bbe27f44fd912f08be2f440648d2b17aa2d3c8378391071e0da48118861000e002405c824b04362f1c5c989750f3a1af2202c349080921de33f86830d0a19e42e08349000a21dc4678a8d161a2e5c1db908713fa27ec897845f17a234ac5ea8b4f20de0e44827902310c2001c00480af0172092c5e391db1725233e33f86730692208458c8aff17160edc843860f13f62f5422f921890ef028c04f917b155912e61a4836707d20f9c06981b31a150a9e1a48005203621dc42a885108c6118422782a716322ab45388b0d162e2c2458285af0c7a218458a8e610f4a2a8c4b284b907723a9a153c855089e1184231885119120ed41538b7d14822b045428b7b16e22d2c702886121c627f45028b791a5626843d28e1715462f9c823863f0d410a9e42a9111054e2e54328864d119d322642a844f10a2415c5be8a4115822a145bd8b7116960edc4308b790f4a200c55189fd1a5644748828643191144169188b7aa0af215482b863d0ca219345248a8d15922e541db90871a26476282bc855089e118423188510692415c5da8b9515422b745ac8861176239843d28aa320bb259425cc5af20ba26744cd897d11b625cc2e586290972151c29a5057a10e415c824ca05134241da43bc6790d0a1a0c5248a8d15922c345cb8b71172a21dc8719087220a41245028461089e2a8c4d08897169e447c46a886103c62e4c82386a8a03700148d691731e25233e06c83b510aa118423188510692381487189fd140a323469589a118ae0da483b821b042246a444c807f1ad21eb487b88ce880b101480d5173a2e6208458c523d87de0fa416482fd2473447c5e35173a2e648f491c523f8aaa2f9a91ec3b50d36036491e809d15ba04cc68d9086a47b187c43b8821176945ce8b9923990422df28b9c6990cfe19cc30f834922e6027456e8ac5076e421c22f8a0313f636845ea839101fe182c91bcabd22f313e429251738cfe1a0c3429179176a2974550845f073a2f448b983fb08062d6488f8861178e1e9c5d851ad800a3c4c1a486850d0619fc8d68aad145a29c458b8b0920a6201422f8bd122ee27f44fd8c8d1a562f54837904f204603647048bc706d207d48d551ad8d061a1430f8349235a0ed491b8b7d15822a145bd8e0521c6117c5e889fd13f644bc695892517aa2d2c70b8391209e408c430810104862f1c5bc8d0911f21e740ae82b107dd48de1da861f01b248cc43b8bb508be48dc5e848778d061a148d4846110ed46b633f86830d0a0d248d68b7d15822a145bd83b708be2f4440189fd13f644bc6958bd5169641bc1c8904f204621840038009015e02e41258bc716f2476e1b489750f3a086c35e51ada3b619fc34186850c3e0d248bc8bb514ba2a8422f839d17a245cc1fd840508062d644308bb10f4e245c82388d103c6463e354899d12fa246c8e7906ea2f30d2484389fb17aa117c824910f807200ec1cb5049876e421c4fe8d2b18ae463c8bc42a7876a2154227846108c621441a480d9246648e45da8a5d15422d644308bb10f4a2a8c68490490806085c865910f121616cc8d58923054e0fb402d815ca0932a8452e83b501b248cc08f9049133a25f448791ad247708441b45239876a03649198e05235228144d0916e9c2f0d242028e16a46f46245ac8861246e2ec28c4c349231148de30f83b501b248cc43b879d104a2eb291ac8f91a120d2410d8211056246ac8d683ef12f2057446c80090d7921de06c83b50d061a141a48e05235227f403e8d2b10ee0da2919c0a3013e027435481331d3626728d0c349191a34ac8e790cb06d208448d051a981b20ed41a48e0521c627f45028c8d1a56346462b8369042246a401c8037025d48c675d8b5ca0af2154227846108c60edc8719105210e27f45028d2b1342315c82b86a30d422a9453e81e310c2234c54e85a117cd476e051809f15ba45ee3548d41210d45e61db917b22f144161db8805180a450a871c3b723b5002e82390e2800b00140059104a44b102441982cb07cd41a63d3908c9547118c2308bc68253165c27f852480170014551800b1642489409490691e2548ae67c857d0a4941a631d86730cfe1a6c34c8b230c1a306c7c386011032177407f80c909f20e6409c84cd15ce2c7c09690690a3d04a60058b210252284c48d922b1e2548be3b289f8a45719cc33f8b230c1a306c40c80ff07323d3e1a78f4ea44f113c8f4412982523c4a912c005165e2a8c91292271e2548a642a846108c620d441886a122de10242a7888ca44f2c041e08805140633a44fe892519a6187c5588a7514621a1434192290ca619549158853244e2f1c6848be7081220cc165922d87ce0fac1ab815ca44f0f04913522b956229d45188461178e2f9c204883305a20b5481d8b1ea4531a0c3428b01078220145018da119d227f46698ab114ea28c441a88310812102c22f8853244e2f1c5f3854f0aa644cc58f522785ee0c0413d8049163d48965738b2f0016)) (q (ReplayFast.packedGroup 6 0x2c544318b0510aa34043398b0b183603fc1cd83911ebe2f5434d8937090d443e65c8b0d10a6432e3ce88251625316e669891891fb002c15388fd08be32e4203834918b6215434286830cfe44ec3278efb1426334c48d8853221e432c5548ac50c220e748ca50cb8692283449183e705fa0fa4509890f2196021444b8bc711fe232c8ea85b32356057410891c0a27732e45b8839d2435444627786e098b7101c1a4885518b6193c8888d5f9abe3bea62dc3b518b60d2490b8cb914822a1490a5111876a37b2850cd5f06cd316e560864f01b248ca47ec00b080e0a9c1a485c111fa3c4c33c868508be44441ce914118b6284c506890f12460d9c85083e8a22319e41da8c5b06920ed490b8679080e284c50c890f110e432c8f48ab914fa485266cc5b70be12fbe5a98f1716a923f6153800b000a3c4c33f86850cf2101c1a488fd08be0e745f7914114262834487891b12460d9c1c883e90162043c66c81aea1df334c8ca50ed864a1d843ea50cb804e00a41b548fd8d0a19e4431840706920ed490b90ed08be2fbc5098a0d121e248c1b38c2f21960fa41f380cb0422057446588fd10a61e9c3ce82b08a8b306c7c380c10a8943b61a483b5242e19e454e8a5915b2117c90a50479df63b4c3504ea78146411a6cecd7d12ad30de3fb86cc8d7b0ec48c4400b80162c6435e86791d4d1af60058005054e2c6442f90ee80170a9c1a480050d7a002c5528ae116fa30dc5ad844f07f60ebc8c48aff1d4619e4341867f17164664308914317a2465449284b8986f30dc5cb863d0cf2218c5d9847515c22a946ce505d8b5a17c2782c79f0fa530de30f8863176611d45308ae1154a0d2478986850d0619fc61b8aff08be0e745e891990f4e432c8a18bc7208e447c46a918e986f19fc341868510c62ecc5308ae1154a30dc42987a70f3a1e7c5e388a712aa2db42d18f0512b234ac49291a29e0b01248ed4c378d061a144318bb314c22b845528461109e2a8c5b685a32341002e1a4885f10ba002c61b8f05089e0fec1d78329090a24ec49c890f124a0d9c75790cb07d221544298d0d02f608440d986790f4e1e745468ac922762f1a782cb4b169e18f433c8a7d157236761a4885510a23984231846122221e9482e8bc68017367400548d1a35625d2005c61f06923c1478986730d0a1a0c33f800b089e0fec1d7832910a612143d3879d127624e4487892521960d9c75783e907ce02c40bd821122c5002e1a48b4b14722ae453e8aeb169a184422f8bd10c0a1e9c1ce80ff122e2f1c8ca839111a234ac48f90cb2286268488f800a9e0b187c1a48b79153a2b645ab8afb089e0fec1d788551a02214c6868b870c2246546958925228612e26cec3b51e0a0ed430f83491b3a215468088531a1a1a143cc87a70f3a1e7c8f7890f1bc2432c70b8c5521da0fec8c48a1f1d5e2dbc5ba8b73242308348d2c70b234943b65a58ab914fa2d2448b8e13208e43b28f7c927127645ec5a58a39157229f45a488a7178e01242d18955234624446d091dba2661494267850ca34703641da83492286432c91a83689b3b118c230844f169628e455c8a7d1692168c6ce8683109e2a8c8d0d1a30b4603641da899d13c61f6c192911f0d5207748d08be712b243b26cec5a300920ed442887a5154636748d1c90f1bc2468c876c4d9226536762d1899d13c63ac488f83251b3a1f72782cb7916ae113c8c446bd8d7a3c1487651a3876a385c8658be6a14f113c1fd90a69e0b0014153885d10be0d2461b91a3089e0fec1d7832910aa121433990511276306c48d8f04a3470014153885f07c22d3c891c6791f2530de5c98e4f16ad257e0eb888c8d7b0a9c002845f104229845708aa50b820d2442a8d0110a6343433986851716183460d80ff0d7a2bfc1ce8391232a46645ea8925219624dc8918b5b10c60f4c5d9881b0f4e1e748d18bc7174223e410d8ec906d21ac48c682b101620fba35ecd011716183442a86730c02306c3428d0d10a62b84552861f06920ed44af8bb310c62d6c1fd917b0d7a24ec49c890f124a385c1b3921307cd257e27c80ff16da01242d1895f0a4915163068f870bba412407b84c50c7201bc41285890a7d0a9e00282a7105a219c61b8b17073a15128e6c76d0db5460645780de8a8b101c1a4854508be2dec911864f1df6283449183e907ce214c8c088548a8b2b745508a5d162e11d4203834923b62e54825867919723bec23184611426283450b890f128626846178367219608442a2905ea3030bf48e64c37a0a60a9c61b8a71145a2ab422f88551a1a1a144029141080e27f46698efb1066194c8c04c37854e478461b845f197248445b851e18c9e487a61bc2a71e2619e48ed8c37100a292456491e0a3b7117c8a085c108be47ba8ecc8f7056146b6384877f0db94476321911ca3532eb43568b9ea2f7113c8b9c3fb1fbd44fe2d18eb1030a1a9a897c45f17e51d2e2cf874b0fa544760aa862a854f0a9c78951058092148a878c1c9018d23560f1889711a9438e353854d0d4541ee024922aa0af133489950498322030c07b501ba0922012153c2a71b8a2ed235ec34907f63f7c1f4892512710a9e15385c1227e19e435e8ea790422c3235ec6bd077220144fe8d2b1c2e315c5018da10cfe1a0c3428679054e170400290e308be214c4108a8d159244bc5a788611726) (q (ReplayFast.packedGroup 6 0x1b2413d85270dda1d1418d85951e314c6602484dd12764c5e6f08526a62b04540f653138d5e1ac45f051a78436469c1b45311853e0a8c1838344a4c3137461383690fee4982987c611261b0f5440c4f819f0244a2983c713260e0082985cf3310d929de53b8366a3d747ac1b44a1b8652286a984c50312d225c47bb5307949e0e144d3530584360ca495e893b09094c0e0a8814d037e07b2980cc5d0d4545b62d680130022003c74a84dd14a6172c3878c8d22da008297fc4dd0436379297ec24b132d4bee38586dea5f30e1401052f7a4463ac297ac6f1020e437a979c4df09ae2f728afcd4b148d42ae46c8a0c94af004c008800f149e457c3858775134e42ac52b52f18026004400781090722247c4b88e7d0b6a4bbe4108990a333466424352ed838607b2975c67f1f254ba63b28413107538de10e8e368ef31de43bb8072a5cf092c35a8393021621d2972c3cd25c703cc1bc52e180de01b43ca52df87f20df296ec5f51e8f3d1c3784c4f989e149296dc24b0212140c0248f771316263c67488c3124209ec098847f07294b66282850717954b5e21e843f00e54b562d790aea5a7284c41952d18cfa4102967c97512314b363e98c6f10054b2e17c81fd055d4b2611a86dca58f10441d7821b25793d6e22a83471eb62f32962c6ad0f3a1b24961ce812583348c4f052bf8d5a497472d41db882a076c24652bd9ee6243c95dc6cb25731fe41b252b78a8e138295ad25d0d914ac611a87790eee0ddc1bd819d00e52f6e10a8bdaa55b105c7a1c76510653c56358834b12e90e163ac86ab0f3e214c95683850dd63df478a89b91d5a00ac2a88d2319a6278c612883324ae1f540c582d3113211dc484893306563b1c22f841a870b1e7c42988510d561d6401e8f430af64ac44f189e11ee63ab46698c250d9235846a8883109664ad44a885090bd20e1295ac55103ea3fcc43884e10b660e161c288daa55f00f495752b18f3e21442bd8f43007a214c95681b90d561d6492b87d3114e255495886c917ea285434c8830a56315ec259867f0a113d0e3cf88510a0613e43cf86732562495c56289e31ee6344c7a18ac110022b74959c60d0c014ac63cf875910de00f43cf86ab0eb2278c4f08f7319a630943648d61106220cc42982d309b6062c95692af97ce4a92956c79f0eb20bfc17a8d511dd21f52955cbd511b20e441c786b5020204145fd4c91880e19141b38c910b994aa61e28d8ea54f071408c52a58af64a8e0dc8bc6a5430e4417f8392a53f16dc27d85f4a53b032c1a68366a53710441d8890f1ee60db41b280d501961fe41a586cb0d9a1d8c3b284d117b933c62ef85e1034233c260fd043183d2f8e3598be2a5331b5436b856aa52f005c00c8040a52b1a246b4512d876e44b2949c7b70e014a46303858f1ae94a3e26685dca51b13b430c51ed814602748f6528b8d122142944c4cd22c54a1e2d7862aa50b0cf43f852078436481c1b45283a5020f9a602cc0506cd4a060fb82c7056149fe0fd82209d0b16b42f98e85100949e6493927888f7009c012847b18aa47ac514527d8eb21f7293dc7590fa549e61f3872d10a549de324864b211149d65069273928618a2938c92b143149be64e89689bdb0ec46f6526d8b5a2c22935c44f190149a626284f0a4cf2f1c932d18d11b1498e3d488529cb7086c72d52619922173a92fc8511cc21e7c5d1525d97ea235a92dc03700762a4410d8278a4b303646e45257814602843ed478b88c233d23c4c7890f1549568c3821b1599494e7b986caa4a346344ba524f807a00e42fa404d9116013290fc27d23a309e4179832ea36f3a8c5ab510399f215ec29249d1943e2e322a2c31b094900161f0800500162c048e8921f13a2218c58e844f220619cc33c867f164a2c8c2a28ced1432334c4439249236e2b9a2a2c63b0c9e2c843068f871836177430080c10a8a0454078813902e2492c31c85891ae946de1d191b6a207218c881524d8dd61fdc2f8524b8e1e206a924c3bb244d27460058b2d1e2619e4592845f10a61e744e85247a466490c70992458ca61d7c41852438caa4906205883492bf168c75890d70d4e19544af523d864a1f7291ac99d1ec6435c7095233881248c63b08832a4473b4c418521fa3a220b40058ab114ea28c45808005165e219c43284750f96117c78986730d0a1a0c33f8b23163e20044fe8a0313f6334c4928ce91b422f544299053069e0e448279023244a03fc1218bc7122e240c90f86050c1613e49118ae723ee183c590522391be012481d81010a46088c2688870a43f0cbc16884091065486e13d8279059a0cba90cc7571065485e092827aa42b1c2c36e52138776078424551d18016474459851f7869e0e4483785b3015e02dc91e8ea4a3df430459451db8496413a122c6b7048a1bb28e8c00b23a23c4a8eac4c70ab613c28e8c8210cf22c928e0ced30d49468e4478894a343078406f5199910e26928c7c5af0b95462627d8cd8a2c703242f15141815e043a5fbc20d17ed44ee30785dea21f0bd413d50cb8cba177a100c20123ed23f64878366854f1d7c3e9400b854e0d24002800b080e23f45568a71221e2c243278efb14262834487892308be32e41f483e710aa343442981b305fa2f1c68491d121962c54431839b1609432e8658b0ca21f23f40058407054e0d24002845f221e) (ReplayFast.packedGroup 6 0x28fc26e864f201239e441890c513ee11948cb51c38026004400783d1265a00843ac8e4aa2fb004400780130062130c05f8a5f201e273c8be8a2b07a628fc26e91c3145e4cb401087590d921fdc3278ec0a38713741a38a251442008c1ce821b184e498489486b10d5e036c06991c2a2fb004400780130062130c05f8a5f201e273c1a3839f01b24784529917d132e2764930c21b24c145f606c839f068e289451080130022008c00783d10e264ca4010875914ee106420b933506d208543278831142625f48be85cca66b243c5098e4aa3c30e1452d91e1145e0f44996c71b2651478635580130022003c10d932c817f130c0178031017e28cc210837c98271e7460946c184b61c1a05fc4c30026004400791e1132e02fc52788230d8227c2999c7ad122d1b061d08347144a288401980130022008c0078031100627f450189fb19a63ccc5ea936f0d82294c36f87090dc228fc0108745246220c4419863b08324ccc3d29023178e2f9c32b93348d830e8440189fb17aa280c5fe89fd19a60d1c512803300260044011800f0062092c1c78e1f08ca279c37087450eda20c441980210832105c3cf92cd10a21bcc2a692ae817f004c008800f22da086c1d0834707c211d45128023100627f450189fb140e348c6698d2b19d22f54956836906ca10649ae8be71c26225448288c512924dbc36080d90196056c05f87f7264e1b343ac84b709c240ec7fc832ea6df119c1c89365836e21529aec76322524bf62a888308d83086c97e86c0a6af02c40ad46c18742200c4fe8cd3255a008c1a38d2b06ca106451288310ec6225445789fb06d228144d08bd508ea288436080df015e4a8486246c19a46171c36052fd8742086c1a3880313fa34ac1b2841906d2334c9568a05134227ec5ea8d2308ea28945108023105e4c9c89486b10d5e15445f080af254247e28f0d1e1266e4bf205fc3471442008c4ba8f150d5e2f8408080cb017d48c620b9230a67b119c0828390a6672894510802310a2214c3e981b908ca16642cf888ca5fb478497e83a1068e28945108023100a27f44fd8a0519a62f544d08835106240a4804916f082e1d148fb8a4f0ec64cf297ec3a10066004c008800f006200845e28a4f100627f466988310e8a1b828fbc03300621c5c37151e18986004c008800f22db208c4f84f0f806600bc9994db3883a295e43d893091a321846d944c3946e478426188d11456004c008800f13da27c49ae89cf07423c3c52b507d89f62f2a787c45f144a2884011880513fa27ec4928bd51a023ffc4298d0d23ed295e008800f00264d744e783a108be0d3c017802d13ea002c1e78c61072203fc0a6860f1a02291a468c0130022003c4f888d114ae27d2468c00f0022004c4f889ed075a4d744e7845f069e00cc01880d918c20e3c468907d149e1dfc89886e3134e1c5c97e48d18026004400789ed139e117c019803100423204468800514a63c3c527507d994209045128a21005a004c0088023001e00c40fa821d043628bc19f829d0e22201c51f89a713fa13743558d23191a34ac2e785d30d92450c886907c91a303641d6845f069e289451080231c0a27f44fd8d2b17aa0da478988531a1a0e441c781f5036e408c0808bc7231a234252bc033005e004c008800f1e2619e49b244c3801e004400991e113e228dc9ae89cf26ae295c1cf92f113ee130c4fa91558c1a3e32261c39f0cf2117c1a78a251442008c31e85af1c12324c4bc8bd51286236442d83910c5207ec81181050202130a52bc00f0022004c8f089f126ae19e442f806b006228ac8aa83d326b2184c51f8a430c7a205c52b916d2222293a9abc00f0022004c8f0935713e14db63558f7a94af16b433f916d14ad4bc651b845f069e19fc9785359805e00b400783d3202205440a681e702394d5e008800f00264bba983c6571061478651b845f069e289451080130022003c9ab89cf1972101c00593371df62f445098a0d121e246c49190091a0234341f483e713ee0bf45e38d0923c2297c1e89359073e28ac8aa861110c6206c8019306a6b30d9c1c8817b035d47869ac91e0a6af28dc22f834f144a288401780130022008c007803126ae0dec1be89ed07320fe440289fd13f6334c4928bd5106a490c91283e7201234341c786531c260be448b536b86f6123c1be5369896a14ca54bc241152d4d9e4908392a6cb4ccc4c84c918b5e32428f0cdf923c1475e34091d6a6c704342f951e18026004400791e11df627d431d8f78a6c321ec498841a992303646485357805e00c49ab535f91b227ea679c24b075633cc401535d805e00c49adc43706f94d661cc83a1153628ca9abc3c706f54d563cd86b31975452e226914a9fff118c7ff53538f4a1a3442c53518916060c242534f8316061c735534d8f4a336a9a5c32120461f529a4c68d19f94d1e12b833306314d162038890a68737cc419534188aa28ea99fc21d081a0d9299ecbe726772f1c99cc4652046214a99bc0130022003c31d864f266b3de44fa53338cba178a998c6731f254cbe66986c1106117262e48368a65b309c4ec46c1991a25d436085caa6570edc10d86ad1ccd4ca6016803126494c9e10d8e66a64b0cfc15153238ce63c4a990d10d11ba087a98fcc49127d4c7637f931b8e0a1eec12d4f198d56092c8278919123a348c6748da117fa)))) (q (q (ReplayFast.packedGroup 6 0x2f9c4828a47065a290c131916684df004c008800f085a27b454d880513f62f548d380691466413c4c988911f1909a60098011001e10b44f6806b14762a6c8d38805140e221c8aa8487090a27ec5ea8a031b4227f46918069144a288401182d1146e06142aa88951c2623841348395071e06a43fc835306a221d426886cd043e09bc18e85270a4615bc48b4269944a28dc2aa8023153601ac51d91a700260044007842d13da2014503888722aa12141688487030a2f9c4828a031b4228ac1798a47065a290c13484dd0d3d28de54d806b1476469c0098011001e10b44f68805140e221c8aa848505a2121c4fd8bd5140636840348a33005e00c497892df09b6153c3b1852713e209a49bb8a2f06f628dc1e4834f135204941c852df80260044007842d13da4554978806b14762a6c8d38805140e221c24384851406368496f8a4713e94bc60098011001e10b44f68a9b100a27ec5ea89fd19a6469c0348a33209e264c41a8f8da6ee27c2523cf8d00d628ec17981d9148d3e3603581df1475291e017803100d228cc1bd8a2b085a01ac5128a210046384c5f38917120a0cb4130826907be3e340948a46a5bf004c008800f085a27b40358a3b1536469c4028a07110e455424389fb17aa27f46468d23144a288401184dd0ba6172c0c087fb0b6616c42e38895071e07d443a515580d228cc017803125bd341635485710b4928fe2678bdc9457004c008800f085a27b40358a3b234e2a6c0348a33005e00b40188bb913f6281c5ea8887147e0fe4242848706360ca40e981e1145e28ac1e48147053203fc1208394947f01a4519802f00620df2216c013001e00440348a33005e00c41bd83cd13520df454d933713e210b451f92f1148d28fe0348a33005e00c41be800f0022004c99b89f1085a28dc1a7806b147611541bd83cd13520f2c4cb83f9153628945109155148628fc0f080491cae24ec49c8e9b123624940988133209e4dbc1f48d0d10aa040406b82471a094cde0358a3b08aa004c007801100d228cc017803106f60f344d4837d07f22a6c0f09337090d4dde0178031085a0df254dc06914660e6454d53758c8a20d29b9c85d1a794cde49c8cd3266e20d28afc5af0c8a1732034c06b147601a48af537186524d662d187daa5df10348645177881a0d947afc2cd09090f6e3278efa80d301ac51d839b07b628ac7c68a430026004400780690c2227b48bb880480d301ac1ed8a2b1ebe0454034802d005e4bb60a492ed0c0946c630785e0a2ef01ac51d84550bce0f6c1cd900910a634348bb806b14760e6c4fd8bd5068e408c4fe8d2b08aa0f6c5128a21004641bc5e380d3223e10341b34f5f801e00440098f5f13e201ac51d845510aa19e497751778bce28ac1a38a251442004c008800f0c2227b4402917713f62f5480488531a1a41ba7afc06b1476115403481ed08224cdc41a8f5f1432221c8d851a3a346012a7c6c60f1f194d064708220a66b15ec37551b180d628ec1cd848703b212142f383db14560d1c1ac8a21005e00b400980110046003c07f8149028e184430783d913da28fc5218261100a45dc4fe89fb021e34ac5ea88b506ca0e3c46f82cd03ea46c4110532d91d2094a994c90f1236221c1b2838f04c64bee2088484a3cb0d1c1cd8453021a0e428f0c21723c934464028d11090d1a3634684ff0be138761cd84491c39465e3578874a2a306fc08e4fa58e26206a7bcc4d710e93c3e22a8c8087b7004c008800f22a227b41ac806b023e0f6c1a38a3b073600b401881e11c0a27ec5028a0717aa3464443919713e2469c1c7848b04820c6c14c899704d204cc06c89f51e1e3de44c8863b1f49470e33a8e7ca32f004c008800f22a227b40358a3b1c0a281c443841108aa3f7a8a8c06b147611548a844c38822036432784c28cfb19f4901515180d628ec00780110026465c4f8841103c20d1c1cd9151090e27d449d915512362fcc5235197801e004c008919713ee469c8aa8a4300d628ec35e88231325469e0359340a32f01ac51d834700260044007919713ea3c3c4c885b50cea390a8cbc10900d628ec0f083470736289401180d90b5a04b445d88b9191a34ac5ea8d7d1c160d9c1c892a1229a17d43268651081a4aba862c63b1dd5130e1b3890f142637c2035c4c3001e0044009806b22d902fe06c91a680d700440078013098602fc4fa8f79105a01a403588290cdd417e0978e4507253e261258e038a063f3252fc1d30636380a05fc011001e004c01884c3017e297c80789cf20be26a41cf90c5149e465c7c489d8a32f130c0098011001e45f633c882913213e263278011001e004c018900f139e0d1c5128a2100463e245ea900910a2408c8be899b19a6224c41389e6a2fb170400980311d62296c38a8c149f13193c0198031141a26644188eb10e8a3e2452d505fa18a293c05f8a5f08ea288408f864f22fa184451f8a470b5a19fc8048d0108ca465c4bc899920be17328cbc033006235f470092fb14a545f605f8a5f07a6004400780130062130c80789cf068e00bc016814d02a24d6407f81d310c6008440d90030e1628fc4cb89a70b460e7412586a907262f544cc50c58022003c0098031098602fc52f900f139e0d1c23a8a251442008c8be89b3136a2fd46918c9d1342245450a91c3132e0e7410d836906ca036c06c84171456) (ReplayFast.packedGroup 6 0x27f469185dd157e13fc5678a670136288c26686cd042621c47d78bc69e23029c052808707320eb4555896f829e0544060811c820719fc4008a0313f62ff40818abf03f335f453380ab0152026c51185031c0217dc92687f70b7216dc3cc879f0f521ec442a86f115b62b5c0da876d21be3c443f74103959e040c31d887927ca2b8a081c67f159e20044fd8d7d14062ff44fe8d2b0116021c35580a7014a02240818aab27d2177c06480f3200a25bc07f814f073249840fc496f900227ec6be8e8b0bed07e67458d7d14ce026c51185f10bee1bc492685b90b6e0c043d88d0110ea041e0da88a082072b3c40089fb1afa4fa49478801140a26844fe8d231a261aac533809b0112021c511808b0d921b3416a810314122084571887f070a3d8c3b191c51a021ecc0308be712de2f1c0da806b1f6216943534103900227ec6be89fd0d56299c04d8a230b6a33dc34f8f1f12ea17c41818107020607e496c53e9958616b474585f0a7cf208450453e58cfe299c04d8a23100227f45028d1319a626847b1883110fe471468087650ec61ecc8eb888ca7c703cc2ef53e18d9a1fe41b453df95c60e1456d4fbb8152029c7dd53dd867e1fb26edc21b1bb6287a9edc7470e6d17b63fd85eca7b33d845a053d186f60ddc0ce93d0a7af0ddc9eac429085601ca9e9c37b06ee1b7436f819d0ace4f461758072a79f0c0c33f918b0b5a06d42f8857d1bbd142e33f88510be215f42854cf585ea33d29e6c71319154f2e41888350ebe102c70952f5985235f492685f10bee1ec43fb85b70b724bd2926cc291afa49329e4c31708e602543e253c78e8e381a9e2c60d0bb94f0e2b481a100e543ee2dd90faa78318e441481bd031e05c29dfc9730c524a1c42a8579036202c40bd8303112e22845e388cb10ea46340ad835512e92f4e33c880113fa281478f8f2712e6268426f84dd250e21548b786a103620c0c5e9505b8c6218a40d8817f20b54ef642685e30db20df29ddc7112773095c3804e558ec639529dbc863067a129a9dad0d70d421a8c2cb81831119272e430833f0fe924ae356875305521cec1f5892b13954ece6fc88351a231a6c68853b190a6343403582f7178d4ebe01580290da14eb6134835110e94eae03089d30ecd4ae636192b8a753200c6038e329aa7117c5e8838f0f32354a9d3c0ed01ea05ca9d0c0db2742317473553a59556005c00c801513514db61a3936ca7470d1c1cd838ea743077c32886a2a73f1e6c595539d96022ca45968b1d129e2c6a8edcb8323b62ce29cdc0a9014a0a744098298a7330c9c4464cd98966336260fc4cd0bc60324099851b157d003e0078c1ea5af003c96b5297801e4a5a3c4c00f0f111de60078778a563003c9584cf1801e33c28a2c00f2289023e007808e811b003c0464041801e0102048c00f0121010e0078042a063003c8184045801e0112537c00f14dd3e9e0078fa68f1f003c3c74773801e1dca7cfc00f1f3d34860078d209947003c6514661801e198260bc00f182d2fae0078bea80e7003c039477b801e1dea7fdccd312ea20c481484b70ca6193c7fd53978ace13c29cad35f10014e4e33c8856a723115442c538f832605c29c6c3a71bed4dfe007937ea71713747934495886e12540cb8378a7131a1c4285387832e12aa9c2c19b03d54e0e4108823132243844c9538184760dda7d4c3a1068e3ea44014f5187863d42951c57125454dfe3cc879f14de269a9bec37906fa0f2c11d530ba61624f29bdc3ef26f307f412952df882220ea5edc4df09ae2f6a4fccc2513f24b7a9bbc24923061bb299bc1070be606b409652f184324b7e1098bdca4c308541a58368a3ef04240964d079a0e173a8d3c0d9192d455638d881c9abf357c6174f8d8eca362e2098832992f137464b8a2e9537103410e836c94b71a4c3024a538b6a1a1c700444d8c7637c20ddc157089a06ea527c79f0fb528960248a24948f192c41a4a438d16215251dc41901aa0db251bd05110a128ce3228f268fd312a425287e910c928be10d92610ff2309a515c4d10d5e1b32513c1e10259289627e85229443193c26187fb1c1127b622c888c920f19e4351469f8b6a19d42f9442d8c9e39e2137c85f102d06a62d685f480d706ac0d6885480d31214019c8330063334c49c402f8c7620c2016c79f0de5008e6698bcc80230bfc008401383fe07d41b2401185e61212007ca27005e004c008800f006201a45198a9b085a27b45158a5b005a293c1be83f9004628bc8fb87451b1622444f840238026003c0088033134e01a4519802f00620df41fc91a7085a27b454d806b1476289451080231016280c4fd8a0717fa2f544438485090e0c8c18e824b071e1fe41ca86f10dda06a4978826f0afa06142aa888c806700b45278a2b14b600cc018856f8e121b7a016c0130022003c01689d884d30d4c2d98974805b2a6c0358a3b234e004c008800f085a27b44028a07110e455424289fd1a4628ac134826f05e600b42b784db0da21b240fa82630d56094c19688e9120d00b60098011001e10b44f6915504d209bc1208a9b00d628ec8d38805140e221c242831b13fa348c5158a5b005a00c41668323184a28bc5298711053915be54d806b1476469c0098011001e10b44f68805140e221c8aa848504d209bc1798487140636844fe8d231456289401192df030a)) (q (ReplayFast.packedGroup 6 0x1c144098ede9a3f0e4c68f827891031dbc561860d158e203444086fe9d2f1dbc561860d158e19fc4258abf288a2aec044808701163a5c42f886315c62b6ca2892f70c82510c7174e978ede2b0c3068ac70cfe184c555884b157e511455d8ce3155e01247178e9715b6168c2928d9d9b3a410274bc0ab01521c3c3db87f290972afc3b78ac30bde511455d86bf0112021c032808b00ce2b4c42593df158e19fc281946b0c262aac9cd801b003a13c42f180ed1d2e40129cdd3df158e4e6c05480a7078e51b668184aca737184c9ef808715a62b1c33f8abf0a062aac04585ef011201940318067200a03dc2f184f1003e3a5e11f8ad30112097c7e6939b1d2d308e1a38c22a8d71afca228abb0ede2b0c42585ef00c6019c52585df28d341c469780f69497007452553df8bde018c0338f870c1a4f148088d2f09e2405600e80f69097511455d885f10c64f7a3b7c76f15a6212c57194510c9e20c45098f7312fa2afc26e8c2ba02a172a425c76f15a6511455d885f19c62abc0458089010e30d480280a9014e212c2578427000a2ada425c39907a62aac1a380bf157d1dbea228abb10962b8c42f81430ede214a425c76f288a2aec044808701160e1456d886328d20e641e383d107a640145578aab068e086c4258eb51856515aa34c0a9014e3844256476f8d56511455d80ab01521e643cf876f15b62b8c43187f10e8a33f455f5467904a1a52a32c0490776078419485a30d4e26744cf8d671bc23ccc13e91330d8e21b2a31c61324953a4e33f85ad0c9e3a4c2f8546185a20b5c246545f8aaa153c354545d859e0cb2901c6832405516e342945988b22152a2bc6ab0dd928861d88a20a8ab3c7c504545390fe2b1aa28c75915b61c3c79e544f8e9e1ab463686cb07f208341bb544d8112021c045882710522b5c504944b8c823bbaa24c2050475511e3ae8e128edf1e7c56d885d0edd5116729944708aa11d4a228ad7181e2b6c42980ab01521e643d487ef0fe22b4c3878866a88f1afc03280670f2a5116043808901163c6ca21c8251411510605480a505460814150543f85460a84102823ea87b132428b543b958e185408154398f4e1f6a9f6c5ef01520294044806500ce4f143068f8709e2007c26286071de23c2440d823f0e264fb2a1bc67f17e63a748205435830a121aa19c0c906ce03cc5595431868e0d9aa17cdc7065950b605580a90e8a1d3c3f78709159d50ae325864917cd3f0e2818fc2a8531d147e45427836a17caa12c3f907322242a11c2a3046a0e848024e939d26261aa10c5ad1e4d507e20a941d8cb220d2a0dc65709b2172aa0cc0a7014a018c0a8814f018203eaa0bc3a707294e661909398a82b1c2c40b54138f4e27faa08c4130ec22242a07c76110660b3c3ea51c78afe471a62ccd7d18b15036117837ca817115c6a64d0f80920eec6874d71899a35c2a04cd5d22bd501e2008832a80b104c24245718ae215fc3e9540388aa2fcaa00c7a7178d22162d68d7d0be6299c04d885110aa1e9c3d281b511094ffe3a38e68a7fb075c35153fb8c7a28229fcc2d109094fde4008c070d994fd67118d90a7e71d3c3654f5181520294044825f07560e9c1d08aaf15763d4455953f18ec620c29f7c64910614fb612f8298a58318a4395885092db25b42d2412b82561a8a6f4c7591bd139ce3a48e72a4cb19144184f4b8b5a3d2a91dc031090d432e6db87ee9e7f193c7834f239f46193c4f08cd31e0d3c462d184dd0fa64b043644cfd8c9e37aa4c2c0c90265212e05480a50482092c55783d10e360a8223ec0a7014a021c4b7410382062b4c23e884b0e122b6c3868aaf1e2203fc55f8a67014e029404d8a230212043408583ab1556202c0a7814913fa27ec0648d2b17aa35f44c2867f231233f46b78bca930b0eac4c24d6f88ca1e9c42c49858112021c0458351048625ec55d83c524764012425cf1101fe029c0528089010e022c567867f100227f46958855130a1fec1c181091af62aac55d814f02920f141e780c9109640124c2cacf100227ec33f8abf1e2235f442a8851060606d4533809b0d1a22165e38a671446042c1c3926488fb2afc0818ad31e2203fc4c2880513fa32342f3808b08fa2b3c791867f110a2b0c42887990dfe35bc28a488581fe029c05285ad09ba221223ec10315a63c4407f8985100a27ec6be847d0cfe21443cc8f3f23c6179c0458f6d8a2a1bfa79fcac30b5a3fac2f8447d88fa2b8c55f8f1101fe261440289fd19a602ac054863b10621d1433f88510f321fbc9f28ada88fb11f43ba877f1ed911f678880ff130a20144fe8d2b191a0224043808b0db61b74266820d2196401479f8ac308fa03241b4834927d7208c55b4f3f814e02942d685cf0192036479f50cb8dba1b6c26680ff014e029411790cb158616b4442c5cf0192052444250cb89d62634076847d8bbe432c23e4985814e02944c24fef899a35c44184f6b8e8a1fba788cf6b02062b4c2f3867f27d217cc2fb93eb13f621445ea88551e223fbc12085eca7d7179c78888049ed73dac33f85f327d325c45028800a7cb18ec33f8eba9ed719fc0818ad31ed6021c044808b0b6a28243848adb1cc23c027b5cabf02062b4c0448087011619fc400885113f635f494f85f70be61a7c8a687f70b722824561885506064f9455787111ed54f9608188011e46) (q (ReplayFast.packedGroup 6 0x29c05285a300462aec1e9814f01fe206c3858ad30f3e1f4c4f1891b068e0e7477a40239e5a008c4f04cfd8d5633f28e8c6110239465e103823a94af295c20f4ff78c76193c5618f6981e6178a7a1c411258e4b4a615cc8d1a4630aa79ecd231a564aea717c487091a0bd41964e1b868e0e4a70cc4dd0c9e37a2442c105026111f6533809b144604140808bca84db1ac40fa86ca83c71ab49ff40d19c5e280c67489fd1a56022c044808701a240141368adf288a2aec04d8a2303c62aac1dc8885155e086c70c87f70ff64c9c9fb836506d23ad416b8553096e0fe406a8061113211f44a6890915c613843ac804923a240ea70cc08b0112021c0689005110a2abc10d8e2f13fa334c6918a670136288c70c8ae320524ab49ae8f15112a386c1a6887514562afa70dca23013609b456f808b0112021c068900503c62aac1dc8e2f13fa334c70c8ae3255a40a46918885155e4d7444a8f15043634ac533836912ea032c8cb4e198116022404380d1200a221400593ea910b09b456f88851c5e27f40458089010e034480283491e7a1aac4ba89fb1c36078c5558d2b0772385c7ff8bd5124a299c04d845f1e262f441c8904f0cf2408c3d48e19178e12dc68488f927ee06bc94083ee9e7b09b456f8e2f13f6221470d81e3155627f4695808b0112021c06890050772385c7ff834904c22f544928a670136117c7898bd10722413c33c9023178e228468488e9035e4dea70dc6831e2522160458089010e0344802826d15be078c55583b91c5e28144d089fb17aa280c6d09445157602a40538ab710462b8c44286831a1a34dc6b48851088e2b4c3cc87a515b61c4479e889107f212943808abf048248ac0928e1a910b09b456f808b0112021c068900503c62aac71789fd19a6208c57192ad205227ec5ea809b1446234c3b18be711093b9e3d98ee590a60bfca2b48858772299c04d888491a740a41dc8a670136288c418865317ce22161a3933d2675220610e82cf06c9166e2cd87a52599078ea228abb0116022404380d1200a220444283471586047c7178a05134227ec5ea89fd1a56348c1368adf14ce026c51183a120123b941e78aaf04360da406d80d30b8e25d48c688b511a6043c0f192a11a6e2f1a772c26d15be022c044808701a240141d0944515760d1c71789fb17aa27f469580a9014e029476f820d04362abc14c8241071e0e4c22380ff094a3fdc0a34885958638bc4fd8d7d0cfe453468083870b5a19fc71789fb1afa27f4533809b1a0221444ba86ab0d5a22149e748818116022404380d1200a09b456f83a11101041e33f8d7d14ce026c51187fb069a0d2c680885118b217cc43a8303020d22064408e2f13f62f544fe8d2b0116022404380d1200a09b456f9445157602a405380a5068e3b7c106821b155e0a64120838f0726111c07f84a5028e0fe4a194edf868e02a405380a51f520da41fc80c9094a3da40a348819102183c563867f04da2b7c71789fb1afa2afc8c485c1023e28144d08bd513fa34ac0458089010e034480294451576299c04d8a23079e2abc10d83471f520da40c3920b01be22ac4568be104860e3c23284672409220671789fb17aa27f4695808b0112021c068900504da2b7ca228abb02062b1c4638ee5068e22041e79207155d220605480a7014a053c0a880ff28663b9c1c840d184da2b7c0688daa8edf10247a140d1810e0224045876f15c63b7c3208a09104a1dbc5718ad70e9e1ab44408ac31dbe18ec691826d15be39a436480d1251d3cbe26686c89dbf334c3b78ae3106220d477787630eca0fe456b8e2f13f628145ea89a122de3b7c1cc8f2f289a2ada797d00914ce026c511924317a20d3c7099023122d3b7ea228abb0152029c04480870116129422388551d2f19e4a214e2f84da38ae4008ade910309b456f876f15c6511455d80a9014e22042108e2b094a0e6440289fd19a65132715c089010e022c22388550cf2340e4148a0891031dbc571826d15be2adc7ff864f288a2aec05480a70112021c5e88f1308e61a0c4408399094a0fe4525cdf31069220622f834f0c9e09b456f8a670136288c40289fd13f6334c4928bd51062490c91290230ec6223243cc823103e2adc5658ad690970f14971476fa88a2aec21b876f288a2aec411883d1d411dbe35f8879288a2aec04480870116213440f882110c22b5c5048f2f15b511f635f88790e8a213440f88611c562b5a136c76f158617bca228abb0d7e018c033884b1102292c2ef946910be09b457180f728a2340c2f383d308f9340e0458089010e401435f85ef158e3e1c9e280c9099a4fb41a38aaf043644a4643c39d190d09b655f94451576218c56d85a31096217c571945100ce1afc2f7876f158622041e38eff10362aac3898aaf0092340c5638f87278a032426684f1226614444ac89611bc2181c69188c313c603fc368886d04da04ba681c3c70152029c33f8e2f1a061292717c4211e262ada440c76f1586511455d860d158e22041e38e2f0152029ca364e2f8ede2b0c3068ac71c5e212ca228abb110230d457194510cfe2afc04480870116218c56d92f7104a19045044e8d8152029c0448087095a3a3425748818ede2b0c3068ac70cfe184c555884b157e511455d80a9014e0224043808b200a3a5c27c888119c62abc10d83b5009204241a38d1f0482) (ReplayFast.packedGroup 6 0x2aac308834728320f4c55d841106ce03240a480ff1eb520e67a88adf01160224043900500462b0c32780a7014a101c1a48839142625f44878367019203645558f650b5a2b1c308815107aa002a7b2c349080e0d9c0698c2f041a450c32780d1159e299c04d8a230b96133436f8719157e2abca0d84cf23cd3d460118ac31e13193c76d4edf880e29da745c0d9073e0d9a72ec401143517b61e9806301f6029c05280870bd9180e1cf8eb48bdb50648e8814680470344567860315be008c04487190bda02a40528def0542510412f4def81a22b3c38c83d115763a2c6bd4d9d81a22b3c38c80a9014a37ba469c67319fd180e6ce85ed15a6022c04480870c0640145558e0513fa334c4fd8bd51066105c66e88d29b3b17b401180d1159e39741148f511e12034456780231cba08a42f68f51041a022c04480870c06401440289fd13f636746958bd51dbe2aea72ec08b0112021c30190050bda2b4c01180d1159e02a40528e5d1eca0a8c38b8adb157e168c1d0879f25993d961cc83cf1576200c208834713fa34aca194e5d804639741cc8f09879e2aec6cecdf90116022404386031b3939762f68ad30046034456780a9014e02940a882a30c1e1c5c5638abf10022b6c28189fd1406168c6698da10a3e00bc72e46038046034456782350c063c160798eab87920dea301ceab100227f46698603005e1772301c0d1159e008c11a8eab0bda2aac40089fd19a63c140648a051a32022c6ba883307f20ddc1cc83c31e122aec0f0812d02122b1c6bf86029e0b177c1be863b07f220ea755c0d1159e008c11a8eab0bb20deca12837c9d5703445678023046a17b456986df0e2e200456d8abf1406168c7998f04982303cc30d45ed80460344567870d0bda2adc6088adf1d163c4a6f7c2351bdd361620388329823008c0688acf0e1a02a40528089010e022c60883992845304601180d1159e22449a283f908022acc55d823512b70f0c1bb45ed80460344567870d0152029c0528089010e022c755895b158e304456f81030c3604742f682a3028e083411a80c9200a0e846c245ed8112021c0458399079e0f242f6889098230344567808b0bde3d942f184eb131a14546084f6581a22b3c0318f650c26176478e80f69ecb0344567870d00c6332464583d501ed256e01180d1159e1c3404480870116179c4638829141240e43208df512b62b7a755c089010e022c75585e7118e20a450490390c823bc46fa8ade9de33e1c0608c1a9d5700740688acf01162b1c28a867f1d5637d484d8ade9d570224043808b0c82340a745c5ef0ce619fc563895b9f0e183440d8ef11835166e22a93a280472abc04d8a2300462b7c2cd8ad304960eac40189fd140627ec6698ce917fa2f5475586f10de620cc41887f912b6194c32a8393071e2f9c0da8e8a9d570eac4018a0319d227f4669824b14ce026c5118831201220cc329865512b62f9c745885110a611949524e8b94ce026c3d987b1178d256e16982cf04e917b655d84112009166e0118adf155e0eac4018a031e6627f4669882d14ce02a4053809b144620c480488330ca619541fc85ed15b621942cd9413178e2f9c19284130fba2aec34c8eaa8bdb021c044808b0c8228241fc8adf155e0eac401900913fa334c0688acf0e1235ac56b8c1f12b62aac2f68abe983f2f447b2495b905a03445678a67015602a404d8a230f321ebc44987f30fde2acc43380f31fee0f1436c837e8bdb195432983ab100640245028d19140636846748a670136288c02485ed0f5e1eb45e38be705a60b3c81d45ed8c76214434c869b0a4a307c293447d8bda39f2011c0d1159e2abc745847d15a61c2c01184f90dfe1e64306945280472abc745847d15a60344567870b0c1a2b1c55f80231556012433f895b0a46133436f820d075241044c58ce904f221fc77fc241195936765e6900492b719fc6ce447d8c1a2b1c55f8023155601242818eff15b6168c4ad847c9dff03445678abf0c1a2b1c2818023155602ac0548089010e022c38a8eff1576218c40b87f307320f1c3cc824b02124014379834720af4d9c4e04eff957e008c55585ef07760784281804914ce026c511867f25ea22e44ab81332512148a745c0d1159e2abc77f8cc915a63a2c56d871510353a2e55f8023155601242f785a308fa37848998525099a3a2c9e28ac688fb168c23e4eff955e008c55580d1159e2afc044808701160e6477f87150e162b6c56985a320ae2aec1e39005042211f64f18f048423092c1a385a30092359c48d8de104f609e41c991330a4a0c7c10884b30a0211f282bc5a30092026c51192069dff0e6455f8aaf00462aac024809b14463bfc56d85a320ae2aec903c1e106523cb44f189e913d6359c6f089a1110e09ec13e91330a4a1aa4353848d0916076c17f82d30aa24aba82bc3c7155e008c77f8adb000a2adc82b879d1db1415e55f85a300462aac2f787d310fe278c5638f759bc2415c9e24eff81a22b3c05580a90112022c77f8abb10c631347ba4eff87322abc55f8aab00920224043808b03c23bfc74d893b1e36489c851cf6514113bfe2f78133026203240848f87158d008e2f780d1159e0224043808b1dfe184c802802315b61c5477a8abb179a10441d78a13121e177c1a394329deb218c8514023811602240438eff200a184c0688acf157e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b6c2d1875f0ec24d3441d8e130d0a245c463ccf52871002e1ac8089010e022c463800b156e2fa41ac800b156e008c3a280d1159e02ac05487ef0e122b4c55787a91db12abe044808701162aba5f4c799155f3c7c68148c780461d140688acf015602a4044808701161c5c3f787991e3e307c50443dd9002280c7998be8814b034456780a50db608462f681f9835a2b6c56b879d0112021c0458e6117a219e485141038c220f3440d40a78116007c10285150e0902960688acf014a2b1c0538adf0e2a1c643858adb155e2b4c28185a314ce026c511867f0f3e49344cc89df12ae44fc35387db0fa6149428f831f06520c942a9804917ce48140d58858814f029456380d1159e0224043808b0ffe029c386870915b607e456b81030c2a186c9f28f69200a002c4138ab683f331fc56341ad81a22b3c3a2877519b1029e56980a5158e03445678801140627ec5fe867f03f102960688acf035a2b6c38a871715be2abc1d581ad15b617b40688acf0e2a2b7c3848ad30e2e2abc1088ab30dc208341ee824b196a034456785ed0dc208bc0458067014a03fc089898d100e280c4fd8bfd17aa0e4c3fc834f0de22adc27c88271052150426540a58bda029c05288c7028e0f1455d8807140627ec5fe8bd517ee1fe44bd4bf78de213e46de48c781a22b3c370822f0112021c04580c901e60394561898d100e27f45018c8d17fa231c37884f90a36132c30585d30c6e4fea463c7f70d663a9456b864f103e2b8a1eec0d1159e17b4370820d15be2aac024824b196908460d680d1159e2b6c38a8adf100e27f469585ed0bce231c1a3821115861b845fb85e2842303445678adb0e2a2b7c3848ad3100e27ec5ea8717155e092c1a38393071e06d44fe8cd304222aec61a8ae30c9e2b7c57180231576111c1ac8a67014e026c5118465205220d41fc82d70fd2320c08f83dc986b21840a145ed81a22b3c3a2877f19b108460688acf15b61c5456f870915a6201c4fd8bd50e2e2abc1258bc2835b179c46380d1159e0224043808b0b46041c56f87190e164f145578ad3042224ec4ce89e3035a40141ce8da715a6092c0458089010e40141a385a301a22b3c2f6874500462b8c3ba8ad70f361f4a2f6c08b0112021c8028ac301a22b3c0328beb0dc2006c10687a10bda2aaa3d0c04919d63ad20d6cad3155e179c46393c51586034456785a314ce026c511824b1b3a2aac1d480490f422aec61a8ae300461d7c3b0864f0e8a3ac435486e1035a07741068be704f223cc62485250a022f1c3d1908c8f430ea4533809b14460ca40f08f2d0fb6389435494610f421e8c91c4d9d9b3a369e55d8329149d36761e6879f10a62f442238fbb156d08462f388c7020e2b7c9e28ac301a22b3c3858ad30e322abc05380a512fa3ab41088d9d0732092c1d183a915762aac61a861115c60544327879f01921bb43fb85cc9b3b041c56f80d1159e1c6438585e7118e4f141088ead1236359c4be85e7118e4f1456180d1159e1c2c5698719155e092c6ce8aab00923a2413c8abb041a30d43708ae30e8a008a6cec0d1159e1c64557870b15a6092c05380a5079a18440a8814f019203fc1c983950ff21fec1a784470de2173c55b851b1f763a2455d421192362b4c55780a7014a02240438063011640141ce8347049608441c98aab01fe18440a480fb0c0e007428b41079b52041a66cc02315c5041e08385a30112021c045887915c61d243af876115ae2094504867910774d344ce8a670136288c7b186a710a22f9c035940090730224043808b15ae398433c93e6897f00740b8410793c6168c01187d315c6207c8b04023820e2b7c01184bf2875041e41c8107078e20ec56d88631d1920ee55f8023158612fc563864f0b4620ec4ce8e6c9077168c0838d9d155e12fc5638839078e008c56185ad0c9e299c04d8a2312fa34a42e6941b01920de41fc883b142a285c79989a110da1f4c75886a9064a0bdc8e386810302223225fc839020e008c561864f01a22b3c53380a7014a026c66c8adf1b3a0f1c5578abf1b4e12fc5098a15142e378479989a11c562b6c2d1886d1d621aa43e9832505ee19cc2b881ad178e39c40248aab0c220542738c09b1446149429384f909b22f9c30081dd1d8938ae38a8c449b4f008c56180d1159e336456f864f105a022404380650116019c0648da7097e284c4be915f0ba6282426688250dbe1b8438a87929b4f03240118ac319b22b7c0838839078e2afc05480a70112021c0458375095e218c25f8adb142628542d1897d1e661f4c8af879d1e02282266ccdf3097d20e641c84bf1426344c76e8abb107212fc50c888719a60224043808b1ce22b1c78d8455141220a455b834f0802395c76291949073041c0118ac30c9e20c45098d131c562aec6ce83a3155d041e08380231586193c4188a171342284c4be88390732022c0448087200a008c561864f073e2aaca0c8611157e2b1c73c867f212e3a4a41cc08b0112021c80283a115bd12fe0118e4b1585041e08380231586193c6ff410780462b0c3278da710722adc0458089010e40146948f5100462b0c3278ac71cf216b40688a67144620a482888311d2633645068a17020e23644d084bf1cd93d4641c8ab701160224043900500462b0c7a880d922be340a7a8c90f1ea22b7c0458089010e401401180a7014a) (ReplayFast.packedGroup 6 0x328a330c00b0cc130860058c20982f002c60b405180160142606c00b181901ce00580728ef7002c3bd52c585ae4d8295dc5b10b662fea95bc21d184a0b5c1b252a78d561b22952c00b0cbe196c03952a383324b8a903c0f3240d4a5e35693f29cef002c00c8e76a51f1d3c563528d801608d496486df0ace4f42944c45516ad49366148bd5215648ae3fc83929eb70e9c7ad8802a443002c9ea520780164b8c1bd800f240b0b9c8f9c1a10881479e17582e906fd47669138031280d474607783c506f1464e3278eeea2c3002c00c9220a2ab18148a2c0c1023143de22a845f16b6403c5a34d318a02165c2924477873a092c355821b0d9a26ac4da8c2917aa23d448a94570de20e3c1c9937704ea0d941b4857d036a0b3c23b8187122e34c2874c31504b5437e0058017002a00644c950bd915a22d27cdc3d11f4a2ca48518b2d1032400c42f8f9aa157092c37850a387a2218c8aa509b8b12132429e508d8e261c025e9cf1f0c7a16bc3cf8bd29b3b07146ce50398e121c0280ec4dd0a3d3fde02585229f771a145e34f9b964e0e1459848e591ca23727b4c24b049e087a7b2c413064e12127adca07110e27ec5ea89fd124a334c200834f19da501c919904f07d20f9c2aa817f0e92384c00881fd23b13d5e317862903664d5a7a8c6ad17813cd608b808c8b0316048f94e3f88be0d3c71f4f2988be0d3c1cb4f218b5a3b02088c11101193c060028b1a9dbb0e1459640bb8176056a76cc255053d3b3e08b816d018d3b163d48b2a9d43140c74bc7a91ef93a364a1885510a218a418185791bbd3a263568f9a9ce30d3c58d4e538cea1a8271dc39b1c7538de2d68defa15620c26f5cb3d04362c0a6e5cb1d163610049ce4dbd80da19c26d3cb430eb22cf26cec0c502e135ae58e8ae71636354e1d292269a8b13747944d038016005494b4ceb96522d4c5108af699b32cb49cf8b2897bf16c410a8bde992304543024c3583c24c047044a2781b20ec45134c1f8016005c00c801513e12fa618a808b8016022a5edc34f1aa52b8e1308004817f0ed405f4adf8e8e4b1256dc47525d52b5e1d2940295a71c9c80e47c38ea638da3e0c00b032201ca336c7c1012e1f0a334c66900de19b2567c7f927592b1e3558dea95870ebc9824abf80524bc255dc02917b52ade1d192da956700f496c4aaf86b20012555c02921ed299e01d90de94470d2464849f3876e4c9a46ac09f11a9263652890e890731ab49ed44c38762130a3e3c3af25dd17be3c0928c8bdb1ab49e343dd8f764eea15cc0a32545080601e92a483f312d495b41ad859608020a1c30d2325041e2c4943c81a3031495340ab8016005c00a8019134d02a60058017002a00644f940a78016005400c801714dd029607380c68137002c6a2408b802e4512044d16306d1021e461898280cf193c649406387f203241bc400b80162afa011c39b1d9d002e0318adf004617b405480ab01a22b3c38a87ef0f32002c7ab40658192174a031c00b1576018c3ff80230bda02ac0548867197a1fc2031c00b1ca62aea011c00b1576008c7298ae28047019456f806315a62b6c3cf800b15760224043808b00462b5c412882714122adc33c8dd880cb041c56d406381a22b3c052806309d607e40058089010e022c2f7870b0dba0194434881f10421f1434a90950e0214541028ef1131901960fc80d1159e018c38586dd014a13ac044808b102e43ac28a80a70e0a37bc12d406395b6168c0528ac3099a0224043808b00c60f7457140638112021c0458821141219e42d7863d2179002e05280d1159e0194033800b013613bc03185ed035a1b4c3c98ad710be43ac6e58ac680c7002c0688acf015602a4031871510c61fd2031c00b0112021c0458adb00c62b5c3ce802315c6217c0a1882127262822011c7490045018e045808900c62b4c56d879f010e2094a2a4211934221e2031c0a500ce026c27780d1159e002c044806501161c2c36e80630036209c10882b9104a1e6429e874280c70344567870b0bde018c4c6822f014e18347c3881b07a603da108c0a500ce026c277800b0bde021c04588250d2a3bc4a29409b8422034456780a509d62b0c00584cd0112021c045809b10c6217c56d8ae30b460f76011864f0e922b5c4128a090b5e42ec43c409b803e0344567800b014a0224032808b01360f7441c87c70e16205c36e83c719c608e241cc4c7003e02240328743104e0ae21eec00b01362b6c2d180d1159e029426284cd0112022c3e2909515a60f7428f85270a062b1c80890191e6a2aaa1eecad715b637844f188391f462b8a04dc0d1159e02ac0548f208017002c55983dd15b6026c43088231d41026e1ee8adb15be299c04d8089010e288c0458ae3004620044fe8cd3155e2b5c3aa875717d2214c42886830cf228244148ab717ef490c8444be980461e643d4942d15a52abe56f80d1159e0f7456d8d6b15a6200450289a113fa334c0118a67013602240438a2301162abc42887b3104a282432088350d460b5c03593b4955f0224043808b1d2d21e633c86410d410f760838ade80172b7c00583dd155e21e456d4aaf95c6034456780ab0152022404588610fe21fd4384881f0f9121e643c8ae287bb1d142f681ad15b62b5c2d183dc9077323473c400b95be008c533809b144620044fe8a031a26334c79990290016)) (q (ReplayFast.packedGroup 6 0x53143d48b67187e2e12995c00516822cf45a38b4516062c6c3a7932aaa972ebc3d48ba8a943527c1a395212a9252845479452aa932d0459e8b4527522d0aaa3c3c906f155162af85a8847b08f417655438e261b02aa0c015004113d641484f4aa7f092c5f15521976e0e6c5ac44f589ea071c53944f589ea5482a9ec50327c954ee43087f0aa23030ca885539869e16b49aa5537868e514a739cb7b176a2e242d68e72aa6b52dca618385298938c65d08baf1c622ecaa99ca8f106554c65d38385176129ce27984f7003a29caa97c55f09ed54b603780710881543e414950eaa472d442088b26aa1f543ca938017061e026ca9186d7041554ae5d38b4521ce2eb2a94c5fb0a294fd65b68baf17522e2c9fa8bb2aa4f073c0e38639104a3dfaa91c8252a4554964348818aa47543c7bf8093003e006c278806f02e254864698638aa3b2a3ca8e8ba0aa3f2cf45ce8acb173554765d787471765546e9e98802aa33215442994c30f3e5312a8bd0912a2b2c5c5718b44aa27073c0e38638aa2306440b8550f812a20a4a86c09708e5542e38a87192a130014a83cb39167e314c5a15505800a2d1aa81c005167e498c5a04e33974238cc5d955018692360a719ce33175d341e6838800a9ff05340a7819701f553f635986eca9f72cfc5a98b2922e62bdaa7ccb4316ae2cb435e8afaa9ef2de42d68b86a9eb2ce42d68b36a9e732045d954f18c9e2dcaa77ce991ee63ab436694eaa9db3dcc75694eb1d3253a2a75cb9b17022e645b18503190953a63668ad31656086c5894493892e124c3f854e7975e498c5d454e590a6537ca6e802915a62b5454c8b55247e2caaa71cbad24c62e9aa70d4dd10a5537e74c885329ba4fdc904d209175953765cd87a91731536e4008ba6a9b32eb478b8ba6a9af20045cf54d58682219c3f854d387964eb2a60d4c11765534692f94bca99f0f2c1bb54bd951e2e945d58b9d170e52f474b447797422a945708ba916322cc41a38476a99b530ca6494cb8cfe2e2aa64d4c5070a531e33f8b80a98b19fc5c154c38cfe2e1aa60cb8b18a62ea2a5fcba51e2e2eaaa5ecba50a062da2a5dcb9b1e2e2e6274cce9917361acc5cc54b9975e3c5c5d44e739ce62ec2a5bcbb3171631fc5d74e73975a39cc5bd54b58cfe2e22a59cbf5140620046078baca9632eac5ce8bb1295f1ab49fb54ad976639845d754ab97022e1c7198b849ce7193c73954a996622cbc5968b2b1642529e3278988a94b1bec10554a1a9422ed2a51c8310c9e2d2aa4fd49f165d52865d98b5b175e2e841d993a8a93f2cb45958b27176e4ea2955c55f09dd448695588d908ca4482a4ec76305ae223297cd2f91345526e0e280c5023952664128baf17661e74a4bc829292b2f445a354938cbe3e1aa48c7470d5a4ad2a47cba90c8a2e3a221c06f00e2110aa46c21b075e09e2a45c23507860dfaa44c1d70d46521e0db8130a90b1d647345483867e1c441504bdf984e473c2e98bdf0b9511f64c3891908f952063f887eb060a0b6438b8340a8ff39e42e585af16fd4f6e039843327b53b661138ed8a8fb1c5c946435786ae2362a3dc255287951e637f87070e1a096aa3bc70d28eb08a460a4d719e6636843e98d710a3d51ce30793e2a8e3183ca3680f30bbe15947d392c728df08c41bf51a383be07848d1546d81e646c2a35c70d0e0142060aa9080a19b0ef48664f6f89ba3dba961ce5b0e8e4b0aa34caff153e2ecaa2ac52300922bfaa29c4071b0a49c41f454518fbe1b72a26c407202551162f08a8301ed510e2888044a8831044243543d8e1a1c12a1dc1d3140a50e64d086a6a8670c243f8542d9f4e21327afcf5f064609f2a15c7f30fd60b941a0542599d2368413d8525063616543f9542391c22252a0cc5110a26005402249f78032005400b89f6a78710048f493c31271500e0cf80f8868b0a8414f82e1068950067cf80f900da08ea68dc3c10092202c68d812ea7ff230c50c53f98782012465a53f385c20d0a9f6c5830a294fae117837aa7cf0dec1bc8a63253210ca472c23725b61b8217cc1f505f20b1c47253e58b5a3dea999c7af26654f7e38889caa7b703bc1bc53d78c8a18ba219c435086601ca008c411002212141b2917704c6239612988e5044148fe208893b14264bec2438bcd1be20b449d88185247d4f562428d3906c94f4e1d683a715d542ee31e84dd2176394a9e8c2dd05790fae4368fbd280d0d561f783eb06aa0d5c205840917b94f3e5c18b810f3e0e145c58851104241429e3cf1717094f0e6698c6aa7770ca490953ad844e0dda673ca1f0d56339a9cec74510dd49de4fe8cd30f164e7493b939f8f4a4a2a93bc463246649dc48b93caa73b1e2c4fe8cd324662154686868b122e2f1ca1593ca9eb711247ad539b87422c8a9bdcf1316714dde8288ea2a6af08bc002443195c62c2a211c425084601ca217c431085e01ca99dc52d11194c9e5a690511af54c161bb8ecb06f9427e380909f0e09377e4298d0d1bbd4bde16b93f89ebf0b4c7af52f187460d44121897aa5df0e641bd90528017002c9e152db80164f4296cc00b27ad4b5e00593d2801f002c00752c780164b5a3c4c00b0f111de60058778a563002c9584cf1801633c200bc00b002d005600580148033002c00c4fa780163e9a3c7c00b0f1d1dce00587729a43002c6904ca38016) (ReplayFast.packedGroup 6 0x45eaa72ce9910024f4c4fe8a031a26348c5fe8f9329ca213c22f86eb167d56ce99583df06f156c610d8b3090ef2d1c5da8b1916b60eac2248876ab5f11245a855ada96620d47778f9cab571c5438595a990a6569ead3879f0f3a2e8aad3cba50f522eaaad2c3c706f1568e38a84f0808f20a402355a196aa1d245ab558b973e2eb4356958aab3f0e84593559d975a2ec463f8b88ab3319fc5c25159a2b22e02acac7af1319563e93194c498472e2c5988c2315fd011e4128046aabb0014a81cb0316362cd459f8b3915d2380e125867f1c05538e2ea8dd0a89b3bec8c850df90fe2ce26e5c00521bd234e6e58b3088db2d1477d8b2e85330eac5ec404791a6011a11ed59b2ada20c209dcb7d0b5a2e2a023c23d0dae011c2b2944d003a131427588212a0604ec38587192b2a558209dc8210dae159431d8447099a5654acc872329c6180430581cb08da543408c8473013604ec1e783090531538ea718df32aba563cacdcefb165a3c1c59555998c76133438695670c16072c9e4950d01361c1aacad5892b2a11b2a81d44d008e208411e84eb0dae159422387170e12540aacbcec517a156569b5843301f20f141bb558f96fa50845c555038ce2540cac4c19f03420df2a26c23d008e5624a2685d5088e563ca8685170c025462a86c0952a19563e2ed86d7088e1c34236936b2b1d513602395890bb608f436b84470e2e1c24a81936b08d93ef65d68bb516d62e9c5d8944d1f7a3e8aac9cb3902122ba2ac8c433291556266e88046aacf5454002955d966e53d4793550f966e2abc590423d904a08f2a6fc40708022c7243bcb4717522ed443b8b18a9672cf46768b50a867159427b85d50c014a1621983788d8310cc1bf423d91a608f2247c317286508f63609285008e159493495670baa180432e92a50c76111c26684f1003e08f4a8793c92a8508f6160871b08da0cf443188191a5e123c11e46c1808e159493495670baa1804266865d250a4a94278801f0d82551404a84728d830b04223885508da1b04a6194b30cfe52aa360c447067a311ca6f87110d814a16023856524d2559c2ea86010cba4a9431d8447099a025c18b8313061e0c24aa2870729be11b4942950faa3a543ca60528590c64a12a6fc4470e3a5574a6f9285041a5622718c56509e136aeac58dab2a3a38c2ac5cb9f176a37a45d85567808e159427b553190be4042a87ce991062284c7b986c929c138c66918cd3106238c29fad22106f9011e412804699632e7ca988bb4934f0eb457a413d93ce498c4d340479052011a008c0130021011e410846d2ace011c36b950f27ea13ac276813d0e1611cc04b808f0a2e3b3465886971f0e1834060860699631c2c959950a827b111c658813ca89b2d145d68bb517625134597413d808e1b5c23693f509da543c27595672b1611cc0478ecd012e3dfc1848313088e18e40a994530e1a04f2ac7c0052b1b2d046078b42ab17011c9fa846d0dae111c38b87091962562a766c4331d99562eab38473012e3dfc22393a90c7217640a9936b29cd562624882ecaae32d9c5898ba3170a55c457c55398e5a0f9a9fac46d008e1b5c9fa87150e161c644699538ab0f2ebc5d48f611631561641a864f16ee404c5bc5539aace11cc04b8d751efe18e4a88936b2b064d569aa953916454d561a38aaf168253d459f8b0326aa2d0aa9ccb2d16362cac5908b012a722ca2ac1c60b0c021844068557596f62eb4aba8bb4a7eb011c23688d327e955fe3a48e28a7eb559c23980971efe0c2418986d7088e18e40a9951126d6560cabf813da7ea1b5c3918d750c161804068813d02760a62abfcf7f0c72054c38b94e7a9c642444fe8a03124a2ff44298ec5068e4f646c194e6a7b32cfc9ec8b02a7eb538cabf93f4ab071c2438695810c72054ca29d50528a6214c40089fd124a46eca808b410f3a2d0aac0c55b098e13baabfd57f1002514e5a28bad17622cbc1a4874928a555fe4fe8853124a3364a808b3f0f3e2d0aabecd9d0c71476e8ed8b0aaaf710cc1be5579968a2cbc1a483e8886310c459c55778d7a2bfaabacb6b174e3c8c5d8557381d2031aab8c503220955be8fa8a28aadb2d043a48b42aad753d459c8e7d15d155a65a68b4916a636445ab5567812a3dfca89556586920fec1f45561aa0a55845578b372ac72d0459a8b3f1e462d0aab0cb2d16522c7c5958f231641315e62b8a34aabf2d549318b52808f20a4023555d90ce1fc438e40479042011aaadcdeb163555667b98ead0d9253aaaabcb41167231fc5a153a9a75218e2762cec51651011e27a804708e555565cf8bad176a2dac5c48ba71d431d3c75055538f52216aaa8c5031ef9553e3a78890aa4f2d0c76f8b2ca75354442ef404791a6011a27ac0952a4d011e27a8447012e024c18b831306123dfc31c8047275211b2aa6c4930e0d4ea67bf86392a22177c9d48f870c2620344098fd1095e064c0b8801d0a2a1c1ca8c53a982a6133438e872510ca1c1c26284f10a2a183c7e89499151e535c22184af073255249d49537165d4ea65479345165a2c9c9d48b2aa9af0f0c1bc837b07f2083461fca8f2a66284c7b98d130da2535a249c4c50a29011e27a80932a22177c1848313062e025c2368447099a55143f88493101a12441bc932b0e22538c4008a031b42215442994df041a0a6402380510c1e))) (q (q (ReplayFast.packedGroup 6 0x5514a6a88670fe25204171820b260a023400280a52a05539e049825d02a605b4046820b27a24c14a73952b08be4154401962f98ea4f62b16c00516822cfcb15cf55167158a604a8f7f012613bc03882bd04ba082c046816d0c7219ccb13d52b2c4b20045018bfd1e264f62b10cb470c9e2cdaacecb3f294b113c5a942d9904a02547bf9453051a0b64386851719663646a9595a71002280c5fe8bd116822cd459f8d911685514e0e6962085b3209404a8f7f008e0a34a5284ed0dae1c8ca29959d0d2618e46e9816d038a01cc046860b0df6219416c82dd04155676391809509da124cabfd59d1002280c4fd8f3317aa58945a08b35168e55fc5a15625800a10cc425903f17b5514e1468047104a529439180951efe13b4b0e86930c72374c0a9816d038a01cc046860b0c0a1bec2ec95dd000a576ca2954a5812a3dfca52870d0a2e5894ad3951908be437ab12c6930c1658860e28638a94b02547bf80930dae133439184ef00e20d0ca5288652c4219cc0e18693095612b4739844310020f144fd8d7d2c473c4cab55621812601c415e87230c7205b40e2808d04161bec3058e73100227f46698865012601c41a181bd095612b41fc844328ab0f14ac29454ac3f2d145d68acb176152960498071057a5874349863902da071404694a50c1558767c994c32c3757343ce961485b318e46e9816d037a01cc04684ab05b2082ab0cce611685585e5129121114a2282b0ad5d31cc6437ab09ce9f1325584682a960f800a583658d8b331f26104422a93b28fd32d145d390c117610a5e3f482970955582eb058f92abab0d3c1d595d4ac175314a6195190f3e574c22796098cfe2ce28b2d16516ad581e3399548ac0b2f445a24d919b222ce2b01c3e703620572b00cb351e562cfaaffcb1f1e562ca2afecb831cfa2bdaafdc7db05a21f4aafcc3ed07d20bec15855f788222ccaafacc55146122f60c988bcabe72cfc7d18b42abe3140c85555ef869e3deaaf6cb7516de38045ae5387833a4e1aaf5c64f16dd087ea11821eabd311245ab55e79a0e06247935035814e40d4537428d90420a32af2c10b1565301660288029c870d3c72155e381820102af0c4491695577e1e1837aab932dccaf08b7caaaf2f4459e428d904a0a32aa4c85129af52ac3cf94b19e262d0aa55cf13167d4be600a8c1f0156005c97c54a187420d9aa4fcb431df62cb2a4cc16d01190a563ac8d84851b0a3402395df1c620a52819c23106ed30fe1c28b56852b133414a86730e3b52b4819880113fa572442a429589e201bc266871d23aa219427986391b3a578c2ec82952aae30fc40095bc987f27f46918d3f29550a560378d9d02a601c438e860b0df61bdc289949929ae110c14a8c3f003605b400a82bf06320ccca4f94a12a42117caa44c3f82e2510c04982bd04150a561068291052a30fca5884a729be3e745a281e31679535ea6b952d06f20a541be55e38c72177c9d48605018602540498493011a1f1412a8706abc32de41c28b74abbf0a3439255dd8456082c16e837c851b209414655db88aa2ccaaecc4ab094e0f149c255d7880e0fb2aeac45f17b1574e43f8b4caba354441be4e71868e39c2ae7cb3f298a3a8c5a955cd970a56cc680428d90420a32ae5d5b910b157266919150851b56fc14655c787562c4aae2c9fd1a4656bc8a88854ab87555474c880113fa280c6898d231b4247b442a885129ba4fdc364802905aa552c5698a9916822e145d191c51ec64222adfc4cd0ce640cc40089fd10aa348c8a895b988be2d1a8a8c45f2b713b2e0a88a6922a20532146ce311d96011c1465455968e2ed45c58aff069e117c400903f17ae2fca146c4f3099a4754278863900de150c6ce94550e2254ac146880113fa280c4fd8a051a46334c4928da117fa2f5468c91ed2b5e56fc30794eb15a657065a08d3f170956fe0a98fd1067e150caa68443094a0e64ab795c0aa9b36341e183f92a9a3ed459e428daa563a6431c806f1b3a054c03885df275218140618093037a023440082bd13fa280c6918cd3124a2ff4a7593f7041a082c14687e907f2110caa68fb5168d5536a27954ca8ab475431c8153099a014cadf85d92656570c30d860b09f251545cf8bad16d62c5c5da8afd0e9e01246928aa6a8ab20044fe8a0313f628146918cd3124a36845ea8d1928a9570e1e28a692782051aa2ad1ed0c16183c27c903f2ade57045b6945516315706ae095b9ab722cf2ae0c34f08be3ed45e88f4f26de4894686840b204600e444655bf8e42475426693a90c0a0254249932b27c656eeadd95bd968a34fc5c455bb900240fc4fe89fb1a462f54ade95bb17b62d1aadecbdb167956ee5ed95b99d122d02ad7cb471752439c5d754e5ab5e2cf2765d4e5099a475427884f300de01c42af85652a5a18e40a98ecb0e2256dea95880113fa280c6918cd3124a2ff4a7595b715b72d6c56d8b8aab6f3a6436495ad15a620bcaa6cfb516813b2e8ea8639099a4cac3908ecb0bb20df4106823b040a006c0b880952a9a56dc6234ecba6564ea42ef80931d9653541bb8c47041a56de22f95b3168a52bc59e55b5968e113c5ad55b39682113c5aa54e5899a219c8ea84f109e601bc2af85652a5a18e46ce86050c16176427c860f2b661c4428b85910fe20a4414b83772a562004a728a07168e2d6c57f8b31110e) (ReplayFast.packedGroup 6 0x47be8888a35156a2cd45818b3f16862c6c57485a304961e7c899895912ae334c61490291062214442986f30ebe11949575111955e47bc59648d38e2a1c6438588d3155e2cfc3f4cb431e1e2cca360c7e9078e1b023f4c8252c39162ead38bd0820f0c14052870b0e2a162c41291110bbe542c083944d01e21fa4a4f544da092513431c550b8e16542a92fceb316014446385860d2a1518de92f8bb2820f041c31b92b28b170c1427680a50dae162c1e3843306ed41561d494368b170c1405286d70b16209482a870b0bbe4f8c07a91112afb527ca26c6930d22451428b8606a2231c54385896e929f2d545d1894f1625162e05287150e160c1408388251efe162c959896ea0ab1764409837a92df569cb0a4305814a1b5c0239111104a0c1438c870b0e2a5582182c07100de56046e887190e2a1b5c82a83c706ee0dec4b7880d289a03940a084ad06860c14183820b011d25be4b7951bac62527eabe860492df014c4b7944d81f2030c843d6310c714156037952d051a0df406193310c7125be1e389b1093e25bca29814e9f732e645888b53143e2ca24d7c9af16e92f66af58b8a94df193c5d949af8c9e2ea2146c37d06ee0f3407c40a5814a0a3432e8dd08fd319ccb14428d851a1fa438489af104a587a4d7c28d0fd21c240528dd10bb61c34a7185650c761b5c02384cd14de55ec0028b3516062d0c58d90870b463aec50186730cfe368459c89af0a3d29be386863b20aa4a94384863b17b20df417182dd0c66181430086fb0dee144c18c95dd14de045c0534bd995b620044fe8cd3104a56523f4c0a50aca18ec14686d7099a1fa438b8dd10bb62f645a28ba7162e2ed4002957b16b237066768c839426246c7cb4bd98c764a946e085e70586170430f8fb908ea0cf4abd8005146a29e455a8b3516062d1c59f8b1b210e0edc4fe8a0313f628146698da1134220d4418902922de0fe41768e712c4a0adc8048bd913261194056961719053ee631d90550c760df41bd83f90732200c4fe8cd3106a21da6e0c2c3100227f45018a0519a636844d091ed1b8255ec0028a3514f22cd45a38b3f167220d443f8d010cfe1ecc8eb93b49b8320044fe8cd315b65804747837c8fd31fa405294e30aca18ec14686d7008e13346e887230cbe176c952826105862194a26949f08ea0ce46e083f914962d1c5528ae117522ecc5b6879f1d76168c34186851002280c79987db0f163ee26e0c297094e0f3c0f59037012a370428b8608a93f527c40089fd19a65804a54cb4717522ecc9358b5aa93f3aaca8d882529515136400960b13fa280cac88cd31b4258dc41a949f2bfe2ce4a268b22a0ab415440189fd19a65804a824f9784963e5ab00c83529be2c6c6f88b32abff57fc2039600ac6f2ea45c58bb31e562db2b17d4df2bee2c6aacac83510623e743a48b4319da2d5a052c821014953567518b58a60b299c3784d919cc62c72052c28d104a36443848717014a54ac26693052c4a51cca6a903f167e2ea45d18b6516222bdc400845f069e27f450189fb19a624946d08bd5248648948998bd126de34342ce9594ac4b0014b179090a9ab57543d4880114062ff45e893d8a60b54ac977c80114062ff49ec87c921ce57526cec1091e9d02961468d910e2e1c2405288250dae4c14a95958109de01bc2af80712c4a19cc31c95111b3a4bbc30588070a2e1644501809717fa53549ec9637000957565a095d516254c161468d910e121c5c41284cd2c9220044fe8a03191a2ff4a2a930527b159265a28bad162e2e9c5bd8b89069e3d8435985ad2395591e5a08baf16aa2c4c9248af8ac8300145a08f17167d58eeae696150f52573ab1cc7a918ea23c2b19cb35089e2d22a6dd63329b620045d68b6b16f62e243d486b31e9558ce4fe8c8d10a251543d48ba9170610b45ba5455975e2e142168b769f7b19cc766c85110aa56cc3d4959c9b230294412828d008e3644a2a8ecd2a2e1c347de95f3a9522002abfc58f0a2d52a6ad38a031e6656bc429845f168257cc59a4ecda9521b5c2768ecd28e60464b0c867318421812a54c6d72c66587cabf947307be3e4c339837b0bb24552a2acd910dae1334277806f0a86515423a963b0e1a2194aba9639088652a414b81eb023e5904b22cbb31752590eadc8c80ac83569c400885313fa280c5028cd31b422684ac2902923da2f4420b90091b0e119453c91f8ac7f2f445a1563d967e3614594563b89de01bcb1c9517aa2e541400295032ace280c59a87491e6638a2b1cd6312c6f560431c95111b3a18141bd83c50c3958d63a487d4a8ab1b5ca9694552c671c34b0ed5a72c232f44aed8852a8ab5604b0f94552aff5844a8254559f2619ccae886389b2351546c8961d0dae1c8cabf8431aa06559c63f8430aaff58c42768c2127523dfc2c4957ea8ab3644ac0961d0dae1334b0f82d9100227f466996190ce618e4a88837d06f60fe4a2a56318ce658667899619168136463868d90ac53569c428556796862abc596550396822abc59554e78ce618e2062c0c50081520662489e885b3543ca82864f2acd0296412828d0dae133404a8f7f28a60b6438487170a2e32ccb1484ed014a54ac4008a031b422ff49ec80050866212cab89305a1ce1f26a6294aa814b024c14682d90e2e1c2441280951efe514c28b8cb30dae58a412e87c929ce)) (q (ReplayFast.packedGroup 6 0x3a64ad79037060a240471a8b850cfe1c72221c4430952204c7505381a7022cc2739c70f098e007c4148639003a4f0426292b309ce58ec38d871510c641c473990490bbe204c45e84a9095a0b8c0394d839052360ca735151aa3a45445d954bd8e161c64ab054219d3255629f3d5430e3d4ede2c987c4a5870de4961538196da2df458c8ba1017e2bfa977d56916a945465d78b6d16fa59a45d04fbd8e2652f27cfc4c5003e550cb144d839042360a739c433078e4edc9c04d83852e011cac8801d003e131c41288291b061c3c7de4d838e1e1c6c38a84cd10c639cca9784f71d42204c038823b00de3a6433995af1b064f9c1468f9f01920fe43089037060a240471a871d170940de5a08e351679360e03786730886360c2548611206d3a8669795af000a2d0459a8b3f167a595c59b4e738ce639cc309860d10261764531955c9ce720641e388252c81360e74c94ed14262144a6e890129d226cc64e919328a924067508b768e3b16b42e789791afa236442a838722990b66b278850852f564402395bf1202131c4108639104a20a400e93c1098a133416c82970c161804a29966f14e50a5e392951d10ca1c74a5a94c3100227f4b0d8d2319a60a5c7e48e3285b3131c4108825105218e400e93c1098a133436b84eb09d20b6430594532ba2545c38684f3abe655d216cc8651ce65084b0d8d8305b21c3414b83f909e5360e21995d106fa0ddc0b283c501f12406ac895bf008e131c410801f104a20a431c801d2782131426692ef1b061c440299151012a514caa28cb326563a24add83c527ce24040a74e899d122d14a5a94d49d13200456d89fd1a465734b1388551d12531aaa6c433109656ea8a8c17100da08ecae8932a9b071334410863902a64f04390964928a632ccaaa944d10025714adb89fd298a348c669892522a255349318e711682360c5955649899a4e3ca888a730bbe5924305966f8c1e0462b36cbaf16aa2be45958f9d2b663f7ab24d5550c36513440089fd1406348c5fe94eb15a6573419f8ebea5df131c41288290c72131400e86d709d61c2438b96252ba2514c65992ef2c9157469c795d0ac4b0014b128b44ac4f539474495b4ab7f208441494e710522094b1388252b7d589e33987090e2e589ab35c7472cd31ab43ce8f10accf115458e56659642086c58456638212386a895d12b1759598642a94ef1cc24a22a10cb792bbe50845c3565f88aa2d62b2ecd7b16a13a865be8b6f16ba3a845ba565b9e2e2e6ab2cc5ad1c01595e3a78cfcacab0e9c1d58b04aca735ec5ad565190aa2144aff964f8f5253bab26cb8118a62e72b0bcba32c2e2e12b25c9172052384ab1ccb110f522c4ab1bcbd51c3558c622a8b54ac5b35ec054562b8042587e9bf8850ac3b2eb45cd8b2b1626086c7d442b5856a082ab0bcc53175556c6ad88b18ac171e745d955ff88aa2d4aaefca6f16f157764868738ab471044809559190520292a70cb5108aa5382abec421109555c622a951b96a21d3c5aa54ef9af62d52a6dca0317fa3212a26cbb517522e2c5d78b6d10021accb1c50878c9e2dda82ac64f1e8138d671a8ad295872dd45a58e2716ed29a6ad3887e89e755d4a6094db1002530c4fe8c8d19a6404ca2a40a59042029209ad4e529c1029608380a5008e133427981350e1e1c4c8ea84f100de01c42b28a6908864154406861310262b0c25384a90686024c0f54ac3800a559c59e8b03168e369c58d8b330822115456150558bbe2094a26908707a6039ca8d951d000a586482a8b46a10f4124843544d904a4b0e00295032ace2cf45818b1b16661e749614a69a3aa13c4037856500e21c3c38984cd289a20344098a692b222094b188639278205c4256809306855136a26949f29cf19cc4129618a89b177c412951d01da2b7c1e390252c32415633994c30c724ea49e0815301260d0c25283f91066284c5068f73124645444298fb50f3a2d02812cbb32b72303c5d74adfac32530c33f8b8116162d3456f8b84826b02942798107026a1c6cad191d500de1594812944d0c1a4152a68d62b168151362ef94d110c641c4a26955ca9a34154998949ea99b0014a64cb33279f352c59c5055904a58b2812d5a30e3613348128863078e20642ec86130c1a0de41bd83f9041a20949e78b4717522db458c95b917162bfc281834f20a94f3ea778a131d324b943668c6d13663124ab852e5a9ba555a812c56500de4754a9690250bb2204c1bc5025a5ca177c07686c1293e1a4c348851720491b06412963a826b02942798107008e13348ea84f100de15949e784430d8204d430692f9904a52f209ac71f07a2177c41294bd289a527c349869125f2145c1998607026a1292a5ed4c1297a5324a6846c190d2539c30694cd0d81539e38f85df10320f54a26904929ce1b029e7d1d509e201bc2b2871f099a0f2cac893cf0bb2203430995df052212b481b8fd10c714f3e2ef93e3104a55f4a6094bd279e19fcb0c5591aa5a21a41bc85d9103154265d491ef97663c3c5ad48d3870a2cf2360c82510aa5394ada959d070a52f2279c10709e50c1622f94e0820f208408342b798a62ce2083c0a50e32014c38587150dae133418284ed020e18eca7185db254a0b0c36088d32a1259148f783d3202205440a6849f0946044c1769031056e542e00295032ace4f64779cef31e0d) (q (ReplayFast.packedGroup 6 0x4d5474c861f0e422b845d48baf16da552c40089fd1406348c4868bfd1c3e321493182ff0af6080427e88f912ca1cf422f92cb0ea60b1c3654721904a4d54390944f100110a62149032a89f3a644fe8cd31052513ca75874f2c7a27f4691874f275e334c636890d0f525574931873907c62ad2a75c9fd19a62d043b79648a89f27f46698d232c961d3ca2783c329d5592e4fe8cd316821dbcb25564994062ff44fe8cd32c9153aea7592f9280e557ab25ca0317fa27f46698ad5153229545d18b4125fa3b9c341868524862232b24cad5153229545d18b2b25fa3b9c34186852c95590e4188d852c41477e3fd85b3264207d40fb9457109e1ecc1f783e7112e05f48ef5641a55a384a755c0e51d5558ee59f8ced16a5589e59a8ced1691589632789f4ac3757fc42942ed84620bb2af9c1ab0d4957561dd8e5693f31d3c3558f611372348c669826915a6137c77784d70cb227e24f6c45713d9574691787652b8557163b184df2b8721f472555bfa45e21f47c64721a6aa1c82addc447094d56de04f80a10915458600a9160ab23084c13e52a792d61692920c6592481460e50289a113fa348c0f0945f0d52152c95342f5a306214c17a82ff04e904b607f812cab171a0c3428bc717ce561e32a8415106950d62aa86c8a83b281c44389fd19a61054a1a8834a5fb334c691876325fa4a9aa02c03d00761bc29f8c3232809465e20c941c9d7b194c9f84107899a3af4083508985b6465a4f6d41f13d9137e26f87630d9124c643d89311c26214442a87ad2666422422c841aaaeb447c0ef86a8aad315dc9b455618cfe2c2aaaec9fd1406348c6698bfd252e2b4c7778c6d190a3b9c93182d30aa2062c95755599a46334ca2744bd8af617a425e8508aaab109c426554d881e121aaa1c34712e943fe3d890feaa6b086c94b552f81fe04c29aad3552a572094414952aa6ab2084414882526aa57ca472c07111c94d564108829104a1c5c9aa5517967e1ea45a05355a6aa56baa88c0ed0bc5540e59b8e63169553b65d590bf0fa536466c88b1aa9d7117c97c54e98cfe2d32a73c6590cae384aa6ac23525621b8296dc6d50eee4b6aa66c0ef06fd15c62b8857b13c63ab46424fc3ac862eca63bc50318ee3f0aa5ec3a1163d52b61d08b209e9303d47a45487ab722fc2a26c40706920f9a973c6b725cd443e0359486849309248875355a6aa2002a19c3ab16054d564fe8a031a26334c5fe93d9289a52b45d1834f08be4d5493c8832a6ab2e8c4fd8bd1152a2b441a7944d07562f549b7933313fa2494669845f244a294420594331c26194c9aa54ad9ec25752a48c6d3020d513658890e7162550ce5688a9514a22e8c3aa834f26de2f449f3d3331c254f9642a885125121e7caff4fa39e663e8a9edc6b30f363c1c4288def142628542d885b31d5a3ccc70f857110a6119c5fd538f90ca12ba9aac9fd1406334c5fe88312b0d4cae5b692ef8c9e2d72961c24b1ec20d1c5ff897aa4332154a6292632b313d2695285e29d130f149ed4e77802a39da6dec417243136ae20b88349823177460885e295bf1ecc48b4a73922e240c19749898f523d2238ec0711b79110e1ce834704961e82218cc5913190a5e56a8a9914aa48fc5d740a585ce1112023c4cd008e159414b8107014a1c2c38787130e3a49a427885db2566007c4128829088610c41e38a62888720a44128ade814b20840838297008e159431d84cd104a20a405284c5131250cc27b84430e223a24aa6932a93131c24275870d0dae159431d92c32a2a5414ab389892a05110e6d587f90fee562c22194c3298e52447a08bae8cdb352c5c4410794e6011c2b2810709ed13ce5ac8411165d041e4108106851b19fc5b7410789e61c64023856514e619b44148107098a007436b8297271e20949f292ef26aa10cc14653558e324d529f2d58929794bbe31d95af2b2a569c5098ead25de398c9ec538f8c0219c4409819f03420dfc41294bc89e7208427952f996822cfc7138b3289e720a4539882509e6209453988290dae011c38b85652c4a4b0eac48670a2572ebcada9262a06f2c2c5c18b85049653f27dec5a316b93e7e0c38e129967092c5844a739966011c32e82970aca13347cf8a7324d24acc97c4f9f9966011c2ea82970aca1c5438d926925662094414963b10c641c47b8955c9beb1aac4784cb3808e175414b8565196629cc93486009b072d6c5d48e27175d32ce023865d0c761334539882510525554a26880113fa280c6698bfd106253ac3b1874f2b32570a539c4eb2b211c7638584f68cdb1c5427b4633966a2c1c5b28f971691131e43e929688875474a568df522550a5e3198047808e564400f84c7098a0a5c41288211b0618e441484430e3a19b453980950126514c3e28cb327ce1c4c750d6292a6a531a336c4c5098e007436b870b297a19b4ae8809328a632cca608f9f0b16530ca628b41166a39ce7918b368e3b110c263801f1052007426284cd09d64acc7de871c917b05c4a88938f00da4df238ec71f0e3a025404987c52a851c7631c81712a224e3c9d4880d102622f49614443898e007c4148639003a4f0426284cd0e2a1c6c7398a7309ee0594a298071196608ec221952d051a5332221c7150e361c3c4318443078e0dec14680c907f21c72480cb4716da2ea45c58b7d0a0619fc1a793e48e3b) (ReplayFast.packedGroup 6 0x2d0ab73d5e314c559ee1c2967b19fa2da2b72c45f06aa2152b71cb9d0f3e555ab70c02f0e3d5a6e00a969a91a7234c5a156df973a2e6c63f8b80ad4b0e14b34d4c31e2500be412802e9d9703cc1e686131d95572e76489b8ab833ddc08483a92cd2263aad9c9b92155539626e8f189ac713741bc8377019208346b15421840a010a936cb51298e3a8a81bcb492c7a3a8a71acddb0802113c6808a45158a2a241ab8b6e9bb72d2c5a6864f2841366659c8b37166a5884a104c83a4da2c2a53dcd3f161527e65a88c83296500be390871b0e2a3a64017880d10c61f8402389f9167e2c445cc8ba316ca2ea45a9874f0802376ca038e351652286426e888716ea49245dd8af693f356bc01787e1008e1c84431880d0e2a3a6438d8d990bba18ec4fc95cd0f5258524fcd2b309f256b45098ead190a5a92017c7210e2a1c6c4fc802f167e2c445cc8ba317521d3c3e4860d10320e6481b8b29080e29ea81bc399078e26c45a991d915ed00be4fc8721005e2d1c5d7954b206e532cae550378c1a306c959881901fe13e41cc8c85138224847a74df591e255644dc402f8e421c5438d89f925ca3a6401795c10e421c5438d89f925ca3a6401795510f5258543d487210e2a1c6c4fc92e51d3200bc86f87a9000a0f1caac89b91bea40da017c60d256613e40178b41000a3dc4b52402f8e9e1ea46428f7d13721334669802f278927e6390871513f22e645d18b7516ca2ea43a784dd1d2f464c43e8aa693f327e48958d998e421c54b6d8e992d26284c7b98ead1b3250145ec8e972dc22d0456a8f9d2b660d5a5eccb9b29ca498a4fcc7210e2a3a6438d89f9168e2df45b6954b17b2532c7a58b8a97b32df45b68ba109ba2c6478c901115fd27e6390871525ca1c8438a871b2dbe2f645838a3d15022af44fc8b6697b31c8438a871b17b25b7c26e85e72dc22d0458991691e33012422f83a91e315b8626e874f2b862b4ab6fcb3716ee2dcc5848005078e5b76aac89b91ec12f66b6e8bd92aa35b44b1e885097b33a645ec8b8129ba531c7a54bd989ba2f645c29697284319fc74a4bd98e9e1ea4a10955114262f6441856dd96de5b3c43f56db96962cdcb6cd6cf1cc504d609a8e9796922cd4b688e62826b04d474c96a509ba3a5ab52cb4116265a945aa4e978e9e3a5ab6bc01d02315b5622f8b36ada71ea45c256d18f522d9ab67c7a916ed329e6538e6a801f003c81956cd873a2cbab41c0db2d055b2e4e189de9c6f193c71b5147a28e2e22b64c2370dc13a0659f8b4316821e6c5a18b031d022ccab63cb4b163a3ad457556c58b1a14fab61cba516ae3e5c58a56c197462d547cb8b12ad7f2e145f98af8ad7b078457c56bb85ce5ae60c98072986330c40ae54358aa250d2b5bcb270d562ca24a7cf9d129d5ad62c8858d09960242b59c2df057953561e194d4a03f1acc80f56b1956a4d827adca4d159a2e7459e8f5b16a15abe0e081cb029d5ab6a598831106a369c3ac840116ad4a161e19284ad572e945cc89af1e6d5aa65a1940716ad5a9e15690f4ad4b3e5c5ff90aaad472cdc659904ead4316e43408bfa86af1aac327883514263dcc26f8a0d124625f426e8c2719fa172c2e987650ff616c41f483e702f607dc1ab569f95a2557455e569d96de464c5c5569b802e00644d15659acb22d8ab4cc6f107122362b4bd087175d59665cc8b732cb22e02b4acb3f16722cd4a7a8e00ad2756b4b1094f1210e1d3ca03919316955a46024832cad1f537c419568d985e35aa7a4c06d1e91589e5b6932b2c4d5a2e5c58bd9169a33b459c5689ac4e2db2b43cb8b167247a45a6568582260102b41c0d3157512e668684b89ff7334c419835b1ff5479e8f392a4ad030e84710567f832e06641bc567d95d22bac6768afeacf72de41c28b7cacf32e1c1c28b8aacef02d406f56758b660372b39c861109a12bc0f48d2086af384c886835717c159c61a488d8acdf2704b34c921072910e63c384391099445e6918d2b222e25d2b2bc8f912ca4b2c39e564f81923012b25c35f1a0d1c864108720ac930fec1d98484ac7b19fc5af54d997a22cdaa5dc0a3013e1aa2498c6cd0aa61da2390c721104a536439088251262214442a935588be545a601cd552312300a0c2c1851c5d3b9678b8b6692632094390935529764d54a5c83e11d32187c7728ad1152a29445b28ba30e9e39a440089fd1a26348c669890d1ec63954569963d18da214449884d1246a1ebc3d6821511ee258c15785330e753b969aa94b91d32214442a8d690f521ecc56a8a9914aa2d9c40089fd1a26334c772963d8eca39a416988329dcb3b9491a555d8146027456285030a4954ae2819040a9d70854afc54579caa1fdca0d51df86be173a772c467122d2fde3b78bf68e431c84a954adf8f8621f4956435589ba1aacae2864f19fa1d9456f8a13141a3dcc4be8ead1246309c2e593210b6207d40fb9457109e15fc1aa81b323bd2f7e26e86ab0d061a14ae2864f19fa3b943b28a131ee625f45ef4ee58d564ab48cb8e13122e1ecca7589b91dc953ae26e8d23191a2f7a726c5d30b96036c726544f868e465256fc6830d0a490c5fb8e1315be214a390d3550c3e209474c8721159a2e64a6e8b6317362e8440089fd140624345fe8e1f190a498c17f857b040213f447c89650e7a117c1c092cb0eae0b244484721904a))))) (q (q (q (ReplayFast.packedGroup 6 0x240670c87f71d8114a67408135920204d42948bd91b330e645d489af2b3a58ecb778cd30c220f34738919497bf1af41ea8afe91fb48fc48d8e3a86af23f491f4135920204d42948357167e2ea45ba89af16a65674b1d8b290692130c6698af70c2227e61cd919486af14a409a8901001e0d5c5a38b7d16b656d459886bd198e2bfa1abc529026a2404007926d1036193cb008a1312fa184466f950b17be29d45588b1d16362c7c22783568a5324044fc95ce826b240409a800f06b22f6459f8a51152a2ea45ba8b99135e2d4cace963b142628547b9897d139234045c1881b104a18446758e9917462d94b778af70c721d3c26e83bb0a521cec36785cb05520ab49904bd9920220948959693142625f45ec96db0c9e337c6cc8e35166a4a3c5a04e358802113c73192632de136665a4928f16a933ae1aa837906f654b4b5d4adb85ce01ca4fcc90115b624044fc4c31a4e23ed24fcce351b31240648089f907a20f4c9e08e712a1e4e0432791ca93f3003c6214901801e31121aac0c3032203e209ac9f910c604d4007863b175258ec509897d2b9e2dd41aa93c119d61c7630883d510350d5631d835510360e641e696ee86ab2d4c31d86112dde0e9457b4135920227e4431863b001e0d543028601103603fc27c8135167a2ccc38e96a516351c761cc83cb16061154125966f1aa904d6007835510360e644fc88630c76187c09a80052aee5a941ea96b7186104d6480800f06aa206c1cc89f910c60f2c1e696a30c0213e441281352b5d0d5631d968d120218444fc88630c76187c38e950b17be5bb40028b1f166228c453a8ab1163a09841aa8ea286af10041ab471d93f2218c48086110c76117c38e8ba129662d4457a96e914311c7638e96e4add7078422f893b133a395c245916f0d523ffc5e883fd07fe0bdc2ce888cadcb2094ad7471d93f2218c480845f2dd618ec38e82612dca10046768e6314261ea44be8cdf104a5bc6b688a9915aa0d5a5fcc7fb17f20de2b72c3590c3e28e455c8a7d2dca2d2238ec9f910c61c748f988110c2220941bc8135033e03e427c80c10c155bae4fc886324db2094b6d490193f2218ca6489f910c6240281bc3490985240631d89009c6b40dc71a926cad4b0e6430f95772d4a2d1c59996010822284c4be890f14422ba41ea8e711bd60d92b52d577073200141ea950b0d5630c2abbcb372a1e0f54b764bdf97be2cdc5a38b3315d23576b008d5d14412f7eb768bdf16b656d4abb4bdf86925804509897d19be455c2618a6d15da2aa45ef8ea2a2af2d248ab8aea93f318ec00796a5102e0e64b7588150c2227e4b77cb3f17522d4cace8af72c7600c48f449f98c76205cb7588150c22187c4fc968d966e2d1c59e8b35251e537e4128b4093f30e644fc83cb2a161aacb768c3188be30c457f8b5b0d7a2cc2618c45f1ce25804a6f8a13141a286448788db1246221c2d992631ffe214c1f383e91ad65a343d99281228630c2b76cb7d15de2d2c5909601006245ea4fcd6a313f235865d08b1916da539457f49f99ac227e45874d6188be1aacb76840119da284c50c8f7312363ab44438d610c665014adb8356addb2d2458294e515d55a8e5be95e116122bbc5a596a31a2a4922b75c90129915ba644396e3874a47a26edc6ab1b4b13749774901ab9e36941a7845f1bb62e8435589009bb740dc93686ab09ba376c97784010b5a29145628a8906ad36965b78da516955b866a58b329b33366459e56a58c765a941e383d107a6472c9e056a5801e205a8e5c00523962cf2b3dcbd1167d230628185a3118159365938747165553e6a7c8b78801f208400752c387464b0ab1fcb79251253e2b0bcb3d2aa334fc5c0550b96a22cf45938b7315ea113c35e5481966a2c7cb198aed0d7a2d229e0c005167d4bbe93785caa3971aac0028f01166e2c0c59a955b15d2137405f87fb1bc9437e6808b80801f00bc0078b3f104a162a500ca0127453e6e5d9832915fe51a498f8a10801f1c847cd87192922003c01790df25de4f1431d88252a1656ba7e9cbd116353f0e38c8aae9f47520429248f1a39623c27cdc7211f464f0495984f918361834007802f0e3e20943c68e992a3a011c2ee85e10c764a9406480c1288a0f5498681371ce221a47cd83391f86234c41884071426243c756836b1fa61bc29e0c02f278255065d98c5317154f0601788d32d4a5b8a94cc94f17a13e8e0178e81904a3a02774c4dd16d13a0674095df22a20e14a784e81aa3a4544418967b142a2e745b18fa3173537d6189825e92df1e7c5d9494f8f3e2e72472cb4716fa05c657f8b5b166204f6ada86bc801f1c84977800f29223d2438c802f104a253ca8885dd102620344728073027a18e44b78171088202541bb85ab253104f62ae86e1045e14e44c9845f027925be9e0863902e2024c0e383430959253e390800f0e3200bc9779491104a56bc952823711ca1b841e3874512de569c959963f09f2253c2c58ed11dd23a02007c7212dc20f2c977802f104a1e340238df50c1a4f1440c865b254a003c4344df59d325934b0b94c12b4e55446fa9678a7b7005caa052ef904a56bc412802f1ce5253e4a78b409ce7569cb1f8e73147a2af45ae8b3516ce4bbc3a4834f27b539cead3963f2dd2162c73956e997a22d02627cc4f0dd5437e01796e90f3e430486f56e9acd2) (ReplayFast.packedGroup 6 0x5a5a772d4ab25ca5cec772928f09ba2d0478c8b128d8356f4b74960710c64044b89882110521c5471586c1102d35865be8ba91ac22d1ab03c8292c0e04d2ba9d6cf16e95d4652a8a9915aa2232ba7ca4d15222b3444649d98ad21e4a4e7c0450082182a4d4c9f5132e27644d189a92e86273aba6cea3167d5d2e3278eb72cf95ba641496e8ae932ea45d086ab184d5d1e38d871c99a30fe466857458fea1fac1858340ae870d1c05f57418e9e2caab9fc83510665a5c3a794f0ae7b0cd415056bb868e104422a839b232a334c69589752d7620d2b9dcaed15f24a3c57a573981b204ca261c34709855b0eb618b42ae6f0e447a795daad575aac5d4573596960e9457757338e320f2cb79573196963884590572fae5e3c4c599572fa95652c43cf9390ae5b2cd49b88b02ae57022c1a25729aa5e182ab93cbab16ce2be4a328b12ae4b0e6c1d18b00a4db2d5c9368b50ac9b59345964e2187363882b91c2330dc55c8606c905eae3f569c9c88beeae3b0c2c15044f78ace13dab8dcb7516963c3c5bc5719963a46f464f5717a14220d2b8ad26f1c115c4e431871b19c15c4686787f4928311548048d7b178e562c5f38a1903be10544a04f7992fa236c2e5835306a23de2b87cd4b16b531066208b789b4716b46d15701ae022d6ab86c06f00da1e4ab85c06d046e305aae7c7192b9d5c2691092d906f208dc0778072ae0f1b8402386dcae0b1144190848aae07168c9cc87daae03532c9c84a9f8a062a7ab7fc71523995bf658483af19662f0ab7cc1dd0d4555d64ce89e30fb60c84b7c86850d062f1caba9398adf3278c4ce96f90d4d5bee0ec86a6adf3216423f87da9dbb2ca45938edd166156f63ff88292b795bde6bd8b4cadeb2c8c6a58b1caddb2dbc6a58b4aacf359e45c055e5821a579261fcc3f16a156f6b7695bc9fdf193c6468cd31fde10b2b79c235141e5bc6151829f060e097ab76c1350ce65bb4a5556ef971656e468056edadda2ce47aa94deaddb4c8c09a56e9a66204d2b72d53f16093a3e6468cd31d1e25d2769ced31d615b8e6a98af0a41f078490756db8e3655dab6cc7f32d833e643f656bb8b8a0d9ab5bc79b17bd5ac600a8019002e2762b52c3d51f9540de42e871b206d14162db85051ef55a8e06d86510b9959ee3ae821d18494efe2d793be9ff700a47fd48938f5e224a9e5d233279523062d688c0a347027c8d151d1886a4742a38c3c928e14f5e2d793d6a45341dc91453bf804e4efa9dad0772769422e3d6908aa17716b485d53b181424ec27dbd3af1f6d28061cd8a008f430ed43d05671946a5ac2539c0a114e5468e01291a2a49b092c92653a18ca24e82aebc35915c5093635b824ca8ef007ca3b4e538c7a394a76fc3491dbd55a61a495d6a70311d49c0443990c210e232ec65d0bb954a62a39568aa430d64a9053698b1e54a23d1c54726d1002e175800a891b027c050848c849b1e8c12686ec8f571eac12894fcacdb02c4afc4135904204d27ddd11f1f7558ee1fd8022ab5f3a644ba54878aba1e4297ccc7f16ed49b65aa8bdf169146e65aa8b4d0cfe3c5c5a94e7387a6185a6cccb9d165a2bec5b480bf16292f7e3a38f109443117ca8c4171a3721fd209ac171026a0f4c1e883c70d830e649e08e71104a1b0458c8baf290e23f65ff8f608d834f047388f01000a2ad459b8a792c422ba45a08b352a2e2c0c06c86b304961e8475989b9191a334c4f785d320521364555452999da00c49134135801e04d429481710d82209497c83cd24da3662294c171104a14a440888fc8a53003c41286c10c3e205430888e50a522884b6d48fd91fa2d1c5be8b5b16625414ada8bde91fb05c4360860501fe187c47e83d51e020014b108eeb166523f65108b3714822b045428b4b16425b5447e4171904a56bc007881702e2218c41295a72cf6003c0b888251ce5558e24e82a29ce7205c4318e729fb3283c11a82a3053e0ccc12f4171904a56bc412817125f136465a08e27167d05c600781350d82206c308805102e220947ec864f2ac62d4cace8af72dde58ec20081e10776286458888871b21558e00781350d82206c3088171104a49b6ae790e72d823454b234fd9966e2dd4b6c8b4a9b23122411a8fd882e32094ad7800f102e05c443188251b22162cab14d91801e05c440b886329ad05c6360800f1036184430f926d104a28840b88b46944314a43279601142628545068a17143225f44e489a1110e337c8b78ecd2cda1a1435987a91b2259c45998a2115d159c64298e632ce2118455c8a7d0b622f1c4b291ab29a30ab439e526d966e2dd45a588252db11b0636094d124d95a365e88b389d1f3a3c5fc54d18d825342728c5b91ca1283e11792d68d83003c3608c45141d59be7aa8af8a4db2e0c9368b38a9af2dd45bc96d51901283e5079507141e535c9368b82a9af283ca68c67f29ae21fa507c8250f92534409a86c1141e0012ae7c23507964b5a478c7a911e155de1ea881ca70338641d28ae6a64308341bf526da1822e1a8e5c8f513d544ae1178c14a06f0f5440b4e8199da28644438d529c8357845a58aef074a2dbc5a58aef23d2345472048fd869e0e6c47e4e41869e0e947204e3b923648fa71ac3b5234d38661cd839f15d52f665a595e12dc514a659f8b7516a62ca481b8af6826b14a409a8ba916ea2e644d78ba516ca)) (q (ReplayFast.packedGroup 6 0x1c4934883f278940ce428885308aa19e45a74849b0be4f147d387130c1a6154c31880f109240cac2fc7130e32617c9485867a06601cac32cb351d622d0a948c60d2521618e30690eb10325e5c38c871307966186c2a985f25234a4460d585f8c1a6164c2ec095039a616e6ba92b2b0b3451408c85df003a199427858578e36217487558558bc25114060801d2aff306cabf8606af37184cbcd54478eb6511ac29c9571afa294ac28c01f309f081484f584d8db62034426584b84361d6495e43239b920c8c06a8be6b09313e484a584789fa14045e54123868e26ac4da8bd511ea245470d827902460da2b7cc6432df161165b9863d1719610e5358b970c7a2df2c20cb27171a16bc31e8c34b07f4c4c35c8766b07b3c541a5876730771aec4ba435788220d5ac1cc713102d60de30f861316d22de426e863d28fd3106b6a8c409ba718e46e98169014e0964021489f96722c6c44f8ae8b06b132429fc5890a7d60ce150829f067208fac18c5af0b5a2dfac17c25706660a82c16c27f0e0951be219946f00e560ae0e5847288970c742259212b0530ee41a680cb06d13bde77b85f2b04f0f1c82152a381ea0f3430992a302a16096b8880970616433c3f557118b0e5c428d1c97f191a36844cd852723461aa296cc37925b203d41748072a653104422a8df1247e4ca450c582388ea0d64b0058218762115471d8ad6a38716d48e1581f968a3b7c597581d8e425eb49e28134b037090438158198d2217ecbb35817afce2deac0ace19071d604e1d28afca7b700649ed581182ba57e2c07c70d2591279e00c8015002e279a983c75f260d60363568b508047243c011580b8e2639babf2cb4b16aa2ccc5a886ad2fc90e36224839b071960265be8b791f7a37f2c03c39f2e2d1e0e3c187eeb00b1c2437f55e1abc25ffac01d4a529f55f86bf08b42aed72d0c59e8b472c423d02a73c0152ed54f2e91994e727956006104825aafff2d2c590917315dd5ff6125827a84bf081412f57fb869e2d02bfcc3a116595fde5b68bdf17415fd644a8e1310ea5fb408592a0afe705741f642db85b60aeabf8c23507920ddabf7c3270e9a1f520d4c03d007206a454457ed922e2f8408591c8afd75f7c5a057e984aa1642bf3cb6b09ba2e7abf2cb5b069e38dc5a657e397722d2aa53cb37168e2d04a538b42afc32cdc59e8d4516695f7e59a85ed16795f7660b823300e50e261c486f0a6c71a049b157db87fa2f9abecc6ad1ef55f5e385975eabcb16b44fe89fb12ea35f435b905d2bca4532bead407166d5f4e3279600afa32cdc720ce4116f9553e5bd8b7716e6553c5be512d87f644b2721ce4315c95dfe5b490972efd3ef67de8b78af9f0cf43f657cd95624954556494b95d2252c5994d59974235645d4566397162bfc59883b92cc52edea908bb7165d5f2e1d083ad15cd5f265d78bb3203e2ea2be3c22f0dc15f165d98b2d080e2d0a60cc1f918321e8a2a8c5510a961a82be1cbaf0d5a2e826abcb6d1716355c5d05135846e44d2283c50725a15f067288974af7f245c92345058d6a1412bded0cf0fdd5ca627c851d2e515eee19d8231054539ee2ca8e7aaf73014c0a357b7845a1b72bdac0f306fd5ece19d82a305d21fbaaf8cba3170a2d9caf88b12af630f2494657af97422cc44f98b18ab7b16247bf86db2e1a56f2bd6c6d3008d5eae26d888c9d7f079c75f57a9975a2e7c3a78bb4af4f095ca3557a583be121abd1c4930e095e1626486fea5bf5e145d049af882226ba850c41125be0d1c1cd90a0af43184c360579f83e62f720f6c1ed032e066c2ef55cb8d560d1c855821b2b955e763cd8fbeae573bdc820571dae562fa4b8e579b81ce17828f3c61327c603cc1e691e70c260f345dd804710353cbe79785e0af33284c6698d2908fa41027f2c4011fca2462bc9ce711426286448788872f2635aabcbc613261934561c88d1528815e5682b87fb156d3ee67dc8b3eaf2710441b257918f1a011a82bc50304960ea4084905721554ee63df93b8af1f1454baf578d982a434c11c807109dd5e2e5c28f2116cd50062c484c92ebd298ea008a62af131d1436d951caf0f413c5a1578596b62c645b6946515fd5e0eb3f81ec97bf1ab45ef4f9b96b62c647cd8b6c9ce739cc40b57819baa005a2c9c45516b5163e2c785930dfd5dfe5c394f70be13ce65968b2b1e722c72bbec30b060e1c02188c30d06221c02bbdc21b160d0d7e7b986cf06be236abbccb690f3a2d9abbbc097012a11c2606d75f013630343805775ae1e2e2abb9c67f1b6e1c0a021c043008a1c12bb0cbab2ec22e6a29dc50f0a755dc642f8ce2aedf2d7c5b48c7f16cd5db65bb8b851d262ebabb5c019002e273abb4c347164d5d9e38286ff062a1f12bb2c71304ae1c12bb1cb790f3a2dda936cb5116aa1ab493657619a8a2d9abafc70517d21bfa2c4c58d0b121bfa2c8c7010b221c12baec50326d95b46b688b64a51f4a3c57f575b8d661ce2bacc5390ad55d5e174823eaeab0424575573b803e434ab74cb3d167e2d0c1c28b46acf3065c257560780a20a8aadecd610db6157403952e5acf22e0a745c3471d154a3e57b8afb070a2bd2772d16510a530fe61f8b529ac31b7c17486da935f0d1c1cd97168d830f548014135904a56f441481350ce65ba4b03886310425c4c80886c11ac242dc77289af1e2e) (q (ReplayFast.packedGroup 6 0x24e42008cd324732094b9f4be98e1e046c641810315fe2c645be932b06de012429386991e25112e98d893b17b22df457f8b1916b6112c5528a6115c22fa480483fd1a1a48e25ecc64f17b22bba641cc831052046c411870f188a41446bd9372a9272dcc7778b76a6e70d645ad8b5116962d345a78b4909ba10b44be98569c8334a4c2b4c838e1e31149b9931b19063f14a7a88210276524c08f83a91c8216b432785291699524eb7694f50ff616b42d98ac515122d34b458e631d460e8c50986830d0a246c837537382361c3c6229373079a39249758f6f97162e04af58b6f16be3dbcb4553738e1e311430b937324960e649758b8b2bd62bc45a6852916714da6356926ea64f58c422a980c9f8b3f14c188b6ea637117caed50f7a09e564c1ca50f1971a2e5c3a78b909e932a2c5bf45fba2be173c1b7cb6d09ba2e820f8cb5f09ba51fa0f7c455169d046e0f798050e1e046c507801f045e44c43ef85fb102a1db43cc87810a7e305c1e695890dbe31141b781f106aa21446e9c6730c724142675d0f7233917ee8758c1486df17640f8d3f52c2107be0f7870f023608bcae78dd5003e311460a90eb27da14543dc942a83df046c117870f141e305c00f88112b12305407a85de8237046c6758511023633ac2628f1d26361c3c36d87df2072096c04982410f1e1d1436f885d09f23d2462285fb24960e641e6836f06e607bc878882903e2374c5c541f1afa2392c0f88a12a1e319a40d1815321e24c9a675c70f300a61cc67545fba6361c3c08d8f490c2e00746228f1d0db61e3c3ef80ef2072096c049811d0bf54b668288f929f8b60c47e24f49a636046c387970b188a17bc27580730db62a0c07a8f490c1a20442f1905100164b647c9531b82361c3c6228e6f1b9e33ac262850f0db61e3c98d8f49219e3734a158799146d4c6e08d870f1cde20546e788ef0c2d47ce64f8b4ea1e343c45b88b0d169e2bccc1884552b8143c634385b50be2261c4b9862b1af62d6c3228b4a9ba72bfc58c8b7d2b6a16b4ae041f1923634a485a8ae9167253d47bb411b8e1e573c0f8811b19d64fb428a8dcd04b616426e6d77d1b9933ae98d980498b713bc36d4be995fe2c645ad95d5168d17ee1e697832f7114f630b8cc88237046c049809503e21c3cae7851504b61c1208dc1f10e1e010cae7970b188a14f42fd811b0f1e1b6c2498fab106f025c1a045fb8e0216443dd80148a7b60143dc97d682371c3c02180e900de21740f895cf0dfa17ec1e6825b0236025c18880c702ce05a429e882b0eda1d0a2fdc0e900de2174ae7870f2e16311466483792442064c8f9851526d2025c2c48639068220ac3b68faa83e31c3c0218d7303e217ecbaf8015181a2fa4bbe83112f7a1d143bf878f0eda1e04074853f2db220dc40885fd06f2064c06348378e1e03a45f4824102063114925839919d603fc06885ff085620aca498dd30c7620dc5ad8b3316963d3c62d8e4a906f11541ca8919123e246c6698d19127656dc41b8b371c962d1a41bc837154a2db457f956f2dd520de2008836885710ac1fb4ceb818e18140b486948bf7573c049825a83e31c3c02187010e0a1e643dd9419022e17ec3c78e1103e117ee0b0957283e31c3c36d8d730206573cb858c45219e5d1442e81f121e2492a0f8c1170c1a20442fd84ef00de07c40e8816b19d561d60438132b0e73e543ef92c8b0e338c42f050f1a26235cc1178373008643c400a87bb2efa5ef2878c11721e21812c30c7010fde5df412d585f8e36322a6bad2911aea02548a2514f868e453aafbc945129a245c030857d2bf529de76f95f714ed615e50989951e2628e455c86410b6a18ac3149737906220d42a4965382fa4b12660ce711f2619cc60d80ff2ca6580431d8f8701923bc4c2f8cc12e6d594ec308a12a09b2bfc5988b5b168e3bc48bd40f78c1a03dc2ef85e10aca13c400e84c5209a04640e6860081ef1834b2986732566306c060944501ee131403784f0aca7183440d83d11092594cc38890f1426244c4d0890b17aa34ac306881b07a23e4c306881b07a20e64c2b8d7b289e1194b2e92ad14fa28e45a4834726de61b49da8834b0e32124306881b07320f440648f9330ae35ec55c8a7d14722d6c5758b51068e49841b4836720420b4cc369871133a266c66988310ec61b0c44a88db105243ec5a758718c1a206c1e88b4910922d6c51c8a7d0d46075cc37c85508ca4ed2c36c64130c720a45a758579af62c72b9bce711ad60d9c208840716652126c31883f10915c8e33c8eb09de324ec48d8f93220e5cda424d72310921c74c31860d1916217cc2b93c51f0e616426284f100de03dc7788673103e5982c2cc6070c020734c2c57239092618c306972309da13acc368f8730de08cc114807301d640c2c37c83d0db961b67d38845128d61aec2e9144b0c3246cc2f57239092618c9e28fa7108a5c8a8a7c3fb229e3872c2fce712e6d5c7e30698609093618cc2b87190e262124a38885f30be3e9c9e284cd252203fc40f8e992e3e61acc38571fab4e24745fe971f0ce64acc27c86eb2c3561aead3986f30d6168c4f18de12e3e19cc8da92b2b0bf217c306985f0c0219cc40f971eb0d761ac5a8986d164d61c69448b571c422cb2c35d86b10dd61be58f8b4930db1154710586bac9a1d1cb188e2116a961a631d93c4b0bf) (ReplayFast.packedGroup 6 0x266c5098f630d461a8441888350a9e0b5c42b968b02065d2c53e8a39245259c242bc70f188a046c4218e491c822fb498c897d142620d416b8c8d133641dc4bc894310523344081882721e2483c2d786290a5e3bbc3958a91149a2d444f68856a41f5af45aa4cd192fa284c5c0969d104e2e120f8c70f188a046c4218bed19a22e04907882903e1483e5a68ea3167133463878c450236210c7248e4117da4c6408193e7241e20a4a2484dd16a22bd46688b8ca8932d245768b6119a307848af86a30192266c6688378a41f512426e8b4915da483cb13544996a22bd490794b2a7cf172c2d79572a6332d6c5c5810315fe0dbc0f086a3133a25f42e58ea30b5e47ce5a38829172d2fb608d8e491c821c3c4218c450bce2fb45ad8b7d174204ec1b78e7912f225fc6be894317ea3a8c82e8b4709f220a488d8b972f862ebc42886290e561b225f6c70f188a210c72091f3023e179c5f68a13142e25f469489a122de21fc68083032dda39ae8eb86a30bce39ac0d4818108aa23525f6c70f188a046c4218e411c924c64ad6911b09f22fb4b4494b31d462d2c82e84dd107720ec4c34bed8bce2cf459a8b3729ea2fb298cc70f1086046c7248e41106a0fe462288310bce0d6441483791f8a032441390f1292639ac6d18d4b191a25f401e8ab91472266c7b18f98a3e7179c8cece410c2e492a720c70f249618347248843188a390482894cb0cfe2d348fd83a50a5220a459c4e418e1e3114724924b28c61834b7b83591f263404720882903dd3e664ca8a130c5218ac91497369edb41447cc8f6d1e362d327b6d0511c83352c6dac5b516b62bac7208e7c99d75e142c48f6c97b32bfc58c8b5b1b6a2db2421c11b0e1e311442183cb19163924675871d0c1a4674c2188292c422094b498a19110e2f628cec843079639243878c8b19d61834c2188292c420d3c622931b0e3a2b845308aa515fe2d6c5be83a50c9a194442990090f324234120838f123646744128baea33b24ec72b885307fa4f9a675c843079639243878c452eea210c3878c8b19d6184c622864f2dd933ae3878c4510860f2c7248ceb233a352cc368b5aa3ab2bfc320882915e546765c5864110522dfa675c8430e1e0f2c724811b188a33ac8ce8d4b15e146769e783a51a962e045c5864123b22dfc3a78825170933ae5a68d3f1665320e4618130908718ec641884302361c3c6228ceb23e62d6c8ce8dcf1f0e4f1407680f5206237548ea8d73183e51248ba519d88aa46728f9c63b190633ac32091f30e1e3114aed85df0bba585407693190085585608d870f188a007c6ea85dd272e13c4038855f06821fbcaeac79929b320a4b08549f9a962d3a8f9c63b190633ac320870f188a046c6e78f87278a03b407a90311baa4e5c8ea84f11ae601c42af978106821fbc3cc91f3289320a4349949e99d71c3c622863b1906210c306944919d6190430695d5169a2d3c33f94d8abab184c3728a930ca6183422a8d4b158a2a245228b0b23f62d7c42a86990d0641ac49d8a1327e2484c18e958aa0d701240f08e9b1236378409892f10a4a44cc6858101096641aaa24cc830c1a1c3c622863b1086046ca24801f263a08ec287807105d216a4c3087992e02183432095d52bb741447cc55d58c1a20a4b0a5449a13e512410282e105d23eac98e55c1803e427aab9cf9929b320a47c95373803e4c66262931c9f3307bc42a484382361c3c6228e4910ba1e1c21e837110864b1cba2855f0bc51e1e42e884d0f0e34843c280f50bc64df400f84f0990718ec08d870f188a320c22581031042392442e8823308a0e646b98f99109a0fe421e97450b2a480431e8af3169e2cec5868b612632395a900d2e916953e667cc8dcd28561e64a6c863d233f2f4459d4c8f9906112c72483990236208c410870f020631148cf8aeb16a22c145a58b4f16662d242d7834f09ba323c977911b0d5a2d528cfd32b25d24c6c78d8a8d14922e345648b3b161a2d841a796eb09ba25f448d8de10b96413c978933d226646ac123920088971c3c6418c4508964614c21811b0e1e040c622919f157229f451c8aeb16a22c145a58b4f0cf216bc647911b16aa1ab48c988510f5e284c3d68f7920122282647c4f91692012426e8c8ea33f1c3c081919f26573c6c579519f8e1e040c54998430236467c974cf1b16e1467e22a81e11e3635ec6868853151a29245c68ac9161a467c354899b134a334c443883125d2122c3b182f71281467e3398ac914922a340f08b61009213742ce919f142e24fc974958b063a122a8cfcd1918925ca4291518596b645d678d8b9688971c3c622811b1906040c414844b104a45d4509967d2b5a2b845308aa516322d6c5a383a32dd6589a8bac91b1bc245d45708a61154a2bfc58c8b5b16fa2d1cbe183a525e20d3c46d90b5267a46ac1238bc716da0dbc2cb9132a2eb246c4be931b17d245d4b498b3d146a29e455a8b3316062ba454992f103c2286444390091a1a484c24393f1063a10544a0919f0b66419a8bacbe9123625f47b9931b0bce45d455c8a7d15d62d44582834f07520e440808b4909ba3c948c294570b96035c2d88abea2eb4c6c549840119da14a45e88a0d069e3d3c5368aa912463a8c0db8d0d22e92fa65a58aef2e6a14a459b444b8e1e3114414811b1906040cb10844b1bc22fa43278bd91696)))) (q (q (ReplayFast.packedGroup 6 0x435c7b1923523f241ec48b4fbb802a005c00c8935013200d44fa962510aa4024232880113fa28146898cd313423d8c725883522de52726cbcd971031373e1e581f09b07480c22a848709160b3cb8285a30d4e3eec354444b9b06461409a882911ca4f346c191851052239409a8aff16fa2d6c58c844b176621a46268b6d17420dbc81e4d83aeea360c96991750e1e492c6e7920f0bbd45d63728b190bce2d6c57f83a508aa2a945308bb310d24eec626893b16da4b7c2d1868320d5360e6c183cb30be5492826d2912dfd360e6c18ba91f4a1c4c1ea881522ea21a26c1cd8307aa4c346cbcd971035360e3728b3116b60e6cbba904d104e360a98ad2910bc14b4e6c188271f2620945f64e318bc215947c34dcfaeea183440d917525a60f5c6e785e1023638c28bac3992e260f2c5ad917526175c4cbba52d38e1e483c1e5971316b60e648bad04d105245d2826cb31068e4132907cb1907322bfc0648ae1154a29849078843188a2d6c0f08b6d009204cc74d96eb1e3647ca907cb1907322bfc59883d7068e218c8758b8b02122db4a658049025e417c45c82411afa1c14892c4f92081097e12f82a29faf0dbc8c78b9692535b64494942a808304540899781008137366e6977d0f765b022ffc5ff039a5d7a3a6cb1f16922bb4a40882916c215d62d7863d0cf230d2286c63d0b5e3b0cc0586e50bce3f5c5268acd16c62bd458785a30cf20124758899d1336267c4be8de112e63ccc89985250c52136426785750a1a25444b285351c521d345f380d70b993f5e31e85af224a18f47618aed0cf2483c35181e116920f1c0f08b4903a619e47898855166a111c7eb520f8cf22a0455e863d0b5e26744cd897d0b96173426b93bf10a1467631e85af224b13742e58c8d13365c8a874c843191d416630683cd254603cc668814d02a2217c98a503d8b46519489989611bc2221c4f193bb109e4dc2819c3cb0e26206c0f8860d16c22e4c5b8966b1722207c7b7cb71172e610c4804489889e312c7ff878b2732245c70983fd0eba4c2c2444f6da12a3cbe87487049d03340459c4e49900e301c94b4429878610a2271ccd3191a16bc9ba88310b960b5c0c385531c2621ec03088b1129a274c74084e301ba0d74724983f12e9138e00480b3265e138a740cc8d0b5e172c2a9897309ba133c3b38e4901ba02cc05889750e5e4f5a724cc8d0b96154c8e7983d17c1390600480b127ae4a1c2bb85349bab3e1c2f084ed0cdd36d6c298a9e8dd30ca42d1804903c21aa44ce899f1ace37847998e870a4a1ba49ac4dad8d0e351a668c6132546479ca3693e30aca19ba5f4d2bd25a52f6684a85110e16469410282812f1924a62d4807106810dc6036866e851b1c3c622811b108607c41e5882d08960a3441483cd07320d645f489291baa209c5ec80f506e233443068d732f0211bc6d683f704121c043cc90329b5b034481e860499a3007c828909f041221443cc86ff0a2a025423893a707ed2fa61ac80ed104e2f665ec932b15d52f66495882d17b22d845a78b0d21e2078402488311af6284c33990511d3654bc60d4bd9905a19e478d885529de55c49938eef142636d4b7b8f730c1a3cba495cb511e362e32494c70f06b231140f883cb105a0f341468829263a510c7b642d1a3862bd2146c1f1079620b422583cd0732210c3878c4526360a344948a1714320b444d0888715d22cd455a8a79166628d458181e124264fc4354920310a60bdc2ce89409253210c08d870f188a2094ad642d1a636286466988871a020d3c1688af123f64652168d31b105a5a1c3069194851b07c43878c45079a0e64421828d15d62bcc7278ae8851b3e4c33c8b4f0a522cea0f8c70f188a39240f88dad051a41445f681030cf22bcc5a78e8116750a3614688250e1e31144218e491c82046c6d681f102062fa43e58cd117420dbcbe18baf292a2d6c57f81e1168e56d45b68aa514c22b8434186850f5e4ccc5e38903125234cc2e9859d12fe260c5fa88c3110e2f6413082d109120ffcbed42d1865a0b4416686ce925334245ad8aff03c22d1cada8aa514c22b8430f80cd01ae0574494834f25dd24a64b287fb0b6246ac15683ef12522684354859d17ce14cc1fe892a99a339246d6828d104a1c3c62288431c82046c0818be92b5a284c7b9897d1ede2d445a48b5509ba3c94356874f19a13dbe08d8e491c821c3c62288431b5a0a3441295ad142625f40f8810317d23dbc5748b35167a078479280c92c22213c82c83f906f1416641a8a19110e0e942434f6f9c9236b43878c450236210c72081f10d061a14146810317d2187c676844f0802284c5068a1712fa248c4d094bb1d0229b457a8aed09ba172c2e98e630ff616cc1f4912507cd3a064218e8097d32fa45be428d9c8207c41468dad1c9207c4a65870f188a046c4218e4106b2467408f94c70d0a1a0c33f963d158a2a245a6968b16723dbc26e8a13141a113c20087fb0b6625f44918e6307d20f9c2e9817b05fa41626d6c1f11c823924421811b1052209c42b8bed1062284c7b9897d0cf22dc45b08b8d17223c9426e86ad19a303246d686ce97db19e45cb48578cf243c20f8c11b1c9239043878843188a2fb40f88b4b16fa2dbc0818aef03c21a8c4cd8cd319da524c4138b3683e31c3c622811b108639247208bed26320d640f88c8d12fa) (ReplayFast.packedGroup 6 0x2f545018bfd013200d442782450756092c4cb8eb30ff21ad41c98875015e193c7524993804239dc4008a0317fa264c01f91610032005c00a8935006a092c232846713ce22824c9c019002e005449a803510a6215468687b30d0a2282347c0211cee00fc8b0880113f62f545018bfd0032005c00a8935013200d41d5824b13ce1a3c3fc8347069e0d4c1a88eb3200a264c3d9957d274a273c43a88a108ce04141ca49cf8d1e008473b803f22c2092c4008a0317fa1fe437889a389fa5ac2347c0211cee00fc8b0880114062ff44fd824b13ce0eac3478bd513fa006400b8015126a026401a897505324dbc35b86b508ca268c45089cf10e9279e6b487b10af61bca4e7c9f7007e45840108e771002006400a801713f62f5412583ab0726011468181011b764e924d1d36f25ce471445049978ff61fdc759884f05311a3e3fb80211cee00fc8b0880114062ff400c8017002a24d404c899713ee47142dc85b713461a3c2f493049347008400a80170032265c4fb85b70b7239dc01f9161100247145018bfd0fee24d404c88552d62140c7d886f1036a299a4cbc0211cee20045018bfd132e279c00b8019002a519c4e74997807e3d848b0404d93f62f5412583ab14062ff437687f907260e3c0da86b50de609146be8ce918ee04240858ab317c201341244991876648fa01fc03f2c5a029e339867f29ce27da01fc019002e005401f899322fa006400b8015132e00fc4c98fdb1346108464980211cee4e0c60f83c310aa3eec223904303d612a46c68864807f008473b80150032005c4cb9383183e20044fd8c93274a0eb48048bd513fa334c1e18935007e026401a808b069e2f4422f87992046339c65c89171322029c923872119524f6a649c0211cee005400c8017132e4e0c60f83c304c200fcb588dcb13262f4422f8c930f3245d465c89e72d36264405394d529223f626e5c9972d62005400c80172706307c0108e771fb655f48ea89a299272f443cc87a9014e02aa4cbc0211cee40141d09005004239dc00c8017002a20144fe89fb19a62f544cb8991068e324c99e8019002e005449a8099006a20844148825183e264c4f3889317a1324e80280211cee20144fd8347002a005c00c899713222f54414936f1926117c4c94ce78032005c00a803f01161ec43d280ab29064f6a649c0211cee20144fd8bd5071e0e444fe8019002e005449a803510a63404686879920de029c05c80ab0dce25d24cbc0211cee20144fd8bd508ea006400b8015006a187c33c8cb90d2a2144181834726de3c4c4c9899722da19e450289a113fa334c320902914c745bc4d4c8d50d45265e0108e77100a27ec6be8017003200548e189cf13ed1ba631e85af1925010e1a48ce68043005c00a80191b96008402189f70cfe587a021c017002a006402290311c6a18443748043132e5f5c3898a631351265e00c8017002a40c46e589970041010e00b8019002a40c46e580210086265e09a8a0926fe3c7a374ce35002e005400c8dcb00425ac42d18611274a40c44fa881310224b4c05481e1008604d43748a09132e18f473786a9200a26744be92d48087005400b801900851ba696980a9073238d430893a52d62005c00c8015206227d46e58021015604d49fd86e8a5a738d44098611002a005c00c903107a20f1cbc689a89c6b006400a8017008a340c30486731b9658aa55bd7950fee2ada6e5c015002e006471a903113ee372c6a580a89f130d1cc104e359f121c3c71a4f89802e006400a8dcb015201140458f1b132204d441496130e0538d609a8a091b963c6c0544dcb8116006400b8015007e32ac8b088631b9640141e381f11c6a1c54b5889a31f1227dc761903114c53e2605586ab0496006400b80150a0635544df897114a6264409a9071274a415c3fd8f769c6b022c00c8017002a00fc6558dcb188a4012655c71b1955372e1ac80170032372c7c48829141238d44fb868725be4b4cb4d52df93ee5ac400b8019002a27d42d78347008a137431e92ef1d2a1ab405589e70e1e446a71ad6b1002e006400a8f8913ea372c4148a090b5e45841ac803f1a064b7c4d18e35274a0f4c30894fea5bf005c00c92d38e2a5e3274ece9d1c353e26b58886320e24e9400a8017003240c44fb9161008a022c33f8f8901561c3cbb94dcb86b2372a818c60d2061494622a839b068e0d5a907c10b070e494235cc5b70d7225d28bac80114062ff400b8019002a265c8ea917525a63ccc4fe8cd31a4624d404c80352012483c3298655178e02145f389db0eca20cc16982cf184a21b494b87b4a2eb1e9c7739174a5a71ec49a69175815645d49ed520fa012005c00c8015132e47544008a051342280c5fe89fd19a6026401a8f411dde20c441a93db13ce0b5c8ba80ab1dce4ed433c88251321475640089fb17aa27f46698c8d1a46005400b8019126a026401a89f52c4a1374a2b8e4b106a3c9c2e982d707f21fec2d885b30192061c2e38e13041a0d8c5f0900503ea0dfc1cc83c312f602a28bac015002e0064022808b22ea273c33988510f321c1a8bac0150032005c022808b13ee21fc3cc87030e225ac48b0887f1a020c0c33f8801140a26845018da119d227f46698d13105a005400b8019126a026401a8f131a9640241d58993015240f495687650432401444888312afa0b3c81d91d4a07b)) (q (ReplayFast.packedGroup 6 0x2e348198e9316fd065e0ac809107860ddc95882e90f2d05660ac8091011e1d1421a8779104a10841fc8197050a1ef433c90328f7b19e45c64285b0860a144198a1713423c4cc32428597662db45d08b9701562df20cbd0512dde20cc5098d292c450566048808f0e8a065c3bc828507f210840ac87130e3a20948288a370f321bfc27c88552b7220cc5098de11e265f820acc285011e02440cb87790e8a20940ac4599a75e29320acc4210866150c1fc835904c21ef4013895b1d8220044fe8a031a46334c4928f3310662b845528bb316da2e845cb836f168e381c8b385af2bce1fe435786b1043e0b1c16683e707da1f543ee815702b20c0c2cc8bca9d832ed45ca85af1d811ef61fc87bd12b616bc5ca9343172d1ef63de92df26862dea4adcb7b26862df2142c3c32582039414293ad01190a265c98f6f16c10a1614292c10192023c04881970ef21d14288850f12b61cfc1068827104a3ecc38982889f674ee4380801504fe41cc75f42899f8a3ecc1448ac1150a29045bc8b7b16e22cdc93b88008f7b4b7c144cec11002341c4fe8c8d22be4c12142c3c305121ef41428376851302441e1873f0dfe1c1c3898257051200540f3938ea60b3e445c652df976a2df41b78d06a5a709541054291852260b2142c6ff050a1c1a760cbb1173e3eec7608b6aa5830f0c1bc520788d600527d9cbb516da2e845be8801180e459a60ecb970d0e2e2a0cbc06f00da10d4077948b0f2d02460cb8c1d103e024260ec43707860cfc4308d21195e066cb394091907a02423c8d4430dfe5ad4bb34091983a1c341e18197086e36fc1bb80e505d2089c0468791290e159c41188210996510c0484c1d983a10dc4ad4c1d886e0f0c4118fb2832f10dc04783c30e8a20f40cb8dbf06ee03a43bd8d21104630747d9cfb3240e129c199827f241f1c042c887c4a40f0704a868c0c9f6712bc254827f27921c020cbc43707860de441e8437011e03e40cb881f240e32bc3868fb2a40f10dc1e1881f06f24a3407c8fb32cfe32ba60ec8211c6a08d410684370786098414884a7088e307440089fd1a46547c73486d10d5a2d9c26e8b76983b0d6456e8a5d173e2eb45ca8b7b168a2dac356834f18393e160e78f849c6b1c4c8ea408f878645b42b3855d0ad2544471a843706ee089c04684cb0bba510c0478c1123ab217c662408f878610dc971808ea2fb1e745d85175971a2e440f18b929c6b45b42b385692a223c741e18e3504aa089c10590310e821e32818c711067e0a6a71ad17508420fe48b685671e3a15741e1808d099640c4a2180f306ea01448b08e350e224c9271ac7450f1a209471a516187861c4cab18cc49c6b458440089fd13f6334c6be883314c22b845528bb317422e5c5c595b926a638d28bac3c306f20ddc076822722ea0232047c7130c350236046808ea2eb0f0c1bb822706f203b4971916d0ace3c742b4855d0e8a132c2ee84f9288645d43c68827104a41449bd917d0b6a17c46948a1310aa3f9cadc517d9a7e2cea8bac3c303e2186a8b6c3c3208610ccc334091a0a25862047c091011e00528b0cb95168a2e2483fc6871e2540c61e18379250a002c2b385e28ab31edc03887710fde15648184fe59fca42d2818c82720621d0a81ac42308d612aa818c143252540161e98fd98c22207212fc71b0c26014412f82a09f772dec3228b949d0b1eec3dc80149cef2c6c73885eb11b138d67d785b50d0e33dc34f89f7241e2f1a6e5c34f1671044e6b986010c0a044c08a9781288536ee4fe8973258136ce33c900930dd17ae5ea8f130bd63d3a681c35106a621d4298905a996f32dc7a74cfb803a5112673c77f1b2532a6102825a983b16bc60e8d6309ba235c46d87510ea60fe49778bf5124e0f9c3238c2703ee087a649c5af1bdd31de9f1946d0aca481a5ffcf6117fe1a3a60fc215000e49841b2818720fd2b3e4a18a0c94cf00e401d8e1a93ef2144181885493eb1c4c55749f1879e33ea4f2c6871e952626343898893a333a46d08e8713ca148a4e7cb4f13a22c324d1c3c71935264e2b385dc926b13c42f046b789ba2bb2107cfa519924222055c63d01533ac4053cc5d1f1501163ac8fe6806b195c00cc7551061005e1b48365030e0b5c6d94015802a029c42840158f32005400c8017006a02ac0229034813315442e54035804239dc01f9161041e02a41de880b13f62f545018bfd002e006400a8935013200d4125845525e20e544bd87f906a635ec4f388530de206dc3d98bc7134621c2107c0150032005c107938313e11a3e1d5824b2169083e4c980170032005434789f5004239dc01f9161100227ec5ea8a0317fa27f46468099006a083c42a83ab04960a641ca89970ff22b3cb4c84b30c9e172a107c0211cee00fc8b08801139e21443d980170032005434789f5126a02641d5820f1d0a0e1caf2420f804239dc01f9161100227ec4e78d6910a21ecc00c8017002a24d401a8467178e092c1d58d471326254c45b868f13ea2f545018bfd19d227f423a80990d6e1bc413489f70ff646ac2d883930a12043c02493f904f6083c53949f7804239dc01f9161100227f400b8019002a27d41258a0317fa1bc404c803512ea268c56746b793ea026401a87f70ff21adc35a839310ea02bcb128ea4939f264c00b8019002a1a3c4fa80211cee00fc8b0880113f6) (q (ReplayFast.packedGroup 6 0x205c4118e39078e576cb7b85b51c863fc42da8e3f1e362baa71cc82110ba205405f860d20a2184c411849b222638e45878b3d17022bd481b8b8ca2272c045928b2316362b9c81bc5b51c7d38e624d8823103e217440a80bf0c1a184c41090511c721fdc8ac86ad2bcd38e624d885d102a02fc30686131042205c81b88230732207c3ff8e711c7237ac59c8b3b15d245ec4c391c29c7339c4828845f1c722bc45af8b0b0092086c8bd89192226476a8bdcd231a561b343658369099a1d1406485e31f4e199419e8170a22723b413c8eff10b538e622f8e7108f6414471c8af315f216d4bec956309f23cbc4784e3988be38e489781090b6a246448f8b9116c22c345468ac91a4634ac68c804904361f0c70b813110b6075c845503790ba205405f86130c1a205c1cc903686470c8c5e35037903e208c4109051206e001459c85b5167540de0028b3916062ba459a80491d9a21443cc95fc817f217440b8823104202fc1e683d3206e00146f2d613166502fe42e88170732207c4118821093602fc7ca83c721d22b0c8748da51bca3fc678d8b329bcb16bc1a7949c9b4b2e345b08b0d15e62cec5b894e5171d02fe42e8817103e208c410849b22f636943fd93691bca2e345b08b0d15e602fc5b84de5873216bc5848b5d15de19e402496d510b61fec3cc96cf16ea1c0437f824109f20e3ca12891c9b4b0e6473893011b4a5b545b98b77166e19e4356885b27ce1e64b6782411fe136969808da515ce2bd45728af90d6e086c356863d1bc936968d3845f1b4a2c9c5cd98450f7a4b54b8a89791286444c42d4da5ac3e57948df8da5163d587e5898b070d5a369631e8da4a6032e345b08b0d164a2bccba18b70a2f73384738930122f62bbc5798af90d6e16bc35696158c7a4bba8bdd31b22f64da490085af169e1af459d5369964a16bc590517ba60245ec59290e1163545ee738917b16aa2d2c5a7936925a945ee738961322f61ab4992517b91b624ec8bd56139e362ceaafec7010dfe090427c85f1284a262a8d3cb1b166e2cf458191a7166923c65748af115f22bb457b834f11e1579e5a08b131c7e2be2af2c21b0dd156b65a7844f167555ce063808caac71ff44b493e7124225c412096bf2b825494afe555396362ce459e8b3f16762cd433a975ca37f46fc593552f89f2606a980c7bd26022dcaa4ece9926361ff44908f930cf252745c7552588be554aa71c3cb06f143de5c18687171d339e48d90f689371c5442e88152a4a1c543bf86dd05c21b6c42e8ce7102e0a3c11c9487003e126ca71884caa4b1dfc38a885d2e210c5618a83070fd9521eb8894870db9494e92989e2aa232c4c3a78b0e9a8320046a08d808d6f1adc5774e65962a2c0c7328b12a9ff2da45b39633181d3cbe79786fea33307841d29198a99b0f24a6654e78cfe2c8a71fc109075238fc73e54d387a609baa4ac4f929294c461e58235301e0a8c1729310a96721a440b5311846a4c42a4ecbf1161944ae00f912aa92b1e6484a4847846a603c3c488472999390e5818b05161a19d472154938e3239ba3f1c4371a421f8cb3c8378a90f6094170834099cf339c3bf8e2b10ba1c54b859467ae2260941a040e981d20232a32d0d31eda5e342878492a8af19e4b14544990be4062a22cb75026a3f745b850a98eda42a21a1c4a9095e0c241a1542b8e261c728ccd199261950862ee8f7f0c7103860988133015e0382a0dc5910e0a427c249973a8df3007c00d94210df21b72739c70b1ce63132a04c6ab0d62094a9fdc87109aa2f9a9f3c34f259e413a9edc0f10342177a0a6c613079a03cc0a653d78a26163c95953c990524142031c99d133625f466985fb00c64dd29d3c82907c24e9c23a83d110464f2438c8fdb198e28c45588b25165a2cc458f8ae70b5e19e4758899d133625f466985cd283620c49ba80d725894f2641183d108ea20a41f0910b16d22d845b68b1f16c616bc210804506f2284c064897d0bf5442e144938f277e3ac4885907714b22ecc9bf897d14263d8c41892c526e94efe2d7899d133625f466989731fae3e2c61e941b10624dd43158acd2ca50a2633c82890f794e9e41493a71af619e45928b9310460f2c4348fcb16c23dbc3de53a7963a208c1e58b5b10d23f2cc1c8c3ea74b2da45b68b63070a2d929c7cb931ede2e329c1cc8d13363ac43a640a9974a2d940548b98a6ff2da47c58b9ca6f73c6c5a55353964a4cbe78d8b1ca65716bc61a40aba60202ac3a6530195ea61045a840aba6022cb40558b24a60313749959301169e02ac5ab532b95f602a4579530181b2078498085d2a64f3c6c5a45305abfe4c12992cb911e362d5298ec67916e14c665968ae7163a2c7c986c5a310d54c1665c8b8ea5bf065403940eb81d60232301c3470c054b0634297bea5632dc47de8878a4eb50249324a3facfe07aa066c5af22be172ca0d80d7019a28fa8b3c7b308c2214a872c64120e749d47f35033904a426c3a14fb38d6a43921a2c34501265c72760cabd150228f45b48b6116da49dc59a4bbf89e22efc0464a378c0e17fc300495b8dba1b6c11b84ed00e50a163ce8af8832f163cbaf41598e1a4a32048c82702b22094048808f032e1ddc03894d30e261d149be80c90e7e1bfc27c82850f2f2dc4174d0e1166d0a16c2182850b5e17344be8a13106243845a34285972e) (ReplayFast.packedGroup 6 0x1e645aa804316ae217673096110cf2618a3f1d15b17a11ade4ac85a3189643ca319cb5b2fa62d2a297c52f267517a698e8ea28baf3a6c098449b869225a205fc5031e8e3802021c5e9017e1c6c029870f0936175c47886b710461f8c765804311e21adc05f871b0936014c2eb87e31d963384410907511e21adc05f871b0936014c2eb87e31d96338438788230c6620843558c0b0d0e4f1a35bc8f10c66175c35b8821017e1c6c24d885d16e62d745b88b0916961aac47e8b6f1d862c8472196fc91e318cc2eb86b7104202fc38d849b2a6223c45b98b5d16e22c245b786ab11fb140c85589bf12e2294a478c85d20e118ce2eb86b7017e1c3c42e8b7520e21adc05f870f16ea18cc3f1d1a70bad18ce35b80bf0e1e2dd42eb88210e36014c24d8ecb21ee33822ebc633017e1c3c3f186b716ea175c71c46338fc624ac2eb80bf0e1e207c411871b11e218cc58388fd16cd23c641180bf0e1e126c40f85e910421c6c60488f08baf217424d85d691e33a64659824b1d3223c41d48dcb0a062ce46f2c45f27cd372e74c90ab137226fcad789711eee372a659cb0d16162c0c28186872bdd302605f870f09362174495881f1d32208c410871b0c1a444c40c912f26360e6427c915922f6092c8278de49257208c35b85e9017e1c6c24d8b7316122bbc59b8cb30d560ea4b6a93e68fc7208c35b85e9104202fc387849b0fc62ca45ba971f21ee41f23f1ce710fc61adc2f480bf0e361aac6048b5d16122bbc590966519660ed44954c09817e1c3c24d971f0fc61aac73885e90e3630245838b0b26122b92604c0bf0e1e126cb8f87e30d5639c42f4824b18122d7c58f8aed02120e749678392981302fc387849b2e3e1f8c3558e7118122b9c880d0571645302605f870f09365c7c3f186ab1ce217a4410821b20fa0e746048af30d0e2bc2604c24b1257012460447e38d6e02fc387871b09362c9c5878b6317322dcc57a971f1c062e0235bc7e3017e1c3c49585c10bd2208438d849b10ba208c40f8e711d3225a464e948d2022369431e91010d6e4bbaa46c0bf0e36208c40f870f09363a642f487e31ce225d44dc93d91042414483e95f12a4a2ca23f1c0bf0e1e24ac2f4871b0936217441183c7103e10dc3f18e99109a0de431d80c90b9a25e461488d9069e4f6235bc5c109ba1adc5b092d5163d24ae410892b16c219e44118b491d462cd2495c82110ba5234411892b2b5a527476194e59a022dfaa4ec821104602fc387871b0b82126c42e8da49257527442e892b09ba208c05f870f0e363c6c5828b5316663c64575549da91a24ac4118821017e1c3c42e8ec329ca4144a4e54e596a62d34599834f0d561a1ca9e549d8b8218f47c589791afa393cb4a492b9042126c495548d893602fc38d870f10424f1c33c8ce0a78f2e345868b8f169e2c941a3824b293917a641080bf0e1e1c6c24d885d0ff617a47e291db25b24c149a993c70b5e092ca4695311d862d3c9b4949d8746390c4bd548da78e16bc05f88210bd21c3c38d849b10ba208c6d253c7817e20842f4849b25b21c6c9748b4b278e0834b329425878e10dc1bb53c78bd202fc38d870f10424d4c659930523b63f143fb885d202240dc1d4804904f223ac6148eb3103e5b3a9a9cb8f0b5e2dd2982cb610b5e2d7296ccb8d0b5e2dca8edcb0d0b5e2c2281bcaef0b5e2bca335c07100da19ac21c4787a78e2e0a2f4c8230fee208405f871b00a61c3c24d8787206e184c8d38c0b1d9616d46708b8d161a2c945c785e9073a572a8d3c61309362174761881919c219cc60d86010272177c2f0866524d140de42e80bf0e1e126c38d87f710461e1c41090371816207c3068819073244bc27c930526361fec3fb915917e245ee9318b12a2b324745fe90ab161a3c6c582512f8c02181cc2c81cd228a1782605cb4d16162e0c59c8f97123a2ff4759881f2da51e1e41080bf0e1e1c6c24d885d20e2302c81b91131646175e1e38d2f086e0de42eb8786a227217483880bf0e1e126c3068f712e3d40de3fd87f70b6a2d845868af320ae2e3a605c85d20e2207c05f870f09360d64b8f87fb104202fc387871b206e444c5af8b0b17062e14578821b073a01241258c0b1ec1444e2da8b61161a2bcc7018b8ea0fb02fc387834719c21c6c24d885d20fa207c4118e992b5e24644dc907127b20d1c478845f073e44bc8ed507d868e02fc387882322b2208438d849b2226207cad7898720fa57b2889c45f2aa541f61a38959130e5a7c88981a9073a2fc48ed838f072229445b293630d1a17c41238243021641f28acc0bf12321c3c1a3849b103e56ba889cb0716163804588510189362c9cbb49037893602fc3878b990e362c3c1ce824b206e0e3c22f8823167940de24d80bf0e1e2e6438d8b0f123a2ff47b0910099c3208424d892b017e1c3c6708e3996a602fc38788211e362e3a670c0bf0e36338471c8d7b160a092c1ce90b510462cca71cc82126a533864109353017e1c6c3878ce1206e24745fe8ce91232348c3558b05049642ac10d839d1c7209e281bc821017e1c6c7218f1b1619390e48e8bfd19d2246469186ab049642ac10d948d1c73146c6334ce1963e2c1c5a48b652586207c5b3404396c62c7c59a8b071692010c5b240bf90ba20844118815017e183471c8ce125b138e6410885d102a02fc30690510c26))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c2c486ff2b061e6431c863b047a214cc048a1308be3dccbf58b4285c7338c09a40f9826a03e408b801f0e26510c69c97650689045e4148f2281f3023441081350e265fa412a87010f8a0c2c3cc80c1105201448a882a1053a0e641e8820d022e19ecb1f950b17be421a060c1350e26373c9e680c13032185a060c0c101f2208409a8dcf0e2639bc4348829088218e4a0188bd003e4a142b287911e4503e609a8dcf0e261634171806f01f222f2220c0c106aa110445ecbbd0119110606081350e26373c414801f117a025479194432ecd0b8e29c858c818304d4220820d1b9e20a441080c116822d0c59e8b472c421ab473a40c1826a0b8c00d8ef926fa030406493cd1b9e2084a8e861722a235c4509883117a2577c3ce90869ae320848a8882912fa117ca8f961917a219ccbb1860b0c9e174c27c84dd1ae22da277cc821026a373c3898e6f10d21104a8e83cb10520fe41ba849d00a2454415088330482284c5068f731236248c77c8b41166e5f7c5a14ef99f6a3ca40a98ef89e475864a61867f170a2b2c59c444185c604d441083cb1052533c1bd819d088201448b042e3879604d43898231299e0b8cb034bdf8f3a2f7ca404ed1895e129c0e093849c732d7c5c08b852cd62e1a6e5d31b181d360ebfd834f166e2d0c59e966b166935c66f08c0f2ec12ef61e58bbc8b1b1634bc2853e9a73144437f458d8b1a1f14b628093280133866a58b8499b31834659d4c31af51a5e2c7869698bb0f54c1c4a659e1e2e3a267c2893086442c2678bb314b22a7458a937f173a0d1c1ce8983191a25f410d89151336284c1b292ad1b65133e758899d133625f46698973187a172cb5191cf1fae3cfc98392310c52214426787a514c9312e33c80a8986b3c8c5c84c2d800a559c605cd491675280612090b492571154194839d068e179c20888fd25f624ac5008d0d10a624ec106803b0f32359c487891b234a49541b3936f20de034c5b94c09868e2f8e1d7932892570d1c22a93d491fb0ebc5e784113096284a055c63d0cf202aa45fd0e116052106567862a907f30fc5ad474d95ce2abc5744023882237c40118a128cf7045c936867b17665fdc5d7467baf265652221caf3171e2dc45b08b2508862c3228dc3470a3519de33b8b768a3725d446c89b912f23acc92f8ae525aa2c32258cb930cf252fa0fec74d16b906ee40f8849018e06eca228b768377010c42487190e3a5124063813503760144b99885d096219ec41f87fb206e16bc9b49305172629245468ac9169e03642d1879b03c20ec428d864d0ca207f445f8911133e289c75a86a701fe08343398c2d0dbd07f63cd85af0d663ccc5fe89c91ae25fbc5f185011c26258c88681fd0e79146e0f085a3261a34cc4ce899f1d3635c428d8132907f1c6438e88492892010c063813500a25ccc33d885d107e24ac47e884115e523f696a88fd169d24ae5968cd9164a2c7c31e85a32632172c4cf84cd1e66403247ec1e125aa03641d88b9316c2173c3cd85a3099a1b6c3a287d313c63a6c75681330a363b4241fcc8d1336260c461897f1e661c6438e88492892010c063813500a25ccc33d885d107e2e4c5248a8d15922d3c5798b61164a1e6c51381e10b464c349ac86a70e9635c4328857b036e4e6241fcc8d13361c6438e80430c7a20fc57d972315d920fea248043018e1c6438e80512e6632344cd863d107e4c6242ecb5315ee2e3c5d28b7526a62d94277863d11f906ee42e81bb011923f662e930c90bb212441ec71928e906ee38c871d2892031c47886bd104621744248043026a02b440f867b0376083460a46bda702386458e41bb9ce206ec5758b1d0dd22d3a0ddce7103760c865c98afb0dd22cb20ddce710d7a24ec0dd890b12263274604844930060c84359936911b106ee738883d1d6a06ea35ec97d121e302441e84490d7a06ee0dd8b1e91e31c6438e80512e6521764249449018e04d490048419092010c09a85af25aa13bc6a48afa907f010c2d7863d0cf230d49c18b568cf72d5457c8b910aea2caa33bcaf917224b5459544ef95ee2e3c8578b28818f208c0634345a76e1f1404a8f4c818f512438c871d1092010c0638705212a5d941208051103e4c4447893b71ce20d1460a820d104224ac6468d2b18165cd408b43459e9a0254bb340c78086212438c871d0a2230541068235018e144c7988051068a0e6408b8e71103e1e6427796c7107a3ad47e941bb9ce23ad458d84490b460784592863d0cee1aa433d81050376269241ecae72c762ba233bc5a31ce257d40f08eb526d22ac453a8b1b164a2cac31e86a9233226744cd89a507fa0ffc4be8973110e172c245970509b214bc9cc86770c5113be021879909de2d5c42e8b5489df244c68c956f1a5624e44d08043022e3a7c5a18ab514f22cd457481e11b050c86695893907f612348a589131a3255bc64e890b1246243c8b994f927aa121c1f38a6d15e640dc57c8321064e077c156863d217219dc87a411796962c8459b83fb2bc234e475740c790921c642888c15046a0834a3b808d0e3a090412b8281283260e41379003022e207c4108823108220fc41e931b1ce223f4c26892b09de3234695892500de03f460480c71816054cab28b20981730247278af30c062c92604cb3b166e2ba496a8b1a925724649c0897a91fb010c3f18b3291e3) (ReplayFast.packedGroup 6 0x2e4a64ec347043645c2620cc4d2d4a1c2c30988ef18335194858941a97bf184c40c44cf88220d1c77642898c22133c4d893cd00a64164144885f16ae3c6c537c82117250a262678611136221a45bc84cf02061c2c1ac8b6908ea29bc144845f221629a64148b4285132da45bc84cf14de18449e681030e162e7426e8bb300a626c41e682890ba603240a8849f06f10a264be8a1310aa20c41448825151d133e5968a6928562c5430883d31992014c64d9567099e20a43088cc9173a086c1ce8bb3068e2f7c1b480c91f0e46c40a88565033619ba5efc91117ea54d45e1c827175529de6b28364899f2ecc5578b9d08ea0d1c5b48b7910522e4c32285af09ba133c35892ee94d32cb41a3861115b22a7452c8b5725120e6c5348cc9173a29dc5d9923f082246544878cd3117a20cc5bc92b92d7529dea158a7694d30f545344a779046559a4e2d23f08222712534c791172620a4ab34a5b8a2228da45ecdf124a218ec8fe4889803e14447b647c58f323c7a3c8cf1b16ad19ee21a84a48937073c60641d78c7a13746f140ab96f219ec57d80ab0e261c645d2813516d22e743558b9325aa18f42d78c9d09362d0c41181d7176519ee5bc867b172616bc31e86110d822e749bf897928562e9435588888cf718443608575904a0a1a055c57506b22de457d80d9015609bc5d995df16d2075c5c9882916865f141a4980683af2a7452c867925aa32344be899b14261a8c9ba81d7082e61ba055cb7915f60d645ab963f098620a45d98b93037602aa2bac35907aa0f4457d8b57196618dc5bc963f105215d45c94637909211f22c8c591103516ae3a48dfc8b231c54b1486730b1b20a40074571850e1c7a29dc0f32605143e0b694dd1042552c3a787a90f320a1c38d80f904be2d4c6a58b830c1a127440d8ec507322f34aff8cd3289d097e38d83d12146218c19f825f012e5b62251c1df0d4d1276306985e850f05b407c88210f1a127402388212a3a0a1c53492e5278a18ec4188a13142a3ab4799951d2b4e4e94a76886f174a08fe78b823f19090a1e410951d050d127641080f908fa05b4750447d8c1a43ac40d83d110d10a1e5d088210c6e532c4108bb31752552c5d785c10c3e19cc2b892b309f2356c7be89b91d5a24344f197c90fa6168c60c423f8ce613e4959416d81f2208438982a102da1834028823f1b9e39bc1e58ed92a3a1e34434982f050e0a8c1068231254a11f41fc842106ea178c26690252dbe126690686d088fb3d64118808d06f24a9407a85d900e614ec2d59758850f1274907827f06ed08fe38980f902da18341508051050e0f44171825504825c4c23a826109460a8c106823f05861834410951d296e1634306849917562bec5ce94c3170e0e7c94b8fcd1a4611f224cc60d09321e742c8887f170112663068ad514aa2be45c2850f0cfe042443f97991c361e9c41890290932194c7fe45918f3a4a5c5fa8d23142a278473088310d321f4a251c0f902da183438982a100a20a1c1e882e304822084b89831b296e18342c684a30a1f0e7c287458da37621fc59144a38c1a2084a8e87ff0945143e57c91fb18fe2bea251c34708f612641c78e1b08be20a4ac94499923224746698f332ede40244368441953a2b645d594c311262142171d5c130650a1e389828705c50c2e742870285c757543804297aeae08fc0388170850f05b407c82a104821834b7a88210c1a5dd435e82870ffe0d1c23d829714fa2ae45aa8aeb169a19fcbcc8faf11250a5e30688211786246448d8cd3082220cc6bd8455052e1d3ca6342878c1a327cae9416d82da1e6407c8713102a3e941e88399279a0a84410844b10d21ee417182870e0a0c2c84f428799ae0904220863b10520a1cb0044418bbe4124a104287a636339c509416d81f20b8c0b6828685c74f34150871301ed0a1e07c8713102a3e941e88821279a0a84225886907321c0437f828705c6025428a830b892633ea171c0150b1e16242878fab10521d149cb8e712752178431d80c92c0229dc50691bf1cee2c8a150c613053f0f547d240f9826a0a7c07c816d84ae423207cc1350e2603041ea816d10520b8c00a80f91b9e20846b982a10b210b8e09a80c103fa0a7c0b683d50e2620a441080f91b9e1c04150c2412636573486f8f9329965a4c3a78a132fca246c9d194e6853f05b4aea41fd8c22045452d40f9905220844348fd901f105b6060813528562084b89882901f34544b6f951d01f21ab45d596972f162dda07ccd83188238dc71c40c181f25c4c41480c12636208402881fd063605b41cc950b11ca5a4c5098a1912fa221c6b592fb1696193c8ab41fd80a207f441480c1026a39c4389882105420a741cc820d11ca5a4c5099793121e5b1a0fec82901824c6c738882103f905b6414813501824c6c7388713104205b414f81fd84822394b498a131432246c44398151ad505b64148135263609fc623908c822f1c0414387f281fb2d2c59b97631cc503e607c80c110425474414963f11ca5a4c50a8f3303fa168c3e9976323760a14261915a81f303e409a871307a205b408b82e32c0e0f4400d80c1026a1c4c11f806d01fa0144c178ecf00290b8e06081350e261a44185416d87a20ccc17184a3093203e406081350e2620a47918fa530320c2cbb380150bfa05b40e8430b90424544a8e81351052)) (q (ReplayFast.packedGroup 6 0x2094863467b878619ea537c0c91a0d26ee64f8de3169d1dde41287750eda431c3ba8825137630b43bb876d0e8a610c38c871d1062284c50a8a1712fa3ccc4d092b114de2ef48af80d91c752ef65c98b8f16c21e7c43749bb985a1c643b68637104a1dd43b68745177a3b645d28b9316d22e1c52989bb1fcd3b668288ecb0c823f9c50b89a10d42168c767cd4716c93b2e5c98b8f1d57314c5bf4ea1964a2abc59d4e7781062bea537caed14de4422616c777104a1db44138c2c89df13bc5ba4c2d985a4f02737c8272a9138ee8de8f1e9bc74e245a64d7181e2184c0a44c8788924f0a549ca9315d60ea45824adb97662d0c57d8b572bd24f0c5c9420b845e082a3bbc8270ef21ddcc1387770ef21dd43b6931b10d2546430690eb0da62a0a537c67915e51dde3ba88250eee1db43a295cf14de4b6c56d843306f20324b2298431062284c756897d2a924c742e6915f0fee476c9a98b930f3e3aca5decbb317162ea46d68b9695b7573ca598a6f878e4c6ca548a6f15b6535c3228b9321822cea56dd48f16e929be4188853142628648b2891b110e5b0c3cf8b3f1cba2c42086c4af021a12a24c4c79f2c211e46b10940729451d36a8280052a1e1d34b108b1b1c960364509897d121e174c85986028cbb20046a389fd0d06334c3c592c082d305a404645f5941e03a41bc45c38b5a31622b8c7f71062170c36444b1a8f651e2086c30927e501361d58a0313f601345fe8bd51afa4934855810d0fee1fe497391c7204622821c4c08f301d041e3fc85030b5e261c4dc83890be9020e0418107026a2e4c6438083020e04d4258410781062e9456c8a9d14b2184c56d8b2d0cba2ef45ab839b0f222e4c4c4928914de011ca488b9d0ae21aac083877b1ee648fc5d94a6f8c26020c5d28adb165a2ef45ab928907362b6454e8a5914de2ecc4348441103a092c1ea8b1494df1e445374cb38c8237c25eec0ff1c352efe28185b50d6627bcad947918f222ef632e8adb0106184c1e9881b17ba1c64a4895670963209c258498981e2197c2ef465d8c262da40418ba5177a2ecc32e8b93177e54c440f8b871756140c2da86b313112efe3098bbd176619745c980830cf24f925dec613177a03242f04bbd977e2a740418adb165a296456c925116ae40445de8d70977f2ef45df8adb0106184c659880f2ace209c2c884b09ae3559c6add4c3104e52fa659cbbd162a2b6c596861315b22a7452c8cb30c7630245ab83d3103532ce30985dc977f2b6c5968083174a2c541258b69173a2f745ab8e4325124e8a5decadb165a184c5b48083174a17742f0863b01925e845ce8bbd261e32cc5df8bb299672e1c281865d29862e4c2da936c977b184c2ee97a10bc2032431d8bbf1766212432e8b87177a2e4a5dfcadb165a2f744d78b56977b217c6ad4adb8c2603cc2f0814d15b603cc1e686131e0a4b8c5de8231011a139c9ed807295b7184c00d801d2f363aac9f182350aca2efa0a6c0f3079a014c951814d037e3b2c27692e315b60dea0dfd0591d8505360a683cd0c263b8c0df979b28da04725eeccb317ba35961e98ce78c26206a659c3d30c26326a643d0e116852f765d9808317ba321c4128b92990f020c5d290e1104e234a5eec571096127161a386ab073a436a267c3a3099d110671d93a2887f0e8c1a389c4851318ac314817b096a2f72041cce70512321c220886908ea0f4c041428985122e1c21f89791afa2de48c594f7298632344cd897d19ce047c54e8b690d1a11045d988692bbe3d8c68089f708ea1a8c0da88d488830a24a618cb2887f11046738289170e530c6438b79087e2e746598bb310d235942164cb3904652c221fc43f0512530cc1b8b93105252c221fc2890882321ca7b8b79165a2da41e68ce7170e33247d28b9d00a6137473c85cf2bbe032442f9303087e0de2643cb2d079a0a2430982a11992014c765444199ce32cc23a83d310be35c4041c61319922e741508b6900a62ecc58a881b0512530c5c386e515b22a7452c84411cde321c4ce899b1cee3dcc6698081010654d49ae92ad20523b8443f4c8799922e7414494c3170e1b9408f90d70d46378c0e98c869cef086c4ce899b1ee634a46698a2b0d9a4d74956902913ee1fdc35897ed1c2539be5d9863b0c822e4c2ee8e39904a5e42643ccc9173a086c14494c3170e05440a780c901fe17cc3fb87fb190e1b32220c61319922e741508b150436014c5d983592ace0a24a618a591cde266c71c81d300d605441a3839d01920da4413890f14261102737c11f0dca0a245c382a1162a184c6648b9d16d2136c6f185c115b22a7452c8d2319a634aca9a92ad2052384c4ea887f13ee1ed41a3839d0d1a307c7284e39899a1a8c31d85dc9b0702046c14de395b22a7452c89871a52348c669899d1ec654d4956887f13ee384c8fc89d51b07020c3da4d7199ce32cc42f8bb305122e1c5bc842d1aca3ba45ce4d6599ce217caef8b790512530c5d98b870e163fbc4c3899b2efd356e9448cf699670a246594ce78512339c659ccb316ad271610d89c499cf0a245c3811f08ea0f4c838941516f253dc5ce8ce716d213745d98b79153a577c21689a98cfe25e4646897d18b2266c7b18faf13ee26a2673c3d3282a2e74144907129ee2de45b484dd1046207c5a1834f19cd33ee64a912899cf2eac41086ad2c2a) (ReplayFast.packedGroup 6 0x2c6c51a8ab514f22cf4aad874f0d5a2b7c64e8d1f1c26090c72843639c720d8c3298b470c7e3e6271cc6550c8635be7cc8b4686c70d8c5a38821103e2d043ce911686c70d8c59987cb1d022cdc31d802f105a190459d8d6f0c260f4c71c85dc9adf2ba47408b370c822cec7d68b03146a2ad453c8b351e960ea402485a30c763e1c9e280c9099a44cc4b08da1118623d44cf8133025e1a6c6b7885110aa1e941c5895f064a09ea71cccc91c72206a7d6c36316663a0459b802f07a21c4c1378b470c822cec01787130f9618dc7a5cb3910fe1e74a6f4d0f967221fc01787990dfe1c04508c4f90482227a1b1cb351d022cdc01785a31dae3eb41b182a10c2628446cd802f2e5a168c5818f2d0e8a1e9c3cc8a35156a29e46058bc7167a2f9c3858cc91e621b7416183cd14af081411c4a118f9600bc7408b3706c60a845818329134a221c7a543639f5a3a0459b8ed70f9600bc57483630e2618dc9e743638b4628d455a8a7916065cb479680490f4e0d8c4d289611b36149460595f709c90d8e1dd80490652078446188f5110e04cc6878a1128c20d8c4178a569f5b3a0459b8ed70b461f2c31d8a35156a29e44f189e913d637844d088871b364e647a58ae903c21a9c339867f16724f1495984cd23693d2e0178e81166e0a845818475263605341d18b1b2b1a4bec8744ed78f4a1a0c9c84e818b8218f47cc96209b371a14b7d4c0b8b464e64b8187dd0f4e245ca234be59dae26d24e8cc1517ca1b7a3f4c3bb009233a44e890b31a1d0ade5f887f91d6500be0178b33056e04d4b09402f967e00bc3f48b43056e04d459d8b3700862d1c32288630e2a16bc8978ae91c56205c58d8e711e960e6437486b3041a42a45a04989841a180a3f4cb3f18160ade6cd8b431312366c5a18b3f0fd2183415b47e9805e1fa41e38d9b22262cec33c95488fd32cfc3f48b031b362d0c58d8f0f16663a04574839d04962cd415b85a30c1a615426692911dfb44cc07f963712ad3a06897802e9b371fa45818d9b16363bf44318b3307464c6c59f824b005e2cd40a68ae91d0201240f08fd327b2413407f8e4707293bf60178715167e1fa458190eb16722cd40a68ae9156e31145994d9b80862d1c0178715167e1fa4581824b14a6218c8758b3919362ba47018b349937184c77a4a53946a2ad453c8b33263611023f4c7e9167221245a38a5319822d0a529ca5307a226264c48b3e8fd3294c1e58b1b07aa0f4459f87e915d22ccc51a8ab514f2010c7c48b4694a700bc38c8a53199e2ce464d886325d5326e0178719199e541a529cfcb005d19d633a8efd14a5300e2669854805f2cd40178b390cfe2cfc59e8a35156a140c6b48c9b1a523ab460185f699372cfc4698043168e2cf40178b390d5621fc3d987990cfe35a42818c9b146a2ad453c899d1ec6435c7c9900904be2f1c5818be72156366c9174f798cfe48d47d68916805f234c0218b47193633040178b0299831834ba38cc0805f00bc59d8679167e092c64d860d11a62cf47bc80ff0c0e13e46aa89b9138a2c6c7b88f929ef3234c59f8c9b04962cd4130860d1f26218c8088d2f10322ba4738955b0732012468f402f99362cf44698043167e3de4581824b1fe200bc3398f1729bd3fc6306881b102a0e64431931b1fa6355427c933125653f4e4e08921072a441c7c94f798c1a010c5a391091983617cb8986bd1981234e59f88d3168e3de47ccc82116753de68858b3e993704d459d8c9b167a2cdc7bc8ae89e973d2c58d4f798c7a19e47c98475167e16bc3558a35156a29e4804929513ee552445080431ef22d1c4ce8a131ec6437c7cc8f4b9ce25c5264dc135166e2cec59f8ff116762cf41e98b351e962ce43088c9b168e234c43188189e971a1c3558e951e9619143cf8fd3168d44be1e9912f22971c54621512f967e2d0c8978c0b826a302a897cb4307a62cfc309879f2226445e78f8b3aa22720942c8510b9a922d0a884c3d5167e04d430991091042365a884c6131042428c5a397a111a543de8f381349faf08547eb8f14a1e720845a3874929bd1d762bf82f7122d0c9e26e875d064e30ac4f0886ca1d3207c5a350df88ea19142d78359146a2ad441a88310ec64b140c3817d0b9a25e44a18679250d436e60b84352999301e4008c07154d42e632c90b181ae3a92857c0c92ae54236a0f80351c2627b49998852a0fb4bf4773888c9f5b11647d650598f4e412622b8852a06f0ecc4018cd5179d40966d38830a03f01145a1500d8d0a01ac3514fd98d0a4ff2271cc8d09c6457a7ebc7f70ff6445a7e9c04316853df626d8b349eb3463436586c9042a4fea7a6c77912b53b8e07887890db613b42758ee300e53d1e11492d29e7f06cc0dc95789e47361477cd27128993bb62b387929dd3023c9644ee3af6e039a770c1612ae5188680f862110613b6628c85ca817f1aac05f4e3bb0ea17326f1c5a317650a2601382888973450c25c4441873611023c8c82d0f21048e1d481229a2b0d1c68a4c8f8736453a616cdcf191d20f635696b6871b007c41e40919b9e02420b5c349071903b66e790e8811b03b4046416782ce02320b0c161011903ee0b5808c81c7038c04640e781ce0232072c0e50119030e061808c815b02b4046401d803a03ea0b9c01d02e5006e00d81728233006c08c411d803604725dec76d0eea))) (q (q (ReplayFast.packedGroup 6 0x2cd42d1823d166e2ba423a8363146a2ad45818889009224cc1ac912b1eda13e429289591b42334c4cf9307106a20c435481dd258924ce017823d182a08341918ae9166a2c0c0248b3716365e34301820512221c146d0917891fb2ccc18e8b432636303c78d8e8116810c8e1918b1b02060f3459c8b352dc20c745a185a3047a2cdc1b1826f168e3c847368b3d06bf3fbc4cd432386462d1ca69835e8a5739e4646852a86bf2ccc1918b471042584a191c34706b20c745a1823d166e0d8c01786e5146a2ad453c8323167a369c4998b332c5e0e6c5e788fd214229dc5098a1519a6034cb41821512363ccc4d294f506be46349a588e704a6294a4d2cb3307360d1c308931b232924ce1918b3d063a2d0c1e9823d166e0d8c6638b351e422ce2191c31d168608f459b836306460f4c59a8cc70b462ce440ccfef0a57266c7364323868e0d6411e8b3706c62cccb17839b106a29dc509820d12fa1b7c26683230c2239e459c432386c62ccc51a8ab514f224ca18ec363005e28d455a8a7900862d1c295881916660c8c08d8b1b063a2ba4499c6c118122c0a191c043168e00bc191828d16350c8e40c802f06462ba459e8b330a56010c5a38363099e0a7c58148198a5600bc387823d166e311443190a3163620746268b0307a62cf45749743166914ae017823d166e0d8c59a852b023e184459c94f512662cf44a58b331032284c5068a1712fa34a44d08d0118b219fc22b8e6a9297218c739493380862d1c017870f047a2cdc26e842d12fa284c40c83d3188520660218b4706c600bc14696008a572ba4191c323166910765ec8f3086470c745998323142608f459b802f0e1e311458d80d910c6010c5a396430e8a10744bf898317ea24542958b3d23262d043db93dd16060ed4517452b805e1c3c6228b1b047a2cdc4c486dc883b08f459b83630ba63c9426686db16790c8e11e8b37005e1c3c6228b1b01b20d8c4be890f0ba63c942668b3d13121b7a18ec043168e08f459b8363005e11d41468d5d163508f611e8b330a562c0c6c48ae910322c6c1d8841d00862d1cb17836330462864443894b063a3f7c50b89a114263a6c0f08a35156a29e422c8b3510d6480c2ce8322883b2d0c6c4852b160600bc20e870b047a2ccc5748363166a24be98687e9133d14ae20e823d166614ac0dd93ce8a57206458d8b47047a2ccc6c48ae906c628d455a8a790a55107611e8b331b122ba440c8b1b06c628d455a8a79083a2d1c295cf891f263bac8838b38883b107411e8b3310924f3a20ecb3d1b122ba440c8b1b047a2ccc1d8955b083a010c4d28b42883b08f45998d8915d2206458d8b47083a284c51a8ab514f24a6c59a441d847a2ccc40c8b1b06c637c45a3423d9b122ba440c8b1b06c600bc23a823d105a010c42f8821103e2d0c6718b3b16822cd45818049076a2a5c59e955b1cb626ac4da894311ea245413c827d064a2c6c1da8a35156a29e4738824306ca0da406a80cb083a24b4499892f118a2f8444c90fb0a563d5a54bcd8915d2206458d802f047a217c6718b03076a208459d870b21d639c459c941b2b262a5c8e1423d9b1220640178e390e1608f41e88ccf1a1d13ee2668526847b13ec71c8b47166a2d0c2d18d8915d22c0c024802f0e1620641b18d0f0c1a4f5c51b84f90a4a25646d08cd3133e08f443c8e81904a2cea27dc02f1c721c2c5a38d8915d2206458d88632e2634f484190eb1ce22cd4a0d8b0307322ce4ac980490482417c70d80d5123e268427d867f21ad38e640c8b1b168e36245748363005e2cf471c8b430e1e218cb89881721d62cd4581955b073239c402495931a3e09049498b410e9e379ca9a4e399b1220640178e3907a21c4c7d2860d1a1d38e659e88191606556c7388d8915d2206458d83b5168e1d641b18a35156a29e44188a771426105c20c8f73121e1b44365836901964c4c7be8e129b132cd401782a11606206458d839d1ce2184c1b18a35156a29e46c4907107a6218c42f8cc916862d1c59e955b1b4e168c6fe902514ee1e943d38a13082e10647b9891b22524dbcbd54d89805e0a84581881916360d8c51a8ab514f22ccc6c48c09168d36260218b3308aa207cac64819805e2064508c2a10299206640c83c716660f2c1cc802f134a2d0c021828d168d269657481e116060d8c1948b3500924c344ce89a51d36359c44381311b123a1a40ccae91c7200bcc1c8b031032183459c941503e20ea433f8a11103e586271cc02f166a07c45a185a315d20d8c71c8b030e264f343068b391cda19fc4ce8d2920823fb443f4e3995d20ea4130802f166a07c45a185a306c638e442f8a110e16333c5078f2f167213e4736867f2e5538e61d485a3005e1b9451a8a7916664c6c6a593bb1dae41ac49d4a11966a01245a185a306c600bc3728ab514f22d1c6d390251bfa284c50b8cd30f4e3a6c4d0948930ca227e736884f0d6d0d8e7408b37005e0d8c5a1804310862d1c32a8653113e183427d489f86c62d0c0218b471d022cdc017884316361c3c31d8a35156a29e440a85df10c603249288b3289f72ce458d8043168e00bc3878a35156a29e43098ae91f122cccb8984fb1682446c508929289f72ba459a8b0300922c6c1cf9593167219fc738802f146a2ad453c8e392836090444f979920be13e427d8dbd01965e7c7974e399606) (ReplayFast.packedGroup 6 0x41c4038a0319d227ec5ea807f06fe1b943e581a51b66117c78544c1898220b454787112a22041c4038a0319d227ec5ea807f06fe344c6d18c1f034a3c843418d569e4320a476b845f069e102c93c4c1f905a2a3c3889511020e30cc4038a0319d227ec5ea807f06fe27f46698da3002a15b48048d5724863c2a260c07f1e263c2a03fcf4b18663c8400a81a5105a43c454787112a22041c138880713f6280c6d089fd12e634ac3ff86e51b461f2c4fb88511e263b5c2608d5700f201fc67c857d20f61eb46878a5517361d9480e88951a4a55f46b7961d068e307c41790fb1d19130602a864b1c1a05f4316862b098215e439585351532466a7a5c82d10ad0dfe99c8465069e214c76b87af06fd3c8641690f10cf220b45478711020e201c2b68d131abb3d8c537cda31ab928ce2d784dd14650dfe5cd82712672091c17a82f70ff60d1c13d820d0d8e35bc02484211a1e0f14abe837f14de349275ccd0d10aa368c54787cb0d0a355c02a92431d7236ca619d009105a2a3c3888107100627f46698d1305de09c4a8884751b4630cc6ab8f63248619e48788f0b90523b5e5a08eb98e9e2cf26d9ca991bbd30ce4018a051342280c6d08d1300f201fc3418c3310a240f43d687651735368e3b1875517352fde3a7876315322b5452a8bf716812f7e34986910029288e8758970863b2e643a78ba281832abc547882d07c22f7c4b880c12a360c748788cc101f103064168bdf12e22a3c38d8745067e218c80287f521d6165469280c10c9e43c433c9046863b0c7451183b11a1d2f7e33f8a8f0e361d144288ea30f32546c43193dc94472a3c1f0831d1a1e288c6608d24863b5d1c547426b863a343c1e9826a863b34944168271151e1c3c622976917be53c46b78b9b0eae293454880d9073e38244c18c8d122a266c1b38407063a20a46d990f097bf2a3c74092d893cb036471d41ff951e0a340ff496997361d543ab8acd149a2a444168347135e383c06c97a91a1e18444b8867f12d109ae54781ff023e2e6c3aa8757159a29345488bdf03e234946b7976904d61844a78897104e219fc4b48d250b5a53c45478acd149a2a443e5882d1d0243c427189871336417435089a91db125a62d6839b1be24e84509891b1a52454c46d91e50d765fd2135d24b151d07fe3ff8a8f105a07fc13590a307aa2d445ef813505133c6c878426baa2220b4bd48b9913ca092c1e983cd1ade2d445668a4d152255c422041ff97323a645cd87550eae2b34548882d0c22184ca7889711a4a04d4138867f0b5a140c878826b12d2368c4c3898b016632344b98bfd085a18a4144872b03fe1bd24f2cb99105a5ea45ef813525b243c474c95111a4a2a3ca6e94e110c609c44f28eb3170226e4761976912e92f7e547946317be218ca704e81826a03b441480f91cd700140174e3986a260ea705c2272061065e3038601022a065a6d4c5610b51010628885130081362633f885513ee362475c90d723ae355c6d48f629b133ae48b74d5d93ee21542338d5784ca2e6c3b2975084cb1d5c3a7974e820f0994a88810707565ea25fcc74f0eca2b5483e8ba292e32e143a78b80820f355c1328d891aba0e64a8e886303e240441388e99029a349409a90f10c8a07c409a8fc512d20d3c18e84211ac62fe45c08b99191a041a4b4cfc525de25a426e897104d5355e1329511073a35ba692cb770e9e2dca138cb670e9e2d8a135d0752cb1099658c8265073a2cc2132cb191b1235741cc951d07565ea40a6886303e22df47618ba916da2e2c2818ba106de09c46ab826504d63494ba44271937226fc6918c4918ce09c42914d899b122c641d18b5a9b1354446c483a316a13626a88874f07462d526b7d741164d35766ae8b1907522bfa6aed5110752343e57c874f15e907161a783ab1ea105ce0b981c5003505ce06281c502e531a67099447043a1b42621cd690f624cd25ecc417205a20ca54bc70d0e41294e6699196945f200466a9196934b085436648fd87420d1c9b745c98f6231a21b1c711067e16043f7434588aa2642191c68b28b1099e1598202847b1b142e4402f91fa099c191823d166e00bc59a870b167a137418e8b4306c61fdc2d78de91add0c8e11e8b37005e099c59a870b167a13741b185cb005e099c385831d168608f459b897f12fa284c646899b1b422cd459e84dd0e262c0c1b185a31d6244cc57490250cfe2d1ca988b3884cf23f413389a51989099e11e8b3706462ba41a28b392b2653d41b1802f0dca2ad453c8b1b1ce203641cf8e0b12f2260c5ea8d7d1186245470d92a1239204bc99b860303ea2284133932c934b0c8c1a29593167223f418e823d166e0d8c42f8b472316261c6698fef204924ce1e88fa4868b0d1459e88fd06462ba418e823d166e0d8c59a893316360364ba18f25160625f41e88a1304de40945a34933863a2d0c11e8b3706c647544808b46868b23f418e8b43005e2cd42d18345168e4754a24888912650d164d295cf005e28bc37f879911fa26941e88323063a0144c178b43166a168c574823d166e0d8c58d8e7101b20e7c4299717088e0fe452986dd182a1cfc1a24a53841a0a4430184a51226074c7854a2f805e2694191831d105a2ba45a1823d166e144460a820d046a2c6c738839f0c061ba44878b3b142643ccb2149a591fa0c745a1802f0646)) (q (ReplayFast.packedGroup 6 0x20c4266986889c7191427144c1ad0a4bb2138c4c104e1172620a85018caa3832260c82d020e5ea40ff951b1002516c13581ff2a36502c03f8e9914062ff42e489fd19a6368cac38d5685b311648a44201a47620d2083c82d020e43c40ff8f1b2a35041e03f8135040225c426093c5254a0b0c0ff951b04d6349c6d19571020e0b64931885314262a6456a87b32b1513063a2820112e201fc09a81ff2a3609ac66e860d1a4e368c023881b073255c4083926310a624ec54c8ad50f664bdc4a0410780fe04d41008971151e03dc0ff882d2ae23ab448d826b040225c403f81350c1a3a64a888107049642ac64c839481ef1c6c24e974701ed080626081ff84d609c441682012f5207fc512860d12e2140c30980511a1e215c6b78501151e380c7e69511048232aa512c27110ae35bc41682012f5207fc547886304d601fc74c8d271b461d148519511020e092c1a38a2512e243ac8088d0f30aa0124023929121e203fc70d8d1f1232086c69589751f662a4456690210b7a4782512c82d04025ea40ff8a8f10c6428ca88827110ae35bc1358e0320e2343a42bc27104d62a3c41682012f5207fc28e89710a02368c42b8d291f5e47144fb8f631aad25a664d871b0299215e547882d04025ea40ff851d12e2140413587451c02215c2da8d0f21e2326c30980471775215e1358a8f105a0804bd481ff0a3a25c42818501208114763068f7083ff1404547882d04025ea4431826b00fe368c692813521e2191428e827110ae2e6c0ff8d0f1f2a5444083804912d222ec4ac899b1372522469896f90f56355a4b4c82d04025ea428e8d25078e01fc09a90f10b5e191474c8e8e90af1d3c56a8765105a0804bd4851d1a4a01fc09a90f10b5e19142808a8f10c609ac6938da31d2a13747c5916912f225fc646897d128636844cd92351f2a18a435089632a22165c51285348a3b35bc692882d04025ea403f813521e216bc322850104d63a6454787450a3a544413892ff2cb51476431871b1b6e4f72280c82d04025ea403f8501026a215a280c82d04025ea4547886300fe1d1433c867f21e225c480890eb0c1a011c267cf7130a908064b482010afe1474687826b04e220045018bfd13fa334c646807f1b46537477386851aae19548149243106a35bc76b81872afa3c94692420192d21474687807f1d3209ac138880114062ff44fe8cd31b461bb43758501099e3b9c34288530e9e1d946ab8bf715aa40a41008d6f11be3da4abe8daf1a4925a613582711002280c5fe807f1d32172413582711002344c7b184cf00fe3a645018bfd280a27f4693900917f11476138880114062ff46898bc11aba09ac41682711002280c5fe8969140a26845e0807f1d32501468c89fd19a61ffc6938a8f0e8a19e434290f117f21c8432a81dd106a1aa40c385950a3a1e643f7833f2a22041c6e3451d8dd614741d68132978309ac03f8e990b9125a613884cf97361d5c566880114062ff44fe890d19a609ac03f8e991a4e368c2e494dd1c3e321478b92631e3e0bfc27e92af0402490cb2b431d8c96409a135c07f063903062da8bc080ff09ac41680c10f3201fcbd4837f97a20a26414802e84d720b454780c11d0a06943cc807f2f521c3c6d190f10512546c62288631ade0dfc687826b1426214442993890d1211944b88d5721d6465c692426b905a01fcbd48a8f10c61c3c694826b21d6470c4b8426b921e25f4416807f2f522a3c3878c451ade0e7c1a38d2504d6036432285af1d6a1b1c2e8437f905a01fcbd48a8f0e1e43c4144951b10c603043cc9005271225c2144ccbd018320b403f97a9151e0304431951b05122a3c416807f2f521c3c1bf80c110c6546c2678d4b12e2183440d816d051a0f5a267c82d00fe5ea41bf8a8f0182218ca8d870f0542339c1e68005005e3c6c60f437f905a01fcbd48a8f0182218ca8d8e81051103064168a8f00fe5ea438787450fd61654060802f06fe288c7409843151e20b403f97a91446349438788ef1ade420c69e8c5d07a65444a8d84cf12d1288e3098d3c86ff20b4547807f2f520dfc5118d0e94df0f5c8414a23905a307c547882d00fe5ea43878879133a25f469492d52386288c69240c1905a2a3c03f97a901820dfe1468d6e80ff29bc03f951b074e0dfa537c82d00fe546c5dc8a6f183f20a487844c19a96546a03fc07f0f3220044168a6f21e22f44785407f983e01fc5478745105a30cc8788d890c7620a476b8d3f12e21a4c69c84c106c636cc31c4d89905a30cc8788d8910520dfa6c4cc1f012a01fc4168a8f0e8a041c1d6833f1a1e1fbc0f385810b5209c42b08d8928a6544c4b886931a7207446d9cf3b293130ce4008a6f8cf219045028d1313423d8c8b78a6e983f20b460f90f10c8230cc4b88d8904e130ce6198015151e01fc6b94c33951e3a143a2807f105a30cc76b8c1f21e219e43208475066e1fbc2ca8879133a344c40283ad0742343c6b7957d04e24efc6924c33905a307c87090f0983f01fc4148ed71a7e25c42608a8f1d0a1bfc28983dd00290dfe76b834f08be1b941bf44c1905a3b5c1a7845f0dca041c1bfc80713fa27ec6698bd526723ae203fc82d0dca2a3c3e587112a22041c619880713fa280c4fd8cd319d22f5403f837f09822b545cd8c1f002a15b48048db310522fda60fc4c115aa20b454787112a22) (q (ReplayFast.packedGroup 6 0x5c5c3e78419082e1d7cba847cfa4ea3b7c1448b908d6f0d548dd82850f3a30c45d795a70dca21ac58983b50f9e54748ae821b17d2106420b8b670f3a2b5452a8a990f4a1e9c4af8685109e19fc35b97511a46334c9ae47cfa3761e7458983b518622ebc56a8a5515321e943d395a70f32425427c8f312ef242fc12080490a4a25644b08cd311ea40a4918827b12be1f3c34288310ca65d42435c35523760a143ce8c31175e2b5452a8a990f4a1e9cad380470f3218dc5c29779217e19fc736895f205648c41438a13212a34a48924355850a21ac8ad879d18622ebcad380470f3242fc1aa8b1319c221e45c882871e3a425411a84c51dd23052670c79d050a21ac8ad804706aa2c4c4ce8d2919c218dc5c2867f238658645c88fdb050d33863ce8ad50f4e2a643d28c31175e0a14435915b008e0f1c1aa8b132012245c4cd8cd310360d6452a97632d2e185c92393a7005d0d561308047050a21ac8ad83c710361e746188baf15aa295454c87a50f4e5de485f804919c236846f089e31ac2267c4af88790cfe2e445c28ccf06a93586192876110d90d56bbc879d18622ebcbb196970c2e20a448083552a3d33863ce90bf2ef2011cad387991fd61492435c79d18622ebc023847510d2338458988152c62352c9dd8b85127e0dfc4d090bf10d53386618847510d21e745d795a7008e602c8dd84c32ec643ac6704c31904230c43ce932498632084406879d2b4e011c3cc885f04de4754671839907a646ec5898285068e3584bb18c31170a5794374921122b930c62d7868718613586023885f2b4e09bc1e98ce3104220348759051170a16d4618c8232bcd011e0238821101a19e4411961894d3208c5a1489f8d0e38fa409c6792cc120365c9879d17210d0e31e937e83db184c0f680e70291084631d8f74808f569c385821122ba0d0cb0586ad0f1a011ca8e87130f3a1ebc3d68a9d14b22b6473b8b69162a01244068b8710264a5c5538e55043213745bc860d0bc2215c06488bb07524024099891703ba384a409c3430f3a20345c395a70e160844b05878d008e54745fa8a15106218ec9e295de901b0d0c3ce821114d20d0c3ce85e707c2530cb0c4343975608443d287a72b4e1c2c8ae8baf0e262c4c5b38ad514aa2a643c680472a3a1b9485f889f0c76421c9e28b850bba19fc409880d0c260a14b93915b13b220cc1fc8343133e3ccc4368d01063656ea1a1c6a712be074c161834293b3285450b8f33134221b4192895e913f2eac3d38b1315aa2a644188a1719a626844ec82851d623f6444f49d9975624045bb88311426243c58991e70c262cac2f0821b019239d43fc839d06d10846ad3870b2a3a27645d78b91205642fc4188211142d2b4632088310cf23b4a4ecd60b2b4e1c2c389915d0d5a1e743d787ad1cee2da458a8b9315b2296454e915d2a3a19047f386791e16276450b8f730432268472a8fd92df2223229dc3cd0c264a8c29d49d9aa3a2eac5d98de7252d22265a98a9515a22944aff843e8e9b1c2c44444fb880e3a2a1aac37f0c2204d43859819104256f4414802f111213ec7a897891ac227643c988310c72150c5068a1702a60d54ac18923134230c43a6912b29325064177845f20123ed48b78c0f0812102cba844fb826a1c2c444837f0c22606441095bd105213346e8863902a60d5461884fb005e20d4aca83f92b4a566a27dc37f0c2204d4414802f1426285450b897d1bc23ccc4e489a109f63d2a618c02f162a39dcab383a90a522d5c1e3837907f230c441a4f518e161b6a7a5d4bb1e9638a45408a3d16ba2bb47ec879d0b96174c3fb85b301ae1ce48b7878b05525a9a7a5cb13217e2d9c8998af889f720b43a287492a3a2c4c85f8b6715f21c2c02484fb0db53c2e4ce8a131e153c8698b899c9e1720d441882d71fb219e47588a9d14b261ba421c5a310f10dfe306882d1086577c78590870f3a0dfc5354f0b8c1a3c2a421c60d14d604d44218da317bf29ac414802f026a18ec3898f21104a05b41c68d73219e3a7c412816d07ba1c4c6b9801517be40e469c91a5293209fc31c87ef0f0214fa790c82d14d620a4017845f2bbe3c2c60790869e17209453548398f3a20e2086c437021a0dda77cc45722293bce191891726664a2a76bc60d0e166152678c37b046e33c41bc4eb98fa61f7416682f71ff9397606f80072cd936ce86986df0db608143ef8f30887b3e9c21e8fa7046e0df47d382370cce1e242ed86e09b5719046d54d89a65e36cc5978b1d2e4a2c0472e8c6115ce04245978d6f163a599c5588a3114ea2b5c97883950ff60d4c1808d8913f635f462c8faf178e21c494f8b1e9cbb36cc58e8b251ade599c5738825165e1b94b928b01156228c453a8b2b0f5e1eb458f80491016280c5028a0719d2368468c888710aa3d7c8879333114e25540f08d0b0266121c2ce8f9e9b674cbc5928da3800a0a226c4cbb9163935beb3388529abb08cc14e4d579766304c5d74935a28a5b5c49a4d31ab5257fc22a96311de65b92018c0311cb9349e1a3845521de2f32692c64b1129343e3ac9406997b2c7c5739101160132663228cec98670e741d48ae6983f090479840cd8c8a03325fccaf301b22dc25fbcef91df52f06509900911252eee32085b521ca1ccc6f74a8f9a4654d2512c857137208fa4b8c6732565215e6918cd30d92) (ReplayFast.packedGroup 6 0x21ec47f88cb1f6a117c1cf944d185e4a749408c55810205725e7cbcf19a6101c416834118d63154557871908fa3b2c6cec8251933011c5e84c55a5322e625e7c82d06822f3c4fa8aaf08fa55425e7c40719a636143a28d2b0e161b741068eaf179e0e7c73b4bcf8682101c6958cd31b0a1d1438586dd041a3abc1a4836b004e20d432a85550b82323c49290132462491c43d88f7116218ce1cf8e5c8683334c1ed86330682334c203882d179e1afc91c4bcf99a6101c6c28745026a34ac5b9870b0dba08347578399282a218c4129584939f13ec57a4633860e334c416835907c218ca1a0ccd30681188e27d8af2868320b4c218efa860f24946698349179a113c6f88745289a54041528623179e1afc1388f6d060e0d045ba81350d563f4c5b8434199a62f345e786bf04e220941a045899036177c1cc8ff48683334c6f88bcd0e8a2494227944d054a188c5e786bf04e20c1ca80847506821afc695834906b20f844e78fe51f710d0631183e119824dda183c475105a0f8438787b72526446c3a18825099240cc2c480710ab20c1c1a09843198214525e7ccd3179a0d24492844f244a37c42aa8c8f2a0205fc695839b18aa2264617944d11c607dcaeb82208c47334c6f88925089e54040bf8bcd0aaa51341a49225191e34ac2038d9d004e02c444c88951c26238c47f88af118a391c6ec8bcf0c463abc1d880df193217140ae8081035a25d2311c1f70c4608826eccb791bda39da311cdf102fe0d641f082612ace568c94080810f4e05743118dd89c8f334c5e68df10aaa2494227950102fe0d249128c8f080e34aca268d9d004e2254457889911c6384c05880c90c7617047c380df076230bc0fb95d704421b0c3ac8a9d2f822e1a6cec36706d60ebc1d8802903ee39dc44c8bcf1da5323e6ce8ab91eda2b047cc8add013e334c2278df10c76391c0648c8e9c8f3e1c6808ac49b3b3db45608f9915ba027404f8d2b1f86218c7f88c2f041a4084556821b159a1c548758c9b158a2aa40848e471b394086851871b07a20cfc30996069f872b647b68ac11f322b746958cd31b0a1d143ac8acd204230bc1068fc30db940861ce839f155a5e845544ff1955e428c309839f15513e66695840706923e6406494a09fcb1aac7e9c62512e93eb63ac8ee09f3f1c449ee4f999eda2b046698407106a18ec2f184cd074220147beca031eeb36848f64f6d99a60f6a361c6c324fd3da625b917e9ebf192c7064f4b9c8e386a785c4011c193ba638487209dc3200476fcc6f0fb91e2642693bd01ea1e22769c8e304413a3e0c18187026537a6173819d00e5379e3b18de709bd135e31587591062284c4be885110aa27dc3d281b1178e25946f4854709ae14d26f4cde90ba202c48c64e75886e04341bb8a3f01264fca72fc679172525764ae8b6e9c7f3cd477042f38e1e4a4a009c2f30ec61d9444a889912120cbc208929d002621d26ccc0f319e104e609c929099c300bc203971699b307841dd813099930f1c4344c319992046c7b383d6899f18347b384ce926b18349598607039a24d2534c7fb20ad24ae74789b890d72abc017483b90be0f1c21b84a7095e12560e0849503d51ade2e584cd1ea10c8641d905c850b1d247f340ab877601240f085a31a3231244d0813322664c340648e5e80ff0f4c6634047808e01fc73b82851766208440680ab170e042434385b50be6263c4908d4b22b609bc1cc8f4f14d102ae03f82851766208440680470cf21adc19080ab2376475441191b7005d0c8603f82851766011cad38821101a1adcbb186790f3229a473b8b150752020c1a791b723aa0c849088d988d6f01fc1428bb310422034023867921d6217cb304285850a5d8c03f8e770d6e46ec06c8bab068e21ac414880d0b5e49d48af872924dd21ae73b839f068e0364416802f2f8a549c27d845f121e49e235bc07f1756569c3cc86b71e620904435915b125620a478d880c925739dc1d29289005e5e1c1a78fe50802246c93c486b8f32569c02386b71e62090403f82851cee020c1e38a0f251a2c5412d83a901265df41898a3f094a0fe42109585005e1f3e509834f08be246c1c746b7a2ba0a14bb1807f2ef213745d586ad105a5474ae186c8850b1adc1428d2900fe39dc5c394c32b4e011c3cc8feb20810a16023828522b61f3c1e3881b00fe1adca61882d1426586421083791052176440697891fcd1f3e03f8e77008e569c35b8b8729862eac56c8a59153a46ec3cc8bc1073e042448d8d291c3654bc2fb46b7808e0a148ad882d00fe2eac3d687af1cee2b6452c8a9d199e183423e8399078e2c548dd8bc1068e5de4487891b20424cf44498917142e334c4d09195109e435c709841721910a16416804708ea0a144348814850b336403fc047186201fc142976319ce184c40a835587a621a2142c79d050a1e741aa8b130b8201fc08f8c31175e569c02381030c2246ecbbc892b22b60f4cb4b8cc9120245721aac07f008e0f54663879d050b2e142e0879d18622ebc02397792d2e168c4808e6d06be45720eac45903aa510203fc79d18622ebc3d287a706aa46ec142899d133637846699029246201fc418865320125d4203fc79d18622ebcad387990e8a01fc3e68f51212a133427c851f2ef10a163ce8c31175e0d548dd82850f4a1e9c35b97632d2e03647ec8347073e))))) (q (q (q (ReplayFast.packedGroup 6 0xa3456c8ab904c22af402986ef158214ec554892f0c821012377c3ed103e2b842e28abd051a2b6455c864f125e2aa443488ee8d871154adb464b9dbe200a319ccd31fcd18964138ab48ab71db42ad91cc8b8b2ac41308827155e2ad22adc7b7104a1d0c2ad909b2235141e4018c63230d120e1de80a1013e200c503888708aa122a1f6c81f0906015c02c807500ee01e402a83ed2e9e028457083ab15ba1c3c56c8abd0eb221b44f08cd3008a1012241c5c515ba1c3c56c805700b201d403b807900aa0fb4ba7826109065f346b389e30c4a207c57044838b8a2b743878ad900ae016403a807700f201541f6974f014202740518483048209ec6b389e3103e49f457044838b8a2b7455e870f15b20274051848311e6359c62489e30a4a13e4383879924ad120e2e28add0e1e2b6402b805900ea01dc03c805507da5d3c13080a1013a09ec8c38483041a141c1be46258142028c93e448387f208343878ad90142027404f850706f60f1c1e68ab9155218944b088c3110e04c41c584828c4b2af4050809d0146149427c8707103e1e647e38ae08a0f2af4050809d013e028c064850723da149426e86c709f22b04383814d0f322aa43eb86ef0265141e064809d013e25644b08c8d118604cc55480f31582137428345c587da0984050809d0ffe200c5018ce91b4209ec1208725013a028c3db92370e0d141e2e785af080b209456443ed8e162af438483ed15b22b74050809d0146201c5018f3319d236848c38527041a13346b686e087db1c2c1d58adc85ab33d419542cb80020edc65242979a0a1a8a102c3c31b1d06b60768869301502061e88863067e1c6c6558f950546081414b407b8a0604241cf8bd51afa386c7bb929f2a56141cb504001859634ac6698407106a00041d084048003334c6c28407106a15540bf82d50052323c492834910f6225444c88cb11c223fc5578261185e25d400081ad00f6001c0fb83e707da118c0ae407b82fe334c6c282d5080e20d42aa8c8f0052226447f889511c221ec46589250692088463695f9017a057404081b11f850006000807b000608846358c6d30210b2e66983411b0a101c41a855502fe00a464783492096187c81495d7185e25d40bf802919a6361420388350aaa0b54647887b11960d04492835907c23ed405e815d1e7e3c4a0d6c17f19a6361416a8407106a15540148c8f1eda34920bfcc8f02fe334c20388351b0a1554695834906d6009c0d686bf031217149d582cb124a25d422f8731289917166698349124a3762165cd2b0692101c1b58cd3106a06246c28eaf191e24942e280b50c660b2c91283ed036218940ae88c9115e192a319c0b50b8a06242aa802710f622c432541ad9a560d24203836b19a620d40c480271d5e06b42e280b50c66192e1cf80de8c67334c20388351b0a15546478925069222ac45888c510f60b2c91283ed08c618940ae41ad9a560d24203836b19a620d40c48d850aaa009c7578341191e25d40d683b901962a845cf93132c8106b61a48cd31b0a09c43938d2b080e0dac757834106b206b4acf8b9e835b334c2038835031236142aa8027191e24941a492ad1e2a21ec44c88cb116223fc72e95f90c8a31520bfc341191e24946958cd3080e0d246c28835202648c42aa81ad0b8205fc30f864b0c663abc1b5802710f6226445888ff1cba0ee4825463382fe24946698407202648c441a8d850aaa323c3258029113223fc7dc862511c60d244ba95d70d8505fe1ac8ae30c663eec6698d850eb2101c41a9231202624940bf463387c20d6466983411b0a1d143ac8407106a06b42e085552462404c64789251a560d2452e8b95173e545454b86dd041a3abc1b5818910f6226445888ff0c6506b66698c8f068223ec52e8b7b279623dc46291971f32101c41a8d85124a34ac1a495d71fa606b41b548fb9f32334c6c287592462101c8098835124a3eecaeb817f9fa605fcab48fb903ee4d0447d4fd38052334c6c28759080e20d42aa92312026323c492834910f6226461788cb11c623fc4ba82211f7202f40fb960298ab334c8cb8407106a361449283490b8a034c4ba815d036231527ddccd3080e20d46c285552462404c64789251a560d24757836b0772009c0c4887b1132232c45888ff1cba06b62e280d312ea31542308463035a5fca62ad44d2a0231540d64f9999a6101c1a088351b0a15549189013191e249469583490c3e4dd43258fbb14822a1443d8899112a22c447f95d71eda3abc1b583b91cb93db66698407106a192c6c28555191e24941a48f6d1f313f0e940944c9f73101c1a483e92ad20bec9404f99985e25d25e5caa114ba2f2a7b6c62521f607dcab44ed38b461392617c2d528461b0a24dc58f09352f3e1e8900286832f3c6698d850e8a30bc38a90d5179e30bc6698407106a18ec6c28745068234ac1a48eaf06d603241ac85e30bbe13b430986bd0e2a218c0b88e47867e2aba617ccd3080e20d46c2855520522f3c3e58c8f124a0d241388727185e29349d58dd988be4892617ccd31b0a09c43938407106a15548148c6b179e0d041838c8f255a30bc5248b4f113221ec47f88b11bb2083410d9021161937662e089251a56101c1a48eaf0c660daa617ccd31b0a20941384bcf991e24946958cd3080e361441a8555179e0a549568c6d1cee296463586551132) (ReplayFast.packedGroup 6 0x2b64a988482880b2af403a807700ae01e402a8059006626340318ae100862b6404e809f155236d4562860d30aa1014948896101fe320a043c09d013e2b042d7863d13c9018e0438ac500c62b6403a807700ae01e402a80590066314c4c644839e1e2ae2043c0871bc2018c56c807500ee015c03c805500b200cc4c6809d01461e7c92b89e913422af442888790a4a19cc56484f9256604d2043c06315b201d403b805700f2015402c8033131a02840518086880b47b4601969e87db1044246408793c6293a031c3ed1572218c019809f00c62ac455e840523da5a7c2669011099e2aa4560813501b22b246e4808722bd10160318ab112c223d403a807700ae01e402a805900662634050809d073a5ff2031c3ed157238ac03a807700ae01e402a805900662634ba786ab04960fb455c8863157a101469783c7105a14741bf8ac1026a52ec56485af00c51016562955d0a0626044ab43ed87461b0c49d8d67050b01d403b805700f2015402c8033131a028404e97fc84ef218c84142739e8a122a019c033050a2b72132c8010c7a16bc6fd403380ae01e402c807700aa01d41f6975104ca5d3c3568033041a028405182730e1e2b64023874724a61f5a139c05700b201d403b807900aa0994ba78033041a0fb4ba8827311da23cc69189a120ee4a5c57088210cf22b22139c033041a028404e82770482015c02c807500ee01e402a82652e9e00cc10683ed2ea2027405187050e0213e43cc8c630142028c4ac8de11a46278c94b87db15c2010c56c4265806608341f680a1013a028c55e828515ba1c2c1398ad9008e099413b82410e0a13e47d1925684e70a1456e84830066083408d8ab1080a09ca241c11b15620e641d7941510c62ae2139c11b1562010c570870b157a0984050809d013e09cc1208f3128361c1427c848311c21834308899d15822aa474d92588907046c558804315c21c2c04e80a3102a3d9c3ef8ab90db61044266848d12763784290440580862b8447688f319a60d044d08ab511c220a47b38ac919662ae2142c033041a0eac2834265a396495a019c05700f2016403b805500ea0fb4ba88405156200cc56e826515c2120c1428acc89070edc10d95351a9e461a142c05700f2016403b805500ea0fb4ba8803315ba101455883b704ca2b841428ad90e121b7c0198add080a2ac41db8c39099a3dd2142c0a101461d243254265880a2ac40198add076e015c03c805900ee015403a83ed2ea20284051828515b209944018a031e6636848f684cd0dc21d143ce87d6850b0edc02b807900b201dc02a8075235a5d3c10d850684cb01e403b807500b2015402b974f24aa353c72d403380662b840218ad907da1014558805700f2016403b805500ea5d4439889e31ee6378472d8acd0e1623ec36f403387da1014558805700f2016403b805500ea5d4404e809f04ca00cc55c839d09060a143878863200a43ac5548ac101b2193c09993ff10610a161f6805700f2016403b805500ea5d4405080a315b2011c3ec89e119a6323c142872489070fb456284830e1e24f2241c3ed1562015c03c805900ee015403a975104ca00cc55c8ac509062b041ce8d65155227ac02b805900ea01dc03c80552e9e5d4404e809f021204c454788ba93d72b1455883ed00ae01e402c807700aa01d4ba8826500662ae42418ac11aca2aa41ce8261013a027ca0d824102123d2a49ec05700f2016403b805500ea5d4463f8ad88907193c91194ba806710441d780330919099603c807700ea016402a8745242a0992202c3ed080a2b74241837b06fa0e641e383cd07f22ae4554848d13d624f45708f33051a1cc456c49eb880a2b741f680431046509456c8ab515721cc41dd89eb110e1124adb4483880a2b741f684830e622b64021828d15c11cc63e5804724ad120e2418aa90192027404f89e31d360ea4099448387da101456e805700f2016403b805500ea5d4405080a3079a03cc0f88abd15822b6402387db13c63dcc2f68acd0e164b5a202c05700b201d403b807900aa1cc4ba783ed09062b8420297511002171450383f9110e0ddc064839915c63152398c48315c21014064805700f2016403b805500ea0fb4ba8809d013e31ac96b8399100a1cc45028ad91a32305c09980ef155131ae05080a30e122b643a48ee095c7027404f8399078a201468e8aa88907120c20280c9013a027c4008a05140e3464443813315522b8c1bb83c518ab1b0c55c4ae387f210dc2468ab889070e641de8377086e2ae2202c48315520f042028ae126b60df455c83f9091a37dc49d440589062aa41e083ed100a27f4669805700f2016403b805500ea5d441be83f91122404c3a2840504e1120e571848315712b8e1e2837a8b8b41144004405a2622b621f6c0a1013a0fb440f8ae10b8a10145718add0756200c5018f3319d2368462a827b04821c0c27c809d0146318e2928abc98ab028405187990f6e1f6c56c4c2f8142028c7d64ae38142028c1e3828d10362b64470899d133e378479987dd0e8a1d645668f5111f713348f648e1a0ee52ec33f837f15891cc605080a30a0e200c1068a030dba3ccc6b64405957210142418adc880b2ae440f85c515c2028403c807700ea016402a80a300ae0a3456c84052e9e1d643ee89e119a6343c0228725956a1bbe4148ac8880b207c57085c507da)) (q (ReplayFast.packedGroup 6 0x29e20d4c30703520ebc4318005153a00bc3cf885107cb19e44148a8c875f00ec01e8005005e0ebc68b882715310ebe5388a7514fa0ebc4e0892114cd0c1e1838aa50086217c4118a9d14fa49ac53c430781422a243728307151a04d48f3860d14da0f94c0e880f2f5a4a9489a859087cb0284544803b007200f46678399078e29f422a8395123a246c5fe893b1a2e489c54c8827005d0c1e33c830686433c6c53e43079a8e3c5c54e8a9910c6209c53e8ea314f106a60508a890dca06a44788a748353028454481bb154a1b940d48a85026a2a34322830714fa218c6a48a9c860f06ec55280391dd506a60dd8aa50e3200e43068ccf179e0e645338a7d068e3bac48c84110c7634ac2c440a394ce29d2050c0a1151a16d401d8039143a00f40518aa50d0e17e44c3898b19a625cc5fe8d550de21bcc359879f006619047f388350c5218ac16b854902fa4eaa051c0a31542010c54e80a11b5a2a32050c0a11542028e540803b007200f44008a0313f62ff46be86f10fee26f2050c09d131e248401d80391e520a2204fc6131dea352c53e409d8cfe00e401e85f6810f179c0d440798c560f9442a4077806635f48a6810b0b8621544fb838724cd01d65c9804317290166b6c85830fe5015e36f84c518290156c218b8b183a2df41b78320807f195c83240258066009401b888c806700fc56e809d013e2b2409a8087158a01d403b805700f2015402c898d00662ab443f87990f3e2b6412f80a2813f02845708087158a01d403b805700f2015402c809d131a027c320867515790286050848c8147352c55c40a1807e2b740218ad9010e2b1403a807700ae01e402a8059013a36b44c64087813a00fc56e8033155a028c1cc83cb07aa2ac455480a115c2212409a8087159102860198aad007e2b7405183cb15620d1c1ea8aa90732028455c841107da24ec49c890f19a60d9c6f680c9158211347c340a3814200fc56e8033155a028c142c8490c1a365a051c0a11572027401f8add00662ab45608135159218f455e80a329762b344ce899b037625f46698ae122be4dd46f880c907f2538c55840a389ba015c02c8033014618f48d18f8a81430a145708033155a00fc56e83d101422b6438d8863200a40640288080814300fc56e807500ee015c03c805500b202744c68033155a02841c2879f159a400c55e88e1136e4d62142c033155a00fc56e807900ee01d402c805500ae010c0dd884910422b64ba78ac11592467455e409d80662ab401f8add080a2b1404e8ab11b9e2b6433f8d011cc22b5422f8624813b1014562828515c200cc556803f15ba027404f830715720f4436182a11f4a2aa44708109073e175c4ce46c3880a2b1456086c3159220a469f8ab48d8710145628033155a00fc56e871301461a1c7298851133a1e64694864b9fd6405a183c405158a0a14570803f15ba027c22a839b288224e41838ab519ee1bba247c39b1a2910161428ae100662ab401f8add0e26101455c83d1199e2b04327848f11c218444ce899b15522af44878cd31c961d14b898ad912022b3496486dd13122ac2247c03f15ba00cc556840512662ae2202c28515c200cc556803f15ba1c4c04f840519162ac41a3845507360fb4208893b0402243c31d864f0b122b02202c47515c200fc56e8033155a18443068aa9158206b42618ab0850b00cc556803f15ba1c4c050807900ee01d402c809f00aa015c021828504de2ae42028ac110462ad42278d01158a06eca15974f157a2aa426e83a523da4c7c2454405957200cc556803f15ba1c4c31b8d4b15890a160198aad007e2b74050809d013e0e641e583d507a22ac45548ab908aa0d1c245893b1d36246c56b8ac510925ce456041e38002465201fc1e3007d018e21e85e309da4b1c1be403f957a00fc04e80a3100a280c6d0917900c619cc01f8805140636845028d190146027c4d086a90c7647b42668285158218f43278ac910422b82142cac5007e027404f86010c1e178c4c28aa883c719fc031d01b007f00fc1d38ab8807f00fc0f18ae0807f0a140198aad007e2b646178acd046a0e641bb8433185e2b343ff8033155a028405180631dc22b243a48a9720022b520f1c03f15b20e641d08ab1086e0ddc2028033155a01e403b807500b2015402b820d046a078cba7403f807e0a161d08ab080c719040318800807f00fc1d68aa8807f0a1455a8033155a0e6422f86c3086600fc3258ae0807f0cfc43088d1095e54340f481e70b5200fc690848e8d870a1455a845f00662ab419f83990c962b8421b88610f0a129c25796732a1a079c2b0848f007d192e04f80a31002280c5028da1134247b468086a9099a2b14327946d15810a160198aad157a01e403b807500b2015402b8fdb2afa5d3c1428ac08a0f1d24bce4405903e2b52142c80109ba3df2019c03315ba0eac0198add18760a12031ca05134252ea019c07500ee015c03c805500b200cc4c68405026a2b240318ae10086352456c440580c62b84202848d90422b22202cabd00ea01dc02b807900aa0164019898d00c62b840218ad904c202840518405029a2aa46da8ac50c1a268c55c80ab13d21f6c241c81f008d1016558848315520ed42024483957a01d403b805700f2015402c8033131a120c56298532d3d120e03a807700ae01e402a8059006626340318ae10086) (q (ReplayFast.packedGroup 6 0xc1c01d803907260d3c4118a78860f008c6308aa0851f008c550803b00721154a0b8921140e2ee20d4c023154200ec01b8cb4814309bc0118aa1007600e44fd8bd501420ebc53e40a1950a280c6d089fb150206a45488bd5014106a601b803d2365028601c803b1e5229e40508a7103523f6c051426f80462004550426b805a2a54388802315420e8453a823521b506a60508a7100462a8401d80391e520e8453c8fdb14e902860118aa10756008c5508803006e00ec5018ce904f2281468c89fb17aa00e47948e1b072a29d422a820d14f229f4210803700720df49548306813f008c1f28aa0810f008c550802d152a1c441f28a9c80472a040118a890cfe008c5448087007200f42fb828f1315021e0118a89010e00b454a8a9d00862a94387803b007a19fc04f8a6d051a3f3453a4087950a021c0508a90810f021c536802d152a09ac53e83d304ee2a742d181a884d7008c6a58a88835300b454a870b150a008c544826f154a193c40c40ab879a1c2c477811b108e21a2043c023005a2a5408f80ab073214f40438a90814313740118a890b5a00dc01e80a08157008c5448a850b5a00dc01e81a914fa02ac54884dd0143148c05089568157047c5428023151200b454a80ab14ea0f1c29e41a9823e01440118a89150a16b40168a9508ea021c548870b015629d408d9311153a29c43f4898b249d02ae2d680370072036409788b9014335f4927408780462a245428037007a137429189571afa021a011c037007200f40118a91150209ac53683ed14fa028453880ab150a1374291896111863362055c3ed14fa09ac53680a114e20eec0168a9503522a0401d80370c1a34f454e8e87015623ca050c3ed04d629b40168a95035200ec01b803930161c4c53a90eb0d7a028454243ed805a2a540d48ce304d629b40168a9503522a040118a91006e00f453883ed0c1a2a1426e97430a4629d44ac83c703e2348c54e85ed153220942868a8c87db06a46978a75004609ac53683b524b623ac190cbd514cd09ae0168a950352008c548803b006e00e43088ec314ea0d1c1908a71073a09aa190c7132aed09ae10d8d1e835306a41358821151909ae19081a980462a940168a9503522a744318a7d1e362a341358a71104a05b2135c86314fa008c548802d152a0a3453a8f1b151a3d0c412826a83532a04552802315221d643e58ad1151a233c6f089e307da21ba063c47510d1008e0118399005a2a54385803b006e06a45528043018e2a74538874d080a43ac60a820d119e314413c440583522a942028a8d0643217c19041a9880a2a340118399005a2a54385844d14ea0d1c533891f1a3226840d48815091a2a744218a80891b218c190444d80460f2c538802d152a046c54e83c714fa0e6401d8037007211541ca891d19d23a1a202c023005a2a5422683c7080a5362226c821154a008c1cc8a7514ce24641a08288880b046c1f6c825008d06a60118399005a2a54385803b006e00e4306861110222a14536905f026203640f08a75198a29f2011c02d152a00ec01c8023151a20a453c81a914ea046c54e8f29123a0a3e6d088ce835300b454a870b199e008c546882914f2331c5368a8501b20d2401d803700720e7c82f4023805a2a543858ccf150a18f42d78cc714da00ec01b802312b2258464688f525aa172c53a84cd1e3a1b7c538820d075209e2011ca850c7a00b454a8a810e1600dc01e8523119e133454e86df008609dc0f8820d154a29f40118a7481430d1cb90402d81422a2401681a90dca00ec01e83ed0d661aac54c8a910eee101437987990f3e2a7438a90a90fda205c14794871c5643ac36d86dd2b02282c3a143ed889a50142028a91138224844df8c4907da2a040508a89005a06a401b803d09191136a028405152226fc62480a1151200b40d48037007a29d422683cb1502123666691b31509113653a9405138229c40d480a1151200b47618a6d124223d401d803700720ea424644059382248447a802d035200ec01b8039080a29d4a498a71089a123613c820d07260e541a7802f201e115453e444d83520284544802d1d8629b4a4983a914e110164e08921005a06a45338399073a3f2c53843ed8732299a016c02d15410f964008c65119d00b60168405153900b6372803b007a00b41d083a7075629d453e8a7105360fb2016c3e5005a29c21f2c03d00763e8454886e5007231841ca8e1b08aa0f9453a402d835200ec01b803d100e280c6748da117fa09ec0168d171aaa1bcc18d8a9d15322a443cc876d0fe22a042ca852487cb0a6c53e41a983522a841f284059c4600b21f2c1a9154200ec01e83e507db2a447118d5487cb2a741f283ed15010f9601986bf03522a841f28a9d10c22a9450e8ee915022a3433c864110023c5c4fe8a051a26334c4d08f63106220d486c82d727550fb60d48aa1007600dc01e8801140636845fe85231a2e13348e68a98853708d41e1833f0e2e283c151829b07da522c6fa8051027e36321f6c717046a10d460b43e594fa06a455083a703522a8401d80391006280c4fd8bfd17aa48aca0243af88aa505a183c0c9025e29b2016c03b007a00b20d4c1a9152200ec01e8307153a218c53e83af0f522a646aa803b0072270449088271e5229e21d7ce6310a20f94017430783522a441c2879f154a217c4118a7d1cc6) (ReplayFast.packedGroup 6 0x397a37bc08d0bb20c3c0e581cf0c090c3e00a809b061e082a16ec073046e0df49fa806305ba0bac4ad97070dee40cc41541938a26144408f80f50bbe17f40b083df27d50586ab9819302c20df436b8c0c958308bc9544abf9f1a507c26b403d933a00f24b4c9f70bd9097e5c786ab16c225a42818af3208221fc4c5879917fa097c8558b0c957b18942f64abb881e5e9255ccb23163e2a945734ab58e324e9215bcc2917aa0ada559c27904f62ac61668984955b17e426b4aab973a010c5d04aa98bae135a147c28f17312a96281824b02120ea47bb92dd131e1fe49b349bb808e26ea03dcb8b16da2bfc7018b3080ef086c6918cd31a564d741b4852301961892001c00300ed00ce019807a954700cc5e54aa180664eaa54ec03320d90d1600180330689138e001803309c52a660198eb8952f00cc6344013800600cc0094a95800600cc77949d9800600cc4ec4a91800600cc5e0465d800600cc32e452f8066000c2974a8f800600cc6054a8d8066000c7ac475d8066000c3ae4a898066000c7bc4a858066000c83e443f8066000c21f4441800600cc2204a81800600cc60449a9800626a2026c0030066013253ec0030066423245ec003006622f253cc0330006340a53ac033288d29ce019800327f529c60018033258129b60018033308d033600180330199264601980031321122601980030911299e001803325e5298e001803324a10d5e001803306ad005e0198016949f00cc0018f88843f00cc10f4a1d800600ccbfa49ed80664f2a4f5c0031ca127a60198ffc93cb00cc0019574937f00cc87e4941800600cc4a049bd800600cc9cc49b780664d824c4c0331ff526160018a729303000c01989ec92c300cc001958a92bf00cc0018e4c927b00cc0018dde9267000c0199080922f00cc001923e91f7000c98948e1800600cc99948df800600cc89048d58066000c93b48cf80664b1245dc0332575229e00180331d192286019800317a5227e001803320b5226600190fa912f00cc00192f4912b000c9da489380064ec2446c00300662afa444c00300662aea15cc003057121ee019923490eb00cc923487180662aca423c033255d210e001803312bd206600191aa9023000c886480f8066447a3f4c0330006422a3ecc003231912e6019800309711f5e019800321fd1e46001803315451dde001803315551d1e001803323f11cc600188d48e4b000c01990f48de3000c75346ef800648a2361c003006641ba006c003001919d600188708c4b000c43a45f980062f822fac00300662f1a2f6c003006622822ebc0330006245a2eac0030066229a2e1c0030066225a042c003006602122c1c03310f514f6019889880c300cc030452380662252290c03317cd135e0198e12894300cc0018892891b000c0198ddc889b00cc5fd4405a22200ba1f6cf13005d0f9638a83878f1e256a190c033000629145918b0b169a30245c543078066000c5939769149a2d445878be317410a3e5948b1111122ea2137c791106109ae94b8ba116fa5f0c1b786cc835316d444f417f869e2d1205bcf1f233d02860f381150295027e0198003124a0d3c5e88f1308be3d3c99c936f0afe41bc04280b9016e23fc4ba8fb507de0b248e9409d839e3242043c0e506f101f63fd867f1a020e1c2f9403d800627dc7b18a62807300cc677803880770f9c1f7817d035d00e69a792c4806f16bc31e8ea4805b00cc00186450b5e1d648398831141a250c73084d680471a7c1c18cf6800709bc0118aa1005a2a5401e828f14fa02840438a75011e29c41d5803313f62f545018ce913fa334c6918a81005a2a5401e828f14fa02840438a75011e29c404f8745060e2a9403e803b006e000c01c8a1d04f209ec166832f120a237c11183930ff2395471e8be6810f021c04e80231542021c40240a383d2129201ec09f0079027619089fa810f008c1d08aa0807b2a7454080a31522008c55080a1060e2a9440089fb1afa02745448037007a280c6d085250b2a148c2668ce913fa334c01d81a902fe021c53883e50c7620c436393f904d629b4a368a7487cb02840118aa1007217742f1860f0192346c53641a9860e2a940168a950f321edc4288a990d323bba0bfc28f14fa008c550803b006e1fbc18d833f14e20eac13d40a3950200b454a8037007a1c2489886db099a028c742840502fe165486785211ae6255c5448d7d013905fe050802d152a1c2436d84eb226217bc1478a7d02fe1fac3f783ed067e128403985f50471028e05180a1005a2a5438486db09d644c42f7828f14fa05fc20283e514ea06a44ad43e5841a0a3c53e80a1080a09ac538823300e606a60f283e482ff00b454a80a1226208342f78307154a0a3c53e8023154210cc2118a7514f205fc00289fd100a38140d44405841a08a41178a7104d629d21f2c0eb02c2068a135c02307ca2a82051c0a1005a2a5438486db0bb617541359131041a028a135c28f14fa02840118aa1073233c453a83b7077229c40d4c26b14d9028e0118aa1100a06a44fd8a7117aa4b2405143ed80462a84106802d152a1c24b85823314ea29c41f2c3b703510ebe43085ef0e12328c0b8884d067a3e9a183c02315420c1c1d783ab14e10ebe0118aa1075e29b41f283a114e90f96050828f14fa51c4abe8821151229e483f8a8c875f008c1d68aa0860f)))) (q (q (ReplayFast.packedGroup 6 0x134c6b084d7081605e47da44d39e66168c3af84d309b2155c714853686bf019c0558b4f20a22dfc42f821130862dc44318b93172e2d847658eb10e160d7a311c02f0c46299669f8b7e8c472994592802f1d42019c0558b4f10be2e5c10898431df6284c4878b710e3a188a532c7191d410846108882714c9084603380ab169e218c42f8b9704221c2c7658b8f16c22e4411f844294cb019c0558b4f10c608443858c63172523be41387779a7e00ba108c06701562d3c43182110c1a2dfc5c98d3f005e31fc632421180ce02ac5a7885f10c62d846b28af31726168c5cb8bcf10362c341e38ea1104e2e44023844318fe1d244f18b7f042237f2055c47514921ddc5cb88ef172607bc055811b164a110442988bd84821e6481c40ab91de2e4c38a88bd01562c343bb8b97171e31040818a8891df11d403387770f9621a245ec777172e11d4033886911de299408d88bd164929964778a6515e52a265928475149207bc125844094cb2e3c23a81ef293e2dfc30680ab161a092c1dd8a6512363ab47cb8395005e03fc4138607172213e468b4a6581562c341dd8777172e24ec9138c6a91df2bcc23a80670eee21a45b89843172e130c59280ed171e1ddc5cb80ab161a0eec294802f071b11d40f78c68815711d438c88ef071a299459283cb046a02ac0288a8901da5bc2544c2350e320f2c98896f081572994592823511de2dc45b087190eee2e5c23a806714921c740558b7f1f8a2e3c43490510a06380468091c521523a4c694845717221d5c5444a658e32299438e8c4094cb23bc3bb8b9714922fe453148efaf4201443bb8b97117a2b1459248bd95e60e9423a81ef14920d1c5278b7f0c1a43bc45e4777904600bc731837f8086120a033c06711de2e3c61a88ef171e1ddc5798067169e2e5c5328b930e2a205c62a8b2507962c341bf8b7f156e2d821bfca6517261c540338b4f0eee2e5c40a88ef171e2bcc1d2845506fe14a4635c02f18d3498c632c827172131565798a49149e298c5bf90eb17f129960338b4f14ca23be0338b4f11de31066a58b7e91df019c5a784550ffe23bc03a892f903e3142477c0670e1643ac5b88b61282a1ddc5798b4f172e610c2618b25051a0f2c5c9892f16191dde4778777171d23beb528b0d00ce2d3c22a8a49049630d45cb8441164a23bc38a8f0f172530d65a787ff1e1e01d254fc21709ad225e47088508eef31343088c4088872e445c980470e9221ba033c77717261c5440b83d315e631145928067171e406458687ff16c2110c70190eb16fd1dde0338b8f20322c343ff8a4916c2110c8388af30eee0f1c6668b7f20a2140c54f889712ad1dde3ff844320e21ffc80c87cb164a2c3457983b500ce2e3c1258ecb16c2110c8758ed72522168c2668efc8887110c62a8b8e88872dc45b08b950dca1ddc2218e2b172630d4631d0c3005d30d65ca8e2b1726208c4138c35172d1dde1e99011102e1c5428dd0511a8e2e4a221cb95203239ac5ca90191046610c5cb8b6116e22c34592839d068e092c3728af317f2110c701804920be5c5c1068b7f01fe106463186730c1613e44138b910f521acc28d8c4f0b3a1dda631cf171a8e2e448548b9298ab2e54033d0190e163314002802f104640643858cc5282a0f4c5798b2500ce43ac5bf90512836090484e8fcc80cf2e5c80c870b198a50541cc83d3164a0d1c5798a4916e2610c5fc8e732e2e1d3420c8417104e5e3460a8b9103e608340338eb51022243c26b8a13006931466078b9082eb06f40ba4c3bb09e1b722adc7090ab530e6a6a84ed22d92fc61d48bf0985f1d7426b43af8efe0eba297c2ab055214ba60ec60d199633246264c0bb0d64a42604cd0b1807254c2f64bfb88be00ba5f5c3a9009214944ab8de117aa278c5f3802f104e547402387d297cf3c4c8838f4e847f278c756823e97c761749484be18aca49a449a412d9f0e4f14064812d25212f4e32a86a297972fac5e3c613079a366229dcf7100a614ea5e0cad50a692b8e34a985a86e301c41b84ae1811a177a56ec09701265e3a56cd0eb1092333c42f83d685a30b445c64ad782123a748e1433d9a4221347d3833d1da12b564b285f495a314448494acd81e60f2411a837a906f5d140b888370b5118c6276863095935e840288ac5958a5cca172c2e51ab91e0e036878305c2305a562c235279a0f2c78e85d906f51d0607a96c900e51bde0ec89bc8dc7208c59d42bd8d661e7c6078cf505f60af4b1a4635904a0fce02383f28c631e04371451f842e105c7d4422794a21ea452a4205844e081227ad55913f90fd65d683a116550f6613888308517052c0a4828b07b10fce8be8bac87e32ed46368b9e861f1d5c3aa84d685bb371473042bdabba27820c9c6310c5a2264321852282c3414cb668b1680c7144c2888063011a03d437b822f061e1b7c37080930df61de410583f32d65018e289851100c6064c606870b0e1a0584b4285fd19e217841ef84ed0dae55ea0b0c51100c6064cab983f502c2178c0ca863502e9058603185130a2213b40b082dc83273cd40e3957280c7144c11793eb061e0df4031936b0732024c0e581cf08de0fe41f8952d0c0a0b7430795890bc613d40c98f4707bd064e266958900da13e422382bd0e82603c8988f9b0a3e064c57e451f900622447608a031b42147c42988550f9a) (ReplayFast.packedGroup 6 0x19c5c68107172e1d6405f8b71161a292401781bf16fe414443f878b0f4a053457989d910ea3ffc2eb41bf8b46019c5c6875901562c34524860d037e2bcc024827319a620c491992430c76194c290878b0bba13342938de113c63ffc43783278f4a17d2139c0490b4625644cd89e10a4a21bc6b0906909f215f44b8884283bb019c5c687590f962e442218c7f0d5a278442b8b7e820f02fc5b8810710be207c4118b91005e0774697860d18fe2dfa0eec0ab0009041e5a78455125d02fe05f8823005e117c3ff807518a2207c05fc1dd020e2dfc82885c11f8a2e5cc218067171a02ac5868a49017e2c945408e8313523e4421640bf820e2dfc82885c11f8a610c0558b0d00ce2e346168b8f049602fc5b04107972e1704c218067171a02ac5868a49020e2d3c54083a3164a07746168b8f0d565744a058c9f2b8a1ec44a041dd972e1704c21806703ba2e32083cb970b82610c0338b8d020e07762448b92820f2e5c2e098430156019c5c6886316c240449808c2d171e369467e8827020d02ae5b08339169e0f54389832708a21c7457981e10ffe01d40ee8b71015619343288067171a29240f783a508a61a0c34289bd04e62a3a229c33903de2d3c1ea8713064e114438e8af303c207745b887ff00ea168c0338b8d0d4e26746f08d451fda2162228c1dd16e21ffc19380750b46019c5c68339169e02ac326865107aa1c4c5248b7f20a207bc228899913be366c9a48a8e88a335f442c8fed20b90f565c78339186a0c9a19cc339064f0774c2180aa83bb077457980c70e362e4c1508b8f00ce2e34629838516fe21245cb42a38096223c2f641dd85460c9c5c781dd07963e54666851a83bb019c5928b8d16c20c9c5c786ab023e02ac31d826114920f545c985a306be2dfc01984511356277c48588b912ae50d479584cd22c60e7c1a391f706d207743638a9888a307842d1839f0d56047c5248a8b006626ac4cc8937117259eca1a867d0d4e5c1471681310d0200921eac327171e0e7c0338b8d05462d8408f80ab1492010c38d9713172e43ac5a786530caa2dfc7a481e10066123c5068999117211442298f8d0cfa0094098432785461c4c67183d48547047c055863b064e0a8c5bf835fa78a302c7c342a385462c94193825f8bce019c5c69051293e097c765432785462c941e58713199e2dfc6e782e390fe23bc02342a380ce047c1ac8327171e1c4c1518b7f1a962d3c1e8905100a20b8c43f82410f323fac7e6432785462dfc19382a316fe29240218863172e293c5a742a3815618ec52488490c1a3e1c5cb80c906be2e3c2698b9310c60a8a1afca491f4a0f44151ca63169d02ae2ab8713171e0a8c5b880ab0a6e2e4c1af8b4f07a23334755435f85462dc4055979715e62d842ab8713171e14dc5c9835f164a019c1d8930d03c2267474d8eab0e265e5c306985517c204b22abc2a316e202ac875881716fe0f44a4f453785462dc4055871b2e260f5687595da81570d7c59282a316e202ac021871b10c62e5c5a784111be2286444380c715e607bc7ef40c787aa339a055c2a316e202ac5cb88490aad02ae1518b710a6e2e3c38980ab142e26845c980c7169e0f445b08ccf20a23ac2063c82d018d14de5c984d380ce0e145c6435f85462dc40338b8d0796134c424849d0c1a2e5c1af8b9289a7134c5bf853710c6527a29bcb7f09a614dc5cb85579046217c0179051210914de5c98b610b46019c5c68759244639b2269c2a316e20f2c66698391f2a3b2a193cc5317250a8e0338b8d05462bcc2698b6109ba0c9c5cb85c1271e5b6c3088b7f1f8a51fc6a589a889a72d841938b9709a62e4c4318b4f0a6e2e3c6e78b251be2284c4be82a315e6019c5c684dd28fe172c30887f72d7514de2698b9310c62d3c38d8327172e0a8c5798067171a29243558b61158e1d943b18537164a040c5bf90511d2914de26e8df114263dcc4be8c27042a257a269c327172e019c5c6848992022d82193c2a315e6019c5c687ff00ea2d8426e848910be2d3c1938b8f285651fc8288d9e864f019c5c683270b46292435588c10f3e2dfc78886110eb627946f08d451a8e13e47ea448985462bcc5b087ff00ea019c5c68c5d261e2e3c4608b7e86bf0e147d28b8e85470a8c592835f172e208c01787ff00ea019c5c68a4909a638d45a78b6103c213742d1930d1a66266c06b8c2b0eb61222269c35f172e1ffc03a8067171a2e3c5b0883d21f10d7e5b082a3164a019c5c68a4906be2e4cb898dcf169e2e3c3558ac72b8a1d94269899d13363ab46698c43157e2604a2d88530f66175a269cac70eca1aacae281e109ba3f6475b920309a6174c06b84d72816175a269c97d142625844c08d4c86bf019c5c6882d0b823dba151c0d900ce2e343ff8b611e4a32344cd835f169e0a8c5cb930d00e90d7e0338b8d01b22d84792833905462e5a19cd7131726217c671882318c50a8e4be8a1301565c4c6f88b4e8157019c5c68f371725019e151806701562d3c42f82113086218c5c98b9716c2168c4138b91008e16aa151c06701562d3c311835f09a602461e3886310be1c6411a871d00a20a8cb7983391e3a4b240488eec89a7019c0558b4f07da1a14341821116e22d844318b930b4600bc42f9843172e2924586878b14e2175c2fa8a13142a283450b896512fa3ccc49189a10d52)) (q (ReplayFast.packedGroup 6 0x54144148b31068e01ec5d095b11632024457f83a916da08fc6f18bb30c1a0b8c07f860706ab13e45f542e397662c6411f860d01222bfc5b680491bc647ac5f680c91f0e178431d84cd1e423ac211fc2e3171507f6863807b274a2ea4aa0809115fe2ecc2d1807b17421aac893835f0cb624d427c8c4f009215d458c409180f6024406382a10e3615d486340919632184c03d8ba101222ea412581fd20e2218c5d98d511372431c8f389c5166107f6048814d16b62c645d4824b00f62e84598859b1c862db2048c14d000a2d1c048870f09a504f6428811b904e0fca048cb190c2601ec5d08d6519ce2d6c2c98399079a2cc4ad8834701222e2c8ca8d2b1d92287cbe18827168d02466b2970e80f701ec048977480f7024408d8ba9027a5504b898863188a2c6440b83d300f5046e0fe8b190e16046c0098091171608fc622894b19362cc4a0d8c3315fe090456b423f81222e2c5b681fd16321c2c08d8013176607b42478d6515fe470c4c593891b421e64c24946883fb1c2c08d801301222e2c5b69713176607b42478d6515922bfc59891c3073e04244c7938912421e6460f8e1a83db26746949017292a4e2209ec0910e2a1c2ca60411b90525bbc048c0910e2a08fc58c8355023635cc59881ed15fe0ed409e8f6710c61d343068dcd068e30545be820d19521ba481c8b970f32525a09ec09106aa046c0f68aff166214dc0fe8b5b027a2df229bc09116b607b457f835502362cc40098bed0a6e2df4c21932a8a6f07b40fec60d089507b60488355047e18447b38b5b03da3c6c00941ed8e9a18447b387151ae6046c02981fd146e5e0402081ed2f190d5611f8b1901221c545d483550c22040c77a8b3116b64b0c78d8baf104a2e5a1aacb6d047e2c645d480910e2a2bfc1aa8863188a43ac598824b16fa04d4c2183470f4202fc2d7820d2e2a42a43598bae847f0244ba39713047e0d56225860d026a461211fc0912e265d1c08d844b0c1a239441491848123024441495b90ffe18d4429409196da2ecc11f851b0e160d5438e8aff16fa02fc2479185133a338c048897d25aa2cc228dcba9026a2fb46a343558e16146c3088cc706aa313228dcbb316da2c646f18aff0092146c7998da128d2149c27c84cd212a3d443cc939c8a372ecc11f8b6d133e123c287c8291b3a00ba247d84317da3ac211fc23f2c8a209c4148bed297108fe5b6860d047e2f3c3858c1d1aca123c269c8271052011c5f68850891f333c1cc8b190c1a00bc20293d7146e13e4a34895709132f545f3423f8c1a2ecc5b68b5b10d2205462687191752449c58c8e6326e22d1c11f8453904e2eba09ec829027a00ba228c30d3001110e08c96d72dcd0fae0398433033e0de219cd14309ad0a2619c9599022e0fac1e3828910c63e5413b8e2b2ac25314b6e94c6887f1c2c2c6428986720a221f5d0510672566408b8da32e26530c4148acb005d0f56b8980048513414464c8288871b23e42fa4117822e41421a0c749138e284c31042f381a6036c5564117822e53a44168869105200bc179871b071a0a34a7383411232166c5e882410f324a4ca35850f2b310e3608b882d10d20bcc38d8829005e53a409a80c7071a539c1a089390cfe5b8a1c6c2f3022e20b4434871b026a031c414802f29d20144b9988252b32143c73142f3905200bca74844f022e20b44349561000a0a3409a94c523ce3e5c429891b127620943d49646822f0e3482883d529d2115408b94e7051a563a08bc11706b2368a08bd05107aa1c9c08b81351d023134b528616822f4144a7493c9005e113c1ea872705e6205c42992630f32143ca6285ef300a423c08b43d5871a1c9c02393c9005e398ca74438d8cfe2e1419cc82520a10bce33990510cfe0bcca6183390e921d645c294c70e16209c0074339a98619fc82894e90ce64f24017800f0e262c2c5af832907d50bce82886730e1e163202cc33f0e22016437f4273874e2d5a12fc3c52f69077626d84d6837f199c6904077876e01da083c53d121102ae120859a80ef086c6504075882651844484069802620045ca40678eb20ca403440138156004c0178005020e2e4c05f8b710156019c57986130a75019e0338b8d0ffe041c03a8b9717260a345c78013005e02ac5868a4900ee2d3c75195bf28160eec29486830d0a048e3298655155101de0838b93002600bc05f8b710a3a4182009c7ff020e01d45cb8b93017e2dc40df8013164a0a3428e825f16fd004e05f8b71020e2e4c5b080ab161a218c8388af30092019c5c687ff00ea2e5c524821b076a048c03b8f731ace243c515827904fa28ec12080131d8e0bcc5c74077817e2dc408381230e4e2e4c431907115e602ac58683b500ce2e3410d8b61009211d43ff8075172e292450992ad20523af4290890513ae487c47688f31a4634646248a2b00ee1b3426684cf16fe4144680887f025227dc90e87d70f6901de1da87f90d6201da091cb9310c641c457980ab161a0ed40338b8d04362d8402484750ffe01d45cb8a4917222b7ca9a89b51ee6048c47a8a91048e402413e88510d0626120dfc7ff020e01d45cb81bf164a2d3c0338b8d01562c3452481ef087d06fe5a787ff020e01d45cb8b93051a0e345c74107815606fc7508107172e02fc5b88b61104e07720dfc107172e02fc5b88b6103ba209c5b080ab00a6) (q (ReplayFast.packedGroup 6 0xe745aa8bef1ec219cc14489c10c0a24845ee4033969208440168b4b16a628e41ac871b018e2bac35e8347068218ec329865506be177c1448b4d0192140c01981091f9a50dc48588b904a2119c2c4812f082e35a401243418682004c0168b4b068e2d24108871b018e2bac5a983590d7a28e41a18289169a3e4c28180331f9a209ca1b8a0d133209445aa8467106a36f444a4343905233021a0c6791f26209cb28421196ae20b40168b4b16a620fc4348c53169a18348758719155e00bc1a382110bba18ec4138d30842320b441f802d16965244413821116aa45945ab8b53147258a43438b4d0d6619cc34586890682180475688db09f21bd42dd85bd08990c5622c926285a31154220429f815e0e42135c4dd154d08263858c1883fb011cb08417d868e11544fc40f98056009c2e840bf95ca321c582407f85a22e0203ccd47173100b62e0802d017e20a401781350c9e01e407680052e263e4cb00962f08be045c5098a0d1432214cba3890f1246221c35e84b91ad501e6016850f017d01962668064805b19e42d7861f005a1704327807900fe172c26680f92dfe5944715914b07a613bc78b867681f339bcb14407f805a01e42d7864f00fe1d1435b407f8cf227dc42888550b5e193c7f390e5141a15e44a1862b036217d46848f130b9a02c40bd815a80f319e42d7864f12f225f44a18a13106220d416b862b02fa18a42a4885510a227dc03c81b10e5615e401788272ea100b603f8013005a19e43278f13005e03e44be8a13035b209c1ec40f98cf23c4c01788510c9e209cb688f8b29b900b603f80130cf216bc07c864f0dca06b401687cb03fa284c50689430c5240247898f1f10aa27dc45385790e6617b446d8cbf14f107f6431870f10620f643a297130f6e4a4c3f583150b02096c1048742805b06b437286790b5e193c0d3885113ee1c9c01681fd068625e480488a683fb193c41a883105ae1e940229307164e4024814974e805b19e43278a13142e25f44d083431d6228f40168b62835b19e42e080ed034e21544138bfa834f011c428407f8b8204d4414802f00fe03b46ce413b85123c4a03fc0f90b8204d4414802f0276069c0d689f507b6284c487864f1e2613ec1448e7700fe240457641ad90520f5401741a78c9e2c7c48080052e262cb209dc5c1105200bc09a8f13051204ec593800507b627d4509890f0e3a273a09dc829026a03b4412951e81f320b42e0864f027602fc09a882901f200bc98d8a1919a6340444381fd034e2d445c0834f1aa62bd4308919507460e6c58781ad164d07f6414931b005e04d44168b4916be0d3c6a98aed0c2246541d1839b160e06b458f41a78c9e04ec05f80f9142e26845068923142625f4414931b005e240426e916f2c223ffc2e585d30ff616cc0d3840107d20f9c0bd82fd02bb05740eecd090be9069e2e0813b017e20a498d8855022e584432780f9141a248c509890f005e04d45ab870f01da58bc0028b1d09721c7470c413b8c9e16bc33c965d264e3e2c4bc8c8d12fa250c4cd8a130c561a8c4188835034e0b5c42a89f708f228e444a40f98b8220d409a88292c5e03b4b5640a7a4c62a82048c3911c8a04ba040d20b11f501ee19189f70be901560ee80f90c22015441481fc80ab077407c86112996024409d8b8b00f62e845b6808116fa004cc2180551d2a13e45d480a701da1c3c59895b122360d1c13540f980f62e845b6809116fa020458c8aff2e862cc407c8135104a03b48a840f980f62e845b6809116fa020458c8aff2e862cc41b78013230a610c1e38f8b12fe2fd46d091331bc603b44318ba92e923c641068d8f168d02065b6809100f62e8414f805101f2004c8c28081014f029c5d940f9812201ec41280f8853f07743088091171601ec5be8b6d17424c2c6f190bb172e20a43bb41dd83ba0f34221829f1631110e22188290026112c11f426b97422ebcbe1925d04d5112e1e681dd07a6112c431870f1039112e2698442814f029c5be4443888609844354443879a024403d8b3101da110c5cb882522a1110e59883cd012203b45d98b6d16fa01ec5d0861f014f610c053848e879b0f3458c844b1662617c5d984432a11112e0488b7d026a004c2d7807b17422ea45b683473086376a1e6c09116fa04d400985af00f62e845d486ab03ba0dbc130824b079a2cc423b839d1bc90f360488135002601ec1e689b110361c7c431823f9e362d6a0eecaff08962db40ee8bb3047e110e1e880911f4a146a11fcb6d00f607745d9809116fa0dbc58c804922a2378c2938da1133e209424741fda32200ba0eec09116fa01ec5d090a31ee22c64ba18b30812301ec5b6823f012218340fe81dd06be112c1dacbe1099d08fe03d8ba103ba2ea4355809115fe2e2c11f8b1914d22a9211fd30b03f9077611f81dd16310b8e47084d6847f07f4b89823e84fb33e42eb92a683bb07f4387823f188a0774598423f8122112c306977483bb01ec5d0821b068e024457f83a903fa1c3c530886321d62db45c580490212347c8f58241048603549498baf2f8608fc4da87fd0d9a1f0c4f581dc847f2bfc5c58109068e0d641d488c311ea2454490813104fa0d9452f8c2283fb07f411f82e306ab1c4c23e42e3847e1834048844b00f608fc0488b6d1bc62ecc58c860d15fe0b8c1e383550c02181c0e6844285c7) (ReplayFast.packedGroup 6 0x21843a2942c82eb08bc10583771b1e4f420a7c51116c21c9c0098b951e6a053c5868053075605d41e280e523fd05d60098b9509f214444058a0319d236840ba8f3508ea2bcc024852504b255cc07d882a84b32bcc0098b95172e202c5028d191a260d6452480c9011a371cc21869d09a505d60098b951e6a10dc0ba83c515e6012488285250b462e4c430825926b646b40468b8d09ba2dc212cc20d06e640ecab9831b038e06f42554175886e3cd40098b951b7e0ddc04680e5041a2f24579903b039e070c2a2414f878605645c681470d5a05d20a3c013172a2e5c032880513fa55645c6408b89f2004c5ca874d0a26144437e86fb16c2051c045814f161a0f0c12a928d171a1ab440089fd02ea55645cb417580262e5421b8dbf06ee02341068daf16e1053e5b0824104c2096c0298013172a0eac0d28475101627f450189fb121a33a46d08bd5029e2bcc23e8049059a0c6c29282f7063e3fe4178859517261fe47b58738829f004c5ca83ab1016280c6d089fd19a6348c1e281e7022a283c0a78b8d0c1e2dc46a2919304d640745c98b970e8a165443087ea828f004c5ca8b61048211d41778257061a09641898b0d00a60eac4058a0313f633a46d08bd50eb62cec1a7904f0726117407f82cd15e60f1407281472ae607a40ba42cda7f211f402482cd0a4a165c2d189848eb7004c5ca842107ee030c1bc837d078a08349fc8af28e9b090427c8b8f1a2e2ff450185d1172e439c37146518ca22e323a1cd2300262e5452486ad154e27cc26684d1164a17e4a36835315e625d408080b51a351cae11791ac8e43225c5c8471d99a61c6e3b78a848df3209c59d46f5904e2e5c59d834f08be01940098b9514923c4c6e188050d0a1a0c4fd8bd5267229c449e46e9900a27f46958cd3255a086c26b982911f65212220c04901c100462088441068e0042373cf4f267a040422646c7868e4ce235bca0317fa3d822e8c0650ba11a2e00988fd17291a060008ca48cfb0404454467788d2481a335c75f155119960b385888cc71d8c29046618192346a2a6c013172a01944018a031e6627f466987cb14922e44406874920263c1cb1a92cd03160b3c2a689b68ca30a6c5864501900a281468c8e8f0a01188e6728ae08b8f1e2c2eb89ec80cb004c5ca806507562c32032c0130c262e54416862316e2610c2e38b8d046a0e9c5a7806913fa3234669883510620fe43a2948b00ca1b822e3c0130c462dc45ca880113fa334c6468d23105a610c3098399106a0fe47c885c68c6b060c35445c78b96174c06493210b8d188e0098613172a0e9c1d68b4f15e603cc40089fd19a618d431188348c6b55f459d863b28e62992311c3f92a8d18863558c431509184e0098b9507422c922eec6cb06c220ca25cd32d0bd909b61368351071d0bf61fd834907c2004c5ca83b308ea56b47318ea31a1a0574243848500d61d7445582fd13fa34ac4928367097255940ef81e11f050bf60098db1172905761fd8349127624e4487892506ce0f9cab282fd036602c40bd815c8ba3004c4028b94806b004c5ca85d10cae33b459d803518c917469c68a128b570f3c07181468b1b1b7439f86fe8b130c441fb45579d0a40e2188c311057514ee79786ff0e0a08bc37c957b0ace1b7a29bc3c32519146e3db87ee8a0b344c1a1803c81831ab406043b5876a0d7a27dc4d10d9113be77185de818f1c6c06344d3933a284c7b186a1106220d4377854f119d133e5da8e5915fd123e1de824b10062f5ca0b447d878244f223bcbc7026a2dd45c7802d0cf22ea4411974c88970e9c22a8d111af5110e1a392a088730cac042890887d703bc60b43cd879e3f8a1a1ca05134240321a0c3cd08720d0c31d95a700864824430879906820cfc1e787f1095e16540e98f0d10010d06ad38043079a10e43cc83430682112c22183c507d6212c335444bab4e010c90483cd08721e641a183410c761994ba9880113fa323422183c506f203242e693530b5e1ea45c84443800a208ca8b44398686569c3cc84371946109c76285612a2e391ca9d43cdab4e010c90488610f320f343d48439109a328c225833f27ba1fc439085951722110c33c943b100110e61e687a92b4e34840f48442879b569c21c8043241221841e696390896328c039884d0e8a1dfca6e8e9913e64744594444bab4e218422543cdab4e010c90488610f320cfc1e79673086e328c2138ec50f0a158ca8b87f10e421c5c1a4855f171e3a641e68b75272a17742da860f1705110ead3804310c21e642219639067e0f3c4f89673088e328c2b1872119722e42221d5a70086482443082610886112e3c2884d086e109c7628aaf2a2d110e21c8861194601cc42687450efe537474c89f323a22caa1edc9fb17aa27f485a8243013d0f5625287e709510f36ad388610ffe17043cc884d086e109c7629517000a0d249ee87170e42200474c935326bd0d0ead3804324121d143bf8d21037e537433183430f522dd4b6884dd180d0d0e5d18b7711422e421a0c8610e425f3c3304211806600b410883410ce60a24302835f01fe43121a0cd7b0065084609a92e88033194c00c403396922d4c0168b4b006618345a685030512184c575952b15d62d4c51c8359131e24846b488510d7a0d1c9b78fcd0a0a1b9c22685b91ef500ce0198aaf005e209c5828b530496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c5ea89a1110e398c7518d0106320bf2162c44f112612046848521058a48b218cc069169e113c52481e11cae122c35483fd07fe1d7488c84d685fb34341a7809f000e1b0a032c065172e01a45a7844f10aa01a45a78013172a0c5c1ff83fd0c760bf4592844f1492414434286830d3620145028a071a32221c731848b05ee1d742fa88ab1206203c5b8947315e6038440f8b9116c2303cb484317889e3444751406580d22d3c2278013172a0194189c40127662152186c7f70d8a341a184c2b100750bc66468d230b96174c3fb85b301ba22c42c182d305ae1b3a16fc11f00262e545b88069169e29240328a6b100a104c20a89fd191a334c41887630a4622bc7c885cb2cea174a166c0f32a8d0a9e00688a884b30854312423b869a18920fac82d00262e540348b4f3086383a034c1f5172e01a45928013172a019440289fb17aa1b1c00981f5172e2e54032880513fa334c0348b25047640a45248b91003236f42909009044a1a0c2fa423b80d22c940fa8b9700262e54032880513fa000437c422b8d0a360c428422593fa334c2508850840740242fa41f583ea3c4c37141f583ea01a430941f580262e540348b2503ea20144fd8bd513fa24943418685068e208c59d8aaf08be42d47a7933904c217d42f68d0911d24de401d41f583ea2e5c411820284471bb437986b50a11082eafd832a84072cec0fa8b97103e439c5c841f580d22c940fa8b3b000227f42e841f583ea1a142e88cdd00d22c944fe8cd32052292405b85f5104e2e4400c8dbd0a4107ee39886a883eb17444fd8b6119ba01a459289fd19a640a450289a117aa34ac0328a4913ee435c34583470bea2f6429041eb8b420a9a094c10111bd02de2328d4c80fb0b5c496896b139a106c02e8187030604a43b34069816e2e3c0348b91104e2cec8048cdd218201f45c941c588420df41bc83c3047501f605b8b8f00fa2e5c0098b9500ca20144fd8bd514062ff44fe8cd31492490c347871d0ca104a62e984dd052d02de0348b910dca1bd403ed0f900d3004c5ca806916fe1c9c1ac8475149201f45c6880113fa27ec6918cd317aa35f40948b9700ca0f6463692970416051cc21865507f2083412f89b71e920d3c35c839303ea02da03ec07d172e04a60348b7f1a7e1b8a03ec6bf00262e540348b7f06b2292403285d113fa280c4fd8cd317aa35f40a3807d04c23f6c59d834f2486022c35c853d11c6089405b86bb1c720ab47e28203049e0e245c740b7a486022c26b834f13d607aa03ecb61161a17444fd8d7d13fa01940348b7f016e0714094807d002617444fd8d7d172a01a45bf8065028e2f544fe8cd314921ae40f58b3b03f62bcc8288e7c83f71084032882d00262e541e2957d06f22dc4c2180c9194d07ae9b1924301162872094c013172a01940a385d113fa334c0348b7f14921fec7e285b70b7227ac33a81292afa2cec921808b09ad04a62e88a051a3227ec5ea8a031b4201945bf8af31e922fcc02492a1025248742fa41c597aa01a41a882430d76226c1c98975055a088a05bcb0d0ba227ec5ea89fd00ca01a45bf8359041a07ac0e2824303f60e4c4ba80b704473d247e2957d167507160098b9500ca082c35f8a49038a088c4f588dc84171d5c169889083d7004c5ca834f16761084954837d15e63d2433041c5841a004c5ca8065028e17444fd8d7d17aa27f452486b913de2e3c0ba87450e9244c45c94175a6c63b6c448865505a628720a3c6530eaa3b6a05bc06914c9022e3ab8409112101a605b8b970e4e2d84045806906b211d48048175038a20ac0a398050e1235cc21086771fb619cc3dd87050a761144654860b07d603441fb41c588ea0d6405b8b9702ea17445018bfd01162e3c14d8f61161905d62e8900913fa334c00c8d230e4e29245c683d918da4a5c32a82d309ae26dc0a7c8e117a1051e00985d113fa348c6898065172a1c9c5248f171ec61c844288b8f061e21ec3cc889105a6601494b8b8c816f022c0098b95100227ec5ea872710462cec03480b7161a0eac9918f531e9d02de4118861086e0f0c4688caf088e54347c2849510a600541ee834081172e4c105835908ea2e5c39380b680d31c9c1ac847500d22e5c0458b93016f2b2c2a6408b80d22e5c0098b95029e17444fe8cd30032280c5fe8d230e4e022c27c8a49190a2e3c3dd903916c22e3487883d9028e171494b98430caa0f0c1698b0d09ae084c3a1406980d2053c0ba846916760c5c18484470e4e025c04584f90bce004c5ca8a031b4240244298d0d24c620345c7886120722d84b6c8b8d0e222c341d583db016e44120bac727029e022c11581c510c220340ba41c58e4e07140f5422b866e2e4c105cacb0dc507ae21b80930632576425384ab109a208c1e281eb05be4e1c15f820726b507163cc817597a21b8a0a7c14f171e13e40098b9529b620020a7cb610116144c504814f038a2c341e18174838b07cc2898a09034a004c5ca808b09f21c9c52483ab101627f45018cd31b4205d41e28af30092441429284cd0b2e168c2a58b93038a2e5c280820b171a43c41ec8e49308608643a184d6841708bc2b741c5816e1cac5c640b780262e541d5880b13f62f542f384dd09a2208c05b8b3b0f5e3d3c0e285d50cf905d60098b950e4e05d45c681470d5a10dc1bb820d045636bc8ba8e6916e2) (ReplayFast.packedGroup 6 0x1fe3378371083e0aec370837507ed006e010807f003623c40a680c5023202540e6851725650316306957e803701fc3068021003661549488be30231006e03f801b045a0ad4414860d00425e8412e80970126145c34a86008037006c41480130c1a209c03984ed083e1b6c38a83be818700841fe9718803701fc414801310460154010801b0c1a209c541929117c60464bd093db01e2014c2ef863b03362b8c0a8839907a65ddc1fb820701861d1436e87151a62020a061c0210c1a209c0618d270065030e7628f1e80ff006c3068021104e01fcaf18f350bc2177c061806d0cbe0684571809705760fdc2238471018a43ac24b8cce818b209cad540c380fe578c414860d10463752052cec51add01fe30680212afd006e30680210036030c06293148037064441481730036072460d402181da00840d3807f0e8a02940c7870b1ea21b7427684eb14160664306823907ee070cbdb87c125be177a0e1c0a50042069c03f8745031e03b438586dd14163d44275819904720fdc411882902ce070a11cd3d708de30320e1c60d018637520cccc3b28362b7412d418f80fe209c0c740a5904e01fc052818f84e20154021804702db208408ecf1f0025029603f8745034e0084076870b1ea21b7427684eb1bd20b9c11c8423085e30ec1ed8f8680ff209c4148013077e010c01080ed00fe014c38581a7060e047430693d7186228dc020811309361a540e181c91ae2029460b411d81da01fc3858021034e0c1c0b68db309d6004c021805500a6506c56e824108a2096c6548c3b182e1f7c84a8515012a5ddc08e854b1ae2063c0cc83f6860f004c021805500fe03b42f7870b034e00846b2886304ee108c87590510732506c120845121a213ac56e825b03e60c1c5738b232f323f9a183c7ff068e11ec3208fe70c663c7c50688551232266c8118943088e119c8b783f70bda054c44c862a80ff01fc0ff416d944629ba03fc54d083a010c02a84451062284c387816d08ea01fa0b6c1a7004203b441383d71b120c1c66783470a8a0c8203fc54d034e10740218055088a20c450b89a1142634a47b9861f0e1e1f2c01080ed0dca19e478f900913ee165c43190eb00fe05b48b785d513ba1ed4a9a856e8b2f069c20e804300aa3c7c33c854d088a1c3c01080ed104e0f5c6c48b55199e0d1c5dd83208a9b209c0d3841d00860154222883114263dcc30f870f004203b46b29325060e3c6c58295351639111620e80430c82015220ec1ff041f209c1df41a7804203b40a68827034e403c21083c704ee011c414885110a619cc828844718361834068820f07ed069e0d381ff9052004a0d3c82300aa0a340ff416d95ca470c5854021904e03b4010882300aa4f3430682891b9e069a07bc82700aa0a240d3402181da008438983d1199e209cbb8805505125c4c0d34021883a05b4076871321d6183443480f70bde35cc41483dd150e008427597dd05420954114945128d50a860758e3e82db209c150816d0a990a8607682a1083a015408b86bd2dee5bd408b80ed0542209c3ff834708f61114a778a9110a1111648d8d29088a0904a1e84f91052405c009456f9646470c573454d81da0a8420e80550a9a090408b87131fd115364138055002609c42a5cfe7022e152a2a2cd290a89152e509891b0d7a215422283472ccd15162da91c311b61ab457c441d81da21244138821008626ea076c0ed041300b4411805483ff209c40940ed892a07fc104804300aa20a498e80ed164215cc584882716ee2904009854516e6452c3e2841c8a8b2144a9a8f73152108264138047200d07fe414882716ee07fc0768b7912ba39820ffc8291f8a15cc584882716ee2c841a3820916e61ab495f8c9d16f207fc02180548a7733dc5b7452d94e617d2255cb4b16420e6cb988abb01663f7c06f90bd021d12565a58481905211fe78d801288fb18f45a544698c7a02a2222c97b07265d545a6441f8ad2264a20dc0432a310ff64d7803287d7183471843db834211120c8c191032a3e1a1dfc679034d029650580a507ed0ece06f836a86ef00bc5a240698a6214b4556406587664cfa01ac52112d9004e0098b9500d22d3c01a8b2500ca2e5c7078013172a01a45a78035164a01945cb841108950dce2a989be868302e4361431f88ae516c351916f08fe175c54f827480cb0194371407580ea0c062eb831f03df3d8c87184d6806b01a40f78069169e516c01a8af300ca21544298d0d06820c045cb434180d22d3c0f08013172a0efc52488052766370c5028a0708262684443848b05ee0c7e4b08319a8be402a180c069169e07840098b95077e0d644168805140a281c68c89a1110e122c24382f70eba0b3c481892d12d6107c02e818703161aa43e8942f0b4900d60328b3b104600d214fc301115602cc06e81872f4902ce059829e860322cc2eb914106020e5216fcea51eba16cc361403580262e540348b4f074e07bc1ac8a49172e0c7c5b8984317723c246e180350686507416f8835082635ec6868318863f004c5ca8069169e07bc5cb94e5074e019459d8a4901e651cca36863b0aca48849fa82cd041a2c342e888551c1a27f4501841319a633a417a89610032319218cca7d12c2416455042df972e610c16f883480cb004c5ca8069169e0e9c0328069169e004c5ca844f100a27f44fd8a05140e)) (q (ReplayFast.packedGroup 6 0x11c02a80c303763c6c2ba801282332c845a58b5d2ffe2bbc49f81e11af6393c4d0920300cf05747314047803600bc98d80330bce00c4738802d2c5e2c845a58a41073600041ab891912724dbc25540338186011c0198b5300ce00c40238b1d003621aa019c04700622c7400d802f0dca00cc03fc05510920012023c0c3008e1b9405f884910d201fa023c01b005e11243068047025a03443608118825b04b402386bf0c1a179c0188c4d0e164f5c51b8511029a004c0b5805510922b6466184ef00a6176c7d38667108a5edc260416b803600bc1cd83fb089200c473880c3000219046438201123224e44d78a7717ee39dc0ec8a1b1eca07dc17c822102d623744599140829b030c4108868825b011c30680c300622ca462688690186006c0a6802e808f030c01881731652011c033c7130c6d011e0188b27163e030c596801b005e1124b928b010652019c02a812d1c4a4d444108013103e006c017803101862cb45188047165659348df819b26e104b600d812d005d019e00d802f089200c4b17806682e700c400d8e71005e0fec1cd817301a2069c1b380c902f9069e00d802f0912242a0bec60d07d6178427885111afe4aca0b9c39b003600bc224860d006239c442481e300a904b649d891b17cd04660188b29003600bca7d89390002015442480d0822f140c2da8f7a8187006c0178031000a010c02a802d003600bc01880c316422d2c000844f12725ffc75181170c2205f2061c01b00860154660812c817f031c018c11900620f2c0b980bf0185066eb65815081870a140cc40bf82e600c408c801b005e010c24e8055026a00b42f48b4a806302fc02a81190336030c144803100363b320cdc031003607f20b9c1a7017f05cc018c01b005e04640188135002602fc0cd804300aa610c0168b4b15de10040f086791da9066e08c8031033304d40cd80128063207c0d38199003602fc08c8ccd0796030c98d8ee5104a00c4009419980aa04644348199034e0a1406141a780aa04b6144812c8333006c08c83cb018606620d0c1df0ded02fe00d811921ee02fa0cdc67900365cba0ccc2891f25063e41080be823304641bf818e8327006c870802e8323064c31f862c831f006cb08417380862084409801282a31ce42978736829b120c731413980360fb208cc1190a1e006c05fd123002500c602a86411526006c0178adb017e00c4676412d80363e4a08ec01b0eed0466146805481a32c445a983a3003600bca5280c3174a0ca406890a724262ca457b84770e3e040a068c01b005e0d3c778813508fd030e0218055005a006c01780c316962c2409a8b7514d63702061c04300aa014c0638cd101862d4c5888af703c20eec00d802f249214a449d863b1d3604b2063c01b1cd5030e00d802f0186031c54940c3803600bc06180c7829a0012061c043003600bc1a7860d08be4654669835f0c7659f43e5801b005e117c1a780c316922c141258bf10092214c48e891f0f661ec467489a104f209ec7ec8ab08187010c02a801b19da00ba03fc60d199a43ac98783cb00fe1c645f0985480ff18342ef93c502720d7a010c0011231006e41380210036208c02a82890f0e031c20e88630036208c02a8289018600b403f8021104e03445888b13161228b48388b0715ca54ac69480ec81a3031c20e88630036208c02a8289005a030c0108827073a03445d18a5116ea41c45b28af7009204240768e9b1a5204bc8209189019613fc48d80f7873a0d1c70d933d0886090c55e40ed952221fa068c0c3104601540168347104e034441481f516ee2efc5ae40d1818e1074431882720e259bc0618021104e380cb68887e80ff030c03f80210036208c02a80332e2603da061c41d0086015401680210036209c063971310c6030c5958b2916422c04359907115721fec65e40c390c65c4c00d8021104e403c21083c71ee238acad290892432111c25483f7037a030a063c01b083a010c02a828900fe00844138bee818b081c16d40c3828228fa052c38d055d01fe010801b08aa01fc20d805480ff11d4010801b104e0a24b28401b8042209c00d80c329c20294413841d00420314b1c80c3018e2d4c1d18ba30f5a1ebcaff804300360a3c113805500fe18341388e9910ae246449c919525e24fc4b2883530ce6306c95980ff072a03445fa8a15106218ec7c393c527c635d2068c6cb0d92098c245935100d614b2063c0a5104e107401080c52c72030c03f801b008601541388e990f52092c5aa963110ae0e8c48c8395220e53ba062c0c300fe209c00d841d0086015413880211d32031464f8a2516a9031606180212c35030e03f841d10c6030a03fc827083a010c02a802d004220a403f40c3883a006c01090110769029600d8827014a0a1c1078012814b031401080c3104e1834b89985f01490316061884900aa183401080c52e26031c10840c58036209c02382870239030e1048573092901fe98e90b68037208c02a801b004200b463e401b8c1a006c00f84eb23c62a0c2f080c900fe2f1cbd090d30e2a031441180c2818b01c420f8bca81872f1c31d8021104e0154337859107a6030a03fc60d003613ac2f08a83104e40541f2804700fe335c8aa407f803613ac3068a830bc24054414882323c6007c413809308de031460d81c900fd031604988291506208c2f0882701a2) (q (ReplayFast.packedGroup 6 0xcc2041c7fb010508f63fc823c809b140c026447b8b5e17ea23bd7a7096111c630f866e88df187c415446d8c3e1a52234c61f0cd1112630f854080275264009416982d2004a222c65b002510fe32f801282cb0594009416f82de004a21ec539002510be3498012883b1a4400942bd9042004a091c7490f36168c3e989e1121a0af4428868519ba278c6f08c792eb6141c16481231bf9007e00f85111e5d106e3fd8a78880b30a4b4c440387421b1a1fed3af15190fd63228e4087e3025c6e643eda94e0dda1f5c82d2e7d0e961d28c8683ab0ec40ea43e58c1e31da1efc74f1d2d0f6ebf1813487af598c0b543d3aed60dda1e8d7af02d50f2e7ad80e2878f1c5cbee43bf8782371a179c02705e50ed60158a66843f00a410f439d900205aa1cdc3c328dd09ce1398192872b4e6c09d438da97a05321bfd59f01c50dd6a56813486e350cc1bb435f9b0e069a1aacc73034d0ce626292aa866f414c0dd432190023aec6a089fd140a19543298cd3134248c44fb806b0e8d0c1e31c801285f3193c48042e78fde1fac19b817280675a14019400f801e482216ec00f099d0a2e007828a85b7003c1fa42bb801e2eda0b0c00f02c10ad600794b4853b003c1f8428f801e0b720bfc00f02fd0a360078bc88513003c5514287801e46a2142c00f2c0909e6007981e84ef003cc0b4263801e5f9a12ec00f2a9d096e00797a88473003c8a3422d801e597a108c00f09e5083e0078c108413003ca9041fd801e32c20fac00f10ed07c6007846c83db003ca8a41e3801e37120e1c00f0c2906f600783de8377003c58b41a7801e29720cdc00f16b106660078bac8327003c5d8417d801e21920b9c00f10cd05ae0078bb4829b003c5b54141801e186a09dc00f171104e6007861c826b003c5bd411d801e2cba08cc00f15f9043600787228207003c5d340e3801e2e7a068c29d079e0142063cd7b017f19e405dc825002502a6007866c810718a431781b3017501fe3208b3080f30234c388ae080cf003c5da8b47174244b458c405582b618b200dc01b28e5011e00793d330262d62021c2711fcd00ce0719572806317544ee402f801e2ed45c594cb27d217c200dd46d0aca0b34782947124424812007c01b07da003c00d802f0cf23674009402d886e10f43c4400f806200b4007851d008601e2016c031001e0f1c00d802f00fe00cc021886303e201547618135005a0a2400998431f8a2904af689871a52334c4b9899d223a1bba019c07f0062003c1e38033010602fc41091d5086e54c40098fc500ce41440548713008e358c3558468808f00c400780bf23aa02a4389882100fe54c482880670106011a054c031001e02fc21b89a310be01fc1e380a8817f01540168066810701fc007801b017e0154016808302061c2c09a8796810701fc04180bf00aa00b47de8b6f18a62dd408e8013104a4be205fc031001e0f1c42f89a3086e5124054c0bf021901fe018800f078e01fc01680550086217c41d80a9289239d2054c031001e01fc01680551346185c410801310be010c0548b9d0f7a143402340a9801e00c403f802d00aa208400985af0066268c30b843710be010c1e38d630d561ab433c80c70c7a143405440c78086426203fc031001e0f1c00d802f00ce07c409a931d1e25019e00d850f0f2d003e0078031003600bc068801b005e015409d801b005e015403f802d164200044cd89190692019c7de800f018e50ac5ef8aef0d520e7c7a7812119c1031e03f8055005a0462033c07f008601540168b21001e00c413b80310036019c017407f80fe003c01880c72ee201e2096d25310dd01fe00d802f00fe20b4007801b005e0014018860d1ece0d5203cc07900a904760f6887880f30a2409c400f8062003cb8980c6801f006caa480791042015409a801b0ce60a2400786370809046600d950e80f3064c0094047805a01e4555403380662d740168055008620845b480130cf23b3c00d802f008e00cc5ae802d00aa00c4068d7710009011e018803316ba00b402a88210026010c5b4885f078e47546978437008e2d9485287130a1a043430b80bf82820de2023c03316ba00b402a804316d220846a48012806704745af860d006202fc28e83c713462da4667803316ca4e943cf88510ce619e421f8012806704745af8031017e0f1c667851d0c1a268c02a8b69003600bc60e871300662d8c5838aed0eb20ea41a7845f008e4652061c68314e102fe08e8b5f00622c7c05f885f10c6030c667801b005e2abc4fa8ab48187006c0178b1f006202fc42f80550002246408e8b5f07322f9a05fc01b005e2c7c08e8b5f00623334033c3d1155d011e3199559002620945b34033803600bc5088004806300cc018811d169900c6023801b005e0fec018893b142638747278ea30d3620d4009882100a900c6023839b003600bc1fd84490066047409c86790d0600c457880671fbd00c609c86850d06047400d802f0892246c023839b006239c41fd890f06ce02cc08f86c31cc5011e01896f5006700cc02386e501860662023c033018600c4023813516ea034442e80130c7a18443608c4a808f02fc0198031003600bc389931b008e01540dd942b0d7a542c08c812d14722c745a48aeb09ba03640a689791216455c2e78e8b24c2193440884030671053600d802f17aa2f4477f90b4825b) (ReplayFast.packedGroup 6 0xddc0dd819902061acc00780c5026a01a465d80cd8b5e07fa062c20901c61d1406680df02d606840628377040e0b860078bd0840f0ddc103833f04521c246b9828ba19e3a7c3f74207a2620ddc9ab8377040e08a669f813a840f1c246b990cf01c23cbc00282010542256a062c0df02d60684066820901c601a43a281330bde1c24898842301c203ac6b98677219e075406291310e125edc103978100e6058c1fb40c59e5e080404980fb018a0fda100ce8505ce50620eac70901ae0f1c7c7866481d71c2407085ef084606640d3813b02be3f6c06b833f078e3e3c08e8fab02ce03ac07685892ae6246c223846b01fe0c2c120839682bf1c2436d913102be124cc288f2e82bf025c3dc8ca90e0104ce0cc813303fd029617d80a482673f7408140e189d61b6a06fc8230412066406680df0206038c1d7819315960dda06fc2bd1fba066206bc70d128d0336145820901c601a40cc81a70e8a20b40d087570eaa05cc066882f0caa148c26b88af01ae037c070811c81bf066c0cc83b1029a037c1b2820d0a05037e0f089131a56268449c920303aa3f7c22b85d681af066c0cc80e30232035c08e80df1c4e040a06fc82d02e6066c2e081a70bde1c2489886db02e213ac1708837045202b406f8a62819b06643aa87570342066c10480e30b8201a40d38745019a046406b811d042237c4509890f026606ec38b8e27020617bc89883c70db60834114817709d60dac05691810a4504ce0cd81a71501035e41681730336066456680d70376040c007822d012a3002066c1990eaa1d5c0d0820901c601a43a280cd105a05cc070c4e901af603c27840cd833607840d3811d04220ec476a82012e2e1a14341845701aa2aa2034c19900d2057c08c84f3037603340cd845503360eec0f081a7092e0ddc41184c302d61d5c10084150962135a066c0cd06b2035c2e0815f023201a40cd84f303760eec1048199034e155418a8377089e04cc28a80e082670eec0f09461277647a424383ff010d03860f0893b1d3604cc25881891156038218ac20901c6155406680d700d213cc0cc81a70e8a208c0b5817303421d5c32a84d7062a040c278d1310bde1c2427843158336498c18a84570a1d130e3aa818d904605aa06bc15f023201a4279813501ae0474002819b098606340b540d780d2035c0d0828b851605aa06bc20901c6057c09a84f300d2066c08c81e10ff61d14286823701ae1c2436d84cd0a2e05ac0b9864f2e8a172c2ca8d428a2f208c0bf40d78332040c931810302be04d427981bb00d2066c08c8199034e113c1bb882302d6035c28ac0490299035e22c8457077607843fd864f1c76035c187850f8bae1a0c78b450d8412038c03481990e8a140e89884e889e70334104806901c606643a2980f09d1057e0af813500d2066c10480e30e8a05fc1a3811d159a03cc411816b034205cc279946d015113ce27693f50dae13c611b883689d3140c081415f82be05ac034828a82bf13a4034819b0ff608240cc81a70e8a20b40d087570eaa193c27883e109e60d2c1a68df11426285c4be89a12d46516c0af916f08ae1c92279c82d02e6038c08e84f30a13003c283c22d10a5140e116926289e7603c384970b1ae6433cba244f182e6038c1428799001e1c243f58d73219d13a609d80691a96066a267c54f0aaa154c295408780c2274c3b5406982fe208c1a3811d0412038c03483c508423f6c3a28ac1010e5c2427486db037613c409a87fb0ff206640b581a10c9e24ac26744f182fe01a4abe80cd868e0472034c17f03fe066410480e308ea05fc1a3811d1fb606ec066882302d606840b586410eaa1d5c1a3811d06a60d441a787fb034e1d1433c84d31d5a133c4ad817700d2233c3148acf1069133e38484ce819b0d1c1a8817f023211d40cc81a7026a208c0b587570c9e07fc33c84d312fa03340a644ef801e3c7a24ec67909a5096e730819284131afc12d849d031b208c1bb415f86b2066c0d3885328b6343442a84b109921ebc0ec867909ae3424407820901b6103c0af818d1271132642987af0991133e7b081028993516c68685f4898b1eb466d44c1a4c60662104c19b023a069c4298d0d09621ebc0ec84d704125532258d45b11c2214a255c8612aa9109e430842709364f7c42687b91b51128e2e08119051a03fc513449d8d7e096c0f18f12883b10bc20e8014893721847cf42938526066224bc3e102fd0a2e14582bc892b498c08144899a0204ea241c2b508ff08b442a43a3823a0aeca1842939e2e040a0ecc1df03b22aa2145c22d19710826104811c85031fec31383ee849b2e1c5c28749171506860cc87490325067e2d18d81033e128c0ec81a0838314244a889550cea09342ea41a18bae29d4436419f8b461a9c86c81a0813b042c33a4095874e0e8c0dd401daf6202740e081c7039e072c04a8281003a11ac1e796af02960a4c3bf876d0f1e0a2c237819f19d60c1a149d1310db60a0cbd1428b867e1e3c3ef83cf095e06740a54281813a024c04a828b0502427c38287010992124c781873f241d0a2e02b858d2ecd00760e581c1051602740e38095088e0074149828185020a0cb5742938dbe44dc02b8c171efe0a4cc02401d888e427c382870109920074149c799033e374c42d428b82960524145829313a1106e04d855686630d3c20d42d585aa)))) (q (q (ReplayFast.packedGroup 6 0x1cc450b85a30cfe50e2067c5d7034e135c20c883314263dcc48786cb06d61ac40d385d70512033c26b41b3935628344ef92ad10660d8420c86d109b6148443f886d120a1e9c195419d9a46334c2ee40bd87425fe41c680bd0e8a10e440f91ba817b0e341d08a3102c20074bfc837f0e8a098415d84751662026e2d1843910023b843d38f4113fa19543298cd313d20b3c419401d8e8a02f400e876d0ef21dd41d082bb2f9607a4bfc839906360e3200ec1b302c202f41d097cb076e0aec1cc91bb1d8a0cfc38b878f03d2026c0e5801d094a08840ce8b1b0296117c42a94e70082065a00ec717003a106a0e5c399057605841db80bd2f960e840d991bb1d8a1dfc598809b0f1e07a40bb878105b61ebc3d683ad08ea0a9400a81a50e62072c1ba816105760cfcbe58399094a0fe40e1864f087619cc76a41cba8ee1e3c38b87990396070c37f8d3928d6015c1418334854b02f40b083a103663b143cc97a681371e3c0f48781067e026c30783e881371e3c07881e902964f6c54183d50db2072c04d90308367214c1c680bd07420e6415d97cb088e117c58d81b304431e3c0f4842507a906ce3a284392ff102f61db86bf02c20aec1cc811d068e0e7c08c83bb067e1dfc3c787810eda05ac0f482e705b605dc08c81a70e8a0984152867706ee101c6c295371e46215450981b305520ab415588531a1a243c2eb85f50e6a22ac46e88db0442206405e83b2854b07a419f8745094a12b421287df10aa0ddc33982b51e4610ec1528853002a4d1c00743bb823a0e7c08c82bb03260eec0f4877905b60fcc78f8acb08ad0eee1dd817d02d6064c08e8347076e0aec1cc9009095612a4249845f06ee10943bc83f31e3e1182255c745088e19dc607885510a634341bb81990cf21e9c2e185f5080e3614a9b8f230ef2232c47c8a13250205dc487913906d5125e25684470927303c42a80bf03310eee3ba83ba8877079c75f811505d65ae40e843b78876053421d811d073e0edc0c987450576124c3bc877502d602fc2d181770ada11d442887a7092e20c450b89a120121cc435244978c8202ea249c3b708760fcc78f843b08e3214c230c45f08af07fc1bb443b876e1d1415d83992f960e84bfc843b03d20e3418d8775237610e218dc5a3166205f44008ee113fa0c6c6698fc9095d10ee1db97f907421d143bc91bb071a10e64008c6f10dd0ffe21d83cc876f1d143bf878f0f021db419cc2db02ee058438b82bb067e11d419c97cb07420eb459883ff1ae60eda1ffc2bb03d20e641f4cb2307cf340469f84471636108c25243b794622ca4762880113fa280c5028cd3121a2ff44d0801910665d6c3d5900905921d1a19cc399023a0e7c08c81e905ce12246b9849485cf111c22f84a508460dda0fbc0150e2e3a140fb82e70bde16a219bc6850d06213c3ed95fb19ea10e218fc6790c821412168d34d1ffe1e2c39841c18f3e20044d693951a8e280c2d885ad0b6615ec3428bfd03810a3e0f38e8484f7218419f89cb0f0a348465183cc841316d49c489f726c6142c8e38c0283c70d641db833681f7004c07d846e831b01241d4827a82af11942eb4155873e046208bc14f09ad037e49383e907ce055c0aa872d0556135c42d86890bad033615a814d022e04ea019d46d09d6183ca3693e30aca11c4ac48195045e00ca043c37906fa08d40de40698412038c0cc874501be021c08e80cd06ee01a411791311596064a062c70926e61b6a034c19900d206840c9828f02d501a610480690332031409a80df019a06343a280e305a21c2436d84cd03c60ce415a831e86731c2436d8d731efe11bc00f8f2f06723744100842f00260c1a0f1c0e30e8a1c2436d84cd031a078c15e85af08c2172a18fc13b0b5a39e42498978831b193c31e82bd02d503360628135019a0c7c327818c863f082407180df0e8a0c7c38486db099a031409a85cb12f2031409a806903fe19e42d784930331021e22b8377010e0c7e0d0818c810f037c104819900d20314168845706ee04d40668087035719e40ff40878376125c249890b11d626644bc80e30e120d640dd8135034e214442a89f70f321eb469c870107fe0904b5180871c121a8c0d5873102c20c7a24bc7cb026a04ec15a85ad099e124c4bc899912165a8c0438e7909121a848eb885113ee09f428c87291ef5021e3e581a70e8a18ec327816b010e12ac3e3819a89272364394885088c34bbc4bc872f24e5115e1688aae87ff038c3a2854318b50b4616881a102d60eee0c9828f03310cd60f485aa85a3082407180df05a21d14062813500d2066419a83bb027616b407187450e1a1b6c266845702d6193c1ff92ee88af1c3424d93df0f72433a1ffc72910fd0eee22f83770e1a35cc19f81ff219e19e486540d1867e0344818433589120cfc07187450e1a35cc42987992f790b4606f820901c61d14c07811d0e1a069c0cd833507621c04120827f05a246b40b543358e8a082407180c501be0cd41d8c7990a0d0cd638687ef0db60ce4c0241f78e1a1eec12b83350e061fbc19c86da81bf14241d888230412038c03480c501be13bc0cc813502060ec47ed811d001e05ac35981a724c6337480484650baa175c2fa8967061e465c20c80db14262854487915311b627241b5881903ee1cf21d8c00f05090c5623085d50512259ca6840df85c2) (ReplayFast.packedGroup 6 0x2cc405e811f057611d4400831f03fd007600e97f9074202fc598845f1462200442a89fd19a6035ea0980c2803b039c1ba801d074202fc598840b146202f408f864f071a035c1bf84dd10024e2c4fe87f71bce0bc206bc0d70576058419f80070e220a2c3dc889d0fdd039e22f80e7017a058406b87110742215433994e70c1e044a073d7f9003a0e8405f8b31081610240b08a31017a047c13082bb08ea504c8048d3f1e260b443788395071a19cc061860f0c02334c27c81ca817f0e8405f40d787422ca407382db1d8a20045018bfd01ae53f20cbc5d513a6175c3278e4b05ae01f43b3924302ab1cc4a2f40e7874202f415d811f08ea207c4008b31063e02ea06bc38110a500761d08a3102aa00741bf8197003a0dfc0aa81610742098415d838d01ce5fe406b91ba81cf00741bf83a102c20aec003815501ce200450289a10f320cfc3f7849b0b2a2cc443c85c501760b6a073c01d06fe05541d08a3102c2039c388819796523b143d8881f166205f640089fd1406334c5fe8833106a40243b286551509039e00e837f02aa0e840b0826105765fe48dd838d01af11d440f8a3116621d6404d401d82aa05841d0801d0e2e1c348de401d803a05541d08a3102c2001c05e811f057611d41cc80e72ff246ec8de87a7103e035c59886db071a13b4039880102ee07a4502831b13421d7c3b090090e8d039e05e801d000e03840b08f8f01ce05543cc83a105760e6419f87ed0fde21842ca8b31100227f45028cd3134220d431d85e3227613b459194e71f9e0f9a0aac3a117a221440d58b1a8217168c1059358803b0dd41d080bf003a2cc205fc8231636117c42a80938cf20af200ec64f1495002e4288e7b0d41001e005816107420aec05e809302162cc4518801d06fe0e343a2811f04c211d440089fd063e348c669883110663af4725863b0caa0dd405f84cd09a205543b982db252e0b4c10f89b70a46001c71c8d3f1149055607885e2817f1b2436886b105a6087a005c2bb02c202f40498399067e002c3b8877303d20b9c05f885480170aec0b080bd0126042c005816b003a04740d3837f0e8a047c23a82db154e26cc5fa8f731342285454892ad1d7a40a4429813788ca119c3a3412d86ee033e87080ba80170e6415d8161017a0074049811d067e09dc0a6837f09b61334085816b034e047c23a812d0c1e055400581370ee60b6c56f80cf0a32425c80486a70caa2a7209bc06f03d20b9c42a400b803a0e640b080bd012609dc096860f00161f843f287df099a19cc33c813709f202ec06741378c1e1824541841f236201cc09b97b282ab00740b080bd01260aec13b812d0c1e04740a6837f09b61334085816b034e1d144cd8cd3121a4ab441890291fce4024030863b12ce1794078877305b60a1c25088512a521cda096c2bb02c202f400e8093023a05341bf84db021605ac0d3813b056a04b44ce899b1a52334c7d792ad205234044fb8521070617d427f85f6825b0ad409d82bb02c202f400e8093023a0d1c0a6837f09a2136c085816b034e1d1409681d303d22f4c3b982db050e03b456f88db1ee6148c2dc82590d9504b615d80bd01260e6415a812d19fe0f52096c2b50276002c1cc82bb02c202f400e8093023a0cfc0a6837f09b6042c0b581a70e8a047c23a83f9093e20cc42a82e71426285c1c1846508ce1dc47b98d29134217dc16d90970f8619543a3400b8576058405e8093021605ac0a68745025a0fe44198a13142e34a44d0800b02760ad46808447070627c42fb81d322d5002e05e801d04ee002c26690dc825b0e6415d8161017a024c19f84af094e0f340f384470ee60b6c24484950e2235cc606410b867e348443083fe819f02f404980cf02d6007414382db023a0dfc3a2816105760e640ce89b9190a040c38881971ae60f742888041002a1814050867301ce214412a8cac819f06fc86e40bdaf96055408e40938126207c05e814d032600741bf941302161fdc08e874505b60fcc565886f025a278c4f08215043a3dcc48686c90e7220e44398e608127033c00e80bd029a0dfc0b082bb073205ac04981928217033c00e80bd029a064c1bf816105760e64085816b0127024c17c860f0269042e05e814d03261d1408589e110de207c1f9410b817a007408e834712ea207c14340938326168c08e811f0e8a09840b5878d03fa05f4049810b002a06cc17782570f7e074c38384f903960004110c82706ed072e4ac899b0a4a480c80482a28217025c289810b0c0106ce00a8333092d024e04981150c0a042e20e88790c66266a067c0bd0276064ca0993491f5e0aec05e847502c2098400e837f023a04ec06783470326069c08f87450bae17d445589030366042c0e585ad0b6e16e433a82150d9626d4691891513c21f7416a82cf00b659dc1b541cb91ae2fd479986cb0fba087416a410b823e17d409d81a708ea1fdc14387d90ef6042c0bb873102760ad477b86a6836702f40a685a30325033e0a683470326069c3a2816b070a06cc5ea8d7d1f5e4d24a0985d70bda17d448188e9019e0d8410a821d1066094c16a8a131f82072c46d85b70b720a220e5c7f70fb2042c1cb884f0be5033e0c993490bae240c2fa816b029a069c3a280cf09321b4420b84191a460b5429089e10b3e1f72067c16b029a064c08f874509b61344067805b255a)) (q (ReplayFast.packedGroup 6 0x7b20a8c1510331075e071828700d20af40eb813482db01640c7838107d2207c15e882307fe0ebc0b68b2b16022c6c5ff8b2887ff208c02c8f0110460af440f800700b219e4557902f064e106c59b43e9857a208c1f480591e02208c15e881f1ce2001c02c818f08ea20b433c8aaf205e0c9c402955b0d5a27f450294af1cd234ac4d083fe883719e440288510f5a27dc4fe89730c7a16bc01b92870c520d0c71c80b10a622af21ffc551002d075e0eb814c867b063c21b88611096410c19e41518206003c359815082db2abca8b8f1e80b30af4411881f00b23c7c9aa8cb880b3063c1c0886100b21e640b643e9a1c22cf21f3c71112f2260c5ea8915216a180c120820d01a10f8e6918c8d12ea419cb51837487b7168c1a384391dc2408c44089e8879b28144d08a031e6627f4695834720d21aa439880db03060d9a1ded6192b520cdc2d18b6521822cd2134c3e3181d07f61a786ab22ce4e5413485b103f90eee17e8bd0876f168c19b43b3960246f46798b28873f2cf459b8e0716690e5e59e8b371cfe2cd21cad6092ad50cce2f38f1317a2117c3398332871b19e4b0c4381903e024e41180932c310dd61ba85ce86ff0d1c8314375952e034c47d409f9e9e040404f402d805a063a1b5c675116a17d40878442861b0bcc186836886c32f9436543398cf216bc4fe89fb140a0d0c6468973114e268404c85cb0c5227dc94a84b517810cd63db903883b31a0c34281d884c72d2c5ba83db08aa0e9c4fe89fb140e2f544438b372a063c4c7cb8d3f22ce3ffc2bf82fd0bae098a04cc64d0131098e0f08903056503fe08e822d000e215411681350b5a04ec2d987fb01c6066c33986830d0a03fc08f8263066a085436789ab17aa1b0c2834335834e206426440ff826a128c14688b901fe2f5471042198d5a1d4c10c86ca83b302140ec890905650cce4fe89fb17aa3d3c17e80ff023e0a32195c02b004e00a49f08a30864f0d7c518431b99de291217cc34907f64a0c70a42f1869a0ed48ef86cc85df0ef440142e797aa0c8c172d33912790b6e5ea9611117a0e3a168c399000e4a3404a42b996ee1ab45b942b38916517424342a58326040c3cf8506851f04142fa40038b5a000a018c0310f690a2e32390b084770d2c11d4283842a4fda13dc0090976227a132cc710da1063e411818e84b322642f64245a636215415a83a729d1025604a9655033508ce0dc9426840f09141444151826a16bc3938069034e235c46d885b13922654231873902a2191c246414581ea603c3868f1d09da13ac039808d04aa0b92076c27101c606642638e4a81d709940b540e78c8a37fc23d40cd8e761ce43d68532817b4eb404640238c8a324a00ec4e7067e1c443f78d390ac2083a003c01d0466007405e8145056a039c00381610576008c16d829300d204ec08e8347093605ac71b8135019a038c0758206819b04ec1a381a701da236c2dc82b5029a34a48c48f73019a17dc27f86cb042a18948048968819b0e0c6804023804602ea05ec0e702c202f412c87170199096600e8233828a0ad46db40cd817a007401181610576039c19f800727ba1fbc43080bb0dba433c6eb806904660ce403940bd8046007405d8286807b26a42164023803a051415d8161017a001c073802302d6207c16d803d023a0d1c12c80cd0205096600e8145056a0aec0b0800701ce008c0b5849b084e1e647548376807b05ac430881f067e0a1c35987170206186413d85872a89008e0a282bb003a02f408f84750276008c09d86870c82402401e4251a0fe04ea0fec44d0bda3ca445b810e828b00740fe8144843f1aac66e816b068e069c33c90e1043e016c18e8851142628343d988db0b7a16ec80482890bea113410a889b11f20aca10fc6790d56082c66e821f142636ac80489f71551087e355820b1ee6087c3b2821d0d95087e1a386ab11b6438429e85231e3e23fc44c87b30566085412788a284173af443e8e5483fb209c0964171867e1c440b7d11b0ab2423c28d414581ce001c05e816105760e640fe8171028a082c3cc8e850f763c7c08a846b083a05ba105c3990576058405e800701ce07f40b88145084e00740b5871100d20cfc3f7859503ee19dc25283f91066285c4d0887903fd07de28986fe828b109c388833f03ce3a143f781450b0a11b40ff41458e223a143f786ff0226144c847814503ee01c4a1f41718576058405e800701ce07f400e806906ee082c7cf828f02e1082e22f8711067e0474430816b17a254dc87088550f32054c33987ef06c61bfc1838561211d05c600e837708be0aec0b080bd000e039c0fe8711067e3e7c3fa817113e21e6474285810ac2073c0e39393060d07f600e800f050a007409940e781ce0af400e80e7104643841bb40239a52008a0e5cfe10dda1bac1288a6c827b504c42882b910a5039e15d801d023a02f4073813d0cf2072c23841d19e660cda0b7c16f03a1072e33c80bb07e504f60c9814d0b4605ac0d3813d0c8206fe230885483671e9c1934179a82640241938850827b04f4352885113361e9c3d28cd3246220c4804866a827b40a432a91c081cf05ac0738419205205e450689231f6a0ddc0d5813c81cf064c08f847503661a1434180e68367064c08f8475033b504c80488510f4a1cc2073d4130e6102fe74286fe803b0e8400e8b1b017e) (q (ReplayFast.packedGroup 6 0x1f64474853528120e3c1c9884f20f101fe0b6807f018e00b4598880313fa334c11c968f04b5031e130802d08ea2c9c5188b310dca200c4fe8cd3047a20c4419818b0ca609743b7825a80ff2cb4593807f163a1b94063407f80fe00b40eb8b3084bb200c4fd8bd513fa348c29089b711ce0d3c22f90b5267209b4129407f805a05b419f84750e222c9c5188b310e8a09c43b1851b0b2a01fc33c88031c1a28144d08f130d4a060c467416d805a2c9c59880030b822c044018a031e6605b43ac8bc504ba3cb434c8d7a84bb00b45988bc51602200c4fe8cd30eb220cc0c58a312826280c7998d230ca64d3480480050bda26dc4a482d31ac23eda0b6c16d000a096e0ff8b1a847b00b45988239817609c2101c45f26de0b920b6cb270dca05b40638b1c82db00b4598816d03af01fc76d416d805a11d459388031a2628c4598876302da383400288cf031f19e47b1416d805a01fa076c80313fa334c02240c7805a200ca2d8a05134227f46698b3100fe19e478f8cb9289638344fb803108f247c201fc03d11c24e2201ecd7d0b6a33dc9c493630d1a0c0c0184003800e00f407181350006064c063891913c200b40b58759023a069c1a3936f28260a0406c80ed14263dcc4be80ff0a420ff42d9803e81ff105c10e92bc81db4ab4983852081b317d40d98cf924f5031e016803d01c605ac0018193026a04740d38cd3260e1d6441891971a4615c46958c8d04ba08f41ba4093a6b2088a01ec03d16420e84016803d16fa2dcc590800316f229045e288030ca619544fe89fb19a62f54956934d0a42100c101403d800600f45938007005a2e84a788b9d100a27f46698a5324624c1c9a6834328265d3a01ec0070126000c0eb803c8127001c0168003007a0e744fe8fd7176629849a683472012504c2fa881906de0f8a01ec02d166241545964003800e00f40168003033605ac08e81350c9e37c4509897d018e0a1c0cc806904ee03fc2e5403d805a000c09a814d02d6193c08e80e3034e00f40818cfd0472179c1a38ddb0b6616c4147816c807b00b4001813504ee11d40b5864f023a0d1c0498711007a179c07687f70b6616c406c811f031e4a4c0b882410e8a209c41887cf06ed063e01680e302d6069c03483d91426285c7b9891b13421b3c804916f042a0daa06cc02d029a05ac09a864f01c6046406c8f2512fa0f9c50981ad06ed03b6016816b0b964bbc4be82871426209c0f8403d805a05ac327813b01da16b401e4093805a04d40b583470502053413b80e30376063c04985af017505b6016816b0c9e0d1cb8b8417080e0a0407186ab034e571405b80930506135c393821524c2093c47b8267122103b6016816b0c9e0ad4741813a812700b40b5864f01c601a40cc828701da0f7c6f785b31111000e016800316422df440089fd00022cdc12d802d00062c845be8b7316ba20046898a410f96024c393816d005a2df4590880113fa334c956902914823af429089d7120a148c0008b37140a26845018ce91a56348c23a85731612599490f82f5145601243a3823b04560d0c1b2882f1d8d000e003802d0f96000c5268ba129e22c9c5b188051c1e27f44fd8a05191a334c5298bd513420f6441a88310e4e105c55084d928be0d0c8b785d301b2100c3984003900a27f466987cb0006193c8c983d9067202ea0ebc80513fa32346958cd3255a0aa4691832b03ad0aa63fc82a8800700b440289fb13fa32345b68e7f2012000c19991f2800700b48048a612996000c5c541d783ae2012154c7f70d621abc01f830c851f036406d87650ec6148417988b51fae093c48c8e1b071e06d408742838b6620441da84d70ba6325426f42818832196406d9716847300b409d85ad02061aac0b581a7238a09744c389b926c63b9c2eb83470472236450989ab255a465c26f84d684bb348c6468cd31fae25d4956919705e1096e15d857303c5091e2db85b9048d096620c8e0d03123012123c06109ae25342fc84e10505075e4fe8fd7100227f466992ad1a4628bc26f84d710224e541a683b52c964fda0a8c1511001063e0c7821b192e091c35886af03ad091e92e8c2683af0bcc3b18cfb007d063e10d8765082e3e020b6c3451695054627189fc812700b45be827116e60ae44f98b0904ba4d142088b370ae62d2a048c991166501665ff8b74805b207c0b68151031e016401688610125016615e81d703320a1c07180690cf2096c0c7847502da10dc0a880590376208c0bf837710960cf41cc8119029a024433c92b511b6235c3fe899517ea248488e86cb1e9e136c26881011119024622f8d3b0f96069c0a6809104320aa44d589c312460a0439d4091809202444768919048d024602485bb0b7a348c49286cb154e083410984db06fa19d449980c907de0244155828e83af05440c7816d086e01641c08823067a212c1cc81d6848f16ec2de834f071a0e3c1c882470486041412c438d88ba116c3c889852b2219d20ebc67903ae3c4c58141d78cf23c4c33c8a3516822cf457488031e3e13144fe8a0519721ebc69189a108ce175c10c96f9166a436426b4151903e0af4411838d075e208c0bf83770cf205440eb818f02da10dc02c88610efe031442641d7903e0ebc0eb40c5818a374430c43af9046207c15e8059117e0eac33c8cb91e2640bcb6a8a35083505b60b680591046) (ReplayFast.packedGroup 6 0x200c4fe8d23121a02ec0cf4017805a41a45308475068e4dbc7d48d770bea061c29080172479067e0168ba10f962ebc7198d571072398460782fb0aee54a40dc8ad4830300b45b640ed805a2d6c5a395b505f10276005809d01da190433c880916c50276016800b00fe29845d088031e3e4e7c33c89fd140627ec50287a71a563ccc6d08bd51afa268404e826116da3aec6a0819f0c8618fc03585d714ea0f6a04ec02d0cf229843e586e516322db475d8de31a82067c321806b0e620274604413d827a1f6a0b6c75f0c923b6a055cbd508be32dc42a409d8d0e46242da938919ee3c54119869f013a06ca021c2410172386a005c02d001601fc02180ab17422d44a918e0f062e0202055c02d008601fc0558bb316ae0576208844b1c1902ae021800b015607fc03f8091a636201419389fd1a26000404840ab805a05b43888043001601fc5ad8b6d100227ec5ea815d01564a4a0aec02d16b620044fd945b140e221c5ea89fd121a348c130805f07c22ebc3e1815d1df2096a0aec02d16b6298413087510b2635ec20181d880bf00b45ad8a61168e56d41a483fb1cc63a8c686815d2c920b6424382f70eba240c196805b00be45dc8d782c482db00b4021800b00fe06045d08b5104ca05b2008c45500210996016823917410606021800b00fe1b940c0823910063b6c4fe8a03140a224432986551a4634ac67489a10822105c9d78b0509ae086ca9a82f513e6275447d822b30521d1a0c0c02d0016060212ec02d030300148f94043805a002c03f804303022e845ce8711067e05bc9a280808303010c005807f0302097440189fd000207fc5a1425d8e220cfc12e816f100a000c2f387110b8227f44fd8d2319a634ac5ea92ad1d7a40a41a39009080657d426b85d70d0621443cc8d391e7602b447d8975119a12dc364425d88ea201419389fd13f62814669800117aa35f44d092ad047220cc20c8ebd09ae402420187470bae1a0c428857d25a207fc59c4181805a01fc005804304c220044fe89fb0302348c4868bd516da100c80486e5047e02ec12dc02d2f862ebc36586c90f86131410a84d109b617d447c8965055e033211fc45f216a343413684b88303002c03f817513fa27ec5ea802d2012179c53086e523e6100c6958d2317a2117c686893d05fa175c3e187511c2e135a0bac02d29963c4c8f94089805a2e2c57f83d72a5e4102021c00b00860014040c1ff1679010e002800b00fe010c001880513fa334c11c88310c7634ac04082651cd213343fc8088810307fc6f54077aef63eda021c02d000a002c03f95b100860f4405d97c2808700b440189fd1a56010a033c80513fa334c419883103164ab44fd8d7d17aa34ac69184d70a4619fc8c4823b00ce1b2c040836880cf08544f581748087298423a80bb175e1d441a38016801700b403f80431742002c5a886411c1d002e016806700862e743888ba1067e19e400588048087201403b89fd19a606040218827224508f65ab9289122d08261a28b48830301dc03f89fd19a64ab418e8a05134227ec5ea80670302296432086791d7a27dc29088fd22de17d20c0c33f0e2203020b7c74502de09c2060cf1f1972213c005ca05134227f46698fe70c821d140054077900600b44fd8bd51766019c03f840311fa28144d089fd12e6348c1a380770e222984372867919723c7c78995b90f3203045c58d391e7602b45b690d9047a082432186a303060604602423d805a348c3e1845284130ff42c184d70bea232c47d857902b61b2c10a8190818332e433c8d7d0b6a405c0608c5904f60822060c0c1007901de016806700fe01dc11f41d7805a08fa06cc9fb0b6a1a1c6dd88a680ef00b45d987450cf20d1c19f84750e2229844018f1f13fa27ec50287991a562f544d087ef11fa3c4c2ca8b6d21b21a8400b8643043a0b8c4df406780fe019c03b80d882db37e45e640d9805a02c45d0403f9afa16d401f823319ed01de0168ba104e22c3c16588271679019e03380b100ed031e19181d68163190476d4077805a019c03f8b192b620f4413287f70ff21ab426680770192200c4fd8bd50dca000c33c88fd0efa229a033c07f01b2019c372880313fa344c6918d2b06560d1440189fb17aa2c14201816c80cf00b406c807f14c256c45ad880300ce27f45028a0707c2348c69589731342221c058825b047a077c063890684b700b45ad859325ed02c602e85530aaa152436693e10fee1ac43578f570c5e23240588624847b00b41918a61137e135c0ebc8e120922a5206cc07f100627f44fd8a051a46334c6958bd513420cac06c87650ec60c74201852111fa17d4320916e82db1d9440189fd19a60c743b1853d12120cbc29185210e9e27ec5ea8a0319d2086c13a8fa911fa090c41785f511321a2445340d9805a200c4fe8d231a560cac4fd8bd508ea1b94ad8834711fa001400b86790ea2154c2aa8c37114d031e0c4818b06d901fe01686e5000617045988a31164e05b4130807f0f96031c06c847501763ce206ccbc50eb2200c4fe8cd31066062ca098a031e66348c04d86532012097406c82d31fe63eda063cbc50eb2200c4fe8cd31066062ca098a031e664e7c32480c70a42097419180d8818f2f14324880313f6504c5ea8a031e6627f44b98d230eb20b4c16792971cce1f543fb87f90d5e4dbc06c85ed12ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5c32133c02d2b910996016969684b700b4b554253805a532a123c02d2bbd08ee016954a845700b41ce421f805a588210ec02d2a3907d601681f4843700b4adc41f9805a51520efc02d2b6906e6016952c832300b4a824185805a4b820bdc02d0f2505e60168a6082e700b45d7416b805a05ca0aec02d02d5042e0168b5a81ff00b459840ed805a2bfa06ac02d16f9032e0168bb2817300b45d44093805a2e2a041c02d0ce101de016879480cf00b45d04065805a2c6202ec02d168d00be372802f001e00d678f8470805f00b435587cb023a05ac2e08727005e02ec33c80350c663f9c78f899b14261ec43d988551ee603fc36586c9042a0174016816b1fce28344a181a70a8e135487281910b7a06c41444035805a1c9c3e5816b0ec600d45098a171d5a2684773805da012087c016816b04fa21e201ac02d02d61d8c3b2864107c21c9c3e581a7205220d402e821f0b06232c29186790d5601944cd89b918863b9c42a80352be617d2032c9490d56348c0328fb312ea13844d2889880cb25cc6958d2301060d741ad81f927c100be01686ab023a05ac0d383770692000420389b918863b9c7ff85ed010a17d445788ff005e0194419827917d2284c506928111b6248cab4817b2ced019620383490eca01748148655141a5c5c53b892302f653aa017c02d02d604741bb8407034e00bc02e883304f22fa450980cb043a3dcc1fe405d8eca198a017c4070692195406a9716804b0094593800b173200bc5ce894f005a32045d0880310a206e44fe8cd32462280c5fe8f33149a337443f902903d65d3c02dc52319ea0bfc4a98092808b04a41c9402f805a00945d087cb00162e645938a4d100627f45028cd3134240a40178fe71b563f74550854f10f100be01680251742200c03b8b26804b00b400580251dba200c4fe8cd3005e2ea45d28001008a07fcb74402f805a002c012880313fa348c6ca8a0317fa3b743558c43005e20fca2d91ef19a64ab48148a84805f00b4012800b1006280c5fe8ee70d56310c79989fd1dba11d4017896f176621446ac86850bae17544818955068e33cc4ba810b097900be40189fb14062ff44fe8d231b2a2f5466992ad205205e2012c00b004a00bc594802d175205745a9402f804a002c001880313fa348c6ca802d1006280c5fe89fd19a6348c355802f16622c740ec945b0b921882017c02d100627ec5018bfd1dce1aac6218d7d13fa34ac69187cb00ce2d6ca2d85f500b602e45c5802f1eaa16dc2dc80650ce9016e4018a0317fa3b9c3558c4328b6175c48185f512ee17b4503888713fa34ac691805b00ba103c0ef8e2f04363b1c63383650ed208ec2598c848173200c5018bfd1dce1aac621945b0bea22b4503888713fa34ac69185c10172103410e92b715363cf41a691a128c102e64018a0317fa3b9c3558c4328b617d44fe8d230a4250d48c185e7100627ec5018bfd0d56310c5ea89fd2a861fec22a885306825a0202ac02d2b6a498c0764025830a009405c8054833f1d8c090c6531db502e640189fd1a46002c6ca80679006280c5fe89fb13fa1aac6918cd303b22f541a3825902f10156012800b100627f46918d9519a6061402a92430caa06b458d40558d56200c4fe8d2319a607645018bfd20121882012c185194a067c00185c100161f2c59480670bce11d43e5880313f62f542018cd3255a294475e90290b0625cc000852113ae135c462805523ba258c47b890d1a461fdc157802504561d3c5699297019a13ec4c4402599a64ab45288ebd2052160c4b980010a42275c26b88c500aa477469188e7120a00941298803140a26844fd8bd5116a1fec3fb898d072602e408785bf1ed245bc69b86c9024220bc60240558cf23c7ca2585bd0c8227dc3da85791b060152012c803140a26845018ce90fee086ca9a921f13e63ea417a822b004a20bc8b7419f80162ca452887cb100627f44fd8cd300023af481492ad167e14844eb81ff0cf2512c320822b114d019e52894c5170620144fe89fb1a26334c7b18ebd255a27dc0cf87fb100a27f46958d131ec6334c9568ebd09ae27ac10a83650fee14f44ed89f7140a2684691824700ce4a5c115882f1129067e6be93630861061601687cb00162cc45d4818504b607fc40189fd14062ff477386ab18863f74804819e84b700b45d4880313fa348c69581850ff64adc5018bfd13f63b9c3558c4317aa24945a38fff0b86021446588ff2b7242d47a79263197208ce1278308833f16ec0cf4185805a2ea4401837f13f900be35589751e2a0d340168a61171600bc9b18870820f200c5018bfd1dce27f497e86ab1a46334c0ec8a07110e06140358459283a041c15941858d56310c7738621010a105448481851c1907663b2883305a61b2a0d9c45f1485067e0168d2b1a461aac53085d50bda274c11d8975256e226410a89311849019601686ab14c20d2c10a926100ca0d9461286cd030e0dca0bcc8fd0c41027620a8f5e81030904068400b80fe02740cf800b100601de4fe80010101002e03f800b033e01dc13090370eb22f14401865313fa280c32a8d2319a63ccc2cc92310a7a148448482d50fba1a640bc4077813a01fc557808100fe002c0cf880313fa334c9188d230006170481b87591d7a4ebc41984190a4614844a48077013610e437481b30d0a0c820cfc09d0016) (ReplayFast.packedGroup 6 0x4a644055800617bc1e3843f0e1235cc1ee841d002a059418380bb1efe60d436f829100a901b618793ef09ad014e2f78423078e0cfc3848d73104e0f742248677002a2b4403681e503aa1f7c81a400f8f96003c0bc80c100a6035431e880508360ce2029c00f018219e400180090e12201450189fb1b422f546be8cb910a21e6405180530c96024a029c05300ca06042f787091ae640e4c0290cf09f21e0c0398a570dbe133488280ed0c1e07a407880410291028e22385ef0e120cfc1e3821b084601b404483cf014501b62f783c700da1c2469c88271e761992060c00f018220140998fff066634fc04940c1801e002440289fb17aa097400185ef0e120f1c05d843f018205d2099c1ff00b903066b983dd083a00540b2830703fe60d45ed805c801f11d400486e50f96003c059c0191009003e0ff800e8033190450289a11a32344c33c831f10a227dc1a1916f23ea00c411284d2801f000c0048019010200144028f01146a003a040c55b141644da00cc0090006201419f8709018202ec0ff880513fa334c0408b1b24860062040c9fd1a56315c0074055900a05dc0018709018202ec0ff8019900a27f46698327001e2c6c5958fff17a2022c00c82e2801f27f40008043168100260408009000a015408e813502ba193c0dd810304420664034800f1c96214c5098a1512fa3ab44e491cf2eb6337478b82fb0d0a081c1a391528013020400481350166209c09940b382ba193c081811d00061c5c1bb81f10692101c6af8a13142a5c5c10689c901a63ffc66e8d2d0332003c3598fdd24c6454c18a40a581aa000459b408180aa047408180cf0102055c09d4081819e0f8408181a702ba17042f38827033201a40078f1f0d660d1c66e900924c6020423285c30166284c50a890f11b627248ee8739014a0b1c20b8364816740a400c80b2808727f466990290085033e1bb80cf05c1063641391b908aa486202ac009000a01540e58805104e063405c810b1c4e05ca0c6c9fd19a6344cb28832703f608540c68b28842b27f4669801914062ff435987a924c61bacb3394fd205236f417f884683f72cacb18899116a9072eb06805c835728d459f8b391606013459a40558012001402a8b291636209c5958ec510061acc63a925e80ab00240028055032202e4032880514062ff44138f6102e50156402800308ea015441386bf0f9627f45028cd313420d7c0c68cdd201202dc2eb89cd03fe3f9c6d588791fba153c3b3418da0522e8c021cdbd0032010a02ac7cb146a2cfc581880313fa280c5028cd319d226848148cdd166a092c80480b70a3e17d429089850b3a194c0c681fa8013002402a880113fa334c0d58091963a03fc58d962f062e580202ac009012202e4085880113fa34ac4928cdd2816516c04288ff03560152048c009012206ae41381ab2ca100260048b2901fe0cfc0018717163e200406089fd140627ec6698925121a2ff45ea8cdd016e402404285d50b8623fc4b388cb03960f8405d8b2b1d8a1acc70f8c85028e13f4299873d0e6e1d5c96541cb965203fc58d8e712b2e117c85a8f4f0e4e489411940b5849e0ac2006c08b028e1482004c00d017205e41a3821508be086c23384650302209c4008173047627f450186b3098a3c7c695890d17fa1bb49ca81cb010a175400480b511fe259c39e836705924b2a10accb924c6084605d8172801b000c402800d067e1c5c06081fe81cf10fc2228072801b1a040068347146a2cfc5a095171002214466e8259028e27f43428cd3010202ce6de84d6801b1c5c19f8801018202ea001c0250006066c054819b28b60574108811d0bce00341bb80e7179a284c50c890f1236221c6bd8683045a0e8c283834701663f7c361400da8b605740d383490002398c2278ea3123224e42bf917306ae02cc3614003804a000c0ae800d056a04ec08e8f1306ee039c41382870332038c0d385c113ee21443d6823f142628547b9890f13920d1c7d788db177602042f685d5010a16dc2dc88ab12ce23fc312821524c21b3c1b287a3082e106439d967725965e6211fc2b510a2057409d8f1306ee04744138199034e3ebc2504157904e3d540cc40e7904e01a2006c025001a047407180e706ee05740c98759034e209c0cc828707e62b7c8048e610d0602040a685a304163efc20c84d681cf05740c98295000229fc50989191ee605741c287591ffe1e2c11f408191c227fc2eb404389ae4024250885110a61a0c0ab402f810242d2006c5e7004a038c001802f0206039c0348199050e0034012811d01c605740d3800305ee284c5068f73123654d494b8aa70376083410a834726de236425b80430cf23c7c2de89f70f5a0a22021c7110bce1704153804301a10bde012815d1fce07fa006c025023a038c0ae81a7000617041bb82790692101c6c28be9142608547b988db154e02d425b800d21c222a2073c827004a000c071802f020604740ae837700022464002871114024a4a016c02d01cd0806016820081f700b407d40eb805a03aa019c02d00650bd6016846e85e700b4234424d805a0932178c02d21590b7601682dc853b00b414e42e5805a582a165c02d224d0af6016928e857300b4a7942b3805a378a157c02d0b250aae01683e4855300b41b7428f805a5f0a141c02d07a50a0601683ec84f700b4bb64275805a)) (q (ReplayFast.packedGroup 6 0x2c7ca0990090b46358402d86550c6a3832021c805014e27f44fd8a0519a62f5468c956f0122029c0008a051a3255bc00280432acd029e0008807023e11d44fe89fb140a334c6958bd51342009c0488005162a40a41a3851f20124ce43a38653063245bc3984001800e0984002847500022cb44028a03140a3ccc4d09009269a504c2eb8903163e168c43c8029017646ea000c80513fa27ec6698d2b17aa009c0008091a82623f4040d2312052016e9a685f5248a1482000c9fd1a56009c000800500862d0a027d39f02da2aa2014d5fb05aa1f6a013c027005235da022c005010201140bc80ff017203b40658801077227ec5ea8347009e01941258e1b020a040440089fb14062ff46a38cdd132e237a027c2610122011602780812f96001402d8a3116522b9c5968b012122351c1d9824b13f61a1434187f70ff22f54022405b809e020423a80a72f96016c06d8e050f3e351c640832713fa280c1a386850d0611946698f3304b217d491881eb0a41029ebe58005174a296458a8afb10060d1c28f8a0313f628146898ce917fa26841258bd507260404082829913ce119446f85d7130a265c90b81ee809f098404097cb000a11d405391bd16522b9c596887f10a2200c640846708ca1a0c5018a050bae17b47998bfd1a32222c4a983b7066e013c111869d071604c2053c26101025f2c23a80a7064e20144fe8cd3205202bc918934d0166504c8049245131902ce4028a031e661e7c64081eb08ca0362057c00501025f2c40283270087010c5e140a7800a09840538e05064e1a044fe8a03167e2d0c6698f330f3e02dc814923103d60362040c081016603fc0f1802500ca001405c880314062ff4065953f02e62ef41a389fb17aa092c1c98299036a27f4695817905963374a098fe11d6617d435a8675015e35dc08690d48167020408f847500b7001402d8a31237a2ca45968b0110fe21448488c8104961a1434189fd1406281423285ed0bea334c7998bfd1342254c87681eb044614842d186550c6a20d202dc1610166036c3cf887f00b5036e58883472826096428f9009269a26343af812080b70584401879f190227f45018a0510a2334c7998bfd13421a143419029246207ac193805b0e8d02ce0b08005174a296458a8803068e092c14c89fd1406281428f825908ce11946698bfd1342279c39885f506321482040c26108ea020423a8005000e098405991bd16522cb442888031902280c79983b7163d036629089e9027902ce0028475023e029c0598007064e036c6ad40b3800e0c9c130811f08ea036c05980d90ae5036e40289fd19a640a450289a124624d3406d941320121cc418c898c81b7201450289a114063ccc3cf8c8103d604da06cc007004a1704002880513fa334c8148a051342280c6d083270d7e047c5d28b6919ba0d1c80480b70bda175c398888f1292012c06c83190e8e139420b86991c1903664028d13023e141443d863b082e593c89d40b3800e193c7068417100a28144d0916f068627f46698e4b20520c9c01286bf000a2e9402180b702aa2a82053c0050166029c069c21b01830ae405c40b3800a2ca459690c11635029e7388005000e1a041938805167e2d0c4fe8a03140a1e7c6408cd31e66268412c81eb246204da052c645108220c2051d01f1679024623a8081830202e400280cb10020acc15c82f103a2280a002c007000901ee2058a4680bf334c9218fff0c4101365d18a55170a2d9c589804d100d01569c4968c80a709441bb40378aa6104c5504023960a008c5aa400f99a6221c0079406805f095cb9e40238d6e201a007d2f7014d002659982ef1605001600780370cf211fc01b800f000a04d42d7867902ba190408e8009000600bc040819900d2008c7258f1f21ca0d2c1a68a0d0f5a1ebc2988289128621540d89286805f003c0028135006e0474004802f068e209c011c5af0cf205740cc80691e3e008c39990e4805f0574320811d06ee000448c802e800b003c01b815d0c8204740d3800300121b9435f805f0bde19e40ae811d00a600140408377033201a42118f1f0f32215402a813b068e2eea02ac4470bde1c246b98d39207216a43c1807308a20fdc0b381632f01014e33c811d02ba43841a3837700a604ec413819900d22eec78f4037801e04740d3815d00121b9400186bf006e04d4327805500bf066c6f88a131432243c443801080ab003c01b800900aa057409a864f017601a47258a13123607fc017c11d02ba000c38483771abe08340174037801e002401b8055800a115a01bc0bb00d200dc15a81be806f000c2f783c7087e05743848d7307ba107400a8165060e3dfc0ff85e3019209e2007c00f00121f2c02a805f0cf2024407f810b01aa201401b863d13fa28141a180db01a625cc4d092871c9e45bc0ad8d0900f5024633c86e50c8220140598e0f13fa3a4451884e31641017e02a800f03ae000c0048055001e05ac38486e50f9602446b983f100be1f14494405f8cf2017c7c940918c8220141a189fd0032334c3198df101b22c8a02fc7090bde0f1c6b9882707ba112400a8ad105421f1479d405580aa097402a800f03fe583a02ac00f00aa024407f87cb04c2017a048c80513fa07fc66996010122193c052405584c2003c3e5805501fe017e0ff805e80ab0024007805503fe20144fe8cd30122) (q (ReplayFast.packedGroup 6 0x334c013805f2ade2bdc5b28081174a48cc3c5934d0186210a040c80313f6009c02f8fff13fa334c9218bd5124a1f2ca558683069e117c5e89339244a00c40a3898c80bf001402f802680ff162c035cc390001017e0258803140a3464006d56f1006459c4fe8cd324863ffc66e85f51a1223e400689fb17aa27f44928cd31e9e06bc1a7845f216a0fbc91280b4804f0014013880300022cfcb048d4716860a6c0d54027800a200c0138003166e28144d08a0317fa27f46698c8d146a2cfc23a821f1e1238341a182d700be2d0c98389b7030e060c2e68f5d0d521fdc2d181c080bf000c0008b3f19ba11d43e5829b16063d8403e80b70bad009e0138004808b0234abd402780022cfc4018cdd00962ba45018ce908ea2cd40138c8110a621545a187b30d0a0a6c2eb8b0312060124125921a804f012c574880314063ccc4fe8cd3146a2cfc23a80271686168c6a383b7008a41a434280490a02016a025c001078a183c6cc40458f3e503a013c001167e200c66e8a051a32280c67484750f960a6c5818049001609241258ab2802332044018f0b13fa281c0078cd3110e501c93192f70aaa2a82007c44f28390016002800f0172017403380930d560d3c40189fd13f617ac4ba400f800a585c00280270f9220144fe8cd30ede280c5fe835500bd001e0018b810d0e293432088051a26134a002c0070096011498d800517322d4459e8a4d001d001602580452636001c008800514a201fc5a9400580960114008880313fa280c6918cd317fa36540024011a6362cfc51a8b330022200cadf848f13fa280ca0e8bfd26ca1882025c5e7009501160018475000e20144fe89fb140a32346698bd5134201145cc8b3d149a555c5b994f122ce402432e8cdd069e42d47a787a9106a065c45d8128808b201450289a113f62f544fe8cd3000e01ac59f8b750ede193c9219009033e45bc1a7804480d720145018bfd13fa334c69180070d560d540ec805f00d5003e5b98c8110063c2c4fe8a07283a195c007407f96ea10044018f0b13fa281ca0e865719a6221c3b78ea31cc60b64617848480d7000c4018a051342280c5fe89fd19a632344698b3f166e087c59e87cb1dce392c66e8e0d1dde01f41a185d6800f179c025800700d6200c4fe8d231b2a27ec5ea8a0317fa01fc5cc868f161d01fe669876f00fe52ac0cf92431ffe0d3c99c8683155101fe669800480d7000440189fd1a46365450289a11a32280c5fe88d3167e2c0c59e87cb016e48bc0cf900919ba2a142eb865512d638341fc84150306061c599884b15d20efc14b404b82f202e402e806704361aac1a780b7100627f44fd892517aa32e44298d0d24c63ffc85a8f4f010a170c17e86e711fe232c7b4803b25024fda003c261000e004420084752636200c78589fd140e50746918cd3110e3654a038485090e4bdc2aa85211125001e013800721c200041e18803004327f45018bfd0176348c6ca8e9900420c12022d339131900a600080f328e610fc222839a804f2cfc51a8b3d0d56200c4fe8a031a26348c6698bfd03b2310c8048a850caa0f640c780ba804b000c320849c804300046698d232ab22e8c0ec805e8023234c59f8a35167a1f2c083400796a628e45a88b33100227f45018cd317fa00163b7805e80070d64000c007000a00940c98001033604740d3815d00421b941168003068e298c48b86bf121e246c008893919a62f346f8923120b234349b7875f03122aa2012c0070002009458e8005165a009c580832910064164503888713fa334c07f8a312cce50747b2848b00d6016a013c02500025bd40108025000a000403f870d165a2c744019059140e221c4fe8cd301fe28c4b338853283a3d943cc97a708ee3ceca0c81a500b50096010802700020aec00280cb004a200c4fd8bd5021611542cd8853181e09043cc817328d6209c0c840278052000415d80250d7e0084372880313fa281c6958887004e004201ad059009d00a600082bb000a200c4fe8b5719a627ec5ea8a39012100860028001054a00840008005055e0302010c00500020aec014880313fa280c6898cd31e660c9c9f2820900421a142d188c7010100a600080052e3100860008005047900060038001004207b40148005032605342d1815d006a37f441381a0806b19040ff40298002001408d4021800204740028003005200d40ae879907e651ac413824106ee008485a4029800200140c981030f3e0a14000815d000a064c081814d0246209c0cc40178ec20c9441982d32075002e035888480030114003800b0002001406580ff02f211d400b809304a620144fd8a0517aa35f44d0934d10a21e640c08d81231244fc0ce811f021239f404485b90e1a03dc0324017800a000407f8347008a001c00580cb0dca11d42f3801701da0b7450189fb1e6636845ea934d282640242f685d712a6240c0c082b31a16322403280290f3251ac1208e1b071e04941db8d40802f179c0028045000e000406580ff0dca11d408f818110020acc5018a051b4226849a69413201217b444789531912012c00b86791d763604321819c802f27ec804934d282617d45ea8a031e6627f4695811f08ea029c06a8333079a4d340bc880f0c9a085c00b40a78c1e02ac099404399be2902000c0070002010c5808005165a200c50289a114063ccc4fe8cd31462) (ReplayFast.packedGroup 6 0x8bca069429226102260b495730a7e0c1c2c785ff039a5e3a01cc0010e1a14da00cc475003200e4402808101123b6c10f8247159602ec1324089803200e44028a051a3227f466980070d7e0224ab780912c320114ab695851ffe490c3418bd10062171cbb14091803200e44028475010202ea044c475003200e44028081023e02ecab68d3f011102064fe8c8d014630f406c404d8002178c2ef86d7184101163af8755175500e601c880308ea020408f831e8073000400c8007000a0e2440189fb14063ccc4fe8cd30b8211d407d8edb106618ec1fc818b0072011436986d50bc6097c07a87792c321a14329869b0d06013420482cf168621b459a404d8006281468c956f0099011600080030072006400380050712200c4fd80fb1db627f4669883303160fe431d8a051a32170423a8045045e503436f825f01ea159cab78f4d02f60384b0c4045800202442b384eb0db20112048c0010712178c107801f011900e600080030032001c0028389100627ec07d8edb13fa334c419818b07f218ec5028d190b8211d405d8039012208bcbe3940d04be13b407a956f2c3201cc070c6850ca61a6c34182c3009b148c26b89b7115e175c5e887af0099024600080910bc6038410740fb80021d1405d803901f608bcbe38c212c3219fc12680ab2ad903ee000874501221b8411b96190cfe093407080e70bc50386000808d0e8210f4568403980020e2436e86db01c2256c11b822f09da02340b4843f1d1255cc2ef80ff0281006600287cb08ea1b944028019022620144fe8cd3007203ec4184039822600140038709100a27ec5ea89fd124a323407884750e8a1b6c06284cd03f2024c3ab8755023a383401c845f1e9e2f44789840b1a1a1ebc0db8aa88073000c59b803916710476078811d043d044e0028113000d03ee003800513f62f5410f90b5117a2f42062c0010e121b6cac0912b023635cc797801f018a433c10080fb085e0c1a08ed087105e117c5e8834f2a71046e00087090a6d044e08380f105e9041e00085ef08661c2405a807301ea50341c4843f0bc60de42ef84eb078a05a40a0957301ff17f479740f18e1202d42ad8143066901360018b6715f211045894007800e09c4078804d100627f45018cd31e6603fc7ce96a91c5253fa07fc00704e203c440189fd1a46334c23a80090b32013407f80d71e25026e1388b9b1756026c5b3410584e2348c66988331f3a04142008b4916a209ac5a54105967a1ab41cf40f1820a001c13888031db627f46918cd30b3220cc7ce8107000e09c440189fd19a620cc76d87cb01e1041e5998b3d2c223e4c7c686530f5e2582050c0010e220f0c30780f3022602842c7846c820b1f2c0038271100e27f46918cd308ea224400480ff800e09c476d80f18812001c138880313fa348c2cc89fb17aa062c00286e501be03c4aab90090f5a1ebc329974e81e3102440189fd1a46062c356943501833ffc08b400984e216641ec883303162d0459e86ad286a0022051ca410181021659a8b3714662cf2003c007224602ea003c08501e2200c4fd8bd501761c9c0518475000d030e63d8598800f200c4fe8d23000e030c9d780d8810b03c42f380848147001437280df1685021640189fb17aa27f466980bb0e4e001437280a30366037c7a78085024e235201ecb5d007a2dba07bc0010e220cfc2ac916c81d300043b987b70e220f746b98f3b1a7200540748e3e81e302ec3e5847510060014372801881bf0d3c10140c181822cda06dc3d92a660a0ca788247210e09a460940d99a260092061cda70eb25542060c8d516f102d6b858000816711f432297d4815f33547f340a79a7e2bc2045c00326ea191441882d70b5e2ccca0f8ea50b060184458896707ea0372026c80319aa54ca013cb431e162d5a008ca5902a22de2007d47d0001003600083c5055500260018b3d03b226da002c00d001202e40ef82b900020024006810b000a07d469a823b193d00260048027001e294459f8ba511aa200a007c04d0013009c006931b00122cfc5a9834f080229440078ba3100a3834448808b1a26192406f400f8f961c9c1738c5e8013003498d8027000a029c004800f00021afc69a88030022280c5168ce91af100260538d91000228d4053800d2636009c0028d3500122c0c59a89fb0532123c15b87f90ff60d441a984050f660c8c53640a78002003498d800516660d3c14c8b051a6a557a007c805089e27f4503800f19a6221ca038ced252a498c0d9916725ee1554ba8404d801a4c6c77280050d7e32045a18a590021009e00680272636001435f926310a602eca8b822700222d52013cb3f16a65674189400d801a034c000800d00ba02e4002829b00ca3184347400d809a00345108026809b009c870804c81270c6c5204091800213b427586d70089017e1c38000809b000400680050536009c5e887c90f5202ec02640318812135c0a78aa0801b00344018027140a346468985e708ea00c48fa8024806306cc042400d804e003405d858a801b017c40189fb17aa27f466980270f9600345288b752956490c7ff8f090d060d3c5e893390bae0c3c018400d804e200c5028d19001a009c2f3811f100602267ff808593f62f544fe845f0775017e401805f000a012c040ca051a32344c23a956f0049017e002804b100628144d08d1913fa)))) (q (q (ReplayFast.packedGroup 6 0x9c0e1803f002a157427b808b000200b400c811b002600141cc80270386015400a85690aba0cfc3888563023e02140728071293600f403740718002052c24f954680df1a5c1834015805a0cfc00c87110fde157c2b0804106c600141cc8085004e004c0e1803f00e20afc037811b002a020e0f380830117000402a8271000a0e6426584f904f637cc1ec94f109ea2002041c00101ca04440a540158e22005412b93470616111c9f684bf1ba62152016c0010032046c0138055000a0e6400981c3007e09c404287110866022c0c280770736020c11897bb0192034409f825707aa11cc6758447039e071c183802d0a75022e0008433067e1fbc2d480972a1a0b046c681e905da01ca01fc001067e1c440b8877301de07a433d814b277260aa009c001004e00640028399010a0cfc388808f007e1fbc3cc80131d09015610d825310a9004e04580010026139c10780550889004e00080f3022255cc02a8012811700042198e111d7d00fe00080f300620e6c2d481e92a1a19ea018c0010ac2157c10740278002001401f903f0032009c38480b5009603c4744878105ea0312013c005007e02241b88475011620044fe803119a6009a045c001000a0e64155903e81130eac032403f800a00fc026801902360e64042833f0e2201440b79483005e01ec09c80211ae600540448a5b1e69022609c828d0c0e10742889419005a0724857407b80f6000407b808f067e1c448b6804100ba005437e8f3509ce0bd421e84ca80f7000407b808f067e1c448b6805d0dfa182c17a841c80bb00040208d390fde02342b095450bc501063dc85a70fdd00fe00c803f0e22017408a8041017d017608f80050732021408d826100f6017410d80d503020aa44008cb910aa280c05d86730d0a36840b9860b17a2238427c888b1fed021600082551c1501ee000811b067e1c440b7807b000a0e640428e85002a34e4b6c93b904ae039481883790462124415f9346810b02142888d391b72182a042c00101ca55cc0a981c700263afc7f383f9142628344be89231f6a0e5a03dc7111ae500fe0508028807b006437287cb010a20044fe89fb191a334c049807b09c62dbc5ae8b73007a00fc3b7806c809f01941e080ec8033006498d804f00fb0914002404f8bce001404387cb008a01f40274087874e042a03ec0052caa0e64007404f800a098c1d38005075a2ccc51c8b5316a22004327885513fa27ec1a1868317aa07f2022c005008e595400dc01b000100660028019008a01361d680ec808b000400c805d0172001410d83ab00ca0a6c033811f02f2200466e8cb913fa27ec42a8bd504a619fc342802903fa0352010c3ad15dd006623a8005009e01143e58019009e01f435f8005207e20044fe8cd3140a268408f847506e23ffc92187c922ce337439883190732013405d8020809b0004079837b046e039c000804d06f210d402f407d800a01f481f404f8002006414d804f00fb01f4400404f800a013c1d68ae880fb1f2466e8a05134227f44928cd31a4611d408f8d9500b2490c8b38fff0e620c643a3834f1bb10166002960916722cd442a83831f61011640080319a260c7c01283c1145900864fe8c8d0126334c9218fff004219fcaf5803080431414428864f2ea5006623a8005008a40fc08f8801063e0114002903f100227f46468cd3001a010c00c924300421afc3e58fff0176016441880310eaa571a02cd0870c9e01645844031906200c441a4045800200643e580050536013c08f8045100227f46918d9502a200ec174404f900227f45018bfd075a3ffc669924315ee28a457a8cdd0e35009e05d8026808b000414d8021803200141cc8021100100ee000860f22da4f8c2b2946c804f09c492183d91066193c843865308123ffc52081168033000400184750f96001459f8a3506e20a6c1d68b3d15d21aac4008cdd016e27f4502831f02fa348c6468cd3134200a40049009166e087c1cf87270bae01f2003c001301e023c0434005800e0014065821b1972303c1084005800e001410d8cb8800b001c002801901e205cc02e821b069e009c40282db13f5009e1a781790236041c03280d5100627f44fd892517aa34345e8933926de42d47a785c30bea090c465881900761cd446c4019800e01740c0821b19720064033880313f634344298bd513fa24340bc8fff1a0202ec0b9828f180e1ebc26d84d10baa17d44b380cd055a027c33a4019800e200c4fd8bd513fa24943e5805d000a1b947ff821b069e2f4406f8f4f1a1a4ce439681dd0075001e0008005000e022406c880513fa334c02280a30c8a20c400c8745301e009c3af95950e4e4dd416b8c8d0b5e03e44b988d5009e022a022c08901c200040028007011203644028a07110e27f44928cd300321d14c0780bb2b2a0114ab6882f01fa4904ad0844f1cca121416c8487219a296416240b3816620c206cc08901b2038600c8df904dd03660008007000a1c2405a80190e8a603c048c16b28cd021e000980f1e3a2b3413a856700a201cc0a282eb010d022604480192245013e4018a07110e006446a8b331606416419481db0646013a044cdf9012202ec04480192d5220cc6e58f9c812302ec04480192ada200c4fe8cd32b2a20bc18b87e28113000400280070e1202d407885ef00e603d421f85e309d620144fe8cd30112) (ReplayFast.packedGroup 6 0x1dc039806b00a900cea078082805700ac03c40098006200c5028d192ade0274a0880088043008401394570031008e322937524ca00dc8c7402180461f2c00281ff100627f46698c8d001e1afc32285af26ea499407c82d70062507c8c7855300422a82011c027005a2b0c002800f0002000c4018a051a3255bc5038887134227f46698d132ca2008ca2d868300662bdcaff8b11174607849f88ef9060100ce0018803140a3464ab78a07110e26845018bfd13fa334c6898033281633740f0945b00e900ce57c8f6115c9008e0118b52800300fc38b80010c621e3c035807e8063000c4018a051a3255bc4fe8cd3191a00141f086450b5e4dd40a88edb231e42e42a98078805b000c4018a051a3255bc00284751a2600940ff402b8b5e0a2a007c02b004e05cc00180ed001e03540bc822b140a268400c80eb0cf2106c31e812a801f003c0158019000a3c7c172882702e5003e015801903ae0064016802b004e0a3c0b98003001e0194027802b00ce000c07681791e3e200c33c8cb9098a27f44fd8a051a4625cc4d096f904321ebc23385ed0fd20cc4109889911b100b600c802b0053009c11d8f1e8023010c01e809b003a004422280a70166176421e80310ad5008606384d6801f001402180030e22026c00e8089067e02340208677001e1622009c18b0105004604480a2801f3f4403740038032000c01081d680130c8c01a4003803200240108003001e1d140459655100627f44b98cd3191a00b400c86411c1a0b5c9bd80130b5e30f498387490051003e00c8679005a1904010800f023e00447a0965c805b008401696550032200c4fe8cd31fce0084007802d2caa200c50289a1003232e478f88790f9a4a22016c003001e001401d809f016e00b2014c11f1d4a061c030852312ce22bc1fa804480070014010818d00060084b2a80290032190400283e1100a02c40198e0d13fa16bc16b8c8d0b9a172c07c8cb9030e154c22a80828067003c010971a800700a4001800f000a02bc1fc93431496091c3a48827210d00a60018021001e025c02d803322765954086843f0c763b6c3a28090800700a400785e70042099c61f864f10020d0c4fe89fb140a281c6468bd51342221c8b7811f074e1154429800305bd00a60078005005202de413821c8003364c00040b3817a0002019c0330001000e001829e815f5fc400040a78c460002051c1c50001028600184d2813f0564000409b840a000204bcacd0001018e031800081275034000409192b60002047d12b0001023604780008117603c000408988520002043c42b0001020e00189b6810355f4000407fa7ea000203ec433000101e600188ce80ef488400040719fb60002037cd8d000101ae07a800080b703cc000405986fa000202ac3790001011600180dc80871084000403f846a000201ec3c3000100ee1e48000805b000416683f9268500a600080f30042006c89d96550c763b6a007c029000200b401d87092e160064002800f004202443a287812e120e64058403b80020064002802d00421f2c00980330319004e010811f0c82004c9bd400f80020f24007402d805200ae00c880113fa334c0028641035900a601081d70031004e2d780128043000401080052afa03541e2842106f203240758018804f209c002402180020014abe880113fa344c64684750032009461e8a40803307fc00240139e4e00ac0a84009815e2002002c005001259540008005073200640ac8801000a0024043801304e60f2c3ac802113fa334c08280b301750086004807d0012011200cc00500124c6c00983a71dc9002600c8009002600141b88021011220044fe8f13191a334c02180d680430eac58a40198012001481f8009000a0224002800900260064025880113fa280c6698da106e23ffcb3492430f1648cc02d8c791479006600480050112004c0048005003220044fe8cd31a460dc49218fff2cd2030c3c5923300b50066000800507320aaa004c0190072098423a80050042015440089fd1a46334c01380130012547a010c26108ea0014010804d134e20044fe8d2319a60024013c0bb075a0c7a004c0131d7a0874004859924861dbc7ff8117013500860098261023e00ec400828314063684010821b01aa060415480cb05663ffc686878b0546149a010c013007620044fe890d19a611d404080bb01b5006600995490cf2008400980050032009c4008a031e66098423a806b00fe0ef45a14027875a0af200cc013003254643e4845f00b10066000801300322b34400847501a60204010c0bb0b160a0200cc5e70026047c469845f1002215465c89fd13f61a0c34280291a46334c5ea82671b2a096c42981fd129d004e0028013263600640b5824500020014b2a80470732056462380010e2234e479d80e5004206e4aa340218e2200843f987eb067603a403b402183ee16a2009c013000a0dc401383ab14f5004e00c811b000a0e64042802700aa004c0a080150042193c01683d910621d140b8402d800a284c6948395075a029a00ac001023601e400a87991e3e00742228622803b45b400040158002023c00e916c8027009c00c811b00aa0cfc00283990026070c01f80150f323a1442984471d7e0fe46f983ea802b006408d8013000a0e6401381c3007e0214016801509ee1574041802d0032046c00980050732)) (q (ReplayFast.packedGroup 5 0x66a006c001000a001c006811908ea003c09d801700020014003800d0232003c09d8109056a11d400583e101c6002411c882703320a1c00881bb07520534024820b002a284c50b8f731d3634a47d789a1154e086409785f710fe238484b818909ad00560008005000e038c418829d0caa020c16982cf06c100460468010801f001c00280010016038c413819900d20a1c0ff86791fce3c7c5098a0d0f5a1ebc7b98943201221542f6833111b6226400781bb04264a5a007c0050002001c004800b03fe209c0cc80691e3e1eb43d78679201217b41438fe71426215450689430662236c44c81f30f321c4400e833f011a0172005c00100160ddc87082290002001400385e7001a04640dd83a906ee117c0bf80e30b82003c05d8199050e0534105801514263dcc48d88db154e220c13684b702020a9a00ac0050ede490c00380c0801700140008377001a046400a819b008e0e9400591d8802b0024388803d010a0144017948300f6050400a400d800200340cd8f1b03fe0004006819b06ee393c00280010032003404a819b06ee113c11c940710aa283415a860f01550066000800d0036120a006c00101020ddc11480810019003e000800b817601a2004c0090cf2002c413800e802f470c6948024802705340008005000e038c73f897d0049003e00080ce80170004149400983fe00041bb845f020602ec26040078002069a002c00102b9000e035805e8003001c0008003009a03540bc8005104e05cc20d80188003001c00780090016000415780cb181e009c0b9400b800e000c026800f001206042e080ed02f21afc002807100ca012400980cb1016280c5028f331b423464a09800b004e05cc1728e610e96440c2eb89451da5004e00280710086000c38485ef104e02d4039803500d6057c02c86d902821782004c00700520062003c007001e00240018046801300140018071207d001e0138019000e004c0018803140a3464ab78009002d004e003802d0032009c0018803140a3464007956f13fa334c64686bf0f96004c04e802b00462dda009c0311695001e0168019004e000c4018a051a32003c010956f0002001c0098009813a000c4018a051a3255bc4fe8cd3001200ac5d540139006280c67489fd19a6000c00283e116aa2bac5828b4900262d5a015c0c700da0c3c6c54017805605b44018a031e6627f4669800507c2005c8098f070f3a062c019402b80622de200bc80313fa334c001800507c22eac57c8b7702da4dd40159264802705b48098f07002e004a01ac0430e1202d42f7807300d6024c01c8f2f003e0c440318167010d000600180050e1200042f780b5037a) (q (ReplayFast.packedGroup 4 0x422b80051596001c0008198800f209c000812c800b000c00081928007000400283b1000200240058709000a05ac001819b001a0fc46b990cf207260143f9892904fe015a002c001000e001400181350c9e11d4004800b0e121f2c007813b056a16b47f780a1130e266c4be89f726c6417473680991db209f2007c001000a000c09a864f0012002c384800f0b5e0bcc33c801124ea392c05286330192284c0a9899b12fa1a8c8c781d3099a18648e6878f05ea10940d14011800200240058709016a01a42ad8335104e050a007c001000a0024005811b0e12179c00181350376007c0ff80bb06ee0664034845f1c96214c50987990f5a1ebc48d90392012023c12085ed015a42d479488b70752043a005c001001e066c78d800a801f11d40008003026a004c005400d800202a2005c0050002000c13b80e3026a0f7c05d819880070004001819b1e3600040028003045a066c004800b0e120b44006806903fe0ddc0bf82db141a501a006c0090016209c0784003800200240058709000617bc03e8093016a01cc08d81bb020e003408c800f027605040d485df19ee0ddc0ca8447104e1622007c00900161c2400185ef00fa024c083811b016a01cc6b9801f1e5e433c15082010eda00d417a400d80020204025805280170004005800d0902) (ReplayFast.packedGroup 0 0x6001c00083f31e3e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473861 : (runProg 6 (evenMask 217) (s2473861,get4 s2473861 0) p2473861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h48 h52 h58 h59 h61 h63 h64 h91 h100 h112 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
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
  have good : Claims4 f s2473861 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z3861,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 Z295 7),Z3333,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z979,(R Z3955 u100 100),Z979,Z979⟩,Z1601,(R u48 Z2389 48)⟩,⟨⟨(R u27 Z477 27),Z3525,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1129 7),Z4032,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1752,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3713,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1327 27),Z4125,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u71 Z1988 71),Z2791⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3137 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3897,Z868,Z868⟩,Z1508,Z2278⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3385,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z3973,Z1002,Z1002⟩,Z1631,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z528,Z3579,Z528,Z528⟩,⟨Z1172,Z4052,Z1172,Z1172⟩,(R Z1821 u44 44),(R Z2697 u100 100)⟩,⟨⟨(R u70 Z679 70),Z3762,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1379 27),Z4151,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u48 Z2025 48),Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 Z3188 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3917,Z898,Z898⟩,Z1531,(R u48 Z2332 48)⟩,⟨⟨(R u65 Z396 65),Z3437,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z3993,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1658 1),Z2547⟩,⟨⟨Z566,Z3619,Z566,Z566⟩,⟨Z1210,Z4085,Z1210,Z1210⟩,(R Z1902 u69 69),(R u125 Z2735 125)⟩,⟨⟨(R u71 Z720 71),Z3792,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,Z2117,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3305,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3935,Z951,Z951⟩,(R u63 Z1549 63),Z2363⟩,⟨⟨Z446,Z3491,Z446,Z446⟩,⟨(R u70 Z1095 70),Z4011,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z607,Z3660,Z607,Z607⟩,⟨Z1280,(R Z4104 u100 100),Z1280,Z1280⟩,(R u70 Z1946 70),Z2768⟩,⟨⟨(R u48 Z758 48),Z3827,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1428,(R (R Z2167 u105 105) u122 122),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z302 71),Z3341,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z984,Z3959,Z984,Z984⟩,(R Z1611 u64 64),(R u63 Z2396 63)⟩,⟨⟨(R u27 Z484 27),Z3550,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1144 71),Z4037,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1768,Z2674⟩,⟨⟨(R u6 Z651 6),Z3719,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1336 27),Z4129,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u71 Z1997 71),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3150 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3903,Z875,Z875⟩,Z1512,(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3410,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1013,Z3979,Z1013,Z1013⟩,Z1636,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z538,Z3595,Z538,Z538⟩,⟨Z1181,Z4057,Z1181,Z1181⟩,Z1852,Z2701⟩,⟨⟨(R u7 Z691 7),Z3773,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1383 27),Z4156,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R (R Z2059 u100 100) u112 112),(R u63 Z2817 63)⟩⟩,⟨⟨⟨Z161,Z3200,Z161,Z161⟩,⟨Z905,Z3921,Z905,Z905⟩,(R u27 Z1535 27),Z2337⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R u6 Z1065 6),Z3997,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1679 65),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z575,Z3635,Z575,Z575⟩,⟨(R u57 Z1223 57),(R Z4090 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1915 6),Z2755⟩,⟨⟨(R u71 Z727 71),Z3806,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1415,Z2135,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3314 u112 112) u127 127),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z957,Z3941,Z957,Z957⟩,Z1562,(R Z2376 u112 112)⟩,⟨⟨Z453,Z3501,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4018,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2613⟩,⟨⟨Z613,Z3675,Z613,Z613⟩,⟨(R Z1293 u58 58),(R Z4109 u100 100),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1951 70),Z2777⟩,⟨⟨Z777,Z3831,Z777,Z777⟩,(R Z1451 u61 61),Z2181,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3097,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3875,Z847,Z847⟩,Z1494,Z2259⟩,⟨⟨(R u71 Z310 71),Z3372,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,Z3965,Z990,Z990⟩,Z1617,Z2419⟩,⟨⟨Z501,Z3568,Z501,Z501⟩,⟨(R u71 Z1152 71),Z4042,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,Z2680⟩,⟨⟨(R u70 Z664 70),Z3733,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4135,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u71 Z2003 71),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3907,Z882,Z882⟩,Z1517,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z373 1),Z3417,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1027 u5 5),Z3983,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,(R u57 Z2497 57)⟩,⟨⟨(R Z552 u44 44),Z3602,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1189,Z4061,Z1189,Z1189⟩,Z1869,Z2707⟩,⟨⟨(R u7 Z700 7),Z3780,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1387,Z4162,Z1387,Z1387⟩,(R u57 Z2072 57),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u27 Z916 27),Z3927,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u27 Z1539 27),(R u48 Z2342 48)⟩,⟨⟨Z428,Z3469,Z428,Z428⟩,⟨(R u6 Z1073 6),Z4003,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z579,Z3644,Z579,Z579⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4095,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1923 6),Z2759⟩,⟨⟨Z735,Z3816,Z735,Z735⟩,Z1419,(R Z2142 u58 58),Z2869⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3319,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z965,Z3945,Z965,Z965⟩,(R (R Z1585 u91 91) u127 127),(R Z2381 u112 112)⟩,⟨⟨Z460,Z3512,Z460,Z460⟩,⟨(R u7 Z1113 7),Z4022,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1742 u100 100),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3697,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z4114,Z1307,Z1307⟩,(R u7 Z1967 7),Z2782⟩,⟨⟨(R Z791 u112 112),Z3837,(R Z791 u112 112),(R Z791 u112 112)⟩,(R u125 Z1458 125),(R (R Z2191 u44 44) u59 59),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3101 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3879,Z858,Z858⟩,Z1500,(R Z2273 u100 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3378,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z3969,Z998,Z998⟩,Z1622,(R u48 Z2437 48)⟩,⟨⟨(R Z521 u91 91),Z3574,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1158,Z4046,Z1158,Z1158⟩,Z1800,Z2688⟩,⟨⟨(R u70 Z673 70),Z3758,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,Z4147,Z1375,Z1375⟩,Z2017,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3913,Z892,Z892⟩,Z1522,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z383 1),Z3432,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z3989,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),(R u57 Z2505 57)⟩,⟨⟨Z556,Z3615,Z556,Z556⟩,⟨Z1200,Z4080,Z1200,Z1200⟩,Z1883,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3786,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1391,(R u57 Z2080 57),Z2838⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z3931,Z937,Z937⟩,(R u63 Z1544 63),Z2348⟩,⟨⟨Z437,Z3481,Z437,Z437⟩,⟨(R u70 Z1086 70),Z4007,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,Z2586⟩,⟨⟨Z599,Z3653,Z599,Z599⟩,⟨Z1269,Z4099,Z1269,Z1269⟩,(R u70 Z1935 70),Z2764⟩,⟨⟨(R u48 Z749 48),Z3823,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1423 u91 91),Z2158,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3326,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z975 u52 52),Z3951,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1590,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z469,Z3519,Z469,Z469⟩,⟨(R u7 Z1122 7),Z4027,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,Z2627⟩,⟨⟨(R u6 Z635 6),Z3707,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4119,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1974 7),Z2786⟩,⟨⟨(R u1 Z800 1),Z3854,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1481,(R Z2196 u59 59),(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3862,Z814,Z814⟩,Z1486,(R Z2218 u105 105)⟩,⟨⟨(R u7 Z296 7),Z3335,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z980,(R Z3956 u100 100),Z980,Z980⟩,Z1608,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z478,Z3545,Z478,Z478⟩,⟨(R u7 Z1130 7),Z4034,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1754,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z647 6),Z3715,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1328 27),Z4126,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u71 Z1991 71),Z2792⟩⟩,⟨⟨⟨Z35,(R u125 (R u121 Z3138 121) 125),Z35,Z35⟩,⟨Z870,Z3900,Z870,Z870⟩,Z1509,Z2280⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3386,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z3974,Z1003,Z1003⟩,Z1633,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z529,Z3589,Z529,Z529⟩,⟨Z1174,Z4053,Z1174,Z1174⟩,(R (R Z1823 u44 44) u52 52),(R Z2698 u100 100)⟩,⟨⟨Z682,Z3763,Z682,Z682⟩,⟨(R u27 Z1380 27),Z4153,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u48 Z2028 48),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 Z3193 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z900 27),Z3918,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1532,(R u48 Z2333 48)⟩,⟨⟨(R u65 Z399 65),Z3439,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z3994,Z1057,Z1057⟩,(R u1 Z1659 1),Z2548⟩,⟨⟨Z569,Z3620,Z569,Z569⟩,⟨Z1212,Z4086,Z1212,Z1212⟩,Z1905,(R Z2749 u113 113)⟩,⟨⟨(R u71 Z721 71),Z3801,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1412,Z2122,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3308,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3936,Z952,Z952⟩,(R u63 Z1550 63),Z2365⟩,⟨⟨Z448,Z3495,Z448,Z448⟩,⟨(R u70 Z1097 70),Z4012,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,(R Z2593 u122 122)⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,⟨Z1286,(R Z4106 u100 100),Z1286,Z1286⟩,(R u70 Z1947 70),Z2770⟩,⟨⟨Z760,Z3828,Z760,Z760⟩,Z1430,(R (R Z2168 u105 105) u122 122),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3868,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1491,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z303 71),Z3351,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z985,Z3960,Z985,Z985⟩,(R Z1612 u64 64),(R u63 Z2398 63)⟩,⟨⟨(R u27 Z490 27),Z3563,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1146 71),Z4038,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1769,Z2675⟩,⟨⟨(R u6 Z653 6),Z3721,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1339 27),Z4130,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1999 71),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R u125 Z3155 125) u127 127),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3904,Z876,Z876⟩,Z1513,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3412,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,Z3980,Z1019,Z1019⟩,Z1637,(R u57 Z2490 57)⟩,⟨⟨Z539,Z3596,Z539,Z539⟩,⟨Z1184,Z4058,Z1184,Z1184⟩,Z1857,Z2703⟩,⟨⟨(R u7 Z694 7),Z3775,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1384 27),Z4158,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R (R Z2062 u100 100) u112 112),Z2819⟩⟩,⟨⟨⟨Z162,Z3204,Z162,Z162⟩,⟨(R u27 Z907 27),Z3922,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1536,Z2339⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,⟨(R u6 Z1067 6),Z3998,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z576,Z3639,Z576,Z576⟩,⟨(R u57 Z1225 57),Z4091,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),Z2756⟩,⟨⟨(R u71 Z729 71),Z3809,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,(R (R Z2138 u44 44) u58 58),Z2859⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3315 u112 112) u127 127),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z959,Z3942,Z959,Z959⟩,Z1563,(R Z2377 u112 112)⟩,⟨⟨Z454,Z3508,Z454,Z454⟩,⟨(R u70 Z1103 70),Z4019,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,⟨(R Z1294 u58 58),(R Z4110 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1952,Z2779⟩,⟨⟨(R Z787 u112 112),Z3832,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1452 u61 61),Z2183,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3876,Z849,Z849⟩,Z1496,Z2265⟩,⟨⟨(R u71 Z311 71),Z3373,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z991,Z3966,Z991,Z991⟩,Z1618,Z2421⟩,⟨⟨Z504,Z3569,Z504,Z504⟩,⟨(R u71 Z1153 71),Z4043,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,Z2682⟩,⟨⟨(R u70 Z667 70),Z3735,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4136,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u71 Z2004 71),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3908,Z884,Z884⟩,Z1518,(R u125 Z2305 125)⟩,⟨⟨(R u1 Z376 1),Z3422,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1028 u5 5),Z3984,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1644 1),(R u57 Z2499 57)⟩,⟨⟨(R Z553 u44 44),Z3603,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1194,Z4077,Z1194,Z1194⟩,(R Z1874 u5 5),Z2712⟩,⟨⟨(R u7 Z701 7),Z3782,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1388,Z4163,Z1388,Z1388⟩,(R u57 Z2074 57),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z921,Z3928,Z921,Z921⟩,(R u27 Z1540 27),(R u48 Z2343 48)⟩,⟨⟨Z431,Z3470,Z431,Z431⟩,⟨(R u6 Z1074 6),Z4004,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,Z2579⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4096,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1924 6),Z2760⟩,⟨⟨Z739,Z3817,Z739,Z739⟩,Z1420,(R (R Z2143 u44 44) u58 58),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3320,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z972,Z3946,Z972,Z972⟩,(R (R Z1586 u91 91) u127 127),Z2382⟩,⟨⟨Z463,Z3514,Z463,Z463⟩,⟨(R u7 Z1116 7),Z4023,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1743 u100 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3701,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1309,Z4116,Z1309,Z1309⟩,(R u7 Z1968 7),Z2783⟩,⟨⟨Z792,Z3839,Z792,Z792⟩,(R u125 Z1469 125),(R (R Z2193 u44 44) u59 59),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3102 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3881,Z860,Z860⟩,Z1502,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨Z315,Z3380,Z315,Z315⟩,⟨Z999,Z3970,Z999,Z999⟩,Z1624,(R u48 Z2439 48)⟩,⟨⟨(R Z525 u91 91),Z3575,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1163,Z4049,Z1163,Z1163⟩,Z1803,Z2691⟩,⟨⟨(R u70 Z674 70),Z3759,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1376 27),Z4148,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u48 Z2019 48),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3914,Z894,Z894⟩,Z1523,Z2329⟩,⟨⟨(R u1 Z385 1),Z3433,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z3990,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),(R u57 Z2506 57)⟩,⟨⟨Z562,Z3616,Z562,Z562⟩,⟨Z1202,Z4081,Z1202,Z1202⟩,Z1889,(R Z2725 u61 61)⟩,⟨⟨Z709,Z3787,Z709,Z709⟩,Z1392,(R u57 Z2081 57),Z2839⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z945 u91 91),Z3932,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u27 Z1545 27),Z2360⟩,⟨⟨Z440,Z3483,Z440,Z440⟩,⟨(R u70 Z1089 70),Z4008,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3654,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,Z4100,Z1274,Z1274⟩,(R u70 Z1938 70),Z2765⟩,⟨⟨Z751,Z3824,Z751,Z751⟩,(R Z1424 u91 91),Z2161,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3327,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z976 u52 52),Z3952,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1592,(R u48 Z2386 48)⟩,⟨⟨Z472,Z3521,Z472,Z472⟩,⟨(R u7 Z1124 7),Z4028,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1748,Z2630⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4120,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1976 7),Z2787⟩,⟨⟨(R u1 Z802 1),Z3858,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1482,Z2201,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z821 65),Z3863,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3337,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,Z3957,Z981,Z981⟩,(R Z1609 u64 64),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨(R u27 Z480 27),Z3546,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1139 71),Z4035,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3716,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1333 27),Z4127,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z1993 71),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 (R u121 Z3148 121) 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z871,Z3901,Z871,Z871⟩,Z1510,Z2283⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3388,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3975,Z1004,Z1004⟩,Z1634,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z532,Z3591,Z532,Z532⟩,⟨Z1176,Z4054,Z1176,Z1176⟩,(R (R Z1824 u44 44) u52 52),(R Z2699 u100 100)⟩,⟨⟨Z686,Z3764,Z686,Z686⟩,⟨(R u27 Z1381 27),Z4154,(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2034,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3198,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3919,Z902,Z902⟩,Z1533,Z2335⟩,⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z3995,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2551⟩,⟨⟨Z571,Z3632,Z571,Z571⟩,⟨Z1213,Z4087,Z1213,Z1213⟩,(R u6 Z1909 6),Z2753⟩,⟨⟨(R u71 Z723 71),Z3803,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1413,Z2124,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3311 u112 112) u127 127),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z953,Z3939,Z953,Z953⟩,(R u63 (R u27 Z1552 27) 63),Z2372⟩,⟨⟨Z450,Z3498,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4015,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1718,Z2594⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,⟨(R Z1291 u58 58),(R Z4107 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1949 70),Z2771⟩,⟨⟨Z768,Z3829,Z768,Z768⟩,Z1431,(R Z2169 u122 122),Z2899⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3095,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3873,Z845,Z845⟩,Z1492,Z2252⟩,⟨⟨(R u71 Z308 71),Z3352,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z3961,Z986,Z986⟩,(R Z1613 u64 64),(R u63 Z2399 63)⟩,⟨⟨(R u27 Z493 27),Z3564,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1148 71),Z4039,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1772,Z2677⟩,⟨⟨Z656,Z3722,Z656,Z656⟩,⟨(R u27 Z1343 27),Z4133,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u71 Z2000 71),Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3158,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3905,Z878,Z878⟩,Z1514,(R Z2300 u61 61)⟩,⟨⟨Z368,Z3413,Z368,Z368⟩,⟨Z1022,Z3981,Z1022,Z1022⟩,Z1638,(R u57 Z2493 57)⟩,⟨⟨(R Z550 u44 44),Z3598,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1186,Z4059,Z1186,Z1186⟩,Z1860,Z2704⟩,⟨⟨(R u7 Z695 7),Z3776,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1385 27),Z4159,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u57 Z2067 57),(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z163,(R Z3210 u122 122),Z163,Z163⟩,⟨Z911,Z3925,Z911,Z911⟩,Z1537,(R u48 Z2340 48)⟩,⟨⟨Z425,Z3452,Z425,Z425⟩,⟨(R u6 Z1069 6),Z4001,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z577,Z3641,Z577,Z577⟩,⟨(R u57 Z1226 57),Z4092,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),Z2757⟩,⟨⟨(R u71 Z730 71),Z3810,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1417,(R (R Z2140 u44 44) u58 58),Z2862⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3317,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z962,Z3943,Z962,Z962⟩,(R (R Z1582 u91 91) u127 127),(R Z2378 u112 112)⟩,⟨⟨Z457,Z3509,Z457,Z457⟩,⟨Z1105,(R Z4020 u100 100),Z1105,Z1105⟩,Z1736,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,⟨(R Z1295 u58 58),(R Z4111 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1958,Z2780⟩,⟨⟨(R Z789 u112 112),Z3833,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1453 u61 61),Z2185,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3099 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3877,Z854,Z854⟩,Z1497,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u71 Z312 71),Z3375,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3967,Z992,Z992⟩,Z1619,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z507,Z3570,Z507,Z507⟩,⟨(R u71 Z1155 71),Z4044,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1794 u100 100),Z2684⟩,⟨⟨(R u70 Z668 70),Z3737,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4137,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2011,Z2804⟩⟩,⟨⟨⟨Z88,(R (R (R Z3181 u58 58) u61 61) u64 64),Z88,Z88⟩,⟨Z886,Z3911,Z886,Z886⟩,Z1519,(R u125 Z2312 125)⟩,⟨⟨(R u1 Z377 1),Z3424,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z3987,Z1035,Z1035⟩,(R u1 Z1647 1),(R u57 Z2502 57)⟩,⟨⟨Z554,Z3613,Z554,Z554⟩,⟨Z1196,(R Z4078 u100 100),Z1196,Z1196⟩,(R Z1875 u5 5),Z2713⟩,⟨⟨(R u7 Z703 7),Z3783,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1389,Z4165,Z1389,Z1389⟩,(R u57 Z2076 57),Z2829⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z928,Z3929,Z928,Z928⟩,(R u63 (R u27 Z1541 27) 63),(R u48 Z2345 48)⟩,⟨⟨Z433,Z3472,Z433,Z433⟩,⟨(R u6 Z1076 6),Z4005,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,Z2580⟩,⟨⟨Z590,Z3651,Z590,Z590⟩,⟨(R u57 Z1234 57),Z4097,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1925 6),Z2761⟩,⟨⟨Z745,Z3818,Z745,Z745⟩,Z1421,Z2154,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3321,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z973 u52 52),Z3947,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1587,(R u48 Z2383 48)⟩,⟨⟨Z466,Z3515,Z466,Z466⟩,⟨(R u7 Z1118 7),Z4025,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,(R Z2620 u59 59)⟩,⟨⟨(R Z630 u69 69),Z3703,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1312,Z4117,Z1312,Z1312⟩,(R u7 Z1971 7),Z2784⟩,⟨⟨(R u1 Z795 1),Z3840,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u125 Z1470 125),(R (R Z2194 u44 44) u59 59),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3104 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3895,Z863,Z863⟩,Z1505,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3382,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3971,Z1000,Z1000⟩,Z1628,(R u48 Z2444 48)⟩,⟨⟨(R Z526 u91 91),Z3577,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1168,Z4050,Z1168,Z1168⟩,Z1806,(R Z2694 u100 100)⟩,⟨⟨(R u70 Z676 70),Z3760,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1377 27),Z4149,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u48 Z2022 48),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 Z3186 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,(R Z3915 u100 100),Z895,Z895⟩,Z1525,(R u48 Z2330 48)⟩,⟨⟨(R u1 Z386 1),Z3434,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1054 u69 69),(R Z3991 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1655 1),Z2511⟩,⟨⟨Z563,Z3617,Z563,Z563⟩,⟨Z1204,Z4083,Z1204,Z1204⟩,(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3789,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,(R u57 Z2083 57),Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3301,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z949 u91 91),Z3933,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u27 Z1546 27),Z2361⟩,⟨⟨Z442,Z3488,Z442,Z442⟩,⟨(R u70 Z1091 70),Z4009,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3656,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1275,(R Z4102 u100 100),Z1275,Z1275⟩,(R u70 Z1941 70),Z2766⟩,⟨⟨(R u48 Z752 48),Z3825,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1425 u91 91),(R (R Z2164 u105 105) u122 122),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3328,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z977 u52 52),Z3953,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1593,(R u48 Z2387 48)⟩,⟨⟨Z473,Z3522,Z473,Z473⟩,⟨(R u7 Z1126 7),Z4029,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1749,Z2639⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4121,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1977 7),Z2788⟩,⟨⟨(R u1 Z804 1),Z3859,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1483,Z2205,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3864,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z301 71),Z3339,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z982,Z3958,Z982,Z982⟩,(R Z1610 u64 64),(R u63 Z2394 63)⟩,⟨⟨Z481,Z3547,Z481,Z481⟩,⟨(R u71 Z1142 71),(R Z4036 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1334 27),Z4128,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u71 Z1994 71),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 (R u121 Z3149 121) 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3902,Z873,Z873⟩,Z1511,Z2294⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3390,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1009,Z3976,Z1009,Z1009⟩,Z1635,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z533,Z3593,Z533,Z533⟩,⟨Z1178,Z4056,Z1178,Z1178⟩,(R (R Z1825 u44 44) u52 52),Z2700⟩,⟨⟨(R u7 Z688 7),Z3767,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1382 27),Z4155,(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2040,(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z141,Z3199,Z141,Z141⟩,⟨(R u27 Z903 27),Z3920,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1534,Z2336⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3443,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),Z3996,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2560⟩,⟨⟨Z574,Z3633,Z574,Z574⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4088,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1912 6),Z2754⟩,⟨⟨(R u71 Z726 71),Z3805,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1414,Z2126,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3313 u112 112) u127 127),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z3940,Z954,Z954⟩,(R u63 (R u27 Z1553 27) 63),Z2374⟩,⟨⟨Z451,Z3500,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4016,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2607⟩,⟨⟨Z612,Z3670,Z612,Z612⟩,⟨(R Z1292 u58 58),(R Z4108 u100 100),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1950 70),Z2776⟩,⟨⟨Z771,Z3830,Z771,Z771⟩,(R Z1450 u61 61),Z2170,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z846,Z3874,Z846,Z846⟩,Z1493,Z2253⟩,⟨⟨(R u71 Z309 71),Z3353,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z988,Z3962,Z988,Z988⟩,Z1614,(R u63 Z2401 63)⟩,⟨⟨Z496,Z3566,Z496,Z496⟩,⟨(R u71 Z1150 71),Z4041,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,Z2678⟩,⟨⟨(R u70 Z661 70),Z3724,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4134,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z2002 71),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3178,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3906,Z880,Z880⟩,Z1516,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3415,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z3982,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,(R u57 Z2496 57)⟩,⟨⟨(R Z551 u44 44),Z3601,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1187,Z4060,Z1187,Z1187⟩,Z1866,Z2706⟩,⟨⟨(R u7 Z697 7),Z3778,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1386,Z4160,Z1386,Z1386⟩,(R u57 Z2070 57),(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z164,(R u63 Z3231 63),Z164,Z164⟩,⟨(R u27 Z913 27),Z3926,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u63 Z1538 63),(R u48 Z2341 48)⟩,⟨⟨Z427,Z3467,Z427,Z427⟩,⟨(R u6 Z1071 6),Z4002,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,(R Z2566 u58 58)⟩,⟨⟨Z578,Z3642,Z578,Z578⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4093,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1921 6),Z2758⟩,⟨⟨(R u71 Z732 71),Z3811,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1418,(R (R Z2141 u44 44) u58 58),Z2863⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3318,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z963,Z3944,Z963,Z963⟩,(R (R Z1583 u91 91) u127 127),(R Z2379 u112 112)⟩,⟨⟨Z459,Z3510,Z459,Z459⟩,⟨Z1110,Z4021,Z1110,Z1110⟩,(R Z1741 u100 100),(R Z2617 u52 52)⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,⟨Z1306,Z4113,Z1306,Z1306⟩,(R u7 Z1965 7),Z2781⟩,⟨⟨(R Z790 u112 112),Z3835,(R Z790 u112 112),(R Z790 u112 112)⟩,(R Z1454 u61 61),Z2188,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3100 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3878,Z856,Z856⟩,Z1499,(R (R Z2271 u100 100) u112 112)⟩,⟨⟨(R u71 Z313 71),Z3376,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3968,Z995,Z995⟩,Z1620,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z513,Z3572,Z513,Z513⟩,⟨(R u71 Z1156 71),Z4045,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1795 u100 100),Z2686⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4138,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u48 Z2016 48),Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3182 u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3912,Z889,Z889⟩,Z1520,(R u125 Z2316 125)⟩,⟨⟨(R u1 Z379 1),Z3425,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z3988,Z1037,Z1037⟩,(R u1 Z1649 1),(R u57 Z2503 57)⟩,⟨⟨Z555,Z3614,Z555,Z555⟩,⟨Z1198,Z4079,Z1198,Z1198⟩,(R Z1878 u5 5),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3784,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1390,(R u57 Z2078 57),Z2833⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3930,Z931,Z931⟩,(R u63 Z1543 63),Z2346⟩,⟨⟨Z434,Z3477,Z434,Z434⟩,⟨(R u6 Z1077 6),Z4006,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,Z2583⟩,⟨⟨Z596,Z3652,Z596,Z596⟩,⟨(R u57 Z1235 57),Z4098,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1926,Z2762⟩,⟨⟨(R u48 Z746 48),Z3820,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1422 u91 91),Z2156,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3323,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z974 u52 52),Z3948,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1589,(R u48 Z2384 48)⟩,⟨⟨Z468,Z3517,Z468,Z468⟩,⟨(R u7 Z1120 7),Z4026,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1745 u100 100),Z2626⟩,⟨⟨Z633,Z3706,Z633,Z633⟩,⟨(R (R Z1317 u89 89) u122 122),Z4118,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1973 7),Z2785⟩,⟨⟨(R u1 Z798 1),Z3841,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1475 u89 89),(R (R Z2195 u44 44) u59 59),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3896,Z866,Z866⟩,Z1506,Z2276⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3384,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3972,Z1001,Z1001⟩,Z1629,(R u48 Z2450 48)⟩,⟨⟨Z527,Z3578,Z527,Z527⟩,⟨Z1170,(R Z4051 u100 100),Z1170,Z1170⟩,(R (R Z1820 u44 44) u52 52),(R Z2696 u100 100)⟩,⟨⟨(R u70 Z677 70),Z3761,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u27 Z1378 27),Z4150,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2023,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 Z3187 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,(R Z3916 u100 100),Z896,Z896⟩,Z1526,(R u48 Z2331 48)⟩,⟨⟨Z391,Z3436,Z391,Z391⟩,⟨(R Z1055 u69 69),(R Z3992 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1656 1),Z2541⟩,⟨⟨Z564,Z3618,Z564,Z564⟩,⟨Z1207,Z4084,Z1207,Z1207⟩,(R Z1901 u69 69),(R u125 Z2728 125)⟩,⟨⟨(R u71 Z717 71),Z3791,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,Z2086,Z2845⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3303,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z950 u91 91),Z3934,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u63 (R u27 Z1547 27) 63),Z2362⟩,⟨⟨Z443,Z3489,Z443,Z443⟩,⟨(R u70 Z1093 70),Z4010,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z606 u5 5),Z3658,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1277,(R Z4103 u100 100),Z1277,Z1277⟩,(R u70 Z1944 70),Z2767⟩,⟨⟨(R u48 Z755 48),Z3826,(R u48 Z755 48),(R u48 Z755 48)⟩,(R Z1426 u91 91),(R (R Z2166 u105 105) u122 122),Z2887⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3331,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z978,Z3954,Z978,Z978⟩,Z1595,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,⟨(R u7 Z1127 7),Z4030,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3712,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4123,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1978 7),Z2790⟩,⟨⟨(R u1 Z806 1),Z3860,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1484,Z2214,Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473861 ok2473861)
