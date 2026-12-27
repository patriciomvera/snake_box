import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2457786 : Store4 := (node (node (node (node (node (lf 286739) (lf 3288719399) (lf 1695823) (lf 1941681)) (node (lf 954848893111279762) (lf 12013854871) (lf 990909030104334484) (lf 3359011)) (node (lf 2214846487) (lf 12819325087) (lf 6376087631) (lf 3375445)) (node (lf 1026919682631049378) (lf 127007083520195) (lf 1071983720075411622) (lf 3506559))) (node (node (lf 1417373) (lf 167129056133164) (lf 14966972615) (lf 25636487262)) (node (lf 31338296188949) (lf 12416622761) (lf 119311374647448) (lf 3309873)) (node (lf 14966841503) (lf 97322144410151951708749891) (lf 6778806339) (lf 3408225)) (node (lf 15503581351) (lf 114912455614661) (lf 59930565173291) (lf 1736788))) (node (node (lf 1812127763) (lf 12148170915) (lf 5704933395) (lf 3383707)) (node (lf 10404368998033204142098) (lf 103916399583387) (lf 999920078253867162) (lf 3162431)) (node (lf 87650737709102135901454371) (lf 55531042054213) (lf 1876069) (lf 3359083)) (node (lf 1400875) (lf 12175328513094859710530) (lf 7315742797) (lf 1400875))) (node (node (lf 46731190542357) (lf 31339638464533) (lf 1744981) (lf 3227925)) (node (lf 2214830101) (lf 11658617006051033448476) (lf 761885) (lf 3490121)) (node (lf 55528894341157) (lf 1026937276696404162) (lf 1062977070778040484) (lf 3252619)) (node (lf 1053944578930204834) (lf 7315497035) (lf 7449960495) (lf 1053944578930204834)))) (node (node (node (lf 1335443) (lf 4228243499) (lf 5302214727) (lf 811059)) (node (lf 118207768879251) (lf 101167016493206) (lf 1540282755446358038) (lf 3162407)) (node (lf 4228112411) (lf 12685025441) (lf 122610245099727) (lf 3490133)) (node (lf 56628003266595) (lf 118211393151171) (lf 15638257865) (lf 1376296))) (node (node (lf 385055) (lf 11879686313) (lf 1712209) (lf 210014103650366)) (node (lf 119307817394327) (lf 1531963) (lf 51133398278171) (lf 3473717)) (node (lf 2214846489) (lf 15235326147) (lf 6913024035) (lf 3375461)) (node (lf 10920724719606218145828) (lf 128107132035269) (lf 13355929156955920744490) (lf 126459138850916))) (node (node (lf 5570256915) (lf 1466515) (lf 6107586627) (lf 3244301)) (node (lf 102814874558611) (lf 855787295844221082) (lf 1810525) (lf 3359043)) (node (lf 12013854883) (lf 112713432342723) (lf 1603340847750594628) (lf 3309933)) (node (lf 10994736874783114616866) (lf 129206509478091) (lf 13429720636300764741676) (lf 10994736874783114616866))) (node (node (lf 10182981046451145187346) (lf 11363464594523139899412) (lf 1531274456545771588) (lf 3424537)) (node (lf 6241624093) (lf 103916399665325) (lf 121510733455517) (lf 3260747)) (node (lf 99517145063587) (lf 43435608825923) (lf 1892455) (lf 3375485)) (node (lf 4094009381) (lf 7315497029) (lf 16040943847) (lf 4094009381)))) (node (node (node (lf 40134926082057) (lf 7449600047) (lf 7449731143) (lf 1859763)) (node (lf 10671546515) (lf 31339638497305) (lf 999917878962176198) (lf 3408169)) (node (lf 10805829787) (lf 4765294659) (lf 6241787937) (lf 3424599)) (node (lf 11342766243) (lf 963883583378350274) (lf 15638241449) (lf 128654940913716))) (node (node (lf 1695903) (lf 1466419) (lf 114912858317001) (lf 3219847)) (node (lf 7969822186296669536392) (lf 34638576115755) (lf 12765561280206010400794) (lf 3211577)) (node (lf 10805813401) (lf 8338874188302428700867) (lf 15772459235) (lf 3506533)) (node (lf 128105521160359) (lf 8560262138234951729288) (lf 1071986469458690250) (lf 1884262))) (node (node (lf 14161207443) (lf 33538930286643) (lf 14698586323) (lf 3162383)) (node (lf 120407194820755) (lf 1548349) (lf 6241869853) (lf 3227973)) (node (lf 8338730055520019054755) (lf 125907840311491) (lf 1603340847750348836) (lf 3285391)) (node (lf 129205167038635) (lf 120410416439491) (lf 130307900350669) (lf 129205167038635))) (node (node (lf 99516339626131) (lf 846777897163571364) (lf 1531274456545656852) (lf 3244315)) (node (lf 12684861595) (lf 1564735) (lf 6376087639) (lf 3211601)) (node (lf 125906229436579) (lf 56630687899719) (lf 1612349146650951718) (lf 3473789)) (node (lf 12684992683) (lf 14832738507) (lf 16040911023) (lf 12684992683)))) (node (node (node (lf 13423018121) (lf 12819226791) (lf 14966989007) (lf 25502253116)) (node (lf 963857191877664914) (lf 12416622745) (lf 119311441764553) (lf 3162411)) (node (lf 12819095707) (lf 5570617411) (lf 193520355377184) (lf 3440987)) (node (lf 15503532199) (lf 44535120453701) (lf 1925227) (lf 128656283091016))) (node (node (lf 1543675923) (lf 3959840803) (lf 1728595) (lf 3449251)) (node (lf 50029859676187) (lf 11584834534455803985946) (lf 122610379350171) (lf 3391803)) (node (lf 2885984291) (lf 46734412128323) (lf 15504007363) (lf 3424615)) (node (lf 8560081976655523119240) (lf 58829040083011) (lf 1071985919098699946) (lf 8560081976655523119240))) (node (node (lf 29138736029715) (lf 33538661834773) (lf 14430134467) (lf 3293455)) (node (lf 1286173) (lf 4094124077) (lf 6241820749) (lf 3227975)) (node (lf 55528894275619) (lf 125908377215173) (lf 130307497681093) (lf 3391859)) (node (lf 129205167022243) (lf 1053955576194228418) (lf 1957999) (lf 129205167022243))) (node (node (lf 117108525703317) (lf 846777897163456660) (lf 121510330671253) (lf 3178785)) (node (lf 14832345237) (lf 1564859) (lf 6376054815) (lf 3195219)) (node (lf 125906229502117) (lf 12027664488512367419458) (lf 1071984270166999238) (lf 3383707)) (node (lf 15906218149) (lf 14832738501) (lf 1958125) (lf 15906218149))))) (node (node (node (node (lf 548883) (lf 4228259887) (lf 5436465223) (lf 1908913)) (node (lf 1237015) (lf 12819161239) (lf 1761367) (lf 3391779)) (node (lf 4228128799) (lf 12819341473) (lf 6376087583) (lf 3391829)) (node (lf 1368103) (lf 118211393167559) (lf 15638257893) (lf 1245208))) (node (node (lf 1679517) (lf 11879702701) (lf 16040714439) (lf 25636487230)) (node (lf 10330428900450345598984) (lf 12416622745) (lf 119311374549144) (lf 3375413)) (node (lf 8191210140627843104918) (lf 13356277955) (lf 6778806307) (lf 3440993)) (node (lf 1035923583082487970) (lf 128106595147973) (lf 61030076801099) (lf 128657222615126))) (node (node (lf 3422740499) (lf 12148170899) (lf 6107619411) (lf 3227913)) (node (lf 87421711769747) (lf 105015911276699) (lf 999920078253801626) (lf 3277119)) (node (lf 11208532131) (lf 55531042086981) (lf 59930162520133) (lf 3391851)) (node (lf 58827026554915) (lf 12175328519692063703115) (lf 7315742765) (lf 58827026554915))) (node (node (lf 46732801155093) (lf 11363464596172608782372) (lf 51132995625029) (lf 3277077)) (node (lf 4093911069) (lf 12685107381) (lf 6241820749) (lf 3162443)) (node (lf 10773132750418941878306) (lf 1026937276964839618) (lf 1044961022799544484) (lf 3449251)) (node (lf 1417261) (lf 5436448837) (lf 7449927759) (lf 1417261)))) (node (node (node (lf 1597587) (lf 7449468971) (lf 6375989323) (lf 679987)) (node (lf 10671562903) (lf 104465954029718) (lf 1540278906820018198) (lf 3211559)) (node (lf 6375596059) (lf 1548465) (lf 122610245099679) (lf 3539285)) (node (lf 1324083581899038754) (lf 127007486173379) (lf 15638257833) (lf 102266661453876))) (node (node (lf 647199) (lf 11879686313) (lf 5436465225) (lf 3162371)) (node (lf 119309428007061) (lf 34638710399027) (lf 12765570287955625001034) (lf 3506485)) (node (lf 2214830105) (lf 13624729795) (lf 7181459523) (lf 3391845)) (node (lf 10920724715757726105608) (lf 128107668906181) (lf 13355938164155175485482) (lf 128658162139236))) (node (node (lf 10134659219) (lf 12550824099) (lf 6107586579) (lf 3260685)) (node (lf 120407060603027) (lf 855787295844155546) (lf 6241869909) (lf 3391811)) (node (lf 15235080355) (lf 117111478853827) (lf 1603340847750594596) (lf 3342701)) (node (lf 129204361732267) (lf 120410282221763) (lf 15906726117) (lf 129204361732267))) (node (node (lf 86321931657363) (lf 11363464596172608667668) (lf 1531274456545771540) (lf 3490073)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 121510666272924) (lf 3293515)) (node (lf 125905424130211) (lf 47833655337027) (lf 1612349146651181126) (lf 3391869)) (node (lf 7315234853) (lf 7315628109) (lf 16040943823) (lf 7315234853)))) (node (node (node (lf 145140366901257) (lf 11745452199) (lf 7449862223) (lf 1728691)) (node (lf 118208171532435) (lf 171527639466008) (lf 999917878962176150) (lf 3424553)) (node (lf 10805829783) (lf 5033730115) (lf 193520355475536) (lf 3473751)) (node (lf 127004935774371) (lf 1035941177416278210) (lf 128108474212521) (lf 1474612))) (node (node (lf 1695919) (lf 3959857203) (lf 14027448521) (lf 3227907)) (node (lf 7969822190145161576584) (lf 34638576115739) (lf 12765570287405265141786) (lf 3227961)) (node (lf 88521290514584) (lf 1613893) (lf 15369789635) (lf 3539301)) (node (lf 97318121808009) (lf 8560262142083443769480) (lf 1071986469458690218) (lf 1917034))) (node (node (lf 12013756563) (lf 31339638579237) (lf 14295916739) (lf 3211535)) (node (lf 120409073901723) (lf 33539064504365) (lf 6241869909) (lf 3342661)) (node (lf 1351717) (lf 125908377182403) (lf 130307766132963) (lf 3309935)) (node (lf 102816082649251) (lf 129206509461699) (lf 130307900350637) (lf 102816082649251))) (node (node (lf 117108525670547) (lf 846777897163571348) (lf 121510330785989) (lf 3277083)) (node (lf 14832345243) (lf 4228341807) (lf 778331) (lf 3244369)) (node (lf 99517413531813) (lf 56630151012419) (lf 13208364209366475784230) (lf 3506557)) (node (lf 15906218155) (lf 15906480331) (lf 131407411994831) (lf 15906218155)))) (node (node (node (lf 13423149193) (lf 16040452263) (lf 13893198023) (lf 25502122044)) (node (lf 1253401) (lf 1515689) (lf 119311441764505) (lf 3195179)) (node (lf 14966579355) (lf 6644359235) (lf 193520221159456) (lf 3490139)) (node (lf 11745419427) (lf 12101424440460528091144) (lf 61030211084387) (lf 1638472))) (node (node (lf 1812111379) (lf 3959840787) (lf 5839167571) (lf 3482023)) (node (lf 50031738724379) (lf 11584825526706189451290) (lf 121510733373595) (lf 3440955)) (node (lf 6644080675) (lf 55530505150531) (lf 15504007331) (lf 3457383)) (node (lf 8560118005452542083208) (lf 58829979623499) (lf 1941613) (lf 8560118005452542083208))) (node (node (lf 46730922074131) (lf 29140480991253) (lf 14430134419) (lf 3326223)) (node (lf 2214830107) (lf 4094124061) (lf 761941) (lf 3342663)) (node (lf 29140078370853) (lf 125908377247941) (lf 130307766132933) (lf 3424627)) (node (lf 837765199746654370) (lf 1679437) (lf 7449960551) (lf 837765199746654370))) (node (node (lf 117110136316053) (lf 12416606375) (lf 990910679573217476) (lf 3211553)) (node (lf 14832607389) (lf 1564847) (lf 778319) (lf 3227987)) (node (lf 810742502202319010) (lf 12027736546106405347394) (lf 1071984270166999206) (lf 3408255)) (node (lf 15906349229) (lf 15906480325) (lf 1958121) (lf 15906349229))))) (node (node (node (node (lf 548899) (lf 7449485359) (lf 6376005711) (lf 1071986469257216176)) (node (lf 1252017190694215698) (lf 104465954128038) (lf 52232641470535) (lf 3178789)) (node (lf 6375612447) (lf 1564861) (lf 6376054863) (lf 3424597)) (node (lf 56627600613411) (lf 127007486189767) (lf 128108608659657) (lf 116559507521576))) (node (node (lf 1679533) (lf 11879702697) (lf 16040845519) (lf 25636356158)) (node (lf 10330428900450345582600) (lf 101716973658265) (lf 119311240331416) (lf 3391797)) (node (lf 1318945) (lf 13624713411) (lf 7181492323) (lf 3490145)) (node (lf 1384489) (lf 114912455614601) (lf 13355938164705535475786) (lf 1753174))) (node (node (lf 5570224147) (lf 1532083) (lf 5839151171) (lf 3178765)) (node (lf 102815008792731) (lf 105015911211163) (lf 990912328639266970) (lf 3350935)) (node (lf 11476967587) (lf 11953868503918762827842) (lf 59930162520101) (lf 3441003)) (node (lf 58827831861283) (lf 113813212455107) (lf 7315693645) (lf 58827831861283))) (node (node (lf 46732801187861) (lf 11363464596172608782356) (lf 51132995624981) (lf 3211543)) (node (lf 4093878293) (lf 12685107373) (lf 6241820701) (lf 3195211)) (node (lf 10773348923201055662114) (lf 1026937276964864197) (lf 1062975421309026468) (lf 3187075)) (node (lf 3020251173) (lf 7315529805) (lf 7449927727) (lf 3020251173)))) (node (node (node (lf 1597603) (lf 4228243495) (lf 7449731147) (lf 203416228479026)) (node (lf 118208171548823) (lf 104465551376534) (lf 1540282755446259734) (lf 3227943)) (node (lf 4228112407) (lf 855787295642878112) (lf 122610177917086) (lf 3359063)) (node (lf 1324114368627269666) (lf 127008023044291) (lf 128108608430249) (lf 116560312827956))) (node (node (lf 148439304618014) (lf 1450157) (lf 5436448841) (lf 3187075)) (node (lf 6789122479188201341064) (lf 33539064487979) (lf 12765570287955625000986) (lf 3522869)) (node (lf 1297054836638056472) (lf 14161600707) (lf 7181459491) (lf 3424613)) (node (lf 10920724719606218145800) (lf 8560262142083443769540) (lf 131407411765419) (lf 1867876))) (node (node (lf 10403094675) (lf 12550824083) (lf 102157552558725185994768402) (lf 3293453)) (node (lf 120409073885339) (lf 846779546229620890) (lf 6241869901) (lf 3178821)) (node (lf 12013887651) (lf 125907571876035) (lf 1603336999258325028) (lf 3162479)) (node (lf 102815948431523) (lf 129206375243971) (lf 15906726093) (lf 102815948431523))) (node (node (lf 99516071190675) (lf 103916265447589) (lf 1531270608053633044) (lf 3162395)) (node (lf 10805813403) (lf 12685058221) (lf 121510263619740) (lf 3342667)) (node (lf 99517413499043) (lf 56629748359235) (lf 1612349146651181094) (lf 3416479)) (node (lf 7315365933) (lf 14027432139) (lf 16040943791) (lf 7315365933)))) (node (node (node (lf 110512261243017) (lf 12819226795) (lf 14027448523) (lf 15168323762)) (node (lf 14429642899) (lf 1515701) (lf 972895731106496662) (lf 3457321)) (node (lf 14966595743) (lf 5570601027) (lf 193520355475488) (lf 3359067)) (node (lf 11745435815) (lf 1035945575865442498) (lf 15638012073) (lf 1523770))) (node (node (lf 13825851550) (lf 3557187619) (lf 14027432137) (lf 3326211)) (node (lf 7969822190145161560200) (lf 11584834534455804051498) (lf 122610379350227) (lf 3277113)) (node (lf 1335331) (lf 46734143692867) (lf 15369789603) (lf 3359079)) (node (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 1071986469458493610) (lf 6789194545579406164104))) (node (node (lf 7748434236364146507923) (lf 31339638579221) (lf 14295916691) (lf 3244303)) (node (lf 120409073868947) (lf 33539064504349) (lf 51133398294557) (lf 3162439)) (node (lf 29139809902627) (lf 117111747322053) (lf 128108474425541) (lf 3482023)) (node (lf 129204361715875) (lf 129207314800843) (lf 15906676941) (lf 129204361715875))) (node (node (lf 117110136283283) (lf 828761849185206420) (lf 121510599237829) (lf 3490077)) (node (lf 14832378013) (lf 4228341791) (lf 6376054863) (lf 3342673)) (node (lf 125905692598437) (lf 56630687883331) (lf 128108608643239) (lf 3539325)) (node (lf 11879686309) (lf 14027432133) (lf 131407411994799) (lf 11879686309)))) (node (node (node (lf 630813) (lf 16040583343) (lf 14966972619) (lf 208914457788476)) (node (lf 18143619768341) (lf 1515673) (lf 119311441666201) (lf 3309867)) (node (lf 12819095703) (lf 5570650179) (lf 6913040483) (lf 3318163)) (node (lf 127005338427555) (lf 1477220814650114056) (lf 61030211084363) (lf 126458065109076))) (node (node (lf 3422724115) (lf 1482931) (lf 6107603027) (lf 3514795)) (node (lf 50031738707987) (lf 11584834533905444192282) (lf 122610245001371) (lf 3522875)) (node (lf 2886000675) (lf 55531042021443) (lf 15772442819) (lf 3506535)) (node (lf 8560118009301034123400) (lf 58829979607107) (lf 7315742821) (lf 8560118009301034123400))) (node (node (lf 46732801122323) (lf 33538930286629) (lf 14698569923) (lf 3178773)) (node (lf 1946378261) (lf 4094074925) (lf 6241820701) (lf 3424585)) (node (lf 55528357437477) (lf 954875284611965122) (lf 128108474179749) (lf 3473779)) (node (lf 1053937981860438178) (lf 5436448843) (lf 61030076833839) (lf 1053937981860438178))) (node (node (lf 117110136348821) (lf 12416606359) (lf 990910679573217428) (lf 3244321)) (node (lf 1302559) (lf 1564831) (lf 778271) (lf 3277139)) (node (lf 1026915284316102818) (lf 113812943986883) (lf 1044962122311188646) (lf 3441023)) (node (lf 8707709976289488486564) (lf 15906611405) (lf 16040927409) (lf 8707709976289488486564))))) (node (node (node (node (lf 141841429446674) (lf 3154468903) (lf 7449747535) (lf 811091)) (node (lf 10268893331) (lf 104465954128022) (lf 1540282755446358086) (lf 3227941)) (node (lf 2080595991) (lf 1548473) (lf 6376054815) (lf 3473749)) (node (lf 56628003282983) (lf 127008023060679) (lf 128108608659625) (lf 128654135607336))) (node (node (lf 13691617436) (lf 1450159) (lf 8781650092566125297862) (lf 210014103650366)) (node (lf 88520954929301) (lf 12416524441) (lf 1794139) (lf 3424565)) (node (lf 2214846493) (lf 14161584323) (lf 6913024067) (lf 3514795)) (node (lf 31338833158153) (lf 128107668906183) (lf 13355938164705535475754) (lf 1785946))) (node (node (lf 3422773267) (lf 1466531) (lf 5839151123) (lf 3195149)) (node (lf 120407194837147) (lf 855787295844221098) (lf 999919527894007962) (lf 3547567)) (node (lf 11476983971) (lf 11953940561512800755778) (lf 59930162274341) (lf 3457387)) (node (lf 10994520702001000833058) (lf 120410416455883) (lf 7315693613) (lf 10994520702001000833058))) (node (node (lf 10182836931263069331474) (lf 11363446580124630417428) (lf 46734814781461) (lf 3277079)) (node (lf 6241361941) (lf 12685107357) (lf 121510733455565) (lf 3244363)) (node (lf 95119098552483) (lf 1630279) (lf 1062977070777794724) (lf 3219847)) (node (lf 7315234859) (lf 6241755205) (lf 13503516619794991923246) (lf 7315234859)))) (node (node (node (lf 13020446866) (lf 7449468967) (lf 6375989319) (lf 1859795)) (node (lf 14429659287) (lf 1515577) (lf 122609976533143) (lf 3309863)) (node (lf 6375858207) (lf 1597507) (lf 122609909481630) (lf 3408215)) (node (lf 96218610196643) (lf 127008023109831) (lf 15638241481) (lf 117659824472116))) (node (node (lf 1433759) (lf 1450153) (lf 1513254010252525640) (lf 3195139)) (node (lf 7969822190145161576596) (lf 33539064487963) (lf 12765570287955624935450) (lf 3178809)) (node (lf 10805829785) (lf 15235342531) (lf 15504023779) (lf 3457381)) (node (lf 10920724719606218129416) (lf 8560226109437932765320) (lf 129207851638955) (lf 128658296356966))) (node (node (lf 10403111059) (lf 1482805) (lf 14430150867) (lf 3326221)) (node (lf 102815008776339) (lf 855786745484361882) (lf 761947) (lf 3195205)) (node (lf 15235113123) (lf 117111747289283) (lf 13134568224772871192612) (lf 3211631)) (node (lf 129204227498147) (lf 129207314784459) (lf 15906726061) (lf 129204227498147))) (node (node (lf 117108257235091) (lf 103915996881045) (lf 12544200348022960848916) (lf 3195163)) (node (lf 10537361557) (lf 12685058205) (lf 1826911) (lf 3178833)) (node (lf 125905692565667) (lf 56630151028807) (lf 1612345298024710182) (lf 3441021)) (node (lf 11611234469) (lf 13758980293) (lf 16040911055) (lf 11611234469)))) (node (node (node (lf 11275534473) (lf 16040452267) (lf 14027448519) (lf 25502253148)) (node (lf 14429708439) (lf 12416622761) (lf 999917328870719638) (lf 3522857)) (node (lf 10671579287) (lf 5033746499) (lf 1585318752055590944) (lf 3391835)) (node (lf 127005338443943) (lf 1646665) (lf 1049465172316979368) (lf 126457259802696))) (node (node (lf 1204243) (lf 3557187603) (lf 114912791199944) (lf 3350935)) (node (lf 1269787) (lf 11584834534455804051482) (lf 122610379350219) (lf 3359035)) (node (lf 2617548835) (lf 55530236715075) (lf 15772475619) (lf 3408231)) (node (lf 8560118009301034123428) (lf 1663051) (lf 1062978719843958954) (lf 8560118009301034123428))) (node (node (lf 1220629) (lf 33538661834789) (lf 14698602707) (lf 3260687)) (node (lf 837756402579759250) (lf 4094124085) (lf 6241869853) (lf 3211591)) (node (lf 55528088969251) (lf 125907840344261) (lf 128108474425509) (lf 3359091)) (node (lf 129205167055019) (lf 129207314768067) (lf 15906676909) (lf 129205167055019))) (node (node (lf 99516339658901) (lf 846776247694688404) (lf 119311307415701) (lf 3522845)) (node (lf 12684861589) (lf 1432179320012783646) (lf 778327) (lf 3162451)) (node (lf 125906229469349) (lf 56630687948871) (lf 131407277777063) (lf 3359103)) (node (lf 12684992677) (lf 14832771277) (lf 16040960233) (lf 12684992677)))) (node (node (node (lf 147339658756124) (lf 8781505959783715651750) (lf 16040714443) (lf 7449862207)) (node (lf 18143619751945) (lf 12416524441) (lf 119311307448473) (lf 3211569)) (node (lf 14966579351) (lf 6644392003) (lf 7181475939) (lf 3375457)) (node (lf 15503515811) (lf 1477224663142137864) (lf 59930565173323) (lf 128657088397396))) (node (node (lf 5570207763) (lf 12550840499) (lf 5704933443) (lf 3547567)) (node (lf 10404224882845128286226) (lf 103916399648923) (lf 999920078253867210) (lf 3277117)) (node (lf 6644129827) (lf 55530505183301) (lf 15772442787) (lf 3539303)) (node (lf 8560118009301034107016) (lf 12175256455500821782594) (lf 59930565189677) (lf 8560118009301034107016))) (node (node (lf 29139004497941) (lf 33538930286613) (lf 14698569875) (lf 3195157)) (node (lf 4093878299) (lf 4094074909) (lf 761933) (lf 3457353)) (node (lf 55528894308389) (lf 1026932878649893058) (lf 1062977070778040516) (lf 3506547)) (node (lf 1053944579064430763) (lf 5167996997) (lf 7449960527) (lf 1053944579064430763))) (node (node (lf 810733705035423890) (lf 12416508055) (lf 972894631594852500) (lf 3277089)) (node (lf 2214846491) (lf 12819325103) (lf 6376087639) (lf 3342675)) (node (lf 1026919682362613922) (lf 118210990497987) (lf 1071984270166769830) (lf 3473791)) (node (lf 1433647) (lf 8707854109071898132676) (lf 1941737) (lf 1433647))))))
set_option maxRecDepth 524288 in
private def p2457786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x216a443c247110d20a62928828920f091c4834903853a240a0cec53b03390f661f783d8927309144844937802a02ca495c3d5097d1fe61ea85b68eb31db43ac87f88eab0f5421347478eaa1d1a05ac01501691a9e3b186a68e87110c42f46538eda1d0a323c92f0bbe00b432987670c8e24ac2e185c1003d24d61a68330926717342e780268ca31944016493183e60772465c371119524be270892d85be186a495c6190c2e0b7c16e84df003d24a627e8624924f017c16f82648c9b007c38e864c924b13fc491c443090d24863038548923f1dac387462f8c5e001a425c84b058d1b463b086d08d9f1d9c367491d802a02b248dc4cf0c2d24660f782c6922f084c16749158bb61882489c1d9058d244622b8614921f04440768132921b0f4c198490b859e0b1c07887d28d2f175c34b46d58eca1b52484c1990509241e0cf828c91e31dbc39184e111e2186a451c53b114513d61c8841708461812183c4f50a32100c2434305860e0c14142490584ea09c407b808092070bf4045828692031d6430648ff8732144a47ec16b0ac11ffe00887fe900f057c40388c28f5f147428f87ae8ca31d943284807900e098a1ecc32507b1216e2b5885b0a9122de30688b7090d1d363b2874c91f708cc13148f988d21cbe397854c91ef16f430b48f5848a0a32382c7630e0923ce12286148e5b1d8c39646698ec619a239dc73b0efd1b763b186dc8f8712643e148f181c614522d7c5af059d23be153830c8e271f8438948ed917a1882475c2f1050923a62c7883e91cf113c248483786e220da32ac655005923962c1855e91c700b432b87510cce0212470c371090e1c4c39dc7550e7615aa46fc02d0cae1d4433f812c91bb08f430a47258e4e1c923e1c44f0f851f9e3f385a691b7235428a48d985a2186a46bc2d70c352356386871e91a7218430d48d18c2e233e4308620919b145430d876b0e41232e292856a9193091416348ab86ce22aa463c07504ed231604788149187057c3f848c18b76152245fc06304cd22f63be87398ec61ce245dc08f053a02ca45cc5370b6122de387876d0eb11f5621d83710682121c3ea8468916b08f4459c52f0c29217642e88a89163057c40148af8bb21812456c43b08d122ae2ec856a915310ec23548a782521462452c19f0b01228e0cf857c9143147c2a5489f8bb615aa44ec4f70c41226e41c861c8c7318e439648998bb615b244bc33f0a912256222862a912716f430c4891887e11043e5462f8ece18ba3e8c7d100590f862d585a707c20efa34ac0630d291916322801e911f10ec446c06308d518b640685488c5718b4315488b86e2121a3dec3410a921ef4396481b88ae206a3a9c02d0bce196438e87528dc71d943714889864a0fbc1b14887828609fc13a488588a21302441c29b110306640de419d8be206742bd487f85360a12434c38f10d121f61fc835c90f711641c68579092e17c42f78879812e00d243bc3f906c521d62978562814b0a4400880a490e713cc3d34871870a15e240ac49b102921be178828690db064414446df8eaa1b7a435c23d04e921a62f7857890cf16ec2af48658a6e15e23ffc7ff0ad5218e30b88618eee1da242fc7fd090d1c463b1871090bb1f54243470d8ef21c3242dc7350e511b0e01682f70cae1d44361485982ee16442b0485786e215aa42ac5310c29214e29885cb0ac1101e202840690a308fc17182708cb70a84117830c8c6f00b431b865a909f0bc4418484d85ae0ada425c6110b65212606a84c68e071c0c3b68720908f0c8c1c948458bc6188234bc5d5004d18fe31f86968d271d8c34948438eee1ca2420c83b0c3520fe1ac855e907b0be4164483b8c721a9a3ffc7ff0e7920e631c8704906f14742b548358a3a15ba40fc2f9103d20ce0cc857a906313dc312482f870e15e2416c7770e3d20ae10c8034880f101c31046a58eda1a92395c76d0e5519ae393866a9053176c2b9466d8eca19b2413c6250826188a412c23f0591208e01680c10ca619be3b3866e9043121c2088620903f0914143481d86b6009a34ac43b08d918ee31d8694903714241ea84c690330914164434f869e11ea40bc38d092d1dae3b6876a902b113c24a4813847a0a5414348118a16125a356c63f0d591c2611781bc8c7b18f4384480f8a9a2036236872f8e5e1d54383480b8e121c9c35548098eda1c0a403c7db0d511dde3bc8776900b133c30d48038a3a1532346c7610d191ade15a86418c821ada400c3870fed1ffe1ce86e18c7a1b823fec7110ec61df23fdc3870af91b663b086d88ff3149430647f7889e126424a47f584660b5c13147358ef21cd23f9c3410a991fc628e854a8fdf0bb401347ed8ac615841fd85d7004d1f9621187e48fd707642dc47e98a3e16f42d247e78ed21d063bc87408fcb087401a42bf8c260afc26047e38a6a18523f0c7550e751f063e080068fbf015c23547dd81aa13023edc63b0e5d1f661a084688fab1f5438647d78a6e18523eac6410e011f2600381610f911f4e2d985b903f60fcc01347d18ca618c600f86310c8d18ae31580068f9f14f41eb85b68f9b01943e5c0070f93007c31587650c891f1e11f82e305911f1630887b88f870e1c24847c1805a18bc3b386528f7f194c01647bd8c2e18e631c876e8f770ca419285b08f7306642be47b780f611fa3dac0ef004d) (ReplayFast.packedGroup 6 0xe60af85c704d218c431a87bf0cc61044034803909191a4e3d084510f5a0e6c298875100f201bc23d85b3001e0d6c0e780268d1f258c047850b0a120a1c14586110b66084c01a468b8f060ee422882f305ea0bc4253823305ae1aec3b7877d11e2266c46b86190c42267426484df0b76176432386310f66079c2e382bb0f5a02dc06085310ea2221426280370b661074007814703aa0a2c2d0c08b00690ee627784f712c61e921b4c5a10391027e345876f0d4e1dcc39287690eee19043b887470e721c4436e8693013d06361ac8566813f0b5c1198265013e138449380e10f06145414e8570813f1e8416b88fb02aa08cc13282d3094e027c26484df06d1027e17982f504660b5c4c5864b005a19543df867f0d1e1a8431889790b820ee428a8621025a027c2ed8221031a06b21dcc4ef09ee187c3d289630f060164319852b07721692345c8d7125e132426f868b0d4e1b74388836887371e84228847c86d308cc16986350cc60b5c13280570c621c6c17982f50f421eb422887bf09f611f4240833306b21e6c21586a900b200444d3836907351aa63d080690f0600fc01c849b09121e92345c4a713561aa431d877d0d760b5c30c88d709be132449782f305ea1e8422889ad0c42176432387b30d16171c3d685310ea226c630a89af848e0924007468b8efa18842ec86bb0b760bcc17a84a7046618c43df88450f6214dc2d981c10d160aea4d6c2f305ea08cc16b84ef09f61efc31881e7057602dc44249ab8efa1aec46b84df125e0bcc17a823305ae23ec16989a302aa18c432682bb0f7e1a7427d81c90c8e18824d4c35908f5269e47d82d3134b05543e54041888e0104244468b8c62193431a868b0d3e1efc3a48673108a030411085c90002057c0c681a8934708cc16982650c6a00ec4d0c6730181267e00080050899266e3be87230cf6266c3df499d8efa1c8c339866d0c9619e427d899b880e04b428c49998206145235bc2d303ce1adc351499780ca09a24cac4fb09fa1e24337c4a709b6235c3b786a70e0a08cc16b87bf0cde2084060806504d211ac4c9c1550a212086220805d08d514162828820931b1044243485f8a0a217c422457185e213bc27b861f0f4a115c04782870516125c1238249001e060c1b3838d0ae21ec24bec4db11ae1dcc39287690eee1dbc353870505e60bd411982d711f625f4169826502aa017419c898b89f6262a19cc65106721efa417c589105d0ce632283390c5d1aae29185210c5d19ae27b89808a2310fc220862e814b1aac335863d0d521b7c3ed806300220d044c680a50a220e7a4c8c14703b5263e1c78034931b0d0423486070fe50816102820f03510ce621f833908d1262e2038512931301742364987868211c24c2c43f0a561bda4c1c53f039e16ca4c0c43b091125fe21d86f692fb08cc16a806504c925ee13280dd056d25e6337869b03920aec01d80c092e714bc2e589728ba714c42e9856492ef1a5c4bac52f12e7160c2b0455182be1542411c20b104525c620e83d892df1bbc217496d8bd215e24b5c4dd09b218c2169c23305a525a6133860708ce15324b3c43f088218aa3ecc43d09961f624b2c44b0c65258e227849b12c3023c249495f88921bf24aec187030a1f02216c42d0a25256e2b1855f03f205ea4acc08f050d0b4e169815b04c5255e3718644863710ec3be87810e0a1c4418d86f692ab018c4a9c4cb08d5254629285db0dfa1dec310494f8286228c2bd894d88460e4236ac417086d1b3617a82f30fa1100e3088286817b02f43e5431b8e4a121c18d851286f70d1c00386d286370c6c201846b08d201741cc83e3068e1b3436a862b0a520dea4a5c2470345252633c812c928f110c24441cb839616d24a2c4cf0f4d106620c84210765242e0ec890a928701f4177827292830454099493f8d2e009c1ad8564927b085c10d81509277076449985b2920324cc2d841f3806610742dc81f303b522662c4857890f7149444c47798236035a3b6c7af0ecf16f42a447658a3e15223b1c02f0a1d1d8629f82410c291d7e2fd85ff0b611d76229853d0c291d6e08f80988eaf09cc13c824102f91d46228853106a60f5c24085b103e613142e887b481f311fc07c847a8e4f090c22a86148e3b025414347178012090c38b46ff828a1bfa38dc15f0fe91c5e03a871584ea09cc0fb817c83e716c40f985b88dff07bc0bd415d82ba1fc2362c53910f5007e362801e800f1b14003402d8e3a00b2375c71d0dd5192e3a8864a8c6b1d4431a46e98ea21ba233ac7610ce918ce3b086328d671d8435946878ec21a1a330c7610cc1190e3b086428d071d9c34146e58ece1b9234dc7670d35197e3b3865e8d031d9434046c18eca1b0234cc7650d311a263b286888def1d8c37b46fd8eda2402190c76d064105063b681408df71db438b46b98eda1ae2365c7790d9519663bc86588caf1de432b46c78ef21c52075c6c701d51af636386bc8c9f1c9c32746f98e4e1c6a306c75f0c191bde3ad860c8d971d5c30646c98eba1832226c6fd08991a0e37c844c8d031bdc22646778dfe113233ac6fb08990c8636583208cb31b2419041418d06050232bc681028103ae33b80ea8c9f19d4075402d8cb200b2325c6570059007e327801e8c93192400f46358c96007a003c635000d18ce31980068fd714fc3f5485b8a3a)) (q (ReplayFast.packedGroup 6 0x16c2082c103020a18924e8c29d011e207a4e7c2190345273610d81a28a37043c36144058a36101421749cb89a6186a4a9c43d12a5272626d88d68ea3126c3a849c7881e15aa4d2c1dd0599056e0ad89a4814b018c05249c5841618624e1c58310e915462e2855107ce185a4e0c451090126662798625095a0bc405b82c88d7f0c4c1df44f989f22662170c6350d7e0b82494c2f5125126fe0ca82fb05151a160eb85b28a471dac29186168a8717a4417452390121bf42a1846882c7259c34281628a431484291862a814b057c0528266835f057c1a087f304ce181c0d749bd86860cf43e549bb8d961da24dcc41d098922860b088a0936f01ec13947138e2615ba4dac32d082e0e524d9c37506ee1f024aac43d12a926b606684c483e30b240f882ce9357081c09e81c6934f05dc2b049a38e5a1a9c2a5860904c526761ef8344932f148c11a86f68f9305643e44995830623aa4b6c53712d9264e16e85c70c31260629182350df925de151885091cb016411b826490c311f423f80fb103920ee4a187ee904f17a42bd480b86b623920f2c43d0959059609c81e5039104ee09d81648e931da436384aa8d7b1af43ba42218c7a1832100c3a306460d7a0d7c80b08d906ae0d781ab0402088239dc01f0de90b5611982d5132d1b761b8856b0c0e121a35bc4e105b6186a0cdc24703351aa639188f1060e191204ec7110e0a260404e88a88d1f006c3c9468b85b2186233cc5c30c3119be29481850ad919a6192866587de0d7a2b8c5850e910e6e1cd88d68a331c9428b436b887a11a21b4c36b01b50c7e227849908f504fe09f836885a720ec46b420b9076099207fc5e306de1cec42240e186b211fa06dc445090d02b621d848681471b1c38f409f90c212fa00dc789013e0a3c148801b0f42028c3d3831f0e35028e26d88d70ee61c943b487770c821dbc39c86a70e0a0b5c11980a30c4a188c15b82b5104e13f4105866e81471e0c11982f505e615c4070898b04d211ac4c9867e80371e2404f829105ae0e7c00d894511ae1dbc3b487730d4e19043bb80a2810b172c2af401b8f12027c148839f08c20a3c16b8233010a1df43bd86a70e221dac35c88d7125e132426f801b102a19a415b401b8f12027c042877b0ed6118400d40858f12027c148839f05ae021446b876f0ed21dcc353864101471c9431282f305ea188411980e113161454134867f0ca2054c0aa815b02be1a6c33c87ad025a036406d82bb0392176c4bb87b0810b1e2404f82910f060a3c26485190f4a138426f839f0c4a0bcc17a862108c20b5c119868b010a1a9c36e87110cbe18c40ad82690d5202b204fc78905ae08cc04f868f0f421adc26d88d70ed219043bb82b7056a188c0518624813f1e2416b8233013e1e9c4a284f30e36235c17a82f30ede1da43b986a70d8e1ddc39287f504ca0b4c0aa866501c1028e1058994813f118404f80ff08c2027c051499b88be092430a494989a225224bec7b30a3e1eb24bdc2470a7e18524bcc2470fc5252605d84ac90e700441ce4861823613120cdc19b0509208e077804d00fd205616c861903ce0ad233fc2f505e61efa0aec5c702b910de31282f305ea186c30b851313160b641f287d087bb0fb421b431f85e60bd411987a10f4e251421e84f311ae1dbc3b487730dee1b1c3bb8725095612b4310840d0b460c7c05d86370c961bb433f83c1025a0f7428b47498a5e20fa070c98b0a2a194407089488ccb199402c87488ea3113c23f474989e6262c28987bf0c6218bc1ee844909551c6e26784f311ae218431246b789b6235c3b4877710e61892349c3dd0a251a3e4be87a0835b080c0d64669894e1e0c32486350cc219cc28c86930f4914662288963007210b628584118a120ee617d8034873f0ee43c140ff84660b5c34740a3894e08cc16b80a30ede1da435386410eee099415b8625007613f406086710cc210b403440a3894e08cc16b88d70c32137c1cf84110c4a1df43bd87810cd21a9c35c872504ca0adc31886350076268c37886630056041c07f80690a32028c008842e8d27010403480c104d2041c0aa848d09120c64319468f925e1dbc3b486a70c8225ea332c92f1076249a216c4fb09fa08cc16b84110ede1da435386410eee099415b82b50c460164411441189f613f411982d711ae186426f839f0c6219343df87490822188c3be877b0d4e1ae44d182b6882308cc16b85e104160ad42e486bb0d4e1c6a1cfc2330d6d0e6e3b987250a290c1e26f842c8073126c01c40858cca266c3df8711082201162468487008a02120d3c5db0f6102b63d08451015a057c134805708f9006e14782910f421a2c38886dd0d4e1e0c1dc82f305ea0bc411982d711ae24bc30c84c909be069c390871f0d721ddc00d8620834f0a443c187a1034e127c3cd83070cbe18c4354815b04d10c1e33d87bf025a10ac28c41a78f4211441488783051e00e43d280ad02be171c13486310c6a19ec3df8663025a01a42238306815b1e8422887ad073626a402b847b0f3609a4199815b034e18c41cf842b0f7d00e60478287102a091c124847b0646003a00dc2d70c3216ec46b84df099224bc3d0868b0e221a9c3c183b905e60bd417882330bb2191c3d9868f0f4a00e43d686930a62127c2d985b10036070437f83d50576159405b8477110a143c08f812f0159) (ReplayFast.packedGroup 6 0x1eb23d7c2a3136d1eae3d987ad0f62276c421876c834f069c3d947a98f5e1eac29287a8960313dc3d24aff8a76185257ec19102a12bee29d8a6095f30fd41ae4af7804e0f3c4804a2588ba289257ac2a104f117760c385dd0ad9291e1178a468f9b1fcc41084710f9a11a2579c45113720f642624abf804e1fbc55f4af181a62212577c23b0d952bb630882748127116c049849695d705cc13c475180f61d42574c52f0b0e15ea05ec0bb01791af616b8a550d7a0ada573c08f053a0a2a572c19505192b8e2c683810f892b86045828a95bf0f5c2d8438f871e2b7617f830100691ee629787b88b0314ec567858095b7025c17e828c95b30e342c04ad783320a6c2c58ad594d628b2569c09508b6125a568c2fd07712b3e2f785f100691a1e3438648959b08f414b8908959708f414b8abc959306844c78496920b08f414b8a6c81032414040802102f92b1e3b5891a90e315ec0d08870958b105c1c84ac382e209d20a7c5b50b62053c0ed4ac1853a207a470c5db0a4a238255fc07704e52af60cc82889577134c25847ef85de1fba55bcab709812ae62288885156f12fc06683cf004d26d64da8191001d2ad615e82b9047208ec16d82d90f952ace0b585629563176c476887a955f05a4138494d8af625342be4aad86b62aae0b885649553075401a4aa785fe00d23f3c2e705ca009a28fc51f112616f43f34a8f858a2a3a552c5eb0bda00d2551c1ed05c12a862c485ef070a15fa54fc4e909ce009a54cc2991531286628f8a18953b14ec29c800e953714cc29a800e8ba316f42e840f782ee269c2b183fb01ed2a6641d89b68eaf01dc1518756952f136c47b4a6b851215f4535857a952b139c2624a938b6e16c410b81da952316c42da853f151f08540ed4a8d86b226a42af856301f20ff40fc8026951700341e981dc8ff716343fd4a89812a0a3249ec16b127929d608b8a74950f160c2bd4a858a3e224c2de88f70bc2152c36080e903d218c427e87be950716142bd48a18b2a2282540c183147929fe049800e882b136c27b87d508761df43bd87810e0a1c443b58725115a22a424386170c3627941a180e506ee171c39d43dd882a0f7205fc19510fd011e02380be94fb027428a4a7b834215ea467c8cf11ed216e1b885db10b510363bb86c70c4a18842558211081a1d4a3b3c51f0ecd29e64dd861694ef00842764a75809e035a3e6c43f02b21f32539c889098e12fc538c0f314df0fe42764a6d832a0a12535c11d0fc927d600a81be914300540de421b843600d23dec24f0f79029614880a48037093c00d43c58a7a0f123b6c5990ed916fe2df88a08e3b092438e42f785be0bda3dec1a50d1d174628e87bc878b0f142e8480b8baa202a01cc44f007107ce21281f2913f149444f47d18be21f424dfc53f13e9267614d89be86270c4c4ce413f83ce04fa4c8c213132128d620d8a3493cf05144f34a698762105c1da487190e200d24f0c04f13c1299e3c481990f612996037805494c700240b8890494c3092c30a4a5f901222b252ec4f7091a1ff44184a5b847a023c14c828894b3023c14e8522938b0b5c4e24a5789f62112152c07b054a09d252ac2d70c31294e150827094a3091442a4a098a3a2822527c14502f90dce31983730ad529360ec85b2949706441424a498012050c4824a478b1606f2522c5e51487188c1068a3c80ff002c03f4921924211a2520c8d30c4528fe26d8616923f13dc21d84db090e247c30b4a3d8a3a15b251dc5bd0a3e224c2a582d102a609c251cc14302f924461228910946f06fc0de8143030128d6195839294671894086848894630bc4311494b89ca186a291c28712960a2a1a3c523068d28be22e8614945b0a6c484498d88262632282c70d0eee14123eec45f0fb928ae3be877b0e0a1dac4338468945320e44a94a27810209da512c3d7097d1ee62c387b8864f0c9c30a4a2382521452510c32f0725287e1978394943b0a5c0da41b1851a06c41434a1b81aa0b3250cc5bd0a95285e2e28616942b184414d82868e771cec2174a1389a6185a508c7e10efe2272507c32906c5283606a84c4941722f43114a0989b61ef2503c32906bd219e19988670c2d281611f8614940701ec23e4a018a9a182413345d18ba20d442d88423066127fe17c89fd01de1f1a4fec29504e519963dd866493f70a244e7828693eb07642db40f784ea09c407b89f493f30ba4175802693ef090429a827504e215842b180f707f627d60fd802693e71be43c049f18a6a15924f7c3fd01f6009a4b2c44912c9225e37d84ab03ca1894206810900760374108864b0caa1efc33986330d5602fc11c86fc8fa3162c0cb857a8d83171444b42f785ae0b7417b86c10c8910ae18385130a2a10ac07187d093bb007c3a585c8937311444dc8884936b184c4ee4311876a26d41d840db8622036a4f6c0fb01e60b2a4f5c4ff0c4127a607880d693cf07bc0ed49e589ee144a3e4c343067a1f22102c187040a15b249cc29b05f224e24f1c29b051506be03181ae8feb025c14342d385a61fd22fac5370bea1a124f0c117013120362c58832835f0d0440681ae93bf0dc4492439d80220e72301c60306192776142828905fa02620d7c15f035e18243f949db8bb6188a1cec36d073921be041886e93b313fc31249d7888613c424449d589b622b24e9c4bf084a))) (q (q (ReplayFast.packedGroup 6 0x76c24a80330a1d046e08d802681a3045c068828d028e003a316c4bf009a13122bac6690b2e17a445c411b9306003a029c0ef0666014c21c861308a2117c43b836306c222242c485950046046c27787a9001e2c2c1af8287050a060c443879d00ae1eb43d985bd0c59046e2618a7510262c2a026c11b0099014e51780ef00a60eac1d185890b2a15d41aa835f0e2e26bc54c8b0a8e2f1c9c4d78b0b0e2e003c3ad828b028609d423c807d0ef22bca393c5090a161c7401a819b001d15d643b836311121314011877914ea046c00484950a1e00cc0d1828b06bf0a545854053866619a41af836100462a543bc8a750236014c2ba858b10b6142457280348aeb165c14685750e4e2c2a517ca910b2a2a445398355135e2c2c3f78295145e11e41394a918cd20d7c1fc84be945f12fc593803107b1283e39689a58eda1eca0bfc23f02fd24ae17f8245134910b61948a2e875316442ca835e858b155430a40ef85f203ba0bfc24b02fd0b0e11f8b2883e707cc43b41df858a131a077c1df01de15542168b110752003459282c290771e5446b87928587117400583d7058510b607783a9069a20ec2168b1e8ff31644585442d885a1fe241dc58301dd1fe60ef83a90016117449547678ed21ddc3114411852e21aa1d4c1df075203bc2ae859116160fe441d43a981de077c0f9c58f10f9072e11e8af682330a6443540ef83be03bc08c8121096e072c0f984250f7507ce07781df023212dc0e5812103e62a7c23c83f906be04843fc8595135e2c5458541f387f221dc507800d03e5046607781df07f208043b383a9082211e41a581188ff3073c01a853f0ff1046654f8451023217b42f582fd00690ee611e8b1482331d544c183b9023a0464007824900a91d9e1fc8a9106c903be3b380ef162e0d2c0ef84790b2a2c2c1fc87ef135e27f258bc1df07f203bc548c4510cd22a441af4b0b8d1e1e52548c00b058524ae19282c38586131a332c7310c7a1e8445687a481df0bc407781df0823222443b800b0586117426342c381e6046406b41df83be10443328b0b0aaa2c444958353162e0b0c20e800e8587114444282c310a924ae2088b0b0aaa2c4433281df1256048420e8a91069a003a548c92b024219942088b0b0aaa2c445918b2c925710445858665152224aa594c9f904ed2c2e5858b170cca2cbc598841d0822077c5948b170cd22cb2598c2ff0cc92cbe332841103be289458dc7dd001d2c2e332841103be22245858a0d12562c6c596cb2b084b109401a4b2b8b6216d430782c509892c6e10e87bb001d24ae25f84c30c1e0b142db46658cca2c6c1a981df162e10442aa8b1103e62c44495800e9637104433285551622077c58d8b25824207ce0f9803496371044332855503be28942c78b049257117c4958034960b2c8c58d835c9523163c591466585f6077c2088b25162e11445938a91001600d44dc8425009a2c143324a9183be10445928b1708a22a44594c34b001d2a4633484c501ae008c0108a07152519963328a9106bd2c9e22884bf098219a40268b04964b222458581cb006a2c1c25f81f3084a283c548c02515212c6e0128a92839708740e58a90961f22f44ed4b0d8fba2c6425f441d806a10745064a2f848a28ba506c45f1419231e3f78243118d20ee11e8295107609c23ffc7b30f361ec43c487a50f0614942ed83710ffd238621d88e088232c345878b1b0822163c2c18b1f85e22c7a587c1df160e2c342aa81df161d2c8e1f7832506b92c863f78276963f1ecc3cd87a50f62276c1b888bd113d2c762aa88dc963700c41ec8b0a961f185426084bf00a62c62586cb0f08a22c340ef8af301aa2c6425f876789de0bc4199876696330c94007485b8f5a1ecc3cd87a50f6216f442d4b15852a1c52586cb0f05e20ccc58684ef0ecf18943be872d0ecd2c365798119009a114425f83ef064a2c32587c1df11120bc458380ef097d2c1e22e845f001d03be27786250ef61dac3d087ad152e1eca026c04d01dd077e58781df160e2c5c553416d82da07f2587c1df160e2c5c01a821510562c5429a855d161d2c5e090811911092c5658a853f16212c560178b0708a200340048af301ae03bc0118b0d960a0d7a583c1df001a2c1c58685350aba2c5401a80d30242130c1ec83cf10852c5612582191627074c0a84b0d960e077c4448b0d02422a9a586c4c301a62a9a583c1df160e163c5864b11843a08542d94b0f848e0542426c6b910992c360ef800d06c6222458580230012035c26184c508ae143a583c00d06c20d7429a855d00460fbc5838b0b824204642614b07801200d441580d7042a1314309815083bf0be40ef8b07075600c42288009137203bc23e4b09848e2bdc03e816d004d03be07780d6960f077c583845112f12c1e01882f903be0034004835f0046035c4dc4b05875611f23d5c2331099077e00687ab03be0f1c421456d8a4a15b2581c45709211e763cf8ab10f392bde3f78799852a09c20efc03105f200cc12387ab0aba14d4006800905e2163c2c1835d0046009406b84c3098a13bc284842508722bdc0ef862502a21df40c187110f622ac43cc888b0f45210e2c7835c8f570be40188009001a0d8c01180d706c60094011836111120bc4199858909861314212860f15ee1eaa3c8c7a90f0f15343b6879102be1e1a3b3c7b30ece) (ReplayFast.packedGroup 6 0xc9426380f30016035c08882270696162c58587ef0589087e10f845103c2027c1fc82230b12281c479421f8446027c1fc821e844f16241b242238b060782100c7b10f121eb4458879283c3027c1fc81e10402087e1b1845d01da29ca100c1e10b1e2c8c04f83f901da0d7422e8a71098d078604f847501da0fe40f0821f04022c0a10fc1e10aaa0d4c488803083c30784199821f064a0ca41a5875f10b5087e04f8a9f07f203bc01887e7048a0b2416380d504d90786228835306c200c20bfc22d0fce07f207ac7e7059503b604f83f901da13b407d80f5097203bc0bf881906bd05fe11182c1044e05fc04f83f901da13b407d80f500420ca400684b501de24440f0821e8447027c1fc80ed0582089c27784c90666088c1b287ad0cca16244d24223869a160c1ec40ed896e027c54f84e908ea089c1a58329064612d407780ed02fe088c46e8495011e185413e82810032250458581b503ee09ea076c2c1013e12dc11384e907f203bc07645af8c7228622d6c7930f2a0b5c3ce40ed86960d4c076858b16161fbc1628941097b08f43d744b781de027c25c8a9f048a07c2160c227013e12dc194875e844f027c077803107f2089c4218362844f12e454f8227072607c2113c24b039a0b3a0bfc5090a1600d204fc17f064a117404f84be81db0ccc42d409f81de05fc160845d064a027c19481d3098a002c4f4877901da089c1afc603058a16541af42c58c060b142c5835e858b165c13dc22f05360c32113c353069a0034005832508ba13143bc802103c203b404f89e90b061d8c01a821f844e0c342fd821f04f60b12216c78d02be1e121f7c68d03150ea621d888a8747057c3c442c1885a05fa0f9c77d0a4a1ce442b41d388ba027c43b83a3006905fe1d480ef0062074c0bf83ef03e60b021f7c9bf097a0afa160c2c10b5a184425e85ae85830b041f782c1097a091416781d105ce009a1d4c1d3006203bc1d4855d8496244a1d5c0d5001d0ea60bf803101de16b425e82c90727093400742c1898a0b042db42bf84960eaa0bfc1f3097e0fbc1d482bf03a600c40f98ab703a203bc17282c7109605fc1c942bf8062074c0f98ab703a215542d9855d057e0e4e2fe81fc857f074c01881f3057e21520c7c18f043d074e0f980310e6225c404f83930c7a092c3c880ef06661ed42ca87a9058e074c01a850910b51ea63c883930f511ed63c8803103e61cc44b884c5019a0e4c31e824b01de0ccc2cb87a9058e073401383550f5a283c3b787b3152e1e823d4c33305a21e72398c0310c7a092c0f980ef0e62073417282c68f3f10ec4a8479d8f661e743d6479183e600c42aa8a610c791d8e277850907b11cc625f84c107de0334013463d83e600c458689710b5b2834007439383e60e4c01885890cd2283457d800e872700c40f983618aaa23ca0f9c4510ec6222422f80310f3e1d8c412845103e60d842ca845708720ccc3d487ad0f6a1e4439487310d9618f41c985ad04ae1e72412c4510ec616241b047638b061d8a3ffc6530b4d1d8e22f800f08ae11442c78b23006226fc32dcb0107b111de0e680268757076416741f3806203bc11f81f307560fe423c8a9f13f2246416143ab806207cc32d83ab08ee1d8c3348a0d0ffe003c228823f15fd204611f82e30f5d1ffe2cb87ff02d2003a3ffc4110b2d1e7e4df800e8ec715741ad82c28cb700c40f9845108fa01d432d8a9d11e5196e01881f308a203bc501847d00fa01d43b1879f07de2a5448783550b2e0b8c32d479f847e1e7a3b1c23f0aaa15741ad893f13f21d8a3cfc9f9004e1d8e163826d839a003a0f9c1f30f3e00c41b080ef0ec61654136479d8eda18e4449426d941a0d8c012802304da1e723dac7ad0a9a199426d87a084db08fc0be8a39028a0b1c13682848f472c4c01a479f8aba00c40778763141a163c1ae80230f3b08fc1718977144d1d8e11f83ef111227e42ae82c7104a0b0c06a87b5039a2c62261c0330ec509de0d0828481a31d6c4fd404f8c721522018c03107f2013c2ae858f0b2221f423c87950d1e231c5908241001d00c602785911616013c0188457163900c602780310aba16441ad81cb161500c602785830b1e00c40688b2306ba008c1ec84ef098609dc06b43d98f621ecc3cd87a111c21e921c9c7a313aa1e7a13bc45f097d045e168805704ed00c6068804f0b1e160c2c8803107b2045c1c987ff06661e723ffc45710211e764d789030ffd045e08f811709850346027855501a211444d840d1809e163c2aa80ef16462c142d885b7028e17ac554814d01a21e74146487787aa274a3cec11f09851e3e11e8a528e2f0aec15b8209039116b63c789d50f190e8e2d882170b6d05460b38150823718e452a405382e609c2027c053009e183c22888890ebd013e02783f907522c2c1fc83a900a617ec1fc8877153e11e44c1811b0b66184458a411b83de072a027c053009e027c1e788890cd20ea41d5811b0bfa16b4585847d00fa01d43f7802702da003a08dc053009e027c33483ab079e0ea4444847d161601f403a811a809f014c07783a307521654011802507de2a442628779009e002450a8a928aeb0b5c15d43a380a62a94029857507460eac38b8b2708fa18b41ea87270a1e12543adc04b001d1c9e29f8aa90b651c5e1b188890046009425f84c50b6216d43bc804f0a7e)) (q (ReplayFast.packedGroup 6 0x1ec439b877b013e17744ed840f0a35008e0118b0b01ae165c01187890f5a1e4c0b682b907fe11843d8851d072e1f9c39e877d0ef61cb43b5820102ba24bc2a8801f0da60d1418a86f704620be434641df848a11440ef8113065217ac2f6803501a607c41b243298976003c29e8ade83bf0c0417f803507aa17ac0ef85b4857311442778b0109320e9c04b8aa50d7d05b6011879301ae002c3d687b10a3a1e242cb83970f420ae434784db0f0e13b43ca879d07e21c143888739030e05b419487a50876105433584871042265c312810d13650ca622b8329001e0b1622b80d5049a0b1440d82cf0a16075c01a44bb8a7e092c48543f18e461dbc3be892f108a188400f86310bca1bd43df842f06e7041428b42b9801613bc3478b010f2a115c194875515ba044c007816d937e15741e787e682270934162402381ae002c3d687b10a3a1e242cb839700460ffc1f8878305721e541b9816d0f4a044c3be877b0f021cb439c876b0e4a05740c386b7045a19e4099c01f0c621bd4099422d8bc60ddc2b541338f7e10bc45341138fde1894178823d052a250c30182730266044c584802f0ec505b61ff87ef08a21264194831f08fe2a7c03a822d02da003a1b9c45116021264194847f00ea1d8400742b987fe08fc4fc86e115ba0f542f584bb1655008e06b800b0f5a1ec428e87890b2e0e5c3d084db0f0e1e443ca84ed0046195c15c87a5082a20c4422862104221cc215cc4ed0a3a1e1c26d839708ae0ca42858509006a17b4393800f006e1ea43be877b0f021ce43b587250d6e007c32486f50572178c33783728f53189417882950e39195e27683970cae1e9420a88450f51195e1cb875515a21ebc2f188450cae1df23d7c4ed0a3a1e1c26d87a90ef61e043b587250d6e007c37a82b88f5314743c384db0c4218942f287318dca1dbc3b9872d0e4a1cc215cc42f0a25008e3d880d70f5a1e243d085970a3a13b400587910f2a1e1c1cb84ef160213dc27d84fd08ae1e1415c8023079e131c53a83a68f0b13ec178861f0dca1dbc32bc739047a0a5451e818305090ae628e82b90bca282c0c342b98f7e195436c82b889db05742e3878485731a6c2cc863101b21adc16d84ed0ede1da426087390c8202dc32b81c905711e4611f82e30f221e7437087c7058e0f3c3c680d303ae14f411180348f3b1e841788add0c4a0f542f58415137e2cac2da87a501da2a3c40d479189de2c0422b83290eaa2b7437087c7079e1e323aac5eb08660e0c3aa478d937e0eaa3c5c6e1146217642f287bf0c62036401384ed13062c6a3c3c5c50c7a1e1631c8a3e8ef32a7c55c416d839e05b2194c53d07ae0ca23b1c1a305151cf631086250bb20bc439e435d86ba009a39ec3ff0fce1a342ae8611049a16c41eb800e87ff17341e7843506aa139c1ff44bb953e07442da84bb05991cc628a8513020a1944377842f06860f942a446e58d6e1b32370c9f9047e1a3616482c7019a1a3235fc4571606124c1c1837f012a1c9c0074187830e179451e468d83a2009a342c2df129519e626f8a168ccb0ccc46081e08cb707bc5274657800a06141bc856e8c7b0d0c2e2854883d3102c35f40e98c421dec329876b0efa1cb44678a190eda224c3f483e703d203a420489570d7d17f62ad86130649156e395876b14751216207848506320de2231c9ab0b5510b62ed87370ef6227c310836709de156a156c5bd0e561dac3298787143223dc449842d05a2169c23181c10dfa08c412b82ad0f160be41634281848a0be414045fb82be28622adc49916050c96329876b11ee0c943f444b995a20a1a24ac0751381117e3a3877e87e3127c1f8441d810e003a068c23d0aca09d4299853501a10fc622887b6874f125c1d3849281af12542e5853101ae10741f8856502f205c454983d708be003a25bc53111b9117e22f88dc86bb114403e835c896b0b5c11982b4835b061c0d6449587e2163c2c887b10f661e6c2ed84950f4a232c3f0877f1602188224ac295047a115c46e85330a6a155c0688aec88bb1b9433f441d8ab607821f8c7f901af035c2ea8697019a0f663f3839d848a20f21b2ca9f11090d8e20e87dc86c3093450d435f90c6188a1aeca9f09010ca61bf8330864b13241db84be858b03543ee81f10592131c54f80fb05830fc4276428183820b1a0fbc2a3157d035e06b85310b22002c0fb823f0aca05c414041f78a62088c13e80350aca034c37f87cf03ee05ec18082be83ef07dc0b7839305990a06583885484fb17b4342422387aa17ac2d840d78446035c277858f0f621e6c3d987a50bb623b4465426d85ba19e2111c0d709de142428587b10f662ac40c1824512222a6c5538a8881af163c06b8222844f11ec240807b0945088e3d8879b0f661e942ed81f383e62272077c5e50ca1035e2c780ef08a22444299853501ae087e5698a9a81df163c32d845701de0a5446e855710a104460aa8235030a195a077c58f0b22129c3d887a10f121e6c3d987930a4a176c26d82f901de1cdc39e87e10ed6194c37087250efe24bc51f861b13b618844c585c10b86043c17b801f03fe08243768a590b561afc3c1839d077d03be3d987b1013e21ec1b3818316062b9c25240ed804a29da06bca351092003a04fc7b1113e1eca018c45d006a034c263400b83c203b404f80ef0446087c01883f908ba) (q (ReplayFast.packedGroup 6 0x4e43c989c1092a01f4316827d079e009c499800f039e14fc1208150827319cc11987ab096a1bdc02480c1089a00a400281c8826f1894178829b0e3a044c007853d07ae1d7a089c2471495043e395876b0d82013a005c45109922a7c27384e90b9e08ac005810f0efa1dec39c876b04fa20ec0b988c70401043e2e786210c4a1764178898305361c74007853d07ae240206ac0230b2a1e6c01887b101ae1eb428e80ff01be1144087877d0ef61cb438887390ed619943608137022603543d282270dba222c1b487930bca111c49789930c9219143198651026a03f4007836309861f7206ac0df0f62035c3d6851d021e1df439c872d0cca04dc06a82c5001e05740b640d58046035c06f810f0ef61dac3d887ad0a3a1df439c872d0cca04dc08980d50bd617b401a812115e1035606b80df021e1ec43d6851d0efa1ce43968665026e04e400780d510362b72089c4c9153e186c2e7822b05a2059a087c0df08a200c4011859501ae188431285d905e205b406a824d02260b140f884c3153e0d8c087811f14ca128c18f416d89761144194800f0b9e24cc1eb8a9f1359058e41a80830306278a0aec2bf0bee034c15641398a7e07643f5824b127616cc1ea80210b761de43f8850b02a620ac3d1413788a20f5c13e80cd09d21312087c1e10cd226b449940df8b3200c406b80230b2a129c3d887ad0f361e8428e834101fe037c3c9810f0e1e1dec31086250bb204e43ca82f50f0e136c50488d70b8e1dbc09b870500ca11c209cc2f10f421e6c50483a90b761e941628328821f0d0428e872b0ed61fcc31e89930d0a056432286490dc6259c1e186fd046e18cc1b6832081bf1e842ca879b01be1c3c3bd83a90c4a1e9417887a9047a06c443f8905012e06440078a09006a14f42dd822281bf1e8428e85950f360d0439588090ed61fcc0a984db0c3611c4168805715e9031e0ac8716813f096c236404f862a1b92018c0d70046165425387b10f5a1e6c28e80310f6616f42ed804f0f42031c3c980df0f2a16b452a833f066e1dbc3b887690e721d1c3bb809f0b4a188c207845d077d037e3d980ef0f62176c28e879b05520af439b877b013e21ec311840f041a043c01686510d3a037a077c5bf0c72264a06fc5bd1356147c2d382df0e8a191439686c0818f1ec42ed84ef054205b2049c23d0509013e3d887b30f5a16f4504403189de008c0188451009e1e4c06f87950466024c54f8365144a12fc05b83cf07aa009c06380cb006a003c2f6822503aa063c15682f10b761af2049c7950f26114406b87ad0f62147401185950f36078c01085cf0456002c27d84fd01de1dbc39687390d8209f404984e1026d024e3b786a70ee613f427d8b0103c608cc16b84510f6213bc09b839f12c6249c02f812b00320a3c134864f02a602dc0da84c7103606540c88035146a024c00740ef89f61e4c3ca823309de20ec26484df110a1b9407780b7109a1dea06fc4ef0ef2173c0ef404f8062114427780230b2a035c0278a9f144a12fc54883cf06b9013e01184ef0062013c3ca845101ae1eb43d8851d0b2a1e6c0f180210b9e08ac0b9800b16021d4400c80df0ede1cb439c86c104fa05742ec813882bb1e143b34139804a260c463800e826f191436686510bca1d9a06fc6790d6e13f427d80ef0c8a1df432887390bca0ba451e404f82ba1de2018c0d70f5a1ec428e80230b2a1e6c3d083410062037c3c981371326171c02741378f2a08cc28e81370ede1cb438286f70d821fcc220843f02b218cc32484e500ca261a09bc79504660b5c1a0851d0c36138c09b854d0e521ccc36586ad08ca09a209bc6850c8a1a64336823305ae0d042cc851d094e0c940ac870112ce1bdc35d87170216262406040df80621e543d080230b2a1e6c06b87ad0f620694253824f068214743c384db1412171c09b80ef0ede1da439687050e72190406f4137868214743be877b0e5a1c1439c86b901bf1fcc2348163087e04dc09c8a3d0c3e104c55a810b01bd00c63d080230b2a1e6c06b87ad0f6200c43c983410a3a13ec27e878709b628241b085c70ede1cb438287cc86c314744c986850c8a19442f283610e6e1dec521436186821cac40487cc822f11c42348065112100c62ff823f004616543cd80d70f5a1e841a087b10a3a1e1c26d8a090b8e00c43be877b0e5a1c143b587f308e2186c0a9811682bb173c0ae40ef89f613f435b86e50c8a03bc311416783a20d840b343258682147434281590c8a259c37186cb046e18ac1b6865908160f0a018c4ef00622c0427d84fd08ae1e2c1e7878d098d0c7e228847a862b171c34542e98306287215ec76b0e56114427783250bb6177c542879681bf182c2208163026e04e451e861f0bca0af415a864b01be268215cc9930c890ab629f8223006a17b4393427d8a7a0f5c19888ab1201080646c8167801e059c0e781fc806314f41eb822304fa00c20a8c98302a21764540415d85d208ac0e8817303f9008e2ff80228237040c28b40238016035c3d687b10b2e129c01180e902361ecc580831f099223dc3b5842c81d31ec43d985db01d2188445e809e8237035c3d687b30b7a1e243d8815d0f2a08043c9811b1185080627787b10f66176c14a816d847a17f439b877b10f626544ed415d89de1ec43c487b30bb61474154815d055a0a542fe415d8f66) (ReplayFast.packedGroup 6 0x226a1f9c23d00a60fec1fe866705420fcc00681690a760a9430a844f13691a2e2c5822f036d199e03a845509010fce11e805307f60fcc007853908a60cc41c5866595a22b32029c2a112861fbc02943ed8bd214dc2e6860507da16c230fc1990b1616b22e4c385113116b629b88268afb14dc480452d85322562295c43d14f1123e27f8742820f2a7c08342118c42084431244458b2620fa216c3fb08f50c9e193855e865b2534196857c87eb170430b43c387c611a21a3c2f911e90c86409868e814f162c053431f888a14ac37e40f7847a03da124c48f023e086a111c06108d507b61e1862082e71ee41c681990b0e14bc2d6861f0492003c1238907064221e2033c45306a6120412d856480071dac404843d1396185c23481ed01ca0fa43228635003e198c369874b063e000c033825902e6088c37e4003800600f41a3431f901210f423483e90df60d0419a85c902e6019c01e803b0dfa167c18f4173901211a41f4882102e618aa1beca1110ad058e4d181628103297c387404b8e2a012c040436f89ee20c43fe80ac80a7014c013436d82f2009a1a4c1990ff50c261b6836f0f810c0e268842c8447148429585c882e7260411a85c90a5a1bf205ac52f10661ee417e87e4814f08bc441406d854e01b402b80a7048605cc13940a78b2a0a9c0368057002a02d40b48709014e0a9c0368057123a04bc1fa868b002a003c1a4822310560df43334223814e204a0b9c06d00ae029c153891d0606204a05ac0a7054e247413c8309044501b605a849d093e01b41b387a50f422c0426d848680db199403683f5054e00542ca822f037a088c0a181728ccb029c153891d102608f4181827287eb029c1538077026224720b9c2a7002a05cc0138015086a0ebc1a4800e816b029c2ee80b5014e005415380b100da16541538015045e10cc0de82230766050c1be800e816b04bc05a428380da003a05ac99d006902a609880b4814f165404580a9054e005405383f50bee00d41be80870cc9029e05482a7002a01b403b80a70d1a1d6c14183b106fa154401a468d801a1992141c75b06921fbc01382290505199e21883ae815302a41538015045e165411182830fde05a4043800f069200542ca84350cce0eba141c1bd05060c321fac2a7002a02d41d983b102620fd4345c7ef15d6009a333c2a7002a08bc0de823d1206021c0ca803506fa19960078169032206ea1aec79506ba1e4a301c6030f4119662c389a68caf175c30245798a5e160c2bc464f9442211c2af46478a761c52316c1ef03b9187e0cc8ae88c071e6c1a087ac8bff14bc54345fd8fda05d401345f7853e00542a845ed8b262aca2abc5850a5e155a2eec2a7126d0f9e0b889f087c70f9c1f185128ba716340db43ff82f2174a115c52707fd05ce1158173037d10a621488ae82df14d40b785608bb708ac0df81f90c0916fe09788ee8af71ecc2de87ac87230e4410d432b8b7e0cac10d408181021c5222fc45f0b5506760ce8034842f234c31041f183e20b3a109c213042e15ea2e7c1d10b9e16ca20dc5a508be188a194c41f08360ca210dc57d043615e22dfc41f083615e22d6c57b084615f22cbc5250b4d15d60fc81808aaf158c0fc855e8aab14cc46e455380c609a22a8c225032a06f228fc53514c1035e06b82cc835f182c0d744e3848a0bfc53644bb961e227a24ac08f10d9082e105861a84430884446448788762172238c02102f21fb20f8c1f103b911761228284885b04ac28a44138c4a188417885d90975104626d88090ed6219c4ea40858a620212207c8090ed61bf446c81c887ff11141ba88b687e3019426e846a878710f444b43a78bc2191a068c55501a10d8e1778362863f10f455d424984922a22175c2eb063d0d961bb885e81a314bc068436380421d5a0bfc02502fd0d8629285dc86bb08cc4e241118a52044219fc2330ae90ca629d88a4864b14bc54143218a6a24f218fc23d13fd0c560d0898e85d314fc49d41e987be07a2162c24115850af60198a8a84fb14bc405425b83f627ba126c23309b626ec46b4223854e27d210ac4f71229080601d871683fb07141f041e1888e22520efc17113ed07561fc855e83a7235c41c888e835f0a440d741cf8d4622fa0e4c2310c161f7c13941b18a3a0d040c7c22108d103462ab855301a105b61208a6282cf2a5c31c876482c71dbc30c415d82ea07f20a8c97f0f4904e60bb841081e303c40134137847a2a62087c53d07ae074a044c089001d041e31689c082031ce443d40e9807e01a206fc96715de18aa06bc2150591035639586a512d21bf203ec6991355011614d803182261c74007400b81ae129c018800b01d21eb2011c18305e2278a005c03101ae008c2ca80df08a21ec43d6879b0a3a03fc06a879500161e941b8804500fa1df43bd872d0e221ce43b586b9021e199436086dd091a0c5435b82270bca18c43c987bf020e1eaa03ec3710a3a03fc31282f1021e1c3c39b8163091901161b884c9153e078c022877d0ef61e0438887390ed61c9436e848d0c3614542f28101085501161b8851d01fe188431289290bca043c325870f0e42199c1838515008a04ac366400b81aa1e5401185950f3600c43d880d70f5a147407f80df08a211842cc84a70906002c09b877d0ef61cb439c876b0d72043c33286c1062a1adc32686350d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c2a9416b89320d6434680f882d3183c196413f845e0a9c450413b8192009a087c5ef0cc9041e04c86aa81cf0a940b48074818326bc1a58274816f172c2a240698fde11e201fc5370a8500a62028514801700a43b58a5505ae186c1f581eb0016138431a86b50cc6026c35282330f7a04ec14982650dfa1194074400b8ed6295416b861b07d6132401481eb0b76054c35c8233128a002c4e4892f0f42193434e87bd0f1204ec11786fd053606fc0db8019032206343d6857b02b2224c0878717006e0ab201dc29b0f2d002e00587a307461eb2014c233007e1dac16b861b14aa0fac352826900521504073803b13ba1c742b485bb11f60a3c034878300c60a443d0878914ce15c43bc406981361dac16b861b14aa0fac352823304d2039c01d86310d62041c47d403b8d4a08cc16b82690ed6186c0738a5511f61ae40f388150576042401d806909a6154c06086710d66041a034c6a504660b5c13486b90ed629540f382bb0076186c07388fb0f4202dc034865f0d62041e3de8292816f1dac52a85bb0052170c3d9853111d208cc35c881505e61a9416b826903ce0aec01d80b7021200fc02b88fb051e026c14880190f121a1c2c8861f027e05ac2af85510f620d4c37e85290a4e26bc3e080550802024401a403f80521a9411982d704d21dac30d8a5511f61ae4154843908ca00fc0f185c303ce0aec25487b30f421e9c2988106807f00fc232843901ce13241f58057051e18d4331806901360a443d08789045e1644240847d06a60d6c1ac89af003206fc0ba816b004e251425180cb012a0152014c6a504660b5c134876b0c36039c52a83eb0b7623ec35c857b0b3200a4232803f040201a414887ad0f12264c30f864d0f621a7415682b7067e1c5c3668005027a0ad42538944856b178c32286070d02295c1bb877d0e7215ca156c6350ce61e8421c84c9016e12a406087a701fa043c26089b9055a143c01a8095133908063b582d70c3629541f586b904661974331866d0c6a079c40a82bb05ea12a406040298d4a08cc16b82690ed6186c0738a5507d61bf401480590f5a148415c402984661dac52a857b0b321a9416b82690f5a1dac16b861b01ce29541f586b90466264c4c086350c9a19cc331869d04021c5c2698028827f183c309807502d60ad457e40298ed61a1416b861b14aa1ae4119846500ba1bf40608109096a1eac014813e8e3b1d643d846878b2208bc14d81be827707ac343813a856b07040a388eb056900a601480c08a8b14dc38e413b8a8a04ea23fc23d14b6273c4ac4479847a27f203fc34b00fe11fa23ac47908ea019a005c58300151e8e2c5800a8f3308f43cc479d8ed61a123cbc199036d168613b85a1050d1e46037847e8f1b0d5c1da41af84961852052c1af0149020604080ac8f17184429d8539001e191a3c2c36712491c762f485b284eb184c23d406780ce05e4430847f04e60d4c120406784ea019c13c420180d2000410046d3849622ca033c61100ce09022ebc5350e39158e2b185670a6a14cc34b85d705ce0324369456f8a72025222ec2f908b912763bd82148007134c001446388c620a21d6c37f0759083e2b7820f0ad502c603780b088330a6c24e8015092a17dc45d8459025e258420c803489af135c49647158b162034117846d0a7213d2236c58b08d90bf617e87148ef3006452347678b3a12aa3b1c1c307c11d8600c88808a0f141c51944b9847a12e23afcad108a91d5e42285e3138d1d5653582848e9705642a647438b1608bc39ec3dd0c0905ce17881728e631a34546411d823a0022393c14302f503de07b813903be1c76299800e89e3133c27888db13bd176e0ac85db13011c4e082812c8dd7041428a46bf89fa288a355c587016a28b2001c8090006254a2edc6070c1603522dbc6ab0a9615240ac85b68ba714e429d875a8afb126454640c38122030c02a4575873211a224ac247092914b62f4857c88ab08f4296409995c626ba03ac4530131003e03a800e8193032400740c38186003a067c0cf001d025604a800e80d701ac007406f80de003a04cc455001d0146028800e806f00dc0074009801202622b2c16b036a06dc2c98018820f041c4cd897b001d0e4e26d888c8197032c007410788a20f5c1a981068497092c1c9414b8c220a240a589fa823301ec08c44f7899e1afa183c0290056179a17bc4f709b6275438088090e0a1ddc390876f0c4a0844183861b09f20bda131c84104c5140e567857e88db06642bf440b89e624521d2c3710e26222a195c5390655015602a800e829b03cc4f682c9029a0772048c091001d07a620581c70d3a1bac016850303d10c2e1858604864f0d4c2b242618d961ca438087f304c211b2121c9f30959021e0438a9b064e003a120c2410486003a038c071001d0e861d08af8830306642c58909157a04745358acf153a14ec2bf8095010e0e9456280190bb606040dd43a58332162c2bf8aa1006a08942a885d3074a15d43024715853e2b82384c00d0a76253237ac459116516de317833b0c61116e307841f8b66107c2db445988b6116400746e58536207a370c7c515791b4e49582c88d7f13cc468407380e6003a35eca2914251aee267874912351a8e293895e8d1b1154229800f0c1e0d642f643ad86960eb2333c5610abe05e440e41f983f205f21fdc95309a6) (ReplayFast.packedGroup 6 0x189219ac3350ae1135e30584d705be1da410b86c70ecd090e30584f304861882237c5b90e010bfe2a0857a815713cc21e89508113115c055850d05fe17c40448a7a85ab1a9c4b5863108de0b540ac85108a1b137c266803489bb0a3c14889590f0511be03287050d4e11bc2a382d48447137411144c38106023c33587a4809b0e3402684c4856f1ecc3d881a7056e08521c5c2450f661e9410a87b111e614ec29c83ab03e2130c26040bd8df602f41de84aa817b1bec37e81e5047202f202dc05b13790a661c58578850714ec29c823d0532107455e82828a171eec1da42838a5e0a0a281c53b033e1d52275c1970a05086652d821908a907b627f81ec808f182c02340fb804203ea09dc18b02750bee30882fa827314cc09c44a7894e13aa284c4a70a19131626287a6898313043d343ab87561e9a065c0cb0f4d0f461e887a689cf139c3d344e989d21e9a066c0cd0f4d034e06987a687970f2c3d344df8a161e9a1eac3d50f4d133628487a6878f0f1c3d343d787ae1e9a1e7c3cf0f4d131e58387a688af115c3d3445188a21e9a021c4df008507b622181ec88a700342b742d9810a158a027c679009d09d616c854484b7184412d41e78466079a0a6c58904e901fe229807e81f703ec0a64181935e06020b3c5bd02cd01ae22c806a895316442fe40c3935e030a23fc29908fd10662ca841885f714bc32340bf85f602fa09cc24102710876568821c876b14f41da4475889e12a20dec58903790ece2c683b288e711cc23a44bf889e15f21d6c499075912e614a84b8893f14bc3c5446d8bde172205ac58701690a7e29a85ec83d70a7c0f540e1889e03821d0c52f0cb10c8e19183a083432b3c0d041eb811e077c22c81ea871b12fc3d341eb83322af41458611135e0e3456c81eb092d0cbe26387a68343162c0cc846d15d220cc1978611030103e61328359093e1a3407c86968113184429d81a10a720222258c5330a6a0252044c095051901ae044806a854f0a1414a829b0d1d06e60dc82a700310c864ce82fb0641042e10888e2808f12ac258810b008d010e2e28ac70d761c843494041928e110c02180410c1a1be4256448f802206aa004c29d001111f611b8314885b092c290413b8b6604ec2d8406b80d601521d8c49f07610ae615c84cd095d0a0e3088282885713ec07f44058d7e10aa1fec1450c59071e23e81c687770ff4216410382061b0a1c7c48f13b10c561de83bb0f9509fe11e8289149227ea0c5c53f149904f60c5813d000a0f82055c08f048a258424b838d071e25641468907015609fc0678314827314d42978405083a0a6409c4557800e19da1f1c3e306890c9e29983268aa308dc31941d98b6216cc0ec813b0739143e39e85b088b705c44e14093852a024a212c45903b2116a1a7c097092d0af62c98612843b0a7412285a083d7087409084248277075c0e881eb006a0f2415e813a85c3171431840b190d6154403a834f0a1d02a6487827a8117127c054808b093e1654058408b825e022a12ec54b04ba1862072c0e505c10c962c985310e61091e1c38459092d02662978247064a026430a42478b0a14bc1ac8557047a091c4ad45578a5e1854192c68d06b2155c2c288750c021c9c192852f0bf220fa300c35900ea05c443a45f78bd21812287c0750a1d083e28e8835041e0fba21bc7230ede1df447885130c2e186c21b83e51545099624f8264816302c42fb8034861b1804186461382ea06321fac4df07e9177610886c28bab012c25c42838a7614e4141864686830d043b245b98d8e07922bbc4f30eee1b1c312821114ae12b408486c28007018c00145598eee1b1c4cc454585b61b320f6c70f0e2220243be88ad08d60cf40f64521819e0b22203c4070a4104e609c89fa8287050c0d141d58baa075223ec69b0f7d10c61ee85b4876b0e2448640a980f202a21d9c29b0132066456a426586b223a43078264870b183c23e434b8e5615320fac595086a0ed2054c2a7015106f61c28433076506ee2a283788117022c2ee40b1802a0a7c218802714d20d2c0dd8191083a02c20ddc1bb03ea06f2218c35508620ed212dc5330a6a183c34b855900e60324240825b059115c631582ba87df0fbc32a456f8a5e253c2b04567932216d42bb89cc8aa71bec38740a39292028c1814249905e1f0c40085890bde09222a8c1430239151636c8654823b091c08e4543935e02544fd43b186b20ec41da8417143e0c44546452980ea1202293c44f11b91486328896e8a1f003c23e44d18a6e17cc2dc44b5806600bc1c844b389020d6c3f740e78c26039a0b4c075089e067c0b444a980ea064c384427f935e09fc02a44958042195c0fa87ec86db113c03d82990936019a07bc591052e03da0e5c36d0395121e3078aab00e911964348acf14f600d2202c5330a6a0a0a1d1c57b0c2d0d2644987ac865b0c6c31242bb8b86170432242b9896612bc4b284d10c910ade45e8836856b141c46a84f8855b0dc4243411d8512047414242a58a7214ec53f42a1870e163414d83490dc2228c2b74275920609ce567887083bf0a7c24a417782ee1e3c150859102ee08bc0df81df0fde0bbc2ea87ed0ace14cc576835705060062070c49901c1099629a85330f21080611e8199159a0a5c5658a6b0ba609ca0f5c1d903a2033c06283cd004d079e46b82d70ede)) (q (ReplayFast.packedGroup 6 0x1863f1808080030bfc3d687b30b76170c2e080010f2a019c0d3806111d201cc3cd859100d21a3c29387a480c31ec403081770f26002c3bd891513b62c0417884b11429018634786110c1e04e4030820280e705fc2af835b00e61a3c1208667052a250a039c7b102ee12a43c980d9001618c43bd89db14ae19fa034c1f30f61019e297809904fa160c0bf806708ea08bc254800500e601a427a87b880d3160c002852f10d21f44061803480cf25d43ca806702e21a3a033c58302fe09f43ca868f001e01a2000c2ff0f5a16ec000852f04fa160c4ba87e702fe00dc4348add018a019c23240c592ea160c0b78145033a009c06282ca80cf00bc06783fd059500de04c827d0b0605fc3f389750b0614bc17c84b508a60ff416580cf01922b3c1c880270af2105c24a400185fe1eb401e87b30b761ec40d3812508a200043d28b01006e2044033823f040500de10a877b0ca61dac3be87390b82170c3d685bb0f2624bc18f895105761a2437181e1006e149443d822d031204f201bc447042a1e04392877d0e721dec292885702b606143cd8141105209940e1837702661e0a000c7b10b82170c2dd8483000205e43c440018f62149415484610b7605dc2c8879302fe092c0008005006e0eac0e3877d0ef606a437b41c788a218844ed84ef05e2130416484e70fcd06a629285c10b861dac329892f057618d434c844d063a0c6423140058a6a23f2000c7930b82170c23085bb0e6e1dac3ac892f038e0aec00080050d0105e624184510a4a05e43f086c908c2071c00080050351071e3f0877f0c4213f452b89db0e6e194c29282a90392071c18e85aa82f321ec0c182f9048a05e447941c988a2149415487370fc21dac329877f0c42276c52b84ef09fa071c2d583e1076e1bb41c6801f00ce24bc3c941c78412071a0d4c525089a155c34186e9030a19bc558873709fa13ec32987630f7d04963d884f308161df43bd87810e721c943ac86a30886112c3d281250f1219bc31589d105760c0c3c14125899e1ec4205877b0ed6186c168812482ff14cc1a9855e824b1e0439284cf09e6145409282f904f505e6258828c81ef131c45a40df8dea2c02068c795046603dc3c940bd87560b3a043c457116501c61f283eb07d2279438188ac807b182c30487b3007a026c03887a1010e1e5411d85c30b82136c0bc80df0f4a2c0405e870f0e421dec06889d681bf136c1198793053a115417884f301be18920bcc7a109b608cc3c9829d0476026c30586090462103c06f870f0e4224a4261898b026e115410c84570a1a296c48182f11592276c3d841378c161e94580810b0911021e03887a1007a0bfc3d687b30b76136c4e887a505f20a7411880df042a1ec410e852f0b0611b41438453010d037e30586090efa1dec382876b081e11ac30d82590f250346108898b0a0e238a038c03d0c160bfc3d687b30b76034406f813710221e4c11a823713a21e9458085c3099e01c209bc2310f2a08cc14e8793136e01ec3f782c506b614a206fc0d105fe1eb401e823108a2037c3ca8233053a1e4c4db807b0965037e22880d1007a026c4088793046a08dc1cf89d105f20e2c3be877b0e221dac3d282ff0f5a1ecc2dd892f04ca0aec3cd83690c55034601e823105fe1eb42dd80d109ce07bc3ca813704661e4a068c03d05fe1eb42dd80d10f2a08cc14e879308e604e424388dc81a3132401e860b05fe1eb43d985bb10221e4c11a823713a21e9458085c300e3099426b879b05760c5431584ab0aa60da2033c4e709d2009c0bc817f039a0b0c193800e80a313cc21b403d8c16182411882ff0f5a1ecc2dd81a9052a014426480610f4205b401e88b50f6205dc20780810ef62c0448a4061852a03dc4a1847303960fdc13e848707ce020446e848701ee005c14a85330bae034423c80670616128c1d784230729014614a82310b76117c030860f007a250c03a8aad039500f6307824f0f061e840b684590f4a2c04250803d0b06104421b872114f900f60b684590f4a1e842dd860f10b2005c3c487830f6209fc01e80510f360d342c7831080c316ec118845f052a182445a87b102ee1e2400b82030f4205b4040806103961fbc06c82eb08f2072415d879500e21c0411c830f01bd020645a85550a8501863d087830f4a2c04250803d0f36163c21a878c807b182c30483a5055a0dc40c28061007a0cd40404203852a080a22fc295099e136c3d084510407250c0e5835b090211ec2eb88e90a4e128a0d4c60904620bfc3d687b30f2608cc3ca82f90352080c26784db0f42114429d83d9098a0b3c260827d076e070427787b1034e117c48a420383521e4c119879505f21e0c30582ff0f5a1ecc2908203111a1e84228853b073a0f6426082d104fa13bc0d382168a771144411848106a6147c1d5420384661e5430482310e02202438287770e821c843b786bf0c360e9c1688621058e13bc58081c108ae16ac1db838c83531e4c119879505f21e0c30582ff0f5a1ecc264853b0f420e4c380870710121c143bb863b0e421dbc4c586bf0c361a141d382d104a2095c15d8623073a1944487820d040609ec0d487888a7713243c982330f2a1e0c11885bb0a4207be17c84e709d21f9c1ec8027058e07bc0e683270755148611b82350466170c30584f309ae0c5425586fb0e421dec35f898b0bba) (q (ReplayFast.packedGroup 6 0x185a009c7ad072e1ec400987890536147426d815108321e0c031801d040e082c110817305ae10e4014c79511e60be429e8030803b0a6c28e84db0c1608cc11a8237013e1e5439087370ef60be44c586bf148a06e401840138a3a136c276815f0f0e007410380d50c9218c434887210e6e1dec321869f0de208144c581ab00521efc0948012803b182c11a8237003a26f447c41f98f2607e40c0878882e7136c3d680010f6625f40b9816714f211043e44181853606020fcc7ad02be0e5c26d87ad034200044be83a30ede1da43b9872d0e0a1a9c3bb87250a9e0cf41a184db03f2099c2338a7883f3182c0d6888d07e219f437987130051068601f81f90f4a07b40fd40a7814e00640cc82fd034106061d98539030104d62f48134842708cc4e8879483ff182c1298255101d045e17c8794803b08d4305801d0d0a139403281ff022d081e16f84e500ca082a0ffc2df09ca07fc23541179072045a0ffc70b0e0a1ab43b7826b0a8e18720a8c7a508761ec428e8365013e1c3c39b877b0a0e291432881ff02a21b2c3b7872913261a1431e864483ff10ec28e8235046e26cc3e0848b041e0cf4471815f0e5e1a5204fc72b10121dac2ed86fd13261a1404f41558b760b440aa839c83fb0334499815483f717a429b81f90f0a22620fcc5e90a6e162444c85ad0702067c4d784c70fad07d611781f1853607ac3b041e99316144c28a8407003a237a0eecad10111050e10c814314b5063e0c781cf95a216820c7c5370cb6107c0c781f8839b03f436141c9887a132c2ac41c787ae0cba0e1c4ff13ae21bc31441bb8ba60e120dcc30f0f81036e1d480db06f506de2f485fe836b13641e1408788ae021c01e89af09be025c40b409f846e26f404f854c8367140420484aa835f032c2604071898e01c20d6c2350aa106a6334804c833b0f3c262815582aa034c552418d819a0634240847b00f2128a0c7c32909a10636262897109810476279851281cf113c03a80e7032204720c5c1831562299a0b5c19f0239038624c844f13520d640708593064a05ac14f84c9000212fc34b8533031a0af43ad8027092610d40fa84ef036618142ec88d08313182c15984ac801b0f541c64009801a092c17c819f050a00241464185801a00cc1e281dc82f300043d987b1034e2454292856d113e1d5c2d2859709fa081c18b81ba82e715ec3d687b30b5e28fa0b8c5a90b4e177c1df416f836a06dc2ca801882bb0904557800e82b7134c2954155819a051417483aa828b0f5c29e85b0828319e431c86c0827b0f5456e413984520b940e8815c826b17d429b818b0b620f541eb83cf15ba00d43f3842c824b14dc2f98124826716c42e783cf004d04c631084290a2504be0ac81e882471cac3b5825c81e31a5c09882e70619023609785bf011a07ec0788122824b0f542d84111878e0e3207bc52f10d1037e2c98099002a0ec2067cadd059102ee26a80bb08de11a2044c27710f20a1a039c8570f3501c61d584c0807b14bc2c18464800f132c21e822080030bfc3d685bb000e01c43c9803d000205c44ba403d80e208f43c9400185fe00f43d980010f42001c038879300e616ec3d6852f0b06157c1998088818b086c04b84b88113037c37a87a5087622b4062870080e71eb42dd84cb12ea05c407b4071800e0bfc3d685830a5e1ecc01e800100e61e5403887a1011210e421e80ab035d02f61258035033a084c05e40ab8d8a137c23240898f5a160c2978071011213bc27986c508ae06ba044c0710f42031438080ab0efa1dec37b86fb0b3e136c3d6858301121e82055c0c50e021eb42c187a10c42166c2ce860d0df2136c044c88d095602243c140718f421e94580843b00e20314380871f09b622b4055831b0a2613e43108211080e0e642cd88b6818b1ddc365859b0c4101ce00d82ff0f5a001c00087a1007a1ecc03981730f4a2c0421d87ad0b760e843c985870a5e157c19984db0636063c2cd889c816b08bc0dc868a80e716ec3d6807307421e4c2c3852f0f42136c0558869006a02d40cc809713c502ae3d28b01065901ce2c3852f0be2065c112857f0c0a0c8c2af40118b220012003c2ff0f5a00f4000800700221ecc3d087b100ce115c039824505f20a6c14384e3022612c404b80950a1a07c401a83d1019a0e241c68a6f066101ce3ca82ff0f5a00f4000800700221ecc3d88525034e1e8426d81770f2620ec12682d70ee2110421f821714821d1c27e84fb00c30bcc31b87c10dda07f2008c7b30f6202ac3d0400780c21e543c487b30f62069c00087a1007a0bfc3d682f9048a019c0398007156210e43d68183051a12c430a40078f4210fc220879509fa13ec4ae80070d86276c080877c800f1e8422084fb087e13f44ae84ef0872019c4e88783048a0be40ff80c5000e0e5c00884a510f6124c248873f09620d9c31f8a0509761e4c26e81ac818b070410482c705a2136c52040078f3613bc21e843f088210e429280c510521cdc32985ab07c20edc376832f000e034c09a803507560e0c2998934818b13bc21f8441087209141b38485043e1b5c502862f0f26044426e8155039d01ce29289510dee1bf427e84fb0efa1cdc4ed83610d85019e3d28b010f3d01863d9803d00021e8417f87ad0d1e0a543d8823d0a4a019c3be840b122a2c0422b806080cf08f40a886f70872) (ReplayFast.packedGroup 6 0x7e4c98679125e18c2009c0130f4a2c043c987ad000e007c2b481270f2a00b401387b3016a00263d68793000e1e942b4802d004e1ecc077897d069219e4497864500121df43bd872d02e62862004c7ad0cf21e4c00387a50ad200b401387b301de24bc32286e312360d24168897d0c4a188417883a701fa0074122839d00121e2416383ab0bf6070418787290e8205c2013c599008e1da43bb862508260bc403a8027099e110c0b2402d8ad21eb42dd80010b7a04d429b85e9099e110c2d883b709561c6437d86f90e221dec3b982110c4224bc0e8874f131a179a00fc79308c21ec401682a9003e03743d981a7042a13dc3bd84510ed6040206ec2a9008e1da43bb862508260bc403a8027099e0372023c6171236132407a401f8552000402387690eee189420982f100ea007c01384e101bb110c2bb4047800224bc0e885c50b8e0aa423082f9003e1df438880d9099e277c023861a81b311440f1401f8b8a171c32285bd0552295c10884130ca201d4082802709e2007a016c7930f2a00b42de80e8818f002c3bd813d0c4902e612286e5017e21e2015c02b02521cec28b401f83a213cc26785c50b8e295c108873b003e1efc38f837280531c8c3be8a5704220372009c7ad000e02e43d8801300021ecc09787930f5a00a405ac76f0e5a17ec00e878880531eb43c980ef000e19e447b892f1236193426486a1016a2864399863f00521e6c00e89d10f12123c3c140b5889e054c0af87890b16060405a819703261434260838d00e2034c1954013800e1eb405c87b10f2600fc0a880c7099e13cc08d891b158e1dbc3b4877b00261cb43cd87b10bd2166431281650c0e152c0b1815f01b21e2429689330e850596363840d021212b20b1c72d0d82152c2a4864902b20cdc4b281ad0ded046e26785e9007e14dc3d685bb023604ec2d88789076e057c1ce82d104c6186c305874882a3001c3d680b90f6204be3ca8127803a1a3a08dc22f0b16054205cc44f0f2615a428e80b900021ecc0d380ef01d204043b787710ed21cb439c87470eee1db42a587e90b2e29140978620820313dc077851d0cf223dc49784c90c9a18c434e80eb09de13ec27e838d0f7e0edc20d87e9041a04043a240eb922a2ac43bd89ab0ffd03a628e823300160b5c40387370ef6058c3ab887b148a24a40ac83ee81731474227879308c2166401682a9018e13cc0748ac7123613dc3bd876f0ed21dd42f185e50c4a1cb4009854b0a92056408d80b901d5046e48d87690d8e0f7c19d86bb0572112c08487c081d719244b281ba81d313cc15485990a3a03a43b787690eea1ce43bb8757148a189400f80b98d860b7c2678127017203ac02f81aa803f13cc3bb86250d8e17142e384cf003e074437687bf021207842bb40e98b76133c2b4861b05a20be412289d1073a1574163890f03ae09ec0d1828d15b60254552850b0069011e31a86730c9213cc28e80470e421cdc3bd8757148a0376312873b02361efa023c6d10a3a1cac02386a30dfa0d143a58964808f1bec352872b008e096412b83131401031e227802703fa2b7426681b0805b14743c987950466002c16b87370ef61d5c52289290caa00b43df86610d3a0674063861906ba058c3b7876902ca1bdc320833f01ba03a2063c2d70466171c0e8892f09c21da410582630c820374063419d8f261e5416b819d03a218641ae81630ede01640b0872d0b6d07462e382e0833b0b5c11984e100be082a09ec2f1008903d622881fd004e04f42624027833a07f43f380f505920744125802707ae13a4262417382b205ca0f1c1fd033a0f620f0c449099e0f04257419d89ce17340ce41bb899e15da0dcc4ef065d035e0fe82c901ae2b7428681b187aa0cba0c0c58b04921f0c1c38801054a13ac28641358b7604d42bd417384ae078437e415587ba16c20a8c5bb0af617dc2f483ed0daa2192052c70d0eee110c27f89eb0a0a141c1088752813f10b401a40298492200424c81ba803b0604053401385ba05844d1400780261e8426d87930f5a00743d8851d000e1e6c3018a0903fe09840a885c70b8a110421f80a5034a00a43c1829313a21ac43ca883b05aa1dba014c51d0856136c03189870e021c1c40487770e6a1f6c3908a450fe61afc0ac87c0800f00743d880130f421e4c3d68151000e10640b9400789060e5c3d687b10a3a0a3c26d87930f060a443c4822f013e001c110845702aa00a421f84410f06147426d800b03ce1c8439b877b02a6056435f898b02de14443e081830dae17940d0c3790ae5055626d83a30ede1dc43b487390e8e1ddc0bc41518a3a136c58087a5087610541b2824d0c4a084415a86c2803b1e843d6801d0c0606e200ec013051e1e8426d87930f5a06043c482910f06068400d83a30f2a1dbc40f87110985004e3d080130f361e4c3d681e30f62054450485c70a3a1e1c26d80a5003a081c0d881550c8a1e0c4b389d102b20b4c3ca401d842600743c141e38f42004c30187ad03731e6c3c982f70f4a0294053c29b014d02963c4801b014a1e540d5c9d10f05004e00987a082e7274400d879480271e4c0fc801282ab136c04d806304160b4416b879505f20356054839c813f0a6c117859509b61e4c3d6860b046608d411b8795013e0e4c23483f10f0626f400a81e3146d027e38087050aee1dbc1d1861b02aa)))) (q (q (ReplayFast.packedGroup 6 0x1e4c3d8801500361e0c14887890032001405a87a101a2018c01d40058f62005400d801909e6133c3c980130f060a443c4879510760b5c3b782170e0a069c4aa80050f410066009828f0f261e0c1488789045e033422c859101961e5401787a109b6079c0a9816f037e065400c850d0156125c10f8097012a00d41e8805c805f002c3bd892914ae0b5c11987830906118400280e10f66000400c852513b6186434382f105e61dbc0a980450caa1a9c37b8269061e016433a401b802a1ec43c98013005e026c4e8879500361c6c00581a505e60bd43bd829314ae1944357402f851e2744067879500d6006a00ac7b10f26004c14780070f5a147400a878305221e2401784f3007201243cd842b028201c412280b908ba00f40c580730f6501c627984cf0f061e4c3ca883b0e3608cc16b839b0ede0bcc17a812b01421a9c328864502c209a2024c595015612641d687f711ce10cc0384039808a031c08b402f8f26004c3c182910f12113c2308483005e1e6c01c879505f202e40648045099a0f443f384e7071900e628e842b0466002c16b87370ef6291449487bf0c961a6c00f876f0ed21a9c37b8641133e083c1f7830910f60164024826902c21c5a017c0ab0932239c28680bf135e0304274807e802b113c147809b011e258c24d88c5073e10840698509005e045409080b3015e00e44ac828b0806148c00a8079048a05240d28a35094e062c01283bb15261eca069c9630a1a033e04789d106421e52066c1910ac9032e17c80ce817b172c552860481570dfc1c18ad100890236005877b0e420e6c08281e880d7077c22c822f0b22023c2868497011a2b442118389082e26bc3028697019601aa046c41903be1164047850d092e28d41178591008a100c1c4838d006a193c0ea808c80e714f455283d312020b9c0644071812e142202ec37f126900f618087f48077254c3808741087a1ec43d98001034e14941fd86cb0b4a0b7416f823508f9000e404800312a500de1ab834d0fce0f6402380cd08ee0eaa009c037007a1e8421e84f3099e1e4c02e80130076034c3d9800100e228fc27b8ac70d7608d411b87690bbe17843bd83bd0f821b1c312810903c900ee01b805d127200ea038c43d09e61ecc00084f702b6168c35d403b899e00ea01ec0370026017427984cf00e21a3c06987b3000213dc56385df0bc21c843bd8625007a1e9427c86c2807b073401e4037806e1e8426d8793002601742c1852f01561a3c3ca80d300e600043d28b01147e10ec48f876f0ed21dcc38287110eee1c944ea888f0a0e084447f81e881571e8426d8939007708bc3c980130b061e541698153007500de009805d01561a3c06980370f2902ae038801280e721a40558add017a00bc26f8072806f026422880d5006e1a5c274818c81ab160c29780ab0da5034e05b86ff12e501ce434845715ba00d4069832f098203ec16040718132029a02ec01300e2017434787930f42136c3d880db09b61e542a080d50efa1dec3c087050ed61e743928a3f0c360b4416e807281ab1e5426d87b1013f295c06a843d09e615dc31282110e3e1bac361405d80e21e8426d87b10f26004c02e82a9013e036e3d98001034e149451f835f0ee21da43a387770b4e295c48a82090a35027e3d880618b9614c411784db0b22150406887a5160210ec030877d0f020c6c38287110e4a08d411b89d5036a036a030c2a9013e04c40dd871e80bb136c3d88793002616443ca883b04660b5c00582d30ede1dc4105877b02a61d1c02e892914ae214c3d981a70a4a102c4ed898500c101ce2cc89dd07ca0fa4289846909de10e421e807281ab14c42e5809f85f2027c0fe85d907b20afc31083cf098e06e204fc1fd057e16cc2d88133028a075c1ea82e7013d03462e581390a620be405c80c9008a109420f81850fcd033e22b86e50172032402284b10fce0f441c483510661032617c89d101a901ce0fe832f07ae0f5412580ce80e3004c3c980d10d1e1e543d880710f4a2c0403e87b30002069c10a852509ee1df4089873900e501f629885cb01d623a43be879b0e221ce44ef86dd01ea1764274813280e31e543d8879302021ecc00081a70a4a01c43be877b0e721dac329856d04da032403e85a680e31e5427b844f0026276c178807081d7172c298862101fa1892068c7b101a20aa408d87a5160203a43d98001034e0854292877b0ed609b4064869901d5046e05a80d0819324bc1fa80c881a308bc2c887b10f2a002c3bd80d10f4a085444e87b30bb214c42e58605088a0552068c79500161dec49487b114ae0b5c0688461090600143d980010a4a245420589db14aa0bc4179876f073e18dc35386f7008a23941878676800b113c2c885310b960214002817f06b6031c25484ef09e613a40d741138b1e0d64228851f12b6184429982d907561bfc0bd82e5059901c6038825b11e501c64e882f9048a113c479897903de14cc25880710a760d1c48b850c8203004c2278a5081fb104c17885d90b9e04ec0bd8327127e092c17382c881df14c42e588e90a1d0326136864480ab091417c829b0b2203c4002817f00ea10740378a1500aa157c064835b095103a62c885310b960214002817f06b612a406483d8816b091417c829b0b22113c4e8803109c6044c42a817f12621a5c173827b121e0b2a023c2f91191) (ReplayFast.packedGroup 6 0x1ecc00081a70746276c3b882f10e8e0b1c0e08596801f001c006c09500d20be41ce80a9008d001e3ca87b10f5a147400387a109b6003c3c484ed001a1e94580843b082a001437b8365125208443828711047608e419c8223026d00363d887ad001e001c3d084db090600343d983a30ede1dc43b487390e8e1ddc2e88178801b01f4039800d016a015456880b10336012a007c0070f42136c3ca87ad0f62003c3cd8a09000200443d28b010fa9004603980bf00aa00362f5800c801f1e8426d87b10f5a14740368783001e1e94580843b082a001437b8625013a0aac466400f872e01f403987b10f5a147424180ab017e143402a84010866004c3d98001034e0e8c467835f0ede13f417882f30e7200c443f8637061e060c36d81a0800f1e543d8800f0f621eb403e8073000e1ecc0d3809f0e6e1dec51e801113b5003e228807d00e6014c273800f002a00cc05f850d0222015200ac7ad0f3601cc28e809b00b2029c1cf87a5012e054c1b8833306960052007c07d00da003a069c15712ca1b2a068c53700d20762067c1d10f7d011e03480470cb602e200ec0a7003a02240f5819f02f9031e06386f48007050c00140cd87ce000a065c0e7000503261418002818f116c00140938126000a002c005086d03161ff8002818711e400140c182ee000a05ec47f000502e63cc8002816b1d7c00140b3897a000a058c4b9000502be24f8002814f0464001405380a6000a036c06d0005012e025800281430bec001409f8ab6000a04bc22700050256408800281230ee4001408d8fde000a045c16d0005022652d800281030014551407f85d6000a03ec295000501ee177800280f301ec001407780ee000a03ac7c7000501ce11e800280e309c4001406f84f2000a035c23f000501a6171800280cf0bb40014065852e000a031c2a300050186001845705c608fc06b4021800608f40e5802103ed00ee001823d0b160664182803a808b000c0cc86651542011202fc003047a077202ec58b054207d2022c00307e60112016c02d000501364c8816e8067000c11e80e700a6139c00784a3044e06a4058400f800608f402984e701ce08bc1aa8481009a09bc0b781910066003a026c00301ce08f402984e706aa12040ae803387960132006c457006613341ea832f001a03b40798933029d0166001849b00a6280c1fc875080ab000c43c84b8802717ac0094051870e115c26f834e808b162c11781f100890126024816b00e901260018295093e007a022c003021e1c5201fc363000500f60018295047a00d409281ce806b000c14a823d024a2b4425c809304ee02244f0819f006a131c048811f038d001e2288006806f000c2978470802f000c01c802f006e12842c4823d052a140c2bd861905a200ec00b81bd0ba900ee10080028073000c2c4823d052a140c29b896d08da09cc1c08091097100de0018589047a0a54281802f070e00fc15080370af6246c0258247099a12e201bc0030a5e03dc062402f800608f4141814c8053115c298801e8047008c014402d898e12da014c003052a08f422889430d2e072c1ad84e70902089c2eb88e8801700140054027800605dc227823d052a250c0e5869706b60f9c040402380060074227823d052a250c34b81cb09ce080a00fc8dd000500761b68002803700144e580e512a5006656882a680270f54213401183060bc4153400b899e0142004c00302860462003c003047a25ec3ae800f0771001612780038026000c00287890f260a443c1828f000e160c0048795048a087456085030bde0a6420e40098006001434740078026000c00287890f260a443c18569000e1eb41cf815f024e1e544e887a5005a009c3d98a190c720022002c0a7020e0072001c00500261e4c3d887a51602000c3c182910f12004400587a100c6136c45481d30e021e543bb8061042a1eca005c591045e1ec400c876b0ca6002c3ca80e90f6600040d386190b2e0b4414040198f4a1dec10a889d0f66176407740118f26004c14887890f62001c3d6851d00220dc415b837d01fe179400a876b0016007c3ca87bf01b204a427840158e1e1cdc3bd848d106a1894041802280231eb428e846100321474119800b05ae08ac390877b0c4a211433f804f0d9e1dbc1f1872d0d4e1bdc223862f02b2153c134805f03a1000e00d800516021e943d887930026000c3cd80110d1e00543d981a703e500563ca807d0f42136c1d487fd013d00463d880110f66069c034401186e2026c00887a10876136c156806106de0d9412f80650f2a0bd417988df1199000e00d800516021ec43c98013051e00a4347879505f203c413287a109b6000c3d981a700ce094410b400389b6163c00a809f00061dea014c39701362c0406f813f0f42060c26d8ab10f6601843ca82d7011a179410b401b8136001458087a50f621e4c00387ad0a3a006c3cd8371056e10ac1be85e500520dc40098293034a1a3c3ca80d909e2040c1c740298d5e1ac4328801f0ede1da43888777091a0434312401b96021e941cb87ad0a3a001c3c9801301161a3c00cc795003215ec3d981230939006628e80d901ba133c22181bb0b8a171c3b4892f003e186c01482510ded005601b8084802303e402a8591045e14c42e5808502fe1584008835b083a01bc0ba8075095226740ed80c3154a10c405e40058026)) (q (ReplayFast.packedGroup 5 0x1c00887b10006001c006800b001e0022005c0070016004600081a709ed002e00185cb0182001c00687a109a610f4005870512a611a402b8333018a021406684590f2a01cc03e80c30a8602341e683b50ace0062007c7a109a6163c0428333001e0daa006c011000e003400084f68023069c006c0030a62172c47480070f620034004c7a509fe110c3cd8009111500360138002800f003400987b1002a00443d980010a4a01a400340158026000c2ec81a70a62172c03f8132802700343d880110f66069c00080130f29004600a85d9001a000c29880110f621e943d0843b1602136c44e800514561c442c783a90f35005600680030b9614c42d883cf00fa00b4010808a802300343d8801100d201843d98001034e1494003c06b0f42136c51f835f0ee20bc43a38007058d004600687b10f2a00443d98001034e004e29287a109b628fc1af87710ed21d1c3bb85a714ae0714158867f0a2229e2008c029000500360118002800f07042d34003800e1eb400182a900d601a400687a103921c043b48a3f0cf2171c00d40098e22002a001c7ad000e133c27980130b321ec428e879500121e8421e80110f12005404d80030f4a10540f683650cd60104494810a802b1e8421e879509e6133c3d6851d0f06009400582170dee0abc121400380fa01cc044808f016a000c05e814b0bd601c40a3803f0fa500463d080150f3601cc21e84f3099e1eb428e806d0016010c3c187050dee0044051895306d608ec11c833d00b618cc05f85c70dce015435d8401078100563d687d9001f1c140054009800e003c3c4879509e6133c3d887ad0a3a00543c1800901661e941688443100a1dbc3b486f70eee1b1c0c48830802b1eb43ca84f3099e147401284f70c42085c2e385c50efa1dec3c082d105b61cb439c86fb0e4a02e432481870cde15ac0a989650366200c47f8014804b1e5427984cf0f5a178c2f280250b8e171400a802b0c4a1dec3c0876b0e4a1014402402b8d9a09d409588cc804b17942f187ad09e6133c28e891b158e1dbc3b4877b0e5a1b1c49486250fe206240698654802b1eb42e385c5002a1dec3c0876b0e4a1adc01580ce802b17142e389290c4a101c02786cd0ee604ac28c400f8f5a001c26784f300261ec43ca8073001e014c1ed801080271ecc0d388ce802313cc26787ad0a3a1e94221800b06ca1c4437b89230082222c11c83750c5618bc377867f085e20c4416811c801f01cc02985cd004a0194065822f00b202fc02a85eb079216d44f3804c800f1eb43d88007001e1e8426d80110ef610543b587a500c20e8a008c069002207f40308075109e1e92008c06b0f62) (q (ReplayFast.packedGroup 4 0x2426986170ede0034007879a801b1c1400687b30e5a002c3d6800706821e82007c0070f42134c30b87690eee1dbc388807d000601cc35e8057001e1e9401d8925038602841b385d91131003e03e800300ba017c050846c801b001c3d0800909a6000c01c860306d5002e0038003000200e430187ad0b7a1e8400484d30ad2002c3d288ad014a1c02005c0070006000401c86030f36187c3c485e90f5a17142e385bd0b7601f43d0800909a610f42b4805f01a210043ca87d909e61c0438388090e0a02ec35487770d8e1b7c39081d10d9a1b8c3a686270956145433d8307078204b418b887280131eb400387a10006136c00486030016059c3d980350b7628fc3b7872d0e0a2482005c0070012180c03e80730f5a1e8400180c915ae059c3d9803d1266063c03b807b00dd002600387a109b6000c00b802f0ede1dcc3c1872500121e945808a7c801301f403980030b12140c263802f000e017402f8051154213340258ac8800f000c003852f0b0602640b4801e800f0024003800300fa0124001807d015e113c00f4009808a000a003c06300f2000c03980b3014e0114048890300ce28e400e858101260a243d2836705e2020c52e40038006003400380690f42134c21e806b055213cc0e487010ed21c7c0da8a3f1396145407180808007) (ReplayFast.packedGroup 2 0x70f42136c00180090b0614bc00087a5160210ec208800514561c3c39087050422141c05689e5036a15d42034001800e1e8426d8003001201cc0058001147e1dbc382836b0666031a000c0030012160c01b85bb000202dc2f481b701a22642005c003010e002600580070f42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457786 : (runProg 6 (evenMask 217) (s2457786,get4 s2457786 0) p2457786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h52 h56 h58 h59 h61 h64 h91 h96 h120 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u48 := (R (R (R Z4144 u60 60) u112 112) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2457786 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1116 7),Z1958,(R u128 (R u120 Z2900 120) 128)⟩,⟨(R Z469 u66 66),(R u91 Z1362 91),(R Z2168 u122 122),Z3477⟩,⟨(R u7 Z691 7),(R u91 Z1572 91),(R u63 Z2396 63),Z3707⟩,⟨(R Z896 u66 66),Z1775,(R Z2646 u123 123),Z3885⟩⟩,⟨⟨(R u70 Z277 70),(R (R (R Z1187 u8 8) u32 32) u56 56),(R u71 Z2002 71),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z539,(R u96 Z1412 96),(R (R Z2272 u112 112) u124 124),Z3550⟩,⟨(R u71 Z732 71),Z1661,(R u57 Z2496 57),Z3759⟩,⟨(R u91 Z942 91),Z1826,Z2707,(R (R Z4120 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z379 1),(R u121 Z1251 121),(R u57 Z2074 57),Z3341⟩,⟨(R Z602 u5 5),Z1462,(R Z2325 u125 125),Z3606⟩,⟨Z814,Z1707,Z2541,Z3801⟩,⟨Z1004,(R Z1875 u5 5),(R u62 Z2761 62),Z1004⟩⟩,⟨⟨Z434,Z1283,Z2117,Z3415⟩,⟨(R u6 Z644 6),(R Z1502 u32 32),(R u62 (R u48 Z2345 48) 62),Z3658⟩,⟨Z863,(R Z1743 u66 66),(R Z2589 u122 122),Z3854⟩,⟨(R Z1055 u69 69),(R u6 Z1915 6),(R u63 Z2821 63),(R Z1055 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1124 7),(R u7 Z1971 7),(R u57 Z2927 57)⟩,⟨Z504,(R (R u91 Z1372 91) u123 123),(R (R Z2193 u44 44) u59 59),Z3498⟩,⟨(R u7 Z700 7),(R u96 Z1627 96),Z2419,Z3713⟩,⟨Z911,Z1783,(R u120 Z2679 120),(R (R Z4045 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z295 7),(R u96 Z1200 96),Z2011,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z560,Z1428,Z2283,Z3568⟩,⟨(R u48 Z746 48),(R u65 Z1676 65),(R u57 Z2503 57),Z3775⟩,⟨(R Z973 u52 52),Z1837,(R Z2725 u61 61),Z4147⟩⟩,⟨⟨(R u1 Z386 1),(R u121 (R u91 Z1258 91) 121),(R u57 Z2081 57),Z3375⟩,⟨Z612,(R Z1477 u125 125),Z2329,Z3621⟩,⟨(R u65 Z832 65),Z1720,(R (R Z2562 u52 52) u58 58),Z3816⟩,⟨(R Z1027 u5 5),Z1881,(R Z2776 u56 56),(R Z1027 u5 5)⟩⟩,⟨⟨(R Z443 u2 2),(R Z1294 u58 58),(R (R Z2138 u44 44) u58 58),Z3434⟩,⟨(R u6 Z653 6),Z1512,Z2362,Z3666⟩,⟨Z873,Z1747,Z2594,Z3873⟩,⟨(R u6 Z1074 6),(R u6 Z1924 6),(R u120 Z2833 120),(R u6 Z1074 6)⟩⟩⟩,⟨⟨⟨Z161,(R u7 Z1130 7),(R u7 Z1977 7),(R u121 Z2943 121)⟩,⟨(R u91 Z512 91),Z1389,(R Z2217 u123 123),Z3509⟩,⟨(R u71 Z714 71),(R u1 Z1644 1),(R u48 Z2450 48),Z3719⟩,⟨(R u91 Z926 91),(R Z1794 u67 67),(R u120 Z2686 120),Z4058⟩⟩,⟨⟨(R u71 Z312 71),Z1216,Z2038,Z3320⟩,⟨Z577,Z1439,(R Z2301 u61 61),Z3582⟩,⟨(R u96 Z777 96),Z1687,(R u121 Z2519 121),Z3782⟩,⟨Z986,Z1849,(R Z2747 u125 125),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z409 65),Z1270,(R u121 Z2096 121),Z3382⟩,⟨Z619,Z1481,(R u48 Z2333 48),Z3635⟩,⟨Z840,Z1725,(R (R Z2567 u52 52) u58 58),Z3823⟩,⟨Z1039,Z1889,Z2785,Z1039⟩⟩,⟨⟨Z453,(R Z1317 u122 122),(R (R Z2143 u44 44) u58 58),Z3445⟩,⟨(R u70 Z667 70),Z1534,(R u48 Z2383 48),Z3690⟩,⟨Z880,Z1754,(R (R Z2619 u52 52) u59 59),Z3877⟩,⟨(R u70 Z1091 70),(R u70 Z1940 70),(R u120 Z2839 120),(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u71 Z1153 71),(R u71 Z1993 71),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨(R Z522 u67 67),(R u91 Z1404 91),Z2251,Z3517⟩,⟨(R u71 Z726 71),(R u1 Z1655 1),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3737⟩,⟨(R u91 Z933 91),Z1800,Z2700,Z4108⟩⟩,⟨⟨(R u1 Z370 1),(R u57 Z1234 57),Z2064,Z3333⟩,⟨Z584,(R Z1452 u61 61),Z2306,Z3591⟩,⟨(R u1 Z798 1),Z1698,(R u121 Z2528 121),Z3787⟩,⟨Z1000,Z1858,(R Z2752 u125 125),Z1000⟩⟩,⟨⟨Z424,Z1275,(R u121 Z2104 121),Z3388⟩,⟨Z633,(R u62 Z1490 62),(R u48 Z2340 48),Z3645⟩,⟨Z854,Z1733,Z2573,Z3835⟩,⟨Z1048,(R Z1901 u69 69),Z2806,Z1048⟩⟩,⟨⟨Z460,(R Z1321 u122 122),Z2161,Z3469⟩,⟨(R u70 Z677 70),(R u96 (R u91 Z1561 91) 96),(R u48 Z2389 48),Z3699⟩,⟨Z889,(R Z1768 u3 3),(R Z2641 u123 123),Z3881⟩,⟨(R u70 Z1102 70),(R u70 Z1949 70),(R u128 (R u120 Z2887 120) 128),(R u70 Z1102 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1118 7),(R u7 Z1965 7),(R u128 (R u120 Z2903 120) 128)⟩,⟨Z474,(R u91 Z1365 91),Z2170,Z3479⟩,⟨(R u7 Z694 7),(R u96 Z1616 96),(R u63 Z2398 63),Z3708⟩,⟨Z898,Z1777,(R u120 Z2674 120),(R (R Z4029 u60 60) u124 124)⟩⟩,⟨⟨(R u70 Z278 70),(R u120 Z1193 120),(R u71 Z2003 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z552 u44 44),(R u96 Z1413 96),(R (R Z2274 u112 112) u124 124),Z3563⟩,⟨Z735,(R u65 Z1670 65),(R u57 Z2497 57),Z3760⟩,⟨(R Z947 u67 67),Z1828,Z2712,Z4127⟩⟩,⟨⟨(R u1 Z382 1),(R u121 Z1252 121),(R u57 Z2076 57),Z3353⟩,⟨Z607,Z1466,(R Z2326 u125 125),Z3610⟩,⟨(R u65 Z821 65),Z1710,Z2547,Z3803⟩,⟨Z1017,(R Z1876 u5 5),(R u62 Z2762 62),Z1017⟩⟩,⟨⟨Z437,(R Z1291 u58 58),Z2122,Z3417⟩,⟨(R u6 Z647 6),(R u96 Z1508 96),(R u62 Z2346 62),Z3661⟩,⟨(R Z866 u2 2),(R Z1744 u66 66),(R Z2591 u122 122),Z3861⟩,⟨Z1057,(R u6 Z1918 6),(R u63 Z2823 63),Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1126 7),(R u7 Z1973 7),(R u57 Z2928 57)⟩,⟨(R u91 Z506 91),(R (R u91 Z1373 91) u123 123),(R (R Z2194 u44 44) u59 59),Z3500⟩,⟨(R u7 Z701 7),(R u128 (R u96 Z1628 96) 128),Z2421,Z3715⟩,⟨(R (R Z919 u3 3) u27 27),Z1784,(R u120 Z2680 120),Z4049⟩⟩,⟨⟨(R u7 Z296 7),(R u120 Z1202 120),(R u48 Z2016 48),Z3317⟩,⟨Z569,Z1429,(R Z2297 u61 61),Z3569⟩,⟨(R u48 Z752 48),(R u65 Z1679 65),(R u57 Z2505 57),Z3776⟩,⟨(R Z975 u52 52),Z1839,(R Z2726 u61 61),Z4148⟩⟩,⟨⟨(R u65 Z396 65),(R u121 Z1260 121),(R u57 Z2083 57),Z3376⟩,⟨Z613,(R Z1478 u125 125),(R u48 Z2330 48),Z3623⟩,⟨(R u65 Z834 65),Z1721,(R (R Z2563 u52 52) u58 58),Z3817⟩,⟨Z1034,Z1883,(R u120 Z2780 120),Z1034⟩⟩,⟨⟨Z448,(R Z1295 u58 58),(R (R Z2140 u44 44) u58 58),Z3437⟩,⟨Z656,Z1513,(R (R Z2379 u112 112) u126 126),Z3668⟩,⟨Z875,Z1748,(R (R Z2615 u52 52) u59 59),Z3874⟩,⟨(R u6 Z1076 6),(R u6 Z1925 6),(R u120 Z2835 120),(R u6 Z1076 6)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u71 Z1148 71),(R u7 Z1978 7),(R u121 Z2944 121)⟩,⟨Z513,(R (R (R Z1400 u27 27) u32 32) u60 60),(R Z2219 u123 123),Z3510⟩,⟨(R u71 Z717 71),(R u1 Z1647 1),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3721⟩,⟨Z928,(R Z1795 u67 67),Z2689,(R (R Z4060 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z313 71),(R u57 Z1223 57),(R u120 Z2043 120),Z3321⟩,⟨Z578,Z1440,(R Z2302 u61 61),Z3583⟩,⟨(R (R Z787 u72 72) u112 112),Z1693,(R u121 Z2522 121),Z3783⟩,⟨Z989,Z1850,(R Z2748 u125 125),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z411 65),Z1271,(R u121 Z2098 121),Z3384⟩,⟨Z622,Z1486,(R u62 Z2335 62),Z3641⟩,⟨Z845,Z1727,Z2568,Z3824⟩,⟨Z1041,Z1890,Z2786,Z1041⟩⟩,⟨⟨Z454,(R Z1318 u122 122),Z2148,Z3446⟩,⟨(R u70 Z668 70),(R u63 Z1549 63),(R u63 (R u48 Z2385 48) 63),Z3691⟩,⟨Z882,Z1758,(R Z2620 u59 59),Z3878⟩,⟨(R u70 Z1093 70),(R u70 Z1941 70),Z2844,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u71 Z1155 71),(R u71 Z1997 71),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨Z527,(R u96 (R u91 Z1406 91) 96),Z2253,Z3519⟩,⟨(R u71 Z727 71),(R u1 Z1656 1),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3739⟩,⟨(R u91 Z935 91),(R Z1821 u44 44),Z2701,(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z373 1),(R u57 Z1235 57),(R u57 Z2067 57),Z3335⟩,⟨Z590,(R Z1453 u61 61),Z2311,Z3593⟩,⟨(R u1 Z802 1),Z1699,(R u121 Z2529 121),Z3789⟩,⟨Z1001,Z1860,Z2753,Z1001⟩⟩,⟨⟨Z425,Z1277,(R u121 Z2106 121),Z3390⟩,⟨(R u6 Z635 6),(R u62 Z1491 62),(R u62 (R u48 Z2341 48) 62),Z3651⟩,⟨Z856,Z1736,Z2579,Z3837⟩,⟨(R Z1051 u69 69),Z1905,(R u63 Z2817 63),(R Z1051 u69 69)⟩⟩,⟨⟨Z463,(R u91 Z1350 91),(R Z2164 u122 122),Z3470⟩,⟨(R u70 Z679 70),(R u96 (R u91 Z1565 91) 96),(R u63 (R u48 Z2390 48) 63),Z3701⟩,⟨(R Z892 u66 66),(R Z1769 u3 3),(R Z2642 u123 123),Z3882⟩,⟨(R u70 Z1103 70),(R u70 Z1950 70),(R u128 (R u120 Z2890 120) 128),(R u70 Z1103 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u7 Z1120 7),(R u7 Z1967 7),(R u120 Z2908 120)⟩,⟨(R (R Z495 u3 3) u27 27),(R (R u91 Z1370 91) u123 123),Z2181,Z3488⟩,⟨(R u7 Z695 7),(R u128 (R u96 Z1617 96) 128),(R u63 Z2399 63),Z3710⟩,⟨Z902,Z1778,Z2676,Z4037⟩⟩,⟨⟨(R u70 Z279 70),(R u120 Z1196 120),(R u71 Z2004 71),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z553 u44 44),Z1415,(R (R Z2275 u112 112) u124 124),Z3564⟩,⟨Z739,(R u65 Z1673 65),(R u57 Z2499 57),Z3762⟩,⟨Z951,Z1832,(R Z2721 u61 61),(R (R Z4129 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z383 1),(R u121 (R u91 Z1255 91) 121),(R u57 Z2078 57),Z3372⟩,⟨Z609,Z1468,(R Z2327 u125 125),Z3613⟩,⟨(R u65 Z824 65),(R Z1715 u2 2),Z2548,Z3805⟩,⟨Z1022,Z1879,(R u62 Z2770 62),Z1022⟩⟩,⟨⟨Z440,(R Z1292 u58 58),Z2124,Z3424⟩,⟨(R u6 Z650 6),(R u96 Z1509 96),(R u62 Z2348 62),Z3663⟩,⟨(R Z868 u2 2),(R Z1745 u66 66),(R Z2592 u122 122),Z3866⟩,⟨(R u6 Z1063 6),(R u6 Z1921 6),(R u63 Z2824 63),(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1127 7),(R u7 Z1974 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z507,(R (R u91 Z1374 91) u123 123),(R (R Z2195 u44 44) u59 59),Z3501⟩,⟨(R u7 Z703 7),(R u96 Z1634 96),(R (R Z2432 u112 112) u127 127),Z3716⟩,⟨(R (R Z924 u3 3) u27 27),Z1786,Z2683,Z4052⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u120 (R u96 Z1204 96) 120),(R u48 Z2022 48),Z3318⟩,⟨Z574,Z1433,(R Z2299 u61 61),Z3570⟩,⟨(R (R Z760 u8 8) u32 32),(R u65 Z1681 65),(R u57 Z2506 57),Z3778⟩,⟨(R Z976 u52 52),Z1846,Z2742,(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z399 65),(R u121 Z1261 121),Z2086,Z3378⟩,⟨Z616,(R Z1479 u125 125),(R u48 Z2331 48),Z3632⟩,⟨(R u65 Z835 65),Z1722,(R (R Z2565 u52 52) u58 58),Z3818⟩,⟨Z1035,Z1884,(R u120 Z2782 120),Z1035⟩⟩,⟨⟨Z450,Z1306,(R (R Z2141 u44 44) u58 58),Z3441⟩,⟨(R u70 Z661 70),(R u96 Z1518 96),(R (R Z2381 u112 112) u126 126),Z3670⟩,⟨Z876,Z1749,(R (R Z2616 u52 52) u59 59),Z3875⟩,⟨(R u6 Z1077 6),(R u70 Z1935 70),(R u120 Z2836 120),(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨Z187,(R u71 Z1150 71),(R u71 Z1988 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u91 Z516 91),(R u96 (R u91 Z1402 91) 96),(R Z2220 u123 123),Z3512⟩,⟨(R u71 Z721 71),(R u1 Z1649 1),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3733⟩,⟨(R u91 Z929 91),(R Z1798 u67 67),(R u120 Z2692 120),(R (R Z4087 u60 60) u124 124)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z1225 57),(R u120 Z2049 120),Z3327⟩,⟨Z579,(R Z1450 u61 61),Z2303,Z3585⟩,⟨Z792,Z1695,(R u121 Z2523 121),Z3784⟩,⟨Z998,Z1851,(R Z2750 u125 125),Z998⟩⟩,⟨⟨Z417,Z1272,(R u121 Z2100 121),Z3385⟩,⟨Z625,Z1487,Z2336,Z3642⟩,⟨Z847,Z1730,Z2570,Z3830⟩,⟨Z1043,Z1892,(R u120 Z2791 120),Z1043⟩⟩,⟨⟨Z457,(R Z1319 u122 122),Z2154,Z3456⟩,⟨(R u70 Z674 70),(R u63 Z1550 63),(R u48 Z2387 48),Z3696⟩,⟨Z884,Z1760,Z2624,Z3879⟩,⟨(R u70 Z1095 70),(R u70 Z1944 70),Z2845,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u71 Z1156 71),(R u71 Z1999 71),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨Z528,(R u96 (R u91 Z1407 91) 96),Z2258,Z3524⟩,⟨(R u71 Z729 71),(R u1 Z1658 1),(R u57 Z2490 57),Z3756⟩,⟨Z937,(R (R Z1823 u44 44) u52 52),Z2703,Z4117⟩⟩,⟨⟨(R u1 Z376 1),(R u121 (R u91 Z1246 91) 121),(R u57 Z2070 57),Z3337⟩,⟨Z599,(R Z1454 u61 61),Z2317,Z3596⟩,⟨(R u1 Z804 1),Z1701,(R u121 Z2531 121),Z3791⟩,⟨Z1002,Z1869,(R u62 Z2758 62),Z1002⟩⟩,⟨⟨Z431,Z1280,(R u121 Z2107 121),Z3412⟩,⟨(R u6 Z638 6),(R u62 Z1499 62),(R u48 Z2342 48),Z3654⟩,⟨Z858,(R Z1741 u66 66),Z2583,Z3839⟩,⟨(R Z1053 u69 69),(R u6 Z1909 6),Z2819,(R Z1053 u69 69)⟩⟩,⟨⟨Z466,(R u91 Z1351 91),(R Z2166 u122 122),Z3471⟩,⟨Z686,(R u96 (R u91 Z1566 91) 96),(R u63 (R u48 Z2392 48) 63),Z3703⟩,⟨(R Z894 u66 66),Z1773,(R Z2644 u123 123),Z3883⟩,⟨Z1105,(R u70 Z1951 70),(R u120 Z2892 120),Z1105⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u7 Z1122 7),(R u7 Z1968 7),(R u57 Z2926 57)⟩,⟨(R u91 Z503 91),(R (R u91 Z1371 91) u123 123),(R (R Z2191 u44 44) u59 59),Z3491⟩,⟨(R u7 Z697 7),(R u128 (R u96 Z1626 96) 128),(R u63 Z2401 63),Z3712⟩,⟨Z905,Z1780,Z2677,Z4043⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u120 (R u96 Z1198 96) 120),Z2005,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z554,(R u96 Z1418 96),Z2276,Z3566⟩,⟨(R u48 Z743 48),(R u65 Z1675 65),(R u57 Z2502 57),Z3763⟩,⟨Z965,Z1833,(R Z2722 u61 61),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z385 1),(R u121 (R u91 Z1257 91) 121),(R u57 Z2080 57),Z3373⟩,⟨Z610,(R Z1476 u125 125),(R Z2328 u125 125),Z3620⟩,⟨(R u65 Z830 65),(R Z1716 u2 2),Z2560,Z3806⟩,⟨(R Z1025 u5 5),Z1880,(R u62 Z2771 62),(R Z1025 u5 5)⟩⟩,⟨⟨(R Z442 u2 2),(R Z1293 u58 58),Z2126,Z3427⟩,⟨(R u6 Z651 6),(R u96 Z1510 96),Z2360,Z3665⟩,⟨Z872,Z1746,(R Z2593 u122 122),Z3868⟩,⟨(R u6 Z1067 6),(R u6 Z1923 6),(R Z2829 u56 56),(R u6 Z1067 6)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u7 Z1129 7),(R u7 Z1976 7),(R u121 Z2942 121)⟩,⟨(R u91 Z510 91),Z1375,Z2214,Z3505⟩,⟨(R u7 Z706 7),Z1640,(R (R Z2433 u112 112) u127 127),Z3718⟩,⟨Z925,Z1789,(R u120 Z2685 120),Z4053⟩⟩,⟨⟨(R u71 Z311 71),(R u120 (R u96 Z1207 96) 120),(R (R Z2034 u8 8) u56 56),Z3319⟩,⟨Z576,Z1434,(R Z2300 u61 61),Z3581⟩,⟨(R u96 Z771 96),(R u65 Z1682 65),(R u121 Z2516 121),Z3780⟩,⟨(R Z977 u52 52),Z1848,Z2745,Z4153⟩⟩,⟨⟨(R u65 Z405 65),Z1269,(R u121 Z2093 121),Z3380⟩,⟨Z618,(R Z1480 u125 125),(R u62 (R u48 Z2332 48) 62),Z3633⟩,⟨(R u65 Z837 65),Z1724,(R Z2566 u58 58),Z3820⟩,⟨Z1037,Z1886,(R u120 Z2783 120),Z1037⟩⟩,⟨⟨Z451,Z1312,(R Z2142 u58 58),Z3443⟩,⟨(R u70 Z664 70),(R u96 Z1519 96),Z2382,Z3689⟩,⟨Z878,Z1752,(R (R Z2618 u52 52) u59 59),Z3876⟩,⟨(R u70 Z1089 70),(R u70 Z1938 70),(R u120 Z2838 120),(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u71 Z1152 71),(R u71 Z1991 71),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨(R u91 Z519 91),(R u91 Z1403 91),(R Z2222 u123 123),Z3515⟩,⟨(R u71 Z723 71),(R u1 Z1653 1),(R (R u48 Z2459 48) u64 64),Z3735⟩,⟨Z931,Z1799,(R Z2697 u124 124),Z4107⟩⟩,⟨⟨Z368,(R u57 Z1226 57),(R (R Z2059 u72 72) u112 112),Z3328⟩,⟨Z580,(R Z1451 u61 61),Z2304,Z3589⟩,⟨(R u1 Z795 1),Z1696,(R u121 Z2525 121),Z3786⟩,⟨Z999,Z1852,(R Z2751 u125 125),Z999⟩⟩,⟨⟨Z421,Z1274,(R u121 Z2102 121),Z3386⟩,⟨(R Z627 u69 69),(R u62 Z1488 62),(R u62 Z2339 62),Z3644⟩,⟨Z849,Z1731,Z2571,Z3833⟩,⟨Z1045,Z1895,(R u120 Z2792 120),Z1045⟩⟩,⟨⟨Z459,(R Z1320 u122 122),Z2158,Z3458⟩,⟨(R u70 Z676 70),(R (R Z1555 u27 27) u32 32),(R u63 (R u48 Z2388 48) 63),Z3697⟩,⟨Z886,Z1763,Z2627,Z3880⟩,⟨(R u70 Z1100 70),(R u70 Z1946 70),(R u120 Z2886 120),(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1158,(R u71 Z2000 71),(R u63 Z3231 63)⟩,⟨Z538,(R u91 Z1409 91),Z2264,Z3546⟩,⟨(R u71 Z730 71),(R u1 Z1659 1),(R u57 Z2493 57),Z3758⟩,⟨(R u91 Z939 91),(R (R Z1825 u44 44) u52 52),Z2706,Z4118⟩⟩,⟨⟨(R u1 Z377 1),(R u121 Z1249 121),(R u57 Z2072 57),Z3339⟩,⟨(R Z601 u5 5),Z1460,(R Z2323 u125 125),Z3602⟩,⟨(R u1 Z811 1),Z1705,(R u121 Z2532 121),Z3792⟩,⟨Z1003,(R Z1874 u5 5),Z2760,Z1003⟩⟩,⟨⟨Z433,Z1281,(R u121 Z2109 121),Z3413⟩,⟨(R u6 Z641 6),(R u62 Z1500 62),(R u62 (R u48 Z2343 48) 62),Z3656⟩,⟨Z860,(R Z1742 u66 66),(R Z2588 u122 122),Z3840⟩,⟨(R Z1054 u69 69),(R u6 Z1912 6),(R u63 Z2820 63),(R Z1054 u69 69)⟩⟩,⟨⟨(R Z468 u66 66),(R u91 Z1356 91),(R Z2167 u122 122),Z3472⟩,⟨(R u7 Z688 7),(R u91 Z1571 91),(R u63 Z2394 63),Z3706⟩,⟨(R Z895 u66 66),Z1774,(R Z2645 u123 123),Z3884⟩,⟨Z1110,Z1952,(R u128 (R u120 Z2896 120) 128),Z1110⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457786 ok2457786)
