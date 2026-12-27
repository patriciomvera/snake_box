import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3195157) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 17046683655) (lf 15235113123) (lf 15235113123)) (lf 34638576148527) (lf 1135028616763703452)) (node (node (lf 1302673) (lf 3391803) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 119858847760436) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377215173) (lf 61029808365607)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 136354877866086) (lf 12148170915) (lf 12148170915)) (lf 58829979639883) (lf 13429788191944845393964)) (node (node (lf 981886983818403986) (lf 1089553) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638710399027) (lf 6107586579) (lf 3080313))) (node (node (node (lf 73733) (lf 3244315) (lf 73733) (lf 73733)) (node (lf 810742502000967812) (lf 14362001425) (lf 810742502000967812) (lf 810742502000967812)) (lf 1144019321196298414) (lf 8523538463)) (node (node (lf 1319057) (lf 3522881) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 138550679928886) (lf 12684992683) (lf 12684992683)) (lf 98531217785703672605851654) (lf 1071984270166999206)) (node (node (lf 100615985488019) (lf 3441003) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740197) (lf 1679437) (lf 139104127590605)) (node (node (lf 14832607389) (lf 14362001413) (lf 14832607389) (lf 14832607389)) (lf 105015911276715) (lf 118761551593620) (lf 208915598770236))) (node (node (node (lf 1630343) (lf 3375401) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 10200875032) (lf 127005875298467) (lf 127005875298467)) (lf 5033730115) (lf 15369789635)) (node (node (lf 10403111059) (lf 3490121) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 101715094462613) (lf 3473779) (lf 101715094462613) (lf 101715094462613)) (lf 34638307680279) (lf 8707854109071898132676) (lf 16040943823)) (node (node (lf 12819095707) (lf 139271) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 119311441764505) (lf 3195139))) (node (node (node (lf 1286289) (lf 3244337) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 12482723880) (lf 58827831877675) (lf 58827831877675)) (lf 46734412128323) (lf 13134568224772871192612)) (node (node (lf 83418980732527781374738436) (lf 3490133) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 128657222615126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128107668906183) (lf 131407411765419)) (node (node (lf 10404368998033204142098) (lf 3441021) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 100617327796375) (lf 1712209) (lf 1958121)) (node (node (lf 2885984291) (lf 14227767303) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 1558295504352788506) (lf 3260681)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 327697) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705567) (lf 745551)) (node (node (lf 1433735) (lf 3522875) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 136351522422836) (lf 3020251173) (lf 3020251173)) (lf 8412670170696942895236) (lf 1612349146651181094)) (node (node (lf 47830836387863) (lf 3391845) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 138554169589866) (lf 12282388627) (lf 12282388627)) (lf 120410416455883) (lf 15906726093)) (node (node (lf 2214830101) (lf 327685) (lf 2214830101) (lf 2214830101)) (lf 34638576050203) (lf 186922681647172) (lf 3080313))) (node (node (node (lf 1122437) (lf 3490077) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 15301640209) (lf 30239321546787) (lf 30239321546787)) (lf 4228358193) (lf 1859683)) (node (node (lf 1543675923) (lf 3178821) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 117660227125306) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 1071983720075411622)) (node (node (lf 6715326495144419672198) (lf 3195245) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916265447589) (lf 7315529805) (lf 69826438324327)) (node (node (lf 2214846487) (lf 15301640197) (lf 2214846487) (lf 2214846487)) (lf 855787295844221098) (lf 5839151175) (lf 2089087))) (node (node (node (lf 79791760533807327459983364) (lf 3506473) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 109961363914776) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 5570617411) (lf 15504007331)) (node (node (lf 1220629) (lf 3244363) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 139651399532616) (lf 12819243183) (lf 12819243183)) (lf 44535120453641) (lf 59930565173323)) (node (node (lf 119309428007063) (lf 3375481) (lf 119309428007063) (lf 119309428007063)) (lf 1396149973036711974) (lf 7449747535) (lf 16040911023)) (node (node (lf 2214846489) (lf 10200743943) (lf 2214846489) (lf 2214846489)) (lf 8389107765) (lf 136903762026697) (lf 3260675))) (node (node (node (lf 1417349) (lf 3375413) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 14630469672) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505183301) (lf 128108474425509)) (node (node (lf 117108257235091) (lf 3424599) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 125358956118106) (lf 3691421747) (lf 3691421747)) (lf 114912455598217) (lf 1071986469458493610)) (node (node (lf 102815008792731) (lf 3359103) (lf 102815008792731) (lf 102815008792731)) (lf 828762948696850582) (lf 14027448525) (lf 1941713)) (node (node (lf 6644097059) (lf 14630469639) (lf 6644097059) (lf 6644097059)) (lf 1135011022429847708) (lf 120960977551514) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 12214255633) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 1040471)) (node (node (lf 1695919) (lf 3277119) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 109963377180726) (lf 4094042157) (lf 4094042157)) (lf 47833655337027) (lf 128108608643271)) (node (node (lf 84022336846697872777953286) (lf 3539301) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 130307900350637)) (node (node (lf 10537361557) (lf 12214255621) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 186922681532436) (lf 136904835801273))) (node (node (node (lf 1105927) (lf 3457315) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 15704342545) (lf 56628540153895) (lf 56628540153895)) (lf 1441185969645944864) (lf 6778806307)) (node (node (lf 1812127763) (lf 3162439) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 16712016103)) (node (node (lf 7896026205551422750854) (lf 3244399) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 6936804533563976614036) (lf 14832738507) (lf 69826438324271)) (node (node (lf 253979) (lf 15704342533) (lf 253979) (lf 253979)) (lf 855786745484361882) (lf 1540278906820018198) (lf 17114710206))) (node (node (node (lf 900799099506311300) (lf 3244331) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786647049) (lf 125354526933016) (lf 26940786647049) (lf 26940786647049)) (lf 15235326147) (lf 1876069)) (node (node (lf 29139004465171) (lf 3244369) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 126458065109076) (lf 16040452267) (lf 16040452267)) (lf 1477220814650114056) (lf 13355929156955920744490)) (node (node (lf 7969822190145161576596) (lf 3473785) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437260579116744491030) (lf 7449731143) (lf 131407411994831)) (node (node (lf 270365) (lf 12080021511) (lf 270365) (lf 270365)) (lf 68723570810909) (lf 1117012018962530504) (lf 3449251))) (node (node (node (lf 1679533) (lf 3506485) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 16643981352) (lf 102815948431523) (lf 102815948431523)) (lf 97926681079912863791333380) (lf 128108474179749)) (node (node (lf 99516339658901) (lf 3391835) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 138553095848026) (lf 3959873587) (lf 3959873587)) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 120409073885339) (lf 3473791) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297269) (lf 5839167571) (lf 1071986469257216176)) (node (node (lf 11208532131) (lf 15435874311) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 139103053766869) (lf 3162383)))) (node (node (node (node (lf 1597587) (lf 3490073) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 13422362641) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 8523571287)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 125356540198966) (lf 7315365933) (lf 7315365933)) (lf 56630687899719) (lf 131407143526567)) (node (node (lf 118207768879251) (lf 3457383) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136125460) (lf 129207314768067) (lf 15906676941)) (node (node (lf 12684894365) (lf 13422362629) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 121510330671253) (lf 208915598770236))) (node (node (node (lf 581639) (lf 3227941) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 16912449553) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 175926021586976) (lf 7181459523)) (node (node (lf 82814444134824463330082835) (lf 3375433) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 116561655005256) (lf 7449485359) (lf 7449485359)) (lf 7896134315035445444742) (lf 15638241481)) (node (node (lf 1261025489527685140) (lf 3482023) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846776247694688404) (lf 15906513101) (lf 13503584176538449985582)) (node (node (lf 10805829787) (lf 16912449541) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 118761685827734) (lf 2072825))) (node (node (node (lf 368669) (lf 3457325) (lf 368669) (lf 368669)) (node (lf 1333091880732508168) (lf 138548666662936) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1017924579749298371) (lf 59930162274341)) (node (node (lf 46731190542357) (lf 3375445) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 139652204838996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 130307900334283)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (lf 105015777091735) (lf 13893198023) (lf 140203773452495)) (node (node (lf 88521290481808) (lf 12482723847) (lf 88521290481808) (lf 88521290481808)) (lf 139100906021045) (lf 1117012018828214424) (lf 3383707))) (node (node (node (lf 647185) (lf 3424567) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 102266661453876) (lf 129204361715875) (lf 129204361715875)) (lf 125907840311491) (lf 1044961022799544484)) (node (node (lf 6641530511650192507012) (lf 3342687) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840787) (lf 136354743648356) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443753096) (lf 68726792478765)) (node (node (lf 120409073868947) (lf 1089543) (lf 120409073868947) (lf 120409073868947)) (lf 136351858475188) (lf 6107619411) (lf 203416228479026)) (node (node (lf 11476983971) (lf 16643981319) (lf 11476983971) (lf 11476983971)) (lf 4228309023) (lf 139103053717709) (lf 3293455))))) (node (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 17046757502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638576148511) (lf 1135028616763637916)) (node (node (lf 1433745) (lf 3440955) (lf 1433745) (lf 1433745)) (node (lf 1053944579064422562) (lf 125356405981236) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 56631493189671)) (node (node (lf 30238247673875) (lf 3514795) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170899) (lf 138553901154406) (lf 12148170899) (lf 12148170899)) (lf 58829979607107) (lf 13429788191944442740780)) (node (node (lf 1286173) (lf 1187973) (lf 1286173) (lf 1286173)) (lf 34638710399019) (lf 102157552558725185994768402) (lf 3080313))) (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 1026915284114751620) (lf 14362484822) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1144019321196298398) (lf 12913288354633530064926)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 139650191573046) (lf 15906218155) (lf 15906218155)) (lf 98531217821735768159698950) (lf 8781695141208057757862)) (node (node (lf 118208171532435) (lf 3457387) (lf 118208171532435) (lf 118208171532435)) (lf 101716973740181) (lf 5167996997) (lf 139104127590573)) (node (node (lf 8117414157133615939732) (lf 14362386518) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276699) (lf 120960574849172) (lf 16980484317))) (node (node (node (lf 1122313) (lf 3408169) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (lf 5570601027) (lf 15369789603)) (node (node (lf 12013723795) (lf 3539273) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 128656283091016) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 61030211084387)) (node (node (lf 119307280507029) (lf 3506547) (lf 119307280507029) (lf 119307280507029)) (lf 30239992635415) (lf 1695823) (lf 16040943791)) (node (node (lf 12819095703) (lf 1187847) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 136903762043081) (lf 3219847))) (node (node (node (lf 1417361) (lf 3309873) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 13422362664) (lf 58827831894059) (lf 58827831894059)) (lf 55530505150531) (lf 1603340847750348836)) (node (node (lf 83418980840616371454885892) (lf 3539285) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702701) (lf 136353804124246) (lf 11879702701) (lf 11879702701)) (lf 128106595147913) (lf 129207851638955)) (node (node (lf 10404369013426501156891) (lf 3473789) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015642742935) (lf 5436465225) (lf 16040927409)) (node (node (lf 6644080675) (lf 14228185172) (lf 6644080675) (lf 6644080675)) (lf 851282596235411612) (lf 121510733373595) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 1187880) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672815) (lf 1040475)) (node (node (lf 1695879) (lf 3178813) (lf 1695879) (lf 1695879)) (node (lf 4094009387) (lf 138550545711156) (lf 4094009387) (lf 4094009387)) (lf 8412670172895966150788) (lf 1612345298024710182)) (node (node (lf 47832447000599) (lf 3424613) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824099) (lf 139653681234026) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 15906726061)) (node (node (lf 4093911069) (lf 1089576) (lf 4093911069) (lf 4093911069)) (lf 94902964506261946789871642) (lf 186922681647124) (lf 16712016089))) (node (node (node (lf 1220741) (lf 3522845) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 15302008932) (lf 56627600613411) (lf 56627600613411)) (lf 4228358177) (lf 6913040483)) (node (node (lf 1812111379) (lf 3195205) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 119859250413626) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 15638257893)) (node (node (lf 7895918115861830975622) (lf 3309933) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447573) (lf 7315497029) (lf 61030076833871)) (node (node (lf 4228128799) (lf 15301910628) (lf 4228128799) (lf 4228128799)) (lf 855787295844221082) (lf 5839151127) (lf 8523735103))) (node (node (node (lf 79791760605864921497911300) (lf 3522857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (lf 97322144410151951708749891) (lf 15772442819)) (node (node (lf 15944596496403) (lf 3342667) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040468655) (lf 117661971955796) (lf 16040468655) (lf 16040468655)) (lf 44535120437257) (lf 61030076801067)) (node (node (lf 119309428007061) (lf 3408249) (lf 119309428007061) (lf 119309428007061)) (lf 1396149973036711958) (lf 5302214727) (lf 17114718415)) (node (node (lf 2214846489) (lf 10201653272) (lf 2214846489) (lf 2214846489)) (lf 8389107757) (lf 119311307448473) (lf 3326211))) (node (node (node (lf 1679493) (lf 3391797) (lf 1679493) (lf 1679493)) (node (lf 10994736881380318609451) (lf 15301640232) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042054213) (lf 130307497681093)) (node (node (lf 99516339626131) (lf 3473751) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (lf 128107668906181) (lf 1062978719843958954)) (node (node (lf 120407194837147) (lf 3383707) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 14027448521) (lf 1941681)) (node (node (lf 3422904355) (lf 14630838362) (lf 3422904355) (lf 3422904355)) (lf 1135011022027194524) (lf 120960977551514) (lf 3260685)))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 12215001142) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 712735)) (node (node (lf 927837191354318982) (lf 3309887) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315267629) (lf 116560447045686) (lf 7315267629) (lf 7315267629)) (lf 56629748359235) (lf 131407277777095)) (node (node (lf 84023517438318590189256710) (lf 3359079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661834773) (lf 120410416439491) (lf 139104127639757)) (node (node (lf 12684861595) (lf 12214902838) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 121510599237829) (lf 136904768684216))) (node (node (node (lf 73735) (lf 3522851) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 15704662122) (lf 56628003266595) (lf 56628003266595)) (lf 175926021685296) (lf 7181492323)) (node (node (lf 3422740499) (lf 3211591) (lf 3422740499) (lf 3422740499)) (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (lf 127007486173379) (lf 15638257865)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 846777897163571364) (lf 15906480331) (lf 69826438291535)) (node (node (lf 4228112407) (lf 15704563818) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 14497276102) (lf 17114833145))) (node (node (node (lf 237585) (lf 3260715) (lf 237585) (lf 237585)) (node (lf 10920688686960707141640) (lf 126454038577176) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13624729795) (lf 59930162520133)) (node (node (lf 46731190509587) (lf 3342673) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 128657088397396) (lf 12819226791) (lf 12819226791)) (lf 1477224663142154248) (lf 13355938164155175485482)) (node (node (lf 7969822186296669536392) (lf 3506553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091763) (lf 909391) (lf 131407411994799)) (node (node (lf 270361) (lf 12080701492) (lf 270361) (lf 270361)) (lf 95509714816837451367415836) (lf 977398781112287384) (lf 3482023))) (node (node (node (lf 918828892453732484) (lf 3522869) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 16912449576) (lf 129204227498147) (lf 129204227498147)) (lf 117111478853827) (lf 130307497435301)) (node (node (lf 117108525703317) (lf 3211615) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405347) (lf 139652607492186) (lf 3691405347) (lf 3691405347)) (lf 8560226109437932765320) (lf 59930565189709)) (node (node (lf 102815008776339) (lf 3506559) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297241) (lf 6107603027) (lf 811091)) (node (node (lf 11476967587) (lf 15436144742) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 121510733455517) (lf 3211535)))) (node (node (node (node (lf 1597603) (lf 3522841) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 13422960712) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833775) (lf 6107619359)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (node (lf 90673421238059478307651620) (lf 126456051843126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687883331) (lf 127008828350631)) (node (node (lf 100615985504407) (lf 3539303) (lf 100615985504407) (lf 100615985504407)) (lf 1387137825643986964) (lf 981897982156300482) (lf 15906676909)) (node (node (lf 14832378013) (lf 13422862408) (lf 14832378013) (lf 14832378013)) (lf 105016045559963) (lf 120960776315076) (lf 25502392380))) (node (node (node (lf 1122439) (lf 3162407) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 16912621692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 175925887369248) (lf 7181459491)) (node (node (lf 10134659219) (lf 3408201) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 117661166649416) (lf 3154468903) (lf 3154468903)) (lf 8486430125394151096454) (lf 136904835899593)) (node (node (lf 1261021641035644936) (lf 3359091) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 846777897163456660) (lf 14832738501) (lf 13503584176538181550126)) (node (node (lf 10805829783) (lf 16912523388) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 14430027926) (lf 17047716088))) (node (node (node (lf 630813) (lf 3522861) (lf 630813) (lf 630813)) (node (lf 1333091880732491784) (lf 139648178307096) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1613893) (lf 1603340847750594628)) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 130307900334251)) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (lf 101717107859607) (lf 16040714443) (lf 140203773452463)) (node (node (lf 88521156264080) (lf 12483354682) (lf 88521156264080) (lf 88521156264080)) (lf 139100906021037) (lf 1794139) (lf 3178761))) (node (node (node (lf 385031) (lf 3473719) (lf 385031) (lf 385031)) (node (lf 129205167055019) (lf 109963242962996) (lf 129205167055019) (lf 129205167055019)) (lf 125908377182403) (lf 1062975421309026468)) (node (node (lf 7822122132367603810436) (lf 3375457) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 92484965266054652776169490) (lf 138553766936676) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1663051) (lf 68726792429645)) (node (node (lf 837756402579759250) (lf 1106053) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858475160) (lf 5839151171) (lf 1859763)) (node (node (lf 12013854883) (lf 16644104312) (lf 12013854883) (lf 12013854883)) (lf 8523341879) (lf 139103053717661) (lf 3326223))))) (node (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 10200743953) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 1135028616360984732)) (node (node (lf 1695889) (lf 3473723) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 126455917625396) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 61029808136231)) (node (node (lf 47830433718291) (lf 3539297) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550856883) (lf 139653412798566) (lf 12550856883) (lf 12550856883)) (lf 12175256455500821782594) (lf 15906726117)) (node (node (lf 2214830107) (lf 10200743941) (lf 2214830107) (lf 2214830107)) (lf 33539064487963) (lf 1744981) (lf 3080313))) (node (node (node (lf 303109) (lf 3391773) (lf 303109) (lf 303109)) (node (lf 1026919682161262724) (lf 14630469649) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1144019321196232862) (lf 663585)) (node (node (lf 1712273) (lf 3391811) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 109963645616186) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 1044962122311188646)) (node (node (lf 118209782145171) (lf 3539307) (lf 118209782145171) (lf 118209782145171)) (lf 103915996995733) (lf 7315497035) (lf 9298226494919463764140)) (node (node (lf 1302559) (lf 14630469637) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 990910679573102740) (lf 16980353213))) (node (node (node (lf 40134926082057) (lf 3424553) (lf 40134926082057) (lf 40134926082057)) (node (lf 819750800901554310) (lf 100065759117336) (lf 819750800901554310) (lf 819750800901554310)) (lf 6644342851) (lf 15772475619)) (node (node (lf 12013756563) (lf 3162443) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 136352864600136) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 61030211084363)) (node (node (lf 119307817394327) (lf 3539315) (lf 119307817394327) (lf 119307817394327)) (lf 34638307581975) (lf 5436465227) (lf 17114718439)) (node (node (lf 855771900802187414) (lf 1105937) (lf 855771900802187414) (lf 855771900802187414)) (lf 4094074925) (lf 119311441666201) (lf 3227907))) (node (node (node (lf 1679505) (lf 3195187) (lf 1679505) (lf 1679505)) (node (lf 58827831861283) (lf 14227767336) (lf 58827831861283) (lf 58827831861283)) (lf 55531042021443) (lf 130307766132963)) (node (node (lf 86321931657363) (lf 3359063) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318457409680) (lf 138552827412566) (lf 97318457409680) (lf 97318457409680)) (lf 119311039013061) (lf 1071986469458690250)) (node (node (lf 10404369013426501148690) (lf 3506557) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 855785096552530086) (lf 5436448841) (lf 1958097)) (node (node (lf 2886000675) (lf 14362001415) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913260) (lf 14765744330) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 12080021521) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 745503)) (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 139650057355316) (lf 7315234859) (lf 7315234859)) (lf 8412670172896167501956) (lf 1612349146650951718)) (node (node (lf 47832446984211) (lf 3457381) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824083) (lf 138555109113976) (lf 12550824083) (lf 12550824083)) (lf 120410282221763) (lf 139104127639781)) (node (node (lf 4093878293) (lf 12080021509) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051498) (lf 1531270608053633044) (lf 16712016057))) (node (node (node (lf 1351813) (lf 3359011) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 15435874321) (lf 30239724216359) (lf 30239724216359)) (lf 4228259873) (lf 7181475939)) (node (node (lf 3422724115) (lf 3227973) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 125356808634426) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 136904835916005)) (node (node (lf 7896026202252887867526) (lf 3342701) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101716973625493) (lf 14027432139) (lf 61030076833839)) (node (node (lf 270367) (lf 15435874309) (lf 270367) (lf 270367)) (lf 855787295844155546) (lf 47834326425623) (lf 210015244632126))) (node (node (node (lf 684626317392527492) (lf 3162411) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 117657945423896) (lf 22542605918217) (lf 22542605918217)) (lf 13356277955) (lf 15772442787)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 119860995244116) (lf 11745452199) (lf 11745452199)) (lf 1477224663142154308) (lf 13355938164705535475786)) (node (node (lf 6789122479188201341064) (lf 3424633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146124410372118) (lf 647243) (lf 17114718383)) (node (node (lf 270367) (lf 327687) (lf 270367) (lf 270367)) (lf 8389107741) (lf 136903762026649) (lf 3350935))) (node (node (node (lf 1417373) (lf 3424565) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 15435874344) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 125909316706469)) (node (node (lf 117108525670547) (lf 3539287) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 128657491050586) (lf 3557187619) (lf 3557187619)) (lf 128106595131529) (lf 1071985919098699946)) (node (node (lf 102814874558611) (lf 3408255) (lf 102814874558611) (lf 102814874558611)) (lf 855784546461073558) (lf 14027432137) (lf 1908945)) (node (node (lf 6644129827) (lf 15301640199) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 14698496154) (lf 3293453)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 12482723857) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866551) (lf 1040463)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 117659958689846) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 128108608413863)) (node (node (lf 84023517546408279781031942) (lf 3408231) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 29140480991253) (lf 129206509461699) (lf 139104127639725)) (node (node (lf 14832345243) (lf 12482723845) (lf 14832345243) (lf 14832345243)) (lf 11584834533905444192282) (lf 121510599237781) (lf 2072701))) (node (node (node (lf 188423) (lf 3178789) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 16643981329) (lf 56628540137507) (lf 56628540137507)) (lf 175926021685280) (lf 6913024067)) (node (node (lf 5570224147) (lf 3227975) (lf 5570224147) (lf 5570224147)) (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 127008023044291) (lf 136904835915977)) (node (node (lf 10330320810210796666888) (lf 3309935) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846777897163571348) (lf 14027432133) (lf 69826438291503)) (node (node (lf 253975) (lf 16643981317) (lf 253975) (lf 253975)) (lf 4094124085) (lf 14497276054) (lf 2089213))) (node (node (node (lf 368657) (lf 3309867) (lf 368657) (lf 368657)) (node (lf 1333091880732508196) (lf 128653061865496) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 15235342531) (lf 59930162520101)) (node (node (lf 46732801122323) (lf 3195219) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 136353669906516) (lf 16040452263) (lf 16040452263)) (lf 1477224663142137864) (lf 131407546245323)) (node (node (lf 7969822190145161576584) (lf 3539321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107957911) (lf 14027448523) (lf 140203773485263)) (node (node (lf 88521357631641) (lf 12214255623) (lf 88521357631641) (lf 88521357631641)) (lf 103916399665325) (lf 1117012018962530456) (lf 3514795))) (node (node (node (lf 253969) (lf 3359031) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 17046683688) (lf 129205167038635) (lf 129205167038635)) (lf 125907571876035) (lf 1062977070778040516)) (node (node (lf 117110136316053) (lf 3277151) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691405331) (lf 126459138850916) (lf 3691405331) (lf 3691405331)) (lf 8560262138234951729288) (lf 59930565189677)) (node (node (lf 120407194820755) (lf 3539327) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 5704933443) (lf 811059)) (node (node (lf 12013838499) (lf 15704342535) (lf 12013838499) (lf 12013838499)) (lf 8523341883) (lf 139103053766861) (lf 3244303)))) (node (node (node (node (lf 873787397950718084) (lf 3162395) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 14227767313) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833759) (lf 8523571231)) (node (node (lf 663569) (lf 3473729) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 128655075131446) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 131407143297191)) (node (node (lf 118208171548823) (lf 3359083) (lf 118208171548823) (lf 118208171548823)) (lf 11363464594523139899412) (lf 1053955576194228418) (lf 16980484301)) (node (node (lf 12684861589) (lf 14227767301) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 990910679573102740) (lf 208915598770236))) (node (node (node (lf 1237127) (lf 3227943) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 17046683665) (lf 100617059360931) (lf 100617059360931)) (lf 1597507) (lf 15504023779)) (node (node (lf 10403094675) (lf 3424585) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (lf 8486466154191170060422) (lf 16712016073)) (node (node (lf 1261025489527685128) (lf 3391859) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1499191) (lf 15906480325) (lf 16040943847)) (node (node (lf 12819112095) (lf 17046683653) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 119311441764553) (lf 3162371))) (node (node (node (lf 630829) (lf 3178801) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 12080021544) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 1603340847750594596)) (node (node (lf 46732801187861) (lf 3424597) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 125358687682646) (lf 3288719401) (lf 3288719401)) (lf 110514274869385) (lf 131407411962059)) (node (node (lf 50031738740763) (lf 3391869) (lf 50031738740763) (lf 50031738740763)) (lf 105015642841255) (lf 16040714439) (lf 9372022478413690945710)) (node (node (lf 1335331) (lf 13422362631) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 6107586587) (lf 3211529))) (node (node (node (lf 385055) (lf 3522871) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 116560312827956) (lf 129205167022243) (lf 129205167022243)) (lf 117111747322053) (lf 1062977070777794724)) (node (node (lf 7822230220957683957892) (lf 3408225) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 139653278580836) (lf 12282405043) (lf 12282405043)) (lf 58829979623499) (lf 68726792429613)) (node (node (lf 981871590655615122) (lf 139269) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858458776) (lf 5839151123) (lf 1851570)) (node (node (lf 15235080355) (lf 16912449543) (lf 15235080355) (lf 15235080355)) (lf 8523341871) (lf 1135028616763703500) (lf 3522835))))) (node (node (node (node (node (lf 548899) (lf 3162391) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 10201735192) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 745559)) (node (node (lf 1302663) (lf 3506491) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 128654940913716) (lf 3288703019) (lf 3288703019)) (lf 8412634141899923931268) (lf 1612349146651181126)) (node (node (lf 30238650343447) (lf 3375461) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 136355146301546) (lf 12282388643) (lf 12282388643)) (lf 12175328519692063703115) (lf 16980484331)) (node (node (lf 1946378261) (lf 10201636888) (lf 1946378261) (lf 1946378261)) (lf 34638576115739) (lf 46734814781461) (lf 3080313))) (node (node (node (lf 565253) (lf 3440925) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 14630920282) (lf 1368103) (lf 1368103)) (lf 1144019320927797406) (lf 23622975520)) (node (node (lf 1204243) (lf 3490115) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 116560715481146) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 1071984270166769830)) (node (node (lf 118209782210711) (lf 3178861) (lf 118209782210711) (lf 118209782210711)) (lf 99517816152213) (lf 5436448837) (lf 1957999)) (node (node (lf 2214846491) (lf 14630821978) (lf 2214846491) (lf 2214846491)) (lf 102816351084699) (lf 1761367) (lf 139104060407996))) (node (node (node (lf 79790579942186610048679940) (lf 3457321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 102264782405656) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5033746499) (lf 15504007363)) (node (node (lf 801725406134829203) (lf 3195211) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879702695) (lf 138551887888456) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 61030211084331)) (node (node (lf 101715094462601) (lf 3252619) (lf 101715094462601) (lf 101715094462601)) (lf 11437260579116744491030) (lf 663631) (lf 16040911055)) (node (node (lf 1318945) (lf 1187975) (lf 1318945) (lf 1318945)) (lf 4094074909) (lf 136903762043033) (lf 3252619))) (node (node (node (lf 1286277) (lf 3277107) (lf 1286277) (lf 1286277)) (node (lf 10994520702001000833058) (lf 14362001448) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412161093) (lf 128108474425541)) (node (node (lf 99516071190675) (lf 3408215) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (lf 128107132035269) (lf 1071986469458690218)) (node (node (lf 87421711769747) (lf 3539325) (lf 87421711769747) (lf 87421711769747)) (lf 855785096552530070) (lf 12396576851988690042896) (lf 1941737)) (node (node (lf 3422871587) (lf 14362402902) (lf 3422871587) (lf 3422871587)) (lf 1135011022429913244) (lf 14765744282) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 12080783412) (lf 55528357437477) (lf 55528357437477)) (lf 96114251522628260181950494) (lf 712783)) (node (node (lf 1695903) (lf 3309885) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 102266795671606) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 13208364209366475784230)) (node (node (lf 47832447049751) (lf 3506533) (lf 47832447049751) (lf 47832447049751)) (node (lf 6863008549520194945170) (lf 139654620758136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129206375243971) (lf 130307900350669)) (node (node (lf 10478020867438799962132) (lf 12080685108) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11584834534455804051482) (lf 1531270608053633044) (lf 16711884985))) (node (node (node (lf 1613957) (lf 3391779) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 15436226662) (lf 56628003282983) (lf 56628003282983)) (lf 4094042145) (lf 6778806339)) (node (node (lf 5570207763) (lf 3342661) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023060679) (lf 128108608659657)) (node (node (lf 7896026205551489900678) (lf 3211631) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103915996881045) (lf 13758980293) (lf 69826438324303)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 846779546229620890) (lf 5839052823) (lf 17114718399))) (node (node (node (lf 7379382255801213173892) (lf 3195179) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 119856968712216) (lf 26940786663433) (lf 26940786663433)) (lf 13624713411) (lf 8634112179769926238370)) (node (node (lf 46730922074131) (lf 3211601) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 125358553464916) (lf 12819226795) (lf 12819226795)) (lf 12101424440460528091144) (lf 13355938164705535475754)) (node (node (lf 7969714099905612644488) (lf 3449251) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149973036613654) (lf 647239) (lf 140203773485287)) (node (node (lf 2214830105) (lf 1105960) (lf 2214830105) (lf 2214830105)) (lf 68723570810925) (lf 136903761928345) (lf 3416479))) (node (node (node (lf 1679517) (lf 3473717) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 15704342568) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 130307766132933)) (node (node (lf 117110136283283) (lf 3359067) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 136354072559706) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 120407060603027) (lf 3441023) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974297) (lf 941365585509941392) (lf 1908913)) (node (node (lf 87650737709102135901454371) (lf 15301927012) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341815) (lf 121510733455565) (lf 3326221)))) (node (node (node (node (lf 1335443) (lf 3473689) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 12483436602) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 1040415)) (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 119858981978166) (lf 7315234853) (lf 7315234853)) (lf 56630151028807) (lf 131407143526599)) (node (node (lf 100615582834835) (lf 3424615) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674136125476) (lf 129207314800843) (lf 16980484325)) (node (node (lf 10805813397) (lf 12483338298) (lf 10805813397) (lf 10805813397)) (lf 105016045559987) (lf 119311307415701) (lf 25502392428))) (node (node (node (lf 319495) (lf 3195173) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 16644186232) (lf 56628540203047) (lf 56628540203047)) (lf 1441185969645944864) (lf 6913024035)) (node (node (lf 3422773267) (lf 3342663) (lf 3422773267) (lf 3422773267)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 127008023109831) (lf 16712016101)) (node (node (lf 10330320810210796666888) (lf 3342703) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 828761849185206420) (lf 14832771277) (lf 13503516619794991923246)) (node (node (lf 516127) (lf 16644087928) (lf 516127) (lf 516127)) (lf 4094124077) (lf 118761685827734) (lf 2089209))) (node (node (node (lf 630801) (lf 3391789) (lf 630801) (lf 630801)) (node (lf 1333088032240467976) (lf 136349643374616) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 15235375299) (lf 55531981545509)) (node (node (lf 29139004497941) (lf 3342675) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 138552693194836) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 131407546245291)) (node (node (lf 7969822190145161560200) (lf 3187075) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091751) (lf 14027448519) (lf 140203773485231)) (node (node (lf 88521290514576) (lf 12214919222) (lf 88521290514576) (lf 88521290514576)) (lf 103916399665309) (lf 1117012018962432152) (lf 3547567))) (node (node (node (lf 385041) (lf 3408183) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 100067638165556) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 1062977070778040484)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840803) (lf 128658162139236) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769480) (lf 68726792478797)) (node (node (lf 120409073901723) (lf 1105925) (lf 120409073901723) (lf 120409073901723)) (lf 101717040857240) (lf 5704933395) (lf 679987)) (node (node (lf 15235063971) (lf 15704580202) (lf 15235063971) (lf 15235063971)) (lf 4228309039) (lf 139103053766813) (lf 3260687)))) (node (node (node (node (lf 1089541) (lf 3195163) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 860289795624386718) (lf 8523538511)) (node (node (lf 1187977) (lf 3506497) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 136351656640566) (lf 11611234469) (lf 11611234469)) (lf 98530627489893313900199942) (lf 1071984270166999238)) (node (node (lf 118209782161559) (lf 3391851) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136010772) (lf 1053962173398221003) (lf 16980484269)) (node (node (lf 14832345237) (lf 14228168788) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 120960776315028) (lf 208915598770236))) (node (node (node (lf 1368199) (lf 3309863) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 17046839422) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 15772459235)) (node (node (lf 12013707411) (lf 3457353) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 125357748158536) (lf 4228243495) (lf 4228243495)) (lf 8486466157489772093574) (lf 1117020816129425608)) (node (node (lf 1261025489527668744) (lf 3424627) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 34638307680295) (lf 15906611405) (lf 17114718443)) (node (node (lf 10671579287) (lf 17046741118) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 136903762043093) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 3211569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827026571307) (lf 12214255656) (lf 58827026571307) (lf 58827026571307)) (lf 55530236715075) (lf 1603336999258325028)) (node (node (lf 83417800140907063963435012) (lf 3473749) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703017) (lf 126458199326806) (lf 3288703017) (lf 3288703017)) (lf 119311039013063) (lf 131407411962027)) (node (node (lf 10404224882845128286226) (lf 3416479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642841239) (lf 1071971074416656582) (lf 1958125)) (node (node (lf 2617548835) (lf 13422878792) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 50033349713947) (lf 3227913))) (node (node (node (lf 9961593105864873607174) (lf 3359035) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 117659824472116) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840344261) (lf 1892455)) (node (node (lf 7822230220957885309060) (lf 3440993) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550840499) (lf 128658296356966) (lf 12550840499) (lf 12550840499)) (lf 58829174300739) (lf 13429720636300764741676)) (node (node (lf 981886983952629915) (lf 1187845) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 6107586627) (lf 2039929)) (node (node (lf 12013887651) (lf 16912539772) (lf 12013887651) (lf 12013887651)) (lf 8523341855) (lf 995415378645057692) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x54419a81c7184132565d28c1d108e2614080897f12ee007c3c2894b0f9e236c64e8c11133a03d40a98051108e261460e878512961f3c46d89490fb225a464e8c11133a03d448489890ff626b464c8c94993b04042da89a0993704042da4ba5983a211c4c2802700420dbc4c88989193a1fec3c289ad1292252c4a887d90f9e1f4c4b488db117e32645d289a1182226742e58c9a993b3074423898513120dbc4c8802700421fec3c289ad1292252c4a887d90f9e1f4c4b488db121222fc5d289a11822267407a8c99192a326e4cc84d117ee123c11386a699331c9c3a289bd192f0fec3d64c95804e009464989a90cbe2fdc31482270d41324e24085a0974b30740808bf7044e2e92648c22706d1323e3cb8c8d97ae256a645c5c70f2531764af8842983b26d460e898d0f7231744dc4c77804e0094011886b11b631da62ec3c9004a008c62e4c6787921e6a474c94f11d123964b588e4983b319c60e4c8989da0142633c6110f6e26f260ec9a1108e26141ba85c70f26040460e89911746089c6334c879226241a633c0250042319c4c44c858d621adc641cc83135930764c4802500423074633c6b10d6e095c4d68c671351320e62a89a891231fdc4998890990318cc63fc4990d0d31f631f877c98f7009401182e917cd30be31f87050ced211e4238c2f136931ce01380230b211fee1188bf68f9b01fc3e687fa98870f041c7484798e6042c08081d3108d30563bd86e6908f0084011813f102e1f4c4238991182a263462183c90f7226e260ac02500422e8c1138c1498f305e42f64c3d987a164263bc31b0eee163263ac44d097531ce4d08101004e008c01081d3027e204c3e788db172a16444ce4c7185d20c6a637c7cf11b61642636c48f0b7531ae1b8879298d3074c09f4c67988e3152632c1790761318e38c807290971f5c4254c618e0a1dc2422c94f1089317e5eb890698bb0c7c62dcc510f35316661c831e98af2f8c5cc4c55804e00945e34c53890219d2618c71d1861314658e886c989f2c7446e4c4d8c561a1a625c62b0d15312618284150755311e6198842985f074c6174c45895e1a7a617c023004230ba621c0250046008409f831f188330d44094c3f85a6024a61ec8dd0c4e30ee3e888fe987330d444c4c3790321f544a98784986b257c4354c3392be2422618c71f00e530be3c2813f185b254c615c903103130a6394868e984f11f42cd4c2590ea25ac44b4c238fa2253240ec957103930861d98434983f25344a7889a983b1ac44d682311311306e2a987ac98330bfc1d547f380fe05843f9881f92b2207a60bc3d90755305612b89889823009c0118c109827120c0394c118ae21632607c2fd06e20d9a606c3bb0f35302e3e988469813145c2f64c078e4601ca602c4b50b75300e3cd8c0192962ffe4af895c97fb1f3c4ae879a97f716fc3c94bad804e008c5d64bf9967621a25fbc02500422ede5db8256978b2f144234b37966e21d25facba7062d2fce28c85ec90e71f5c4394bf197da236a5f7c9690f592fb63e78beb92961e125f4cbd90f092f9e3c3894b12be21ac18d48e18faa23825f2c48f0b6d2f8e2c6890d921a24e446f4be191c2240c4384bdf92be236a5eecb6110dd2f6e3c487ad17b325245ebc96b12d12f563158bd0974b009c0108ba513321e1c4a887d3117e134424786a50c5218f45e889a897a7244c4a44bd1804e00945e7c65f179b2ddc3c34bcb8ef60cca5e4c4970d0d2f1e315865e978b24e44a84bc386120c1c00e483d928e20f243fc7d910fd2f061738778977f0bac5dec02500460c6a5ddc4af17552ede5db88469773120427c48c18faa23025dbc7d3175325443c44ba5804e00940118ba5095e252c5d587cf133a236c484858d0ee6197c5d44bb5893a154c3434bb3928e22d25d2cba117492ec624c84d0975f123c3434bad8ae616325d5c5bd0b6d2ea64d4863d0d5e1a925d3c78716eb2dd44354ba58f1226d25d1c2fd06e20da25d0c4af173f170c2db48539266214a5cec2eb07820c5a5cdc2e904620c6c3458869122725ac4894b9988d6197a5cbc62b0cb92e562df85b497270acc1334b918cf219dc29e871b00e52e3e33c86770a7a12125c1c55d17052e3613e86ec97171cf43764b898c5a1bc43664b878c5a1bc459586cd170b256c48ec96b12392e0e16b80929703192400e4b7f8c5a1b4a5bec39d0bcd2dee22d858896f3190c3be4b7792122dd64af894a96e7043c0868b2496e321ec5b7c93912312db6064858a96d70c5c5b4c2050cf52d9e20c87b096cb032418d4b6382f2179a5b0c7d312192d7e085834a96bb11ac2c44b5b84620d225acc6450ef92d5e3e0800896ab1f3c46d858a968300241098b4096a717d40394b5186160c3400e4b4f8dce1bb4156853300e52d363f987e780be1f0c3f34b4b8f7a00225a4c64b0a321baa5a3c64b0c9a00725a2c0dd168700245a0c05f0f7a255c3f24b3f8f0e0d2459ec949167725ac43a4b3396661fc259cc8e5166f1f6459ac9490f012cce4ab88cc96631f6424c89130d0d1c4e38a871300e52cbe28b85e4965b10143d64b2b87921e62594c4af0b652c9e2898458964b08d411b8b23801201fc3e089590fe52c863f9807e963f1e5c58ec7d112c12c6e228844f0dc92c66247868a962f047c2db4b1581ea1682589c02b017a06440bd808100e5) (ReplayFast.packedGroup 6 0x17342e78a1f143615c4235858d189e1e7a3e1c62d040a282c1088a0f00c6018450b8d450192352451187c3140e17342e78143143e286c2b8846b0b1a23643ec893b1a1e2f04509833306ce342c1f447c39416285c6a280c91a92288c10280830102018c03087c70f860404085833314260fa46868366886304fc12884309a93170c2e38a1b140e351e0e98c9e9a8b0814050809f066e0cec17382fd0766284c1f7834b06920404125814d0862074c5034d4397da1e3c51b4d4185e20d2a58ecb1d121534fe1b882fd06652fb65f688f29a7b12643454d3b8e521a22698c1d3086a0fd43ea4d1f8692344e125843297df11a432d48f38f7a28cc4ae8d310fcb18443eac7b5147d1f1e0e981388f870b9c17e8a130f83042c3dfc3ef06951ef65058d13146e08445078209041e242446d8a330c5a288c5f787c70b8a17041b78d271436287c50986f30cb21e144a687d1113623fc4e1897f012a16442c480af0aea15cc00487bd0f821efc3e187e511e6017c0e8818d0c4e10d42b183fb07f2188a3e3c95d146634c41028a0b0422344c5118bef0f8e287c46d808500ca01844c187d5019203ec00c80bd0a3a162c2b985ed144d1f5651989091a2628dc50582050422083c5118bef0f8e287c6908a07141e270c4bf80950f0a25344a987d10faa226c40c8d3b0766347c1ec837b019e036450b81d3067a017c21a843b0fca0fcc12887bf027a201c08a4d3b86720bf41bd47c7940e288c5058a370b7a286c3c2894d12a61f443ea889b11fe20643e3837a9a73116c2d14d378dde1e9a69ac6f10f311f1e0228a0f1386025419e82fd03a604fc09e80c901520ce41d98435087606cc16e811510161f1c3fa807f0ac6189a699c2310d152fbe4ae8a3317de34c651d8d2f8de21e5a696c3b30f3d349e2e285c11436333450f4bef9416344c51b8211141e236c1028bef140e17142e08a1b143e11ac6938d2b81921642694c5750aee2d0a693c0a1013e053419d83370202047c1ec82e71426285c1f78d258f0e346659e834a97df282c6898a370422283c4848205146634645f783b307b2347c50b80c903a60cdc3c482fd129a284c3e883ef113610d25f7ca330106271c199833b0ef60c0417e8595142609143d387890ebe1d9c3da89490d4228fc3ec8a2f0e520fec5f74d1f8766347a68cc1330422283c104820f040a287c68c83b31a42347c4e389830192345419b843d1a470c04181801c9a4318b4379846d0cb5347e0e98789129a254c3e887d51136206421d8251027d3466030898306660cec18180fa9a272424519862d1a26346268ec13d1a3721d44b588109a33196c68bc6f11a2134564e1897f012a033c06c8b429a2719644ae87971a231ee451d4d0f85e21de2685c0830102342a686c7b30849342e3d983d9084934261fd834e9a0f0fb41b64d0592b21f02681c1d308752d5e3e1846516ad2d365a6807e9a030a5467fc28f086533f608585b099f70294051806500c61d143da87250ee133e614a828f087533de085834c99eb0ba41a54cf38da61b3c292850499e31bc45954cef8e52325a676c1cd07f210e2675c0d7063133a61da843499cf04042dd4ce583a604f2671c2eb076a0c5a670c7e500bd337e1088b989997182c6654cdd8792336e3cd8cd998021e1266bcb1f129933564a58cd38f9e25746334cd18ae2333e06d858a999b11ac32d4ccb8bca289a664c7cf12ba2caa663c3ed0751331622d84f296971efc5a54cc392a623842c54cc181b60c6265fc46b0cb624342c44cbd8f5a154c30b8cbb80fe1cdc3fc88f7126932e65ee865c918b255c46243e7889e14bc24543e587ce01b41f24cb783e20d6c19b49698f36256c3ec8969165932d606181288a7314e429a867499671d2411f86a0974b12dc5d24cb18a761212657c4b5195a1a7c2dd87490e8e049c0494cad803612d434f86a50e920912655c53b0915329631e8678993f011409f4c9d95ce16fc56c4c898c162bba63bc5ed0bca16ec06085f702f530862da84df0b752d4e2fb8b52983b12b434f4bf78b8216da5e8c6b30d4126666118780917f24e445f47d3983a1f4c4c68999133a2fb463b4ba58e8e1a7a4cccc1d0fa626340128023133226843c2894b0f9e21ac18f83c913721ed430889bc9333211c4c281010b8216d23fdc6ef0ce91f4e5d28c1d108e261401380210ff61e244a589510f9e1f4c46d88bf184230444ce85cb13322ec426889ad091e1aac3b089a913122f445fb8629044e1aa2610cc9f0ff730743fd899d193a2fc460847fb974a211c4c2810112fe25dc00f80f50ff6054c64485a08ff730743c189510fa622fc4238985004e00841b7899113121fec5fb89ad044e1d8435586b3135226645e884d10c52123c3544ba598422e9460e8847130a327c3c28949129625443ec87cf0fa621d446d895d117e30444ce80f50b9626645d889ad195632944c84cab983a040417e8369044e2fdc4c44ca5994a0b9c3bd82ff132a18444de874519531a84653c3ef044e0d22652c335076618444de87b513721e643be8b590c7a328e4d886f113512ec601380211761327e42389851342170464f899c99430ae421c4c9f983a009c0118c998f0a31bc4a54c9597be252a610cba5183a211c4c28101192a264417e836707da326c4d08785129625343e787d111b6226c608899d01ea)) (q (ReplayFast.packedGroup 6 0x18c4c189c719de28cc3fa86291acd1fd63be86e50dce14640ff8dec8d2f360c04180631306271c0428065096a1a5c3be8b511c3217b428e87070e7a1b9c0ff827e86c3288c1b085bb0b6a1fd425a8bc30efa1a5e34886971b151fd66c189c7010a1fd42e284bb08aa384a3faca2f091e360c2f8877f0bb21e1c25384e112a22f0c6c589390efa1c9c48c86290d0d0d866c185f1143e288c4c189c7020204946b8811f140e0d843d2878703a6254c48188190272036c50782fd1bf51ef65b7868686c3288c08f81251b0617c43bf85b30bb21ef45c086b30d4a0d843be47bd9446049451788b5023e1dfc6c185f10b66176450f87f50f7922d66c18e1f147e02044c189c70e5231dc51947f5814a027c3b98db3198a37a23decd831446387c51f85f1023e1e044a6894f12de254449c89191296257c4848a2f0efe16cc2ec84c31386025404180850d0e1a24710875d0c2e18546c587ad0d720afc515807f0f7a1fd432f8947087e22d424f4e219b0604940408983138e31de5a38c769c3f1ed470d4e1d803203046984e1b947625763c0894b12be2574702cc0d1c09386604080611c2f03140bd4d679ace1a2a709c4530bda384c3be4c7798ee1df270ac77d1787260c4e38bc29c2702040308305061205ea63bc5bb024a0c141838c770a320072708c63d1c19383e00c84b5025216ea706c2fd0ef9382e39386e69c13260c4e384b517020074183877c9c0f11ac2c84d239306271c691877c9c0b1f3c50b4e038f0225344a7896f192d38061f687ac9bff0fec5094dfd8102271c0948cb501820eaa6fdc77d067211540fb801c9bf3074c3134df796de23aa187c30f0ef937d666c8c0c98070ecc6014df38d5a1a826f8c6bb177137be3218b7903ea19ea5dcc0a5013e2ee26f6cb5104fd37ae22d8de98f02379e64a85889bcb260c4e3801d1bc70c0c3be4de187ea1eb26efc3450d192dce1a58b73069137763fa807e9aa71c9c3a28db51aa5375e35586749b07289c03080650c06182c3ea49018c4e1f4648189008f9f01940308603147633541f689c700ca01844c186051bae1df41738b5105fe0e8c50785ed0792113c3cd895d12c21f3c3e88899129621b421a831903a6032450385a10b9a360a6ebc7b7146e1e1451d877b138e260c4a587cf12ba377451987970f361bc41d98a2b1bae190c32083af02f200726eec94b0f9e25743bd8a3b138e260c5a381790bda1b8c6db83ae9bb700640bc8d309b9b13c450d4cd58f6e373451b87b5147633546ecc73f0f6133566eb83a905fe33526ebc08300c60a041008dd583fe1df25c2cb850d9d373e3e78dce9ba70dec19a4c0198021e826e8c51916920e9c2f64dcf92ba1e5a349c47b0cea1a4c22c4dcd8f6e1e9451d83b31b97336c51b4dc981920c626e3c21114153716050809f06ea17346d44dc3840a19726e0cc5b062d36fe4b0879a98bb31744ae4dbd87821e6a6ddc2ff18f936e617f877c99ab1e1466a8a0e9b6f0ecc3cd4db58e8a1cfc5178633146536ce35986b9145e18ac5154db18c5634ca6d7c79b042236b64b38873062d36ae3bf87ba9b5303d40ab4cd799ae1e0a6d3c3bb142d36965ff88fc9b47028404f811f1b430dcc0aa4b8d8c9a2e326cfc10117c9367617483169aaf123c6ab4d9b8192364a6ccc0ef0671365e1bd83369b2b0de407a837a9b27116c2d04d919ad21df26c7c211172d363636f83b09b17029405187a30ee130ee61d87809b13029404f8d87895e1ad42e184f69b0b170c3c94d838f0628da6c0c0db063535fe11886889afb25bc43cc94f10f135ee4b78d79929e245a6bbc211062e2f745cc4d7592e623842c44cc399861e1a6b9c6450dc935c60308983023e049407d4d6f80ca01843024d6d876a0e3a6b5c063130607d41104d69802e00643274d678462282a6b2c0a5013e02144e380651306130424584f29703271c4c18647170130ee61d894c9ac7084418f4d6184222f1a6afc8e5129135762b885889aaf1c9c3434d4b8f6628ea693c7b71ab521ae2f885e48f8710c451980c90f86281c6938a3b0f7228dc51984310f86281c4358a1f0c5a352c51185c5143635365e68b989a9728dc51984310f86281c43580c9143e236e3c0894b0f9e236c6ac486b8192349c51d862d0b9a03d42ca8a37141e1e044a587cf10d6242432e86ef063e0ecc3d34d278c5a1bc46938a1f0b9a3532693c79712c21f4446e890b1ab2349c51147c38f86352c6ab4d5b8c2228fa6acc5710b15355e519862d086228ec32e8d55963e242a6a9cc7f145d354612086a89a9f09043524d4d97da28da6a5cd4b0f7228da6a5cbcd0f8610c45198d438c5a19723e1c7c3026628cc042806500c2260c37786f114761e9c2ca85ff01f6006405e8d318a3a17b2686c0bb0b751f0e51983b30f8628dc68686f11476350c1ec8a170f0e25343e8889b1a6135261fa8d4583a610d26a1c7c3146e0ecc06484311a1e283a686c7c3146e10c46864d0f974e0c7a686ca331a1718b45f6cbcd0cb92f06327877c91e725d4450c4350faf1f5c45047c387661ee43e147d98e521a1a3e1c431146618b451d86f11a6a25843e8890b0cb910c6519820511e61f3c409887711322fb451b8d431416084450787c305fe0cdc19980c907660f646a48a3b14461bc43ec8a070f8e04040858a1306ce0fb40e984308fb3) (ReplayFast.packedGroup 6 0x321a657c015195d32b600a8cac964b00dc5924e4d808239326c8c0c51b21383e00a8e0e9c8718ac7214e8d8c7e3a3265bc307196d30a63198c289c9701047254e4f860e393a60bc2ff182d32ce3248cb2822700d40894b8b8c8a2e2a170c09b05c1038601180e081c7008c0714215804a085210bc025042d045601a8114847700dc11d4239806e08e224fc039093d128e01c84a2894300e42504471804e11c2237c02708dd01260108048808f00840234567813a159a025c0210095037e01180de9d431aec6c24da38b8e368a630c6ab18c131d60208c74996300bc6584cab805e32aa65ac03d1969130602084c08973010425c44bd808212f225fc041097d12ee02084ba891300bc2444051807601422b7c0a50add03e601580f881f700ac07d40fd805603f2172c0a305c9076605081d8809b00ec02641db8142076a027c03b009d2e4e1438b92970701045c14129807a04a2095c03d025504be01e812e825b00f40964245807e0912098c03d02611216017848481ff00ac07f41d78142075a124c03f0491091e01f8246891700bc2454487805e121a246c02f0919088e0168222844b00b41124221805a0882738c02b1ce138962978e2487cf00bc1f34e9f8342181474ec07107d53a6e28b86ea9d3312dc3544e97869235f43d64e958a2e157a749c44d0d49248e49c89229d23336469a4e8f862e21b64a7886c923f257c48f4e8d8e1e1b942978674980330043c24e8b8e121c2c0394e8984ea0ea2743c4b70abd1fc63f8807e9d0b0a8c1404e838a7619ea1e8c3d10f353a0616182c1069139fe06b83d106311fb602f88f70fd939f63b9865a9cf72ffc4734e7982020d3273bc62b159d2246448807e9a0b34140044c15982a0ea2456c947115939d615b82b5069139ce13d83a89b930ecc6e448ab92b222aa738c0bd032203f2737c1fb03f20ea2736c77b0c7e190c14083a89cd70a7c1d44e698e4e1ec2733c2350c6e1a22599c567166601fa732c27d0751398e25385b29cc32f4c3c04e599cb21a1a72fc56109e1397628a84589cb715e45664e598ee616c272bc47f0ce939561d883a903262d3a631c71b18c5394e03f87f110b922c64ab88b0922f253c48b86889ca30bc4202838e9c9f09041b6442383862e52210c423011a10826a7c6491a9d1ef63ba87bd0f5922d645a89169c9b12e42ab855d0ee1392e2098b829c930b441404e478bf617e40394e4580de01c41f14e438f062f4c3454e41866e0ccc0ce80fa9c7f0eec5584b8f971e38f60178678997f18ac65f4e3b85e238e61f783489c6f0b9c3be493d927a1de261fc03f187d38d6015802f0b412d762b98b5c9c671adc33e4e31854e0f8a717c2eb05d22a3a716c5bf0b3d389e1088e271b1d38ae0e185ba9c5318ac3168afe8fe3255c3f84e2797ba0c5a712c44f0a39321e3438c870cb5388e015802f0b4525767108a3f0fca28ec5a3895d146d38863f28b470f521eea70fc6b309f1044603f81110fee24cc40647e58fca0d82709c3ed0f6138261758316921b1624486865e9bff10541b64dfd96e20d226fdc2e916bd37c63db8a3e9bdb34bc5194dcd8dde1e5a6d9c2270d15362e6aa865a9ae3029404f848f093237326b7c73d0d3d318605280a30e7a31826b3c5c91be123764a788dd0b1133566278588998b253c46e4b51874e1df258fc589163e23725a3cd2706c1242e50b88bd860a1df240ac94f12151f3e4a7881486c30d8451b87b90f9d1ef63de89708f9f1f3c1b08a371446018403285bf0c091f3e45e8a131476288c2da8101198a283c3e78b47142e0fbc34b4b479b06284c51185b5020216cc4c189c716a2114c2f683a319aa28fc48cc3fb0d2d1f3e6c18361146e22f451185b51ade33142d980a50146020c040806300c2260c4e3808500ca359c08c877d12322e045a3845502f612ec6f887250f9e1d7435e8770923324643be4d678b6a02044c189c7010a019409480bb0b4216d400c85b30efa387431f848709b60ddc3c94cc59b0635bc1b08a37144616d445e80830102271c04280651b8a281c0948cb50182331451f877d1c3a17b436e87b10f9e107a662c5b50182284c04280651ace0fb42028cc5142d359e2da80c1020228ec50987a9010602040428065084e074c6628a1707760bc421a8c25069533166ed83b10efa32f637185ec8d2f0ba434b8c6698ef0f2406d8c6712c2253c46e886d063225363bb858a917b288c1b08a3700c2019430285bf172a16cc09288bc92332d1c22a8d3092131adc3c948bd947616fc6d180611306271c0428e09117a1e4c35e84bb18ea11542d08e0d01f122f651780611306271c0428371141e03e45058c670b42258422d8c75129e37c44858d6114551fd64a788bc86c30d843fa487d8b7a2ca243ac6330e5235fa3face1f1b551a5e4b0887906950d866c18a231c3e28fc1b08a130d2e16ec0808dff0fea19fc4e18095010a01943c2894d1292253c4b5896f10ea1eb41a7834b0e4e0b0411382f1197a1aa450b86c11bb62e023face1f147e360c50986970b7604046ff80830102018c4c189c7145e1e943d184270f0a25344a4894f12d625bc43a8cef0f5a0d2c519872705e21fd450b8b47023237f240cc8a310f91a5e70f8697147e20643938e02916b253c4b787ac9033360c3c08951129a24e44a7891912de1e8c517848f0106))) (q (q (ReplayFast.packedGroup 6 0x15c442c4f6985d60efc7b3c0dd06313b7e4ba87d712da22044b7886d05d60fd41da838f071a0c6421980ab02c20acc76f4f65802a004401f4f5394e63d4c5864f638632061c1c74f618d9e14943694f138cf219d40f88f129ebf207c4278269072602ac0b04f5d909e2c827aac63d0e0a3d527adc63f0e2219ea7acc04509a93d5e31e8f558d5619da7a9ca3913fa0fd40d387ad0aa6185c7a8c7831e9f252c4aa8c3511021f5c0c24f4d8c5a1bcc3674f31842218ac6c787351e61061617583f5076a06127a5c211174e38227a4c2110cc5069e4ba87d712da22044b7886d05d60fd41da81a69e8f061c3f9c2bd0fe5061618c838f0866351421a80ab030a0b7407088031bb93c260558f089e8b3d041c74f438e621eb27a0c86512e93cfe22685ba877b0bac1de4f3d86363cee3b985870cbd34a6103820d1a513ce604682469e6f15d42bb8b4a9e6b04045ca4f338b021f12798c65f164214ac3f34f2f8e02017c49644a3887e128a796ca2d13e22d32795c2111e493ca60228ce49e4f340c4c18a5b06e62a8a792cc33186a197c6cd831a9e471704790c11f0b693c7e31c8f1d8afe228a78dc22f04562c8a78cc3b506313c5e2e0859a9e2b19e433a8f138556088229cc5390add3c4608f8366877b0ef4787c20d062d3c363eb89749e171adc33b41a786320e3c6a28435030a02ac0d38f0982c20384783c80310413c16202834a9e07157425c4f018c7a1ab434f4eff8e2e19da77ec63d0ce93bee204840716993be63bd83669def038477ac7c9100920ae10783b705be09844154ef390061fa2778cadd0c0e2ba2513ca27002a004400988d69ddf11c400488ae90571bd44154eed90163772775c8a312d93ba61758bdf186a228c18d8e090c5e18c406e80d5077a2d2c6708ee788da1622772c60715513b8e5408ee18c0e29fa76fc81f16413b76590880101bd26ee1da89ba9db73b5476cc60b1daf184456d4ed595ce3b4e3038af29da30bc41a44ecf84de1ba2766c5a1089a16da72ac27d1ca9139627284eb0ee13b2e49f88f71d2224ea764ca9d0de22a62763cc6300e6120c33d420385a20b54101423f847e1aa2762c27d1d161b9a761ce8b0dc93b06376895f04fd3afe359869e9d7b010401e85b69a7718cc69d4eb99d723aee58586f115f93ae65858eaf15f93ade3e18a2a9d6b38a4759c6f10cb53ac61dd8d349d5f18b432d4e3d805a38f2756caaf15360bc4202838c9b632bf453a8b051b622a8a755c02d00560cda754c64d1d4f0c043be4ea58ec21d9c3724ea38c961df2657c47d09e132b6323869e94070cd419d8301044527fe04f805083df0bc43168229041209941a681ef10f527ee0bd85ea93ef2a644e98a7693e727bc301859a93df16840cf859a93d704941b349cf802e0c0c4e749e798a21e624f1c02d00560cea4efc041007e1aa24edc62b0462228c34585ad8b5a0d324acc1f312b1275e521837314ed274e1088b9c939f03bc4e5c337066a0aa411149c78b92271635a879293770bac4d3c211062d260e1f7843292f7146422c49778b9225ae35d879292bf1b9415186ec92b30a7c1104957841e2e5a4a7c647195d251e3238cac803b268c00e4945933e25124a1c993128525064dd8940927f26dc49f493d937e24f249dc9b3127524e64cd89389267263c4994929930e24a2481c9af120523de4d588f691e3262c47848ef932e23ba46bc9a711ad024e4c1809291ab260c46a48c79302231a01dc029007500c64bc8030912b007c44a405180520142026c0290099013e014804e8093025c0244047812e011a025c097009501260198048808f00cc023404b8066012a049c97b0125005600a80928027004c04940118022024a00ec9e7003925164f1801c9287275c00e494193fe007249fc9fb003924f6501801c927727dc00e493993be0072499c9d3003924a64e5801c920727cc00e48f793de0072478c9cf003923be4ed801c91af27ac00e48d5938e0072463c9c500390226044801c810f021c00e40418082007201fc03f003900ee01d801c806300c400e489592ee0072045c08b003900f601e801c80bf225402f4009912a0022407c895101d1f8e44a87e280ff23dc03f47eb92661faa3e5c9330f951f2649987c88fc324cc3f047c5928e1f1241cc9471071202e4a3880a9007251c40147df928e1f7a2c1c9590b0520b64ac882c914f256449448a592b2231a427c959109d20de4ac883690032564400484d92ae213241dc9571075201e4ab880690b3253c42c48a392be24f2225c95f089520a64af8828904f257c413418f92be063a444c95f11e122064af888090af25ac42b47fd92d61ff2433c96b11dd0a6e451829a904b228c41247f991461fe205cc8a30171219645188889037228c40d482f920620ba3fbc9030fed20ae49c882a83df24e40f74779928a1de242dc9430ef1216649f877890af24ec3bc483392821de22c1c8d50b0520c646b858288972294225482f914e112a17dc86705f520b643282fa8537216c14d482b90b20a6a414c857053507be41881ee904f20bc0f74825906607ba3fec82d03dd063e412818e8ff320ac0c747f79052063a3f7c827031d02e63fe80b880ff1fe403f47eb8fee01fa02fc7ef00bd1fa63f4805e8f971fac02f40098f9600223e4c7c900111f163e280088d27191c3494c878c56) (ReplayFast.packedGroup 6 0x42c283f51f5627a45128f4e8947011426984a309a93eae44082eb0be2179c0ac8d6c967b08c43c18b3d1da13e9e55e887d15d53e162f88e230b36167c2f385e50192064405e817b089e14bc18c808f01020ecc28e87130f4d3e0e3578c448fe70bac18c838f071a03540d887f28003000478cc60b13d228945348acd15de0fd478c4c3b8e1a1e9a5dfc9991105214e24784d31431000600082eb0c2e18543088853141226244e68a7114ca297c3c28405165a3e2c4a5894917be30d459d8eed1da23a0406d8ccf16420c6c0ef8fba90a7185430b88531876176c06d8f7d177e2a7c2028f86977f185430b8bbf080e3e0a429c6150c2e30ec42986110c2a185c2ed8fa7153e101459683b51f093e9e175878512922cec1fa8f19006a00dc1a889d49e331e144a58c351f55000600082eb1f4e29c4532878501b6252c61a8f189fc31c3433d4fa78c2a185c7c88c3a99d70bac1df8cea9f230fd47c3c2eb1f4d3e0e06d86150c2e0bac3c28bbf129601ec61a8f9106353df604e8099012e189c09f87cf11fd2efe06d82eb0f0a3f844a5895317be30d46158bbf0636081c7df8035006604ea000c00114e229944e6898914120bac30b861507ea1eb41da8f8b0f0a252c5ef8c351102338c7b4838d03c20a2415e8fb29ea3097437340018c2e18540008c3b943a27847a88ad480030fd43d6800110a7027404c8a351876189a000c00110da3da40008c230f0a295c586886d0c220bac1da89bb1c120c6457c82050e2e3e0a000c7270c220bac4418001077e2dd41c6838f161a295c571825d02b2047c2f385ed0b6a16ec3d185f508a615642e284bb1efa1472000c6150c2e176c175800114ae3e2c1da8f868003226c44186110c2a185c2ed82eb076a10cc21a838d071e0b7416f8625000227e4590881f02c23f4c5f08fd08003176c7c5878502c2254441188bf16de214c3f58039000200cc01b89e504d2134c69d89dd1f3e27c25bac78516ea3da2814c409080e2c82813c6fd12ad3c161788f04a04b0fd480d50238a522d32810c38d07220be40b0501f85721cd41608a8504b221f40228a7aa03b14b42b7501b8776351280ccfd50b8e29dc1788faca02f283c0088015002624ca80ac63d18a5404e0d780b102c1404666c8dbc892b158c24a84d2a01f06cc0d5813c899f158c24a84cea01b06dc3078b20974f2e9c18c500b802623c2804c0ab01c1401e009893e9feb2a7c7fa8a569ec70bac1e08f6298f731ec4c850058f0a27e27b1c3d112c2256c436887f1ec5400e5ff8dbca003278450e85db05d618446de8ffd15962ffc52585c71f593ffe1e88c511cfd3ff630a861705d60f046de896112b621b443f8bd706320e3c1c687ad1ff703343f94ff99de603827fbc72916013fd63088f2315c53fce2df85cd1499211e0118021108e04ea7f8ca9314963f545654fef890219f27f6c11f02a53fae240859a9fd338241de8fe7840e2d0a7f2c47b0b353f8e17583bd06321f2c055882302c13f865d383bc9fbf119c5644fdd85d625844ad886d10b221fc1c7838d03da1b2c1348059041a058406a831c9fb720746704fd98d9609a27ebc0dd06393f562e38f209fa70bac7b4831901aa05827e8c57701aa162a7e7c62b1aed3f363168a869f97036409f4fc983a6290a7e3cd41023e29ec2dd846b091e13327ccc7f116423eec661858908da119467080d31a092d5e59d8bdf186628344e8898d1f262c847cc8fc71486074c21a83b9076e3e3c0678f3b16ad3f1e6a08a7a9f8b1acc6224fc39f7637a26a0c5c50b6a040408f8d4114ed3f061078fbf8fe22c847df8fbb19853efe06c80cf19c211846824b579f7e215c32f82f716ad3efe318862f1a093ef66678fbb8aea15dc6824fb990e223844378b611f293ede31f86769f6b18f478084b5171d3ece3f88ddd0f8a11846704fb183f209fa7d7cc350c222b942e385b51f5a047c5504fad90ee326c1a54fab9f22338a7d4c0dd01aa33843f48b4b0fbe08ac02482569f4f0ed47ba4fa58ae22b9a7d1c3ef154536ce08f8f9d0b8a2c142db848f094e3e843be836d0c5236ca7d0c307061224f27cfc11f1f3b171425785b69f37090425b8f649f3330cc5ef8f949f2f025c04d825a9f2b11ac2c4877317313e4e15c82c104a93e363c2894b17be3e327c8c78512922f5c30a86170f5a252c61a8f6911022f7c103802505d63e2c7c885750b1211144514f918f921f144118ddd02c20af41ca4f8f8fe2338423685909f1b1fc46ee8ce108c23e2c3e24ee9986a30cc17582111e7a3ba27c5c57701aa330a230c57508c216227c2c2eb13f228d47c28869167621fc1a58f899dda02c41c74f8585d63da418c80d51f09347e4a4895516761f5c68f4f8593f228d47768f8510ed3bb61a58e811dda044a7c3ca57140a27243c2894b1f0b22041c787f307193e0e1088cc50fea308c3c289f9146a2be4571811f0b7616d424785c5158a161c42c8d298b1218a422d867a8b0f009469485870aca13327c0c96f10da0ef47b482eb177a25d43eb896d1102308c1fa83b51ede10cc1c7838d1c120c6416e81e101aa1e040b089f91042208c3e288531eee09a27bfca13140e368c5114f7d8c8a1b9a7bdc62d15c13de62e184f89eef15d431c88589eeb036c6a28c3906313dce3898f718c9a09cc3734f6f876a3db60e684349ed7)) (q (ReplayFast.packedGroup 6 0xbdc40f88b7126e058424f839504ca07b40f2868b0e6d3a0e31b822b0d11347e7c086e6962701445448a5d1626347c3c089550fae254c615894917ae254460584c3151a0fd460d87ad0c22182c30b8a7f150217c42f28e83148617042cd8ee9889e14bc2434e838b0a28344e8804503a6352480f813f027a0ee459080a91002038a68fc051151229ec0288a8d07ea1e0c305861112922a0453f8b3b0be2179c2de896b1a823d3a589c05115121e144a588811a3e290c54686110c1629fc5408f230be2179c53b8b1302b20ecc7284d1f8f0a25543eb8d1f151936ce7a785a29a3f352430583b3150217c4589c7170f4d0346357901480a300040688a7500a22bf44e9cc5113a501466289011161e014456c8dbd12c221e417583c114ea330452d8b9d040a347c66282eb063203547b48a3d140226f42c4885908b618a422286791fd21aec7ef405194ea404458783c105d60c640648d291592161451e8a01137a1adc02885cd193a296c30386130c1e39fc0e98b130aca36f46d2862696272c4c7f18b2107e240aa028cb9d07820bac18c80c91a522b2453a8a3d140226f42d08dbd08b625844b387f50fae014416e825109a213542a786250aca10d41f783f315462c84589879306e6296a694c5c9192503460008b110f72034268fc57115ce171c7ea85b5154604043df4051947e340c21d8f2714b6071c0ab818500a12dd60e980e08b0f0fc45a640d1800229d451e8a01137a2c3c0688ad90f0a252c2c38ee915f9161e0008b1114ea2c3c068878512a22dbc45f894b110230d45ef8ad916ea25241758717076a338c6608319040a296c6948d1f0e2e08143d283b515b228fc51e8a01137e0bac2b8857315ce2bcc5a98db30c82190c49e81190b7616d424785c50b0d36ce33d86770ede1ae41578cb104ba113c1c981590bd92d3e31f8e83169d34a656c82050e2e0bac68f80d5040e0ed451e8a01137a0bac2b885730aea2b9c57987c50bce05641c783ed07de0fc41f98aa31bba36cc2a785878b0e2b2268fcd2910ad2d3e31f867b0cee1d8435c8b1b0909112e2b9858881a3000453a8b0f16220bac1da8f4b15fa1e144a5895312aa30d461587d719c63e8452d80d11e462a8c1f78d1e81a3296c1da82eb186a0c640648ce3040e08141de88810e2e161451f8a3d140226f44df837f1db62b9c2ed85f11f0a17942f385a30f4e172c27d852f02b2064c22d8ac900e60a845a78b0b071e3d7c1f880d1201a3414248857b0c72112a5a7ca3f137e18fc5a787611dfd3d7e0ac861306fe0e3c1f8900d10023d7c07086c1014e3894047817a9f430ed41758a75063203246718207140226f41bf813303a6351468180cd06fa0fb41f783f304a22a8c09e81011fe2169c08a836710123e8421e8d049fe33b6c2f88f850b4612042eb4fdd81922e9a7e9c4811efb16f42cd4f638152044a5b2c20516c93c262e0859e93070adc12c496b8be2167a0c2c5cf12d5000617581850782000450489cd1e1229946de896112b621b443f8bd707ea182c1c7838d18361eb40d882bd1642207c7e94351a006226218ecbff10ed00060c283c100020bac78483f50c163df47b18dbd12c2256c4b3887910fe2f5c3eb838f0c22306c3d681b106a20c7404d898320993d8e7be860b159a3d8c30890011fe13df61e082eb1ffa3df21a8c035006e27244f283511faa275218ec2eb12b621fc1c682bd071e2584436831d00fe1fac590885510463f742bb8fbb02c2081c7eb4fff8cee19ec35d84849ffb3304628cc511b793df67be82eb1ffe182c4f08ffca09b28145088fd51441412662883189efb287406d8f7c9e1306141e082eb0b0a182c30b83f520923d8c6de896112b621b443f83191e120e3a824cdbd1ff7259c7d7c7d720353dce5ff8fac863b008c012831c9dbf1bf46704e238d5a1e4a6d0c6fb0dfa1f9a0c2c18500021ee4539418580020bac0c287b913fa28e456b83f5076a3e1c52c860b0c2e18543088ae51f5e41242e38f6915423b7c5968fad11021fca4e2c5cf13892ca608f85c71b41225e2e18b28830b061444b8ceb8c162bc2589cceb077a1f9a44bc7b90001069e3148bae830b00042c285db07ea2c4c0d38a3913fa161417586111836185c57285bf172a04047118a591e462a841a58fad1f5e2cec44088970309388e30b8c1b0f5a28e44fe85db05d60ed481b902b11362264436888119d60c647fd838c96270fd42ed85851626069c3d64b1380020dfc393904d0be2388c3088ff30bca179c2cf859b0a5e113c7a780f301d22c4c0bd8063011e021c7b98e24a09b17c481581590bcd41263089048a0970ecc18c50499faa2b92823ce2d208b3d3c2f340018002410e3ca87baa0831c1433a503d92b21baa7c0c9590ced3c6606e8d58800340f478c8001207a2fa45388ad50bb63e0281fc3090ef940f600085850c16069a81dc6ab0c7a3bfa81ccb070c5a2be281bc3f5206b0ed46a25033860e40c6326877ca05f0c1c5bc4d37876634da7a9c04509a13d3e0c880bd01f1000600082eb06fe182c7a78b0d15de17c42f3815907ea40ac7a9502d8322168a815c2eb076a35141c78fab910222627a9c60b15de18445718ff514ae17047c28c351f593d3e30580010b0a3d4c3c2894b1102182c00082eb1e9e29a42f885e702b20fd46b64f4f8f0a252c30a86170c16) (ReplayFast.packedGroup 6 0xbc01590e8911b1f2c446510b880a26044bc878512922f5c59d86110c2e1eb460d8fa0a2131bec3cb510788821412882c8190699440e2dd85bd097544063c190ff90ae252287ec5c102513dbe1f98f6ea1f710e40c58432a1f3149c6ae50f7a1ea10d40c48d58a1eb06346ac50f38b8a16d2878c14d130d43b61dd8798a1cb36f44a050d98eb6024a86bc3c1180142964a28f858b8238d24d3c00f001a002c4d3893f05ce42944df878512922cec86b899f21b2264c1fd834b21ca43c47c290eca1e342944df800b001a003c86c899307f6269c49f878512922cec17383490452262a872d0e51356435c4cf800f001a002c4d3893f0f0a252417385750c5e215a876d0a5137e002c006800f21b2264c1fd89a7127e1e144a48b3b17ae0b9c4c08979003e341430b87ad18363a0459050d9a1ae267c005800d001e42944df82fd060a24cc4cb83b521b14396005800d001e43b44a0877b005e00b487250ef84260f1418b50d7801e003400590ed1282429486b89bea1db1e5485289a70f75437e2058e810f59429686f894b17fe4292875c27b0dcd4296005800d001e1ed44a08c67214943a62f885a2a1cf0fec1a450e58e2e19ea871cbff0ca61e5a870c73d1f89194e5ef88a30ca6162286fc00f001a002c4d390dd8f0a24fa86dc21117d943661fa800f001a002c4d3893f05ce26044bc801f0f0a252c4a4895517be30d44408bd70fae0c6418b8f69071a0e3c3d68c1b086603540f0828f057a06c47d950d7805e00ac007800d0016168c2f890d58c16235a869c1d321a310d4857c9991135278e3a6874b0125269e4d3898f05fe42bc4f1806900ce1ee41f450cf9e6e433641a8214a15f1e3c85750cb8d3e42e63528749048942be85c89a7131e0bf44c982ff132e0fbc007800d00160b9c3dc89411f5a2ffc85749a7801e003400589a7217d43160ab8153023a075a85bc62f0c622d2a7dcc2111f720c6a821c21108d62e6418d87732085269e007800d0016269c85b86bd127142de86589a72172428c4cf82e700ce00ac01490b713561e3486680db21894336235859111c621cc18d821113153fb601580291fd9432e3c589a7934e21b44b090ae9c7b18bc3188b42934f1dec71e89ab05ce003c006800b11e20f244d349e793ce0c62864c9610f31431e1ba8986a18b261c861c15702a606ec0eb50c18e0e1b9285fc7b9128142f62358211121942ee3d98940a173268c30890b09b4b0f243138da50f4142de3bd802f005a1adc33c50b581ba42ce23684651685429660690a4a1631edc4df50af801e00340058c0d11de0bfc856cc67126542ae3cd90a990ae256a853c14d0f1e053a852c98f05fe23ba851c5bf1c69350e37e83cb0f411c461098d428e1f1c443878072a14308c431a834d213f04343e2509d81ea0cd26fbc3b3067123ae2d88df70d1510b6118810b0932011467e88eb11da302c40d881904b204f4216834ea1371af427c449d89361274591509987be0f84039477990321de284ac2a92129425e22684c0a12b064c1f55093832a0eba848c3ab05420ec215dc2bb03ca099a742cc19075e0b3c742508f87920844843508d8efa02fc1858040a1170f340e7843aa1130d2c83683f90fe1421e40a886d0cba42163ba8316a1070dc45d183650176104c0955081882a0ea25a0c20b168135be3228d6e879f0f3c37e8798a0ff18c417688a2a0fb0dc41b25079807241e283dc5bf0b6541e63f39070a0ef0c645f0858aa0eb06fc09450738c8e192449d50718a9e41be0db8b20a0db0d2c15f834c892315ec24885b0a0d70f244368815063e0c5c06b80cd0eea0bb432e865f0df61bf422f8b429827167c2d081a118253b063bd8ec0a0d311f47be50678026005401e50658e7a1a82831c57b1a094186015802f0b49417e2418dd6a0bb027404b84d51431416e30c8adca0b302ec07c505784d20e3282ac0db174d09a60f0828904d1414e441896f071a1b1c3d6505190ca259a42dc8e110b5413e26d844d090d413622985590971410e5f0858c90672d84419502b806600dc4f6901f8422095a603c721180d40667cb82111451405623384cca00300e401a85b09ffb1f6c0244ff18c66228a7ebc05f11a53e0e17583bf1fad3d7e31e8f8280a3014454681ed1ebe0fd43088a7f181a259c5ff87d7204a40645214fe38d621e4a7efcbff18193f1e7b68b2087870f0c3cd4f8188b635727afd04303db014454587b903d92d5e35686769627074c21c41ed80a22a2c5468a0d13a2263452e8a89162629f40f68781129625444a4895312aa302c45f8b3b17ae1f443eb83f518361eb4308860b0c2e1c9c53f8a811ebe290c7d08a77023e3e042dd8a85091e1ca454387071f8e2a0c2358e4316ae09342684fc78c7e1df43728307061214644994fa185e20d2c7768f858aee02a46614f818e4e2cec4c7811f0b76123c25a8f81150611ac5ab8fc709a2189412884389f0318f4355877d0d420c1c184803e9ebf0fd40e98d4908720ee41db82dd16421f9c6a0c5650c4d07b60288a7b15122a343c28949167607b452183f51a813c9e2e28f209a8318446a08a7e9dff08c476841ed80a22a245458b1314fa1e144aa87d712922f5c4a88b6f129622045ef8a8d141a27444c68a5d07ea182c0e98d4918361eb4308843907720edc30b82dd1f7e2c843e68003000e)))) (q (q (q (ReplayFast.packedGroup 6 0xac01483f71cea41b421c810122590a264c98d251346003c006800b127e1e144a48b3b05d20a244cf898b0c1e12841fb822d069112864c982e91a4a268c3c2894b186a11147b38949167644bc005800f001a01ac477898112f2007c7c6800304520d240b1834c888b0f14787442b878a33fc18b416387da1e144a88b6f12962f7c4d3898112f201a4007800d0016181c2d7900d11ae35740b189af0f6243643ad874f02ee0a041d8416392f2007c0b18637088a34120b1ce690d1d02e64c982e91a4a268c3c2894b186a3d9c2b88949167644bc4aa88e517be26044bc801f069a16c4303900d0c1e207c6ee8163176602e46ae843f164a128205cc0d501710a264c98d251346003c006800b127e1e144a48b3b225e23943d0898705d226044bc85cb1336408c1fb90e50512000c2be810d069a16c4307849922723772144c78512aa1f5c4a888bf129630d44c0897908561f741448b20885716144c08979100210ac3078e53225510ae0e8842b01c20c62895c8010b0a003c006800b2256038418c83c92217442c4a0512b80b20f1c170843aa1cb0c441bc800b001e003403588ef20460fb469289a30f42261c4d3806900ce00ac01490e502020534893c1d703720eac1f5910b8c0e43a446b50e58016003c006902307da264c49f878512922cec174834d046226bc85dc7450f61408e4c9800f001a002c49f878512aa1f5c4a48b3b0f42261c174831100ce00ac014834b02020de40a687e1838e075c0de81b9224d07a61e381d121a101ae4c98d2513461e844c382e9130225e4007800d00160fbc1da806b128a07a42e685cb127e266c3c290d1129625444a4895503a2073461a88bf16761f5c70483191da20d2c21980a9049639d407087ff100a1fc43f08289808e12520f4c00b001e00340358e35128901ae4c983ef1a4a268c3d0898705d200ac014800f001a002c2c2857103d20a244db88f12046250434b806b020244b4674502383d244f4144c31100d2019c1bf83e3076a264c1f78d2513461e844c3802b00521e148688949038e2cec894814e83d3003c006800b20461e144db81e910ee2ffc87241e98f42261c69289a320461e144db85cf1336264c1f782e9001e00340058ed10696043485d8571076a26044bc801f1b7a25844ad8967198a21b442c887f0fae43dc6ae8e0903d20e34233845d05122d0a872c7b321c9408e4c983b5129630d470483ef12922cec76889550fae10cc125898a9a4b1e844c38993001e00340058f85133e456c2e3893f0f0a25543eb8d25132e0fbc8858ce9137e071c8a04d259a4a408c0dc87a1130e456c2e38d25023a0c4401580292289408e3d089871a4a3e144cf915b204610648a989bea0470c444c989a700d2019c1d583eb20461e844c3899305d2003c006800b22b6171c49f878512aa1f5c4a48b3b224e0d2c0e3912aa2b71e844c38d2522b304742da5157934e01a4033800f001a002c1d583eb0f664372893c993134e003c006800b086a33a41d99126a14b17042d04d258f42261c007800d00163494852515582021a5a8a9c99307f61e848aa4d25932634944df83fb0f424554005800d001e454c4a089931a4a26fc1fd806703ae1e844c382e9005600a40a78101069620644aa87b921b945562d3898705d226044bc800f001a002c2e3893f0f0a3e2c4a48bd71676185c3d68c1b1dd9454e4c98d25137e0fec03381d722561a5a8a8cc671281453e3da8940a29b0eac8a5c7b307d5452613d83b0a28f18a442c514586f20532692c7b51a49450e2a78686a283264c174914122560d2a8a0c00f001a002c40c8955227f1edc86e513d8f6626da895c7a1130e0c4401580290202053c0a685c706f1349603381d70f42261c1888069001e0034005894107d644ac69285c719ba24fa692c7a1130e264c174802b0052003c006800b029e04043db8d25127d0d1e174896112ce21b443c87d7062e344c1a350d98eb24362895c993134e01a4007800d00160fb41f788ef075244ac3d8513b99a6226289cc83d047544de16b84269fff09ec20b83b080d70f24007806b005a226c44c886d10b22ffc18b8629165608443778fff135544d61e483fb05d225bc4ba886d10f21f5c18b83492267092c898c3c9086544be17483f9021e0d2a7f3c20d1fcd3d9e1e38f66a24325e400f834503be4482896c1c7029d33a61f78ce8a2570b440498755050144a64c985a705d2269c007800d0016040409881bf0696070c1f79127875623ba892c1bb0261448e3158902a2431244682511d88ca1f127bacd0520e11e86007800d00163dd449f899305d2074c3c2894912a6255459d8c2b0fae1e844a0911d069210e4478824f027e036c4a2911fa1d2235c3058e7ea23b002c006800f0f4225044c9902387f639fe3da89be8f43003c006800b1eea24fc4c9878512aa1f5c4a987d1129630d45ff81d305d20f2473f83171a8a33e41fb83f903a626044bc801f0f42189c2a390229eeb264c7ba83fb2161446e1e480db222d3dd6005800d001e1ee44a083c903a6264c1748f75086a251444d90a310f22d7c4d15119878a41e288bc31910da44564b08c669f73036c7dc48fb967623ea889c2450d51444639787f0998f097466348a991521f6c02480db08dd103620681b50695443e055815ea21b1034083834a9abf1e146af85b0a1d3) (ReplayFast.packedGroup 6 0x128625089bf0016003400789410fc226dc88c8933134e01a4033802f005a38cc35b83eb0dde1c1433c8ca5165626cc314890312c6256c394892317ae378436787ad198e23ba250c7e10941446603589a7005600b41b88336a1b31e64689cbff11311f8668987e1135d3f86113836c9a27003c006800b134e00bc015802d1a2619ec377871712821e0c4a58bff0f322cac1d98339131d344e31f89b3001e003400589a7005600b43c4894b12922ffc5eb8d13131e0ce41d98fe1137e1ca46f091189fc30ecc7f04d138f12252c5ff863f136618a468989a3224243644df512192922f5c4a88b6f129618fc4d98629001e003400588f1130225e400f87290f5a1f6469d83ff0b52153c24d8f1b21cb0bbc45150d9801e003400587b51fc20f244a050c7848e0db27f0c00f001a002c3da879b1281344e4a58bff001e00340058d130e5226fc3da91509a270c444a88b6f001e003400588f10efe01ac4d38689044e344c729c36506da047c1be4d1392aa1f5c4a48bd7129630d403583ed0f5a26fc20a8997076a344c6714993857e264a6cbc1e703be0c5a4c9c2b50865071e31f8fe080d7262c007800b001a071c481806b131e269c015802d06720ecc4c982312241071e0e389ab0fc300bc01682898d5632920e3ce53001e003400587e1127e1e144aa87d7218e10d486c8939038e268c219898112f223c416e81cd05121a8e3078ddc8513003c006800b0fc224fc4c9878512962f7c4a48b3b11ca394c4aa87d7218e10d435184330526436449c90e5038e268c47882dd1b2e267c0e882890ae22544605806b12f2007c3ef88030092037c2c6865908ca095c11487c4851315c47298993130225e400f810b03920d3c2d8854f04523eca0e3c1c7001e003400585c5051143967298993001e003400581c705ea0d2c081810d130e171400e50dd85ea15dc45146a3801e002c00690d91272394c4c987e1127e071c3c289550fae431c21982db129630cc872822711e2092c118865d135e18a431686b312761cf460086a31282137c38387709b2f1f840e3806b131e269c015802d0b96365a86cce53001e003400587e1127e1e144aa87d7218e10cc4a58c3321ba439415a912721b211a4331865b03be092c315823b05c220f44305127801e003400587e1127e431c729878512aa1f5c21982df131543964c9800f001a002c3f0893f0f0a252459d8e5300d6263c76888ef1802439286ece53001e003400587e1127e1e144aa87d7218e10cc1498951117e448486c84690a521354127898aa1b3003c006800b0fc224fc86391211ca61e144aa87d7086a10cc4a888bf21b243744a251219326003c006800b0fc224fc3c289491676252c5ff8e5300d6263c768911991de1e6c872cef3128143760e882b5039a269c015802d00d6263c19b87e1130225e400f8ce10fce1fc442f82e1049e0dec7c2849513454366007800d00161f8449f8e5313261e144aa87d7218e10d44a48b3b12962f7c619898112f2007c23585910b1206243bb85770aea3cec3f4834903be1f12863c06b214f263c4d3802b005a37da830c1d32047189c2a385669e1f11745a14e538016003c006899307de23bc035898f1de61f8449f89410f0a252c5ff8e528fc3071c035898f134e00ac016878f066d071e005800d001e01ac4c78993038e0bc44778ef31282269c015802d0fc226fc1fd833706720ecc3cd896112ce308c3eb8785086a26dc0e990c68fc3002c006800f00d6263c4c981c705e223bc77987e112813bce4d3802b005a39d61ec83388fc31f84035898f1ca7269c015802d1a4b37dc3cd4cff88ca16220e3c06b131e264c4d3802b001e0034005802d038e0fbc477833907660f644a0879b1326071c1fd89bf0fc32584611878509431edc4db41c780d6263c4d3802b001e0034005802d038e21e440c889b12aa1e1425041c7801e003400581c71136308c86e81c700d6263c4d3802b005a0ce41d9800f001a002c85f87a197fa2262250c9b7066e0ce41ba83b31a8a24a21a2cef301bd071e4c9834b020201ac4c789a7005600a4007800d001600b419c83b3086a071c0a7828983a624a20b1c5730b1501ae69289a300d602e630889be80d734943d08987062200ac014800f001a002c03588ef0172058c144841906890a26188800b001e003403588ef0172058c3d08987005600a485384a1051220644aa800b001e003403588ef062206fc8ab44a18622002c007800d00d623bc05c81631a4a1e844c3802b00520d1609890a685130c44005800f001a01ac47780b902c61e844c3802b0052429c05c8d2513460c440348067229644a20b1c9a700d2019c0eb81bd0372453205cc00b001e003403588ef1a4a268c3d089870622269c0348067005600a449f87851292255459d87d705121f841f680b9128a058c893814e82c70a24005800f001a02e44a29061127e34944d1878512922cec188806900ce44a43d283ea8173002c007800d00d624fc4c98d2513461e144a48b3b12aa1f5c14487e1094223944a58c3517be0ba44c08979003e15c47b38163069a16c405c900d1ab203546ae912108ce446418b41639a4a268c005800f001a01ac477893f13261e144a48b3b12aa1f5c14487e1094204341a281628fc3264c3d0898705d2019c0158029069604043f0814e8943264c3d0898705d2)) (q (ReplayFast.packedGroup 6 0x8444c08979003e24342d784651e361a2a4cdc093134612844d5800f001a002c478806700d625144db8371126638d410885c91336442c007800b001a01ac033837312520dc449984a1135626044bc801f13c741ac88a49b78016003c00689450126268c4788067094226ac0358981003e24fc3c0894b12a625546198bff186a1f443eb860711ae43a44a089b702660dbc49982111b1e0f2437d86fd063e0c5c1e882ef1ff126de007800d001623c4033806b067a269c4c08979005600b4494837d03a6189c19c8c0d0a8e0ecc30886131a0610d416e88919122103a4cfc06700d6003c006800b1086302c4a88789136e0dc41b989331252036c8b140b9894226ac007800d001623c4315806700d60dcc1b7893f12661e0486d821112962f1c5cc8c35017122a616f820f04a91b1604989a30ae212844d5800f001a002c478862b0f0225445b7894911ca2ed44a58c3312a626044bc801f0b62390c3438109020a08bc78d8b2108ca20bc452865b0a4a1b1428347bd893211ac7a9409393c626fc8b0806b001e003400588f100ce024c39a87330f7a24cc45489b706e6428c494899f03a6036c8b1881322ba327c49c85c30b6922a625089ab001e003400588f122c2278c4df80930e6a1ccc3de8933042218ac033877f0f02436c1be894b12a23e146198bdf186a302c4cf8bc7216202e68b1852b08ca22a405c914a8f7b019c25089ab00d626044bc800f001a007c005837106de3bcc49f892912821e040e9894b12a62ffc3e886270f2e350c3cd86170a520f345a6409393c626fc8b0806b094226ac007800d001623c4315806701260fb487883590b76123c25586870f7a266c5b789510f1226dc1b88373214624cc4948fb9133d024e4f189bf22c201ac25089ab001e003400588f10c5619fc03389a7130225e400f80930122091c1b68101023e24a47f081d306e23bcc49f89410f0225444a4895312aa2dbc5eb8c2b0fae1a2434387ad027a08bc838824f19ae422c6d040938cfe410c4f189bf22c201ac25089ab001e003400588f10c56019c4d3898112f2007c04982b122ca24a47f081d306e23bcc49f89410f0225444a4895312aa2dbc5eb8c2b0fae1a2434387ad044e41c41b68cd702021bf437d813d0fce093c845516580d6003c08f8f210b76171425d4fe1801a002c007893300d612844d588f10c56269c494837d2146267c06d9163102624548ae8fe10d11458e25089ab042230cc61a8d8f178e0c7c18d8299078e44aa4f1d16100d619fc20a89e2a2c301ac007800d001623c433f8067132e429c8b0898f06e20dbc49f89290f0225543eb916522c626fa8b2d0a71a91458e0e9843507da278e82189e30f6145864cb84a1135626ec61a894b0f1226dc007800b001a0bac31590a72146267c6bb89390b8601ac0338373125222644378b6f22c235244df516180d612844d5862b0b6616d424783591cd21a1a853c3b5214d455e0229156a2bf0ed41758e26a2a70f343cd513981b6058a895c4a11356260400f852b218f119405c8ce0a08701ac4d3800d011a049c8634fed824e0db2755c21120861dd45cc4e7f8e521eb2198c56105b61dc20a2c45f0c5e197a05cc979003e0bbc1768b4a80cf019c4cb800d0016003c7558933076a3fb449f84a113563d2c4c54067a256269c017802b0052003c006800b005a019c1988933028a007473f8939017243c42b584ab09e502e6007800d00163fb449f80b9133e01ac4d3878106ce254c615915ca1e301ac2098411012539fe007800d00163fb449f80b9133e1e244a58c3317be39fa0a2c067001a002c007802d134e00ac19889331fda24fc05c899f0f0a252c6198bdf028a266c73fd0b11315051605c899f001e00340058fed127e1e144a488e50ae244ac03589a7028a123c2d88e7f020226bc1b38369048612b42098092828b169c035802f005600a427984f50ad617540a2814d0236184404989bf0e9a10443d84e7f894226ac03589a70b62390c648c1011921019e1d991531cfe0034005800f1de624cc05c899f001e00340058fed127e1e144aa87d712a630ac033915d2271019e03589a700ce00ac014836707da104c6a281d721e14576035800f001a002c080811f198e24a28a9c9a7005600b40348067066e0faa895c9a7005600b48a9912aa2b70ff483c5153801e00340058fed127e1e244a88c0b129630d45ef8c330172267c8a9898aa2af124c2685153894226ac4c08979001e003400f800b042242c449c86b31206363c5e3846d08ca452c17782ed16961f14454831f078a0f1c3f448a9894226ac232846d042226044bc801f01b622a47d4829304b5452e25089ab042226044bc801f0636111406d8fa8a16312844d582111f293fb6858800f001a002c85f800d0016003c75589330172267c6338961198a184400e8fed1252447e88d8777199d02e688f90a31346452c05c514d82020fb41b3514b8f6e447a8a0c3ff1699447e007800b001a447c49f513d8792434a88fc00b001e00347558781227a447c4a0513d92962ffc006800b001e42b20a2c06b134e019c0a281d7037a0d9a7f6c06b0b8e3fb289cc61113453aae4d38eaaa25b15c42d8512b866e263a894c7550f61449e1b185baa2431d843d847e199b22caa250c02f005a1f844db84a10e2e38ca88cc2d3048d331e0e980db0271) (ReplayFast.packedGroup 6 0x29404f8065143e467c36e8a1b0b861af46b246dda3561b72693cd271445345e39f8d5a8dbb18a405280a31a2e1b743b886ef0e0e362c51d46dd968e1cfc36e91ac9a2f18a45198d171b16344267dc651168e021403286450c8e1ac467d851d235b332c51f4d659aca115427951ab8f1646828d4cdc70cbd469e1d9831ea34b17248c985a28ebb1d743b851a39a2610d28d0cb470f6e467451f519f88a2122a8cec083010202140328611144616cc2da860b19961154513851d0bce193406088d4a33716cc511519982f217aa8cbc73f1465362e2358d8aa32b1f3c064813ea3271144243519188a23cea8c7c0c30ef946362d380a1013e020c04080850ae2330c064814f0262181c06085e7144d1f8637787e0a3170bcc11490e685f71f2417d518989721a7a8c3c45b0ce946160ab8155017604c23fdc45b0ff61e5a8c1c6ef0ee1460615f87aca2ff1794513517d81ea167a8bdc65f0eea0c6a84bc4f7212e13e28bcc4530dc945de22d8d70a2eb0bfc17e83bb151d32e61088cb9137545ce1ec917185fe0ea22d6c7770b5945be5478ab710ea2ac28b6c36922320d9a8b5c19f1962006407d51699f560e328b3c27d0dd5457619b8333033a45728b2c2ff0666458e1ea83d700e545861808643066e0ccc33b8679033a14f48aec2ad00e5452e3e68936a2570c2c1868942a247105c3ab87b08cab0dd402641e3852e0c5402f8ce1114624b432a81e30dfe18e45a5510b8c8619ea878c5bf0b3543a629f81a100e53cce2bf8f32a1ab12bc5dd8fc50d4e32b408c8649007d421640a886d210a197a5f7c6fb17dd431e5098013002200544a150b18c82190c4a143918c5a1bd413086d10722219449250a786020c0c4d950a38f5a306c0d682b91641426655a8e391541198e01380250cc542364c28a050fd9422e350869f09520904020506fa1ba0bcc3e2506780be24b437f504381de03dc0be4fe1940e004c00a801112513ef617483489f372b7c77f8aa89f0b13ac658400b801642627b2c00b20cd301e0058c068e1f002c3874c138016304a779c00b21193b1e0058f9a9d8b002c7b24ec380163b1a75ec00b1d8939560058e548113002c0444eab80163b0a043c00b010d00f6005803c8117002c045403f801600fa745c00b1d790106005804093bf002c4ef4e478016391a631c00b18c539060058e8a9c6b002c7204c31801630c25a9c00b16a52e460058b9080e7002c039471380161c4a6fbc0db03a600b409f8fbd0fba012a64ac7270d9931460d08195075926be0058df711ee01047798eab18a2172449f89af0dde00ec3c0894b1866325471a84f298a331443dc893e98a3002c62889af1bee3cec2d1803f00821dec77986a5120623dc3778781129630cc7c280f71266363c4784f85801626bc46a8c309e7714f42434ef38ece26ba755c00b135e31442cd853d1bee121c020803b1c6a1d9c27b4e358ed226ba6fbc717135d372631691009b43172c07c4c9580161dec01f804108b613ac32d86a5224531463d189ae97c7172c0a749b3801626ca5a0c52f0a3526ce2df8ebc935f002c04389af0f4e1ed44d985e716fa26fe0c9817a9367435449e49af8be2235c3da860b127926ae14f827e934f0ba45fa49a38a8e41ba4cfc6450e9e1aa24cbc2230671263e32286a8931711b42328b40930f17c43d38dc90b45260631584a100d61ef44c0406b972e255c03549819e362c8412a82930fcd1ef61178f930d111286107806b84122d0a033c00b007e00f417382e905d6250c6ff88ee805b082c176831a8053042c09c401f992a1632007c0db133500366288b9c801712844d5806b001e00340058067003e261c1b9836f127e24cc47882110f12252c0168029136618b486d86f10dea25043de894521d23e1476d47bd986612844d5865f0f7a3cec06e912b114525e6322875321d500a601489af0c8a269c3be402d8016003c00684a1135601ac033801f130e0dbc49988f104220dcc49f8789129630d467188ef005226bc015c4152175007e0e9806700d6007c4c7802b1de6265c853800f001a002c1b8893f0f1225543eb843507ea26fc3da802b803e263c4d3802b005a37dc007800d00162504007800d0016019c035801f131e0dc466d893e89bf0fb46a24069837e04aa00fc00b001e003400f8945026601a44a090e911ae137c85186071345137e099831106fa019a034c311005226bc033806909be258459544df80ce00a44d7831100d212844d5800f001a002c84788f080d312844d5800f001a002c37786f11276191439e806b00d2003c1be90a30d6235bc350824305ca1dc472684df1c69007e06d84a11356003c006800b003e0f1405c8c35113223c4362c2df1a05007e06d84a11356260400f898b042225e446f88e316c221cc18d831f0eea0f1c36284a10cbe26aa4cdc46b17c63aaa4bcc067062204cc1be800f0016003488f90be8f7b12844d58981003e2f7c61a831b063e1ddc1e3858d0d8b11b486340b9878a084c18f4093824e16d2017c4bb0b7500a6007800b001a12844d588f10126268c4cd8979127e1e044a888bf133e252c61980b912521ef449c85850baa00bc01486070d8a123c4dbc4f10eda13d24bcc0931346003c005800d00d6019c1b9892913360dc449980db03a623c48b18813027204140848571094226ac3158915176a))) (q (q (ReplayFast.packedGroup 6 0x12e1a286290dba28dc5158bed0dde137c50f8bcf08ca130c702878112aa1f5c4a98c2b12a22dbc6c185a7138602544bf91030d0e123c2a7849f0b6622dc5d985c50fc6281c8bb8ddd046608bc004804b019e074c09b517783c628ec3f287a7076606dc7b6510383c628ec3f28e711f8346743ea4e7183c628ec3f286ef0f4e0ecc2e28a070f6a28fc3d58d449c0b0d1451586dd146e1e044a88b6f12962f7c6c1867f0c5202940518085020206d42da85bb091e115425d84e10d0e1a2c2e287270aa60b045038e0523062fb2702c4df143e1b7451b83451456270c04a897f03be3f0450544c188aa13026e3c36906ce07f488c4987852610ca26fc6dd146e0d1451581e314761f9431480830102021426f845b08a238142cf89870c9a235407790170f06252c61991a8930f28cc4c38a231ce20d1436e8a3700ca137c8c98e05014a027c27b84af145e123c73081e3147618a46e34e71930e288c1a28e0500ca137c8c98e1f89b616ca702c065068a137c8c985bd1b07288c4c3cd5b03c61f0e3da8a3a89bf0204041808509be289c0f18a3b068a1f942d18a2b0b361f0c326864b11aa02ec88186071445137e0f18a3b068a1f942d18a2b0b361f0c326864b11aa03a450386dd146e0214041808101de405c3c089550fae252c61a80bd0ef617ac36c86e3130e1e9c17583b3142e137c1d84d258be2360a1a2c1e3147618f431f8d25068937b67308686868b02940518083010a0d12692c6dd146e18f4517863f1466078c51d86290f0225445b786b9143634941b084991b8f1f643ea4d2580ca021431f86410a3a078c51d875d8f6a46b21a2c7b50e2e1d720f1c6dd146e078c1b086110f0228fc4a58bff068934560bc83ae868b078c3ca8e0483c71b7451b8bcd03c6345450f859b1a4a28ac228845b068a18a40418081010a197c32d86f11466193446a80ef1b8e405a692c59b08a21b7451b80850c7a3fac25d85b30f02288c4a88b6f234134561a280c90dba28dc0418081010a019468a863f0c8214742f28a2717e32fc40b14d15868a032436e8a3719861b7451b83450b0a28ac4cc89610106020404285730f2e289c37885e7146634947384b818de219721a2c345140e078c2cf8a1f0dba28dc0418081010a01945c08a230ae21e14661894b01b62f7c5ff8a0f0b1237b48bb8e1f0c7e345428e917e9c3f078c50f917708b6029404f8a2b08d6349450d8e1f0c9d45de22d80a5013e190422a8a2b09e211ac50d4b818dba28dc5f581e30b6611542da8345140e167c50f8083010202145ef8bff1bda235406085e7144e15cc68a8797199e28ac3788a0f1a4a28ca1a2c0a103c6167c50f86dd146e027c0a78101068a2e04517878512962ffc8bb8a230b66115446a8ded8c8619346f68a2aa2ef1b7451b878512962f7c2b88d5f22ee35721a2c1e30dba28dc08c8117231a288a0f1c6dd146e020c040808500ca078c31f86410c86147446a85e5144e469451191ab140e0d1450f80e90b4639848d043458af2190432188d5014e18fc51986dd146e18f4517809512fe1e14661894b17be2ffc7f88d5d0f361e5c29590f506261be41a251ab8102020c042806503c618fc320851d0bca289c8d28a230af21b7451b863d145e190c46a8063050228cc3ca877b00c21e1468a894b12a2287c7f88b6f2342168c05e80ef202e0bac50b83eb075d468631e8a2f0c52120450d84990d0e1c9c8d051a58102020c042806503c618fc320851d0bca289c36e8a370c7a190c46a806305021dec7d48a070f0a34544a58a1f17fe16f425d85bb0f3602ec06083b30b460ebc3368a17067236f480b4d158ae61b7451b863d145e1dec31480a501461e14661894b12a2032406d8bdf17fe2dbc50785890f361e5c29583b305321bbc19c86690ee2282c3938e830d0e10fc68a41e38dba28dc0418081010a28ac8d286450c9a192c51788d50f02029c4a58bdf17fe30d48d59017235e287c88481e314463ea450380db02c6289c5b18a1705d60f0418c4fa98b8a046401741e38dba28dc3c0894b17be356406d86dd146e1e044a58bdf17fe0f3c6ac80dd0ae2254460589c3012a25fc0f1846b08ca262c7d48a0a83c703746198629138602544bf865b03c6197a8d7c085010602048d59017234a19348d786dd146e28ac3228a2f0f02252c5ff83cf12a22dbc61a864b11aa029c31485a3019202f405d802d0bce289c8818a230af2228c1758a17221246c2881c64b0c8a440a8d8cbff0ef618a42bc88a305d2284c8d8868b044e18641b68415147d46c64e1809512fe126c5a583d119c146be51586dd146e1e044a58c330c52116c8d451aba34a3496325864d11aa1b7451b878112962f7c8d58bff0ef6018c1118d24a357020c0408085019202f407785e7143e058c51351a594561b7451b8629146610c43788beca343029405180652326199c33587709faf1bbc66b4d178de2335a67dcfd70acd332e46785668dbb37c403280850dba28ac31f86410a3a2d1c66546dda3422d1c3bd86290106020404280650ca233ec51786dd0b7e17248d28a231436032475b84990c9a192c46a80ef0176405c8d58d170f22282c8b682111736284a8d5c0850106020436e8065168e468432891a51d6e193432588d5017a16fc51186d90bd635963038a269a2f02940518d170ee11b7667d86512342) (ReplayFast.packedGroup 6 0x47460e982ff05fa285c50983bb07de468c3cc4e058e4a28fc73e873f0096020c031808500ca1bbc37386e523a2283c702851b00363a8c17f827e9c0b012c70251d18e4a28fc8cd8a3b0f6e28dc3c089550fae252c5ff86fb0dfa074c04a897f04220f241e891d0a3a710d421d82b705c1474621a843b0fce0adc75bc85f05c139f68cd8a3b146639f43788b47236d39f68cd8a3b14661bc43288e7d0f8628bc315865b08b63ada8cdc7250fa939f63928a3f0f6a1c9451f8a3b0f6e287c3e181330e4a28fc025809512fe021451b87811296254c5ef8bff0fa234bc519873f19ae1bbc37e86fb0dca454c3f388cf20c2130c23591ad0bb235748cd4de5802e3792691c4a71a451f0e8eb8a1b0d661f0a6f2c1f11c69263e17e8b5892bb39f42c447c392ba1f0c8eb8a1b0e4a28fc09986510e8a263a4aed1d712ba286a6c4c78f1c6931163db8a36931f012c052809f00ca1a7c62284a90baa122c27c495d9b12349a3e1d1d7143625740418081010a37c451b898f14661f0c8e982411416379480b8bcd042218b43928a3f014a028c32e86ef0e8a1acc3b84de58ca2012c6f284731d6d1f0e6f88a3723ae286c3e1804b142647448efc78512922cec71b834ca3bb0ba41a6498f8e4a28fc3a791d714362574099808300c2477400c801b08e612a475185a3131e03e417e8244a3bb37c451b91d714361f0c5ac82e71786284c8e88b37069937c63928df09d6f166c75b85a2a3af282c3928a3f0f6e28dc3c489511816252c5ff87b514761f0c02282570422283c6068d2f142e28cc8eac2ff16b11f0e3e18a1323aa286c113804b23ae1aa4350848f0d62282c51b8229045a01143c3895112a622fc61584d309a2158c22f8ce5138602544bf810702062c8a8edd1af0bcd476631881df0cb9475e3928745147d1f0e3928a3f0e8a1f0c51b822700961ac435047c3a3aa286c50580450e4a28fc11381d30f12252c4a98955186a30ac3eb813d0202475c1b683ed082a10d450b83bb0f85475e0418081010a0bf418290171376285a8eac725147e012c1138bd0a3a7012c3928a3f17a31d145e851d18202042c5dd8a22a39f1cd48e6c7ad057e45c2601cc030f01472e1028beca393006407c51c78b9a3f8a73dce7b0f2d47162368de8a3870a4c14c843aa38314a431351bf85220b828dec7c50c2e37728ddc36f066546e606491b3902604fa6d1cda3010602040308085060a0c2417e8a17202e03e41fa8f871c5a287a8b8c62b0d1141f663390169c330bf483e4d838de218b469a865d076608141994d3783e2088a392c7250f52469418282fd00a2285a3f2c3fb0c5608c445a86888e4b1c943f280830102012c042860b144e34dc3168d83146534de39287b9146e284c50587250fca020c04080851c32405c10890db1a6e269a70cc081010602146d6c60b122f386451347259426282c1fd87a9014a028c0418081010a28ec3928dad0de228cc48b87710f761e2c5a386b10d7a182c3088a27144617948d685b29b5b1c9451d8a0b14260fec04187a90102109c6d68a0f236628cc31691b90f5a25b45ff891f0f321b3c1d983bb04ba45c450b51b98f52029405187270e521dc451786b10f7546ce0408083010a284c51d860b144e282c6d68a0f0e4a0fec02589171c0a1b92392ca3b0ca2018c03286ef0e4a46cc8dbccd7146d46d616e87f0a367284c50586ef1b5a46cc5074dad84220ba41e48dad165546ce0408083010a182c8d98a26922f1c9c39e87ad145e25bc3158231122d46ce8d88b470db946c60258d22a35f020403091af002e09f40bd51af8106018c46a817904fd46b622984baa357032418c80f5141d46a664f82e0a34b012c3be4e59893239628d0c1b3169946762b88de8a31b119c2c451838142027c030815702aa02ec07e517f86e61e4a6d3c3ed1b4d35c64a488e512962f7c050809f1ae235642d880c90202053a6d3c433082a369a8bbc9c3012a0ff41ff8b20a207087419c4fc187fa1cd43d64fa992de25b46628bff0ff616220f1c51903c539c602f88f89c33012c2f3877d05fe3862702c5191a45360e2f385e50a321df40628e1906162352459c3cb08651f8e17f83388ebb0fec5af46dd8a32179226fc0db140d078e0ee88d480970194042804b145e1914323851d03c628ec3f2875c868b0bc43df4137866e02ec71a404b9b060d1451586dd146e19fc26f8a1f0c5202143c0894b1866012c50d8b99086204dc2d9443188aa12ea09bcd830cfe137c1a28a2b0dba021421885d90c9a192c7d488d480970d1451586dd146e137c50f8781129630cc314804b026e196c23288b30fc6082450548b383c628ec3f28fc08fc725445b784c30fc6154c4aa87d71b06169c1a28a2b03c628ec3f2862913860254041808112fe0214218864d0c9623540538d050f8a22cc24f868b058237743069177144e1b642f247e39b06169c1a28a2b0c52270c4bf86870d12123c2a7849f03be16cc45984311a0a193432580a711a904de025834514561b7451b84df143e1e044aa87d712a22dbc4a58bdf1b0618a44e1809512fe1bbc14b81370d0e1a24247854f03be16ec2d985c50862281c326864b22ee23540928a13046e3efa09bc6dd146e1e044aa87d72206360a025c34514561b7451b878112aa1f5c4a88b6f1b0618a45f6804b0d161a242478e710b65)) (q (ReplayFast.packedGroup 6 0x1dc439380a108b6162403287731afe28ba05fc361146e282c04a896f0f9e371450381d3008a479a04ac361146e03f43db8a3f014602940f18a2b0d6e1dc4393804b1bc21eb450b83fb017d01960f68a3b00c2078c5158c6114661be437b8361146e03f43db8a3f17fe319c50780a3014a1adc3b88727012a25fc3cd8c0d07660f3450b87e705fe1f5450381d300ca20445eb87ad0c2a45da3eac361146e07b451d8bff18ce283c6068a1705fe1e6c1d98bdf0142116c6e28375143e34ac19a4065812a25fc0f68a3b00c2078c5158c6114661be437b87cb100a0d8451b8a0f141603f402586b70cee087405084c301060194022813f027a0324054833501c60dc42c282451d2612121b0c1ed14761e044a58bff12922cec07e81e31456012c05280a301060204042877d05ce0d843b886ab141628bc3ea8a1304620d241f78d71142d1f560f68a3b0096020c04080851c1a22f480b9011142d0d863ea8a231aa6012c26180a10f02252c3be82e706c203f40f18a2b0106020404287451b6a1cfc63a8e2511461d8433b85bb0bca07d40618a2711aa15cc23d8a1e9aa707b46d547d583da1dfc3dd80fd03c628ac05280a30f0225445b78d530ee21aac51784991b4e1f5470d868a9b4f07b451d878112a22dbc4aa87d703c628ac05180fd014a354c3b88a0b0d5628bc45f80a108b612642688231049e284c6d387b09c37078c51580a301fa02943b886ab145e02840258083010202143198a330c0e2c6c37391db144d1f5670d81ed8faa1ee451b80fd0142012c0418081010a1e044a48bd703da38843d383d9142e37843058727144e17942f38e25089e46bc37341ed83c628ac3dc8a370f02252459d87a90f2a012c0418081010a405c77d86ab141607b45178a17117a284c83ec3fb04623ef277dc1e314561ee451b8781129630d407e804b0cee08146718a170c22012c1b088bd0f4e284c1d989a69be30c2c3be4d7185fe41f2693c3c31df5334637b8b4c814302840f18a2b009603f433a4bc38b8e270e1ba8792922f011412d40a183c628ac05086b7146d0c9e0418081010a181c48b40a183c628ac35580a1144628bc24c81e31456012c07e8a0b064e284c308867b040a1e2411889c312fe25444a48c0b16de2cec345868d0eea18cc31b85531f261ce48508930864f03f40f18a2b0096466c5e140a181fa078c51586b7146e1aac5178a0b0096020c6688a0f0cf608741238d271ad6284c118804b014204048ef40a183c628ac02580fd0cf6028404f877d064e0c840a64d6b85fa047c1b783689a4f078c515804b01fa19ec1028a37140e01145db823123c9334607e831103c628ac0258bc38cf635ac8d24b65802e03e22e8cb650b4503f60f18a2b0dde1c5c07e434785fa38d409b801722d903f60308a3a817f22f45094063810a020c040901712962f7c0308a3b19a2281c4a58bdf1aba116c2b885a70b0a1dfc0f18a2b00961c5c33a86ab0d7228bc2e88d7080c346948db82e71a4e287c0418081010a018400b8019017e0c340618303142e405c1e0879f12c221b40318cc1140d018e0f18a2b0096028404f8063029a053c3c885cf04422e3a030c1e314561adc03091d1140e0dd43c987b70b8e28fc3088a2280c301845038d27143e02140418081202e0b9c88d4061810a020c040901716562584662886d1a4e018407e8d6b010a020c040901714160b9c50f80650f2a18140f18a2b0096028404f8bc31be20f2459583170632081c06a8347029e171c3c88a231f0219e21a3ca1313860254040897f02020524098834707ee0fe41f78a170616235421e8d051642020c04080850c1216cc51384530bc937c603080fd0142027c0408df0978704cc04280830102405c0f18a2b138602544bf833d17860dcc1828f7f087a061450b85711ab2286c1e08fd101ba46347f44df1a30637c40a651ef87821e628f6c3fb1f7947ae14a829104a947a65ff90ec9a4f349c8db51ab83f609126b3c1fb0ef9349e6b385bf1a4d36b6882891a9acf46ac3db8a3f168e020c04080851ace36b450751e7968e04fc09e80c9021638b45114d67940e074c0f18a2b1ace286c5058045168e2cac4b087cf027e03242cf51ab968e078c5158083010202146e285cd202e1adc59583c912c221b43c983731426167c17491aa9b1718ac6c54df18b8e04c20f1cdf103c54796509919b8096383273ec1f304451c961ec87a683c71c9451f87b503c5223644683d283c7466c0f18a3a8f87172c2cf41e3a36e1bf437d86f11466012c73e8ea5146e1e244a581e317fe1d843b386e70ca2018c3cd8c0d0766285c13e82ff132d078e5ff8bdf0f86281c4e18095010602044bf8085019203d40738a1f22a6162c0b18ce11e6e078c51351e381920cea8f0c0f50b45466e51d80830102021480b8dcb8792372a8cbc27d0dcd39f68db8725147e029405186ef0de2465c3b84e0581ea0ce2622c3c9211e43224aecbdf186625723e1c7c316c225443928a3f0f0231123e1c7c3145e18ac3928a3f0096020c031919b147638143db8a370f022fb44a586ef0de22ffc519873f0dce39f450791e11d5209fa8f0c725147e466c3db8a370f02252c5ff804b1cfa36e45074e7d98ce28ea702c725147e466c51d8e7d03a61cfc025808301020214702877d23a2405c1e48b2b12ce1f5c8ebce130869) (q (ReplayFast.packedGroup 6 0x39024a7c04b129d30c60258c3096a7012c5a94b9180962e42026c04b0099013e025804e9707012c5c14073809601ca389c04b0e2548e62b89100a46f15d42bb8b24967f08c459f523584262e5c14c8316a4671acc3a39231895a1a9a917c04b00ca004400a801300821a9a916c74517a21a7c2568080a4571c1c3745229809617cc2f78072a44f03d4912c19b0b3d484e1b780f524252e063168b80a4471904321893ea4430aac19c500780960054803521f819a0c6290ec6f11b15486e29e853f0b4548664898b3b1a661dd41a652178c8618f4124521587f60d2a8b1c04b22c5484e84e833724230aa4907c1a107d1483615682ab0675482e8128d1321d94826323864911e1481e3bd8b790c8223c2902c04b0e261b9a901c5b30b7617140945201809601cc5a9850d0bc9402e0258015201547fe2ad91fd8bda16ec2f291fb832a34928fcc5b523ef02ec09451f5882e0ea416887b0a3e7125c2b184d2a3e308c431582110cbe241c4888b3b109621cc1a4825508520c5a8f3c77b0d4a32b416a8244a3cb35ec8b851df8bde17aa8edc6eb0dca0b4413f51d18096004c008801511dd46c637291b10dd146de1f78b72a36319348d7c2cf04fd46b60cf83349fd7012c2408feb0cea19e44f7853f055601ca8d2c55908a6146a8cdc01b0a2a0a028c8c12506d9461e186830b1265460e00c812aa2ef1d6c3d84d25837e34928b3c6ab0d41133623584cca21f06343f350838fce185c59050818382179a83ac171075d41ce25585b2a0e31ca4543506f81d204640a8505f9dea037a41dc83b10693ed620e841b202d3ec6118823504293dfe22e8a2e9e5b17840d8910e9e37048c0434efb92c233146ae4ec58386031a75ac05114f1057e14e82e4816f02dc0af4eb384ba1b3a749c5c3121538866f08c8d21d9386e5eb8de09c2b11ac6434e0984861a826e5c7290fc937163168eb29b6b0bc46b84dab94f20bc453b4da78a6214726d1c5711ae342a43cb4d5b955a084453049f793ee297a6a9c1c3083d352e2f685e5032a05ea695c06d0c093496060817a9a4729dc5218a791a230fbc80d4c9198ce2a0a637c04b00223d92630c62b0cb52d162ba820b1689316e3098a1e987f0f9c2f685e5032a14ec3024c1d833a0faa5f0c3b103f2091a5dcc04b002600540088940969f13d427b853509152d1e7c38a58947f446c5204a3b85aa019251bd11b14990196025806480030c440004a178d5a285a519c6c11d691c4637a871093d70c244f546018096064403945fd8bfa01bc3004a2f8eea41ba250c0250941262e012898a893b00e424e4a2b86220142511c705169d00063d48000943f00dc78d4a1b860a420a50bcf5f1f69284e4d68f2c941f1c6482f47d98c661f624d1c09d1345282e01c9070847f192411f4a078c9a459a4d5c305210125fe1668fb0921715648d6466b8cd6464246ac1f313551746060907489bf191483941e389ea155c27c40a58096004c00880151205028e60e809e80d30304034409f8096004400a801313bd021607480c68103012c61f406580263b12031cb1100c31844572404b80ca286c0f18a2b0d72018c0258081146e2d1c46a8a0700c228fc0428a231b461df2030c081146e01846a5408580c228ec0408a370f66356a041cb7d18f9020604f8063010a020c04080a3202e012c3c2894b186a338c485409f8096078c51582050cf2019450d806308ea3852031c065143625fc51b809f0f0a252c5ef84df143e02942e28a231f02028c4bf8a37013e1e140328a1b09be287c05285c51446078c515804b0cea1bbc03144df810a020c04080a3202e284c4bf8a370f0a252c61a82e900c228ec0328a1b03c628ac02584811a4a174433c40a5814625fc50380850106020480b8a13146e1e144a58c3505d2078c515804b01b63604102867908b631ba04fc97f03c628ac0328a1b1772029404f84f908b6021404180810146405c51b8a1f0f0a252c1bc8c6f2306137a4bfc0611a210c9e40d88e280c3021404180810146405c0f18a2b009601841e486ef0cee08141938a1306c3316c6ce432780c21bbc1938a1f0096078c5158677040a0d8450380850106020405190171b9623560328a1b03c628ac3eac37303090d8604280830102028c80b83c901b60c7c5f0911e864f019450d81e31456012c62941ed986a382207ec4051da1028e0f18a2b00ca286c35c80a31446019450d804b014a027c07e8d2309e5028e0518a3b03da078c515804b01fa19d43d1832681fb078c515806501fa286a0f6c1e31456019435c8a1a814707b451b81e31456019450d878512962f7c35c80610dde019450d81e31456012c33a80a30902287a0f6cb4703da0c9c51141ed83c628ac0328a1b0d76029404f85c309f203f623a91b08147078c515804b00c21bbc04ad1871ab901960f18a2b009603f40f68a3b06c228dc35b86770f6e081451f806514260254507837105fa282c05181d3008a02fc44d9025121502fe3e78845027a324412b40a386c228dc03287b7147e18447bf4095812a07b451d83c906c228dc07e804b03c628ac35b8677040a25bc4368e37062d01961b08a3701fa012c0f18a2b0d6e19dc10281ed1476020c0408085012a25bc4368065202e02861e48d9c80cb02fc50f8361146e282c07e809512de35e4662896d014602940f18a2b0d6e) (ReplayFast.packedGroup 6 0x2c0473f84991af61f62423c847130935b61758d6ca6c32b6455b8b0b15ce2c145468b0f05d64d7e3199238a6bb053c1ac8156a6b7014455b53598122107a9abd3570cce27ec3be85e70bca03149a95357a68e27ec9aac5e702f217949a9ce25089e022a9a8c2fd066d4d3e6ad8a78a0e341c4542534d824a12c4020534b889a12e29a4cb090e522c0a9a3d2f90bce070499b85e50a5e113c9888486a68b1dbc9a1c22507ca0aba9a0c225055d4bce57e8b0b0c5a4bca99fc03d22d94cf61d1877ca67711443be533980a22a9a99bc0bd26254cd657e8ad915922c445828ebb1b153ae675c8b10a6672ad4998ca8b137629ca997c4e70a6a1232994cbcf26414c96037807107d127ee4fd908100264c944fd9328a65b0f24541532b86164b82994ce250bc94c9e4b190eca64b193498e5323882e1064009532194d62bd457b8a991cfe35ec43a531f94822cfc522531d85ae0b3c373531b94ea2c145878b3f15454c660e085e8a62f107420d8012a62b023c0488424a62706440bd530d80a22ad269ecbd71cfd317e5738b051a7a2b224fdc9fb18be024404780170bca179c284817b03224c34988c4eb0b3d4c3e1758c42a61b006c2438643261a1df26b3cd670d514c36183841e93f7006c4fd85e50a121ae4242401f803e1e02985c6330d114c265578a85206a294a983cad30c662b42982caa90ae22a9a981c4eb1c3d4bfe3c08b0693f7317c047801b002e122c1f3806f13f5317e1858b790036317c35e84870a5e179297dcac914ea2c2c5888afd15ce2c145518a5b093228cc118810b2432241a6cad2e91b294bc657b8add15ea2afc92fc4990fb1365632f8a33150e08445374c5fa5f6179c1cd87a71b2a05c41d2801b07da116c2f285090a2e121c03986b324be081410c92e925e2317c97492fe98bf2c1c57c8b01161a39fc62f8a32a6032c3c588878116ee3ae297fc783129625246198bd70cbe4bf68c287ac9fef3fdc583518595ee1ca457a4d958bce05c4047801b0bca14242ac848709d613b42d9841500e6075c2cf8d95230a3d3c10c9164a5f74b9497cc3e70bc94bde39287baa5e74bcc54652f1a5e22c4297acbcf15f94bce5878a7515fa08445e752f1961e29d457e8ebb21b62a32977cafb160629cc5508a8b23e30ba48f852ed8c222b72975c61115bd4ba67148af70c662bd2973cae71aba2b62972c6431be14b8e3088ae2a5c319243be52df8c5a2f3a96ec2e9167d4b6e43b894b0f022a7c52b8dfb15c54b6667e80dea5af14fc37252d580e6144475552d385fe1b9c3848e4120eb458c83a52d1838606fc1d852cf85a6109a966c1bf018204c2965ce6122e1100e35c8c52880310042018b208397072c0da813ca59308bc963c72d0d114a2e009928aa58b11ac6198bdf1a424b0e5cc8b459fa216445a285889ceb0bfc73a52c1a2220ce27eecfdd0b454afe3a0874318dd4af66ae85890ae62b6a95dc2f910ad4ae63a787b0a56f1df4180830300814ad63bd8336a56717048be48938b6616d425b811d18dd103e449840ea56303d485252af823216ea956d2990d3d435635990d4a53f19243238942a4f711ac66a524b8c7a492a934c11706f926be1848307135d46469348017250e464420d841d24f9464694383090f621a748c85269a4f61ec49348e4f253216ea93dc41b083a1ebc93d927d255a022c323929f06c61aa2956cf6524ed4aae1e091ef255341441c752a7860e021a952c177014941ce2de9072a547218c8e940f98b4227bc07c400d840a0032950c5a30286166a94fc015096216ea94ec41d02420db2918c75924614a6e3da8ae4a53312d40205269824e49a2937d26f251e00f27f6c41d1fd94a5e1e48434a52b12dc7258411082649da949ca3b0d494a4632486a90e8e1d24009528f896a1aa2946cbbb024a49ba945c011002a24f2944cd0105be096a7e5c1cf1f954a1e09285baa50b0d6419a52838e8e1d24637483990721fa2940c51923b549fe75983a8a4fb12d425b8011008149ee120864900261d6474c5279802a0044009801ca4ef48bc04f86910b7549d61218ec70b7549ce05481148f430eec3d0901aa4e31d343a58f64a4df1924323803ca4db38d407d806d044504ee0228789185a04ea935c045176d49a63ac875b18dd499e0d085a2a4cb10543d8511186060c0449e50f98e62444280ad0f92029498e2b88d5ea4c303c419a525f80e649763b78767055d496e11382311ad62a6292cce2d21e2067429e80729077179c2f281710a2201ca11dc3c9132610cc18b842b049608ec41d8216a4af30e418b525586e60132744c3db1d113c0e3508f030d49386e70d895a84f309e400952538f06252c61a8ce2a4a31aa435086af0971493e3da8050a49b0ebc0e0817ca4971abc05152498f4e491e1ee924587b601ca921c4fd169949061208426a47f0ccc6ca8338970b18b469a86f1170932ee3d68c1b1975261e14c8986a47b05f403981c107b609c41d44bd997b2378291dc3a5235d43a607487c28097012c8744655809619528aec04b22b945960259164a2c3012c8b0400b8096002a7b2c04b1ec9301e0258c068e1f012c3874c138096304a763c04b1d8d3b0e0258ec29d7b012c75e4e5580963952755c04b1d55004e02580128023012c008401580960052723c04b1c8d318e0258c629c97012c7254e418096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ca49e8c2750dd54ca69e6835313f62d4c29d848d0d664cbc2768451089a113c22d939707b64f2c9b983ed059e0b2420882af040a4ca457c8b0f160e29c45808dcb153d4ca6974932925e94f3e2af8014a79b0d4c276844f089a4cbc3dd93cb882e106400a874b0abd4f263088ae0a78f4e5c21353c58efa4f0e186830b1d153dee7bd8adca7832bfc53792dd15394efe73f86f70e62284a9decaa3151a0ba498d53999cfe4baa276c9fb09da4e8c9cc53a78616089274dcc6f257e145c37444ed86a610544fd8e1f273210642768667090227fc2f981d70b3214ec338913f06f2055c74d85f107da4e9c96dca89161a334c96d53a786a610541f6878312922cec9d393bb95ca2a2c5508dfb14b14e9e1a9878312962ffc333877d18ce461a74dc77d196a16d2276c9fb27320d4c2f9841903ae105420b92290be2166470f853b07da116c827848709da16cc9d382a9053e3a6c17f8335075e0dec9668be2a74f10542d98419082e0fb489f8e9a9d2b1d5474a4e9b8d664bbc1bc8157274e09d474d873f0dd2145c0089017014a402c863893f00ce2cfa9dcc73f0dcd4e9e9d38ae3153e2a2452b810b0d2d4e9e3c0894b1866365454c8af514d64b74541513f85fe44fa9ccc9fb272232aa89ec3a50bd93e1600e93b7127d0e5e1d08397055d0d4e4fd913d270e0d4a70fc5931f090d4e1a993a689cf1844554435389ce1adc1a949f7956636f4544435393f644f49c38e1f09ce199c9cc84810be616642c985f124524ee41a9913d09ce199c98e83ed13fe27dc1bc8d5302a53ed68d586a886a74c741f6841d03ae3a6c3be939d06120d4c7da900723a200ec0ab83b521a63f829dcc9fb227a4e1c2738667227a383498e93b5083d4ede8ce8944a76b1df47548303010d387e89e84e70cce4c744fd877d270e387c2c992290b6a070c0618e9b00794e1e00c8519270d387e6588f851c3d4ece56b857115c94e5618083031d1544f64fd939522794eb656993ad15b14ec619c833306de03ea9d7cad515662c1c5718b01151215c46ae863305d6216a9d6ce7f15a14eae0cf81a1067144f689e93a793f64e6427386b7274544f64fd84e70cce4e6489e8671245217c42f99397083e024416782c91c4a0abc2f683e51bc605ea9cfce170bd94e6627389fb27231ae4658538b80a24e2655393051bd14d1e17e8338a27b106c89e534586de4d4298fc7af0abd44f69cc939d0ef9139e4fd93472716139c89e4e9b84e6004c3268e9aa27b17c49cf5051878236f4828838c93ef27dc55a8b0d151629641da90d293ef27dc5238ab3227a29e24fbc3bb0f364e6c5ff92db1511139e4fd9389268e139c27684eb272214ec827845b0e7e2c6c24585990be248a474a8f710f6e1acc1f693a7268a107c6a981bd0382053c1bd8087018e273c1738b3d1dfe226c4b0930927524eac3158783179e4c7c4a58949269e30d459d89f716be3e6a9a2c6b307da0b3c98e86290ef619349a28eff12c24eb459ecab515422c0c5868b3d14e54eb63cd83b3067208149d4865f16c225443c193ab981a2aca9d4cc0d15593bfe43c8c230f062acc5388b011dfe2a7a9d3c41d08364e965dc9393802247446fa9006a68f14ec2468ee9090e17cc2f68019268d4e464fd853b209e4e4427585b2a72314ec24685930b654e269d286bd274a4e244fd853b27224e4c2f8845b090e006c358911907da109421081c317464bf60288ab1155a2ad437892fca74b4e4c4fd9391274717c43dd53a1811e1092685c05115622ab455a8ab3269e1bc4685538993f60244712938913f64e4429d93930be2121c9cfc6bd0f752f365e68eaea72727ec9c993958032113c9c35393a7224e5c4fd92290be2164c2cc85f30a76116c24384ed27261af49ca539d860e0c24045539587da107c0eb939526ba1acc327820103ee1dbc15783b327362be45598b07161a1bc49938b6114654e6e3c0894b17fe1e6c8698a58a7334e5c7128011270d4e5e04781c11c4a17b29cac3ed083a075c3be935d060e0c2449488ef128224fc1dd90d2a72727ec9c885f30122023471285ed02f61acc6c85391a71627ea187c00b061d4e3e8ce8af8a71b243c5b088e112a21e0456a8d5d15c54e2e1f38cab271300649c3d3570bd94e161789238a5fb4ba497e538195ae2b948ce8b0ca5fb1e5c4b0895b102a2f5c75c865b25f94d5e0ca9347838205ea4fdd357268e4e044fd538387421df29c0c5e7074631f29bfc5e50d724daa9bec3a118f944fe8b1833893f742049a3935713f6116c36e8b631076179c2f2808911ee022c13a839b1dd244fc9bf86e70c521af48038bcd26f94dfe49e808901160fb439386bd17b6401a89fc9fb26ae4d1c5b186dd0112022c84085e70736010441d8275007e116c4cf80a50c564df45b08951227d4df632f820524b94dee37483a50bd54d1e8409357268e199c4fd931d0bce4de40bd806d235e1b9c3d78424a6f32cbc00853778bca179c774933726214dd616b8ecf23614dce45e8426a6e335ec73f4d99860636628f7ce7f155e0bac1e0905323dd4dbe5848aa1160621d4539536d8b7616cc2e385d0a2df2abc8b78a60a6d714bc2278484a69b16d49a685b2a6d32acc587800115113e6e54a8f9b14cd4d9e5598a8905d60e3a9b2c0ef01da0f941578072a6c70bf409b8368930b2c3c5838ac515c6) (ReplayFast.packedGroup 6 0x1e04031894b18664f246e292eca8070fbc5565401956e2c441dd9424a6e729f41088a64a48b1e9c23b924493f727ec92e42af858e0aba732d163075127ee9b983a8810727ec0414b5184021df24fdc5e50a5e4ca23b1c3a70dd5136e5a886ea84070c2c73241418616136a041c083028250044b5883b04ea179c0bb85e50a2e27ec1a9845b04060ea460a93730ec5080e5b18b7d0552500c3268e550406004aa01c93f126623dc48188f10f0a0844a01547b98662f1a041c96b280220ec13a86670dce19c404187638ec60aba041d401010625aaa3cca6d0e5229baa12cafd161651d45885401a84a25aca00830b06a651bc13883a907b61eeaa3bcb07161a51d457c546f8bca179c297817100e551b61fd8a9ca8034d544b549fb93f61aac9f1c6b328014e9e186877c93f725ac0a086ab0d663ba48cc932b13f5418e590857d20c54c8696f8eaf0de23e1297bcb0715ee2a1c5378a9d0422269a4fdc45b13f547c657e8a75151a47c455149fb927e24cc47b88f113f624ea7c2d3e314e539ae1fd8a9a89b709f41d8414192d60d4c17f814109b614ec2cc922922c639ac89f44dba5ee1e2c97b86b10282167c4b5946d06a6136c9f54e1f95320fec99044db81ee51b417f847d22c601cc1d4877d04e209d43274489890644fa0a0c96b05fe0d4c22d84890a76387c6558cb122c619c426d86bb0752306419c8333275605e430080fb028209c42dc8f84891351bc24486bd25ef25ac9d392f6a8eb28cc58e8d349b972b7c5338ae11b962a52a39cad114ca2b4c6e58a92a8e30fec54f546f92d651b617f945ea8d71cfc96a45e98bd204aa4b5c96b27221af49f55467a8ce50ac9e4872925d5519e9fb896f12ea20546bc87d722de510c5199466a8d350648b65467953210149905465a7ee2c42a31c5e50bce3894a30c08f266d517e333877ca8bb514ca2ac31d18194fee17e837126a21df40fb89caa7231adc4b54f4586720ccc1ba80fa92d725ac7a293fb0be24e429fdc96b0d564e9c7a28e1f12d619c435c8cb10b324fec5598b0114e22c3c5868c0d12c2259c43c87d728a640947fa53fba7f65154a2dc05128b31e0455a894b28af2ffca265455a72a0ce41d98783129625545ff87d70f362ad458893db2426352452c53fb8f02252c5ff8063289a36dc19c833b06060bf49fd4e1b9c3630329c4cdf52711514e1188e3aa89b1e6c1dd8c6714f14f9618193faa6ff0eec1e48a789df73bec6064f4592d61aac9d3944d12d64f943d386b907664dfc5598b0716022c3c39494530906179c005815915120bac7a2537fa74e51344b593e50f4e1ae49bf84830bce002c0c98d2528a93d161fa8f451bc151569ad80510f062ac45528aaf12a21ca43198b6f0fb231fc24785bb1551514e9b585e4a8a344443be544f95b2467457349af935e1df2a26c96b27ca1e9c35c86710cce1d8475286e726d60a84761944b8326179aa24ca1f0d154fde9b78d7b27ed2f4e0288bd2a8471264a11544795662c1c5388b01153e1ca443a8d7b165951165588a6f280a2a72a11d4230f0d510e5588b09204a2952a20c3f5154950fe5708d5d15a550eea1d93e6a87b0194637836aa8771ca49f65439876650de0648338a86b2adc6fa8b10a8672ac469d8aaea863030401e4bd38f062f4c8b74fa39f462adaa17cab307ea2612a16d2e3161d17a60df85e89f4b3e9456c542b9bc2139aa02c2f1280950a61fa84e6a84f00440b7940da81a01ca5decbbd131950961a993d8a84725445b78d32a7f70b9c1bc830127f5508624c8d329f372aa454a83ef1f35507e036816f011209fa41cce170ef9085641c8214a83b0fbc549541b85e22a7a11fc09f047e277aa0cc0bb0079505e1bd89caa82b1b9416886eaa8272ab45968a98a8231ba4048827ea81f0c64541540d8eae09bc37353e182ea021a953c309254d4f663d885e526ef156c71252f985420ce24b5d3d9280213ac9f293e10ec24be423e937712d5502e1fd8a8ea5f34f8497c54099bc20fd477f896ea80f0f041c95405880a2cfa13cc64d04f21b9a9ffc16b02ea4ffc039526986da0d94934803ca8072ddc5e354019dd21afc39e8d72a6ef179c9bb8601017a4ffe7b88086a7fb4cdc19c53fb920623c4477893f12860fbc59f4e2f87de2a826d5ce2f1b554f669f293e127b116b62d6868aa24b055c4e7912502a54fe62d588a29d732bf45858b111d722c7469753f7956a2c0c5848aa127eb1ca459653f395322a747648eaea7b317949ec83e6a7e32acc57c8b0714e22c34544862d0de232e29f7c3f515594fb61fa8aaea7d73ba4243853b0bc94fa61fa8ab4a7cf0fd455853e5a74e1eea9f1c21115154f862f88caaa7bf00440bd53dd802e088a9edcab515420fbc59e53d98bca4ddc0478e24a74f0d4c89049fb84224b7a276d3a90f3634bc71f4397956a2a2c81a8a5886a713b435b835309da4e9c22889fb27b222f491493d3272e1edc21382c90efa4dcc1cb53d989da27ec29d93cd8d7a12329d3c4ed13f614ec994537385fe4e9a994c6b70d7a121a276c4ed06a64f4c9cb93290ce227ec9e68b5307b64f5c22887b526e54f5e16782c9055d4f562f681950c094f4e228844f227a1baa9c7cacf271e2b7299ed33d0bd94ca64fd93290be24f361a984ed089e11343dd876d27954ca62768451089e0d4c4fd93cd16a6)) (q (ReplayFast.packedGroup 6 0xfb420b841912d61df400a83a3130b144c2f6424981061eec124863f0cf64f04275c63f0ec22564373448d8826104400942498f761ae412486290ef619043218669091a2c3c49e84eb0e4a39d42f880c92832039c56c8cc30bb216d47d244eb94ea2c2c5828b0f0f1225445b792c9129224f454688e502f22b245828a01137a28f45b185ed0bea2d4c2f8851d050a0f6c84893d715b2023c2a18d1507da109c12e84eb277e2b9c7d284990b6207a40da8f8c891b092433486430c821dec3dd86b9091a488c0bc92070e4a39d460b85f12832039c1f685d90b6a2612903cb0714e22c0454494a9153e05e45b184eb16a626141f69090891b0924334877b0f761ae4246872507b239d419987891292190c3209391011605e40738c170bda0dec1f6890b250e5292246c2490f761ae432186410ef612349c88b630f4e179c24592071276240c01f8933073652a41b690b0a72310c42fa8ddb27164e42246c08f0122022c0bc8b630bda2d4c485909107da109c3c29287294d09263dd80830cf608149e08959091a2a345828b0b161e18cc124821b03e22d4c3d3876d0ec21dbc1d983dd134e01cc55185410a1252b49e742498f762c3c041867b27822a343c2895116de29d4582895904420aa43d38d150be21db43b0893d15b23e2ca55895904420aa468a893d04920fb49de94ad8826104494554ab887a26f451e85430a26157c24784b10d16316c573448d8f76020c33d93c1091a2c045838a71151252a445e8a9ea95308c443a82e916e2439a246d2e50919529e4a494a597ae4bac73f93c8a79f0c2c1d882d902ee004a246c7bb010619ec9e0895904420aa42468d15861a34529e0c725043e2d4a246c0830f7619ec35c822105521e9c2f8876d0ec21e144a5895112922f7c5b78bd7091a24ec49c8903118e22544788933128a1f6469d8e7f07fe18549e7448d8f0a25245eb895116de08841548959040a529412483ed275a4cf42f183af05ce0c143c2894916762f5c4a58c3517be1eb460d907127823f446c08729145a27c49758a9b0b4e1034776424984420aa4152895907521234182817704915296289855f091e12c497587d92791323e64787aca94748a42d1532f85fe05e49978b62a943129c22c549fa8321682a4ec17916c642441d585ed24520684a4dc5310c0949fe1d9927ea12b42541d84da1a452168c6d0859a8493092416c8014891b25642468220a9330044803512b860a44aa875c74321d539ce98e8e72a92f3a7c1d65495921616ea017c01518de00baa49c5170e821b92a48c59b0b4603d42eb548f8e6a1fc2a46c2ff002e05e45b180ef265e17bca45c21f227d4f8e2f7913e89d722f4320864309d64f56943938aa79f3f449e6c493143d4efe10382ed04561ff29d7c51301154e8e28980149a5701c469553918c82190c9c7c61100394e369d593b0a717122c2dd4f3f8f0a25246118bd71e7d4cbe2f6853122c64c8660c83af059e0a02980d2230ef9467e5f48e7e9e7f1eb48388f3f1cfe44545814f3fa22a2c226e2cb0314e62c3455092dd151532360d693be93f70aa41f5496b9266250c481893f25ba23c2275c90b18f20102246c2a90759122e320864300790d4e58087d9160d020e18786b106a6448404143e7802a05dc2f64083861e020c24585f10a760f9c359848c89170c3c04183e7091625ac9f1853b209e113c2f681951a4a16ec22d8dc52601122e245830f010614ec1f3904f0b2616cc1a992290b32399422d93e326024b8c3c0894b18662ffc97693211b962c22245cc3f07cf1aac187c30f191a3cfc041430fa7221ed4646830f07ce020c29d848b272217b400c85f713f605ec046904f091a13ac2d98b53233e3a94245801b08b64ba4141938d265e002c92e82050cbe4e3a997d38b275d27ee646830f07ce020c29d848b272217b40bb8b5307b64cbc827835313f535865808a7115f2358454449fb8ec24f3c4fd5391991a0c3c61f536187922a22187c083191a0c3c79fc53b2799288e3088aca855f0abc1234667832a17b2187d3a30f6a323404193a327aa4e4423a8f3f0ce2006c2278b53003217dc2f6817b011a288c338866708b60a0c1878e0d27164d82187c53b061e49729b0d42f26c1522600593b09e7f020c9ea9391089e4e8c2fb85ed1a4a3cfaa33c781129625244408bd727120e3ca00c3f51f454e265588ab7155e33bc547514593fe451277dcad515663bec5715381a7124e029dbd00700264edc93c53d58ce23234041853b0d724dac242844d0bda06540bb807327460f6c3b68761279e49729d1cc8d010614ec35c936b27a94bf60c68ce0a5f729941188a929b97319c5434c8d86a644849d180830a761adc827907b2652006435e89ff23263ba42f885990be6164c1a9845b0bda52246e58d2502f606e40a7940128ce303c97e943b1919372e4ff88bd02ee4b340eb814f1b964bea732d13f05fe0a7c7324dcb9c3e18446e55489a7461adc35e8ee9010614ec8c98ea4a90f18ac63f4c8da61a4d6ca268c8d285538be7178ab4a90b1cfc58d53a386a644849d154838c661a2a9e7c26d279d520635686b509194f3635b93cc855f0b34157547f829e0deaa12ccd928994e8e9d18082a847508c00e4083a84a020a7dcca8b158e2b5c5398afb1f722962713c2e91c4d51f63168b08a84b113c2f24dc5a5c6) (ReplayFast.packedGroup 6 0x29943f8807f07f63484670883f01ba00b411c50198e220afc2a7901907ea436c108916ea8130aec369527f8f0a25245eb8e7f07da25445b787d9091e34ec11392e91c3e49fc9f785b3060a0d942e2837ca7131a1c2479052a6df1e0c4a48bd712a22dbc4a58bdf0d0e3a0c3d6854f036e3e62798c7331e6149fe4d48a2914d62a0c5678add0f0248e44a882ef0c3e18845b78d3b0fb2126c50f51a184222e0279fca6b1afe2a62685c1a725d2176c79f878512962544619891f16de342c51c8b0315f62c249f48a7326922a2c69d87d91f0a0dfc1fe871121b6153c8b7ca0b0cbe1bcc42788a5087e0aec2828b7ea0a716f42d94eff97fe34ba685c1a70f0a252c77f8d0b17fe0c142764d0b834e1e144a58bff1b9625445b78cf11a76089c3948eff123e3cfc1f692e906ca0db41be811f1a164bb469a86f124fd33c65428cf115e93e863cd8d2f26590c3e3b3830e9dff1e144a88b6f12962ffc79f8e1f28da34bc9b74bd9820204f21c1c125094e0102157caaf0e522ac2124c0ef0b45069e0d38b0f07064fd438b824926b62f641574c3b9dfe30ea157cb0514ea2adc35c8ac90f12252459d9453154625543eb8953185625445b788bf26b61c5c9fa8b0b0c664b2415787a70016148481483b3140226f451e836f0656296c2d1804503a6340c56c91f31f9610d409e82df23410abe17e87170bea2d4c2fb85f10016087ca44925d0672005c00c828328320abc167836c9877087c5a98c3a9dff0aa4386863f043a002c28891da9cb337845534dfd9bc229e2275c92312e1069e1c193f50e2e092427581a717b318fc33d821f043a2d4c8ed8c3b0a22002a0d3cbd909d60e0c38b82490d722c045598a71160e50bc1fa87291cfe25bc43c8d7928a6069c54f4bd987061c5c12484eb0d7237f472c87811dfe4bac9e4872917b13bfe17e90291c1a414c5bc836f121610c42f2934d0be217626fecbd307ea37f451689f1135a29b457f8a9b05e21e14a048eff1296252430886170c2a1cc44b78bdf1676462c7d087a70bce0ecc0ac94669f432d4c2f88285275a3efc7d04dfd87ea467ca224bd3a2de35ec9c444eb87061c5c12486b927ea13ac5e98051132a276450a8ab3155e29e45308aa515621e143948633129625444a48c3516de184430b86150fb23a0c9648aa91642123c24992872716341433d82ef040a215c057831a89d71c5c31f84eb0cf52f4e5e98dfca8b717b40ca870ea8a3172c58a5449822e00f29b4c2fd0cf60cdc320864328d1069e70681a727a939669b487809c1718d43434831801220c26efc5bb17eb13842da4b698932377c72c4383a8e24fd41c1863f0e0a2da45fa867b043e08748ed851928a12fd65888ab70e0a18fc9fa8a8d05d60f0433d8b0f151a08145fa4b6987061c1431f947127ea2da433d821f043a476c28c8e0b1bc624fa705d3f516d20e0c382863f0cf6087ca38821d1c16501631f8e0c9c17476c28c8e0b2892516ca028de311e1516e6f18902a893378c4a1544781ee528a705cde311dd2da6a3883830e0a4fd4a238b0d15122acc17583c10c7e0fd4705886d16d22e72705c88312de0e343d6825d1c15511ea38945aa86b0f04175838ca3df0f245d34c8d80a22aba4c1c22f13050e0ea388383286a2c3a204cc0d156d073e0e78b4c870751c4a5591ef28e21ae49fa840907062b145598b01160e1ca45388a35136a40a4706836f2446295c0538de107760fd44b789751af21f5c1a98d3b086a125c24981c9143d0e0e3c086b926d225543eb894917ae252c5ff838315fe3234814c2fd1c1a1904321866928d24ad2646c36f27da294c6f083bb21da10d40e78987183632321c1d36912922f5c4a88b6f12960e0c814543388ba5122814c94b17fe38fc3cd438397fe176c3ec8e7f091e414c3cd854f007218cc394891f07020e0c7f886d31ec216a4224850514422294814536992a22dbc5528aaf15621ca43ec8c81091e2aa4829d3d51c191026a238781129625444a48c2317fe2dbc5eb916f26d2102457f8a9b05e210141dd90530f311026a2288750e521f6469d8e7f132228445488c81092e124c2048a95143e0be47f88577015e02d497d813b256229129fac66f061d4da65368a6f27ea297a8f7d4710d724d6ca55936923de29e48388bd90f0147be3c094a700a225245eb895116de252c5ff8c23132a28545528aaf14c22ac4a19872923de1f64640848f0a9e124c0db8aa9143e0bbc2dd8ff10202047c057813b148d529e3c1894b12a225246118bff16de2f5c8b794a7150e2a1453b887514b9529ea5694a715fd52b6a539444a9572c0c5868ab516120fd48cf54a787ea47ba6fecdab16022c1c5388a9f156621d411884051bf951c63b38248a84751c458753bfa452179a9dec6430c8218a435c912107da10549de92dd8832105420b801125b94ef604581790bda37144859423277e2c0453893bd15114efe3c38cdd12a22a1452e8a7f14ee2dbc9df8b3ea84716ec080942315121a5c54f54238f0e33744a48a8514ba29dc59d8231069d401e00a90c7014a401c8058c6f127624e402086330b76508a9dfc2e914f6508452e52dd87da105c20c92dca75f4ebc2f252dda18e0294803900b25ba405a9deca9f2723319c118896110f23ef2903c249010619ec6dc92071be20882903c9590552086c8908d151356))) (q (q (ReplayFast.packedGroup 6 0x4dbc7b28f2711554dbe1f683f507f62a9c5498f4d860a3a247e14f278c222b2c3158c551e4e292c2e28f4c98ab254c3e8894b1866074c8e086270a4e3182455c61712a22dbc8b7862b1f7e185459088a71156252c6198c5512aa1f5c38087e718c22e5c0e8846f087e1a1c34587ab049610e21c0c9530fa20e047e3c09d0132189a1c0c4c31f8e252c61989570c5625445b78fbf18aa25543eb8c0b17be0e044c34fc789863f1a981cf930f5a0adc15f82549e4f2a4c52586111e4e2b2a92dc5670c4d25ee325897aa37b16cc2da84ab094e049413c8e8a9f8f25445b7916f0c563efc4a58c3318aa2f7c30886150c2e16a47e38ddca34f185430b8b2122a61f9a8b7c22f0e6a45c27b2c9550fae252c6198f64a28309d4039510f84ea3dc45a48942a1cb252c5ff9152a1072ffc8844fbf807200dc3454bf5834e016435f8af514d61e044a48b3b1f7e4bb48418aad00a2514c54c82fd0efa3aa432588f7024a2fd494350838e0e3f0c13a83db1692345447b864d0616080ca4990eb075e07040094fc396a620ea7dfc78112922f5c57d9019159e27b451489a912962f7c5ff8fbf0ee63f0430a86170f2e1e6c2c4858b16420a64295910e9f7f25445b7894b17fe2b3c4f68a2913521b0426192ed0c22185430b87970f360a647df873500fe3774590892b17661bfc685852b1f853efe4a88b6f12962f7c4f68a2913523a0c344822f24b63efc52850538a221502459c2df1165406657d8cdd15053f1e5d98d0a91c31f9c4468fc6861f0a7c73e41e7a2a6450202cc05914de2bfc0d38af7136227d451892e90d7e130c3c089511292254c4aa8c0b16de2f5c0f38b6111c21f5c3088ae1061e4064569430f8be20c3c7be50198c2e185430883810f5a1cd46ee8bb31a163e647b2c98712ad0e0630b86150f560ff474185a91bba255c107829305321f7c12d8d030091079e3c0894b12922f5c5848a6f03ce1844570895116de0e043d6872712aa1f5c53785bd1e9a2a747919053260641cc2da848f094e166c09281271c8600f49148f65044e0b8ca21827108224f3a7a6c949167625445b78d9f84621a2c6cf834e87031eac9c493c883cf30cc569882d12a22dbc8e7902703ce0e02685c0070456127c345482d88da1bec32d438198362ffc8a989b113ea28c484141e795a626c44fa8a310f564dba02cc059034e1afc0f38a6d15ea27c451692e909861e044a5894912a630cc77f8bd70fa22c0c1c087ad18361cc480c8ad11a42185c41690f90412233432e85670dea284c0e88626905b4ba457a8781129625245eb8b3b07022b447a68a9b05fa1eb43988bdf18661df44168d690cba342c102857711460be455783d927624e34846c1710bcd3d368c58f4ca03317c43b380831efa4baa7a6c7ad0e622f7c61990dd105a342e60d89ad13e228b47578465237920b63d68731183626b44f88a2d0dea16a630b8f9887030fb473593ed05fa0f648b98c1702f205c4618872516a617c414f938c83cf01640d392e90d7e130c41683811412273439487832596252c4a8894916de2f5c3ec8e7f19de153c1fe81b700fe377441f8bb3047216a40f388a287034ba42618380911f30cc5ff8d8287031ca418885db0f064b2c4a589511292254c4aa823118162dbc5eb8c2b0fae1f641c087951a160154029809900ae025c04d8a111f2e10ec17e8de1040a0ecc1e98a151cea0ccc44780c906de04fc8464d0b9cfe06dc2a7891f045608c411780370e52282c6ee884f176637842d48d0b11450e063c1894917ae39fc4a88b6f0fb2252c39492cb045608c411783110bb60e0477f8a38870306dc2a7891f17fe00dc5058ddd109e2ecc2d488a30702342e685805d04ce3d322d4c54f0b52112424f438186fe0e0469a93e89a172294427916e905b1ca402c81a725d2176c5148a6b105a1e0c4a589511292247c5b78bd70fb24b2473f854f07da282c9f788a522e609743698f61088e1412416c1a714d61ca402c92e90d7e20b43c1895116de4e24976482d8622130c5678afb13da28a44d4872925d21e0c4a5895112922f7c5b78bd70fb24b2443a8e831cfe153c50581b71f7637744518bb31a1620b41c08cda9a172b3c00280ad1ab2127a02cc1a725d2342c3ca9019146227d44d88af715fe2a1c53790db04221bbc3c18083129630d48d38ad304221e0c4a58c330cbe119486d852b12a22dbc60587bd12aa1f5c61a90e50e6601641ff942e80b31fc4493870100b248d41778980a85f261c380892712561fc43f681ad24ff0f1c21a50e584221e0c4a58c330cbe11944a88b6f18161ef43c1895116de3a0c343868912922f5c4a587ad0a9e06dc5058a1f1f76439280cc1a71a164ba480c8a6d150a2bd486d82110dde1bd437987830106252c61a91a715a22a1493f8af4a34f17c42d187a70192469a93fd27f285d511606e83c7063d49fe39787310f06252c61a8bdf0c2e49faa17c78312922f5c4a58c3517be1eb40db83fd0c2a49fe4d689f1145a284c7cc82ed1ecd406668581a70d7e40642f885e70ece020c2cd85a30b963d3a80cc78512a22dbc69d894917ae39fc15f87290fb2153c01b8c0b1296247c61a8c3325d2176c93f8c552032283452e8a7d141621d474183f51a42213c4528fbb114645be41680050a0a1b3436986f50575406615f81b70a9e00dc38890191412) (ReplayFast.packedGroup 6 0x1f8e3f181d10772189c21a854707e24bce1f98b328fc70bf461987ed12561c044ae865d08ca081425080a72719080e204805904061f8c962c7670f4d3e2e56c8b0f16161e0c4a58c3315fa3484546871112a22dbc6058c3517be18ac50089bd147a4b147e892f28fc7016458581a715fa2c143158b0f140226f451e85f10bea2d4c56c82850f02252c4a88c33186a302c5b78d210fc62a347c592c525e729d4979821108ca536ca228d0b8c5633844c088b11696184c68547e380b22b640d38afd161e1e044a58c331a4225543eb89530fa225445b78bdf050a0dfc3ca8b0506220bfc3f194df18320ebc1f6829f227e4594064858b086a1ddc0e98a5b06de4c6aa6fc059160a069c57e837f15b20a14587878112962f7c4a88b6f12a61f446198d2106221f8c315815906221e044aa87d712a625445b7828506fe28044de8a3d14ea4b24a6d94df03a21fdc21a80c907da3992a6fcce111c206dc3f854db8e56450a4ccc271043249723f1c62b140226f451e888d21ea06340e8858b0b22189c23585470ace23344588f371a1629d2101c70704062d4c3b094da881301644cc89610fc6102263cc22725951f8e6db8b1088131f8c02c8b111332258420447e3834e016457e8b050c5626644b087e30406069c02c8c7884072d8c36e893d04fa0c2c10183af038205c4a6ece41295d1f8e5888afd161e31e460687e3156d266602c8999161d31e65888b0f1d76335a3f1cb1118f21bbc720819f0f02252c6698bed151a08143f14c799ce6537ca5794dd127a145c63c54df82ee537c9df82751a2a0ebc185893ca9bf05dc58887811296334c54682ff18320ebc0e1827d127a031c2f6819f29355376a57928b127a09ec68a54db84ea39cc7b88d1512792f7632f8bdd1b39536679e8914a9af0b3c1d554d585d6215aa69c91b29a320641a754cf84da0ea2a66c8770691532e2b88a9297cb047c5f254c99c821d0c7674f3d986630d479e88a2a74f35a49d354c79a4a16eaa62c707010652cc4c454c383a6037aa60c3b51ada10dc0e88160a97f0ed421954bd8c222aeaa5dc1591ad952ce28894b2a973027404b8a210932134aa5bc3150b1952d63888b1d079d523e6929494a5871c9c4b451cd88d618ac30a861728d2362c8e686fd12c2205466292c2a39b18ac1e783d119c21fc439a948f122a25b48e6548f88d630cc5ef92c29a4f185430b83c31a4e3384a4787aca8e351c42f654b38eda1502a58c08b0a3952be3269493295e004a8f1c20523c54a0600d864b250152be3a182789aaf192c28c84591aae3aaaa4ec64b0a32257a971cc0d155d4a166068aa4a37b0c0c05e8338a2a330344774a078a22281a89ec19f00e541d68a889329d8b0c34a4e8ec500213dd61a985110dd539ce3258519292643ac1f34d6180e6458c0cf833a976705c42f6435385fe41d403940598ece01640d386bf01061eec5d98d6106a617c47be942c86a72acc5388af915aa2c0458387290c5628d44fc89b50fca378454f896f12e225d440a886d1af220ac3eb8d2113760d4c69d92c91512153c113942d0c2e35ac5908a570fce0ee46a44d6180b21eec04181a70d7e35842f88f7d25c535860d3805915aa2c045d98b070e521eec57c862b14e228d44fc89b50d7e1f9454f8e7315120844a168ddf0202047c52b80db198e204c40b8811186630d45b78bd71ac236040168353259239fc23282ef1ee939ce18281a707b21c94a1685f516a617dc3be8ddf1ad2047c07d92851cc92ece3dd8059034e2c0435f8083285a2ecc2f88f7c97672be456a942d01060e0430b86150c2239cc5388a3513f2130c89e8ab300a226245a987611ee224fc5d98a9f237a049427085ba976718ac11894530fca0bc443b887b0e6a228c5b78ddd0aea312c5d9849ea27b3f0c1ed82751a2a24fc101830b1ee244f41d78177226d52b606c8138a95705dca53d091277d44f620984112932145c3a0913d0dd146f66ef8127257e46f272ac64d06163952a50c30d2939079e1fe81e6a913089c1b25471940e05e449f54698df635544165467a04e2c746a1542fa45220ea1c0c64b0a32528202cc1a70d7e01641c093890f7617c43838083131241162cd85a30b964112988d229288e03dc98853b185fe458c3ee53898e1214442b6847d0bde15029b7c28500e54c4e04c809b08714a962f386dd0492168c9ff93129e4f48a413a8f270dd13e4e0288aac9e9b00448054f278bc60eba739c7070a2215b42fa854097eb14442b685409313002c3d348ab919a159a3eec3ab075205c48a045a9969225121c0c1a700b21afc2618bf50f760e045368ad10f0225444a4895518162f5c3eb88ab155e185c4d689f1145a1b043ee8de10b5232ec1078f9291571c1c7e1827507b62d2468a89030c9a0c2ca498e73254a0eba3eec3ed27da3d3473545a98c2e32ec3d682dd1f260b0487d8b130412096402487db0fba3cdc8e287e687030e044c489cd141229943c0894917ae4dbc53080011e4e378439a878112aa1f5c4a58c330c5616a468089870cb916a630b8615164220044aa87d712922f5c4a58bdf115616a402d800318aa037c7c7536f8e0e3f0c13a83db16923454478864d0616524c73983af02ee402a793c3ed07ea0fec5308f4d14bd22ae3d6873516421fc43f3885d05c243ea1c0c783070228743ca86c10986)) (q (ReplayFast.packedGroup 6 0x4eda0d3ca0727122cf404180590e7e069c36e8f278bce4ffc74dd3370b45069e02c9121140e48a402c87b5034e2cf41f2873f1ee2089492e826f0f0a252c5ff876d270e4edc74a8f2700213a560418e950a2e13842f680bd0b412cf650381a7167a50ba6abcc0d151d32f63be8bf582f232f468a4a0780b21ed402c81a70d7e281c74d878512962ffc6ab808317ea01cc940900b276e52bc8908f27883a3c9a805c16f0bcd3a6e02c873f1d3637563268dd50dcd3a6e02c81a7140e1e144a58bff1aae402c0ca819f22424a043c2894b17fe4edc39f91af0dce1dec06381c31d36106c793500b834e1e144a58bff1aae281c94080590e7e51ac039877b0a2246c4374897f24d23c9ea2693da940f069c3c2894b17fe355c02c873f1e4e144450394e29e4f01cc0b880592242302496e4d5780b21ed402c8d2b167a0f9439f8f71044a497413786dd22424edc8409378967b016439f8f7104ea2d24374851722420fb420b8415083200444b541a78ece069a481c06d288d069e0d386bf2712240c9888072920701640d386bf01061e044a58bff27121cfc4818b3d27121cfc9524b3d8eda016439f8f7101061ed489086bf28a2016488c9387276e273c077837b0b420c0c94e841b09c23a5400849039ee2514417f93b122c609d4a228f2707da105c20a841916924ebc887900b1efa1e0c481801d1252042c11887dd92922cec1a741a78ece069a2d4cd5715c9069e3ee806d00b21cfc59e86e70b524a0403781a7237a52bc9ff85e6a37b507c2f34d57981a2aa259ec5a90fba01b494081a700b21ed43bd864d165e016459e87811296355c5ff9081276e0044075841b282d2cf6036822301e2512c19c47dd834e020c3ee8059167a1e044a58bff0b52069c9f2873f1ee21ed48de53e580b21cfc7b887b50f02252c2d481a70ef6192c5978d5721022ffc9db801108360dec4e580bd0bcd355e8908058967b16a40d3808300b21cfc35f8bf500e63dc459e8acf15a22a9c532862b0f0225444a48b6f1676514c54982fd06de45b408b8d5712892cf602c873f0106069c35f8bf500e63dc414285a90f6a1e044a58bff167a46f637386e505420a7c28c91bd276f45444a051bda37a179a59ec0590f6a1afc3c089550fae254c4a488e5167625445b78c0b1296130c314877b0c9653849db80a701ce272c1b78f9b167a4e061f69120967b15c48008bdf18221f445ff8c33167a4e0497193a927ca20b423286592626303487b806b14c14f962b8900118224b8c9d48bb5105a4c4c60690f724b61ef453053b792824dee6fa88ee8b53069c02c87b50e7e0bfc2d4806f030601b41eb817127620d4c7ff8c4907da10649bd827d16c6145c28c8941128a240c0188895118e23dc01e804112861e0431585bb129625444a4801d276e2ffc5b78b3b08da11946a18bb50fd228bc5b945a985fe069c02c93e504ea0f54a2289ab0b5203ec6e953e581061f76a5980728b53069c04180590e7e1afc5fa807322c63dc413a94450b5201643da86bf0f0225543eb895116de302c4a58bdf18660bfc0d3873f00e23dc413a83d5288a1f744d592d316924ebc4a089030062225446388f7010e0224478894307da18a4a70882d276e49e459f8d7f08ca43dc17a85530c2626020d3c0590f6a069a942c4192646005400889449ac34a14563427f823200f20d3cd2b00b21cfc13f81a727ca067c0d094e929261b9c73e833b06f6448498b91ae834f34ac02c81a727ca01bc0ca81a11ac231241bd53e59a56016439f94e484ff0164a738d2b25021cfc13f819f0342280c1b794e90dce39f49f28338a9d31dec3268223275509fe69592810e7e51ac30283e90ef6193428882230dd20ce413f80e70111539e69581a705fe016439f93ab29cb51ac302864d0a22538e3749121247748ec2f654e18b8a3a2c08c8ddea9bf03cc3e154c781aa262a479c8f31cfd53163bb8f66a89f18ac5cb898b0cb5511613a8d14a72b05e4045538d8c562fb264bcde1192e2a3a98dcd5f09362c941a652f592be50ba979d20d24514b1618a865ea577065c0cc83349cc7398c9ca5201948e303452c40e1815e03827c5c57701bd3dd65b78db09b43172c8be47e399c2150679b92bb169510262478c4a84071c2450341a7844607dc0f98f7480b301640d38afd04061f8c55b83b3161e10245468f4b14e9102602c840904061f8c6d083b3161e002c1ef83e10e3a480404191110a82179c2d18d2501ea4cdc1958a5b21021e040e989550fae10d41b38fa28a83080c204800b00b2069c57e8b050fc6368438e80830eda15041f08521298a2c2c55b8b0f15b23e2c564890b08d6513ca6385e69f171e044a88afd0c5629d441592f29b4317d4005935a8fc7080c2048059034e2c143f1840904060f741ed8b5316c6491c38e808307b2069c6d086be8fc7491c38e83dd07b648045a98b63127a281c1ec8f8a8407102410192c500b22adc0d38afd160a18ac58785f116a62b641428781129630cc9ad87e31a421afc979c78112aa1f5c4a987d112a22dbc50089bd147a130c53a92c929b6496c0e883b90c4e4bcc21a525b99c21f9c3f888cf039a496a3f1cb0f050a2adc3ca8b050d7e2b643c089550fae254c3e889491676252c5ef8afd0c5628044de8a3d098629d4a298aa30fc611b462a92f50b22296c10280c92689) (ReplayFast.packedGroup 6 0x40a67cc841f005e3834814864306de17649a64d0b8ec201643b383ed00fa1ae49fa8b73211e17cc91485ef1a1626e44fe8a3916062ad45848a73158e18cc3c4894b12a225244a9895516de2cec61587d72592514c550841d083634c42a190fd14b23c8c57284990d16484c8318a8aa4270bf490950fda06a074c0228a8b086a04fc10f82fd2871342e03e93f5211e48a43b38d0b284a087c60193d69a1701f49fa908f0ece1d845b98cd91a15423e2f385a303824cda685c767245251343cd821f0766342c33d4e9b9d36179a685d25d0c860a0a5b9c63f263a1b9c46a867a80fb01643da807c8fc72c3457c8b070de22a245958961211e29c203ec05900fa4482333c5171d2a199c59740b38a2e4bd203ec05900fa1f8c20b841929321d2c2a183ed19222a7c5868b0115f218ac51a89f9136a1d9c5b98ad525fe2c1c3788d2f1b1625844b38ac5102a331442288791af21f5c4168b81146629c410784650462363c1a78349151202cca6d8d0b21ee2b8a5b9c767010601643b6807d0fc6105c20c94990e960fb46488a9f161a2be458092ff160e43f45718b7305ce0ba454489030efa4f2c3278999245201cc28485e493330f544cc53cb88ae11549e54b73882e1064a4c876725fe2c1c2a183ed19221bc454f862b146a27e44da8d2f1ae225842bd887916e543f62a18a9f160201648398ac521fa17bc697896112ce205443688790fae2e04519820508be4f7c54482e928e14f7e89f92b127bd51c654f8a35136a2a249b086971f7a10d418c80a903522c9287ecb630bca242c87e52ff8a2e39cca3847e380b21ed43f14e959c82524a3f1c07d16022be402c8e9522421d843b38b0d15aa18ac55983bb0f36258440a882d12ce1f5c4b287d1184635e443c8a3513f226d41f681e114e2514c8138a9f083a106ca4c85430fc64bfc964925b29c7074421a47e38a2e46c469585e483c318ac3cd8961102a20b44ad887f198a11ac5cc8d8b0b12164437e87770aea0e3c1c6818703c21f8a7a8d453153d3a5602c91211d2a01f45868af915660eec69a896112ce1f5c436947508b60fb435f8a7113762a24a28901b14ad3c9e1dd8bff110243b41c686ef1ea13a5602c807d160e376403e8b070ece0164a71887701061db439f8ab316023c9c91493871ee224fc35f8a711d2a514c54f841d08365262829c5d70b413c9e36e90531e4d538e5598fdf1619538617888a30af615f43098b24945b28b4a5cd4b914313cfe009801511ed324620a912093b70ba47ee41a78dea255a03ec0590f6a1d8403e81a725d2499435f84c313b632443c0894b12a2254c5ff8c0b16de1f44a6d94e129c626a451489ed15ea29ac57d8f3f15324b24118879b0f2e154c8f591530dee496aa71c05912a22dbc4a5876124ca1ed477f89b914722c0c56b8ae5154229cc96482310d1648e486e82f30c261272a70c949167625445b7894b17fe30cc9748af715fe2c2451889b115a629bc54e8ae1105a409c118868b0b5e0d3c8a983f720f1536e9328b670f62377c20b8c6f0956480c00b944796c6360e695932e99230bfc3b092650ece020c3da878128a2252c4a9837b18662ffc61589cf192252cc06493e5288a360ca2354b38b46272c19b8219245132469328b670252377a4edc6bf00b201f43b092650f6a069ca5989db24ca2d9c3d892dd09564e9c90149db8f0a252459d895116de252c5ff8c9117fe34bc5818a8b15ca2a8453982e913b552ce5848a8725ef0f2497b54ad8d160d0c42b50fda35e16cc93290fca89708d41a4544795ba2a647b28a50a88b2a845728f6514b14f969f28ae0a83f228c2bd857d164932466488afaa7bf16548fc51bd8e4e1d3405280130022005493c8939290e23da698d3df002a34c2831cc3505d60ed47b788a31b2e418a7ccc1c3038246bc2f6407d834e01643da92e9237a1e044a5895112922f7c5ff8b6f09da26e44fe8a3916062bec55a8b0915ae01f47cc85a8a62311ac6f4407d834e01643da91bd0f02252c5ff84ed161230cc57d8ad71a422ad45818a3913fa26e44a987d112a22dbc03e92e90bce179489091af038234940c186bf09864f6c539841b259220ac5dc854324b546f603e931100b21d9c04189030bce09248de817aa7cb295454e8f6583a600a203ec1a700b21ed4974807d0f02252c4a8894917be2ffc5b784ed137227f451c8b0315f62ad45848ad71eca2b947ccc57110ae2ed417b8a73259220ac3098f989ecb069c02c87b500fa1e044a58bff09da2c246198afb15ae34845818a3913fa26e44a987d1185625445b792e922420fb435f84c31bbe4f6c5398101023e3d949648a5929b6074ca56925a80fb069c02c87b526221e044a58bff09da2ad457d8b0324520a143b3808325d21ea42ed912107da01f435f894b17fe13b45728b09156a2bec51c89fd1372254c3e8895116de130ca288a7314b24e6c964860f0772315492d48cf817604aa03eca39137225543eb89530fa230ac2d392b114b2074c62a84350872189c1dc85470f961f9c47a885f119e188c2b3807d2667072c02282e0a62301643da81a7221f1e04887894aa54b2ad4545929d876a0bac7ee51bd838244828d7cddf2929443e61a8bff09da42069998afa834f1d9c0d3500b882e39540444b3d92962ffc876894b17fe2cac53c41a7834e1afa503c011002a)))) (q (q (q (ReplayFast.packedGroup 6 0x28844f281e115952f2e835896094073aa471f8a03121617b42f281951a5639041f482231796476a9abd3d70b6938fe1b88e3e94073aa461f85bb26da25ec8fd85e72832144469586050342280a71fcea905fa4fec3be916d0c96506265cc0590d6e1af497493570f161d9c0418e3f155e29b457a8b0515fe2b0458186f1077632e48769475150a259c23587d715a2409458a8a529c7f01643c593570d6e4ba435e8e3f156a2c445848ac7269237844b78d790fb231fc24785b315c938fe3b3808300b21e2c9ab86b725d21af471f85a1019250e453a8ac9156e2bf45858ebb1a5e457c4b08a8d0f9e2c546a38a5aa87350e4276895b17ae526e9e48729285550e683d848f09da25844b38d790fae1f64a218f23287151c6378846b288334bc58e8eae9c7f016435b93570d7a4cd471092e909da25844ad88151af22f5c6428fbf292638fc56194411cfd38fea388ab1146238fc9f381e0a9272bdc9f78e7ea8e311aca2dc6f11aaa28ca710cad7154e2b4c5678ad926b21bc47105439956229bc5b88a9ca84f006409453fd91d616c411388e706ca4f7e17388a2a7af16cc48591faa7972b9c3948ae0a77b41c4546536595861ca45645185a30a2bf29accad30e522b629abc7b700b147ee2f291fb0bd94c064098cc6a5ff0374a6352d7953e4aa617883bb21da0fbc9544f6b9ed62b8a903c723043619ea8ffcaa714f2331c52351b78ab614728d7caff153a514c537512395c22d7c52a50fd83a6295268cc3ef1a313d965478aa91eca291a850c08f26b140a620d87b0a00f023c00c851302f617b27edc2a9032601ca7cccfdb20253d4621885ba9df715748ff4e1d818238742f685310bcd324636e8d2b0a321b74a2d928098b709e4a13808892bf145c4af498585e246da363c1bd0386055214dc51125ad01f655a8ad715ca2a842b882f110ad016603e86c7053601643da87670ec22614803863f224639cc373949904fa4d324c2c76700b21ed497f90a08d8f01643da829b161a2acc5388059181a258443c880f0d8e2612407cf5116011b1e14d8b0100fa1d9c6868b070c66150c04886c700b22c345598ad5181a25846bc86b9158a29c451a89f9136a44841f6880f151240a417e930115c63bec053849911e3117462d868a901f30344b387d712b621fc4b0886d198a50d41758fd11ece3dbc215826304ca3eca363c0590f6a0a6c02c880f130a2a7c580807d27ea23c4583863315661ae45628a710d8e2b8c24c8b70930b1e74890841d29311e7620d91208d8f0a6c5598b0d00b20eec3b0880f160201f49fa88f1160e18cc53887b107da3e64a4c841b153e0bc4a29887710f62ffc4408b6f0f3a0e343638d7e901f01643a585430122023c14d8b0d160201f49fa88f1160e18cc55986b9158a29c44078ae30932261454f8b71a8a62dc469949858122023c4789121211e17cc91485ef19221df49ce8e17130932463b787670d72190c3349223050649749b283e50b424d142eb480f95662b143d485db0b4e1ec41f6841f067a3c8c52b81d32036011444d87cf027e04f40e580a90c46045440788f891e31cfc1de87b0853701643da807d053643f402c8c910d7223c48d7900780b2324435c8767240e19043219121269a105c0089006a35f016403e86b90536324487e88f1214343f402c8767240e190432193bd288e022a478c63f0e7e1c148918e730dce343413e91af269a49e400880a5218e1e044638031127223c444a8945093208c44a8894924c62dbc59d81b51a661a3431bc7750c6e428474085531bb94d3620c94a1010d46be5b3802ea1fb01643da805925ea43f464886b9240e190c9de9121235e523420b8419200d4bd638d8c6302e24efa8d7c05921fa190432193bd291a022a87ec63f0e7e1c14373901584ea50ba686c63f29250a6e02c87b500b20a6c8904d0b843e48a4a484bb18a6217b2516d017078247421dec73f0e0a2dca14dc3ed00fa1ae49fa80590ece1d846858781129625444aa8bdf17fe30d445f8b6f0fae35845b98a2d137227f451c8b03156a2c2456b8a7327b618cc964841d08362ee42a183bd151640a42d4849921ee184c80a8b210fce0b7c13089871a020edc14d43bd99c60ef47b78f69040e3e32516c05900fa4fd43b387611a161ae45b983ed284a43f451680910562106c3c0894b17fe35844a88b6f117e2f7c971879b0f2e0a6471f86f70c663efc97a83b30f02252459d894b17fe179468691af0efa0404173834b22e928b687e8d0b00b201f49fa87670ec21ae45b994250f02252c5ff8d6112a222fc81485a9145a1e044a88b6f117e252c5ff8bdf25c61e6c3cb849917620ecc14c8e3f0dee18cc6408fbf0d161cb4395934d083a0bf43be866927fa179a87ecd0b00b201f49fa87670ec21ae45b994250f02252c5ff8d6112a22dbc45f8bdf25c61e6c3cb82991c7e1bdc3198fbf21fa0244158841b26ae4bd62d48a2d093231fc5d8868b0e56184c97a92faa6af0ecc3c089491676252c5ff83ed1a1a1df4173830322ea4d5c1a585ed020246ba686c77b0c82190c3348431276e343419c50fd80fa1ae402c8d0b0f0225445b786331f7e252c5ff8d61117e2f7c3b0876d205216a4516849918fe2ec4345872d0e5643f49a6c41f25f6069497ad0f5169943f620e82fd0efa19043218669097a281c9d5949b0abd) (ReplayFast.packedGroup 6 0x349a030c4bf03c201844f58afb261a18ac55a8371154229cca29823110f62dbc2f3868b091e4db24f5c4bf03c2018471089eb26b651344b387d712c221e451b85b50202356c53c90251e0a275a4f5c9eb15b138861b8837529de179c2e185d10b6912fe0f084bf28712d1e42c9114897f53e41b8837527b907860f084bf168e2abc5818ad1160a4fb49718a8505d6446c5ff8a531faa171c693cfad1535310ea838a8c968f12fc0f08791168e2ad456b8b1127d22a2c7c38c8b14b12d1e25f81e1168e2adc56c8a8d05d6446c52d8fd50b8e2a8c7d191550b692d1e25f81e100c21e444f58793146f51344b08cc50b86171c6398f91168e27445068a7914f60fd471049eb954e267450e89e1159e29f417583f50bce056462192ab1102219437d86fd12da259c69344bfa872018c0f0879113d612fc3c949eb956e2bf47d28a8d05d6319c31590a8897f53fc25f85cf1f2218ac51b94fa83c301840f08b050c2227ac56f41e180c227ac0f04cab81f60cd419b93251fb5280e154807293d71e443c985c70b8627aca7741e180c601843c8879303c24f744f5c5e701f64fea0f0d4ff0b9e12fc4de8a01147a2adc57e8ae71f4a2b24a7e83bb0c5612640f083ed220912fe9eb84e681f702f40c880fa80c301843c89439191a12fc3c983752a1112fe2e3950880c301843c884bf0b6a16cc3c98101091e27ac55b8aad1406356c53c4a0386e2298454783fb0462534c62549eb80a201843c884bf0f2616cc695920f0caa0dc49ab8e63094e32ac84d87690eca14dc302819f2756265c1028e7d03ee1b9ca3284ed12c2256c40a887917ae46bc5c09492897f0184695920f0f1e170c2e384bf154e2ad45568aa5243a362c55886ef13d62d1c53c49eba5023aa44778303066a1df4a0c949526d112fe02880610b8e170c3c78d2b241e12fc4f58a03162226f45008a3d15fa3e8c5648e2187760782501c0610b8e0fd45018afb27523fec5284a039a56483c030878f0b86171c4f58e2114054e860e983f5113623fc4b78d490872185431386171bc20edc1dc82b90aca2d32501c5c30f1e280c9fb4e219a56483c030878f0b860fd425f83bb181a386c4b0895b0e52331443f8c7316da0e3c0ac8e211d5217b448585190b76506401e8303132d38869b289f5146207825b6c2e70eee2db419a49eb85fa0cd40cf80fb00324a1c09289eb09762e8c16993a0897f01842e1878f14063882030c0610f2212fc9ee879306e253e602884e726b54f76a7d94f929f912fe03094fb097e0dd402844bf8f221e4a030c78f097e53eca7f806127ba3e443158a37946e2c4452d8a8d2a030bac88d4a37aa020bac51b8062aa03184453f53dd9a56483c17e83350666067c9ee80fa897f53ec2e794ff00c25404173877705d612fca86ca7f2a17184454644bf8b9e34ac9078335066603240a1819f01ce162c5d18605198a07c429d8961007e018c25f84eca7af52f49eb92ecaa0f446c52d4d5ba672014455a944d07922584662886d223e291c7ea8dab1ab60c5a5a3cb47154e2ad45239505a89a4736627911e968f541c8e68b1127d22d1a8e6c2eb289a25846628c73223627245248a05239a296a51bd44d12c221642b88a36aa0353fca8294ff00c60fd4a805509955e2c0c58293ed14a63fec971550795ae2b645258a7d289a344c81b4061a87253f403085cf29f153f65888afd15463e94a7e54f980c60fd4606861112ce3ebc5264061a9fe50e4a7c82f100c2541657e8fa51592540e315846b10b50186a1c94ff29f20bc41fa80612a0352f4976862b08d6216c1dd8571134228844f281e0a9ff288c56c54fd981a18ac17890a8a9f7139c55b54f9954653de3088a94a36f00648db85eca9eb04948b64665a7ea19927c8caad15062bf45678f9114a1216e42d85888f2301643dc8790a9e733146ac466586e219947064831841620c25fccbf9137553c600888f6a927524c57e54ef8bce1794485936ca9db1b742f2877d12161934a75c5bb250e00f2334cbd70cd153a655a8ad71622504e52c8a8b28234fa47c353698c9a47ec2dd84310aba5042753c6431d4d483610f92b5241a19ea4bdc0870116022469844bf92f6401c25f4669a8262bf2332c6690cca4da2a73d4191395531e2358ac8a7fb0a941538338a20b303c08093fc9e7f004479f4cb9840a03249a8479180b21af43db9105160a1e44a6392ea8f23441402c87b7191a441465c80590d6e1af43c8805929cb1edca1cd2eb1609441665c80590f6e1af44ff86b728722b2455b94e5298e2b9c24c935b15ce29d471f8aa3224a36c4178823114b6246c0859104a9cb016435b87b728722bf435e8ac915b218ac5888ab714ea539454682eb078235daa72c0590f6e50e458886b7156e1af456494e512c23032a72cad915fa11ac53a8cc510f21644a2980c927f62a8aa1cc0590d7a50e4a7294c700c15396a1c80590d6e1af455a8cb90f6e01440308791a6ae1e445015439997201643db86bd2872531c35b86bd09ce27fc0288e3f224a536e3088a67152a293481294d1984a514a892c0f506ea17348924d7d9afa0d3aa63c5bf26ad478e67e810b29a223b262bc46b18ae0b9c42b890711b22e648f1858c98af11ac19a83330192081462b547583e200faa1cc0590d6e1af43c5935725da1af427394bd27af0eec1fa86111342)) (q (ReplayFast.packedGroup 6 0x1792693c80f14e10fa6617806115aa2acc571857115122c044fc89b50f2a3034307861312c225943c88cc51af23dac3e88d5d1ab20be417b82f108b6032454f949b15f20fa422d8a35136a2b8c56a8d2714e22b1424c9432a08318fc8204d2786de295c2ea804d03a613e42b0862687d30b9c5b6920d07d2064c693549b981a25943e88961198a256c773846b08ca15043ff88cd0ace189c0e981d101bd5256662858aa9271edca7d5465a80a38faa31cbdf17fe228c6db8b6ca8b307c4123541386ea078635e81e0a80f089c70c54018f6a2c329fbc8d50dcd28ae3db8a2aa6d336f458449398022005400989389def367418c820b1ded4d7e31f870526394c8606e858a985f0c44617531f8a264c7a91ec01724794b2600b92c8a33715cc2f050638096466a470c03720c51fce98988e08cc7154c3f9406b8cc601aa762c1791d89428e04d90a2a0a30bac828523da47a06026cac6511b294b2618494f4a19f0094867528185fe4c826b3c6491acd49de6379276a43308c490c4e8585fe3a12732c0711cc949662cc9462a49f18cc96451e78036479a916c6b324591efe17487bea43f17cca6f520f80da5322805c7572015481e1759406a35f4e1c36e519b855a49626a8c6491aa141be2e0906e9d8f090c7634ebd8c9a3af28c3c37f280145ae3219206a20f02448cd45238a46441a868c59922d5283e31e8a0ea0230bfc8c34b41889e2d02025c2ad00953fe617590a91b793ede1f981cd21a13d0604c809b087520be3868fb68a0f20bc30785069a1b18ac8804c2f985e343455486110f6a2ada75bc72d046e4c2a686d24f185d10de1708436985f01847fc8c2f00c23fe47a08eb6985f018461791ae99ab1c146864c2fa35a1b043c882eb076a33543c2901112962c0c4dc89fd14722b946198bdf186a15c467183191ece081406a920f185e2bea907cee7246a3cbca274cd585d61e445808ae3161a15c46de8cd512c2116c7b586290c56410457c51af95aa435e56b8cdd14f93fe6a2c8ab29e8304cc0308ff91e814156854944c9ff346b41758ff920222c0c572935f16113fe61758b0115c62c34583857127ee36f27a0cad515ae2b444ce8a1d159629f4569878521ae0eec175894b0dee1be45ff8c351fe20f0c18c857d1ff13ade75b90551e8246b65448fe9a84a2a2a75bcad515ae267450e89e1159629f45258ad3260e1e1486b83bb21a6074c175894b12aa1bdc37c83f117fe30d445187d70786487c2bd843b0fce3fa475b4f4185d63d0282aca5714b240445214f41a2360ed482a8b0c9d2718fc3868c3b0ced35f61fa8de11e8235b2648c5b51d2616ea478c0c122d920c64b78cc516d90e0e2e185b5070616ca030c7b900c112fe81a8c251bf5025640e816080c323c43c7883106e2025403087910f6e3244a32879100c20254478878f19221edc2da810110620dd41b88d7d097d32466488918897f12fc4784d7da35a2adc5588a8f14c20fec1188d7d1cfd46b65e9920f22c33034689902497a7296c7d18aa314ea534480d483191e20254418878f26ad20c604a85c30b66129c03087910f6e2464418930c923316d431f87050efa19dc06181f51d1520c604a85b5020224647ea8bd31d6a00044188aa692334d6c75a805112322a3a5e9d16115b123c63db88f1012a01843c887930b8e3a849408bd3156a2c449a48de112de21e49b48b03220b2a84a298a7297a71e4403080950f26171c75088f10f6e4a04882936917a544163c880950f26171c3db95090f22018404a87930b8e3a844789281220a4da48d691af184a510a907ca55235b1ca470d51058f2202543c985c711e21edc52d8c0d12ce1f5c6889369154537f60e988f291e3025403087910f26171c75091050f6e23c48b0883128262ad2418c83122c251344b0895b12ce33145eb87d728861ca46fe8e1b223e291a8b0ca8d16222adca808a5aa20b025403087910f26171c7508ad7154e2b4452583bb03a61edc56c88f107ea23cc569503d843a45827d4c53b0ce923c631f87050cea19dc9b5903c812b02542e7c7b700c50256a7287b729f61e4403085cf235a4a043db809506e20bf43c985d329fe23c457393cb1c3523c63c888f10c82190c6938fa90f36483c9db4fa992c244146628b6d1aba3564992819308b60324906807291e315c47d4949b137a28f45648b0b14ea303424c863312c244146628d7905f235745da88f0812b0254a7f52818c7e1c1433a867726d6087c10e91da812b4a0404a8c0d152a258443c945314cd4a0631f9280a41f0ecc0738334812b30344b0920f198a1c1404a53f78c6642a29eec21d171d4f5ea0a88d50dd54aae0b780c68b9f1edca7d8791235a173c8d692ab06e24da617e8cab1a4f349c2f352ab80c21edc8d692810c7e32443be94db22214a06606920f92b644145eb82f129362a8a2e7c5cf138546b63db94fb22ab1edc028510592c2256c5eb949b1f4a2c2c31988589ff729347edc61114b506161ba818499ab3354a264f91a1421ec273ed41d15962a4c525901b1c4330943e0c2f10f81356e4b387d71a21349e2f68d2b0a62483c8d68604946f0aa490785e690632abc5688a852a02294a221c443106101863db806093d70bc480d8a44897f27aca1c41e18b9e1e4a030c1e1097e01844f5cb03160a4fb4971950917fe3f542e383751b56) (ReplayFast.packedGroup 6 0x2d3a9e5d3710fb14cfe57f87e514dd03fe0bc8fd5024a104406383ab033a03fa620cc41198d452e2d985b508a644762e885ec9b8716cc48585e49b470ab41f54c2f807a00fc1b44b45a2964f42450c5e50bda0bee0b8860480d71edc0354117a67e534493c406b80d62b7c565877f07d22d1417f8ae705f62b849e586330f722b9408b8add1a5e1bc44b1895b1b16248c5eb8abb0d9e1eb412e83ed07f652841d88a9502ee0dc460781e10255045e0358acb0f722b9457382fb15c22b7c31989e5144226845a28117152a0fec73f896f12da331443c8d7917fe43743cb91530dee1be43f48ce114ce08c48c58c290f8a3cdc21f858885f701ac5738adf1596279451089a1168a1ee457282fb15ba18ac71f8a9514ce519c3f2946910771ccc39a866587f6185c59091a70fce259c0e883cd11410d4e66288590b120bd4179911c85f701ac3bf83e9168a1ee431f86b719aa53d438282032a22543c33b927905f6007441d832d1d890bee23c93d3276101ae61787b706a62d143dc86650efe0fa417f82fb2872544c2b892e91b860dd447395171b461e5c4b08815198a23a46ae8ee71ab2400423280ad0c2228f453a8a5b01b201aaa89cb112692544a473d2ed15f90bee5a287b90cca0d4c3bf83e905fe0dfc1b8833d2a2a15c497483112a32018c6d1879728c625844738cc5200230446ae8d5908ca032405689cb03ba0bea6e1d2e92a2a5464031879712c220546628d590192370c19b551980c6545e3088ebaaa2b184457e53c185ea1f12969c32f075d19963bf83e9168a080c3db866484070bfc326827d2a224b4c3a0801302ee0ebc10191628ccb2d143bf83e905fe19949e08f4582f22fd47a285ecaa272c0c57d8b1114e61f94550483b811e3b14197883b1a2954463a1827b25a5536e0e98a5aa7833a8c5f0893d0112021c9fa533f9ffe004c99194daa27b0c3c11182a91a293d162889162907705e417f883b294217b41cc8511227a0cd21a9c7b706a5395e38c8e568ccb1dfc1f48db916890d4e3bf83e9168a19947a286b7022e0d4c32194470c86190499f435385fe543c9e0801b043a2e4403793ab07ae05c41a98c1904ee109c047851d26314f06a8793c12a19543e036821f172154368b1807302e24a029e0c7190cea184429784790a76466449e41178d6e1dfc1f482ff06e240f43c988bd022e174c9e0821f22da4cbc24553c78ada13ca9e0d1650e3211fc71941178d6e0dc481e88bd05fe045c8b64f458efe0fa45a2866505fe18fc7a286b719aa53d438290eb0cee087410f93c1276201cc9e98427010e03ac76253c18a2211e429d9199267f184449e512b86ea423617f916322ca0cd410f80f100e53d1631f8371207e3a8c35b903d267d199617f83d90f663f6c332908d0f4617d42fb8b5327823d148b281791a2a1e3460b826d278e19f2846c725211a301a332cfdb07b20bfc1b88665207a0ccc9e08c0702e23a127edc63f0e1a4f0433d80830ced2d163db8fdb159629fc56f8b450efe0fa457387b915ca319c1e48961198a21b488f8a4d22561c9c9e5863f0d6e53d43828e8d0cee2c6c24282050faa367454a512b95ca2b2c6338961198a447c526895b17ae1eb41f683fb29422a54182837322560d9a8a5c5e3075944ae24588bc9fb73f6c3db861116093f6e3db8fda9bff019400a8c6f218e44ac6ff5147a2961ce27edcc2f168a3f6c3dc85712a1a184454683c90d6e543c1748c6712c233144368d5d1b3a116c8a3550f947a28042b8950712c233144748d5d223e3f442a9861308b6296ca7a94fd1616126439681110b6154365a28fdb0f721c9c58886b72692347e31f87051a3d48ee91d86ecaa1342441404fdb8f6e542c7ed87b912c21844a83cc67162154061828364a9fb2b243ea8aa29c17126c70554e58fb63384024820d04b5451e10291470cf1045e08b848a9fb71edca858c2f0f6e2d147ed94fd198a30446ae8fd108b65394a7ac6b7208153961e48d7929ca1e6c3ea89670fae3d043088a7529ea2a8a7edcc2f198a1edc7ed94fd8f72018aa7acd791d0621e4118912f0d1a3ef4a78c3f7093953963088ac919022c2a7edd11f1fb530be3db8c2e9ad335a481f54df8832536a805d4d329b63cfc7ffd00b061a05e47ff54db82ee0504a6854d3882e4c8c20c801529e15346046934d293714641f3500b8eae09ec805864b250b14643764bef882e4a125a2c7b916892f8628b87411d462e340454b47860a2f841b64b458f6e54343db80630f6e526ca6894d3134228844f28adf15ba319c315896112b62054662887917ae447c5268b47152a0dcc0f08abb08d6362c5f7865f0dfa2d125a3c2e907f62d1c30b834b0f5a306c05a8eeca9a71edc308949a968f0ba45a354d18f6e288ca4dcb0515fa18aca4d54c9a5fe0c5aa4dcad91f4a319c4b08cc510b24b9c88f82e908d6296c5518ac91d2b0dcc0f04bb38a2e2ecc74a54339f4a2c445518ebb05d235c29fac61124f142a604681770bce17b42988e9f1a5618141d7819f1d8a3a4c28e801b05013a4e28c827d010d30be3088ad88f3342a43cc47fb97be2ffc3fd8d5c87d30184a168061185e2a2458083e90c5218ac3198af9160e3a4c70694329d271c3461d8e9327ea19eaa19cab3161a5006606896110f2349a1f4c06107d2500268dc1d30f82346c014520d8ab2))) (q (q (ReplayFast.packedGroup 6 0x2bf43169432970f1eb45c392ed12de25b42b8885921c651f25d9c6b10ebe19d2275c7b900c21ac45d9806109d62e0a99ac6050502068468a52e38a2e1d445c650a98ab615646a84ddb84e20eba5d8cbb11bb537c66dc90a889d705dc2754b83a23602045c186a089d701846dc85e70bda3a7c29885190c0a00fc0cf830d10763b121f3c6cd09d61eb211fc0610d621ee4a5083e7257e2e94995823e87cf1ee4a5080610d624b4c1f387470d3e12cc6f8808aa5a7191c71ac649271e24f21f3c7b929420184358823f00360c2c659801302ee42441d583b103e607e435284b907ce06842f343e787d638641f3837517e704b40ed81c487cf078471a423f8f72528403086b1047e00fc5f992d308a60f9c2f6874902e21a8430282c70a7e14dc3b8403f807e01043524bf38bca179c0bb911b08a6010211fd4a1047e1cf472089df02e22fca969c7b91a56018435886a50d3e1d2451d828102ee36e4a4b4b2789662c9a964c0150026109295fc6470c921092949ca8305d22a6211fd4a1179625e400a801300824a4c11f51cd8952479a5a2c5f5248e2d4c2fb871304ea2d125bec77d1f862df438a87a6a2371a9451d869ea20b156c2ac869ea1d71a842ae86a4a0fb17b40bc83a31ce61df2560d36515813f3e2ac84ee9f7318cc3674f459076345418580889dd70ba47754e738c82190c0454c65861a3192700c3fb1d91372e15383ae9b470b9414e82a707512e1e5708a7f15ba2e1c5724d898546368c1d74d8380363c5265ec7050c7e43aa648cbf50cea14cc0394bfda9962a525fac679055619d25e9c2e9222d2f2e5a78177294205040434b4f811a023ca4d40618f6e01825a3d35915a128fe4d889f514622d32450c9a913da28a45a64425808200f42dd406b884a50f2030c06b00c10e069718b02840f2f4c55b40ffa20a2ad2035c0ff0d7a01ac2e18793040e0e0417f865506ea1df44508b4f094e452c17f877d20623d1402048a186ea170c31f914a8703081c07f806b0b861af43c98377070228fc4504a41a8e62b3a450c5c30d7a1e4c3dc8c3f0b6a16cc0a384ab094e3de42b6851d114128fe2e1848c9077535c1d744db96062a2c539907d154112362da85b30232129c2458df11d150e0603580ff0b861af43c9820706ee1ee49e19031187e16d41c0827e840f01ac07f85c30d7a1e4c3dc8305117a0dc492a820709b62d3c9d384ab094e0104246820107523a7c2f28c3f0a3a14b47bc44db8c860e0a103c06b20620e0a07fc7b91076136c03580ff040e0bfc3be8a3f00d64e9c10382ff0efa4474520864f03ee3622520c45708aa4db251fc6430c8201ac6c18041271524a65818a7326922c245508d7f07f64dc241dc06b2a4a03fa26dc06b01fe081c17f877d0c521ee42e383750f261adca929513266a387ca398e1f09b611ac41d945b15fd20ee70f84db2a46362ca3486f10dfa26c44fa8a3110764cfa26dcac126ca298c3f28a90840f0bfc3be8fd506e24b241a381f7185e19049fd830f01f64b4a07fc7b900d603fc5888ad914ea2a341038fd514b64734a83420796220f245828ac9147a28044de8ad9154608c41748fcf15fa136c58586330f36445c4b080d501ba331443688791af236742228fbd249e35fc10383f90e563eca07fc7b9125228fc07f951517ea549c1fd8a41150a29749de8a8704621eb46bd8d3a948331dc5298a412952295207fca3f12521ee40358305117a2ff45688ad31496299455c8ad714fa074c1e488f307da2f2c6488179024a03fc5a34bcb95ae0f244f08a1d133a2b3c3cd821117953246320864312892ff60358bfd197a2a1453d8a87243a2a0c3208643126605e40928c910bd932f6035862918ee319c5298a5512c2547c3948d790d0e123c9ea4bfd860a01ac5398ac726923ee452c80450c82190ca688941102205e409280ff17ae38045a34a3f925201ac7ea8a3f17eb2b445698a65152652a453e4a3f8f7224a40358fd52a2a171ca7785b30b6a34ac247890b020204642f6817100e614fc29d8a3f1b96546c5fe895b150a486452e4a3f8d6e122c33a492989b61ee495f8fb917ea01ac26d87b912523ee4a778e9f2236549c51f8a8514f632f46c586ef1ce528fe1748c77079228fc5298fcf149124a67dc892917eb267450e89e1159e292c55c8a7d26e6278a494c06b060a3a8c45e903129da3a7c5fa8cbd18ee24a27dccad714b23ee45458afb14e62b1c3bb800ea57f1ee403590311faa4afaa8dca991522297c53b951b08d608441e4908512c14afe03585c729de16cc2da8d2b1216046408e92bf007a17b4325817125a954a63788a86aa4f29dc63b8a44a6db4db42f6552585fe3a8c754877d1e8a2f840448087005d2ff617483c907f62ff47d6552395322a447648d8aaa432ffc6e54cbda062404465e8932a0630c2c818511b9532294488d8a82963b2c743304dcb8f2e319c6e586f11505547e5248a55243a2942621cc431519534652c8a8b03a6036c09f514b8b6616d48a584ab29a14f0e2e194f518fa11d49e1511d8b6616d4485911c89b718fca7a870526d6136c2f6511b85d2446aa8ecc630ce9546e550951998ce29daa8bccf514f9360e0358d8329dd54565848a8b160629cca548aa0aa230a041d654d18ba2369e2f68da70bcd310e1748c42a8732f642dd53d383fa0db25a7c4f508a2) (ReplayFast.packedGroup 6 0x3b2c2a1850900e60a1497481e89d97004c76551bd8e9646f40098f3f1772245477f893aa53b301c03987a7055219da837c5e501223894678c08d1d362dde3a684170f612cf6171952a926752442d1859b0bca175c07980e91922190432188ef253a24ca4e9c78116ee318248ccb3d0f01238639588e08f3b168c2cd85d701e603a463192230ce90aae6788afe85072bfc5708ac3284229ba059c30b002609dc99183a881030a0c04092b9016646bc3ce82ab0d560ef42c989188f3b0a0c04086450cce1ed495c80b3235e0fb43a787b727d61e742f992291c823dc498e842524ee378c20e81bd06f241bc86d8af9161a29c455989d31511436e3c08839929625545ff87d7240251343f1cab5206a2a2a3ced08f25710aae95c8645165e179c84781c10b562e0a059c74f0c8a4dc40598b6724ed020614180810c7a1d1435587b1174a526c5c140818e8a1ec4040808d0f39020614187e30e8a1ec486d85ef24521ed43db928724ee15bc040883905924afc3b882ab055a36649f85287812212dca889287215120e62f780810c8e1a4428e91fc81031ec404085f30d5212d441c8da6a1b74cf43f1c2830e8a1ec41f687b70f6a4dc4a558b6724ee12dc2dd85b3020217042e891f70bce4efc2f795230fc61e0c4a5894917fe2cec8e59291151633d4550505395f62a2c86d8a72873705d46d3428385061d3c322839b257246bc33384b9133e1a7c04082d30ece070420e86e7277e09cc122435d8e9e19141ae85190972267c16687670dcd0d763228ea485070e6c14190530c7a1df43a287b129361a841ae9514a0a70a0c82994ed27d61d1465650538e8a4fe42f885ef0f6e0a0c1cd87b129364fc48299515083642a491755158f625444a8a86471705414e00c90532a294fc688793f0aa2b1ec420f951105a612e4353549b811e547a9fcc39b267b1794774908f21751dbe3238649010d0a0e35582828cdf2b943e08aa08b5719bc04143e58bca02440468e251d350a0e1cd87b70e8a1ed4890876f0ece020c84785f3245217bc2d5879d1a62107c8549053002e0f941415053a42603bc829479d811e070420e95148b5744841f6879d267a2b8c5838af9161a549c5598a9f0c5a34bc17889611ae221e42d5834aa67b1e044a5894917fe2cec2768ae516122bec55a8aa10c5a0bc49fc834aa65b34d455852f7a11e1ec2904cbff11022cac4efcd6d15690e6ea4d87b72a661d143559371295644843da83ed08321d9c04189df245217bc1428b27241218a4324839b0bc61474a58854325ee07a43f152f781de548a0f4c78112922cec4a58bff1866472c0f49291a65a497697b8d2f150d07a64dc8a3913fa2a845728ac715f62a2c5398fbd1f0a197c0f4912f045a11a45a651cb8f362a8457d8a8b1f0a269a1cdc6910c521db435585ed0abe05e41cd83a51e7e2ee4a4c84df24ba1bc48e552098e8a54cc890841926e252ac04f92090ab21aa46b38244a41354cc99e9120964f191c593801493bf1d9c04186ab0bca179c5b19491274605c41cd83a513be192426f920911ee250449986f11889277e9d1809f13be1564284929100e651d492e55359e7e2ee468b893aaa5f18f423d92e52a5e1df2a99d37129561d143d88419245e4db4917932b2a614bde69792f6aa63022c0bc85ed0ab20914353536d8c8e4db2a55d371067a499420a83050eb252ac6ff552f861a00faa96d1050c924ebaa95c56f0ee1549e5838af90de22c32a07cafb265a503a765cbb9202e0f247655525a3f614746d3806f1a49526e5ac874f0c8a40c47ff830d272a526c4ef552385fe44fc1ea829f075d547e3d881c11b4e17b4a8dc453195954566d385ed0036191c2299112aa231d647c8534d80320c340bc934d025e2d8c2ca80c6a68310640bb8bf285070a0c9a050a99a964e8c85494b0aa13074c52354ef87922f4a824c3c916560ba482454ed889a4faa9cac7550a2e02cc2f6864b2729535e0088015007548960eb81972449534631f8feaa5e703a42d04b158b9a45f407a837525e617341ba8b1501061e4a18ec31d0f8138867108d10a997356c87654739b5625844b3886d0fae51cc69144bf956a2a8452c8a8b097e2b92a4bcee90dd23ba433586ec9b5b36b43bb842c984b2d7c612901aa903294454c8aad1a362b72a3ec66b010551ce1e483169b5b1264118810b1b5a34caa2dd1050bd950f625c911a890b2e3c78a822100e21212969c06125a6020a936d26d139550ce28c8d4a8ea71d4c37650078bda17940ca9006a78705dc20c808d05960bfc2f38bb31a5654429c7c7b7047d27161ba89c4a717113478a5373a576075a9b8c41722ed4db63ac84b30d3d2d4e5a98e9ea6cb109c1655359811a021c18682caa67f32cc009533587f62a82969c53d29010b2ea8483b0858f0b2c16386a0a4832a0c74ecadd153237ec5284df187f60ffc4ea807e976309d438586e6847f01843dc823f0c9219145d8817916c613ac2f68d2b0122142499a4bb1a57e4b4a275c17917622d8a11fc0610d6208fc2758cb31be2023c92090ea9be3018435884eb06161ee411f8df117052ece74f85e6970f01bc74e44eb80c21ac42758747220a1a7c2f684b3272913ae3dc823f00c21ac45c181c3082605dc27583ed1b7237c49cb85ed05ce0c3427d808708a61a7c2dd872729fe2ecc5c38a8d1616)) (q (ReplayFast.packedGroup 6 0x27e44da8a8913ee0bac4b28967222e1f443eb80d70c4e40d47b785630aca161a060c7b701024d5c2e08a570bca179c48581590b7617440df80c1266e49c44df87b107da0d641af833508874d9c7d58d4487cb0a0c2d387b700ce1ed45868081160e16142ed805907ca48a42f79075215a2be4a9384431a5e0bfc4b0877d102a464c5c092b1040a44742ca913e88872a7c5868b010c6627e44da8a8926c2319c4b0881510da0ba45e983171ae228cc057844287cb02042f285e716c6370c48581770b8216ec2e8927124c90a0e04087b700ce1ed402c8ac516022b8c24c8b0d160e18cc1418ab30af60f942f99229050a1e74631821f0cfa116c41b889b11e22a7c9098a5714e2406c02283ed09a21ec445c8727166123c65b88a70906f2acc580849910f21fd4693921314ae3d4c538479d86222c3455983bb158a2c045718b07146a27e457c952709da20dc9938967153e2dbc3eb9213290e295c39381d323ad0f9604087b70bca179ca4883e524b23ba4712859f011e175c9ec8ea7083e4d4c1b782fd11e115ee3db806705062acc04087b515c62c1c5868b010c662b1451a89f9136a176c54482eb0f3a48a44fb9055050a25844ad89670af615f46bc887f0fae184c24c863318fe1a2c393872d0e56287c3d8807f0fd60fb4431882305c253023cec7b700ce0a0c3da8b0d01022b8c5838b010c66179c0ac8ab315120bac1dd8a3513f226d44fb905512b615ec2be887f240e4d9c13182651a0a4032141c0670f6e02043da805915c62c345808b07158a28d44fc82830be648a42f7828520ea2a7c3ce8311106e2be4a87948d244520de24c8d2f12c220546bc8b81290e312c309872d0e563ec441b8b208f3b2c1c5868633146a26d4544936118ce0ba45e9896110b202bc43688791af215ec6ce912f040a1e7457c92f5172237ec911479d8932521c625872b16490a0e1bf80670f6e02043da805915c62c1c5868b010c662b1451a89f90bca179c5b184fb02e205dc8de879d29222be4a938a8916ee2caca4c94b512c2258c2a1874b275e21e46bc892324ca077463f86d1153e1cb4133912f1eb9019e14180811ce24d5c2e080670f222e9c91482850be2342c58189b9147227f45638b09156a2964319878903a625444a9895516de30ac3e887d70c4e151c2b28f3f0d0e1c9c39687b107da10d421c83b90fce217c9998b209e7f123c26494389ce30a0c5d382ff0efa019c2f79163245202043db805920ea42b48c992b1223a16546e94ba780ce17c414185a724520a1404087a90bb63cfc9ab85c1284a26e451c8ac715162ad452c83b505d61e140e98ba712a6255406b87d10fae189c7b785470aca39c43114f3f8f6e019c14185ef2452020402c8f3f267a42b697a92e51bf61094320847b17e93cfe03392290be241d479f8b08a0eb10549914f3f8f0e25445b780810f6e3cfc7d0c3ed1b893cfe5508081160618cc470c7b10e4e35fc53942ab8ebe1ec2141c2ab01020a0c3c8806711c2342e66c89fb8bde48a42f984ed0f36543c10f86430c820ecc6cc897a91c3020403392290be20a0c155828516062b1c584863315ca126455a89fd147226e43c0894b12a2254c5ff8b6f0fa231fc34586130e4e1cb439594e10fe22a8490987b124020fb40e9939b0c4e0ee42b28ce08557019c2f882830102509458189b914722b945638b0915162ad431987850932252c4a8895516de1f5c640868b0e5a2382141c0670bde48a42f987b70506164c2cc82ab05fe458c7329523066a106420a92cd03ae27fca3f42ab80ce0a0c3db85f10bde48a4040805913f60fb420a82ab0f0a4bd423d894b129207a45ff8b3b1a1642b46fdc17909d646dc2f685550ee20a741538d149a172b945508a8b128237ec67a830d02f22964080808493f702043db805929424c8c155878525ea11ec4a58bff03d241d2141c7b700ce17c42f792290be6020402c8fa107da105c20c841513f60a0c97a8d0b0cf90a0e3c292e9050a252c4a88bff16de4fc49fc8f3f25d20a0c54e4f3f8f3634bc3cb83cd15ba2afc79f86f70c2632042a1872d11414fe657f8d2f15e94fc65818ae5158e2a8424c8d3314e527ee04087b700b20aac97a8bf50cfa19044fd829f1a2a190c4b542ab85561e127d0c0810f6e0164a5093231f420bfc8b183a9053e48fa991c33d060a4994848874d0e9605dc6ff4fa19f421e12155c2ab26464cf63c2952112954c8e97489491676252c58189b914722b945638b0915422a2c57d872b225e1264174941f1c853e864a58bff0f621c9c1558bf525ca190483a42ab92a22dbc4a58bff20de0aac7d08ae11586521c57b506f96062b945638c811611019e04085e50bce242c83780671b8616ec2e080c1037e31bc2e89271275e499474d902f1dd124ce4ff814c80cf019c3db85e5126649647748e250b3e175c99193d9214238343369344a647019c49987b50bce05649ec83ed0f0a252c5ff8881289a4a964ef8a8a977f2efc4ef49338f6e1ed4a48808100b2019c49992a523df1e144a58bff09d9019e04087b700b2179c2f2817100ce46f6774935528de318c0f4c643043619da033c5e520de179c0bb93a302e22d8c04087b700b21ed4a4881e90b4632440648e730c86405c5dc806723dd07a63db87b52922179483785e702ee4e8c0b88b63010246f493287b107da) (q (ReplayFast.packedGroup 6 0xab420d935d1a621374274939d0abe443c2f1923121520d8c04242ada142549496b427182a2028c3da80670f6e179c0ac827127b20fb4156839b0435110e17287708737120468f8784855b2efc586427180ce054405192590f85028e033815108e612043da87b701464ddc3a6874b0bda13ac0bb8eca8147019c0a8847d08e6120422d87b70f6a3eac93282710be648a42cc8b6707364b5c97c87b107da105c156926500ce028c91786492a610e6e93287b500ce1ec420b8c6f20e64b34098830d1b1237ea138d26500ce0544240845b0f6e1ed47d585e50bce2d8c712952d02ee05c483992cd07363d3c13883ed055b4b6c9748783129625244a98c33167630ac92093bb27e628cc5e78a8727ca0c548914271a8de4d54138830b00ce0ea415682a723ad0e6e96b80c925de41243c1894b186630d46ca91b682a3054470e87b700ce3eac90985f3245217bc2218c6303d22fd433e8641054a25ec1cd874b0ad61dc21cdc39b1a61110e0a887b50f6e110c6574e278b7a024a221c15108861edc3da8d1387da347c3c289f795122acc5868a5713ee344c81a4d1f929625545ff87d7240213b43f14443a42617bc91485f302a21edc0338fab0886318c0f48bf5200e19044bd4caf92d61ec2221c1510f6e1ed4221896b8e8a443a221c067242617bc2f981511c3a1edc7d587b50886526c88744a59d8217b2221c0670b9634c47ad90071a95086e9b0844314ad05460a887b700ce3eac97a904501a219f462992290bde0a7c154821b0ef6190483a8dfb07520fb44b541519c3a1edc0338fab0f6a054490985f3245241d497c8b9b094a1d2c9a08fce894b1edc0338fab242648a483a8b9b02a238743da8b6709492e6e3da80671a3e2e6a252d2291f563f3c2b5804d09e612b42528041061609c46578a8915f22c34a939361153e2c047138a70995f1e0c4a58bff24420ecc9488fa1075105463db80671f56172c5cd815102ee2d9c2f68ec10eca13ba5cdc4eb02f23d6c2f6415180ce1edc7d58e1d0b9632bc91490750be61ed42e581d71f9e15ac277848f095a2e6c8398379019204c40a84b9ba5d241243c2894b17fe30d48db925d15162c0c7c28a7317362a827e7c0151d9532be2f285e716c605dc9d18f5b0026147402094d70ada32ba7adc56b1f9d38763db87b500ce3eac048808d0e9a484c2f9922916ee40a493880191c3a369c0ac933725ae4be49038c631eb619f410293db28e65132903c66f240d4be603385bd22954b5e0eb85cb237949c65bb92130bde17cc04680910f6e019c7d58d4b0a3a115c64887b700ce3eac3a68091242617bc0468b771a9614742f9817b1d8232b43da910e8cdf1e0c4a5894917fe2cec90084ed0cdd48863c1894b17fe472a824ca89161a549c8248a9ea427411403342a385461dc27d5c6b300b13d9610f867c863b2acc5868ae3153e295c18e84ec9d6352047d587831296254c5ff8c2b27ca51147588f64a40f2acc586952725ad08f620d823d060e0db28ebc4e50b3d443e8878a8915662be4a938b0122bf457c53851bd86f205428dbd293281d44be7548088a22f340c5234837906e2a0a337c66f1569442e0259220a15b2bec6268b02a0ab081489f50518b0e537c00850078b964bca7d8c08f0a2e352a616c7b702ee30b4a4c4fab95662a7c5718d1b14ad3d769ec9397083d2efe5df8a8a9eb71abc31e8bf49d8315642298da69d3b01bc286808702f53a3610e910a9ce3105ca674dc38cf608145f34d1f80ce16f42e580172699342e20c8177212130b693c8fe11bfe00a60e98785185a00a262dc63d0ef902ce8b180b2967b2ad4a6a8a8a91e32c243168afa906f2a64a018e9c8b3b0134279456f8c8e192404440818b961672033c0670e7e020441b87910ade18fc3828cd50a721b9c33b8771058a23522b7c7b711e2019c3da8b0d0e7e20dc55980810f222be459e856f151227dc4b0886d174f26ec5384b3d8f6e23c403387b5161a1cfc41b8ab301021e445d385f3245217bc7208b3d0a2e342c3748a8904ba44a41f69050967b2cf4a4c4ba780ce20dc5d34b71a9be5262478c06701021edc39f8059106e23c42b78b710c7e1c1466a90412a1e3a3433b86e7290a4efc62d88d48adf023c5e985f3245217bc7208f710ade1dc414e82a7054a2d246cc808696e323c441b80670e7e2e9c2f992291c822dc4685cf710122145c803808b0dd23b0407788d525f12f4e36e85e50bce14440b58e4127fd23c6478883728492dc63c0894b17fe20dc04087b700b2019c3da873f174e17cc9148e411ee2281c033873f16e21ec25d3c6dd27d63a6a5b8d1af05924fac84785f30bde3904a954b318e0a4fdc33b48f18f6e019c3da80810f02252c61a8837156a016439f88f11a3e2bea478c7b5266120de04087b700b2019c39f942f0b0e4994038870b176215bc3b8877b054e0a943d8923f25b91e7610f8f5a8b0f1d5428b8b8d272915ee5818aaf25522a6a265c78512962ffc50343e592322c0a141c6e9053a1dc2060c36f06cd019e14187b700ce1ed45868ac501020f949ab8791156617041dd8a57018248a42c982850af6132c10f871b0cf9132e0e98b07161a28d44fc89b515f21e6c4b0896512ce51dc40a87cf0fa21f5c22f8b810c4e158c2658a710876072c09e813f05ba08240548b228af7074c55983bb146a) (ReplayFast.packedGroup 6 0x30346a18a15151e496c3e68ddd01a6232c283ca2f0a0e4c6a3e1ca39137227f455a8aa10c1e184c8a387c2937f24d439c498580fa1e024bdcb7700521ed425f496b8f0a254c3e8894b17fe2f7c91c860f0c260bd41798b211a0a1e6c8a984610796496a2d6ccd90b5920de69087111e321f9a3adc78112962f7c60890f519c20a6414a8bec8b5b4fe458144e98e9a1ec21a1ca930f0a252459d895116de252c50e899d09d2228c17982f50c2612746af83430d1513a654992fb0b590d7601487b50b4e0234048917726e21d6c20d82d30b0e13a41ae807d0f0a2b545598b0715f22c3454f95270ae218b46da435da2ee0b4c048864502a22f441ae407d929625245ff84ed11e201f2051cad7154e2a4c1dd878505e2028c4a586451e4d141e309862b0ae216bc086868b0a0e2c92414c45b2339141e23285068f871e244a8894916de2cec705898487170edc2198287071501763f588050f0a252c61a8bdf00ba330c7d980df03be338a337c3b70fcd161e00c86470d5215ee2298d4a89d318f492844dd8d5a18f488d4111806a0442265c7c5126112fe5538df515ad0e6e66c8380863b303455042e3929625245ff838105c62ac49b48a8685c718cca268b3c855b126c5a5428399b216a20bdcaa71cfa2b5a059cac5161a549c2359441160d028e56a8ad3159e3a4456b4085954a4d3c3168d4c80cf0ed47a5403ba3860b7c67c8828805302cc91480290e7e17cc7208f71293a019c9c480a30076021c9ff830301de031c0e187b0807700ec03380290e7e1edc7d580b3245217cc720817b010a1ed49d2403b8146019c014873f0f6e3eac05992290be639040bd8f71293a02149c487b529be414401d94d7008216642ca84f4814702cc91480290e7e17cc7208f71293a02143db80671f561ed40518283010e0ab417185bd024616d2156c7b107da06f420e8d53055a27da171c7b107da06f420e8d53055a509425f42ad8b9603a48de428380521edc0338fab010a02cc05187b50e7e48a42f98e4102f63dc4265949882f715ac28b828281471cfc3da87b70b0e537c05140b380521cfc5e98085165e004c3db94990f6a1e144a58bff140e019c0598da100521cfc5e9808526f22cbc00986dd18de01042dd85e7271250bc0b88c2d019200ea059c029165e021439f8bd3202e1ed45dc87b72932179c0ac87851296220405991d11c264c3a059c029165e1edc042873f17a6019c7d580a3a45e4b743d840858f6e019c7d5802927121cfc3da808d1ffe40a40a880850be648a472080a3293a483c13782e3295e18a43bd863f0bc61dc404480b3268603bc063812f28a2116c9ed817b04e35004559417b8f0a252c6198bff2752197c1028db71b3102ce2de85b30b6a135ca4f408580521cfc7ff808d00ce4e2436e85e7266e021474d859f016605bc897408580523ffc04685e7266e019c042817b043716f42cf40858bce056401486dd0e7e40a47ff808d00ce1ed43db8ab3161a2a7c1f78085043505ee0338cf10f6e1ed42f380290dba1cfc8148fab02a23ffc240845b011a4cdc0ac9389010a167c3c180b3129625240b78c331676022441b94af0dde31842bd4151811a024495c8645170502ce720807305c61392051ce4128190216874921f29ba0222014c0850f6e019c7d580290be648a42f780a3090211cc2cc803b01660bf4706910b27fa05443a293770e96193c8fd931727a5054603390290f621dc49cb856b1a6102ce04280290be648a42f78067014611cc2cc803b0f6e1ed424080b3010a00a42f992290bde019c05184730b3200ec3db87b51f5605443a293db13f6258443c8c230f06349c5594151810a00a42f992290bde019c05184730b3200ec7c88085005217cc91485ef00ce028c239859900761edc7d58151272e1ec20a8c4732a4a369c2cc85ef245217cc0eb8e171a622f8c88582e309d21dc201dc0670f6e0bfc8b19075227e548c6858335043205e40eb837b007600f45f140a3805248a42f980850f6e019c7d580a318c63d92051c0a300ce0214a2880290bde17cc3db8fab02a238340bd87450e9a1d2c69887650b3a389c260417b85fa17bc2f9806720521ec420e8d3102f635a4077923106ae52ca0bdc5f30ad651446a5817b1d8216720a8c7b70f6a028c033808528a202ce97c866f0639028e033808528a200a42f792290f6e3eac3da82ff22c641d46858e7117360544051874b0165054697a8f6481670bfc8b18e71014615ac059913f22160a943b840b38b2a013427c40a381660054a9a9498805302143db80671f5617942f38029090238940478091014649640a893d91b22107c9a989bf05fa38340fb833882a3496403385e51c4a1564048937709023d746a8923127b20bf41ab89ca81471edc04280670bca00a49bb847d05fe4d54a37926522c6086491f4029810a019c6d085e70bca1edc7d587b50492240c2d18f7d019201a401487450e9a1d2c616908f0146324432186411d3a52c2051ceb105fa38341b6845703fa193a014d2f7010a019c6d085e50f6e3eac014856b0ab21672014d2650bce05dc2d180c900ce3df46d087b70f62105c7f0949924f200a4863408580ce054424087b50f6e028c4b580a300ce054424087b70f6a021468987b0810b054413885930be6028c92c806708fa11cc24087b71f561ed43d8939703ae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x176c03e805901a60a0c1cd8343056637d455842b385060e2c4c2839b06860acc6fa8a8e85671e14159894b1fbe27621c5caa7283a0e2a1a1cad7156a2c245cd8aa081a701f43da805900ba1ea42ed80d3134228845728a9515c21e144a5895312aa33745ff87d10fae29fc3cd91530f2e0bfc1d983cb0dde1bdc02f88f9051e49e42a1874b0c46073467683310c4d0a3e0bb84190755034e03e87b500b20d0c069828f1542337453b85ad0ff62faa2d6c02921620ab63219446851f1ed403e80590686034c3d485db0f0a25244a988e50fa22ddc14786131f8e0acc57f860f0ae2330c3c2894b17be30444aa87d712922cec4a88b6f19a616b41fb823721ee0d3c1a4810b021a1dd417980df0d160ab43ff45ad9bba1f3449b87391c16399c51787c5021a0d341188a6e85671e144a987d11f8e15c4661861312962f7c6ae8c1112aa1f5c5ff879b22a633743cb83cb0dee1fa402f87e70c1e200c4658b210a460fdc36182b30c521fea147cb0916060a3c3c2894911ca28e45bb894b17be2fd41f68d590f0a252c5ef89550fae43dc307861312a22dbc75b8b21100218cc3c2894b17be30444a488e50ae248e486e82f305d2127496c428f80ba00a45dc93c302ee1064185864307620eac2f381f303422e42069c0d315422a7468b8a9881a716b497485db0f0a25244728b77051e1e144a58bdf182225543eb8949167625445b78571176a184c6ae8cc30eb628c457b8cd301a6141e87b8b5e81a71e144a58bdf1aba11945ff8d430ae23b9c5188cc31292184c59d895116de254c1fb900d147e377445280d30a0d1d6e5ff8bdf1fe23adc697879b21ba454c1798a2907963eca147c785129223945bb894b17be30444aa87d712a22dbc61985ad25d20dfc51c8b0915f6183c3098d211d6e2c843f888370eb623843a587b107da43dc21987f3051e1bd45f648e1a5d201745dc841911c12fd63a587b0868700a4568930706852f8e3cd87970c260f2c668434380522b4c549878512a22dbc75b834280fb00a43da85db17c60a0c3a287b107da0e2c5fa8785129601f4355863d0ff52fd655a8aa105e21e144a4807d1676329c59e4be38f6a2f8c5728ae10f0a252c66e8bff14fe34bc6308adc97c700a43da8be30e8a1ec41f6878113f6252c4a4895517be2cec3eb8c1117ea28c45848a9d287e356466990f7150e2d7c6308af696bf2ffc5ef85711dce350c23287cb0fd22014517834b16be043406f4bf580521e044a48b3b12962f8c3a287b108320fb402e8bf50d5618f49258b3d245e4db43fd8c2c98c318f46dc4c2d844e18f45508fbd15164f741224bf58f02252c5ef8c1112aa1f5c4a48b3b17fe1d143d8841907da01742ed8bf51aba454c697879b1ab2184c3cb8cdd1532534c51483cb0dee150c02f87cb0fd2228446588050a461b0c15987750c7218ec84f906c856725543eb894b123e437436980df05662c4a361c6c305720bd4a61843897eb15c457d8de9177211ac563922d246619241224be38e8a1ec41f6802915261e144a5894917fe2cec5f18745005218f459e82271f7a36e453e4be380522b4c56b8d2f159d2efe14f8280973718cc9c246c38d8648e25c1c4651bd1030617e811b01812dde01c8035225a27924fdc039006a498c4f2401f88d6353400f82050b0f032473a435d88d6007a16bc2e924710546562846b15f101763db84e9083601743da8b0d09d2105c5598c0d12b621fc4b0887907760fb454f82f1071e056416b81511a4d0b5e20b8ab305a60b5c04680911b4e161c693424d80320d7202ec78112962ffc5bb87b5049a017414189fb181a1d5c3d8815120524f6a4fdc9530fa2252c5ff87570f6205443c88ab51b9a0b240468091295e4dd43b889fb203a15846108627023254222a6c029097d054632281510ece4c72126c78516ee09343c8874d005201743da87b10592176c81483ed07160ac41cd854d13bf252c5ff8c0d27b515364a987d112922cec4a5891f17fe26544ec8a15156a2ac454791530f2e18cc86e86ef0dee1be43b887cb0fda33842b0880d10aa189c0e681d30fe2044c395854d28120d3a1c5c99d143a2b5c5538ad315260eec3c282f1129625248728c0111022cec37b86f9071e3e641a5424d805201745bb87b505061d343d882d307da40a4048808d0b0e54946d385bb02b2123c2578b3d01462e0c3c0894b12a225244aa8bff110222fc59d87d709da35844fe8aa115f6277c478846b05e20e2c6a688a309a242640ef824d219d2e0e55a8ab1154a51c45564b3d8c7a459a4fdc08d286602224b5cb3f14dd0d76253920280bb00a42d3835d00ba2ddc1f447c3843a5432351cb0d160e18cc2b88a3513f226d457c8d2f12c20d4c30986a280bb0d7401487b50bb62ddc3c887c3097e1d34814805d1bea1d34814839b056226544ec8a15151e1e143078613129637745ef8d5d08b625ac8208ab092d71e144a58bdf1aba15c4319896b1efe3fc202ec571056228e44dc89fd156a2a8417883ef0f0a252c4a4895517be220459d87d70f8238e41a5861321ee043430787f10fd601744118ce112f7404c1c547c386ba2ddc2d380290f6a0ac43d485db12f61d3481489850d820e6c3e189f78f02252c5ff93a90f02252c5ef8d5d08ca11b42358d590ae2252447290010c26183c60889530fa22cec4a88b6f17fe) (ReplayFast.packedGroup 6 0x1d7c18e81270b7616d417182e5094e13646d392a70cfa05d4a3a836c85c701f402e8117063a049c2dd848f04761ec412f87b50e4e028c171431d80fa017408b823b0f62097c3b280a30f221ed4014831d23fa16ec2d99377020204742ec878309e6252c4a9804317fe30ac6729200863b01f402e811704761ed43d8825f01461d7c3c88727091e0b8c18e84a71b4e05d402087831d4e252ca2b93da863b123c17182e5886231d433a42e387364ba46f6425f80fa017408b90bb0477070c0e084a50b75045e00892c8814701f402e802909d61ed406992c880fb00a403e811701460fa43a7825f00fa045c01480a307d24ae48d783ed0e9e1914559805d02822a7c17887b5161a3c9c11d887719510ace5ef8c3529921622051c11700fa1ed405182ada2520a0e28b875500523ec459785ed1a5605bc72091b084bf145c3228b8b12be3a944bf86a0814701f405180290f6a045c14184bf04be1e443c2894b17be357422d904084bf01f408b80a30c7e01743a786ab1661028e02e807d01461ed408b8dd9235e4c5c20e8bb900224dea051c5db005201f436081170f6a028c141825f07350a6e1788d0c84bf12fc12f8785129625244aa8bdf17fe220459d88e50fae304418e8b770c1e184c17883ef1c724c4c87b834b046e08d4590810d103e25ec7d9425f956a2a3c3c2894b19a60a6c1fb89f6814700a43da811700fa017495c874f0c8a0fb48d780a3050608ec350822704be0c4414d8785129625245ff8b3b1da20c7214dc571132a276450a8ab5151e2ab43c2894b129225546618bdf16761f5c2838d5c84bf36ac3c2894b12922ffc59d90990692355a11dc6450e9e1acc3b384b90dce267c0fc824482834ae43a78645083a027a08bc07d00ba00a408b814116e21d5428b8b8d0bca17b4695817102f201cc14d893e8283097ca4c8b4f083205045b3411780fa017401487b5051e08ec08b87550a2e2e342f285ed1a5605c40bc8073003a0a6e325829a851f0cf420a9129179637fa11dc07d0476145c33385ed0ef605e45f0423b851e10643da805d00fa08ec8638419177200a45f7878512962f7c6ae845b07da25543eb90f712922cec2b88cc30022004c00a88c70062225402c8cd316be4104805428f9bb201f212fc75504bd05060bb8141051e021c36f8c64851f2d145be425f8a2e17947e187a304ea1ba211dd2b90e9e191420c809f0a2e4b8c4af923a81834c2c584407d8f6a0174014807d04762c041f480c1153e4994182874b29320acc0bb8bb3051d0306014823b00fa2b543da8ae301822c043078b070c660fa448a8b0d146a27e44da85db04be2a2417182e512c233146ae845b00b20ab4a8786750cf21c643e142ad80520ab491142e5a2a63adc5f142e3960e18cc586857113f226d457c86a31a5e1cb44b08963198a0d4c4918d5d1192148c5c442b385fe2c34583802900ba52649e1817708320a3c1d883b307ae09740f982010f36258c3d889230ec21c9c7dc8b912a4d097e63382e91ed6258211dc05d00521ed403e8ae3018221dc5868b0715aa42ec1f6823b0622097c55983bb181a25844ad8cc510fe35646ae80c905661074a4c8e1102a20b8c1ab923285c70bf420e81510a9a48b2159cae313f226d454f87c105e20e3c1c68f77030e02ac132905e84bf08ec3da90bb07da00a403e8ae315aa017406086131132176c20a8419153e52642a18c61161a2c1c2b88a3513f226d457c95271a5e18b44b0896306a6331449188c91bba357487b8ee70a461fa412f86d084771ed485d83ed0cfe00a403e8ae315aa2c3402e80c10c26226443b8b070ae228d44fc89b51512319c4b0895b198a21b443f93211fa20acc559823b083a50d4a4c826304ca09842a18fb284770bac54f94d51c720fbc316863b04750ace014807d15aa1ed45868a8918ce25846628fd115c615c4990886d26c20304309889910ee28d44fc89b50e8a49943d88a9f07da0ba47de842b1b2e264c3078fb281832c340148ad517be2ffc6ac8d5d18ce1e6c3cb8c0d0192116c54483b30dde549c55982ff0672087410f932f18b6488c02c867480fb1ed415982830f020d0c2b880c105660e2c3c887b500fa252c17185ad00522ffc27682fd17be01746ac8d5d0f361e5c3a580c908b60ecc37787fb0f62175419a8e7306b234ac06382e502de1dc42b486048b5b2ffc276805d0ff619043218da7276e05d450340c18f0a1ed41a1838b15ca0acc55a80c10e961ec41f6854316122c0c3198571129625444a4895517be228c5b794d50fae0be417b85ac8bab383473985e70bca05bc2848c631eca01ca2d6c9fd137228e46ac861314e6493c87b8ddd1f66200c1db90d301bd03063c2805d0f6a00a403e834307162b941598bb9083a1ec43b287270ae21e444a5895105c62f7c5b780c10baa3e045848b030c6641bc5d784ee87170acc3da8283056601f41c591ef1c2250922a6c64913950e2e1a187b5056601f402e874507161ec41f6841d17721e144a588810a9a18f4708945b02b24a922a6c7450f620fb458488f115f62ad44fe89b9147215c43c29239129625444a4895505ee2f7c3eb8ee71aba43dc232854119c220ac539438b8ae21e044a58bff0d661aac6b0931115f50d0e3da854d056701f419e80290f6a0174932874b1bfe034e9e181770036369a03ec0290f6a)) (q (ReplayFast.packedGroup 6 0xc3c19945d5997216320e7c433086a0b740e745ad8ef611622d5cae50c0e2bc22d2c5690b1516763c08b0c8ad315cc2b88ada8a8b0b741f88b128a4702b40c68b42824703dc69480f700da2b242a28a5b0b5a148c2b48aa30b3a0ce410e8a75008a167c914819503a627bc23d866d0ce219cc49e80c7020204f440887cf11fe189c76d85610b66048c2479219160a4a0c93e82c70ee1167629180f700da304a2b4c0f706e231ac9a883350ce206842d245238b7e15a455183710a463b6a2b4c59d0a8a296c2c28c9d0216074c2d68ac900da01bc53a8045027a204459d87c1156e31f4972950c8a4716b448185ab0b0a32742a28a5b01ee0cdc33985690a4516762c2859c8b5b1614888847b120627bc2cec4bf1939148e2d68b0500da148c2ea854506e2167452d45d58ef603dc95a83350cda499a2d6c5c9090227ba2cecaa3160a2b2429186291b5a29d22b4c6b70c7a15a433a867708f608746f1893c8ad3169c35b8717162215a433989031db515a607b806f194a44fc23d8ab7222245741b88e21154515164ff81568a472b2424c86750cee116c241847b14ea27fc10e8073222224f407b815714b6074c02284d11186206c303813d15e60404955415781ee0dd42e6922702ad144e3b98dac8a1315cc5794507842224344cd80d501ba38f2279c11924dd13ae064889b0f9e04e225fc5a71db512e62d383e9a71e3b6a1cdc60707172bcc11f80ef1b724cac323893c86870f241fd8c67222a259c43688790fae0c5c89990e685cb00a455542e38eba0ab643c911485571ebc0e2428f8c7e1c3c33d821f043a476c2988072850717c40d5c60b155506a60d581a90695097e56c94c715f909360a88ad48477087c33b419b8eae40a20bac2f11a3105ae7f894cc82831bdc37c87e881a700540088013127502ce1028916813f15c43c3894b18662f7c61a92351e323b9c3078613169901f658f817a80531edc014405d802a50f202cc12d17e607140cd85e6805301f43da80d300ba016405982ad293200a42dd81c31bb100a6069805900ba52641a1805d00b2526401480d30f6a2c340598ab300fa2a7c39f8bd31bb24e1c60684bb12ce0c743eb8d1114ad00a6069805900522b543da8b0d01662acc03e805d0bb64ae43a78645096e12bc1f6809f028206940e18a9f181a0eec5e985b505e225844ad8d2b0bb2331443c887f28d604cc1c7838d0306097437387050ece05443508591044e02ac7de81611e0e037a069c0590f6a2c340598ab300fa034c77d87b107da05ac2dd838b181a047c4b38faf14ad05ae03e80b301a60164583802915aa1ed458684ab096e2b14580921d05062be2069c059160e02cc03e805d293208ec3d8872701a62a7c09385bb0b6a097c5808791055605ac57c82e5094e13646d392a70cfa05d4a3a8fec82d700a43da805915aa2c340598ab3181a25943e8896312460eec0d28a3513f201f490e8b8517122b1413184fb063a17942f68a571a5605ac0e980730c4e14842a28b3281a701f402e805929321ed458680b31566034c2dd811d14ae05266ad8c0c81a701640598ab305e21ed45868c0d07760fbc4ad887f071e056425240b3816649943a5805d01661ed414780d28167016402e87b50166052466a8b70829302cc3da83e901a502ce3da805900ba02cc5b887550a2e30248948b8d02e205e41d28149127d02ce02c8af900522b543da8b0d00fa549c069808f05c602cc5808d8b158a09349018017073502ce02e807d00b200a456a87b515f2034c171808f187e2c9c1cd8017240602ca171caf9095602ca069c05900ba00a40699498814705dc6d3405980fa028c3da80591df61ec425c82e3050616ec9ea835f0ef90d5e38d877085073bec3d88283097e1e44047805d005215642ab8d4b0bca17b4695816f18c6110a171c05900fa028c77d87b109721ed414184bf0f2200a461f82e30b7647f408f85550b3a0d5a171cefb0f620a0c25f808f0ab20b8a25fc08f096e4a1c28491fc897301f4051838b00b3028c02c874b24c90166051805919aa01643da80a307d32fd483e92e50a260e6a17dc63d0d561a7a02cc0a300b21d5428b8c0922522e340b88179074a022c0a4ce4116910166051874b00fa01642d985bb0146023c1f493a70252050c0a487b50f620fb417d830b0efa07dc19b878512962ffc6e2929123950bee014808b275e144c98f85ed0ad20bea02cc3e900521ed4051805d0aba15642ab85e50bda016469581710c0a14fc22143e9805201f43da8c3f0146023c02e84b70eb22c9c6b3839b80ba00a40458b631a560a049978b531a290e2e77d8f9085c735a46a54117aa2e2a4a051c07d00ba045c05182e3068710746ec42e381460b8c31f834300ba01f408b87b529be37641f691af038616ec25d92b7063a436a1abc0290bb24d5a171c0290f6a01f402e8117014637640e085e70bda1444302818329be46bc1a181c30b7612ec18e87830736130c247838b06ae0b8a1c5c07d00ba045c05187b529be0d0c4ef878286af254c615884712962ffc90087d113b228545568ab518aa390c6a185530582496a1a1c0a300ba01f408b87b529be00a495c874f0c8a05048d781c3037a07047e285b50bda179c2ec85110c0a067c9da9144863b047487942e3955a2abc3158dec8147017403e8117014608ec3d8825f0f22) (ReplayFast.packedGroup 6 0x1edc031856f0f82184455b8c0d17fe258443b8cc50edd1f063dc87b700c615bc5738aa922c229323b7c7b70f7200fc2b786111ab2296c55b80c90f822a8c17e9351195628dc19a456f807e1ee43db8fe300ba0bfc9c78edb0b4e170c8ea856f08f21e5c4b08815198a1dbc3058c9d04be112a3b7cacd157a2ba45768e0708d618b40648661040a0cda2b7c4b900b3182c259403f9fc61edc2df8edb1fc616fc8e386b10f721edc02e80590ade1c9c39e803f0c8e1df417382ff05fa1a4c2f487ad12da2ffc27680628bd31a4c5518b1115ce296c6128ab6807f273c2df8e35139e00fa2b7c9cf0ade0e2c01fcb1f007d15be00d8647195a1a8422689030ade1df417f939e8adf273c2df808d048a0bf42f485952965016602e89cf1fc616fc4e386b100b2546c1c5910523110e2e324876f0ade022c917405980ba271c774890309f6273c7f185bf238e1ee43db87270e8e1d2439e8a1b0716108455d80c90b46178c2f780591a610e2e4e38ee909f6273c17f94b30b2a0e2a55dc5bf16862a8c55d8ae68717176c17f8b2707164b846dc83fb0c52191c26f83e712821bc447b4a1b8e4e271c77484fb0b7e0bf4a5980c9168a286c34c8db8968b2d0c53a8afd1622296c5648b0b03a6011444791b2968716fca15896f12da25d43e7891f0fae510c5998b8914a240945564b3394b229cc6a38ac68bd317a498c8c0e9663272c05d926c965f35bc25a8968964f0bfc3be929f04923ba48cc489f8c8e227a58fc30125c12aee52d8d1b156d227e22690ca87d31ee40bdc6b102f62f0c026805d07d211e444f8ad914b62bcc0e98573144630343cb8ab723aa12e2511cad912c2259466287d10b12189c12f85611b0d227e3588bc3113e285e3058a4e913f1ac45e1805d12be013444f89058c162b3244fc3fb03a6239c3058c1b0f5a27a44d28ae9144a29a444f862711fa24145ff87d70f2e350c21c86fb0572199244fca25134a27a40e985611b0e2af4022846b0aca285c4b2889f1a86469c16e8438942f30ac4608f3f09a1239e4b7896d12e625d46628bff0fa21f5c63991530f2e189c7e384390a52470c30586150c2e33844f491b514d111e66758b1087d31ac402e817b1786251c9c7896907d2258490084ed147226e44fe8b11156a4e8444b8d6087d321e43fa83e9147226e44fe8a5914e62a8456b8b11156a23c48c582f110b23c144ef910d1f7604041168ba116422b1c0ea85631eb10fa643c8cc50d260fa423c84ed155a26545478ab713b228545308a472316239a4b4c6b11ade19147548de30081239e0e9895b12ce2f5c3eb861718362c4c21a88b305ba0f343328fb30aee3b9a23cc4791546052452d447990f2169c34983bb181a11e48b0896912b60bc478289c9140a2f5c43f81b518363e221f4ca4b15b24584553417b87d21ee402e8a23142e27147fd817b1576239c3088b1115462adc68882f121c6226255dcae515ce45845544a238d26266c98287b9276645845fe899b14464ecc982899b0eee15c42bb8a2113ca16a470d89610c2a185c43c8eec942f01743dc8a1713ee2c4250bc611140f2b745658abb24f616a24fbc25f156e4b9c6278c0c93373e94014856891d30ebc1d481c1226d15a6599856915951a4e7d191872815174e556932d156915ee7648aa089733aec58844b395d22bc43788aec83ab2b1c2358afa80fb0fec54b405d80ba08747ab807d0ebe0bea03ec48f00ba08747ab87170dde1ac481e837506e218f45c8830127561edc3c7875f167a089c03e8a1701ee38b203ed3ab00fa046e07b859e80fb18f433c807d07d223a203ec45b16222b9c7d284b900f9017631e86b10d260064597857b18d60dc408d8f01167a422c25a844d0966090c2e989ff0cea01740ea8c6282371a4c3af811a8af71a4c4cd84b50d26266c226863d0d6219d43af8b3d044e1bbc3dc87b7091e2cbc2bd8fe306ea2c7c11f8a0711d323a455089f715c923a63cb847911d2258258fcb1f164e182c56d499b8d62266a2bdc6b10d262cc459785d30f6e006431e867513361c643af912b167a0914046857b1db52cce2b48e5a966312a44cd4b2f8f6e1a4c31e86b12a1e283c23d807313de240c2df8eda964f186454b8acd149e15a41fd91e2963f2c445518ae71f4a296c73d8cfc940f2a8c5738fa514b63e8c8f149f794b22b5c9f4857123c523a643c88e913be291c554930519f9277e8c38ed0933718f485c82fa930b29646a48ab489bb0bec3a384dc8d271ac431e8de3007d11e65518aa1148a45845474327864e04fa08dc73d0c7a1ac433a93770e921d1ca87844d08ea11e400a86a513fe01cc1228c6b06e20bf495d811b129e1a4a08dc11b1309075608d81d5130b03c40a646938d2611d42e9497b972a31d404791f68373424460e83aa833306640dc81d692bf182c54b493f913621e479a9214927723848fb49179076109a47cc30b1bb52386047883798ea41ea07cc5a101f202ec5ca47f385d22bf4588886d07921fcc18b48018b9a4bca3fdcafd0fe6331457e8ad90986097c3fd881517311fee3b985888fe7084453a47c395462c1411891dc8eb7087c039471b90da331456c8cc105d62adc11f913915e51c3e64f82df01ae1f9a24bc493092e2c8a271c4e313fd1b7e5a583c719c11b0e85b86390dfd1a8e83f82ed0dfe199e31d88a28c0b))) (q (q (ReplayFast.packedGroup 6 0x13c66d949889b7013c9c9410d92922cec118895116de1a243ba834d069206cc31a868d1d0623946058b690216043424e8b4b1ffa260a249c63321fd10b63d68f0d22610b8e1a6834f05ea0bcca78404f809e49e4308928b00523592027c04f1272004c00a8011008231bc5cf423f9b5a1dcc216404f8022004c00a804f136649e43db8611251501ae17482e2809f1edc00980150022251402786b100c2289c26d88f7014a01ac8638f4d217e4a2c2b9862b08d600540098011118e225401887e5197e1624a8187330df6236446f8cc505ea244c5b08c0b12c234cc8a9861d09262602027c013002a0044261806b218e010403287b90f6e2ee4945860b11ae018411f86a7009e23bc51692c289b7004c00a8011008213740308a270f6e182c94544258d6235ba035c7b700d64a2c00a801300221e3c74593f480d700540098011185e0c14035440980da09d49024323802a004c0088611084a49e2147c28f08f208fca74817b00c10a3e14786b11fc627dc191859e851f2c0c03185bf14b22a845888a7304620a3c545837709b61e4c43d86bd0d6e302c5638afb008a407a147c0630b7e102426f863f18fa429c147847b13dd137e5818b11161218cc4944409960616fc57d951308120bfc8188ea309be25040778a178b4214ec716440994e62a8411880ff10f641ec5b7840889bf16fc8b1903109be25024fbc0630b7e1e4c1918377128e168402e853b10fa121a191c32301de0dda191c3230c8e19244a0432386ee0c8c3be49eba1322ad41788aa08233047408c933f0079273e34f92af257d27166278c66930b03642c5496987da501a4a1c03f06e20fa249ec5bf06ea055c07a90c4915f0dd417e8b291e2206f49b9488791ce39fa3e0c63d21723c023b7cf9d1f8a047494146c98a760ce49d585990bfd1b0e75086551ef11a8e280872b0d9917a623d85a3009619ea238ca25005228f2002cbff17be15cc3cd87970b120a640c6852b19c21f2c02f8805115e24b4351800501be0c4c2f486c31145001600280ad21c611c2351cbdf0ae61624295888908d6117437f85e901be02b405588a30d92466a2f4cbdf0b1214ac7e886a3169516a63088607154600a454b456f9c5a16842418602851f378c7538db91d1611ec1478fe4873717340ab8b15256245f429d86028493421c864401d803a1e5401f837506e201743db82490b4e3b6c1c882ff073636e497086450c8e24f489e932f00e244fa1c8caa3156e0bc42f44249849200743ca803f06e20174358817b15fa29d457381d3128e16fc43e85b3172a2b242478101008a04f4409881717fe22fc6068d2f09a22adc585845b0c8a3bcc2d04249807e0dd400e87b714b500763ca803f06e201743d4817b04920dd4305861110fa2b6c526916115520bfc6dc92e10c8a191c00e839107aa4cba26fc2ff002e03bc1c885a10b3e265c29d838b80da180a124c6b100ba00fc1b887950f5205ec027824906ea475450b87a90f2a182c55e8a690966074c022879712c23b6c3e78bd91729092617f8db925c2191c1c5824912da2ffc3cd83b30722137c69788f6872344f46cc438b9b72191c17f92e112862c9c077913d27c509266dc82ff25c20fec32387ad0e4e4fac1c580ef227a4f8c124404f807e0dc43ca87a902f60dd4349839112b625944b3804f17ae1f443eb8a47154a28544ec8995151e29840e98b131166189c30a87ad05721594332439180ba1ac43cb84ed0dde35bc322873d22f225a2027c7a90d26259c5ff87d70c2227ac0278a4d1fe63eb4522404f8f521a4c80d403f80ba1ac47f187b70f7200fc2b783911db611e45e185c3009e1dbc2d4860b149e458455545a995e6296c55b857303a6288c60643918d6201747f187b70f7200fc2b785a91786170c3b789f7072212e45858afd1622296c564825f156e43b4316896112ce205466287d70cc2381c688820501924d4455143918b5227dc35887b70f7200fc02e856f1fc62f0c2e1876f0c2e18543e08afb158e07544788b09110e273c4e2839111c61f5c4c24391956a4fa44fe8a391c0e16246f083910eee25b45908881140f098c1c649c599562ad456389fd14720ecc4e28b2104c60cd4064859111b224745bf84fb0bd9273e3db803f05fa0fa24e2cab5076e0ee452c81d3137228e43f38565072230f2443cac713fa28e430a86170e622c841c8859111c6206c599466f877219ba1c8c81f14b2074c55a93e913fa26e451c85db0192033c06c81610722162442d88e305ce1f5c19a83b313090e4645287770aea3eec1328395110e1f4431385650fce14141db83908f8301743dc803f0d6215bc2d489f709da256c5eb8961198a1edc7f18bc30b861dbc3e08a47154a2ab40e98e07019227144e749f78d622cba4e7cc970f5a0bf41f68c0f1c3232dc59849c58e4e1eac48183b3066a1dec18083032559240e8d1879a8f831ee42b786b100ba3f8c3db803f0c2a185c2d48bc30b861dbc2ed8c0d07ea0eec4b0895b12ca33145eb887f0fa23f1c8b089c914a2292423585890b2237843bb8577071e3d1c1c6476f95b22b5c5539161149516a63db803f29fe1edc2b787b900c6017401f83110ede04cc4e289f725da185c30a8611297a28844f285a91552281c235896112b60fd41dd87770aee33145eb887f1bc20e3c1c68591030e0af476e476f8f72) (ReplayFast.packedGroup 6 0x21a061c0c3010d02f605e808683030c2404340a7814e021a00cc019030105f600c817c825b00640964017802e05f2094c017025104ae00b812a99db29cc9358ac699d70bf444a811f1ad6107420d92751d4e091a660c4ab0b8a16e265ec5730a4e37a265cc60715c932de99a8b10995f319453b4cad83a629625a9c6bb16a532ae8c7812c944f2b5c55387a11495280e6f18ea3010d200681f9033010d05be0b780868c6f31f4186c30b0619004e0cf8e470be203bc14f8012821f1dec6e3410d92a225240868b6f16764864699810f0c6d0c0e6e0896101ba03546628859231a18d47f341bb81e617cc2cf413181ea0dd42e689ff02ae36a451381bb100224f409891250606120c84e8a03066d200651383750b9a36a40dd8801256204c2654c0f526892c5e174862b1e551b1e118901e89c721848e942ad855a3ef20ebd0b5063d055608f8373060a2c5c0a984e31915054e1b3815502a61b1c07981d6938b27146ae436187920d82653c3c905d236ba64ed3c5096a16ca3e0c01b096a1f02648c061162a00a452d8ac90f261ee45888b0b19220bf40e98a750d6e1d9c0228afd0106223c8dc85a08c0348a42cd859f0bce11f43004c9180522b240308b1514b62a8c2c28b0514ea08fc64e911d15cd2b0601481d314ea1ee45888b0b230a018417e8371111e204c63a8ac1008a04fc06493fa98eb17245994c738fb231be247907a98cb0fec54645a98b522a52630ca8d09722caa61fc5c722b130e63bd8c0f8602303a617c4b5195930b60ce82a9065e0f8a612c3af10760a0260ec2e906852d5652d9507189e333a007ca5915ae003c56347579f962d54409400f951629cc0078afa8eab1d543ab8010981f0bf4181929921953026280924297fb01445304bf587de1de25f9c7070dcd2fbe573857915e52f8e43d8b6f181621dc619862b046234cc108901f098e2f1a5f0c70f16412f664dd8c39206d2ee65dc862d00022ac25e9c3f515552f2e5378a6324be299a063c0c7010d2ee67e68a8282432adc1758a8c807b048401e45098a122b625d9d05b15d12ea635c8e568dbf29bc3788a6a817300b405c86df063d2e8653f8ee30c2200a45464b9f8036190c9ee4b9b8c7a375a5c4c3010606021a5c2c0f106de0cd25bec6c90f4d2dde021813e81d703ac04347238e4608ea5b8c75b06652da631f87051e152d8e7a2883b03fe0c36186808696bf19b42d14b538b9253425a2c63f206231f478a830d08f6021a5a1d52f1e292cce35e8792966304f409f80a901c52cbe87586a51e064d2c6c147418e821d0c00840a5811e0292231cd0508c61f9a594c2ff075d1de617887791da12c9e3a88e9894930bfc5ac82ff164e0ccc19a830f07520ebc0e08a48964f0bfc1b88b27061e09f419c877d0c96506455d4b27875e174455dc78f0b69292607d85bf1c7e47e251bd1630656167c29d85a0945f10448a44a2d81e606842cf4a278b9a0dd407a8152944b0ebc1d481c1084d288e20c84170021287e2638590943717cc03040ed81da021a4fbc2e91b0126ce58a83d505fe17443be85ed075e1b8c25249838dba14f65b1808689172c145518a7528a62ada0a1c2fd06e245b404681c3048e386205dd03d05fa4d4429e916d028602eca0c81370916251623d86788a7b18f465286770a7a45724a0c57302c616248c680d9019e3c3a49cc63f19aa1c1465e8bb10dca1b9c00892d51d262d8c7e1819f1d89101e39a84070f5924a631a8f1c89df11cc27746d58cee19d410f848300e514ce3228533234a1b5247dc7971621022e3058ac8811316ec2da84af0bb1021e043808b0112004236ac6d50d3d1d2647d86268e8f1d243a3801091ef186457844ad895a3afa477cbff164244243f348d78c8a4192463c6451d5522561b78f10905b1d147e247bd83e2091237fc5731ae1137e29d81a10c05136e6828fbb087e1632191c035006e47744ea40d3883a0042052c091084d01961b88334808314f42cd402f8b36167c29e8600802b19043be401385fe0f64926917280230c8c9458013002a00448a7804f29320194191928b002600540088041005e02943a282fb11ee1e1c4a58bff133e34bc06944cb8dee1e5a017c02f06464a2a220c7330a9e1a32214c77505da0bbc3e28a1f1bba1cd434440318eee1dcc6bf87ab167d00be6378029144e013ca4c8015002600443c3894b006215e493c8573128a01045d5867f005d00c60279499175200540098011088223dc31587b51772228c61987a91e9a22540188c0b16de10a45c08bc709b618ac1188d7f05ea0bcc3de8c4b0aa210fc2658738885300540098011088223dc3158029144e1ed45dc88a318663d348138bff17be231c44a80310412137c214894489b737fc26d44df82c620b42c484650cb2148c3cf444180260054008914f009e5264009801500221e044a58bff22a2004c00a801109be25140148a27009e52643c0894b17fe1e6c5ef8163031a1e5c14c8895118e15cc6f4852b0fda24ac670881d0fd22224328803106fe37fc7968441145e3fc437f44df8f6a2ee4214c4db1bfe0cf4027801509be0ecc21483c9040a405c808923e88530f347a68231009e52643c28951181647ac4a987d116de252c5ff80150026004446388950062095412b82dd085210bc59f87751afe1a2c3cb86270aa24704264925a89bf)) (q (ReplayFast.packedGroup 6 0x3b1c008836d056204046e8811f0d6236a4a9386df008a1e1c09d895112a622fc61584d3027a403c294854703112aee20e869f096a03bc25b848f1c721e5455d8ec700220db415881011ba2047c3588da92a4e1b7c0228787027625444a48953117e2f5c61584d3183604f429481cb031306246e64abb8d3e12d4077841d024e0db434d8abb145734746d68a2b117a06aa55dc69f096a12dc3ca8abb0146016255dc7951c79107634f8795096e2aec008841d0826395c3dd4abb8d3e12d407787950486106c2088d891ba20da455d87ba9b131e546c486b12a4d362634e878712962ffc6c44e579a3a06ac5158dac8d3f1a7434f8d518b76354409283630c8e1aa234fc69d1aa21e5472b95270d6230bc34f81251df21e3c2db4e579c721b7c3c38953185616ec683c101023e3ca46d4469d8f2a1d1425c8e5b2a4e1d1c72b8db5024e1c9c738878712922f5c2dd87ad0d3a341a738c127180a03ba72dc7471cae36d40938fd51a3a36a46d68a2b03560c14209836d0d3a16dc63b85bf1b5d395e3ca87451bb538f68f795269c732afc6a78e359b6a375e3ca86071bad385e3ca8e169c4315e46ebc4b30052376a6a7c6b3095e353c70e81271bad387625785ba9c372bd43788afe9c2f1edc6edc61109712ece3bf8e1b1bb60dcc70b80610f6e1e5425c8f211765376e3ca85c71bb636d270dc7952a4e387c3db84b89c2f471c2e6879503c21edc25c8e1f13fe18440ab8add00a2382e0aa81aa9c0f00a46ffc061128637ee9c78de380a206aa6edc6111de200a425c4dd78e8e30bc0924dd1896a12dc093933f0249199e1798666823312d425b81189b9b372457b86fd147d372637c86f11141371e37886fd146234ac57f4db595c21bc456e4daf95a61bc45674abf95861bc455f415781ea17340ab90c29b5b54a45414da994aa1bc45284d9b85e23722644c96118461e146444d999b3206fc00b4d99a86206fc0be4d89967a13b25bac0af16e9352e29d84868fb71ccc8a1404788d61dcc5e78ccd0422084c1058f370fb63384294859109aa036c0234d47835633745594be18e662f2258ec73523024b2a552cd590b123f4485a49c7840a3702387c0ef0ef906ae0d587b9156a2a9402e8a790f6e1c3c55b8a47138e30745304aa58f722ad40d58aa5003a29e2552c70f148e271c55687b9156a329c53049c7938e06ac358917f151d271e4e385c72925271e523870f8f722ad43878aa703560074a828a788e1f265450a89d91b1229e46a38a4714c21ee455a937f03a6319c4b0896512ce1f3c3e887d7222e351416e89c70b92189c55285650e1e268a4e3ca611a8e291c6c48a7903561ee455a937f18ce259c3eb911705ba35144b287d112c21f3c0e9804d138e265450a89d90f6e2adc1ff80d1154a37e430a856517c1034624080d10ed2426a4e3caad1a8e36240d5934f163a0ddc4e387b91a8e291c6c48a79156a36646d48960963b366c6a58aab005236249a78d47155a291c53c81ab10e61ee455a8d9926fe258418f80c91b5217242d0845b08e62c74400c645100136a64ca8a1513b241ac5524d9b92ce1ee46cccd8914f2319c55a4d478356351c6cac373238d34a60648d289a8f29846c48a79151e1ee455a8c1d1a8d36260d587b9003a2ad268ec371007d04ae0e1812a97733aa40434b1d95622ad49bf8ab7155a2ee42e9934f0de22c725d7c5a30b3617348e44aa983e20882172cb890ef906ae6a382e500c206aa172cd1d175e2aa435b82e518d52aa66c482e58b7e2aa4303861105c936263dc8ab514f22ebc35b8a611b122a9468e87b70f262adc1b98a47008a074c3088aa9172a040409e8d918f9e44526c4cd1d175e1f542e484810d7601346b4c4f909ea155c3b48c530c860e0c2604d1d8f6e29845478d6914f21a4c55b8baf0d6e2abc1188d1d0b9225dc240865529ea13d42738ab1091e36246144d1d94c22a3c6b48a790d262adc5578231154a04c452384e7008a074c5ca81011a3a0d3a6b4c7b9156a2abc5308a8f04622a3c34982ac9acf19040434baf8f6e2ebca7d4c6f9b360c7a5d7cd671ad22ab45578baf151e298411886931b1231bc6254d89923620646c3cf35069d2ebe6b48aad0f722ad45578ab71b0e2ac415786f10c561e5c4b08d79175e41ea6c3cd691b0e192c28c85e514363aac3a081271729361e6b490331b0704945ca4d738c162ada6b4c0610f6e359e0d58ab686a7331442283531dce162c45480d90fd135962e687928d071dd4341834c9ac3082c68b907e9abb185430482e585ca2ada6adc55305721fc26abcb890671354e2b991009a97182c6a3c7b7156d350e06480c69a63454c2658ce103ce43e43d64d2ba106473c5a64d1f831a1642002cbdf000a058a68dc0290f75346617780d50635345e3b987771e79345632386492831344e2de8fea940f0bc43e28d051bba1004503403d807a059c06348dd8ae62372193c3270b15198e7b48662936726cc9c7475781b21d5a686c0ef24d1148e011852293bf0cf44ef489f8036227a685cb8929cd1a8e31986a299e305cc9ac4b8585fa2e12463c73d118d28be6e8830c912b0c14517430985fa22520c0c74f1ae503be1838180810f03bc043416d82da021a0b3c167010d05ce0b98086824b049404340e581ca021a074c0e9010d039e073808682f305e404340c5818a) (ReplayFast.packedGroup 6 0x1e542769527027601646d48bb306aa36b465386de86ab1e54276952700b236a41989413157d062635e89c280b30cc455f879509da549c35e818900b236bc3db85c90972074c71a84ef06aa185c3058615172a41cc259874918d6049c6d6801107920ac46d38c671b9a05644b380d70ff11d263ca84ed2a4e0cc455f80591b5e1edc25c81331c6a182c25985c9229513be1988abf0f2a13b4a9380591b5e172435e8e3503a61edc25c869509de36b463586df0af638041188561172a04042e9c749069d13be02c8daf1c6a1e54276952706622afc3db84b90b9204cc188860b20f612cc26b84a51e9e168202cc79509da549c27784b902761614030805889df1e542e984ed97c2237c669813b25d21a543ca878512a22dbc7df894b09de12e401484b3194636a400284ed1b5d334e0c4807500ee01e46e644ed8f2a1e144a58bff09de12e401484b306622afc3038c6719b613b46da8dad07660bfc66992b3256220ec29d81950c05334e839831d00212f863ca84ef097200a4259860d0f2a13bc25c80290966237c1988ca30312074c3c2860912a625546e687d10fae01dc31391c319f5237e1e68cda89df1a543c0894917ae3f044a58bff0312185430b88de86ab129c277433186621e5425c83552a4e1e0430b86950f2a0cc425c894917ae3f0409d92e912a22dbc5f0894b17fe062446fd1531b990cc63ca802909660cc4261813b06aa549c34a92e9194644043c08cdd05ce252c4a889530c0e36b45ff8b6f0fa236d43cd8fbf1f8e0f3446f8da9000a36bc5c3d2b325621df4518c53b2325237e3ca83552a4e04ec3c089530fa230ac4a88b6f0d2a4ba40c481d31bf2158c3068b86866304ec3ca83552a4e1a54974818911be0cc43c0894b12a2254c5ff8b6f18561f4451884b9005212cc2b98daf0b8236a46fc860903a61e6c30683cd170f3cfc6e68b1d8d160b043434a3182764ba434a879506aa549c3c0895116de3efc4a48bd712962ffc651818917c23f043cd8299079a373403a91a691bf1e547108db4866304ec3ca83552a4e1a54974818911be15ec51884b30f06336c4a883cd07762dbc19885b3091e1a2c34387270582154c9328dcd0c3a12e255dc36f213928c63ca83552a4e336c3ca802909720d54a9386951946062414c83cd1e4236a43c4895112922dbc5eb8a310de21f6473f8a2922b528c634a813b0f2a0d54a9392e90f1225445b78be11f7e25543eb8953185625245eb894b194606245188af70fce34ac58e885f07fe0724999843891bf1ddc09d879506aa549c34a92e919461e144a589511292336c5b78bd716760f347df88df096600a425c8cef0fb610346e38af691bf04ec97486950f2a0d54a93878512a22dbc7df8cdb079a0a644a987d112922cec65181890eee3f1c3048ce10b6a0404844445190b6162417982f511be2d2c45f915686ab1e541aa84b30f6e182c25c43559c2e36d409d87950052018425c85bf06aa43c42d086df2452032422889cf15763c846d481d3008a04fc3e7889b204a06ac45e899920f611540434abb8b7e014470580f8945716fc1b9837101f1273e2df879318d60dcc07c44518276018470b8db506aa43c4914828514561e5401484b90d2a328c0c48e01139e39fc3d6896113ea28c439a91a686ab385c6da8795005212e434a8a2b0c2a130c651818906aa15ec70089cf1cfe1eb444d89f514621cd44c3866486ab04ec03085bf0dde020c3c98b950f2a00a4635835506b201440d588bd08a2464c0928b8704020ea2515c96f139e1f3c70b8db50276018436f8d071729273e3ca8029097238042bd8d7910f21a5470b8db5027601842df92e91b3e1b7a34fccd312291a7637c8e7f20f21f6234ace1b02771e5409d857b0d2a1d1425c872707f61eb434e8dad226a1b7a34ec79500f60074a9346958f2a01eca9386b10d3a1a5425c813b0d3e18446da85bf0f2600741bb47d382f2031a34fc79500f6549c34e869509721ac46b2837500a206ac308860b1b6a12cc617907b265605e4252469d8f2a01eca9386950972381c02c46958f2a01ec2e9c7b72a4d01ee3ca813b0af606243c2894917ae2cec8f7869500f612e470086110c2e43943d68c1b1b6a373415882c100220d3c25b8ce680f71e5401484b300f6181c6da407b8f2a00a43c2894b17fe12cc3cd83cd23de1a543a389550fae0624304860d0f6237341f6807b03a610e416e86de80f706243ca80290966183409d857b0f0a252c5ff879b079a18246e6807b23de1a543a383b319ba36b417f91f524ee12dc3d883ed12a61f447e38949167636a44e786b30eda1b7c743822d1dd20d3c95887d30ba51a563ca8dd71b6a1a746d4811d011e1a5425c860b096616ec25a80a28d3b1e5409d857b034a1e144aa87d712922f5c0c48d1103a60cc434a84b91c02185487284390f5a0ae46e646958e8a2d9a2e9c0051b5d10763a38c2f02f219245d2933e86632ac43788aac83131bec37b8af6827704ec6da87951bb61e540c484150f6e38f20c4c69d0f6104ee34e8795083a04ec3d884b882771a7c25a80ef083a04ec093836d0dbe1a5434d8e4f1576123c34e8e39145603bc093836d044e1bbc3ca95270f0e252c4a88bff181622fc0c48da9061236b41e483f519e2174a0c4c04504b20cc4269413b9576107434f84b501de12dc2478e390f2a)))) (q (q (q (ReplayFast.packedGroup 6 0x18428482070eae0c9c17f80cf08a231f458586331176117423384c517fe3fc43cd82f30796148a262c8fd122a37e42628d32917718cc022858910b6236447182f31226206c6998eb70396125a228cad9159228f44de8a0115fa097c6c5862b08a122a60e980451026210c44c88bb1f96339409f81cb09a23d6405481150a9e1594404880d0fce1fac45482bf116501963dc8b1115b22f7c5ff911f181a2a340d5938f15e61e6c03281628adf41ec53a8ac914b60114247856f08b62e5408084d1111f230c40d8ce48adf223c2df85a1019215bc53a8ac914b601143dc8d1d16222a340e98d91027d223e2df85a1019215bc53a8ac914b6011451580f905fa25ec57e87b91622074c09f8813111e38fc585497b8d6e273a2b7c5bf179615bc2d089ef01f2124435b951c8adf26cc83d856f12f638b24d9cbcb0b7e388c02e83768adf2f2c241847b20f616fc86887b926522c443c9837700ba048c5828b950ade01cc4d98206979741ec5e58a7515fa296c55185bf159201142478cf721e216842fc80c91622074c653813f151a205c00e8f7499ef123c5648a5b08b614ec2688e2d1186032440d8c68979741ec2478bcb06ee16fc5fd904f01f12f2e3dc8b1115fa00745828db1040e24548b18bff149234bc585445188a21bec76f48ed81d2167a40cc47b0c6d144e5518ae70a262b9c551810b093208c467e88eb11da1dd440c8bca99cf1b9c375855b0a35334e1d48413082200425f2c7b717ca1edc1e48cd3138e2da2669c3c90d762c2c651879b1b8225841028cc510b218a431986770cf22c143af845b1ebe4b9a651cd2929dd319673c8b9498271ee45884bfd8a924d6a5f2c18515192f861b98d6497972b9c67b8aa2976716fc7168a310b412d7e61793c4964f191c32480868bab30cc5ef85d50cbd2afe2e6922501d2053a0abc37502ad260e1b883549273080c4c148ef994e2a6a3e0d03313051d9635687c08ebb1ab477e4065819201922d6c6450efa2e246078519096a4b4c2d64065876601923a7c73d0dcd1d26232865e885b0b741fe873108591b7e20e821f1826168419a847b1711107619b841d067518865dd84af09ee0d6c3b286a68c3f4ec410185110bde17ac36e81788bd33c5433c867503e21d7c6f944a3861a316a032c2fd00c910763bd85e917110f7e72383df083912463218d66883b17ec7238c07043e107419c877b1712110623d867a883b391c10f85fb180e166420e42e385fe0b8c72385f10f46087c5be8339083b19ec8b58d6685c70bfc3928c070e4203dc89f8b5f0ef907ee257863d0d5e1a9486581fb16f1073e4a3830c80f701ec54089c3039e1ed4545407b80f62a143a48a8914ba00a46578a770462290c3c18b3f12a225243ba8b6f16761a2c1a7848f0202042c2dd8a7e839f29743a48a8900f62a1453b8231148628344c689d10f06252c4a8894912aa2dbc5eb8b3b0fae514c53c81cf150200a45468caf0dbe11047e0907121ca22cc1a78727020e23bc49c8a82839f252459d8a89046228344c681cf14fe042c2bc8d5f0c360b8a0e7c95116de252459d81cf020208c420e83490eea31b4345441d87da31943d887272616376454341cf84620d3c1a683ed18ca1dd47348d7e80f7073c4e1874915121244545878312aa1f5c6918a430e922a240e7849114ee297420e87830c0e29fc251810100f51526186877c89474dc43a28b67002212dc2dd407b8c0e29fc4a98c2b12962ffc03d93710e9e191495c8b6707da00441a78227164d01ee03d84af1e5229ea03dc74515122a2c17d807b0f2d12460e787b5138510763a48b371511073e3a48a8914ba2a040e78b3714ee290c0858a8900522a3436f8727195e28344c689d10eba462c1a7877705ea089c16087831292239430f86210b622c842478d050d4e12447d58a7a839f29fc3a48a8914ba29dc5408029151a1b7c3938caf14861074322877d039e3f1453d41cf85ce1c9c506898d13a201143c489511292255460588bf16761f5c8738e81221a4a2411386a9091e12d426984d1061a15242938a79164219bc0e7441d94fe1c9c5448a8100522a3433f8a5d141a26344e88a870e621cbc20e8a7b008a1e244a8895312aa302c45f8c2b0fae4a240e590f90f9a22dc0e984a3027e10d42b292fc883b00a47e284af1f561dec32486a700a2091453c808d059a0b4c20e83b08e931d245d98a7f0f6e2afc54083771fc616fc6fd4bb38f6e542a3a4c74900c22a0455fc7b71387182c54649698b862cca3a4c37718ea29dc52e8377150a290c53d823f14fe16fc07c87930ece1edc0418a8d0c162a0236fc7a9195e2f6a277c19d075913b632288bc86ab0bf4447891512da34ec4b48e7e86632a740aa805906620ddc00e8a9b0f6e2a8c6e7891518e653da198ca9902aa01645228a5f188a0cc401f8a7686632a6c54e8c75152201144c88a11188a29dc3db8aa32416074c0d582ff111e204c45d8915027a04fc8f98d3b0fb2185c05493cc82ab016409d8a9902aa0784099837514be31144eb415582762a6402c813114be311453b413b86e6471c0f087b713fe055c09d85cd1d6a2a34308815514fd04ee2e68059165625846bc813b15ee2bd457e92f117ca1f6209dcb2b12c235e42e68c4514da2ff453a8155179501663ca8331157e13b4a9380591b5204ec74a857a8277) (ReplayFast.packedGroup 6 0x874039816d250105ee0e98b11147a26f45ef8cc511fa258431391530f3623ec30483cb238233ea068c7b91622042400684c30792034463389610e36296c3ea94fd05d22f944cd850903f60182068c7b9162203446518aa281a325dc24085c90d7649540688d688213003453a8afd02122a340bd81890b921ee435e8b1103ae2f84026830304da4d6a181cb1115fa12e4622426d8d7a2f8454687b916220f242e4821104da116c8428dbe84db0c142d084f91e9e15ac0dc8895082600420ebc3c915fa2c143158a7504222a8c0508bdd10de116c6058b6f0d8e36c4021848f09e9062653a8afd02122a346098a01137a28f456c82110792319c6228dc112c21bf417782ed10da075c842417b94ea2bf40848a8d04221ee458883c902f62b646538dc126b62a8c3bb938f16aa3f5476d417b82122a343dc8b11079229d40068afd042217240bd8b0b097231843168961102a21b4637866082f7003435a8d6f095219145fe810982121ee400e8b1082a70bf48e68b888213003408482fd05fe054ca0987b90721054e2e18e6282132c14006810902a605ec0c48207182506260c4800d160a04245518a750462054c0bd804d0b861ee4599826d054728dc524426d9622170c57e862b00b23ae435e8dcf08b6245458c84f48313003457e8b050c5604245518a750462054c0bd8a5b147a26f45008ad900c214245fa81ab0f722c441a989611a5e1e6c58583b3149105ee2e1818882a70034a098ae714ea04245518b05046200340268a5b03a6042c76a80610b921ee41c881530ac215b42b5916302f60fb42e9417b87520eac300826d02ee00420a9c6bd00c2172484d909709ee11f404880a5241a15748b18da3144a0a8c9144109801a0dc40848c7500c23b6a084c37112d20032059c53709e100360598a8d02a6296c564800d15ce29d4084805d160a181c2898af306e20184091940519221adc63180bb0daa087c3368491294504263dc8b1101662a3400e800d01662a340848a7515fa054c52d81d3159201145738b050932181c2898af306e20bf40bd8913290e38fc560417b902222e409f84d10192116ca59410995ce250c0bd40b394ea2b240a98a5b008a00340598ad91336036c0e983268167054c52d8ac9001a2b9c21287b9162202cc02c830281671ee40a98a5b15920034573810901661bbc181cb1114ea0c440228a3d1402074c1e48b2b12c2259c3e787d70c1e4a5c68182b700a20c0a084c4250f722c445858a7502a6296c5648045001a2b9c51e89bd1402210c4248c0b17fe30ac44e81d307922cac67283d10c1e4a5c68186f70df2042415b8b4c8167109435b87b916222c2c53a815314b60c445648045001a2b9c51e89bd140211444b3891b118602cc582863d0eba2cbc7ab845b08f6089c0f88205099e08841298285054a393426e83d1034a2cac16e8cd081671adc585804515ce126464084d309a21c9c2b0845b0ee238cc16d80b288a31ee45888a7502a6296c1888ac9008a00345738a3d1402206c3eb81d30792114494b8d03056e014424a830288a322e44898873084a1adc3dc8b1108a21d747ab8205173a54bc0d544518fae206c3dc8b1116160c4453a8ac902a6296c022800d15ce28f45008b051902493c028872b06051096609845114ea2b240a98a5b008a003457384c511821094a7a845b09a1131643884510c7e29d40a98a5b06220034564870516d208144ac8b9d03561b9c39e8b05117a144a233c6b111ad11463dc8451162110962478499084a2c12228ca7515fa08440a98a5b159228f44de8a0113c50c0e1e48ce51a8a0424085889082a729d40a98aa3060604c454687b91622329c0a98aa3060604c45468a75001a1ee458882e90b9a2bf435b83c908ce1144314863d160a08c434f8c5e88cf318c0dd8eda88a32c444e3867686c3167c2cd80f30e264912181c00d0f720c0c358894306c22c420a9c153001a1ee458883030d6234741b0ca8d079236fc546800d159233143fd92e70c7a116c7898b2e86072b9c0bdc0611da5054e1b989ff0b9a2f840ab87b90d6e2c4409d935b060a3a8c0a994490c9a22f2032c0f50dbd0036032800d15b23c8c60989ff00ca003456c893d26b605ec4ff8065001a2b6449e8a8d0b8e0c0c31e876527890c0e1e487951546171c57e87f30d6225844a38d35161619149e2417b954627fc032800d15b224f453a8b0504622a341748c6712c221e4632400d80ca2b2453a8a3d137a28042c287b9162205ec7ea8aa3001a4e3c2848361160a0c0c54686b717850c0ea778c6707920ba418143618f7216140328fd5154605ec58886ad0c7a1d945e18b8f151a08141b0400d80ca16147ea87b902f62c440d58c0d12c221e424586ad0c7a1d945e18b8f001a2a320bdca7515fa16143dc8b11159201940bd8b0500c218ac5798509217a2d745468cc506ea25843cd83b318ad05ee53a85850f72097c75c8afd16222b240328a3d137a28047ea845115e614245ae8cc502f625845469109079e141a228d38f0b5a06ac5468dbd0ff62582032c56f15b22b2452d85a714ea28f44de8a010f722c44228833d08ce2bf412f80651151119e53a81d315b22b2402286b700ca204c672813f0202036c5468d1d06e20bf45cf916c88a315bc53a87b91622296c0e98ad91592011451e89bd14022a8c6218943160a)) (q (ReplayFast.packedGroup 6 0xdc01980391896246c425901f1399174e3db8a0108e227b401b803913a2174c39489f518961ee44fe8a01122a2ffc30f8c0d13b1187e17f867f20621df4325861f0c1627a230fc061127205e404385ef2a4648a22e9c7b913fa18ac33f803700721a3c48a8b6f12e237843d681ab07da182c4f480611dfe187c4fa44718ba611c43dc87a9006e00e435b80510356195461489f50e0a41045b489590c7e1bac22786368cab274434f89fc88e311c43dc89fc88e311c42e9c7b7140111c619f89e50cfe182c4f48061162a16fc4e484710f1a2422238c33f13ca16fc01b8035007231ac4ea83fb069e21ec43c8b6f113630a481289f51b7606aa19fc60713d200a412cc6111401094e59c9000844b190c3208206839f0bcc9e0415784fa09d40b981690a1e01ca09ac08d011e334c51240bb8f722bba057c8f715c9027633c844d171d026e029802100662d3204cc3df0b46120c23d800b1aad025e24885a280f3124433c407782da01ca03acc370279014e5048099013a014c480895280a7014c3c18a3480a7014c363405793fe055a029c1cf141a02bc0298f4126260ecc1dd83ed142a015c50883fb0f6e28f202bc2ff1a7e38640f8824701220b346694053839e014c44d405586e202ec63540538fea21143e78a0d00ea01dc02a807900a6015c0578a130136025c04c8f9704b20814113823114220bf41b88ba3066e04040648135140a07846b594b8839f0f2489d8f40815f01e403b807500ae014c02a8253147e0cfc17380af141a073c51a87b914720f243508f410d3a226c1028e8e839f02bc5068225039e1b547ab8a390dde1a820e7c0af141a0cfc1738205039e28e41e492571e81073e057833f044a1aac3bd87b5147a01443088a15144222f40e74225815e283419f805500f2015c03b805300ea094c51f88a10e4628e436a81f5044902be05785d3067e0bf450882ff08e22852318c47b06a502be19f82ff142a0bf450880af14721ee451a8471813602641f790af087102be00e80af1409038e239859a815f28d419f8b89087a094c18882e700aa01e402b807700a601d451f89c10136025c4be86c30f06252c4a889531866302c615825903be18c435586b311422864316910108e202bc6e48ccd1dea038a318c2fd14221dec04b8099181e1954510433f867e18c451a433f84a6015402b807500ee01e40298c5b11420cfc102805500f2015c03b805300ea28fc7cb884318662e0436346318c620cfe02a807900ae01dc029807504a628fc19f8a0d0e3628e439186a514511c8e10891a1188e3e5a352c6a5146a0cfc506871b14721f847ab471b867e28343528a350dab015403c805700ee014c03a903b1142084436146a58d4a1b1e3dc8a388d4b094c19f8a0d00aa01e402b807700a601d451f869d0d430f2486c8f408d3b01e403b807500ae014c3778dc90c7a2d5a19fc33f146a1ee435045d3946a0dd401f4471986e025c04c813e867f015402b807500ee01e402984711142094c19f8a390ba628fc3c08e911296254c4aa83b317be30ac3eb83330192025c04c813f140a4c4c07a836f143a28440b1869c88e3174c0648097013218f4355878512a630ac5c8813f01e2281219fc5d30192015403c805700ee014c03a8253147e026c04b80990d4a2284316878112a2254c4aa8c0b18561f5c12c813f140a03d450e86c706660dbc5089313067e0fec6a984708d8f0ecc7a046a58c7a032404b80990f0a25444a988bf185604fc50280f1180e19ec33b845b0d5e417234ec3fb08e11956085813c8c63081436142538136094c51a80970c621952129c69d04a61a8600e8a3884a71a841298f551451094e506869d147218c446b822704a60f24605889d1e81094e108809b012e094a350c959040a1a7451c8a0d0c62191404d809701320f2421d889b11322114436900304a6028418b8a15044e284417386a121d61a946698e4b21291b0e3c18bc51f2d034641786c30e461c3433a93d701a214bc9b58e4713111b0e7ed8c3a8d3b1ee451a86310136025c32ac78312a2302c12c822711ad18c631886b1146918c63c189511816026c04b8259044e1e1c4a888bf0c61174e19c83b30ba518c63228097013a1cf435988530d51174e3c18c1f1e8116b623985a08adf4e2c8f3449f96224d24856423b8c7e08ea115ce830456312c2a8849e8abb191487045238f361e5c1e686fb0fd9144e24b8c4a8a0f50c42dd44f78c562b72278c9f9136a2c8a26ec63f2771134e23d870e899f19143a744c585fa35ac88c8f108973525c103449588e647242d0447f82f20eba23ac30d075d1146005833901923262212c313129902ce2de92b11efa16844f7804d010e01cc25380b2872309fc063435387be4782181c63105530bdc42b426d8ef60b9c5b5418b8316063409f420781d216820ebc01b0c9a339a0c4c6f70d3905ee154819d00e5048e3a186e704de4b52084d16f0e6a0ff445a40d18c7e20bc38693d70cea2d0423f847501222354673400d801a042435d80d1151a05ec2e4848112ee048c32a8c6309f238cc2b6875a82f7003408480d1151a0174030817b06e23a8476d417b82120344546800d030a003408480d1151a0174030850915e61ee45888ad9160a1aec261804d14b63b5410385c302f6162c2c480c908b6410436184f50ada129c8b1913f043e) (ReplayFast.packedGroup 6 0x39a4bdc30512f600424bec0b502250cfe4de89ad0e5226c2051c17701460cfc17f85ed08ae1df219fc177067e17c42f3433f82ee25f468d89810052028c2f68457117a0cfc0064981894a41ea4becb4f014525ee20982ca92e333644a0c0590f2d028e0bb85e70be200a405187ba839f2c3c57e92cb1609028e0bb85e70be24efc014830d2122028c13a813507aa104c0e1800d084640c406380c90b5218440e740a3811e028a49ecb490dba09d49144637a5ca18dc678447f8c82190c23f493981de086448dc36f289245b2101c20322c609d40bc8b28921b094c42b49098df21bdc24c490195c650b4303802915dd02560e881cd012a126247dd4ad0b6123de58b887691df1a8434a48c3839a044a460c3c729c522ee73b8ad089ef13dc56f48b98d3e1262291c68f09310a261448af4839f2b94a778a7e806700cc0e7405380a6148a289c03300a6144a278c05309e122d60299066808f00cc0298046800b00cc02980048313014c0c448a980a600cc55248a18066014c503489d80a600cc604489180a600cc6ad488f80a600cc695488d8066014c69844db8066136a337c0530cdd118e029803308c502e602980330171125e0198053092d21ee0198053128110a60298033085121c601980532165085602982148567014c01982b2813f00cc029809e8283014c0a0485380a637c2088c0530221212e0198ef6909300cc777484380a63cba40dc05329c9199601980530cc9150601985408ff7014c01992fe8fe7014c019944e8fe300cc6fb47ed8066433a0f3c03300a6079a3f5c0530066469a3f4c053006632ea200c053006610023f3c033216d1f86019805321f11f5602992368f9b014c44647cb80663cca3e4c03321451286019805309411f16019805313151e3e029803313011dbe01989a28ebb014c505449d80a612723adc05320f11d5e0198fba8e8700cc79b466380a600cc331472380a600cc798471b8066014c7c6470f80a600cc7c746d58066014c7d946c78066014c776400980660022361c0330f911a960198d048d4300cc3e2469f80662d2a34ec03300a62c8234ac03300a63772347c05300661fc233cc03300a61f3232ac03300a61faa03fc03300a601fa30fc0530f9516b602987ec80bf014c02f456f80a61fa2268c0530fcd12660298ce0881b014c592433f8c2229fc5338ae5183a2a52191ca7b158e298c60e8a9085172a0c54c929314d60d0c57d4289950a29b44778b0284db2e0457d8ad711e2075432f412b86d204ac1b2410d80a600cc24c810d0f0d09665788afb15ae15cc0ea890c84a7506c55941f785fa3ed20decd990b6d0536930807280eb17143b784af128e16dc324827e8073014c019888105e22cb42028f0521be10342a98eed00fe02d40588855114639441ca828b1fb100de0fb80e70c82088a01acb890b9603d42d64033829a09644fc803313aa1a3c19189d1006e00d41a68075139203d41a783fb140200a44f482e704da27c401c89e50e8a4acc8528c5b0efa435451840398af2096412989f8806709644fc81bd04b227e419f89e5139a09b44f8803300720a247cf863d13ba1e1c2b78951040a22fc268845b0d5619e22b7c25913f200dc0198bb68513053412c89f9006e00cc3c18951181640ac12b89d1040a32a20a6c14d139906f603a89c8829b278412c89f913f609644fc878304da27c401b8033129625445ff8c0b04ae08140a689d1205640ec30f414d851227544a98c2b04da27c42b78d6b023e0c241b78f9f048216ec93a81bd13fe12d4073814c8adf00cc01a856e851300dc4a48b3b0512280401a8d088513278412c89f904da27c401b8033006a00a44f48573139a1a544e8828913aa19544ee8787176e252c4a4820517be2ffc59d85890b160d3422d846b01920b9c17889ed13b218f433d8e750d39195632a89e504da27c4257828913c21a544e8802913d215cc12c89f90d3e27b431e86af219608746f58ca48d3f278412c89f9139a0a244ea869513a200a44f48573006e00cc01a8783129625245db8bdf167608142c4858b069a196406482f113b239d466b89fc851309644fc87830caa279414489dd12a630ac13689f1006600d47cf856e851327344f0802913d215cc12c89f904da27c401b80330f0e2edc4a5820517be16245ae845b051227b234ec3390dde34b44fe46958caa279413689f10d1e4644191468f84b22cdc4fc46558b4e278412c89fb13f1187e63389fc8adf33944e442598ade27943db82588adf1ee42b785bf0b8e27244fe89e104da27c400e8c7713a115be4fe89cd0f6e28042b789ed04da27c400e89d10d62311434a80010e7a19145af81aa8adf187c3c7856f04da27c431e85b3096a1c3a2b7c26d13e21ab431e856f181e1df22b7c26d13e21ab431e87b913fa27441918877200606ac3be830d061615ba30fc26d13e23a844ee86ad0c7a00cc01c861f09a2116c3ae803f0ebe3c4c59e461f84da27c43568c8b139200cc01a888e80eb00cc01a81d300e9174e3208e0c84db00dc01a80390ba625444a48b6f167609b44ea834d0eea1a2a238c5bd192509b62e9895116de09b44e88fbf0c523832136c47113f200dc01c8e430f0627b44a5895112922dbc59d8fbf0d1a0c8c31486330e4e27d43be8c35060a03bc4ec83b50e0a2c6c13645d3a00a11c62e9847113da))) (q (q (ReplayFast.packedGroup 6 0x1edc5888b030d5a171c5e18c8b15160dcc55094a90c162c24578863f0e0a335403081bb187e048c00846ad8d6e1ab43a3806113ca2fea3a3c7b708f11ab63db835b0b7e170e0308478830b173c0c2902f070506162e786bb0b860d6c0c28481044a3faa0c2c1850f6e014455a938f08f117a69c794110355156e94793c4894b19046dc44578c82113c33a43018602440a1b1c7191f51080e995863d0d5a2d0a0a1c77b128904ae09587b71db504ee0c98d98825f035406e88b8825704ac0d5812f0b5200a400688e700a20074a2e92ea825f00a4006812b035604ec443812f00525194028413b91ce00a4006812b03560fd41dd813b0f2201849758be10c661ca473f896f12da35e45ff90031a6a2e84976837105fa25dc81e94bd22da050c63f918327963a0c92789a1014e185c24b413b8052003409581ab025f34740008ba082574e3c101812b025e1d845f0813b01461d1c45e8363021d04ee9c780a300d2460c2f6855b1b4d04ae9c7812f117a080c051812b0f161e343b380830d621adc2d0810f0276233a095d38f040604bc45e8be102560d8e1b88ba10792239c4438029001a24ec31e8983106e074c526412ba71e04bc5f08029001a080c45e879306c607f40954363860a17a425285e70bda4efc298859508ae4244063952307da0d8c5d086a718ce52944ad45e9860a01a40bc864722d904be014800d271e16a409792eb003a2e84358800d11ce1f4ca9785e88fa7329c976412f805200342d483fb271e080c44380a31cfe25b477f92ed25ca271403282ff1b7204bc32084910fa527162d48ba1226a239a101c0a3285e1d0481880710e1609d4a4e8a2f0dd2080c0bc851717424244633801107da258444a88790b5233d4a7781011a85260e01492eb00a223cc0d583ed060a1df497289458c8205e4a53493ba5da016462248f98d1e2422473c83714cd221e57088378c22181c006802903211996022854507d227ea2dbceb7093912c62588e5c89a717e472385f1248e48f447c44bf8902089420141d78bf2391c2f8827303ad10b62d6886287d3202c34a43d584222f9a1aac60b1db22b345278f23152d0c861e591c3180106463db805481770bfc19a8333061e2ca409a80fb0322005c0be80e680ab01540d58051007e2b3405d8a4f06ea27b205dc00d0efe02ec5788055021345840d540558efe02ec578805515d229a40848a8106aa0c842598c4486ab01545748a69194e2a5a190c00d007e2b341828ea3117a19343088d8315b50426006803f159a1dfc05d8af100aa0074575832115da04242e48c7506ea0a8c76b4109801a1dfc05d8af1003a2bac190810915d90c86534805515d21ca44c187e5152d042617f8055001a00fc5668ea30a923aa4043861117662b6a01fc77f017600345788585007e2a5c02a8ae914d2269460e8a8107d22bac315946702121f94a3487330cc900fe76d8a0715e23f54527800d18ee074c8b08a8103560dc401f837100aa2ba42c28aeb068e0d545768a4907660f544818d3713d10ab6878893b1c5904f61e684d0817f47943d6405580aa1edc0064055940e2bc453480550d6e02fc09e805d150217a422d82ad152e2f847ea8acd138a2b6a156d135055a1eb40f4c2270e4e2cf209ec6b700aa29a45038af115d63b5c5e18c8b15020dcc09e40bf80fa0dcc6458ed680d713443b74055940e2bc435b8055017e18f402e8a810bd2134c03540bf80aa281c5278a6915e22bac05f8a81027a07a432189f51dad07a650380bf0f522bac02881ab15e229a4540813d03122bb40f486ef165625846bc861118e62b6a0f4caeb03a6281c57880bf15020f2453487a900a206ac09e818915da23cc1ff842d0d6e26942018675157a120c23d80450c222b6c6c18b9503d220dc08080730a8633940c1868f1026242466441898c7e22f209eca9700fa4e4205fcaeb0f521adc05f8a9700fa12fc56d85bf17f604f43bd8b890642251209eca69046204f443c8d79069e040463e85b715da123c614413d92de221a05fc7a906e22fec76d4055940e1ea435b8a4f15e22b3463b8a8112862bac02a88e706e2361476d405594d2293c50387a903a62b345788c771502250c5758055040a45840d582ff0d6e269455e8b9f008a239c1b8916d017e04044b0896f027a31f48a98797102e2bb45b7924f0311239e5038af118ee2a048b081ab05fe074c03e88e7110f39fc50240558d6e281c578805516d201f44438aec80d7293c54b807d05d201ac56d85bf1ee6319a503c77f0175281663e8aec9403067c1f0833493fb1a5441e823891f71ddc48988e511f527ee0e98ce524e604fa4fcc26304c2227249dc93b172904ae183812a93eb16fc4f289f10c8211ec70680f893e303bc092916c8983120427a84f90aae13047f540658b9a0dd403249ed83c2015a462c8c5093127a61f6950093cb279423d8a2a93cb40bc6c149e381221d2c221438b80e20e2a4f0c2fd15752776043859e93b30244046943c93ab02443be91ab21d527461bb8bfa8d37192432381250ef607041b6869b0b7521ae305886b15dd0d6e3db828e86af03bc1ad80c6854b01b41ab82a5172117a631e85e88dbf03d41b785c10dbd034e20d80d2939f30b433d49cd8c1629d24e4cba50e8e382400849c18d723fba4d9c43905221f324d1ca8122e62aaa4c5c6410c86) (ReplayFast.packedGroup 6 0x12046528c53141e318c0a9821d03e607c40fa8bd129f2080c2d1804b2125080e7a7817b075d07fe76d92292089054e0ff86af0c7a314c6318feb0b9617242408f1502a603dc2d1804b1ba507fe357863d0902316c17e83071e29062e2cd859f08fa03b403941458be2051429e415580fe103a041c08314bd030e3be87b10dce0e8437386e516e607fc485847b018616ea07cc62b18962c744fe408380f22a7c0418a990c7e1ed43be8aa119b645d466e8a76810701e454f89910b52169c2e085bd148a2a4402287871296254c5ff8c2b0f6a2a843cb879b03961bf437d818b09a220244fd407980f21edc5514079840601e412483310106291407c8a910b921af43c9837722c206ac15185a881f309240aa8083098620dc54a85bf223a257a03cc5a90d6e09240418bfb06ee09240aa80830f6e081c03c88e1172a32d415690d109062a8c54d8a4501f2087c8858339227e08ec1d986931bfa2a7207cc2490f6e2a8c914895e80f32fec2df80f90b420cb403c4207809a1aec4bb85c90902130427a8377094e4adc2488c9282ab020c3dc86b1154200fc549801d06ee2fec2d441458be21b72098c45f0cb5020e098808314ed04c60a281310491020e0a286b714be0c440a282490b9a2a643dc8aa1188a1bbc2bd87b70d621af455180831535051612485cd02aa1e4a041c61100a22a540d59031028a064404190151692081a144c3c70fed092601f8a9284071ee455041558f722a84144820315320554124420386ea29dc1e4879b17fe00a4551805103560a2c1018a9d15360c8c09542898f6e257c55142498f6e2a8c4af87b9154200fc54985cd0f6e2a8c6b2837514ee0f2452f821104921bbc32883310c22014454a81ab187e40c43a09015169212e20aac795007e2a4c2e48a5f02662a64599837513ae54641e4821112c2370440a886d05ce055418f80c90e8e2d6414447478422364c5e344bf8b9612fa1e0c48306a505764da8a8907821e7c4b0895b10b221fc2bf8581071e50d40ae826511411ab65fc880e8c4b1e5c3cd9153053214ac45a4621846e0fdc1a441a992aa1f5c4a48b3b07f206a421a461d92922f5c1fd8c1b12a22dbc7e08619167e00c434a877505ea202ca5685af0225186611887dd0f050086010802504b517a613f85ba8bab1594312866f086911fe174906c8443190c3bd8959044211fc1c545d381e2262c5c844df92922cec5eb894b01fa08a401c4479930e34049c64429802216d48fb85d10b3e168426f883a8647245463940b9860a028c81887410f823a8c50d80b924510a2e35b8b44828b0f24188879518ce0c8c145896117fe205423c8c8514be08443158961102a21b46bc8145062e1f6c30e84288a9b192432380e70a99173e054834a8b8711ac757447985d20fec7d64469981a06aa147c8090c12183434e811320d909b625b8d5084b3174c4f8403f8f6e16140498dff007d04de0b08123903e1a72057c1910127182c006405d82060edc1dc86d480ab065c0ed400f8246003c3db889700c5003e147800f1faa09b4057400f81262b5c3db826d00aa15cc02e800f051e3474147837105fa024c56b87b704da01542b9805d03aa2bec5888b030c56175448a861915ca09649b1813708cf089c6368c4a84b309b40498b0300ba2bec315820504b10e0e5ae8ad684db0a3c0498ad700ba2bec9c781ab08ce2a2c1758f8508d22c24136891110e60e0c7ea8d8114b10e0e9d9838288d3017457d87b7012629cc2338f85271e06ac54582eb00c22b5c0ea8b110c8a4fa41da89bb210a21bc4418b61071a3d2412e86ef0e9d119e14780931a3a0182147ca730f6e2c44049828f271e182c02a438395f62c24478883304d90a3e1478123154206ac02e8afb05d22b1c3db8b1101262b5c1da89bb1aee21a44788b3b01fa089c233428f8246024c3db89431515048e3db85c30127173c09185bf0f6e024c14740b99c8209d40bc86e9112a145c008409381262b94234805d15f616fc3db86bd18d63e1405c8b03024611e483d8b950706411c2478a1b2066416424f85a1122a116ca3d446981262b94539812314b22b1c022907b172a04046728817117e2dbc2478ac70172017453985bf0f6e048c52c8f53093e116ca3280f8817302e4539435b8fc2126205cc6b10246296402e8afb0f6e2c444dc804d06b62a8468e8cad15163e145ec8ab50b9e16fc5fd84850c422b1c2f481450cbe116c23485a113de03248e48b65193e029c4098c35017117a60918a5906b62a842e785bf0d622fec0268621158e243c6158c9b1e51171e2a3868f1155121631488bc86b70cf409187b706b616fc03141bb963e021a0c2c05f11a5048e0918373030a06ec24288bd021e047c2e744858f6e4c32057c7b7015e2c420ddc7b702460dcc02e8b11162a0bf407a8ca9139607c46b580ae830b3654091c185024606ec098c6bd026106ee5398aa1160608c43db8b1100ba2bec54591ed0d7a2f8c56341858d62048e5508a730b9a017457d87b71aca32dc1ba8a8b1f0a0ba40498ae502462c0c7d68c351e4a26ec3148c9d1569048e17488f716b5024e3db85a700c501762e7812300ba061452c8a8b0c7a1adc3a381bb0b7e0d6c04989c883771edc58885e915ad061609181851faa1d942e386b70c7a2e9402e89ff187e16cc99f8119157e1212091ca730d6e)) (q (ReplayFast.packedGroup 6 0x2bc40c88aef03160fd43d485850f0a25244a989550c2e2f5c3e887d71bc2184460d8edb052a2ba4180835509be29a2180c7a912922f5c76d8de112aa1f5c4a987d107ea26940e98d490872189c1db83b90572224434e84990baa31547d3429581562a044d283df1fa64acc55e8a4f03a637e421c85d505721a720c5c7c115e20cc44a58bff181a1d94540818b15d21f045788af3052a0cc44a58bff1556105432987470f360ecc4d58c4924ca376407d8e65060239223a3caab052a2bcc20a87651502062c57487c115e20cc44a58bff05fa38342488e650f360ecc8fa8e6c8ca70a54579876515021f04578833112962ffc6db8652852b0a543e087468cdb06446fa8aee852b1d945408aab1b722a5c3e08af103222bbc0c58ae90eca2a044d286290ef618f431f86430c822bac57680a70662252c4a8894917be2ffc6058b6f16760a545669153181a1e6c3cb8aab0766050448487df100619b4064898b01f625346618c190e860fb4a25466d83222a5c540833506720814534837b046204cc345825701be287c02442958c7a2bac198895116de252c5ff86410c861dec3148a970322124414a879b0766374a244c4910cda122227ac1d31e7e189a14ac19115de269453482310d16123c14a8adb021a2af41b2c5cb19250a5613f8bf6812f0f7c24180968163190c31e891a812b0bc41f7894b129225544408b3b0fae0d141c6838f086a10cc14380b1012906a618480d3023e3302078c3d905fe0ce4078898b180e2df433d418b8f82062c566819115de06a4527878712aa1f5c4a987d112962ffc5ef8c3303a6194457989a515e2454c1908c0d0f361e5c4a08aab06ca1cfc02f926511a62a5c81182951f2912ce2a38622835306445778af3096606a460084f48ca70bfc1b78415170a31246cc836683532bcc1b2819115de062c5668781129606a43b987750ca50d9637d84f483532bcc0c58acd09660644577878112962ffc4aa87d706ca15a43a785750ae215dc3bb8949167622040998765150226940d48435130e073404a856f071e202c555811306962a5c20a83088353252459d8133134a0fb41848a9703521f4c2b7880b0d42044c1a6822914d11d3e8a984f486cb062c0c88aef159a1e044aa87d712a61f444a88b6f12962f7c259876515022bcc4d288a305ce0d9454b90dd05e61d3c1fb87d30d7a07446f4862708ca1a943b747d38dfa13d23a7c435130e074435ec8711bd10d960c88aef1dce26943a7836f15d60d9456d8d6b0612089c1f680d3259610d421989870a8607340e882b90a450d963a78aeb03222bbc77389a5176a184c35e83ed06ca089c73492ca8d7b10cc4c390f709321a3c4c982b9259512ce0c587d3081f2b34099819115de1e144a58bff0f2e29a41e589a5079a1bec02f88d30ade1f7c0c88aef0f0a254c3e889511816252c5ef8c330966082420744b39f2a408c024842f04b5062e0c88aef0ca21d9454087c115e212cc3c1894b18662ffc0c580f5102e0ecc1dd8aab05fe1af419c8aeb040a088c5e3838b1a71205e0c88aef0f82336c578418b83222bbc3e08af1149e336c3e08af103222bbc534878312962ffc3b28585134a0eec1e68aab0d7a2bac3c189550fae074c19089530fa230ac62a86270ade017c2a3880311a6062c2b346bd8f822bc43b28a810ca247544a044b38ca21f0435e84b315e2064466b8aee8fbb1e9c1d98fdc8883190422047658eca1f4a341c6830b611f4e57887c18f6a2bca3dfc2ef0d411d960c887648a0b2bb43198af30c2a2bb439487ad1ec21b4c3ec930b057e111c28288a50eb9188e311865511e91e4e59486e902da3902283c64d0c961b8c2ac850716511e4637b8cd682eb041c0ba878889a717ec26946bd8c9a006c7548a8101561af23c6d1210ced1e2e0c980168ecb3374577474783222bbc3c2874712951d3e3da819115de2fac0158aab0e8f2ffc6068af08dbb07240838138835f0fbc1da82e91296252461a888116763d9c3df8e3b0632365c1c780d5035e058445188210aea1a820c5c0451661038e071818a8d7b152455546af86de305c07d8e748caf0c14669813b82760ec22bec57d114515ee8a08ce682af0ba486f407784f609d40ab80110a16441c03b453d87f21a720c3d1d905e60d2209bc13b075102ae1da82eb06fe0644577853d15e62f4c5f48de1183602ac21a8433035a22443ff8331129630d444083190cc635b40e881d3201102ae1da82eb11362264436888106320e346b682bd036202ac0c381368a7b064457787851296400c27ac7b515e112e642e82e0881f269414b849903222bbc32c878512962f7c3a18588866306443c28aee851706445778cd903222bbc198819115de303455582ff0f0a252c5ef828b15e6103c3cb84cb15d214ac57685890c7e1ddc5348c5b117a2bac54b807d167d0a2e3d482ff0f2e1bec37b8a050515103e0c88aef0df6335a198ccdd15010a560c88aef0f0a252c5ff910903222bbc3c289491676252c5ff83cd052a19444d2849906621ddc3a181df0692439c1f68af31bb22502198c19115de269414a83cd0ade1e144a4894b17be0f2454083bb15560bfc1d98205063e1634a1b8a80863f119432b803310ad0c1e2c68acc85472c140148aea85172ba40148afc849318ec352423b95ae337456a41538d5e18f47f585cb1a26) (q (ReplayFast.packedGroup 6 0x74c86983b91661053e0808a5b022603d42e0814f034a48920c5c2111399062618789aa81770bf41b48de522d902ae2d18099090619cc4c4407d89a2332a01bc03703161ea40c887ba806f06445778037150202ac555818b0662252c4a48c33186a2f5c30b80bb15d618547e0869d109e062431582170d8201f496587270e0e0d9c18382ed04161ff491a826a86cf19348cb430783160644577803715020cc44a48b3b00fa47b454b89a512962f5c30b80bb15d63f040c4862b1c8608e456d80ab15560c1424782170c2a1a744a88b6f17be30cc1b3885705de1a94289843d087e2af4092865f17560c541834367934a11243528ea3014d08e624e82ef0af901f605d8aeb0312062c01b8a81066225245eb86171f82185434e894b0c2201f4001800720fe35842c1407d831618443d48edb03222bbc05d8aeb031218ac01b8a81066225245eb86171f82185434a883d0d3a1a3c4aa87d7167625445b7894b186a30cc4d2831b00fa23043d684990d0a1c8c11c8c5505d233d4a5680b50d8d01f611380370322062c0558aab07da01f41828e52863718ac91a847904260bbc3d58bcf0d4a10fc626421781762bac0c4818b006e2a04198894917ae185c7e086150d3a213c4a88b6f1296247c61980ab0f522bb43888d3b057614120c4c191031600dc198894917ae02ec575895116de02ac55587a915d23b6c10b87ad07da01f4182818915da0c6c1ab4363847207940038cf286af0df4a448d3a8637047c1b682271a75085e0c58ae90c2200dc540833112922f5c30b80bb15d63f0430a869510161a3c42e883512aa1f5c59d894b186a02ac55587ab0e522bb431f88bd152e0ba48f68cf516b610ac11a82e1042e10e418d81d31ec50d5631e88bc8177062c3d48edb031602ec03e83ed01562aac078c305117a2d64324864719e2049493a836c8177062c01b8a81066225245eb861712aa1f5c4a987d1185602ac55589a5118218443d68adb01762a5c1908a4f03a6351421c83c511221264078819105822b32190c11f060a3c842dd84b5252a3c441b68e4f02960d5c0b98ec6858304cc6638101011102ee0c8818b006e2a04198894917ae184456d8c1b12aa1f5c460861712a61f4459d894b186a2694174815719ea10ac3478101093202ec52781d3011203c643e8d41157902ee0c5819115de00dc540833112922cec8f6822712aa1f5c4a58c3505d210ac67a8bd702ae184456d87ad0e4e306c460861701562aac4d281330d8e000c05a871b11462b3431485c10ab500de0c88aef166a00dc52781d303222bbc0c589a517ae02ec1fe82c115e21e144a5895312aa2ffc3e887d7064203c2160cbd701760fb40558aab182e0c444d183d9031601f401b82ff0f523b6c16083630d5e39d407b904306aa22f46cc808f0d363d421b1c25d123a244c5eb830f18b631f42828aea86ab03ec713904285830cd41b380fb037e410a05dc18b0c2e00dc52780ab0f5a306c16080bb15e10b060e9819115de062c4d2878519b632244a9895507961f443eb8439057203c63f591c10f2d02ee0e9819115de0c443ca878512a6255461587d10fae10e421a82b911220a4442e888b119a0f4c02d818d0c4e46a42b3403781562aac17f831103161ea40c88aef026600dc54b807d01760f6407882e3247e0c3c5348781134623a409a92cf0c2e187476d8aeb0b822c7c27985b481e30644577818b159a1e144a4895517ae2cec3eb86170c221eb460d80f119860a5614a87ff0582037c0c694e2858302b42e74295900e1a3c7b182c1069d03c63bb80f08517330c4a680f18aee1b1a05dc19115de00dc0c5807d134a2bc405d8acd0f0a335c644828b0c2e252487282950f362f5c1e58c1b01e102ee0c88aef031600dc5788ed7152e04cc0558aab134a03d495992b10a7644fc1028a690662336c4a589511292185c1e58bff18162f5c30e930315d61fac26591d515d900de0c88aef006e2bc41b780ab155602ec84685210ca229a40c589a50c22335c3c2861715b6252c4a4895506122ffc5eb87d707da454c30a88b301e3223445a403786de02ac55580bb211a01c40c88aef05fe0f6439083c101e20cd43928acd043a00dc064836319861aac262856881770dbc0558aab05fe062c3d4835507b22aec05d435583222bbc574878112962ffc19e813303160a542c28354852b2bc4207879a8157064457780ab150219b4578818b07ea0dfc3d489a5052a2b343c2894b1292254c4aa861717be22045eb8b3b0fa21f5c6f086110e4e3b6c26f8561149e0c0454b82fd06de35ac29381d10ca601bc038852112fe10bc21983b3076e0cd424c898b0fc24814576442f87ea1f24217881f09a20a1c810465386de0bf40058b8516e1149e21a84390c4e0ecc1db83b911220cd424c80c90a4e16422b0c72707ea26940e98d490872189c1db83b905b622442b084990aca1c5c55e86b90ee1137e0c88aef03160a543c2894917ae37844aa87d712a61f4430b894b159a0fd44d28ae909be074c6a48439076e0ee4448849908da47044ae44df83161ea40c88aef0f0a25245eb8edb07ea18446f08b3b0c2e252c0558a810cda2bc45278301152e0bf408f8d6b06de137c57582411396301407344df86de1ea476d8d6b023e1c9c33f8e7f098a043c57681f917e50c0660d82f10072000c36342958cda) (ReplayFast.packedGroup 6 0xbc032805900d21edc006807907f6323a0b6c02f00ca00fc04980690f6e2904006416990aa0aea0a2c27f0b69019626581450036190423d816900ca1adc78a41698b7e051423d85a113de19046dc91c8828b4b940b4830d0b7e00bc5ca94190b3e051403681a1184905165ca9419028a01cca458b95283216fc2d0827f061a01a4a2f89d082d34b94a188b94814727641224093812600dc03487b9001e1ac405189470255028e03484cb014600bc35887b7265605a40bc8da682d302444ea877b0c8e05e49b240938f6e024a00ec7b9003a003a0a1c64504f625e42998752823b118c34e402f8f6e00fc017938f120a0032020c0410a9102e63be804b8ef61122020c4b5222500be0209031017200bc0b98740805f02e40258ea30c960e9c08e86eb089e00bc628902c805f02e475183a70c960474375844f0a1e24f417f8baf005e180c3d98eda823b390402080b902d21d0205cc0410ebe012c02081b91d4604740b680b90b46050c0cb40b988ee02e40394197801e00bc095416d809601040dc811d1d460bfc01791c90b9a14141b081438f4a391c13a83ac823b012c02081b90c9600bc034814301e6065c655811c8287012c02081b90286113c3708c510b45050e020873f005e012c02081b90c961bac80a8eda823b07143a0404f85561d52017c041009640c4017804f02da06e2027c5bf13de113483d402f805e40c4020804b009e01cc0a28143023a06e61868d8d0a910476017804f00e60514751864b08ee143c17f84b1282a4724008811d1729050e05e8ea30c96143c3b1404f805e40c42df804b04ea013c2cd8e2d038202e63bd830d089e4f42027c04b0b7e00bc02783db04ea01c405c9091061a2d2430140b9809616fc017804f07b609d40389031073a050c301404f84ea0ea41d6877b061a4f445a48453037900be2df804100961b5c83183ad1c8201b4628802e808302e413a804f0ef60c3428485bf0372010403989ef044311342d940418a7e01020dcc6e51636143c4f7807280ab01540e240e38b3627cc29f85310dc9013e0258e550efa191403481b91d4613f405c8275054e038c15684bd0b3e50640768c7d0b36464c29a82210dc609ec0ed855f038a013a153c7b90b7e14120dcc04b04420eac05c82750342391c039800f0372051409541b98172012c13a8e4704423a8c5dc81b8844302e40258e550efa19143718ea304f609d40b680bd02e601cc0088145054e14ec29b85a10b920882153c04b1caa1df43228ea3017a02e413a816d00e6051413d817300221b8c2cf85a30b9214d4110c4bd0abd02e60258e550172050c3bd92850619050e7518179076102e60258e550172050c0e0cea3017a0ec20a1c1430172012c3bd82ff061a1bb4227859b0b9a47247a784ee828702e40258c510382050c38986028287395460a86e722c6491c3bd864b017a06e205cc1430172070629f85310dd102e6025814318a202e20a1c59f0b46172440c9496817301cc5d8804b00e61dec31f8e890c06167c2d185c9292d012e034804b074a0e8c751903102f202f40b681c10286390437480b903c7146c5a085310b4502e63db80a4809740c4034804b1d46192c1d085090846050c376845320f5012e3dc87b700d2029418680b90096003c0f1812b0b7e108c21441e3861a01a407484fd018e0e2c0e183eb122d05162df8a1681730bfc7518069206236e46dd8bb9018e070c05c8143028a09d41cc8996828b2ca4374921b22c5050e3aa913681731b8c59491630a6214bc2d1404b80d200a4051842700960b3c59491630a22477a025c0a3005201a421391370bce40c40a2800f00d248a4a4e854916c619140258ecf025616fc5ca85b304fe242c1bb8c7480d30c1426580af00d23a8c40080b880d3144c1b880af0f72003c0a1806906e60c14265877d03c63d3c5d9812a83c71ee400789810255050e057830509961df40f186430285078e05780290f72003c26583050efa18f4289837113ca19043218179001a0fb41ac94a5018e256c2f3859901da318c3cd8e3307660882034c51324aa0dcc1b880af060a132c3be85c90c0201b424a80690c8618f435d817913021302034c527015e1ee400780290a26132c1b883730b92180403681e316ca0c143be894112c6248c2d0845b040207f499581dd00b20a14314800d01460dfc1d8836d075201a42d982a720e6123c9e7804f0e4e0ac430b86150d3a213c13386cf15fe321c57b45278f72003c28984cb0b920d642da812a83c7144c1b8837309961724057860100da125492a83050efa028c32781790d6a42442088359009e031c2f3859903c5144e2658c75060a02bc265877d0a1216fc5fd947d21e216844f792290a26115434889f11faa26645b24513a0f6132a284c7b90a0b04ac00743eb83420faa057c7b7015d13f62e688ec89e70c1475190310249137e3db833089971edc9c7800d007e2412224c64b0db605b41d7440f8c9627c21e9c1ab15650e1624880aa8663003458743078a0613f445c426b8c5a254441589550fae252c444894903a6151421a83b903221f2c42b838505f21a8410bc5030bc10646316894b123e24c42b786090de613f439d86cc829f014418889531856252459d894b14ea176c17883451e3e228c08085730af216045f785090d4a1b0c5dd8809100a2b244ff814f008a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340618af90e7e1ed47208709161a00a4377879712c221b44b387d7017207043158b010c522d9c3b3814382862e9400840b9830600a401b926503c2028417f8ea9017102860068a9f0afe16042b98777136a4d8405041e1801a2a7c2bf85810ae61ddc4da83b322c602865448ca70142212c105821303a61f2c27141c1801a1ed45868029006e1bbc3cb895b10ce1c24720873f1ae20b9c9328a9f05d22a248b181c104fa1b6c50141c1875e05642f084fb171a012c37641a396062a8414d8afa81871cfc06181c126fa1ec20afc1a30af5030e061815f0f6a00a401b85ab03971e044a58bff181a3b92061c73f0c7e07043d893830e7e1ec49af87050c7e1b940e088d50cee19ec7aa86b901864daa0afc00d0e7e06ac0e587050c7e1b940f0815f0ee21ae4355890b018617642d94201879207ce709890282bf057c0e041e1805214b42aa876d03e5072e31f873f0e0a1b940e081e1039507f631292bc83c31ae401481e10a5a15540f9c4570a3507863b8815f858a057a0e5c1ab037a18fc39f87050dca1ec40e5935f07a610641b380110a2a15642f441cb801a1cfc3d887b5161a0eec54f82f107da00a401b8ac50f3625844ad8cc510fe0e3412e81c115f2525c5ae8ad525622a246538a7083831c1426e41bd801a1cfc01480370f6a2c343d892651e462acc56a83bb0f3615cc4b08cc50b12116c1de824c83731ed439f800d0f6249941f6813b80ae2aca09bc02b082a0c140148137011a04ec1b6823d059a090c1d483b11782064c0be413b826e024420a80290382195a09bc3050052105409d813716a206e209bc2cb037a04da0cbcafb032e2c0a09dc305082a0db43be81fd048e1a6493240c19b461dc2015c0c1060a10541b6813b1cde26ac1668305082a00ac1b6413b860a1054060836d027607e4166839f059504ee18284150762064c0608c63060a10541b6813b00560b54932413b860a10541b6864303e21e32015c02b048d030620a83050052030409d83a88183030420a8305005206f40e0c2d124c906f6165828100da3662060c415060a00a40dc8277018106e696881c081834994060812703710306060926503561e144a58bff0f360ecc624874b037e00420d5c00d1201030693281ab082a0c140de80c103960b2c16883b0839700a46cc806d032639244d540c1801a1c9c5868415060a0db41138a3b0eb22c0c73080c0837b06ac20a8305005206f40e0c3a90f160ec20dec1ab05a206e63a5801083571054014808f011a06ac0df865724ca25ec03482010ebe1d8433b41aba4ca0034182841506da089c5868b090e4e06ac6788e4f1606398498541ab8e8a0c1400d84151e720db20d0c00d0b39065e0068727161a31e41b640778dce01dc372417381ca031a0b6c739025719e449b40bb8b12162c06c8870815f003491f4079882a3fa2032c03f10721e1402bc00d14ae1e84586403f94f2351c55a400f94b6003c7918aa2801f2c4452d8331001e2bf401f8a8d05d2015c06483d514e901863c2833080af296c85285c100ae0884186405794b6429499d8b1114b63c2426990a508b617e401f800f067a09fc2438bbb23e22c1201fc00f15fa0cf419882ff25664ac41ec80f509a617c42fc8e470bf6116c3648781061e548c7328205129623a409a80a5186605f45a0865f090e1e4c3148fc51c51003e007801d87b20b8a007c331067a170454682e90f0a252c61a801d0192412c007401d801a1c5c25f85c11e12429423d830d09a609fc0638173244a4512007c0c901e6301c3d38599044a370a006c7b700ca0074007837503c2015c01f8061006e181c0068aca80af015c007402f805200da007c01d001e1ee40b6400f8256003c00e87b9040e02ea007c0af032e007401781ab005201843dc85c9001e31d402c837100f21a4c28282f123d23eb2095c3710f7204aa0cbc01d032e0184057412b801e25a409541978a12065c2e4802f0356068403c82f10f721edc00786931fbe3eb20d0c19716a6007471f41978f7200740b6c00d0a09047631e8c0f18b5042636789f90d9902ee01f802f0356507451340938ef61532032c02f1bc500364ff802f03561ee4007803f00ca1adc0498ad114da1edc00693ed017601e4178893f06863444542839b14a502ee01f8ad10b7e00bc0d58fd518d62a141a8930881271ee400780bb00ca1adc01781ab0f6e2fec0288371012502ee01f85a7005e06ac5328ab9181a25844b387cf10f21fd43eb945300f23f54525804523e6072c33240658f72003c01f89ff005e06ac0328a6515a22ae45678c0d12c21f3c43688791376514c53e8079115e0dc405d8a4b02023ca2032c7b9001e27fc3bf811d0736019452984df005e0422032c7b913fe04741cd802f0f6e00340b6806511320c8ca32944280cb003ca32806482db1edc049c09300f1047601791550355024e006802f03560bc42df84051f5a2ffc3dc800f005e11a2034c1f3177d00be017850880cb01646e7402f812600bc03480650f6e003470f802f0f6e0034049819728f201a403c81a115fe1cbc3988e6b0f72019419f800f02da16fc02c92e91b9e21dc44c8fad231622cc17a8b9502020d3c6aa865d0cb6092c21c90fb035a04720d0c02f0f6e0034049819728f205b403287b9001e016403480790e5208c4a368dcf10ee361a0cbc7b9001e) (ReplayFast.packedGroup 6 0x345804053801a2be2025c645086100fe00687bb00531cfc06187b5007e012c0328053001a240401480370f5216ac3c0894b1866320c5ff8bdf0d820244041813a812307f4567408399b60f2c1e683b30f02252c6198c8302ce2ffc606879719ba22245ef899b0df618ac24c9101103a0b9c03384fb0dca1ba4326864b061e0ce406480e70b4a057a033c5e1036202da029c04b00ca00fc3da80c30e7e019c21e864b290a06ac01485ab005200dc04180530275020e0148ef080a700a401b87a90d8218ac3c08cdb12960f341e58c3317fe320c3cb816700a61bec70689350ade038c04180330121019e0068065009600fc3da80c30e7e050c0c08b0d15f229c45448ca700ce2a7c1b3819b082a091c6864181805200dc3c085ab02cf252c5ff8c671dc1050e06187b500ca00fc39f814282bf16ac30389a115ba13dc526878103a6336c4a8895318aa183430483cd07962dbc61587d10ade126431388030d1e01f459884c91639050e0068901005216ac0068b89005200dc66d83b30286072c1b38087282e062419c40c1810e03020a1cb8901ea2aec057830f0dce1ba432681e30446142c1c585a31b42121a09dc60715bd03064ee8d4b0b4102463c18949167625445b788a30c421f2c11a8e671c86154439c407b8b0215cc17489a704161f2c43091d303a2074c42540658e7e01943d84067801a46b40068067289a25844368c230f0a2be45d38ab280cf00345868ab515f6019c5394077801a09c2032c00d00ee024401f873f011a09e402587b5018600a41f68417263a106c16493750ef6192c28d93250a5a1dc435f8ddf04fe50641bd833500c901de006804b01861cfc3d8807700f600440e180c11bbe1afa060c73f0f6201dc03d8011038600fc01480c1234a01c4296844281831cfc3d88a23009600fc37286e9236210c414e8c210ee101ee006804b007e030c39f84ab0ab2155c35f86e90ee20a744f14077801a1cfc3d883ed009600fc3da80c300ee03041b39265144616cc2dd810102761dec3259431283209fca0b807b1b8a050c2af856b0bb21a5c041414382761dec01f873f0aaa1b8c3b88dcb13c504ee01f873f0dca2ec409d40c18e7e1ec4060873f0f62012c2dd835906be1df4326840e827715544f140778e7e012c01f87b501861db46ea8076818338ac20f4077801a1afc3d883ed0052377c2d98e2b020217142de81d9002217f42af8515024a50c4a0c841f018201dc5818a730c322a8203bc5150a16337466d807700f5030600685150a162c3457c8a7114ae2a7c0e98ca712062a2403bc3b30a0e057a025c03f0e7e012c1b3897900ee2d9c93e9265048a267a03bc1ab01821ed401480770b55030601f804b12f21cfc0c08645005212b43598ebf0952288c8d2830d0a5a030203bc03f0e7e012c1b3864500ee25e40c0904d133e09146018c48809700fc0c0873f0c8a1b9c3da80c30052012c4bf82cd03f201c48d28245014206ac3c0894b01d60bf450140eb986a515c84040a1a24e1ec2025c00d007e060432287b50186267c229804b161a2be45598a71181a258443689bb05ca2a22025c04b0f02252c5ff82e52899012e55a8afb14e61e044a58c3513760b94545403f80521c2c025803f0ece14cc46b897f171500fe00680290f6a1bbc01f81c1120101e62bc8d70807f00340258e410e161c2437787b501861cfc03c80eb007e2c345598b010f2e258443c8d27001a012c55980c315f21c2c38486ef0e7e04ec8af8a88807f04cc0c18029006e00fc66b89b9156a2bec5818aa10142068c3c089d30b0a16042bf894b08b60bc461a92b115160ed442540a1956a2b5c2b981a2807f047c09d83e50efa0b9c0778143007e00a401b8919014218ac57d41438b8203cc766413b823e00a46b5897f0dda46942dd40eb801a01e402586ef0f6a030c39f813b0286059c5868ab50f0e3834075416781861ed4377804b0e7e04ec3cb896118461e040dc41438e7e384a09dc029006e384c05c8783129625244a9895517fe2cec61587d70f2e211c55a8afb16062a8465689eb08f218ac11a82f119d208949c640eb929625545ff87d721da0e5a072c59f0b4616f479d40b9801a04ea050d1011bea15cc56b4079801a1cfc3da8e4100961dec326864b01721b64377876901421ec42af83ed214212ac092866b0b6a03940638159032606542d185d9170a06f403c920917d5039600680ed01ca176205ccf1b02ce1ec406383ed01ca03ac03240a1801a1dac36d864b0c9a1dec314804b0e16390437787b501861cfc00880a127b60034586841b024a0b6469b80b920a5028600680110ed61b6c325864d0ef6012c3858e410dde030c39f879712c2308c050841b024a0b6469b878315f229c46228a89017303ac19c8193018d02860068029006e1bbc3cb89670fae2584436895b0c9619343bd862903063f5c57c8ab3121a2a7c05092a91a2203ac0ac839114ad012e37780b919ae07843b3873f1c8249945b380b903061bbc3da80c300522bec550804b040e050c58142079372169c0148037040e36e45454225914624a45ad85810d3e4332103c783129630cc315865d12922cec174820b0426228c49485810f961a942b78c55051d012e72080b90e121bbc3da80c30c521934025916320a5078601480b90dde1ed40e0c03719ae32e205cc00d1202)) (q (ReplayFast.packedGroup 6 0x36c7b38d81005a126432c87430b1910c640a862d00ea057c66f81b887cb1614041837781120d6e0808cc680130ef40d183a506621bd4379862d036210c430586170c2a0ddc04883f506b621b423b84530d3a098c42c862d0aee15d4004805f0c3e232c4118cf302c20f9449240098aea15dc31683bf1f060e3410588850012248c4658cf288a721b426884531f06082c3ab447790da18b439888591eee15dc23b435b8122068c0d88883124212a41c6848d077e0d6a254c091034606c413182650d3a1d5c26880dd077e41da246c3950da6056427d829a88ef06c434e824309a2082c7c143778662185430b860b0862068c31681b107ea0b2c03282771cfe25bc4b688591eee220448f857706ee098c21bc26504850dde1c68cf307722312165c33107ea06ac30586150c2e16143168651163e118c0c48377171212d42dd810103de1c9c3d6896f10f20d120f7c43d031218b41658227048a06e43bc82b103de15dc121437783122c7c1fa858503621df4323846901123e742dd80e7044a031c0ac837724fa0ac434e868f039a19bc42e8e5110b6220c440875710f222648c5843688d31df43238b1f04fe3454125446385fa112222bc9bb0371114e06e8cc510da163c32c8f828863114c198827705d6024417b837f048e0be43bb82e71bc225bc6628d790356185c30a877d08c6115c79083090b76171498a843088c7020c4c2806503621b548b781b888af047c207445385d602441bf824705ce1614224c1ab0efa2c7c221c6470126049404443e590ca0e521dec651040e02dc1d286ef077a0d7c3d383e5089a112419883d307ea068c0328e7f12ea1f5c1d9837b089e166c22985c10885114e2078330889b0cc41af87a70ca211340ce837b089e166c1bc8d25081e06ee2e085bb1e9e12d40dd444f9c4a51841bc444d86be1e9c224c5a30b3e107e20f837a88873524041441f8a5e3ba49bb8379131213940c98e3087cb0d7c3d38725248e0f94041841f035510a6324864701d1108e2e58c26883f0d7c32885c10556106e2cd84179dd20dea20ac64927890f2e1af83ca881f184407143eb82f20de21f2c13306be0cc41e5c25306f214bc6d943bd874a0eb63058330839b07440e68522874b19443da820686074a6c303802e819f033c16a419781b201f2093c7a516d9034e050802b05fa00a43da8059026e081c57d8b0913722ad458186f50de6034c2c28197024e3c8c3a5907314b21ec456383ed195a1e24869895112a625541dc866f16de30ac3eb861f10be10e44028b31008a0b8439682b522e1065e20d84e881a71ed417e819701a613a40934197805e1ed456b857316062bec0148137156a26e458492e90a8606844a88949220237a45b7830305f229cc92783a4824f034c00887b1024e065a1d3c4ab0b7509b63ac82fb0aae09b2135c0930ef902863da83a7005600bc85d87af04d602847088059197109b6355950f13c5028606984b701421aa2135c7af01a60fb433f863d012609b402c8a59137204dc55a8b09040e2bec01787a915ca15e4539878704d60c0c4a4409386de024a1d3c98f005700ac3a2802901221ed454587851742252c5ff945712821aac31e877d185e0c321d2c4650c1a23ba1d1c63d1c6d00ae014809100561ed44b88a8a82830fcc7b6402b805605021d0c63313264b1a1cfc6330e562f220a0c7b51fd20242015ca8500522a1c048898d005e0dfc3da8a8b00560e7c53b86f70df21e144a5894917fe2cec3cd83cd12120504268881d07421ddc3e58621046a0d241fc86090d390e8644486671fe20bd41838066873f024466b8a8a873b15cc85540758d6601d2049c63d01250b4e6b582d30611027e174809e80cf1ddc033439b8eea23ea1ccc5bd1cc501d67cf80748163190405843978bb6180a1c8c5db0bfd00662ed8018802f176c00b417d8bb605f21c5c5db0a3d0df62ed851a82ff176c0bf40378bd600da1bdc5e5006d0de62f3803686ef4f8401b417982f200da0b7c16f006d0dd62f7803686e717cc01b43718bee00da1b0c5e3006d05c60b8803682ef05dc01b435f8be200da1abc50d006d0d462fa8036869f145c01b43438a3200da115c511006d0086010881a800f001c11541f78ef607da159c2b320ed0c8e2e2848c861733b40b342e58f0a02da171d05302cd02ae1ef80aa825f008c097403d81de00f216cc36f09890b560138870842b009410a42d180e2548a167c02710910b363c080e281632e2405840d18c7e0342165c647251d0b261828cd2858b0ff442942c18e8a2cf2156cc7b03610aae2fc9068854f0c2c269429d97aa06c214dc5ed006d0a3e2dd8557184212ea13ec6410c86049213dc0f701c905ce13f8172801b00341ab4279801a0b0213bc00d1fed09c600686ac82bb00340ae423b801a08ea0e7c00d039d094e006886a849b0034486424b801a505a123c00d04a50226006808884870034278423d801a40e2112c00d049905460068150840f0034a9341fd801a203a0fcc00d2289078e006942283c300349b041d9801a52420e5c00d27b5070e0068ff4838300341bd41bd801a0df20dcc00d14e106c600689b483470034583419b801a0de20c4c00d153d060600687ba82cf0034586415f801a2b120a1c00d0bad038e0068ae2818700342ec40b7801a2b52048c00d1511020e0068a5680cb) (ReplayFast.packedGroup 6 0x964041806703a600240d180b703ce024402880db02ca026c294852b1879059614b829918b2470a04dc33118ee0bbc3bb809b02c9079e00480530746096405b80830372019c19881d30eee00240d181b100ca079c4798e7f053225bc4b6897312ea33145ff87d10fae470421c82dd0fd626140c741e780ce0cc4004805303ce087c37783ed07ea0f4c0c08725182e065421341e78012014c12c80b7010606e4033833103a61ddc17381a303621bbc7ab8065077a1ae40af80c3008a11240f1834702ce079c308845b01c60a4c33d444991e639fc1d9896f232a0ce21dec065016e0cc40d886ef0cfa116c0f38167068e35d473f434786620fb41fa81e3068e0f4a0f3c6f90dee162446c8cc517ae258430a81e71cfd0a4e13e85b4830b0dc425d406780120a4c0c482e90122091c17a82f305e209640d5802f01060b9c02981a30dde06e40e0844702ce0ef416080650462019c3be80b30922057c20e8335008a08141d9825718ba1e6a033c6f70df2020c0e987770eea06c405b806728c6058c43d88fd01b206148114447803a0f641f4c335066603ec034430784fa043a149c02f0c12183412c877703460cb43ca813701720f4c17c82f7181a0fc41c3824312b6140c43385e0816716f42408f7d1d1a27bc1ef80b300e20e5a12cc259016e0a4c79181aa8527096405b82e70012014c0c4824705d202440d5826781ea1df424490a484b30024183816704b20cc40d582e700a6068c1f48267050a0a4c14b828d088e112446c8bd71cfe316c03244498eee1bbc2c4845b1736019473f89750fae261a223c3310eea0b9c0d183ed03c60ff41ff811f061206e41b68091044e2aa417682ef2076019413b844710820952223c913123a185461486d3088e090a1f4c7770eea0b9c004805303461484292852b0b1223645eb891d18b6019413b8e7f1bc21b4c1f683d3074b097492383a884cf0cc4133877703621c0c0c7892703a211dc4b78975198a1f5c2c5818d08690596198877703620bac1778165031e25bc662932084cf0cc40d883ed07ea078c1fe83ff0612024417782ed0eee1dd4381818f124e4c84426869f0fc21a3c46c826709fe2474369430784b209fe3ca818084b306ac0048053065a0e94048825900120cb41d28091005e04cc0d881a3000a24543ca81ab0eee1dd402986ef06fe04dc0c482f305ea019c2c4845b1d1a129413f818903720ef416080650b76123c69940678df22364662886712c2454c4848307103a019a1ded2171b710e963ca87770eea3fe41acc2e907a604dc0c4432d8f6a059a12ccceb048d081e3da8330831f017c496870282471aac25840179c22096200ac01502f100261f4877700120ef40d183a50662194410386f50de6048c00b82ed05de05944b78cc50b160c4c18a80dd05aa42120b2c31103621eb430b8c1b08ee0ac439881cd0c16126440f848d01ba0f1c0b2818f1131005e37781a30de61bd43288207074a0ef400483e902460f4c19886f101221c9422480171cea032437787770b0a52544b78e7f0c22182c03284a901c50ac63d6873108a5005e1e9809107b21614173865103460cc431681b1065a0c9c0348195002e0ac41b78223010610c403881d306b20e440bc877d0c8e115403285bb1cfe23cc071896f0f9a0634a7942b1802e065419882b1084f01cc305835085630cc47328427056212da00bc195002e086425dc35100e512de0c482f505e6065410286510b0a06c41118071072205e421e80330d4a23442b7845303a225bc4b988150fa22e64811444980120f4c32882070dde1c941ec81a30de61bd41d283bd07d2048c2c282e706620ccc19a8a01064e01a407d8449096e01cc1a8817d002e039a034cb29107601a225bc18905ea0bcc173833506660cc40d8829f0432289407382b1087a1a944188452896321d403244538c2e306c34e444985ce0f642c28b6d11b22f5c73f844900c90c9e04680690269048e17383d3066219441f681e302460c9c04883d906de18148b943278eee06c417783ff07fa18540e6868f0caa1264411932101ba0f1c66287ef0c160592091c3ed0b0a1ddc17383d30ca2020c218809105de026e1ff83fd0136182c30a812302c9026e06d81d307fe0ff466783270c2a238c04d83c70ff110c61ec9173182e03ec187833887d31944103800907a60ef42c281a3074a0cc437a86f30c5a06c4218806504ee12c42bb857101c612dc1f681e307f60ff41ff83050976020c1f4809122e60c3c1a3c6af068d0fa60e9845301b6204c09c861507d2045225dc11f06120db40dc8091044e0844a6c9170896f0ef425885750aee068c31683a506620024218806504ee182c37a81b11cfe25bc4b68d79123e06e47419171189a1a8442888c905762dfc2a58cf289630e94198843100ca00240d186f50c5a21644b78e7f0662068c03282770c2a185c31688a3122a2164490860b07fa1a7442784ad04ce079469d44ad8d3a22943168b7f19e6111c3ec4431874a0eb40d58651040e00241e983bd0b0a0e9437784a908620fb407881e289531c9417f8b1f0efa0dc41a8864700e605e416880e71a2a0222218c3bd074a0cc40d186f50de60244218889b12de1232229cbdf186a114a246c09103621eb460d84770e62073493f849888ef185c3f087ac88631bd437981b1198a21b4218808308a7))) (q (q (ReplayFast.packedGroup 6 0x1ed419882fd1d462ee42d18ee904a5079e17e85bd1d46046e09285b481cb006c3da870703ce0cc200dc01b06be1ed41d6409780160f643908483012e273c2d1401b803603d478480e30f6a1844198401b8f6a0cc408d801b00160aac207401b80de059417e87a70e3e30c407b83390446006c07281aa8237068c3da83310106074c08d83b307b2002c1e9871d07ea23cc0328a0f00a6182c226411b840e050c3d3811b1861081e037816505fa1e9c38f8c3101ee09ec19c801b044506ee7518bb9067105963da83310376059407a8f09035506ee3da81e3066206ec383808302ca081a009c70703ae1e9417f80af0026092a103c72513121e9c12383d30766352444c8881071e182c0ac822b006d06ee0dd8206870b2c9c3be41bb82ca103c03792b303120fec0d183850c1639fc129837900ca17445dd85b51dd206ec2d1438592ea1f5c4b788150002068c02992b30106074c21a83b30f4e30c407b85a3065f116c757406f8e2e0f7c4c480ab070a1e9c0378071065e3b0a1e5c60b14b50f263a0922a810311f404043c18f4e0ef607b8c30874b0c9c0be43539ac629d21a3c67b040a343a196c60d0d390c1e1fb853c858f3a0c12142a9846234cc927825704aa132416f819a852f2fc40b3429382e208dc75e8178846f0d0c32586e4817f102c39a8237017d0a363bd864b02f20eba136ce6704da18d4350426d9cce1a243438237092d080632287510401091612286e484b31b945d88245845601ca03cc07901c508061a786e483e718f45d241c384560dea0cbc171006d05ce5508137156905161b7908c82470aa42a040b98c8e12d422c405f8c7a1aac4e44057824606e200ec7a7001330b42d1400183560004198800902d6017c00e86ef00ad01de958847b17121704958917d0a760e5c9d58195043a05ca02bc0530f6a059c02b80b900ee17049728197028902e60c487b502ce020c0a483d30172065e2528441012207844e340b98312020c0a483d325ca074c18680b904020244043818f076607ca0c7c1c1066902e63a6874b0f5e18dc0084057805e014c3da813702ce0f4c60689610f9e0eec03281b9017202446e08205138211040af80ef1e46020c02b81bd229a3ca205cc1b902ce0f4c60689670fae25843fa87cf067a169c36f80b3010602e40af804507e647cc332416b80020cc419681ab0dde002402f8001066200740c7809100a6091404881a30dee1be43ca8001066200bc05b8573003a017c004805303621bbc0b5813707a630344b08965198a1f440e182590106074c2c586270c12065a12cc36f207a0b620b5c0b70ae6019431981b111460e7443b83cd1212062405b8573037208c40b5862107f218243474245805e02dc2b9806503461ae40dc815f03860624118938102d5070e05b81b90b4e1e540178573067a04dc1e98c0d12c225944b38cc50f9e1f443eb85890c1a116c74682d9010619942a38df8831f00bc05b81a300ca18cc1e4839c803b0024029863d00020cc4377818f0d563d5c16087450cea0bec0e185570039070e1528aa883370734313418f8012014c00083310dde0c440bdc0a1013318f43558f5705821d1433a821d048a0bec13682c70ee2007626b853880030264004801d0002024402986ef05fa2e240a9c63d0d56227c33a40998012007462d805280030074004800107a6014c355863d0356253c2a4401d84ee019400e805f0012014c04c83d30356026c30588bd25ca19044f880a382f20de497288bd0c8205e4182827d018e005419580a31d3d026e0dc87a90312078c04d4015860a22f49728015107625ec9ea829b0956242a051c351248d02660dc806504ee017c04c8189080a026e1188e97031102663d482770012014c6f08051013625cc04c85290fa20dbc6fc808281371ea402981b100a202641b780831bc20fd44ba87d7060d026617e81ab16f2005a033c64108f619d200ec1a300be007404c806500ce25bc43c809b067a070a04dc7a903c606245ad81b881330074041809b02ce002402986ef0c7a0264355952f0ce9026604c81530c7a1bbc05185fb0d5619d44ff847b0b32164c86189af0335028e04c86ef0f4e391481d817b1e12103a04cc1530c7a03d41e0863106a60f7c04c8f090ca6087433880a31e05007604d81670012014c02f81a30dde0964048801d07be0f4c0c78065141e26220c7c3f503a623cc73f83b912e6063c3e891c084ff14841d28f6084b309641e9809b02ce0c4409986ef0c160d7c1e5924884b3068c00480530136059c0e986ef07ea0ed430888f301c6019431e8a0f0d5619d45d2847b0a3a094a0c7c1b104b20a640c7425987ea06c40c78d49051a45a204dc7a904fd019e73f83fb0385017e00481a304b2020c03383310372026c14b80530362017c1fa83fb07fa0ffc1e9801d0526059c37c83bd068e23f21dec1d30c4e18542e386110fd61a54022896110161f3c4fd434797fe1faa02fc3110b0a074c02981b1068e0f4c00e829302ce1be448183cd0ade126402f880308ee234c4b789730f9e1f4459883a3808a408a1a3c1d300a606c41bf8247068e25cc4ba87d10fae470418343479cfe3844032430783a6470c80d84350772063a14bc25900ce024417481890012014c02883d3037a0d540d5830711790a4e37785210dee059c92381e78f4e0596305835e8137) (ReplayFast.packedGroup 6 0x4bb497587ab22e1023e5d089db0b5102060b8837880df10a445e404f833a064c025c5a31dd200da021cee923261baa01acf4f06f1006e0c9837880271ed4009800b0bf200d49598253006a006c1b78013001617e404080f507c20f641bc81991a4a24ca00dc013001617e401a92b30036094c047401b80260f6400585f9006a006c9598097040e004c00585f9006a03d404b83d900de168c38e841e806b1ed401a80130016010c1558252806b004c0058043055611f401a85f907b20ecc00d85a301920cac1bd822b06ae021c0ee8b1f0f0a25444a9804b16de30ac1f688472852296c55b8ae716160a8c1f88fb703a604e4080810506d612741139482809725244aa8bd70fae10d487e939929b5010e0098035014a013c025801b0f0a254c61589550fae25445b788bf07b20ecc3058a5b156e2b2458581410026002c2fc83d9156e169c19e8043160a0e7c33289cc80870cf402189cd0b460114332845b0ac61352025c2fd07c20f648198ea317721df4092804b018d013e00983d900160294047801b0bf2025c3c289550fae25445b7894b123e169c29083b30156013c05c8ab715922c2c15183f307e20e7c31140b987fe0ff41fa93ef27ce445c30a807f10aa50ec9f68d3b095a07945c9404f87b2002c047806f0e3a17e404b804e8157252c4a4895312aa22045eb8c2b0fae211c219843529b606b40e981d1085e291a052c01300160f640a1825300df17e40e18018806b1ed400983d90d260ecc00d806f006a004c005808f8bf2070a01ac01307b21a4c1d9801b006a01be86983ca806b006c00983d9001617e404b871d0a420ecc00c8035009f010c20f85a280870c941c240358f0a254c615884712aa1f5c4a48bd712962204349803521a6296a01ac7ad0c2e0abc219843503a210ba00cc0b90b3d004e3da8013011e00d403780f501560ce418789e1003603941af8e470bf617e43d180a5099e1e244a48b3b0c16122a009c7b501ca01bc00987a303ae0d7c04781e704a5004e03780e50f46075c2fd81db07be391c1af808f00860fdc1c5877b17120e6400c8013025a013c902829f03820cea021c7b500de03943d181d7010e16542cc80c906be023c00d8013094e046c02189b682371e0c4a98c2b0c1631a452d40e5844601be3da808f0036039407a85cb006a3814037820502360d7c2d0845b0c1605d20b7c3ed22e61a4a08dc0e51b42023a072c08f01ca01bc0b78e4702fe16f42d0847317120ce41c58219023505fe1c7816f81ca023c10d816e82eb2c2c96f8afc82df094c04780e500de006c3d380c10b3e168c37787670ebe116c23984d917120ce4102837902e205bc0f886a725d21e0c0b28bed12922bdc9f78d3d15e9039600d808f01ca0f043c1895318560d7c2de80c90c16088452d40e5871e0f02060cc310f4d02e61bd844f0b35023e3da80e51c8e02e41ef85f90bf60d7c047825325621704243915904f5029617f8e8904ea0b4409a80a502fa0df41e4408f81720394723871503ae17ec1af81750182071417e833914063a8c14f8125018e07dc025c17f0b76023c02541f785fa04d416485070791071607280b902ea03042fd83df1c8e0d7c00d82a707161a4c1738b8904f602340d281c50f0a25244a98955167630ac3e887d70c16211c5648a5b15462c1455b8df90c4218242ea869c838b2e2439e84b503ed0306723871503ae0f7c2fc81430b4203048c98ee900264f449eb934680270d7c72385fb04f6076c1ef8013025a108400c81c484f7192c3a08eab240a1454137801081731ed405c422199361f1a0a7c41902f902e607283df0bf217ec723835f003602e407a89e104a64ac422d848704421e0c34989491676182c4de8b0b15fa2a8c55b848b0c5a277c0a781df25bd088617f913f074a0b42103c60b16162bf45518ae7156e15e46cd40b981ca0f7c2fc835f003602e419e8789040e464c30388bd04f5081e072801b07be391c05c878905fa0cf42fd835f02ea168419c81430432169c13d88bd05a20c9c110820684f725543eb8953185627343058ac914b62adc30686090cc9088617e8339043222f41688e65064e191ca18841103b349f42dd41758192039400d835f0c162b240ec8a5a817303941ef85f9077a02e42c98221090d02e61de80e507be17e4723835f003609ec153838b171202e40ba438b8672086412540b981720e2c0478e0e854f0f7c15383f684f7006c072835f077a391c2ca827b02ea16cc25a8b89010e0864057427b8192039400d835f07be0a9c13d8087087a022e3c289531856211c3e8860b0c1a18240458afd14b62a8c58281d31bf204e409f81030992103472143f785fe092a1dec0e5071f094c1af427b85fe0e12129c60b0c0e2b9a072c0e504471c1c3d340e58f6a0392103c17d0c9d07663c489531856074c64f89cc81cb01bc00d87a70dde076457e8b0b179a116c07241d9844601bc0ec8ee9040d061e15a89491676252c61981910f96061c11486f3085a0b820bac785129625444a4895316de2cec61588470c162a8c52d8ac9156e2c2c5828e3b05e205d475b839f046a3fc43e586948447006c03787a70dde039438e87670ebe116c7748487185e0594103c60b06f5059657e89d3160903961de85a28037059417e801b01ca002c3d28097040e11f47518bb90b45020607a8080840f)) (q (ReplayFast.packedGroup 6 0x1d6a09ac7350e66185c3d58d61118211e438d41318e1a1b9c372895926d6071a012c32106ee2942011c027004600948bd898c825b0ab44c6412b9822268208dc1e30f59043e6198bdf114652dc33040b9836e055416180b8820f0bac1da905719c504163778c310cb6060c16a400d823e0032081c711093103ce2b9932081e339fc56f40e5968e2fa472c4085810a2ac2063d0df0fd103060f4834881574e1455b40a5887246fc21a40678cc63782021c00907da078c009c2ff002501068b98431061e46ea01bcc3317be228ca5b8b98803b15cc773401b8e26091200cc12b0e6d004e1848430801f087c2c340098f6a004c004804f001e00240788330801f00241988013012200040d1800f07a60bac1fa801900ca09dc6f086331afa0f9c4b7885902b213ec2ef835f006d006600483310c16006c00c400f80120cc400c871700ce182c00c800900ca103c0d1801301220d7c3d381b9248e0f7424194a90b463c5c0c49059037a043c45e40098f6a006400987170012003c24089c1003a4d6c0288282801f0024009800f0c164d6a007c00900264d6c00980a500120d7c00c87170f4e003c1bc837b0326523a007c78512962204020400980321c5c00980430012100c25f89c10ef6094c23882ab12b2080a004c0430012029400c879504a61e144a8894912a62dbc59d8c2b015626f45648b05001e074c30480c1161618fc45e8aa305d2188406380e507f2041c67a40e58d2a01fc4df826c818f03340818138818302940558b050c66004c00c80090086094c3c289530fa22b243ca800f026626f44aa87d71856252459d895116de252c0608aa3060a22f413e93d5091e1a2c11381bd06d10306306863303a6182461a82e90c4224a47f8868f0b0210346fc868b0aca132409f80d709320f1467c8d9c8157182c021408b85da1efa021c00900321c5c1af87a70766491c24185a301920d1c320864307d500260098a8d0c16010c00c80130e2e02941af87a70766022c24080091381022e5468a7907ea434c5218ba106f20dec2e08f09266e06fc48585b88087004c4e1801900261c5c0528a85151a0d7c02187a7277a2a1c1d980ab14f6100c25f877b1f92022c1f688f2815718cc546878912a225245b78bd719021a1c3d68a7f091e32bc9ea88bc814b006481d8205014a019c00d92531ae5019e00c86ab0e2e019c25140a58032004c546860b00371aac38b8a0f0c7a0d7c3d3801b253900663da8018806b07445ba4019806a0064009935a8033004c00c8035009d0066305801880f715745424019803201ec1af85bd0b3e00d40098379266e0c747a7407b8c16004c3c2894b006a22041af80419742139c1bc83f5297500d600c80130f2a0294546806100820aac2de800f248e04cc01a80ab1c8e17ec24a807b061a2c2c13a80e5026a1d02055c0a50662010400c82ab248e16f47be87a70b3e030422d84730dde03b420a816480f7074c2de89550fae252c61a8c3306622bf44de860d0c1221f45828c550e2202ac0638aa305d22c5c1838f1f1fe201ec1e384d08083029400c8ae70c0e0102078c60b0085023e0328d8f037100d62de801306be023c01a40a58c160292072c27505561024915864b20e60df2052c01900260d7c04780a50b7a00d601a859e814b010400c408f8b96108c2cf924701e60302045c35f0026022c923847d084600d42d1408b86be03040b883aa80870d7c38387a7012e491a020c35f00260de40b880c107b6491c23e81fe8033004c00c8041011e2a3455b8afd00c2252c61a8ce30316010a027c05107a5010600c80130f2a013c0478a8d0662003c3c2895116de18240528b0b0e0e010445e84ed09e618a4582860d0b76123c3438b1d02d90106585833115921e1430489491676252c61a8afd137a2a8c17490ef00822c14315862118aa1e144a58c330266183434e88a709a21c0406b81310115010639e864512f20d9c02040a5811e0cc400c8795001e013c0098a8d0f0a18244a58c3315fa1c4405280c7867a0cc43c289550fae074c57e837f0c1a01bc5828c550156055439680b9857e073a055c9bd0872230424c88910d1e0ad40e7406f917a192403740a586622bf4316878512922a8c17488570b02252c78f8c3315921c440e989530fa218244de85dd1bf21594052867f01560c1c26880d7051102ae316894905d2215c4a58c330e2225543eb8b3b087223040c38fbc814b2b24198878512a61f446fc85650c1a2a8c174894b18662bf4388860912922cec4a88b6f026626f4582808b0c42103406b8fbd0eb6520a047c60b009d01be45e80f10c8e1044209812503b1013e00c801300870d7c20d837906f617047a78ee90b450066009806f0032010c5468331156e2bf43c283b51296062c0f640438c160066037801306be010c00c8a8d0662048455b83b5082e3f72021c35f00de004c38387a70766391402783e30542010c2d180c900a24d3c1e98d0f14f100660d5806f06be00640a1808f00260d7c00c859701e630c41af8ba109ce0bac3ee406f871e01bc38387a7248e094c04bc22b006e020614981770e8101be0d5825300de004c5468785129630d404080c10766025c064808e812f0d4c57e406f8c1601bc047c4170b4501be04080c10766004c20b80350f0a25445b789490b364a840a5808f00de52941f6836b044e) (q (ReplayFast.packedGroup 6 0x98c39688c919e502ae4a58c3315fa2c1469089550fae25445b78bdf137a02e423c90f70f9a12641d0868e8127252c451895116de25241cd90dd0cce16da018c62d0dea00c2012c00316160024049802502ea01bc9ad402594ea252c61a8bdf18662b6457e862d13362b9c45180251742050c83f82ef0e22084416a92de804b0b9c4a58c3315b22bf46908a75004a09ac52d402592962f7c4a88ad915fa26f40128ab705f20bdc41580ba804b0c444aa87d712962f7c3ca837f004a0fb487b81348127254c6158951117e252c61a8bdf186600240018ad915fa2c2c31689bd1546437404980ab114604fc5468143008e2b2425780750b760d6c52d413f8b4e2a8c4aa87d712922cec4a888bf00122b644de8165156e1a4c1a28101036a16ec0448e1d091e04cc56484cd0226175440440ab85d20bc45468165156d024e004800315b22bf4585862d12962a8c86e894911ca2f7c4de899b15ce228c33382d70c1e02ac54683d901260d04183816f0b621a9426d830f087a0324960413583a626cc869409392962f7c4aa87d721ee30cc31681770d79021623c87cd086901062328bce8063083c32e4025860a0f6402040038c16000c97480930c2e1854004802500621e144a8894916de2f5c0ab808515ee461457a87ad07da4fbc182800d9bda123c00685ba810b002400180250c2a185c01881570f0a25543eb894917ae25445b7894b25d2021409a89b1150e04fc57f41358f0a25245eb8de1067a25445b7894b123e30cc3d683fd00fe19e441f8855119604d40c192ca826b0ff434a83ed0f0a252c48f8c3517be26b49f68a85060a050c13f8193142502163c289550fae252c97486170c2a0cfc3d593bd010a04d20abc78512922f5c0ab8af715ea33bc54c4157825a1e144aa87d712922f5c4a88b6f12964ba40ab8bdb1cd604fc6574157825a1e144aa87d712964ef40ab8135826a2bfa018cad3159e2b445a380e514fa4b2c1bf8783129625445ed8c33123e2dbc1fe871100fe05a425640258006024c30b861500121e54012803102fe06643c0894917ae37843d68aad07da004a0ccc6150c2e000c0048093004a1e54018817f067a4ba45ed83ed07ea0ff4009807f0cf22abc558883f10aa232c3c0894b12a24b2c619891f16de060e1b184ad034e0aea0bfcbdb28da0ff41fd8e6b02de2a643c0825d1296254448f8b6f095900c618892e90c2e185419f91850f5600c40c18aff0e6a1e044a88b6f02fe061e6b5811f08cd05fe3c089550fae11e44a987d112962f7c33c88d314aa43f462a8435204605fc51f4183a5d20212018c7ab0c2e18543088157153a2bfc3c28735129625244aa8bdf16761f5c0188133052a0a2a018c78512aa1f5c23c86150c2e19e4469807f1256218c4a987d112a22dbc52a90fd18aa02948118701006232fa0abc7ab0c2e1854042c7310fc2061a012cad315a22d1c7018a93233e0fb41fa8013154d000e04986170c2200240428af702ae1e144a48bd7000637843d68aad07f601bc54c4003959e1e144a98c2b1506185c30a86110f561cc413c8003004a3e4a001c78512962f7c5418c35028625543eb8949167626a454c929308561b1c001871a82af00240b28175155a4fbc54c87851292066433440858126185c30a800902ae060c0ce87851292254c5eb8c2b1bc202140d6946d0f5906b63c2894917ae1eb41fe868f0359021603781bd1f3e02120dec089020247fa0d6c785129630d45ef8c33025a32bc0a181039a42040a0cec0090f0625245eb87ad1cb20fec0378a92830700240b2817517d2325a0abc67f0126185c30a861100121eac0ce81ad0f0a25244a9895517ae2cec61587d70306006454382b902ae09e4a5f8a9d14aa0c8455841838f0a25543eb89530fa230ac4a58bdf18661eac30b86150e621f840de806f03063e7c0288084830718b44238182837b18b43c289550fae254c3e8894b17be30cc0968182835b2b4c31687310caa20343c1933900de045e4a48b3b129629f408b8a9302020ba404488a3026625f20cec00902ca05d40d68ab1033a2a720d6c7310fc218b40048175035a1e144a5895312aa30cc5ef87d10fae06f40cc8991030506f63c289550fae254c3e8894b17be30cc3168995030506b65538a93033b1e0c0ccc94b12922f5c59d8f050602040409980888127185c30a861115c22b747bd809325d61ca43c08e031bda252c4a889491866247c5b78bd7261639fc7e08de103171d7403f84ad109e229441f82bb034e0d8a049c611134200245658add0c2e18540498ba10f0a252c4a48bdf186a247c5eb8143031637843d684e707da0ff41fd86950d1e16a4182827f0932064e87786f50eee022c232810e83171e144aa87d712a61f444a58bdf186618444d086170c2a1cc43d587e10305024e004861115962b7404984e7031637844b78c230599062e30b87e10c2a1cc41fa86111342061a049c0090c222b7417f8785031625245eb87ad07da0fec2d48431012622f20c5c6150c2e1cc43f087ab0c2226840048acb030f1e144a5895312aa30cc5ef87d10fae060e4668d2102ee12640cd81cd0ace10d40bfc46b1a3d05de37a8d010cb905d658f82fd08861df20b2cb1f09520f6461881711d09052e1a881c282875314990413f8c5637b461a8bdf186635843d68fc10eba1d5c18d93211dce) (ReplayFast.packedGroup 6 0xfb4162816f05fe1c9413f892b04ba0dc41a886cf00e60a14381409b92aa1f5c4a48b3b1296185c30a83fb19de43743d68477056226b4398885d01361ddc3ab86c72316074c052409b8e6226b44a590dd12aa1f5c4a987d117be185c30a866711461a9417882af0e4a0dc41a88cc30b121184039845d012a0a1450940438b524bac5f48cee805b004c001871720761aac5cd8205005a1e144a5894917ae2cec021808998b607cc712903b03ea1c5c14d81530189010e30b8c350c2218542d48ba107f6437417489f70d8e1eb2016c7171736116c355811d0f0a252459d8bd712962f7c09586110b52299c1fd918b05621d5c2c440138006002456c802d1526004c1fd8775260e1e144a48bd7167603043d6402d80122b64001802d01ca1e144a48bd7275a18441f68acb117a40bc320827d01463be2016c009207618f41028e0d14fa1e144a58c3519c622f4553401380122b640018a9307f61e144a48bd7275a185c30887ad18361aac56587270e62195462d8c2f101a2e2408b400380060eb40018331002609dc0328053034600240b580b7011215d42b885770356026c19e8043012203e405d86150c2e00b205dc1d307fa39fc479896f078e20543f9402d81b61954121880d005a0454620404380060cc4004801304ee02dc04481ab008625bc6bc85770aea09dc03280530c2a185c0dc916f058d026e3bb809b066102260018331002609dc0328053047a068c004816b016e06ac2d380890122036419e80bb01f3020c08f8f210b7617142478e1502bd02ee0d880bb01b6228c42b8813120e23644348d8f0b1a11ac3f840bb8c2e18540e982ed01f20ff473f83e711e625bc27d83c7198a02ea07cc2ed05de1a54121880b08ca0454087930081b30cc40c48eeb023502260048003066202dc0b581a3047a004c032827703560224021896f12da331442c891f0d9a13ec06c808306de049c1bd40d980060cc40d1800902d608f40098277016e014c03281ab008625b448f86cd09f625bc42c8fb903d633144c280bb86f60dc41a885890b1601cc14280ce80870cc46f087ad00860f4a044c33100a606243f281b88027000c11e81a3001205ac05b80130ae2038c05d808900a201bc1e94089812206240f180b70ae2038c2bb877700a60cc430a8617011204cc03a815101b2082c330890717ae2cec363811a81b315dc2b8857503621d5c12188090562044c4b7887908fd022605b83e5011220440808b3b19e902ee0018009016e004c2b880e3047a068c0b5816502ea0f4c0c481e3001202dc19881b1017621dc4b682b10eae462c0dc40bb801202dc2b880e300a630cc48f80930662185c30a81e3001202dc2b880e3163e014c044810108d217445c4829b03de13ec64a4013800606ac029823d0346002405b8013012202ec03783d329aa21a422b40bb81220cc40f1818905d2228c42b889912da2364434842b1dce1232009c00303560cc40d18053047a002405b81b1002605d40b2896d03c6091c1e982b110ae216446c88831dce0b2c33782610719024e03a85c302bd004e0d5846302ca091c451400380060184004800315b22bf4585862d129625444a9895518662f7c6058b6f0fa21f5c009857316ba007445185890b16119430680ad15fa094c3048093160a26f404a80ab8f1e29d2049cafd012602560e8818d204610ec21a88cd056e1a3a049cac9137a024c0e9807514b5024e316862700fa009637a8cf90cb9007e61981030e222f7c3168d61003d004e0018afd129630d45ef8c3300122b64585862d137a004c5468d6102861c44081801f8e86228c17782d50b1a0c5496f401380062c2c01280930b4e252c619800915b22bf45828d2112922cec4a88b6f137a007c2bb8013156e02ac52d818715460d1404a81b5022619bc40440ab80062c2c01280930012007c0098ab70eee169c4a58c3315b22bf45828d2112aa1f5c4a987d1185625445b78c230c5a26f40e980bb14ea493c05583b91f960364313843b086a1fbc12782510ede0e244128756815715dc2ba895116de252c6198499094222c43a18b99000d004e3bb8afd160a25445b7894b0c5a002456c89bd0026296c0c38aa31b6229d42a78b3f04620c1c0b7875704ba0824413401386fe0c442d3894b18662b6457e8b051a4225543eb895318562f7c4de879503a602ac00980850826104406c80110b2204e412f8101074d02ae57e8b0503a602ec4a58c331a4225543eb895116de254c4de8aa31d6e03e405584d1167e1d746d840bb92aa1f5c4a58c33017503e60e987d11856036431386dd096502ae3e685ad2545007e4a58c3315b22c2c57e8b051a4225543eb895116de2f7c31689bd1146007c0c38a5b03a626140428ab705f20bdc09a8a74810b0c443ca837f00260fb4042401f95fa18b44a588a318662c1469089530fa225445b78bdf137a2a8c86e86671d6e0bc455b801f159202ac52d85c51b6229d4247854f034e16e408281cd0e4a37a4093862708b6051c72f40ab92aa1f5c4a58c3303a602ac05dc6f519f22e5a055cbdf0175024e4a58c3300122b6457e8b0517be18b44de899b15ce184c04980f901562e846b08711115102ae0048ad90c1e1e5418880aa81f318b4049860f1296228c4a88b6f123e2f7c61982f905ee02e49318b1d01f2044409ac1a7017502e624d849d0d42))))) (q (q (q (ReplayFast.packedGroup 6 0x2cec063400f95262b4417283fb129625244aa8bd716761f5c5538e5928a6184420386170aa60c043478012801b1c1c04083d90e4a2ca41b883512281002e00187070e7a191410090c1046e1b9c1158b89001626241b8836100360964139829f04de108419c801101ce506402a4003801a0cc4305800d0012000c007801507a6014400b81aa802b003c006800306aa00540d5400f801a003c1e98051001a00e44b7800f07a6000c43c81b903fa03640d5400f800600340c48331007225bc43c8cc512da002405b800f012247b417481b90462019405c88a30ae200b2007c003001a068c0c48331007225bc6bc805705fe003c0e084468073003419880030236184413b802d80ba038a006c02d001a000c38b80090072012456c8b0b0f0a15cc55b894b12a2254c4aa8bdf16de30ac3e887d70b12116c5cd8b051fe2048417c82f71d1a29d49278a750c1a26f419e82530c0e182416c86950cf2296c35088d303a61994230902280731e140248039160a00340048ad90ae62c2c016837f129625444aa8bdf186a3fc45b787d70c1a010c546842505da182419e814301120e840aa4089886626f43048a7505be0b7438d40438ae6252c5ef858b019218344aa87d712a22dbc5858ff1111226f4182837f067a0f645b68e7514ea01a41b7815914b6493c2f08985113a182416f8155162500e6006800900922b642b98043000500b600680030e2e002401c860b15b22c2c5518ab70ae61e14178894b1fe22f7c0168b048073003401c860b161500e6001878512a61f444a88b6f1816252c4448bdf001a1c5c3288009009226f456c8aa30ae600e43338b050b12330c3198ff10192437417382e9151a0f643928e7500d2065453a820502b20e442f085210a06140415482ce8093182c00640398ae60124001400f8e2e1c941b8835100e6087c2e98e74801b0034585800f00722ac49e480c100a100e600780030072026c00a4039801a4f24585400f801a2c2ca368a9d0f0a252c4a4895517ae2cec3eb8611001e2ac464b8c1b0c2e0bc474083010d1e006459f801383a62174052400f801a2c2ca368a9d0006003c57f8013150e0ba44b54013801a00240518ad2801f1c5c62d815306190036001800d0c5218cc00780390026026c7068c8c802700e400686330026000c05d80c51609010e38b8deb173500e600784850019003e00686330006010c007805d1609003e0078043001a18cc009800300721e144a5894911022f5c64b86cb00ba2a1475683b5155d017638b86ab01122e6a01cc6930b4e18ec31987750f0a252c4a48bdf11022f5c59d8c9718361cc436580d9153626b47568aaf0c2e00e402e921481b31aac08e400f801a18cc00980030f0a252c5ef800f01722c12007c0030e2e004c0068773001e1e144aa87d712922cec5eb894b186a2f7c096863b0c661dd405c8a9b150a39ac30b861521be2304215871a80870034319801300061c5c0218b0515ce20a45cd4043801a004c001871700862e6c22d87850ee6379a05dc78512962f7c05cc77300931c5c016cb7b1735003e392837106a2003c661400d800600b40068049013600549ad8003005a02ec024c00d005a0cf4009800913362b9c0248b0501b22adc4de8a750f0a48e44a589511292255417c82f717be247c5b788e50fae493c309860f017216c408889850daa0edc36240d9801a004c0168049160a2b9c19e800301b22a343c2860f129630d45ef814312a22dbc1bf89bd0c2629d4927815524720bb417782390e36498c1e290d30221036638b872506e20d4446d800f801e01ca024cae7000618f41aa8e0d024248e2006c02d0026000c024809b01821e144a5895112922dbc5eb801500a229841578aaf1aba265430b87ad07da3a0c7e0869d0eae4f7c0064015a05e22f432083eb0f4a0052060c0030177002400bce0d04fa02c481787170b7616d406186b909b2005c33e8329043e06143d3409b98b639c402f4049805a004c001809b01761e144a48bd701820c143c2894b17be04ac4aa87d712922f5c4a88b6f1816247c61a8ba125d61ca473f8fc107da06dc13f861114ce18540a1869d0d2a13443ec8e830fbe012205dc02d0006026c05d80c597d20306a14939881770bf400980030e2e0024392837106a205140398447043e1e1473a86af1296252406483ed17be2f5c6ac80f0813740ec31e8e0d040a1e144a58c3506aa2e8467184e6805b004c016809b01762a3406085a7160a2a8c3c2894916760ba4310895116de2c145518a750f8635fc0da85530c4503063c28949167625445b78ae7160a2a8c53a82310f8616bca4140bb81361e144a48b3b0916028e001871705fe0f64392837106a201cc10f8e75066611440e0845b131619ea04dcaa30f0a252c61a8bdf00061c5c004903b0d562e6c102845b01362a346ce83b30f4e467457381fb128e32c204dc11d13361622016c02d01361e144a48bd70c2e18544aa87d712a22dbc605894b186a2f7c09680130086169c0518a771536050c3948fc10d2a1f7c52f87d91d061c6c024c3c5088a083416f82ef04b6340c24b804881471e144aa87d712922cec5eb894b186a2f7c1fd90dd19de1eb4542873105d23ef4460842b0d8e1b540ef89f681371e144a48bd70f0a00b430a80030026010c2d387170ca21e544a5891f01362a6c3948e7f192e) (ReplayFast.packedGroup 6 0x1ae4752822b26d626243ce80128017003c1988003001600441e983f5001202dc00a80911f0e020c02981ab0c2a185c08f8f210b7617140a8815f00220f4c1da82eb06620fd400b806512160a6c0ac95031afa35b42ba85770e6a220c121820b2109005e008803907a5005600780530006002c1988009131e019417e801107a60fd419e8707035618543088617029626243be8ea906e2192c0928073014e16d42dd828f091e0b6404180c303a6138400a87ad1af6313200ac7270e6a195440681150ee20b6c9fe84eb08710036001870700360054001400b801e0624005809105d2078c0298009016e0cc40d880030c2a185c0a5800d00ca18ac00a83d304e20ed400b8883113625bc1c684331bc20af41438891097100563838081248e005414d8275068611d2006c02d009d002e0078331000600341e98053001601943158247062206240f18009016e06c438386c10c2a185c0a5898906e201cc14280171106226c47f896f0066101c315868f0d3a1ffc40f884f093211b442d85770faa058407e839510ee09a46198bdf0cc21c3ca6191c0802f21e442c87d513bd003e001800f002200649ad801900122b64001800f00222adc01c801700222adc1f883f306222bf43c089530fa225445b7894b18662c1431586c10f2a015c1b8835100e60a140248c4d0a9e1d743478067114e233402d81d10e02333481140498aa605b200bcad915fa1e044aa87d7160a11e40088ab700660c444a88b6f12962f7c4de87070d821e5402481cf189a123c2a7805706e20d44039805500ce08bc119801680ab0694309827b15ce3aa4a75404985fa1e044aa87d7160a1b04393823700aa0dc41a887a500e6012415c843903a6296c1b78939066501262a983110f0225445b789bd01121ce4309892f15ce13440c38c5514b50066001800f0022002400c83f527de0ff41ff8995154e012453c878500ba252c5578bdf186a010e0a1862b0f0a25445b7894b18661f6c6b080430d2a1c6c04582130e9101261fa8011131e0124557406786e20d449b7808880930bf41f687ab09ce4b2c1138ea90efa01fc1b640198006003c00880490032019c028878112aa1f5c4a48bd712962ab453c899508f223046b08c1b0c2e3f0438d406780320124001800f05fa0c4400887070f0a252c4a8894912aa2f7c4408b6f17ae1f5c0338de10c2e00cc2038c1b0c221c9c34e8055046e207c1b8835100e60a1404489a915ba3aa43be8125014e18a42dd81610daa123c17b839503ca1a2a044c68f0ffe1e144a58bdf053a1c3c24c91c518aa3e2a033c067155901fe325812480cf25543eb8479132a254c615894917ae25445b7833d0f5a306c30b86111f821c9c273868f0d2a08dc0c3880b1d52291c05381d318aa045421a8139031a126200cc0490006003c00880190f0a252c4a48c3511022f5c02e8a85155e0ed4033405d8e0e1cf411b88008033000c0078011131e006455740578e0e015200cc6c10f0a25244aa8bd70fae378460d861725d6006415c8ea90872074c16c8a5280ab052c4c440498006003c0088009159e2a9c01c8ad1133a1b043c0894b12a225244aa8c3511022dbc5eb87d70c2a184430b8fc100fe2b2c34e8855020e29f40c38a4b1a9231543374039931e0142008c7070102004400dc351012d004644a8305248e0eac1d7841304ea0044039834f06e2065a00ac14b06f2004e1b88072801f000c36080090f2a003c4de8ad915fa2a8c3c2894b129225545ef8b3b0fae004c582862b002a1a4c55b847913be514c11a8033035e005e00b8ee7003500ce0e883b90869006e10a88432719005e31587430fda249c9c68bcf08da1c0200ac62b0f0a252c4de86c10f2a003454682e91ac2440400a8757060e153c2a98dec802b0ba43c2894916760d2411a8b5b0696188404f894b186630d491a8bdf028618ac4a987d11856254445f90dd22021fcc3ab80471086470440487f11185004e005802d26b5003e00186c10012005c01980390d26003c6d5878512922cec5eb894b110230d40968c970c2e306c00987350d3a0054427801b020e228c53b87d50691010e3158785129618546b091010eae1a72020c6150c2e195403f880d10c602940e98f63198500e600180330012005c3c2894917ae252c61a8bdf025a185c01c80431cd60ff41fd8caf0c2a1a5434e8a99028618ac6b087570e36228c10980410115010e38387ad0e4e08dc1b383eb06e20d440398259248e09d414640398f0a25245eb861712aa1f5c59d812d159e2a4c56888bb14fa0fec3088fc108f218541748cf5118244043d68453016a134462a86c68067005c3c289550fae252459d8bd700061b0433f802d0d2636ac64b86170fd23a0415c8a8f297e29da016c0030e0e1cf4322823706ce09641b883ea802f1e044a5894917ae00240058003001a003c34986c10026005464b801b0e0e18447e08453002e185430b8679116e228c0a5898906e201cc142802d153226443c0875712a22dbc52f8007800e08246a6402d8c2e18547e0868f10ba18443c28b3f129225541708b3b0fae10e40e98300803718ac3408a99166e38ea00bc77705e20be417b8a9913222e0c3524015951e2ab44ca87850c56252c4a480bf17be2cec30a86170d2a005488087d521cd00563bb8cff0065004e54d8aaf0f020bc44a4861717ae)) (q (ReplayFast.packedGroup 6 0x16c04080630af218cc01b409b804200ac014802f003e030c02180850102028c031806f0c661e1401b895112a615cc2c0857f16de30ac033809b00fe034402e839f0f0a254c3e88c2b12a22dbc30684f5081a1a2a068c47101a203245bb409b805e1e140408633006e15cc03389550fae254c615895116de252c61a87770b4e0cf405c805101360ed47b78ce307e20c6421d8cf9019211c402e839f0d1e199425c40d18d7216f423884811fa6067c27c856d0181030e010802b005200bc068804300fe0204031805505d218cc1188783006e25444a4857316de2cec03380c32905036618692e518490346010802b005200bc068808100c618cc3c180370ae63c8c03340d1804200a405c9424819f2bfc4d88ae1153a2b0c0868a6e818f01ec3cf895b10fe258c49183d3031206c403286330d4609340ae85810afe100435280c584ca0e4c2ef86d081870d34247810117ed02464848796807b03b401e40358f2e183447c402386e60dd4039401f804601ec010802f0122014c0d8801f0b0a00a4000823d009e25046b889670b0215fc3eb81e113ce3704108821304161f2c34f88610ffe00d48e9400380060a5a03bc00300ed03060018396807f000c01f40bf80060e0205dc0031c5d02e60018136816b000c1c140ad800632e2055c003093d029e0019210814b000c18540a3800632b204fc00311e1026e00187e2812f000c07f409380064d22047c0030341022e00181ca8113000c4f54085800626e2040c003161101fe0018aa080f7000c0b3406f80062962033c00315ad018e0018b0280c3000c588405d80062b1a02dc00315c9015e0018afa80ab000c539405180062ad2023c3750e12025a011c0030046406201bc003006d008e01180438042337401540379296252445194d505d205ca011c003004200a40158a731f0a008c01b8ab5026e2a841e389a6806f0efc7a54023800600ac01488f11f0a29cc3c1894b1866197c61a894916120b8c37a86f3137200bc00f85850c3e15bc40288ad004604dc55082e918e23c7c42b80e108de1f2c114926a8047000c3c180eb129500860018180803f000c00f81670122319c4b08815007e0004029808f0006007c0b38091016e319c4b08cc5223e020c40a803f0346000402980930355007e001801f047629f200fc0032032007c010878512962ffc63380030f0a254445f894b186a2f7c61989b9158e07540a18d61008e0d7477380370eea18bc877812e8043000c5458a7b0f0a335c235931112961bec66d87730aee15d45ef8d4d0b2206342508a5c803f000c86b800300a2007c66e8afa803f000c028878512962ffc00f802f005215cc4a088f111460ba401181371541007e3c2894b17fe014400f8c6700061e144a48bd7129630d45ef89b916222c0c7e086170085007e0288cdd00a2130c01080490aba007a024c00300c5008e00182eb156a2fc402c8313180100860018785129630d45de895118162f7c5398f851ac20f5418b8f3d1b02345c68c80dd0c5e3b9c3f38021052204ba00fc0030eee1dd43c2894b186a2f7c61980230092007c5844051800600ac545898d15062a3466b87850c2e016437e894b12a225245ff8b6f17ae1e6c30a83cd0c22223c03d8a7e809f000c1758358809330cc5ef8bff1ac2228c1e783d105de0b54962858c808305c4720808080731e04002894a803f4c8400f402d8afe160400ec6a50029006e422825680330b4ca2c8d6a80071ed4001401785d218345ef9139175a15cc78f86670d4a181c404811320da0056304832c80270bfc0e083e8801f1744a0c82d1250100363038aca80170c7c34a4009930a033a001c00b075a0054007800b00061c1c004878512962f7c0068ad90ae6162422d80170c7e004c33a40178f0a252c5ef8ad9151a15cc2c48bf101e618344a88b6f181630d46198afd003a1fec2328ce3156e2b645468bf101aa26f4129860900de02ac582401580160eb400782fd000631f40058009001a2b642b9878512962f7c2c4831100062bf412f8015156e15cc3c2894b17be16242328ee72622254c3e8860d12aa1f5c4a48bf1137a094c304855d012a2c143159101024602b43ff88cd20c2037a00ac009001a002c56c85730f0a252c5ef8afd1dce25543eb8bf1019226f400782fd00060f6419a836f04a6296c8ea81d3130a021458240138d721d84098400f80160eb4001800f00161c1c3608009001a2b645518a750ae61e144a5895117be302c5b785890c1a116c0e38b9b2082081458286b904622b245db8255098e0b74024868c80231a7421f86a4801f002c00180090f2a004400783ad0c162b6457e8aa30ae60bc49889101159218ac582855d04a500461d686c10c1626f456c8afd15462a34030857317e20ba44a580dd01aa0acc6f487c5078a11b442184990fce2fb2007c00b075a002c6b9800300161b040048795001a26f456c8afd0ae6182430687851bd2330c98891d512a6255423680c9160a1f443eb8e75012a08149c6884308f20c3c0b7400d8c16002e001800b001a31f4008863f0e0e03bc11b834327ae1d84417400d8006002c004800d001e013c00480030016003400780511b561a4c0018009156e2a3c4ca8aa70f0a252459d90e7069618441138013155e2cfc310878512aa1f5c30a86170faa0102009c73d1679003e31f870701a2) (ReplayFast.packedGroup 6 0x2ac3ed8e7f036e062a00bc017009e00a4008c60b00c1003e00a800500220344060805f177600d4323809d001d005e00b80148023022406080dd01a2191c0bc8010802f02240238041013a02cc18780d8802302c4011804a800b00840178005015a001400a8089003a01540108029017201fc040802f01b6019c2b98785129625445ef866716de112c306800d18b6018a006c085003e18cc75b82311afe0bd4345872b00210016010802f0266005c3c2894b17be009c02180050019009e00a801d004200a405c8095004e0b049b88a0f0f7a02a2013c021002e00bc09d8021005e005401480b9002e00743c2803b004e033c319895116de252c5ff87970f221e6c37c860714ce268409e8036804f181c54a401780420074013802b19ad003e007801681bb0e1400b40138026005a034c069002d036e133801681b306ec00b40d7831e005a06ad2b3002d01de03b801681a7129400b40d1963e005a066c24b002d031e24880168187107400b40c19b72005a05fcc39002d021e0438016817732a400b40b59712005a059cb29002d02c61688016815f342c00b40a9a27e005a053c0af002d02869588016813b458c00b409ba2ca005a04ccc19002d025e07b8016812b03d400b408f866a005a045c337002d022617f801680b30f5c00b4051843e005a01cc21d002d009e00b8021005e005400e82ff04ce00a405c813319ae1e0c66d895105322dbc013899d14ca2a4c9838ad3079a1e442688ad1006f493c6bf872b06590076010802f009e02b400b804f004200a404f8015017201fc0408057005e0bfc00e806300ea01743c0894b17be2e1c05a401d810a1e0c4a5895118662dbc75b803700ce15cc86e8de90cce119400e4037802e005407a8f09214a116c29d9055178d009e2b98026806723744b040279bd2009c01c4031806e00d200ac02100b20c0c00a8059004200c48c882c10f0a089c4a48b3b011100c602c8051002a0084045807f05e2015c01787a9010a19fc0148081013e1e0c4a5894912aa30cc4518b3b0fae01540188089017608b411487cb00660642045c02f232202b2015c02b002e1bbc0bd4073805e008202fc01705fa4a343be4059802e0054010802900be335c377809900b1017e01580150042028466b403d8f0e252c4a488a316762394341403b802e03d41b2401f80ce017c3c34015803e0084014808100a2018c017805500e601bc051808f129625444a4895312aa2dbc59d8c2b0fa21f5c927809728a6022c00a805d073e181c3068664802b028c03784c30d72005401e80ac802b2f7c04280670ae626143138609002a32f403e866f04c200ea045c02b00aa018c4a48b3b28a600a4040895116de493c4aa87d712a61f44615894b123e30cc042802f00ae0c0c0d38c550b4e034c351819b01163ca40da8664811731544aa87d712a61f4403e860d02b60ee404a87f680e7007c0458073003e0084017806d015901ce00f8021005e015c3c1808b12962f7c181801900d602d402e406b8352005a02fc5730925007e00f80210f06252c5ff80bf0f06254c615894b17fe00a40178847181a1e0c4a58bff0f2e25445b78ab114c2454c3c886f9249e134400a401f802e01ac099804f004200bc3c1894b12922ffc59d80bf00be007c03b807280bf04cc017805f002e0dbc17e8ca913c203d410e80a722da168c23d944880db33ac00b406b809e00840178783129625245ff8b3b00d601b4039c6071f3501b600b86b905fa02c41b78ba92a1e36dc0a6406b802e0084017878312962ffc099807700bf303402f401f804200a4017805f0f0e25445b7894b17fe2f7c00f8bad0071007e4ce8ad315262ae41e1801e80bf265401c8aa6809f00840148970808704ac4ce403d802e344c2488470806f005c7e9853f016500d61ba90688033005c00c8ca880570c4400b401f9d6e0e7c01a4017804200bc00b801f0c0e038a00fc01f006e18f40108029002e00040d1802b009e00bc41680430106057c03d81e1036200f459589e703a618ec31c896701ae03346e08da50d3e1f5c2b28cf90931010e099801f006e18f4010882d0b4e0b04113874505f61aac00b807b03c200a400081a30056013c0d8802f1656279c4b08dc110f20814021818901363ef41a680b7036602a47b186ff1eee092440440438c7a3c8c04e4037802e01ec0f08021005200040d1802b009e00bc0328633006e038c2bc8798806f008401480170346019431980010056013c017801f006e00f6041807b03c206c43cb839d13ce074c4b28967016e032406b8dc112061f443eb8471087633e40af82b71bf215940354037804200a400b81a300ca18cc03d81e1000200ac027802f003e0e744f380b70192170478485a1090611ec0608f2300da28b40ca80d9018d005e010802b005e005c66e80ac802f007c01080370582089c355863d0e8a00ac017882d174a30bc00b8785129625245ef8b3b008601bc89c8067141e14e425182a5011201cc02f82410079010e00f86ab00421d14617863d0a92515a00bc01f006e18f4010882d0e8a0bec355802b005200bc02180810f0a252c4a48c351676030c03f809b00ce2fc406a8016818718f405c80511e46338c102809c8137007c010874505f61aac08c8c2f0c7a20b42e08893011a32cc91280e903f100de010802b0052026c3c28cdd005e))) (q (q (ReplayFast.packedGroup 5 0x1a8c4b08d79102a014c319885905e60bd4007815f1d6e28cc306845f0485003e00280890f2e258c49185bd20e6288c2da87b10ba21c9c75983b0801b000c0028007031201943cb895b10fe18cc1e98247049a0eec1f7838d04ca098c0164009800606ac0018005004200a405c83d307760cf4000802f00ca068c3cb896312461a8c4b387d712c21f3c40a80530b4e06e40048b810106151468181410d2a094440589fa8013000c00281b9003251540fe4007800606c2002c07b0007000c00a808918b60014007806f000e019c00a8021005202e43c389550fae254c615895116de252c5ef807f0102018c017801f05e60024225800d00a9001e0078015004200fc05c807f00c6000c0028055000e0704118809d09061c646f780170022016a00bc003002a00fc003809d0906003c0318021017201fc02a8231000a0134040863300de00bc2bc810b047e23ac02e848f0d724f1a008c00500de000c00a80d30062021c05282050185003e0028015004200fc05c800f005e02243c3894b12a2254c4aa8bdf17fe2dbc61587d7108e300c06b80c901f6058c04c8ad114962a4c5698a231d6e237c00485430d1e0242007c015004200fc05c800e800f00540018021017200140e08007005e022406b80a7012e00e40088069029e02f2008c02f01120ea41d58281017a02340be400f800a005400180890efa031c60180d68013001400a808903920fe436e84350766032406b400780e2014404d4003800a013c037800f00ce0054003802901721e1c4aa87d7005e15cc03f80811296199c5ef8c33013e015c0518003004a00242254007809e01840078067000a01bc3c3894917ae001c040801700ae252c6198d21013e25543eb89530fa230ac04280a30c2e1854012801100a9005e1fe8f4280231a3c466849907463f2a003c0150d82013c002878712aa1f5c4a48bd700c2028c30586170082001c031801107da026404e80590456231a008c7ad19421fa2003c04f00c2003c033800500de1e1c4a48bd70146185430b89550fae25445b7894b17be30cc02b80850c56473c024868f0cf21a742d388b700aa001c3ab89851dce12648e18956801f001400a8089002e007400780b901ba0344066400f809e004400e804f002e003c0178048803b013c00b809f0102015c002801500c6007401180b900fe009c02d878112a201540e08b6f046235fc7218727091e2d9c2dd8129284e02ba013c04f000a01bc042857902161e1c01e895112920bcc1cd82f516de186c2db4023809e004200ec04f00c6005c04f808100ae00541bf802f00c2024c70187832596252c4a889491866247c5b78bd7239e) (ReplayFast.packedGroup 4 0x401780650346003c3cb896312461a8c4b387d712b6219c43f80b70ae6002431980b900da0f4c0dc80830776151468181d30c1a240c16f800a801f000c0028021001200bc014800100ca01dc041800f031200441e98089018206e40e080c70462022c0478471040a0ecc0af879f008a006c4b04011a9960012007c003000a001c0e98021005e019401481a30c66000405c83d3037243b41dd896312b6259c491887f10ce1f5c351901b0a8a340c0a0869505be002c3bb80c50f95002e00380030016003c281889d02b61fe41c980cb086d003e2f083890da1002e00182f905ee0e1c10b82428013000c0028007001e06240108029000201940298009016e00bc2b981a30f2e258c49186a312c235e440a895b0c1a2e0475b800b1465003e0018005004200a4000806500a6002405b8d8b02be02e41e9800f00d606aa007c003000a001c0108029000201940298009016e362c017857303461e5c4b189230d4625943e88961198a18cc04181d3130a3b9c306902302122334396868e8013000c0d5800500060084017802903460004004800d01120624032879712c6248c35189611af2205402981b9170208c475b8a33040a0824a41845b014e10fc05083b30106003c0e9858112060fe4121400f800a000c017800d031201943cb89631246)) (q (ReplayFast.packedGroup 3 0x2c0c48007010605241e9808901ba0332006c00900424644003400b800606ac0058089000e01d406a80a10efa14ec3238486801700140018021005208f400081a3005e014c3cb8961102a002c1238079065e0282005c003000a014c05d82051701001e00180070355002600181aa800f00140018007004200bc0328029034618cc000800f016e1e5c2b9896112c625944b38cc51af2248c3e887d70d46002c0c4800d0dfe0bcc17a81b900220024041801303a626141d9809d0c4e10ec29082df00f9004600386331a663adc30684968013000c010802f0052068c000800b001a0024191815e8017000c00280210052) (q (ReplayFast.packedGroup 2 0x6ac002800300e6002c05b803f00021e5c4b08cc502c6032402980090c160cc4007815f000e01d4416877b0c920332004c0050006002c039800d0012089405b80330f2d003e0018005016e1e5c6278b5c801300246a78006801b000c01f80008017001c00586ab001202fc62d400b800e03440028003001a) (ReplayFast.packedGroup 0 0xc0d58007004200043a286ab185e02d462d40018006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h47 h48 h52 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3413,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z837 65),Z3977,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1545,(R Z2378 u112 112)⟩,⟨⟨(R u71 Z301 71),Z3591,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z4054,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1733,Z2607⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,⟨(R u121 Z1251 121),Z4155,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1866,(R Z2777 u56 56)⟩,⟨⟨(R Z631 u69 69),Z3901,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1429,(R u57 Z2083 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3445,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z892 u84 84),Z3995,(R Z892 u84 84),(R Z892 u84 84)⟩,(R Z1582 u96 96),(R u47 Z2401 47)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3619,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z4075,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1769,(R Z2642 u123 123)⟩,⟨⟨Z512,Z3805,Z512,Z512⟩,Z1297,Z1905,Z2796⟩,⟨⟨(R u70 Z679 70),Z3919,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1465,(R (R Z2167 u105 105) u122 122),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3508,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,(R Z4015 u84 84),Z939,Z939⟩,(R u1 Z1647 1),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z405 65),Z3658,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4107,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1798,Z2700⟩,⟨⟨Z556,Z3839,Z556,Z556⟩,Z1334,Z1952,(R u120 Z2835 120)⟩,⟨⟨(R u71 Z726 71),Z3939,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,Z2253,Z3319⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3547,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,(R Z4034 u84 84),Z1013,Z1013⟩,Z1698,(R Z2566 u58 58)⟩,⟨⟨Z443,Z3713,Z443,Z443⟩,⟨(R Z1186 u56 56),Z4127,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1833,Z2742⟩,⟨⟨(R Z602 u5 5),Z3876,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1362,Z2011,(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u1 Z798 1),Z3957,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,(R (R Z2301 u46 46) u61 61),Z3355⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3424,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,(R Z3981 u84 84),Z849,Z849⟩,Z1550,(R u48 (R u47 Z2384 47) 48)⟩,⟨⟨(R u71 Z309 71),Z3596,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),Z4060,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1743,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z481,Z3776,Z481,Z481⟩,⟨(R u121 Z1258 121),Z4160,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1880,(R u120 Z2782 120)⟩,⟨⟨(R u6 Z644 6),(R Z3905 u84 84),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1442,(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3456,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z4001,Z900,Z900⟩,(R u32 Z1589 32),Z2488⟩,⟨⟨(R u1 Z370 1),Z3632,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z4080,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,(R Z2646 u123 123)⟩,⟨⟨Z521,Z3811,Z521,Z521⟩,Z1306,(R u6 Z1921 6),Z2817⟩,⟨⟨(R u7 Z691 7),Z3925,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1476 u125 125),(R u47 Z2181 47),Z3211⟩⟩,⟨⟨⟨Z163,Z3514,Z163,Z163⟩,⟨(R Z948 u84 84),Z4020,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u1 Z1655 1),(R u121 Z2529 121)⟩,⟨⟨Z421,Z3665,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4112,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1806,Z2706⟩,⟨⟨Z563,Z3858,Z563,Z563⟩,(R (R Z1344 u28 28) u59 59),(R u7 Z1968 7),(R u120 Z2839 120)⟩,⟨⟨(R u32 Z745 32),Z3943,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1494 32),Z2263,Z3323⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3563,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),(R Z4039 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1705,Z2571⟩,⟨⟨Z451,Z3719,Z451,Z451⟩,⟨(R u57 Z1220 57),Z4133,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1838,(R Z2750 u125 125)⟩,⟨⟨Z609,Z3880,Z609,Z609⟩,(R Z1372 u123 123),(R u120 Z2040 120),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u1 Z808 1),Z3961,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1531 u96 96),(R (R Z2326 u111 111) u125 125),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3985,Z860,Z860⟩,Z1571,(R u48 (R u47 Z2388 47) 48)⟩,⟨⟨(R u71 Z313 71),Z3610,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),Z4065,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1748,Z2623⟩,⟨⟨Z495,Z3783,Z495,Z495⟩,⟨Z1269,Z4167,Z1269,Z1269⟩,Z1886,Z2786⟩,⟨⟨(R u70 Z664 70),Z3909,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1452 u61 61),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3098⟩⟩,⟨⟨⟨Z88,Z3483,Z88,Z88⟩,⟨Z907,Z4005,Z907,Z907⟩,(R u32 (R Z1608 u28 28) 32),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z379 1),Z3642,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z4085,Z1110,Z1110⟩,Z1783,(R u120 Z2678 120)⟩,⟨⟨Z526,Z3821,Z526,Z526⟩,Z1316,(R u70 Z1940 70),Z2821⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z3929,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,(R Z1480 u125 125),(R (R Z2194 u44 44) u59 59),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3521,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z963,Z4025,Z963,Z963⟩,(R u65 Z1676 65),Z2541⟩,⟨⟨Z427,Z3691,Z427,Z427⟩,⟨(R u71 Z1152 71),Z4117,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1823 u44 44) u52 52),(R Z2725 u61 61)⟩,⟨⟨Z576,Z3862,Z576,Z576⟩,(R Z1348 u59 59),(R u7 Z1977 7),Z2844⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3947,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1500,(R Z2270 u112 112),Z3333⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3569,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,(R Z4045 u84 84),Z1035,Z1035⟩,Z1716,Z2583⟩,⟨⟨Z459,Z3735,Z459,Z459⟩,⟨(R u57 Z1229 57),Z4138,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1847,Z2758⟩,⟨⟨Z616,Z3884,Z616,Z616⟩,Z1405,(R u57 Z2067 57),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z821 65),Z3967,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1536 32),Z2361,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3991,Z876,Z876⟩,Z1576,(R u47 Z2394 47)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z4070,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1754,Z2633⟩,⟨⟨Z504,Z3789,Z504,Z504⟩,(R (R Z1292 u28 28) u58 58),Z1895,(R u120 Z2791 120)⟩,⟨⟨(R u70 Z673 70),Z3915,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,Z2161,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3491,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z4011,Z919,Z919⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2505 57)⟩,⟨⟨Z391,Z3652,Z391,Z391⟩,⟨(R u7 Z1120 7),Z4102,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1794,(R u120 Z2685 120)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3830,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1320 u122 122),(R u70 Z1947 70),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z714 71),Z3935,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1484 32),(R (R Z2221 u111 111) u123 123),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3531,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4030,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1687 u105 105),Z2560⟩,⟨⟨Z434,Z3707,Z434,Z434⟩,⟨Z1158,Z4122,Z1158,Z1158⟩,Z1827,Z2732⟩,⟨⟨Z580,Z3868,Z580,Z580⟩,Z1354,(R u71 Z1997 71),Z2849⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3951,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1514,(R Z2275 u112 112),Z3341⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3575,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z4049,Z1043,Z1043⟩,Z1725,(R Z2591 u122 122)⟩,⟨⟨Z468,Z3757,Z468,Z468⟩,⟨(R u57 Z1235 57),Z4150,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1851,Z2762⟩,⟨⟨Z625,Z3897,Z625,Z625⟩,(R (R Z1423 u84 84) u96 96),(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z830 65),Z3973,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1540 32),Z2372,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z3978,Z840,Z840⟩,Z1546,(R Z2379 u112 112)⟩,⟨⟨(R u71 Z302 71),Z3593,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1056 u69 69),Z4056,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,Z2610⟩,⟨⟨Z477,Z3763,Z477,Z477⟩,⟨(R u121 Z1252 121),Z4156,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1869,(R Z2779 u56 56)⟩,⟨⟨Z633,Z3902,Z633,Z633⟩,Z1430,Z2086,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3446,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z894 u84 84),Z3996,(R Z894 u84 84),(R Z894 u84 84)⟩,(R Z1583 u96 96),(R u47 Z2408 47)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3620,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),Z4076,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1772,Z2643⟩,⟨⟨Z513,Z3806,Z513,Z513⟩,Z1298,(R u6 Z1912 6),Z2797⟩,⟨⟨Z682,Z3920,Z682,Z682⟩,Z1466,(R (R Z2168 u105 105) u122 122),(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z141,Z3509,Z141,Z141⟩,⟨Z942,Z4016,Z942,Z942⟩,(R u1 Z1649 1),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z408 65),Z3660,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z4108,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,Z2701⟩,⟨⟨Z557,Z3840,Z557,Z557⟩,Z1336,Z1958,(R u120 Z2836 120)⟩,⟨⟨(R u71 Z729 71),Z3940,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,Z2257,Z3320⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3550,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,(R Z4036 u84 84),Z1019,Z1019⟩,Z1699,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z446,Z3715,Z446,Z446⟩,⟨(R u120 Z1193 120),Z4129,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1835,Z2745⟩,⟨⟨(R Z604 u5 5),Z3877,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1365,(R u48 Z2016 48),(R u120 Z2892 120)⟩,⟨⟨(R u1 Z802 1),Z3958,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1528 u96 96),Z2311,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,(R Z3982 u84 84),Z854,Z854⟩,Z1552,(R u48 (R u47 Z2385 47) 48)⟩,⟨⟨(R u71 Z310 71),Z3598,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1065 6),Z4061,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1744,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z484,Z3778,Z484,Z484⟩,⟨(R u121 Z1260 121),Z4161,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,(R u120 Z2783 120)⟩,⟨⟨(R u6 Z647 6),(R Z3906 u84 84),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1449,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3458,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z4002,Z902,Z902⟩,(R u32 Z1590 32),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z373 1),Z3633,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z4081,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,(R u120 Z2674 120)⟩,⟨⟨Z522,Z3816,Z522,Z522⟩,Z1307,(R u6 Z1924 6),Z2818⟩,⟨⟨(R u7 Z694 7),Z3926,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1477 u125 125),(R u47 Z2183 47),(R u47 Z3231 47)⟩⟩,⟨⟨⟨Z164,Z3515,Z164,Z164⟩,⟨Z952,Z4021,Z952,Z952⟩,Z1661,(R u121 Z2531 121)⟩,⟨⟨Z422,Z3670,Z422,Z422⟩,⟨(R u71 Z1146 71),Z4113,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1812,Z2713⟩,⟨⟨Z569,Z3859,Z569,Z569⟩,(R (R Z1345 u28 28) u59 59),(R u7 Z1971 7),(R u120 Z2840 120)⟩,⟨⟨(R u48 Z746 48),Z3944,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1496 32),Z2264,Z3327⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3564,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1028 u5 5),(R Z4041 u84 84),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1707,Z2573⟩,⟨⟨Z453,Z3721,Z453,Z453⟩,⟨(R u57 Z1223 57),Z4134,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1839,(R Z2751 u125 125)⟩,⟨⟨Z610,Z3881,Z610,Z610⟩,(R Z1373 u123 123),(R u120 Z2043 120),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u1 Z809 1),Z3962,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1533 u96 96),(R (R Z2327 u105 105) u125 125),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3986,Z863,Z863⟩,Z1572,(R u48 (R u47 Z2389 47) 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3611,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1073 6),Z4066,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1749,Z2626⟩,⟨⟨Z496,Z3784,Z496,Z496⟩,Z1275,Z1889,Z2787⟩,⟨⟨(R u70 Z667 70),Z3910,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),Z2154,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3486,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z4006,Z911,Z911⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z382 1),Z3644,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1113 7),Z4087,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1784,(R u120 Z2679 120)⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,(R Z1317 u122 122),(R u70 Z1941 70),Z2823⟩,⟨⟨(R u7 Z703 7),Z3930,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R (R (R Z2217 u105 105) u111 111) u123 123),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3522,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z972 u28 28),Z4026,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u65 Z1679 65),Z2547⟩,⟨⟨Z428,Z3696,Z428,Z428⟩,⟨(R u71 Z1153 71),Z4118,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1824 u44 44) u52 52),(R Z2726 u61 61)⟩,⟨⟨Z577,Z3863,Z577,Z577⟩,Z1349,(R u47 (R u7 Z1978 7) 47),Z2845⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3948,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1506,(R Z2271 u112 112),Z3335⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3570,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,(R Z4046 u84 84),Z1037,Z1037⟩,Z1721,Z2586⟩,⟨⟨Z460,Z3752,Z460,Z460⟩,⟨(R u57 Z1231 57),Z4139,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1848,Z2759⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,Z1411,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z824 65),Z3968,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1537 32),Z2362,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3439,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3992,Z878,Z878⟩,Z1578,(R u47 Z2395 47)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1079,Z4071,Z1079,Z1079⟩,Z1760,Z2636⟩,⟨⟨Z506,Z3792,Z506,Z506⟩,(R (R Z1293 u28 28) u58 58),(R Z1900 u69 69),(R u120 Z2792 120)⟩,⟨⟨(R u70 Z674 70),Z3916,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1457,(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3498,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z4012,Z921,Z921⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z396 65),Z3653,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),Z4103,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1795,Z2687⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3833,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1321 u122 122),(R u70 Z1949 70),(R Z2831 u56 56)⟩,⟨⟨(R u71 Z717 71),Z3936,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),(R (R (R Z2222 u105 105) u111 111) u123 123),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3534,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4031,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1693,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z437,Z3708,Z437,Z437⟩,⟨Z1163,Z4123,Z1163,Z1163⟩,Z1828,Z2733⟩,⟨⟨Z590,Z3873,Z590,Z590⟩,Z1356,(R u71 Z2000 71),Z2850⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3952,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1516,Z2276,Z3351⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3577,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1045,Z4051,Z1045,Z1045⟩,Z1727,(R Z2592 u122 122)⟩,⟨⟨Z469,Z3758,Z469,Z469⟩,⟨Z1237,Z4151,Z1237,Z1237⟩,Z1852,Z2770⟩,⟨⟨(R Z627 u69 69),Z3898,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1426 u84 84) u96 96),(R u57 Z2078 57),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z832 65),Z3974,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1541 32),Z2374,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3979,Z845,Z845⟩,Z1547,(R Z2381 u112 112)⟩,⟨⟨(R u71 Z303 71),Z3594,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z4057,Z1057,Z1057⟩,Z1741,Z2613⟩,⟨⟨Z478,Z3764,Z478,Z478⟩,⟨(R u121 Z1255 121),Z4157,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1874 u5 5),(R u120 Z2780 120)⟩,⟨⟨(R u6 Z635 6),Z3903,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1434,Z2117,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3452,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z895 u84 84),Z3997,(R Z895 u84 84),(R Z895 u84 84)⟩,(R Z1584 u96 96),(R u48 (R u47 Z2444 47) 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3623,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),Z4078,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,(R Z2644 u123 123)⟩,⟨⟨Z516,Z3809,Z516,Z516⟩,Z1301,(R u6 Z1915 6),Z2804⟩,⟨⟨Z686,Z3921,Z686,Z686⟩,Z1468,(R Z2169 u122 122),(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z161,Z3510,Z161,Z161⟩,⟨(R Z945 u84 84),Z4017,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u1 Z1650 1),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z411 65),Z3661,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),Z4110,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,Z2703⟩,⟨⟨Z560,Z3841,Z560,Z560⟩,Z1339,(R u7 Z1962 7),(R u120 Z2837 120)⟩,⟨⟨(R Z735 u111 111),Z3941,(R Z735 u111 111),(R Z735 u111 111)⟩,(R u32 Z1492 32),Z2258,Z3321⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3555,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1022,(R Z4037 u84 84),Z1022,Z1022⟩,Z1701,Z2568⟩,⟨⟨Z448,Z3716,Z448,Z448⟩,⟨(R (R Z1210 u84 84) u96 96),Z4130,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,Z1836,(R Z2747 u125 125)⟩,⟨⟨(R Z606 u5 5),Z3878,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1370 u123 123),(R u48 Z2022 48),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u1 Z804 1),Z3959,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1529 u96 96),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3983,Z856,Z856⟩,Z1553,(R u48 (R u47 Z2386 47) 48)⟩,⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z4062,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1745,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z490,Z3780,Z490,Z490⟩,⟨(R u121 Z1261 121),Z4165,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1883,Z2784⟩,⟨⟨(R u6 Z650 6),Z3907,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1450 u61 61),(R (R Z2141 u44 44) u58 58),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3477,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,Z4003,Z903,Z903⟩,(R u32 Z1595 32),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z376 1),Z3635,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z4083,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,Z2675⟩,⟨⟨Z524,Z3817,Z524,Z524⟩,Z1309,(R u70 Z1935 70),Z2819⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z3927,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,(R Z1478 u125 125),Z2185,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3517,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z954,Z4022,Z954,Z954⟩,(R u65 Z1670 65),(R u121 Z2532 121)⟩,⟨⟨Z424,Z3689,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4114,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1820 u44 44) u52 52),(R Z2721 u61 61)⟩,⟨⟨Z574,Z3860,Z574,Z574⟩,(R (R Z1346 u28 28) u59 59),(R u47 (R u7 Z1973 7) 47),(R u120 Z2841 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z3945 u84 84),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1497 32),Z2265,Z3328⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3566,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,(R Z4042 u84 84),Z1032,Z1032⟩,Z1710,Z2577⟩,⟨⟨Z454,Z3724,Z454,Z454⟩,⟨(R u57 Z1225 57),Z4135,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1841,(R Z2752 u125 125)⟩,⟨⟨Z612,Z3882,Z612,Z612⟩,(R Z1374 u123 123),(R u120 Z2049 120),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u1 Z811 1),Z3965,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3987,Z866,Z866⟩,Z1573,(R u48 (R u47 Z2390 47) 48)⟩,⟨⟨Z315,Z3613,Z315,Z315⟩,⟨(R u6 Z1074 6),Z4067,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2630⟩,⟨⟨Z500,Z3786,Z500,Z500⟩,Z1277,Z1890,Z2788⟩,⟨⟨(R u70 Z668 70),Z3911,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1454 u61 61),Z2156,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3488,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z4009,Z913,Z913⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z383 1),Z3645,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1786,Z2681⟩,⟨⟨(R Z548 u28 28),Z3824,(R Z548 u28 28),(R Z548 u28 28)⟩,(R Z1318 u122 122),(R u70 Z1944 70),Z2824⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z3933,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,(R u32 Z1482 32),(R (R (R Z2219 u105 105) u111 111) u123 123),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3524,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4027,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u65 Z1682 65),Z2548⟩,⟨⟨Z431,Z3699,Z431,Z431⟩,⟨(R u71 Z1155 71),Z4120,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1825 u44 44) u52 52),Z2729⟩,⟨⟨Z578,Z3864,Z578,Z578⟩,Z1351,(R u71 Z1988 71),Z2846⟩,⟨⟨Z766,Z3949,Z766,Z766⟩,Z1512,(R Z2272 u112 112),Z3337⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3572,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,(R Z4047 u84 84),Z1039,Z1039⟩,Z1722,(R Z2588 u122 122)⟩,⟨⟨Z463,Z3754,Z463,Z463⟩,⟨(R u57 Z1232 57),Z4147,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1849,Z2760⟩,⟨⟨Z619,Z3886,Z619,Z619⟩,Z1417,(R u57 Z2072 57),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z826 65),Z3969,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1538 32),Z2363,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3441,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3993,Z880,Z880⟩,Z1579,(R u47 Z2398 47)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3617,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z4072,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,Z2639⟩,⟨⟨Z507,Z3801,Z507,Z507⟩,(R Z1294 u58 58),(R Z1901 u69 69),(R u120 Z2793 120)⟩,⟨⟨(R u70 Z676 70),Z3917,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,(R Z2165 u105 105),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3501,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4013,Z935,Z935⟩,Z1640,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z399 65),Z3654,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z4104,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1796,(R u120 Z2690 120)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3835,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1322,(R u70 Z1950 70),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z720 71),Z3937,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2251,Z3317⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3545,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,(R Z4032 u84 84),Z1004,Z1004⟩,Z1695,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z440,Z3710,Z440,Z440⟩,⟨(R u32 Z1168 32),Z4125,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1829,Z2738⟩,⟨⟨Z596,Z3874,Z596,Z596⟩,Z1359,(R u71 Z2003 71),Z2858⟩,⟨⟨Z792,Z3955,Z792,Z792⟩,Z1517,(R u47 Z2289 47),Z3352⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3579,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z4052,Z1048,Z1048⟩,Z1730,(R Z2593 u122 122)⟩,⟨⟨Z472,Z3759,Z472,Z472⟩,⟨(R u121 Z1246 121),Z4152,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1860,Z2771⟩,⟨⟨(R Z628 u69 69),Z3899,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1427 u84 84) u96 96),(R u57 Z2080 57),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z834 65),Z3975,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1543 32),(R Z2376 u112 112),Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3422,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3980,Z847,Z847⟩,Z1549,(R u48 (R u47 Z2383 47) 48)⟩,⟨⟨(R u71 Z308 71),Z3595,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1060 6),Z4058,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1742,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z480,Z3775,Z480,Z480⟩,⟨(R u121 Z1257 121),Z4159,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1876 u5 5),(R u120 Z2781 120)⟩,⟨⟨(R u6 Z638 6),Z3904,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1440,Z2126,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3454,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3998,Z898,Z898⟩,(R Z1585 u96 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z368,Z3629,Z368,Z368⟩,⟨(R u70 Z1097 70),Z4079,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,(R Z2645 u123 123)⟩,⟨⟨Z519,Z3810,Z519,Z519⟩,Z1303,(R u6 Z1918 6),Z2806⟩,⟨⟨(R u7 Z688 7),Z3922,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1471,Z2170,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z162,Z3512,Z162,Z162⟩,⟨(R Z947 u84 84),Z4018,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u1 Z1653 1),(R u121 Z2528 121)⟩,⟨⟨(R Z417 u105 105),Z3663,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1142 71),Z4111,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,Z2704⟩,⟨⟨Z561,Z3854,Z561,Z561⟩,(R Z1343 u28 28),(R u47 (R u7 Z1967 7) 47),(R u120 Z2838 120)⟩,⟨⟨Z739,Z3942,Z739,Z739⟩,(R u32 Z1493 32),Z2259,Z3322⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3559,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1025 u5 5),(R Z4038 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1704,Z2570⟩,⟨⟨Z450,Z3718,Z450,Z450⟩,⟨Z1216,Z4131,Z1216,Z1216⟩,Z1837,(R Z2748 u125 125)⟩,⟨⟨Z607,Z3879,Z607,Z607⟩,(R Z1371 u123 123),(R Z2034 u56 56),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u1 Z806 1),Z3960,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1530 u96 96),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3984,Z858,Z858⟩,Z1560,(R u48 (R u47 Z2387 47) 48)⟩,⟨⟨(R u71 Z312 71),Z3603,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z4063,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,(R Z2620 u59 59)⟩,⟨⟨Z493,Z3782,Z493,Z493⟩,⟨Z1263,Z4166,Z1263,Z1263⟩,Z1884,Z2785⟩,⟨⟨(R Z656 u46 46),Z3908,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1451 u61 61),(R (R Z2142 u46 46) u58 58),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3479,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z4004,Z905,Z905⟩,(R u32 Z1601 32),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z377 1),Z3641,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z4084,Z1105,Z1105⟩,Z1780,Z2676⟩,⟨⟨Z525,Z3820,Z525,Z525⟩,Z1312,(R u70 Z1938 70),Z2820⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1479 u125 125),(R u47 Z2188 47),(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z189,Z3519,Z189,Z189⟩,⟨Z957,Z4023,Z957,Z957⟩,(R u65 Z1673 65),Z2537⟩,⟨⟨Z425,Z3690,Z425,Z425⟩,⟨(R u71 Z1150 71),Z4116,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1821 u44 44),(R Z2722 u61 61)⟩,⟨⟨Z575,Z3861,Z575,Z575⟩,(R (R Z1347 u28 28) u59 59),(R u47 (R u7 Z1976 7) 47),Z2843⟩,⟨⟨(R u32 Z751 32),(R Z3946 u84 84),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1499,Z2269,Z3331⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3568,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,(R Z4043 u84 84),Z1034,Z1034⟩,Z1715,Z2579⟩,⟨⟨Z457,Z3733,Z457,Z457⟩,⟨(R u57 Z1226 57),Z4137,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1846,Z2753⟩,⟨⟨Z613,Z3883,Z613,Z613⟩,Z1404,(R Z2059 u112 112),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z814,Z3966,Z814,Z814⟩,(R u32 Z1535 32),Z2360,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3988,Z868,Z868⟩,Z1575,(R u48 (R u47 Z2392 47) 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),Z4068,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1752,Z2632⟩,⟨⟨Z503,Z3787,Z503,Z503⟩,(R (R Z1291 u28 28) u58 58),Z1892,(R u120 Z2790 120)⟩,⟨⟨(R u70 Z670 70),Z3912,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1455,Z2158,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3489,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z4010,Z916,Z916⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z385 1),Z3651,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1789,(R u120 Z2684 120)⟩,⟨⟨(R Z549 u44 44),Z3825,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1319 u122 122),(R u70 Z1946 70),(R Z2829 u56 56)⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z3934,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,(R u32 Z1483 32),(R (R Z2220 u105 105) u123 123),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3528,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4029,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u65 Z1685 65),Z2551⟩,⟨⟨Z433,Z3706,Z433,Z433⟩,⟨(R u71 Z1156 71),Z4121,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,Z2730⟩,⟨⟨Z579,Z3866,Z579,Z579⟩,Z1353,(R u71 Z1991 71),Z2847⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3950,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1513,(R Z2274 u112 112),Z3339⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3574,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4048,Z1041,Z1041⟩,Z1724,(R Z2589 u122 122)⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,⟨(R u57 Z1234 57),Z4148,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1850,Z2761⟩,⟨⟨Z622,Z3896,Z622,Z622⟩,(R (R Z1422 u84 84) u96 96),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z828 65),Z3970,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1539 32),Z2365,Z3386⟩⟩⟩,⟨⟨⟨⟨Z35,Z3443,Z35,Z35⟩,⟨Z889,Z3994,Z889,Z889⟩,(R Z1581 u96 96),(R u47 Z2399 47)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3618,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z4074,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1768,(R Z2641 u123 123)⟩,⟨⟨Z510,Z3803,Z510,Z510⟩,(R (R Z1295 u28 28) u58 58),(R Z1902 u69 69),(R u120 Z2794 120)⟩,⟨⟨(R u70 Z677 70),Z3918,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,(R (R Z2166 u105 105) u122 122),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3505,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z4014,Z937,Z937⟩,(R u1 Z1644 1),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z402 65),Z3656,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),Z4106,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1797,(R Z2697 u84 84)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3837,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1333,(R u70 Z1951 70),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z723 71),Z3938,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,Z2252,Z3318⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3546,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1008,(R Z4033 u84 84),Z1008,Z1008⟩,Z1696,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z442,Z3712,Z442,Z442⟩,⟨(R u32 Z1174 32),Z4126,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1830,Z2739⟩,⟨⟨(R Z601 u5 5),Z3875,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1360,(R Z2005 u111 111),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u1 Z795 1),Z3956,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1525,Z2294,Z3353⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3589,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z4053,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1731,Z2594⟩,⟨⟨Z473,Z3760,Z473,Z473⟩,⟨(R u121 Z1249 121),Z4153,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1864,(R Z2776 u56 56)⟩,⟨⟨(R Z630 u69 69),Z3900,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,(R u57 Z2081 57),Z3052⟩,⟨⟨(R u65 Z835 65),Z3976,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1544 32),(R Z2377 u112 112),Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
