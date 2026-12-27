import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2115161 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 4094042157) (lf 136355548954736) (lf 4094042157) (lf 4094042157)) (lf 7449862223) (lf 9150666052579048063176)) (node (node (lf 46732801122323) (lf 3408241) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571364) (lf 1540282755446259734) (lf 9372022478413690945710)) (node (node (lf 2214830101) (lf 12080021521) (lf 2214830101) (lf 2214830101)) (lf 4228341807) (lf 121510733455565) (lf 1153061708313116862)) (node (node (lf 99517413531813) (lf 139650057355316) (lf 99517413531813) (lf 99517413531813)) (lf 15503909063) (lf 141302345490653) (lf 3195163))) (node (node (node (lf 110512261243017) (lf 3424597) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 62128917192783) (lf 1071985919098699946)) (node (node (lf 1677910035) (lf 3195259) (lf 1677910035) (lf 1677910035)) (lf 136351858458792) (lf 136903762043081) (lf 1153054011328954544)) (node (node (lf 1302559) (lf 15435874321) (lf 1302559) (lf 1302559)) (lf 175926021685296) (lf 53332690034719) (lf 3219847)) (node (node (lf 6912532515) (lf 125357748158536) (lf 6912532515) (lf 6912532515)) (lf 128107668906183) (lf 1876195) (lf 3211559))) (node (node (node (lf 112161730035856) (lf 3162463) (lf 112161730035856) (lf 112161730035856)) (lf 1450033) (lf 8855446076609772716176) (lf 62129856897103)) (node (node (lf 1261025489527685140) (lf 12482723845) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 855787295844221098) (lf 9150593986187843141784) (lf 140754200363192)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 55530505183301) (lf 140202833862875) (lf 3178765)) (node (node (lf 101716168335497) (lf 123159664394326) (lf 101716168335497) (lf 101716168335497)) (lf 129206509478091) (lf 61029808136231) (lf 3375413))) (node (node (node (lf 139273) (lf 3539301) (lf 139273) (lf 139273)) (lf 12483723443) (lf 117112149942421) (lf 140203907735783)) (node (node (lf 7969822190145161560200) (lf 12482723847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685107381) (lf 990912328639266970) (lf 17181671612)) (node (node (lf 1008894837687255184) (lf 126455112319016) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1630279) (lf 9371954918371161194654) (lf 3178773)) (node (node (lf 25841543503907) (lf 128657893703776) (lf 25841543503907) (lf 25841543503907)) (lf 761933) (lf 136905372803303) (lf 3277117)))) (node (node (node (node (lf 172037) (lf 3424585) (lf 172037) (lf 172037)) (lf 499757) (lf 16040730831) (lf 9150666052579047833768)) (node (node (lf 46732801187861) (lf 3506545) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 999917878962176198) (lf 62129856716849)) (node (node (lf 6241361941) (lf 13422362641) (lf 6241361941) (lf 6241361941)) (lf 8523341855) (lf 14832853149) (lf 17249067233)) (node (node (lf 98967590600869) (lf 119859250413626) (lf 98967590600869) (lf 98967590600869)) (lf 44535120453701) (lf 123709890961617) (lf 3178785))) (node (node (node (lf 237585) (lf 3359063) (lf 237585) (lf 237585)) (lf 91277957943850287122169894) (lf 62128917192777) (lf 7181475917)) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (lf 4094124075) (lf 136904298930389) (lf 15168323762)) (node (node (lf 6375612447) (lf 16107044881) (lf 6375612447) (lf 6375612447)) (lf 1630405) (lf 69825498701903) (lf 3326211)) (node (node (lf 11678318759) (lf 136352864600136) (lf 11678318759) (lf 11678318759)) (lf 128107132035269) (lf 1876069) (lf 3457321))) (node (node (node (lf 385055) (lf 3375457) (lf 385055) (lf 385055)) (lf 3288703017) (lf 14698602707) (lf 69826438324327)) (node (node (lf 101715094462613) (lf 14630469637) (lf 101715094462613) (lf 101715094462613)) (lf 855786745484361882) (lf 6376087579) (lf 1153058409375531192)) (node (node (lf 1318945) (lf 128653061865496) (lf 1318945) (lf 1318945)) (lf 11953940561512800755716) (lf 123710025162911) (lf 3293453)) (node (node (lf 101716168319113) (lf 131955757547606) (lf 101716168319113) (lf 101716168319113)) (lf 14698537163) (lf 1612349146650951718) (lf 3506485))) (node (node (node (lf 1187977) (lf 3457383) (lf 1187977) (lf 1187977)) (lf 169328817643540) (lf 121510330671253) (lf 140203773485287)) (node (node (lf 10404368998033204142098) (lf 14630469639) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685058205) (lf 53332555817037) (lf 8523735135)) (node (node (lf 1351717) (lf 139649252048936) (lf 1351717) (lf 1351717)) (lf 56630687948871) (lf 1843297) (lf 3326229)) (node (node (lf 102816082665643) (lf 126459138850916) (lf 102816082665643) (lf 102816082665643)) (lf 14027432133) (lf 136904835915945) (lf 3408193)))) (node (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (lf 11879686309) (lf 14966972615) (lf 7449960491)) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (lf 20804255766) (lf 999917328870719638) (lf 132507192074449)) (node (node (lf 12684861595) (lf 14362001425) (lf 12684861595) (lf 12684861595)) (lf 139650796044462) (lf 15101304989) (lf 17249018097)) (node (node (lf 1368103) (lf 128655343566906) (lf 1368103) (lf 1368103)) (lf 1477224663142154308) (lf 141302345441441) (lf 3359011))) (node (node (node (lf 630829) (lf 3490135) (lf 630829) (lf 630829)) (lf 16040468655) (lf 123709085556937) (lf 1639371844128178220)) (node (node (lf 118208171548823) (lf 3441023) (lf 118208171548823) (lf 118208171548823)) (lf 105016045559963) (lf 136903762026649) (lf 3080313)) (node (node (lf 6375858207) (lf 17046683665) (lf 6375858207) (lf 6375858207)) (lf 1663175) (lf 52232909938719) (lf 3482023)) (node (node (lf 26940786663461) (lf 123159530176596) (lf 26940786663461) (lf 26940786663461)) (lf 8560262142083443769540) (lf 128108474425509) (lf 3195179))) (node (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 51132995510293) (lf 69826438291503)) (node (node (lf 119309428007063) (lf 15704342533) (lf 119309428007063) (lf 119309428007063)) (lf 4094124061) (lf 122610379350171) (lf 876635)) (node (node (lf 2214830105) (lf 98967321215016) (lf 2214830105) (lf 2214830105)) (lf 14295867589) (lf 140202699612375) (lf 3244303)) (node (node (lf 128105521160329) (lf 125358956118106) (lf 128105521160329) (lf 128105521160329)) (lf 1053962173398221003) (lf 1071984270166999206) (lf 3424567))) (node (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (lf 101716973740197) (lf 990909030104334484) (lf 140203773485231)) (node (node (lf 120409073885339) (lf 15704342535) (lf 120409073885339) (lf 120409073885339)) (lf 4228341807) (lf 53332555767885) (lf 1720444884026638398)) (node (node (lf 55528357404707) (lf 117659824472116) (lf 55528357404707) (lf 55528357404707)) (lf 13893181639) (lf 53332555735073) (lf 3277079)) (node (node (lf 102266259734699) (lf 139653278580836) (lf 102266259734699) (lf 102266259734699)) (lf 1695823) (lf 132506789388457) (lf 3522881)))) (node (node (node (node (lf 40134926082057) (lf 3260753) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 1712209) (lf 130857656139978)) (node (node (lf 98966516727957) (lf 3506553) (lf 98966516727957) (lf 98966516727957)) (lf 136901614280873) (lf 119311441764505) (lf 1153054011731804336)) (node (node (lf 14832378013) (lf 15033171985) (lf 14832378013) (lf 14832378013)) (lf 4228358177) (lf 1826911) (lf 1157564758855909600)) (node (node (lf 56628003282983) (lf 116561655005256) (lf 56628003282983) (lf 56628003282983)) (lf 1477224663142137864) (lf 9445746397715736690848) (lf 3227941))) (node (node (node (lf 1679505) (lf 3178845) (lf 1679505) (lf 1679505)) (lf 12819226791) (lf 8265082710607389065360) (lf 69826572574827)) (node (node (lf 14362591383) (lf 1187845) (lf 14362591383) (lf 14362591383)) (lf 105015911276715) (lf 136903761928345) (lf 141303956185273)) (node (node (lf 14966595743) (lf 102264782405656) (lf 14966595743) (lf 14966595743)) (lf 1859787) (lf 105785658228184424664121374) (lf 3178761)) (node (node (lf 1333088032240467976) (lf 131955623329876) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 8560262142083443769480) (lf 1044961022799544484) (lf 3178801))) (node (node (node (lf 1695903) (lf 3391845) (lf 1695903) (lf 1695903)) (lf 797232803100295312) (lf 1531274456545656852) (lf 132507192090855)) (node (node (lf 7969714099905612644488) (lf 1187847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094074909) (lf 122610245001371) (lf 17248788669)) (node (node (lf 87046200935750735069642768) (lf 117659019165736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 125907840344261) (lf 140202699579599) (lf 3358995)) (node (node (lf 8560118005452542083208) (lf 136354072559706) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6241787981) (lf 132506789404901) (lf 3359035))) (node (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 99517816152213) (lf 188022797295686) (lf 9372026984762366017710)) (node (node (lf 119859250954395) (lf 10200743953) (lf 119859250954395) (lf 119859250954395)) (lf 516127) (lf 123709890978005) (lf 140203773386943)) (node (node (lf 55528894308389) (lf 126455917625396) (lf 55528894308389) (lf 55528894308389)) (lf 127007486189767) (lf 12986944728738600452128) (lf 3473689)) (node (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (lf 7449747535) (lf 136905372803273) (lf 3227973))))) (node (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 401453) (lf 139654083887216) (lf 401453) (lf 401453)) (lf 14027448523) (lf 9150666052579048063144)) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571348) (lf 122610110881991) (lf 1974385)) (node (node (lf 4093911069) (lf 12080783412) (lf 4093911069) (lf 4093911069)) (lf 4228341791) (lf 14832853205) (lf 140203706269886)) (node (node (lf 125905692598437) (lf 109963645616186) (lf 125905692598437) (lf 125905692598437)) (lf 127008023109831) (lf 123710025212065) (lf 3277083))) (node (node (node (lf 92369178460297) (lf 3473749) (lf 92369178460297) (lf 92369178460297)) (lf 4228243495) (lf 53331750395977) (lf 7584178277)) (node (node (lf 47830433718291) (lf 3219847) (lf 47830433718291) (lf 47830433718291)) (lf 136351858458776) (lf 119311441666201) (lf 1859795)) (node (node (lf 2214846491) (lf 15436226662) (lf 2214846491) (lf 2214846491)) (lf 175926021685280) (lf 53332690001999) (lf 3227907)) (node (node (lf 6912598055) (lf 126457259802696) (lf 6912598055) (lf 6912598055)) (lf 119310502125705) (lf 15772475619) (lf 3375401))) (node (node (node (lf 253969) (lf 3277151) (lf 253969) (lf 253969)) (lf 3288719401) (lf 14430150867) (lf 62129856897071)) (node (node (lf 1261021641035644936) (lf 13422362629) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 855787295844221082) (lf 9150593986187708924056) (lf 140754200232120)) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (lf 55531042054213) (lf 123710025195679) (lf 3195149)) (node (node (lf 128105521160359) (lf 125358687682646) (lf 128105521160359) (lf 128105521160359)) (lf 14698520779) (lf 196819964190790) (lf 3391797))) (node (node (node (lf 270353) (lf 3359079) (lf 270353) (lf 270353)) (lf 1482805) (lf 121510599237829) (lf 132507192058031)) (node (node (lf 1269787) (lf 13422362631) (lf 1269787) (lf 1269787)) (lf 12685107373) (lf 999919527894007962) (lf 1802428)) (node (node (lf 2617548835) (lf 128654135607336) (lf 2617548835) (lf 2617548835)) (lf 47834058006599) (lf 9371954918371161129118) (lf 3195157)) (node (node (lf 58826892337187) (lf 131956428636256) (lf 58826892337187) (lf 58826892337187)) (lf 14027432139) (lf 132506789404873) (lf 3309885)))) (node (node (node (node (lf 303109) (lf 3457353) (lf 303109) (lf 303109)) (lf 11879686315) (lf 13893198023) (lf 9150666052578913616040)) (node (node (lf 83417800140907063963435012) (lf 3539313) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228177943) (lf 999917878962176150) (lf 7583965233)) (node (node (lf 6241624093) (lf 13422960712) (lf 6241624093) (lf 6241624093)) (lf 140200551866543) (lf 15101305045) (lf 141304358969585)) (node (node (lf 125355869667493) (lf 123157785346106) (lf 125355869667493) (lf 125355869667493)) (lf 40136939708425) (lf 141302345474265) (lf 3211553))) (node (node (node (lf 368657) (lf 3408215) (lf 368657) (lf 368657)) (lf 11879702699) (lf 101553310987325458780586000) (lf 7181475885)) (node (node (lf 5838659603) (lf 3359103) (lf 5838659603) (lf 5838659603)) (lf 11584834534455803985946) (lf 123709622493337) (lf 2039929)) (node (node (lf 2080595991) (lf 16107315312) (lf 2080595991) (lf 2080595991)) (lf 1663173) (lf 69825498701855) (lf 3350935)) (node (node (lf 15436415143) (lf 139651399532616) (lf 15436415143) (lf 15436415143)) (lf 128107668906181) (lf 6778560549) (lf 3506473))) (node (node (node (lf 647199) (lf 3408225) (lf 647199) (lf 647199)) (lf 7583703085) (lf 1761491) (lf 61030076833871)) (node (node (lf 101715631349911) (lf 15033171973) (lf 101715631349911) (lf 101715631349911)) (lf 1548349) (lf 12765570287955624935450) (lf 1040491)) (node (node (lf 2214846489) (lf 131951596797976) (lf 2214846489) (lf 2214846489)) (lf 11953940565911115702276) (lf 140202833862863) (lf 3326221)) (node (node (lf 128105521160357) (lf 136353804124246) (lf 128105521160357) (lf 128105521160357)) (lf 15772278987) (lf 131407277777095) (lf 3522869))) (node (node (node (lf 1319057) (lf 3506535) (lf 1319057) (lf 1319057)) (lf 169328347742228) (lf 990910679573217476) (lf 131407411994831)) (node (node (lf 10404369013426501156891) (lf 15033171975) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 851282596235411612) (lf 53332555816989) (lf 8523735103)) (node (node (lf 29139809902627) (lf 102266661453876) (lf 29139809902627) (lf 29139809902627)) (lf 12027664488512367419398) (lf 53332690051153) (lf 3162391)) (node (node (lf 129204361732267) (lf 128658162139236) (lf 129204361732267) (lf 129204361732267)) (lf 14832771277) (lf 128108608430249) (lf 3440961)))) (node (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (lf 12685025453) (lf 16040714439) (lf 131407411962027)) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (lf 20804059158) (lf 123709622509781) (lf 141303419314385)) (node (node (lf 14832345243) (lf 14362484822) (lf 14832345243) (lf 14832345243)) (lf 139650796044446) (lf 14832804045) (lf 17249018081)) (node (node (lf 2751782947) (lf 131953878499386) (lf 2751782947) (lf 2751782947)) (lf 12101424440460528091144) (lf 9445746397716005191888) (lf 3391779))) (node (node (node (lf 9887797121271134814212) (lf 3539287) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 132505178579145) (lf 1639368545190641708)) (node (node (lf 10604445847) (lf 3473791) (lf 10604445847) (lf 10604445847)) (lf 103916399648939) (lf 136904298930377) (lf 3080313)) (node (node (lf 10805829787) (lf 17046839422) (lf 10805829787) (lf 10805829787)) (lf 1728711) (lf 69825364418639) (lf 3514795)) (node (node (lf 22542605918217) (lf 125358553464916) (lf 22542605918217) (lf 22542605918217)) (lf 7969930299079227113608) (lf 128108474179749) (lf 3244331))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 186923151433796) (lf 110620845065368920025317422)) (node (node (lf 101715631349909) (lf 16107044869) (lf 101715631349909) (lf 101715631349909)) (lf 33539064504365) (lf 121510733439131) (lf 876603)) (node (node (lf 53328528777241) (lf 102265856147496) (lf 53328528777241) (lf 53328528777241)) (lf 15369609413) (lf 122610245099679) (lf 3260687)) (node (node (lf 6789194545579406164104) (lf 126458467762266) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1679437) (lf 1044962122311188646) (lf 3473719))) (node (node (node (lf 1812111379) (lf 3309933) (lf 1812111379) (lf 1812111379)) (lf 101716973740181) (lf 990910679573102740) (lf 140203773452495)) (node (node (lf 120409073901723) (lf 16107044871) (lf 120409073901723) (lf 120409073901723)) (lf 4228341791) (lf 53332555767837) (lf 141304358887647)) (node (node (lf 55528894275619) (lf 119858847760436) (lf 55528894275619) (lf 55528894275619)) (lf 14430052551) (lf 1585320401457348688) (lf 3375385)) (node (node (lf 128654538801323) (lf 128658296356966) (lf 128654538801323) (lf 128654538801323)) (lf 5436465227) (lf 136904835899593) (lf 3547567)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3342673) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719403) (lf 53331750412365) (lf 130857656139946)) (node (node (lf 116558702772373) (lf 3539321) (lf 116558702772373) (lf 116558702772373)) (lf 136901614280857) (lf 123709622509769) (lf 1085498367650955440)) (node (node (lf 12684861589) (lf 15033573472) (lf 12684861589) (lf 12684861589)) (lf 4228259873) (lf 53332690034775) (lf 3162371)) (node (node (lf 6912548903) (lf 117661166649416) (lf 6912548903) (lf 6912548903)) (lf 119310502125765) (lf 9445746396616225063072) (lf 3309861))) (node (node (node (lf 1417373) (lf 3195229) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 8855378520966094717072) (lf 62129856929871)) (node (node (lf 1253401) (lf 10200743941) (lf 1253401) (lf 1253401)) (lf 105015911276699) (lf 9150593986187843240136) (lf 141303956054201)) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (lf 1017928978064261316) (lf 105785658223678075989245982) (lf 3211529)) (node (node (lf 1333091880732508168) (lf 136353669906516) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 8560262142083443753096) (lf 125909249589412) (lf 3211569))) (node (node (node (lf 1695919) (lf 3424613) (lf 1695919) (lf 1695919)) (lf 1080961229026328720) (lf 121510599237843) (lf 140203907735787)) (node (node (lf 7969822190145161576596) (lf 10200743943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11658617006051033448476) (lf 999920078253867210) (lf 2097372)) (node (node (lf 725166411895472272) (lf 119858042454056) (lf 725166411895472272) (lf 725166411895472272)) (lf 125908377215173) (lf 140202699579551) (lf 3391763)) (node (node (lf 8560118009301034123400) (lf 139652607492186) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 663629) (lf 136904835916005) (lf 3391803))) (node (node (node (lf 29138736029715) (lf 3309935) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447573) (lf 1540282755446259734) (lf 8855513644349823500462)) (node (node (lf 1286173) (lf 10201735192) (lf 1286173) (lf 1286173)) (lf 1040447) (lf 123709890977997) (lf 140754603065566)) (node (node (lf 55528894341157) (lf 128654940913716) (lf 55528894341157) (lf 55528894341157)) (lf 127008023060679) (lf 1585320401457250336) (lf 3490073)) (node (node (lf 3288703019) (lf 131957099724906) (lf 3288703019) (lf 3288703019)) (lf 5302214727) (lf 136905372803241) (lf 3342661))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3375433) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 4094009381) (lf 139654620758136) (lf 4094009381) (lf 4094009381)) (lf 14027448519) (lf 8855486620552901755048)) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (lf 828761849185206420) (lf 119311441649815) (lf 7584211025)) (node (node (lf 6241394717) (lf 12482723857) (lf 6241394717) (lf 6241394717)) (lf 8523341883) (lf 121510733455517) (lf 17249067257)) (node (node (lf 125906229469349) (lf 116560715481146) (lf 125906229469349) (lf 125906229469349)) (lf 1035945575865450695) (lf 141302345490649) (lf 3326235))) (node (node (node (lf 109961364504713) (lf 3490133) (lf 109961364504713) (lf 109961364504713)) (lf 7449468967) (lf 62127843418185) (lf 7584178253)) (node (node (lf 2080579607) (lf 3277179) (lf 2080579607) (lf 2080579607)) (lf 136351858360472) (lf 136903762043033) (lf 1859763)) (node (node (lf 2214846487) (lf 15704342545) (lf 2214846487) (lf 2214846487)) (lf 175926021586976) (lf 69825498701911) (lf 3260675)) (node (node (lf 88859811084653856798556166) (lf 128656283091016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 128106595147913) (lf 1892579) (lf 3408169))) (node (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (lf 62125695688745) (lf 14698586323) (lf 69826572574799)) (node (node (lf 1261025489527685128) (lf 14227767301) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 855787295844155546) (lf 1794139) (lf 136904768684216)) (node (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (lf 55531042086981) (lf 123710025162959) (lf 3244301)) (node (node (lf 128104447402121) (lf 126458199326806) (lf 128104447402121) (lf 128104447402121)) (lf 15772262603) (lf 196819964190758) (lf 3424565))) (node (node (node (lf 401425) (lf 3408231) (lf 401425) (lf 401425)) (lf 33538661720085) (lf 121510599237781) (lf 140203907735759)) (node (node (lf 50029725442067) (lf 14227767303) (lf 50029725442067) (lf 50029725442067)) (lf 12685107357) (lf 1810525) (lf 17181671612)) (node (node (lf 2885984291) (lf 131952670539816) (lf 2885984291) (lf 2885984291)) (lf 56630151028807) (lf 9371954918370892693662) (lf 3227925)) (node (node (lf 10994736874783114616866) (lf 136354475212896) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13758980293) (lf 132506789404841) (lf 3350935)))) (node (node (node (node (lf 565253) (lf 3490121) (lf 565253) (lf 565253)) (lf 11611234469) (lf 14966972619) (lf 1925227)) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 170428463366166) (lf 972895731106496662) (lf 1657386792661942320)) (node (node (lf 85837127663781805736280084) (lf 14227767313) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866527) (lf 123709890928797) (lf 141304358969569)) (node (node (lf 125356406538405) (lf 125356808634426) (lf 125356406538405) (lf 125356406538405)) (lf 44535120453641) (lf 141302345474257) (lf 3277089))) (node (node (node (lf 630801) (lf 3424599) (lf 630801) (lf 630801)) (lf 11879702695) (lf 101553901283135817486237712) (lf 7584129101)) (node (node (lf 5838725143) (lf 3383707) (lf 5838725143) (lf 5838725143)) (lf 105016045559987) (lf 136903762026697) (lf 3080313)) (node (node (lf 4228112407) (lf 16643981329) (lf 4228112407) (lf 4228112407)) (lf 1728709) (lf 52232909938767) (lf 3416479)) (node (node (lf 15436464295) (lf 117661971955796) (lf 15436464295) (lf 15436464295)) (lf 128106595131529) (lf 195719848296484) (lf 3522857))) (node (node (node (lf 647215) (lf 3440993) (lf 647215) (lf 647215)) (lf 7583703081) (lf 1794259) (lf 61030076833839)) (node (node (lf 101715094462601) (lf 15301640197) (lf 101715094462601) (lf 101715094462601)) (lf 4094124085) (lf 122610379350227) (lf 1040475)) (node (node (lf 53328528793625) (lf 136349643374616) (lf 53328528793625) (lf 53328528793625)) (lf 14295834821) (lf 140202833862815) (lf 3162383)) (node (node (lf 128104447385737) (lf 139652339056726) (lf 128104447385737) (lf 128104447385737)) (lf 129207314800843) (lf 131407277777063) (lf 3359031))) (node (node (node (lf 1450129) (lf 3539303) (lf 1450129) (lf 1450129)) (lf 1387141674136010772) (lf 990910679573217428) (lf 131407411994799)) (node (node (lf 102815008792731) (lf 15301640199) (lf 102815008792731) (lf 102815008792731)) (lf 1564735) (lf 51133398294605) (lf 8523604031)) (node (node (lf 55528088969251) (lf 109963242962996) (lf 55528088969251) (lf 55528088969251)) (lf 12027736546106405347334) (lf 53332690051105) (lf 3211543)) (node (node (lf 129205167038635) (lf 131956697071716) (lf 129205167038635) (lf 129205167038635)) (lf 14832738501) (lf 136905372803301) (lf 3473729)))) (node (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (lf 12684992677) (lf 16040845519) (lf 131407411765419)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (lf 170428463366166) (lf 119311441764553) (lf 141303419314353)) (node (node (lf 10805813397) (lf 14630469649) (lf 10805813397) (lf 10805813397)) (lf 139650795946142) (lf 14832803997) (lf 17248952545)) (node (node (lf 56627600613411) (lf 136351925076026) (lf 56627600613411) (lf 56627600613411)) (lf 1477220814650114056) (lf 8302034753247350751392) (lf 3522851))) (node (node (node (lf 1286289) (lf 3359067) (lf 1286289) (lf 1286289)) (lf 12819226795) (lf 132506252353741) (lf 1957999)) (node (node (lf 14362542231) (lf 3506559) (lf 14362542231) (lf 14362542231)) (lf 103916399648923) (lf 123709622395033) (lf 3080313)) (node (node (lf 10805829783) (lf 92369177608216) (lf 10805829783) (lf 10805829783)) (lf 1859783) (lf 69825364418591) (lf 3547567)) (node (node (lf 26940786663433) (lf 126458065109076) (lf 26940786663433) (lf 26940786663433)) (lf 8560226109437932765320) (lf 127558718603460) (lf 3309867))) (node (node (node (lf 1695889) (lf 3539297) (lf 1695889) (lf 1695889)) (lf 132503030849705) (lf 186923151433748) (lf 110621361578709332567638062)) (node (node (lf 119309428007061) (lf 16643981317) (lf 119309428007061) (lf 119309428007061)) (lf 33539064504349) (lf 121510733373595) (lf 745531)) (node (node (lf 6509830173) (lf 109962437656616) (lf 6509830173) (lf 6509830173)) (lf 15369674949) (lf 140202699612367) (lf 3293455)) (node (node (lf 8560118009301034123428) (lf 128657491050586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5167996997) (lf 1071984270166769830) (lf 3506487))) (node (node (node (lf 1812127763) (lf 3342701) (lf 1812127763) (lf 1812127763)) (lf 103915996995749) (lf 1761367) (lf 140203773452463)) (node (node (lf 102265185861787) (lf 16643981319) (lf 102265185861787) (lf 102265185861787)) (lf 8523341883) (lf 12839366271999406604316) (lf 141304358887615)) (node (node (lf 29140078370853) (lf 123157382692916) (lf 29140078370853) (lf 29140078370853)) (lf 15503794375) (lf 12986944728738600452128) (lf 3408153)) (node (node (lf 128655344107691) (lf 131956831289446) (lf 128655344107691) (lf 128655344107691)) (lf 5436465223) (lf 136904835899561) (lf 3178821)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 53331750412361) (lf 130857655943338)) (node (node (lf 116560313417877) (lf 3162491) (lf 116560313417877) (lf 116560313417877)) (lf 136901614182553) (lf 136904298930391) (lf 1153054011731607728)) (node (node (lf 14832345237) (lf 15301640209) (lf 14832345237) (lf 14832345237)) (lf 4094042145) (lf 53332690034767) (lf 3187075)) (node (node (lf 3154436131) (lf 119860189937736) (lf 3154436131) (lf 3154436131)) (lf 119311039013063) (lf 15504023779) (lf 3326245))) (node (node (node (lf 1679517) (lf 3277149) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 8855446076609906966672) (lf 62129856929839)) (node (node (lf 18143619768341) (lf 11274616837) (lf 18143619768341) (lf 18143619768341)) (lf 105015911211163) (lf 8265118743802991411352) (lf 136904835801273)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 1613893) (lf 123710025195735) (lf 3227913)) (node (node (lf 1333091880732491784) (lf 139652204838996) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1663051) (lf 127558718357668) (lf 3260721))) (node (node (node (lf 113261375897744) (lf 3457381) (lf 113261375897744) (lf 113261375897744)) (lf 1080961229026295952) (lf 121510330785989) (lf 132507192090831)) (node (node (lf 7969822186296669536392) (lf 11274616839) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399665325) (lf 999920078253867162) (lf 2097340)) (node (node (lf 1008894837821505680) (lf 123156577386536) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 125908377247941) (lf 9371954918371161194702) (lf 3424531)) (node (node (lf 8560118009301034107016) (lf 125359358771296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6241755205) (lf 128108608659657) (lf 3440955))) (node (node (node (lf 46730922074131) (lf 3342703) (lf 46730922074131) (lf 46730922074131)) (lf 101716973625493) (lf 188022797295638) (lf 9372026984762365821102)) (node (node (lf 2214830107) (lf 11274616849) (lf 2214830107) (lf 2214830107)) (lf 8523341871) (lf 15101305051) (lf 140754603065534)) (node (node (lf 88253503491431971867082756) (lf 131953475846196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14430101703) (lf 1585320401323032608) (lf 3522841)) (node (node (lf 3020251173) (lf 136355146301546) (lf 3020251173) (lf 3020251173)) (lf 6375989319) (lf 132506789159081) (lf 3162439))))) (node (node (node (node (node (lf 73733) (lf 3408201) (lf 73733) (lf 73733)) (lf 368677) (lf 14966989007) (lf 9150634525732254580904)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (lf 846776247694688404) (lf 122609976533143) (lf 7584210993)) (node (node (lf 4093878293) (lf 12483436602) (lf 4093878293) (lf 4093878293)) (lf 8523341871) (lf 14832853197) (lf 17249067249)) (node (node (lf 125906229502117) (lf 117660227125306) (lf 125906229502117) (lf 125906229502117)) (lf 1646665) (lf 141302345490641) (lf 3490077))) (node (node (node (lf 109962438246537) (lf 3539285) (lf 109962438246537) (lf 109962438246537)) (lf 7449600047) (lf 62128917192781) (lf 7584178221)) (node (node (lf 47830836387863) (lf 3309947) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 123709622493385) (lf 1728691)) (node (node (lf 4228128799) (lf 15704662122) (lf 4228128799) (lf 4228128799)) (lf 175925887369248) (lf 53332690001951) (lf 3293443)) (node (node (lf 127005338443943) (lf 131954818023496) (lf 127005338443943) (lf 127005338443943)) (lf 119311039013061) (lf 1925347) (lf 3424553))) (node (node (node (lf 647185) (lf 3342687) (lf 647185) (lf 647185)) (lf 7583703087) (lf 1745107) (lf 69826572574767)) (node (node (lf 1261025489527668744) (lf 14362001413) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 846779546229620890) (lf 6376104027) (lf 1153058409375531192)) (node (node (lf 8191210140627843104918) (lf 126454038577176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11953868503918762827780) (lf 140202833862871) (lf 3260685)) (node (node (lf 101716705222821) (lf 128657222615126) (lf 101716705222821) (lf 101716705222821)) (lf 129207314784459) (lf 196819494158374) (lf 3473717))) (node (node (node (lf 663569) (lf 3424615) (lf 663569) (lf 663569)) (lf 169328817643556) (lf 119311307415701) (lf 140203907735727)) (node (node (lf 10404224882845128286226) (lf 14362001415) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685058221) (lf 53332555817045) (lf 2089087)) (node (node (lf 1306066984232058915) (lf 136350717116456) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 56630687899719) (lf 9371950412022486253726) (lf 3277077)) (node (node (lf 10994736881380318609451) (lf 139653010145376) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14832738507) (lf 136904835915977) (lf 3375425)))) (node (node (node (node (lf 73735) (lf 3539273) (lf 73735) (lf 73735)) (lf 12684992683) (lf 16040714443) (lf 909419)) (node (node (lf 83418980840616371454885892) (lf 3375481) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 20804255782) (lf 999917878962077846) (lf 141303419363561)) (node (node (lf 10537361557) (lf 14228267092) (lf 10537361557) (lf 10537361557)) (lf 105015844126878) (lf 15101305037) (lf 141304358904033)) (node (node (lf 125356406571173) (lf 126456320278586) (lf 125356406571173) (lf 125356406571173)) (lf 44535120437257) (lf 141302345474209) (lf 3293473))) (node (node (node (lf 368669) (lf 3473751) (lf 368669) (lf 368669)) (lf 12819243183) (lf 132505178595529) (lf 7584129069)) (node (node (lf 84023517438318590189256710) (lf 3408255) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105016045559979) (lf 119311307448473) (lf 3080313)) (node (node (lf 6375596055) (lf 16644186232) (lf 6375596055) (lf 6375596055)) (lf 1859781) (lf 69825364451415) (lf 3449251)) (node (node (lf 1384489) (lf 119860995244116) (lf 1384489) (lf 1384489)) (lf 128107668906121) (lf 128108474425541) (lf 3162411))) (node (node (node (lf 9961593105864873607174) (lf 3473761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91882494582086001678942224) (lf 1744981) (lf 69826438291535)) (node (node (lf 119307280507017) (lf 15435874309) (lf 119307280507017) (lf 119307280507017)) (lf 4094124077) (lf 122610379350219) (lf 1040443)) (node (node (lf 6509830175) (lf 139648178307096) (lf 6509830175) (lf 6509830175)) (lf 15369576645) (lf 122610245099727) (lf 3211535)) (node (node (lf 128105521225897) (lf 123159932829786) (lf 128105521225897) (lf 128105521225897)) (lf 15772377291) (lf 1071984270166999238) (lf 3408183))) (node (node (node (lf 1712273) (lf 3178861) (lf 1712273) (lf 1712273)) (lf 103916265447603) (lf 972894631594852500) (lf 140203773485263)) (node (node (lf 120407194837147) (lf 15435874311) (lf 120407194837147) (lf 120407194837147)) (lf 516155) (lf 51133398294557) (lf 69826438225983)) (node (node (lf 29140078338083) (lf 116560312827956) (lf 29140078338083) (lf 29140078338083)) (lf 12027736550504854511622) (lf 53332689952801) (lf 3227927)) (node (node (lf 129205167055019) (lf 136354743648356) (lf 129205167055019) (lf 129205167055019)) (lf 990906280989769924) (lf 132506789388489) (lf 3506497)))) (node (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (lf 846773498580123812) (lf 8781650092566125297862) (lf 129207851638955)) (node (node (lf 117110136348821) (lf 3473785) (lf 117110136348821) (lf 117110136348821)) (lf 101716973658265) (lf 136903762043093) (lf 1153054011731804368)) (node (node (lf 12684894365) (lf 14630920282) (lf 12684894365) (lf 12684894365)) (lf 4228358193) (lf 8265136760400524181660) (lf 141303956250849)) (node (node (lf 3154452519) (lf 139650460008506) (lf 3154452519) (lf 3154452519)) (lf 1477224663142154248) (lf 9445746397716005191840) (lf 3178789))) (node (node (node (lf 1417361) (lf 3391835) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 132506252353737) (lf 62129856929895)) (node (node (lf 117658348617879) (lf 3539327) (lf 117658348617879) (lf 117658348617879)) (lf 103916399583387) (lf 136904298930329) (lf 141303956185305)) (node (node (lf 12819112095) (lf 98966247473176) (lf 12819112095) (lf 12819112095)) (lf 1728715) (lf 105784551419033653416149022) (lf 3383707)) (node (node (lf 1333091880732508196) (lf 128657088397396) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 8560262138234951729288) (lf 127558718603428) (lf 3457327))) (node (node (node (lf 1433759) (lf 3375461) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 186922681532436) (lf 110621361574202983892762670)) (node (node (lf 6789122479188201341064) (lf 17046683653) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094074925) (lf 122610245066907) (lf 1702429935492874298)) (node (node (lf 6509830169) (lf 116559507521576) (lf 6509830169) (lf 6509830169)) (lf 117111747322053) (lf 140202699612319) (lf 3326223)) (node (node (lf 8560081976655523119240) (lf 131956025983066) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5436448837) (lf 1071983720075411622) (lf 3522871))) (node (node (node (lf 1234000593027235859) (lf 3162479) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103915996995733) (lf 52232641372183) (lf 9372026984762366017742)) (node (node (lf 119857371906203) (lf 17046683655) (lf 119857371906203) (lf 119857371906203)) (lf 516143) (lf 12839352759550854397980) (lf 141304358756543)) (node (node (lf 55528357437477) (lf 125356405981236) (lf 55528357437477) (lf 55528357437477)) (lf 118211393167559) (lf 1585320401457348640) (lf 3424537)) (node (node (lf 128655344124075) (lf 136354877866086) (lf 128655344124075) (lf 128655344124075)) (lf 6376005711) (lf 128108474212521) (lf 3195205)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228259887) (lf 62127843434569) (lf 129207784521898)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (lf 101716906541208) (lf 123709622509721) (lf 9445818464106941382832)) (node (node (lf 14832607389) (lf 15302008932) (lf 14832607389) (lf 14832607389)) (lf 1441185969645944864) (lf 69825498701915) (lf 3195139)) (node (node (lf 56628003266595) (lf 123158724870216) (lf 56628003266595) (lf 56628003266595)) (lf 114912455614601) (lf 15772459235) (lf 3162407))) (node (node (node (lf 1679533) (lf 3342685) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 8855446076609906933904) (lf 69826572574823)) (node (node (lf 18143619751945) (lf 12080021509) (lf 18143619751945) (lf 18143619751945)) (lf 102816351084699) (lf 9150593986187843240088) (lf 140754200363224)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 46734412161093) (lf 123710025195727) (lf 3326217)) (node (node (lf 128104447402149) (lf 119861129461846) (lf 128104447402149) (lf 128104447402149)) (lf 1486246156383649867) (lf 1892455) (lf 3309873))) (node (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 121510330785941) (lf 132507192090799)) (node (node (lf 7969822190145161576584) (lf 12080021511) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399665309) (lf 999920078253801626) (lf 17181671612)) (node (node (lf 1008894837821472912) (lf 125355600674856) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1026937276964864197) (lf 8265145767599913156766) (lf 3522835)) (node (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (lf 630853) (lf 128108608659625) (lf 3195197))) (node (node (node (lf 46731190509587) (lf 3375473) (lf 46731190509587) (lf 46731190509587)) (lf 103915996881045) (lf 188022327394326) (lf 9372026984762097385646)) (node (node (lf 1946378261) (lf 11275477032) (lf 1946378261) (lf 1946378261)) (lf 8523341855) (lf 123709890977949) (lf 140754602934462)) (node (node (lf 88255274378863047984037892) (lf 136351522422836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15503843527) (lf 123710025212121) (lf 3162395)) (node (node (lf 3288703013) (lf 139653681234026) (lf 3288703013) (lf 3288703013)) (lf 7449731143) (lf 136904835670185) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p2115161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x273c30b86cb13ce1a9c38389e30d4a141c48d850900820b8c37a86f3150a0b14271820d065616ec5244a858c6a0f044f086d1139e185c36589e70d4e1c144f286b111221cb442c888f0e6e218c53386a50a0e246c284804105c60afc26a80f300ba08c433a821713be05a42e185c506c2066c19d895d067a060c2d689dc94cf185c35386a50782278436889cf0a0626c427286cb13ce15541e484e305761c0c37f841314ce0cec536c33d08a5185e1e089e10da2273c283891b0a12010417186cb13ce185c16184d314d929fe229836114330cf419d46178c2e0f044f086d1139e141c48d850900820b8c36589e7061628b450c82c709a629fa541c66515031c1c37d4a7f8d96279c536ca6d0db929f642c8a7b9152224253cc0ad0156286a53bc28f0b8a29d63e98a73910e21a2537c74d009d29b638389e30d521684524c62313b9286615e844d09c5185e1e089e10da2273c283891b0a12010417186cb13ce135416382c303d20c341e4805c8c2701e422a43c18c26292453689e712360f040f78a7500ba0c3430986150e0614645378a730dfa1c144e089e50d62223c39b882908fa299c0a18139027e26c450c89dd0c2e07b427286d908a61154161833d00f2097c2dd85b5031202a40e581cd01ae250a53ac3cb0c2529ce30a81ef123629c41e5805c94e30c342ad870294df184c1e081ed123629bc1f38515008129be3098a4994921b8a536c6130d9a0f3c4e74a198c26292450c4a6b85ee013a50cca190dc5293603c826a9433184c50c830d149928661e0861303da246c1f38041022614244e780fb1432139430a83bd03de0a9c48c88cb0dfa0b0c38187050e0e097c28c840d13ca278c4ba805d08aa114c358812101020d144478737106a132c073877f0e3a29a63a0875894330f04309861503de07b448d83e7008214244e786cd13ce299c37e86fb061a2862533c81f0e5a2244358870513c92866206805c8c27184c3518a190c312996398885c94c702a41484a618686114a52bc19b051d28fe52b882894330f04309844d139e1b344f3844b13821a9c50c81ed1236246447588cb0c6a28fc32d86690dc61b74090830d13c6277c27287050586279407686b10082223c448844707a61cdc39689b110c6207c22984550b8a170c1b383690342068c027874d0e9e1c7439087410fea1c7c1a4800500fe1d6631780328c270f043ac82bf14ba184c35447598eb229762d386188eb3246c1e08a190eb2138c4e786cd13ce1b8c27281ed0c6a184c33489df0dba1c144f286ad111e224439b872d10c6207c2e1836106760cf41f680410a2a114c4d8475994320f040f68759139e1b344f38a5d0c32297e37986dc94bb1a9436e86f705851d6648d84e10eb214240204a2d8aae155402e4a19945a279c1e082af05660b2c0f6891b05ca0b840208a191481294e39687c304d129162d186a89483169c3544a1987a625d448d86a3089618644e08635147e19a409089df14821b6c37f84e50a260fb428c89b1148a27943588a1911220204396881f08a929164ba88eb119629544ee8a4b133e294c3e087c90e6e1ccc43188250b8a06840d18a45000a296e040845494970d9c1a18a4b14b3114c52bc737103929562dd85b50bea0622529c26704d205a404385bb1286277425c81790d860a744ae4a45923223ac38d871f0e3a1c843a0874f009e0da4522826714a31f04527c737149720a423c4a459232232c0b485bb13ba05ec2e1803310c6022439b87c104d128664e0891911d6232c358888f11221cdc396882910c61f0c23c85c504ce0da40b18a1894831c144f286b1111e224439b872d10c61f0c2e2826704d2058c0b486a3123223ac4658447065a26c42dd808901022774514c00502f628a2516c3c1056e07b448d86cd139e0b9402087598a0e113427043c192361d6451686a30d4a0b1c1e08a4113ce1b344e782e505c61384521c507008129061e08759145a1a94164891b061a29021e0c759145a1a9416382c91236290c4f3830d061601741e08a44945b246c51689e7149628fc30d4a4b945a279c3ac830d058a187c524c91b078a291617282e3008128b63668a2d139d290e1728a448eb32924517875901ee044c3714759939e1b344f38a4b13ca169c071891911d6232c09080ed061a04fc09d82c11486186c353825f077a18d433486e312ea277c27283e706560cc428b84910d5e270444787370eb220d443184cb0b8a170c29684770342068c1b3804f133e1d3c390871f000a01dc03d8079128612bc2374a4b94960aec51789cf149e1b3409f8a4713cd292e2d382c11496186a527c9cf01ee1b3408989e70e0a1b7a526c91b079e0f2c4e7805d0d9a0c2c4f34a4b827a246c11e805d081e290a524ca431236044417183c50081291e38286fe948b246c36689cf05c60f1c0204a438b4e187a520c61d147f19c4337805c947b1d3c51dc0330e421d0a51cc2b7145e28ca51bc9df146b18dc2e24a338c462782518c71b000928be2d38a2d879e187a515c005145300cc38d889f0e81289e4478a25915a1f32511c2e30dc528861bd8488943f0d0c4cf437186e228761e4833a9437068450cc1a3142f0014027871f11461d3a50ac74f009d284e197832b0c3128461338a0f82d216ea506c3550b75282e13c835508dd28261ad85b4940f043c07a80510081) (q (ReplayFast.packedGroup 6 0x9345644b4b8e66217a59fc8d50ef622ec59f800b00122ef45ba8bc1117e09ac3e1872d0d861e9414e8b4b11792f0614d86c2977b00340058009168e22fc13587c90e661afc4128bd2968f0a6c3604b3f91aa00340058009179e2cfc45f826b0f862ef43e34b3f91aa2f3c5e086b90d6e1c4c465877b1176027c45c800d00122cfc22b88c5012a03745a3802697830034005881f10462ef639687310f4a21745de85ad11a623342fa8bc111792f3e5e78bd097a712c459d4bd191aa1dec45d800d00121b1425884b9096e129446288c31196231c22b881d0e6e20a44558bd111ae0bec365852511a211e4378836106ce18d446785a30b9d2f4638288d4979f23543bd88bb00160024003829b053a22fc45e826b0f861cb43d287111712234a5bac00d000e12c425c84b7118a230c4658b7516412f362f98b9c96eb207c411872d0e62201c42e8b7507312f2e32d84d69697002c0038b4a979304e40ae4bc791521e925bacbbd16e92aee55d8478978b22544164bc3947e11e25acc8ad10512d1e2fa8b55119a230c5c88b71168d2cfe5aa85e716b22cfa5a5cb4b03712f06005800717112efe10a8284971309340de4b3f8be62e2459f4bbd8bda2e725c4cb8911991dee054877a960f002c00486cf0d9a23044648b0705c21ac4448872d103e2c8455e88c48fbf228c3ef4bbb85ce1b725dcc3670b852c962cf86a88ef7231c04f8b250ef62352370c4fd0dc12ede1708abd8a061b8a3bdc6b1001a0024003889111321cb4399881f0ef6115c0638abd11892ed6005800916052ece0c285f11763167c2db4baf8a161b92420c89f10812eb6006800717312eae14583248eaf211c395c04f0e561d5a592c0a916492ea619286890af52e9e214857a974b218c456880497470b2c36e4b9f8d4a186a592c09f118e2e7c465849d164a235c36688c916e711245b94ba182ae031a5cfc00d0012001c0ab80c70eea1ddc396872f103e213422b88c50886125c51c848d0a3215dc272832908d52e765c888cc96ff2dfc22c4b9b903e22a44254b5b89ca1b6a5a3c8070f4a0034005800716b606e41cc88bd08522d1a5ccc42907312e5e17086e297132e245c847ad8e6a1eb23d3c8950f4d2e5657d8a98972714a43784b91801a002c2d64b8f8c7e170a5c6c3670b8d2e2e31f85c497132dc43d24b878ab22e1633986fa97070dec2e74b0b8dfa2c2c37f4b81847201725bfc8210afa2df6397884c96f7178435f4b7996ee1fa259fc00b000e17fc59f4b7791521f0a5adc00d000e2d6c1cc8b758852234a5b9c53d09152dc6454885896df28943d14b6d90a61dea5b5c6850af92da654e884896cf2d743574b658bf21afa5b1c35708d52d863e688ad0fcd2d7e39788928eff227c3bf4b5d912622543f54b5b8bc217ec5acc8cf033622f25abc68706492d562ff8aec96a7051418a4b5189ca2d3e16586de969b097c161478191461e025a5c00b000e066c0de88cf049a17844694b49864a1a2c2bd4b478bf6234a5a2c3cf09c12d0e17082c2968309fc2dd4b3f837222f259ec7150db52cee22b88c496731f1c0dc8b378e621ea259ac50b16671c2436d4b318a9e0f342714b2f86a211aa596c6610df92cae28986da9653125c3624b27892e1b0a592c49d0a8e2c8e225848a964300340048456963f110c2464b1d944a1f0258dcaa903712c662a98490962f0b8436e4b15851e2c4e55387cc962306142db4b0f8c6a1742586ca7b04cd1f2e39a87ca9617156c333805c96132c1440f4b07960622fa582c72d11221ac2581c6b3112222a43e1826a96031ccc4124aff8e5a21642d64afd8e261b0a57dc45715f3217457bc88710452bd6135882515e7214c3e44af1900e2bbe454881e95db0a643624aeb84d616b4573ca650f8d2af65738abc95d30d6c2de4ae78886124c24585470a7a235c36688c895cb1c2436e4ae3911e2b8645688aa95bf2b644664add8d6a170c56dca9d111d2b66006800b15af16b453eca7d0d652b563468893112a220a569c55109212b461b285c2959f202c4438896959b2a9c45547d98e6e1f62565c00b001209aa564c1bd15532aa43d44ac786b60eea562c5db0d7d2036399880c958712b435f4ac18a161b6a55fc36908f210042e14abd82ae232a55dc82d112a22c255cc37b0ba52ade3a88801911a200255ac36707292ace296836908f12ac62ce8a08955f0d842e14aad888612542464aab90162aa639888970d652a9e39b888f0d6529ee3598a7b0f852a9638b86be95470dec2f384a10ba61a8c2464aa1833609ac2e38a9f8f822a76456886295370fb40204a99868616b2544c70d096e1b0a533c3e70db528e622184970915185e209823d00b9135e38586fa8783185c3718a8915320f0415a8a668783185c36d83c113c2299c36889cf1532135c36589e70e0e278c3548a390b42277254cc3c113c21b444e7844d0782278448d86d1139e185c27086e305ca0b8c1e18040952f09340cd8179152b17140db8863152722b43d14a91889a136a546c6a7056a1372544ca8912360b945468040951f113426e4a8d8782278436889cf089a0f044f086d1139e185c545c3c309b52a261718a678dc6185e1e089e10d96279c36889cf1236141c284804105c6299c5428a890dfe185c3814a89945a1344543c1e905892a16186830b00b9185e1e089e10da2) (ReplayFast.packedGroup 6 0xb841874c1180de01b432d869c972b249c3408623190d217636589268d03249c3408c2b124e2174311892b0bf2242c54c8c11121d217642b873710ba17e45e3890a90bb217439888230d6e1b6c2728b95123612cc254890b14c2243a5cac6b70db6139449588590e5a212c5ca890f095a140c4858917191710a4627c51b0ae52e56272885d0e62208c35e8b95124e16a401b84530686242c2ff8c091206313c0c58284988f32043828c47124d322631a85c2990b2d643e04c81988a249a340c6230d0224aa63fc2b501e9315e054847c98233044340c92700de01b402a8053190a1adc2f08680982312a448d8c57124e01bc036870b0d82178449183670d3a18d46398c110a0621a448b87310a3620bc23c4bc78e16218c5e34c6f8c6a1bea5cacc2b00f231bc47d8c7f121e320425c8b94990f24ac642c711188d2e564858343172929f653e8a98990332044974c83915a1f02640c927185631bc47d8c7f00f2243c35688910e5a207c22a84e50c4624ac6398c4498ff01e4258809508ca24bc48186ad11221cb43e1826d18fb0b2c3714c7b85321b025e3c06f00da2f1c34e85e10c6a31e65dc892298ef055c5d34c6f98de02ec01a86e308ca026a63ac7070db931be05d8c6e98e71c1c36d47f194f609b239ac7350fe131be49380350da6241c1708098989b0b2c03c827b04da240a615c92702d230ac3968865160a24bc6398c6f11fe05e44818c4d04be0b841404c73960a315c4974c71815223ea5ccc343173131be036806903a607740c885fb0bd224ac51a8922960b2c146154c6d8c6a1712635c28f03620c82634c0a918cf0bbc1484c518b56114a06ac0d518a20a1a632c4e50dc5318e272833d08e131860cd85c6944f1acc513829098bf0d0c22b4c5d8bc21c443604c5b84ee1b8a62cc7cd115a1dca62bc9270d761af46234c558bc2302a629c7110db531461708c4c989f097c626c6d3120d312e38286da9893140c36d4c4798263032622c6cb1265310e0a8808301811e8600287a11883228c38f4c3f82ae0c9a61ec155147b28f40274c3b815211fa61cc20503fe0c9a61bc0a9052530ae4938c2b181930d65d28390985730ac49386cb186130ce0a782f9064930c638389329857249c2d58c2b0db530be2e28aa7954e218a615c81f1856140c3688916985b020c1344c2b89ca114c4874c29810e115a613c1570af53096166832298470b341334c218e0e1a7260fc06f00d216b454c8623067a242c49585fd076930766068926983717ac2e74c198cc21a7260bc74100651a06340869c982b05e454c4c1380de01b43504c118c4624ac607c6610b86248a606c6231255302e037806d0cc21a6a604c4b911f6301e043845494631c745184c0586ce11e2601c6ad010e300644c8bff960211525fec08704d12fee1da890a966311245984bf9866e1aa2408c89f10212fde22284dc97eb0e045f9c5cf0ba6198c0d44bf197e2267c24e899a97e3128425989c0979f198c34f4bc980d601bc489891b093a16625e3c06f0d412cee2ce85b8960f00640634adf939a125c4de4ac989c6136c28480f4948714245214ab586f2173a3d4cbc70f85036e59f8ac901b622f458388c31676231c00580070d66225c39887a9037a0934469800d10160e6420c8ab5119e090456f869c96772cfc58388c30ef622ec04f800d0012001c35a8891112e1cb4398881f10160e541b08b3b163f126458f4bbd8bc61742583cb3f01b622f400580070d66224444b872d0e6221643d481b9037a066c12688cf11a6178c5de8adf8cc22c1c46b4aab83362c6a06dcb3f15be1dec45d8bc9118e2fc44618b3f17ca036c46284ab11962f94462800d00161ac45558891112e233c396873110b2202c5d688d30bca2f3c2ce818506aa16e206dcb3f0ef622ec14b809f11722f944628095088e036c236846f029204641f680410d660604449828505121cbc12f82cb0fd62304177832297931dec45d8bc909322fca5e4cb3f15be2fcc3bd88bb052e2f2404f8095088e036c236858309152f265fa8b3f001a00245e48be911892f265fb877b1176027c45c8095088e036c2368bc909152fde59f877b11760a5c56f4bf197e22fd645f8bb5167d2fc63bd88bb17e212bc5f9c8c517ca2cfa5f8cb3f0ef622ec04f8021052e037404a8bef97ca23125f6c72d109615da5f4cb0908ad2bde4058af708ad2f8e5af86ac97bb221c4054aab95562ad2564cb3f15922b7e5da88be95932cfc3bd88bb001a002456486b11122225c3968731103e202c22b88c5095612bc46588c3160e2eb45f488d695932cfc3bd88bb013e22e400680090d62224444988970e5a1cbc398881f109a202c22b88c5012a2f744638b0711ae2b2406e80db02922f8c56f88c3004e2ad422388cf08da13941f6858f0232232c0208bad0afa234c20c866104ae2fae2f2869a95bf2cfc1ad8ade95932b245f4c70711a52f9e12f8a4497bb00340048b3f0d622244396881f08ae2f744624ac9967e1dec45d8297159222f25f2cb0916412f8e0a4846f08e61114272858f1192232c5f0c51b0aed2f7e1b085d697bb1dec45d8095013e2f6e221848d17b30ca42374bc982322f225ebc2ef17ab06441474ab5801a001c55a4bd38d5e1ccc44c4bd1842a01025dec00d00162ef45e7c5ad11992ef62ce8b7586ea173a564c00b000e))) (q (q (ReplayFast.packedGroup 6 0x68c5374cd989ca14642a3891b061224ac06a8b05125e1abc449872f109a3244485806f00d20dcc66bc34d07652c1622180350e0a125c3618b0511fe0a7414c8cd3091a0ca466ac09908dd334e02880b2960b1c1424b86bf1256151c48d8519160a248c669891f0be6242c214824d199e2214398884f0ae5334e49187051256334c4818a9382f209340cd81b715263322669c70512562f0447d81570336093466986fd0c6a171443187370fce2e8c1934cd38e0a333664386dc960b1c1424b86bf1256151c48d8443196a176c5824cbd80f232f2582c90b0852247c382824d199a220439687c3123e06bc3618b0511f62f04481817919a32e8c1334ccd8e0a1a34311863519992c1605d829f160a1b72667c7050d1a18d431b8ccd991e249a664c7cd10c60a3c2e282ed178718d437e43098a8e035448d851909ca01bc0368707182231d4350869d0c6a1984491892708862f0c49784970bda17ec361891f061223fa5e1c8d91172017c356888f11261cdc3978863109a17142e185730aee0fd40aa814f0336068c47f804f0bfa17c43a6890b123e1c742118bc2998b0a8404a82a4989b055c47d4309960a240c0bc83090f82215c2d68c4d197b0cf42374b0584de09ec354832f08dd0c2639b88631939035601c803501aa0c242a385510a2d0c2606a890f0a3200e401a8933160a246c28b84cf061224ac6408cc500da01bc34e8635197a13946648ccb8e6e22ac6604cc99092215c44786ad125e17e42fd85ed121623fc48f83430aee16b40ab817911f6240c663c4a51781331665e868f14b932f6037806d197a18d43508711125e330e5668cc185f61bc265fc7110bc21a8265ec06f00da1a6a65dc06f00da1c442f0869e997317b43504309807200d45828517099e0354224891b09ca24cc341890f0a32015402986cb124e0c244978cb912163244425872d103e114c19e8343123e167c2da86190bb619fa65cc933121e32d4491863f196a248c250806f00d20dcc1d983b9067a328c65bc453153a2072184c6b116fa242c365892708ea236402f888f1122224c39b872d0e5e218c455881f109a114c2b9833d084232dc491863f0de217142e1822306120dac55bcab7009d32de2d1837b06752df66488b7d0d5932d6037806906f6179c25083b8996712843624ca7810e09aa651c5ff11fe32760cd85c4992310a42b94b059266035429e8a7f8d9a245a535c28f143322c43e8c8950fa11c8644a88668e3f05e41338ae71531159e2d1861881ab015402880d50acd15fe002871f0e421d3c53540d580a201542bf855f099e243c4898ca71922146406a8a19125e1a9428c84e50d62223c44887370e5a20a440f8a7f08f12866487891b09ca1c1458287050d821a9448984e51432247c3408c9d0cd2248c525890b07420eac19d4c9d8d4a014c01b86fd0c420ae40f84a198d4a244c02a85db0be617b44918385121624ac1b3842908f220a439b880514320e42582c6a5121e244c02986bd160a12e45a3829d1216307c0d48c9d0b6e247a64eca4b0686248c22985d3103a324e1b08a4e983f00dc0c44b05921e244c47d84bd160a240c12f890717db315c3998c68960b324c60447339062214c3ea40d5992215fc653851909ca1aa406a892f0b4a246c2d0873290b32fb440f47339246243c489891f1496242c25c885911f61af42ff85f902ae23fc495824d0aee212c428872d0e66207c3f78455064e0b2c64e485980de01a419a832f0769035648789130d5612fc35886ab00d601a401b888f11221cdc3968829103e216423e847908aa027c1b0807901ae169c49385a1123e2c1460f818b01aa0a825e1c7410c5600ca2bfc90f12261464272806b00d215fc6518bc3125e1ac444788910e6e1cb4414881f08aa01e406c8cab98ae23ea653c90f178624bc651851909ca246c035806917fe23ec06c8079180330043584bff82ae1ac42bb8b7d96fa224a5e1c05500a22f0c2c087050ac92f0e5e186c28acf159427e85669787328c489890f0a3213940358069194e16046558903196623ec06c829d00f223fc35f890f12262f0c48f817904d62ffc3e44bc38be6176c485892306ce2f0c22a4cb3995632544814cb186c201bc0348367121617cc1d9891f067a32be0bc85ac99570a6c14c88fb11fe02a423e8829105e1cdc39887a3103a21a435f8cab121600646578a61123d32be2ed85ed124624ac0cd8cad849a06ea655c06f00d2179c491819b08a6171c19e83610765329e65189130a32139402a8051123615943828ca712060a6c47d8ca98152055c23e88290e6e21242bb4ca7921e01ac0348c9511f6036403c8455104a1ccc3e48ba304d13296650892e9947014405c4ca197a611f2648c05500a200e401a84cd0ace145c3848c910db9327e5ac888e993b01e40438283120532462668039006a145c2bf89170d4e1a8c48789130a32139464888fb17f2315c4148737103a32746038902993b014c01b82e103e2187c64cc6d1124d325e311891e9923243c035806900a2324464b8c9897a72f4c4184c91922601ac0348051193201ac034807908aa09ec40e80df0e6e027c6484c9b80d601a40288c998172036264bc035013932560438455192720740548737192320a423e4c85990a09a2647c053006e1bf436e8c8d055e07c2646c61d0672186a643c05300a2) (ReplayFast.packedGroup 6 0x24cc221848906c21ab444b888710d2170c31a87369a8705e41354d3d8e0e198437d4cc994e620ba64cc06f00d20d341dd4c87922e321c366893318223262643c7071a79320e19a8a7f84c21aa222dc45b123e02dc06a8d4314fe24cc37f86bf0df6353433085fb124623fc36e82cb190e240c0bc819b04ce320c6644d4d80a6015437d8d4d0cf6169c5fc4d4d9256247c6a5c66919b9352669a87ec9a8f01bc0368ce69a8b0c8c1908157049a23ec14e88fe9a87245c3828ca49a83027c06c88fa9a7f0bec148480b912e0064443880b072934ee31f892a88b7245c69d845b12561c1c6524d2f867a348a22dcd2f125e116c05b891701aa01bc0358035007234f4526891b0a2e1cde39b87029a7b329448b4d3b88b6245c06a8d3a958f01bc0348ac69a771bec6524d3987660d8423c4d2f88b6245c6978c989a6f1a3469ac887110934ce1b38d3188520e42697c053006e167c30d861906560cdc0f88a551a33097c354445b816e0354029803500aa00e468c8a0b08b624bc6988bf90cfe176c2da86bf0e2634ba5fcc037006a1c1436e86ff190e0bac15782ad17f2187a698c05300aa19f433d87051589116e68c845b1417014c02a859f0b3a19ea22dc917194a02dc01c803500d601bc06a8a4d0a2e282c491891709ca34c42da85dd0b96242c5e4845a9a6302dc01c803500d601bc06a8a4d1a5f0d5428b445b80d601bc526891b1226146c22d4a0b9a3202dc06a806f00d6014c01a8055007216fc33f8a0b0a2e29363848598941734642df892b016e245c06a84e50a16246c505890b149a0ca422e8489122634b628d8d2b86ce34a66488d2799d211e2526c90b12561aac2da85bb0c1205a40c289030d5a2df4448851b1152244c3e18443149a11ba505c06f00d200dc1ad85b50b760ecc2fb81890666282c3544d19922e346432d8ca4997317bc5044cab80de01b43888cb89793110c24440b7922e035405b85690b1632ac4898bc9125e162c27280d5194a1bfc24f88fb0926243c6668c0312052bce4128af304d134961a18d239612114a63cc6fb0c6a31e4690c6610cd2307268fc0a918ae0bec688c733052132ae48b8ca5016e162c655892f0952035437f82ed096e23ec48784e51a22241c68f8b171205347e054808708aa34761488d15944a2072688c0d50dfe014c02882a7061d32ae05b858b01aa13946558d11121e245c29789330a6214b43588891112e223c4548887115a207c43487cd1052115468a89230df619a468c4d1b962e241a68ccc99122d345e2ef85b49a2b345417687010c6a345c23b828b0b91345e46c805f117211fc1b3890b096a23ec03e8a1b0525345614888d900be22e423b8a790b8d344e1488a79051d1d463a8804e9a23142c05b4d0f86ce11fa684c367187532ae48b8cab194933b62ce85d90b6932ae05b858b01aa13943588891112e223c4548887115a207c442882908f2142c4878453067a32ac25a890b06860d9c1c4891f1246167437d86351a1224ac34685b50bbe33b2655c88f115a20a46554ced849a23fa05bc91701aa00d401c84e51236145c05b8499095e12c4489890b125e146c366893308b71acc4498895109a324449587071a121bea05bc91b016e139422d892f092e244c28d8cec9a1b213444a882d18ad342e2ed8681123d33b624b8ced1225342631a86611246341e1b38d0588f220bc44388690b85116e47d891b09ca116c49586b51126340444a8913109a12544858d038852303e0ab857c88b71b3449988fb08b6246c06a87070d6a225c44388691a02244c24886fb06c218d46074d01911e22b44148cf58a36315a05bc0b7194b1b344994a1994320a4205bc0b7120e329424c8cd2994b244c28d809f08fa20c442987d518cd02de06a80b719371cb437f40b7813e014464d8913016e146c2588ca499370bb404f8497144e24ba428c85310a11cde17680d50d62223c39b87cd1052326c67a891319ff33ec2454cfd80a202540594cf589ca01bc03580690a362ffc23e847916fa23ec04f836119b2242a64dc4e508be110c64d891311f6146c5ff4c9788862882626c5a1123d1cbe1d9890a8e5b1c1438386d901aa014401a87030e5a0b0c07b84d319ea1aa2396c709125e097c48186a70d4a0354381863512561b64272805500a6014401c8037006a246c64b851701ee0b140f986150cd206b4356888f1122224c39b872d0e5e218c3e1884d19fa0d5419d85bb0b6a05a40c4826b0bee01e4485838508de10a424c8c4d0af933f6491806d00d200dc0c785c50b86066c1b088ff0676075c1a68600992f1a9c352892b01aa015402980370a06243c67c89270cf607cc16284d5192e1ac4448872d103e13945368cf699f7027c1484cf98d4e0f3c27182bf145d33de2da85cb067533d602a80530b4a169c33d4cf380d601a414d84b119bd33c6352861899df0d9c23c8731905e1cc443485c699db12c425488fb1952246a675cc710521336666c80d899d32d64424430983360a4a06ac30901aa015402885030a16157a673c6350d39336e02880c901650c261848cda99cb22ac671c8ad10fd338633f861899bf02540704cdd8c46249a66dc0d500aa0144281850b0ac5336623483b2960b249c537c6370b850c262a3891b061224ac27280d5160a24bc28c86af11261cbc4268c911216125466c471d8e3a)) (q (ReplayFast.packedGroup 6 0x1d3c46c805f117218bc38ec0330e3a1d023a7c8d900be22e403f8a1a8e371ab44498895109a236402f8643009e1d3c451874316d6017c45c81550eb1116e05b84fd12361cdc1b480d511b2017c45c84e508ee01c42bb814f14361714147863505da0bbc22d870083c324bc48f86ad112622544268897110e21a444888a90f260da405d88d900be22e4292847d0ae615dc038814f02aa0784495863f14f217120f0c38711b2017c45c86830bfa10b447f8815102e227c451871b0e9a1d0c3b18005009e00cc045819502e607840b3482188a62be42d64681921e236402f88b90d5a348c44b888f067a221c456872f0b7321a44148abf0b72171a1cdc68112560e6c4918a0b10421cdc05b850309fa246c06a805300aa13944128903169624cc33f85250c7e341439786cb1426249a5a5c705199a1bfa412c91f121e01ac0348051006a209449987050dfe358c5a5872f0b86219443488a9110e207c417845508fe01e40438d4096970cac197844d09c61aa415d80f4904b01bc03485250c7e292c4858d0506c21cbc1dc833d0bfe114c47f8825169632c25fcccc908f1282e41086810e6e02dc27e891b0736248c037806909ca354c4858367141624cc60685251a4d282e340839b01aa014c02a8a590cf6282c5fc4b9594ea0a3a433c343072220b65788452904320b438280b701aa1bfc176839b12461a0449584e509fa246c281890f104221944318867115222b444a881f0fce2e5448f84530686304a410c681125602dc27e891b105a1c1406a86ff05da0e6c49187371812207c41088a9112a1fa45ca891f18f2304e48584b9182623ea604c681125602dc416870501aa0e6c4918d6309ca1cdc2818c09121d304e5d188aa981301bc03485c308a60d841b3833d1216328c1da4b9591061fac38286dd0596351436085f30bea242c47f8429049a333a455c157064520b627280d50e6e0e6c05b84fd12361a045ca892b00a60154499867f0a4a22ac35b8c09142620b2604c39b12461a04495863f016e13f448d8737178f149466048ab8e6e02dc281890f09ca13f448d8681178e240c60988b111562254456882110923024606890a98271cdc1cd8923016e13f448d8681126614944958c118c7e33025e3c9330d9e346a5cac05300aa249c33d8c4514b31c1437d46818e6e32ac388891f14b230445ca868094b302dc281890f1956247c388873709fa246c1cd892309ca24cc60985250bf2292c4854681924e02dc281890f1956247c39b84e50d0217e4485834314b22f1a6b5c70b0d7d1cbe037806906c20d9c39745b994f211fa13ec27d0b71359e126868c9ac718d431f86fb1265354e2f9834f07750e6e05b844d07352fee6b38906905b01bc03488b111562254456882d109211e4648836117f50e6e05b839b0b46035435483cf09c633e46a74d3b869e242a685c4fd016d334e44a882108a5320644a8820988f19a437d4c0d925624cc2928c908737249c1cd85db0bc2303448f439b8736249c340cc810d7d0e6e340839b0b3a311c48f46818736167448f86810e6d216e44a885a87371cdc685839b0e22304a1cdc927073632063828c4487371cdc05b8d0b183a247c3608c8105360e6c2dc827119371134354439b91f61cdc0548475016e13f428184bd121e014c02a84e5067a0e6c22985cf103a19f44568d531ac5320639b8d0b183a247c48186dd016e140c48784e5059616d42db833d02d2114c41288530f92099a39bc91301aa1cdc49780b7190234ec2248491094a334a640c335016e244c22480d50d520cc42718d4f05760afc64d8a2f1901359e36789329a771cdc49780b71226112406a805300a2122469d87050dfe0c3c6b386a9057635a26b3c0b712260354224833509111dde44a87769a7724cc06a80b712261cdc4978449091234ec3888d669ad30cc42714d679266014c02a8d57070219fc6ad885c9a77035405b891308921cdc497848b09120bec361838106c2027c028892301660a7447f819b05221f4c44388690b92351c69d4809912a202264bc495192d32261b08c889acb1a3c30c4d5f8c923272582c6cf120d1cde4898b05126602dc22480d51abe1cdc2484d638f9a0a423ebc7f30fad357e582838112460d844998d5f0c6a2b726b0c59f0b69357e05b86cb124e35762d38d5b879e1862582cb05125602dc22480d50e0e34f437f86fb12460bb431a86ad112e223c44388ad10d21f342e1836119f612426acc09f092131360388290960b2c1462685a71609355e3658d558b4e249a6a9c2ed193635461778906960b2c1406a80b70892124404f86ad111e22b43e68d5105220bb464d82fb1265326e06a8c9a9aa31124248809f18ce241a582c3811609353e028803501e92c161b080b708920354028803512461ab444b888710d21aa419884e301ea33e45824c4d99ba3132567cacf072135361c08d018166124266cc4490d5132266448618994b18d430d4c8786861162526c70305da0a4239bc6ad111e22b43e6872d813e34fa22dc72d120d02de06a806f00d600d401c8917016e116c28b8a4d1949116e05b891700de01ac03484e50a16246c22d892f190e24ac39b89130a362df43568d011216223c47d88ad105211e423e8361013e336239bc0d5016e110c24487370702248a39bc0d5016e245c285891b08b624bc643892b0d9a) (ReplayFast.packedGroup 6 0x2e26a6c5a50b9d009e034802697eb02a44a048ad88de047423548a98416186a453c5d10bae0e8430548a58c3621c42dd48a3850a0a0c10a818a914312b444fc5e70d8922760bc8266912b0bbc190488d879e0cea443c4ad10f317cc3624871841a0622429c2ef033621161478b61064120ee0cd81bb18ae007241bc5a517e920d62258d4c90630e6c62947e5845636b200ec0610039006e030801a803f018400f401d801e007200dc00f0035007e007801e80671f9401940058fca00123cec7e50f391cfe3f2873e8ed31f943b447858fca1e12027c845009d1c9e42287268f1f21143c7474790f21d1a394c8790e511c9643c8724903321e440c47bd90f21ef2391c88d0e451e6644687988edf22343b74765911a1d9239ec88d0e791e1e45187869027228c43847f3914620ea3edc8a310251ec645187b08ec7228c3b1475f913e1d7a3d7c89f0f5d1e7e44f879e8ed7227c3b54753912a1d4a0b3c8a902cd01de45480768f6f22a441b479591521f6a3aac8ad0ea91e4e45688348eb71fcc3ad474b8fe61d2a3bec7f30ef90436429810c8f23214c4184229910e08a236bc8a50dad1e1e45086d68ebf227436b475d914e1b5a114c7b70451059e3c981668eb71e540b347558f22059a086c787021901de3ad80768ea71d7403b474b8ebe01da027c755009d1d1e3a9804e80671d2c01947458e8a00ca394c7470065001639480048e4f1c9c00247258e4a0012391c723000933de2d28cf694f3004453c4a1b8026286a647c705191d36de31b8bb88d8f0a743634d79853a35e25a1c25f168502be00880ae849f0194127415980c60562046c0090119023e004808e82fb002c0be417f801605fa0d2c01303490dae00a836a86df00541b7436d802a0db21a4c00d06910d1e00683468857019c215401d800e007200dc007003510b6033842c803f001c00f408b8012022a659c5f3196536d6106818e9b5b01b46d6443f80de10fa220c06f088110e60378438887b01bc21e443b80de10ea12cc06d04b10976036825c82b701ac0ad415f80d6057a0b0c06b02c1096e036825a82bb01ac0ae4db38bea1b126d8c49d0d8536be0c081f29b5b082c12d4dab8706175a6d4c69908121a826d3c3cd0b4619ac30c4da5889212226d1c1911b430d842e94d9f84ce1f1644a87c49b3b060c2db4d9b827e0b0a6ccc1ed05811d063a0804e9b2f151c37f4d958b820a3a1a5c34b0731364e1138225051d36466a085bc8e9300cc42287489b1f16d419e8390910b2214443884e9b1b02a414987330901362e19886189b13027c1494c41988200125cfcb9f05811fe644687f89b0f087c10e828e9b0b07bc1604d8382d216f23fbc8a30fed36062ff86c08d8f17fc25c86c69aff043c04e4d7d8042035a6bdc63506c2173a6bcc0210972037a6bbc0a9127935d625c86c49ae706842e24d7186b216f26b7c5ff09421b1a6b6c3730919358e12f82c09aa70cf42d64d458892122a6a0c16904cd346e1a785b49a230dcc2444ce38aa21c0a667c623136d33362fa86c090c7338c4314cc98bfe32ca658c5ff0d89328e1e5833a99070d642da4c79809e1d0439c4c458b46186a3fec89f0ff90c4e6888c3a86230c4c02b83109827145428980409813143c28880408393072c0e483ba9697148c2bd83f508f12c2e01e803f05d52bc63578a8595b6171a3acc2ef051d1d3e2fd8c7a8e872d2c3a7870b16161d0c11786670e161d3c37d85471696224c3ac869c87130e242b947438e9e2d2c02e844b0e8529de4bd86d312d521de0cd8a768e871c2c2ad86fb0c6a050451c8bcb0e9e2d2c54282ed10ee3024449874309161244252836106520cd43548c7504ea09bc40f86c10bf6304c36d84e515e230344ad86d112c52bc64da89a3128e25841a1801908a62bc41ca4c1393d2257c606c19b172a170a43bcb4b0e9e1c2c2a884490dfe1bec333887698132d2c3a7870b0cc234f45bd85e10dfa156c2418b810ba92dae3338b6586161bf25a5c5591505282e12a86670d3d224e2508b6490ef0174434c13d0282138c414c331092120960bc83431041207e2f685bc8f9b08bc34c47c38886125c236475988720fac36d474f88ea1cdc639474d828212423a1cc8309211d0644f874c8e372764256899c88b7227c43b41e1923e07841cd892f016e13f439b8503121e11d4037806909ca1ab4691845b111e0cf41a188fb097e22b448583b310520d8461d445b92461cdc05b8503121e0e6c27e891b125e13943568d231122224c447833d068a0d0c4548895115a207c3e1884d1052115438d852508b624ca38dc90b0176248c46c806f00d2017c45c847908fa15cc2bb836100e20fd408083b506da17ac3ff88ff11461d0c3b1803301161a060ba85b985ae099a22dc0b701aa34f44958cdd0b4619a46ad41e18e6e0e6c49788d900be22e40f086ad112e223c44388ad0b7107861cd892f17a61cdc1b080b70a060e6c23a84fd09ca24bc48d8681097612fc48f890f00de01b403486ad1a46224444b833d068a22a444383b5103e21a422a81e11266116c38385fd11fe1a7431a8c9c88b7139439b839b016e13f448d850308ea243c4978681097e12ec1b0891f1a460d14034806f067a0ed435688911152207c22a81e11266223c45687cd112622544268897110e21a41b4892b08b611f4293871b0b8a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ebe38a8bae9f031c547b24f7f810e3b520fec16503fa07927bec0810e453b3e0048007167e2b2c76788ba9ef71df441940758efe01d27bcc24706413dde22284f908d93dd631189c68eaf1d5c29b4f738e422ee23c7c17f02b21e3c3cd4f718a92151402e4f6f82f206e27b6c06700ca1a327b5ce9b02f224727b4c33f07213d8e7b1806b00de03542cd4f678a16110c2364f6589fa1b6a7b1c06b00de16627b0c015002211fa7afc4fd0a7a165a7aec03310353d6e31189ee9c1f16747074f59913a2742510c49b144131ae6358ec49eaf17843624e839d0628527aac15706493d4e0ca85c49e1b168c2ee8f0d0c353d46195846a9e9318bc51d4ea789ba3bc42384ea189ca31f2558c5dd156131ae36789691d4e31ac3888a03059a09347a889690e22280c12682cd1e9225a4166826702d21b4c4ff859f1d41225612688949ea327c47a7cf4911393d36316862f1e971cf43a24f4996ee1fa444a4f478e6a21527a2cf2307213d0e2b981290af93d0607184e29e7f167c2dd85b70d1e284a635c6cf12d2281416686b111222ddc61182ef18d53cf60aa81090aed3cee31189fe9e73110c24a846a9e6f01c40574f35893211b2799c4450a0611b2798c4450a063b32181c30314293bd677a81589e5f12e443c4f2d80ca2252795c443088a3772794c35b08dd3c9e648899c9e4b019c6e94f2396b22012790c4a50d893c7e04f847c913f12e444f4f1d8942288278dc2cd1c293c66202843c9e2f0b2c1344f15895a3b3277bcef709b53c4e3b2808c9e2316ec787c8710c3d3c3643885b69e1713cc784c08908a93c1e21385729e0b04941484f0390e618ca780c62313f93bfe16688aa9dfb10a464881050af52f7e0c88bde9df700641ca4ef99de2138277bc13f09c13bd63a3878c9de715ec1ec85769de3043c04c4eef80320dbc1cb4e01802a003c70088e29ddb01e4775cc7d04d13ba672f8a149dcf1cd41924ee586c20e5a616c3051d450b5616a8c2c9dc7122c2488373098506d60da85c89dc3006c1cb4edf83362c5276ec90300b93b6e72285c49db326ac6488a028257110c2374075825601d40744ed78262148c50a4ed594f609a2701ce0301193b4e038847c9da310742bd477b8012001c3bd80c29d9f1f245b680c29d9b0d6c2354ecb82d628aa764c35508d53b1e1ff84789d8b1b3c4c04ec392fa18fc4bc4ec192f618e44be4ebf810a031a75ec157126d3aee3a08a151cbe30042298345182e01fc6204eb986f6124275bc52508f93ad636789e69d6704bc1484eb19cbe301a583c7c916da2c043e38bdd010e00641a18a61160e15c41cc4eaf815628c2756c7a5036d3a9e6f986cf0da63a9c4ff4eab8e7a0654754c01d03713a9e49986dd0db6290c1078a2e9d4b13946974ea3859a3a22750c5b70bda176c5018df713f13a3625c8e8c9d3f2bcc22a4e9d89460dec2464e9b80c201940de4221844208940db4e998e82285460b8e5f068a116274bc751142a397c3918e9581023002635c88f1136289439a8c6a9bdf0a446c98def015d3a4e04084569d2312846ff4e8f810e321a746c5f30d7d3a2e25c8dfe9d13021c4558e8796f209a2742c2cd1d07053c1914e8182fe18b41274e7f85aa39f604482689cf700640dd4e7990f61a0c3294e7790e2186a73ac59f0b7539ce00c83989ce316742ec85b69cdf27bc736c623140139ae0bc8b0c9cd331244de4e67811a1d943a84de789da379a732c6590b9d398e2ed85b49cc30cf45074e5f89e613c451d477997ba1de258ecb1d11392bd60438af5180d39762148d669c7b13c471e4e5b89ce298272cc631006621d272bc62312c9395631189d69ca7125c35f4e51924223bc51e4e4f8326059a726c1791979392e0ab80c49c93188c5014e4789ca15ca65ecb7116ee16b465e826a9c8b06640ca8a169c8712642354e4182d2308a71fc4e91c7b108c2b94e3b8286158a6c7cbdd1b1d38e619e85b49c6f1abc4fb42d385a605d41334e358ffa1fd2717ce2f1c67304c36d4e3193f610a44d24e2f8b3e1b7410a8a0c9c5b2e6c2294e279c4e1ac2715ca4f111d38a642885729c4f324c4474e258db61b745338e1e9c470d2404587690ff52cee19e8169167538862cf86db0dba16d41f68e1f823e145a70ec08709ce115270dc1690b6d386620e8a3c9c2f2d6c6484e15849a0c82709c305052138462ce85db0b9d383e2ee85b49c1b111c1aa833a9c17189c51d4e0994f62272703c08d0e4a1d9a702c5e10d81380e3b287449c0310a41cb4dff8bce1afa6fec06700c615ea668cb7719a137ee4ee89c30a36274248bc91700b937e61668df7849a214a002c349000a1fea6fac6b113b137ce3678df18daa276a6f7c76f0ea137b6533833b07da1b6a6f5c005100537a62788de7868a114a6f2c9730a3625c26f1c7db077d2276166889c9bc31b3c6efc6cd131137766ee8ddf139e14bc4e04ddf8a3e14944df4ddd93ce273428d89da9bb707ac30e4dd9865212326ebc5590ab60172203c40708220ee26eac3350919374e21384211479374605484809b9f04fc07b4dcd803206f26e5c40d0c313726208840d0675371e203843e9b8b10a400c83969b8725a463089f89b83157420a856300ae050c33f85cb091936fe20a867f0ac3015c2b2455d8ac201642ae4dbd888e29026ddc47d1b731ccc1494dad8286) (ReplayFast.packedGroup 6 0x1b3448b803700721b8c5fb8a0705c23bc2877c05300a2015448784790e5e0cf41958453065a139c26d8916a1db11b4029805100aa11143668916a1d7025423650e7a1ce1ab2874c3351b15439e4478ae10b5201bc03581e10e2a16544958519182143963578af1112e0d9c539890b171617f44954d6385c2358a754c88f144a0a4c05580a9051e04b444b8a73166e17141b38d931f621d040b687391d51438e4cb8d5f1321438608e809a85bf0b7416f8040a1bf1cac43e50dd8ce21c0a86dc5e915d9436654e85c2a1af0a6414d8022a1ab110c24b846aa1a7097c7d950d18db63024867c2e30db943360d385d0a197050c05950c981124304863cb9b08a9431647d805ca187109c2789096a18305542798576a17f046c04c50bd8c6e25ea85dc95112f225f46fb896aa173295c4e250b783ae1af40e950b5849628f2821c05300a2015422284790a36245a7d5c68718571b8c16583268f631ad444c8b6d11222ddc57781af070e42cc47d84a30f62244a605c5a904c601b403480371856302c4918af10322063c0eb4c0b981624ac357888f144a2d6466e85a30cd22e0c2e8891303220a3c1768fab0e0530ae1b08c2b1246302c4958cdd0b4619a42e74c2b80d201bc1b083b5067a01b43568891112e2dc453985ad02d230ac0eb81910b8a3efe31a8a128f631ac44478a2520622d6444b8a7311222bbc44d88d900be22e42f585fd124624ac55f8cdd0c1a42d468982f705de28543d8878709ce41a46918e9505163efc8218fb0a16b1ac444b8a73111e2d6455f8a252062226c39a889116ee2bbc46c805f1172170c23f8af10c860a2c0d090451d7542ce02f88b91d63021c0ab9081018e3ac439d801e81ab1a9c27080d509c542c608f811305893efe7df8454a15f18dc68350ad895e0262855c4af01b13fce1078ff2a153084c12d50a7822203d2852c1f7042d428e10681f0a143044c07b509f8b4619a42eb509d85060a1c14c818aa137168c2eb50998a6a0bfc37850978a4a15ca514c3451451424e84790912125425623f83fd08f9424e7228a15036e080c51d5091833208842e2508f82ee05b4515508d82e609aa845c0a90181420e2fc9082a11312cc6ff4afb810e2bea843c5a30cda3fa2842c7070df92bee1a18afb1829420e25986bea1030b5c0bd826ca0ff0d9c83ec51b08f141ee2a9848aa0f3029c298847c849309240bb81b6a0ef10dc34e507588320ed2839c52f08f941c60ab80c0a0df080c0de506d96b6321a835c7070dfd41a628d847ca0cf136c832c4150c31418e33785550e054186381868f0dfd417e1908735104d0876111821ca0bb058c133421d843a0c8282dcaef14c141662be83f70859415e2be90558d160c9a829c2cb115541461708286a09f0f84229504d8e222dea38bc71716f5412e42d85aca09310a4346504786160b023d0c7a10349411616b826703ff07fc1905043961a1d6c16b81e6a083069c2ea4ff185ae30e4133474b81021d2a017c02f05b209a419381091fe2093a81fc2d902aa3f6a81ec7050db904ae24c812aa0773d2c00d503987fa170a81bc735184940d611e8314a0671c4c7b2503185f202b41484b4f969e099a765c1751d9539f616c8e7ca05f14cc1b18478a05b052406c4c2585de3092815c7091ec940a609a80b8a04f17a4362502595de301a579c08715e6301a811c6c30d7e17d414f50218e261b6a583c087160d407e0618c59052540761b38d8ca0370a4c5128848a03306a42eb5017814a0a4264fc6b1193e11fa80ac5032027111423850118e521f82807c80106d94036056847ca01728941495009833630ba742c2f31d09401e2728454972719145c950058c8a14cc3784103864a040c19050038e121bea800c2471b261a321ecc3d707b2114a082cfff0646041408084549fff042c7fec10708a93fee251848a9ff331f41904ff798fa0c8a7fac89910a2225c69a868d063615f27f9c2b303e13fc6214857c9fdf02041344fed947604bc50a45b982f616e27f5c225040e28f27f4c1ef0c353f9e0c88fe585f60a3a7f1c45104d53f860a9857c9fbf051409f82c49fbb055c7edcb670645339e0cd828f0fa62cdc5ee8a7303760e642e282410832339a7ecc0e101ba02c40ae4b0782f22c1c1354aeb82f22baa7ebcba31d113f5657984589fa712947e8c29d0d853f3e12681b69f9b09347e5c19b036d32160438c8518ad3f261768a629f8f0b347d44fc581c2037409a815c9f870d0c7168c909e330edc78c83ba90b3055c42c8c069f8319a437e4fbf94b605ec0b98fbd81123eee1a28a2a99e319ac6784fb9827a0c3a7dbcf4706453ed609c815c9f67025414147318e6211fa5d2cba5072d30ee0cd80a906ce006461d882f10662cdc3be87d70376031418d82949f630da450b4faf85ce0ba40204a9b8dba1b6c17382e915352f4636e86db0b6e047c5e84fad8da227fa719c2e31c653eae28c84789f53021c57984569f4f0a44529ca530f9d3e9617789969f470b0c10782c89f430a447c882f90e813e7e2228f7709f23bc45a24f9d87821b544c54f9b8782262a514c173145139962d18e649f33005451d8f929f2f156433987029f2b04ec0594f9387fa04c450a4f918522088c1494f8f80f609a27c6c5f71f1700841db4f898b660fba7c3c3571e713e162f78ae89f07019c03083991211)) (q (ReplayFast.packedGroup 6 0x149401c84790de212ec1b086350c7e306c4914b4991f61abc4478a2515c206bc029805100aa2d2448584a31a020a4436686f1013e245c28c8d449a03355431a863f1246336e2f58b829693165448d86af112e2f744488aef00be22e4214834322451cbe34186e70b523554029803700aa0e6c66d872f169223ec14e84a522162bb42f4867f0c46249c30d86e305c207c25a4c72f0b52336c48782fb0b2a246c46c805f00a6014445c805502ae2d2428c85290a56147c48b8d010fd6213419183250402091c50a8e5f0afa10a46e9890b05b243ca680c4490b2a246c05d8051101242cc214834307220d8468050b38f8a1ddc6408595123606bc48590b321e717fc2508aed12052d262ca891b02ae0bec87988b5116e214439a8b48a1e70bec6aa86f10c6a18fc49185e90702173a397c5951236244c292872f1a3e23ea397c5a919b6243c2ca891b122606bc17d805f117202ec14e872f0972242c214834321e62074402912388a60e6400d862f2243397c39d50f38b2a246c2928d5515c22d643788c0508f218d449183610bd2173a66dc59512364484485842919b6244c87988fb09620a7439750f38a4a0bec0ab910919fb21242bd4cdb873601b40348053006e435422184970f860ca42468cdb19fa1b140c785e921e544861cd82fb0b2a246c0378069006a12b45aa85ff07721b141b0829d11f6448448980990f8544862928a630e66374288cc07904d202544815115844a2852885c06b00d200d404e80e0a16b091c85a4ef5811605640948ed29d8f16d42dd81cb0c11293e1b38847949e201229cc72b108e14e26a7c4011d8d2e2600c8b889a1738e42294b058066211a3c7cd5509ba1aa412f8d4e8b2b4464389892f0e1224cc0358d0b00de442c28c85950f1e244c24f88fb0926243c88a82cb1efe240c1708b048f1f342c88c8713125e1c2438a910b0a3224cc495805300a2015429789170f1e247c66e8ef5121e111488f4ef5a2321c4c49787090e2a442c499892b0d5a226c39a889115de14cc29a8569222a0b2c89080bb05f63bd2890d1190e2624bc02a805300a21c2449991150d9e241c1708edd05963dfc47d511f879e136a88ec24d064d446e19686a8a233342c36d51178bae173c0e1860aa22b342c37151138d5a226c888c73521fd1e3e0358d0b00de442c28c85950f1e243c25584930d62223c51288fb122624cc887c2fb14c51e3e885892b1a1624cc2b486e305960bec3588891111e226c5bb8a250e6a0c84191824b049a04a416585a900a6014402a86cf120e0b847f28edd20ba3dfc5868e7d0f1d3bd646c805f06420c8c08282471de9442e49982fb2215443604388faa21724cc5668d5500a6014402a86cb0de2249c36686351ab6245a884ca2514c5355e7a48a149aab168448f81e11aae24cc6398d551255441e82a857aa20b05342bb510389ce245a880c20306411b7e38486dea1ff1a1c7fc50fd8d5e22445bb8eeaa1f706440eb50f98a0602da87bc3690b8a43d653c847c954f2a9c6db50f3835a074a878c1011ebb3d7421650ef902e10b2876c39b189520c6418892a97f70e6c36d86e30e0a0b845fd50e7859609b26aac6231aa9439612684290d1a3d8e44187211939389e0f086da983301bc0368c18958f1394600485d85da2f52397c06b00d2014450340398072248c7b1885d0bb224ac2ef88ff1c4e1cbc48588d900be22e405680ab0d6a223c5708a25205e2b1c6389073142d2b1e7b180391246217435a889115de389c04f806900d602a447d80d900f21764495872f12162b1c2728d3908aa243a839c3070c8e1bc2817c1931fc931c65ac902e90bb2174713872f1216247c0f086ad11222bbc638485d807221744914f638072248c7b1885d8b4621727b1c72f1216389c358889115de3d8c48f81e118e331c4487904380a6014402a86cd0d9e1b2c48b8907124e0ade222846b0656138430f82b70dc531c604f806b00d20d0c6384f639c4e1ac44488aef0b6a0cf404f806b00d20d544878c7188ae01e406c8c709db7167471c4e2780a6014402a86ad111e2d6423e90731d6e2b1c48b84fd123534e627280b709f2246c2928b7c8e5f1cbc0f08ac70d5a223c5ac847d00721cbc71386ad111e2d644488aef16e2027c49185eb11fe0784563891f00de01ac03480a911f6036476d833d1a713b6e03c805300a2015422b890f012a32bc76e4e278e5e0784563806f00d2389c1dc4e2b9c561ac2563c06f00d6146429285951235281e05c80de8e5f00e4491806f00d2177456383b90776243c1b0833d17a601bc03584790a32149448d859508c31394691403991b201bc034805f117211843568891112e223c5778a7315c22d6401c8c991216281c487847d08f20d841b4872f07720cf42fb85ef08ae23fc4958ed30c7e1bc40968eda99332d64602403983c200e2503cc990bde0d6c495872f0c7e4362230c5251236014402980550a5e245c035851900de13f42ca4039923e281c48d8525123e281c48d86ad111e2d644488aef16e211d4373805500a2159402f8053117200e447d90ef08c211b404a8edd1942293c1b383690e5e242c19e8c990b5a05e447f8a7921c9118603580692086301423e872f1216027c23090aa940f439c7b140398d5a223c5ac889115de1b9c23a805100aa246c2b290ef21da02ec029805100aa) (ReplayFast.packedGroup 6 0x240e14b82848f63081410081b68e5f064458745cd80f22db406344858bb61b12122c19b0b2a246c21480190f4e1f4440481bb03720a4c1cb824502d60d9489141e1a1661ec42d4803703c22e641778907090a240c170825f03160a02242c72f12662dd4383892b03c223fc126892f0f621ab444b8b3711222ddc2e688fb1aaa01ac034805102f2188c0db826b124e06440cd80791246035c07086690bae121405c4b998e5e24cc5ba892f0d5a226c39a87071256078447f824d06420b2c82141e19732241c0f08c0b1205078661b8191125e1ec4356888f144a22445bb85a903c2173447d806b00d20a4c04f8eed01ad30de5cc89070f6216a40368069006e074c0c78c0b8b5207845cb4b99925e1ec4356888f144a22445bb85a903c2173447d806d00d601a4177828f0522064404f81d301ae05a4611890304fe1b8a3d8c92f0e5e24cc5ba86ad11361cd44478a2511222ddc383892b0b5207842e688fb0b2a246c036806b00d2014c02880551732241c177828f0522064404f8c3711fe0a5c76e8c23059a30940b4817304d208740aa81d700f201c406c8d4b0f62302c4854d4b96ea1cbc49987070b9a23ec2d4890f011a12bc3b086010f3e16fc0d24c3791361cd463e8894973316a40f08b99172e240a60ed01105b52e66153892f0d5a22445bb8263054206bc61b890f1cfa2e64605890b1a9617ac60e8922955f2abc1d94c1d8e5e24cc5ba892f0d5a22445bb8e7d111e2894383892b0b9a23ec46c806b00d2017c45c86230c5a18bc60e874500f2020406c809f052606843914d4b80de01a46a54c0b8b2a246c44b8bdd16ea1cbc49987071256173402f88b9068610a41cc8f4d00352e66397893316ea24bc356889116ee39f42ca891b04c60a840d7889717ba1c1c49585cd00be22e4316862f14761cec00d87b11732242a3d8c72f126624bc2ca891b0f62302a61bc72f12662dd413182a1035e24bc356888f144a225c5ee8d3511222ddc383892b0b5207842e688fb0b2a246c46c805f20860b2c5869119186e12642578913121640c421490010b560e441cc83631aa331e400d4c3780d601a4028846d186e0362690c09508e1337604a828698ab027c569c44915a530de22180b8983b39f42ca891b0e5e017c45c9081180213c42738c198e921d725dec323064e087c12745cd8b9a24ac39789330e0e2dd62d48e268b9b1cbc49985a903c21734625892e8b9b165448d86ad11361cd42d481e10b9a055c37182cb05c2354419145cd8b2a246c356889b0e6a16a40f0805300a2015476e85cd02ae3eaa2e6c5951236173449186ad112e18b453985c30b8a226c39a889910a22db42d481e100be22e431786e30596055c883821d11563e641458c428b9b30644858b750bd617345de8c1d125e306448586af111e289466e837b186e244a5decd550bae014c0d445cd8b9a172c5de4b759832242c39789331a422dd260ec72f1266315460e4b759aaa2dd26a5ced10775323e38286be983330644958d4b125e1cbc4998623124e19a46474d4b8e5e24cc2ca891b183224ac21485a903c2055c35a88991136214439a857b0a32188c49386690e060bb47fb4c31a206243a60ccc190e5e30c260cc72f183224ca66ec5951236374448581911aaa352c2eb85d106c233742f285e111fe24bc0c9819700321acc44b889917ba2db41cb841d1c96448e46c805f117202940508a1699bb24ac66e81911aaa352c879cd8b0bad437e86f8656983b352c60e872f191e24ca6a5c72f1a4224ca5decd550e5e24cc5de8d4b125537466aa819121e637443ea87d70f22226c357892f0bce448c2e950f38e5e24cc6aa8191177a24ac05490f2a2470d841bd847f122537460c8829105da42cc6e8892ea1e7244c1bd8d4b9a96175a859c72f126616a40f08c4a9ba335543978933177a24ac357888f16b2188c49386690e06175c28c836106f637444894bbd8cc22ef2821c5a903c21b8a5b7c29316de06e2768c3290771374e00c8157049a10a42bd884d0f4e20240de85ab1ce5351e1a28d229a8b080c1048326997f0f841ed857c996b0c6c0db4bdf8a523b425a4c73b00391cbe39788ff17be21dc4918cb5169132ee3168741020629a243bc2fb10ed32d665d8cb5125532ee037806d197d32d65ef872f11fe0bec2ca891b049a32ec3f687e71a6a2b8434686f1085214944858cb5122532ee39788ff049a16a40f082fb1ff12f7e5ef892300a2014c02a86cd122e18d46a28cbb125618e449385a903c2355436789070c361b8c1598c9a9a8b24bc39788ff0b520784029805100aa2fac76e81791a0331f45864beb8d9e2e5c4834bdf8e5e23fc17d863f033624ac6a38711162a24ba418ca25051d1cbe397892b106218d45ef89230c92249c028805300aa1b3448b8d551ab52f7e037806d17d520c64188b49925e2b3417d805300a2165448d85a900aa1bc436586cd0a321494493891703c2244c224911e906320c4397c68305f6165448d86e70b521cbc49787190d5e226c39a8b4902ae0c8c16581e10dc92d262ca891b125e1abc4478b59144a2b8417d86e70b5223ec5a4890f17be0a44378809f0a32149479589130932122a5efc8fb1aaa18d431f892303c22f7c489849920852f7e2ca891b1aaa149423c8bdf1fc92d2649786af111e2d645708595123635542278b491226))) (q (q (ReplayFast.packedGroup 6 0x3d3643587910a4a3012776c3cb03e53b4601a83c7008213fc07784dc957317ac55c4e6d8cea1c0a728c13b01e939162958a149a77051469d4e278bb21742706c343072137562ee85d09aab07b430d4d4b86ee122269dc13d09b934e6273896e9a6300840e94cf3957e344a61ecc3d12f933ae31189769957066c0d0817c884b10941a0839098ff008425f4c6d8cca1bea61ec62312f5094e129869c986f02a449b4c318876164a610cc6b12d5307e24e84889817192443b4bfb931a05e44a94beb82820c3a5ccc9a317030d0c698440392fa42f44bc43e388060f8c21e4b75810e41c20afc15d02be045401080dc956b1f5c6894a53846a186a514c559126719bc37d492f86ce0d0c214892b9e8a3012493c23d0cf5248e054808702ae298c62c80c0923f294c531491b80420772489c23b00a919e601a810f008119de33b805b0cf1243e005908e9217002c5144907802a3ec247fc0131c8923ee4678e5091b310546e548b98d4637523c7c0151f250cde2498f6683c316847064069956a015202ece6d13f9015601a805c80732e0401ac0351216078448f8d5500d217cc2fb85ef0bba24bc47f892b124609343568897166e066c0db81690b760cf41ad83ab0071014e0c485ba80a305a4137403980aa014c02880391dba24bc48786b111220a8419b910b22191cde06085958efa209a231c33d0b790e6e1ad8470866f2bbc22b40d580f20a0a01cc03900d3078448f8d550b6a078448f80351a7500e65fd892f03c2247c01a890b1aaa17dc2f785dd0d6a23fc49589231122225c44d824d03362bbc59b8735036e05a42dd833d06b6243c22984e50dc60b2c1708895120d00de0d485d2806b00d401b833d03c2247c655892f007224cc63984e521f2348c487403983c2247c01a8cab070e00e45f5892f0b2a1cdc87c847500d100e60f0891f006a32ac49786ad111e2894029805100aa3b7401c85f10bb223fc49182fb14ad00e60f0891f006a32ac4978d550b6e05a406a81e1123e00d4655892f0d5a22445bb8595006e0e1c23a80390976118c137cc7d04cd035639b8d0080bf0d9c1c890d9100900d601b832b065a017c4998d5500a6014402a86cd122e09bc3548051006a31fc06a426f8b2a1b8c36e839b0e3101a625d803880bf017c876892e80bf017c4938069006e3554029832d0656187c7f986a880d324ac2ca891b00be249c0348923085200dc19e86ad112e2f741c883670e6e1b8a037c367159e1ac2034c0370cd2284a02fd0ed125e017c03786e280bf24ac876892f0c4a189c2ca891b03c2247c2148d5500a6014402a82cb00d2248c02f88ff0bbe16dc58881691815017e2ca891b11b2017c45c824d0d6a225c44d8d350e6a359c193863d0c7601b60a78c3c80d3165448d81e1123e10a401b833d0c6e1ab444b8d3517ba29cc6b383990b8a06441aa88ff0d5a22445bb82cb006e3554036806900be014c02888b900aa243c19686a9186e074c1378edd1efe39f481d42719b6e0d9c61a41b588861aa205bcaef08a501be87c890f09ca34bc01b406b82d22c3201bc03703c2247c6aa85b4806f078448f806f122601ac497839b0bda17d42ed892b11fe248c1b381b504e211e41cd81e1123e09c41b38595123610a40298051006e01544178bc516b22f74539884d072e36dc05b8c910032249c0f888fb04be2c94679844d186109c62ca891b00a6014402a85190a36245c226878e836b01ac49781e1123e35542dd81e1123e17d460f40b78b2a246c1b38429100a0e5c43f8d551b6e249c30d8635036a1a32035c59500de244c1c381e1123e1aac05b85df0bb224ac5ba806b124e09c449980390976130469c8c1f012a111c238427183c2247c6aa8053006e19a430d861910e207c412f8337164901ae47f80370312165448d89131aaa01ac034805300a2015431386250d5a225c44788991a6a28944288b990a36245c22686a904be09e413889070172035c1778cea9733165448d842911b2017c45c8efd0af6305c0a78d670c7a18ec3a04b7583c2247c6aa85ba816f078448f8d550b76165448d806f1226248c1b38b99125610a40f0891f0d560e1c30481850d5a225c5ee839702d2015402980511dba1ab444c885111222ddc3558b0d059609ac2ca891b0dc6139405b85030afa2dd405f88fa973301bc489892306ce078448f85f111fe2a1635a819b1509091635a8c99111d01be12281e1123e24ac2f6892f0bb2248c359888f144a17c447f819b112e29cc7f2893318da24ac037806d184109160f0891f1aaa00dc6a5892f0bea176c12287eb109a220c5cc8a549673006459c8ca69733248c47f8595123611d439b90d5121e10a45cc88fb0b2a246c46c805f117209340ab868d186615f46a286410c863ba25ccc1e1123e355403580690536129407085bb04f22e62122cd4b125e078448f85f50bb611d439b90d5048a1f443d381e1123e176c49185f511fe35540cd8e2711f6006450781b89c4f078448f85f511fe176c491819b00d601a414d84a51b12037a122c7d1124623fc035806900a6014401a80551dba066c122829311f6027c252809d01b1374638c86da9a9711d439b81e1123e355437185bb089630de0b482cb1aaa014c02880550d5209d4605cb0d1db92e6622586a896eb078448f85951aaa16d42dd85f7039612ec8854b0f812a) (ReplayFast.packedGroup 6 0x49ee11e86faa4f3492c63592779a46261293ac6cf137949ce4ca92718da627f2937ca7323fd481e6359207130e24e4884888ea4db036414f526b827a49a619584e2a4bb0ac41f6832b065e113492e84e30622113437b86dd24cf3ebc53f52659366348c4f7485f90be29945809263912e1ab422989baa4c3482c4f4525f89c64976089813d01e9496e16f8286a4b3488c5fb525785961ad45ae8e14a4ab3b544c05253847a376c7d5525193fe26ac50189f9154e2732405ca05135625a44fc89cd129e0d9c40586b29df726944b189f3138e3bec4a4524f8d9e263a926c491091212947ca50e3931e438c4a94ec19d822602925c99524931b3c50250b9a1722562923c9e313be27848ff895ca48b1b3c4c34efb86ce3bea921c77b117549064c38c57127148fe6358996a47b113491dc32b09b548e65fd896aa46f263491ac6cf13e148ce14b828287530ea41f48438a4632d6436591f3934a47cc4f9522f8bd240628ffc19b14690ac68ff832b089a0ac2916ce7d1cb148ae63592299322489e4c68623132548962aa8a90a3ff0cac22684db23fe0c42911d0a70dc548860888e50a437486c90fc6cf243b1b2c4c8521b932e486636989fea407480c728521787520fa41af521595ae483a158c6e305621382909ca0124233c044f7520f8d9627aa906c6cb13f5482e8ed89f4a41326dc4dc89b512ae18e443b520798d61ad44ca5205932a26147bf893894a708f4529520382221b8a900c96913f23b7c50251ff8dee1b6a087c10f01e92e364e689f9171a26aa138c42904e147f64bc897112f636dc4b651fb80b6016418751f992c2263c78d8978a3ef037406f8115013947d64c9897d13c63a8c4a5510da21a25728f9cc05138d47c64bd817912c547be36589fca3d347a44c051ed8d5a27ba8f5cad713e147a6502896913e205e456b51e785320a028ead1d5138547964ef85251389478e50189c90a4a278a857d0af139947864fc91df8d9627ca8eec9f506ce269a857c9ab140627fc85789f8a3b7188c4f951d980b6016418a51d7939614944f251d58a4a27728e9c281050e0a5c04d51d1946627728e7c9b3136e188c4dc4f7593863dd44e451cd92fa33ae675897aa3970b9402051c984be3bc28e3ca1b051d471602091c3878e18628e0c13b0171447e0708db3004d0c0e226911e86030c04181414d829a15dc09780c4a37f0664828c64d0b893aa612f9050956f066c44b8a730b8a0ffc4478a251d520a4c1478d9306d604b455b51bd888a0cac27051bb88e246e603c8ed4a36f19a438151b58b3a173c2eb85df035146ce2d18669170546c60c285df0b6d46be223849921d546b624c91a7012a11b41f68c131f5e46ae0c08288a353122424583830162015281dc15502ae40ea8d3c0950255469627290fea34716742ef85d0a2e70dec8b951a1847206a28cfc32b076946766eb8c96a3371c1c8aa51458b3a45128ccc62711f542163339084a32f0d548cac5a10b69352e24a8d4aa3271efc5de519188de22b404c518f8b0a1604235518d9eea270a8b5c05506fa45aa72ac9d11caa27528c5cf3b1405462665e8890a30f20043a251858702175a837d18514053afe0ff906e82a3054475f518593fe188c4f851838cda19ac02a51818f321d128bfc3cf200145f61688f24a2f71ce400f4b6796ce454a8bcc62313d145de0ed81d90422096a8bac66f0e0544be89789c2a2e717ac2ea51718ce619d402a516f804e12ec06e516d830e16ea8b5cdd722d3112c2484591804e037406b859109753b462a18ed0a2cf02a45ba41f183e218727b4c3d91ed11a5634a8216a2cb139c6005161a2c213728b1c44517ee458626d80f1078e01028afcb47178212e4302515d86422de4133515b892e2f226ccc2e31b311b7e28586dea2b31c246cb51578da61b444c451558dba1b6c2898fae9c5b139c1a18e2d189d454e1268f54a2a31c4c5604a7b94f6308a8a7c6d5130d453633a86fca2971b3c4e65149858e451e09e80f6a28b1774034445d8d4616ec1ae845d22871b8c8a0c2e5227f0b8c020513d8d96271a89dc6cd139944e6351861aa26f1c1c63991358dba44ce1718c12a2630a046628286a25f188c4e451018e2a434286bc209220107fe10281fe806b00d486b50d1806a434254dc035153538ce01a8e329f5f00d47d74f71806a3dc25e8c03517a138be01a8e2e9baf00d46eb4c13806a304a604c0351811290e01a8a42804700d40114025806a009230bc0350c2d010601a8040a1430b1c160813d214144b6133826b0b5a041c1ef87448a0b00d42828501008144ae04a811702323ecc353846ca25308540c74a2d806a28b2893c5190dfd44963408a3aa2470bec5015119953a3182886c19b13bd165e2cb859907d610ea885ca6f14ea0a4216fc03505bd3d762b98f3d1eb9440e01a85e7076a0ec425c8022a1f3122424890ed894602ca545c035089a01045218a8aa17b103c859c44909c62b4c26d8d9b82263942430c30b058208dc3814857828a366a18bc19b02f216b442b8861144a1eb43e5828f036e0c5c133508f8d4a410e2e98d4d047606a27a2cf4508fd20c641887a29a3f149468f5011806a1b6c36e82e71f5e0b841f385a72003187c30c823703e13eae7d5861c9fef2afc7d8c2ef1a253eae11a81f09f27264c36a89d69ecf00d42838faf0db9)) (q (ReplayFast.packedGroup 6 0x176c28c85f309fa0cbc2b09293215e4a66365934aa0cb094c9b383ed0bda17e4281835e9df7260c4aa93151345094e83282530aa20ac49b384d11df6290a519c9dd1466278a8f4c2370466175a129d36726d2094c83284e5067a4abc129936709fa290c9b49065065e0ca428c84e505620cf42d9834f23d215542ab8055253219d48a685d70db208cc9a95299a53227944e589f7140234ac4d452999a4626e44db8999136226b413889b4a3d34d9c1299065253a486a1d4cc0b12cd094e832825305624d9c2688a4307523bee9b18a87a436202e1718a868753094c9b384fd0a12290c9b4906509a20fb4158880a84a74d9c27e8a430aaa155c38383a900aa199c129480b867a202c1af85e30bfa486c1718b4d23d24d0490789f712ce0c5c4bf480b8a320cf41a785f10bb212ec7da921b004e0b8c5a6809d0542038440586cb1df541961979367099e28bc83292c926be01542ab936b2002083c9b6929aa4f34a6493c536d9aca1b729b5c1ed14854da62819367889a0cac19793658dc6138477b86a9056b0ad485353638a9e154c02a5361882a19f29afc53f0a8601529aec9b9139232144a5535b934a258c4bd89b715f625229acc2ef13194d5e4b7817912ad44fe3718351227d4d564bd89b713c22dd44a4534fa69e1a529a9c22d042d4d4616f82c0a69f4ad416041ab80aa06ac11f533783d24cdc10b5067889a3bdc83392c900a94d36365934c99cb3394660534d9c9227c29a5c9f313fe26944e389e10c924d267a68bb8a68f271c64289489df73bec4e353458d1e1b6a9a1c35922814d0635a889116e21b2c4f5897b195e258a57fcaff11214cfe4fe89eb12f639ac4b1533d882210542eb533b93e225a418b8980a67327e44b489ab139a30ec4a75337837e08fa99ad1db13d11cde0548736a6670d648a14efb934a27cc5278efaa6631864964867ea65f26344a98317131d4cb663593092586188c4c6456180b61582995c445254a11b2994c63f10ed4c9e64e8950a64b25e498a8950a64727cc6fb896299c34b248338ce0a64327a44b0889d12f14c7e4d291ff12a94c763e08a2526294c6e6fb8958a63305e44105317850e0a0414d809a816f4c5405b87cea62b066c3ac5313a0162072988c9532012263a56dcc6b15b61ad2987c6cf13294c36367898aa6170bd44c153098d9e2642983c80d11114c16635898a95b72b6c8714b1988922c62981c2f5131d475e8eb8a04a4a3494450253018462085a833c3cd20cd41961e69064a5ff262c2928986a44314f422484dd2442123a97ec9930da627ea97dce8514294be654e8bb8a5ef3b541c8828f00e20d9450d52f5938a315c4a352f3938e315c4a452f193164bbe36989e0a59f4b3c4c552ed84061a32975c9b112ea30a44a1511da23a258261ac9a913ca27dc4e58a0108520d9c61a85c8959f10a41b38acea5d32b2c45f52e794e63182972c36718c142e64c382ef21714b8e4da89ad180a266251bca3713c14b864da830912ad4b7e0438be8a5bb37f448c5205a40a25aa95bd2b7132a272c4a682ef0556298c3e887dca56f1ab444c8b6d24864adc482898d131626144c9927709e6460656b862f02fb46040be52db97d2042469152d9849a257a96bc6d313d54b560d192d38156241a968cc57129d30de61b8970a59f0bbc15552cd854a228a667cccf13654b2e3698948a593186411b861ea58f1b3c4c652c5a49e18fc961c6cf1325376e3388ddaa583015c33f52bf8ce24af60f5861aa57719d40d385d6a573060414041cb8506072c14352b78d5a0bbc44887950555481e17d9206a54b136c90a84e0a4d7260c4c38c05131d49768de8f33242b04fc087502981c240a406e41f5835607d411f42b185624974226832b065e49ac90a85b3254a290c95b83148c93192431f863913e519264fa864913f54ade17192b0a42b0ac4281925d089a49ac197832b242a0ac41f6835f0bfe11349528a4305c60c5495886a9256b097c0c65215a4ba0ac41f6844d06560ca493592150b660d3c52184fd05c61b749588055256a110438c92ad0dea105a95ad25d089a49ac90a85b30562290c17192b118ea0c52958c235045e085a952c44d255a4a9290ac2b10a060ac490b921506520cac226925d24d6290c17192b125394ace27e929aa5630c2c02a8555082e1bd436e52afa39e4994691805ca55b0c2c2aa8054a42b0ac4281832f065649741588a43242a4a8e0f6861ea42b49741588a4307da0d7c2fe85e3242e0ca4195844d067a49ac17192a3242a0c52955cd232505485611a822f042e05a490a8a05255327f44b38c0b13ed485690a91eaa54b4a9427152a7882e0152952c2bb0d514a8e185830d00aa15543328416a543271c29289e0a4d705149354da58aa2369292dc25f24b54a7627e929ca53f294c0f6861b0c3e0f3433f42bd857a138a94eca4305c64a6e38c86dca5331c6454d50cfa19e290a94bc2b9055a085a94acedf12c54076635898b12a6265c4c1898f130e24e40cd852520394a4e2678619082a19fa948c4cf0df21862947c09b0511497e226925ea51b083c36e525f879e497a945c999136232444dc528993ce26f44c08859129d4a1e27f8040a50b05142a7803900aa08f42eb5283936e4a0636589bc9fab26ec4a6897f010e3f5293fc11d023e0a1a93ec987015224e28fed1fd12f9) (ReplayFast.packedGroup 6 0x26546af819b060a2e52912c2fb140947861e492249f13155463641ab816e06ac2cf85bb10be161c90b8dc98b3e17c43478e768b0f433c36d41ab8b4202dc2dd81ab1b92060c52186db1ba21b8c1728041089a47841e185871f11372605b81ab1b913fa64fd8e1512c537262dd885f031208541d6d2b30dc506ae2d083ad220228142f880b70b76217c4c086b5111e2d6444b8a730bde26ac4f3896913f2062410a86e30dba139428186930d1e26f42268e950356372493141ab9fd206aa931c8d712620fc41e4841706c20df42e389cd11fe149c60243ad8be20eb495443a9875227f2918c88f24621b2c950485f972e061c52143ad8be2217a0d5c189042221c41d680f30355217e8ef82fb10bd485e22683cf067618642099330a4030dcc19d51f1889a478626e84db01e20f0c02050a5888a141423890ad08d5419605b85ba9fd30bb490043ad90e20eb40c44fd58cbe3fa27e3ca531b093d1627d92869c6f0f3432e86189a3b13e42354c3588d611c404a84c096730f2402a4a87969a0b1c11a81f2948f066c59c485f8d964a522d9c89b0e6a435a1d6c215058902de9b383ed026602dc281906485634c1c73940b7826602dc9b384e505620cf41d691b720c2140c95783ad016e0ac409986ff26ce1b6452191b70e060cac33990611cda16cc2ef825d214a16be226805501e6138a1d6c13326ce140c1f685af06be17ac2f184fd075a139419e92788b5f4d9c28184fd02660eb4272833d0bb2177c93c43ada6ce140c521813307da139419e929d06560cbc1af92a30bc64aba1d5c9ab13ce412450141f783263a5a099c0b7056204cc5238133016e4da49b383ed089a2a1c19584e30a120cbc0fb85ae857f483c4f841f7a6d24d9c1f681f706be11340998a870bfe0cac521832f09ca0cf495186a904be47c2099d36903ee0cac9b383ed089a02dc27180e3148607e427e850906be0eb41d5832f0652139419e82bf1b4a38dc72880f500ae04cc61a8603255e284c51781df0416083431a81af26be3f1c13181ad03a60a5c42f89bb139625344ca82ef08a602a468e485fa4ca4d7c42f863524ee1abc7a28897172230bc69a85ad0c5a058c7b6918105a24ada7e3d26510be027406c8fd5137625fc4a68fc713293f5693b86ad1122225c44d8aef16ee34d4539873525d63db43168f451722170c2e28d2312de24f41668bff11560b5410e8f989e8b348c4da4c3586be0cf438385fd153630d271bc2e3254631d495742bfa6d207dc1959367089a02dc2718509065e139419e82bf01ea016471b9331255d38de1959367057e290c197921b145e083c9b642bfa6d207dc1959367089a02dc2718a43242e0cbc19482b105c64a8c07982bf0c0619dc20b805504a24cda15fd36903ee0cac9b383ed089a02dc27180f314860b8c1af921706520ac42fe82bf0db932be4fb8967062e27ba61ac85f186a499469193570b5930d64b389ef195e25fa15fc68f23c24d3a0fbc0b705620afc52381f68b5f03d402c9350857f0afc1a78329065611349b480b726ce1394158833d0a1213f427180e31ca203d402c8057026607dc85985af0e0618d433d935f145e077c71b88d5125a27dc4d489cb13ca30d41b384291a563d142918a789c6f49dc356889111321e5442882ef055638dc691831d13624d2c2be45af869e12ec19e85f10e0e31d4013870115360b2c31a809d01b23f5435a889714e64ce46919263136907de15f93670a120cac22680b709c603d402c85af26a24d9c15f85b30656290c284844d016e138c07a805703ee3cfc34ad28d145d07de2d985af03ee0fb453f92670d2a2a6a9a8d33124354d061828fa4a673256464e89c4857f02dc1589339148e0afa953c32b25452b5635384d31f450afe1a7936714860b8c0fc933909fa4a9c2d985af26d202dc27282b1067a0cac304844d0652138c07993510d520afc38182170c6a0904128805507e2097c9a080db26be2b5471b892d139629e461a535f9402348c4dc53518656138c07981f905c60cf45698cd9013e1c0c12f82bf0c6a085c120825100aa0fc49a0d341078238dc4dd89a908a610a469b88229c6f1ab46918897269634da56ac9a313be38dc2148ad4a69726c42148998a68324a446988f3140226e44fa89e312fa1acc44b888f113629cc51287351ae63e446198e96a6734a9c2d780b726ce0fb494e85f50be6009c195844d0652138c08980f300824a8c27e82e302ba1b7435b86b9249a281c94c933885bf0b7c12f9316a53b4a9c94e9366a54f16cc05b936707da0cac226832909c6044c079804105c61b74349868f23c21a5294dc19b12ad498e94d886514e62bbc931529b977226a46918998a457496c12f820d26a147860f492a6a0cb176c2f3835e950f17b42fc835e84a7083c30f40b784a64d9c26884cf0562419405b85510a9e154c8f085e7065e2a1a8f0d369016e154c2a7855104a641949b384d1099e0fb4158835f0b5e176c543c05526622a1c52144cd93f225a44ff899723fe29d498a40b784a64d9c26683ed016e290c38286dd05c60cbc93340b7a0ca094c9b384d107da1394158833d148613f42818561065e4a6c1af85ff0bce4a4c9a081f704ba48ac7d7821702d247849a589bd12d202dc4cb534ba41e20849045341968647c68f0933b241e482436591f110414a6e9b3906504a6))))) (q (q (q (ReplayFast.packedGroup 6 0xace352861b05661b8a21ac715086a4504372538789ca290c28184cf09a21ab44488aef270e4e0617181ed25461a94163537ba3ca05dc2fe81ab26f627a44d086ad111e2d64602938113854dee2fe937d26f54e1e3679385930629844c251e5a3ca14649c1ce37261d47960d5817723ca4e0c7c091d4a70714649c0c44922c24b1a9bfc2cd0641479628c91e526fb140c18151e58bfa02dc9be937f1f0247929bfc6ad112e29cc5ee889115de2dc430685fd0d062e447c0937f26e61ba47cd8bb9135a0d0c53e8de925b64de29bfc99b0a4a267a9bec51908924df42818bf709b611ac80983c709324c1c778537d8a324dee356889115de2dc43068683172238dc3678983130a24141a18a7d14c24b6c1f09379840e39629bbc06700c615f29baca790b8d4dce033806112220d9c1cb535187fe0fe47064435886a4d429b8c34314fa1ab4103889115de298496d83e11cb14dbe0d185c4a44b1114235520185ba060412f8280a39706048e9517f8b4e45fa644c5a7079e322419d4fd580360e6271bc5a7079e38dc7ea85ae9ebb0b7412b81ed0302085a657d0c1075315cc51d83f5102e42420bbc17713ee0ea405b81770356181c8e58caf0a061b8c809811b0d9e01041718994995f05dc98781770356181c05b91cb26de25fc90083870d063e044f2896713de05e44dd89f7125a23549128caf033621dc14783450c9e1f3c3ea8b7710a209ac34084511eb94dbe9839207a556290a900cf8123ae112405b8202a2c7021406042bd857a1872878c64f06d2170a848ca15085a053c2bc45018a0a458a101c5a7079e48020bbc1ab0c0e080c0bb8501088a140c05b86e3260e11ac79c9013095e046c02082e3240d3df600e81bc8a030f1c21983570a020fba0ccc06300ca0c920bbc2030c1a06ac303868302ee2484467896113d226d405b91cb1f02277c356889115de2ddc3678de9131e43c44bc8179161a0824848417782ee06ac1018607070e1a0c05b91cb0332233448e89b31f022774367898d22861ab444c8851112e29cc4488aef09ca348c2b983d71efa16ca9b6cc6b1319066605b91cb1f0206644ab895d0d5a224457786cf1bd2254c87889510d5a2264428889116ee23f445e860d0d0643049b5c5b91cb106667c080b72396183434186cf03322434462898521e225bc9ab86ad11222dc45bb82670d0216b416c83df1cb143c67d7930704be4044521868f03da4dac30e41999f361a0c356889910a24b740cc4f7d8c9e0fd42e145b389ca290c22a85770ae607e487841998d5a225c5398199269e22445778de916e22e4444c88510c1a3df486082fb0b654dae26a82c6a3970f1c219850707dd204e4098d9923954c1e7d786e2a56f1a4c1d945b3911e2b84367889b0e6a1bc42d9864f1d05204e16182c101e24d7a0bbc1ab0406181c28c93071f0205dc8f2844922c2493a0bbc5191f0205dc4ae852512b211248b086cf12a505de3578f8102ee26c4486860d0d060bec2d98813136214944d68519185624f425192b6985722644288157197d204e295889714e606649a78529142a2006409863082ef226c39a889910a23e040bb806700c6019448c857d09ca30aa0bbcf81070e1a0c400889116e2225c539934f1722226c39a8b3715de18347be90d702ee4dac4ba48019f020e1c4008f9b8d9e3e6a9b5c2ed05ea262c12f8b971b32290a9a8c0b726a14da6216857c911b169c4464801912e29cc0cc934f11222dc45c88aef0a4a14a429592a910021d420ccc1990ca217129b3c19b03754d7e0f68040a6a30f1c27d83eea69f005400985c6a60f14640d5820313d2257c356888f144a3e048ea844922c24c544c65161a2c24aae0f68a2ea2c3290c8b050e7878e0fba400c8012541080e0d590e70d96080c95585030d9e2e5c4c84d1d888a129c68e52ab93e627ac46888f1124a098c4db86ad111e226444d8ae110a21cd47c089e10d9e430417d86f10c9e194495590d71d054aae1a284f125553a0e51d8c1d1d054bae106818a84071b2c4b189f3035627ac46888f1124a181c1c386ad112e226444d8b3714e62c0439a8f8113c21494294852b138e4bac4db81770dd217147a9819904054bae28181331e71080e86b8eba82ef14ac29486ef05fa3d4c954875102ee080c104873d037a30fc00e52b7911e289444b8a730336171c14a8361013e123a954c52b1d754a860ca836b0b8d48b672f912d82aa15f2873c1ab0d061b2c49288f111a227ac4f9897b12c605e435780b711222ddc8738f7d136d42463188873253a1d227bec1790d5e22445b885ad07be225c5398b372122226c39a8b771efa193c89682ff21ae48b2896c74110de16e43184f7d82f21abc4488b71112e29cc5bb8f530d0244b47be826aa1cf140c80986e300f2439a94ec08905b209b25cad013095e3bc256dcc9d12bd29ee35285ba83572b6c5028133172a167c0d585bb132e05a49468a7b13014a3694e928c95b704cc5ca859f15b6485a94ec2150b3e3ebc1e39000a51b061c943ca430dc549e636789849b931b3c4b54adb826606ac56d8b950b3e16ec0c38a4320021b8c1e38fae972b06ac90d4adb835617c40998adb0b3e16ec6e486db0dba08545214adb95b62e5293bc0910511499624883a109153b8639e8ee09abf04bc6af52638c6a22926afc12901892e564fb89fd12ce) (q (ReplayFast.packedGroup 6 0x114a68ec1ab00ba27c404c8a031e7601740d58099140a180427e80b71a3a416c4de9307130248144a79093010e265c1669254a40b280c27e80b720b64c1c4c086ad11361cd44478a2511222ddc68e89bd0ad227c446b89310176424c4cb8e7f0b7218b451d878b184a319c8f2c12502b14716952901280bb06ac04c805d0c02471438c86cf131a433c6e851c5a41e1b3c4c6909389fa02dc82d914280bb026402e8a0123ca3c0261ec46d187a48927bfc73f0ff530f677891bc80bb017484981ab0132180405b91e5238a374468e8c3d0dc60b2c9028f7f261f1b2c4db52058d9625228f2c1ab01321804849805d016e48148f2905b1ba147966e88d1d0dc60b2c8a091e4a567112485384dca5530f8c21e84090c31481604c90930a0613f438c90cf00ba1b7416591e58d9e481225ad1410db90eb611981ac80bb02648f2805d013212d438c83ad23ca483436786db0a0e4504950c623132148c62228aaf895e11aa25ac09923ca48348ed81ab0132180425a83ad0c06479490680210c461ab444b8a73155e1b3c2189141132147960d580990c0247941d692310e324c3c8a0928f8a0e1b6a918c4fd016e416c8a0930e875b02641d651e58132479438c91c50db5488610a821303a547960d580990c0212d491891e5238a02dc82d9141249e1ab431f8891112e223c5b88d3514e628945c88f6d17162e3c1b092210d9e261c87882fb14f20a42918d1e5238a06ac04c86010266374482d91efa2824b0a557c63f02662aba8f2c6e3238b424c04c8503148613f40fc91e505c64b0c3578891112e223c5778b771a6a29cc57092e9258a47128f2c099256547167b686cf11c2263c4c589850b8a0bec6b98cc1034647128e5c7e504a2186c30f840f0cfd47165c992a8a3730604947509381323ff427e90930dc60b8490d50938356026430084fd016e424637184fd1f5e416e21890e69ffb1c647354f8185da358a735cf670db538de0c08040995f00cc41f84f497ef33ec2474a8b9cfa28f23ddc6cf1271181e07891d2813302645028607088a140c37182cb016e1eec8dd89808f77181c28180b7202611145fb930707864a92303c0990c0e17f44d587bb0a3206ac4f88a0511ee235c49889bd06863e044f38a7d0d5a226442890c11c7a081c60b8a8b130205cc5f48c89810228c2545c1ab013227c430385fd135628144de87bb1f02279c35686830a3222644288e3d14fa081c46b893121821d2443986310c1a2fdc90d4607813206ac50286070d5e0e1c5454bf78f760b845cb8a43099e13449c08bf6951727c44b489f9112e29cc47b88d712622adc6e14813895e43aa3ddc099035627c46448a8b195e0b2c5028813130239ac76a896900f204cc80986af112217f44d58aef16e2235c4988683137a486c3068f8113ce1eec27893789027322404c81ab13e22a2c6578813243532be50284e50a06141c7d787ba9517322417282e31515322664486e3013206ac2818cae902f305c51d8741102e053c9b447bb937a265c4c082cd0f7532be50289bd09ca265c4f889f9195e34944d54caf8d5a223c51285fd262a25a2644ce370dc62fde04c89ff035627c44fc8a0511ee235c498868309ca140c2838a430a1213f44de81f913ce1ab4448889711322ddc59b8a7310a218a45fb89811d2a416c4d585fd12d205e48df8c89253a305c51d90930ffa28c440b90910a4e4a825fbc099137a2814356889115de097c5fb82c7041a184e309925a97ef02644fc81ab13e20a9c4de81f9140a1ab44488aef0c52098c5fb825f01c632bc8e58606995f098c356889b0e6a2264428889714e607e415388f711ae24c434183870bfa25a48df8c89195e0554086832300f20bb49154caf982e28ec7418741102e04c48484c898c96170c1fe8cae97ef235c4988ffd18392b9e34786dc8f772604357889115de2ddc5308267135605e42fe89688d2716b4573826689bf08d416142b381ea137a0bbc1e90581026615991ef03560acc0bb8099241e486c2fe8693088a140c05b8b970dc60b2c36591bb12f51a4e35686830a32223c349889910a22d644488b710d962e4449289b723e629f429e82070f75026615981ab241e0acc04c921a8f77278471e863120b621cc2798748813306ac0bb85fd056632243dd844517ee136c88080f1065611ac8098b9701321ab424c92308f7717f4341869322021ab4365889116e22e4449289e1136e29f410387bb09e613c472c4c8989ca140c356920f0f77224457786930d9629844db46938d962692159c2b30f761a4c9874813816e4e2498347bba7060ace8f2817703564dec15992c70d2702dc21a9389228510d652184cf09a24e02159c5fd270e0acc4d1924f119e248405b860d0d062e5c21a897913be1ab4448889916e22bbc4288693136a1b8c80982cb23711a4e71e9378856717f49c380b70566111437186db20260b2c349811b21ce4c1c02082e323763722159c60d0bfa06bc34182b30d9e2304482898326e22612159d387016e10d43568891112e223c44c889b16e22bbc5bb8a7315c22d644288735269e4b7415992e308923222159c4351f362e4430686831bd24de43dd86f105da4d1415988131b3200f42d391c48f77193c3288b970d061eea9bcca61153213cc9bc47bb92da16e473e8a3b0f7628541278c32a7130f1c1f786930db5) (ReplayFast.packedGroup 6 0x2ddc53991fd059a308c9bf81ff05561b4c0b2821b02fe07943d7879697af017481583af0266290c5eb818727492f5e02e902b075e168453f47b38f6620a626e84db240620a23d9c05d272a1ecc99286088f671bec36c8a4303061eca3ccc50324a90ebe2268f890c2a0ebc9e48603035e180487484dd01c64f1492c879904c62f5a874cf890c2a0ebc9e4860100ba1394281932521d13fde5ba89448d2b278c4dc897d16ea252a1d7cf890c0606bc30a860100ba1a5413192b323861ab44478899144a2db41d78bd7a4521b4c356888f144a224457789eb13f627cc49288d113c226dc7fb82ef25b637a414781a123010ebe91d9259244a404c4098057075e01e49e186e304fe09ec8548bd703a54f4e7ee894aa79f271431b89c8a787262c4c3934512714ace34a8f890c06290c17381810a06139430a805d0f6643a695792290da63fde356888f16b2289444b8a73001a27cc49288f11fee271a3d9ca4319c64e543d946959f12180c0d786150c020174874923b09ba038c34a91c30f3348a436987992761470e9ca92b30dc543a628184e51f121854300805d2386015c99290e9255d4ec6369897aa64b499487693b0a387140c2728f890c2a01749928055272a4abc28190e98d5e225c53990e9238625ec4bc897d12e20da4537539590d2338a992c50309ca3e2430a805d00b20fc41878ce3255e470e3579229001a223c51290e912f2240446f8fb112e143a635788912452226c39a8b77059a3b541778c23059a066419186d3020227ac478905b136d429e9bf83251d7a25d230acf890c2a180c2cf81330b7605a494686b5112e2cdc7a0888f144a22445bb8c2326493d064c7899319e7254c12693c28c2b18540998b95a78245fa30ac05d2056113430a471da60e0ba41e382b28c2b017467986351f1218040d7860d0dce131430a84dd09b6038c1e380b70dc64c1c85393b50d5e224434a93cf0c1a1abc4488b7725d2223c5ac8a25112e29cc3cc8979120225c42e282ef0e3a0a423ccc6af11222ddc44d8735111e2d64512889714e61e5457787988d2b2e54912461580ba33cc338866f1f1213942818a4303f2185434a86ad111e289444b8a731f12180402e8671016e080c0d681810c6a22345178361074a1f942e181d3138a0a5c75dcc69128d1c7655f8a788d2b18d44c688c111c2263c4c989051316261402a86ad0242224444b8899185e2bbc53988510342068c2e18ebb08420ff42b9461594861a5436c8a430a06017467986710cde18347c486e7098a43a43568891279e0bbc356889116ee4ba444d8735111e2d6444b8a730f2a2bbc0fc86350c2a06644bb897912fa237c4b789711dba17143168abf020a048438e4615a6fe0b34611824102d2085c0ef86151e820aaa874c05d0a063e24300860d0dce1314932809f0d5e224444793cf144a319a740d1c3260d33ce05b90e911191ece958830e8f330bbc166937f0f32086c1554799a5d2066467981ff0f3225dc4bc88df12ea25bc4b88de9157e04149ca82908f3307fc0cc937f059a0c8c76a82ab020205940f287b50f661ebc3a487990f723a02679c199184625e446f8cf312e14f46166897ca79f2ddc577898d118224144c5898512d61b5c6f485b91cfa1ca29e6c9fb1ace258a9e5c413081e0cea9e4c05900ae19ea9e3c98f1326260c4c38aa713213d163c581589da33d1476884daa17b104c85e53c586e643e29e1cfcb12a54f060c18e749b4b0ddc6d25311a622263c4c98637132116c635285b105014efe9db86fea77b0da47d853bb859a3b529dcc36914f14ede11e844910d2185c85e8054a76b112426e813b24c94ece33d8702a7630dcc6d253afa62a27da9d6c70718914eae1b393a9a62a29d463053a798e631d45218507042610e49c4869c9f133e24099805d18e631d45218215274b16842dd53a3825e14e29d0c137061d4e7e94d828ea73b308c1698e8502d63a5a9ccc59f14a6186c85185ba9f1301749c88f8900ba26549cc939d210a28b29ced23124e14e667c4805d0e0e26549cc8a2d0df249c49cdc2350c3a133c36d539980ba49cc918c70724614dce490937312114e5e5218b96a72b02b451e539388ee171a7c4c05d1f124e466398a4305c631d29c6d38d13414e3e1bb90f8a70727744e1934512894da69b489c6a40b13f46394f89a70617f402e92050d5a225c5398f8918e6290c5dd8c7505964cfc369898f12a6183c64e538d93d230144e1538b8da649aa9c4c66700a94e0e02e920518921ab44488aef1f1231cc2729382a70f26d44d68bb913314e1619c8a7ea7074e0c36989eb136e29844d25383a70a2632434c55110d14dee22885aca6f327a49b8d31512bd4da64f08949268b055c84552ab859a46ea92ac44509ba043c23852318cb61bea902c70700b9419e2d383cf20cd3e2602e8f89148631ca7c4c05d0cb64aac3838f890df61bf42ab9205099e31ca902d25300a92236226888ca19f29cc5128b5919e5424e3838e6a9cd30c3402a4d1d84d606ae2d584568133190c3428f431429017602e8d1d0356026450286010c061c640998e68a0b702044854e699cd62604356889916da22445bb8aef13ce27c446b8931070e06bc82d894f1d6239a282dd05b137a140c918505b93e21b6c73589810d5a22445bb8aef11ee24c427290cf1d2a265c73f8c231216))) (q (q (ReplayFast.packedGroup 6 0x25123d9c7b3130a26c49c3893d10da1cd477f48678596219c4d089b313ba270c1b384291d3e01e48dc80171749219e16581f924421ece9fa8a9f118e2444473899b068610a4229862d10ce1ecc41383650f962a2a54fd0bb1186238c4848a9ea44326644d6934b270e0d9c5d2886d002e1f5c5ea9220996f27244d389b913da0d0c65b8bb8a3f325e44be896f12ee25c44b6897521770d9c214886695e72bcc4a146bd80ea1eec3828c2d0d7a29649df8b1d0dfe08f4187812105da18d436e82cb217647e44a9923927b947e685d8b1d24da2de68fc8b79264149b66fb88bd11ba23f44ab895f12ba256454fc8290f6649b40b98d73153e099a936c9071a0a148c50b525982f2457258ec965132627d44f6897d163a496291bc99312fa4f4493946bd985a01d43dd8a590e0a1bfc11e85f90e86009c6398509061e2fac09b809d23721af493651b98d86035c25e4c2d80ea1eec610c7051ece312a3ddc0750f762f362f681331b36486a2d8ce6b0c2a1b642d847bb80ea40cc8dc8075179a30842ff85fb276e35742728a430d7a1adc25291f5185a4fe49fd93f924f21eec98651f59372448c8fa4c2180ea46e461085f9247e45b6635895327de4ca49da4c2180ea2f348dc8d5d094a30825e6c075179a17fc2fd916d214f48dc9da4bcda37201d485385f927da2f349f753eda7da27d2853d0a722d930b64c6897713e226cc4ee8c2d12894fee4c789b512f2277c4a393031d454fe64c089ab137a279c4a7834308524fde043815716fd1eee01287bb130625b498593f19d4624ea3ddc3430dba48840c88b8b10ca2bbc22c8dc9010e1eea02fc63f27e24fd49f983430852017c92253f5919624644cf8ed113814fce3678982a7e326644d689b11e9a4e1a9f7cc6b131d30869b68c6b184226144a9898313162c1c49c53ed80ea429c2fc93b4a14f01d430287111eca01d4302871123721b6c9b684e5214d4f964c089ab104a25a2853d23f18d6261c4c28983214e262a8dcc07527ca17fc8dc93e922d94f969f2916ca7d71b3c4fc53e9a7d239ac3899237a46e4fac4e689ab137a279c7d2836708522e044338805101e139454e873521fe170a9f5c63f0d9e261c4c1934913154fa69ef93e9132546e603a8299276e35742838509148612947d791b8a7d34f7c9f050e7a1ce4c1a9f3d2a113194f9603a93df1cd61c4c9da8bcd979a265c9948952979b2f349f1c9e7265225725e6c605179a48d63678968979b48d4317862d03364c546fb82ef0f9e1f4c3ea87d105960b445b88a7310a21fac3718bcd17164d3c6e18c9d0332139451d83ff01314f863678a02a7bf1c4473553dd849a45729edc8830d194f660b48e74a7af29d45314869889221a403a53d58686269a9dbc44909ba136c198924ca76b4b0c50153ab847206b29cac9ed0c7e27c207ac4e30c3203d4960c05925814c464de8af3129d49ce4dc8af3129547764b291dd2751249e49386fea4cb192431b89fea42f111427c84a908d5249e37d91fb124d2e965d285c29b37167c90b48699aba1adc37f8d9b0df621a4514823d00a93ba61a189aa9da30d0c5dc88650c5e18b477442b3807a00fc1e384fb1da20aca8b6d24f13f143a65b09314a053025414d84b12051433e4ac871f12e135762248d5d0915429e2928a4aa0bf02dc235505b859a1c7a774caef1dd2114a182c30513093ba677484569abb12241988d5c9fd326649d589569b371bec6cd86fe9f4f2a0c02a4ee9821232ba6cdd0bd124d357626d8d9b09c52f5e0c18216821f10a44fb8637125a23d446a89cb17720d9c43587211a0a203442888830a4e148c1cb868d0c4a4bb481d82471dd215f203ac10f00ea49ca5cac6d3132901d603a8133021e26547c48a0113ee167c2dd928d12fe0b345ca8df712cd2ad672f8a5a80eb043c7c49213089a043c5eb8f890c02265403a805d1cd61c2405b82031396279431a89f7125a23d446a888d05de0d842e18d0510da148c55a4075821e2f5c02e86710cde01544fb8f89140225fc6ae807506051ece12381a30642171454e87e680eb272c4ca897f059a27bc316862f0c1a24b447a88d5098a139428189bb05de20a43d980750b56091c82f84529abb2f5c7c48601021e265402e93b7276a499405891590a0625344f289bb05de3a8a5ebc10f13de3e245008d5d1e0129ee044905a905302ac0408fa680eb0bbc74f87b30112242c60b80750f5e07f203ac2cd05de114c40e862d144a1f6460b8c6700ea0aaa3d9c2670f8e433c3e04615a2da290a087c44d1f12043c30a93110d6a223c51286d324050ebe611897a82cb0934853410f80ba3e2430a902b075e04cc3d993c90b5206bc2fb8bd709ba038c087882902ca061453d90e90d6a225c53982ef04352f5e02e902b075e04cc521818327491ece02e8f890c2a2f5c3d98fe8a64b404c5a0cb410dc54ace4fa9259a62a2592901c9f3262a258a7f4c6b511361cd47f441f583ea2ce28e1c6e30b7608541754fe98e060bb437182cb1fd21b4c4c98e1512a51ece02e8bd709ba3e2430a902b075e1ecc38185f702663e242d480e3035e05940c282ed1a76043c53d90e8a303271c5318948a1d3240c14382cb0d6a225c44d8a730e6a0c8c10d86d30fbb27840ab89488437263c4c98983132236dc4c34165a78e0bbc3568be31122225c9e387dd0fd6) (ReplayFast.packedGroup 6 0x3fbe60b8fef146148166f4862f1476397c78450a780be27dc4e5899504c648144d4836713ca26ec47a892d11aa1af4a1e8a01214e50fc1a18b812176201c577845701020424a0f543fa7f627baa1ec05f132a492491890a6a65b1b9c99653258c2a4c9288fc503223d40ee031903aa50b0e0494251ad852e46b2932c68324c950a633485a31f822e1c37d855b285150ee38a94399776302436d54378cd21c34a1ac6fb0b46152c37e81452853294c02a51c7852202b405591c69d070664741402f82aa00ba965c063285120ee602883aa4cf450493352998dce4a6292ec4fd25952a1e12f8a86a23f4974912503b800e40ea797cf2f223d432627990c886e311341b8522b807e48aa942c5a5250946b622191ac989f139c62750b38aa242ca710ce2f1c4150ce3538d10a4cb16fc9324203889a080a92fd25f06054ab60a292ac9a97110c6a54dd58b3a37529a0c2a72681489628192249ddb016c77650e188d24382a18ca3b182e28540cf8a30a85f0f7c1a44e998d1a15bc19241719d321d440b88722a85b0bcc0a78fdaa847018c0328326a40b481402f8075137627944bf82cd214e508ca15c08909e63a7aa14c14f0ade30b2a13c527284b053c2bb419f8c86067c2e25423a842167c68d542194020b344dd89cb13ee24b447a88d513de507c04082690f8e1f043e48b7714e62d6458087e9157e3a1431793fd1d31507e166940fa7e21f1c3e087c916ee29cc5ac8b010fd22afc6f48e850c5e305c3a093fd8c8608742e253f1859a099c0bd81730c5a28aa985c6411429481602f80750d064814918930b132a26144c5898712d6265c3588525112222645778b7710a2430448288c10c1a03d44c6859f176216d40b4833d26d7099c75084528ca30bf432886f0a617017c90292310d0601d492492751d6a3b1430686b111222bbc5bb8c23159639fc0b48bb10d9e24c407a89f0a40b017c03a9205118224144c78995130a23844c58987132225ac3588891112e223c5778b7714e628945ac86cb132e1c1c73e903125de263436e86db09ca290c229821508c54bbe6f485b9157e305c3a0864d8c9a4dba902c92725de4ec485386b111222ddc6118e7d02d201d4358889116ee2b2c57786830da6486c49280f513d631cc2de84e514d9429e02f9270924f1b4c4db40f59bd24daa02fc927281e481481980f500bd391672f8e4481eb11242d38303079e142407a4feba616267c9f8896c97d726f44cb8beb13cd017ea079205124e3fac85384c500ea4fec9da924f00be4b1a853c07527fa507c85353fd9fd6249ca078075214e50748b650a79fd6249c3678c369fd7249c902940f00ea27344de89f911ae23dc49889e71406429ca0a89f127fa50444d584f309e20d9c4978b810a46149c403880516e22a7454c8b8d1fd62ee29fec075240a429ca0a838727fa507e14d8d74a82b167c94685b6a7fb249c4a7940f1406279c4de89cd1e9727c40ab893111ae265c7d28c6901521f3c3ea87d115de2db43f58de9018a041419191531e95429e493920500ea48fc9fe8927281e01d491f9415283a429c4fc541d853a35d26a8c9cd13f223dc49889ff13ce280c4d5863706ce36dc21490af174a1c84291852711060eac12682471aa141d61b090749ae335c47d7541b92ea24dc0548eb6a833251ca0bca790b8950564de9413132d50464de94111405504e4e688d711ee24c44a7898113ce5004501541193e227344fc89e7217626aa904d20913792c1e4f6897d1296269c5838964a81f249c03a93118e221b6c27e92cb262212e435f53118e221b6c36e93df09fa4b2c44982cb09ca30dc76286cf2621502e38885a128194b2e2838a430dba084c6d4c6a11b5210e2902c927243530de4c58987132e2d8668f8938924f1c1437f892724be312a3d9c7b312e12a2e4d889ad12de24f477f8b6114c5249e3828927240a4f7c918874300ea1c1435f86c114b21bfc11e82ed061e04f4a0586a3281a30dc14e84b915164b2c4c7898d12d6254c18b8343130550369478bd0a5972a2c9d882cd0da627ac4d2871f12c52a2e54589b4986f30dc4c2898b130e25ac4918938986f30dc14887d516da1b4c9aa4c379aee30dc96582cd1d46247c4e04d779aee26b2a05c6db09c6141c19c926718e9502698689e6a80f4c544ae491f810e247aa02c4b728070a743645401859a055c0438ea317fa3a7c17982f10f821f245bb8b5910a21fa45a58327142a092c72f53ffa06228529fec59f0b6a16dc195818320014fee2cf93eca7f3190c50a53ed8b6e16d49eec32b277f4b24851861ea70f0a74360527385363cba936cf250af948868fd8702a3f30cac2da51b9853a3cba874c36108320ec2189c2ef01520d9c189505fa1d2454a7a5c01f059e3d2a65bc29d0d8930b6483847897d73e9454fc94f1d462602545c9851fd226b2434c9e710cf1b2c4f047bb87d61a8203ac0750d7a111462485030d6e417a35ec0750f76312c03a86bd0bda1eec38286dd0266290c10a8e75124d1ece4c389ad13823a8c49f46bd8f7640ac61680750f76296438286ff047a0bb431a84c50d7a17fc2fd8869061e2fac09081371896139452186dd059647e43d989f5136a27a44ef89c51346248c74f83430852251c03c8453053a46e4411801717ba0e623d9ccb7059607e4433829d0f6626344d989dd1d46)) (q (ReplayFast.packedGroup 6 0x272c4f786d313fa08a428c85230a4e1af4500899513ee23d449688d50e3a259c9d78df70f9e1f4c16882cf15de29cc6f48c9d14764fe238ec99505de28044fb88f5125a235438e8297129a055c63482a90f9e1f4c3e8807d010a2bbc53987eb1bd20c9412594308e3b28044ca89f71bf201e4154894d0e3a00844d4836706862bdc5c0471d8e3a290c0c081dd03b209440d642a982ae31a462c908a845304e44f789cb0f6625fc4ca90931402279436989fd0452259c1548a2d1b73419c2678ddb14850aa64ca89bb17da253414b89f70d7a36e2114c2ef13ee23d4496824d275e37dc63c819b0fa60aa432182289b7326545f6894d140224bc4d488f5125a23546fc802100f236e4272871d8dc609fc38e81dd00ae42a26dcc455103a2bbc54e8b59109611f455f90c1284e15cc05584271b7137e6735830314861b648d54dbf815a02ac6dcc62f28612f364b4894f25a2066c0548db88ac3320422a41398f6604e44c793eb184225e209cc7b3027225ac4c3898b120a230402f851927be264c61089970c7e0bec37888b1178a1c8475b847906d2505a09cc7b31bf23b748a581390f66017c6fc90231dba3b146df856127c248d45e685a725263a025e6c4cd24ca21da09cc7b31bf2408c76e8ec5179a04e475a4bcd8532017c2b08bcd030a06b40ea90a905021a9458841398f66017c6fc90231dba3b149f093e9070e04e43678f4b129d3b76811805f0a3215542ab87051dba39ac4b84edd9dba39ac4ba4d818532360276ece6b1db943165f68944a14f29e451a4edd9202237c4be8edd043231e44a88bed126e1b1c988896d125e25da63cc24d262a1f4c3ea87d1166e29cc3c887eb157e20ec6198c78a047408c9ef8ec49c7338e44f8502380be15542ab870b27be3b74579866727364ec26fcc7b312de308493a47b38f66429c6fc8541249537e63d98995214e49245168df90da627f47f4c59f257e45fa6fcc7b3137627944ca90a7249237e428c90c9284137e651686670e0e1b4c4fe939b21091ece81987b296f302a449d4a2b9762428c30d47b3a14e1ecc4c793eb138a155c2aa8055131e0b344da89df0a3237e438289f514561b4c4f986710b3e1bf494886da945724844c788cf11de50044a390c90e0a0154166826313d2188c4f986710dfa0bbc4148039045e2de414e86c7134610a41a1869302d205cc0bd81d3002e0e644038aef1bd228aa6fcc9b515e60bb4491894728164e1ca1f89e912c21c7c4d14c37980e253a579c70b0cce1bf23d9d0a70a322bcc3d989871326262c61b8df9132e18fc48288c11d9f0bec66088b10fa22f14818828f052211e40d181a125a537e64c98519098a1b9c2aa85570e0a015410c8987130a37e44c68e8d262249ac4c189531c2f20bc1b392e69bf32414470892f13061b1c4a9819b152e36ec31b86411aa302b4642c787142930de61b898b130a146449c8859151713946254a51a63a22723d9d0a715e62a2c28c82630f6631ac5288139190a452a64cd05d1fdd321652880bb0d9e279c50189ab1aa224bc4f88bcd27f504e625c80210bfe101c2b28143027235e2528c2630d9e504a3d9d0a715e62a2c28c85550aae1ecc52889c90e0a0b346429311263532164e182cd0e0a01544e08df712b20a74363899b08520d0c34981690c46271c33886fd007208bc0e9801707322f744278e1694a3131452882cd0e0a3a3498891dd190a0d9c68286350c6e1bf49918c99061d32166fb895494a30b343828c851d9e37dc4ae90c9059a0bbc6fb882911fa22f446e805512be08646fc8a5127e13b3e0d786c71d9e27744cf93f505de3014525883309ca4442767c2ef1d9e4e344d0882b105e20cc5e28367085234ac5bb8bdd0e6a21341cb857b09e2411481d4ecf85de0b3441490c9125e230c48488e3281d321613189ed163a1b1c9d389a68f67429c2ab855515e62a2c28c87050dba4a3c16587b30e0a098c81184bd0be61b4c9a3859f17a11ece38282631d9e27243d9805505da1bf4338918c96a332145a88c949d9f0b349ae8ecf218a3fa44a250c5859a32127f4c94311f2236c86282ef043237e468284790c8220ac4198aef0fae48149ff4df986d2471c3e787d115de1fac90292fa951726e493a89ad0e0a2a2c6fc8e8d1fd24c4614e8ccc9bf32a2c3828555136637e41c28623136e4c4436d4e0784ce09a40b98e06a623141c1af888c9bf31b1c6fc895695e7429c28c8af3130e26144c58711281626349c4931113064e9e5ad8a4aa71326342aa855700aa42141768923127250fc9c3898306864cba988c5f9262132662cf8a5295e72bcc1318c6b0bf64c42579d40b214e4e24579943f1931433e4cd82cd219d32662aa85570e164e9a579c5570aaa146438582cd288a510425e8d6b0bf63b3c579938d128a20ac5bb8bfc95e7510c5798c990f8151164e08055127e42141768e88a8831c2c2fc8ecf070e510457989dd128a2d6c42c4af3859a1a0ca2187c10f922d64580885108f24b741b486db09ca2bcc6f485b2a8870b345fe889d1269510638582cd28821b4c9a354418db6196c52182570d314e269c49274a81717b4a0553898aae155438886db18ea4e242678a43041e1b4c30e89b6a70f1c442fd9386a87f17e425c8d6a9517098c1778a8aa87b3c942bd541f9c7230a2853d0a709fa017c4ca8b332491) (ReplayFast.packedGroup 6 0x1df43e58f610ef62dd406380a3003e1ce451885c502c6329a3bac1af0b52057c0438157180e30a4278877510d62db47bf80c68eeb055c04381af0b523dfc1a480c70ff61dd43ce8b771ae62ff465382d702fd057e5e3894e800b1cc4773917f000a26043418721264e2f144ba8525180a25b42f9847906c23adc04f941b053a008425c8d791f1a0ee40af835900b210f26fbd1b91355001600287538d560f0409c40058e4224bc8bf87310d5604e415384c51bee2ee400241758e72305c00e8175037900165e28f6119022c8478587210fa216a48188d73224a13c4002845701021d4c7b5819b1fca24c23a9c96911fa1d4a6fbc72117721cc4497917f225a32045908721101235cc8dc937313561d4e29282fb1bed00163908d7308a20d2400287f501561d4c3bf80eaa24b1c846b98bc51ec2320459085a908a6296c892512d8eee459c8964f7f803e3dfc1a4512d99022c845e287d1129e23e429292749b8b0d9c6e2512594621fd4a17504ba2f60312773c92f22fe2f143e88c810e622c8477350258bda35827b5c7211ea61f440cd90310b920a3c17b89069dcf502c4948a0323c649d2767c5571aaf0c3437f492f8e621aac09c89b5125e355c4588ee713622f1c7674ee78c7e3b3e8a589bc9d6b4a6c7f24d578d5604e48a589bd0e421f444da890d118a48d2497d40b13711cc675a917f0e62240446f88bf12f225c44b7897512ee25f44c08ec30a4a3414497884d2182355a497c369117e240449747319d6a45fc39889f113d247549ca8ecf11623302767c9c3123a233494789e8982b42d4773415382a615da497cbc50e424092398cecf1d6a45fc39888c71222239c4e289c1139a272431f892f085218b43178c1110b630545a44c11909a220c3468247167e14ac2948a15245a42d259fc8b11106213459f857a96930d0c214885b19021f144048a99073205cc22984e509e6397c3718c170e760b2c5188f8f003524be75a873122fe3b3c4e0892f11622d24441884d0fd627246088155257d30464e089cd0a5214ac4e489c50c7e18b44738911118e42d4346856f0c5e3c9417e8324969327244e28c11139924be4e48911118e1e9c3e2862f125e25640bc824d0c5a06f494e8a3b0e76329c00e492f933606bc2ff941d138224444639127127d1cc6767917f24921cc446788ef13be27e429290c9125e25845a48f6b068605e48254b4992c227e429290c9124223bc4678b491ed721348618f6b0c8e1914317868511f642a60a7857a9ed722c4441824d0a4a4264378868d05fa2e363178f24969309340bc87a70f8a18b46a181bd010e0074892873a925f277c4fc8525219223bc46781af125e10a457c884d110622c4861857b029e2cfc32386450c5e23ea59fc6f106361a3257cc34310b632044048c2908ae0e64040801b0e7228c40b98a98925f277c4fc8525134632dc94889468e631aac09c83c124923b3c8bf86ab02721cc44978af9167e149431f90c91692213496e8d56967f2e341c38b3e95f32c8457c8b909693216c3d38b9116923cee7b588fc96931f44292863f24e2341259fc731054e131446b893112d2093459f87eb109a220c79d860d1692148c29390a90c862854316862f0d0a397c88ad12d147542a6126868d0ade0c9c16592070dc52d26864862d0c5e306259fc17919021e9c3e28d43240a06f40438b48925f3b3c924873122fe2cfc854884d171a149431f90c9125e4b744618d56971b1cc446b8931135624bc6fe85230a4e201c4028aef153a48145c69115177142a642d8809178a1c845c89373157e37f44d59025a1523ada6fec36717012cfe76792490e6245fc35583871bfa1fac4268883196e4094292863f21924b746ab8b3f1ef622ea812c1af0e62235c498894f010e055c94985230a4e40943218a150e821ce400f80c70eea2bbc902502582ae1cc4316862f204a4afe279905785b2415a812c5270a46055c0438c1714761d0439d8247003e1a34063856b204a1dd2949c94f252302a47bdcb751ef611f279dc8830e6249947b68f3b0a4a1b2c86488d11aad37f61c381af10b62f145c88cb72522149475b863f178a1c8455f81af252637f44428f6ca5271c848939418a52324c4893894ea4933b3c8bf8eb513c6478c864892911a6280c4fa92490fd62134365912321ae39641ed83e1212d492649488d324914a3e3e88bc524eb11e4938c36923b93b3e75a917f135a26d44d889bd137218fc292890d118a3b3a924c7d10e4248d687891dd85f6471a8bfc6ab0272452e38285868e6f055ca138f25010a1cdc22a512799021ddc3e28eb096a3248c5a8911185da449a398c0150022004c39850a994f22e2a65bc4b90bfe32da811c3cf0b5d3d2e33881ef0b4e18861e786209dbb418c1e6866f057b113415e4ec5861639a26abcd0506d2213445890c30ca242646ab4eb58d5604e4740c7110b0d37e68228c169bef1f445e29031051e0a4496a84789aeb169c64d4c798bf235d257bca7b04cd1ece2598878845317d458841398272265411492488e3b061411646bda51a505409985ba845304e43d9897f1376424c11489e51402272c4ca89f711ea24b435e8075026614645168bed0432253463c89670bee0a5c4d48dc70b62043c87389fc8d7b2654a0a9270845b07740ec822d035908a609c87b312fe26ec4ca909313ca)))) (q (q (q (ReplayFast.packedGroup 6 0xeae05d81af07562e944de89e7140626ac4f88d7f109a20240998b8106c222326bfcc9109ca02dc8734ba5a61a2d26927927925861b3c5a44b6986c204cc4464b498c7e260c4c683430852330459f88b5101218b4317885116d20e621d5c737132e3e944fc89bd13ce235c47b8931140626ac4c089f1075619045a487d110120a3c2e08b8096930b343f5884d1d0a0c8471e90c121690eae16689ab06861a4c0bd8a0313ce10a449888f711ae18b45a487eb109a220c6128e8521820eac81d836517491cde7cd9279249e4b0c367873696d340ec2bd47378c7e2304470890513061cdc4c6477b930639744a944418c462da221ad303128e25e4751898e856308543714251886a00143bd8251094a1284837864924c2110490482bf225a21dc72b82b08883001425084a50882146442f88b510a235fa158c9fb134a25244b18e3106860ac472e4d7f8d962da64f087dd1c6215ea220c0050942129422493b709ca141c2848a4316d2450404d836108812da6324920f2416170c5b486cb13c21f74718857c888312942508025249a1244059805702820b149158db50fca06b485b441789b6105c283844084a310d43bd80050892094489085190aa602cc246836120de217c45887210c92170c9304c0b865e0eda19cc9e113f626944a48dd312c5094621a877b04a20afc8c586490d9627cc43b896284a33dfc21a8005053a3c842ff8fd10cee112412886a506720cbc19a848926c6371c5238a4309a21b640f482c6948f1b8c1f7914084a3001414e8f2108921aa4523855326c60a7491685091486134404e815d1016094494b81cd01c1291e22484890916441c198837d016201542838a4324ce138c12882bb266d1dee2d0877a9433021c80f487990be22c43e88d3e90bf0bec892477b886a4a0c002844910be10d48f3877b094a128443c93630a32161c91686b709ca290c26885b7101605a41768a1890f311249db850724ce1b7435b85b50656138c194924c8ef7479c00284490d52217c21a8d7f0a324d8c60584e514861344405877b05da08bc94b829f02d221e450cca19130227e44b489ab148e253a50cd125116222d43908851248e2864648931f13451dee0028c0b0ef648d62f9834f2329302e224922c90c7218c8ff4a1993ea259460589fa8ef7479c01380050892217c6bf93630a3210d428385091486499c268809d1f6a07a416280d905da027c1e0885f143244944fc8a0312d226ac3bd82911cba34d43e9522da6ca1b8c903c3c3228135fe2248489091644841948331016216d426d84e30a0e14249338d7f02ba1b7435c8f2ea3cf17d48bfcd9d22f716d43718353228136766ce8a42a2cf0ca42da51218892122424583311f2a138a883c44909120cc426d503d8462076a6bac4a1114717fc35f4435800a169c22484350d511cde1a184290c5a18bc6088c8110120e6400d912108a510d6833843519f10b7e39b92a2800b1aac09c800511460b7c4e68d7522793b860c291e685bf00149ef86ab0272001416f88a385c240f216fcd751dc21aac09c800504be0b84883833522ce0b7c07980f1262e4bac0c58d63007e0bb45cb86dd09ca473c18a912d00b610f48bd88a300f2115440e8ae1153a45fc4fc8a0313fe47fc4b4517f8a4a44928bdc0350d761ae41dc92992821459e35581391efe0012883c6ab027200141708d751dc2441c16f8b9709a63462896c9df27c6278a892c6490de10b7e12f8a87058e00fc01d92eb05bd441e35581391eff0b8412f8f7f23cd3e8e0ab894e9aeb1aac09c800504be35d27bfc181272d3b86355813910be0012497c1870b6d217e12f82e1172e142442f93168e6316ec05b85b6800b1aac09c914b000a273439886ab0272502c89e859f20ce161c36c8a4303da4a8c94f873789aa0b12002c7310d5604e4497800512f2452c355813913f23b8431a940b0c92167c30c861b078e07b439b4ee193be27e4a0589f50a4a432449088ef119e2f1c17d88b1116a22dc3e287d1178a214439a9031051e0a44861904501561d14770819d0e453b8649088cf0e8a23bc47d8f25169615cc3918eaf063a4172757c4e51ff1001639886ab02721dec0024bcd85ae3c923cecbdd1dc21d423bdc6352816452c3ce8a030ef619223ced14b0c6a49943bdc59f0c32186c19581ed14a91d4e2cf85f31a351cde8a09286800b00143a9415f9f4607ca002c6ab0272452c00288b10f3a1cc40af80051162220c39b877b08524d24346824d12d11cde0af8005116224bc39886ab02721dec4588bc712d2093447b88d71356220c42687eb0d1a3abc4a78bcd02ae15ac6fb8d450e6d3abe441824d0d1a1fac61985f30176465419e835922821b8c5218eaf03f215bc6fb83271ed70b647924eaf9106093434684271eda066c8648ee708a620744118a9d144a2cdc6b982931d5e05d2773c84d0fd613942b886e30596441a0afc6ab0272452c0af4df785ee091c192415f82be0014458879d978e26023bdd40b1406478c89186f082bf1cc449780051106057c355813922961dea3bac4290ee91dee3bd92f910391dee785934906ce0e1c5dc886b10da20343c887d71ed23014818852328160eae49888f711ae280c85a83aa82bf1aac09c8731125e0014458815f22962f1c6fb4775a16a1a320afc1af2296057c04381570eea20744138a9d16b2) (ReplayFast.packedGroup 6 0x17a42ed85e706c20cc477b84e5108e49744de42df85be2d12694c05f186e0ad42a985431e42015c28c867d160e17441b08375066206a477b8d9d09ca211c4e689e7140634a44d548478d96271c42386e189aa26da164c47913910ad6790805f0d52015415a856507024a148f486e110160b1452182c922811b86268922c856b1c4c27e86e122820ad4164c3c309c1057e0af82c899f308cc11b85d0986f017c790805b267a104420a85cf0bd206a25e3c9c314c62512546c9cd14c6253a15dc97d137227b44a5896515f6269a0f4cc371379017e02f8e8103d2476415d4039a49200e430b85d085772a340f48f21089a470435482bb09c633e41988bc7047a08e42eb51c1889a1aa415d84e319f20cc458341e99d0207a28b6c331249113564f089fb24e227aa20bc37f14390dc6641804083d33c840f491c1089245b41b88383091212842d2841686e3169422482df06e20e0493484d5160d47062248ad589ba0dc61c0924c83d33c842d2927309ca3c840f4805b00b249d42f380690cd648240c8920b0a12290c0d4815d15aa1aa427191c104be35e41b8833d250e26f44e6894f08a602a498952878d9626dc4f089c705f625ec4918948a5070934422527583d245b493984179e42016c02c850714860d7c56a93cb06fe2ce420b527383d2499e02d8059089a2ce426d501f937a26ac4c08969129e2bec4f84b078ba6173c11d867c95f317a40d385d283d307a4546c5a51e4107a657c8f21151a290c56a86a903d2179c1ba908e83d32a3416f8f2114862b54284850722da2be48a0901f013a009c1af81e909aa0cc42d784e300ae47040ae86dd0d6e036481991cf057e188c58389e289ab290c56a82df067613544058bc78cfa48ba0f4ca8d05be3c845218ad50d5245b457c92b50a0e45045e385af03d2499c98085d0a4cf07a49a9525da7ca27c2546c44d15192be679085a515f23c842f4925d05be0dd45e385d3034e16ba16fc5072282290c0f682dea4bb49747904abb8a4a2aea546c6a9151a1b8a57ccf210b4a3c842f4916d24ba141c521835f15aa1aa412f8cf915f22f1e521833109aa173c405867c95f33c842f481af0b5e0cec0d383610ba218d457c89c913c6478c5018abb95762f1a57cd1cd24ce4ba415f8623136e27844e388f113fe26947188bc715f222c2933c7c70f822f745ac92670c4626dc4f0927197022692933c9c313e2475423c525d8bd2113426d84dd066203cc924c5d31226173a905c40f0816173a904c5d10826174a8fac59d1b3a11348fc84daa3cf167468d517f9b3a1b8c9a185b4a2db3c842ed916d22fe3c842ed859d14862b54354918b8b6a0ca4847517f8b3a45ea8b6cf210bb616748bf4a8985362a228a5c4e3057644b62d086a8a24b04dc2cc50e787860fba871cd15221d0d3e2d0834f06e142de0d69176a0bf270c4d089e925ca257a819d35b13d5407e12f8b4d058203c497593169fd707a48f84f21a0660012709c2310456186a6cdc59f254535b625b8fd10c0a1afa5b4c03f14a9224e14e8db280bf1c4c2c34005800a07d42a8914b00bd1cb646888f1124a28f234ec8cd11da247451e4677a80e262a0fac1f527be001433b805f0a9e07d438888930db6141c521925d087217ec36e82130d3a18d491f8c6b060a263a26fc4df058d19de74081f4899b1a8434b823104b10eae0598d6c84a30b2c3494203810e031a0fac251075607d48968203132e3e944fc8a0312d2417c4a74203875607d4128805f0a323fac45888b70fa21cd435e82030c7e1b3c18242b187720edc1f4843c8407277c981896122a6251a0fac3ab04a2001425281f5056248fc50184cd05361b140998202856307d400284a50756094402f85191fd622c43e882b122da0a6c36286770d7b4acc4c946779fd622dc39a88b10e421f4422486bd0c7e0c149b886770c46480a35ed30312c2263c1268e13064a027c0a4848d074a037a33bcb69171d0c1643b89528563094402f85191fd622c439081f5075600142f99273276a0ac4635930927de47fc4a942b18a9e167c5d893310312133c15841f5800a12941d5825103ea48fc50184cd05361b14302859f0d7907d61d5825100be146400281f50c0a0c142d8c29b1e410c167f588b10fa23bec42d830526da0d0c63592390b5907d612883ab00be14647f588b10fa23bec4598d350e42371c00284a50622154c396829b0d8a04cc6cd85b1276a19dc324924708521a3412086e3260e0b9c0fa83ee8e5b09441d5805f0a323fac45887d11df622d44288721004e00149da9305203e324427284a50e5a4fec35c86daa03f31ac8714305936a0c149cf472d88523244272857b0292038404e843582361b8a1d5c25100be14640028449075612845aa8f7f23ea2fac7f588b1116e1f143e887210e6a42dc80f8435171e0d84396848ca16f262c4d8894312ea0b345fe501f860a24f44b78eff13093fae9628cc09eff17fc6bfc29d1e412e962d6833d21cd2d262fa82990e390eae12883ab24351cde7f5898287570944a0482510e6e0eac02f81af0a322d244cb8fa513f226f446b88f71262280c4a789ab13e2055c214857b109a21543e888090e6a0a445c08323064a18b4052836505a242d254fc9971f4a2a7c4de47378bea4fea1d5c25100be371c0d78519000a02ec252829d1e4236cc1d5873720dd)) (q (ReplayFast.packedGroup 6 0x15440f0806f250a11142819225202a12bc92a92a5078e4c1c03c82e513ca26544e582a912990b96356889916da4f0c9558a4e83c34ad403781e1176e0d5c281930683c32edc17281e1088a140c26e87991206111428190150b4a316a5dbcbb703c21114281923a976f07840378503155d240e9e48902955f11145578384974b0c2c0bb44cf9fd6411a172cbb705c90e862dd816916050b9628182e500dd07865d290a500de2e941ad844507420784662919087432e94222806f1d9a12bc1ad8efd20250786267806f06b616842da83a103c13316037835b088a12bc23784cf0aae154494285a1141207842fb83a5198a49ca856c59d0d514296037835b0b424c9277ed0bf0dc52e9694292130a062e9261ac5a51df92e96037834d088a01bc61a8ba50aa2404c40980790d6a22645b6938326d24f0c897862313c60aa44a54c5b98b61aa21eec3dd07ae15ca77ec37506752f1e9ac8bc69d4f2c2c3714c35974a155c956806f202610d461a4e678b4a1aa261ac44508d642b48094ba580de2e5c172c6e322820b8c17283572149293e4ba8971268a24da511c9831772261a481c13d0e0520fe0c38e74870b1114753406f870a4df403745af8a0215062818a22870b4eb494285510a8216bc2aa83850a3201bc41f89a913ca27dc4e58a0106ce10a45278391067a223241fc5030db6140c2a08dc7250a15442d785570aaa14640378445089e131437992551cce30d419e8efd065620fc952932b09821ab4448888f16e2289494f89a1174a05a430c86a512063bea94fc6ad112e2f749b9889910a222445b88245118e239c4e080551392270c648821908522e941f083910af6081c1b2806c907f23bc49089a3138a277c4fa8055043220fa77ec0b7282920fe2148b7d0d5a225c44c8bdd10a20e4477e857b06c6053c41f4e6780de4a142d785190aa215542ab854124aa0f3c281932b0982113c2818445254a405419e80bb1cce4a7c4d388e31212266c4cf896d1306015435682cd0432223c44c942d1daa2d644288f3d1da602343b087410c820da486c529f889e140c22292a5202a0cf405d929f1ccd20fe395883f07c213da94fc6ad112e2f749b9889b0e6a223c512889116ee4ba412289c11392261c4b88c6708523a1417782cd25ed399e4778921134627144ef89f512f2263c02a8429059a1ac410c8b7d285a3b5444b888f02122f745ac83911da60d8c73352559e9628b2883c18103ad01be95a806e9dd72724634894a96732d6468441dd84ae06040ee406f8a064eb4222806f09b60cc426e9107250a111403784db0b5e2ce403a8eeb240f0cac8ca51fd80821b8c10a85b69dd70cac8fe4b3980de3bac2228b38a20f441c24884991f293bae775844500de136c195805724aa199c88fc30b0e053bae02d843f088a01bc26d832b00ae481c92a4b65a2f227d2138c14f216901be9d685031dd62d9494285510a8216bc88f84c1253e0cf403789a9139627f44f28a0104e227da037d2850aa215045b28eeb223e130494f833d0b5e4f1c36989f3138e26944f08e3100dd4a7e2228c352026024c2d091c29dd72d942a08dc7253d2d962818b650aae3bac956d223237947f661a92130d5a4f1c44b8a73255647f25b2c50316ca0cbc775c5af250a15042a88445202601e49098c350d5a224444b8b7714e63bac8fe4b65a55a2d948de92d581e244fa5b2c5af0aa215541c28541250a111480a92250982024c516833b09b20f0c40580408b5f140c5b28551088a13742d784db0656495409d838116314b1692f91b696cb4ad4281928516ca16bc22284db065630d422292bf8b4a29fa80cc13d09c616941989018a56b1c246244b65a75a2d9270cc4231c312d962818b64a38b19d40d385a50ba12d962d28b650aae15542d78445249245b419491c496cb140c51685a50a8216bc94284450d522d9495d860b06aa30d41304b65888a0ca419891c4882f169420b80548b5f140c63985af016e2d9474084450b4a105c02a80f30a0613725b2cb650a82371c281929f86aa481e3719207148d2d962d780b7145a4a142a085030b5e182c6e385a525760cc452345af96ca4a7c740832b0b5d4a7e5b285550aae0ca42d29248986f01542d28c3696cb2d9474084450a062ce626e84db01e62ce25b2c5550aae4a7c330870716c94ace0d391a2a53f140c2ab85411b8e16948b68a46a53b27bc4d08b7d13b94a6617789388b5f169461b85aea52f05541914b6596ca015216ec25f24b60b7410682c6a527055c4a252918ce64882702c70b1c09398e2ce8e62a4e749cc503528f92ba32444aa528782ae24e2942c705189149d62588892a4e7057408a811908d940f61308dbc92270154489903ca4e312b45aa526999d215ea92ec4b11fa1480614c9200861f0c3c37c813d270a138a926d321131d482e25688a2958717cc56150cd8cda43328b6d20b22d934a65a28d290e0a3b3a917c7052299482614d889e9a532d1469485551e421c1402a91d9861645328e0c67506ea3532694cf21168a3a0469480549d030c2c7364d299e422d143398a58986f19cc1bf85ce968b3c842d2805e819b1a8c1bd84a11816123436280cd0045211e259835f8e261afa16fc3ed06bd017e740805e856b104420a85ce80bf11347908c3700be146468c82b500ae150c2a980f3028a0b7c33e8d29245e) (ReplayFast.packedGroup 6 0x45c0b286ad111e2d6428c847906c211342ab8555217e167492480b7067618541e1930684e309c42bd50e78eb2262a85fc6d3244d1366369898a83c716742ee8375249105d60c885d723460cc401392a501b1059612f84d8822f045c0b2817513fa27940f1897ea15716848bd41e3940227dc31b806f137614642a889cb125a23d446a8387043234147da8aef1cde16a40f1847d105e20cc53987d7146a3a4e1b48fa1034240c43fa8907285e3a4a0f1c5a915de18dc6828369125a23d446a821914f202b40558a35120e2854435886d0fee21443eb942f1bf2114c0f18e5e9f6b18dc6828369125a235441588651dcf429c23e41758aa2059428c817513c627244fd897d13ea1ac44488897111e22645398a2516b2214423c847d0aa227241b4806f11a623cc49489b90432146453c8df90c2217126fcc36915de432481880ab120e28540b3816f1cbe28ec51bc3d90ae505d62a88a3702ea371e4e38d9f8da6261a64ccc8913e505d651b816500de249c28c86ad1122225c447889915de29cc5ac8851164211e47b092dd144a05d44f993bd132105d628c8b5908fa05d4644c6d3131d249e4938984946f15440b285190d5a225c447889914e62d6442892dd146e22fc201897912e243dc86c4a7786d243d251bc06f0a321544356889910a24b7444d8735111e2d644488aef02ca28dc4db89e1138e27cc785847908fa0da42a889c711e2234403789b7054e086437384c516ee1d7c3ae804f284e04b42788df8946f01bc28c85510d5a226442892dd112e29cc69a889116ee2bbc5af84c5022e0e1c0b282d30b52086453b8a37138a231c47389c1279e28d453790c1191210842b98c990af532261b587ff10061fdc395942f029e114c773857a946f059428c811714ee1ab444c885125ba223c5ac889714e622445778b2108f211f451b8a770d5a2244577888f16b2146423e84791642226442892dd112e29cc0ba86ad11222bbc785888f16b2146423e8f611642226442892dd11361cd444b8d3516ee0e1c6448d9f084218ec5a5857319331a34976831d09e232626cfc6ad1122223c5ac847d11361cd444c8851144a225c69a8b7715de3224210863b1696350e346831b051d322623c8f61164208641b687ff10061caca13812d208a397a51bc9df277228da53bc06f0a321ab444c885125ba223c5ac889714e6154446289ad14ee26d2169cc1925fa33ac356889910a24b744488b7715de202c4db88d111e20b4c4f0480b8c46202a60cc6ad1132214496e888f16b2289444b8a7311222bbc10c8c19137223cc46989e3139227ec4be89ed13ea3c2c6f48abf0c56305c8188740983333ac15386ad1132214496e889115de1b9c64489b711a227844f58f0b0c5e37a460c4c898d5a226442892dd111e2d6444b8a730c4623344e189e914ef11e4164c47d02eb4ee451a4165822e19d40b2817513fa28044bf8995059a188c4f78dd50322069c4b382ef250505d60b2811700de1544164817490171b4c4c6417582ea4bf21d4c6d3132505d628c86ad1132214496e8675199e474453b86ad11222ddc577817511a223c4169c9eb13220ebc78582cd02e605ec6f48c1719123b520bac6ad111e2d6410c82d30bd6069c0ba42d391361cd444b8d3511222ddc31188cd11da26344af90c91d0a0b4c9ce8f250c76359a0b2c1170592059490942c98bba47020b2c06f0cea045c1c38551043214643568891111e22645778b7716b2214496e8165137223cc46989e313f625f44f682c91bd23c2c3158361075217545e3896482cb01bc28c85510d5a226442892dd111e2d644488b770cea045c4058ccf23a205944e3897b13d611e41b085d512c62f1e2f590408bab05e46a1845115ad05960b291c082eb17541b084791ee9059603785190aa2333c27984f10cea0e1c2f581650d5a223c5ac8897166e22445778f750c462fbc23c88ed12ee257c96c845706c230a40ba80810b4a175c0c88a3102d606da0b2c30b089a19d419e81651ccd202e08b8675061601bc957833d02ca13662268e6682cb11343528375186a175c26c83c304664504162411780de154428c880b022e04e4356888f16b24e2c8f94117901601bc2a88519022e13945e3859d09ca113428c85091f6a1aa46e380b702ca16ec4d48a0113ca25fc4ca816919220b346cf884c9b8f16748e2918a82cb01bc2a88557097614642ef86ad004e223c44c889b16b2214439a82a1140e48dc92082ef02ca4a3a5e3d21307131ab4957888f11322d644288a330ae638c45e389a707120b225e3c62325390aee9a589b8822f371c33a81170b3a459c2e741178aa247142ab880b00de009c25d82a1022e281c15d9033178e1f5c311889b23d9045e0ae81170dc52f1e15d90330c462f1a6e3c44d1016371c2ce8a7e9b8f155c22686751016182c0d38e670d4a175c198922309c1202e185880b089a371c916480b948613444054dc79b8e1b8c8a0832f21cd42968f9938d24c2188c60289a6a08f26b44dc89991b6e26d27f5c9df133e30144e04f8b83ae0644617425784ae085a79dc021215533e61868702998b12bc7c54c5b8042075a5dbc5e31f11293e33085e30ba9240e79d890080df4eb495a806e8f3333e430d41e18ce2186a037c06f069a140c0f042e5854607520f0c2e503c2111426d83c7260e0b94557806e85cb))) (q (q (ReplayFast.packedGroup 6 0x3ac3a588ff12c9433e35688971a6a3db4539888f16b23d844488aef164216a410c8bb9157e0f04853c5270e5628543fd942f1a4615ac9768e5ea14b086449089f313be27d44bc85270a463c2c77389a30aa22584842cd670c4e3c92773c6250ee9306671e82c90d5a223c5ac8f6111222bbc590889910a2289444b8a730f9a0c2c08b911f046e16846b186351e96086423e847925ba30648188d7325a53066356888f144a277c4fa897920621ab444c8851218227cc4488aef1642225c69a8b7704323b9c2a8896114931a047928d668f9b0b241858f4b1c7a01bc10c84c50d5a224444b888f15de29cc5ac8b211ec2421431a82371ac61f3460c8abf149240ce49289e113f627ac4bd8527240a2852524c6ad112e29cc4488aef1642223c5ac8f61183217145dc85c316ee292429390a5125240ca852c6ad112e34d47b68477111e2d647b0889115de2c8451286231d2625da524ca4913c5306649089f313d218a460c50858616419608b8702a06727b44be8f499e164bba60cc9f313be27a44bc85270a4618ac7858a3c8f9b11d460c47018e0e1f3438042c980de26ec71e8f49130a26c41648523121a23944da88c51fd71ab44478a251f613df61f1919e9e9301bc71e89b51376045c7a5830b0e023d248e744cf899e2e945214f4980de3d2c4db830b0e0226e431b86ad154e225c4cc8a730b8a168494d85518bee45fa164c2c91c7a01bc4da89bb08ea08642a842c99c7a01bc4da89bb022e0c2c38089b91e9626dc31b8add06161c044dc890d118a26ec3568897111e29cc5ac82c88e03199c38387009c7b19d408b8e6d0472015c7408c649c13224444d8aef0e6a37a46dfc1051b7136b629185270d622244447889b15de1e545128b590e6a2c847b0810503321d1c50a87410f0603a46d6828f03f631a46df8c1683f70b3c19081fb055536fe3a387670d6222445bb84f11802285c0458163184536e60cc90b514760b3c1904dad8d6222445778993131a37a47a44d51859e28ea632c5a50bae30b62268331159128b639e824d1ef9045e08b8a2c9843168c2f490cc978f1ab44478b59112e29cc55f847d1b7e16ca2a8c55113592ede1658b0c95e741945d8491b802a0b3478d905d0f41155e00a93bd13bd1556470898f130e11e423e83691aa115464c28463921a231417786b5111e28945ac828f0522068405580ad18590e7e1678f24847f254c91c8fce822f36e403781170cce08fc7908af30e1617843e6423f822e08fc7c486670e0e1a64117908484ab1b4c4c2423f822e155c2aa823f0bb2167401c9084847f045c849811708c62edc48d823f04aa4b5c36989fd12f638244b14255932a25ac91c8b0d059631d211fc66704aa069c5e3823f03ae0e7c34d423f8cce36d411f86f70d31118e08b8463123601bc6108c650542154436990329ae3433c4b84551804e154403784bb0aae281c0ae81151b5a45ba632c995131a260c91c8a7c984326ec4c289b312de38244ab491b86164212231c5e5238905965f68934822f045c231806f1a52059497e446380de3c842ab85550bb6167401c922e82cb045c23189eb00de34a44c88f2102ca258c48d8c2112f5246e12682cd02f24574176922e88c7045c0378d29101505d68b38e1082cb17a48e2411782ca154403781750272113408b921303c7097c89641758aa2059408b806f0a3205d40f189c5118e244447389ad1382271c4e493cf0d5a225c44c8d3514e62144537827113361ab444b8a7311222bbc99c81850bee35c4231876398ca114a138d0c1085238f4824836504e1078e08b81750b520594131806f043214640f189b70d5a23c449289e10ec627ca0f1c1750b52059408b826300de086428c81e3137224a447989e313ea1ab43b1c897111e22645398b5910a22afc23e8c05218216ce356889910a2223c5ac8c57015a02ac50a87630fee022c5f483dd0691078e2a881650b661464356888f16b2226442892dd11222bbc590889714e605d408b82191fd61ab44478b5908fa22445778b21112e29cc0f183870d5a223c5ac88971a6a277c97a90a5084218ec6b3868d12c209040c285f7052e246a852c6ad111e2d6423e80ad1ec211e480787509fd711e423e8feb015a078c773d0c1134638f41b191988b6705940378519136a18dc56e83690d5a24344628897111e29cc5ac8ee682eb15447ba806f0a320594356889910a24b744478b59112e29cc4488aef239e2c8423e8f6102ea27ec4f089f313d6430455f8de91b7d05d60b2806f0aa21ab44478b590a32045c8e7889115de2c840ba83871132214496e889714e642944f189f513da2afc31485b3172e0ea2852c16500de1ab44478b590a32473c23e889115de2c8444c885125ba225c539862303c627a230ac98f03c72afc85341758d5a223c5ac90a482cb045c0b28175132a280430a806f0aa2272c4f285570aaa14642ce81e3097626a422684290d520bbc5f6894d225e259c013824d21ea05242bd8f47064944be2ef91c4a1eb02e406c8273140d18569098175822e059433a85510a321ab44478a2516b205d44e3899108f20d84177828f032216942eb4175822e05941d4811702ca19d403785510aae155428c86ad111e226451288510c2a27044c38f750b3a078c25d899b089a2df421484e50af605240ab82ef017224fc0ba828e8c2b) (ReplayFast.packedGroup 6 0xd0c4f742318d5a224444b889911362bbc5ee88510e6a38042be8df708523c94785896c843726c450f89dc805f00bc08b806f1e4219d452c402f805e045c10d89cb046208dc3388c2c846f00bc11881170592086c4e59213046e01d422480570b4247e4564423780ae1f32118c06f005e26ec08b84cf12fe086c1858703046208dc74089f71e9627f44e58449059228044f288f511aa086402b887b0f8e213c73e891b0f724f1401f82e3042e26a48a18183085213944b38f431c51246e5008f4b242121ee08b8e81005e086c1858703046208dc4fb8f4b13fa272c1648a0114e621ec8ff89670f720b8c5eb42718b3a389a017c02f022e0b241388671123630b692f8ce29237045c01782c904e2086c037891b00ea3fa44d689c11392261c4e189c50d5a225c177888f144a0a3c6168edf12b22f7486e822f24a631544cd842917020d0c1cc8a7d0b82005c0b48f8a98ab0cac1f18f7d18fe0ec2616c05718592d964b68b8112ed2a464c2898b131a2e044c142c99a7a0b22138c02f25fa00bc138811700ae2a444c886ad05de223c5128291013e30b45694a918d6200bc138891b022e2d943698a91131d2d9644b8a7305da1c0c177863500ea112402b805b131e29bc804836112a62b4c24480b3019e03444894adb85de262a548c897111e29cc5128a6f05220d8462a491b805e015c08b87cd9cda19d411c8c6484e300bc10d8dc6805f1f3401781171d020b2418580570d62225c53982710892338c11b823110f616849e287b9007e0b8c8a1821709ca060c30488cb9a5e16d243dc30b19c618d402d81171e96112474080570b860d84569848921f202cc30080cf01a2327448989631cae2b6a138c117099e00bc10d8e8105921f341e086b1113221444478a25112e29cc69a889116ee3d2c10c88c71222239c4e3897113924f3c2e193391cfa188c4e185a10aa2266c21482710c4a0d949768f991d663b9a3e6c1171d020b241858f4b043627144ef8ce30d6218d411b8231112e34d422489f313ea015c5b293c513461ee472e82e3042e060c4b047b9948647c2017c06f022e133c74082c91e96086c4d889ad136a26dc4b789b908921ab431b889714e6170c1b08ad3013e18dc356889714e6170c1b0889b0e6a2264428888f144a34d44488b7711ca2434462821900ae43e4804829113320be41b287411dce1ee4017471d80421c72380cc9f0b820a4a30ac87b0ca9155e8538a768aab16dc0c1804085a7149c806421b822e38f410d82c98cce3e24380421b8f9a0b4c7f492fd00de11d471e87cd02720b4c2aa811700ea32643568891111e2ddc512821b0da60b240b483af030a480a164c2c9022e16f419e832b1a461394548421b80de11d471e82c902721ab44478b591ec222445778b21112e29cc69a85a90432241410d8991070e18dc55f90a70c2a11f22aac47500de04e408b807513161ab44488897111e2ddc5398a250aaa50545d88e4112e915564ef89e31316246446589e10aae29ba169c2c91c7a11d403787cd0272086437384c50d5a22444478aef144a2d645908f61178e0b4c49489f513261d646d68a7708f10b4e26286e7043201bc23a8e3d05921f3409c8bc70d5a226c39a889910a2225c69a82d300ce018c7b689050afa0bbc8d242d3898a086403784751c7a0b243e6811700ea04e416986e7178e183448d8d070d5a223c5ac8f6111222bbc5908a250aaa149c291804f0eba36b62918fb08aab1314373821900de11d471e82c902721834356888f16b23d844488aef164228942aa4d078d5a223c5ac8f6111361cd451288971a6a22445778921131e27a46f482ef18d21d641488947032202b40558dad08f23064210836307fe359c34689a312c20904010829703b530665908dbf14292f1e356888f16b23d844488aef1642289444b8a7313be24644c5855708f2327c55f93a292371ab44488aef1642226c39a889910a2223c5ac8a2516ee20a448d8bc71832018c4808c251209306629185270d5a223c5ac8f6111222bbc590804f142a1d7460c8d0712ed3066356888f144a22445bb8c23040e3a5c0d08758978f3d8423a92dd0aab11e49de855492371ab4447889115de2c8444d8735144a225c5398919131625d42ab82ef0b861a1c9bf482993be263c4bc82ef0eb20b344148dad123611e2169c7cd25fa38f4037847505921f3409c86ad111e2d647b0889714e62f744488aef0432131499a8abf183224944f0899113d637a46fe82d3178e149c50a889115de2c84683c2ef1c112f1e1318925111e2d647b0889115de2c8444c8851043243045e342d388ea1ab444b8a73111e2d6455f8f6111222bbc590821920660b4a60cd0bf0f9b0b2471e81171e961f344f28a0113fa39bc2d084cf13ee3d2c4fe8475043230642938d0712ce3ed443291fe9f6b25fc4b388f511aa2bbc5bb8f0b1c53093431b91ff0d021c8479293da9a0f27f40d78551021e26a260cc5a1099e25fc7a589fd0c6e24b447a88d5043234146838fb521920da44d48b770aa2259c60c8a1523fe1a044358f251cbe38a260cd03114ea47fa267c25f05c2133a3e6c7cd0616045c88f82370b42358c31a82c91e960a9c71e8219098a1ab44488897111e226c5778d3514e62d645908f6118324294867892913c625f429385230b8a2ee478587470b86269c3c184770aa2)) (q (ReplayFast.packedGroup 6 0x29e474944bb8c6e4cd21d7c6b111361cd44478a250332188c68989e8873f1a0c16fc67b19f20152164c169036d045600a801108fe239a077c115022e34f497e80ef13fa04545ca41f78e8228c4055909481df04540fb8117005e34f49488055073e0ebc17786b1111e28943ac8191059218d4077841725e21ac44478a250eb2226c39a88971a6a2244577812105bd03be358889b0e6a048407784bb0d62223c512875911361cd444b8d3511222bbc16fc1050da60b7a25dc9751e3625721d7c02f022a045c9488055024226444c388e11182262c1cf86b111361cd44478a25112e34d44488aef03ee12ec082828f03220ebc20b8953032e0b2431a90848593113416443af8d62223c512828f1122226c39a8121120a23844608b5916ee25ac077904512a6065c0c983af1a9e3a5a25dc1211322238446088971a6a167417682f70e0618d41d7841712a6359c3bd86270bba16d4792833d25b5105e2ce91b0875f048447088c1112e34d44488b7715de25ac78580ef1492254a077c59d0bbe367454780ef1d4e47f21cfc06f022a249a164c02f022e1c0c8d1901883ef045408b8d3d25fa07dc90842318a4611e20fbc06f022a045c9488d3d005e07dc66780550242202c478892513c2271c4c889eb05de1ac44488897111e226c5778d3517ba28945ac87351bd20a3c8c08105032208c416489a505be00842f5829722ed0b7e17788f111a2258c9e68e15032e0e7a118c2ef1b26353c60c41f780de045c948802f03ee33ac4058991059a4cfc2f586b111222ddc44d8735111e2894118880b132246041d7937f051e00840b4824121f50a8600a8011193e239a0fbc055024207dc118c2ef27cd07de6678a33239a1ac444b8bdd1c02226c39a889115de066440589c7132213544f589a526fe0d8c6f482471831045608b8d3d005e01bc11882ed061a0b7c2c3859d0dea01548a283f1082e1f8c1508115097607dc4dc89e3139225f4491894a897727943e689ba822b009c25d8a0702ba045405c85908fc7113468c41f789760a843588891112e223c44d8b771a6a289439a87e3033222f446888f113c2271c4b1897b20620a3c86b819703ed22f6358889b0e6a224457782a7033222f445f8be512a122f6358889b0e6a066444c8b6d112e34d44488aef004e22f4024863d048e1a3419083250206189431382cb02921b8c50384e5248628ec3c58ac917af10a40ab893a9593301c0ac48bd8d62226c39a819911322db44478a25112e2f744488b7715de009c1e08e01117a093470a832502060b5c0a4814f140e28549218625147522f60cc895912aa22f40829031142a411472f8a3b102f0cfc69147e3918a243447289b1135a26dc9a5896f12ae359c81f90310c7a1a042eac6251479105e2ef91f485bf01bc01781171a7a08c4176830d05be473c1c382a71592105c49488f311a6278c50089fb13da259473486ad07e2224444d8aef0e6a18a40828c550d5a2244314889910a2223c5128b770c560a3c2ea8197102d105e20b81171a7a08c418682df159201bc01782ed239e0a9c3f1826317ae27bc48e89eb119a257c356889111362bbc39a8be5820a3854312862718392f5e780826305da0a9c3568891112e226c5778d350e6a3db473483f10c46234447889e112c618b4082862f17ad1f8e08b8d3d04620c3416f8ac9082e0bb47ba8be513de23b44ee88cd12be25dc356903f1122225c4478b771a6a28943408d67051e40c43f14be59e02105c08b8d3d04620c3416f8ac900de0bb48e78f750d5a2f944488897111e2bbc69a8a2516b2474467582d31ec2188c785933f12c64f3414782d70fc7065c7924417822e34f43f1841698ab18ac5ebce83183a090c19047e3a42208c418682df159200bc17682a70d5a223c44d8b590e6a2f5c1318c5500aa270c48e88ed13d627744af92d907e20b4c31e8e150206013c3f1862705b531565eb8263022e34f4118830d05be2b2403782ed239e1ab444d873511222bbc153862311a224944f08963020a38546f4862f18392f5e08b8d3d04620c3416f8ac900de00bc17691cf0d5a223c5128897166e22445bb890323a22f5c02a89c311da27ac466895f12ee0fc4818863d0d0207dc1474bd78d5a226c39a888f144a224457782ed1cd20fc431189c7267e25ec082903105ae18b46c9872c959300bc2f58c3694f740ec1cc4a1f868629f45f4816900f23aa248dc34317d121ee754828100f20a5c9a2893c85bf113416f47cd939625fc491894c882f183c4fd42df805e045c118830d1cd201bc93382df082d08c62268230899f188c4d242c99eda2eb45c0877506c63dd2118c23105920e262ee91e6859308c408b87030c6a1bfc1538d3d00de00bc37384c5059203cc2d284dd09c62d0c19884e50db2290c35482c503f2077c26785eb07124abc8e7892911e6234c50089ed12ca25f43568c01068a29ec74a80891122305c7278a30899f31548474389870e4abc8e79211001a1ab460088971a6a3db41ef8ceb011200cc60b87fb0692188c3af42c98ce60152118c1170e0619cc31a86ff1a7a00bc118859d00aa03cc26e84e30f720cac36c85bb041a0b12118c117005e01bc02a80f309ba2d0c2728a4303f24abc11889b927aa27b2118d2af043600340908ccf046e1ab41c4888f144a08c40a4856f028e3fd467d42379352) (ReplayFast.packedGroup 6 0x333a075c0eb03c6045c03780f5258a04e21cfc39f13dd0ebe5778b7715ee114a1a7c64326dd0956337922083f726c44b78eff127903d60f180eb022e497c07a811701d6078c03786ad112e4b144e28a73135a1c0c31a85c306c207ea07ac0eb022e078c1d7866900ea4fec075811724620ebc33481e309760a8403a860d0dce131407a41fb86063a9444640f58d5a22445778b2101ea09544478b5905a6226c39a8a2516ee0bbc3ac8199069e13540ce81fa89ab27d4683882884ab1ab44478b5905a62894482898f0462095468944bb80de1ab444b8a730cd218d4462890d11ca26144da85c306d23faa1d7c1e301d6045c92f906481eb1ab44478a2501ea277a1d4c56f0d190e7e9cc80b714550d3e356888f16b208c44488aef16423faa15ed2391e81095617782f7190903d656d80f5178d07ee5778b211242277c4c782ef13d22bbc08287951bd20a440558725021e1e0c07481fa83ef3b7402a830d20c6408a0f1c0eb005e045c0f1866f2045078e08b802f19f21c0c02a83cd0579043e3a28c170e4607dc0558f9081eb068c14740ef841a07ca075c0ef00de03ac09c80f52722280207dcecf1f4d03d608b802f01de03ac03781390d060b7c1f889cb13ee27f44f2892d11ea235407a87cf1056219444082d323fe259c087897f05c2097c0f180fb23a6471c6d78f80821f27f44fb89e500de26ec1698117005e1a0c16f83f1125a23d446a810f104e1f2c73e81e38c4e19342ea410f87e23c2c31b84d5238d03d61f8806f027227dc4e58aef01ea078c4178833178a29cc39a884d054e01bc4dd89e511ea2354087864d0a4e053c17c90c10fbd078e4fb89e505a6043e03789bb13ca24b447a88d5021e1f4c53986271b6e19343a88a150ff2397c311859082e3061414b8280821f25fc49688d50c4627bc08782ed238d043e5a181e309a62e5a07acaef07e227dc31b89cb00de26ec4f2892d11ea235407a882f106629cc3eb862714de19346b99031120e2ad450a40f5939601bc4dd8aef13ca0fc44fb88f51eb603d4087834f135103d60cd91ff14ea3c2c31b8a35051e1c8444184d481d703bc037802f022e0e7c07589b711a224944f089fb21263e24358897b11222bbc5bb8f0b272205c407a89ea81d70e7c07589c92722367a075c39f01de03ac08b807504aa00bc26c8c890d62224444b888f15de2ddc5398b591642045416983a921261b4c482896b02e239f4977898c82e3424c383940d0d4641ac18786fa81d700bc077839f075e09541e086b1111e2d6408a86b1112e29cc32686b1111e2d6411882d311222bbc590889b144a225c539806f02e2171464e939115de0a9c262892912ca285453c8a1b0f020a4417680eb12fa097c1708d63168636bc30340eb9e1603ac3a54171a72224a425d86b1111e2d6411882d311222bbc590889910a2289444b8a7311361c043088a79015602a43a087611642171c1b38477120e43043ad808b02e216ca25dc6b1111e2d6411882d311222bbc590889b0e6a22644288a25112e29cc5bb87010c2212ec0d0828b208a3a5a25dcaef1642171c23b8df8875f4e444fa425580de26e49c88254873f03bc1cf88d111e224944f089c713e61ac44478b5904620ebc7f5899084630da411843af854e1ac44478a2513e6278437384c5075e118e0d182f7051d0ebe4478b5905a624944788c84873f03bc037839f1b3e0ebc15084d919121ab444b8d350c6e3db44478b5914e62afc51a8aa711222bbc59081a314f212ec23e43af918a243447289b1136a26147f5804d0a46118a1cfc68301de01bc0178117073e231c48888e7135a27049e789c50d5a225c44c900914e62db44ac8a350346189c16f83f1075e25c412f82e1231a0614754828100f20a5c49f81570182029450a8e5f18010ebe34193cf138a270403789ad0d5a225c3138a731ae6239c48888c7005e3a5c356889910a2223c5128121029e0be402a8291025e15dc27291e0873f0e7c07783af054201bc5f786b5112e29cc4478b5911322db42ab83c11a6a1f3431b8bb9157e15423efcef3064a092c74147cd80de2fbc35a8891112e29cc4478b5911322db42ab83c111361cd469a8aef04c60a9c341802f022e248416f82d307e21f343ef81050c4a189c60e90b506411f7e170825f09aa03ec0aa8fff223a06148e947cd8d6a223c5ac82d31242226c39a8a2511222bbc170825f04c60a9c08b86350c7a28543ef870305da04143e68e1504120b6a3e6c961030a0a045318297128d155e170825f136226d451a929b030a21ea1d7c0ef054201bc34191cf075e0fc4356889115de2c844478b59112e29cc69a8683146645e455385518c6e3db451a8a6f034629dc25dc623214d0ebe341802f022e0b7a1cfc0ef022e1ac444b8a73111e0ebc25d83c116b204544488aef164216a469a802f073e0fc43078f6d0aa21f344bc8aa714de28d40d185568f9b1ac44488aef11361cd444b8d3507e2223c5ac8b77020a3db459082d31dce411431290b500663abc3fd8591a85e114a2a8cf6d16420b4c26a84f31e1611544bc807f143628d226acf6d16420b4c17b8a150c4a382a25dc68300de26d48ff904712ae16842a843af80de03bc667806f0d62223c5ac811517de289444b8a731a6a2244577802f022e0e7c1f883af09763db431189e912ee2a9c5378a3505ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x223c44c8aef16b22144229907d0ae60cf483a474b82d216b22ccc409082a1662370c6e1095a0d6c22388ac8dc3025c01d86e118260d5423946e18dc21d2c04b803d18923ebc3dc46e18952279c2278adf092e1d2c370894f012e00f46ee8ca909ca3ebc37287b98d760a0a3a5c09700761a9c1aa8c1308e11c06674847c8dc349d401380e1812e0a6c258912b01c11a560cd8a9489b305a42b4870113f217cc2f689ab140610a4126874b0d2a1d6c22584d90afa055c4a786e10f463f2a26cc5ed140609342b485f31356213442787a71a6a373472e894f0c6a499425284d90c321224246840d1c751d6e2b489cd1bba34aa3a5c5f3135615a40c3870113b627e46098b9721aa265c4e6907f0e4b20cc3eb93148e034c940fa46e19406112c8d384a50d2a324428c848906c2446234ac9bd0ad2139427389db1cd61b8c38c81f50b3a176c2db8275193519ee4118aef17ba212c1cc903b0af919de4de81e30cf619dc4ed467b940625a40f189ab0ad207d433d869509ca419a34ac8230cff114c4de467b8b4634d472e86351ab519de4b489ab13e2280c33b84e70852114c6918e2d10462bbc50289cd17ba212c5c08e7319220d844a78519094a112c24446779406093449888f711ae279c3088a050d5a4b6c6918897113628ec2728bdd0e6a1e2c5cb86e3132e0b2c70a832705e60bc40ac8a15083e39ca308c7132871181e2878fae8bab172c8138f208b9717545a28fa5053226044de829d129e265c166891f0b9627322eac299053a276c2ea835f13cd17562b086be8b9726044a789bd168a265c1668bfd0f822894633809f16e62faa2b0c981129e26f447b88d70ad2055c2738e1d25122bd44138aef0e2214843e587351096280c73e8df7187249b22abc997130211d416682ef0aad149e4a78157126223dc46b93df1406172c2b0899718d20aa45f687d50fa2148c29388510fd637dc1918a15020e32fc6dc45cb9f4a15861708abd1689155e546894f0fa21fac45544138b3e4fec26c84130b9619fc19892c889b3167c6c544d58d4e3b22205c02f13110f2637986f5028d0e7e2cf85bb030e40041f38040861f3ffc13442df85a6273212ac1271e0907de017921a83c726f477489f083ab2b8c6604141859646ea08bc5031ba103ee454869881eb24e45fe896a81d749ec6cb40d18cea1bea017d02b005d033e3568891111e2bbc5bb8b590b723c2c6f4823105a628f203ac5e918f501be93f9316805f113408b80750e0a1bfc0378a591a5200bc36d8f67061d01d6067811701a2095406880cf01ea2794075802f022e136407d807527f60d8407d89f72462280403789bb13de30b431a85c310d620345c08373135104e63f580790ac103ee02a9231140201bc4dd8449236e19a42d181411a760e7c56984e50b520d841bd8237135220b45c040d1819e03ac08b81e301ea045c075802f00aa1354671906b0cf628044fe80cf089201bc31189ef07022b4c24481392165033e07a89e501d600bc08b81f713fa03ec50081d505be155c4fb8637079211242ab89f70816122456980591402138c8a5912d1f2a338c35290f9019e03449e589a9016e42dc872896685bf03ac2248117005e03ec0fb806f00aa0b7c079838109c62b4c2448139865602c409c40fb8e0e03ea0eac1f7242503d607a80eb022e07540f1d0bd23f6338a0eac1d501ea03ac08b80590892102c569848921da03ac08b844901ea0754205848915a6027c0178557150601bc0f180cf01a216848f08a1d09ca0cf405b86b1216e223c5128d2325c116464d18e5d12c1102e22484130816452c6714557870619cc8da41d581ea03ac08b802f03aa2cc48318edd1f71154616682aa83ab03d402c80eb0892045c0ea938f03c701bc261912083ab03d407581d5094636920eac11701ea03ac54181d500de1ab44488897111e2bbc5ee8a73144a473c0f182ed0aa233ec569455180de045c5418a3308920d8420586e10b22136c53784e50aa1078e07a80eb022e2a0c0ea86ad112e29cc3008449005e338c31a841324c217145698489193a064406780d122ee258c72b895e83ab03ac07a838315a6027c7cb82ed144d03d607a811701d6078c92f811701d603d40f1855700ea4fec0ea459193ea2e644f441d581ea045c07581e303aa13661e790b283f70bbc0fd41d581d60dcc0ea430381623fea0eac55701ea1ab403780eb19c618d408b923106c2225c5398591111e28945ee802f03c601d46ae83350606130c26c8a43035a28bc66c90a3041609840ea86bd1df616cc5c093788b6719dc4ef41d5852e07522c8c5c31369155e08b80eb01ea078c9624551934e29844f644d99522264a07ac0eb022e00bc02a80f509ab11240a0813d1ad22b4a07ac02f01d6338c08b906b0cf603d4224805500de0e048598b1909120cac04f80b109861ac4707888f144a319c91444bb95b60a420f1c44922c103d60178e69022e00bc0758ce320d619ec02a80f30dfe112426e85a509c60cac3dc86d9058a08342dd8331163202c404f806f16861ac407a889916da078c9aa86950c463fdc67541e3805e03ac671811720d619ec224806f13c201544f180f309c60cc41958b190912188c05889dd0273383c26140f5822e03ac224802f19c641ac33d85a50dfe01bc02a89b901e6138c26e87b906561b64162820d0b76) (q (ReplayFast.packedGroup 6 0x1c4c36e82cb21a22ff43e48b010f82289404382630ad23a4c4c18e6f18d22fc41af4e938e2641b2743c49d06bd3a0e73689829cdf289405d844f20da31a45f886c3053e17a47908e6d8daa2672451c7130966228c05d82631cd70a7c3614e639eb2256a72bc6cd12e5393e4e190c5131939268fd86fd082a1bfa722c34312750afe15f86f0969b27e4520c6cd13a5117e654894880df01bc5cb42bf8d9a18fc4eb409b928e27d44ef8c77134501be58b87110e0a1c4c26c825f05c238ec850806f18261454900851303da08340118281050e321435c86bb08be2d342de86a900b2215c19a843d22b60ecc15f8ddd06722a54724406f80de083404d811d14820a0c2d086b9223616d204dc09b00820a0c84e83ed0d724652720c02f1c77140c5a24a418076047484e44d985c21b7412f82e105360a0c14090d31a520244713820d00821c4c38284d9148237745a6805703e60f142d386190c6a33044588c8104be0b8414d828321a634a45cb84e509b201e471d4b4d84be03dc26f83151699290612f829b050602448698d29094a097c22586a91172169c05880f7150d1366388870504be136422586a90b422902713c25f05c2389a520c44b148241ba26cc7130e0a279c14d82e121a634a44ed89bd0e22280c12f89cd1c821c1438989e704be0b8414d82830122434c694828112d22e5c850851707da4bac2d085b51cc61362720cee1196e27c44d58e3d885238b271dc6cd08aa26ba714c4e5172d389e8a48d629c33125c1bd85e7192e101e20382b09c17139c7e14bed9306266c5f6893a9b9b37347308e729c13133c4d046078e122ccc30386dc9bfb167c7884df98e1243426f5c5df1bd537c62738af49bd716742e94dd995660d9c9ba8d0e9b9f17d440593fa9b8f0d9c8854bf997f217226dfc3431b73114c3178db78c5a19ea6d7c8270f9636b65d18bfc9b4b1c143614d9f89ce365e28d8ca89ad317847324d5d8a1611b26adc4a70a163b326a8c3bf099518868c18620979b30cc6fb8bcd064d34ee17d82910de2027c28c8add06c2123a697cbdf05f60c8c19282011bee10a42bd8e450af934261b38f4d171d341e31a8d5499f7168c32c8d5499f3126c1bd848e98170dec605832d1a9a174c510823b1ee1338e15884090771121e243814324911cde4d5896d089e15a449d8737168a26742738ccf8a3e216264fc6d113d5326e36689f09933021422a4af78d9a26aa0a6caf70299322624b829b01c202547ec4c8587da0a1c93f84690a2d31fe4e68c65929e2fb44cb4c598232056a62ac44708d9314e4ed89e7139a3774934907e84a7047c2d385bb07da0cac129804098732454017893089ab110c3548d1906aa0e7c26a4c2d917a371260cc24d085200640ab857d109a213c3d388091a6a32b41cb85c120912fce2548f7697d71b344e84be585a235425f1c94318d2262a5e3c29918b92e663be80c49633169458c4b958032055c3bb87d1101203148178eef014237aa58cc32917e52bde2728c52829b2bdc82684a1006e2c449ef85e10b6250ec58c814d129e1b344a0414d829a2cc659889bc829b05345b9c9db0f9b1b3c4c4414d95a61b3446b88f7126225a44cb89ab03c600642298823104e2bbc59b8bdd0efa1cd44258e7302a21f3475f814d1c312cc636689ae96333e6c4f3421b9362086c2294af795ee2c463888b1695ef50ec57b920927be37745888b1913822fb44c54b19962237746f98987130a26242738ca8962337844a74af795ee0a6c62e4af7a87612f48264ae3858e0b0409e903495a70bec7d2417597ea26fa01bc59d0bc200dc0ba4663a6820a3a2cac595018d00de2ce85e10b6a198c5888329006d2a9e1f680408feb1fd43fd874100660ffc9764a918886287624690cb0911281e1668e871849074e0e98d7f092e2bb443cc497143a249a0e9ca27140e17d42f481d3235a21e460990d50f86024c1a8804090f31c14389849708862a442468489013e02c428c8aa710f241ba564d12305212a9e5538ab5816e4892553c03b1b9e158c206938120792a46382849706620ca49128a91154e2a548374aa7866a4a8a54ac6cb0d9a2752548c329092e48943828a8f9bc229a66f8899683a7289c35c87130e0a281c24b8443143a4354493922518261b6490092b90d4a074c51c848d1b820cc430c921a83a7287486a8c130bd2125c2ff8927144e1ae436c92b90d4a060401292010e0a281c0598057035a074c8e5921a943b28745154a499e66140c77c4a2b892e110c6ec4a27892e110c361925d0532249c6ec8a1d8166050c194915a940f17ec3888e52924f110c8c8492392462f8c50249258c5a29a2491c38703c626f44f88c811246249c0bc8924924f27c44de885b153124964b48457010e4e1c4a74923870e078c4f88a03124a248c4f3492590b626f4404842907322a640bc817b0f8a320449888d708a6139472f86e30e760b2c5fe801a924726f41c381e319021c4c490cb5b08a5247e5e28d0891e341fc4ed4309861227e245ec80516b241fa454c4a906bd22361b28a1690f70fac3518f1482a713ac0a9482d9f3a273a414c97713a227742738858874b0e94013480b8e2643423fcca6318b24d123f1c5e90d811f7e22b89bc8acb1a94353833a8abf157c017856480bb00bc02e47b989ce146c3dc47cd84860bc47aa47b99122) (ReplayFast.packedGroup 6 0x11f42bb809f029235e43668ed883d3007c382913b054e34a4272801f0e221c144168aef08a60cf47858a5b16421edc6ee806f0d9a24c450189ff022a0b5c0f484cb07aa039c3c1872907a637a428b89f10076167c52a43d585be33a4a1341e987aa305c40883bf08420fec6938c4e822b24c447b8aef08aa2ddc1d7826713e205a42fa8bb0803f34a403784e5022a057c2fd84b5003e07a44e789c11fae0a7436387e3133e277c52589dd0da23a4c4f041e9803e34a4272806f022a057c25a85fb07e6139403781e912e2216449f41e99a5201bc0f4893712e6347c4c08d6b097a10cc2bac6d112f507a669484e5192a250436681e90d7e12f46d684338cb61b7434b843322810fce9c3815e803f34a4272806f022a057c25a85fb035e0a9c4b789af270e26b44d8890d11ca24f46bb8c5702ae20ac4198bc50d7e1edc3be87d7109a12f49a280c5188640c47c88575070e01ec00f87390efe1d0407383f3099512d63a18b310e863f4c7d3415f97d60454694806f09ca057c25a86c71fa620a45a6897912fa25b46958970969b1b1c7e98829053a2d3448488e31186268c4d3899d1336432498889a11fb21f3c4259031189e21941a78b8c969b33345a6834308a620745778b59109630dc60289d3191627d261bcc9113912d364e189ed1a5627a252fcb4d14be1b2c45d89d494bf1d6c50148bb8d9a27fa414c9cf13be27044cf8a4b0da2277445d89e0896b057c5f581151a5201bc27284b51aea20b452f8c3711be22fc480897912fa25cc4b68f7702ae382c426884f10aa20a43bb87211a6a1cd42fa8e93080625ec2e28a6f06ca1b74165832305f20a2c8b18ee6986f36bc6034a5f9286252c49d8c91109a32047ad8a61128a22ee2fa8e20896b057c5f581151a5201bc2728fd7096a30dc49b893f129625043668d2b03d224ec2ff8d2900de24dc46d88f91176250449f84e5096a297c176830d061601541f886d112923a4c4a28fb51fb32bbc22a8fb997460eba7dac7cf238d297e46d88f9117624fc037893709ca12d437f86fd082a18d42af812127923a4c4a28d0506d23ed41658a5e9f6b3a7c04083af10ca37b650d85c4986f32a442c8970896b25e44a38c951389057e5f5811500de13942f487e30d7e0a747da84bd1f723f6461b86fd0dfe4534339855f027e057c2d283750d4e37b425a4c37861a0c2c61b4fd98bd219a46238c210b463f040a280689faf25d44e08c9512853ee66948fa69f6b34a43f1829d17d6045403784e50ab63e9e9448fa58d9a3dae4b989cf10b225025f5c1151a5226bc7b58beb0bd21f8c35f829d097a1b344de855b970e3b1437f914d0ab601525f5cd29022a3dac4dc84e5136a2fac7d28999135e26c44d68c8b19d230127d2cd29135e1b344de8a2994523b1437f86fd1f2f19c46eb4beb9a522faa7b5c9b109ca3daa5f5cbeb136d3dae3638d7502a3054449e4beb8da226ba0a8cca913590456694806f09ca146408a88e512de243446289b1135e147428f85210a3626f44d686fb0dfe3b146ba8fd30e8628a431a82ed133224f44dc89b71a06213c42a8d350e6a3b9c16c88aa822b1464694806f09ca2fac37d86ff0c6a08f4176830d00aa0fc43398a830cde05444168de51ed604547cb89410a3624fa7cbc6c7262237ec2298343133a146c4cd4115903a208c4138a9d144a2d645328bdd0f963e047ad86c7262237ec08a93730c5a4984148862f17220d3c73e8fec9ed702ec0438c07103a209c5778157144a1df439a884b1f0203046d192431ed505466ba8fd302a2209c577877d0e6a212c7bb8f811eb620b47c4cb7502ae490c0088f6b825e0c94455857d1bee08047b54f8193ae3df636889fa9eef25f449b89751a0625b20a8cf6711be22fc480897912fa24dc4ba897312da25ec2148521181e213442787770e4234d45378ee702a202141c584589ecf301c7adc9411b5b1b444a44beb9a5201bc6ee8beb13b6279c4c08fd3129e387441387cb1b5a253a60ac9e71a06280a5f5cd2900de13943668ddd12e6273c295852905f62fac4eb93871fae25025f5c2fb1aea26744748915119210a45f5829d1282021c0ab8e89181e2dfc16c8855067e30525f5c99d0d8633342528beb12820d0c9fb4f5992da30144b84f558d9a27e27a6c9f912d24c544cb4f4ba21a32b27a1c3751e2b0d341d84f118b4a0e042448545090f123424384889e0b16dc2da818706ba0102286c0970a1a11b2780c05503524cf277cc2b524913bbe4cf851f13553ba64f889dd0a3e2742770c66d00a92c1e2e793cb160d130e248848b06f6130a3a6c1450e9933c62d1805522da33c276ec47308e2110c2604ecf8c323b2619885ce947f179432c85a30c320cc473241e9939a07a451f92d0950b2a144a84ebb8d9e1b544e6802f137d316e75d898e95f724fc4ac899b135a2bec4e142e598b60b9275fc9f520122592757c44521aa1f0c354832b18b34a948e484e08b2731642c94ea7812a12ac6ae48138a0a204a701c1730006423413381071c05368e0088013052524ce2fb8a088d4701542a5893281d743448ac854701d647ec9d085968b1b2cdc5ee8cad1b460e5213ec5f3110e0d6c56180350776163478a84730d4609f2752c70d0d7d3a4e2cf8bd18db616d41f68bd09cdf269c4a586c712c92fc647c88fd125a1b1c48448a39146))) (q (q (ReplayFast.packedGroup 6 0x2582392c6a103ea17842fc85fb038e1c44392881f130a261c4c193a7131d207e44f881f1cd9227e36a89ae903f1c943dd93a71ae11eee36a89d28e4b257c4c6938d0e4a27a23a7cde10d4307d42f08711099b3124790416583ea17ec14f87110d8607d42fc85e10bf6071c35084bd22022fb472784cd02ca24dc49e893920b624d20b2cc5710562ddc9268c3b02ca254a350c1f50bf217842fd87110952162480e86679c92121e1d384870cb60e722c4c711113e1b7226bc01919cd133657d897081eb03d44c244878dfa051437d43a780aa157c33384d6873b455c4c886d513a9084e4e2852f13a507d638886db0dba047c35f83a70082450410986a10b1236a4256839d1c1600bc0fa8e6503ed0e9e388811f007e143c28983eb099a007c3a782ea838f1c442f683a70d821b6c36e811f042601041f683eb103e071c26643a78bda1c4435086bf0db61b742c487bb023e36a402083a7042a207a08cc4a10bce0dec78e8415090d00f62cb803d023230c2722ce4512790bce17882f3059e45f27d2c59f1cea2bcc6d54c3782ae30da7bdc29724ed3dae0178ffc910b322c4428e5c9dd330245cb40eb8e0a3a1c24e85f301d537964b88de50a4a00bc4c04ed98e265012629cc531a553aae3828e8c880f101c158848f00b202ca71cc98b1272254c60c898284eb09d41a985ba9c3f05142af4e0b8db6387c36e4dcd94ea295a6dfc2ed16cd36de00b83b29b5f30245994dad849a1a526d5cc850dc52a6e01787090a2d153658b86db0dba2a6c08f839e8a97152c2a641fb8e0a1bfc37e93c9082a157a0afc9990d9626f4382893d136226e40af8b5b1a05057e42a873503f626140af86da8e671ccc67a4d6b84be0cac8004d2b8dba1b6c08f80411a4f08541294ce38b3e187c9df88712282007c3714ce18b46176c9fd8bb100de45042da86e30656007c7874c7f8bd235fa629c6db14ce0fb46fe4c379f6e340a2a6c54d00a92fae83f89b0971b167c1aa85b4811f03140638071011d197e8b385d28cbb197432f805496631d147558fba9657112c85642e58bfa0b9256ac25f058d2a7e30d840f0c3d244e3358daa916f1bec37e8b6b028a015245ac093023e11b244fd1410e222caa33bc4b10536025406e448389ce276c4c084e50cee11242f4829915da04540128ad50a9e154c241891320820152423c115097919de4e6806f0ad2211a066c9810d0615a433b89ab022a179c90484a106f6008c0668ce30b9d19de4c0844f0d060e1c44f85b10bd2176c4f8862313fe18bc3168676913f10a41c3844f129e340c4268c810f4e202444f81e308a5227e4c0859d113e46c44b4489f849a3732423cc7f0ff3149c6ee41339406279c08a89ab13f204cc4de875b9e421d6c364c4e713b504ce4e68115135627e41b38a0313ce10a414e893111ee235c25886c5112627c4099922513b63774629907f029e0554682882f0c8619045ee8a150c5e109451d413393f20d9c19e8391100a2d64099907d13b507a61958ce0822b17fc08a89bd095a1b140f48981022a26f42ff84ad0d7e1c4450181d3108e0a744a786c9069a4892364c9e702ae273405488f711ae276c6ee8cf5195220ac4198bc509d62ddc3eb8735109a3e448188ff1287904562ff81e91302211c4f3844f022a0a742e5894f0942021c4e687f901522b4c7bd8d291bb9045622785ff03d2211c4f381151e422d1444f8a9e822b33242ff81e9108e377408a41e98bfe0a64037899703d21f8c36484ad116907a60f49271137907a638989e7053233244e6844f03d237740fa889f0a4d07a614c806f132e07a422788b59e4237ca08ac44f116a3c844ed8cc9139a17fc4c0884713ce139c45b8af7013e11f44158833178a1b443eb884d13fe0a442bb831902292bde25c802123ed22de4ed89e709ce113c94448b5889e1f8c44f871313ce07a494484e713b62d1454f41e9913e33240378c7e803f34a4037801f0e0a10cc0f48d29105907a60f48d29003e1c14388806f09ca22d42b088b71ed634a4037801f116a1c1436685618ac2276a45bc51f13ae2504043851f02ae23a4464852b05f63a2416c82d708aa209c5778735109637dc93648b583d20544694801f0e0a1c4427281af053a3dfc2528db3204e22d477488b70a3e275c4ce8a5f885236fa45bca031356078c5308429104205ec6db48b59a5222d450189ab1246213464848b58d9a275c4ce89d313a218fc214834319a62cfa457c9f513463f0c4f441e99a52007c3828b3082a334a400f870500de13946ee81e9251222bc0a889b0915f37747d241e99a52007c382806f03d210ce4b983f38d9a26020f4c29d003e1c140f483f3113e4a042f48d29003e1c146ee871109ca20b434b84330b3a1b44414c62313a11a5e4eb84b58d9a280a219c3d519222134640862308a61b2c71c43f383d234a400f87050e2213944168cb70c1a297c1eacaf7133904f616382c1027a0c520f4cd29003e1c145988d2909ca007c3888705105a0a746ee81e9119224544eb89bf13b6275486482fb07aa2bbc5bb8453067a0fcc45888b5116e1f445e288510e6a11e464890c30ae641141fa91dd230e0db21f9c29d05f60f5457782bf13a617a444f85a30b6a267453089d087ab275c42588af19220afc4ce889f13a507a669484e5003e1c44382882d1bba07a4415884b2276) (ReplayFast.packedGroup 6 0x1afc62986048e871b344eb47378322198a2ccc2ed0dfd165e38294288b270bec8ae44098b3210242c9403d807a04de09b859682b737244c0403d8b2e00f40ad47258e4a1b444a0899d1832256a392c963129230644d247118da226da364c7050e491a862ac8c6c8ac319bc338805487ab1b244de439f82be05942cf82290bb60e7c79083d518a61c1435b87130827158422584128ac30cc41948dfc8827122424681431b82372c2b143d584520594037854d0e0a1adc209844b14390e7e24b844306aa435449388ad00de0e7a114ce8704510eae2cf85b517624fec195806f1e1d08a62cf85b517620d541a9832b27f601bc671415f83a617d47438d7f0b420eac0af8229176216d41a9832b19c50eae22584a106e6122424681430755057e2d081d302ca17d46bf8e870452057c2fa8d7f03a6084c79085a104520f542b086a1283e25042738f668d4325cc2738d0a8ac30f542fa8e871afe16841148943283e25d21eac5f51d0e35fc2d08229104e1f2c1ea89431c36329c4ba43d595de212c413877d104634d42fa8d7f03a63a1c0b282131e42168411484d707aa15844eb88c911d224544a0899d12e618dc5ba81570852340c824857b0c4a363c27983fd025e42d22b0c2130bea35fc0e98f211eb6059410985a10bea35fc1148aef10963a1c2738f77104e1cd43be81d31e4215847c08d0310b21cdc8888f8887ab251c4e989f5136a277c4d183d509ce199a33ecfad13b5199e5cd8d0282bf057c4db456189ce333c0e987050ac116266ba87050229135e0b287dd13c225244ea897b09ce387442c8aef0a3e212c4ff857d0e0a35d471843d5928e274c4ef8e1d12f1084e1ea855b00de074c2fa8e870b3a35fc0b283811a9a2be426b82128ab71c142ad44d78b3a33841a98b688427084c33e805910690f562ce844b082e29fa1d3c989130a24e470e896a8427375c9b041f58702410a0e3c5a31f82311c0a288d90abd059635081f50bf20e9c2c48e83074e07d42fd81c70bf2009c1ea84d72052059428c85e10b12084c35087111662199c5dc863514b229a42978bd88ccf0e9c0fa85fb038e17e401383d509ae40a42c486a110ca21b45bb87d7103e0e9c0fa85fb0bf2009c1ea84d7205205942f085890e22146c56085b2874f084c1ea83a70d4207d42fc85fb038e1c444d98999135e255c33389ad0e86331c4de896f0f763ad2333c36718c24ea443589850f2244045f54213874e07d42f089b50b1217e41ea85fb004e135c81482130ccd135e1ea84431471084e1d381f50bc226d41ea86a10bf217ec0139029042605921eac3d509ae1c448aa44d787aa01bc1d386a112a90f561d386a103ea17e42f085fb038e0f5426b8589133226bc4ab89b5127a4d5c94d801916de35dc3a186cd203d135e1d386a103ea178426b89b510f2059410986678cce27e226bc3a70d42135c4aac9af11871b544c244d783ea1a842fd88c303ea17e43508e8310f21a8426b89410e9f1b5449c44d79876121e75d898687ab0e9c0fa85f90bc217ec0e3895f134227a44d9894510f230ec4e143a78d421c441ea8743074e3924333943b090d0e9e1d383d50e86113c0fa85f90bf61c448808b11097a39aa1d3c3d50e8607d426b91011622059428c906115060c341d344d787aa135c33347258dba2c2c70546678d42059428c8bcb0739135e1ea87430d421c44544866687ab07d42fc86a107aa1a844aa806f16e625540378ad30e4a29441a181f50bc217ec388874f12d227e426b894e8e9f2554037874e8e4b2554528806f0d4207d42fc85e10e22331ca1d8ddd0e4a30c44ef93a7138130c62738a61103a2d64367926a94a31a840e38a5092ab071c0fa85fb0bc21a845ec8f55038e07d42fd85e10d422f6464d83f303ea17ec1a181c712aa066c3dd8fe526752f664e8895b13a6276c4b9819b0f763f9251cc4b10e22331c36181650a3228e45e480c917b12fb6865848c9663270c4cd8959138a261c98a87bb22aa25c2392c9cd274e27e20b2c6a1038e05943a1872514a3326c4e84a41841e3232392c1f50bc205943a1872513f207d42f086a114811c9639281f50bf617840b287430bf2071c5288f4d0b12078c99d4a518d4207d42fd82fb14ae1b344ad472582ca1d0c35084330e22071c0fa85fb0bc217e40b287430e4a1d0c35081f50bf61eec4ad89558d9a25a23ddc7d314e62cdc3e78b71033631840bc8f6f071616b2392c9a112da25544d189ab02f2066c7f28cd10f9d059635081f50bf205942c48e8302ca162435081f50bc217ec0e387110e4a26344e189d113d24dc43ea879120fe1b6c28589dc8e4b05942c481f50bc217ec392898712e2256452889c48e4b05942c481f50bc21a8439287bb131d1c960fa85fb0d4205942c4872506ce3184461c95b0daa254a40fc9731cc62622392c86b0f2230120b2c1f50bc217e42fd8165135a26644ab89b51c2e4b8a0b2c7110e4a1b6c27281f50bf244043508165017617842fd81c70d06207c47188c3134225b44aa89091346267c0cd8317068a227c3e387c9166e29cc58082490b8a183c57dcf0b1cb1227e1a281790d0239f41358fd901021e94598481f83ea17e42f085fb038e207c9c6882f14e6417a40fc7110db613940fa85f90bf60d0c229881d16b2207c6028f59062e256240fc1f5068617842fd89792632)) (q (ReplayFast.packedGroup 6 0x152a1a8c1910bad01a686680550cd601a2196c11d1826140c1068e26826b11d42b4851b026a478a183c3071b261bc218bc7fd06d907362728dd081c303844dc8317134e073425b89e3094a27242ad8f2113ae139c4fa851b149627b43668a030e0a4c444dc89e31392275c273851b149627b40a881e9a022314a0e6c55b01c23c844eb84b501c2156c79083170e0a3f445e087bb14a103860e689d7088a00bc070855b02a2140c2d381e8839b073425886cd191e280a0e6c4b10d9a280c0e687051fa1073607083170ab60d5430240e1896248944eb80e114d61b0a070c1cd0ab60cb43e78b7701c10cb64b289f503361af4147895522450386070897d039a2594258844708de01e4134826b27a205a40bc899313da2b0435c85bc839b12c47e884b1244a2c1a09ac02f13ad0386258809501c2111c23740e1862e02e404a829b096204d435386c321d62bb41f680e10db20a22070c181039a03840204135853612c45878fb303020cb41a888b5008102e614d84b1004e337c33b813501721366221858f198d0ce602b813c862f1a5c4e4831712fa331c26c8a64862f0c5c38293b5062e1c14501855b0e8612e47909225157a0d5c8a043178d2e27247bf896504c612e42ad89f51d1a27b458e833914a2066c1248317067a05e43068ac113720d143d48e7d01121b743e38aa122821b6c59b836107d636dc7b747a99252234c72c42498d021ea41244697870e156c4fa80bb125223cc4698a3912fa1a5c4dc8f2113ae2c443638e6f03361b345018eab13da2c74528880b0c1a278c18b84e7068a227c3e387c9166e2c041248afa9623156c51c897d0d2e3c84583c9d714d71c1425a4a3989b228e4532c9930e0a4f8251cc4b917811a5e23a869704c6156c51c86c715822c7251cc4b90e0a280c36689d7244a2af41ab91ee8d2f12e42ad89f50be6224c7988eab06be25948918a0323c6066c53582be8ab71a5c2ad844f14ca28e44f6455b92fa48242ad8863004e40a2575d3fb02a129962ed8b8d02a128e651c89b910c625942588a0314ca0b2c55e874294cb05e413387c714ca1b344eb8d5324491a5e51c8a0325862d1434b4a398e0a156c0a881c7a86e071a310c4b10d85156e310802f0ab63e4a2c7c29b094a43ac644858f19bd188651c84a5089631fc36187130b4a0e04244848d02863c0402d91e902a218842b14a399472168c0a84a39853a112c51c8a0325860ce43a14a398d7228e2544c22902a128e639986a88073051401c4a2782aa15ea4a1c2fb1301218e258829d204d20b622484a5016241ea08cc11917051cce35281f489af31ac90e923e882324e44c583859a3e261a13fc3811a99057608d821504fe0baa0a8c151005e486c0b2806f1a5238ec22283390e260f040ae8497096212b420884d70d9642bc28c84db06560e1226bc9fb13fe271c4f989a51c6219242928f73167d05760a8802f243638ec03783390e260f04694844502ca11ac799833d237a01e407880f31de2057426b873303a60a7481381330d9627ec4e389f31a12269405c8d788e67117c9a689eb15d6258a26bc35d2285117e4bd86cb130110460a8802f243634a42228e3b00de30f40a8802f243634a422283391c76059435b85a50d521044194832b247a3bdc77c44118b4a11140179015160e0cc462c4339989234a20a8c67d02ca05447c084d7073a19f4382815101a210448a6854b078214642ad816500de1b444bd89c70e6625243ee83390bd21afc3928829136e12b47184339873a01bc368897b0cfa1ccc4a4870502a20344208914d0a960f0428c816512c6117c4f58179067237c46ff84ad136d1cce1ce867d0e0a05440688411229a152c0b28f810da2156c4e3806f12f60f0437e86351d16269437c896308be250c44289eb110613940bc87c5169d1be614e87e288230e7433e870502a203442ad81651f0201bc176830d06161be402a854b08220f04708882d0da225ec4e389eb0e663a2c4d28e311c5a26dc92e8963049a05e45d1915c8e67271c4a48733230120b633e815102ca3e0426bc4d713a9034637f8b8501a239a2414cd0d0af51c963828b5089af20a422fc7050bb616745e841518cfa0e740b2806f0e0a3e0443189f3144e117c86886db02a20f0427284d71d5620b226bc29f0d8217cc392445f90c619f44f98165073a1c14037897b1f0227ac54989631016218c33e839d0e0a289c4db89d500de117c4e38fd309ad289e1ce867d12ab1c14560486392aa45444aa839d00de1b444b9867d02ca1c147c089d30c6e0f04513895b10c62a5c56189d0944f274c382816524ba289c5444955873a19f436881650e0a274c7c089af1472255257cccb71ad9117e368839d00de25ec0b2867d0e0a0f04273851b169a117a560d1350db52a269058175137e07ec4ce82ed1b8d28e6414815182be43440a886da92ab1b444ad863700de25cc54b91ff13a2219486886db15de0f042728863180e3a344a0467d952a19f2416c1650b7e3c841ce8a951f0225544d2896313fe09340cd870521a220b451c90e492ab16fc790886312a929460b28f80947318d437e86dd05da2876165884490b3220c69a87d11b1221624aac80b1059218e3688637133a256c4318e5c9287269472e896291b34ca44ad48599046213c22a857d00f240b240fc2fb02f2093463e915c8f77) (ReplayFast.packedGroup 6 0x6544268bc50c4212843e1c9870a364902310c1fb1e4237844cb80f501d617cc647419583f63c844c48051131637844cb80f501d617cc0ca8c8e8a1b03ac07a84d50d0618844a9850d1d56265a286c4d52652263a075c0eb09ab05944c940eb89aa01444c5898303f62614790898909ce263c07a8683085237842e68997130e14341d384530c42129419e8953004e03ac0cd824d0b3e2164931868c8a1b07ec4c28f211312260c028898b1bc2265c34184e710462bbc69a884b1a06324449c85190c42296431a877a89ab01444c5898303f626147908989131e13544cb8165132614342e689870e0a331a2dec45500f216f22e6c4e71a5916f614d8f2f01ba052404f901b0af914360b2899300a2262c0fd89851e42262427380f5131e00945a48e3889ab07ec7908dde880b17b4552427d86b610f42de803f031107ee51180f5131e05944c981fb04fa1354256888706b617cc01a83bb076e101421e887b141113564c589530336260c05c8e391272139400c8c3b02ae32b44c387ab0b9a1f0a13ec1651326288c4a981fb131e066c07a84a904fa260c05c8939003230ec65689870f46110c54e850d23fe26442cf84d483f7263c511895302ca264c0fd9329132d07ee3828a2312a6263c0b2899301ea2b0c4c18b61130e0d9c71789910c6e3034176805103f52d8607a8ac313060594511903d01d7263c4a9899301ea264431b90e501d6262a511ca2303a6261a511ca23053a24e407a816513262f6468f8157132e00bc4c4851b105210a44c187051585288e0b280f50bea2ca44c38bd914461c144cb862116c1288e66680f4860b33a483f40f582ca0c1438280f4857b340c4c140f5857a03d40e980f5060a0af490589830c4224e44c7898724fa0d9c23f882f106629cc3eb8a230c6a3f2437e42bd857a2f66028898a857b05944a98305005e262407a898f13260af44c186050e0a1afc72984b1130e30b449c42bd81ea12b45ec893918162f044b59239057a33443d24c0b8e0a0c125ecc3050e0a03d425686c30176455414f4a0b867a249a182c165132e263c4c9863f07de262407a8c490e26262c4c7830514162f460e986c9870a24e21f7c6cd132d03d679080f507dd065625c84a11272261c0ab8be081eb03d479080510d9103d64c28f211312263c4c680f500a2262c273816513261c14460890511c236048af89531272055c1268bd119021e9c6f4845508a6021403e890f1f9e18bc0ca8fba97a31fac4268325222215da07ac98d130605944c9870517a22d6c49c8705130a0d0c229882715de1b743e5884b059603d4681898a81eb184407a4bd182ca264c4c18f21131226144c6898f17d6262c5ec8bd1130d2fae3868d6c97b3139c85d4bd1930a05944c689830686188430285b1265e25aa5c2c4b10d891886028898b1416262414e8993170a1c1465b8fd30c4233344c18987130a38f44c64bc7930641fc4c34b85932e3784505cf21086312c4281922506564caa1f7cde1132d0ace2fe8a0a80a301440fbc1f70739014602889970e122d3c808899312d60acc4ca86db286e2dcc287850b131e18d46958985131a228c54b893912a612dc7e842b380a2265c38482b318120fbc4c68d270db90fbe159850b130a01444cb8709169e264c808896b1182241447086af11222ddc73e86dd05962c3476a8173010228c449242b3856601466f084fd178e2de43718b8512d601444c6859f251a2bca028cde109fa40844ca8bc716f21b8c5c2896b260e0f1c4c280511a460cf41a183ef0862260a5c2c26316162e125e3cf651bc12dce36e8a411b5d2d3e32d86db1812290436e405187c2139446089050ad21ab44488b7100a24b6c2d68207195e1b34159cb33132d014619e834308a20acc028896a8567260c27286db0e12265c8488de080a3014476a86cd05962b944cb40518d6222445778b77061e23044828569131200bc27e921b00a226345cd82b3195e05ec7f18ad685671ac4448802f24362ddc27e8051131a265c577890511c211541d782cb0dca11345a782b316e52e6e1f08d4680a3167c0288af2861f02241874b858d9e2dcc4c24b838c7e34ea5b9cde109fa1b3c8108995260e25ac373921b16e6263438a89930d5e22445bb8e7d0c5e2bbc2b488c1120a2384366862d1a3a32bc63e83ae969f1b3c357888f15c215a428c8b4e96e713f42cf8b7296f31b9c90d8de116eb140c8334b4f9316378427e8b3d05f61bc44c58de109fa2d3c4c94b7395e61b8c5a8c169176d2d3e17d911290731d0441c84f6969b2d64169440b8816265a5a2c98909ca419c9f34b3189422d5401185e706f60edc6058406961f060c6044b078a9202c467c4b018a56441257dc08104d52bb62a586fe954318bc31686871866040c51e4a6b849a30cc65d4a658e822492528c1432305292621d84050a8a2f2251cc7050df916562ca8454916b4d3ca18413382ca04ca2c7c4750b1d07ee0b281fa8cd7112c33540eb82ca03aa2eac02f0ba9227e2228a48902f112c9e2481388963c423e4c445102505365e3814c80bf00bc02f45678cd2159a3ddc961128e268c5c489f48f53112c246474389ce5092276c4ed102d0f5e27683d71a451a8e298900c8d2f0bdc3a8467781c2252a335cdd70911163e97a847d180a2de22adc70d096a0c3418586a2896b1c3437f86fd0ce2)))) (q (q (q (ReplayFast.packedGroup 6 0x12dc01786d50feb31a44a047e38e1a1e668a68aec81a303448ec854a8d9312cc2ff8ea48b631b3c01a45979cd21bfa181cdd71a960c0c02a44d786e63c5226ac5c7044a170a208c70f16d6152c37d440b849e0c9206dc12f01b62c1429b4383870635621d3c0870b290e16225848d091202c42d28ef886f337ec9c6413b827603da036c5730aee0f6c036434b8c821a1488a809884fb36d430d423f8c9e2b420fdc45508a6296c7de418986c241f2075c713211100d607581fb0bce260c0b28993047e262c21485db131a00d44c28189132e00bc4c48e2d130e188c2cb8990831303ac0fd85e7130605944c985db131a08fc4c585e912a6230448288e110b2062417d87eb110639743238a6a831303ac0fd85e7006a26144c185db131a0d0c0c48cd2847f05944c980eb03f617a44a9824d006a26142f389830bb626341a1823f15a61c4c36e82cb06421fac42d85ad0c2248e211fc0eb03f6176c4c681650fea264a0fdc1fb1272062411f898708162f6211fc23f03f605940758e8704fa12841bd84070046070455c85a303ed09f601a81fb127203ac743898b047e05944c981891306340c426884f190209f40178705074e01d4a14895301ea48a213ec165132624e40c489831a06215439a884d190200d44c2899715a61b2c8a9899112a60e7c14c898d1d1e25aa11fc1fb127205944c981890d8a1b0438987051316265c5698157082212844c180251a06213442a87d10e6a454c192895304823f9c0ed41fb82ca264c01a8985031203ac0fd896b0b622d1c14d9209130e1b144c184b7131610a43828997212e487c42693fb190229844c641fb83f603ac25286bf0e0a265c63f826309ae168c3668989105a369c02a866d0f3107ee15e898b02ca264c01a89850312261c0fd84b913062bac214898d1c5a0d0c4c48453005e2bbc13e899683f700d44c280eb057a261c4c5826301761b1435f829d0e0a265c29290c902a2168c11f81fb1e1a18d43368abb035236820fdc38701d623044c38035130a0624382899713161494366898902a2168c0b2899312a609341318905131a48e42c9882105ae0cf41a2874503f61cf4283801d255206f48818c930f4508fe362829d0d7e098c0b28aeb047d0af625b835e84fb212c84b403582ca00d20e3c4a90e2d00d607582bd0bb600d4454898a806b264c0e3834b0046254c07582bd0bb624e401a81890ad209f44c18d0301ea213a1a5c34b01d50af607582bd069717a40e389390312074c4c388a90816262a15ec1c7006a254c0119239053e05941a5899310aa0af457e87e2857b071c49c8189095212b415e898a86971eb40e3893901d605944c98b891306179c256834b06be1c141c2899684fb176c256835b076e0eec1bc827c847f260c4c98987031203ac38987051316265c2148525265a15cc2d1884d109e1e9c69a823f0ef6064431a90f2838f03ac2588165132613544cb8705158a263431189912852071a26ac0eb243a084c075886312a605944c9824d006a25ac91c887b0b2500d6075803510c6482405c4035a2a21b2414c803509aa1f8e49c898b02ae254c0c480eb0d06093420589871c32260c00c8d03109a21543bb87a70e6a03145d58cac8817347c6cb840a8d9324e40c480eb18ba22844c9898310fe262c41c86c30fc6125c4a9898711661b2241cc0eb10fe262c49c888b12a6436c24b898710720624459c02f1b2e2622445c87f12721c1407588a1130631744c986c9932e262c21480eb0b7e23044708ad31a3e454c3648b950fd521fe2548afc831301440c443e987d229223fad4372541062626a898b1516265c3fa83e1031120e64cb898b01d6218c5e847f589ca13ac4c48621a0ce05421a5c4ad1bfd06264c58621130a06244c1834b12720e143fa8952870b262c49c868301d606bc0118e1907090d2e0758621130a1b9c431895315a609341a58839084219145c98d37116520e60758621130a218c4a9824d120a238441c832110f70b2c55e8de090731fac3e88fe50d9a065c41c434b81d630cc3f587d11fca34fc8188191013e2a8c4c34189931618844c280eb08521b2443f834b10c612c443d858d01d60e1c3bd86391322168c32388c1120a23842868a15131a28ec2ed84850b6e07e414d818890f703ac31089850696218c4a9824d10aa1cd443d434b90fe18844c286c9131624e41a587f583a60e121a5c429070e230448288e112a61dec00c864711122154407858d072e14343fa834a9113006412681570efa1eb439a80c7171230fc6a28265183921fe31089850d92262c21488c1120a2384444888b10a21cd42c690b510f71b9c2728ad31ff11b261c3898b0c8a1b243bd887f0c8a14a466548598c8a14a41c38ce50ef51b264c58529085203ac43181d31272261c0ab8c7119f918860758bd909ce05940a8899304262d122c6c52b215114363ba864714c9084e2ed93fa83f703ac2b48165005e265c4c981fb0426482465b896b2472254c1268c7d0b25084e017899701d605442d186c90233179c224811883f703ac2f381510b460594017899713261b8c5799415059607ec1098cb7082107ee4b58169005e265c4a9824d0b2506562ed8eda81eb00642ce8b370b1a2cec5c440eb81ea07ec4c28f21131203ac2f9819509ce262c2598ea507dd065607581fb1e42262428680511316) (ReplayFast.packedGroup 6 0x280a07ec1e513f102760a8809d01fa27c22a8c9f10bb62e320f2cc3b139903f638981e8813b1a0c0a8860d0d2226ac4b480270ad2235c47b871310161b743088035059626041268179113a1f1c3e08b77166e28943ec87e9171206dc4a784b7013a2b4c4e68c670326065c18f809f0156052406c8a310e4e046c3c487b505d647940fc80fd03ca1542348c71301d6202c2668a688cc304dc6f980510e262b0231cc035026e37ca2fcc6351d9e05422f9c2991b6517b60ca84528b37016c02b855f1d01165e4cd8c77127d160e00c815708522db44068851018e39cc681807918c5156e4e68ddd105115264d289e11a0625222a2c9d70c72275225ace09134d12164f489eb0c6e27b221dc2cd22b910ce93289f8883730544d541f58b4633640fa83cf070202dc2b244058d4e11aa0dcc1911c3606e2189c5a11419082610481c798260b9c0e34209862608241f4c5a116810c4e223823d88e208261ae9306838f304c0c381c7050e1a9450641c79826061c23493a480bf097c5cb8c130a06061c6d593a480a71474274841b0ae500f601f80528047254401e897f00be25e40e3820912e6254401e897f00be25e40118937201218d4189896f166a25d4359888f1132226c5128b5910a24c5467a896b12e20fcc383840307d208f424a8603080e0d8454243f38df61bf41858dd6862718d44a8897f12f21acc4478a25262a25ac6fc897f12a225d42738bff0a322a043818dbf12f908f6717859f0e0e186c4388e7517620d6c304420980be25e401e897f12a200bc0e3c9431dbd017e0e3805f007a25fc49b820912e231a44b583f3047a25d4068c70901a10a7e2a58596847b25c40548bd320d1082602f803d12fe24dc4a88901117e08f44be824d053e0c4c4ba815716ce1ad417788991136214439a8c3f07d20824202810709d6054c28c8c97180225ba202ccbf18390fa649b897502ae25f448088bf12da3ddc65f84eb11110c4e38494290ae90a7e1f9805e847b017c1f986610e0e2e1ca1488b703ed071e01e8b1312fd017e01e897f12e6017c5898937005e443c4c0405f92e600f44bf8951005e26041f4897312e200bc35a888f08be289431a802f1302168c7f28191230900f614f8951007a071c4b8823d13020c4c20289730866017c7604433853e3d5c24b8c6b1a5200d2202c29f007a25440e3897107e608f649b823d12da006401781371c0a25cc4ba897d02ae369424b896f09ce3ddc42688550eee1e9c39a80c5195a0a2c8a941c7926e08f44b6840512de071c01781371c0a25cc4ba897d0a36055c2148828838f24dc4c08d1f12ea1b3425481c712e612144be8f9f19d51016227840513021b344b98d290b61101601781370a8a25ca11ec5e70d8a1b0425084b312e225d468f843a807b0a7c49b843312de3c844b9823d007a25b465989710f66151201ec23d12f224dc4a88c3b12e212d44ba849d007a10144c08ec3062512d649b895112f210cc4b7823d1e4225cc14f84e7183225f42f686c10e160fca11ec4331e4225cc4b7895112f20a7c49b823d12da30ec4b884b5093a25d42738c1902ca25f225ac87b0d8908f64bc829f12a208f44b884a1096908f62198f2112e625bc49b8545047a0fca2a2cd9f12e910ce4a88979053e10cc25684b58d8a1b0c2fc897d265210ee38289808867254414f843b12f224dc4b68c3b12e2125c49386c50d86181438580b7086510ee4bc819b126e221c4b68019187625c424b8927165228ac2f6809f12fa1026656900b0f450fa637389431dbe25e449b86cd12e61ac44478ae1144a0a443788a63013e14644b8844907021242189c1510626017e2d186cd0d9e25cc01a805f1c823aba189c6e7128625444bc8dcd264d034e04e80d306521274189809d124d0c4e04e849d0e26394c36182990c0a0e04069c443093a307c24685490165027604e849d0e262f0204ec49d013a1c4c36180d30626202c2d843138e263f4c09b89f1135626044b489bd1016416c01a40d38e26127419b850b01a6166c1f490d48197421c780409d8e26127444980270896032c245848d117215141948313013a160c2dd8a55042a1b9204ec0d90b360474285809c86272da421d40cb893a1b0c065880b026e127401a8f5f1be504de0a8823d0e1a0c4c75285f3080a156c25a859f1c92294c09b403d847a0c4c75285f30e1a10140a8855b096a167c8fd8a530a9600f21cec643261508f61ce883906261c3411e86610cea19cc3f181378a96015402c8136847b20e4189870d1d4a1b2437f823d08121994348912500a910263868313073a20e45f5803d00b21022364c54b107219c40a8439d873a0c4c386802f210637fc3648611101600d458e86d513a6256c549897290f70594302483982a21c345b9482d8dfa1bec185854a8b1f188c4ea439d805e27440a886d50ab60142189c313286e0542189c80b006a127475d83130e1a05446e781e88627202c01a84b3096e0e744d089e9062625121cec4b70966202c41c802f105a0e745e585190b1d20e640584a9096612dc3868839134626d41a1887b0f9e316a43dc9b510b32bbc4904839805e12dc25984a9101600d47c9870d0ad220b42c7851910722dc45c886d50df624544ce89af0c6a3b4241cc80b006a00bc38684b7096620b42c7851910ca39b46378bb8905b20cc3eb880b006a)) (q (ReplayFast.packedGroup 6 0x248c11480fd1a520f542f645879356006425e8587109a057c491414d9356279c0a680bb094a27342d789db07aa322c0b286768b5f00640028f210bd2054422685a3219a1aa42cac3cf1dee33c20a6c981135626f44f38019129e1654790814d0906106a2cac9e707aa059460a4587929e26f404389e702ae281c4cb81651a520f5420d455193f2253c4f3844f092e12b456f89ab167221243f38157184a265c0b281510d2214642d78ddc856b23d446a8a1680730ad401c409d83be027226cc525122112e601788e8819b0d2471a836c816f1ab44488aef14b6348c7858fba800b140c002802f00323c842f485d51a52265c0b284e515a613f44a789bd140600644f38ea3019a211a002c02f00323c842f485d51a52265c002816502a2168c4de8a0313e2139425b84b913ce078c4d58453103a208c5128bdd17020d8439b85d280bb0d3466a400589b201742d0800480bb00bc02e80b70031149e3258c9c89b300bc2ce84d909fa01ac2ec8005800a16d226cc02f003216742fa8d9c88b3421c02a40b78bea0172002c33d09ca00bc27e8503137a02dc2ce80051a46281221dcfaf050e01e45848458816f02dc521802f0e6236744978215041a00644b48a05247e10ec16382c505da3b7c194908f13f110ee1aa802f1a52281439880f106a601044de8215067a104e23086e28757108428e8572822f111c0e38d2080d701ac4cb81171be50ade2908742822f3dac03589970e32260415b89bd022e37ca15bc997059a2814358889116ee308c134816901020adc4f8921904a71b7412986da856f265c50286b111222ddc73f8c23126223dc485885880d7281403589f1056e27fc38c8b5b126223dc56089bd0d5a2244577845520223ee44c0406b856e27fc38c8a050db61b742a682cb228226041f6806b1ce90ade38c85870c1a19f2124c6a51421084e0bc862f03eb28b43a241b98b3e2ec443885b5013b0cac30f4019803248d40b28019013a12b44f8821313f225a40dc89811406093422381f4813b084c790809d13ce0f544de89f9037205945018969049a27c44c081791262235c47b933b03362a5c1a281b704921eac428834a842700642f381510b460dd482141b9803206e4109920902ca2cc2109c1b9013a0064904816d13ce149c4e641b993e2006404e89e712d224c446b88f713f206e412f8f4d15a6066c3e987d1166e29cc3f585c7193a0ffc15b89cd0756084c4a743ab89720a6c5e08c7916220d3c53542b786c21a9c1c38475094250cc246836b0286200c059873f01760a6c00e8c79195a280a0dcc019013a279c4b481b9129e01bc7a68ad30fa21fac109c16522a6280a0dcc1b900de07966f9803483730a6c79087c9012a2efc7d9416d939a37740378c64804f3c841ea4019803226040b6894f013a279c4d58027139a25a40b28a03037227c43fc8dd2837305940a8809d140600644c0806f02da253c01389ab13ce25a42cf80fd0dc2111c78285830bb61f547a640fd82ca054450189ab0426079200cc969135605b44a78019013a279c13180fd137a407c04381570b2a0f546948f210426054207ec151056e167c4b4816d129e26ac00c80270756203c3d680fd0bb606e432f43ab82da253c04e89e71356009c4e689690756280c2148dc5082639ca1d5c969135605b44a78019004e27341d59025067a0e52209c19513f10ade4b4816d129e26ac04e89f102f20ada1d5c36106ce35a44fc42b793ce05945018b891ba61eac795858282db059404e816d017226044b484b1004e279c4d589cd14060544214824d056e27e40cd8367075627c42cf84130b761cc419e8ddd1255104e4b4824d02d221c40db861b0f4e18d44418e5c8757066c0fa8f2b19dd0ade0a88a03013a05b405c89690962009c4e689ab13ce168c6358035056e276c1cf84e51826341c442439f888e11b42358093227d0ade2d184b10a060ada0b6c9bd004e02ec04e89e7135627344b4893111ae05945018151085207940b689f103c638b44ed8d29006a2b4c91f8263073e139427884f307562bbc31787df0e8a1d94045807118ce1f4c3e88d350fd643fc72e43ab935625a44f3893111ae23dc3e787e9100e22043318b811cba065c1b18aa0873f114c40e882315de28945ee884b18ce2e0423b8c9083cb07944de422993f23c8447841e58eb627e20b6c5db0755032e19e8e74804f009c0b681e5137a13644c08443094a02744b481651406054412680cb13f207d44f88229156a0e7a0fac19b02f2393475640cb92d20594501824d02a213644c0855102f2032c01a8ad30875032e2d1838122b62c7c0a180ca83cb113c04e89e702a207940fa83d483cb05b44b4809d089e279c4d58165140610a40a884a5004e079411485db13f23c840cd839f00de16f468a8f4c873f08a42cf81650825079622781e303ca114a0fac1f51e4107960b28a03013a279c4d589f10c5e113c0f189691262235c47b882315de34d44258e5d0c5a0d2c4fc9319019905b60f2809d12d205944a789e702ae26ac00c893111ae23dc501815108520e7c4f881e31ba639cc40788090efa1eb439a88831c96031c6af8cad1712454c72e8071044605b42008a168d23279c5d38a0283cb0794221849717da456a0f2c969129e26ac00c809d13ce0d840b28a0308520e5c4028a9d0702370a04ec09d02ca) (ReplayFast.packedGroup 6 0x106c4848043008a00ac0238029005a009c47d8165125206bc06480b911f230b448884431832160c27287ef03721b8a064c31f0836242402180450056011c014802d004e23ec0648911117a4dca064c4b10836242402180450056011c014802d004e23ec0b2892900c2019c22182f51f060e5c19e83610256123406486c32652120e3828930863f106c4848043008a00ac0238029005a009c47d81651252018403188f9185a244424b8927063e28ac407809f17310e9e0308063121a139c1d3441b895a24c4382802f0836120c31a8151147212f436e8e0b007e299c30e82af1f5512f62568931090618d451c82ed0e0a01940238045008600b4014802b1586455436e869d12020b2c92c4483808601140158047005200b401388fb02ca120c49444ad808601140158047005200b401388fb02ca24a431f84839ec63db220dc713004e13341eac80b0c710c7e7c18a0b26e50bd640787ad05090aa63d38285808601140158047005200b401388fb00ca01849b342599a920c9208bc355022d08ae1a6846a804f08ac496802702a108ae0158047005a01140148043004e1cb4356889b0e6a066417d86d1187106e6165942281f71cd417d8198804f03ec48e85a3004e16d419e81af037624b40dc93ed172e13940e38d23121906e60d7802701f606e448e41bb8372168c2da8bb100de4f7207dc22b125a03ec494806500c609640378611120a24640dd832528460bd41658285187106ee01385a300ca01843f587ed0f4e34d40dd428580de241403180670dc61b742728705000a147c17a85791e8e066212cc02701f624a42d485a3035e240c3d388831eda18d4767422b81f624a401385a300ca018435788971a6a2cdc0ddcf6d0e5e06ea07dc027035e059449680fb0e0e08a649880fd80ca018c357889b0e6a0bec19240fb8b46196430d869901f608ac12c402781fa24b42f389090bc224a4015802d008601140238029004e1a740d7806500c608a448089030f4a1eac59b87a716ee203442887ed11063e0c1a1890d113a2414560880b0e0a0a12114c0fd125a179c48485e1125200ac0168043008a011c01480270d3a01940308229032206ec3d58b370f4e203442887ed11063e0c1a1890d00ca018c8aa87050e260a161928f6d25ba1bbc002422981fa24b42f389090bc224a42d1806100ce08a43d587a7101a220c1cb83610bae18d47b6422981fa24b42f3802b005a010c02280470052009c34e806500c206ec74d8285055205a411482868553179c35382a917ba213c14d89190dba1c1435b92dd000a045426c429b8e261b72142c5e712120b2c14286a704be09dc482829b1f060cf41a1890d08de1adc8aa429b8596203c39a8f2c850b179c0b4806500c2018c114828505361ae447c83d5101e1df439a80c505160c7a1eac9091f060d0c8aa890c8453242411482a98b563e0a114c07900c2018c403880f15de1df406388f9012a317c48640fd8d5a225c59b80270d5606bc0328061120606ec74d819102d203f4359889717ba0aa430583d5050e0b2c11443d584be24141ba909f0d9e24c2154c5a300c2019c32c85e30bae3b9448442298d5e2d74a11416d869a11ba08ac5a30702175c2448a51091903f603c8e9b00c2009c0d78903005600b40218045008e00a434e80630d66224444c8aef16da031c47c809503562432013c5db0bba242449685a300c2019c3598897166e2f7474d8e610731006682c8576800b006408a8027003217d400287131d260542013c027137a001400c81e301fa0a6414e8981129e3ea4166880b132d03f600c80fd0bd20014099c7130d8103f60138f21000a202c5344027804e19840024027800a13e431040058032279c07e81651406009c002886321b6253c0e98157022a26ac214855b244a0cac44f4005826627e4013816501fa00640d78115135605b40028445244a0cac27092d5265505b64e683671406279c21488f71262276c6ee822920fe34140a78157105e190c320879c8267009c0e98018804f059450180fd13ce00640d789bd02660f54013889313e204544d581e3029b10a46dc4027804e253a099cf210bd21752013c9e7003205342f480270265053607e80190b961b12099c13302ca00642fa85ff1356248c426841a8267279c4de816501fa00644c090db16aa17cc79081e307aa114c577884b083503f60b289e701fa12c44a78157095a26ac24b8a03085204cc35d8c490ab504ce0a6801902a2308407e84ad1356279c50184290962253c0b681570bd200942278adf092e45dc0c880a90ab60a4c2ab87d50a821404428813282db00640a685e901fa12c424b8151088e30842d186a902da00142ca414d81fa12c40a68551130108a611489e6829b279c07e84b1129e055c4fc84ad1356113c56f849702ca0534114c9db1bba41fc6748690829b03f48aa86b7095a12c4012844f15be279c0a8806f282a27c4002899700320a644a7822d055231a40b480790f9e404c5b88d528267146434840fd803204544f380fd029a21346408133097a26f400c815f03c619fc1ea84831e4104ce07e814d109a2f146408019130226ac4de89e7094a27342d7822907aa114c20b81e281fb161c25280fd109a273413189ab137a279c00c81650266280c0a884290b46313c4ed8d29089a29fa07ec9cd135626f44f38c81178a))) (q (q (ReplayFast.packedGroup 6 0x363205cc065070e019c4738011002a00bc09b88e911d602e423d882f17ba380201bc06711ce003c00a88e5006e080c476403780ca03ec477803711b6176c08c82bd11d5046607d88ef00ce239c472800f002a10a408c819507250466008880517ba2d644278eb7189e03d625c88f6806f019c47388e501f623bc10d88ed0bb6046446f8037082e23cc46e80f5105e3d8208cc00f0022021c06181190ee5086e03388e711ca003c00a820386860e54402811996b23d82033c0fb11de004c0078011002a080c47680671d22238c08c88db0436237414288e506860e54407877d0f5a392c65688eb11e6127438b42858232236c10d88dd01f623bc0338e9111c6080c009800f092e110c5bd88f301a632b447585830f55086e08c88db01f623bc0338013001e004403a85e911be394c50c88e4823303ec4778067040623b4009800f0022129466388df0436046446e421b8bd2500a08cc17916dd019e07d88ef0026003c008816511e6019c63f840911b9019e0b288f301f623bc03388e902a2168c08c871311d6003c00888db02ae38045cc880e840703ec47781c98bb62a2207dc0fb269d06e65548cac8267125479440fd91ea2c4c6d140fb90da1f5c6d140c995d2060c60940b98a5e146c002813711d5019e38286cd11ed01960b288f280c7178c5e7822f1659018623c89be808b0c3416081ed058603b402083d30b4e010c0718857236e00bc090860d0c321b7431a865b0e0a1c2402286e309ca304c1f583ed0d52112c3568891111e22643db8b5910a201844ef89f513a6271464583ab0a3641f41b684cb1bc61ffa030c0270d52112c356888f16b2225c5398061136223144d789ad0a3643dc83e40618d52112c356888f16b2225c5398b3711222bbc16081ed08a6115403c80631d520a0c03084bf054a01940c281c90435019625f82a5030a07241bc83431c8a267467a899a80c301e41418169001a1aa422580bb2466062c2d48ec7070e0d243fd873f003a0194555895900c2256a032c9e31e962572031c6ad11222bbc229800d08aa2264428888f16b2289444b8a730782009c150806300c225c44e48a5b1ae60eac50d857f051d018e0138973137e35cc52d82310e461a5c6894061804e146c1188ed31bd9011e6f28974808b0c3416182c10086169c076861910ae1b7438487050cb618d40f680e3236e00bc09089d90dc627944fb8a010082169c30684e518260fb44dd86a90896272c01385cd1352146c46a88f500820f4c02289ef1a0a0da4023834f0b8a285453c87db08fa0efc41587b70995011e013851b10ca21ac3db8851099643041df8811124901161b885bb0bee05a46d68966808707b4076802d878a0102015c9d702ca2762014cdd72351001e0138007001e28f2013c0fd125a019401389150a0600a447c84b1073e10c2014c063122203f44968027122a019462487131232347c61c402780ca018c4888043008a00ac0238029005a018447d80fd125a009c47e86cd126204dc38289192416242418281b880cb03f4496806712020194308891880cb2434031891100ca03f449680611e42367c48a406581fa24b4033890100de01847908915121a059449480631222010c022802b008e00a401688fb004e019448c85cd1bc2120c5f8406781fa24b40308f21122a24340b28929008601140158047005200b447d80631222009c47e806704c6032404388f900ca0a7448c80b9189e17344268909178a3c7c57b40c981fa24b40308f21122a018c486891100ce019448c84e7218e313a032c0fd125a01847908915026e1b34498406380c203f4496802711fa018c0328299053a240447c81d3121a3c840438915140e0e9c064890480cb03f4496802711fa074c07d891900c203f4496802711fa2434790891502662424032815f123904ce07e892d004e332447e40fb81f603f4389892c81f703f44968043008a00ac0238029005a018401388fd1ade333459389090d3a2434790891500ca36c448c4065868600ac016802700ce139c33d8a6080c30aa407e892d00c22404037828480c303f44968065004e23f42f4813301f6018448640fb92320aa401388fd01fa24b443181d311f2347c4884061804e23f407e892d00ca17a409989190552018c0338061122202e42bd80fb10a9018601388fd01fa24b40308047008a010c0168063005200ac0af8cc918fe1a7448488f90686021c7c18779018d0196154802711fa03f4496806500c2018c14c829d120223e417d83250fd61ddc3e8910f1222074c101890c8553009c47e80fd125a17a40318067126230e409b89190e0a1be463d88f912020e9c7298911017220a2114cd950de106660e3835508e103f6358822901fa24c40cc806500c6226444d88510e6a0c9417692dd0a3241aa114c22903321c540238045008600b4014802b053e24145a786d30e590a7e387841116d6199414f419992520aa4032806703321ab417782fb112e24144988d350e121a3431a882c85eb111c76642a99252019403381990d5a0bb417d8897113224c469a88510d1a18d4381851925b90a16367890483331abc5ae81988373246428d92dc8173146c2928c38804f009c49686ad112e2cdc1424027804e02e44868f21122a12b449881371232139c9bb82a9109903264058918817302e48a88918817302e42568c388173) (ReplayFast.packedGroup 6 0x26bc0f2920b24ba26744a0816513ae0c042f489d3014e273c09b80d3000a26fc31f8bb905f64f5a053c075135e079492e89412416267418085e913a605944eb80a7096e26fc68484a9000912de92e88788953275c68188550e6a21343908bb90c6a28e436e82ed20a50c0603a89af03ca482c4ce815f13a205944eb925d1282394c35f89bf0952273c68f8d03000a21343e8891f14c6274c1768fc10b1d07960b281e4853b0a745c241e580ea26bc07ec9d70e26074c38289cf137e001468f8941053a218c07e8d0913a503f6355899d0e3632c2053c0a700de1c1407e40a780ea45544d74075814e273c03a8941035e1aac0158cb7133a057c52f89d0814f01d44a084b70e263f4203ac1e512e601d430889ce80eb07944b9806f006a029c18080748537347c4df40a783ca25cc0378035053607944b982990bf226fc664899d014e1464355802b035e296431a842902be27441a189d31192055c6818b7f109a0214316885b0e4235cc0be45f9814e274c2b486ab005607944b9815f13a211d485d8ddd133a1c146c040a793a607944b9806f006a1aac015815f13a2029c4df90bb133a3604180c70505371b3c00240a793a6029c42686ab005607944b9829919923c9a053c6ab0056057c4e881e512e601bc01a82991192216c6408809014e26fc664899d1532321c5c0816900f202141b2862d0c5e0a240df82cb060230da053c721178a3204464845508fa37a455f807d010a029c317858283cb021c0af89d10d5607944ce8c87104e2bbc3e5884b0056340c4e78f1705350796043815f13a2301c40e882715de28943be87cb0e6a212c84081e5137e021c8458a6306322ff20f2c6ab005617fc4648e870b12273c580815705f637dc2be85f5074d057e0f2815f03931c1400241bb80de37820afc6ab005606ec0af895b0392176e99489d2839307240ddc77313a616742ed85f90ee6274c37381e50e2637744df89cf03760bec6608abb11620d843e88bd51bd506ee3b989d30bb606ec0a847738d5600ac46c86ab005618fc2df86e703ca1c4c6ee89bf139e347c6608941116246e45e286c48eb71b2c4ea41e58d5607922afcac1135d07964ec81e50abd1c7e9348c0483cb04dc86881e48abf27640a8901112e600ac0f4855f13a21b6c56084e5135e007c4ad817915ea25045d1824d02f21c7c2c9899d000a3a2c54989d28abf27640a890110dba2c2c81e8e0a85d3016c02b855e823b0474174828284db01e413647578c6a18fc51c80048ea3080c78145b182aa053c2d840c98bee03223a4c09518261b643a147478ab2352a3a2c4431e691d0e14b91aa8e83142c5cb42178dc6085c6094135826a272239fc499005105de95881768e6f120c82547318a161b8a397c04f0f7e093a395c76503851ca65ac907c8e4f167c9df85ba8e4705742dd471786b6167c4998dfc8e1b053c2974473895e11ca385c9731ac626221cdc44707351bee5028c2f13f11be680191590ce319c43378e688ddf27944e591d70a3600bc4ec46e19ae610c42e146c9878a1862362c9d30d8330144ce46bb97c6270235ccd03127d17d616c929683d338842fa81e88d2f1b340024691860a06520beca99040e05f2280c8c90a02274233fc2a903290ad665585ac816f3f1c09e4027804e0ad2007c00f004e02da109c027042507d601381f48697009c007834a80db003c013806c81b7009c06d41fb804e003c0fd439d801e009c1ce450d801e009c286467b804e2f92179c00f05e519de01389248cc7009c7014661804e3ed232fc027001e3b2a31cc00f004e2232310c0271bb117ce013800f21bd17b60078bcc8bcf003c0138d2e8bc3009c9ba45d5801e009c7dd45cb801e1e820bec02702f916f60138a76821f003c013810e8a73003c0138538875f009c00783ae819f003c01380ce8b63003c0138ee68b5f003c0138fee8b2b003c01387748b0f003c7034583804e22d22bfc027001e30422adc0271cb1155e01391dc8aa3009c8934541801e009c7a4452f801e009c85a4501804e3b4204cc00f004e026227cc027195d1366013800f1f6113360138eb0897b003c0138d128973009c00787568963003c0138ab68603009c0078300895b009c60e4497801e009c487448d801e009c4854483804e003c7d0447b804e1e3a218c027120d106e0138f988823009c72f4409801e009c74b43b1801e009c50b43a7801e3c921cac00f004e37ba1c2c00f004e3b5a1bcc00f18810c7e0078722860b003c51842c3801e009c50a42bd801e009c3a842a9804e003c3a042a1801e009c3954285801e009c3a3404f801e009c027421b804e1ca2101c0270e9100ce01380328387009c3a241bf804e28ea0cac027182d04ee01388fe8233009c50d40fd8b62001207dc5d704fe06a40e181bf051103d62fe83b081d7112c68c40698bd6168c03440c392263b8205cc13b0919019e0cb81a312c101968088a94806f1a9c257809502d9003e00780fc802b2bbc628401388962882008c5eb06f6128c1c2400f80ce239c0098011001e23ac14987d50f22004400a848120d2149407a400f81f623bc00780eb11c5003e032803701f623bc05c88db10c62374009800f0022102205cc0b911ee00dc03388e7001e004400a81190a5e149447488eb242e2fcc19e8079072a203c3be80c28233005403388e70026)) (q (ReplayFast.packedGroup 6 0x232417281fd0556048c03980e90efe19da172c8c90f5e19da0d8c9d7059a0a9c35082ef0cca2244447889b05ca15fc5bb8a250e6a308c134875918ce4114190821d036201c405e85ca8d4301d44ec86b1206e226a333c68d040e0f6c0df42e59312224444d8735111e28945bb82cd00ea276434182e50a322a3c69e866713a6273c177857f08c63b7c29190450e5e0c82333c9890e2a2d3c36989d485cb262417286cf139e276c38a8b4f03ed0b964c482e500ea276423a86b113120b343418891111e226c5bb8a250e6a308c1348e8505de1d64633904506423bfc0d8821d00e2172e057824f0f7a1dc2172c07513b20b3413182ef119226fc3588891111e226c5bb8a2516b21cd461182690eb20c840b48ed30322058c0d8821d0482256c2e582e50d81199603a8df48c7b0f7c2294611815a0a440988ca08c0b354436b45ff88ae4b6c04545058a3237742828aae8bf718f416145f9836a1c0c30d82b906aa4e622f6c355049117a61d3857a8bcf0df484f40398bb200e22edc5db132a00bc36a89d88bb744cc6394599861a0c2c02a86651506103430e82af0db9164e3508b6b00aa375c6ab458985c231d22bfc89b0e6a223c51282f904aa0c8a2b7c687073a049e1908127064d158e0df8f448aa3108c2b7867b064512964488b7704d2226c39a888f144a411414888ab038601c47894259814a120a0fac571064e042c2f64067817615444f489f5026e277c01789d3119e26d425284e704b222bc38283870d8e25848af824d03ea21341d5862f00da1b7403382f7143912964da8705017615444f489f5198e3f4c2528961191e18141c381f50fd609343828137005e188c4f986dd1c160b2c585832107e63e5c2cc41f592f225844f48179119e1e9c3e2862d0d0239f40fa4551805e04dc38281e902a1143602787be8a0345043718b0f176112de4bd8087129112ce3348c4481ff01cc07f80e689531c1434b44a189ce199c530402b8d2e00aa24ec62d037d1056150881a880f10ac019881a87ab0b0c04f8c43037d0dfe2d186690ba20df630d8233846606a20e4c86b10da1e443d68735107630cc0e4435f8c5e2bbc316884b06950c061bf91b4853b0bdc154429b8ade0c9a14cc6b9133504d609a89e284bb0204044869084b3277c4e285250a360014017807484231a1470641e5a54e4f020edc35d237507661be8ca283a7168465c41c1a3121aba0ddc179160504a60ec821103b5036e4ed82fb00ea27642b4871513ae09343578897111e226c69a8a250e6a0c9409480db0c8e191425c40db849a0bec0818d670522435c1ed83f701b5063631f8c9c82bf040c33b40fd873a359a03ac15f13a205944eb858f02ca275c03a895b049a00ac382815f13a203f48aa8ac10dba25cc01a82cb1e9d03f601587050dba0b2c0b289d700ea256c126802b026e1c147058a670ace274c07e897300de214c01a40fd82be27440158705026e382c533856713a60b2c0b289d700ea256c0bc824d0d2a45741768756814f00144058de08057001403a895b0d56029c4d7802b0bb63784037816502a22b0403a815f01fa304c36c81ed210e09740c6821682fb191416140a7800a029c27280fc82870aa433b40fd8d5600ac0af807512b627446f0806f103e25ca053c0050d5600ac0af807513a2256c4648de100de25cc0bc8af5104a09340bc859305b20b5c410834503ea1e943d18aef144a296c81785d480eb029c0028075133a32dc4a0817d139e03f42f481651a3e26fc2508cc906f61ea422584070912050c0e08563082a45ca053c075133a32dc4a0817d139e03f42f480a7053226ba03ac07509ca312c0be89cf01fa17a40dd8d7f1282055c00286ab0056029c4d7807509e213cc0af89d111920bec0e985290a5614bc12c850c83a7001417d817d139e03f42f481bb1afe25040ab80a7135e1aac015842902be2744311857b13aa213442485a310122b845c08d7b0de106ee00280a7135e05f44e786ab0056057c4e8834300ea13c407e85e9035e26fc6ee862313aa168c0e981bb12e5074e21488c905f6074c42487e70f8220142f3904514f5074e5708b590de235ec23c417d81fa17a405389af02be274409b871306be3b64844849d000a31ec4a0899d137e25cc1a190e3185103f6355802b014e26bc0af89d303ca03f42b4813706be12cc24e800503a6267207ec1e513a6029c4d789cf01fa267465b894102fa0a6637387050b1231ec4df872512e505f6355802b000a273c05389af133a32dc4a0807502be27440b281af119205f44b9829919920a6a0bec63f09e213cc2a8862f116215fc0ca84210ad60afc32882ff055103f6355802b014e26bc03a84f109e607940af89d113a613940d788c9085203f438280051a1218fc4df8d7f0c5e19dc4a086e30afe0b2c42d87c50e422a645c5816302f90796355802b02be27444e980a7135e01d427281af119217fc4ce834303ca273c21484f309e203f438280050c7e18bc33b86e30afe070c165885b0f8a2024390873d15320e645c58163003605f60be8f8f060907960f28165014e26bc0af89d10e262be436189410532228c4b941e58d6e03f20e9c9bf0c7e140207ecb5b00e9029e053894124ba0a742fd80fc83931cf415e40a780ea139405386da81a716ac13540a783a626fc0e48d1f07aa273a03ac15f00ea) (ReplayFast.packedGroup 6 0x41c44a0430b87ba0d1a0a0c1410dc5092637186dd21620c2c37a91b506020ccc1948055215a092418682cb1fbe1c0a11fc37113ae1674009853b03e611dc01f803b05c618d436e86e3047e2a6a29dc59b070247a223bc59d236a07cc10683290b7511863348567210e0cc48da43718b3a00e669e803900510afe0018e7d1d2a3a842d7423f8b3a004c4e78ab106aa26742da8e5d0bbe256a11cc6e3045f2e7c0f68c1283ab196c38385990df902fe2fb8370813314643768bf680fb14ec142884280c7190404c404380861862014c7071659004e05f897300e626240098063045e3a0403e81d51282127c2258028845f01d44ec822f017e25cc0398989002601f4357888f144a1a0c03181d51282127c37c915920064f24176861717ed075605f897300ea276400982390d5e22445bb854517f90636357889116ee39f206dc62f0319004e4ed807513b208bc11c80bf12e61abc44d8735111e2894570889714e622445bb807d08ea1a0c2b48fe505f6411473e82910322036c4ad801313a6075423182bf093604bc4ce823f0971004e03a89d9047201f403185691192004c4ce818d13a20e046f5418d8686348c1f084f881b701f403a89d9017e25cc4ed822f0d5e223c512932913a61d6c2d18fe5032201cc4c4847521a2036c6618635230902fe03a89d9045e02fc4ad86af112e29cc2b1846113a611dc0c689da88ef11dc2b1c07513b202fc4ad822f0d5e226c39a8989151e22542a2c2cb15c91186230875b13b611de1708ae488c301f421bc44b17cd02fe11780bf13a6181c4ed81d5151e01942c58b96846b07b460441e583023ba20a5c14b014a030205fc07513b208e403e80630026267420b89d1068611842a2407d83ca25cc05f89d10c0e276c03e83d31f5e01d44ec82390d960b944ea40bf80fa18b4117407d80ea276411c89bf045e08d4356889b0e6a223c5ac8897166e224457789d103ca10dc2b488c9020a158c2728c0908aa07e40df81c30f161d9423b895b049a0c9477a807d017e125c0de447791222bbc11c89bf09ca115403c81e512e63024287888f144a11dc0c0925b17ea319c4c4456383ca25cc2a2cb33172e2a3a23bc4e51812115417380790e850f6619e8be8846b07944b9860713b610dc03a89d9047226fc11788c90d622244447889b15de2b8439a90050d9604144ea859f046a14bc19082cb05cb1b8c2728c091a460cf441f4235a1322a3c31a8b971aaa30220f2c07513b208e421b822f137e1ac44488aef11361cd4082888f144a2b8444b8d3500e626242b482912062298c17283d307b245040f291e50f121b7438489db200a0aa412386470d19079603a89d9045e01cc4c482e507a64504358889b0e6a10dc192824d12b608d44ed86cb13aa11dc371859f03ca302223bc62d13a10b9611c807513b208bc4df86b111222ddc44d8735086e41144478a2514c640c4577810515c215a446481bf0f160564192852f200a0b92098c12d026211f221bc4370e120bec4ed44378dba1b6c60482e305ce172a069d2db0112034a18acb771cfa2bbc5b88b9b062a10dc22a83af05ae156a21bc451210213e218acd230b5a05ec27c42b38c5618a40ca4239935e08e459a89da847326bc28582b3047225ca159c07513b20bec11782b313a21abc4d7850b0ad22324039862f13121b8c05ec88f144a0a4444d873511222ddc1659141064609a42bf83d3017a04042b142b380ea27644d782b312e601cc357898911222ddc365850b13aa167c37182cb2282099c1ae8a0e856726bc2858239972e3782117c9d722022624039831483ab01d44ec86ad111e289457082fb0c7e330c56e8291170611dc4df4145888e08aa031c06313b607548808de080c701d44ec86b1111e2d6411789bf00c6075438781450a322cb4362406383aa1c3c2a584370566018c4ad89d3033619944478a250eb208e2240cb5906ce436424086410bc107560ea82e593b608d638486a083ab275c28c807513b207544e9863f198507564eb807513b208bc4df85190ad21994448888f11362bbc57087350d9627540ea89af19420bec8398cc1221202b48028105050a1e340ac8b5683ab1b3c4c481d50b463554604822f137e43442c282fb22120e7c4a0422f845e08d44b98073047344044c44235a87608be2a389db0f9a151c4ed82fb1ee2075428c8665111e2b8466082e503de15120a2c1d50a3201d44ec82ed028a08d4117823913b62b34172ccc1057e151462289d284731bdc350422f828a08bc0ea82e50dee08e483b899c847301d44ec81d5028a0b9437b8547137e08e44e8830b045e14641c386b3111e2d6434c869f12b61794362469f931222445bb889d062b50ec4b942398616262411c822f04e2274c18a899d06ce4ea44ad85f10d310c5621b85ef0d3d0b968808310828b05142a5831483ab075417289db0d43181c86885cb92e601cc4c442e58f9a43440eac6f313b618d428c81d50cc9010e0f781ed00863bb402a42ab888e2cba0fec70718ea1b6c1f69140836302ac2184123814a0aa2074c2f90585027614b85f70e3901ce177866511222ddc6118169059a09a444d8735112e29cc3ca81b1054e0c8c1908f1b12b6091c36981f703fa27442cf8bb11cea177c2fb89d3133a01cc04e82aa80e70404091807301d21e0c3c08285073a2b420fec101059a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d44ec8263044226bc0ae80650dce02944ad86b1112e223c59b8b59027a275c126827701b20a9c12f8ea9050605a415281b7017606440cd89d3022e42b400e8b17030e112c030859b03e5045e052895b027a275c126807513b21ac444b8b3702ba03647548169036e066c4e9806525d612cc72a40d980ca02944ad8277027a275c126807513b21ac444d8735111e2894373815d131207dc08b875918ce0bbc2d793150322027c192894113a605242d18669213e229c2e883a501b104f603287072022037658b81f6814b019403a89d90026273c11089af04c623243588891111e226c5778a250e6a0374052845308ae139427884f3189a04f41658323064231cc0ab89d70116092c395413d80ea276411089af0d62224457780dd014a1d8a06ec06502ba098c17682ef05ee0be4385898904be0b84754818501ba162472a40dd93121b9c306804503de1e1c48b83f10585029603a89d9044226bc00989cf0d62226c39a888f144a01940ae88c90522027c05282cb05c23ebc191832103ee455c1e9814902ae055480889410e0e0a5c6be89d7133a092c1a18750814b01d44ec8221135e004c4e786b1111e2894148809f11361cd444c885116b2224457780650dce0574464813d131207dc08b901113a21c1c6f4834313ae26740ba86a7014a0a5c0108d7d01ba052425183231bee26fc33d8b4b0c220b0a0bac221135e0194373813d1312045c4e88343133a07dc808870713ae01d44ec8013139e1ac44478a2505220a3c44d873502ba23240e59233128205d43178157014246cc19189d305a206842ea413d80ea276411089af0026273c358889b0e6a2244577815d04c62324153825f1d5248cc0c2894113a2055c6f48323064a0804256810702163002032c15d00ea276400989cf044226bc46489db151e019412f82e11d521c643418b970d62139444888991136300457788510e6a114c19e82fb027a48cc0c2894113a2055c0428bff14c237a42be8323064a14a410085fe827b276c17d867d151e01d44ec895b1dbe274c843813d0bca4baa0aec07513b208844d7807902ba2a3c5638b9682bb08844d7807900ea276400989cf0d6222445778457047a139419e83e913a20d0c4ce889b0e6a223c5128b970dc62624165827b02ba1d6417783dd03220c8c1908157048234c44a043dd80f208f4272895b0dc609de03a89d90d62226c39a82cb05c226240fb889520221c1c4eb423d80ea27641108c01135d088603a89d90026273c223823d09ca088404a846512822ffc358851911322db41ee809f091605d2110c23d1826144c28a8221151e48ac8a382dc844308f40e389d12336275c2c7823d1826111c03a89d90442262412f8ea9245629140c082ed13a63b7c4ad42218c1a09dc4df8665111e28943fa8013139e08f4272919b0cca22644289427112e2cdc69a81c713ae1b9c60981f90a263ebc4e8844711921d0c4ad853b067a11bc257899d0682324472e8523069616ac11085f28a77466c4eb823d1826144c7d7874312b6093403a89d90cca226c39a888f144a071c4e88ad70b16319c17780ab0206125a13bc665111e2264512885104ee250424c853b17b509de8cd89d7047a144c7d78c1309ca004c4e7807513b22ffc68185af0a3226744ad8495030250cc143423d888e01d44ec8013139e185c4df91af1282055c358889111362dc439a827708e211b411e833d092a27441958025172e1b8c54781f705961d2c8cd8567064e275c4e9860104821a1c1268f8b12b509de34c86e304ee36f234ccb9703ed185e03a89d90c2e0254358889916da2fd41ee46178026273c2238471067a2e5c9838a8f03ee0d5c1f2919b133a159c4eb8665159e274a2ffc1bf21dd17962ec8d608bc315cc23c83f500d90a5614a8761189a022c0839296852b1dac1548f37044a0a522e5c3e1032909d63528274822f276c63a89d70b961a943538117128216bc4ad81850626029600989cf1282055c03a89d905de2324358888f1132226c51288510e6a319c1928df70646027c0ba80a504960b441d3857b0a323b8a08bcc7513ae045c2f0895b030a3dec36e86e30b760d4c54d45e180ea276400989cf135e0bbc464824d0d5e3b7c4488897111e226c4e98aef1a6a2f745128b590e6a1d6444a8c33020606440cb8193059e0e9c6b386351baa46142eb899d137e0d847b4810e8b9701d44ec86b513b631d44eb85cb128205c44ad824d0026273c4648897111e226c69a8a2516b21cd42f089bf05de30cc3ac8c67112a040c0cb819301560b3c1d38d671a9e0ec22f0c88f144a276c2e5894102e2256c595931513a5172e63a89d70026273c46481570b5e256c0c282871f4a01e44ea82ef0cca225c4478899113629cc5128b6d0e6a1d6463380c7029637dc19281910142005c12081d70bbe17dc4e9899d034218e453745af8026273c03a89d905de2d9a0f9c361236a427c37a81f30e15007603a89d90026273c358889b0e6a0934619889910a2225c59b8d35119205a40db81bd032e066c4e98b2b137e148c16182a90e7200742148e5d0b5e17cc20886250afa055400345af849630cc3138d67040e10040db819b0be516661fb807c8b170f4c31689d71f5e31d22b1c1c30baa1d942ff4545829e04c4191453b813e319a23bca610032007418e81bc87bb004c4e78079012a) (ReplayFast.packedGroup 6 0x6a48c2401f8e0a28a200ac1171a52004c00a84e50055005608b8d290026005400f802b89521b6a00ac17500de059408b8d29002a00ac38280671c4a159a015c1171a5200aa00ac175022e34a4037816500261aac070896f12e225d44be8e570b9a00144b687050ea61b6c36e8e0b12ee005431a8bc3055e04f200ac951049a4c9c34a801510c9038601587050dba0b2c0704175822e34a428c8ddd14b21c1433886fe81c30594070802b0e0a07a40ba89b31526255a0bac165002607a401580e102ea23344e189dd12be4b640cd8e9f108a020417682f905ee2f0c5fc8369086207247a9417582ea2a4c4ae895928563a7c1d787cf1056118c8188ab30285038609a80e126b905d6006800b0d25019e4da89c512f2019c64a894682d7270c64589a0817307b416082c50d4a4a8c51783310171057630c8a13078a22b4020413d87ce1872093c96d1cba254208bc95516ea00aa07ec561206901d629783271bee0b5c33f4073806a2652002c0051409018e17181ed04ad00766098144802700a433e801d12e619944488b7700ea004c039898900c6274407e87191ba21b74165914104ce0fb49ec40fd805219f400e897300e6262403189d10b3e19944488b7701fa0b2c8a0826702d22ec473a83ed0656359436d40fd805219f400e897300e6262403189d101fa07b42cf866511222bbc36e86e309ca304c4d78f3f08a621c419e85f10b6903f6014867d0b3e00744b9866511222ddc03a80130c3e186c1958e750b6a05a413382cb0dba1a3c38c40638026273c03a89d9003a25cc332889116ee00a40398989119216e4031871901fa157c0b981cd001d03f603a802900261c6400e89730cca33444484063803a25cc332889116ee16e4031899d15de004c4e780731312045c1e98de9228226bc37184e5182603f409380290026273c03a89d9092a12bc6ee8bff1281049e00e897300ea276422381c081fb00a433e801d12e601cc4c481ed02d205e407e41178d06004c4e7801d12e619944488b771132214444d87350052276c04c86cb1192156a04cc2d90bea09a43768f3c80c700a44ed86cb003a25cc332889b0e6a2264428889717ba2244577807513b2004c4e780731312232403089af088e2b0438c868301320cf41a08141182607e403140fd84ae256a04cc029002601d446489d9139e00744b9866511222dc4577889717ba276c3658061135e01cc4c48ac10e321a0c44d8735113221444478a250b5a05ec03183e10846303c84b8573072225044df836109320262031c55b0c6217d40aa887305fe0bf45ef804e80c33c2c6f4834314fa298410392df02f210442ad873b08523f52014c01d12e619944488aef00ea276400989cf00e62624464806113a2018c4eb913703aa26bc4ea8de901fa00a44ce834314fa18ac22b817304b903f600989cf003a25cc039898900c6275c3838593137e44dc4d781d513aa01844e88665111e2d6444b8a7311222ddc57788c908fe11e409785191a7a15044e940298026273c00e897300e6262403189d70e0e164c4df9137135e07544ea806113a219944478b59144a225c539889116ee2bbc4648361206215044e9802910ba293a031c06113a2188c03089d10dce00744b9866511361cd444c8851112e29cc4488b770026273c03988c90ebe1e1c03189d30cee0b642fa815504d24ff4193856f02121a2c2e1847b0af103667798577032a042416c826880c7232403a89d9003a25cc332889116ee01844e886e700e61d7c06c806312b503660bc81bb04ce041c33b40638dce004c4e7801d12e601cc3c3875f13aa01844e886650c5e226c39a889910a2232403180650a3246dc17685f50ced01962b98a270b95018e00e89730cca226c39a8013139e23242108429084e26740ca80690bea048417b82c280c31b9c00e897300e62624030860d03aa1d7c3c389d700c611844e940638b3e01d44ec8013139e01944ad80d900c610a44ce89330bee232c4d740d9803a25cc332889116ee01cc4c488c909ca1b8c165914104ce09a41e98109040e0652031c6651132214444b8a730026273c03185730afa091c0a782c3073a40e2031c6651132214444b8d350026273c031868c80cb00744b9866511361cd444c8851112e29cc69a889116ee004c4e7807313122324340824d00ca1b8c27280d905b2065421380631acd036612693fd064e049c0aa83a701f901961659141064e0f4c0aa819480c300744b9866511361cd44478b59112e29cc4488b7715de004c4e78073131223244ea806113a601944ad91bf01b2275c89b870718ea31cc4d78593059613944df826714b608c42a2816b07610366332926f112d019600e89730cca22445bb80731312032403289d6819331d40fe85f105963642032c9d500c2274c00e89730cca225c539889116ee2bbc03a89d90026273c4648a350c4e01944d781a10c4a3c2c15f869080cb01d44ec801d12e601cc4c4844700ca029637182cb03b64502032c6370cca225c5398a6f1132214469a8013139e232427280c9133a10a41b285b10af901864ea801d12e601cc4c4837113ae01844ad85df0b3a199444b8d3511222ddc2da85b702d2060c133823f0596092455386e280c3183c126801d12e6199444d8735112e34d44488aef0026273c4648d671cba07d44ce8ab11c1e29b44d7401d8026)) (q (ReplayFast.packedGroup 6 0x24da151c5750051028e01480a302ca15d210ec21d20a104ee3258ad08147028c4ba80e580521c2486886d512d503162da85bb0bee21c2051c22112fa25e445f8029014625b421486b5112e223c44c8d3517ba2d64428907f12e2031409386350806039428c8c910af6139c0ab896f093224da072c59f0c361864381832b01ca4e62093c4291ace1a34123812706ca04ec29082bd0e7a06e401a815707be3f520dcc57d197e0576275852e824f10a4346824725da359c1cb839107be40ec0dc40c5844225f4051896d0d6a2264428889717ba34d42148029018a06bc0ae83970722049c976868d07be40ec12381b9974e15f4290851d09d6001a093c22112fa1ad444b8a7312f20574537897b0b3e18d46c5812682bb00a4051896d12f208844be86b5111e2d6483f89711132214444b8d3506c20d940938429044222fc976868d048e04ec28c852117920b0c4b7841109da00d42be413b885215ec71f8034824f031401480a312da25e4110897d0d6a223c5ac907f12e2226442886350806284c9e0844b09121464648815d1a710316051896d044225f435a88971a6a10a41dd81270c6a284c20140a3827608844be80a3018a254400b8979033606e2062c017005216bc11080210bee24dc0ab86b5111e22645ac8b6d10a20314063809f00f20a8c099896f09ce2ffc28c8b22854715a44b8804720fa43a42bd40a38276005c01482210ad20e8c05186b50042226449b8b6d10a2055c06280c7013e01e4179897105462f84272839a85e70884014849512de139c5ff851922d104ee01482210b5e0bd435a889910a2028c2fb813b0946125449b896f02ae139c2be841906e60ed209dc89910a2223c5ac856912e2011c83e87b906c225bc1da84af0832309c49b40a3844225f42b486b511361cd444c8851111e2d6444b8b37070e16a44bc88bf0052254412683eb12e2011c8348ab30b9612bc49b815716ce30fc83c8153014615ec77982f302761ec425645cb92e215a402382210d6a2264428888f16b225bc15184e722ca313c69190c107ae02ec2c7ced31c450fae251802285eb00a411085af05ea1abc4be8979112e34d459b8a73077610641d9836114de25ec4be8951049a254473a81691f950eee4a8897d1ace18d4201859f11490bd61108569005217dc78c83bb08320fac17a896f0d5a139c3dc889912e221442be858f1d7916be110833d06b625bc2738d228b1f0dcc7c6455d8d6208822a9c3db0d1905762d3815c822f125408b4199888e066202dc67300b5145e95991b4898b131428b40f9898a03e207bc4c501ed0f4626283d089c313142ae401389c2004a26dc4db0025137626e80128a13142400944d189a2004a078c0f1002503ce079801289a7134c00945038a06004a1e1c3c30025141e28380128a9f154c00945438a86004a29fc53f002514f629e801289ff13fc00944fd89fa004a27dc4fb00250f361e680128a83153c00943cf879e004a1e3c3c7002511362268012889311240094445888a004a260c4c10a810576223815c81f71a9407d40018002198a1d7c3af1d3d162e2518d108adf002c33345559d7e09da08bc037022d06c605681b08603004441b405d888e017212ec5f10aa9016e02d83008013002412e4115889604522acc00b0cbd003600685d485bb00fc16e41c18ab207020ecc5a703b1157e2d291848187168c061430388860c0a26bc49509ad15163528d6a8267110c099453b8a263e1a271cbef0569130e5da82b489832b6415a44bf89c6004a259c277057e412412b44a98d9e01ca00ac0150bb511fe00a86fa88c300543774431802a3b72205c015259901ae00a806a87d300542614027802a009a11bc015046d0f7600a92ae874b005489843a1802a492a1bbc01524a10dc600a8dd0868f005488b42a5802a0a92160c01512cd0afe00a89e4856b005446a42af802a1c62151c015097d09ee00a89fc84f300541514277802a280212bc0151351092600a84c0847f00544e5423d802a26ea110c01512fd080600a894c83fb005430441f3802a27da0f4c0150c01076e00a89ee83ab005430541cd802a180a0e5c9dd252615f20e4d0d7081507061bb84a3091105ee6eb86f71b09059663a87070db605940ea865b023e290417541658e0e075432d8bbb0dba1b6c7d786fd07ce3eaa072ca7103de0f2c02a407796e2068c0d0813703620da415082a90ff6206c3cb842b25da19dc15a80e5068e01fc03b4137869e1b82021c0430c3504ae32a8063854221f2017c02f1406253c002813713e205944c0817511222ddc0958079037609ac134896902d20b2c55e86e31826018c33e41758d620012095c94f0e8a304c24c8f3302560cbc953867c82cb04dc4f89101000a097c8d791a705c2140c19e8c850d5a05a457f4137a20204dc02fc2e100bd04de00289810d6222445bb813700f23c5c0a8413786aa04aa017c015129e110c0028683026e2604017806a82a301e437184690b420e82017c3370a1600ba09bc0151d4e01aa017c07921f900a60178028822f50cc1b990cb1559038613c8dbc814f0f242b0403582aa1c3200ac015006a1aac36780a70009032e01786d50051029e0178029002a1b5401a406f82d2032a033c93519ea256200fc57317ae15da00ac151002a045c09b8d29014d005608b8d290026005400f86968057) (ReplayFast.packedGroup 6 0x234431782190b7a271a10cc4af060619ec10c83b48a8f12bc1b088d100520c7c4e38bc90cf61464723431f96b20c7a20dc20700160ffc321868506961a1c1dd857b09d6106c1924365805241f42e189c70d0a0d2c24c839109ca19ec25a41d1805228cc25a8f7d266a1ad444b8bdd08520e441cc889916da490c4288d35024e0d9431b84850c8603943ee854915ae148465f84eb040e001a0e6c181235a00945488335036a09cc116403b8cfa151c3a3853b087a00ec0e684d6807714ec24a803b1f5e060408b84d706e6335c0e882808cfb12542218d10807700ec1b9805d0042335a33dc443045510d60208c13086a11b233ac62304ed0dc636683708ce70d3461a44f789ee19c610d883c86e3140c37383708ccf05941a84665879e2972331c59d1a2d07860f781e08c7335cc2e285c3034618e227dd2c900aa11342a184da879b0f346cd84fa82fb191c0be465b8cb6186232fc36116c9196e1e380408cab08fc15f84610e0215ea30bc0f1089a0f3c00944fb89f611341e6853f09b5184e2d089328c1f10cc50145d389fa174a084c10909f113fe2d2838108960cea27dc4fb09fe0102305c4fd172d18265cb850f89ca302428781870c25180e1ad827703e624cc2dd82c102d236b2300c7930f8117ee1668072802b1c1c00a45e78da200a22f2cac10052145428986d9088e016c18983551d8a0f4443882c519ee03dc09f87028bb716742ec8b190b69175615785cc8ba7113426d44d189a242aa1f6c5f10ba603c42d092070b6a09741f684da8ba717c490384be8b9b1b6c36e85072281172e2218e428b63112c2c544d389a644b22d7cad509be03ba2bac4490abb097c73341ab810e06ac65343018bc60c022a5c54f0a82015228bc4f31931109626d9215002510162578b62877705540a7867e876b1394036435186a20014365827a802b005436e43518052028e368827a811f252c09a8a3301461acc5ff888f1132139c5ac8b6d10a2023a199c7dd0c460a7e4a5815713c5028e13d82770c46076a047d24313f627244f189ed026a252c83e862b0c52055c0a9821b0af62d2c3b385ff071a023a011c29f0666028c2d2802312ea1c2441683bb0f310a7e199895104420a7c4be802312ea028c33a854b0e121bfc17692570db90cce0518405053e25f4198832906660d441da8cf712ed101605185a5084a174c110835103221ac40518673004625d44478a250eb225ac76287090f310d4614f897d0146101428b8350880b008c4ba870908091096051829f12fa177c1a84405804625d4051882d06664afa1ddc26123421aa419985d6853f008c4ba829f0775100e119909e8777028c011897505e607da1dac5a906a31a0c8e6802312ea028c179c6690e1250d2011c0a3044200a4179896d076a17ac357888f16b2008c4b8907d06c21b444bd85a30cd2179a011c0a305e625b41da82210d5e223c51285eb06f6008c2d2835108963a721a8c09f01620a4c8b88350876b00a42ba80a305e625b401485a30cd246cc2ae85cf12e2223c1b0872885e700a4179857482bb13a40ae43a38c4e18940aa85b1037e17ea179c221070e15a405188bf005218340b2897d08521ad4448889911362bbc428873505e614646f291b705da435c1d1896f09ce396c276857d02aa1d421d1c0a30b46294c3348165088606d41d184e50e7e3dda1d1c61b0dc6294c7f942f382ca08844be86b51132214405186690b4618342df88bf00522df45d384e509ce055c4b78937044e25c40da849914261012113c6b5113221445d3814f16fa13942148a27005238fc44d8735111e2d6444b8d350dce41f41b185950be6089c87f42a3a3660dec2f585e682bf0db40458769100504b6343815e81cb10a45d38a27029e050a051c0e512ea0a8c0b2897d014625dc11086af113221444478a25112e2f7469a8979117e00a40968127085218d432082f3013e0ed428c8483144e19da179c2a302ca25f4051897704421abc4478b59005203944ba8979025a41fc4b8889115de396c4b78447117e225c5ee8d351132214409386430c8210a41c382f306c210941cb83a30a32131c24584991eed0e8e2148ba7144e053c3178006825b0eec1d1863502590e8e01480e512ea0884357888f16b2225c5398979117e30bc2e183a3063f146c2de412d92da00a436a896b01ca25d4151816512fa0884357888f144a225c5398979117e1904321812d0a42379428d82bd05ea0e8c4b785c7051606848b28c4d063d04b60728975054605944be80a312ee0884357889b0e6a22644288979117e0fac092812d17510fae3218641055218bc3428064877725b401486d512d603944ba82a302ca25f4051897704421abc44c8851111e2d6444b8a7311221edc30689790dce41a44b883a30b86135431a864105ea25bc8b284e7076a348c1a282b70a320e7414287810fb603fc30243b584421abc4478a2514990e8e01486d512d625b41d1836101ca25d4151816512fa028c4bb8979044222fc4b8807f12de1d1c762839a80ff1abc44c8851112e29cc8b282b706d6067c3fe807f0ced0e8e1b080e512ea0a8c0b2897d04421abc44c885112f200a41f883691d8a25c41cd896f09ce0eaa1cdc53b092a45045e48f970471067e1b587ff10060de40cf82a085eb1d1c29d8ec5228208e2179c491155a2c7c28c896d18ee))) (q (q (ReplayFast.packedGroup 6 0x289442880c6812f0cac0094057803e02cc02b86e30a061a4c0fb80970a76010424a825f065a05dc1d285fd06e6135c217805510ae2f22059c01f00ae1254285814480af09043588057111e226451288510dc6139428180b3018f1aec34a83108167015c37185030d261194234844709ca007c12f832d074a1aa419a80f5083202ca05ac37100d502ce44c885110d2029e34a857280af007c02b84471ab5015e5d7801f0a16129c3a0805700b31b348374057888a3d44212401f84821b8c272850b0a06304c0e38059018e466c00f809507ca0ca40ea86b5111e2264512885100ae1a9412f80a70d1e0c32053d0e70b66064433485d080af090437180c72336142c02c8c13003e0ca435a889910a2223c512809507ca111c28184e5148a015c77d86bd2172322c2d940578dc6304c00f80c700b2025428a8503008a03dc16e401f803e1b8c2858241038e031c8cd86b511322db49218851111e289444b8bdd166e34d428a8161004a01646099155088e140c272838d03021a9407c80b501c203ec0f480b300ae06b40539107054a1af41448169041a1eec30d8635024e3bea053c88f144a082c30d80a7013e0a4494c812118ce260a090c89910a2223c5128c671a06264a059c6a50166158495e916a81f71a9433483810c3607ac07d40e1a1ce12ec0c8809f014e186c2af87e5041a0eb42d940b5849202d423780a71425007e12086e3038e031c8cd850b0d6a223c512889714e634d4012805908ca169c0eb801f036a0384548827306c20cc41c0861903d218d411685550b66170c2c840c78dc6304c02c85150a06031c04a8121050f1b341da412184be07b416e833901ed031e3718059018e051c2859155055e071c609850309ca09041c6818115a60a6402b812128120a1c358888f1132226c5128b6d10a21cd436692431356253c4fc899717fe303c231851d0aa20b0a143c659070203ea063c6e300b2051c23280790a16140c2728241050e1ac444c88511f3a031c188c6cd1f4615da0a3c50b0a061384609851522aa0abc14c8161038e168405a831101f2051a14cc5a70cba186430d83cb03d6015202cc6e30d32016404a8c130a2a140c14c81f6861b1af485c8c8b1df50a6616e830d2455016602c81cd8d2e1b8a02cc69905321b8c23290e10482071c8cd850b0d6a2264428888f144a225c53980250a26304c28184e503ae2a441b0805903d2073492386bd1df615245378429181e251a14cc699003f0904371919b0a161ad444c8851111e2894012850309ca075c2c286bb003e146c14c41d7a336071c22385151826140c12f8ba5065a15741d281e9035a075c1058ad51ac60c3618680f68d331b8c28186cd1f591a5e1c681f680b313fc1e88059081a20d21c6c1c70a26102c609428787022a42063c6b111322db492188510a3e148428e8eef129e27e40ab8c0f0182031c050838d02322bc20c0c181050d102e12f925b0303060420546958a36147c4e646938d9a01aa33ec9a113da4a4c5d345859dd6264a20dc0950835151e696836719de1c7c2758d05044a053c32081428a8b1b34222424186a245541208709000a142c2a286e305c23ebc3668445078e1092249c4930555151638480050a161b342228d5d08e2161419584da8483151c1a8915504120afc1578241012a15142728c13088e1d2433e84af02d919f6160802904ee095c0ea8329047e34b444281f30c6a168c76485668653469c24c832b0652376c3354545812a0afc13b8745047e1b8c7d782e70836095c22384710a8a19f2347c5670cd23b2233ec02908e2291419e81f320fe3c8c69942418a8e0d448aa82af00520afc10482010cfa139460984470db2365c11f8241022e36f2120c029040209dc6cb823f0cfe01cc177815704ae009468188550e6a454c19282c10482060410b81eb1bae0eb48db883507021d321d6c1e9075a075a33fc5a71a3119f62a39155055e2e5c33dc0290c771b540394547a33600142a385ad8d9a140a2d0d1550db2304c12f8f5d074a0cb42054547972e12a2252c747174a3b146eb919d2765066695d81d480bf071c30381990b42017c98386e306ba1c8a239c65d0c39106e1ab847287cb0b9c3a143b58daa265a1bbc64115a10d964b48871194a359a16dc6830c1a18ec1bb86231ace27c43318968817b11140468ef1002613741f2918e811b111423684710b0a0f9426d406d8b7605a43f84049848e0d44356889b0e6a012417b8ff880930d444f580bd239e18b431788d104361f840e18765048e15a4356889b0e6a223c51282f71bee0c840ab87dd05961b74036804900460b6c3a48759032e258a036cc4d0119012651986ad11361cd444c8851111e289444b8d350c5e18b446881bb1daa258c16582d90dc606fc27283ab01d20a3c0368049048e37dc23182250b2a1a343ee89f3096a106425785eb1e8501b603683038a420b0a074c2f701d1086644d87350bea129205ec6ad11222bbc5b8862f11a200a42298be909ca139c51986070e12008c25b86e504321e6417680bd03ed08662d686230d5a22441818219239d0c0e577802908a613942738b33146508664f986ad11361cd444c8851111e2d6444b8a7317ba34d4468862f0c5a00a459a8a3306ca0d8420d8127185e12d425785470842086428c851b1792271a10cc9f30d5a2264428888f16b2) (ReplayFast.packedGroup 6 0x17c07a84951e72031c23640f5803a00ac0718095003a1ac44478b59144a2b8436589c705f611e481883070de20dc411483ff009e39e2071c50315820abc37180132281025628180170dc60b8c8a083570a0900ae2238017003a038c01580f5130200144cb89f1059a05d444888991daa2ddc42885b90daa279c46b8981089e140c0858095129e14640ab808301e1042e28187450b960cac21240f596f200ae0718017003a03d40858981005e0484015413f8a32148424883610b861354095402b93fe00144f389ab02ae1ac444c8851011a223c512889116ee01ac34189f111ae16e401589f908c630ac09f812381b2048c241413f8a422004161402b8cb2168c51f90870055048636880f482371b64117411787021222085c6cd01eb038c00b801d089e140c04a85190a9e152c08b80f513fe260400288d7005e27c44f386b117fe055c44c88510c5603c479e810b1da903d600e80e3002e140c04a854f0a96045c07a8350822f140c56081ef055e11cc07cc3c7228503d600b801d01c6140c04a8519089e117c1e086cb11a227ac35788911132226c5bb88510e6a16e404c80f10fba1d1403c86e3059603d2078c5771de613da04ac09509ba136c24c8ef1065610c2071c0f101c60ed436680e381e207dc28180f1002e1b8c07182eb041e038423883cf084903c605a801d01e2140c60980f90b5a00144f389ab139a1ac44478b5920fe33ec4fc40f981e2140c7d685ad01e302d400e80f10dc6450400980f901f71b3400240f980261ac44478b5901f2279c4d589cd20fe27e432c80f681f31b3400940f78b4e1b22009c3c7002603ce33280f30cb903c61a880f113fe1b4407889ff002e260400e86b1112227c431589cd13ce235c44c8851111e2d645bb844f0dc60b2c8a083d304d201e4236847104920cac05d84db0002146479e8ed30d2103c6366801d01e203dc89f847081ef1b8c165801700f203d2078c0f1012e11c42358093049102d600e80b481eb3b5422f40e38236044404b8470803b142c599801c817b1b54028405f880a450a00ec0bd003a001402f84a881c30cac197861e817b007400b80bd130212ac28586e305963b5403c8c54817b007402f8b78812b11147a884da80bf12ac285839e803b02f400b805f000a0074070823e803b088410084a70a16443c3e78b770d9a11146ae8079003a17ec134405f817a129c00b850b00be0cdc04a8079003a1b344c093bb132d017e05e84a70a161ac44478a2501c6007402f40e38d9a038a00ec6e305c60072071c0bd094e142c222822a818f3bc404b40bd818e02f400240e18d9a025205ec0170a161b3437180bd0951031e28580c7066e005c77e40c7818e005c28586b11122223c44c8b77144a2db492186e305961b344c0894f139a2a347c780a9006a0a4c074905d06f1031e00b80950d62223c5128731017a2de402f40bd8a16450405e8e32812b111428583370a7a3bc426e401f837e03a200bc01705c23ebc289801f012a46bc014914f002e09047d78513003e106c04a919b0c0e1ad417081f70c1a223c44b8a7300523e7406580290a3623044c989830902089a04ac0171f5e144c00f91af018e0b9c170809522aa0abc1438513088a0f1c26d801305d204fc32e81f0818f005c7d78513003e12ac155408d883a14742bd40358d6a223c5ac86cd135627341b1852d08f1007e00b8faf05c20b2c120801f0052023401a853b018e2b6c07086b0818f031c358889b0e6a0c8c0ab874e818f2c4c35d4035802e0b8400f919b04820b2c7d7808d012a00d4063929915b61ad444c8b6d2486226c39a88510052055c19382f905de260c6818ba70a3a057201ac3d301c61ad444c8b6d2486226c39a888f144a225c5398bdd00520c841918e15048e092c7ce8157029e055401a903b12760e9c1bb8397051e251c1b08191213d038e9e989e281c3223c5ac82ef0f85031e1778992811b181c00fc01f002e0b8456982cb0482031c366808d13cd031e00f809522aa0abc00b8faf05c22b4c28982cb048211141e384db002604fc071847303be1ac4448889b0f2a1cd4967808d0d9e4a1c191401f802e025400f8faf0a260b8412084930d6a223c51286cd00bd007e7d7851305c211141e38425003d025600b82e103ed02367ee894e80bf253c4cb8c691399007e289808d22a9005e00f8017012a12bc223816c80af10f41f1866f0c3900de4a5813517fd005e371850b038e144c6098503003e090400b840b0302045c35a888f144a2d6435d86d50f85005e01b86e30a16304c281801f048201e42d380170076015c08b81b480af1ad444c8b6d0daa4f0a01dc25f008a15846aa4017806e1b8c8aa846508d201e4281850b003e0904157814706e600ec00b92b7076d00ee357889916da3e743668ba1129d00de00f824100ae00a402f803b012a12bc01b8cdd02d2111c237833d15ae327a01dc03b0399023e07080288077015c02f919b003e1b8c6098513088e03d401d80570dbe01e402f919b0052090413186b511322db49c18f9d018e188c04740f580521694354825f0ce603861e8840d081e4882063c949268a271a02bc01f0482015c04a84af006e337410481690dc6140c223846f067a1b348f540b385da358c5694057803e015c22380b3092a05b2059c6e300ae1cc428184e504820e34358888f1132)) (q (ReplayFast.packedGroup 6 0x44dc01680498cd229c41c0827f0abe07540d38dd70cd6126441a402d802e00ac011801d226e0004014802d0932045c28c80490d5e22445bb85b91132214444b8bdd1efa28cc2148b7d174e38fc27287450b9601e419e81bb14f500b60168049899e269a016c02909863df4357889910a2223c51288971a6a28cc220842900521464290851d005a1c0c31a868d066606e2016c2ed1d8a0e0c1484001803a00b4230802b226e09dc11f82bf03b6000400b8023005201240f9835100ae20ac23c8ab308fa219442587cf056a0e1c22786612062118c05581b105da03a409b81730fee18d418582510471015e00e802b000200b411f804906a2076c0f98461226e09dc317801d057e00a415a805720fa34144198bc50c8619043eb884d2062036416184e909d606fa02bc017004644dc13b862f15820afc15a802906c20da40538201095e393402f8cbd0582304c28a85130db205a401081ed00ae085c1dc83b3039e11a47e240a79952315c05484e909d620cc0ca87d70905012689b81db014e19d413d402d800200ac89b8017004600a400e86b11122225c447889911362ddc5398a2510a21cd401680650092270c4e4862f1eea029c4e288c708c6036427280c700be24fa063c0d902ae031c2bd85c30d1207d206cc5770ae60eac21383ba818f055c0a9857b01b20e9c1fa8258814f0dd40534049803a005c0158001005a0194358888f16b2289444b8a7311222ddc01486d125d2012406389e913d62b0423c8ab30b7a33d425e85c5128a0bb431a811b00bd035e358888f16b2226c39a889910a20fac098814f1751031e06f802b0092005c00e86b11122035c4478b59005200b4011800100ca226442880c7002e1ac44478b59005600a44488b7725d241a444c8851144a225c5398120818f2b0423c836120d2027c97a84af00be393465e84e518261b64063896081bf00ac0248017003a1ac44488b7725d200a436880d7005a01944478b5920d222644288a25112e29cc09089f2809300ac01486d101ae007400b86b1111e2d64016847906c2008c000806511322144512889116ee44dc05389eb0b7202544f5802920624bcc2578e4d12c617ac0108cc505620cf41f880490c5a1cb206bc01d002e1ac44478b59005600a4016847906c2008c000806520d2027c44c885111222ddc1c3913711a627b436885b913f62b0405389f5156603d44a584af00be393465e84e518261b644b280c782d22f842b981ed0042052420c821701be073c1dc40a78cd2168c84f8c1b06f900b600e80170d62225c5398001005644dc01180290a3204d4032851b0a4214744e186d1098e271c01689c5069e1ac431788c701270aa444d87351132214433b862d069617d40aa82d920aa3fd2016c02d236d01967ce8028805b19cc1e58ec4800300ac89b8017004600a4373801d089e019415a825703b60afc11f827708c210a405381f30b361b44016857b0caa20a4426884f10aa02ac05687c5178a34d439a862d08f237dc1b180270be64bb4000402d80521b4413d85a30cd23554609823f226e05240ab8201073e362c2d18669213e0d1c2e78191035207146dd809f01ae119c049802d0675029e214854680cb031c00b801d005644dc357889116ee4ba40148f9d0da201944d089c313da09141134065818e005c00e802b226e1abc4488b7725d200a47ce86d1113221444478a25112e2f7469a80230b72029c4cd89c90b2e271c71f8b7d08522e9c05d84e509d601940a781c3037e1ff439e810b01e227141ce812682170e441cb833d003611c403c81ba81e316fc1b0836f213e0ffc0c88d42814f1abc4488b770b722264428888f16b2289444b8a73226e00a4227907d20d202541b080f1014e269408589a3024340c405583eb026d042e014909f032233d481880ab051e161c17b83190bd103c64d38e3f0ab5031e00b801d005644dc357889116ee4ba40148f9d0da22264428889717ba34d40118519026a131c28d852102d6266c4e385b9085215f40aa80c7138a049c24e839c818f005c89b859b148a19a42d191b71aaa09f415682b904b6085a053c0290d5e2264428888f16b241a483e88971a6a091402e409582aa13ac5f0405d974e089c1b18125074500ae015805d012a265c4f880a70daa1112053c0171302265c166817511222ddc1348079014e125423686d50a05029e00b8981132e0b3400e817511222ddc13480790b72226c39a889910a201ac341923f035e279c4e686d51d0a0b3446b844f0a0611b4257894f02ae3bfc16a80f1177a0bc4291850c812b151404a805d09510256366802b012a125400b805d0a0611b403c86cf21fa25aa04ac6cd002e0074358889b0e6a2264428888f16b222445bb805d0056113c281809502b62b2c7cd86cf130e2634371847d013216e4165809f01e22c34134814902ae2fec03c8f3b1271025636792fe80bb111c0158017018e025424a802f0176029c28a805c814f0254015853b2285025600b801d018e27c40ba889910a22db44478b5911222ddc035868313ce260401580a7012903d644c885102ae30ac0a985ff0af5029e34a89cd20fa235c1c392d100be16e42728be1014e05541fa83db0bfd02564e6801d13ce235c00b8981089e140c04a805f129e055c05485b9188603c2063c01d018e1b3407140c786a21b3401580170a06) (ReplayFast.packedGroup 6 0x7cc12b827700520afc110823f08c23014696882b105e13945bb8bdd18fa34cc19e85bb02d2111c1368470805f009400284a9003a00ac01280050d9a1114071402b86a2009600b802f00460004012803706b62ac402e802b0b3e39d449981690d5e224444b8b77166e308c7a0405d98e631d460982151f0900de0128017005e008c000802b006e0174033808d0196167c22186af11222ddc565889910a2225c5ee8d350052263c4c181270c6a18642fc83310a322df45d384e502ae050402f8938811b1abc4478b5900521b545e3898e80db167c334861b0ace1a3c19885df0805019e00b80250056111c1308a4480bb00ac0178165004a026c0144037805e042c014402b83ee009600b802f00460074000802506b601740158e750ac205a401b86a7176e011201bd1371562167c499835b1cea05a401186af112e2cdc560802b0dea02344478b591a6a22445bb86350e2e183401485a900da2c942728c130bda0cc40fc92e904d60b641cd80791e5212bc01b80671ace02862138750811b278c4ae910d1f9d017622380b5000200bc89b80250c262ac45608017005216a402e84e518261b640fc808d0d62225c53980a1138e4f3c99c40a18d622264428851b012a15cc7be84270da223443a8408d80460544099405d80020d6c00b802f0282008a012c001002e00bc0118025005619a42b080df0d4e11745a880448057167c6aa8447182601b2012c447005e00a40158001002e00740178023011a028435880a5182607e42729137112e34d44478b591132214402e8a2517ba00a407880f5004a2eb40938b7d0c6a18dc28c87030a920bb424c8cfe804b44dc01240f58d62226442888971a6a00a446789f513e610a45be83ab0afa14841d140f1918e27144e489c70c4a0d2c093405d8052146c83f906920fa233c02e89f4811b00bc00b8001088e0232050c02f002e000405080b5088e037a070c6351771037e89b802300da03040fe8b8c80db167c37182cb22820d74238807900d903066098355278102d600e8017000200bc0508023226e1abc44b8a73088e491c0528c1303060c4a050c59d088e02341aa83130cd2198c73b408d80460d540a086630bc900be00080b503a600bc143802f01c2000405a80170d6222440468b77132e48fc61185f102d22ec40fb408d802e007406f80e1005e140c00080b50dc60234585888f144a493c050854f0a96150436781f70cba10e42cf8e130d3617c44a98ad314ad028622284dd09b604441988e51092102363588891112e223c5bb8a73144a2b2c367898f1306261c5dc864f0aad00be00080b503a603c407080b50d06037c08681170d62225c447889914e628945b688510236235c4d589f9005e055c046812108c601ec07a804f0c2a18e203dc07b01420302090c6d101e1046e36680f0822f1ac44478b591eaa1b344d5907f13990436078810b803a3e72078c0e10002140c22280a481c3038400b815a81c3005c4c086cd003a005c22280e308bd037e00080b50bb2465a063c2f11ef1020e36a898c8003020c00b80012079026e36a8992810700040fb40578e0e2cb469e8e491c3d0006223800080571b444d240259efa00a2000c02b0002015c015800101be026c012405f893212247cb8a1280930eec2be857b09d6017a016c34f14ea118a012c02b226e000406f804903d200b400e82bf04ee095c00b8029004a080413c81db03e618b43178083109a1e9c06382c10336093473d40c7845a44a40c78129035a4eac11d82388107055c21482b51a06020c04684e5037e031c63e80e90346091c4224049a26e012206fc02d06a1031e041857b00bf06fc181402d805600040168057892a015c56082f50de6344202bc53b22821d1c24a9137005210d41e884a5069a0dcc2b2402d80ae00ac89b8017003a1abc4488b71005a2e7444d87351132214444b8bdd1a6a00040118029134227744f489ed024e121404d805e810713ac7f04057805a005c00e8001005644dc01180290106026c02b84b481371264560839f1826145436c81ed017203840ec8ec480af1abc4488b71173a226c39a889910a2225c5398bdd1a6a28cc7be862f0c5a10a48ed812706ee190c07283bb0a42015c2be4083805644dc00b801d0d5e22445b8802d173a226c39a889910a2223c512889714e62ddc00080230052037c306809b133e269c49d89a30c5e055c615834f018e148428e807509d60b6404184c90219026e357889116e22e7401486e701e23e7421486af0c5e2264428889714e6026c1bb834f0c5a03941dd84c70af9026e357889b0e6a2264428809b128e148428e81571a0637dc31684eb11f503d617c901681e31abc44c885116da223c512889714e622445bb89e3053e252c4fa8463011a30ac2dc81230a420f5409f40df805644dc25a80170056008c00e91370d5e22445bb802916e200b45ce85b903a2226c39a889910a2225c5ee8d3506823df451984410a32148428e80a7024e18d431b870305da17d4321872c814f1b444f9402d802e007401591370d5e226c39a889910a2223c512889717ba22445bb8001004600a401689a113ba27b4214805f0932045c28c8b7d174e38fc272846d08d601e419e826b1daa0e641028319207606cc147405f934227744f68429119a4a4c33e81cb011a1484274805789d601d2016c0010056)))) (q (q (q (ReplayFast.packedGroup 6 0x76c11b8277000a0ad42b4803503e618fc3668bb910ca18bc3168aef08a6042422b40358016001400a8051003b1b3405240178d9a182a005c015000200dc4de86af11222ddc0058017003a104c56982cb05c245044c083531a8239d200ec01d002a002c2cf8037140626ac3578897166e22445bb833d1cea16d40b4803503fa4f040c28c0904de260201ac1690b3e0cf42da85df12d209345c481b7129e064424f8114802f007400a800b000200dc4de8a03135600d420980df132e1b542cf84fd0892005c29e80c109ba0cac08891c281bf00044de86af11361cd420982cb111e289446b856900c64b6c17084ed13024b7c19083230496086c3c691e5052100d600a800b0b3e00dc50189ab067a39d42da8169006a07f40c293c1130230246804035867a00044de833f0b521abc44d8735112e2cdc69a889115de235c30680e30cc6265c4b4824d1c2a040c1678750803b00d401b89cd1356280c357888f16b20054005801d13f2225c53988d715a618840314035806e273450189ab0d5e225c00a800b003a27e42cf8a73006a0cac0708618806b00dc4e68001137a280c4d586af11222bbc44b8bdd002a002c00e89f906ce3da44478b591a1e3014097859f11361cd45bb88d71cea16d40b481fd030a4f044c08c09031a308c37189970596018c06f8320803b007456989cd000226f44d586af111e2d6400e813111361cd44488aef11ae15a403184ed01e2348c96d84e50dc62e5c1658981185200d4297832702b20a743c440f1939a26ac357888f16b204c42df8897166e34d4306833d1cea198c0b48969006a09340db81bd04460e3c2f9868c803b00044de86af11361cd400e93fb132e177c4b48e151e360b2c1728980803b273400089bd13561abc44d8735112e2cdc69a889115de235c03184ed01c6348c96d84e50dc60b2c7ed8321006a007429740e38b3e00044de833d1cea198c0b48969049a38540de82cb071e1b8c2878364818313f400b83c7260d002e01b80c10ad2265c00089f1137a280c00589aa81bf00d4297400b8daa1abc4488aef00150306000803703c627c44de8a031356005406f80f50b7e038c0608001137a349427292db123611d4357888f144a235c5cb82f705f2260433b92df01021dac3cf80af14fa0a4c0b1817903490306071800103c627c44de89ab0d5e226c39a888f16b2224457788d70ad227343ef8d2525b604c427280c11bce2e5c4c0862f185200d410d852f0f1a29f40ac8265064d038e00081e313e226ac07880e281eb27c450189ab0d5e225c53989f90b8a18bc3168a7d02d2058c48d807900123aa44c040f1800226f469284e525b6246c23a86af111e289446b8c4d172e2604148867725be1dac0578a7d04ca15fa071c00103c627c44de89ab0d5e224457788d70ad227343ef8d2525b613940608de7172e26043178c2904361e3453e82651fb600740ac40df8002078c4f889bd13561abc44b8bdd11ae4d4406f862f0c5a4b6c00f40df935600040f18001137a27c4357889717ba4d444478a2501be038c4fc8d950421038e00089bd11ae18342df85a301d626040c686771b26116c32b40df93e226f4357889717ba273496d80df13f20d9c10840df8d5e225c5ee9351111e2d64512860d0b7e030406dc6a30197364c2f940c191ae15a406d403785f6005401b806d80ce014201bc015006e01b205ac52f0c5e0236203868c80172e6c1a18a6114fa4b6c27a862f001619c2036c6af111e2b8437886cd0a32023201bc015006e017c02840378002005401b806d01690146367805080db00042b4806d0196030496340cb815a4912060c6ad11361cd44488aef02fa4fcc1a187f31a461b340828b9b09e901b631f863500da27a42d186cd1aaa13f430b865a80db1ab44488aef018201b4056899a80db1b342b4834309c601b422940ad8a6a02b465040c18d5a226c39a889115de191c32282a909c6041433b40b58c7e26d43669279014b02342a1853f08b102361e785d2806f4b0c891803680db2e6c53e92db040e13e201bc015000200dc033c6cd00c7167c1e684fd004a13ec1e39140806f183401b405f8d9a017627e80f9002d00de4d389b913da0d0c358889b0e6a224457781051a4627b44d388d314fa0f840ff855a805f18446c9802b80c6194a00ac01503ed009627e86e2803b14c40928ca0802f14f427e844909b5005600a801d13fe1b3400b401d802a1b4400bc53d09fa112437184db0786450200ac351002e000400a898113fe1b444ff8a030d62225c69a8bdd003a27344de88d70ad21ac444d8735111e28940c686110c4a189c03a81bf09f21e2c6018158803b27344d58363083e0e4419e82da802b1b3400a913d0c921ab444b8a730d9626945dc89f2802b00542ce80010d5a22445bb80170ad213f422f86cb11a226dc0c686e30596450458683d302d216ec2db833d0bbe348c4b1868109f1005e1a8801500021ab400b8891137a2bbc30440178d5a00544488aef0002182498740158ad2000400a83510d5a22445bb91cd20de1b3436592e913d626944fd89b71cfa036a00ac001172e139427e83dd0d9a078a000c017000200940178015003a0d6c1a8859f018a186c31a8ab10c0500760128017003a00040178015005619ec2cf806d006e110c1aa919703b207f421f80c1148e1b8c1e29140806f) (ReplayFast.packedGroup 6 0x448c56486cd0de2027c03084490a323ae44d340679372234c30682af026a40444be86b1219222445778b7700c737a402fc5b90ab5016602c8001001601444dc86b111361cd444c8851111e289444b8bdd0c6a27b446980250b4616fc306806b2246017c0c882250bae02341b089a71c1a4d44211802b21ae14ac860855a80bf448c1474059804a16fc306800b026a27243588e2b111e0ffc512802e80a3002c7cd806a807b43040ca84f11e0d009601281f6806f1b7436d85071f5d0096005806b0d9a007600585d4802f0004987401589de3c22005c00b002e005488083b4802b0054028401789fa2cf200ad101001701640058017004a005400e803727f617dc357888f144a01447a640378936019a00ac025002e002c00e859f006e005402f92c101fa018c24d803d0dc63024288844b017100f62cf914106b200f200ec037004a002c03689ff13f2183c56e83610da2126c00e406da41a00dc00580250936477c356888f15c228945c140678bba204a031c59f0bee320c2804025804a01660028051000a005c0338350804b005c005802500b2018c358888f144a4fec2ee85f71e99018e0288059802e00942cf860d0b52002c1c385690002018c00a803700b227e44de8a03139a1ab44488897111e2bbc69a8a2516b218442318ab305522054437805f0c6a01b4319842b25d9017e2cf8d550c36302499980c480b300940338016806f005c1c4800a804b07dc01b88d713fe280c4e686b1112e223c5398a2516b2009421989f914de171455f864d0b7a1b442b490310a71009601b89ff0da2009201bc001006e477c356888f15c2289489e885f09c614cc37684bc806f1b34012c017001600949a18e0e802f005c02c8004806b0df4046401d889214f42444017803a00dc4cb800b006a005c357888f144a225c539849b18ce1d6404f819100be01dc4fc85c306c2123c36a853c80ef33e4046866d1ee1017e357801d006e265c569889b0e6a01dc02f408d86f6426a01bc051003b00744f8803713f200044de86af112e29cc448805f011a32743178969016a2604357889714e635cc4488b7715de18b40048d1c816b00044de8aef05c207947548079200e1b8a046c01d13e2002c01a80170d5e225c539805f006e27e41a788d711361cd44478a2511222ddc320808d02860be412a8b56811b00044de849b1cfa26045cb82e12022112c6048581091607b42d88f9515a900de00e89f1000226f40058035002e1abc44b8b3711222ddc577805f06f6168c21b8037130225a40bc8fcf0322175c0618b070356253a02fca0300b3014400ec01700be00d200bc01d002e001400089f1140627344de86ad11361cd44478b59144a2244577856900b24254317862d011902961fa83f71c5502364cb88d715a6041463480ab037e070c3c587650daa479427c8c250116115202cc01713e2007402c80050002280c4e689bd0d5a226c39a888f144a225c69a889115de002c1c38569000a235c56981050c2218b405a4059800a000450189cd137a1ab444d8735111e2d64512889115de353c02c40778daa13f487f4059800a235c56981050c22364c0a1401d8002002c01a8017140627c400e8005139a26f4356888f16b2289444b8a731a6a22445bb8aef11ae0e1c2b4805913f211fc2e1834f1ae62afc2de862f173618440878539061e01da02cc2a7000a000450189bd0d5a223c5ac88971a6a22443db8b7715de2dc446b800b070e15a42d180a50d46379c02c80b50a5a4254715867701560fec00a877f060a26040738173211a4dec2654059814a168c00089bd09de115400a80891301007600289cd137a1ab444d8735111e2d644488d4f16b228945bb8aef000a235c00e89f90c8618441548677061e04144c082ed172e097c6cc8c08803b18342df80db0149005e0288059056a08fc0608017011a22c43e88721003a02dc0f9401d803a00d2046c221000208f40ed8277006a002c36680a503e6023429983691a09023615a86cd014a07cc1c38569011a1f3c2ab408da1321b345778b770c5e39f40a18247011a220c390862d09f2296c2c1408d8aa6023206fc2fd048e4ff408185530959030602c8277006a18fc00e81f280b300d430680c1002e016446689770d6222445778b77061e01b43a880d385ae081c586406d87be413a02cc017018201b402c80350ad21abc4488897111e226c5bb8d3514e62b84512873501a6231c4b886cd1cfa02944e285c301be0ff466140df81be0bfc75986f081bf037c3288537108219da06fc4b91985034e5708b7715de1b3484c8b9b014a0004271800b070e15a4069897921e202d44a1810481a739f405a85331985030601a8001118a26b43578897111e29cc51286cd014a26d405bd0f10aad01b602c8035001618fc03680b7003a27a205bc6450c7e0e1c357889111362bbc39a86cd0dd21bac05289c5119e04143178e2b1736403c0e1406d800200744da405d92ae4d5c7e74059806a18342b4800111a626e44f6801712fa1ac444886cd062900d601a81f6806f126c2f58812806b41bc01a8001239a473c906920f06a21ac44488aef16422ddc2b4862f0c5a034c36684fd09f231f41d7403580b2182a00ac25f05c22e5c11a80b68017005401a800b00da001201ac0350016001400a86cd0d9e017403940358002002c11e8257047e)) (q (ReplayFast.packedGroup 6 0x27e4314889b0e6a225c5398aef11ae145c028862b095a06fc4e6821d070a3f7202cc25f05c20a5c9198b97050202442838e3680a30a9c1318475137a27c44fc81570c5618a444d8735112e29cc44c88d70c9a014402381bf035e3b7c23d8dc280a3055c4288b6d09e602142be814b0b31011e2568203232500964488aef1bd222644288897166e3c2c0dd81790066070c0438ad7161a206c39e8046803f000400b89bd0016279c4f8889115de37a40fb889910a2225c59b8b7711ae001c341801f0aea117c78585b90066070c40d873d004a06ec0bc808715ae2c34023c45108ed009644c8b6d11222ddc57788d7004a26ac2668301129d009644b8bdd11222bbc1a18a6125be15ac7ea401f802e00044de800b13ce27c44488aef1bd207dc44d8735111e2d645128b7711ae273416f8523003a011c78585b9032a06fc15480e91b0e0a3c192819d0ada07ea00ec017000226f400589e713e222445778de911361cd444c885116da27fc46b80070d06098c12f82e1143e00744b48025003e13cc0aa810500320bdc20a401f8c56007c017c88f144a22445778291051e18ac05581930ac5009605d9345054a035200ec9ab0bc606bc00e894f00420a5c0ee8050803b22645b6888f144a055c0548736802f1b3400b8025000e1a0c0058001261e1ac4448888f1132226c5778ae1144a214439a81f707821b2c86088d113d60bec4f98de90de2435c183864f1dbe080c02f4017a41e005c00e80250d6200bc0038683112222645778b7710a21b3c86086cb11a226442ba806312f500be2df80070d0600bc3584051972e0b8412f8a870a0e19e4141402f911e2b845128b590d96271c17d84790de20ffc017402580a2147c012405180b20144003868300024c3c29585290dd20bec90786b11122223c44d8aef144a1cd436588d113e6435c43b84631bd20186027805f87761efc0e44059a41e016422480510a32001c005800100be005c3588891112e223c5778bdd144a02e4365897b05f60a44030809f134a0c041f4405f8aea07da02cc0510a4a44f2028c00b10d100960058866803b002c7cd4007801601ac3668007001601ac00e84a8800f002c1578025000e153436d86dd023e01ac36685cd05d608541294007800e0094306800b055e01ac00080510d5e224444b888f16be2dc45778d3515c22e747cd805900be019c03689e912ee3c2c03b86f1167e194417f809908420b0c1d3852f0ade0b5c58640778d5e22445778b771e16226c39a88971a6a14a429586ed208a01dc12385530ea101de1618077082218f204cc4f1084e3fd203bc69d0a5e4bb416b829a80db0004005806b004a183400380511f360abc02c805f00ce1abc4488b71173a2264428888f15c22d7c05b847501c21abc44b8d350c5a22445b88b9d11361cd444c885116ee14a429580db0a5614a435788971a6a18b4367889116e22e7444d8735113221445398979171e18bc06f82c3054202d4401842906d5019e357888f15c201dc4d9405f9f361abc4488b71173a226c39a889910a226e44f6897d16ee2e6c04c805e80b3002c0358007055e016431f86cd0d9e17344c74059801601ac15786cd0d9e17344c9405180160abc8088024800f009400582af00d6168c02880070a9a3a4c2ee85df0d5e31ac44b8d35006e18d436685cd0ef6264a01bc61b0c3221c41958e74800f2b3402c8051004a002c035800100ce001c367806d006e263421b88cd05f6330406084f107be348a01bc06d000e0144033805900160abc03580010d9a00dc356889910a22d7c05c80c301c31bc459f90c105fe0bf431783a6818718b437680c18a5614a428c86ad11361cd44478a25112e2f7469a889115de1b3422480c11e16030a060c291013e0fa42488e9d0cbd01b6003805100ce01b402c40b780160abc03586ad0d9a2d7c01b80c10d5a22445778b211132214405b86ad112e34d4316889115de2c8444d8735113221445bb852b1bca036e04c86ed018714bc74c406d801601ac3588891112e226444d8b5f15de34d4428873500da4754660406d80160abc03586cd006e01b4060c52908422cfa036c62d164201b405bc6f121820bfc17e814280db14ac6f282fb00d9001e02c800b00d6191c322863500a2019c01285a3055e1ac44488897111e226444d80b716ee2f7451288510e6a030417d86cd006e25dc7f290450bea064404685d713420d842148391072e163419f80068183002c0358051055e191c32282fb0d9a00dc317862d0d0e0c941dd80b9898622fa05bc059001601ac323864500a2019c1578891111e226444d8aef16ee214439a80b713860bec3668b4d2186041401b869d208a25da05bc89115de2c8444c8851001601ac323864500a218bc31686850b1a05f405ac3bb082215f2033c05900a2009400582af00d600044d9806700ef231417d8cc30d5e2e4c29588971136404469a873512de18b4036c5f500ea14bc1d44067800226cc02c8001001601ac02880670c8e191431a88c505f61abc44b889911362cdc428873500da0aec2c682a9025901b601285a3001601ac000837b011a1b3c60d8191130a10dc02e40678c8e191446289ad0d5a149444c88510c5e18b434283bb0af501665668051000226e44f680250c1a002c03580590d9e264c03386b1086e224444b888f15de2f74512897d11a6) (ReplayFast.packedGroup 6 0x18bc5cb8b1702262a6c01f818b246625243ee85171bee1cb2003c607000b001407d8025002e00642cf8005000e002c0008013137a279c4c086b109ce22445778b7708a60cf473a8d6102d217c4133803705962b9a012c00501f6001c00b80191766001430686830016000400989bd13ce25a435884e71122225c44c8aef166e29cc4288453056e0cf473a8ced1ac205a44fc85ef033626ac58d81b707160e3c12185c9005e15ca00cc005000e005c0058001004a1b5400c402581f6183434186cd11ae26f44f389f1130205d48b284e7112202241d78d2305ae0d142ad4019800a03ec00283ef000a005c005800105c22e5c12f84e50032004c4de89e717fe30044a780791d5248cc97582c715c6044c09e84c48033001c00b8b9709ca097c17080050c1a1a0c00580010026235c4de89e713e2147429086b11a463004692889911360d1403c88510e6a3aa414180190ab6435c6a280b302ae4bac14b894e80271b34002c0130742001c00b800500260094015804118d500ae5698017000e265c358888f144a3f940c8802b131e3b7c4a980418be24fea015c65904e100962cf854d27f635941e3832b260e20fc0154005804a00142548013800e005c0098017000e03cc2268041008e2d4c2d38a52808f450416281ed00561b8a020c0f3009900be200812a8027141c2268012805714240204025802e183400386830016000401288d7137a279c4f886b11122226c577873500562b4c4cb90d7005e37a42ad402f82aa0b44191402b8d6222445bb8aef11ae1834153802f13023c2c2dc875d1736080a012c0170c1a001c341800b0002011c0128ad324f21ac444d873511222bbc05c8f9b0d9e2634027896a804b0bec00583c1002e001c01580470c1a1a0c028802500bd013e6f490d71e16156a012c017000e1ac444d8735111e2d645128ae10c1a1a0c0128a570522118c02c85290a560a1402787710f7e07240ab856d1e6e300202fc6b111361cd44488b7715de02e44f489791bd23c2c822855a80a3002c1e08017000e03cc00086b1111e2b8402880598de218d433240518a3214944d68449009b0f3c25f4047800e005c0178ad30002002c341802b24f2098c7cd86cf131a23044c786b11dbe223c44c889b162a2b84428873503462e6c86b804d0de2430432783bb008d0136294852b00c100be07982e1172e2b54284850726bd00ae00380170cb2199200bc01706a1007e2788a36802f005c45d86d1002f07dc00f800b000e1a0c4ff89e105f61ac44478ae1144a2d6401289c711222ddc00b802b13e600bc4bd805f252900be00f8001009a26da015c57512f6017c2ed40258a4a02b43788e2b1a9e364c114802a803f007c00b800700161b2c4f38025005e260402c81f708ea27e4358888f144a118c44b8a7311222ddc46b805100be25a41848edf0d02327417c864b05860af420484110ede2ffc00180ae80bf173422483ed0be2152c268805f0dc6137c28485070d4a097202fc2cb0db2099c04b8d8280a327e428c805112d20c2464e812f080201f202cc9f90d62223c5128b59112e29cc4e681f700b230144d585ef089a44b43528d1a80b327e428c805112d2066c9c9830880a311341f6402f8d622244577802f002d013600b825f172e139428485070082061c21d833d274900be0fb825f172e1394284850709a61154020807905b90096358889116ee2bbc00380171ce233b40b4833d004a4dac4c0402588a6008671481f6803f00049404017802e0d4200ec8190859005e358801713fe1b4400e401982aa041c00c83270646205410f82a8803b22644288001002e26f400589e713e227fc46b80070d06007c860801d130200bc4fc86290c56080c0df87bf009a0094028894f12d2226c39a889714e61a0c326824f18660b0c325813b15ba35cc4d583610bfa128c010800907b20eda028c89916da22445bb8aef010e246c266404d937a224446b889910a24304314862b111e2d6444b8a7316ee2bbc34189cd180a08c42ff857b029e1302017c017003a26040058001137a279c44c8851003e4304003802f137a27c44488aef1bd2235c5bb85b9037e1cec10187bf11361cd444b8bdd0d0600944b4804d129e006c00889ab03c6298453e891b073209942b88bbc809b22645b6889116ee055c03d8ca7091a4b7a017c017003a2604005800113ce007c4de89f111222bbc6f4889910a2430446b8b77139a16e40ca87fd1c5616fc4478b5916e20b7c0178173211a2b5c54c845106da01342f0402f939a235c4488b770b72223c5ac8a25021d007600f889714e622445778001002e26f400589e713e227fc46b80070d0607dc6f48a1f003a27e40288157129e01644b4862b237e327432583ba803b000400b89bd0016279c4f8889115de27fc00f8de903ee098c44c88512182223c5ac8897166e235c2ba89cd19424b4405582df18ae016400e89691696125c017828b1969014615389bd13e218a4131889910a2430444d8735112e29cc46b857b0c56011c29385fe803f226c39a889714e622445778001002e26f400589e713e227fc46b80070d06007c4fc862903ee014422f8f0b0c560acc10180250f7e19341278c330552192c1fe8adc80a3002c4f38007000226f44f88a1f0da627e444b8a7311ae1a0c028894f00b225a42588dc280a3098c44889bd13e2))) (q (q (ReplayFast.packedGroup 6 0x26641b180e4803301a4046819100b90046008800700260014011802900021ac4448889711322bbc5bb8a7310a2007400c8b21002a3e740fb86d109ce00844f589f31d2a27ec15b85b91bce0eac2c1401d8d62223c512889115de1c445908f9d0da200744f589c708c6033a008c007002600140118029004a00647ce81f70da2139c01088d113d627ec6928c010d62269425b8089010e225c6918011166e0d141098962804b16fc0038013000a008c01480010e2200767ce86d109ce23444f589c71a4a30046918e950d62146c0448345091a22647158b0d10a20b5c62781c3014a403a009c005005237e405e400b800a0bcc06881f6800f002c002867b000e004c12f802508962c92003c0050052002c31d801d000a00940b2800b04ee076c0f98029000208f400382bf09ce004c15a82e104be01142b083f302f62184381805505da00ac160803504ae00ec22581c080770b0410082a522a604e4141403589ce396c1af90e480570014012825f05c20114009856107e605ec0b2800b04ee076c0148001047a001c15f802b0402128440b825680431c1c2c9401d80160014000823d000e0afc009802502ca19a42d1801d004200d40ea40218b461ccc2e886a9046644e200ec5a30cd206bc66d816504ee00a427381db04ae08dc0a640178a3a0c0a009c00b000a00a400380170c76002c15f80050052000411e84e7047e1184654820105c2097c009817104ee0b0412680250b3e01147d280210ac205a40f9804303362d0c0db82ed1061005e0058007057e00140148001047a11840ed803b058200940b28277002e07cc0cd84e7056a00b431780d9109a32043d384530b563f3a00bc00b000a009401480070c76001400581db003a095c170825f008a0dd400b403b801608fc00382bf000a00a4000823d09ce11846548201004a18ec015c297000a00a400082e104be01143718561023a03dc262402580160d4200ec00b057e00140148001047a139c11f8461149638b40f9842904ee162402b400b800a002c014801d02ca167c0108025007603ac3568897111e2cdc512802b09ce348c19e8e7502d2061435e86d519e6263a01dc00500520094005801d0042181c0b285a900764fec3568891111e22643db8a2516b221447ce84e722ca348c19e87271cea0ef40c281fd21720e1c8348c4f0a362f84092807107ae132c08083490daa039c3c287fa80770014005801d0b3e0b8412f81e1008a158402a83cb0c310096000800500160074010860702ca167c01488c5136226e44da86ad112e223c44c8d3517ba2894428802501d64fec4c282ef0eb24e7c0c285f71cea0aec4cc833d07221704093402580020014005801d004226d4303816513721ab44478b59144a225c59b89b1118a00a44d6907d20d2146c559831f1aee4b8c26c809d130a255c170825f049a0b247d240218b3e19a42b384170c3608cc198909e803b07dc00e800500520064010800b05c231d401d8c00803b007400c802100162c24012800508a60cf459584ff011e0f9c13a86e2803b07dc015801d0032002c002802905c231d48b2803b8d6201e444b8ea9166e05a40c280a70da227ec7e68962803b002c00c803b03ee0014014801d00f2459201dc0050c0e179c4f0401d8c0e166c75480ef003a358a012c25f1655007602d8ec4803300044db85e70009002e00280290032020c00c8007000a002c1318001007e0094002802902ca3e74358889115de226442882b708aa2c846f3888f144a225c53987b71a4a1834373801d08ea010404d83ab008e0d3c03f82c3050a170c01d86d50f021f6c31a82ed01fe1c0c28c8604808f1b544c74041800a34942d1866900521b541518982803b1ac444c885111222bbc4478b59112e29cc02085bf0039010657784551a4a026c1d5848719ea41f483480950156057a01fc019000e00140148001004a139c7ce4025918600a200cc007000a002c0b2826300520004170825f008a158400c88cd13ba27b44d984e70d62224444b888f1132226c8b28aef14e628945ac88510e6a0adc1d5802508ea0fcc0bd84370e0627a41768c4d0076067c68182950c7100ee62681190b8d0096273845322ca05ac4e183870a3633d404a801f0b1d00660058019089619fa00cc019000a002c0b280291c52349412f82e104c600ac3588891112e223c44c8aef14e62d64428845500f23aa41418025003b11545908de716b2349401d801d13920eac317807f06962b7200ecb590a3633d483e8c4f012a2afc769831f011630bc3b38685003900ee69289f5138a0eac317851b20fa0c5c01e4025800a0b8412f80450ac2059401485a3004a266c0c483468057001c0328004804b0b84002825f008a168c034803b0315006617080050016097c0228007000238a400c8007000226c4002800b02ca26e4356889910a200a471483ab11361cd444b8a73118a0b8412f80450ac20fcc0bd870305da10dc4da834f21ae036429082a90c5a19dc024868b020500660b286ad113221444478b59112e29cc4dc89b1118a00a44d6851b05a641f4834928b06c202ac00b89b501ae04da00bc59b00d206a484f400b800a002c38380dc80271624002400b800a00a464f8007000a00a40008f7d0d5a224444c889b15de214439a8f9d03ee1b44170825f136e0adc6f3916509ce01e41d58ea90b5e) (ReplayFast.packedGroup 6 0x3a415e87810fb61dbc073801708ea00446eb80af03e645d437f87030526015431a819b01620f2425982c101da02fa00bc0310052139c1d5860d0ad20ad411f84611916313c23c825706c2005c0f992cb02de0efc13386010995005e2cf86690bba306c1bf4015801200140148001047a139c1d582b70c1a001c011801d001a16a400c8475002207cc23182bd0ede006c05781a10525003e0028001001208f4006800700462bbc5bb845300de099a001c00b0026002413b80170f9e1fa44258881001200140148001047a139c1d582b7000e008c16b860d003a0ad400685a9001e000c00c8475002200540f98427023215f418c828e801f00240028029000208f427383ab056e0034003802305ae007415a85a90036296c41387cb15f605a40078e75084e15f418e8fbf0d19006e00480050052000411e84e707560adc00881f308c6009a00cc2b5047e02846274017801a001400380230012002c63e82d70c1a00a4000823d0026139c00e8569056a16a45778453067a005c12b833f0ea1005e006859f0b6a001c0028029000217dc0628dfd153e0f9c76290b10989005600181bf00ea1db407482c302ae02bc0ce828c801f06fc10180e905861e6c147819702fd002e1a88009801200340028c7518e6047c27282cb02ca001c01180290002002c2b484c50d620f4c585889115de2ddc3888f0b1d2a1b4413380c90ab2258a005c009000a00a40b287070da200544f04009800e001401180130d6222445778029002e139c229833d1132214415b8e1d16ee3c2c974888f144a225c539800b001a16a400c8e7502d2099c16b8009001e139c1d582d722ca020415b8463074e1024627857d1ae60c641ca400f8d62226442884e707562244577845322ca020470e888f16b22894012800f07be06fa004c005000e008c00986b111222ddc0068aef0052005c2738453067a002c97480191cea05a413382d70c1a4594040889910a20adc4478a25112e29cc37389f508c6006c6b983b100a6002200dc02f003e15dc2b983f907750066358889115de139c229889910a20adc785888f144a3df41d580a70da2118c06983df0e59005e0068001000a00a400380230016004c3588891112e34d4539889910a22ddc97489b50da226dc4dc8bdd002e2c340b48e7517623efc2e28127253617dc4cc40178002001401480070046002c00986b11122225c69a889910a22ddc974888f144a26d423189b917ba0b2c16c82d70dc613941d580d90a32146c29089ad074e005c15e844b0afa1cf40ab831d063224f42a98edf051e162c1ef801b0b820e4c4cc4013800a00a40098f9c802b434405e400b801a00142ce80390015003e3b682c3015e3e42005c0050052001c01186b111222bbc00c800d0dce002c2738453067a003c358889115de00543688020801f00342ce8007000a19a400740218d62224457784e708a6226442882b71642223c51288971a6a16fc4fd83ab01960cf41ef85951c1e2692005c0050016019200cc001000a00442f389b6802300342ce8007000a19a42b3832b001f198c01b400d801e0014333800f03b60044002802900260afc0008007004609dc0f9823d09ce0ad4016801d001a212c15b83ab0285003611e801d005a0ad457786d1075e18bc52d8453059a19dc006848d0f5e06840f3816680230014009800f0002001c0118011000a003c3334011847a00443e7882b1096220401482bf047a139c00c801d81120b6474f4019857e09dc014823d09ce0eac15b80190b7e076c15a86e706a2183433480cb0c5a165433b82570552023417b8bd480330afc13b8029047a139c1d582b703b60ad411f846108f20d841a8909f032219dc14e828e802300a415f84e703b62bbc00a8e5b14b6114c12b81db091a2ddc2dc800d06a219a42d1861b03be059c0c881930ba217ac160400f800e004c0028001001e004200bc3a71132214444b8d35037e005c1ce8579003a1a32007c1650c1a008c01486b10172224444b888f11322bbc5398a2510a200640108015001e27744f689e909ce0adc1d584631d2a034c34e840901b213b40d0851b033e171a007c0210d6222445778de7002a2264428889714e62ddc7ce85b909ce0adc0198e95001e21d431883ab0b0623ec17b819d162900864d889b3136a26e401086b111361cd444c885102aa13ac82b40218d62223c512846311222ddc2dc889910a200841d580d90a42024a010c6b1113221444488b770b72223c512846311361cd41f084c70042012c619868b009100860df889910a2225c69a83a7073a1a342bd801d86360c7410c401980321ac44488aef00523e7427384530046005433485bf113221444478b590172059415b801d13da0eac01289c30dce1834358888f144a16fc065889b0e6a225c69a83df004214bc03a80e9063215bc586402589ce0eac229851b20fa322c00f80cc803b1ac444c88511f3a0adc4488aef09ce114c74a9165002a168c5bb80b91bce12342dc81950066002443a86b111222bbc6f384e711322144447860d0c62186c1d581df055206743aa40198b4619a40b286b1113221444478b59112e2cdc05c8029136226cc4dc86d5130a00744d68a710032008417691b71bae09fc1c08198804319a458a81910abd00760b289b90b4619a4014851b20fa0d8484f85cf0322017458a85eb05ee)) (q (ReplayFast.packedGroup 2 0x2c0018073059a0bbc74f800f1d121f3c3f4884b18ce3a14063832107560af4154824b0ede00f428d8f368007002c006859f000a001c01180290002002411e801309ce007413b8569056a0a9c0f080031d3e021c0408201001e1f3c3f4882b1096220415b83ab002a00c40fc824b00ea0c840a482ed05ee) (ReplayFast.packedGroup 1 0x5005200240008165014500060048277000a00a4000823d056a001c011801309ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115161 : (runProg 6 (evenMask 217) (s2115161,get4 s2115161 0) p2115161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h52 h54 h58 h59 h61 h64 h91 h97 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115161 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u6 Z1071 6),Z4162,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u7 Z1978 7),Z2694⟩,⟨⟨Z431,Z3827,Z431,Z431⟩,(R Z1317 u122 122),(R (R Z2195 u44 44) u59 59),Z2858⟩,⟨⟨(R u6 Z644 6),Z3983,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1545 27),Z2360,(R Z3261 u125 125)⟩,⟨⟨Z882,Z4062,Z882,Z882⟩,(R u97 Z1786 97),Z2464,Z3443⟩⟩,⟨⟨⟨Z187,Z3710,Z187,Z187⟩,(R u7 Z1120 7),Z2019,(R Z2752 u125 125)⟩,⟨⟨(R u27 Z477 27),Z3867,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1423 u91 91) u96 96),Z2257,(R Z2911 u118 118)⟩,⟨⟨Z686,Z4003,Z686,Z686⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2386,Z3320⟩,⟨⟨(R u27 Z913 27),Z4106,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1833,(R u121 (R u97 Z2522 97) 121),Z3500⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3750,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1163,Z2063,Z2812⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3911,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1476 u125 125),Z2274,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1705,Z2411,Z3372⟩,⟨⟨Z985,Z4124,Z985,Z985⟩,Z1881,Z2613,Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3783,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R (R Z1263 u73 73) u81 81) u91 91),Z2152,Z2837⟩,⟨⟨Z579,Z3951,Z579,Z579⟩,(R u126 Z1514 126),(R Z2327 u125 125),(R u126 (R (R Z3208 u118 118) u125 125) 126)⟩,⟨⟨(R Z791 u96 96),Z4042,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1746,Z2431,Z3412⟩,⟨⟨Z1005,Z4142,Z1005,Z1005⟩,(R u54 (R u6 Z1925 6) 54),Z2678,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3654,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u54 (R u6 Z1077 6) 54),(R u71 Z1994 71),Z2698⟩,⟨⟨Z440,Z3831,Z440,Z440⟩,(R Z1321 u122 122),(R Z2217 u123 123),Z2869⟩,⟨⟨(R u6 Z651 6),Z3991,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1553 27),(R u126 Z2365 126),(R u126 Z3293 126)⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z4081,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1800,Z2472,Z3469⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3716,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1132,Z2028,(R u54 Z2759 54)⟩,⟨⟨(R u27 Z484 27),Z3875,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u61 Z1437 61),Z2261,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4007,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u97 (R u65 Z1670 65) 97),Z2390,Z3327⟩,⟨⟨(R (R (R Z945 u67 67) u81 81) u91 91),Z4110,(R (R (R Z945 u67 67) u81 81) u91 91),(R (R (R Z945 u67 67) u81 81) u91 91)⟩,Z1837,Z2541,Z3512⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3758,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1174 32),(R u121 Z2102 121),Z2817⟩,⟨⟨Z556,Z3921,Z556,Z556⟩,(R Z1480 u125 125),(R u61 Z2292 61),(R Z3104 u122 122)⟩,⟨⟨Z739,Z4027,Z739,Z739⟩,(R Z1716 u33 33),Z2415,Z3378⟩,⟨⟨Z991,Z4128,Z991,Z991⟩,(R u97 Z1889 97),(R (R Z2619 u52 52) u59 59),Z3569⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3789,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2161,Z2843⟩,⟨⟨(R Z602 u5 5),Z3961,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u126 Z1526 126),Z2331,(R u61 Z3225 61)⟩,⟨⟨Z845,Z4047,Z845,Z845⟩,Z1763,Z2435,Z3420⟩,⟨⟨Z1032,Z4147,Z1032,Z1032⟩,(R u70 Z1944 70),Z2682,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1095 70),(R u71 Z2002 71),(R u61 Z2715 61)⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R Z2222 u123 123),Z2891⟩,⟨⟨(R u70 Z667 70),Z3995,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1582 u91 91) u96 96),(R u126 Z2371 126),(R u126 Z3301 126)⟩,⟨⟨Z898,Z4085,Z898,Z898⟩,(R (R Z1820 u44 44) u52 52),Z2480,Z3477⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3722,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1146 71),Z2048,(R (R u54 Z2777 54) u62 62)⟩,⟨⟨Z507,Z3883,Z507,Z507⟩,Z1457,Z2265,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4013,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u97 (R u65 Z1679 65) 97),Z2395,Z3335⟩,⟨⟨Z952,Z4115,Z952,Z952⟩,Z1846,Z2571,Z3519⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3762,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1190,Z2135,Z2824⟩,⟨⟨Z563,Z3929,Z563,Z563⟩,(R u32 Z1484 32),Z2306,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u32 Z751 32),Z4032,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u97 Z1724 97),Z2420,Z3385⟩,⟨⟨Z997,Z4133,Z997,Z997⟩,(R Z1902 u69 69),(R Z2642 u123 123),Z3575⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3811,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1297,(R Z2168 u122 122),Z2847⟩,⟨⟨Z616,Z3969,Z616,Z616⟩,(R u32 Z1536 32),Z2340,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z852,Z4053,Z852,Z852⟩,(R u97 Z1773 97),Z2450,Z3427⟩,⟨⟨(R (R Z1051 u69 69) u81 81),Z4152,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1958,Z2686,Z3619⟩⟩⟩,⟨⟨⟨⟨Z161,Z3692,Z161,Z161⟩,Z1110,Z2011,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3863,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1416,Z2253,(R Z2907 u118 118)⟩,⟨⟨(R u70 Z674 70),Z3999,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1590 32),Z2382,(R Z3315 u96 96)⟩,⟨⟨Z905,Z4102,Z905,Z905⟩,(R (R Z1825 u44 44) u52 52),Z2486,Z3491⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3742,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1153 71),Z2059,Z2808⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z3900,(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,Z1465,Z2269,Z3096⟩,⟨⟨(R u71 Z721 71),Z4018,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u97 (R u65 Z1685 65) 97),Z2406,Z3351⟩,⟨⟨(R (R Z975 u28 28) u52 52),Z4119,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1850,(R Z2591 u122 122),Z3545⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3776,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u96 96),(R (R Z2143 u44 44) u58 58),Z2833⟩,⟨⟨Z575,Z3940,Z575,Z575⟩,(R u32 Z1493 32),Z2317,(R u126 Z3200 126)⟩,⟨⟨Z761,Z4038,Z761,Z761⟩,Z1731,Z2425,Z3401⟩,⟨⟨Z1001,Z4137,Z1001,Z1001⟩,(R u6 Z1920 6),Z2674,Z3589⟩⟩,⟨⟨⟨Z421,Z3823,Z421,Z421⟩,Z1303,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2854⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3979,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R u32 (R u27 Z1540 27) 32),Z2356,Z3257⟩,⟨⟨Z860,Z4057,Z860,Z860⟩,Z1778,(R Z2459 u64 64),Z3436⟩,⟨⟨Z1057,Z4157,Z1057,Z1057⟩,(R u7 Z1968 7),Z2690,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4164,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u71 Z1988 71),Z2695⟩,⟨⟨Z433,Z3828,Z433,Z433⟩,(R Z1318 u122 122),Z2201,Z2859⟩,⟨⟨(R u6 Z647 6),Z3984,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1546 27),(R u126 Z2361 126),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z884,Z4078,Z884,Z884⟩,Z1789,Z2465,Z3446⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3712,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u7 Z1127 7),Z2022,(R u54 Z2754 54)⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,(R (R Z1424 u91 91) u96 96),Z2258,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z688 7),Z4004,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2387,Z3321⟩,⟨⟨(R u27 Z916 27),Z4107,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1834,(R u121 Z2525 121),Z3508⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3754,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1168 32),(R u121 Z2093 121),Z2813⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3915,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1477 u125 125),Z2275,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),Z4024,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1707,Z2412,Z3373⟩,⟨⟨Z986,Z4125,Z986,Z986⟩,(R u97 Z1883 97),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3564⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3784,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1269,Z2154,Z2839⟩,⟨⟨Z580,Z3955,Z580,Z580⟩,(R u126 Z1516 126),(R Z2328 u125 125),(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z795 1),Z4043,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1751,Z2432,Z3413⟩,⟨⟨Z1011,Z4143,Z1011,Z1011⟩,(R u70 Z1935 70),Z2679,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3656,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1086 70),(R u71 Z1997 71),Z2699⟩,⟨⟨Z442,Z3832,Z442,Z442⟩,(R u27 Z1339 27),(R Z2219 u123 123),(R u54 Z2875 54)⟩,⟨⟨(R u6 Z653 6),Z3992,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1575,(R u126 Z2367 126),Z3295⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z4082,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1803,Z2473,Z3470⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3718,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),Z2033,(R u54 Z2760 54)⟩,⟨⟨(R u27 Z490 27),Z3880,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1449 u25 25),Z2262,Z3052⟩,⟨⟨(R u7 Z697 7),Z4008,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u97 (R u65 Z1673 65) 97),Z2392,Z3328⟩,⟨⟨(R (R (R Z948 u67 67) u81 81) u91 91),Z4112,(R (R (R Z948 u67 67) u81 81) u91 91),(R (R (R Z948 u67 67) u81 81) u91 91)⟩,Z1839,(R u54 Z2560 54),Z3514⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3759,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u32 Z1178 32),(R u121 (R u97 Z2104 97) 121),Z2818⟩,⟨⟨Z559,Z3923,Z559,Z559⟩,Z1481,(R Z2298 u41 41),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u32 Z745 32),Z4028,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1718 u33 33),Z2416,Z3380⟩,⟨⟨Z992,Z4129,Z992,Z992⟩,(R u97 Z1890 97),Z2626,Z3570⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3791,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R Z2164 u122 122),Z2844⟩,⟨⟨(R Z604 u5 5),Z3963,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1528 u96 96),Z2333,(R u61 Z3226 61)⟩,⟨⟨Z847,Z4049,Z847,Z847⟩,(R Z1768 u33 33),Z2437,Z3422⟩,⟨⟨Z1034,Z4148,Z1034,Z1034⟩,(R u70 Z1946 70),Z2683,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1097 70),(R u71 Z2003 71),Z2739⟩,⟨⟨Z460,Z3860,Z460,Z460⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2250,Z2902⟩,⟨⟨(R u70 Z668 70),Z3996,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1583 u91 91) u96 96),(R u126 Z2372 126),(R u126 Z3302 126)⟩,⟨⟨(R u27 Z900 27),Z4086,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1821 u44 44),Z2482,Z3479⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3724,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),Z2049,(R (R u54 Z2778 54) u62 62)⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z3884,(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,Z1459,Z2266,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z714 71),Z4014,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u97 (R u65 Z1681 65) 97),Z2399,Z3337⟩,⟨⟨Z954,Z4116,Z954,Z954⟩,Z1847,Z2583,Z3521⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3763,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1193,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2829⟩,⟨⟨Z565,Z3931,Z565,Z565⟩,Z1486,Z2309,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z752,Z4034,Z752,Z752⟩,(R u97 Z1725 97),Z2421,Z3386⟩,⟨⟨Z998,Z4134,Z998,Z998⟩,Z1905,(R Z2644 u123 123),Z3577⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3816,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1298,(R Z2169 u122 122),Z2849⟩,⟨⟨Z622,Z3971,Z622,Z622⟩,(R u32 Z1537 32),Z2342,Z3245⟩,⟨⟨Z854,Z4054,Z854,Z854⟩,(R u97 Z1774 97),(R (R Z2456 u44 44) u64 64),Z3432⟩,⟨⟨(R (R Z1053 u69 69) u81 81),Z4153,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u7 Z1962 7),Z2687,Z3620⟩⟩⟩,⟨⟨⟨⟨Z162,Z3696,Z162,Z162⟩,(R u7 Z1113 7),Z2013,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3864,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1417,Z2254,(R Z2908 u118 118)⟩,⟨⟨(R u70 Z676 70),Z4000,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1595 32),Z2383,Z3317⟩,⟨⟨(R u27 Z907 27),Z4103,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1827,Z2487,Z3495⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3743,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),Z2060,Z2809⟩,⟨⟨Z527,Z3903,Z527,Z527⟩,Z1466,Z2270,Z3097⟩,⟨⟨(R u71 Z723 71),Z4020,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u97 Z1687 97),Z2408,Z3352⟩,⟨⟨(R (R Z976 u28 28) u52 52),Z4120,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1851,(R (R Z2592 u118 118) u122 122),Z3546⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3778,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1213 u96 96),Z2144,Z2834⟩,⟨⟨Z576,Z3943,Z576,Z576⟩,(R Z1506 u62 62),(R Z2323 u125 125),(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R Z786 u96 96),Z4039,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1733,Z2427,Z3403⟩,⟨⟨Z1002,Z4139,Z1002,Z1002⟩,(R u54 (R u6 Z1921 6) 54),Z2675,Z3591⟩⟩,⟨⟨⟨Z424,Z3824,Z424,Z424⟩,Z1307,(R (R Z2192 u41 41) u44 44),Z2855⟩,⟨⟨Z633,Z3980,Z633,Z633⟩,(R u32 (R u27 Z1541 27) 32),Z2357,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z863,Z4058,Z863,Z863⟩,Z1780,(R (R Z2460 u44 44) u64 64),Z3437⟩,⟨⟨(R u6 Z1060 6),Z4158,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u7 Z1971 7),Z2691,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3652,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u6 Z1074 6),Z4166,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u71 Z1991 71),Z2696⟩,⟨⟨Z434,Z3829,Z434,Z434⟩,(R Z1319 u122 122),Z2205,(R u54 Z2862 54)⟩,⟨⟨(R u6 Z648 6),Z3987,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1547 27),Z2362,(R u126 Z3291 126)⟩,⟨⟨Z886,Z4079,Z886,Z886⟩,(R Z1797 u67 67),Z2467,Z3449⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3713,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u7 Z1129 7),Z2023,(R u54 Z2756 54)⟩,⟨⟨(R u27 Z480 27),Z3870,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1426 u91 91) u96 96),Z2259,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z691 7),Z4005,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2388,Z3323⟩,⟨⟨Z921,Z4108,Z921,Z921⟩,Z1835,(R u121 (R u97 Z2528 97) 121),Z3509⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3756,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1170,(R u121 Z2096 121),Z2814⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3917,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1478 u125 125),Z2276,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),Z4025,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1710,Z2413,Z3375⟩,⟨⟨Z987,Z4126,Z987,Z987⟩,(R u97 Z1884 97),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3566⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3786,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1286,Z2156,Z2840⟩,⟨⟨Z587,Z3957,Z587,Z587⟩,(R u126 Z1517 126),Z2329,(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩,⟨⟨(R u1 Z798 1),Z4044,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1752,Z2433,Z3415⟩,⟨⟨(R Z1027 u5 5),Z4144,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u70 Z1938 70),Z2680,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3658,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1089 70),(R u71 Z1999 71),Z2700⟩,⟨⟨Z443,Z3854,Z443,Z443⟩,(R (R u27 (R Z1343 u25 25) 27) u28 28),(R Z2220 u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z656,Z3993,Z656,Z656⟩,Z1576,Z2368,Z3296⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z4083,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1806,Z2475,Z3472⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3719,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),Z2034,(R u54 Z2765 54)⟩,⟨⟨(R u27 Z493 27),Z3881,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1455,Z2263,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4009,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u97 (R u65 Z1675 65) 97),Z2393,Z3331⟩,⟨⟨(R (R (R Z950 u67 67) u81 81) u91 91),Z4113,(R (R (R Z950 u67 67) u81 81) u91 91),(R (R (R Z950 u67 67) u81 81) u91 91)⟩,Z1841,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3515⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3760,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u32 Z1181 32),(R u121 (R u97 Z2107 97) 121),Z2819⟩,⟨⟨Z561,Z3925,Z561,Z561⟩,(R u32 Z1482 32),Z2303,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z746,Z4029,Z746,Z746⟩,(R u97 Z1721 97),Z2418,Z3382⟩,⟨⟨Z993,Z4131,Z993,Z993⟩,Z1892,Z2627,Z3572⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3792,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1295 u28 28) u58 58),(R Z2166 u122 122),Z2845⟩,⟨⟨Z609,Z3965,Z609,Z609⟩,Z1534,Z2334,(R u61 Z3227 61)⟩,⟨⟨Z849,Z4051,Z849,Z849⟩,(R Z1769 u33 33),Z2439,Z3424⟩,⟨⟨Z1039,Z4149,Z1039,Z1039⟩,(R u70 Z1949 70),Z2684,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1100 70),(R u71 Z2004 71),Z2742⟩,⟨⟨Z463,Z3861,Z463,Z463⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2251,Z2903⟩,⟨⟨(R u70 Z670 70),Z3997,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1585 u91 91) u96 96),(R u126 Z2374 126),(R u126 Z3304 126)⟩,⟨⟨Z902,Z4087,Z902,Z902⟩,(R (R Z1823 u44 44) u52 52),Z2483,Z3486⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3733,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1150 71),Z2051,Z2806⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z3885,(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,Z1460,Z2267,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4015,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u97 (R u65 Z1682 65) 97),Z2401,Z3339⟩,⟨⟨Z957,Z4117,Z957,Z957⟩,Z1848,(R (R Z2588 u118 118) u122 122),Z3524⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3764,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1196,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2830⟩,⟨⟨Z569,Z3933,Z569,Z569⟩,Z1487,Z2311,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u32 Z755 32),Z4036,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u97 Z1727 97),Z2422,Z3388⟩,⟨⟨Z999,Z4135,Z999,Z999⟩,(R u6 Z1912 6),(R Z2645 u123 123),Z3578⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3817,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1300,Z2170,Z2850⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3973,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u32 Z1538 32),(R Z2353 u62 62),Z3246⟩,⟨⟨Z856,Z4055,Z856,Z856⟩,(R u97 Z1775 97),(R Z2457 u44 44),Z3433⟩,⟨⟨(R (R Z1055 u69 69) u81 81),Z4154,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,(R u7 Z1965 7),Z2688,Z3632⟩⟩⟩,⟨⟨⟨⟨Z163,Z3707,Z163,Z163⟩,(R u7 Z1116 7),Z2016,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3865,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1421,Z2255,(R Z2909 u118 118)⟩,⟨⟨(R u70 Z677 70),Z4001,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1601 32),Z2384,Z3318⟩,⟨⟨(R u27 Z909 27),Z4104,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1830,(R u121 Z2516 121),Z3496⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3746,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),Z2061,Z2810⟩,⟨⟨Z528,Z3905,Z528,Z528⟩,Z1468,Z2271,Z3098⟩,⟨⟨(R u71 Z726 71),Z4021,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1693,Z2409,Z3353⟩,⟨⟨(R (R Z977 u28 28) u52 52),Z4122,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1852,(R (R Z2593 u118 118) u122 122),Z3548⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3780,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R Z1214 u96 96),Z2148,Z2835⟩,⟨⟨Z577,Z3945,Z577,Z577⟩,Z1512,(R Z2325 u125 125),(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R Z789 u96 96),Z4040,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1736,Z2429,Z3405⟩,⟨⟨Z1003,Z4140,Z1003,Z1003⟩,(R u6 Z1923 6),Z2676,Z3593⟩⟩,⟨⟨⟨Z425,Z3825,Z425,Z425⟩,Z1309,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2856⟩,⟨⟨(R u6 Z635 6),Z3981,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1543 32),(R u126 Z2358 126),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z866,Z4059,Z866,Z866⟩,(R u97 Z1783 97),(R (R Z2461 u44 44) u64 64),Z3439⟩,⟨⟨(R u6 Z1063 6),Z4159,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u7 Z1976 7),Z2692,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3653,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u54 (R u6 Z1076 6) 54),(R u71 Z1993 71),Z2697⟩,⟨⟨Z437,Z3830,Z437,Z437⟩,(R Z1320 u122 122),Z2214,(R u54 Z2863 54)⟩,⟨⟨(R u6 Z650 6),Z3988,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1552 27),(R u126 Z2363 126),(R u126 Z3292 126)⟩,⟨⟨Z889,Z4080,Z889,Z889⟩,Z1799,Z2469,Z3456⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3715,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u7 Z1130 7),Z2025,(R u54 Z2757 54)⟩,⟨⟨Z481,Z3871,Z481,Z481⟩,Z1428,Z2260,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z694 7),Z4006,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2389,Z3325⟩,⟨⟨Z931,Z4109,Z931,Z931⟩,Z1836,(R u121 (R u97 Z2531 97) 121),Z3510⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3757,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1172 32),(R u121 (R u97 Z2098 97) 121),Z2815⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3919,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1479 u125 125),(R u61 Z2279 61),(R Z3103 u123 123)⟩,⟨⟨Z735,Z4026,Z735,Z735⟩,(R Z1715 u33 33),Z2414,Z3376⟩,⟨⟨Z988,Z4127,Z988,Z988⟩,Z1886,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3568⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3787,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2158,Z2841⟩,⟨⟨(R Z601 u5 5),Z3959,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u126 Z1525 126),Z2330,Z3211⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4045,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1754,Z2434,Z3417⟩,⟨⟨(R Z1028 u5 5),Z4146,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u70 Z1940 70),Z2681,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3660,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1091 70),(R u71 Z2000 71),(R u61 (R u54 Z2702 54) 61)⟩,⟨⟨Z446,Z3858,Z446,Z446⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R Z2221 u123 123),Z2890⟩,⟨⟨(R u70 Z664 70),Z3994,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1581 u91 91) u96 96),(R u126 Z2369 126),Z3298⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4084,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1812,Z2477,Z3473⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3721,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),Z2043,(R u54 Z2766 54)⟩,⟨⟨Z496,Z3882,Z496,Z496⟩,Z1456,Z2264,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4010,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u97 (R u65 Z1676 65) 97),Z2394,Z3333⟩,⟨⟨Z951,Z4114,Z951,Z951⟩,Z1845,Z2570,Z3517⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3761,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1186,Z2117,Z2823⟩,⟨⟨Z562,Z3927,Z562,Z562⟩,(R u32 Z1483 32),Z2304,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u32 Z749 32),Z4031,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u97 Z1722 97),Z2419,Z3384⟩,⟨⟨Z995,Z4132,Z995,Z995⟩,(R u97 Z1895 97),(R Z2641 u123 123),Z3574⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3810,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1296,(R Z2167 u122 122),Z2846⟩,⟨⟨Z610,Z3967,Z610,Z610⟩,(R u32 (R u27 Z1535 27) 32),Z2336,Z3231⟩,⟨⟨Z850,Z4052,Z850,Z850⟩,(R Z1772 u33 33),Z2444,Z3425⟩,⟨⟨Z1045,Z4150,Z1045,Z1045⟩,(R Z1952 u118 118),Z2685,Z3618⟩⟩⟩,⟨⟨⟨⟨Z141,Z3690,Z141,Z141⟩,(R Z1105 u118 118),Z2005,Z2745⟩,⟨⟨Z466,Z3862,Z466,Z466⟩,Z1415,Z2252,(R Z2906 u118 118)⟩,⟨⟨(R u70 Z673 70),Z3998,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1589 32),Z2377,Z3307⟩,⟨⟨(R u27 Z903 27),Z4089,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R Z1824 u44 44) u52 52),Z2484,Z3488⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3735,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),Z2054,Z2807⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3886,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1462,Z2268,Z3095⟩,⟨⟨(R u71 Z720 71),Z4016,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u97 (R u65 Z1684 65) 97),Z2404,Z3341⟩,⟨⟨(R (R Z973 u28 28) u52 52),Z4118,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1849,(R (R Z2589 u118 118) u122 122),Z3540⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3775,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2832⟩,⟨⟨Z574,Z3937,Z574,Z574⟩,(R u32 Z1492 32),Z2315,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R u32 Z758 32),Z4037,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1730,Z2424,Z3390⟩,⟨⟨Z1000,Z4136,Z1000,Z1000⟩,(R u6 Z1918 6),(R Z2646 u123 123),Z3579⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3818,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1301,Z2188,Z2853⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3977,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u32 (R u27 Z1539 27) 32),(R Z2354 u62 62),Z3247⟩,⟨⟨Z858,Z4056,Z858,Z858⟩,Z1777,(R (R Z2458 u44 44) u64 64),Z3434⟩,⟨⟨(R (R Z1056 u69 69) u81 81),Z4155,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,(R u7 Z1967 7),Z2689,Z3633⟩⟩⟩,⟨⟨⟨⟨Z164,Z3708,Z164,Z164⟩,(R u7 Z1118 7),Z2017,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z474,Z3866,Z474,Z474⟩,(R (R Z1422 u91 91) u96 96),Z2256,Z2910⟩,⟨⟨(R u70 Z679 70),Z4002,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 (R Z1608 u28 28) 32),Z2385,Z3319⟩,⟨⟨Z911,Z4105,Z911,Z911⟩,Z1832,(R u121 Z2519 121),Z3498⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3749,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,Z2062,Z2811⟩,⟨⟨Z538,Z3907,Z538,Z538⟩,Z1471,Z2272,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1704,Z2410,Z3359⟩,⟨⟨Z981,Z4123,Z981,Z981⟩,(R (R Z1875 u5 5) u33 33),Z2594,Z3550⟩⟩,⟨⟨⟨Z315,Z3782,Z315,Z315⟩,(R u121 Z1249 121),Z2150,Z2836⟩,⟨⟨Z578,Z3947,Z578,Z578⟩,Z1513,(R Z2326 u125 125),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R Z790 u96 96),Z4041,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1745 u66 66),Z2430,Z3410⟩,⟨⟨Z1004,Z4141,Z1004,Z1004⟩,(R u54 (R u6 Z1924 6) 54),Z2677,Z3599⟩⟩,⟨⟨⟨Z428,Z3826,Z428,Z428⟩,Z1312,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2857⟩,⟨⟨(R u6 Z638 6),Z3982,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1544 32),Z2359,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z868,Z4060,Z868,Z868⟩,(R u97 Z1784 97),Z2462,Z3441⟩,⟨⟨(R u6 Z1069 6),Z4161,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u7 Z1977 7),Z2693,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115161 ok2115161)
