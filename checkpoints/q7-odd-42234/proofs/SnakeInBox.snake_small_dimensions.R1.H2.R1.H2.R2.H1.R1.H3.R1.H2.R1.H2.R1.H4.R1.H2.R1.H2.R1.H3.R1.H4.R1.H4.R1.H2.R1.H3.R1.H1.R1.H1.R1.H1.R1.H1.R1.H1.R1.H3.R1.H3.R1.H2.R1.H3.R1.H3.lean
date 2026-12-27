import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2466029 : Store4 := (node (node (node (node (node (lf 286739) (lf 417827) (lf 1585320401457250336) (lf 3375473)) (node (lf 1450129) (lf 117111478853827) (lf 7584211051) (lf 1523847)) (node (lf 10537361557) (lf 1679563) (lf 210015244632158) (lf 117659019165736)) (node (lf 95668720124038) (lf 14564384967) (lf 3309873) (lf 128658162139236))) (node (node (lf 1122437) (lf 170428463366166) (lf 811043) (lf 3416479)) (node (lf 117110136316053) (lf 5839069255) (lf 140203907735759) (lf 16643981319)) (node (lf 10671579287) (lf 14966972619) (lf 141304291852528) (lf 16107602032)) (node (lf 8560118009301034123400) (lf 123709622395033) (lf 3408201) (lf 8560118009301034123400))) (node (node (lf 110512261243017) (lf 516143) (lf 1612349146315407398) (lf 11274616837)) (node (lf 963857191810515078) (lf 1477224663142154248) (lf 141303419314353) (lf 14362001425)) (node (lf 1335331) (lf 132505178595529) (lf 3547567) (lf 123158724870216)) (node (lf 11879686315) (lf 123159933714588) (lf 3408215) (lf 11879686315))) (node (node (lf 1433745) (lf 1597507) (lf 13355938164155175485482) (lf 15704342533)) (node (lf 7969714099905612644488) (lf 129206375243971) (lf 17047683286) (lf 92369177608216)) (node (lf 125905692598437) (lf 186922681647124) (lf 3326223) (lf 125358687682646)) (node (lf 16040452267) (lf 140202833862875) (lf 3424613) (lf 16040452267)))) (node (node (node (lf 1204359) (lf 12349513876) (lf 15101321425) (lf 3391859)) (node (lf 10134659219) (lf 117111747322053) (lf 69826572574767) (lf 14362001415)) (node (lf 1286293) (lf 1695823) (lf 17249067247) (lf 128654135607336)) (node (lf 1333091880732508168) (lf 119311441764553) (lf 3522871) (lf 131957099724906))) (node (node (lf 1105927) (lf 136901614280857) (lf 6778560549) (lf 3441023)) (node (lf 1237015) (lf 98530627489893313900199942) (lf 1144046262788374734) (lf 10200743953)) (node (lf 14966579351) (lf 16040845519) (lf 3162371) (lf 14228602964)) (node (lf 102816082665643) (lf 14967070923) (lf 3162443) (lf 102816082665643))) (node (node (lf 147339658526724) (lf 8523341855) (lf 136904835899593) (lf 1523717)) (node (lf 1261025489527685140) (lf 128107668906181) (lf 1153054011731804336) (lf 15033171985)) (node (lf 11208532131) (lf 132506252353737) (lf 3227913) (lf 136352864600136)) (node (lf 1433647) (lf 53332690001999) (lf 3539287) (lf 1433647))) (node (node (lf 1695879) (lf 13624713411) (lf 130857655943338) (lf 16643981317)) (node (lf 7969822190145161560200) (lf 129207314800843) (lf 3080313) (lf 116558433779736)) (node (lf 8412490009117514285188) (lf 14564368581) (lf 3277077) (lf 139652339056726)) (node (lf 8781505959783715651750) (lf 140202833862815) (lf 3408231) (lf 8781505959783715651750)))) (node (node (node (lf 1597587) (lf 4228276263) (lf 15101272273) (lf 3408249)) (node (lf 1220629) (lf 7822338331541218279556) (lf 69826438324303) (lf 15033171975)) (node (lf 6375612447) (lf 6375989319) (lf 17114718399) (lf 1523892)) (node (lf 101716705222821) (lf 123709622509721) (lf 3522881) (lf 139654083887216))) (node (node (lf 581639) (lf 136351858360472) (lf 15571132580) (lf 57349)) (node (lf 5838659603) (lf 963880284776317062) (lf 1144045712696787118) (lf 1474577)) (node (lf 53328528793625) (lf 62128917192783) (lf 3227907) (lf 15302344804)) (node (lf 129205167038635) (lf 122060489179290) (lf 3211601) (lf 129205167038635))) (node (node (lf 1417373) (lf 140200551866527) (lf 136905372803241) (lf 14228168788)) (node (lf 88520954929301) (lf 8560226109437932765320) (lf 1153054011328954544) (lf 15704342545)) (node (lf 55528088969251) (lf 8855446076609772716176) (lf 3260685) (lf 123159530176596)) (node (lf 4228243495) (lf 69825498701855) (lf 3342687) (lf 4228243495))) (node (node (lf 927837191354318982) (lf 46734143692867) (lf 925803) (lf 1187847)) (node (lf 120407060603027) (lf 1679437) (lf 17249018041) (lf 128653061865496)) (node (lf 3154452519) (lf 118761551593620) (lf 3522841) (lf 16107913328)) (node (lf 7583703081) (lf 140202699612367) (lf 3539303) (lf 7583703081)))) (node (node (node (lf 73733) (lf 1396149972701069334) (lf 9445746397715736690848) (lf 3506553)) (node (lf 99516071190675) (lf 1630279) (lf 110621361578709332567638062) (lf 15704342535)) (node (lf 86441664369572614550798358) (lf 14027448519) (lf 141304358969585) (lf 1786036)) (node (lf 101716705222793) (lf 136903762026697) (lf 3342661) (lf 101716705222793))) (node (node (lf 1630343) (lf 104466155389082) (lf 196819964149830) (lf 1187845)) (node (lf 118207768879251) (lf 44535120453701) (lf 141303419363561) (lf 13422362641)) (node (lf 123705863954585) (lf 101553901283135817486237712) (lf 3416479) (lf 17047175294)) (node (lf 129205167022243) (lf 14698586317) (lf 3424597) (lf 129205167022243))) (node (node (lf 385055) (lf 139650795946142) (lf 1117024664621449384) (lf 1785989)) (node (lf 101715094446217) (lf 58829174300739) (lf 203416228479026) (lf 16643981329)) (node (lf 99517413499043) (lf 5839151171) (lf 3211535) (lf 136353669906516)) (node (lf 11879702695) (lf 12913288357932668928030) (lf 3490145) (lf 11879702695))) (node (node (lf 401425) (lf 55531042054213) (lf 925773) (lf 11274616839)) (node (lf 120409073901723) (lf 663629) (lf 136904835801273) (lf 12080971816)) (node (lf 385063) (lf 1540282755446358086) (lf 3424553) (lf 128657893703776)) (node (lf 132503030833321) (lf 9371950412022486253726) (lf 3342701) (lf 132503030833321))))) (node (node (node (node (lf 548883) (lf 417811) (lf 1585320401457250336) (lf 3457393)) (node (lf 1712273) (lf 125907571876035) (lf 8523751535) (lf 13422878792)) (node (lf 1286299) (lf 14027432133) (lf 210015244632126) (lf 14631108648)) (node (lf 1384489) (lf 14967038103) (lf 3359031) (lf 131956697071716))) (node (node (lf 1220741) (lf 1396149972701069334) (lf 1876069) (lf 3359103)) (node (lf 117110136348821) (lf 5302181955) (lf 140203907735727) (lf 16644104312)) (node (lf 12819095707) (lf 16040714443) (lf 141304291852512) (lf 16644472952)) (node (lf 8560118009301034107016) (lf 136904298930329) (lf 3424585) (lf 8560118009301034107016))) (node (node (lf 6198790635083801870468) (lf 516127) (lf 136905372803301) (lf 11275378728)) (node (lf 1253401) (lf 1477224663142137864) (lf 132506789224625) (lf 14362484822)) (node (lf 2617548835) (lf 132506252353743) (lf 3383707) (lf 125357748158536)) (node (lf 11611234469) (lf 119860996178076) (lf 3424599) (lf 11611234469))) (node (node (lf 1695889) (lf 4765294659) (lf 131407411765419) (lf 15704563818)) (node (lf 7969822190145161576596) (lf 129207314784459) (lf 2039929) (lf 12080840728)) (node (lf 125906229469349) (lf 1531270608053633044) (lf 3178773) (lf 128657222615126)) (node (lf 12819226791) (lf 123710025195679) (lf 3457381) (lf 12819226791)))) (node (node (node (lf 1335431) (lf 101167217803412) (lf 17248821471) (lf 3424627)) (node (lf 10403094675) (lf 125907840344261) (lf 8523735147) (lf 14362402902)) (node (lf 1302559) (lf 5436465223) (lf 17249067199) (lf 131952670539816)) (node (lf 1333091880732491784) (lf 119311441764505) (lf 3350935) (lf 136355146301546))) (node (node (lf 73735) (lf 136901614182553) (lf 1603336999258325028) (lf 3473791)) (node (lf 2080579607) (lf 113812943986883) (lf 1144046262788374702) (lf 10201735192)) (node (lf 14966841503) (lf 8781650092566125297862) (lf 3187075) (lf 14362820694)) (node (lf 129204361732267) (lf 14967070875) (lf 3195211) (lf 129204361732267))) (node (node (lf 1286289) (lf 8523341871) (lf 136904835899561) (lf 1523845)) (node (lf 1261021641035644936) (lf 128106595131529) (lf 1085498367650955440) (lf 15033573472)) (node (lf 11476967587) (lf 8265082710607389065360) (lf 3178765) (lf 139651399532616)) (node (lf 4228259887) (lf 69825498701911) (lf 3162463) (lf 4228259887))) (node (node (lf 1433759) (lf 13624729795) (lf 15772237994) (lf 16644087928)) (node (lf 18924920850) (lf 129207314768067) (lf 3080313) (lf 14630977560)) (node (lf 1368103) (lf 14564368533) (lf 3162391) (lf 15034171488)) (node (lf 1450033) (lf 122610245099727) (lf 3424615) (lf 1450033)))) (node (node (node (lf 1597603) (lf 4228276247) (lf 17248821465) (lf 3424633)) (node (lf 46730922074131) (lf 8412634141899923931268) (lf 69826438324271) (lf 15033491552)) (node (lf 4228112407) (lf 7449731143) (lf 17114587327) (lf 13423247432)) (node (lf 128104984289445) (lf 119311441666201) (lf 3547567) (lf 139654620758136))) (node (node (lf 1122439) (lf 105015911211163) (lf 15369535652) (lf 1105925)) (node (lf 5838725143) (lf 963883583378350214) (lf 1974385) (lf 1474705)) (node (lf 6509830175) (lf 53331750395977) (lf 3285391) (lf 15704997994)) (node (lf 102816082649251) (lf 15101288661) (lf 3342673) (lf 102816082649251))) (node (node (lf 1679517) (lf 105015844126878) (lf 132506789159081) (lf 14362001413)) (node (lf 101715094462613) (lf 8560262138234951729288) (lf 811091) (lf 15704662122)) (node (lf 95119098552483) (lf 5839167571) (lf 3293453) (lf 125358553464916)) (node (lf 7449468967) (lf 69825364418639) (lf 3375457) (lf 7449468967))) (node (node (lf 1187857) (lf 46734412128323) (lf 876645) (lf 1105937)) (node (lf 120409073885339) (lf 5167996997) (lf 16712016089) (lf 131951596797976)) (node (lf 335911) (lf 1761367) (lf 3277083) (lf 16644784248)) (node (lf 11216124826914795094032) (lf 140202699612319) (lf 3391851) (lf 11216124826914795094032)))) (node (node (node (lf 172037) (lf 170428463464486) (lf 827491) (lf 3539321)) (node (lf 99516339626131) (lf 47833655337027) (lf 140203907735787) (lf 15704580202)) (node (lf 10805829787) (lf 14966989007) (lf 141304358969569) (lf 15033860192)) (node (lf 128105521225897) (lf 119311307448473) (lf 3162439) (lf 128105521225897))) (node (node (lf 40134926082057) (lf 12550750362) (lf 196819964149798) (lf 1089553)) (node (lf 118208171532435) (lf 44535120453641) (lf 132507192074449) (lf 13422960712)) (node (lf 725166411895472272) (lf 101553901350691461298487312) (lf 3449251) (lf 116561655005256)) (node (lf 837765199746654370) (lf 14698586269) (lf 3473749) (lf 837765199746654370))) (node (node (lf 647199) (lf 4228259873) (lf 1117020815994978472) (lf 15033475168)) (node (lf 119309428007061) (lf 1486230763086635074) (lf 2089209) (lf 16644186232)) (node (lf 125905692565667) (lf 5839151123) (lf 3244303) (lf 139652204838996)) (node (lf 12819243183) (lf 12913288357382309134366) (lf 3514795) (lf 12819243183))) (node (node (lf 663569) (lf 55531042086981) (lf 827469) (lf 11275395112)) (node (lf 120409073868947) (lf 630853) (lf 1153058409375531192) (lf 12483625000)) (node (lf 96218610196643) (lf 1540282755446358038) (lf 3457321) (lf 131956428636256)) (node (lf 797232803100295312) (lf 1843297) (lf 3162479) (lf 797232803100295312))))) (node (node (node (node (lf 548899) (lf 101716973625493) (lf 193520556703776) (lf 3482023)) (node (lf 1543675923) (lf 125907840311491) (lf 7584211023) (lf 14227767303)) (node (lf 10805813397) (lf 1712333) (lf 210015244501054) (lf 123156577386536)) (node (lf 1333091880732508196) (lf 14430036119) (lf 3424567) (lf 136354743648356))) (node (node (lf 1351813) (lf 101716973658265) (lf 6778806341) (lf 3383707)) (node (lf 7822122132367603810436) (lf 5839052867) (lf 140203773485263) (lf 17046683655)) (node (lf 14966579355) (lf 14966972615) (lf 141304291786976) (lf 17047126142)) (node (lf 1400875) (lf 136903761928345) (lf 3457353) (lf 1400875))) (node (node (lf 7379382255801213173892) (lf 1040447) (lf 132506789388489) (lf 1474565)) (node (lf 13745439023113) (lf 128106595147973) (lf 141303419117745) (lf 1785873)) (node (lf 2886000675) (lf 132505178579145) (lf 3178761) (lf 128656283091016)) (node (lf 11879686309) (lf 123159531061404) (lf 3473751) (lf 11879686309))) (node (node (lf 1302663) (lf 5033730115) (lf 15973834954) (lf 16107044869)) (node (lf 7969822186296669536392) (lf 120410416439491) (lf 3080313) (lf 12483493912)) (node (lf 125906229502117) (lf 1531270608053633044) (lf 3195157) (lf 131955757547606)) (node (lf 16040452263) (lf 140202833862871) (lf 3506533) (lf 16040452263)))) (node (node (node (lf 1597575) (lf 12148048020) (lf 123710025179345) (lf 3252619)) (node (lf 10403111059) (lf 125908377215173) (lf 7449960527) (lf 1785863)) (node (lf 2214846487) (lf 6376005711) (lf 141304358756543) (lf 136350717116456)) (node (lf 128104447402149) (lf 123709622509769) (lf 3375425) (lf 139653681234026))) (node (node (lf 188423) (lf 101716906541208) (lf 128108474179749) (lf 3506559)) (node (lf 47830836387863) (lf 118210990497987) (lf 1080995317913600174) (lf 11274616849)) (node (lf 1318945) (lf 1712209) (lf 3195139) (lf 1786042)) (node (lf 102815948431523) (lf 14698504347) (lf 3244363) (lf 102815948431523))) (node (node (lf 1417361) (lf 8523341855) (lf 128108474212521) (lf 13422862408)) (node (lf 1261025489527685128) (lf 8560262142083443769540) (lf 1153054011731607728) (lf 15301640209)) (node (lf 93469629776035) (lf 8855378520966094717072) (lf 3195149) (lf 117661971955796)) (node (lf 7449485359) (lf 53332690001951) (lf 3277151) (lf 7449485359))) (node (node (lf 1695903) (lf 111063963566275) (lf 130857655943338) (lf 17046683653)) (node (lf 102815008792731) (lf 981897982156300482) (lf 3080313) (lf 123155503644696)) (node (lf 2751782947) (lf 119311307415701) (lf 3227927) (lf 15302606948)) (node (lf 3288719401) (lf 140202699612375) (lf 3457383) (lf 3288719401)))) (node (node (node (lf 873787397950718084) (lf 3422871575) (lf 15101272225) (lf 3449251)) (node (lf 1243006692703223812) (lf 8412670172895966150788) (lf 8523735119) (lf 15301640199)) (node (lf 6375596055) (lf 7449862223) (lf 140203773386943) (lf 14228553812)) (node (lf 101716168319113) (lf 123709622493385) (lf 3178821) (lf 101716168319113))) (node (node (lf 1237127) (lf 12752216234) (lf 127558718357668) (lf 1089543)) (node (lf 84023517438318590189256710) (lf 963883583311200390) (lf 7584211025) (lf 1523729)) (node (lf 6509830169) (lf 62128917192781) (lf 3326211) (lf 16107651184)) (node (lf 129204361715875) (lf 15101288653) (lf 3375445) (lf 129204361715875))) (node (node (lf 1679533) (lf 139650796044462) (lf 136904835670185) (lf 14362386518)) (node (lf 101715631349911) (lf 8560262142083443769480) (lf 811059) (lf 16107044881)) (node (lf 99517145063587) (lf 5704933443) (lf 3326221) (lf 128657088397396)) (node (lf 7449600047) (lf 69825364418591) (lf 3408225) (lf 7449600047))) (node (node (lf 139273) (lf 55531042021443) (lf 876621) (lf 1187975)) (node (lf 102815008776339) (lf 630859) (lf 16712016057) (lf 136349643374616)) (node (lf 3154436131) (lf 47834326425623) (lf 3522847) (lf 17047437438)) (node (lf 132503030849709) (lf 8265145767599913156766) (lf 3178861) (lf 132503030849709)))) (node (node (node (lf 303109) (lf 170428463464470) (lf 876643) (lf 3187075)) (node (lf 117110136283283) (lf 4899528771) (lf 132507192090831) (lf 16107044871)) (node (lf 10805829783) (lf 16040730831) (lf 141304358904033) (lf 15302295652)) (node (lf 8560081976655523119240) (lf 136903762026649) (lf 3227975) (lf 8560081976655523119240))) (node (node (lf 79791760533807327459983364) (lf 104466155389082) (lf 196819158614054) (lf 10200743941)) (node (lf 711652314142883974) (lf 1477224663142154308) (lf 132507192074417) (lf 14227767313)) (node (lf 1008894837821505680) (lf 132505178595533) (lf 3482023) (lf 117661166649416)) (node (lf 1053937981860438178) (lf 15101239501) (lf 3490133) (lf 1053937981860438178))) (node (node (lf 9961593105864873607174) (lf 401441) (lf 1117024664621220008) (lf 15301640197)) (node (lf 101715631349897) (lf 113813212455107) (lf 2040023) (lf 17046683665)) (node (lf 125906229436579) (lf 1744981) (lf 3260687) (lf 14631485526)) (node (lf 16040468655) (lf 123710025195735) (lf 3375461) (lf 16040468655))) (node (node (lf 1187977) (lf 97926681079912863791333380) (lf 1639371844128374860) (lf 1474695)) (node (lf 837756402579759250) (lf 14027432139) (lf 2089087) (lf 109962437656616)) (node (lf 92370185240710) (lf 1540278906820018198) (lf 3195179) (lf 136354475212896)) (node (lf 1080961229026328720) (lf 193520556818512) (lf 3244399) (lf 1080961229026328720))))) (node (node (node (node (lf 9518817198302440767492) (lf 12349513892) (lf 15101321433) (lf 3359091)) (node (lf 3422724115) (lf 125908377182403) (lf 7584210991) (lf 14228185172)) (node (lf 1319069) (lf 1679557) (lf 1720444884026638398) (lf 125355600674856)) (node (lf 1333088032240467976) (lf 999917878962077846) (lf 3506487) (lf 139653278580836))) (node (node (lf 1613957) (lf 136901614280873) (lf 55531981545509) (lf 3408255)) (node (lf 7822230220957683957892) (lf 5839118407) (lf 140203773485231) (lf 17046757502)) (node (lf 12819095703) (lf 16040714439) (lf 141303889133792) (lf 13423296584)) (node (lf 163830319898658) (lf 9150562459341049888920) (lf 3490121) (lf 163830319898658))) (node (node (lf 7379454313395251101828) (lf 8523341871) (lf 132506789388457) (lf 1474693)) (node (lf 18143619768329) (lf 128107132035269) (lf 1153054011731804368) (lf 1786001)) (node (lf 6644097059) (lf 132506252353741) (lf 3211529) (lf 131954818023496)) (node (lf 96768634470564) (lf 1826911) (lf 3490135) (lf 96768634470564))) (node (node (lf 1433735) (lf 13356277955) (lf 15973834922) (lf 16107217008)) (node (lf 7969822190145161576584) (lf 129206509461699) (lf 3080313) (lf 109961363914776)) (node (lf 6641602578041397330052) (lf 186922681532436) (lf 3227925) (lf 136353804124246)) (node (lf 16040583343) (lf 140202833862863) (lf 3359079) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 101167217803412) (lf 141302345490593) (lf 3375481)) (node (lf 84672462880915) (lf 125908377247941) (lf 7449960495) (lf 1785991)) (node (lf 4228128799) (lf 7449747535) (lf 17114718431) (lf 139649252048936)) (node (lf 101716168335497) (lf 136904298930391) (lf 3440961) (lf 136355548954736))) (node (node (lf 319495) (lf 136351858458792) (lf 15571132612) (lf 3539327)) (node (lf 5838675991) (lf 927851487757353094) (lf 1144046262788145326) (lf 11275477032)) (node (lf 2214846489) (lf 53331750412361) (lf 3219847) (lf 15033909344)) (node (lf 129204227498147) (lf 122610245001371) (lf 3178833) (lf 129204227498147))) (node (node (lf 1679505) (lf 140200551866543) (lf 136905372803273) (lf 14227767301)) (node (lf 1261025489527668744) (lf 7969930299079227113608) (lf 9445818464106941382832) (lf 15302008932)) (node (lf 1351717) (lf 8855446076609906966672) (lf 3244301) (lf 14631469140)) (node (lf 3154468903) (lf 69825498701903) (lf 3318163) (lf 3154468903))) (node (node (lf 1695919) (lf 1613893) (lf 7584178277) (lf 17046741118)) (node (lf 102814874558611) (lf 1053955576194228418) (lf 17249018089) (lf 125354526933016)) (node (lf 2751782947) (lf 14295802005) (lf 3490073) (lf 15705260138)) (node (lf 7583703087) (lf 122610245099679) (lf 3506535) (lf 7583703087)))) (node (node (node (lf 1089541) (lf 4228177943) (lf 15101206689) (lf 3473785)) (node (lf 1243039678052057092) (lf 8412670172896167501956) (lf 8523735087) (lf 15301927012)) (node (lf 6375858207) (lf 14027448523) (lf 1153061708313116862) (lf 14362771542)) (node (lf 128105521160357) (lf 136904298930389) (lf 3195205) (lf 128105521160357))) (node (node (lf 1368199) (lf 12752216218) (lf 7449894951) (lf 139269)) (node (lf 87421443301523) (lf 1646665) (lf 1657386792661942320) (lf 1523857)) (node (lf 10625756950164884619280) (lf 62128917192777) (lf 3350935) (lf 16644522104)) (node (lf 129205167055019) (lf 15101288605) (lf 3391829) (lf 129205167055019))) (node (node (lf 918828892453732484) (lf 139650796044446) (lf 1117024664621449416) (lf 1785861)) (node (lf 101715631349909) (lf 8560262142083443753096) (lf 679987) (lf 16107315312)) (node (lf 125905424130211) (lf 5704933395) (lf 3162383) (lf 131955623329876)) (node (lf 11879702699) (lf 12913153249393488019486) (lf 3440993) (lf 11879702699))) (node (node (lf 270353) (lf 46734412161093) (lf 925797) (lf 10201653272)) (node (lf 120407194820755) (lf 5436448837) (lf 16711884985) (lf 139648178307096)) (node (lf 319523) (lf 52232641372183) (lf 3211553) (lf 125359358771296)) (node (lf 132503030849705) (lf 9371954918370892693662) (lf 3309933) (lf 132503030849705)))) (node (node (node (lf 565253) (lf 170427658059798) (lf 811075) (lf 3219847)) (node (lf 99516339658901) (lf 5302198343) (lf 132507192090799) (lf 16107233392)) (node (lf 12819112095) (lf 13893198023) (lf 141303956250849) (lf 15704948842)) (node (lf 8560118005452542083208) (lf 136904298930377) (lf 3375433) (lf 8560118005452542083208))) (node (node (lf 79791760605864921497911300) (lf 1564735) (lf 196819963920422) (lf 10201636888)) (node (lf 963857191877664902) (lf 1477220814650114056) (lf 141303419314385) (lf 14228267092)) (node (lf 1008894837821472912) (lf 123709085573321) (lf 3514795) (lf 14631370824)) (node (lf 1053944579064422562) (lf 15101239453) (lf 3359063) (lf 1053944579064422562))) (node (node (lf 1302673) (lf 175926021586976) (lf 1925227) (lf 15301910628)) (node (lf 6789122479188201341064) (lf 129206509478091) (lf 2089175) (lf 17046839422)) (node (lf 99517413531813) (lf 186922681647172) (lf 3293455) (lf 123159664394326)) (node (lf 12819226795) (lf 123710025195727) (lf 3391845) (lf 12819226795))) (node (node (lf 1319057) (lf 97926681115943859833552900) (lf 1957999) (lf 1523719)) (node (lf 981871590655615122) (lf 13758980293) (lf 69826438225983) (lf 116559507521576)) (node (lf 95668787273862) (lf 1540282755446259734) (lf 3211569) (lf 139653010145376)) (node (lf 1080961229026295952) (lf 193520556818464) (lf 3285391) (lf 1080961229026295952))))))
set_option maxRecDepth 524288 in
private def p2466029 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22f6241861389ca184c30a88bb8c5220b245cc23f0a0522de09a8404916b0de421c88b38f761712458c08300fa19d403182d505ae0a0415a48af91021402456c0e10d551ec612286130c2a18a442587b10a0522ae23f85028f9f1124041807d0f9d22a631584b70c07181430148a784de0a3435d88a585420cdc15e48a388861342450c2790bc7178c1af489f8542204244ec4830542208c280489b842e10fa44bc4d50435223e10e87bd0435156e2ad805c8bb311fc44a86308b230a841be455d888e1aba2a5c5db0bb10136285804c8a1f004407d85908a130b3c35d404d809e012c284851d07820f14026849b0a1e08da026c2350da6018402681bd029611cc359855d0d9d142636b85090a8711c43694509846e1424363850f875a1192286c7bd06f9101e03f807d04520e7444743f589b61b6a07fc3f50dae101c031805f009e012c35b84710da61434287846505da004407f8513046d14361d4850f08c90fd6203854b00c6017c2a1840b0a1a0fd41d588888a87152c36184070106020426d86db099a11fc24d88950da6226c272860f0a86179c21c82a1112d226e041808109a12266369849b0999225e23986bb088a1b3a44ac49b083a1b4a443c3b30d8d101e2a5840700c6017c1fb83b307f1152e2a586df078e1374443489389061402448c4d50875223e05080e890d70a64435488d813a0832445c22f014208c2444c2370d6d221e43e86da8a77221429d84e490cf219c2e94885866e0ff229cc5390c11220e31485858c2a1612440c62910ff18542f54843908613aa3d8c47f08ca1b4a203c407009e012c1e283dd0785101e031805f0f62101c1fb487d89d221ee30788678a86188c41247b1809e012c1e283e10785181e150833706f216fc2a185d307f915662a1860709b114fe1a982a104f20de42ac835e880f101c35f86c30a7e1b6c3d88353078e21ec35584e910ce183a43dc07f00fa0384048882f89d220bc4314871826a13a41ff853b8a76184a29fc6bf00fa1ec403f853f01ce1aac3618353078e21942df85430b6a21c4431453f8d861afc1e386b306a608a411386ab0d5e02bc1bd85c70a7e161c26d86df02e6214243cc0af026a0dec2df85430ba60ffa43bc13507fd1ec635f83c70d6601fc03e805f0cea1ec443b86db017e08a4074487781521b0c43ac3530f4a0dea3d8c0a90d8602441a987b090e72064307487181220824359486f885e1b3a436c35306bd21ae23f843890d311fc28048678a8616fc432c0af06f51efe3df87c090c70d4c1b0479986a613643cc84ea8b230bbc1d845418a821642430c48b0871217e1e5850090bb05cc21d485b891610ea42cc1730879215e338863900e6024c3d54855848a214e10d87c50b09214612282208a5b187c296454d8a9a0172427c0af06f92136057821e9097122c41648498266090c12f484788761e8e3d185e68a970fb4363452b8a960122294c52b0a5121161508378908718642de83608b5318742d4484184d20bfc14a483f868e134241ec307052120ee183829490730e8420c483783ba131a41ac5e306c520ce30285a490631984239865c905f1fac308482d848a140a415c28d06e120a62a185bf06f1209e1e58825848a1412411c7c706f1208630a85c2903318942df4533815e14ca403c41d0c630a8421c45cd82c6111c218456f861a201a2aec43306de0832299c8190cd202ac32984df0cda091400d801909d218c430786190aba150c29f85330c4615bc2e685030a0a033c24a813507ad172e30e85ca8ac3007c00d83668a6f017429b8560903f157429985cd07ad20660578818903b03ec1d8481b8faa197240cc4dd0ca5205e24a85008af318542bc45bb8b761f023eac01f003a1f5240ac28d085d204e2418811883610e2407c41b0879203620d84830875202e1e5850490131f842e9453b8a76175a403c30f0a0120161e388038fa214022efc6210bbd20062ed856e8f8b1f14281458d891611022c1c5830c4a16323ffc53b0c251ff62c7853b0c26139a3fdc12b04b11fe628283150a051fde1e587e389d21f8c28247f586f20c4c280457b803e006c2bd47f389420d0c26647f182c6113421847ed8f7610ea2bdc35306c514f629e857a8f970fac17483b08a7314e42f446378f96061a318c6370c6213a430785430c46141428183150fd91fbe3d185828fdb125c02e45e38b6e14e430884e88b7b14fc2de45bb86c6178c30285ba8fd718842db47e989061f9e27687e58a061f8e30787e18c4a188a3ecc41b0fb11f7e27687dd88721f6e3e1860e8fb3007c00e842b88561efe3df84ea8faf0a7c21c47d5883610aa3e9c5a50c0a185a3e8c7a30c451f2e3e5857a8f9f0a3416b47cd8a7e169a3e5c53d0c2e13b23e4c2a706f20c5421c47c78b861f1630a86288b3b18342ce47c38c4a179a3e0c27908551efe2ef86210c211ef605980b10f711eee30285ec8f7305dc0bc879d8f3a001a3dbc09106c11ed60a784328f6702bc10e47b186f60d842acc5bf0a8616d22a6c5590a5f0124297854c8f5f120421d45298a52001a3d6c2eb08d51eae00380490a5218742a547a989d6086c30787a78c4a160a3cfc79f0aad1e962df87a38a861e8630784e48f3f18742d742ab85560b94136479d80ba14b430f85588f37156402e47998c0e1894307479784d211923cac0a106e1) (ReplayFast.packedGroup 6 0xb52198c33506621532333c0af06fd198e01d818a8cbf07840f2814c8cb706e42334659883a216a32ac78d08e61e1a328c63f0f12193623987828c970ca4257864380d60fda022c07d008918fe23884770f0118ee08483708c6b0704233437586ea087a319c4330c2b052c30a46218752119230fc09d04111876175826c8c2b070c0b340158cce0052306c6550c41182e328861e8bff196c30e45db8cd618522e7c66f0c19171e331860a8b7f19342ff45ab8c8e176a2c9c63f0b9d162e32f85c68afb190c2df40718c9616aa023c6590b2500ce31d858a8043008401940298c6a00a200bc0170af90116010804680870084021403f80420112015c075005500f603a803e805700ac01e403f805600fa006c00d00e1002e00580708013002403840158d3e0052310c68b0029187e34380148c3b1a4c00a46158d460052306c6a70029182e34d80148bff1a0c00a45db8cfa00522e7c6770029171e34b80148b7f19ec00a45ab8d0200522c9c68f0029162e339801480cf019c00a406580ca005201cc039002900de01b8014806700cc00a4029805200522bec633002901a60348014806b00d400a40498b160122003c58b000d01762e7805c8a6b17fc29a45318c1a14c22b6c60d0ad9159e30685668a9318342a445758c3e16aa2b8c61f0af9159630f85648ad718742b544d98c2a13622afc6210b7d04662c981188aab164c2b845518bb6171a26cc60b09b104662ba811880bb157c02e40498aaa01222a7c54f009114d62a88048800f14d400345318a62001a3dec02d0f791ee601787b88b87106c2e148ad8902201a2c6c41d0b1920f611588ac8fb708ac3ed40b5805a02d20f9c07903e504de03b8136812f006c04b42a980620aa213ec01f04f900f600c803c867701ec19d433980f60ce201fc019007d025600d8094804f009c41e483b804e20ea15ac03905690ac601c82b0856700e415942af80720aba023c033008d0d4604183508697020c1a5434f81060d3a1a6c0830699029601180a4814f008c05341fb810207ea0ffc08103fd04ee03f813a827f01fc09f40438066010a022c033008902f601a80bc817f00d405f417f806e05fa060c03501810a46013829083fb02040fe413d80fe04f20bec03702f9060601b8180852b009c14a4293804e0a4a14bc027052d05a6012816882cf00940b348a38046228a286c2ff0a192106013884091bb0ba423548db847e1f9a46cc2e908c9235e264831d09a12356174832a91a7092c28148d1808203a22f9c6210be5233e0d481e8824b049411b45578aae0172304c2a10c1109fe16082c304c609fa466c1d503a6086a465c24d07a2141240fc81f00b9154e02485cf0aa514b629680069193120c42f45978c3e165a456c455114f0e9427d48a38116040405348938082037a3edc041074a039a3e7c1c304691f161e588028f3f05dc210843a8ceb1e7c02e4625837208d2311c283085d182621c84d306f917ae145842e8b3718742cd42578c2a17ac21d425584ae01ac12a4605854217ee272887306fd17b612683d50a09179e26a88bf0a05174e21f87c50bd506560cb819505ad170e27387db087916fe30484d88b4f0ae41fe45a582ae10c22d1c68f00e1168635180708a730a8426c85390871155e30e85568a1b09a417745098c3a17ea063c8930dad012e363804b07661b2c3d880c7073a1aac26d88c8818f16d406386d70d8e1ec402583b30d96142422183730b421aec1508083010201fc03e83cb099611fc42f86290c4610bc30a862506de170c2e9837f07fe02a409a88ac8a130dcc367841b0b421aec15085090a1a10e22d0c44f116114362f586150c52217c2da450988fe020c04084cb08fe020c04084ef0999085e041807d05320a8428440c78f62012c36383b30d96031c2df82170ce201cc31c84770d9e1f3c45386bb0b4e168c2d282a10bb6185430285ef0bae171421c843f110a134c20f83c90a19085e10b84770d9e112422586bb0d5e0a842d085b782e610fa2d0c5e70c4a174c44283cb0b69167e300841383e212da063c6c700960ecc36587b1073a0e6435586bb066e0a8406384d30b7e10e42f386250ba622da10bc47710dd031e02583990d761ec415086c707661b2c19b839d0d560da406382a10b7e085c21c40c78bce17b431286050ba6167c2e280c6842f106c36784f3085d031e160837d018e1012025c7b101fe020c03f804b009e1afc1e28353042e10641d1839f0d561aec15084130dae16842df8439083e10842db86210b82213a2dbc5b706be0d8413b88568b7f120c2dac4db0dbd16861a985ed0c0a1714427441386a60a8420986cf0106020445144138106020420d827906be16d42db86250c42179c2d08439057e11dc23f803b0dae1abc22884ce842f1ec41b9808300fa19d403184130a36147c36b82170d7616fc23b86ce8b7f112416b82d505060ad210bc6df0dae120c3d88353054211dc36782170c4a16d41af826f09de10ba10bc5bf0bce188c1be843f042e140a2dcc6150b71232636f8867879604d443383fe8bc318542f048bf917e18aa3d8c6c30f62137436d48c78c2a168a3d8c7b10d85231626688c388fe20b2460c41d09162172444c7ef04411ec626f86df0d8e018402f825909d21ec41d688888b13164c2c447dd89ca106c3ee48bf8f7610e23e9c7d30579)) (q (ReplayFast.packedGroup 6 0x204266809301fe0e8435d87b105420e8c36d847f112a1f7a049c6b30096024c30887b106a61fac355835f0c1e2064057837d04c60d8407f837306ba01cc31c83a7056e0bec02488570b320804212827c8ae7135415289948913122446940eb862a23d2062c8190fc21fd2056c15d0419024e3d883530d5601cc31c80c50dae147c28e86db0dbe13ac42186110c1e186c04987eb0fc20d7c17d85350a5e15cc07580ad0ce201cc4bb879b0233091c24b8502815b02b41ea810f04920462062c0c50d671394331c04b0db503163d883530d5601cc31c86110c2e183c3f5853d10320d841af826f05f61acc23b80490d9e1664219814f02c61abc0f88663031609f4062826306f91b1e31485b90d8d26ae07d823a9243248419c49a98b620ce247bc7bb0c56217a458c1810339226643f885c8da7020c0408473113105b6100816d12951b1e1af83d384de10ba108c0e701d2022406040c7810601f41e984e50c2e183c3dd87e1103208442ae86bb0da61afc1a9837905320b5422280c68abb20643f08671010602040398639054221141bf891d09a60d6c1ac847f09061254282843d0dae044c351855d0995084636782110d8e1b2a369c3731162111414686d7042e120c48e43d389ca183c3e187e107961b2c02f806100c6168c1d986bf06a60f4c1ea867100e618e42f1826f042e0bec297879b092e10fc0e885028d8f19c4039863909ca183c30c87e10a96217c4bb880b08f6125c47b854c8423139423b86110fd60dcc041807d00e618e403186c7076611cc35f86d306a60d7c108826f04f211fc35d826b059d269e16a81a705ad09ae15a826b08c926961428465064e09b21bac4d706e9268e39c88c10e6526860848027002202924cfc1b908d526760db899b894e119a4ccc1b7046a079c233491d8f86206448e4997844e08a4021432f86660ff4197854c932b25a410085308bf301242fc847c93271aac005800d0012164a496c2c9004d242e131890a8047008c4964037804600da033c02300cd01960118064806b008c01a4069804601a201cc0230071015e01180569323040c11c498f8f4622b24c6c39b01c1262e17f82ec9313070c0dd49878fa2212a4c2c209041a089c0b4498387960ff2108c6110c2e183c3f587bb0fc2140c1af82fb0aa617dc23e842509aa084421d497f883625ec4bf854c93030df4188837a92ff05c446f843a92fb0444064497b82a21eaa4bcc0af019125de1e9881692eb122c2814973865a25c60f584ca92df09242a6496d86a60df24b5c32908c9043e08781110a0905160a282db08c125a610183570abd0cee185833a8c8f10141868338804b0d4c2aa40238c8e008c012820c92cf18a4057858504412596057822092c709d41af49618c52209a1c5c38b06e1257e188843892bb079c12c495b836e093c11e411d823a03024acc2750a6112462488556849b093410e8957822a1412439c4e910e60df2132c26505b525562c4821e91ef0f3447b495381660dea423c173108d096e30c854b0c2e180c25b825b0809254612588cd0a05253e0db8466929b20943fc881e9297091410d44258fd6157c212835e855f01b4157460786a6181a404c8091109252623b8014928f05cc20f821f016214c24a2c2291287028410445c586fa22cc21e455582e602bc150803b109e17142e4853d0aaa16240c480cd04b608824a0c44f05ad24fe15282a70f39073e1a482d4834f099c15a4145839e05140d3493d82c610c249dc21d1262090c2ab49398d96002c00485fe926b00c449a493789ba1b6249ac52f126502f609080bc92670c4408b879a926308740e8821e85370d6414d837c925f113402082d28f5f10743d7492d8016003401a48f980f601d447c468f89ce0d4c347492b858a099c149492990fe208448f492781220d8a484c07b121103fe07f807f01061062492c031005a0df22a2c5450055248e20e855e924301242d9468b8d16141248fc2a1123b10e426983789237175c199852a915322a42814919826a097a48bc42102de10ea48ac26905fe0a4a489c3fd02221012488c29b1215243e04280b4921b10c42198449052122fe24a829f117e205a485c35906f1242603c84b6866301ec198490786a60de2482c337096d240e30a846a8f5305cc3d442fd85fa0d2a480c6b30012003400585aa8397072c0c448ff801615f247ec00b0bb514ce042835b06f5032e00d80190a66032a47dc2e3069523e616186b891ef043c1ff47f587a61fd247ac31306f1208e1e98823102d15be1e7856e91e7120c39048f18aae1e6c473835f04f614aa477c8e70bc523b6042821c91d70f2c41448e989161de2473c35506ae14b2472c5570ab614c4139852a91c70d4c3b448e184f20d7c26987c091bf07340e9818484e70d54139835e8cef08744668677016915be2b783fc90b706bc233482986a60dea01bc00d001200da17ac2f508c11fb6241877a88270cdc20946a786aa0d5c29446a382e205bc3ce4131826216562ab85948d3f122c401469b8c521ffc34bc4e50ee50cce19983fc8d271e2419b87448d1f20a4307468b8a8218ba343c41d054222d2341c2a10e7d1a06143826c8cfb159c2a7467b80f601dc20145a38d8e168a003c27d000e166233bc56d0ab519ce2af86268cdf09ec1af466b8c2e05cc3f64335835611a2192c31b064a) (q (ReplayFast.packedGroup 6 0x3400484e90c221fac08180290066005c11b823f12f60cec26f860d008e0eec305886d09d218443f5886306a6183c40c87a705f6153c2958567028e000c1318983909e02524bdc051020608ec0de8053046e08fc30787e1001a140c23f846505da13f4079897784b208da4aac7b9043524fe4a4858a9267015c090c2e308c90236090808d01811e8e3d180929233111440a48ff82e2123c21d433b80160cea47ec4cd098e075c0e0844703f520e61a48838871702841c548f585d611923fec1db09990cee004800d0b9d0b0e00680090016183215fc7fd118907f615f833b058506860d0819f038a07f231bc03b0c6d124e0b284328923124c248468789161a1a46fc35310e5130626081c691a7161426c841f111d232624588af0cb123160f88918836b06d4005488b840e222c1064895893a127c004404b8096265a005c04b001500260258008801b012c00640438096010a01fc04b007d015e025805690df012c1dd83b900ad2186025800d11f9168602583f107e61682423c2450f2120363e187a710b2135410f434d88320c141a6440392420ff213fc04b001a23fa092c12b024904c613f813108050ef602583bd077e015a3e9c25b0a9d1f16235846503c206ea3d8c04b0016002400680708dbf144423246db8212082236bc7bb0c562322173c01305ce06f2369c04b05c60edc02b44a9824212a2367c4710e3d1b2e079823a8d8706c423346bf89161c7a1fac45307e91aee0598872828f096c10d821d0abe02140a385288d6f114c26846af824e023a355c3cb0a7e0d4c314862d0b7220842a5886d06f2260c13d82a7124109c613886a38096066402142fd862e0bf2338c0b700c9198e23b87208c7313240e081fa8bfb122c03e45d9824e094a2a1c051078912ae39a84770e6112a604680fc8047012c0048022880f21041d88103060e0f1209fc13d027e041402080e487eb01040d043d383ca00de0258036874f012c080805685bb12a403784aa84b713544ca401d803a25ea0f7c031127d061601786a2817b0b744d24083883a2182040c031126501ce0a5898880c7023405e4037801600da030c41d108d012e33187d10095017e0b9894a80971ec436986db00e61b3c02586bb09d2184430b87eb0a7a017c22684450d5e1b5c0f88173030a053c219826f051a21b435f405f80961aec03986cf085e017c14686be80bf01cc367804f87a621b2026c15d040d012e331804d0d86137c02584e50c1e1f84271804f0106020436f852311890136271804b0d96013c0418081009a1b7c29184cd08fe1f12026c04f0106020427286170f761adc02685d90999013e36b83f50dbe120c1fa86df009e1b5c02586cb066e096c36d81ef00961b2c030805f00c61404316854b080604d43558407120107be0f786de84b71b5c1fa86df00961b2c19b84e504b61f9a027c6d70a86018403183a707ea013c15b8291095e1e5a1fac3f50dae012c3658337074e09bc26f86c305421f4c27245b5826615322cfc3ff021e0cba2aec4750a9913b630a8234874f0e9c039886e874f01cc367880d0d860e9c36d844308961b5c35785b50542012c36583370796120c48e859e874f01cc367843309da01cc36784e3056e11740b183a689db203436182a100e61b3c25984470d5e1574219814f09da05cc33886390c2e183c29e87bb0f4e206421e843f09a6135420e842101d6237c24c89470bf9157602586cb00e61b3c1e584ed0c2e183c3dd855c910f0dfc3e3880a90af13544a54813807605cc31b480d86e61ec23fac6c710bd1b4e02586cb09b6137436f88270d851ace1e788168c270284112820a83df012c36583cb03dd17c64aa85f089ef052c0b443a780c2017c031890080e71adc03986df08ee1b5c02680730da61b7a1d0c4970a06074404942719282069c16a421785f21012049c41b087501f6122807c80e701cc23b86d680e7012c03986af048a13f404180810126132c26684ef0a4507be26e86c2812711fc03ec5030c52106c44c4073810602040f786d700fa11fc03986db08a2132a039c04b0d9601f4273860f0fc219c40398639092a125c23d88cb0a9901f603e86130db501f6122850303de1b5c314845100961b2c26e86c30796106c26e86c310fe2084041808100fa247c21c843b0d760a640b5809283df091402586cb0106020403e84830c261b6c26e86c30796141c314882110fe247c409880d0d760a640b5845501270b5427b81a080ff20844b0404b8096221c35f404b8126012c1c883a10d861aec1a986b30c221fac06386b30126012c1c886c306a601fc36f81ef042e19c4039860f0fc2031408c8556842f01cc31c852a818f09dc1af404b80fe1b7c02586db018e1ec20f7c07f0dbe092402586db0fc601fc36f83d50f6104de09b825e81bf07bc2a6407f8f62037c1a9807e81bf037c28d86db01ff0d4c2f1407f81be146c36d809304de03fc3d884e50c1e206430887eb00fe01f410b886306fa024405480e081ff037c28d86db012601cc31c83910742139436186bb0c22185c30782a104ee09c43f587bb10320de41be8361022a021407f87c90f7210f207fc67100e618e421087aa81bf024c03f807d01fe1ec41d183a106a61b6c35d83a70bc6139413782790c22183c36787eb10320d8404882a106fa02a406f842f0866065c22e43a78106) (ReplayFast.packedGroup 6 0x35c1348147057e21bc1c182bf04de051c06b826904ce0ecc4378281143a27e451fc523148209624fcc24f055e0034261831b0762116c4df8233038e053c0af87230fc710ac38e4383836211aa15fc307052e051c06b826904ce27dc1578453059209bc15f840707620edc11980570f5a0e0a260c4c1038e1ff425e8513865600321c1c23313a6138432a89bf047e144c4f881db038e053c21542bf828e035c134826713ee0abc09587e313da1e5c24e800c855f093c128800d07e2128419540d7828e0c1c11f892d01ae0ecc1b7886f057e28fc5238a51051a28644fc82af03c7051c183806f03c6019c07d808f0706143a4fcc9bb13f2283a528c0d7057e0c1c51f8a47028e21bc527ca190ca129363c38a4b88ee1e42523c44708a60a4a51fca3f01ae291c146845c943b04ac50e4a4980de01ac0f183f70a1e019a523ca3f08b12916273860f0fc2290e35f8502947f035c51f828d07660afc496852314821384157c513055e0962520c06f140a1ff251fc30705260b1c49582bf01ae0ecc49685230ffa1384289c259024e04ac1c342bf81ae0dbc1d98147060e093c12882bf085a0a341068513088e0d4426f82b1147e25ea456c8ad09c928e6238878e915b185c3dd88ac8a27035c15f828d08ba035c15f83b306de10b4106886f028e093c0bf842d1472144c50284c3062e14540e34a398a16144447e814d146b08ec165c0fb0b550afe06b83b3028e0eec128813d049e21bc1b7830712560a4c16582c709be0afc0e18a351472194451fc8d5120128e60e1815f147128d62298a351473082411d8231011a263215fc20d057d23561f884a511a928d611781b1093611a41748900857f094412782bf0ca206c423384a512010afe11781b10936119a117c9d50e39035e4968147060e20ec013842d058a0b1c2268445045e0afc1db805701ae28664f681b108ce11ac17484ae81af1b3c1038a39041a148406b8230857f28fc36789ed14360afc174846b0a2b08cc1d842bf93da13841c38127004508be41d8027088a113416382cb085a24b40a3830704de137c520822f076e286402b422f8a2a28d41178251049e08fc1e280f3020e0ec410882e913e6002443082c30c160d4c15f4a4194820f843678207041a08c428580d781ae1062520c251060e08fc1378a3f045e0f145208107042129064dd82bf09ae278c23887a90e1128fe1838a3494370ea42328329095d24b61b4892c828f051c12a45d990be1caa0a3c1470a2a136c2ec45158752145423245d9828e286c2ec8a2f89be09bc4fec72913fa28ba50dc01105d6286a51ec3df081610243fe800c901328f43c987490f1e1df44048504947b139430787e10a0a1d2c3bf853b0f2128ee1db805693fb18443f5886d0e55051e4fe81469473138451bc3dd146b094c1e24a218eaa25d43ad46cf8d9e1c82129c1090419051e510886f028e10b412948ad915a1c82510c147085a2882519c72913ba178a15fc5e30eae1d4437f82bf0dd128861838a21076e015c129ca1d04a628c60ef81db038d288618383c50212287e1068710942f0ca40064147828e287c1d48a170256094a50fca1f04a923760d788dd0015287e0a38a1f14420a042ecc36f10de144442d86df13da0eb412985d9011e0192517c4e70e6d287e1838a1e8ffb079c3fe4a1f922a287c1494147828e0952516c38709520ec20a3c513028d28ae006800b0012171c239858a828f051c00882691435051e50e83070526051c1294a1d80da048c28683b0828f2874163886f03ce077c0ed850b09b6133422c81471453057c0e34a278ea603fc3c24a2589ca1d644368766943b0c1c14b883b1082287451087e31447113c32847e3878e08fc3f14a21908220ec50fc0111437286c1d84a1d8022286c28983b09437040c09180fc943306c4288846693f727ec3c24a1783ce119250ac5cf078e14143e885da8d0f0d4c34349a393461bea17fc2ff04d20a42509c77b0ef227fc38248b58f1a1d2c3c8876905420d4c20e8481116918f64ba82a11102020a065c0cb0c79284639984710e69283e3c684710f2128364ee872b0e4e1bec2aa86e48ce7107433989749417148c2668456941311cc3c54a07844a0822502c2c706060d2a501c009002928060fd84cc93ff05cc3d749fd8a2609524fdc4770f1d27e63e889ee93ef0b1c181829683c710b40f189f5836605324f9c24f04a2002a4f8c7070f0225d444088c093df14142818483138927b60f381df08cd27ae273879293d31c5c38d87250e421b5c456c7170e3e22b438949e780de01b412949e5883a10ea4f1c75706a61d924f0c41d0ea90186240806093bf05cc38249dd8e560d4c39449db90fe27544ecc7810ec21d0c15080828fc719543f189d293af140c4e689d588e61c7a4e9c78b13a311cc3c249cf89161e2a4e6c48b0f01272e3c985e30eb527260fd89c78a461332464c173119126be4d78760938b1e443b283cb0ef5270e150876293830a843a349bf883610743c049bd82fe05324dcc9b90ed126ee4db878e937321b43ad49b788e21e2a4dac14d089a05fa4d9c76707961df24d8c06f00da09624d7c3cb0eed26b6103820d044a02924d2c7530eaa11bc3ab49978ec21d942378762932b1d944c4c4710ec525ee38b87230e421c7c4c78712828f1c8438f846f0e39000e004800d00e2)))) (q (q (ReplayFast.packedGroup 6 0xc1c204840b0c86192c14a829708aa286c15e464b881621bc5458281081208e4325891f137e29d423986d6923f0ea43cb846903620222205c40904720ea415f8a6b14461942204c239028e0ea41e3830708961124204864b08ca102c15e829088170eac06b8287151110260a3844904720ea418380d707660edc1ef83e305220e9c0068a83142108e60a384db09ba051c2218307089e0a5c1d984510756035c11c8237138108e60a38443060e113c14b83b310de07fc1e387970f5a11fc0d887390bb218a4410887f0e56247c3934147951e28941e3826f028e08e41f68a0f14ae26ea11cc9bb14fa139430887eb08e229720a3c409028e0fac5028a2507da2a2c54283ab078e035c11c8a5f0e7108e61f6823903ae07844e34147860e2a3c20483c5021228941d580d704de102c1198237028d102e137842d081522d607082308817083439184e50c221fac5294409951e289413783dd081229442048a2507ba2a3c545828313760f841e38a5711691026512840914aa078a204c307076e015c5458a6b03ea102c20484cd088e0a0c23f8a2507c20f741e38a7714912a3e5128a5515160a1c0f14a558756035c11b4a2595160ea413787970d26288c23f8a85001a2a3c1f983c714aa140431485b90ffe2892547ca8b0752288c349800d07e61eb443781b1150a0a043cb847f078e24a639c8825100618a43a489290ecd2a361d58236847b06b411e4a8b81ae0eac544c23701112a1e0528208950b0fac1f7800c94d70f7c1f1800c857b283c53586290ca209bc14182bc95070a1402b8a81835208d24e0c9c10e710b164ed82c494ff1da4471884494bf297c39b4a5b94b6140253ec75701fe1d9253dc7450f4a1d543b18a7986a621120c6c1a9031a071a53bc8030a021e2c3a487670c52107443f86308daf1d843c1878713b21b5c3bb4a758f1a1d143b187790f121304539c6d70c6129c642e870694df123c2a6486993fe24cc434833a94db122c3844a6b8982140232fca050cbd29a60d6823494cf130441641e98e1e1d2c3b485550ded06360c681e893e306e411e40618112035c030836f10de1f3e3e7820c907709144f840618112035c41d80270892111411b80fb00c1197e00589f50cbe07642664a658962272251bc3a10a9928be38085fd0ec5284e37f85fd0ea927d64fa800a93ff126c49949a3933e01a41d3c465144612ba030c42d089a0a2c1068235046e0e9c0d881ad0bb615f42e380610029022604489a3060e07fa321c06f0c8527064638a5b0bb1268e16384aa925b13d410448c78c5221fc4d142c58c52209215ec8c710fe284c15e80830cb20b144e08764858b21fc162817305421c0245ac8b50eb50b1e044842d058e0dbc38884f50415148642e86f8858f02242248026858b1d144ff86fc8253083410382290149035600a84710b8d0226094842d0112111406a40898e6e28bc094842d01120356013836f143d0226216826f051a113451982c7058a24b418385210e2228dc06a8387021202241e280a501a2106206ac2c7058a24b41838a37070e094c10583c50462035420c4a2f825228bc1b7842d143d298e03287b0830b061421e4a6189ce185c3dd89a294931e4c3c6870f0e961da420e82a11491297e34f8732949329242754a5d8ec621b43aa4a5b89161cca52cc0910419295e260880294ab238c4e549b393661e4a471c8e30eb5270e291896b91fa119a2ecc5d90e5d1a4e174896a857b1d1434989c30579294e38b886d0e29292630b8a478f762162520c2a110b106ee02880f100ce06ea51fc67b0d9128f605881ee901320243a94a2388ca07842354a1d8012002c49f4129825212aa4fcc15f041925ee25381ab08cd22560af8206901311dc3ab4293836a119a094c80903c60c1c41d836f10de0afc1498a47058e2254035897b02520eb4231871113f2019450bc08f041202dc11849f982b226f2094c9f900ca03dc1d88129011d27e60d7846a92f7148c4bd48958a4625ec24f8895093a002c038497b8c6a133246ec3ef09c123561c384e09013078c24d883b10de0dbc233861f8386287a08ec375087903a6074861f023a039218dc4730f190afe1d9883a84671e143a980ff0ec1078e398814788e61cca06bc307028e035c0f1812b143a0afc216844309b608cc18d44c18906122c3c4431b80ae042410686ce857f051c0f1812b0ca2051c06b81e3057e0ecc0958a1d09b609642778a40857f051c0f1812b01ae0c1c5118296855f0f7c19541e381ae051c18381ff03c60abc216890d10de136c50c42af83c60c1c06b81ff028e24ac14a829310de0b1c50c824f04a2235446e8009127d078e06b8a1d09b609640a380d7060e0abc216890d09b60dbc1d981e314910abe18380d70ca207fe221844f0525035e06b82bf050e0a0c2168147025628741348307055e0c6c1db805703fe0edc02b8233946209620ffc3b70022093c4fc83b10466071c0ff84df135a25ea18dc23f078a03cc1d883c713f22022157c2bf085a051c06b812b143a099c1348307055e0edc02b8a3d076208cc0e384c309810abe15f8307028e035c1348267025628741438a3f049e0abc006831b06860ec408183c4857f051c06b82bf025709a423589ed0f2e08cc1d8812b142d29464d28997144e03fc3c5846f0f1d0afe15f865093f3093c1f8800c857f) (q (ReplayFast.packedGroup 6 0x28fc34c86610e8a167c3bc4063888a111c00c80630112292438787930e9605cc392838b01ae1bda073c11309a60d6c0c2408980c60064073808882fb003c07d809d028e046e0b2820c81cf124c43740d78f6a18da044c723088e006404440d180aa150a044c4330c2a08d411f8a4480c71114223806314920344031844501121d643a4878b0ece26cc3434089888e1114044806381a211142238019008a018c21980d702ba051c073811a81b7036c3c94147846e08ec0ef81bc81cf03ec08183ad01f2015c09e830501ce0e04136806700d22992073c42b04da0e14070820501cd046e11882090212015c05283011039036e387874b10261bda044c24501121d143b18709054213ac3d4861709aa291a06bc4330c2a08d411f8723148a1c92068c019088e0ed41db805700c710cc0ad81650c2a08ec11a80fb075a048c03140898522139a031c25900ce09b414c81fd0e4a020c38f4061801a03e41d8401980c2136c0318089060e00640308239052a00444208147080e0ec41db82c480c70224183801900c208e44208147080e0edc02b83830ca101860448019060e0a540088297059227dc420814704de101c1d883b700c2137c03180fd0236106428e8a3313f5018e06b83070112006414a8147080e24ac03084df076e015c42083b104de03e41c18a510816147400684a30a2d018618380890032051c20383b710820a5c164892b04de018451689fc80c30c1c0448019028e101c1db805710820e0c3288089060e006414b845300c221040a38407076e015c1c1826f0caa274c41d8a1301fe28ba030c307011200644208295028e101c1db805707060a5c164892b01ae0e1c32883b100c6004c229865502fa20ec0bf84b9107203443e789d48033018426d8307028e022400c82c704d2018411c80110762040c07e806d01b50b6e27984ef06990a4624587e481b70e9c508406180320b1c134814701120a0c133842d076209bc4fe830702060f1425483870722268450f401981b6136c00c8089060e035c148828300c21b3c16d82b107890b6e1db845500ad0a4600c842d0112051c18382ff0522117400883b10206015c1c189ad0d9d0abe157876281b700642168089028e0c1c06d8449121a0bfc00883b10206015c1c181290d9d07a647181e881b70c1c06b80db00ae0ac6079823681b7035c00c80db0506115403086ce81b7051c044830700a20bfc14880190706004413380db0d9d07fe3ff89ea803302240a3830701ae110c223844500320bfc148801304ce08dc205817d020603e40068057094607d446740198112051c183844505fe0a4400882670762040c00c80db885a083410380a501b6034c46a401981120c1c22282ff028e0a441d88103078a0fec02b838301f2099c0098447096610b406b826f03fe0dcc0be817f08fe12f40e381fd04c206940d48019061200320fec7bb0c2e139c391401980321e4c38688c10f15006627386110c2e17cc419871f083a0bd421c846105b616b42d4859d055216bc47c81fd003214aa0c6c1730dfd05fe1d880f902fe0634467800c83ff022422282ff060e051c14883b10206015c1c1842d04de07fc23f8717056217a43dd87eb0c2e139c436875885630abc403874901fe1cea157c78b01fe1d520ffc089060e051c1d88103078a015c07c826702fe063400681a9038d06361a182ae82ff130c0fa8512811305fc26d814703fe06341dd82b10112004413483b1058b03f403683a70ca10ac60ff818d01ae17620ffc17f076606344378147060e035c224828706a2022422a823701f60eb407c84dd15020b74158832b0676002c49c82c3098200542df85c7083a29ca0c6c17f088613742278451076621bc1b780d7031a27043e78655107628bc16283cb037f11cc3bc418d82fe110c2278915060e07fc437836f0f5a0e0c30f417f81ae102422b817f081221bc1b783bb028e190c008801304d20a041d8845b031a03f403584bf037e27e44df845b03f209bc39181c7029e1f8a25fc49b0f2d063606b814702fe0c1c204892b0c8609a4205886f0502116c0fc83b101f20034251818c8817128428b84bf0655102643780d7050e022420585ff0811102e143828d0766035c0bf836909be0224437836f0776111c11b8045011a03ec07c813d01c229a42054593883a10f2205c57d0c1a16fc2ed859302e6139c15080af101a183a0bfc0d702fe102c22bc457050202242ecc5ff0ca1102e0bf886f01ae0a1c0448455081329a411b80fb01a905fe437836f07760da40a38307081205fc495840b04d20a04516838308b627e432a89d309ca183c3f0824513ad102e204814706d221bc06b8089046e03ec534842a82ff10241d9886f06d2051c06b842d088e0a1c044840b076203ec07c842b035a05340bf852300de197a215c039006a0e1a204c409076621bc1b7826f0c860a042ec89bf0caa274c27286170c1e1eec3f089d908e610ac3bc8763029e217c10686be8bb309a43cb838308fe24a44d984e90c1e1f842ec87388c8721bc06b808900c208dc07d8a690b5517fe437845583621152204c0d7050e0224204823488ab11ac205c3ad046d102614383b310de06b40d8823701f6176c30685c70bfe173c1e5869e8473110c2278296828f08e426e8146857b1d143bc86070ea908e611c84db028d08e611c8147078e) (ReplayFast.packedGroup 6 0x174031831908b50cce19c8404863318642a5833d0c22177c23d86170f76024c20d84090faa0c6417a8750863318442ef86170f76024c20d84090faa183c3d387e10fd60adc18c86170f76024c20d84090c22177c3ea87eb07960f3c1e88333070a156a19ec07b00ee1014364431986560c6217ac3cf07a215320b8c4e500c6116c02e86170a7a062417a409382e2125c04942f585ea0cf20c4c07900ea05cc0c442f58c1e1f8430b87bb07420fec19587f90c22177c20d86170f7610243ea82f50c1d0d360d88056867b184423d860f0fc2185c3dd83a10bbe1f5420d834d0c1e1f843fc86bd0c2e1eec2048351067a1d321a8c3c706a10d3620d86170f760d32204c031005e10f217ac7a70fd60bd2195c41b0c22177c23d860f0fc2185c3dd83a10faa13fc08b8093087200bc1888223867a207a02ec063030e116c38384e50c1e1f843a986950d9a197430886170c1e1fac3dd87a700ba134c08c82230eee0f3c1e8835f0f360bec29742238232088c19583150811088e26a8117022a140c21b822286570fec34a86cd0856207a02ec6170f761d4c34a86cd0cba117c15b84b308161ddc1e583cf07a219ac24b805d0ab61e6c2fb859d08fa0cac17d88ee8817197436686950ea60fec2058503092e1fe421583c70ec20d461c6835088571a54366865d067a0bec513440b8c2e1eec30887eb09fe045c48b843b087205c41888081103e239c0f7855f010e218a204c3110b6d0e162ce832a830f061c43e4381838613da0c3c98700c61e044df845b09ca184430787e10e12061c1e383b30ef20f2c3b186170f761c241a6870907120d4630787a70c2e1eec0b9843d04420a640548386869b13fc42e433d87aa1532199c3d111e10bd63d4817304020bd20c3c7550c2e1eec1d0860f0f4e1fac33086990da2061c18cc7f906310cae002816f055210f218cc17302da0bd6110811511e1061e3aa86610d321b4427f84e70c1e1f8430b87bb0c221fac4018439122e140c188811711e1018e0c380630e71061e0c380630e6d0b761cd87948593107c21c42b18542226c304418780c6061c45e8734830f018c39b801905920ac4219816500c605742228447029e1f1417582e300ae1c9c37d807101e2026c0b984e7011e185c270853d0172061c01d86e48593018c38842c5822a0b12163c421128d072e0b881ca858b044406642b180c6111c5308736855713042814297848a1e4a14ac2a1108a10f41a9818c8473093c128890082cf111403180190866059c11c816502ba051c07d83ad09be142c11a81bd00de019c159826c8473111c28584ec82cf0064219844700c6059c0b2815d028e03cc1d58057060a08e41278511140108e611a8517094606f20b3c44700c6185411c829502ce08ec11a80f3049e27cc02b81fb09420cf42664295888e185403181c502b603444d584ed049e09442d5800d09420b9426683190d0108e6223861501ce071411a824f04a21fcc48041d5888e12e430a846680c70064031823905560a5414b81d48557267c0dc81e505c60ba4233815b00ae12bc07989ed13e1075614881d50bb50a5611c806300320a54219816502ba0a5c14881d5134601a4032806701ce21bc171800307890a5611c8063052a0a5e34983a9074d0a5600c8063047210cc14881d513460a5417182e90372056c2338057095e27b44c841d581f607f41d88a1913da0b8c174805703aa002214ac0190b560a46175826d08ca0c9c1d341e5933e06e40a682e908ce0794257423980c6283c11c80190866018c4dd84c111b6058c0ae816503fa051c1d6845d09c208d40de806704970ab4136423980c61b3a0fec0fb046d07ae18083c481130aac03440638032111403180d702fe022419d87930e9607ac1e383ef0ed21394150860f123a11fc31041eb81ae05fc19d80f90e4a10cc0b2815d07620b8c1758057046e07542e7408980c605fc06b808903d6237409841eb8112018c223801903d610cc0b2815d11ba0f1c0bf80d7001a002450a823f09ca183c3f082b110d107ae319846708fe2012044c06302fe035c2238019011204c407c81eb086605940ae83b10da621bc17182eb046e0f142ed81d5824e07520f5c0d702fe04c421980f90c2a08ea098c00910c10226031844500320224219816502ba139430786190fc2152c09841d58212023a0c2c3530b210226044806282ff127c4a7413181ce035c2118999026203e41d8823b05c6118c1a589c28263039c437845f096600340048939000600cc014856f11960f1449982f108fe11f428185f50496155a073c3b514750226223801909ca183c3f0808881af0ba424e8464811310cc30a88c308cd018e04484450e96111c3c680630032035c524835d083a1c3c3c986a50cda1b741e3842307ba0fac1f7877f0676072427286170c3214f441987bb0a960ccc0b9885913ca0c4c23f872507161bdc01d813103120cb40f589c681af1e4c1e384e50c1e206453f870f083a1e4c27286170f7623fc30c854b0d4a19b436e83c707ba1dfc1ff8133065d02260448063078e111422380d70e921e2c3b3848b115e201a06bc3c709ca185c30787bb0fc220642808505102e122c36886610e8a1d8c38489110542181407388448113111c2228063078e0f74044870d11921e2a044c4e50c1e18643f0854b0a02122c282850103aa))) (q (ReplayFast.packedGroup 6 0x175c30b87bb01061dfc1e3841b0cda1b7423d83fd0a5e16c419c830f08ad020e1ef83e3067619541da81b7047612f41d7808286330f7c1f1833b0752039c0418654858305a40a5854284a714ac29785570b6204cc19941eb80ba018c32a81eb0e7107fe02e81fe83d70b0425f81eb04a60c642e782e9103907ae07c81eb10de0d460d8823a83d703e411b823b024e06e42e7808f076204240f5431984a60cec2e781b713550b0607382c10362127424f833b059703e411d42c1836212fc42d89ab0b9d066e0ef823682a702444314145801a24e2041c49f066901ee297857f0f3607cc424405d80c6017403d89d280bb01ec39b807b00ba018c3c2841b028a020c314887f00320b2c43781f902a5020e03d80830335088e410887f101e24443de837e841f1ef421e407b810621f203ac07b00ea1b0415082c083270a8433341458106018c02e81450f0a1c8c3ac87370326189c0cdc5010a0a11fc11f81fd0801064e1d684530e92106c45f82790bbe1fac3e0847b029e064c316854b01ce1df41ff83670122083c09a82250de9064e36c86a10cd21404282849712dd0516041806300ba0514388819309ca183c3f085010a0a11fc11f862503fa23d42c541938836114c27286110c2e183c41987bb0fc20e8440b85050e26102438a85df0faa09e447c840a828b051403187310326051404187d1083622fc2808505092e192433f86b50815064e0a2805d08a61c9a0a2c05d075a020c272860f0fc21404282847f047e0d3402989328107018c04187851412020c391808300ba051439b83ad10dd0516041873701061c8c02e845301061d2403187850eb209e420d847b028a18a42f085b90f820d9c0a78a5882a706c44d581530bb505161e384bf03361df41e783d106320b8c1a883b08107018c02e8453032626fc041814503260174272886f08e61c7c0af820d0122028423986191002183c3f086d10d32198412286f108f61fe41c2811512f905160c98063137e0174229822301071b344e687430f02139430886170c1e17cc3dd87e10cb2020c4ba81d106220a7404085710aea11d40a24223832601740c184b309ca184419587eb044606fc23985610da21a6419e422387f6088a195c4730ea9088e23986d10d32198408841938446064c03187308447088c272425381ae0cac00541978212094c0cb82088447064c11180e70e5e192433f86b506790cae24f82928447064c03182230e610b2e175826d10d61192111c19304460174388815f111a07e400c82cb05d609b4232829908fe1f72111c22301a10b2e038815382a606bc0e3422383261c4402e845303260fec0af81f90596071c0d580d704460032165c15f07f607e41e381c7035e06ac038843707620ba400482238216139439487270c2e1eec20d84090c1e1f841d086110bbe1f54419847b04f223e4111832b0ff1064e031819300ba139430787e10e3a0f1c25f83ad033626bc28581b9036e162c07d83b10f961674171810900ad064e02e819310de06c425483c710de0eb40d884bf1469064e2158193078e12fc26181b9036e167c1e282e305960ec22cfc10901e60ec417485ab0b3b07f435780088987139430b87bb0836102430885df0faa0f1c25f86cb09860f120c9c3c7097e064a2a1c4bd05c611aa25fc2eb01ae05fc030419380ba064c25f45138db6015a285c4bd046a0b8c11f88ab08d112fe21584e50c2e1eec20d84090c22177c3ea80d10a1606dc0dc842b0a46017422984e50c2e1eec20d84090c22177c3ea83c701a2144c17183050762133424e84be8a27015c28980f30761144e03182e908c60d2c505450b878e12f4261c2e3133e11a424e849f076212fe07d80f9127200cc19e44bd8d96015a215c05d08a6066c073841b03f210aa254c15310b6053423f816b0f4510ae0d887ad0e2a071c4d5814f02a61efc2df419b8856064e0c9819b040d0eb60fc83ac8857039c1d6c1b11451061e1fe852f061616c41d6405d80ba018c3c281871411100631288f50bb5092e123896e830f0174031878508b61c3412587370e1a0adc25981870efa11ec200834d00aa0b8c1a2842b093a127c098847d81f208da215c5230855100636c86a10cd208fc28286290c5a21fc2a58093009214bc2d983ad092a01f21d6c79b067204cc200424b80320f1c12582e3076a26cc03c83b10e6e0d464cf80fb0bb5092e36c86a10cd2092c3be83cf07a211ec1a8873706330d3418c88b886a318a443f809305e90c6636c86a10cd20c62125c737030f039c0d887ad135608ec2ed83ad133d01e6175824a80bb018c03c818700ba139430787e107721cc41a6823f08f901e643e805d076601e438286ad0cf219041a840798fa2139402e83b30952091430d8541097a01de03b807904bd12f630b87bb0126106c20486110bbe1f5423d82f50e5d12a6122847d830e0174281847f08ab21bc0d8845508d1017602e887c84ff002413f4457861610e222ac3ad047510de045820c8857272426681d708d10d3611b823501e60d32205c47b12dd0e162818319892e15320b8c6190a9604d410b405d80ba05c432086790d5a0c64382835189ca0cf630b860f08f61eec3f083a105e90c661fd86ad0cf21904259811189ce183c3f086170f760e8430d854108f60cac2a9852f0ff216043cd81f30222097a0b8c4e502e2) (q (ReplayFast.packedGroup 6 0x10cc03987ad08d60b8c388815d02ca019402b80f70136285a11cc07b0032007c22e843302c61c42107c01f142201ec00c805d003e149c107851682cf129446c407b803e12aa029c00d1439007e02e807b003e014c11c85a102fe059a11cc05d00f6014c00f829502ce126c11c429580f6014c06b81668473267425f8467026206e40dd40538e6e007e03d801f00a60174261816680a7017403d8447088a007c02981670936267425f846701ae06e426f81bb058600242728033005216fc2be80170c160a840b986170c1e0d4c46f87bb0f4e2064422811510b210fc26a8421128e233418a855a837709440fe806480a7017422b8166803f017400f83e100f611141f683c7088e00640dd845b052a126c029823912d50a562728a7b0c2e183c3dd88190e4e1cac20e8294803f01ec222844700ba007c0dd85170936137c20041bb80ba137c03d8445088e06ec200445b88661c440eac16510dd06ee03d801900ba10cc25c84df088a119c23281d500e6070c0a582eb13fe019c0dd886f0136023c27280a90c1e2064393872b030a1ca200fc07b003e0abe3888019055d1006272872b0e4e185c3dd8733083a0a8421e81730df50abe24980e6803f0abc02e801f00f50dd618083b0803f00641ba84df088a139430b883300ea111c393872b09ca183c40c86170f7628cc3978733003e0bec403841d091e12342048295079a15321bac49b041d0abe437807b0032124c388420f93da065e2338073086501ee03d805d041e065c2d0817f13a508ce1278a8c832f01ec02e820f0f0a08cc0fe819709721004504423380f601741078785049e094409880d71411083e03d8736832f145c24d8a0880f7065c4df805d09be01ec10782330cba1b3434a87530ec213943cc86110c2e183c3dd85ad08a61c1c0b9843d08ea0a943e9423388e6083a03ac0750d71083e02e807b09be065c4df87810da21a6433087550ec61394308847b055e09d43e9879880f70ecc02e84df032e26fc2b8807b078e083c22984e50c22185c30786190f761e9c40c854b147e11cc32e87070ec205cc47f843d06ea248c1bd82010406116a107c4e50c2e183c30c87bb1032152c2398a3f0cba083a03dc57100ba08cc26f8197137e12cc03d845309ca11cc30886170c1e197436687070ec21eec3d388ff02e6217421e847f06ea145c491823f0402080c110845b816607ba03dc45b0306139430b861b0f761504239865d0d9a1a543a187770ec2201c247848d08ea01ea2b8c05d0b6e137c0cb84b30da219843bc876309ca186440080190ae20adc16e85750de20f2409a86190a9605c449084048ae31d8c22d886f02be22541068225012215c2205c00b001a162a107c7430ec218c415089110c0a1234107423380ba14740cb89bf096608cc15b84530b6e16bc27286170c1e18643dd88190a96137c20584730cba1b3434a87070ea61ddc3b08a7111fe0d4c075847504a5102e30c854b0c1e20643d386170f7626fc3c086d10cc21de43aa87090ec611ec1a98173081610f41bb8221048224d22d7c4530032147427282dd0c3208c440084df0b5e08222dbc197045d16b640c87430ea61d841508353030a167e21e82150ab108ce02e851d032e26fc2d684e50c22185c30787eb0f7620642db84df08e6197436686950e861d4c3bb82330ec2167c13b8631079a0f2453745b78f021d543a2827909be29722d6c45b00ba14740cb886f0b5a139430c8801045e057c44a820d044a16be04885af08e61ddc3b085430ddd16be2b887628b5b137c02e459f8ea629e43b045758ef221c437845718ef21bc42a1c13512f1000e00580028a17093c31280668987126c31044a98012003403844578936115211cc23907e20d2a029c053098508e624d85170dbe035c47d4197832e1c440cb805d0936035c232823906020d320cbc19708ae12a427bc05110dd12a602e84a9098701544ff44a980ae0eb424d815f10b6119410682eb013a01c222bc19710de01740cb849b08ce070c44544378a9e10ae12d888e875f09444f9800d0012182a0cbc3af00ba10dc22d8197085502e605c8034886f114c1d7805d01a2126c215810908ce13dc106442b81a227fa205c67b0fb21f2420143af80ba126c26f846701ce0ebc0d88728875f039c0d881c3041a02444ee8842870b121c25a89130f350cf6121888e866706c44d5408389ae0d82031c34f059d0176041805d0f22018c18cc4770f0d044623b877a8107018c02e89fb0106044432e86cd0d2a1e0c3bb848309ca183c3f085030a0211e412382f4822311dc36a86650d3a1dec27286110c1e0cf43f088170221020e1d980828223177c3ea85010a0a120c24b86d50815020e041806302221c72041c063010604443984105820a0822088c05d00c627ec272805d00c611644fd83fb0c1e1f840c188250836185c3dd84090c22177c3ea84770daa0442041c06300ba27ec22c84e50c1e1f8404181ff0556081c106823f044a07f411b80f3014907fe0af80e683d711dc3b24083876e039c0af81b1135626b202ec05d0e72017403181eb010607fc3928787078e114c3a5879309ca184423d831910de0eb432a43198fd61e4c3bf866d0dba1d6c13c88710a9e272c1b38567061f0d5c04a41ff80ba07ac03183188107017439c806308b60adc02e81eb0f0e1e4c25981ff09ce) (ReplayFast.packedGroup 6 0x107412282a10a710af61a984c110be0af43138789083a176a15ec3cb08e20af22c1c4e3071e04fc2c1844301ae06040bf843102ba0594183834d00ae04ac12c8065013616722c1c13f09c60e3c0ec8521069a08fc2c586070b061d5c3ad86ff0dd20f2c34588c48c0f1dfc4ef86ed12ce1aba2c1c3530b060f2c30388790d95160e3c886f70e1e02bc0b988c50b060882303c3530796140443c86f28b1708a425b452185c6288c1d38a1b017a0ec407d89a28a030d4c1e5885f10f2181c31386e70892013a25bc2070412059404f8056874b112445342bf88660064218413f8e2e138c1c7813f057e12dc241848b0ef61de406b817f028a049428042bf89b61c542c5813f0e4a0d4c1e588f308860afa09fc13f0c520e9441684b789b61dfa1d2c4db027e18a442f872481bf0cdc06f84b6827f1c542c586df09b61c94259887f0b0a04fc37c852102e6215a09fc35310421c6c1e588450e2611241bc829911d602a4321822b00820e943ed892f05aa04fc145806d069d0b2615282c88dc711c43bc850b02ce1b5c0a246df8e2a0d4c2c584db0e361c8439284430fe90606221842e829305240c046db848a1aba2c5c58b0cc7198c38e46d784a21b1a0cbc1970d8e102c285c50b01f6256a363c0f913e218120cbc24f13e6094400681968c0b01ac1f981bb0bef0bac030450b894e06dc28582eb08d90ebe12783ae8b17136c25986b10c8a1c5c38a871b0e3a16b439244018e9a0a5439d82450801141e004860b001a002c0a282c30b16005c01985ac8a0301ac07c83b1060203441e2823b0212167420782ef002606f2207c2eb03720192088c1eb0ec102960598a3c80bf02941f083e30e22277439487390d8e141c1e3872b0e6a120c2808629104229e43938449073e161443286e5045218ac20782110222010426a805f0df5044643f893d0221141e05283e10d8e0f7c22185070bee1812363c0a50e520f7c1e387310e5612ac283853f0e4d141e227851f073e0d2427d804b134d0766225893c809f1fac027419f82c601340d1819f03b206021c7c38f0e6d100e1858402871f141c26980a5078e106c39587290e620e3c39a84db0e72120c44e85010e4e112436345078e561ca439786b50c92277405283c7071e1cd426d8739090609142838629104221fc4758379054e0a943de843a871f1cac394872f0d6a192405283c70966136c39c88250d561cc4221838e8da71ef43d745db8fd6176c2af422d845a13ea35cc1f70d711b2e24186f28c170024006860a8b7f0024006800b0b7d182e005860a8d73114426444038036100a357c4fd13dd19ee10e80b301622552201c67b08050cbe33d832e8b3b03ec2ce40638042018a34fc2a7104519e60b9880c82eb10840ba42f3883a23fa173c06f05cd0996179826484d309a44c5466b8a5e14ac3cd81750a51199e17d827c8cbf0f3409983fe82eb121c0ba843a848f091c24b85068c97123c0bc89e48c871c6c37180af11d519064f187650de62714432463389a2235c1a540a589ba0292302c7330e7224f412288c712e917d61d18604814b02942fa871109b618cc03d87390e6a120c12285030c52161443f893d0df618de0b9889710b918ce03d851f0bfa18ac49e8a0c8c570e8c11484fa8c3f10bc21882ff120514e62f385388c0b08ac27d45ff87620bfc21745fd8a3e0d240738431038a13422fbc42f08620bfc0b2815d0f8917d6052807b09b61ca43978739071f1cac1e589dd057f1b1c41242718a3e0e7c27d82bf04e1029625584dd014a0e3c4ee85f504521c422fac72b00f61b942fa8727073e09c22fac5550df616ee1138710857f147c1a4883901ba250416a8267057d09c628f83490832041c09d806d04e213421c7c0a50a3e01ec27d838f0e521cc44ee851f09f60e7c393838f0e560e8c372803f0542106c057884f0aaa17142e086fb02d6177c0cf814f0f81029626d80a48223217437d410182221dda052c5bb0955022e04581010149176e26b87b7041116ee25984dd0b7517663bb877f0e0a17f43bc45bb8e5e192435a872b0e521ce439885ad8d56209a136c3c5060a134211cc01104720ec203dc07b0e21065e004858a80c700e4034806280f709b403d40f188e21d52072c00b140501ee03d80e5142101ee03d84dd01ca03c42d64105916610fa078c07b08961124022801909ea13cc1488493086605743e282e905c6065c02b806b00ce041404d80f1042202fc0474197895e065a2dbc2790e9516be0e2820c8817002420545ad8956039603d84db0e7201ec22180e5076613743988451089e106c39586fb0e4e1cbc15083cb0b5e2092074c0a104520e74074457191060882072c07b08861cc4388807b0ae2106c22784dd08a2011439586fb0e52277439381730aaa0a8413c85c5087a1b9405485e904520e8c07287eb124d15f613c8209040e02440a785ba8ae301ec227857d0b5a1cac39487270ae21cba2d7c88110b116b626e807a8afb01ec22187308aeb1d1423987428ae30f2c29f44c38ec612e6239876088b71da42458762880326fc31887bb0c56140c32a42e58e8a122c3a542af939a1e1a14ac75509161d6a136c4db00f508e619182ee81fb01b400882e501fa0ec2107c327064609b4034407b841e0abc03d420f841e007c508420f80f608e4226820f00ba129c25280190f62))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c013808b03fe0c0c0128351068e0d0c1e982590012003400582c30b7e0cec1a682450c7a171a1e9c0f904760edc07383810362143c09443518a3e0d441e98259081a13321e9c51f00da11f408f8419076a0edc1d184f90a1e2a1a1a8c1e5076a0d3426684bf04b207ec199806483ff018416d80270606009428f81ff06a212ec12c811f09e610621a8c02700c21c940ff823f01ce1b0c4ed8629148507fe03082db004e022c18183d308fe07fc3928351093a0f7e4ea883a87a70b6c045847d081a01841e9834312010f4e030851f09990c0e1e383df07c6102c16185bf0a7e182a012c08b05b6018428f802504b201b407c83d309620c0c0f284d980ca0ccc07343d38c7208ea012c06105b6147c1e9862b0116103426481ff11ae00921e9c08b004e0b6c030851f07a608b40f484d904b201b407c83b10822131c25884630475136620684c908fe07fc46b835087a7022c02282db00c2009c28f83a307a609640368139024e03841da83b701ce029c199850e87a70f4c206c4d903f50f4e264847f03fe235c19d835184fe01f420541ff80da0fdc258408b85b6022c03580610a3e07fc4ae86b883ff0b6c04580610a3e1ae40c0c1e10469022e030808b044e07fc103408b80c20b6c28f845101160f4c480408b85b60184036808b0962114428f80e703f21322045c06101f20d44073402780c20b6c28f8443004e0f7c1f181810a0e00942068513046e03cc04587cf00ae0d1c41b883e881b0f8c221851f045a10340cf895d03b7076c26745078302018401383e307be0f1c16d84430a3e18ac30f8507033e144e4ae84ed83b613220cfc4ed08610606030802707c60f7c16d84430a3e17d401f819f120207dc41f818101e6066a013c2db0886018428f8513004e01bc12c80e711ae13660e0823487a7039c0fc88d6804f018416d8513004e0f4c29083b5076e039c28784d8804b0b0c2df860b1326009413f45218a42110c28f8901045a10c430a823508221ff2290c0450886147c1d1862b0bfe0234451843101c2185411a895d04b2076c20b84ce87a70184221851f0bea00fc0cf890103ee20fc1db818183ee110c02b86b902c20f4c0ce4027830212fc0134513888603e42ff45078c160cec006800900160b0c2df86870b8d0b6e03082db00bd101e46086e085b7018416d83e307be0eac203819b00a5101e03080e705b60ea41d583e307be0e0c283819b00110bbe37984770ddd0b6e03082db0ca20ed40738a1906990b6e16d8061080e144c00880fb03fa0ec412c83b500de0bba289c2db080e141e03083b701ce1b3c26cc1650251101e17f89ed04b10bfe290834c85b7018403680f90762039c11b82ff023e0b6c2178a4e87ef0c0c07c81fd13e20192181c06b00da17da160c6610d321b442a642bd8cba1a54366854c8337066c11d41dd89a2131c0ee81fa850b1d0c172807d0df909b62d9833883430b541698303069d067e2258227033d00de01b81a080c313740304205870208d20f5c41b0af904fe1d880f3078904ae14886050585018626d806102561d8c25c80610e9a1da40958763083a1a243608653027e09144ba86290c4e16e42c2887f12d211d42a7852b03b21c040b9816d0b1a14c4353826306bd04ae03087690ebe1d3434486c10ca604fc271838f02561d840f5841b03ca0814380807d02e611ec24b82850c5216144a584d704da153a142c2f5104908163b0874d0ebe1a243608653075a0812136c5b909b20d7c101820112b1081620d847b040a18a431385b912d2153c4c2809104da0d9426c827504b509b62c284d706aa14c40bb894a840b09142818825092e0bd2095c0610ed2138c1c7813f03b21c04122826d0886035c0c081e502fe181c21882c30256183416082050b3904ae142812b069909b60b987650d5e120c314858510fe224410d4061857a0184203826d0ea6136c509875a84db136c20382bd027e09b425980610bb20fdc114850708e6195433086d10b59141e3c389af0c821bba203c2bd00c2136c203832b86561d4a203c13f00c2089c15e83f7037f06fc3bb43f786a626fc2928654874b080c298426d80c20af4328415590761e1a030c4e3071e05540f284db00c107960dc817f08ce1274165800a80c304fc0aa82bd09c60e3c0bf83f700c20e940f2806d0b3a026c10384f109ea0ccc0fd826c87ef138c1c7813f02aa05fc11383ad00c20b041d2c0fb12ed0b0609283a4816f026405b808e80c3138c1c7815502fe0af425982c105d60554271838f07ee01b4092806087ef035c00642c18b9e019c03480650a0d055626d81548523142c00589f30d8d07961c089aa82ab0af4271838f05220794271838f027e0af4148815502b20b02148c4e3071e04fc1fb8207041a08a4045823b046e06c40db8259052201b403284af013624ca1fbc4e3071e0fdc0b48381143208d21fbc4e3071e089c0af8291127e0e94349812507ed0e9607d83b105c6144a148c2eb0522288c50d8406857b136c271838f027e160c15e8443074919061a98878874b0e940ae8430874b181c1d285388c0f0594218453980ae03cc0a34525904e14062ed8626874b0c1c21742bd8b0604fc50780f1057a07641d282450c0d0e961e588250c52208426082bd0a02190215ec52504520e9450782bd01e303c43ab42bd89820d4c15e87790e82) (q (ReplayFast.packedGroup 6 0x21bc1d4833482fb25ec43740c7807e0044146808902fa031c0dac50b05fd031e063873482fb02240b3808902fa1b5c388417d807e00441468281011224fc00581b51335018e0448011007e0a34140806307e60fc41818075894e0a4a031c3f1052225240cb4011811200fc26d817d10de0ee40f082dd00c6004404e837107120acc03d842f062e01d425280fc80eb0d3c15a8074862f057c44642b38a16059c2ce406383c205f4031807b085e12aa031c0890a16059c14886d700c60aca17fc1670dae00220f0c7110112059c0f042938526019a0bec17d01120bfc181c3f307e21ec217fc4a70c4105f6044886f07520e0a044c3b314221b3c328817d00c700fc146886f077205940aa80bf011208340d9800d06d6018a166c15d08650ace00682b2817f093c540400f807e0e241cd800f017d0226037803f051a0224217815b035a26d2159c949081509c617b83fc80eb116402182d0807f136c03a873700ea00fc26d850b02ce075636b813080eb0ecc01f84db00ea126c00f82cd03aa01b443783b910b60d2c26581c1038a1eb4446806483ab0b3403a81d5007e126c138886f056603f642d806f05d203f4034846900e70274039820c859b01d40ea8710856701d40ea803f093621bc42d84a912f600fa0eac457007d01d626f82cd04e201d403d872709560754137816a83ab1cd4272861710661cbc452872a80eb0b34159803f10de01541a6833304a2059c148800d002a137c01f886f00aa0d3412881670b7e0ccc0068291002e139430b860f10661eec3d3881900ea0b0c11c8993014208340ea82db88ee065a166c711007e0b3425281e185220782166c455007d0ace01f8271094e136c29389ed0a2d09c601f83f107c209c424d84db003e21bc1dc83a906960a6e23481c1099509c626d803f04e21684285873684e30f841e3827107c20fcc1f883c7007e142c14881ff028a00242df853b002909c6393872f0a761cd201fc3b3007d08e615080af109e0a6c30484d309ae0d6c242843d0f66035612187b8811b059421a403f807e136c4dd801f0f1621bc39184730c0e1e1201fc4df011a035401f807b033b21bc30381e2811b1c4401fc86f0776136c01f836906de06743e781bb041a0824128808d02be04f402288b4833b00fc26d83b910de0354456801f045e0a1c15985ab01f6029c11c83b1062e132c0e089aa807f136c43782cd003e0bfc127825105b600fc0b5c1d5086900fe27486170c321eec2a5816b137e1d8c3a28781054209c401f85c282d711cc3b087430eee102c23a865f100e0c2424782bc807f05ac0fc889502be0674112803e85b7136c00f82da85ff136c00f82db0f9e08d405081a9038607040d6803f1162222a16dc42f045d0b3643788ad09261942159c15b086103561f083f107720d2c43780d509b60fcc00f82b3059a04c2159c0d509b6007c1f083f107720d2c43782b3059b128c0fa84ca85670f841f983f107da0f1c0ff82c3001216fc00581450542171c00b80290066139430786190ffe24742a5891b091a123c32f8556850b07e426542718ec61d1452087088367002c0d989f30469035650883ab10de0fc406a89f3047903561f683f1056619441d4868107e603541198008845b24743d04211881611cc2e341bb841a070c11d40bf802203ec0dd80bf06d6023a102c1e7042106860d381a083ff0fc41f9800c83c307842858167120107a6004800d0041079e083813c83c301b430241df8012003400a41db883605ea0cfc227112905ee08184d70aa9040e1508173015e17c442c40fd8762040c07e415581f2094411b40e18eca278c1bc40c181ba010a053c0fb06ea143a013c4db004d018628f84510be9017e18f82cc804f137400cc06100be018400c839f004e147c2278349014e03841f1811f0831029e0308019004e113c06080a681c325740ed82588183113c2fe40a7951a09c2013c0c1014e03840138a0f02aa130423b807d0e15009e01380a701c20064224817a81c3038403040a78182009c05380270032112417f817b886210bc0ae8165051614e2060c02700c2089c0ec8809018208fc0708a0f137e044415583530a01030601380c103b219420abc6c301cd04a60b98852804f1b3c030802701c328640734027804e198a063c4770e390306030808b876a0d32013c08b004e0062045c01908920304045806b00de188c033817b02ae27d2060c019089211f448081fd0b4a02241418068811703ec0cd40278892067a00cc0610032017a012c1e103ce08d200cc06105b6009c045802500320724053823f03be05fc0708347097a28c40a780c1137e20ec14284010f8217742f287e1103216f43e68505145e1fe41a983d5124a15ec03a80c70a99038616d806100320094013808b0a3e1ff405340c18eb6238c3a5878703d208a40f540a7846e08d407980fb070204a2012c01905b6009c012847f093e1c944ed88ba804b00640458027004a077c392846707bd0096012801900de0acc16d8061004e07f405389f703fe08ba053c51f01ce07d426640258032022c02282db00c2147c2768061004a01ac28f81fd01820edc20b8411014e038411641ff8c4a187403340258a3e133c0fa80e68033022c01382db00c20c0c01281ff06a2006412c81fd076e08140944019803201b415984b103ca187426c435180c2) (ReplayFast.packedGroup 6 0x1ebc4c786110fd615ec0bc87bd105211bc02f411d806200b44b68688821b155c29480b1130103f61e4890681ef00c401688df0d11031e12889f303bd01d63a482790f0900fe26d8075007e137c3954075807e01ac037850b018e007c26f876308e61c5c3b08607085e06cc1838538807f003c1b9803f071e142c4dd801f13a610c421780d10e460c1c0ae8538807f003c00880750e5200fc06ac07b009f13940278610816f0f2420f84210a5a02c40c2805e807f01d41b9800f039202dc06a84b3007e1cbc39884e50c221fac436827b04f20d4c3078819124a0f242bd86190a961ad412940d580ea12aa05bc075001e1ca203ac00f00de004428580b7018e007c03a842f0a1a0c1c09f40758a1626fc1a983730392003c27286110c2e183c30c87eb0f7620642a587c900ea1de452e878104f6197c160407586a6139430788190a1626fc30886170f761f2430c854b039201d406a8473079a11d415e40d588e61dda063c011049e149c05dc1810a2d02de285800f03921d444f0832b01e2007c044c4e90c1e20643d386170f76184435e864f0e2a02242af8201040602340f780a790e6029610a843c811b0f344a94089823a24f40c6407388e21d5a02fc3cd0a6e166433380fe8023136c1f983f1002207fc0a283ed05860f1c2d08007801e182c0058009007200cc00b802906a6008427488430c22185c30786190fd61eec40c854b10da20a453c89070a660ff432f826f121609c42df82a7065a0b4400f801500be001c13e81750b29017e15384e50c2e1eec30887eb06a6106c02f405386a621c427488430c22183c30c87eb1032152c436853307fa025417b867c806b0d4c308860f0abe20642108907014a20a2008c00f078e0fb4008850b071e00d401fc7290e5612cc0e4872f0cfe1ad427486110c3200fc3f5854b054e0a84436865f07fa14dc138826c806b072439484e50c22186401f87eb0a9600c4395857b0e5e1cd432f833107f9004626d83ed00221cac1f6800f00220e3c1e3872909ca184430c803f0a9628fc15387eb0af600c40e4872f10da09c432f854c8023004401a801f00a61e2c391807313a1014e01a8011003e0fb402987630e2e01cc25c4053801e00d400882b7003e12cc1e3805300e6139419583530392184430786190fd620642a5857b120e249451f82a700ea1de43c0847b030d01d63f584730eee21b432f8271057901ce1f983f10bd6181c0d9853880a713a400783c7006a12cc38a835300220adc0e486110c1e18643f588190a96241c4148925147e1c6c43683fd07fe09c41858339021a19d2008c3ed03920f1c02980110cd21a843be87670e9229e441085d70cbe0cba008c3ed03920f1c00886530d121d7c39e84e50c32152c1ff8133065d0046029800f006a0fb425983c709d2184430786190fd620642a58011120e21b41fe886304e2169c2014053801e0fb41e387590c9e1af43a6875513c21cec15084e90c2e183c3dd87a71032247421e884512221234031403f8c1e2064483872a806b136c4dd83ed132a014c211800f03920f1c01a875509ca1a64368877906a6183c40c837b120e2114153803e806b014c21183ed001e07241e380350eae1b5434e877b13c6139420e86170c1e1eec40c87c906f6241c422803f854a139430c854b0c1e206443280b301621e6c2b28597012a20d4138827c806b107401a83c709ca183c40c86190a9628fc483835306f618443f5857b0c2e1eec01f4035801e0f1c240822d054e0a9427286bd0c9e185c30787bb0f4e20643d780350d7a193c031c35b09ae035433d405387da265c00783c709ca18642a58a3f0c1e206430b87bb0c221fac4df89a506a615ec4838829124a014c3c487810f92017e33782a5016602c433540538c9a003c272860f10320f1c4d28829120e18443f5857b06a618642a58a3f0c2e1eec4df803f8f920a9436940358f7a0dea008c7510e8229e43af400f876621bc008800f0936216c47a803500a6017c01f806500e6119a029c00f00a61c4201fc00f09b600fc008801f006a014c24d886f00c6216c254406386820ba414d405f801e014e22b8010806b05f4007c05f077621bc01f800f05020dbc01a84db0022007c0ce4035807e136c10681bb02aa08240af815901f604f41188021006a2632007c86f00be136c008801f011a078c01f805f05ba21bc02984db0022007c0aa80bf001e023403184a1017e018c1a08075041a0714265407586d60b5c142804280c706cc006821080bf08bc26d8011007e007c40a400f802200fc00780a701f60ec41a0805e80a700fc03183f107e600240298233051a078a029c011007e014c222816b00e9014e1f883f300c6014c004406387e60fc401f8063051a28ac01f808900c701d41f983f1002200fc26d84f700c607fc005803903d2171c00f82d1068a015c04683f107e611cc205408985020a34033886f0756078c127823c80eb0fcc1f8890100c7004401f891900a708cc0f140118766022401f8011018e018c029809d036a01ec03a80fd00da03dc43780b7011e0da405d81a1062e010a07ec009094a03f4437407582fa0222029c011018e018c03a8089007e0a040b3828d00a61b5c032886f09be01ec0d78159040e08340a689bd06da063c0d04075811200fc140816700d601d2031c08907e20fcc0318009094e))) (q (ReplayFast.packedGroup 6 0x5240ac8993073a055c20589010f2a0a3c2c5415989ba0b0c0ac827f02cf05ec269855482af13741618157132605640ed827e82b311440aa833b0292219c0a2851f072e13ec113890082af0024005800d0292137401080e9120104fe1cf813e82ab001c2d14149804e168a09fc44f039d000e437800280db0e74020883d04560814036806b134e13141fa8149034504f64d3806d064a04ee20c8107027504ce36280070db904ae241812b0796134c44e412b91ee18c2090c655023b001c072411b80a20f02086c3cb10161f1c48340f7909e1baa078c23b046a048c4ae40e7848a1ce2072c76d08e61dba070c07b0e9d037e03781fa81ab21fc41085850471031e14e829f0f3902ee3b680b788ee1dc2052c00700b902261b0807b86a61d7203ac31d06521062039c0870f55017e224881480b7134c0bd4053804e1dd2019c0270e59005e003872c80231d6c2db8786801f01d43ac400789b600440b380070e6e001c008850b03a9001e0088167002200cc007800707c2005c03d87350936039c014c6350991005e00380170936055a007c01109be014c007802880a712cc00b40338022059c019404f801a0392019c0070a3a004400b8735001e001c28e801709be00a639486490cfe1ad401f872a802f003c28582910dae182c00680090066005c014801509be00fc161401180a6016c02f878f00221284003834300e6013c4e9405f80a626da02dc0530f16001c28e8a388023014c008813102aa1cda029c4df00be1ccc02f805b0e56003c5088729000e0f8403d84e908e6014c1a484d10e620afc0e280e680bf137c02f805b0022055404680a50f12003c3aa80890ec500fe274860f10321e9c30b87bb007e1842039c0e7000d017e008800f00b611c4003815507f613f40398309014a1d5c27486110c2e183c3dd87a71032017a052c007003e0d0c25084c680bf1b5434e86650eca278c491841d014e096c152805f10e6174405982130a6e123c0524073801e0b0c305800d0012002c20e83530066005c01484e90f32184430b87bb014e01cc12d40a788ea153a052c35304b604fc152821510e5016e26f805a811b0034004800b0b8d016e02d800f0eaa1d8c003851d0f120226272860f10321e9c30b87bb0c221b4434c8661007f11e41a9854f007e096c26a8073854a029a02dc0070a3a016c238876480b7001c28e800f00e60d4c02d405f81c21aec1ec405b81ce210c04884710ca2046c390404f857e07142664011800e0f84008804f00f6284425184ed0a2d014e1a9841d0c22185c30789230f76206439382a1014a0612027c00707c2004412780ba8023001c28e8011142100fe1a98799083e1084029805b0679004600380bf01cd001e26d84df001e001c1c7803f009e004400384a513ce145c06b8526807f00fc007800700221cac06a8728807f003c003803f0e561ca439786490cfe1ad43d8873109d2042c30780ff103209ec07e805f0482153202fc3530c9219fc35a873109d2184430788430fd61e9c07b886c800f013c01f8011001e001c02f81d4800f013c01f8011001e001c095805f894a0ba41d880d101e624ca003c04f0022017c288800705d21454236400780be094411f800f007e013c1d78009001a002c0a28353000e005c0148033011213a41e683c9018e184430b860f10861eec3d3881901fe05ac243879b011a03dc05b408984a2003c1d784e90c221fac436826f047e183c3d3835310860024005800d006600a400b801f01ee10bc0cb405f809e059c00881fd009e0fdc007803f0c1600340058145002e00a40198007000611fc24d801505b6108c07f84e50c2e1eec164860305f6183c3d3861107920f3406f816b0482017a001c3f7000604841e240538a9e14ac298810d016224c2027c00f009e1d643be876700a6170407e878b0bd2175436c86a10cd2192c0ac40538f16003c3ac87eb10da11c413789d30f1e007c217404f801e03c4029801f01121cac394804f03c5022600780f100a6007c01f84fd0112194c36086890e9a1d7c3b184e9083a184430786190c3625a43d3854b0a8211d42a780490a5615b42e8815505860c24250811d0aae0f6c120817910e202d4110411d826621244b984048113003c0788053003e0224027811c811b13a4307881906a6023407e879b0aca13a430887eb0af6183c40c83530f3225a410081ef130504764df84e90c1e206408e84e90c221fac2bd860f10321e9c30b87bb06a61f240df808d10da210c09e86d10f0203dc27486110fd60d4c337860f1032023412082c0827b1fac491864b08e625a410086cd11c9022600f813d001e278404441598cbe1572044c00f0eaa13a430b87bb0c9602243a8413d801e0caa029c7570daa1a74332877b0eca1e2420e84e500a61e6430886170c1e0f241e6820304021fac3dd87a711ca11d42a781790482123c09f40f78fd60d4c33782750a6a153c2b4825b043a1ecc058809481e312cc5088989001e139430c854b0c1e20643d386170f7618443f584b30a4e18fc07880f70af604f4368877914ba03f432f826f02b208fc0b584870ab60b04139842a82d70b2417d843682b300fc00881fd0a2e12b4107843302ba1c7a09ec13d0dc505360b18225040d04fe2208573043503f615380fc827b139430b8603090224241a9841d0c1e20643dd87c90592) (q (ReplayFast.packedGroup 6 0x1d6233846b06460bb2025c131073e137403a833f09f601ac26d80c1141e1ce4392804b133212bc135846504d20b4a060c06b0ee2120c03a832d0e0609140f888a880eb0e7c27d806b09b601d420c80c105aa036426e831f064e04f4315814901d101d61cf84fb027e010c02580dd00d6136c074839f024a0c8403a81498e4a11940a441258e4a1c440a48999024a000a09fc39f064a03661cf84dd134d01ae227851f069201ac02a81dc80d701ac227851f0692009c1e1805103b901ae0d7839f089e147c27d834900d60dc406c894080d7147c22784dd035e0e7c27d834909b60a0414481a7027e03741d983bd083206d4037806b07f106d6263807505da134425881c108d5069e0d38327098d06be1a4851f089e0e7c02184dd0279068e0138158819b033438741a1909a1da204bc097011d061609187e6821313f4084415988e21dba0a4c24509820aac31484710b0a21fc31b87088257147c1cb84fa824308bc09089d302b205244a2812a82b304840c289d2829304844e984dd0242274c32880330a3e06fc26d865510ce130a019c12113a61944019857509b6195406184dd0292130c43381be8293113c1a4839f09a213ec351813c8243048404dc4e3034200cc2ba865102b206fc1a484e50c36150430787e10c2e1eec4df8149013601b40d18249021e140c12f847f12e10566272860f0fc204640da86b3119606ba0a4c18309ca183c3f086170f7626fc036824509ca183c3f081190c36150441881b50ca212cc03b852f035e15fc08ec10f038900ce08e865502b205244e984e50c22183c3f587e1006609242818505055e0f4407281bf07660cac13c835e8067047432a860f0fc204644df86170f7600cc0da81ae82b3056409041cf887a074c21c41598292274c274860f0f4e1f8430b87bb09ae26fc0da8033109609344a882c08293052426e84c2829326fc15080e5000e19540e7862910fe216404d8131037e219c0a4812b113e05620e7c0070caa009c41383b3037d068e4df8409106206d40d781a305e61e020e5c3490d6d07160f9825e836b11ec23a878083670fbc1f5800282f7132446b84b082b3061432884db0caa0564030883a82b31374261865109b60abc32a87810cba1a540df89af10be18a4316858510fe152c0d98159048a15d4150817b0b1a02cc0bc832e8367130c366865d0d2a1e0404d81730b1a0a944a5816d040614c405341af858211cc15e41a388e61b440c041a1814a03920c2c02701c904ae37884730ddd03561fe83ff05f216d2049c4850a5e0e12036c817092a257a019c4950fad005e019871100da005c37d84dd00be1cac393804502ce1b9200bc5bb0126137439580170a32147c39c81850e5d005e03684dd0e56024c02f87270c921ad439a80170e5e146c0d087390dca120c41680d50c51005e036805f002e0dcc0958734830b06840da409380da112c27d84dd09b60e5c1ce872b0e7206d4397406d802e01b43978185006501b626e873109561ce401981b30e4e01b437d81af02e61cac39c83cb0c921ad42c2887f0126068c0b680b3016207bc407406d889e0fec395806d036b219c37241b389ba1cac39c83cb0e62106c32486b5054222fc11181af8e7213744b0872a834705cc39c80e70ae22092095c3fb025506863968711033b05140134197862a07342ab418f85f603fa0c3c4750a56092c2488502830b0ecc396418188f628da0bec3d1021e0ffa031c35900c501ce23b86aa8037006c039417b8796221a0acc06102b1027643387748033001c00c4047813a011a077c0ef008d03d607a80468133026402340fb81f6011a0bac0e90de5055e2aa86ea82571ce4393872f02561caa075c6170c1e002c3dd87a7103219e442c80b309a6135416380eb119a156a074c157128a1c82022c04509ba03a20abc0270ee10526003802709ba116c0ab814502ea122c0a44175800e0c6c1574157800e137422d81570e4905ae474877e82af1afc2458027028a052643386f0828b028450341318766009a091c2450e49044e241885482131be439288f3006f091401b410389ae134c39f870302061baa047c08f008d035e22285ea819b001c381409b8e1211cc38340978136011a046c3e707d2000a045c0cd019e021404b4071893a127c00140698e8e11dc3a14067847608d4091825880cb06e411d405d81ae05fc361846508ce000c499840f02121672027c431085e05941478056808f01940348067000500e600387728047113440a40218c5602844964015902e1254188843e801b135c269885d09fe1ea2005c60f0f4e05cc30b87bb0876135410f821b0226107c21f8917103214f415880af016207bc2948545039500263d28590800705ac00a808d0006051427e800b001a002412c8a630116011a00ac0210c1e1f844254003802a04c427280230c1e1f8423f83fb002a04c427e800d00160024291887b078e011c02e82591096120c046804f0052000c0384023848a00543f38130804300542728130802b055419d8245001600240068023002a008413f8483006f05cc28188530c52135444c40219202008c006800b001200841138037089624fa011c4dd0016003400480390042055c2df813f028a113c16181490732136c169833b03ce003400580090042008c1b7898d10ce264a0b5c15506750566227806c82af) (ReplayFast.packedGroup 6 0x185c3dd811901d21ea4006812509aa080c2b6859f06ee02d2074c1731111037e30c854b0c1e1f840be40d981da1602060c0c10eea00643b984e90c1e1e9c3f082490a0a04540b98220818300643b984e907f61dd430787e1018204640c440c180321dcc274887b0ee902ee00c869681470304281409d8266012a02ac0550235023e338808e80fb28c45404075814208940b1820a80d7077431980df06950186051849300ad017e336848b0cc1012e23a8052807300e44d940218c1e206430b87bb0b3e0df200cc02100321dac030805f128a012a030c4db008a018441386290b72012c00c87190e9e08a40a982088097008426d80610032012c00c86ea809702743b540378f861e9c31b402189b6006401b80210e3201ac3b8804b08ee07643b6406b873e147c227806b044e13ea01bc01900ea01f439f84dd00420064070803702ae1d7203ac019004201d43a7802109ba0064070876d0e7e1c6411381ea80eb076402f406189ba00643ae403789ba00643ae80190e7e01d426d80370542018407484db008a120c26e80190042038434f85030bce18a432b816080eb0e8c010801909b6011426e805f045201d428f84fb09ba00643ae84dd00321c0c22180e10eda1cfc3a7841b05420362057c11100a501d607482450eba1c0c24181730d06174a01bc2450089008602f8021006e0efc0574021806e017c03a802080fb0064381407588a2089c095402180321c0c01b806b0a3e017c01084dd00ea1d8437781670e8501d601b806b0a3e017c010801900fa01d439f407d89b6011426e807d145e11fc05c801680eb106c08182a110b217bc2a880f680bf006438c4037817600dc2258074806f136c02284dd00be1d943808483006d030631484d504ad017e26d804500be04241de8165040d017e02f84db0032011427884f5020a18ac38181730181041626d8109008902ee00c80ba8183040c34187710dd6213c2418104805b00b40604027804e17e20cec02d004e253206ac02d004e03520cbc027005a065a0c0c027005a0602075c02d004e03aa0c3c02d004e061a063c02d004e031a005c02d004e002a00dc02d004e006a01ac0270069018e0138062814f009c053403f804e00b401f4193804e08e20c4c027005a207a0bac02d004e092a0b7c027005a0bd20b0c02d004e234a039c02700e5007601680270039057e013802d12fd0576013802d12750206013808082b7009c0f7414b805a1a9a0a4c02d004e19da09fc02d0a5904f60168530826700b42944131805a009c3cd4125805a009c2ad4111804e00b42ab40f5804e14d2076c0270aa50126013804881c7009c2a7406f804e14ba029c0270a55006626e806f09ba0064437805309b6005c034c1b101e21b0a029c4dd0032014c02f812080a703b4029806909ba136c15f816501c610bc22189e881c703b403482bf0386038c11d801681c7137400c8069050e03b415f815b01f6005a029c4dd003221bc03482bf0386056c3d68053002d01a609080ed00d20e0c00b406980d20484071807108c60b2c00b40ed89ba21bc00c40e3824201a426e801910de119423382fd0382133427784ca80d3040426e811100d2136c02283cb104a18a431688210a9622140c9817481731b0c1de40af8886013a037c3b30031004e0ae8121029602bc0094031804e00b415080eb09d500be04c80b901c500b6018868909ba1a84037802f005a1fbc428407f871220aa037c06f0d4900c6346802d0062001c352807f0d4203b434883cb0bf503b603f86a1005a00c41d988df0d0901fe09880070d4a1a4403f80070d4a1a441e5802d00620dfa060c201074901de0dc81b101ea03b41708056804f1b1406086d9004e0ecc0998077024a1b0443386c880ef1aa406086d900ee1ab4362819d0d610496060893681df03bc02b40dd8c26057c1de407780ee030436c407781ba01dc12284db0db903762c7857903110306274861b0a8201dc1228132815f0c04235402988ce132401481d703f5029648b816f101e0c4c15440938c8e0ffa03ac42f08620a3c0b083bf00ad0116022877480df001c346405180aa01441e14045804e21bc0038045033e1c92029c0fb0475011e1c980a505ad010e1c4838b06e218ec021804700ae0ab4029405b80b61e4450784770f0e1d2c3c9806f0eb61dd439c80a50e4a24f4217870f04de0a2c2f1834d09ae08fc3d4406f88ee1e1c40a80a50ee9016e3c9879114961e1c39280dd08f21dfc27286190a96185c30186dd0cda1a940b1870f0126104a009c01300e9012e01387710096009c23b876c8097016c2248027009601ba02dc02700b501be0d1877080b71dc40ac8449086210bc0b2815d00b60a2c02b82831362005c077823680b7009c13483a6809710c4217861505160a0c03a4045808a030439284dd00961dd41148943004d012e3b4870f02e61e1c022804b0efe010c37b8135015e1dd4013873908ee1e4402d832d068201bc11f82210b0e152c202406f846a08dc43781a901f2000a02dc44f004e0e644d382d500de26c4193840d0995014e18282ce808b1d2c022870e80971c3c025874b008b014c39280450dee137402d40dd857e1dd202dc76900b61da405782a102e6213c2e285c909aa16240d040d990b2176c2f4404b8096147c06c404b8096113c06cc79106320306224881500a5)))) (q (q (ReplayFast.packedGroup 6 0x1c34268809903322342039c0190efa1d6400380410cd2117c259876700720d4c00b800100ee0bc4029869f00f618a403985b9020a21b203dc8cb048e044203bc0190cd20d3411f8505021a18a431685b90a9621b413883fd05720c2c01840638132224a02cc46700ee119202ac4e700810146003804080930eec0004007800e0002022c0fb0001005e00b8736808301143c9403180de26a2005c4671232002623282fd11f9000638c80190ee61e8400587e1048a002c00086eb0a0a140c004876b026a00643b9800b0cae13a430c861b0a96150412f81cd042e05ba011c0230ac6025404388ec804715ac088890f03a60882010c84301060d5c0a4400180321dcc005824500121dac32b802300621d3c274812b01be183c00087e1104a1fe4010403180321dcc004876b0016091406181450e0602ec08483d1016900860c3816f0912009a005c0410e321dd4004876b09be1d7405d86191002008438c800b0eda01043ba84df0eba00643b98657041208340b18703006208c2020c0190ee61c64005876d0eea195c3a784e90c22183c3f587a7103201040488209041a058c11880c300920d7c17d805301c6159c04a8087010a137c0ae89810eb9012626f80e0808300643b984e90c221fac26f8088806300c439f803d873620aa005c00b0e9e00643b980090ed600f437584eb0c32152c30887eb0bbe04d432b847708f601242d98093019a238201ec00b000100d63f5835f06ce0d5c017c09501ea15a2000c0c300321dcc3a7865709d218443f5847b01c6159c000835f061e0d9a000c719018600643b9847700121dac2748611006a1c0c112865708f601242d980e30ace014c30c854b0fd61dc4137827904ea1cfc049804108a604b401e8141000202540448393005e0ab4169403d88f6052c212801b108500d632b847b009216cc071854900321dcc004876b09d218642a586170a7a18443f585df005605440a1402b91c2024c015825d0315002e21187190012002c01a803d0142083402a8168807b1bac00c877300121dac01a870306ba195c27381350c32152c400847710e205c420280e300920c342b385b3007a0ce201ac35d00321dcc38c80090ed6195c20d80bb0c2e18643dd88010a9611dc239847b01c6014c02485670a1216cc0a286eb026a21c4045840501260c3415d81cf09322042005c42300160392010c0910142150c375400b8e5a008400581b913e612942334021801608fc3ba80210176183c3f0850308fe196a011c0090ed600643b987f70eb9008612a800b8c4a1cb2004c009001602c408d4013825e02ac064400b80321dcc00580090cae05d2004c7710e32002412280190ee6002c274860f0f4e1f841fd86570a0620943fc801306e617b40c7808d01ee074c4b2401380321dcc00587710e3213a430787e10c36150400482450ff2209427e83fb0cae1d74060812b00a601bc2e5857f07ae016408e400980261cfc00c8773001613a430b87bb0c1e195c08d875d00f6002415080eb0b3e1c0c20d85cd0ed9004e3ba851d00321dcc00584e90c221fac1ae803502361d7402880ff10c609bc0488209041a004c0108839046206440e5402186921054083819500ae035c0b4400b8e3200843b6800b016d0086005877100461dd439680b3018a0562005c0190ee6139c01180210eda002c39f865702361d7415080eb0b9a1c0a010c72d00321dcc005873f09ce183c3d386170f76008c3ba851d006a195c08d875d0836227c150847f0b86008428b806304a2093c1848154807b00ec045402380321dcc45e874f0ee20ef4396801909fa008c3a7403381e2119a011c719004601a404d402382ca1734445400b8e9e002c3b880230eea091405d860f0fc2212c281876f08fe0ef4361872c804700d41a483950a3a0ef420c80230946128424d815502721bac48c8032804700d428e84190a2e047c09d8719014216bc266400b81621dd4005872d00321dcc27384810ede137c3ae84770eda008c05c400b8eea00643b984e70cae00f40a98703001602ca01ec0190ee6139c30b87bb0f3e1dd430c88010c1e20643d38611056e195c3ef885d08761c0c0bc80b305920a9c031855f04061c640ad813f01ba151c375803d058a2192059c4df0eb902c600c88bd0ee5026e00c809b0ee5023600c87730eba195c03d80ae806b045c01a874f011a1cb405f83bc806b00643b9808d0392059c3ae83c70cae13a43478875016600d410080b082eb00fc3ae416787ca045e3ba83c7048a042600c810881df045c0e8818880ef06dc0d8807700060b7c17380ee82c311ec0374157883601b40c040b18162056a0a9c41b00461db20a1c65700a600643b98429026f13a430887eb02960d7a095c71900321dcc27486110fd6137c3ba847b08f21db417d877106be173426b8703048a1ea2066c47b00321dcc274860f0f4e0d7432b8053019a135c070814b0286252c08dc4df0ee9033600c87730cae038c274860f0c221fac0a780cd06c6296438c40cd84ea109c0168558818b001c00c87730cae00fc274874f0c2e183c3dd87a7103202e406e86eb0326008c39f40b9800e195c27e80cd001611fc05c40af89d2183c062818f015d042634d8504820b0bec013410382f2090410d40f78c36150430787e102ea014c0378503032e15dc09b40b58c1e1f8412287f9104a) (q (ReplayFast.packedGroup 6 0x46003806b000600440828057004e139c30787a70c2e1eec3a5870f0cda05cc075876907220384031878d05e603cc2c98299053a0e1c0548221043e090c05c406b804e19b402b874b0006004408284e70e1e03ac3b481730efe18642a5860f0f4e185c3dd805f0f1a11d417980f3014e164c03780d502620a740408115005a086202fc085011605fc07280330182118c05f402780ba000c008810506e6139c30787e1004e0fec122850308fe017c53685050a061fe424b8189022a03a202fc6c30035009e008810509ce183c3d387e10c221fac1b98057084612cc061808500d609143fc850308fe039414a816b00be0b944658187004e008c07b406b80160414050806b0715015e02b8011088a00f400d40578022000c00580850fe2015c032808b00da039404c808f00e1015e005844501ae181c02b80f1013e02b40a340118022000c0908063811600ae06e823a80230044259806309ca184430b86190bbe1fac29e854b012e030c3c3802b0e1d018e00580030142002c02480010242015c04581ba80571dfc23d866d0eb6058402985470b6200ac2148151026d015600583ad003500460618063005e025c02a80110c21025e0908003006a01960458064806b139430787e10006022c0cd8237047e1fec12c8503017e049c23f80c900ee00d2031c1210006022c032800b0006022c112819b046e1fec12c811f017e049c064806280ef025c005402f828a002a008c5df10361fac3c380110eb6106c4b4836708f600ba036c4450c4500f6303800a8007001c00140298fe2002a004c00b014200f2001c7390006039c3f4873480071ce402e800907f60dcc014800901ce1f441b983fb105a20943fc847f092e119c2328189019a042c00181ab003500a627386170c1e1eec3f08a5b0e66107432c897500da03ba004c73900ee021407384e70c1e1f84416897508fe00a4399800908cd04162e6800a805301dc04284e70c1e1f84416847f01ce25d4222810500521cca082c00b0fe201da072c46708ca00a447e844505f901fe072864e80c3002c146807f0002018203bc7310e72039c324807709ce03a430b860f0f761f844ab815681ff05bc1ff40778956192439c873109660362005c00700ee1c9400581230fd21c8206ec1b10035002e003807700161c92057c119015d002e388800b00d21afc0c2406980d2006a005c00b01ba003c00c40dd8e4a1c6c005871509d218642a5860f0fc218443f580dd084612cc2b080df0ade04640c38111004e158c17d821706be0d9c09a830e801701dc392871101ba139c042860f0fc2002c38f860f0fc2048c4ba400b801611fc281823f011608da07dc04900ad03e6024800100ad0366273860f0fc2185c3dd83a108f6186c2a08157021e092406c81c481bb01dc06e80070c8a1c6c38e872509d2037c30b860f0c321eec3f0854b0ade060206ec077000e139c30787e102421c9406e81230a0611fc01a871081ef09dc1b340f589ae258c016401d90ee01ca002c35706aa185c3dd86110bbe014c00e859b02961f0400240e58af6194a05cc02d0249022e02c80e500e1014605283a6806b119436180a500ad006e06d80dd00ad006603b8007016a022c020803500f2006c046812101b6037402b8165041a0064048805109ae012c05c885280a3005c07a8007024202d40458041006a01e4046805102ca071c0d28019083a19cc4ba8201040618a431385b90be6012c1b284610b5204cc16c826480a307040fa8066806b01dc07a8121003600d40b283bc806b17340584025841208340b1809a8037014427e80f7006a006c00b808501ea03e40fb802481f313f401a80fb088e02140bd81f9037a03e207dc035088e169207cc4fd00cd0096223817b004a132200dc0190036025427e80b50251006e00d807301f202540038041012604d4045808d01f625d4316862f0a96150410b825f03da05bc43b40fb800e02d207cc0f7006a03d42e680768037006c03c80f7006a022c100820300ee01d405080f508ea2464041800700820214035838b01f101ae147820d085a059403540f98126023403d8039104e18a40718821122204f200dc00701ee022c23a8035011601dc00d814d0129006e02080b5040205cc4ba84d70c5216e443f836106be1634131801a81ef108c09040f5811611c404440f3883a12343eb40eb854203aa02cc65b00b100061dc800081e303cc00040e581f20002070c3dd000103761db800081b70ed400040d187660002066c2e9000103261758000814b0b8c0004005800a0292062c7c30b3d03060d98000817f0ec400040bb8112024c4828082817305dc0a540198032273a01cc019007102de00c80da80b7006402d40b580320a5a059c01913f502c600c888a81370064118409580321c32049c0190ef9023600c8668811700643c5408980321e3a042c0190a45020e00c874880f700643b3407980321d6203bc0190e4501ce00c86f480bb006427040478032117201ac0190f09003e00c80730efa001c291800f078e000401a80710e6e03e41d882e308c6034425e40358002017400b400f800e01040078824803f0d34000400f80321d6400b866908be12cc31486270c5a17842dc85790a96000443b83ff07fa1c8c37a812d065a0be40f2806f004e00d42a385b1084610a4137800f0056007c03c8393008e) (ReplayFast.packedGroup 5 0x44402540138022004a010c37309ce18642a588010c1e1f84002801101960084122811900360674009c01301220092010c01110961bc200ac003020a018c02f400d80ba0034273860f0fc200543ad82451441005627386191002001400880d100c2041404d80150dee1c3c3bf874b016e04d401d814f019e02440474015802a004427386191002032c2a5860f0fc2185c3dd801b004100564c38778801b0174002810509ce1864400860f0f4e1f8430b87bb0022000c06580230eb61ba437f811901360634122804d02da20944a580150a0603a41e3800d09aa080c23f80a90156031402c812502620a64063802d00de0e1c39d826105e20e3403b83c48043101c3784005800e04840028020803704d408c821701fd0016001808b0056006c00884e70c22177c40d86190a96183c40c86170f7614f43f5802f000a025c3ad870f0f0e1bdc3bf8769137220bc20d80fd0cbe05c43cc8275010e057a002c003011600ac00d801109ce18442ef881b0c32152c1b9802f0966025c3ad870f0f0e1bdc3bf841b10e204d40b88005080a22841868030805f000c00d808b04760e04036402380060006000808b047606c407d401b800e048400d802189ce18442ef881b0c32152c30787e10c2e1eec00882ef000629340178825048a04041e883cf0a0604d401084b50809006e25980030036060c008808b00aa019427286110c1e186c2ef87eb0f4e150440d80350eb61e1c37b877f08f604d407180ed01ea160411b8103047e071200dc01b0966001c45e8a4c8037001c090818300361e0c526866501b1006e001808101f1004600d802309d218443f5807f000e004445e875b007e1da2008c01b002213a430887eb00fe183c3f087910eae1d944f185ed015d00ce023803d077900860c087828037000c01080330722001c07080db0036026402b807d00e2019c06981ad070e10cc13380848067000c0088021005f001c034865080470344010c021002213a430787e1000e1b6c02d402180460044003805b005e0dcc27386110c2e183c3f587bb0fc21e9c412803300421c143f682450c6d008646583cf004100ce00888bd0ead008e0508022805f008c00880750012011c024804e804700bc0088373000e016c404810109ca037c308860f0c321fac3f087a70a9615bc010c0c3048a140c0118020805f0044001806b005e194403884df070200ca005c2cd00150096012800a81430534005407580ea002a04fc4930015010e021800a813312dc005408f8416002a042c0990015013e027800a81030eb40054071841a002a036c0b100150136026800a80d70284005405782ca002a013c1630015))) (q (ReplayFast.packedGroup 3 0xa3404f83bc8013000c004828d0126002c04f804300f6217c316854b0019004600080030165003e0008003011100360018039003a024a000c011000600340098001001d004e0018018802300340018063003100360018016800b0234001c00709ce183c3f0800d0006299c001800d141d000e006800500b601a4001400580ba0dcc00684e70c32152c400860f0fc200140018825078e0044009801f047e1fa2009c0a500a2267c05f80bd0089004600886f30cca211c00d811900260672006c05d001a139c30c88010c2e1eec308800500220054010866d0dee1e3420e864b12d2004c011848d0fbe1e7c151809c8047) (q (ReplayFast.packedGroup 2 0x1e7c23c8053029616e40088027086609bc1af4009800e000c007809502e6010405a84830146044a000c00100220034004800b00650026003800f0002000c04a81f10022010405a8483001200dc30080ba801b034400180110052020c03a80730126001c001800f066e010405a84830a0618b42a588b68017) (ReplayFast.packedGroup 0 0x12001c001800f000a000403c8041090602d4281862910fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466029 : (runProg 6 (evenMask 217) (s2466029,get4 s2466029 0) p2466029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h45 h51 h52 h58 h59 h61 h62 h64 h91 h105 h110 h122 h123 h125 h190
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u54 := (R (R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64) u190 190)
  have u30 := (R (R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64) u190 190)
  have u5 := Z3893
  have u69 := Z3894
  have u22 := (R u54 (R u30 (R u6 Z1077 6) 30) 54)
  have u94 := (R u30 Z1481 30)
  have u29 := (R u62 (R u32 (R u30 Z1485 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1494 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1497 30) 32) 62)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s2466029 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u27 Z1231 27) 57),(R (R Z2459 u46 46) u64 64),Z3826⟩,⟨(R u71 (R u70 Z344 70) 71),Z1721,(R u51 Z2807 51),(R Z3952 u29 29)⟩,⟨(R u70 Z664 70),(R u110 (R u70 Z1940 70) 110),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4038⟩,⟨(R (R Z950 u91 91) u115 115),(R u123 Z2204 123),Z3550,Z4148⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R u27 Z1347 27) u28 28) u59 59),(R u57 (R u51 Z2503 51) 57),Z3875⟩,⟨Z463,(R u51 Z1754 51),Z2840,Z3973⟩,⟨(R u71 Z723 71),(R u71 Z1999 71),(R (R Z3312 u96 96) u126 126),(R Z4059 u26 26)⟩,⟨Z1002,Z2267,Z3653,Z1002⟩⟩,⟨⟨Z187,(R u32 (R u27 Z1539 27) 32),(R (R u51 Z2620 51) u59 59),Z3905⟩,⟨(R Z526 u91 91),(R (R Z1824 u44 44) u52 52),Z2903,Z3995⟩,⟨Z792,Z2043,Z3339,Z4105⟩,⟨(R u70 Z1086 70),(R (R u110 Z2379 110) u126 126),Z3718,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 Z302 71),Z1640,(R Z2726 u61 61),Z3929⟩,⟨Z575,Z1884,(R u123 (R (R Z3050 u91 91) u115 115) 123),Z4015⟩,⟨Z884,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3390,Z4125⟩,⟨(R u71 Z1152 71),Z2411,Z3778,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1318 u89 89) u94 94) u122 122),(R u110 Z2463 110),Z3835⟩,⟨(R u65 Z396 65),Z1730,Z2815,Z3959⟩,⟨(R u110 (R u70 Z677 70) 110),Z1958,(R u123 Z3242 123),Z4043⟩,⟨(R (R Z976 u28 28) u52 52),Z2251,Z3579,Z4158⟩⟩,⟨⟨Z88,Z1417,(R u54 Z2560 54),Z3883⟩,⟨Z474,Z1768,(R Z2853 u115 115),Z3979⟩,⟨(R u71 Z730 71),(R u71 Z2004 71),Z3317,(R Z4079 u29 29)⟩,⟨Z1032,(R u110 Z2304 110),Z3661,Z1032⟩⟩,⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u14 14) u22 22),(R u32 Z1544 32),Z2687,(R Z3911 u29 29)⟩,⟨(R (R Z550 u28 28) u44 44),Z1839,(R Z2907 u118 118),Z3999⟩,⟨(R u65 Z821 65),Z2054,Z3353,Z4110⟩,⟨Z1110,Z2387,Z3724,Z1110⟩⟩,⟨⟨(R u71 Z310 71),(R u65 Z1673 65),(R (R Z2750 u118 118) u125 125),Z3933⟩,⟨Z579,Z1892,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4021⟩,⟨Z894,(R u110 Z2154 110),Z3417,Z4131⟩,⟨Z1158,Z2418,Z3786,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u27 Z1333 27),(R u110 Z2472 110),Z3859⟩,⟨Z421,Z1741,Z2820,Z3963⟩,⟨(R u7 Z695 7),(R u7 Z1976 7),(R u123 Z3255 123),(R (R Z4049 u26 26) u29 29)⟩,⟨Z988,Z2256,Z3619,Z4164⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1426 u91 91) u96 96),(R (R (R Z2589 u113 113) u118 118) u122 122),Z3895⟩,⟨(R u27 Z490 27),(R Z1796 u115 115),(R Z2858 u115 115),(R Z3983 u26 26)⟩,⟨Z746,Z2019,Z3321,(R Z4083 u29 29)⟩,⟨Z1039,(R (R Z2328 u105 105) u125 125),Z3690,Z1039⟩⟩,⟨⟨(R u70 Z277 70),Z1576,Z2691,Z3918⟩,⟨Z554,Z1848,(R Z2911 u118 118),Z4005⟩,⟨Z849,Z2063,Z3376,Z4115⟩,⟨(R u7 Z1127 7),Z2392,Z3757,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1695,(R u62 (R u54 Z2755 54) 62),Z3940⟩,⟨Z613,Z1905,(R u123 Z3085 123),Z4027⟩,⟨(R u51 Z905 51),(R (R Z2167 u105 105) u122 122),Z3439,(R Z4136 u45 45)⟩,⟨(R u32 Z1181 32),Z2422,Z3792,(R u32 Z1181 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R u27 Z1343 27) u28 28),Z2486,Z3863⟩,⟨Z450,Z1746,Z2830,Z3969⟩,⟨Z709,(R u71 Z1991 71),Z3295,(R (R Z4054 u26 26) u45 45)⟩,⟨Z994,Z2263,Z3641,Z994⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1478 u94 94) u125 125),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3900⟩,⟨Z504,Z1800,Z2890,Z3991⟩,⟨Z772,Z2034,Z3331,(R Z4089 u29 29)⟩,⟨Z1048,(R u110 Z2360 110),Z3710,Z1048⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1585 u91 91) u96 96),(R Z2695 u115 115),(R Z3922 u45 45)⟩,⟨Z567,Z1864,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4009⟩,⟨Z876,(R u57 Z2078 57),Z3384,Z4120⟩,⟨(R u71 Z1142 71),(R Z2406 u45 45),Z3762,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1707,(R u62 (R u54 Z2767 54) 62),Z3945⟩,⟨Z622,(R u54 (R u6 Z1921 6) 54),Z3098,(R Z4032 u26 26)⟩,⟨(R u51 (R u27 Z916 27) 51),(R (R Z2191 u44 44) u59 59),Z3510,Z4142⟩,⟨Z1202,Z2434,Z3817,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 (R u27 Z1232 27) 57),(R (R Z2460 u44 44) u64 64),Z3829⟩,⟨(R u71 (R u70 Z345 70) 71),Z1722,(R u51 Z2811 51),Z3956⟩,⟨(R u110 (R u70 Z668 70) 110),(R u70 Z1944 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4039 u45 45)⟩,⟨Z951,(R u123 Z2215 123),Z3572,Z4149⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u27 Z1348 27) u59 59),Z2541,Z3880⟩,⟨Z466,(R u51 Z1758 51),Z2841,Z3974⟩,⟨(R u71 Z726 71),(R u71 Z2000 71),(R (R Z3313 u96 96) u126 126),(R Z4060 u26 26)⟩,⟨Z1003,Z2268,Z3654,Z1003⟩⟩,⟨⟨Z188,(R u32 (R u27 Z1540 27) 32),Z2684,Z3906⟩,⟨Z527,(R (R Z1825 u44 44) u52 52),Z2904,Z3996⟩,⟨(R u1 Z795 1),Z2045,Z3341,Z4106⟩,⟨(R u70 Z1089 70),(R (R u110 Z2380 110) u126 126),Z3719,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z303 71),(R u1 Z1644 1),Z2742,Z3930⟩,⟨Z576,Z1886,Z3052,(R Z4016 u26 26)⟩,⟨Z886,(R (R Z2141 u44 44) u58 58),Z3412,Z4127⟩,⟨(R u71 Z1153 71),Z2412,Z3780,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1319 u89 89) u122 122),(R u110 Z2464 110),Z3837⟩,⟨(R u65 Z399 65),Z1731,(R u51 Z2817 51),Z3960⟩,⟨Z686,(R u7 Z1965 7),(R u123 Z3244 123),Z4044⟩,⟨(R (R Z977 u28 28) u52 52),Z2253,Z3613,Z4159⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1421,(R (R Z2565 u52 52) u58 58),Z3884⟩,⟨(R u27 Z480 27),Z1773,(R Z2854 u115 115),Z3980⟩,⟨(R u71 Z732 71),Z2005,Z3318,(R Z4080 u29 29)⟩,⟨Z1034,(R u110 Z2306 110),Z3663,Z1034⟩⟩,⟨⟨(R u70 Z271 70),(R u27 Z1552 27),Z2688,(R Z3912 u29 29)⟩,⟨(R (R Z551 u28 28) u44 44),Z1841,(R Z2908 u118 118),Z4000⟩,⟨(R u65 Z824 65),Z2059,Z3372,Z4112⟩,⟨(R u7 Z1118 7),Z2388,Z3750,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z311 71),(R u65 Z1679 65),(R (R (R Z2751 u113 113) u118 118) u125 125),Z3934⟩,⟨(R (R (R (R Z605 u5 5) u14 14) u29 29) u45 45),Z1895,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4023 u45 45)⟩,⟨Z898,(R u110 Z2156 110),Z3422,(R Z4132 u45 45)⟩,⟨Z1163,Z2419,Z3787,Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u27 Z1334 27),(R u110 Z2473 110),Z3860⟩,⟨Z425,Z1742,Z2821,Z3964⟩,⟨(R u7 Z703 7),(R u7 Z1977 7),(R u123 Z3256 123),(R Z4051 u26 26)⟩,⟨Z990,Z2258,Z3620,Z4166⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1468,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3896⟩,⟨(R u27 Z493 27),(R Z1797 u115 115),Z2859,(R Z3984 u26 26)⟩,⟨(R u32 Z749 32),Z2022,Z3324,(R Z4085 u29 29)⟩,⟨Z1041,(R u110 Z2356 110),Z3696,Z1041⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1581 u91 91) u96 96),Z2692,Z3919⟩,⟨Z556,Z1849,(R u57 Z2926 57),Z4006⟩,⟨Z872,(R u57 Z2067 57),Z3378,Z4116⟩,⟨(R u7 Z1129 7),Z2399,Z3758,(R u7 Z1129 7)⟩⟩,⟨⟨Z315,Z1698,(R u62 (R u54 Z2758 54) 62),Z3941⟩,⟨Z616,(R u6 Z1912 6),(R u123 Z3086 123),Z4028⟩,⟨(R u51 (R u27 Z907 27) 51),Z2170,Z3446,(R Z4137 u45 45)⟩,⟨(R Z1186 u22 22),Z2424,Z3803,(R Z1186 u22 22)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 (R u51 Z2490 51) 57),Z3864⟩,⟨Z453,Z1748,Z2834,Z3970⟩,⟨(R u71 Z714 71),(R u71 Z1993 71),Z3296,(R Z4055 u26 26)⟩,⟨Z995,Z2264,Z3642,Z995⟩⟩,⟨⟨Z161,(R (R (R Z1479 u89 89) u94 94) u125 125),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3901⟩,⟨Z513,Z1806,Z2891,Z3992⟩,⟨(R Z786 u96 96),Z2035,Z3333,Z4102⟩,⟨(R Z1051 u69 69),(R u110 Z2362 110),Z3712,(R Z1051 u69 69)⟩⟩,⟨⟨(R u7 Z296 7),(R u32 Z1595 32),(R Z2697 u115 115),Z3924⟩,⟨Z569,(R (R Z1874 u5 5) u45 45),(R u123 (R u121 Z3026 121) 123),Z4010⟩,⟨Z878,(R u57 Z2080 57),Z3385,Z4122⟩,⟨(R u71 Z1144 71),(R Z2408 u45 45),Z3763,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1710,(R u62 (R u54 Z2770 54) 62),Z3946⟩,⟨Z625,(R u54 (R u6 Z1924 6) 54),(R Z3104 u122 122),(R Z4034 u29 29)⟩,⟨Z925,(R (R Z2193 u44 44) u59 59),Z3512,Z4143⟩,⟨(R Z1210 u96 96),Z2435,Z3818,(R Z1210 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1309,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3830⟩,⟨(R u1 Z370 1),Z1725,(R u51 Z2812 51),Z3957⟩,⟨(R u70 Z670 70),(R u110 (R u70 Z1946 70) 110),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4040⟩,⟨(R (R Z973 u28 28) u52 52),(R u123 Z2216 123),Z3575,Z4150⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1415,(R u54 Z2547 54),Z3881⟩,⟨Z469,(R u51 Z1760 51),Z2846,Z3977⟩,⟨(R u71 Z727 71),(R u71 Z2002 71),(R (R Z3314 u96 96) u126 126),(R Z4062 u26 26)⟩,⟨Z1004,Z2269,Z3656,Z1004⟩⟩,⟨⟨Z189,(R u32 (R u27 Z1541 27) 32),Z2685,(R Z3907 u26 26)⟩,⟨Z529,Z1828,Z2905,(R Z3997 u45 45)⟩,⟨(R u1 Z804 1),Z2049,Z3351,Z4108⟩,⟨(R u70 Z1095 70),(R (R u110 Z2381 110) u126 126),Z3721,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z308 71),(R u1 Z1647 1),(R (R (R Z2747 u113 113) u118 118) u125 125),Z3931⟩,⟨Z577,Z1889,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4018 u29 29)⟩,⟨Z889,(R (R Z2142 u46 46) u58 58),Z3413,Z4128⟩,⟨(R u71 Z1155 71),Z2414,Z3782,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1320 u89 89) u94 94) u122 122),Z2466,Z3854⟩,⟨(R u65 Z405 65),Z1733,(R u51 Z2818 51),(R Z3961 u45 45)⟩,⟨(R u7 Z691 7),(R u7 Z1967 7),Z3247,Z4045⟩,⟨Z981,Z2254,Z3614,Z4161⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1422 u91 91) u96 96),Z2583,Z3885⟩,⟨Z481,Z1774,(R Z2855 u115 115),Z3981⟩,⟨Z739,Z2011,Z3319,(R (R Z4081 u29 29) u45 45)⟩,⟨Z1035,(R u110 Z2311 110),Z3665,Z1035⟩⟩,⟨⟨(R u70 Z272 70),(R u27 Z1553 27),Z2689,Z3916⟩,⟨(R (R Z552 u28 28) u44 44),Z1846,(R Z2909 u118 118),Z4001⟩,⟨(R (R Z840 u89 89) u113 113),Z2060,Z3373,Z4113⟩,⟨(R u7 Z1120 7),Z2389,Z3754,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1687 u105 105) u113 113),(R (R Z2752 u113 113) u125 125),Z3937⟩,⟨Z609,(R Z1900 u69 69),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4024⟩,⟨(R u27 Z900 27),Z2158,Z3425,(R Z4133 u45 45)⟩,⟨(R u32 Z1168 32),Z2420,Z3789,(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u27 Z1336 27),(R u110 Z2474 110),Z3861⟩,⟨(R (R Z442 u14 14) u26 26),Z1744,(R u51 Z2823 51),Z3965⟩,⟨(R u7 Z704 7),(R u7 Z1978 7),Z3257,(R Z4052 u26 26)⟩,⟨Z991,Z2260,Z3632,Z991⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1476 u89 89) u94 94) u125 125),(R (R Z2593 u118 118) u122 122),Z3897⟩,⟨Z496,(R Z1798 u115 115),(R u54 Z2862 54),(R Z3987 u29 29)⟩,⟨(R u32 Z758 32),Z2025,Z3327,(R Z4086 u29 29)⟩,⟨Z1043,(R u110 Z2357 110),Z3707,Z1043⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1582 u91 91) u96 96),Z2693,Z3920⟩,⟨Z559,Z1850,(R u57 Z2927 57),Z4007⟩,⟨Z873,(R u57 Z2072 57),Z3380,Z4118⟩,⟨(R u7 Z1130 7),Z2401,Z3759,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1701,(R u62 (R u54 Z2761 54) 62),Z3942⟩,⟨Z618,(R u54 (R u6 Z1915 6) 54),(R u123 Z3087 123),Z4029⟩,⟨(R u51 Z911 51),Z2185,Z3467,(R Z4139 u45 45)⟩,⟨Z1193,Z2430,Z3810,Z1193⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 (R u51 Z2499 51) 57),Z3866⟩,⟨Z457,(R u51 Z1749 51),Z2835,Z3971⟩,⟨(R u71 Z717 71),(R u71 Z1994 71),Z3298,(R Z4056 u26 26)⟩,⟨Z1000,Z2265,Z3645,Z1000⟩⟩,⟨⟨Z163,(R (R Z1480 u89 89) u125 125),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3903⟩,⟨(R Z521 u91 91),(R (R Z1820 u44 44) u52 52),Z2892,Z3993⟩,⟨(R Z789 u96 96),Z2040,Z3335,Z4103⟩,⟨(R Z1053 u69 69),(R u110 Z2366 110),Z3713,(R Z1053 u69 69)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u32 (R u30 Z1601 30) 32),(R Z2698 u115 115),Z3925⟩,⟨Z570,Z1879,(R u123 (R u121 Z3028 121) 123),Z4013⟩,⟨Z880,Z2117,Z3386,(R Z4123 u45 45)⟩,⟨(R u71 Z1146 71),Z2409,Z3775,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1716,(R u54 (R Z2776 u22 22) 54),(R Z3948 u26 26)⟩,⟨(R Z627 u69 69),(R u70 Z1935 70),Z3211,Z4036⟩,⟨(R (R Z948 u91 91) u115 115),(R (R Z2194 u44 44) u59 59),Z3519,Z4144⟩,⟨(R Z1213 u96 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3821,(R Z1213 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1317 u89 89) u94 94) u122 122),(R u110 Z2462 110),Z3833⟩,⟨(R u1 Z376 1),Z1727,(R u51 Z2813 51),Z3958⟩,⟨(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z1949 70) 110),(R (R Z3236 u59 59) u64 64),Z4041⟩,⟨(R (R Z975 u28 28) u52 52),(R Z2218 u105 105),Z3578,Z4152⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1416,Z2551,Z3882⟩,⟨Z472,(R u51 Z1763 51),Z2847,Z3978⟩,⟨(R u71 Z729 71),(R u71 Z2003 71),(R (R Z3316 u96 96) u126 126),(R Z4078 u29 29)⟩,⟨(R (R (R Z1025 u5 5) u22 22) u29 29),Z2273,Z3658,(R (R (R Z1025 u5 5) u22 22) u29 29)⟩⟩,⟨⟨Z190,(R u32 Z1543 32),Z2686,(R Z3908 u26 26)⟩,⟨Z532,Z1837,(R Z2906 u118 118),(R Z3998 u45 45)⟩,⟨(R u1 Z808 1),Z2051,Z3352,Z4109⟩,⟨(R (R Z1105 u94 94) u118 118),Z2382,Z3722,(R (R Z1105 u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z309 71),(R u65 Z1670 65),(R (R (R Z2748 u113 113) u118 118) u125 125),Z3932⟩,⟨Z578,Z1890,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4020⟩,⟨Z892,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3415,Z4129⟩,⟨(R u71 Z1156 71),Z2416,Z3784,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1321 u94 94) u122 122),Z2471,Z3858⟩,⟨(R (R Z417 u89 89) u105 105),Z1736,(R u51 Z2819 51),(R Z3962 u45 45)⟩,⟨(R u7 Z694 7),(R u7 Z1968 7),(R u123 Z3254 123),Z4047⟩,⟨Z985,Z2255,Z3616,Z4162⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1423 u91 91) u96 96),(R (R (R Z2588 u113 113) u118 118) u122 122),Z3886⟩,⟨(R u27 Z484 27),(R Z1795 u115 115),(R Z2857 u115 115),Z3982⟩,⟨(R u32 Z745 32),Z2016,Z3320,(R Z4082 u29 29)⟩,⟨Z1037,Z2317,Z3689,Z1037⟩⟩,⟨⟨(R u70 Z273 70),Z1575,Z2690,Z3917⟩,⟨(R (R Z553 u28 28) u44 44),Z1847,Z2910,Z4002⟩,⟨Z845,Z2061,Z3375,(R Z4114 u45 45)⟩,⟨(R u7 Z1122 7),Z2390,Z3756,(R u7 Z1122 7)⟩⟩,⟨⟨(R u71 Z313 71),Z1693,(R u54 Z2754 54),Z3938⟩,⟨Z612,(R Z1901 u69 69),(R u123 Z3083 123),Z4025⟩,⟨(R u51 Z902 51),(R u110 Z2161 110),Z3437,(R Z4135 u45 45)⟩,⟨(R u32 Z1172 32),Z2421,Z3791,(R u32 Z1172 32)⟩⟩⟩,⟨⟨⟨Z35,(R u27 Z1339 27),(R u110 Z2476 110),Z3862⟩,⟨(R (R Z446 u14 14) u26 26),Z1745,(R u51 Z2824 51),Z3966⟩,⟨(R u7 Z706 7),(R u71 Z1988 71),(R Z3261 u125 125),(R Z4053 u26 26)⟩,⟨Z992,Z2261,Z3633,Z992⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1477 u89 89) u94 94) u125 125),(R u51 Z2607 51),Z3899⟩,⟨Z501,Z1799,(R (R Z2884 u52 52) u64 64),(R Z3988 u29 29)⟩,⟨(R Z761 u14 14),Z2028,Z3328,(R Z4087 u29 29)⟩,⟨Z1045,(R u110 Z2359 110),Z3708,Z1045⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1583 u91 91) u96 96),(R Z2694 u115 115),(R Z3921 u45 45)⟩,⟨Z565,Z1851,(R u57 Z2928 57),Z4008⟩,⟨Z875,(R u57 Z2074 57),Z3382,Z4119⟩,⟨(R u71 Z1139 71),(R Z2404 u45 45),Z3760,(R u71 Z1139 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1704,(R u62 (R u54 Z2764 54) 62),Z3944⟩,⟨Z619,(R u6 Z1918 6),(R u123 Z3088 123),Z4031⟩,⟨(R u51 (R u27 Z913 27) 51),Z2188,Z3470,Z4140⟩,⟨Z1196,Z2433,Z3816,Z1196⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R u27 Z1346 27) u28 28) u59 59),(R u57 (R u51 Z2502 51) 57),Z3868⟩,⟨Z459,(R u51 Z1752 51),Z2836,Z3972⟩,⟨(R u71 Z720 71),(R u71 Z1997 71),Z3307,(R Z4058 u26 26)⟩,⟨Z1001,Z2266,Z3652,Z1001⟩⟩,⟨⟨Z164,Z1534,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3904⟩,⟨(R Z525 u91 91),(R (R Z1823 u44 44) u52 52),Z2902,Z3994⟩,⟨(R Z790 u96 96),Z2042,Z3337,(R Z4104 u45 45)⟩,⟨(R Z1056 u69 69),(R u110 Z2368 110),Z3716,(R Z1056 u69 69)⟩⟩,⟨⟨(R u71 Z301 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2700,Z3926⟩,⟨Z574,Z1881,(R u123 (R u121 Z3037 121) 123),Z4014⟩,⟨Z882,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3388,Z4124⟩,⟨(R u71 Z1150 71),Z2410,Z3776,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1718,Z2806,(R Z3951 u29 29)⟩,⟨(R Z628 u69 69),(R u70 Z1938 70),Z3231,Z4037⟩,⟨(R (R Z949 u91 91) u115 115),(R (R Z2195 u44 44) u59 59),Z3546,Z4146⟩,⟨(R Z1214 u96 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3823,(R Z1214 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466029 ok2466029)
