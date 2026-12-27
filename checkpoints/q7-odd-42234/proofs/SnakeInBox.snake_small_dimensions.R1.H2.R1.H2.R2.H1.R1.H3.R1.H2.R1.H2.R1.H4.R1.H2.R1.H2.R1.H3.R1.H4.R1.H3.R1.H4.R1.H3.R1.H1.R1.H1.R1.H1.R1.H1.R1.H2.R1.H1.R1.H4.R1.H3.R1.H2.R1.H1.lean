import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2461843 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 55528357404707) (lf 123159932829786) (lf 55528357404707) (lf 55528357404707)) (lf 16980091067) (lf 52233044189267)) (node (node (lf 253969) (lf 3293509) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 6644342851) (lf 53332690051153)) (node (node (lf 117110136316053) (lf 1187847) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 58829979639883) (lf 1071986469458690250)) (node (node (lf 4093878293) (lf 119856968712216) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 123709085573325) (lf 17114800375))) (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 138554169589866) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 122060489179290)) (node (node (lf 1695903) (lf 3277139) (lf 1695903) (lf 1695903)) (lf 7315267629) (lf 46734412161093) (lf 1153045214564909216)) (node (node (lf 12282224791) (lf 14630469639) (lf 12282224791) (lf 12282224791)) (lf 12550824099) (lf 1679437) (lf 7315693613)) (node (node (lf 4228112411) (lf 136350717116456) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 51132995510293) (lf 9445854497302006923448))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (lf 819750800901554310) (lf 105015911309487) (lf 68725718556701)) (node (node (lf 5570207763) (lf 1106053) (lf 5570207763) (lf 5570207763)) (lf 3288719403) (lf 1630279) (lf 59930162520133)) (node (node (lf 7969714099905612644488) (lf 11274616849) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740197) (lf 1062963875027697860) (lf 909391)) (node (node (lf 53328528777241) (lf 116560447045686) (lf 53328528777241) (lf 53328528777241)) (lf 34638576050203) (lf 16577716423) (lf 8523726942))) (node (node (node (lf 630801) (lf 3244337) (lf 630801) (lf 630801)) (lf 128104984289417) (lf 12685025441) (lf 140202833862875)) (node (node (lf 29139004465171) (lf 14228168788) (lf 29139004465171) (lf 29139004465171)) (lf 12819226795) (lf 128106595147973) (lf 1925227)) (node (node (lf 120409073885339) (lf 819217) (lf 120409073885339) (lf 120409073885339)) (lf 252231819058266134) (lf 14966972619) (lf 1144045712696787118)) (node (node (lf 3422871587) (lf 139650460008506) (lf 3422871587) (lf 3422871587)) (lf 846779546229620890) (lf 15101272217) (lf 1148553160883421374)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 55528894308389) (lf 138553095848026) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 52232909905995)) (node (node (lf 385031) (lf 3227975) (lf 385031) (lf 385031)) (lf 129204361715875) (lf 13356277955) (lf 53332622934096)) (node (node (lf 7822230220957683957892) (lf 10201653272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405347) (lf 120410416455883) (lf 1071985919098699946)) (node (node (lf 10805813403) (lf 136349643374616) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 1008921229322190992) (lf 17114783927))) (node (node (node (lf 73733) (lf 3326223) (lf 73733) (lf 73733)) (node (lf 3691323431) (lf 139654889193596) (lf 3691323431) (lf 3691323431)) (lf 69823216672815) (lf 53332555816989)) (node (node (lf 139273) (lf 3342685) (lf 139273) (lf 139273)) (lf 11879686315) (lf 97926090784102505085681668) (lf 1859683)) (node (node (lf 252219172996694036) (lf 819207) (lf 252219172996694036) (lf 252219172996694036)) (lf 31339638579221) (lf 5436448837) (lf 68726792429613)) (node (node (lf 3468267126628559306774) (lf 102266661453876) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136901614280857) (lf 50583239688212) (lf 8389492796))) (node (node (node (lf 1630343) (lf 3195173) (lf 1630343) (lf 1630343)) (lf 2066251531580122365960) (lf 140200551866527) (lf 1826911)) (node (node (lf 5570256915) (lf 10200743941) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 13490512067) (lf 59380406698052)) (node (node (lf 7969822190145161560200) (lf 12214255633) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571364) (lf 6376005711) (lf 8523735147)) (node (node (lf 123705863954585) (lf 128655075131446) (lf 123705863954585) (lf 123705863954585)) (lf 270248416591036442) (lf 135254830153926) (lf 141304358953199))) (node (node (node (lf 630829) (lf 3178813) (lf 630829) (lf 630829)) (lf 8560118005452542083208) (lf 17248493729) (lf 15101321375)) (node (node (lf 46731190542357) (lf 15033475168) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 128107132035269) (lf 61030076801067)) (node (node (lf 120409073868947) (lf 16643981329) (lf 120409073868947) (lf 120409073868947)) (lf 135801968320663) (lf 16040845519) (lf 7382859824)) (node (node (lf 3615787041520735256611) (lf 13422592072) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 33539064504349) (lf 123709622493385) (lf 141304358969569)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326217) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 136354475212896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 16980091061) (lf 414381199000682522)) (node (node (lf 9961593105864873607174) (lf 3244363) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 15235342531) (lf 53332488618016)) (node (node (lf 10256524826167014998022) (lf 12080701492) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 92484965266054652776169490) (lf 129207314784459) (lf 7315742765)) (node (node (lf 12684894365) (lf 100066832859176) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 5704933395) (lf 141303956185305))) (node (node (node (lf 1122437) (lf 3162391) (lf 1122437) (lf 1122437)) (lf 88858040197222780681601030) (lf 12819325103) (lf 68725718605901)) (node (node (lf 1187977) (lf 3342687) (lf 1187977) (lf 1187977)) (lf 11879686309) (lf 117111478853827) (lf 6778806307)) (node (node (lf 88520954929301) (lf 16643981319) (lf 88520954929301) (lf 88520954929301)) (lf 33538930286629) (lf 7315497029) (lf 138554371817644)) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (lf 136901614182553) (lf 14497259668) (lf 17181941996))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 252227970163572744) (lf 12819341497) (lf 69825498701903)) (node (node (lf 12013707411) (lf 12080021509) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 1646665) (lf 7382777926)) (node (node (lf 50031738707987) (lf 13422362641) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 6375989319) (lf 69826438324271)) (node (node (lf 15100813465) (lf 109963645616186) (lf 15100813465) (lf 15100813465)) (lf 103916399583387) (lf 1108007568620961942) (lf 141304358756543))) (node (node (node (lf 1679505) (lf 3211583) (lf 1679505) (lf 1679505)) (lf 58827831877675) (lf 1153025970829459616) (lf 17114587355)) (node (node (lf 86321931657363) (lf 15704563818) (lf 86321931657363) (lf 86321931657363)) (lf 3288703017) (lf 8560262142083443769540) (lf 131407546245347)) (node (node (lf 1286173) (lf 17046683665) (lf 1286173) (lf 1286173)) (lf 9076626847213796245654) (lf 5436465225) (lf 811091)) (node (node (lf 11476983971) (lf 139651399532616) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 119311307448473) (lf 17249050873)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 16643981412) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 122060489179290)) (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (lf 4094009387) (lf 55530236715075) (lf 123710025113761)) (node (node (lf 10671562903) (lf 13422362631) (lf 10671562903) (lf 10671562903)) (lf 12148170899) (lf 129207314768067) (lf 68726792478797)) (node (node (lf 2214846487) (lf 119858042454056) (lf 2214846487) (lf 2214846487)) (lf 101717107875993) (lf 1744981) (lf 1153058410315186392))) (node (node (node (lf 1105927) (lf 3162395) (lf 1105927) (lf 1105927)) (lf 100617059360931) (lf 12819292319) (lf 53332555767837)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 918844288368394372) (lf 7181459523)) (node (node (lf 119307817394327) (lf 17046683655) (lf 119307817394327) (lf 119307817394327)) (lf 270246767524986900) (lf 15906480331) (lf 909419)) (node (node (lf 14966841503) (lf 138550545711156) (lf 14966841503) (lf 14966841503)) (lf 34638710399003) (lf 16577716441) (lf 16980476092))) (node (node (node (lf 7379382255801213173892) (lf 3244331) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104984289447) (lf 17248542897) (lf 12913153249393756454942)) (node (node (lf 801725406134829203) (lf 12482723845) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879702695) (lf 40136872591368) (lf 136904835670185)) (node (node (lf 102815008792731) (lf 14630469649) (lf 102815008792731) (lf 102815008792731)) (lf 30239992635415) (lf 14027448519) (lf 140203773485231)) (node (node (lf 2885984291) (lf 12483067962) (lf 2885984291) (lf 2885984291)) (lf 102816351084699) (lf 16711885013) (lf 1153061708850118878))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (lf 10994736874783114616866) (lf 1597507) (lf 17114587343)) (node (node (lf 117108525670547) (lf 16912523388) (lf 117108525670547) (lf 117108525670547)) (lf 11879686313) (lf 8560262142083443769480) (lf 130307900137643)) (node (node (lf 6241361947) (lf 100065759117336) (lf 6241361947) (lf 6241361947)) (lf 31339772813353) (lf 6510223437) (lf 2023651)) (node (node (lf 8338730055520019054755) (lf 128657088397396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11658900734476825231388) (lf 136904298930329) (lf 3162371))))) (node (node (node (node (node (lf 548869) (lf 3260675) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 14630551642) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 52233044189259)) (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (lf 129204227498147) (lf 5033746499) (lf 53332690051105)) (node (node (lf 117110136348821) (lf 1105937) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 58829979607107) (lf 1071986469458690218)) (node (node (lf 6241361941) (lf 123155503644696) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 123709085573321) (lf 2040055))) (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 139653681234026) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 53332555817045)) (node (node (lf 1695919) (lf 3178845) (lf 1695919) (lf 1695919)) (lf 4094009381) (lf 55530505183301) (lf 1153045214564843680)) (node (node (lf 6715326495144419672198) (lf 14630838362) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824083) (lf 5167996997) (lf 8389501005)) (node (node (lf 6375596059) (lf 138549740404776) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 50583239802948) (lf 2072701))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 105015911309471) (lf 105180088500219139439820828)) (node (node (lf 1812127763) (lf 1187845) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 4899528771) (lf 59930162520101)) (node (node (lf 7969822190145161576596) (lf 11275477032) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996995733) (lf 1695823) (lf 909359)) (node (node (lf 10625473221738958618640) (lf 119858981978166) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 279256166205636650) (lf 14966907031) (lf 8523726910))) (node (node (node (lf 368645) (lf 3309873) (lf 368645) (lf 368645)) (lf 6789194545579406164104) (lf 17248526513) (lf 123710025195679)) (node (node (lf 46731190509587) (lf 14630469637) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 128107132035271) (lf 61030211084331)) (node (node (lf 102815008776339) (lf 1187940) (lf 102815008776339) (lf 102815008776339)) (lf 279253966913847318) (lf 16040714443) (lf 139654017433774)) (node (node (lf 6644097059) (lf 116561655005256) (lf 6644097059) (lf 6644097059)) (lf 855786745484361882) (lf 16711885001) (lf 141304359002361)))) (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 139652607492186) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 423388948615282762)) (node (node (lf 647175) (lf 3342663) (lf 647175) (lf 647175)) (lf 129205167055019) (lf 13624713411) (lf 53332622934048)) (node (node (lf 1237015) (lf 11274616839) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 129206509478091) (lf 1941613)) (node (node (lf 10537361557) (lf 138548666662936) (lf 10537361557) (lf 10537361557)) (lf 12416639157) (lf 1008921229187940496) (lf 2023607))) (node (node (node (lf 172037) (lf 3195157) (lf 172037) (lf 172037)) (lf 3154436131) (lf 69823216672799) (lf 51133398294605)) (node (node (lf 270353) (lf 3211615) (lf 270353) (lf 270353)) (lf 11611234469) (lf 97926681079912863791333380) (lf 827491)) (node (node (lf 252215324504653832) (lf 1106020) (lf 252215324504653832) (lf 252215324504653832)) (lf 33538661834789) (lf 6241787981) (lf 139104127639757)) (node (node (lf 10805829787) (lf 109963242962996) (lf 10805829787) (lf 10805829787)) (lf 12416524441) (lf 119311307415701) (lf 8389361724))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (lf 252227970163589156) (lf 140200551833775) (lf 53332690034767)) (node (node (lf 3025491222364862709779) (lf 10201636888) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243499) (lf 13893181639) (lf 59380406698020)) (node (node (lf 1269787) (lf 12215001142) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 7449747535) (lf 7449960527)) (node (node (lf 15100813471) (lf 136351656640566) (lf 15100813471) (lf 15100813471)) (lf 279255615845777434) (lf 122060287819926) (lf 141304358953183))) (node (node (node (lf 9887797121271134814212) (lf 3195197) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034123400) (lf 17248428193) (lf 140202833862863)) (node (node (lf 46732801155093) (lf 819205) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 128107668906181) (lf 495455339820105802)) (node (node (lf 837756402579759250) (lf 16644186232) (lf 837756402579759250) (lf 837756402579759250)) (lf 7010591510958326464662) (lf 8781650092566125297862) (lf 60480387940400)) (node (node (lf 11208532131) (lf 128656283091016) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 136904298930389) (lf 17249067257)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 138553498501216) (lf 95119098552483) (lf 95119098552483)) (lf 16980091053) (lf 423388398255423514)) (node (node (lf 1302673) (lf 3260747) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 1017924579749298371) (lf 123710025179345)) (node (node (lf 10256632915856606773254) (lf 12214255623) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12282405043) (lf 120410416439491) (lf 68726792478821)) (node (node (lf 12684861589) (lf 102265856147496) (lf 12684861589) (lf 12684861589)) (lf 12416639145) (lf 6107586627) (lf 141303956185273))) (node (node (node (lf 1220741) (lf 3211543) (lf 1220741) (lf 1220741)) (lf 96218610196643) (lf 12819325087) (lf 68725718605853)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (lf 12685025453) (lf 117111747289283) (lf 876643)) (node (node (lf 84122774184073) (lf 16644104312) (lf 84122774184073) (lf 84122774184073)) (lf 31339638464533) (lf 7315628109) (lf 130307833036972)) (node (node (lf 14966579355) (lf 12080414772) (lf 14966579355) (lf 14966579355)) (lf 9150418326558640242840) (lf 118761551593620) (lf 140754468831420))) (node (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318121824421) (lf 17248542909) (lf 69825498701855)) (node (node (lf 10403111059) (lf 12080685108) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 44535120453701) (lf 7382777894)) (node (node (lf 10404224882845128286226) (lf 13422960712) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 7449731143) (lf 8523735119)) (node (node (lf 8264866511433774596240) (lf 116560715481146) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911276715) (lf 135254830006422) (lf 140204310388959))) (node (node (node (lf 1286277) (lf 3244351) (lf 1286277) (lf 1286277)) (lf 58827831894059) (lf 1153025970829394080) (lf 14967070879)) (node (node (lf 99516071190675) (lf 16643981317) (lf 99516071190675) (lf 99516071190675)) (lf 11215841098488869093392) (lf 7969930299079227113608) (lf 131407546245291)) (node (node (lf 2214830107) (lf 17046839422) (lf 2214830107) (lf 2214830107)) (lf 9076653869361651826838) (lf 6510223439) (lf 811059)) (node (node (lf 12013854883) (lf 119860995244116) (lf 12013854883) (lf 12013854883)) (lf 68723570810909) (lf 136903762026649) (lf 17249050849)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 774711505958748292) (lf 16912449636) (lf 774711505958748292) (lf 774711505958748292)) (lf 9298010295745849426076) (lf 14899962010)) (node (node (lf 1433735) (lf 3211601) (lf 1433735) (lf 1433735)) (lf 7315234859) (lf 46734412128323) (lf 141302345490593)) (node (node (lf 12282175639) (lf 13422878792) (lf 12282175639) (lf 12282175639)) (lf 12550856883) (lf 981897982156300482) (lf 68726792478765)) (node (node (lf 4228128799) (lf 123156577386536) (lf 4228128799) (lf 4228128799)) (lf 136901614297257) (lf 51132995625029) (lf 1153058410315186360))) (node (node (node (lf 73735) (lf 3195163) (lf 73735) (lf 73735)) (lf 783718705347707014) (lf 17114325175) (lf 68725987057741)) (node (node (lf 1543675923) (lf 57349) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 954873085387358340) (lf 15772442819)) (node (node (lf 88520954912905) (lf 17046757502) (lf 88520954912905) (lf 88520954912905)) (lf 252230719546621972) (lf 14027432133) (lf 8523735147)) (node (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 14967054487) (lf 140754468831420))) (node (node (node (lf 7379454313395251101828) (lf 3309867) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128105521160359) (lf 17248542881) (lf 12913288357382577569822)) (node (node (lf 1220629) (lf 12483338298) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 43985364631560) (lf 16644907208)) (node (node (lf 120407194837147) (lf 14630920282) (lf 120407194837147) (lf 120407194837147)) (lf 34638307581975) (lf 14966989007) (lf 139654017663182)) (node (node (lf 3422855203) (lf 128655343566906) (lf 3422855203) (lf 3422855203)) (lf 855787295844221098) (lf 14564368537) (lf 1153061708850118846))) (node (node (node (lf 1679517) (lf 3178821) (lf 1679517) (lf 1679517)) (lf 10994736881380318609451) (lf 4765294659) (lf 17114587295)) (node (node (lf 117110136283283) (lf 17046683653) (lf 117110136283283) (lf 117110136283283)) (lf 797232803100295312) (lf 8560262142083443753096) (lf 131407411962027)) (node (node (lf 2214830101) (lf 102264782405656) (lf 2214830101) (lf 2214830101)) (lf 31339772813337) (lf 6510223433) (lf 2023603)) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (lf 12685107381) (lf 136903761928345) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 128657491050586) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 52233044189211)) (node (node (lf 647185) (lf 3162439) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 5570617411) (lf 53332689952801)) (node (node (lf 6641530511650192507012) (lf 1187975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 12175256455500821782594) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 10201366552) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 123709085556937) (lf 16712130743))) (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 138555109113976) (lf 2751782947) (lf 2751782947)) (lf 69823216705583) (lf 53332555817037)) (node (node (lf 927837191354318982) (lf 3195229) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234853) (lf 55531042054213) (lf 9445746397715736690848)) (node (node (lf 1253401) (lf 15033171975) (lf 1253401) (lf 1253401)) (lf 6863008549520194945170) (lf 6241755211) (lf 8389500973)) (node (node (lf 6375596055) (lf 139649252048936) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 50583239802900) (lf 68726792364093))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (lf 26940786663461) (lf 140200551866551) (lf 105181121531399715726917660)) (node (node (lf 5570224147) (lf 1089553) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 5302198343) (lf 55531981545509)) (node (node (lf 7969822186296669536392) (lf 12080021521) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 5436465227) (lf 8523735119)) (node (node (lf 10625756950164884652048) (lf 123157516910646) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 279256166205636634) (lf 16577716375) (lf 8523595838))) (node (node (node (lf 368669) (lf 3326257) (lf 368669) (lf 368669)) (lf 8560118009301034123428) (lf 17248526497) (lf 15101321423)) (node (node (lf 46732801122323) (lf 14630821978) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 128107668906183) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 15704342545) (lf 120407194820755) (lf 120407194820755)) (lf 279253416822489110) (lf 14966972615) (lf 7449976913)) (node (node (lf 3422904355) (lf 119860189937736) (lf 3422904355) (lf 3422904355)) (lf 1548349) (lf 14564270233) (lf 141304359002337)))) (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 15033204832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12685058221) (lf 423388948615282714)) (node (node (lf 385055) (lf 3162443) (lf 385055) (lf 385055)) (lf 129205167022243) (lf 15235326147) (lf 436900847076114464)) (node (node (lf 30238247673875) (lf 11275395112) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 120410282221763) (lf 7315742821)) (node (node (lf 12684861595) (lf 139648178307096) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 6107603027) (lf 2039929))) (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (lf 3691307043) (lf 11732412989545260630046) (lf 68725718605909)) (node (node (lf 401425) (lf 3277151) (lf 401425) (lf 401425)) (lf 12684992683) (lf 97926681115943859833552900) (lf 7181475939)) (node (node (lf 252219172996694024) (lf 15704342535) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538661834773) (lf 7315529805) (lf 139104127639725)) (node (node (lf 10805829783) (lf 116560312827956) (lf 10805829783) (lf 10805829783)) (lf 16711622825) (lf 14497259716) (lf 68726725247036))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (lf 252224121671548936) (lf 140200551833759) (lf 69825498701915)) (node (node (lf 10134659219) (lf 11274616837) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 13893165251) (lf 55531914428452)) (node (node (lf 50031738724379) (lf 12482723857) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 6375989323) (lf 7449960495)) (node (node (lf 10805813401) (lf 138550679928886) (lf 10805813401) (lf 10805813401)) (lf 105016045559963) (lf 135254830153878) (lf 141304358887647))) (node (node (node (lf 1286289) (lf 3277117) (lf 1286289) (lf 1286289)) (lf 8560118009301034107016) (lf 855787295642878112) (lf 140202833862815)) (node (node (lf 46732801187861) (lf 1089636) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 128107668971721) (lf 495455339820105770)) (node (node (lf 981871590655615122) (lf 16912449553) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653869361651925158) (lf 1712209) (lf 7382630448)) (node (node (lf 11476967587) (lf 136352864600136) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 123709622493337) (lf 17249067233)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 139653010145376) (lf 99517145063587) (lf 99517145063587)) (lf 16980091037) (lf 122610245001371)) (node (node (lf 1433745) (lf 3293515) (lf 1433745) (lf 1433745)) (lf 3288703019) (lf 1613893) (lf 141302345490649)) (node (node (lf 10268893331) (lf 12214919222) (lf 10268893331) (lf 10268893331)) (lf 12550840499) (lf 129206509461699) (lf 59930565189709)) (node (node (lf 846764701413228692) (lf 109962437656616) (lf 846764701413228692) (lf 846764701413228692)) (lf 12416639129) (lf 6107586579) (lf 141303956054201))) (node (node (node (lf 1351813) (lf 3227927) (lf 1351813) (lf 1351813)) (lf 100616656707747) (lf 17114325179) (lf 53332555767885)) (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (lf 15906250925) (lf 117111747322053) (lf 811075)) (node (node (lf 101715094462613) (lf 16912449543) (lf 101715094462613) (lf 101715094462613)) (lf 33538661720085) (lf 14027432139) (lf 138554371571884)) (node (node (lf 12819095703) (lf 128654940913716) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 14295793812) (lf 17181941948))) (node (node (node (lf 110512261243017) (lf 3162411) (lf 110512261243017) (lf 110512261243017)) (lf 128104447402149) (lf 12819308705) (lf 69825364451407)) (node (node (lf 12013723795) (lf 12214255621) (lf 12013723795) (lf 12013723795)) (lf 4058562945784431853606) (lf 44535120437257) (lf 6577242150)) (node (node (lf 10404368998033204142098) (lf 14227767313) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930791) (lf 7449862223) (lf 8523735087)) (node (node (lf 1335331) (lf 119859250413626) (lf 1335331) (lf 1335331)) (lf 105015911276699) (lf 15101272277) (lf 140204310388927))) (node (node (node (lf 1417349) (lf 3277119) (lf 1417349) (lf 1417349)) (lf 58827831861283) (lf 1153025970560958624) (lf 140202699612367)) (node (node (lf 117108257235091) (lf 16644087928) (lf 117108257235091) (lf 117108257235091)) (lf 11879702701) (lf 8560226109437932765320) (lf 130307900334283)) (node (node (lf 1946378261) (lf 92369177608216) (lf 1946378261) (lf 1946378261)) (lf 9076653868811560468630) (lf 53331750395977) (lf 679987)) (node (node (lf 15235080355) (lf 123159530176596) (lf 15235080355) (lf 15235080355)) (lf 11658617006051033448476) (lf 136904298930377) (lf 17249018081)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 17046683748) (lf 810742502000967812) (lf 810742502000967812)) (lf 1564735) (lf 122060489179290)) (node (node (lf 1695879) (lf 3342673) (lf 1695879) (lf 1695879)) (lf 3288703013) (lf 55530505150531) (lf 1153045214564909264)) (node (node (lf 10671546515) (lf 14227767303) (lf 10671546515) (lf 10671546515)) (lf 12282388643) (lf 1053955576194228418) (lf 8389501029)) (node (node (lf 6375612447) (lf 11275108392) (lf 6375612447) (lf 6375612447)) (lf 136901614297241) (lf 51132995624981) (lf 1153058410315055288))) (node (node (node (lf 188423) (lf 3244315) (lf 188423) (lf 188423)) (lf 819747502366670982) (lf 17114325167) (lf 68725987057693)) (node (node (lf 1812111379) (lf 1105925) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486564) (lf 954875284410613892) (lf 15772442787)) (node (node (lf 119307817394325) (lf 10200743953) (lf 119307817394325) (lf 119307817394325)) (lf 270245118056103956) (lf 15906513101) (lf 7449960527)) (node (node (lf 53328528793629) (lf 102266795671606) (lf 53328528793629) (lf 53328528793629)) (lf 34638576115755) (lf 16577667271) (lf 2089087))) (node (node (node (lf 237585) (lf 3178801) (lf 237585) (lf 237585)) (lf 128104984289445) (lf 12685090977) (lf 15101321435)) (node (node (lf 29138736029715) (lf 13422862408) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 43985364615176) (lf 16644907176)) (node (node (lf 102814874558611) (lf 15033171985) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913945638) (lf 16040730831) (lf 139654017663150)) (node (node (lf 6644080675) (lf 136351925076026) (lf 6644080675) (lf 6644080675)) (lf 855787295844221082) (lf 15101272265) (lf 1153061708849987774))) (node (node (node (lf 1679533) (lf 3195205) (lf 1679533) (lf 1679533)) (lf 102816082665643) (lf 5033730115) (lf 9371954918371161129118)) (node (node (lf 99516339658901) (lf 17046741118) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 1663051) (lf 131407411765419)) (node (node (lf 4093911069) (lf 109961363914776) (lf 4093911069) (lf 4093911069)) (lf 66524279136309) (lf 101553310987325458780586000) (lf 1859763)) (node (node (lf 29139809902627) (lf 138552693194836) (lf 29139809902627) (lf 29139809902627)) (lf 12685107373) (lf 9150593986187708924056) (lf 3195139))))) (node (node (node (node (node (lf 286727) (lf 3326211) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 136354072559706) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 51133398278171)) (node (node (lf 253959) (lf 3211591) (lf 253959) (lf 253959)) (lf 102816082649251) (lf 6644359235) (lf 53332555735073)) (node (node (lf 7822122132367603810436) (lf 10200743943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959873587) (lf 12175328513094859710530) (lf 1062978719843958954)) (node (node (lf 3394471143134332141588) (lf 128653061865496) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 66524279119897) (lf 941365585509941392) (lf 2089207))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 139654620758136) (lf 3154452519) (lf 3154452519)) (lf 69823216705567) (lf 68725987057755)) (node (node (lf 1187857) (lf 3277149) (lf 1187857) (lf 1187857)) (lf 7315365933) (lf 55531042086981) (lf 1153045214162190496)) (node (node (lf 18143619768329) (lf 15033491552) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 7315497035) (lf 68726792429645)) (node (node (lf 6375858207) (lf 100067638165556) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 46734747664404) (lf 8389492828))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (lf 26940786647049) (lf 140200551866543) (lf 105181121517887267174711324)) (node (node (lf 3422773267) (lf 1187973) (lf 3422773267) (lf 3422773267)) (lf 7449485359) (lf 12027628456416746422278) (lf 59930162274341)) (node (node (lf 7969822190145161576584) (lf 12080783412) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 6936804533563976614036) (lf 5436465223) (lf 8523735087)) (node (node (lf 10805829785) (lf 12214632502) (lf 10805829785) (lf 10805829785)) (lf 279256166205571098) (lf 16577519767) (lf 69826371108926))) (node (node (node (lf 630813) (lf 3277107) (lf 630813) (lf 630813)) (lf 8560081976655523119240) (lf 17248493745) (lf 17114603743)) (node (node (lf 29139004497941) (lf 15033171973) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 128106595147913) (lf 61030076801099)) (node (node (lf 120409073901723) (lf 15704662122) (lf 120409073901723) (lf 120409073901723)) (lf 105015642742935) (lf 16040714439) (lf 7382859856)) (node (node (lf 6644129827) (lf 123158724870216) (lf 6644129827) (lf 6644129827)) (lf 33539064504365) (lf 16711884953) (lf 17249067261)))) (node (node (node (node (lf 548899) (lf 3227913) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 128657893703776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685058205) (lf 423388948615217178)) (node (node (lf 647215) (lf 3195211) (lf 647215) (lf 647215)) (lf 837765199746654370) (lf 13624729795) (lf 53332622835744)) (node (node (lf 30238650343447) (lf 12080021511) (lf 30238650343447) (lf 30238650343447)) (lf 3959840787) (lf 129206375243971) (lf 8389501035)) (node (node (lf 10805813397) (lf 98967321215016) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 5704933443) (lf 136905775456473))) (node (node (node (lf 565253) (lf 3277077) (lf 565253) (lf 565253)) (lf 3691372583) (lf 12819325111) (lf 51133398294557)) (node (node (lf 663569) (lf 3318163) (lf 663569) (lf 663569)) (lf 15906218155) (lf 112713432342723) (lf 6778806339)) (node (node (lf 252219172996677640) (lf 15704580202) (lf 252219172996677640) (lf 252219172996677640)) (lf 29140480991253) (lf 6241755205) (lf 138554371817676)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (lf 16711622809) (lf 118761551593620) (lf 68726725247036))) (node (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 252227970163589128) (lf 9371806279240076607646) (lf 53332690034719)) (node (node (lf 10403094675) (lf 11275378728) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 927851487757353094) (lf 59380406452260)) (node (node (lf 50031738740763) (lf 12483436602) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 7449731147) (lf 69826438324303)) (node (node (lf 15100813469) (lf 139650191573046) (lf 15100813469) (lf 15100813469)) (lf 103916399648939) (lf 135254427353238) (lf 141304358887615))) (node (node (node (lf 1417361) (lf 3309885) (lf 1417361) (lf 1417361)) (lf 1400875) (lf 1153025970829459632) (lf 14967070927)) (node (node (lf 83418980732527781374738436) (lf 15704342533) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719401) (lf 128107668906121) (lf 495454789460115498)) (node (node (lf 981886983952629915) (lf 16912621692) (lf 981886983952629915) (lf 981886983952629915)) (lf 9076653869361651925142) (lf 53331750412361) (lf 7248412720)) (node (node (lf 15235063971) (lf 138551887888456) (lf 15235063971) (lf 15235063971)) (lf 68723570860061) (lf 136903762026697) (lf 141304224751841)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 15704342628) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 14899962058)) (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (lf 3020251173) (lf 46734143692867) (lf 141302345490641)) (node (node (lf 100615985504407) (lf 12483354682) (lf 100615985504407) (lf 100615985504407)) (lf 12148170915) (lf 129207314800843) (lf 59930565189677)) (node (node (lf 1302559) (lf 116559507521576) (lf 1302559) (lf 1302559)) (lf 16711622839) (lf 12470404363979179180050) (lf 136904835801273))) (node (node (node (lf 1613957) (lf 3277079) (lf 1613957) (lf 1613957)) (lf 100617059377319) (lf 12819292335) (lf 68725987057749)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (lf 12684992677) (lf 7822338331541218279556) (lf 811043)) (node (node (lf 88520954929289) (lf 16912539772) (lf 88520954929289) (lf 88520954929289)) (lf 270246767524986916) (lf 13758980293) (lf 1957999)) (node (node (lf 14966579351) (lf 136351522422836) (lf 14966579351) (lf 14966579351)) (lf 34638710399019) (lf 118761551593620) (lf 140754468831420))) (node (node (node (lf 6198790635083801870468) (lf 3195179) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716705222823) (lf 17248542905) (lf 69825364451359)) (node (node (lf 12013756563) (lf 12214902838) (lf 12013756563) (lf 12013756563)) (lf 11879702699) (lf 43985364631620) (lf 7382548518)) (node (node (lf 10404369013426501156891) (lf 14228267092) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638307680295) (lf 14027448523) (lf 140203773485263)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 14564368585) (lf 140203773386943))) (node (node (node (lf 1679493) (lf 3309887) (lf 1679493) (lf 1679493)) (lf 10994520702001000833058) (lf 1153024871049330848) (lf 140202699612319)) (node (node (lf 99516339626131) (lf 16912449541) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 8560262138234951729288) (lf 130307900334251)) (node (node (lf 4093878299) (lf 98966247473176) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 5436448841) (lf 6577340466)) (node (node (lf 15235113123) (lf 14227898452) (lf 15235113123) (lf 15235113123)) (lf 11658900734477227884572) (lf 123709622395033) (lf 1157564759124410592)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 810742502202318980) (lf 136355146301546) (lf 810742502202318980) (lf 810742502202318980)) (lf 34638576148527) (lf 14698496154)) (node (node (lf 1433759) (lf 3162451) (lf 1433759) (lf 1433759)) (lf 4094042157) (lf 55531042021443) (lf 1013431976446263456)) (node (node (lf 12282159251) (lf 14228185172) (lf 12282159251) (lf 12282159251)) (lf 12282388627) (lf 1053962173398221003) (lf 7315693645)) (node (node (lf 2080595991) (lf 128654135607336) (lf 2080595991) (lf 2080595991)) (lf 12416622761) (lf 46734814781461) (lf 1121531562716496056))) (node (node (node (lf 319495) (lf 3277083) (lf 319495) (lf 319495)) (lf 819750800968704134) (lf 17114325151) (lf 68725718556749)) (node (node (lf 3422724115) (lf 1089543) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 954875284611965060) (lf 128658095751330)) (node (node (lf 6789122479188201341064) (lf 10201735192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524872212) (lf 15906480325) (lf 1040495)) (node (node (lf 53328528793625) (lf 109963377180726) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 16577667223) (lf 69826438225983))) (node (node (node (lf 368657) (lf 3211569) (lf 368657) (lf 368657)) (lf 128105521225897) (lf 17248526521) (lf 123710025195727)) (node (node (lf 46730922074131) (lf 14227767301) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 114912455614661) (lf 15638003880)) (node (node (lf 120407060603027) (lf 15033573472) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913945622) (lf 13893198023) (lf 131407344681134)) (node (node (lf 2886000675) (lf 138550948364346) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 16711950553) (lf 1153061708313116862))) (node (node (node (lf 918828892453732484) (lf 3227973) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361732267) (lf 5570601027) (lf 1843297)) (node (node (lf 117108525703317) (lf 139271) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 58829979623499) (lf 129207851638955)) (node (node (lf 6241394717) (lf 116558433779736) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 114912858317001) (lf 16510632114)) (node (node (lf 55528088969251) (lf 139652204838996) (lf 55528088969251) (lf 55528088969251)) (lf 12685107357) (lf 1794139) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2461843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e962bd8766974715ec3b74ba18802253a5cfc7490da52e6e25186c89727192430b47fb8822251a3fcc41112dd038e07189430412251c3fc83a10ff2038c4a181ff040e08244b386ad0ff6255c5c9896f0e262d6c4a985dd12be2e2631b87a68ff724fc4a189470baa257c2eb8953009a259c5c48b9b0b562e0425184990ff52e6e4b386ad173625bc38986c9173b12542da4b9b92ce1ab42da84950d922e6638587b897130f942088b88971710441a74b8384521b523fdc3771202230c05385b501b604bc3fd81c114911fee1bb812b071604344a547f981c6250c5c5896b0412251c0ff820703f6259c35689011186029c5c9896f0e261b2424a8b99127e0e245cd85d70baa254c4af804d094612645c187a900d60f9440985b506921fec06d83130ff204ac4a5810d00212e6e5cc8957171a2d6c1f289530f5a177431b895e973317942ed895316b6255a5cbc5a70c722e562c7859114912e4e07189430412251c208807100de1ccc3dc4b91862e0c640124b8f8d5a1c5425386c8971b01b4463834906a20c640834b8b92ce1ab45be8b7e971325bc5c3c7130f512e1648088c3014e037c0748a48970718f43d34b818d5a2dfe38686c894c722e43fe47ff8ffe127c5314a5994b20242402c29d0edd038e4b386ad0e1a1ce412181fb1202230c05a80b1014e1b2436986d10ece1da411081d708f614a42698547053a098c0718377128e08341d2838d108e2124426893f12961fec3ff880516ee1fe440688810022014c25480df02552df62f18953094a17644ab40e38486240446180b50162029c36986d10ece1da4110847b0a52134c131837716fa1ffc3fe881510fa004403584a9060a038c2c88339030a16925bec2c3014e217c17946ef85fe0d7a293c6ef0dda149c2824b65816a02cc1be8b6496f7039c19c4b798f1210ec3ed4b779202230c053810d021e28da5bac70b15092dce1ed894e96e3192430d4b6f902601aa5b4c6490c9a2da25b6c3e50f552dae21a847296d3185c4ad4a4f8ff6293a5b3c7130f4d2d965b0894a96c703ac2d24b61887611d25afc0eb06712d7638787a696b71294364488d916e22325acc48b0a6e12f206ac0d502452aee20a8aba96af0e4c1b64b55839e1a825a9c7d90fba10fc53b4b518bbe28325a7c4150f692d361c1804d025d2d2e2ec89fe969310ec3ee4b47875607440a34b4588220d2a5a1c5db0b9d2cc61be8b30968308cc1344b3f846a0dc22e8c6650996174259ec3a90f392cee21d836e9673179c3cf4b379656237a43ac091085a20944598874966b088436b4b338ada1a8a435c8b910d52cc6016802b163d2cbe20e8ab28a9715242a54b2d85ee11b2595c02f00562b62414c31507f60d22404c091101220a2594c3eb07892c9e2bd868e964b1df43814b2386ee1e0c3ce4b218eea169a58fc2ff06752c7624484ce963710443da4b198c922baa58bc7530f812c5632887c696271e2421d8ac696231cfc587c6ab0da12c3635586d496171aac39f86d295cb10bc5724a998f0a2a62584c7550f852c1e17280a4960b1944347854b8a961f02581c3a30f392c0632487c095ff19742e64afd875a1e7a57dc02b005204ba53fc78314fd2be625a85ac907322dc41c4af78c921f1255bc6d9156d2bd61f287b495e719e40524af1862a0f7241dc8b910752bb618d8aec95df1c745424aed88020f72575c73f0f812ba6208838b08e12b7632f8adc95cf101c1ee4ae586360dba571c6b30da52b863c2831307220dba56fc66f15bb145c3104adb896616b2562c78715892b6631b85a895af19c430d4ad58f06177c3fa879895a717643cf4ad18bb21e7254ac02f00562a52567c3a30f352b362f18798959710d451e4ac98c9a1f12563c31307160dba562c5d50cce1732561ca9b11a12b0633985d2957f20843aa8090957b19c43ee4abb882601fa55cc7f10f392ade1d3879e956b1d4c3e14ab38e7e1f0a556c6ab15592ac62bd84dc955f1c744754aad805e00b43664aab8ce2174a554c6270f552a9e26286d0954b00bc01688eb15471aac3664851916a2142550c7f1072e1e6a54fc7e70f612a761808a9b805a00ac19d4a99872e1e72444c8b511112a5e3598776952b16342d34a938bae173a548c7ed0bba199c3524a8f882211da546c3130f0a0e441b84a8b86020fac19b4a8985fe0de419d4a87894a1b32542c6ab0d952a0e391872500d52a062c6877694ff17642e642c1858209da53ec88d116e21ea53bc56714ed29ee356870d0dd929e635687130dd529de17480a494eb05840b4816714ea0094140828700fe14240524a7582c2059c286851300fe09f40524a738a720abc03f4a718a721ec2537c449088e0292536c98301d626c2535c787089219ec3f04a6987ba06e430d4a6782d2186a532c22906b9298e3fe8010948f00441058a4694c3102c5214a5f86420c8c0124a5d8e061c2415d853900fd296e3ac8757014929664108a5780d629563ff881494a71ce43694a518ff60394527c7f90021293635d85190e0d292e35d86bd004929260088a4780d61fe445b8812948b207c45b889894871cb4395807e9483145c51fc6750c2d28f618a83fb07b928ee21187c2947312944f34a37845a08bc51ac01101221ff445c8820946720840484a31891a122c3804a2f8236173a516c1010b6528ae0b5801300fd) (ReplayFast.packedGroup 6 0x1eda66bc70d13f13356067818b0211334e0f6821c99a307cc0f883da9993189c3d34cc18e6e1f8265fc22d0d6e1b4a522c9ff12aa24743fb867f0f821f0c2a5857d034e10a45224cbb976227e22e2c5850d3d098648f895713ee330413085c513fe32e639f8cc913fa100423787a185da2fcc3b445c58f0e1f6c3ee85690cf6199c53782f708de11d41ff81d289df1e0c36c85e30f41098666085c517b609842778af313fd327e3268bb0948b29140484af393ee1aac39f8b0b04422bcc17684630ed21c2c38e87b913f92bce4fb895711c209940fd86cb0e1a1c744fc89fd08021fcc64f846d062a0c84658821d050a0f7a277c9f70d56247c4ab87e70fda27f44fa871d0d9607ec2778265044232e436944ef8f0e0bb417b87690e6e29ac57987e084c327dc13089ff0e7e2c442608cbf0bba13bc3fb8cbb08022e62667c28d07b532fe4ff87c10c92172a130c9f7123e23843c387e70fda27f44fa871d04c2334466784ef197d33463f389fd0fda255c6578c9f87ba32c4236426184c2327a667ca5f199b13242e74cad8f0632b2665c31507b5327e38e8cbe987b1e0c3cf45c59496247c4fb8c9f13fe17146608c3d13fa1cfc6644c3d880211c461e81ad0245332638e87690f520bb41f2846e8b8b27dc5ed8c9f198227fc52589c10d56247c4ab88e10e7e2c2c58887c306ae130466589fd0e3a302c3d48cc90eee1f0430083e50ef617144f983db07ba29d430b4ccb8fe627d42008a4b123e30f409181af036e1f04326861b13e530f61918c3c99931e8c3fb87c10bba331e32485c8998301544fb8c9f13fe33044fe84011732331639f8cba998327fc39f8cc0998713242e44cc18e3a32ea64fc787123e255c64f87db0fba199c33c867113ea29bc4f982dd08de100465a89fc993f292c4e086ab09a21f9c4fe871d19821cdc3b486d30586327a660c787196f32dc3f04cbf997232ee35586cb0ed21b4c0fd8cba997b19c43f04cbb85da08841314cb78fce27f43f68cb713e932e63c387370fc232de33889f3196b189c6054bdb8f062f6a659c7c10c9230b42e44cb1835606240e94a4b8f16292a657c3e50f512f6e36c8bda995b1b643d04cab8db21e7a652c4cd0b91292e1c9831b06da08845728121123e255c11b80a5194a27fc52586d319531aac4fb4ca78a2a124a525c91f07260c6c572811f11c21d245254ca5923e255c33c87e10e6e296c36986b313f1328e1f183db031a2972398c3fb08d91cbe397807d0e613286179809118e2217264fc7e713fa1cdc4aa891d045227dc355871d0d961b2436887670ed211ec2a3829d05e632762638c9b90ba221645b888499331b2c36786af0951292e52589f8992f0c1c21183c4992b01ec03c873299271ed41b9c61b0c2e0aec0c68a7100fd0dae1b9877b06d5315e31e8c570f55324622f845306d9323e2bd8c8d8e721c3c3b34c8b869a0d240c98106991310e408b836e990f1aac5ad4c858b1a2d8a583c047160d320e01980370b6532062c68bbc98ff1acc5404c7d86020bfc4de4c7b8bb216c263bc4010f6929be0528a6f18ed31e62268c778cf61f7263ac933014931ce0c6861e98e322dc40f4c6f89161472636c033006e16d2635c4350fc131a61808336979b1f9c5e64c67888a0dd2632c1fb1509318e39086ca98bf1f8c62f4b6796ce259a630c6ab1825317e3c087d89723231c4828b9097f71d245fd4a8984122a2262ec7eb0fb9316e3f5879c98b3107460a4c5782fa1a2a62ac6b30e922f52629c10b0ba531463af8c22989f1bfc1f14c4d8fce1f72625c7e712e53126049806d188f035c0b54c458d56310e38e8b5a98830c6c3bf4c3f883a1f0a61ec0d307b930ee39c896698731fcc3524c378fce1f62525ca4b0efd30d626085c898670eb436f4c318d561dda617cc0b12dd30b62608b10980701341264bcb98062f2c4a54c2b8e6e1f0a614c73f184f19343e04c258f0e1722611c7870fb130863868bac951f02d405983a3151d208e4118090979b0ddc5b28bcd128d307e0488825116621140e14c1d88461f1260dc7890fce2d2260cc7870fb9305e38686ca982b042c1af4c138e3a1b22608c7870b99303e3d3871d12c51f4605a80b308da1f4423b4c0d87d61eaa568c78315a12e0e3558b8298171c743d34c098126241409a80cd0245301e20e8c0587ca11b2601c0b301620ddc1be8381128e24fc600c5db020205225ffc42f129d2d8605a80b30fce2d825fec73917f71acc3684bf987561b725fbc2ff066d2fd618d83da97e71c2c3d94bf1883a1f6a5f3c0db17cd2fbe1ae86d3083a1cdc3ed4bed81f60d3a5f5c11b16852fa618285950eed2f9e24a85b297cb2f1c3bf4be384122a1237dc6fb07c52cf62f38b3c97c32c644b94bdf8ec61c025eec70b0d912f6e2f1879e97b303ac19d4bd78d562f5611486d297a715ec3444bd1816602c45e7c11b072a051a5e5c0b301620ddc1c38bca979b02d40598377151d2f2e49f811b028d2f2617f8776978f007c01086be978b10743e24bc384120cfa5e0c20915452efe26084f2977b12942d14bbb87360dc25dcc3e50f712ede3f58972976b1ce43b34bb38f0e1dfa5d8c7490f812ebe5d7870d12cd2aae3c38aaa975f038c4b38bad8d5a1b2a5d5c6bf0efd2ea61838a64974f02d4059809501261e6c23a87850f02113a558c4a51561)) (q (ReplayFast.packedGroup 6 0x242649b8024920b249c01249039266009245ec93b004922e64978024916f246c01248b592220092459c909004922be4958024914b243401248a1922e009244fc9230049225648280249127240c012409b8136009204cc099004901260248024808f011c01240438086009201cc039004921e645e8024813b02740124045808a0092035c87900d5004643c801090cb21e4432481190f22042048c8af0121223e4578894903322cc40c48079166201a401c8b31005219e4598892900322d4400484b916a212a41ac8b5106920b645a882c901f22d440748579172229242ac8b9111d212645c8856906322e4424482b917220aa40ec8b71039209e45b8854904b22dc41845979142165a40ec89f0b2d0c4643383108123209c0484819904a0242035c81d00d5205e40b806a900f20640354011900e0042401c80300212006400801099a71ab45404a37807e28da5f2c0d717c92d4e0248b5299130e546444ae7862a2b9a5aac7f316a92d961bb8b64822300f408841c38156070a0e2c0ab038903be01580ee85e702b41794211805a0842106c02d0419083e016820e822700f40894231807e08c2263c041098d12ae01784aa895300bc254457d815e15f2028c02900a1013e014804e80a700a40294b1d8556334a547c7f1151d162e0248b1c81ab011406a44cf8092133a25dc0370975016e021805a8b1302dc2c54587816e162217dc0b70b0d04160198104820f00cc083410980660422160c0b505f5015e021805680b3010c02c4295852a0b020e9c0b303a529de0248a7682470114091423f808e08fa25bc037096d087e01a821e847b011c11e4241808e090211dc047047512f601b84bc897300dc25c44bf806e12fa10ec0350439086e01a821a996302cc6584cb980663352637c53718dd2d6601b8b58950701540a34a4b8a2e185a522c57f09e5208628b870084c3098421a8b2f13fd207e02a8148902b1be430f4813831211c238dc7810fb51c6667b874f0122208445c881519de1c6c38c806a8ffb1d244fc47a181ba04a2130c26113c632e41d5897f073e26b452589c106ee29143fe824312aa237c48e895711c233ec40989fd08022a0c4fa881f13f233fc0e787a108e534063858768903f255448e8bb10f86069c5f982ff0ed21d9c67085710122207c45b885d05e60a7c14e833699ff290c3d94cfd850a0f6a409c2ff102532e652287fd197227da638cc71012133ee39f8a4499d30bb439f876c99b30abc1484a4593fe1ff467d826113c627fc52283ab073e26b452589c106ee1ff4674824315070bfc4bf895511be15ec3b3876d0e160a8467082f310be22e440a8cd919e22a0a522c7fd148a33ee4fa8cf98f0e199c3ee4a4584c2278c3fe8cf9080227f433f8a4499f311bc23882ed037615ec3b6868f0e6e19243ef44ad89b6137423d84ac99ef18f467ac3f30f5533be3d487a707e60fc431d806a94df0b4c168835c94c710ac52ac6530f891ff667787fd04c2278c53783ab12fe292c4e0839f135a0bfc22f83770486255446f891d14c61fcc4fe873f10271f0c214842b14aa1c946788a831026205445b88b9103e217c04882f30ae21db2678c0e707e60ce2531c7bd13ea298c3fb4cef99de27fa579c183067129be67789ff04c2278c67a8cef13fe1cfc57982ed14de1da25f4c5e102912bce57983e517d12bce3fe8cef0f461fdc4ff8cf108da07445794cf593fa10043f989f514c715ec39f8b990ecd29563d4876714c60fcc1f8857714a9206e03588af103533ce3b886c899e31ff413086da99df1f9c3f68a4513f933b638787a8948b09844f189f50af61e1c67687e10e6e2912676c6490ce22f4c671c62713e5298e3b487a907e20bca3fec26113c61ff453183ad18ee27f43c189f719c627d4675c5df0f39338e2bd888099b70eb43c18bef8bce1e72531c7fd04c21fc43fa89fd13ea278c2bd8a4593ee220638e87668ffb1ff43c187370fb6338a3fec7eb19c50986531824314962704268826106ee0e7c4d68a450ffa27fc4fb86ab16222c2c66d822f0d9211ec4404be98f5229be38e89f694c7090c52589c109a209841bb839f135a29143fe8ce294b7298c008488192aa237c66d8a850d92082c3b4876705e614a443184a910c322bc44047fd85fe33a448f895511be24744ab87870fb61f74333867b0cf219c44fa8a5b14de27cc4fc82bf0d662fbc1168a9717d21b442c9801110021ff445a88b910c2221c26385730ece1db415082f299d31cdc673c7870fb5291652289f699cb19242e94a5f8c4e2d72522ca5f04c20eb452589c1073e26b422f84d104861e1c67289ff12aa24745224ce594be1e1c671c73f13fd32de1798a5580d6295442f4c9d8d561b443bb8485098d2c9659283da94eb01ac254881710ff22d443f4a5f84c20eb452589c1073e26b422f84d10486255448e8cb713fe1cfc522ca450fe627d452f8b0b045e32745884a5f984e27cc48f895711c21c2c38689f914be2c0430b8a750c35297e1ed8a4d14bd29164fe871d0ece302c2958a44996f0ddc52589c1073e26b417f824312aa237c3f387ed13fa27d438e8cb70e6e1ea43b4876707e60fc42bc806b102a22e442f82f319c30b14161835c993b1aac54286c90ed21d9c105847b05e615cc64e4cdf87ca337606d833890fb22e443e4cdb8e161c7466cc9fd0802) (q (ReplayFast.packedGroup 6 0x5ca693c7c5084a109c3c18dd7190a349c2f38d5a990b188c6424dd78f82255c47087491ba735c44fc4dcf8b1e16445274dcb8c6a36ba6e2c9811b1b179c6ba4d278f3a2a641d78d269ab316345f3c62317791c56180899713322674326858d1ab103060608a15124a284c473895d11d2257c4cd8a01141a26c410483011b1a28441c28c6907d20f9c6b88a0f0d5a1d3c5f386cb0caa195c2ed85d70e2a260c4f3881716de34dc6e582c318e136364af88e90bb21e0c3ce8d8d1ae2283a6c6c3770bb20c046e2899a9b031d243e140c19b0203044698947137226bc64f8d8c9b8736ec3bb8bf38b2a2002343c423175103066c080c11b9e370c6eb8dd304120e1418087c5183a1074213842517e628243438d868a9f153c52c4d9b8d9a28cc2988a568d0f25b449a838506020cdc1f28a9d0b32176c2eb898b13de013469b82ed08e606ec582868f0d1628cc63885750d0d361e19d80db0b612fce1048385066e0f9419d8bf30bb6175c6be8d9b1b0e013469b80dd049a0bb401f847303762c140968823106a044a5f9c33b01b616cc24a8bf30d9d370e6e18dd7943637564b188ed1ae2285a6e1cdc31ba71934472895b141235c45024dc3983a370c51289cd1ba3176454c4dc39b221aac10483011b85373e06089a31286233c6e6cd71133d03066c080c1193e26626e5c6ad06021ddc6dd85951002080c13a81e8945f1e2c51740c1818236026d5c5d90f0636ac3ce474f84121ab41c286cb0e9e31a2060c30101822ec43268a03140e1ab41048dc29b9315ec39d87669b8f17643c1879881830c042cc83851762193450188e312b21ab410487770d961b3419b833b01821c5438b847f07d220745b74dc38bb21e0c3ce837717cd36064dd8a29134a28746e18a271b0217643c1879d06ee0c046e2c2090d5a2f9e3668be70675370e1808a1d134a08241c283371b020f943568bf30d9537062ed8dbf823617326dec78b0b9136ee35c85930eed36e60e186909b6f0c0435987770b2a164c6da86d30e9a208c400827503fa07a26dac227044a28d26d9c5db0b5936c62eb85ac9b5f15d43444dad82360dba6c1c3e7040a0cda343c82b0c521a1c52b812d040a360a6d5cc1d072e27326d4c57b13d5369e19c83e50f7536960758da38c4616926d0c307152d367e2118a649b3b108c1af4d9b93d623744a98d709b331d245024d978d66285a6cac749142d1d3e3e287c10e9e1c5438b83e91b27109c2128a589b2323d44b58d71143d363e3c285f3073a1e726c6cd711369362e0a88a489b1317cc6ba4d87930e24fc4658d709b0b20b440b4d83860218a43128b6f07ce0cf463480bb070603ba6c0c8fd12e635c45114d7f8af6136a6bec0af01561a3a6bdc95b003a006400d889e9af3238c49089591332281c10483851ac535be25580111105121e24385a50b46039426985291add35de18087769aeb0ebc3ce4d738f021f72486c717121935c63d887b5082a290a6b7c4ab10f61adc5274d6d906a208a6b5c31d047535a653884930a7e1ec26b3c70b0f6135960e188071089219e0e1850710ce21126b1c3010eee0cec63486af0d6203b407283e7149e2dbc6b0c6351abf129c2d14d5d860230c26adc907127a260c4c081738b1a188c344868b0a96206442281c302e618326acc90b119a25043e28427084a355e31187770b4a183430586af0d621a2405e8545146935563458b050c6a29626a9cd5306fe0e144d34d53931e0df44c84d51860e0d726a7c27f0e0935365088627140d352e33c867b003935262ad856509f1351e69484910b9d35161468ca29a8723cc508893112d226243458689038206fc6a0c5790ae6296269fc103081e0d2a69ecd3d13220e244bc4d3d87020dfc4ba4d3b93921c4c4e34d39836605b269bc389009a094269aca150c4e282a699c097012619f2698c9cb13ba30745134d2f81461584696c709122e0a3a695c5650ac2124a694c049008a173a693cc1d12f12e7e3598b9e9a37346c692ca230e262872691cc1d17622722690ca231a3f1ce43754d1d836605aa68dca231a2a287268cc6ab0e261b2268bc8b9115e345635686c89a2728744d28b83139d344604f87629a1f00d4019834c9a1b1af418b877e9a171aec3bf4d09896a13ca683c4b109e5341639c8a0e9a070d2c1a883170435016e058805a99ff1c3c38e8a1699f705ac30f4cef802600541924b1d941a189c5014915922a2c743d34cd5823e0dba58ec7a907d626c431389ae95db227c31389049277122c2598926926f30343d3871d136524ce1928045008e0daa497c07b02d524ae01a803306a1249e38089170e69248e1048a8a923f0d341a582b70435246e25c85ac922b24543d349178e020abc384491593ae189c4ea490d840e2a12012c8e10049242646b890c91f323e4484490591d22412481c8f5120522f647e88bc917323c445c48b791ba22da45ac8d3116922ce46588b2915f23b445748a5919e2292450c8db1141227e472889e922310bc57640a5918e029244ac8c71129224e4628892808700c40214039917e00e243cc02710f1230601a8b1c80b700c402d40578062015a02cc03100b101460548050809f02a402740538152014a028c03b00a1013e01d804e80a700ec02940a59182029200ec01d0149006e00d80a4803300640524025923e0092486c9150049) (ReplayFast.packedGroup 6 0x5cc4dd88d3128e26e45a789ad18e71ec463987b49c5f35043444e2d8d5a26d2710cba9134d386639d89b4969f26c470c89b90f861d543e28653169d38664dc8427084a2d3a70ac2071beb31c45198dd31bea37de6c685a49beb03a406f849b96de126c52d4b4f928e234c4d98945121e17fc3d88d710e1626d4356873b17022e3c3758bb1093e1534282885514651ffe1e087770d9a0c343ff43c18d621abc52d417382e6284c4cd895f11d2283410487b11ae21c2c5d68a0e83c71cec5074173818205cc1e089a31452078c5a7898a9be3374c5b18d8d8b1e164452d4d558186044a5a7c0eb070623dc4b68935060217fc6498d83067607f4710424983e20a3a0f1c9a303c60e1412441e38bfe078c4d142499bb628920f1c12511ee25b449a8d6318d223dc4b68d83126a04946b18e27084a109c6498d550ca228cc6e98c7116de202c70b8423139a0e5420e830107ca2d3c3bb846f03c60bb412485a3094201426b1cd83192607f470f8e19084e10943df8d54969f1dc46c18c93024a23dc4b689350602389c20e8427084610941db8d55139a19441ca811b1c2e0dac11081e8878305cc06083c1134a2d3c5138d630706376c4c64d63934a2d3c51383011bb628746ec898c969f25c449c88fb070a167e70a8a1c878337dc6b18d8d1342354c1e087c5133a0e1c4ba86490f16046c2e985cd098217944ca84a509ae1a042d185a90ee20ccc54343c1884a109c4a188cf133a242c466894106022d3c6fa87b10e16290c4cf86ad0eee2e043658a7b0ece1f042cd859f066237c41e08685030e35026c6cd631bee0e146c64e238d562a1a6c6cd8d0f8225ac47a8b4f0f62290c701c73b143d36364b588f51b19358e1808d631c462a6c6498d83067603ac71689611252389c21384251aaa19447174d559c06070c6aa4e2786020cec0758d8319262a6c3e187c50ca619447138e2f98e228cc4208b6f1ba61d3e0e1874e9c5b0c0454d8e2b1c2a00ec01f824c9c5702a405682509c5312942d18771150d389e16382d1049538961668a589c4717fc016820903fa081464989611252388670c8e1f0f7e109c2128b171c2d387e3e286510ca61f0c64981fd005a0c0470f8205005a2afe6e98abe9c3f384c70f858f0b46120624087769c3f200c400883f1046055470f4d6386022504466890b133a358c4ce890b119a25046f882031bea386270fc2cd079538762d285a91b9e129c5b74e1b98e228cc5b78dd3094e16a270ccc930f821f0c3298651084a385e638882314662dbc6e9849b1c26200270ac3010412358e4338d629c27164407285a48937163c24d85a29c230c0419c80e5126225a46b6c35f14de35b40884e0f8f1636fa701c841108631c46e98e018a961a226fbcdf71c060e0c3d88e0104122dd2706c57b13d1382e6ed8bd91195382625286ce9c0f1cec4784e039c062bd46344e05875e0e5c4bc4e039bee0c0410487b507ca2d7c7004acd8f062b32700cddb130937fe2f38a989bfb1da43b382ef1a8137ee25285a89bf31af414187029bef250c4678d8d0f8237d646789430e7637326f8c20b1339324e18083e901da0ce20b9c0c102e6324c6f88a289be7007400c80469be3366c5754def809a093a6cdc6510ca6268c51283851b8a23dc4b68935143637941f48d9b11ee25b449a87c3084a28cc6d58a569bdb2c5c5194deb809a1372649cc93134a289c1c287b507ca375e6f28a1c9927324c6eb4dab8e3e15e43b34d9b84121aac5f187551b35324e6368dab19260e144b58d9106e637a63248bb0992736ac3da87b107ca31b46f48649192637944b14de99b561ed41f28de518da258c6b88de79762285a6f2c20918d1378e10486ce9b571ed43d88c6d076a250c639c373082a2aec538853f0c3e31cc2da4173818205cc4fe89a3145236ac32487830bb229fc085879d1bc60c041cb8d9d139936ae6d589fc9bc70de41c189cd1b1e262a0b9c3b502e625cc1df89fe82e705cc6eb4de18f060ddc1c1879d0bce25fa6ebc95711c2375c6c6c64906e71ed41b987b082e70c040b987b49aaf158463743bf8f6a1ec415d8c6d19260efc0c9807f14e2187c639c0cf1a390efe15d8c6d0b6216d42f7853f097201fc2458c7282e70f943c185d918f61e7406d8377067103060608173137626b44d888d1121e25144d789b30c461634326860d0f8a053c21283bf1aad05ce06081731b19377e39b8b009b1b27d46aeca01141a16346ae4d798e7628ea38ac78306ee0e0c3ce85e7130505ce060817311f624e44b889a513fe282c2c68715144e0e1450e82091ac51c564ff86230b1a1c52693c2ed0ed91c563c18b631b1a26320b9c0c10e2a349c0b9864d1af227ca6e9c6390c6a295a6e2c3851b070c046c1474f8af21a420b9c7150e9e05cc6bcca03070a1e3418082091af2219e19d86e78ee2167c36641738f8a10942138d7d0f820c042c68623190a05cc3bb860b0b461694345800901161b9c29180ed10cd1d3e38a89fd13ee24744aa88df11c2255c3a78dd29a4f349c4fe8a09144a19343c18c1d190a27344c5839717dd349e693864d13e6281c6e28a029bbb1cfc51d4ddb8f0636326e2c7830c9a0c046ed8dc49a4f0c0460e8d2713e6281c4e18783072e1e742f389811406376e1c18dd981d6356e104833a9a4f1f1421284271a4e27ec4988969190a)))) (q (q (ReplayFast.packedGroup 6 0x61e3c580ed07d21074324811b0b9a179402d83950f16046c2e685e50ba605c41b7831d063e042409f81bb0d22061c0a58621091e15ec45b4e879d0e1e2c3248dc51262262408d85cd0bca1094328865318e221040e186911b060e142bd89ec9d0f3a1c017802b0b5136e64208db89d0f1efc7438041007e1b5a743c4250ca2194c38acc7110820f1e0e18d410d210306060871513760f1c4d889af0c9a189c4a2890f11a21eac1f78d8e9d0b0fb43d4829b078539de2138425146536761838d9c878f1c5406089bb128a243c46889b1078e1f1462b8427084a363c31d8e771466295c741c3ed1d031c943d44e77962e26ea6c7c7c5084a109c3d587a70d12126c1f6852d14b10f1e2ff8945121e234432986511b1e18ec31e8e770f861d54519883b14ae0fb43d4829b07860f1c18781549cef251448788d1084a28cc52b83ed0f521ca44d94d8f8ca2194c4a2890f11a21eac3d383ed07de39dc3288653128a243c46884251b1d39fe4c786491b82269c6a986869cfb19246df4e7b928e006400e801b116939de3918e6f94ae2c245194dff840e1ca45424d8f94661c8c52b4d35893631c46aa88410a5a36e238ac0c10e2a363c69a8c0c9b1f1c540608e771cde0e0c1c283791b1e27145088dff1305363e737838306f21c540608cdd1cf620dc4e18d8f130139ee737838501821c5473c4ce38c6e338a73ccd4d181939be38a80c11cde39de4cd8e73906e2662737c715018239bc7398a0107d60c0460683c50c0a1f1273ac62d181939ce6c18a01084a109c4ae88e7124a0ed448a8c0d0a6618cc52b8a331ce3195458b4e6f8e2a030473688371c93238c4ac8e489cdb20dc7224e6b872a39a608d878b06dd39164ac892111c6391247fc507112e01ac47f801099bb2d3c4f988378c4e303238ac715106e26944ff8cdd06f20e141c189cf144e363c4c64e67833e030c0aa4cdd906e030466e89a49baf0b3c162824e9ba306847204cdd87d6375a41bc7150bfe030441b899b13ea33747338379070a0e0c6e889c49ccf25744738e6586020fac60687a90a66360c7128179078933764fa8423138a33741c283831ba328446c7898299bb108c4e289f519ba37445084e6186020fac60687a90a66360c6788e258c86201c4534cdd87d625744738301181a1ea457985330c8622a46e2806a906f1c54060883719ba265c7128e610f89398e00d88a49cc30ddc72d8ad11341396e6a983871c9a25d2712c7c50ca2194c67b890b119a25046f0c3eb181a1ea431d830118d20f0c3e182a51c4933766f08cdd06ee0de41c283831cb61f1272fc1f9013e08fa63ac96b11ea37046f686730cde10dc63a4e5d8036240a72dcad11c8f272c726898899bb378457d830107d6337463d4afb95f617fc7238e4911e62cc659888d495f717fc72387c5181a19243418e4915f637044644de19ca6378472cc91d12aa237c67b87c51caf19443298c0d0c76360c52b8a330f860c041f582cd078536166c280ee9ca7255446f85ff13f60e14724c30107d6303467b83c50f8a18ec3298e40906f1c540608423106e265c4c88e491ba226826d7c63b1b5d39262ff87a106ee0e1c211841d132e38de4c88975119e37b62ed8e508f43242c4668941084a109c1f58e37181a33dc3d48c690c760a943d08dec9c6f242c466894107d6303467b87a918d218ec1528d54906f1c5406088371c92394c21183831c6d394e6f088369aab295c6aa8a329c93030438a8837070a108c4e5841d07060e147248e529cab081419e4e53870a27ec1c1898911ea0ddc728c78b02360dbc5a1836b063a0c7c2d68489008d39363248dc0906f1b8c211883712aa37444a44e378bb238da6aac6510936152c31d8d650d1d1b963728278906f17fc72647a1884a108c21383010ca21a0c40c8a3315f620fc41b8a5705360f240aa8d550f41393e4e08dbf12fd39361f5830115360ce472280db18f624726e0c78b1b81392e08d81448dc7391c3714e4993f6176c4c44e4787d637944b04e3d89ba2542371c301153638f4606863b07d61ea467b8425084e17fc1808e47007a001c01d8d831c8204b440d83c90d06216c3e086e304f1391e2ff8e449bdb295c6f64e45981a18ec67b8425084e0c041f58c691b0639040fe8a5710360f24519885b0ca209e438c87c09c7b303431d8cf71c7a241c4648e33884a109c6c18a57146619447194e3d87d6391471e8de5125139166f288ea9c830c046c18339100e02f441f81549c7b108c18083eb1c82109c2128cf7181a18ec71e8e331c87360c52b4e419382176c71fccdd0b61165e005800f0b2d38ce4218e33146538f63c58425084e19243288dc1146627ec6e28a569c67152c0e1868e8e2b030438a8b4f14291c560608e33169e1c543e2830107d6068c1e24715961238e44cd895d11ce249438a8ab51c7731c4606863f0c82360c5b74e3993360fac50883851bca2832374c6e904f136fe3c285e71b7d38ce0608e33169e266c38a830107d6376c5af89829c6f376c71aca9912f138ce7198b4f133538ce21284270bfe2d3c49288e712ba28441c2830107d630343d48dc518d2324c19c853303fa03942ce8b6f102e20043bb8839104e1ae40aa8e3184f20f22700c78b02360dac2e9822109821b5a5a7c637181905ce0b9849b8ca238020b9cc71093628ca060c3b50182) (q (ReplayFast.packedGroup 6 0x295c431870b0aea0bcc3b748a3921625043288653084a1efc0488863104b15ec3b3876d05420bca323c0e10112191c559474f8452093a323cdc5070e2dec54e86510ca619342cc84230f7e191c3a789211cee295c6d58a028e9f0e1c5bd8a9d0c920c041da874f0d71191e1c380ab00c202a4746812f025a191c06e88a3104a044a3a7c7bf084a108c32886530bae246473b8d411bfa1d3c52b85311bd626fa48cc04112311d3e324861b18da1efc32886531cee37f452b870b0a421d3c3dc895315751d3e3c58125009a15d426d84dd098212542e985b5023e062c08246b998da16b42d8861b0c2e036c0c580cf02d6122c29b83390142024c1f2851d14861ee2070c64901120c0407089a313160e146e08d9f13990386070864d0c920c0435c8999130237041c28d9f13851ae6180874f070a1ae449e85db0b62036c19d882b841225823a7c6490c36052c30b8c6d076a250c4ba8dc10bb626442d685b1192e122c29b80ff01ea0f940b587b90142290c28e46b98c920c041c286b9070a1c5454e8dc50c92186c0a586810ca2194c2cc83011ac61f0c1e582cd146620ac424873b04f2002c0fe80ef06751c561808abe81c3193432480e1133226046e083850d0e270a070c64901c2268c4c583851b82061e34389cc81c33a34324861b0c2e052c32886530c920c0407088cd1216396c4ba8dc1132228ec5378c9710320fa41f3818681c31924180838501c21ae601e803f120e0d841e3cdc1122503861c28a9d1b8a1944329830101c21f0c1e283cb07d20b3438a40e18ca2194c21287bf1cee2064422884909fa31b418083c707d231a419c83c903fa036c07082790b6a296c370853718de1ae404b86eb15762e62044c08914222bac4cd838513ea0c043a780eb067608245064b358e7e1d9a3a7c9f50e9e3572579c4231c1e27123a7cab30bfe260c4ae8925083a108c3df89c5072a1d3c2a8811b16691d3e212842702e720644568658811305cc575864d0ca61944471892112b226644f98a0701123714744874f084a39dc40c8dd3030f21141e3417382e6061c5754abf87d22bca0c3c3010c92194c32881871282233448589a1132e186c0a58abf12ea0e1c075833907ce374c73b8db8957f242c46689410ca2194c55f8db98f860f2c1e28299059a374c5194abf88463a3c4c841878d0219440c38383157e237c4aa891d13f637145bd8ab31ac71efc73b87670a66295a55fc3830d0603ac55f80a9025d2afe1c186510ca617fc04488f31262358c3e18747157e28ca6b1c089126223cc1c186511cee2afe6c18dd2830f194432986490602061c4aa891d13f625fc1c28dc50c2e186c0a58abf1382108c51d8d5114de0f2c39d82231466212413c4abf8f16046c74341878bfe061c55f89691c66252255fc6510ca6358c47989311396108c1bc8a3b1c220f9c55f4d638ca20c041c28dc5153a374c6b18423122639da0c3c6810c9236e40c380a9127a1e2c08d85cd0ba6179426084db12a136e64c4878b02363a1c30b476b891e157c26741878ca219242ff83851b8a2a746e981870e9e0104483878b023617342f28e26830f107473b88bf120e0e543c5811b0c2e0dbc2e9831d063e123c0244173876a05cc0c38c1d1a6226444e089490ed636e20c3c3010ca619440c38941119a242c4d089971322354c2118a3b1c2635b46a88a6f01d62d8c519833b03ae36320c3c6510ca617fc1808187070638bc4aa891d13f627046e2842314762dec1af8d5114de04341118a331076212439d81551d2309e41e54e2f8bfe3a3471780898ca2194c74884250111061e0c389fb138238ce1c28686830f3a342ff81871c5f37744e5418786023a240c38d638e9e00f401f8d4386ca244a3a7c385153a358a0c3c385153a19443298423084a244c6388e3310821d3a0b9c301030e05cc3e28427084a1dac4a088cd121626844cb838701d6324c19c868907ce35023b5c7c5084a109c1c1876b11be255448e89fb1b8a2dec717476b87061f1421284270ed6360c0928d429c3f07f419d476b9d1a126c7484173860205cc4a088cd121626844cb838701d616a4649833907ce2acc3288653084a1efc73b8c711a82295c42e853105e61daa0b9c38302e627ec6e28b7b156624744aa86510ca610943df8c711c3d2dee18083e916f5387e4aa88df16de36ac4fb41739d1a05cc559408981d60e0c328865306023a440448e1f067505ce1c18c930ca619442128e9111e624c407583830602384c6c1833b03fa05ca748c0eb07060c046e28a9d067607f46fa803d007604aa0c3c18715d625d448589410c92194c328878b023617342e985e50982265474787c30af61d1c638880b009e136a747c6490f16046c2e984c1083a1efc1ca8b35966a0daa0c3c18715d536e63e28427070a37147448a9d0d161a240e188430af2295a0c3c649030e25fc3c5811b0b9a179402d89e3072a15ec34881bb027e32e430d4187830e1f0c7468db8830f061c746c0af01561a42745ce0f131136e632483011b720fa474483c51312052c3c5811b0c423a1e2e685d3091e157c2f284ce9b7317fc6dc89891192241c6b14db98ca2194c32485ff0f16046c2e685d30bca1304713893113da1d1c2bd8c711b71389e1c28a9d1ac6246601d8d7f1231358e1c28d631c4d061e7438e89030e2622744c3851925) (ReplayFast.packedGroup 6 0x23444d88e530ca619447008b091bc138063288653128a243c46884251bc331c46e8ce831b962dbc31d87230f4d372e31e8d3787de1eaa2bac31d0ae9030607087a30fee0302070c59f018226e43f8859f137603846f089b7136226b44c78945121e234469b86491b9625dc5598649083a108c3df89a7072a38026e5c9b10af61344092804d0bfa136c26085c90f16395269bc57b1b962f4c3e287c10c7237443a28d9305e234dc152876e9bc3167c4db898f137626ac6f08d530712390c4bb4de18b3e26ac4c789bb1bc225dc7108423134e390e57586490bca383a710c7c50c9217947078e209bc3167c4d880e1135a26ec4dc8aeb0c9a26bc32886530c92263c4a2890f11a21cfc3e184251c4e37d46f086169c4f1adc11286d29bc3251c46982f10ed21c2c38887b9136a144455d40e18b3e26dc4d8898f01c237846a983891c9225da6f0c59f136e263c4d880e11376251448783b50af6389c4bb8de117a6126c7214e27936215ec4dd81251bd6125457586490c9a389a72bc5ad1c9f122c64cc537097103862cf89b113760ed464c89771c9e19344d780e11cab37744d34c99824a395243ec87d1932295a72ac59f135626c44dd8e530c9219344d7861b0bae0b342d84e538b3e393e57589ba9933081c64c4e498af637847268bd29bc3167c4bb890f136226ec6f08dd09c871a44324864d0ca626bc070861b134e052c1838a3b14de325c0be8c1e9c4f26bc702c61b059a16d26f0c59f1cfe26ea6e8c7c50f821a3c21384250e8a05fc713459f8112167c6c3c3eb143a2afe38e87a88b3f02240608a290fe202244d28971127223ec50a8a27070a2afc2cf89fe9abb1a240ce869099bb15e4298876698eb0f945a7c33901b616d255fc0891452022451389a5070a0c0450e82090676036c5ce8abe95e7164c35a8776922b08246c346e58bae16c2044c0891565079e0f386e4914730341e3c3010c0a0f12044c0c101120f1c3f88a131336228c4fa89150c922d3c4c185e715e52d3e1f5830115f524561e3808901821fc450983eb13ea2494473895d181a1ea431f86411229232640d885b07d60c0446448a3818202241e387f11426266c5758c0d0c92228c4c185f315e5228e4ae88e7124a0e0c45186550c6618c47218e7691470e0c2cc895d11ce39821e3cc75078e337455983c70846264445189751c9a2baa451c3c70112049457586490c9a228c4cc4a8b90c60bcc3b643c798ea02241e38a8b169e35743e286491c9e0de472c4d5d87d60c043e28afb0706357467b88df123a395a57dc38316bd2a2e2118a8b0c922bec60686371c9d2bee6ae8afb169e24726aec9550c6e3a3257dcc0d0ca218ec31b88df1bc12a2e67b83eb181a1ea431d863711be255448e89158e4a2c5c6c948c9951637446ae43c7811231d41f5830115d6192432683c70bb223244c08dc10b62270c06d83790671232632689591242238c328838319ee245472b43c795f62acc2ec8649084638141e388c91819391e015802d0679391639187669193108c20e863d0c92391432888c91ced391649e8dc1129138e6056876c9bc3378473b4915876a303467b89150c76189c39288e312b2364a71bc62717a538ce0578d409abb0f240fe82789193320c31d85b11192036c6ae8a56919323546f688c89c4f35f460f868e98eb02240608c750fe2268a63ac089018231d43f88e2713f930f62f38c3c966b15ec59a4e2795d6389c4c58e7d1c5f37744e64e2781d60e0c1808d5b1435384644384c69b7f15ec3b64c7598ea36fc6148a089bc30e0c5bd8e4298eb31d45594885910a131a6dfc0890fe203026dccb990ed131d60448c750181357618083e71ca931d62118c7515d619243f889cd1b7e262a63acaeb15f7192409288a398f60b3430d47a19146185a371c7f11399022604486e30f4227ec5a78a108f431b8c0448e790dc602244d087a106f2272c1c1898906ee31d23d0ca110f422d3c4fd47a19422268457d8837140d1b8e0448e3901121b8c1c287a119bb2d3c4cb47a18dc60e1472d838706fa0ddc3e2841d1c6d1b8e04486e31ce6242c46689410bfe1e843e28ab50ca633dc6f046e381122d3c6ae86e3106e394c4f946e399ba2d3c3714d5d811235743268afb1c8a392257dc5990dc62bea6aec5990f8a1b8c7364c9d8ae6141a5f5c6a90da52ea62bd8dea92331e2c5f546878c522462323ca1f0d5a2862070c5db0b6203d407f85ad18da3704337878b0236173c24486470091022604480e11426266c508838515d6192434389831b82176c4e28af317511a1e5088385193a1a1c4e24c9d8c92357450086570caa32745084d9b863a358e35e877e993b0e145598b7b06a625744928301084a1efc4118819106a222442281c51ac632745064d63809a2d3409680dd022535760928a110c360b342da8495141a2afe1c28de51bc60f945cc4919829a1832483c7491441228e0d9861e81c3038457546479a3a0c7430f877f0d7a31ba1e3c3c7120d15d611c836c859b062c067810481c3022407089a1144a2acc4b489310ca2194c21187bf1cee391c1c18d83070625a4498896b11ea23cc5bd8a570a422aec3dc870b1bf903866cd80e1070e2dec54e86510ca61934324808906020ed432389411216266435c861b0bae052c4ca88a30f860f2c1e28299059a0f9451980910f72))) (q (ReplayFast.packedGroup 6 0x102c29f807e9d43058430f4e9f855e0f82156c3dd055a0f8a66cc1ab0d3d226e57883e105c2336243ec57d10fa226a74ec6cb1d371dcc19b445d8f621ed415d8e9b00fe14f422e86a69d37064c2d84e99888a0f6a74bc52309513a564af801b00322412523c203148d3a4e1f88e918e521ea2747c6b106061dda269c6ab0e7e134c3684e8787220db273ec0411d0d134e39f87c10aa2134c02087c31cfa069c355871d1c72202444586c90aa23a2e23d84c69d13217c1794e8794ae396273fc5d50b59134e39f86ab0e3a1d9c26986c89cfb0b3c5854e7996a61722739c3eb067139b61d088289ccb1fac6ed4e618fda33e272dc1af024539662a88e51834e28ca724c35f059e0d82723c0dd060a0ce2529c6b314a534b63be8d2c9c8712d46d84e3d803600740224e3b83a2052271ac5cf0aca162a718c5eb153138be24a85ac9bd702bc0548e3c9bab364c73b852f1b1a169a5a6c58d0c192a7606681049217074423848e58cba0dca420c0e111ca0f1c4208ab2914f076414b82789083108c4c888411147177c30248419342228c4208b4d0baa265c1f58301067203ac54e48418c92108c4c88841070e383c4ba48418cfe210432484231322109c4668941181a3a0c31f864114ae210c3c58e0f0b9a07144ba810b01d604a2420c90b119a25041f5867f181a1ea474187230e2a2102451c9a1121623344a088a711462d361c38a9d8bc225d2453c9a1114e0e1c54e897508462644606862d1332197470741dd83ba083a54ec9971342229c1c3897506ee108c4c8841d119e3942453c90b119a2504451c3eb181a1ea474187c10e461d1438a8d92878f239407081fd15d62d342ef83c706f2228a1e3cd83078e2a7460686411d0618fc40d885b07d61ea43878301114e0f0c6db800704f10f1e54e83c71b071cfc71c43c78cfe0f1a5a6c5df169a248c21187f51532271a5a6c42311470e0c45188c98fea376a451c7f51c69210671286551b250f1e1f58c0d078e3992302c7f5153107f647280e115d607f430288411baa2322420c1fd1082228a464c1fd119221064208dd51b052106212842712d224c433f865518e221042ee85e10baa27b44c48b4d13f5360e1f583011b06178457d89889b0725a4479867f13f617b473089888c0b07f4324860507060de44c48e0f139518163028d8311470fac4514d8383fa23264b4893111e619fc73288a787d60c041e28db7156a068c71d460583fa192421189cb0c0a0e0c745460583fa19fc6c18423139625a449888f30c920fac1808c0d0f521c5439188071b26229c32a864315f63a2a0fec3eb06020e1460687a91d060cdc6db87230e1e07f4559871506020fac72387bf1c722dbc46488270c0a38c26eac3830bc226226e6c6310c66364a472c0e1007623944d185df0fde233c4a18d711532267c6bc899091cb00ec47280e09537155c17d48e591ca2a6a6e2c1d10d412d56270848909712a6e3fa85df15352d360758383192607145a64a9b953238ba472c5df0fea2a646ee88e48fff04343ff48e594a2235c4e38d7104462722456cddd1391093635086a70ab60bea111c209184100ee01d88cf1286268c07087f3044626545758649049a265c4ce84a517023732415c3e70671088e01d89a301c21fcc467894306022bac32485dd06e626644ce8223132e16346b8890f133d1ae644c857c84471fcc46789431ae21a844cf81d10e7628ec54d8990830f1634618403b8d72016c11180e1007628944f78aeb070a37ac4c5895b030d00ee0708aeb0c9200ec4f6824d13f62864104882b143e1ab4543482b92d623d46b8424d8baa2d54350869d0b6216b40e881050a76008425c403b8c92016c1c28db7105600ec472873b0f8628ec21388ad138e256c54d89e9049a27da54dc78b0baa2d542d885cd023e0412456c3851bca0edc53d424d9b8a0e141808a9b0cfe324c456854b0aa2390c26b804d094a26144ad89c6807700ec01f892904120932472c38511ca375271cc0af1c7138ae05980b70d4536de2128b0895eb12945c0482b905638aa2dbc033006e16dc4704a51816602dc353495b83a217845e746b984460c0457586490d7223d44b58a2514320dcc5038e4913f616346b88a1f121f1ab43bb46b981c2243c1c28dc506022a6c26880e10d72324c4ad82091ca638ac19d8a5701d61b9c406877700a21abc358824d007e29424adc6b906021924476896306e6280c2c687771ae2365a35cc38511ca0c0454d8649076a27dc49489610d72375432a86571b6d239657a8de48d7317a435c869d11ca256c2c28abb0f6939562be806b113929461808d8319260cec5288b6e9ca7129c38f8de29c9336c46c88a191c4312545c0422381c2388411148ad903228cc45686590b1a295c250862b8c56168a111c05b06021fcc49a896d144a27bc1c28d8315d637ac4c581d10bc22f3c4e6842306be354451d8223156a0694168873b012235b442d80c31d2137ae1c28d8311ee25b449a804d16f6390c6f58ab29c87152c2a884da9bd71efc6c985770ece14c46f54e2181c2388457546b98bd21ae2710c7f3144a243e4878ab29c0303ac2d3490f8c92108c4e6890f131617dc707490f9b8a0e1447b896d126a0c045bd8e011cee364c4878a1a9c0315445888a1a921f082438f833b0d9603741e040e181c2167c4dd8945121e) (q (ReplayFast.packedGroup 6 0x119c085856d06c21d9c110873705d53b9e00b8015002623e417e8ee69e0301dc17d85e10d3d3bee0098017002a3754450831b18da238475b87a70c5a227c30d86170ef63bea54dc013002e00546ea88a1063631b44708eb70f4e18b444f861b0c2e1dec03b8a9b1df7396c2e9855f1df617742e64efb802e133a77cc2f705d52a6e0e886a10d4617dc54d4eef8ef610d43f686610fb937566ea85a111d20ed475b8017002a004c3bd80730f4e1ea41f58c6d11a62384189862d11ae227c77d88fd0fda19843ee861b087e05aa6eaceb706ee1ea41f283eb1df1168675b8eef0f4d055e00b80150026055c4848313063622d446d8f0111d2168447c882b9dde30322d0c017002a004c0ab89090b423c2c60d45a18026005c00a815712123c0447485a1062622d418d88db00160bf446288bf004e23f4559873f0f82194463688e101ca384c649882b1ba93c2e3248f0b15d623f2785c013002e00540ab890906261dec17e87e719de19ec33c86710fb6029444f87590b2a2a5c4784f01802e004c00a8f011166055c4848313116a03742d0831b11b60bf419c83e507d63c2647c8f058fe61ed2781c3eb0f513c0600b80150026055c77ec9091de700c44ad45a18026005c00a81571212168456c8903062622d41c388cb1de617844744ef796e2227a779c013002e00540ab890906ee2b644818313116a0e1c465803300623bcc08d813e9de716841bb8015002e004c0ab890915b2240c18988b5070e232c08b8385119e00dc01981390d36029477b88c700e601d403b8013002e00540ab890906360ddc56c8903062622d41c388cb022e28ac7098623113e3ace759861a8d3708dc21b836a8b43004c00b801502ae24241bb8ad912060c4c45a83871c96232a0abc017002a004c56c890306a6055c1bb837d11a624ac1f2832511f23adc3d44157802e00540098157021a232c2d080250bb6320a2d0c157021a232c05d80c50216168401980310d3617840e881408d37005c00a801306a623a478285a48b43005c00a801302ae043446580bb018a042c3bd85a10d3623f447485a50b4e188c44f86710b9a179446e84a511d9055e77988e91dfa0bf400b801500260d7c20e8ef311d231b4470859119f223f4211842b11420c5445a80e50196169c19d833902ee0a8c1f28e13118a005c00a8027002614bc5b787b5107223e431681569de7005c00a80131e0223b478188b71de63c1e01285d719053bce00b801500263c041a985911e0e169477f8ef3064a23e2783c017002a004c1a98f058c6e3abc47c4f03802e00540098c6d11c2164425285a30b4e18dc07288f91636234a780cc6d11c2168447e8f03002e005400986371e013c0e00b80150026168447e8eff1e031f9c47c4eff9d6e1e9a34dc77b006600c4085810d119617842e6869b028116862d088e91dfb005c00a80130fe623e475b87a70f520f9463688e11de618b444f865d18da23842c8877b05fa186c0a580cb0216043446585e10b993bee75b87a718da238431f87a9030a0bf446288bf004e108c7428c1d1b6e2ad41af8a57034a28ca2d0c7bd06a6005c00a801315b2240c33f87f7064a16841bb837d1df324ac46945a1802e005400980370066168477bc5b50049168600b801500262b641a987bd0cfe1fdc19285911de6169c2d28623113e16844764ef381ca037c46988cb074224aa2d0c07700ea0d4c3de8ad90fee0c943dc87330b22005c00a801305fa12942d088b71de6032c1af814b083a108c30f88a11deb1be41ef4ef3806600c4085810d119617940a0846902893bc62148a6f0f853bbe00b8015002618dc776cc6d00493bae33c80a49dd31b043d34ee791da005c00a801311e21c4c35687a71a2e3b962cd87769dc71ddc770c6c50b4d3b7e6f182090b420cea360c7770d82168a76ec33b0d8e16a276dc1c10d2133be21a843b19dd3b660e884749d8f08243654ad995b2234c763892b07ca3ab4470877b002e0054009841111f23b5c75a88e89daf177c76ac7f516053b1e56c83a311a53b1610488c5117e009c7298ec5150d382e35786b1149d2b660098015002e2b6447c87f10ef6382c3cc8017002600542f388b30f363ab447088ed06ee03ac7634e0b9c1623b2769c7b507ca0ce2705ce0b11ba004c00a801715b223e475688e11da312943558bdd0f613b361d8879c9c17004c00a80170ef6178c36c879d11da229410483771d5a238417e8e0a95b3005c00a801315b23b3445b86d911da2294767c20915dd3b3675688e1188a23b2765c77b0cce39e2764c73f0ed13b063ed8ebb8cf619e421e80a49c9700cc0188e4a95b33ab4470877b002e005400988ed1d760ddc3cf85e30bce177c46e88b311d212940758ad89d7723b475688e10ef63b042f1879f1d8e03ac75d4ec785fa005c00a8013075a356c4524ec19d822372762c6af0d622922760cead11c21dec76080eb1196179c761c3af0f3d3b064768ead11c2129456a8ad911d13afe35187910d3d3af626988ec9d770ebc4654c5d886a317275cc4a7093e292275bc71d11d93ad631b87aa9d67158430f4117806600c40e38117027d3ac6019803106d604fc17381c701493abe3da8325802a004c208840106493ab62ec8c829d57133c2e94ea98baa16c2753c20b17593a96080834a882f105c20c807e9d470efc3da87b10812) (ReplayFast.packedGroup 6 0xa9c5f1482d8026005400b820906fa0bfc45f802706760cdc4168ec70d621abc52780e51dd920b60c088c5004e0a9c1fb886f0e3e206a2dbc0eb1dd9032e104837d05fe0ed446280271d260cec19b83f3105a2dbc41c8d350b6e03740a980cb0ee21c747634d3588560d7c0d287c4905b1c9c6f187a58a5e1e9a2dbc2090f4a16da360c0bd02a516de1be8e93004e0bfc19b83f3118a1e9c3938817105a0cec45f85b711d21b0407780bb1c9234d22dbc5b70d831b9c36045b78b6e232a3d2c8cb06fa082417f833707e60f9419d8e930076231445f80330062005c00a802700261e947638edf1bc61ab435886af004a14bc45c8a4f14ae02ec1af8e49083a355451983db07ba23a42a1828b03a217b405281af0281032e17f88bf004e1ddc74786af149e043406e80ca85ab067c47e8ebd05a938ee1f88e8099cf10ac5c5c10f06bd0b5612188d716da067c47e8017002a004c47c8b8b1166004c00a801711f210041da8ce711d20b547764d398c9a1f14306841d02960f7216ac37d05fe231401380eb16be0cec1518c8305aa18e431a8c1885ab298c151849b05aa202c4348cef03820fda677c691025e15ec02942d5918a22fc0138dcf18e2075c0ec842919c229bc16a4ce78026005400b8f08990703ac462802716c6169c0c2852f18330fdc403886c97170eac46b837d05fe1e340198031006a2e2c0a28c1905ee320c13485e50db5320e00a8240983300545b6840111ae00ec018803504c608841ae841d07b60b7c1204b8b87562db420088d706fa0bfc01d807500e600c400a8013006a042c1af8361083a08841ee83db04c606bc16b816d052202943378a4a96db235c0cf8b6d11b516de0098017002a00942f685b696db377447e482b9d5a009237ec3af0649168631f87a6864b00cc0188e3a833f067c75d83248acf11f428243258026005400b856711f2067c01d8073064a1fb437e88b5105622842d08d3915da2db41ee45a18ce2067a192c32519cd159e192819f0fce1e1c760419f864a235c3c387d9002a004c00b8567116a1fac48185a1033e1e1c3f0482b905623a20cfc017002a004c3f388f90fda23a417f88c50062009c01a841d086a115c22c835d06be236c11083eb181a372c13183c50c76189c452819f1c81159e01d8033006a0d341a786fd08a21f7a192c3250ace234c21f87870cf61bf43ee4ad98c6e302a54dc80710da0fd237ec03b006600d41a6845f069d159e00b801500260c9421f80a10f0e398433d88e90fba1f9c47c85670dfa2bb477f46fd8076005c00a80131536303445081670dfa188254dc0a1002e005400986370c3600940d78c8311e3174c2eb84ce8acf005c03b88f10a3a159a37ec6fd07c51f4e029812a864b0c9421e80170eb2005435f803b0efe1f243e98c18945710d4495c40107b5231e01d8033006a2e2a2d0c03b06ee0df468788d28acf159c5ae4325814a23b42b18569064a16823e7c3fb07b5168600b8015002630643f687e711f2302c2b3c017002a004c30b8aec864b02943ab807700ea23c42b185670ad2235c4638073086a1f3c3ea88db14560c1c54b88c7002e00540098621113e16340128e790ba6176c091415785ba0b0201dc1571196004c00b8015064a242418985a1007623f408d892b072a306c67785691d6124ae0098017002a0c9448483130b421dec3f38cef0fb500ee0ab88cb125623a400b801500262b641928909062622d418d88db0b421e8c463807500e601dc3de803b0732045c515873f184e3bdc3e0415798da238449588e9002e00540098ad912060c944848313116a0c6c46d85a105fa0e1c0758b7b06760ce41f282a30f721ed43f388fd02ae29562138a5482af004c00b8015064a242418d88db125623a46db870b062622d445f80271c661d9c3a2815711d924ae00b801500262b64481832512120c4c45a85a105fa31b4470892b0f6a0f9454d88b31d6f0e1c5af4a9b8026005c00a83251df924ae3f985a0864b0bf4495832506be231c3bd85a11536042c2e98b531d6e23f25a9c7e716a52c563a28b149d6f1cfc75b4ee799c21db275bc3250f8537563f287d8989b17942e64325864a23f42d08a9b0ef610746264157918a22fc5198c7102ad0c9600b8015002610a4211842b11420c5419288b482af055c17e88c5117e009c6ea83c10e421c7c3bb8b6f1b1a03b4101833a864b16841a98325118a22fc63687b50f7223843f9870b11d223b46ea8a331d5f1d1432887c09bab055c17e88bf004e3aba54dc5a106a6005400b8013064a192454d88fd02ae0bf446288bf004e31b447087b90e1623b46ea8429084610ac4508315116a1f043a28a331d5f0f043bb86cb040636326eac649153623f439f87c692570d4c2d08017002a004c56c890306ee0df4469832512552a6e54d83531d5e168254dc7e70b43005c00a801311f22a6c2d088e89537004c00b801511f23754450831b11ae0c5445a8c6d11c23adc46288bf004e1e9c3d481850c7e18b41f88a57113e3bbc47e8ee7153619243e087c50e8e1d142158a329537004c00b80151baa228475b8c6d11c21e9c316889f0c36185c0b38efb03a2145c0528a9b0bee3c0254dc015002e004c56c89031d6e37544508315116a0c6c46b837d1df6074454d87a718da2384316889f0c360f641ea82fd006600c40a481410d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x9643dc434785560a3a12ccb1b0fce22f412c8347115d20ae17e87768dfb0df45fb45b78a9239421a3c8b90e761c2c01c889310f21ab45d887c3034e1d9c2a586cb0d921bac53d876903b214a423e82cb101202445198823112e216c52d8505052a0c3c6e142598026225452184190e5a1c2c3da87e704b222f2192c315089d09660098047008a0964484831307161e2c1b8425984b23774450425988320c5412c839f04360d3c0c587b508ae2b9a12cc8af18ca20a2065c013019507f63f287b0833f129c24f8a46822f31d43dc40cb8fe635c2052c20703fe292203bc013008e011417e82ff06022424450878918cd01d61018303067501ce21d803787260daa019cf1906dd00c607588be804f1fd471840178c661eaa00ac6570f89004e00b8015002600c4065838b116a0e5445988ed0726229410486ab004e3b1c01b803318da2384075833b067e1dd41808c828067004c00b8015004e00c4065838b116a0e4c45288ed0d563b1c01988d6807704841ba403391da005c00a801300661c7447c40338fce00ca01bc017002a004c15385b7067d00c6065878b006100ce476820917c61c2c78887b28063032c01d8347006623f421d836d00e601d4687822111da00dc018801500ee1fb411d8b0d014613042c384f480eb00cc47e80730dba0054065803b08763c5a039c8ed0076032c01988fd08761aac1b6822106de1b4c39b80cb046e232a019cebd006500d6415823a8067005c00a801311f2231c45a80a511fa00cc78e807511b600d40fe88a4806b23b4018803500e609a203ac8ed014a23f4065803b085e0db4039c221161500ce05288fd068e009c08b8033033e2cbc03981d3014a005c00980151166231c45a80cb00760db403a88db064a3c1a03ac03b00ea10041ed846d05be09641604325860203845af82591809067e065803b087204841b740a5819600ec21d8c1b0dfa06dc1b740338fe6009c08b88ed002a004c00b88c7116a032c01d80330872072c1b6847108ea0f94200825911b637944524033868e17743f980170026005445988c7116a0d1c01380cb007600cc19280a506de042c2d888e101d6067a052c7f3019610dc05285830d390c963248bc5019600ec01b803106de0db42e1866509e6029434c82d908e9045e1a38325022d1bf6065803b0876306c3f3836d0fb60b9c37e4117819600ec08b8dac91a710ec730482b85ce39e21a3c34710561b6a467c7f708e120ae46e8017002a004c41588ed094a005400980170d5623a462286c91ace23e245fc2091ab61dcc543434791da032c01d8031006a0d1c4678269046e088458586ab117e23f4369836f0e6e048405286790fc10d1e46e8017002a004c77688ed007600cc00b8015002600d425289031bc6234c4638347195e23e2481c8ed094a005c00a80130e3a1c8447c88c7116a082454387710b4e03940768ec491971f840db8eea918b1aac3694027802e00540098027004a3ab44818377118a22d41c388cb0bb6004c00b8015004e0094756890306ee231445a83871196392c06548f58f122d22474c8ed002e005400987f10fd6235c47c41179c0e23a2013c0150026005c1bb8eb511ea231445a80cb0f0a00ec01388fd08761fac1b7811711660e0c4678add036e1f7208bc0cb0f0a0ddc01d843b06da1fac08b8add1a1f1f6c00a8f1495bb032c3c28377007610ec1b687eb046e1f743ed86fd8ad20292013cd0f002a004c00b83771d6a23d446288b511da032c039842f086e10e446d816b014a009c47c83eb181a2e1c31b862d117223a456e889e804f1ef400a8013002e0ddc46288b501961e143f8879b004e22941c188cb0dfa167a687c0150026005c1bb8eb511ea231445a80cb0f0a00ec1b78f0b1a1e2292785c0cb1d6a23d43c2837711da005c00a8013004e134c78e88f89de71fac3cd4d0f8706046c46548c58076343a45fc031006a09a411088ed01962c2c785402791da005c00980150d560ddc01d88c5117e009c36c88dd188a129454388f90d920a94385871f1a1e22d410183330b52169c6e787b116de1fbc31c88e89d6b3bcc4748eb511960ddc7948e078196045c0398017002a004c20e843b085e10dc47e816b014a1f143e1864d113e2b7c7034f2981961e2c065803b1b593ad61bb803b0066005c00a8013006a0e1c46988c7068e23e41f28eb49de70ddc01d8033002e005400980351de622cc1c3834d11a53bce77980ca864b17dc1924f278d6a1adc4004f258c2e15a43804f23833606743e24f21872a046c5724f1f8236178457f4f1d8fe21e6a78dc7ef19d53c66172823a9e2f1fac1b687db1e2b0b9c11d4f13860a1dda788c3e5080231a446d4f0f83961a7a786c7f30f613c2e21d88fc9e130c2c780c5910eed3bfe35586c89dfb12945ad87710b4d3bee203834e9def18b43d54eef8b1a18b42d24edf888e0f6a760c5db0b653aee14583e29d63212c1074e818aa21b4273cc2df0e053906145844707c5345e3e28ab502e52db652d8e58833f04a40dd86a081972db40098015002e067c47c80cb11ea2a2620087f10f69067e0cf88ec8dfb17e437e419f833e235e26988fc905b03ac54440cb96da00ec01980350196234c1fd834e85ab1c4c68b40cb91ae067c47e8b6d002e005400982d5114a23b41da80cb105a21a4104837d05fe0cec19b818107ee) (ReplayFast.packedGroup 6 0x8840fa86d304821cdc1b387e1161625ca5b0cb6112e52e863d884530f71045e3bc8071022e12347768ba10b6234cc35e8895019a2a4c4b18097012a024c5d085b1022e123469986bd112a03ec73d86a9092a1b34104894300de08740388eed016a02c426084e1161a08841334d3392ce045c24a8b8112c52e860388f17022d23c63858a9e822f39fc08b814112de16d44b185ad175e1af435d889501ea24fc3ca896b012e025404980fb1cf60e1c066877911e234cc3f387b10f6a1bc45a4cb490fb5045e0a0896f0b6a258c2d68baf0d7a1aec44a80f5127e1e544b58097012a024c07d8e7b070e033c30f86f5022e1ee41808ba0986f30dc4b94c178fe62f867158eb517c1303e4a1845f04c52d9e648894a84f72bac4b9414184f62d9c4ab85ad181e258c246849502821de435486c90e26259c35e8895019a17325b3cc0f016602dc13d869f12be18dc0a080db0b4a050460780b3016e09ec34f895f0c6e16644b180950126025c2c687a71af61c4c30d89671e2232e20a0c779181e09ec2e484910b9a050449f80b3016e1a7c4af85b112ae18dc04a8093012e2d9c44a80d30c3635ec2c687a716c6258c38989471e22259a0a0cc0f016602dc13d869f12be16c44ab86370ef202c40a081150b92124444a8b678d7a2d9c4b1427b981e02540498097182e1af435d889504f60ddc78c8e7b1e56255c797893f01d63bbc6bd8a67129e0c047394f2f8ef2179408a8eaa9e5b1c9c3d34f2b812e305c35e8f2b0d76225460785b5019a23c635d877911e13cae4b186a91e5312546094f199e22305a78bc5d71dd93c4635d86bd112a258c788827b0efa01bc1cf821b069e0f9455f427b92c61aec35e88950efa09ec788834d03f62bba788cc0f012a024c04b80db019e03ec30d89571dde35ea13dc9630d7a0254049806f012e39ec10e871d1e2107a613d81e89e2b047c2e94f118d761af444a80b9181e1aa448080b50162029c04a80931186025c3d386cb0d922f8c1058203092a14bc4a1826304421b5423d8a4f16de190431989571af616d4067861a982f258c354896701c61c4c3654c0f97c2303c04a8093012e19c43338d7b0c4e257a3cac79512c52ede3f887b094a318b43d3479594a2178c4a985d912ae1e544a386a916b61c74547896e8f2b294435480b5016201bc1938bb70d7a08742f185d916fa254c4ab86c90d9a3114385820912de250c3d887950f2209b25dbc96701c6305a528ca51176e258c5288ec589a63b12785c48d09792da63bc80b701660254049809700e2192434f895f0b9217343268b69092235ec28e861b0d7a034c44a4f0782d2187a775c63716b93b163f8896e94a3258c04b809501261de43cc879d1dd625bc3d8870b1d8a25cc39f83a31cf629444af8ba512a61b6476b4eed891a12e25b5c0b501662daa762cec512de3bae3bc879d012a024c04b89630e3a0e8c73d83ad1daf2f8c4a14ec58f6a1de43ce87b100de01c439986f108a21f6a75ec48d18093ad63338e2a9d5b11d421a841a97ff0bfc1808bff1295387e1818e1e900710a43a387c68623200c1884ea3820216c273cc6cd0ee60cea429c09110a608c2398c0b501661cc2728c42f1ca2062c51e4e5187160d2a725c415114938f62038cca9c631c343754c9994623262703c9bd13c231544ed403380660dc26f9c28d0e0d37b618a83491bcb100c202807e9b87189c326860e9b5f0c8419189089ae30a2c1ed82e90e052c261628b089a8f1e9c3d5872307de2dba6a2c5d90b592fce2c98bf2831306240b54d298e4e2e6a2b7cdaf0d121a2c2b7817d14b1343e21f87dc9947252c00d8019003a2422645c7831dad320e017802d0d9d31d67848309100131ce07d810302d922ce49f801b003a00644594c6d832604123c7c739136907ce110896318da1e4403780710e661e3c04a87db087609040f98d6298db1aac5fbc7370da51e5e05a80b104ce1e5c1314b4987ca107405a80b10802114421d894f129631f4634835d03f6082411082631285004e0098ea2882f004c20b4abb802638f2472c01311c91176009845c86e7004c1b94a75802637b2539c0131be529860098c7294bb004c6b84a478026351204dc013013502660098098808b004c0224933802624ca04ec0130139011e00980469487004c694404980260122481c0131a8d23f60098ca291bb004c64548db80262aea463c01314e501fe009807e916b004c52e48a58026290a34ac01314c1119e3bb87a719ee11fc31d863714e90d0e00988af0092236c1a188c70e16010c46e88e109ea14f4523434380260d0c3da88c7180a16d402388db115e1c2c0218a8503f61a5408188b517c62294133846704d11a560098b4906861ed445b88c70e16225452188b911fa1ce434a89030ecd0d0e00988c7180a16d4024877b008a064c1a18b430209236e5a488c717ee17bc2f98791180a1ed42da819311b5301629f84b897ef004c3bd804500922a4c36d4b49918e16b424a88af15bb1c2c77f4a47802602742c3869711f9240e2bd890491fb004c022877b0092174a476c5390a3923a62f8810491c3125477f48dd8026231c44a87b51ae20aec3998c95096a16b42da85f111b70d0c08248d78c922f4a465c0130ef6232a463c7b1118e1ee2465c5d91a51231e009841108a6117c2008932917f06340b542598822)) (q (ReplayFast.packedGroup 6 0x2e326b3c4110f712e9e0fd86ca864b10443de80b501660e842368325069207ec5cc8a84864b025404983130649218605b895f08222e642cc8ba70d561cfc5428b110da61da43b38dab08f60b0c14e824505e615ec254886110c52e9e2088b991dfd2a3e5d38a8f12ae3b146b3491b8042246a6b3c06d00e21e0c63d85d91a8a376c58184b9181300840824ba7951e255c2f784d312de1fc454c87831b8e31ec6a2879d181213845494a8f812a024c04b84d312de2a3c73d8ba706ee0e5c1d683af1bb12e9e3de80b712be025c04a809309a625bc5478e7b0fe21cfc05a80b308ee10044a78ba710821b644a98d67174937664a58943127e0bfc6ec4da3816e257c04a8093012e19243268d7b1a66186a6b5c5330a5a1a42699c5191129312e311868a970f1c4c3568b870d960f940fd8348989307ac10d4c3b8e422dba60bc26d04d607ac10e4895812601b444a801f051a05aa44ac09500de22540b4828e97c3123c2674b6781b60ce4080894696431e2c62041418c6618c452b40b797c21fb44b980b3016e05044ab85d516321a7a2a7c28f0a3505060a08b21016e02cc04a8093012e16346bd85e1022d050659085e118762d9c4b98b21182e25bc05b80b301620254049809712b61a7c0a0894b0c9235ec31685a501b6052448080a7012a024c461809706ee0e8473d82ff1a6a1eac71d860b0f82200c1f9854e9877305c4b7863f0f4e305c391896e986f19043d54c2b8c7e12842d14c0f816602c40368149028e03340844bf986de35ac1b54baf883a30aa5c2c74708521f0a5b4c7250f520a7c3b44b21927e2c844b14b678fda3ad2590cc1712de2d9c4a9871d16412d9e60b896f012a024c04b85dd028235ec5afc71d14a12c862528b5b1dfa1ea43d386cf0d5e1ac431f82a317091fee05c861b0efe0c5462447958a9215543b346f58a32185a32dc053025d146e3b1870284f71acc3764141816e02cc08bc65d0d3d02e60a0896f022e25cc478896301722a14071811712e6258c3ca896b028225bc3bc80950126025c5e687e70f621ed458d86f1169239ea08bc65b15d502e632d851b0172257c333827a8173258c08b8957028225bc3bc86a9016602c403680970172254c5b48b5b094a173c38587b10f721fec08a86f50212117c0a447fb87ca1e544b5811712ae05044b7893f0ff21fea427c34d019a23723fcc38716be03ac59040b98f2a25ac08b851b00e23c2c0a0896f0efa1de435480b7016a02c427984c10b861b5411080b90f621ee41f2845f06e2252c114894304c607ec37e89470deb05043fc40b98d521e5408b80711e1602dc05884f309821b54368851b0b86124427d80b3017224fc5fc814681731344037807101721af439942d18b1a368a05cc9630f2a045c4ab870b150a075c0fd86a90d92127c1688221120202d405880a71186225405c86dd14b61d041218263101a213c519837700a608c408781bf0259146e32d8963022e255c3bc86a9016e02cc05380950126230c04b869f0b9217344af84c109221b4436a8d330e6e2d9c49f851b0e161b2424f8baf0d7a1bd444a86170172047c3a08d7b129628dc3118bc7837e1a2a5d7c06f00e21cca5b3c6a90ef2172426086d10922173408a88950d7a30ea28dc14112de1ee404a806f012e01c45d7801f178e034c5b3861b043a146c20383470e092ebe0a0896f0f721ec43be8779012632440914b67828225bc3dc87b1016a02c408f894b0452303a32dc64912c6045c4ab814112de1de435480970cb6254c5438b5b0e161ec45b485c90fe62d9a5b4c491099d2d9e08b89630f2a025c07185fd0d7a1aec79788948cb72ebc4b1811712ae19243bc86a9016a02c42688b6703f6196c364849f1c2a2da40718c4b0d7a1aec0ff81d703b622544a186d50982174c699811f04c6252c1bb836096d31cdc324814112de1de45b48c369897134470a85550c92258c3548901014e025404988c3012e1774071895f0d7a1aec44a80b914b6200444384c70daa0b44411864f189635ec37a86169c2b19244b187790d52240446186d10da613042a884c703ae172444380e314b61af435d80b91129196e5b38963022e255c32487790d52240405388c30e160a9432d86d10da613042a881d70ba617242f285dd01c624fc4af86bd0d76312c44a811f129608bc6fa465b92c61c7c2aa8b6712c61b1c38584d1022e255c32487790d5224040538e7f0daa13042e485dd1c2a257c44388ab1896131c51984850eaa168c311865a96cf13444b1811712ae19243bc86a90d9a1b2c253849f16ce1b5436984c10aa2131c2e48e15110d2d9e0a0896f0d52258c365870b0f721ec408b89570d9a127c25384d10c921df43bc8901014e088473f86d10982154426385c9111217744af8c4b104608bc5b34c4b828225bc3d88653189539fe1688e7f1e2225cc5b486530bba257a788c14111e225ba73fc555028225bc38587b11202029c5198e1516d2312a70ac5e50bba24fc4af811712ae258c05388c30eca1c846e98edb14ad2ebe4b1811712ae19243bc86a91202029c04b810b034a17342e984c10922133c27286d10daa17942ee855505a224fc4af8823106a3854366849f16ee044c05c8baf0d7a225270ac221022e255c4b18901016a02c405388c303f6075c1338e15128538ae069861a9a67258c3bc86a9012a) (q (ReplayFast.packedGroup 6 0x18dc752895680db03044b98097012a024c73d8b6512de01c449f806d0756029c4a1406d816a02cc037806d1d5a11da053c71d018225cc49180a70f5102c64b581f312a6025c04a80930f2e39ec05889430f621ed438583e504b502c6038893f075603044b98097012a024c3cb8e7b16ca02c44218864910b08d41b6486581b6025c04a80931cf6252c17f8ed290c3007c08440b180e224fc05980b10bca0522421c0c116c11e5e06087ff12e507ce4b580c112e61ec43da870b07ca07cc4a1884304b703044b98b6504123a720f9c0c112e625ac3d8870b012a024c04b8ed112ae07cc73d8b6510c107ce768895700e224fc05980b1074a300205cc4350fb501c6038896f181603044b986ab00e225bc38e86c9092a02dc4af8125012a024c04b86370c4e255c6bd85b5017201b43c386710efe1fec0688104814f253c1f28b6a80e303044b980a712d61f8c3d887ff0e161aac09280c112e6025404980971cf62f8c54286c9128607ec0f9825b016a02c4036807104ce1e5c36c8953094a255c2d8891b0209096e06089730f02096c5be879883e71e0405a80b10f361e740f982628e93007c3a440a7818225cc5e680c112e61ffc060897311e2025c04a80931cf6029c430c6ab0d92125406089730fce1ed41f28401129e0c045a7465b90ca0bca053c0950126025c4ab80a70e6e218473d865b0e16221232dc0b712be23143558b5b0ece1da42b982c30cb522165dc80eb0ff21b1c19f4861814e1cdc0608973064e23c405b895f0d561b444628957150a2d6c36487670ed2167c24f8573053a09141068885108d029e0608973014e210e4a387ff88221ede3f387b4814f255c05b895f0d56240405388c301d601d43db895316b612946fd871f0e422e5a3dbc0b712be255c0758075018225cc48080a7012a024c461809709a21edc5f18a85041637c43f3880d1846014c338812f1af607043118e1c8f6f03044b9870b0f0e1f9c5a487b68cb702dc4af80eb00ea240405388c317c62a141058df11bea20340df865a8e9307ac46e473199e6168a373c0230979167e35881d70d95038e21d8b568183025c04a809301c639ec05b87bd0182167c4a7894317c61c2c269896f038710043dc40c181c6070c1da80c112960e4c57580b712be02d40588095012601bc03680970c9219346bd878b0c36185c0b5801f023e08742e685d304da13945f040c1951e25ac0e18097012a024c0718e7b06021aac3bb80b712be1b9c060893f070e2dec52a8901014e108c60e8a3b06be35443268a6f0e922ddc519847f107621243668e67114e0f2a373c0b71d5e257a0e1c0b712be253c75780c1127e1b9c0e147138eaa1f0c16788c483872a3c4b58097012a024c0718e7b016e257c1c3896f1d2633dc3de8901016a02cc05388c30e3a302c3fb87a90c760f9452b81c308e6252c5ff8ce7170a28ca373c243012e025404980e31cf62a3c4b580c1127e0e1c05b895f0802070c4a582ff19ce1c4c06d80eb01ba255c5cc83410e621da4373820b053e0cda398c097012a024c0718e7b05fe2a3c4b580c1127e0e1c6738901014e230c5378a330b6a0f045c64713812e025404980e31cf60bfc547896b018224fc1c38ce7016e257c48080a711860cec19c820b17320d0437387690ede29bc6a0882302fa06144078cee8dcf24040538ce119410d062b987450ecd070e05a80b3072610bc23640c1812e025404980e31cf60d043988957024a2a3c4b580b712be240405388c30182252c1be8a630e260eac4a18209067603b407286e70eee0f0441988430222070c7248b0514651c4e547896b012e025404980e31cf60df439880b5016602c438981fb0412250c131822106ba0d8420e810b08da337c09f40c181c62a3c05b87bd016a02cc058806f00da0e545e8811b0f1604fc2f28ae50212253c00f80c1043a1b6c136473185fa2ffc17f8e6b12950d062ed83408e270bfc05a80b301621bf419d83e501b611b462c813e8683025c04a809301c639ec547896b016602c45e78bcb12960bfc1a083ab122a250a1a0c0b5016602c40a3814902162d9c603835e81c702e4071894b06261e2c3bf432587da3a42071c341064a25bc4b387130d5a21844ab86cb0d92038c717434186821cdc3ff87c31476250c20e894f073e1cc21a0c0b712be21844ab8093012a025c192896f16ea189c6bd80b900da0d043858b730e12187c30b8895004205ac18a877f0b722e4647085ac971b12543644b73816e257c192896f0e161ea41f28a630126025404b8b750c4e35ec31e863b0a321be45c88b8d083a108c5b94b8d9202029c46187c3156a2a143aa82a314b10d0605c87010e060d046d187c5183a107451e894e96eb0c946174861816e257c1928ad912dd1ffe39b8bd68683052c05b895f012a024c04b84fd1b8634cc6bd432588221ee405b895f10c2255c0598411016a2e3423683770716252c1cf8943064a24fc48080a700da230c1a08b75040e07fc632834f020e033c1ee894f147629543ff4c65816e257c48080a711860bf418a8ce7129e28ec3ffcdb70e8a37d21a0c70b016e257c43089570166104405a8b8d08da0ddc1c5894b073e0c9449f8901014e01bc46181fb0682086c36581ed0ee21dcc1ed8a63129e28ec2118db70e8a0d7c3ff8a32971b0c9443084111ace1c2c58d845718ca) (ReplayFast.packedGroup 6 0x3e4a752c3a11d493e4e68d8a289f1b36543e14f8b8cde3e2c7c686170abe3b5a5e0ca1b13462f044dc4f91934a287476789ba9f1b10d401184bd16b212ec29d84e10cde3e326cbc6ab1b2d3e3e5148b9f14413e364a7875b0ad53e2e7c58eb3079a05841eb86db096a01fc36e821305f20af27c5cb591f1319bc30b4f878c6e28327c2c349069e0e940834f838d5a1b327c0ca211702286a7bfc223132d3df626988ae99e737946794f7b836a06bc1f14f7994b63dde20f842114653dd6113874d0da53dce33486651e8b006c7a24f718a761a9a7b7c71d0d953db617b843708e93dae2378473072a074a77dc3151df53da67598c6f0c3d3d9e25784f50a6a124a7b2c07f081a32227b1c53b05f53d8604f80a10ebd3d7e18787769ebb1df41a64f5b8bb63a8a7acc21906a13d5e406804e9d8304047604d8b829a362a7aac18d02dd3d4e33d867912353d4608d8f4f872a0daa7a6c3eb19d937062eb8cee9a97046c6e083991a963d2e11b836a9bab19ac6ea4f4985ee098a01dc44d00753d1e21783dc9e8b006400e88bc9e870fbc65b4f41887224fc189838b086e2aec1b84f3f9096205a79ec7570fc13cee189838d16f9237646e810700f2086a79cc389009a04aa601c38918053cde15882c09e6b352c2e94f338996172a798c4450fc13cbe18c831711793cae16c82c0851f1c1438081f7051d3c7e1ca8ae49e3310fc3ed4c8981fa0d2a2e8c5f706261e2c3fd811b1b5a32242e8893e9e2f18b4308440d881e103403f4f1198f635140c9853f00fd3be630d861702c2144403f4ed78f0617642e44ed3881233f2768c7e519f13b2e36c85ef07361e7a6e6c215069105066db81411ce2109c7418dcd18e2351a0a0cdb71d061f1455a865718e228cc0a08d4685130a2400d4ec58862006a1ffc3ff07fa01fa75ac2ff152d102e205840900fd3ab621a83da9d4f31cc1a74e99885e0db2725c28107b501b60368e4a9bdb01b46f64b5380da2d4a065c06d0195004e0368012882f01b420b4e9780da3b2a472c06d11c91176036845c86e701b41b943bf80da0efa530c06d14c129760368a5c948f01b4523401b80da006a00cc06d00310076036801c9a9701b46a548fd80da23f246dc06d11b5231e03688c680af01b402b405980da016253bc06d14ed01fe036807e916b01b445a48a580da229234ac06d0d293a461538a9a9cff163c2c88a369cc7082c54282a7066d39761a682150089396e15c834e9cb301b400e8e5c9c631f6c54783749c5f14fc2da4de580da3792681c0fd0742340a70ec5c90ba617940914e1980da00747314e158ac6185a6f9c0cd024537c62d885b50bd212e26ecc7070e020b8c1474dc380da006c00c801d114136d638087050d7a0b841474da380da1fc452e4d418f060eb462d89bb0f3a1fc46714c5b8f02316a699c0230a2a0a42697c11f06e92f360d78bcc89af129426b4cf382c20f82677c4cb0b91338e4d984d31371337e1c089a699ab0c1c5404ca1845208b410646c183a21a920d1c6110c16068c3604c7588460c1c1b24189835e034c0c44c6581c226a262cc23716ad30be2608bfa983f177c2e44c0f83d63be410f4c079c3226ea600c9a9060e269a5ffc9d91d9e264a5f0c9d90412264a5e8c71d13b12f36069816a967b01b43ee8b3d0fb12aee036801915752f2e67189f50c5a28025dcc6171733155c29a8586972f2d6430b4b8d823217325bec23706d92dde0db8a8e96eb112c5b34b738cf22dae3ab87d896cf1d643ed4b6585d21d7a5b0c06d0036007400c88f8969313dc27c853b09792cf60da8a76960f125427b4b0580aa09b2547c2e7123529ce09085cc923701b448d497399c61e9a243c771090d0f1e12183c690831ef44204089864e022238bc7171d4d240e3bc890292a70c7c4a9475d80da062c03f475b8eb6028c3ae487d815e21f24b7c77318e90f1e3de83c6814b00b4052419f805a067a420c327108102263de808892d700fc6da49678156307a49dc48d1275258e3568e3092bf15a469745b7815e16da4abc0411cb1254e3c58cd4929f1af46f9494b8f163c7a34dc3930d35251e23e8e9685370c6c74c41e78536079a124c2df04910d1e0f683469287034c72d493f80da2c1a48dc01b14e5025e1c58096922b1e2c61f836c9203108c6a848f1823e00ca461c0db06952256338861690cb372c6c9484f8c9a189c344484381ba0cea036c06d12c51fee189878b02360e3c1b847d18f16046c1ca8bf88f2f007c082425b8ee216920f9c31311ba213c00f8032818303ac1bd8338816f0e7c1a440b585460a7c12540958f021fac3cc40718f021fac6c4406d818225cc03687eb018225cc036878100e224fc6c4806d012a02d4038893f075e303a05ac0c112e601b43c08071167a24fa059ce09048e137204bc43b06d90256038893f0bce01b2049c1ed043501be20387b880db03044b9806d0fce01c449f80950126025c4b7871d00de39ec05983ab1dad02ce4b7871d018225cc05a80b3016e10d4657846c816f025c04a809300de39ec4b7871d1e06253a037c0b712de1c74038893f018225cc4af80950126025c1d08c0b0f5201bc31383e50ef635ec3e887fa8163046c58940a783f616a406d835080db25ac038893f016a02cc058896f0e3a01b41d08caf08ed01be038893f016e257c3d487a707ca)))) (q (q (ReplayFast.packedGroup 6 0xb5424a85b10cde3df42a7903304fd3df600c8f7c84ff192413f87030e6e1f04609ca1d0d56304a7becb6100363df47a2504b84fe412c04d454fa06601fc0c980f9031e153a819c7790d7a40da2a7d0330036153a819c09b206a0b742394dd9897a2d6403d807d0c3e2f3468e801f20663762825c23303f141261be8338a08f00648215045a06a026a821cb61003631844574d119a32406436d8b97096a13ac688502da0462aca109c21303f137e604f87631bf1344630b85170b623fc4688902ca033406436d50418eb209fc38150178e3a3c0a7e0c9db1e0626d27dfcfbb1f021b247e04d199a323efc80b503d84320d22802c4d3138d34668028495097a2d6403d86170c3e34745f2878b1a3140168028fbf2079401625d8ec509d6401280bd027202d40fe2b18c6ea07b405c7b485b10cee3eb281dc11d01b140e61f583c8a06f173c0668a42a06b1af41448702a0671de42e74df982b605946fc807ea0631e2c810877f023e1af4022502f8c2e409430f502d8c363fc43ae80cf1bf337e404c4c7d9f5a0d3a600cc7d180140ae1b7836d008a08e455d502988462702813cf690b6240960d98fac9a33192468c50218f16173a68ccf93204234643e2502393be108c4e64d199a76108c68c502193be28846bc89cc9a3334644ec4d3b9a76271a68ccd1913b534ee4e48d3b1a29407e7d880fb0089407630b901716b1406e7278616a03313ac2709004a02f185c7f89015814231ba3e5c7cb17c9404e1d1834aa0133b5c3c190090b9d40463648d1f142d403e17082db057940364e3837d1365402e1428706982728746098a28a01319bc55d50079286172a802c6711849400e14282bca00315a43b14fff8f021fac5814ffd86920d4418c81069ff70dfc5324ff98cde006a7fbc77b062e0c645214ff5869e0d241c78106975f02845d74ff3871a3f627cdc3131f353fae4e989ff108226b27dbc38f06911b063f686c09f130c4c7c44f29836a06c404c831f01b13bb660588ae9b6b1e7464cc39b0dbd2ebe051844e925f1fc454c47d78fe2376a30ecd9716fe12de7dd87a687af1a9422a879c85ab1f5c30e8fc7125e2ebc6da8fe905aa12dc20e83d709623faa1ebcfc7083a393c1eb8569003a32626dac431125d2ebe7e3892f05aa12dc24a86f514ce3be430d809b115e027414283cd0f722d843eb8baf0e061aa46094baf975e22f23ebc435125d187649782d5096e10745ac861d1e0e185c6da83d70fae15a400e8fea87af1c141eb861e9b6b0ba4518809a993300647f54ba1808a172a594ca4b003124be5d08fb7096e0b544978fc71fe236d401080191d6615a47d68b29193136d67db84b705aa3f1c6da844f1dda13ac7eb4eed9c9e187c0b5807b00f23bb46ec4db59f6e0b547e38a4116c212dc16a8fc71f6e290400e8019115e1aac7944c99993236d425c4ff18c2e186c7278fad16513ede25b82d5125e0ba47db8d4f146232643bc809b09d613842d880cd15253fbe4f089bb06020ce27f6ca19144e134c5124f0b938e0e044c2492f96b218746a7892f0c2e257c2b48f0b1b6b01f46da492f96b224bc30f4d4f85d2353c6da4feb95ee22f27f4c0190ac23c1a7f3ca671fb6185a5f6c31917d93f9651089cd18aa268a7f1c7ab0c6e33b44fc4fe1944628a44f88c8f1429179e2e985c90bce250a703ce0713253ea64ee8a271f5226827efc40d069d3f7607089e085ab12dc20e8fc705aa3da40b48fdb0c2e10c421a86490cde1f147a24fdb98de122c04e42d597420b527ecc31306993ef65f089a89f2b273c1be89ba9f130e2c48f42d59f7a0b5420e84951f2a3e227ebc66f0f16007400c8a429f7f13ac36d4fbd85aa3da40d88fad1f7a19d421e801d00323efc0b54fd593b62e044ec4fcf874a0d2a7dec2d51f133da40d88fad0c2e14dc2458fbc85ab3e240e182d498831e146204a3f91f23df445e42d5896e3f3c16a841d092a3e545cb42d596b2187424a8a3f003a00645b088b905aa22ba7c4cfcf1f113f4e1898b449f132d6430e8fd31f1224ba7e9cb590c3d24be00e8019125e12f27e7cba11f9d3f460c68bcc9f9f2d6430b843d083a12547ca4fcd83f6098a7d6c0cf1f593f2e06989431f5a05225bfca1b16fe28827c5ccff0f5112fe274853b097d3b162708489097512de7c584b71f8e3b127c5c4b71f8e3e2c00d4fc9956628a27e3c1b91f8b06c430d4fc3943a2e045114fbb99fe3eec50d4fc18f5227641f589b29f173e2c35e8fb69f17027c7c58023003e3da40b58fad1f7f01ec7decb2909713ee6223844900353e2e7c584b716b23ee430b4fbb8e1a28827dcc1b91d893ede17482e10e053ea61e389b69f17008c25e8b590c3a01ec7c5461d837206c430e4f8b803e33ea25bcf8b096e3ea427580a1003e3acc7d685b09f6b3eac0708fb393c2134c4ec4fb1863a3e6c0818faf842e01fa7d6c18b02d53eae07089de9f5302847c58023003e12e403d816b1d652ca627585b08c330c04594423f8efe07e43c4823e896f3e2c05180a100461864284855f0ac212dc2758c251b7a113a7d3c7ed0d393e9638787689f4705140a3818f02113e8639c8f9f8d662f5230ccf8b0142028c51f844f0cde18627cec8db0f713e6e2068f9987160d2230cc0a10046007c3c5861902d601ec25b8f9789d613842e44f879f0e27da7cac6490f8a) (q (ReplayFast.packedGroup 6 0x194c6e588651cdd43c603e8219062a02da877d09b117141d683a8d80a1db027428e50eb9c9e16d2874cc6d0b69439e1d581d108ed245e35d8519122d439664389fca1c7009431b890499e70c54679807ea1c305a41918a6715be0f8c339828b0031291e35e8321148d437e21884331cb1427635d851921393c863c58f20a1bb0d5c3bb4e198032386286dc5470da1436620b87b89a6f190469b50d187ba0f6c0b090d0a1af0e2c189878b099613247a089532055435611387551189434e29986c8a1a30a1403f47a58e4e1e9477f50cf808200fc36a50cd8a22150261bc3f3186d3cb631d8f2ca19717a42d650c9892a2f740f940938556024a83bc4c120ed431e25387270d9143162a68566890b154424284c6a18726745ea89c694f3422453c50c18992012285fcf4106dd42f607d85b4a17701ec7ce50b9941e36a43b350b7933e2f544e450b58e7e2dc65b887c0a167190431f8b6ea16319742ee85ca945b17c451644e58ba613942e650af93560df44df50ad935a0df44e0506f8132026c1c5906ea1570c1c7fd50a987d60c041e150a7870a0e244bb50a593260dfc4de50a387fe3d1a157c3fd055e0f6a7a3c31b1e8d42864f7909f93c618dc4f3509d8992124a84dc61b0c2e0584286807ea11313f430b48e98b6a23a42d64cd187fa334484444658d3a119434f50998d4613b43504f6587423d9272cc0191cb136be18d8daea12f1dac2e94eab803a2aec7554f4f885e3d3a84ac3f10f55424e289801ca1230e8c48f508d803a059c310508b8f06174a7fac4171fe940264fa857b13c53fe63c18c1e9fd311cc23781d107653f961ff83da974301245d04f258be63a8a667cfbb199d392e3378673003937662ec90088ec315a43b04dc9862a1dfa66cc9c50c6e2702667ca2113de37245094c7d9bb2283a1ecc3db05ae11ba0f9c1f309160f6430b47cd917e31f23d0caeb1fc118561bf89c087b319c40f9848b091a0f3c324849519b10f3e3d08f252066007216ac3d90e0d07ce72581f305aa12547f28ccf0c2a0f3c6278f070c3e1e8404d809d07a21c143b187cd0f62411a1e7c495212214dc2058ccf079e3fe4275461585aa07cc7258fe5199e125430a8c4f0f723c1c275461585aa07cc7258fe5199e125479286151e0e09fc38087cd0f7613aa30ace4b05aa07cc7f28ccf092a18543dc83dd064613aa667c94f0c2a41b2627c77d0c2a313a28dc321199d0f3e848861520da3c9432483cf07c60a14145807f0326422c8468fe8879f0c8c1e7809b0a35424630f83d10e0d41b6190906ca11b06dc06c4ff98cee0c8c0b48e411fd13f9672581f305aa125453386170c363be4846851702ce0a141fe83db0642026c8234e4b83e63f9416a8e4b1aae1e847fc87b903e60b547f28e4b1aae1e842008ff9864212547c08f8b07ca0f6c1438ff89c970c84725908f8c2e186c29b816100fd3f960f98fe70c92355c78388b90ce23f92846c1f31df210243dc508b95d622f2844c28103f141fe11189909d6b3ad44e7507b9b2e1b4a725c3fd1c9541b614683e2a05b0c541fd8ea49fcb2ec445e4dd98c6e27e2275c09b013a026482344bb8e26296213fc70120661d8a0f9c27f176e09fc0f984bb1c9e13aa624c13108d913ae2ec84e1a05e16c225dc4bb20f609fc36c8fb509d607cc2d8908303e609fc27585b109c21e0c6869036897709fc0f985eb0b6212ec727902e897709fc0f9907b092a1b6425d80271892287451489a520fe26ea25dc1f3096a09fc2f585b105aa040c03f83a3081a1fd476a846f0ef60ac41a441f3a0f609fc25d86d903e63ed468ecb5920d93126816905f17fd07ce13f84bb0db213ac25e807b1d8a2d6483d82d503e61de430b861f1bb22f9468e41f3892a01f403d8b5903e60e8c6099079189240bc1a54f8d938e3a1e2118f8c98930f945ef8fbb0f523f920f9c3a30f0a0c4c7438c4903e5421e39f86d6a10b3f945145083a05e3da4637908181423eb25efd0331e4a2f7a5ffcbff135141fe38e8de2a0fb0c4c1c88fd90efe07bc48f507b84fe0b543c087eb157941e630f87a1188d41de08585caa0bf1cfc82f496b92d61b520f9c3130f1636b40f95075859e1544839c1a702e541c62f68ea2a0df246c55d836aa0db197430b40b7881a02da691cd231762276a835c0e11c0d41a627484e109d6197434f85cb039e419e5e6861aa0cb3e844e7506393b621044da40d381a60112830c9df13ae18dc4e9505f9082417a12fc8cf04be11ca82fca3b134d417607f85b09e4b145c7924d9f860e0dfc6cf505b808a011c01b505986260e341a44fd18c363f442e54df9814237e4339861aa0af0f0c0d0815485431db41508766a0ab0f241e282cb04f1056e0ad807ea08300640af904100fd204e0c68812a0a72b8c51050518d9a1b24390904f9e7e0832813c5a70306168a3e5c307139509fe13f87cb01421e84637901b8a223e723e5c7cb04fe1b6c27584e1203612d47ce501d819a011280dcb591bb2185a3e5c27f203a125436d84eb204e12f45ac807b0c3e1f2c80cc64919b32bac7e147cb82d61f2c3d8427f84fe4064331901b0c3613ac2748cd8a03309fc32e9018a09b27dc26989fca0671c041718706a033185c7f88b589a330df41c389789a2327642a7ca3b138d09fe68886731a321b6c68890190fee13ac2708dd9096a) (ReplayFast.packedGroup 6 0x1b6c2688037129637d43858243114a05c47728aad8e7e39545568a851dfe38e43b38cdd1622082c2b9806b08f6222c2634e558e7e2ab45428eff1c721d9c588820b0a523952772c6ab0e7e251446880cb13621b2c3b48dab16160a742cf904e9cab151c72a42c98e7e3b9416489f512fe24744aa88df13f209841c389d317020d045598e7719ba2dec52b4ee58e7e25144d889b5135a1cc45c789630ed22c445758d811d5e159c584885512ad37d6662894b006e1b6c0f98ee51b2e1cfc2688f0d16da37d42da82cd216937d639f8df50e1a258c3b384fd0ada15047ce4df59616433c39f8aad130e283c4fc8387059203ac03a873f1c722bac5598eaf0d02194c16782a11be92db65c989b485932ab471c90cf16222c2c79789870e1a2e0453d8bb11b02384c2cf849f05922db2797c38701d62d8c03a8d8d15d6221c2424ee583e6331401b86db213a3e7428890cd17be187c27184ed0ef21df42e79031128539be4d4838712f537de39f8b9392c62ec427e8b92998b1b741d586db00aa37dc3858cc49bef1b6c01b85e50f7210045888aeb098219247e84dad979a173a679c7b9006d33c686485ac977f17c42d64ba78eea1692578c8a50f712a2e20888150f71252e01b86db0dba104448a894b0f7232541cf8a8b10520d241a8831920f20c5c0838fdb1b612a2e3858d97174d252e6cb84111e0a0e7c02a87b9192a2054736905906920d4418c9079062e040412c8b9916b214e4247873309e60be487e813d04820b942364915806e104436e839f0f721c2c54281fb01ef10441a48351062e03da40ac70b174d03de20887b90e562294396881501ee40bc28c8258902b058440a8cf2915342244b144678f723f3c07e88a4828f0c4c707878b0ff636b43378673127d04ae10c807e806f00dc50e8a290d5604ac50a86dd0db6051c4dd871d11f625c42688c1315de082c1adc7a90656119a0a3ca15143a28a438e86ab11f625c4268839f15b23dbc0fd8829182627846e58e8318161ea431d83e5102e0d2443f8f2f08f212a2095c67f006e2874514871d0d5623ec4b885ff18262bbc0a38037145228745778c130cfe1c74355893911f625c42ff83270f521e9c15181850a5e04ac71241479376082c3d487a707e60cac2978ee51c4904ae3d487a70546190454d910516dd00de0a38037141a1b6c36e812b1366286c39f892912c223ac1218e3b19ee1f0475787c30c92194c20e825f170a2c244e38fa507261e2c7a48a171f2e427212fc0911c662a2a095c03714361cfc0a38a0d0fee1b6c36e87c10f861924329841d06b604ac2eb8dbd1a220fec5788cb104bd04ae39f8a1b0f822834494896111d61fdc4fb8f8717121eac392872307ca39bc12f812b13b10d6e5068eaf064e1cfc494896111d617947518e0f13ee3e1c4e38b890f562e1465f8a3b0e463a440c08df7146504ae6588af0806f051c7f686db0dba22a41ad8aeb09a21aac39f84d31426262c4dc86510ca60e1c4628b1112da24d412187c3059e00dc411880f1112014c2638485025611ec3bb832f0d9922a636e86db028e0d6c57585e509a2192470784d3126a25b450989b9139a1aac39f86510ca60bfc462822f1046222458885af890a1dda1adcaeb06b60e7c19384d104861aac39f84d311ee24d44b68a131316194432990c91b562c445858221115227342d78db113f922a618989148b5f1aac65f822f1bea208c032888920a2127c263435b80aa1aac2f2864921922c445dc8bbe828f0d6c36e86db1fda1cfc3e085dd0cba286c39f892912c223ac33f82430bfe22a44d98147130a0e1c71d87c3083a069c6de89c705fe2e14678817312961e544fb870b0c3607cc16685ae9b7b36f426483931e931e2c4a98885147d252e39f87c3034e0e1c17f8cbf170a2f640b9820f0f2a2134391881a828f26cc2ee892912c219fc2ff83ab03a201544a58149028e271c80680db02320bfc19c83e50f862e1469a841d02e611b42a182f7157522a632e8f49073e177432e873f0f86107445490691a2236f43c5895309961324442906ea0d30e7c32e83fb221e2bc4533911106a122a63e181a7083a0e7c2ee892912c219fc2ff81d100aa252c0a389c71a2204645c283fb15e205cc454854315753d2688a906891530bdc0e88055029211b42188fac86b722a45754037883a0884085835b006e2732119c2331e9122a62698fed0db61b745888b0b0982154488b90731371191603588a90c8941ce324896d126a19fc2ff85dd216236f408589cd0dde08bc83951178982192439f911690a71f0c3bb82cf03c2214a88bc39f0bba36f44e68a3b13be443c4145115896a432a834c5e9198602dc865910f20d11bbe1be86eea2271af40fc5099831e06441a541898bba426434e84e32162062430d4cc38ef6330c7fb511182c2041a887c219042a426c5338a3ea21b43246d84ea38be23a8a885c5d70b6508961128e27161a154c2634f5f9b9e3d7c527510989822c32883c3871319441624f859b0eee0c3c1868a4ea2070c841f042e185c20f72880c27d07b53a5600e8e9490cf219c3bb50ff803e041a87ec39f0432098a87dc78b072643e6442895320b543de4eb830113611ca639486cb05461ea2442c31d110943461ff90d0a1eb34a43b88c2aa1e70cbc2d34865864a21925cac5a90b4603b45ca4e6f8ca2))) (q (ReplayFast.packedGroup 6 0x1cfc50e50698ed6422a814c31d063e28fa12ac20d20521b647e88254a053095410686df0bde40a43978d1183e616b2647cd111439307e39f873914452d462f585ac84ab08343c1906916a228a450d873f191e1b6412a8b0f0982307c6674255a0d228a439f89df04aa40ae51d89cc991f2d4450d906914521cfc10687830dbe178c2e48c1389822c3a5a8d069041a1e0c7d98c13143a1cfc81586d913d241cc50b8c8f141a2d4476a5073a05641a450e82551a2140ae8348a1d041a1e0c36f90290bc613947c6902b0b9141a61068b6d8f0641a436c8fdb0f2235cc7cb8c2316da2dcc1748eaaa0d308343c186df0bc6139461290518fd62cf2817d01d123d304e106902f0db2134c60989ff151b12944f84255841a1e0c68686d906261dfc35d8a3f1e2a047c3b584cf151a188405082551f5a3fca817c20d0f061b7c2f185c9098240bc2698d12a05f08343c186df0bc61724272902b8242435a814c6df041a1e0c2f185c90992330c2728d0d203a42426e1c7810fd635cc3ec87571b85406e3f588f49fb307ec06d8fd89fe31e1480d482b90563fc41a44f4186263d04815501b87223434189907d0efe00cc35d901c9fa33f4476b4ff183f62a1a091c02102453fbe81489d29fb717247e8c76b0c2d3f3e6ca8a1c9f2f1e1c6118f970fb93f361bc89b69f2f38545b24f3187420d2a429c0ed10a53cbe2b1851c841b083401b8f018fce0dca77ac78908961f82772c18d00fd39564e089a716c625e26fbc7e714b937d629790d29a431aac4d94d1f84324162687c7ed11e932f63f68d0e90431d5c41047c98d66347a22cc78908761f82106c4590db600dc10687870f921f72454c517124d1f261748b6d09ca385455d4459806e1fb465e86dd048617fc3e48d971f76116450d89df144227f439c894b1f022e3c37586ed0ece1da42a2856704e21a5634a82f288b31f2465e8d21006e1e1c22c87371f761e9c7c388a917251f2669086db006e37d43ac87c91bee39545b04df78db6348465e80371bea1d643e486f51bee395630d81af09c937de00c801b1bee438c3d34df78032006c38e88ae9beb348401b8df51b862f3a6facd21006e1e1c22cc6dd006e11643f04cbd997a37d450d8a210e7222a26faccbd1a4237d43af809f102937d665e872f03e61b6c36e8037102a10fc3f0877b1f160f9430d85b50b5a06ac2f882cd073e11b412e8348997b348436d8cbd006d370e21e843f16c1357617c846c88b310f421f845908ae007400c891b003622bc02186ab1f9a3dba65ec78709ca357465e8759157636b60d7861a9abb10f45b68aba9a431b6c01b878709ca132c30b85c90ac617943f0843b19e7250c30d4cc5943630845104cbb8f0e370263eca6701312fee73d83eb1b852f3e3c38cbc86b31b541ac8776972731f45104b758f123cc25b8c44b0fb52db633881b5036218843c384e5212d29862238a47013523963c48b74902b3fc4401c61b1f5a16d2276c9a90dfa26f21e7c6bb0a320f3a1a0c77b069508363388c2281cf0454022403781ce287436e82430db6200c50a8341144608344ff84ed006e325440a8b81092a16d416681051d66187c01088ec902b17c42d684951f8500de07384ed137600dc36e8243100628541a0820d13fe289c36d81f30f72070c2d685b507ca17c406d91071fdd13b601b80e70dba0d0450e8a230e1a1aac208839f0f72325440a8349105241e427e8d20841b288c39c8a1d0e1a24e447d89711842252c7e1876914a6127c14e82f303ae217442f8a4f1062374c709820c8683039c50e86ab127225c401b86db11ca26ec276870b114a05c41a0910d13fd0d06355834092971d0c46282c30ed124c638f8b6f00ea0cec6e786c70b4d24563a187651aba28ca472c0e7122a2872429c0e5033d204638f8b94900700dc3f988e48683151c1828f0084bf31dc53040f78f6a1ec420384170a7e14e481785b481cf00dc36d84d10dba090c073896112521cfc4088a0d01ee365c50b8bfb14a62ec46c08eaf0ca60b3c404888b090a1ddc1ab885281ef039c36e803714322044506873f1252258447582431296261407b89b3070e24c4385872b114a1cb43b4834102e2200c4ec8db714aa097c556c3e7053a31a2401c1710e161da41c3892912c223ac0b08ef9214619244e382ff19ce200c12f829f053a1bf207bc7c108221ee4452839f0c921bd407b861b042a057c12c494b81ce1b7436d80370e7e015449888a5039a1cb43e086490bca2f3c77c8d10926300dc39f87c10c92406c30b48118e7e24a44b085ff0cfe032c50b87c117f641d45294695911e218a073c0e70d2a37dc50f469581ce33144a589b7006e1b6c27688a500da1a544fd873f0bae16c41668b708d2b05c438586ab12d224c434a89dd1aee16442a3c6ab0a8d1a560b08adf0c3e437c77a465b8d2a1ed22a3ca85033e1b22276c037038642ec0f980370db633cc46d8511219a2f7c30f84e309da1de46d642c990aa16da073c6dd0db613444a58cc51bea1c2c12185ff1dca1cfc5b6865b0592166455685471726019c4c38eff16220e1c0e080e708f604bc25480531022220a164c73f0d56090c556854700ca1d9c16486390d0232ea32dc6db12961b742688df51dca1cfc5b6870b048619fc2a3ce5500ca019c3b4876716222c2c16185470afa196c44e4ee58dba) (q (ReplayFast.packedGroup 6 0x9f484d809a917f27644f084d313bd1e465118eb51375030617f80c08aeb134c4c24383a08e273a023c783008e19c462e8382828f10d43ee4047808e0e0c339866f0f06424445f85e31fc241047be8b391f761cbc3c88bdb0f3e07cc7c7814711e210dc02b8575147e13242798b990b0e01ec67d4fe1917e178c02390910fe2095454c8be520d52ede7c689d8917f424402383830ce61e0c7f087f1176e1ed42098539117d42466d18047070619248208b391fc618dc3d38aeb210b1c7450e4fe395d628a2671cce313751e8603d80790e69179e1738708808f179c54487a1008e410459c8fbb1f1f2e24842492991d624a44b08a589c97012402285d28bcf2a243d085e71fc63e3c2f187831a06290c7258d0b0d76146484e9033062a12548208b390e162e245e04fe38bc61e0c2e484c91a06299c5d04f8f8ce619bc87084310031179e54487832082179c33786731f1d2eee5598f448f432a241d68bdb177619243d087830ce619bc1d68bdb151209847c7cd0316723df4218828b21c228fc35d8519149a1c243858737171239065d289ee97770eb45ed85e78bce011e2178bbb15120c6c1cb8e410442254c3c18c4103ea011c11d8d0b05be0f6c1f28b391fc63e3a5ddc783072e2b94090842f12a639045dd8b7d110a246c82d8fa38a26185a711ce2314350b8617083e09ac7048455d4d038642358a5ddc78307362df4681878307362df45dd4c3d80d6220c25544e789f213dc29d8586873b28344f38af5141d051e2f1878302360e7461e814709ce173a0a3c783028e046c1ce88f11f452eee33786730b76246c5dd4cf399e61732681c66f0ce6006c6814b7d863611045be508d938e1c344e4508b943a422650a89f12072288a10fc2b7043d2cfe08d8b3ea0f3178c837c6d90f31011e022804706e106460c881d2a0db299c87750698616200245ecf071179319e48d801d1576328c6d78c66855b0ab41484e418f0a0c6c1b6405190162dbc028820504a131f631c81c10d152eee3c2831b177511262248c7c94c3298419181691c8131f60b3906d013e19dc8348c7c876317ec36c83b0a0d314648464a618eb20a2c53086bb0a321c22828c47705b611c2823d0051399410682689fe9e970e647a54cad90822f961d68cac96cf10f45b348bf8c3e2f9445f502b8032007481550398e72370a45bc019003a006c45b502b80360092814c73913f13fd670985469faf14f42c341c98bee07243504fd381da18e42d24fd19ac21d4452b8dd31f9703b42d247518e42082c542435b805a0d6a38cc7510e31351e7418d469e2f0c4c7fa482182ca2082460c8c1043911763f7845c91e3007c4784d038ce63f5a207c40f1a0539462c68f1696e71e1c5b94d2f863e34ba202c4051ca1363e6be8d8e92631c84498456f9afa15ba43ecc8310f937f671c8dfc981f007482344878082121a410c821208123064608c0e9c631e24718445d8bd61172478c31f11e13d061c58f4087b310c41ec4cd1864233427dac1af1f953df600e8f7c9a0701e4681489b862a226a1e3c327078d08ae35b822a9f3f02748374f758d663dd22e8c38f0ba1051e1c7814694c31d645304cbd8cda32f27b9c2f921f93db618090389e6b1e1c79a4f1185763c4201dc78700753d261c98f6c81c71e240714d2f8f1634ba70fc3851c3d39461898e509637116c58d4e978fda3a5a291c52321893c561c58fd29de7199c7b94ecb8f0a3b2a699c0a31a65159e29185669d7f295c5b78a330456293a582c3ab160908ae3a1822b0da539ce3a08a328e9b1d341178ae29bf302f482a438387061fc46fc45398a721cca6fcc3730705370e3868ba49b7b3e7c4c94b6d8f0606243f587990f06308c7cb8d7316e61d645b64c4384da09a417b8240972f037c52744e58f023bca1a3d033068e1c1a1c1c18915aa1392018c3830061139627287eb172e370c7cb4b97972e0ddc1d183ad17fe248c6218f870c6e333e38e89b117c6266a621c93717fd248e4fb89ad1246265a5cbc4e50f021fac0c4879a96db1e042f18eab036206d4834862089cb1e442728b39942623b650684d314291e461d183ad1f6913962728fb511da277c5149075205628a43c88ccf13de2e945cb8bb90e161bd430b90cd1e92145c6fc843716c123b62728fb51f662ce4476898d13fe28744dd80eb18860c04739879106f6273a59cc78303122ce2476d04d0c6e24dc7d947918f06178c2e685c91b7a048426584c9086e3df2272c1890f061e7c2f18fe10bce0c4c78a4107819e062c08343b187621e7a106c9b30e1a26d20c4c20d0f06062427285e30c2e1724247855f176e1fc452e88ec89cb08342f3820d09ca1b643c281891fb61e441b944e5841a1b7c3c284e50bc6047c30b85c9091e157c024831d0efe1af42744815974a2852274c51d00f6419a12ac7f11635062610681890f0629fc76b9051041a062412a88150db213a47da4815841a3f440c444e9a19613a475f861b035620520c4c20d16da40a410681890db24222814d02911460832814c20d03121b648148fe1a0f23f8466784d31f0d310e35584d313fe310c4f85089841a179e3c1861b0c2e1dac2f350298dea083436c90291e2b1e1437a86170efe1dac35e908b1e2a01120c4c255041a1b7c7da87f5031141f62fa8604a0f33eec7f087a7199d41d639f8a28a0e7) (ReplayFast.packedGroup 6 0x13ac5cb85a4899f1e1c38184ce8e2337dc284470382323132372cb0f13b1142633881ab0f0e157c7e285088ac727644ef90611815157e00c90968a131d7c5e744eb9d0642cc6a344e991be255448e89f513fa274c81589f71b96065c4628dab1d061c74577859f1e0637f4827439d8e860e72241c30718610f260aa83c8882f1f9c63b43b385560a421cec22f11890dce38882f10ed1099e13389da86bb12942d3428993da129450c423f93ea28e450641ab816e011c0d54239804208e2109cca106b906ae338855f0ce2028c1098fdb0f0e027c5dc823f0e6e2d9454782891ea234bc30b84fd18de0dcc0d58d971f762db427a8f3b1c290dce05184e901ae026a144c2bf1fb602dc33882130f0e08fc39b839d0bfe0ecc04f82891b2e0dcc3688e2b09822aaa144ce3911ce284c4e28a0f1d0633b45ae8fa51f420fbc14443b391be25544fa89fd13f21c3c6e887a70f921d9c5fe888d0c76120c2a28504873b274c4eb89df1dd6276a133c9d115ea2762109c447013e028c3388787179e1f7454782e31922099c1098671088e02dc5308787179e027c39b8a6706e7365c7dd86d10ece13042bd8e1d1c82428425b42678ce2084c5308a0f1a0a099a144c63f196d099e5098a79141908e62648e1c842719c422387e708021f743bd88f08357123c30b416b8f122dc20b2ca0f141a26c4111899a82b70e744fa411d85be0f6a06bc789089608e418e8374816f02dc33085630c3617a406b80cf0b61035e10980b70cc2186c1b98a410dea035c2848495208602dc33085630bd2186c0d587ed0d41035e04f875902d6026c35e8416816f084c06b8671016e0c6407d811d1652059481d411d8ac6142425a80d7016e084c3388df7023a1d641338779047d047608e8734816f158c284867101ae12d4258821305120ecc04c80b702b50ece28480d70ce20a241098f011496125460742898426158c25884b51e02292c04f8a610eb2026c81a83170e6a0ae43e6861a823b0aec15c8bec81af19c406b82130ac61e1c65d85d70b9a04745c6801884cf208430d41058e3a268a06bc2130ce2292c2b185090ce212d406b815b00f2099c08286e484cf158c06b86710be2249a0fcc2f904cd056e0ad861a81af311c7ed80d70ac6142433884b50962125410984eb0d7a006c51682890eb208fc20b8703116a1dec03f81d3056a0ae40fc904b127e0ecc2364c478ce2158c28484b1042617c43c38ba100362e363ac823e95072c3c50d4a2d8f12366a493c7871719157e3ac8787047f10f43f040b78d7a0c5c10b8283016e08fa0b5c09f14c205aa28ec23701c5105e03d8079124e1cd428c9044843f346466f89768427158c10986610bd2185c10f8c6f0b063e9a10fc2132196158a109c5630a1219c4109821f096a105c24a8d971f76185c27e9010882f420c30d8617202a105a284cdb10ac5100e3e48a20843f084c7ed821f092a3efa10fc671043e158a15ecf6103621f82140c3ab1505087e5df8e048427087c33882130ac612d46f283151fce423c1408eac84af111c88042139fb61cbc06b8671043e158c51683150c2e186c85e8b9902ce142403e840311e2424c8768f2f0a3a0a0410b8c6b0abe37b415e877909ea095c10948f191e23b7a284c61b02ce185c27e85b51f761d742848c4707f63ee2623c7c920d923a6154846c843f19c430d81610c2e299c2b188e9092a3f9c8478c6f207e0a0419080a31e0231ac7dd8779043e084c110901a843f0c8411f821f1d59105e86c8c950e66311c20b4fc1837e38ca53ec94714fa159a70acfbb0dd63f0470a4e5b85761cca20bd0d9082e396a866c52f0a521a2285dca210d5a286a7dfcd971f7d13d636e805709e942d650d87391579200e21e87590fbd158e4018562981b30344e844cf8dea186c26781af155537162bd82a11b7e1aac4628dab0da20b0c5b784c518e1200e4018759087a2f3a633cc670f12328a2f6c5ed1b893f6e3388f009007200c2b1c6710c2e1dac30d87871fb6174c2ed81af1576250c2b18458900719c430b876b0c36028c04f8c6f087a1e1c7ed85d30bb62f3c3ee8943151e0b8c4018c918636324414d506f82020d427dcc32100360a1c7dc83daa037365c3648a53142d3b3650d89b91d8e268a70aca2112c6286a1b9c7e506e52db685c86eb0d5a27a45d28a0c95af26741bf89c6957b1c343b344e989d2185a465ce4f0e0a393c75e87088cef17cc7664013802616b207bc0f70f6a004c87446758bde41ba06bc78101ae19d462e8b6c81af035c33b87eb0f022af400c40d78fd61e0456b88cb01ae19dc3f58781157a006c00e86be9197035c33b87eb0f021af435d8b672169035e33b87eb0f02035c465801b15af19d470a87d891971e043f58abc81af1e04465877f01ae2b5a465c8cb0cea3e8c04e48cb8f021dfc33b87eb203642ec5b3801d1195406e338901aa17742ec864c3ad218b176462d50bb8f0219dc3f590bb157b10f455e50bb9c3200746518fa1117142d60248dd88cef1fac33b843f1ae51e663f7879891bb237448f4f0794e23c1a851c73b14f50ab615683e2a1371cec4f55097803a006c725509193660bfc4e341e383c62852302c39b16f9011e02387830cba177c3fa8ddb0c0a33ca835c9f11fc3311450e4f8f85ae0f6a75ac575131533ee3bd8779051623f2478ca67050e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7433b839b0b5a22d4478ce3514fd22d62ec88b5117302840db858b1dad22d66f985b0912b1c7c61d475b808e282a30ec4c3098a28d22f3ca850ed2167c14e8245209d171e4fb8a030c4628322dfcbcb1412284c31189fc8ad71fbc3d8451f89822c1a134cfd90b4d09267e78c8e846709242f3421d84d609a417c821c808b179402241398efa124a095c8f9115e2bb46054045808a0eac02a8145050203cc0e3812b027208cc2e584c9174104e609580451e6504ae09c804500aa0eac0a2810101b604ac6a485650ab61b641b484f3092a19e482085a70b1a282c25fca0906cf134c501412b808a0a040e38055075605140798233218201541d580450502071c1198b47028a03cc44a812b06cd08ce10a823300350d9e09c8055075601140a280f302022d1c012890511f218dc776412b80460074481869b0b9e1e1c3c1867d006e310c7b3812a8273011414081c700aa0eac0a280f3020222545a3841106ce096425f84c9027201fc10c82f9160a3c5c36c85bf06d21ffc33e44bf897e011402a83ab028a03cc080889506ce132412c44bf808a172a09cc4af09e615fc08acfd70f7101161d580550bca04e436c83691d46045408d8119112a12fc2088367008a13242e38cc31c3a2d141a487790262086412e807f08da12bc2b5851f09e5171e2f281390db20da47518895097e04541b3804509921ffc2088119023601542df8abb0cfa0bdc3f990e68b7f028c2ad824109e63dcc257807e897f16fc25f856b8232045409c86d906d2179444a816d02360eac02a856b0c3a0bdc17282631ee6085403f8045095e143c26485c70925187655d844f09960fec18a83e1050a0a3403f8045095e29122b5c43d1576132c49144bf8b7e179444a81390db23a8c08c811506d20eac02a8d970e5e23c47fb8045116a085424a84bf1d8a2d641198abb0ad619e43608f8507ca22e22b5cd970eb615ac332861d17962dfa491c679184923c62f2889502363a8c09c86d906d2015401184c90b8e147c27984af081a01fc10c8f73201e090244ac3ab01fa207e0e6881e8a3f12fc24985350aae147a2e3c4c90232046c09c86d906d2179402a87790efa123411c84f30ab62aec49f843d1ee619f42c28f648b7f04e436c8ea3023204541b485e50756015444a88b5099213cc2b685c70b0a15fc29a8abb09260bdc35d8fbb11e211b41f285bf216a2882478c77d0d5204c47ae834b03f60f9436585bf143522e62df8b7e8b8f17941d585c7103e07341a645c7875603f409885c6916b3fdc022821504662aec26584f30afe10341a448958232046c08a85e50756015444a8131039a22d455d834d095e011410a8232916b028c45a8023095e09047b9807e916b3fdc72e48959d4604e476284950db2046c08c811506d217941d58055103e036c07e85c7095e40740ea821504662aec44a9041116a1fdc59c847107f6169c2b187710b1a163c504892112b2238c7af8dd0916b19942e248958f0e19e470e4369816e00da1b3c215062e10447c24139823217941b383690272132c55d41398bca0da409c82f7160a085408a84c90b86392a1b3c5e50756015408080fd0262225480e8367099213da44ac023042a2d0400d84cb16910d9e80e84af081a01fc17c83668b8f10346ae807e8b7f2f2c3d5436788c209ac236836704811186051809f05ee09ac49f846c86d30eac02a881f09f213dc0e6853b069b10347ac807e827f085411a826882730eac02a8341027209ac23085e5103d04e609f83ab0ef60d3410a805503a204e42f281448273015409c83690482028c2e384e6827f0eac02a813f0b7e207a421c387060a210a410c7b10a7a1a9a352c55d0ad21a9205fc0bf030229223e6c58d14151cf620887f10f651cd615c807e8e2302dc4ea454593aa3c0c4d742c9859226943598c1f17a90b2639f8a3b1b79062e0c580b71452288439d8a1b21763eec49a85ff12c62af42a28f810dda2ec43e1856705960b22338c70b1f39097e39d89628317128c30b86710316285c12f8db1092a14dc6cb8bdd1f39097e12f86171c9e16b42ed8e0508221ee438586e58e7e42e20c5c6710946185c30d86e50bae36c42d88c6f0a6e12c4841818b019e37047ce807f17422acc3bc82b9083a3342372c73b04be185c27e8e4f0b5a176c70284110f721c2c5b6467184be02dc50e8fc3092a36c405b90888333066c0cc835e8947197432480b70946379c50e44a3894619245758d97016e273c5118a15211627fc60f8bd50e1a13443688c21157a15cc4a58fc30ed2127c14e82f31936131a251cb190c9202dc5118a1d0946285212fc7f304bd128e339866f1e8a0afc38686ad016e25c449c88fb17021b2c24a8db10b5a27c42ed857b094626343478abd0ede07040df873d053a2962330cd23144512de4ff8a8d14390a2614489fa816f19c405b8661149612dc05b86610f0e33e4267855f036a06c457f8aab0c4217743b54671816e198425b8f968b431e2422287dc8a13007400c801b117113a639185a0899f33e41748c22896f1fb405b44039246274a0d5c1670c3502de0d58a41016e3f6c7dd889509fa100c25b87c9172511264fe8c0b13ed06ae28480b70e2219c40d587870abe112421f84cf179e1cdc27486e5098236b456046e58da22a0c36b86e50ee21aac35a86b7007e23ac4b08f87130a) (ReplayFast.packedGroup 6 0x945828e59006e38640248f45112621e401c80bb0f861f1455a875504960dfc1148ffb06c608743b9896f06b2069423d88090b4622c43168342817701247a28aeb040a006c00e8019025600945828e59006e38640248f45112621e401c87bf034e389c113824b06fe08a410e8bd50ade1dcc35a880906c2200445880bb1dde16941a1c6370cb1092e00e801b00322aec48d8342844f2c1472c80371c3201247a28e27083a081443f801b003a0064095802510f200e455d891b21aa089c21486d312121dc435a8f9f1e9e200473d88b3214e03947098dd70b4e18fc02684aa840b006c00e8019025600945828e59006e38640248f45112621e401c8abb1236157c73d8385186e0f441da841f0cb61f040d38719044e10a416286d31212092c3b88f4f040a22cc40b863f16c51c664398823085a08a42b7465b80923d1400d801d0032157c1e8841f112600e455d891b0ea61d54411842b068724243c5834287a339ec01b8e19003a006c00c83d08abf107c0248f45006e386400e801b0032224c01c841d1f3e328c1148429085615bc411441f80922eea095c41f025600dc70c80491e8a1dcc39f8bd482572c1472c80371c3201247a2841f045215bc1bf812b003a006c00c889310f200e43bb8ffb1a6a1adc35a84291046157c400456f962e1d4c2a886d68abf00dc70c8b051cb208a41bf8361021a22cc2ed8afe883f007400d801912121e2c00e80190036242401b8e1900923d1455d891b1e8239ec1a183d1878e22821a1c42f1b5e0dd2095c12b00923d145758b051cb200dc70c80491e8a007400d8019043a1e2c484421d8eea1dc45ea87bf1ff507e656380e0825701247a280778036007400c8b191c95012655d801d0036006405b8d7b009216340128787158a04ac1a1877f1bee1afa024c01d0036006445781f916c22bbc00e801b003222bc35580b71af607e45b08777006e38646ff889310f200e40fd81ff043a0094024801d0032006c18388a100ee39ec17e80b711ae0fec753404998ce012210ec62d1dde431c2d1849f0d8e02fc3d641f9803a006c00c88af0d562ca400e801b00320962024c01d0036006455d804912122b1405b8d7b15763a545548b1317f5012600e8019003622845828e59016e35ec01b8e19009221e401c8abb06fe08a46a88421083e1e1c5628a931d563a5457688b70c922aa41f6856e80e710ec71840438cb61ec201bc01d0036006401b807304b23df201bcb051cb2007400d80191cf600dc1be8afd121100de73d8a3f1d2a01cc7a2801d00360064449887900722db444f8afd19460bfc10e8ce7171a228401b83fd08020ffc1f28b610a420cdc3d48cf70e160a945b780430a121c643e187c10852194463840438a223be430f864907a21f0439b8704806f007400c801b00e63d1473d8b6d15fa328c10e8b8d1142227c5bf80370a1201cc7a287c300e63d143e080730c92157c3b188fc806f39ec10e8b7f003a006400d80731e8a2db45828afd19462e34450889f0086246c37087c30f821074324855f0ef60f6c01b8291055607e25c6c2ff19ce007400d8019112600e451d8d9d08462dec6a88a6f156a28cc41d88491cce360411683cb192e0a6413c4afd80e63d1400e801b0032416c20e8afc843b006c00e801911660eac5b6889f160a010c48d836904392dfe039873f1e892db651f8e9500e62db25b8c49b12ce1a2a5a1c6272129235e00e801b003201dc1838e7b15962282039c07311ae22dc55d80b71af628fc74a801b003a00640248b4311661e1c5498025190a39ec12c812a96872aec521c5e5050101ce46b88b71576246c0398a3f037602dc6bd8e950036007400c804915761e1c70e8a930c92312c01248d7816e35ec51f8e950036007400c804915761e1c52188b31686009431188d70abd290e51f878709a22c1400e801b003204945b885fd14852dc609280b7147e3a543c3801d003600642af864917a62bb447c82590fce2a7c3da88db18da38ba51fc01d0036006451f8f451de61e1c7254a3f96e222dc39f87bd003a006c00c8aeb0f86192420e8ba120b617842ea8ca31166009451f801d0032006c5828e5908520e04449887904b239ec17f8bd901d63adc457820b1bf61aac58881851bea39f25b8c01b003a00640248abb0bba172c5a0c64915d63bca582cb410bbe3a5400d8019003a178c45b8b05004a011c6bd858d0c462ef44574b6d98523d121b5c39708760daa5a0c01d0f06006400d8a42960b1e0c5824b298eee01dc73d4b078b1a18b45de4b058bb2290a57fc01b003a00645d08a430c921e1c5758f4491fb02dc3bd8779083a23f41428aff00fe1444380872b1ef92bfe3bd841d00f6434257ec01d003600643e286490f16392a560c78b1e812aae4ff8637145103a607485a4951f036c08085a513fd1d2e280874b0dd52a363fa85f517c922f61e788bc92b3256405b897094f3003405e8e51169a15342834a61939e02dc4e14a599852273a48fc5ad0f621ed429f88da91bb28a43268a08819b247c06688dc949733644e64a499a4a28a2522ceef0b4e29064f784a5143528e6333869c946b19dc2c580a11be5131611484c50e821b5a516c9c50c9a270a493c5d90f062bf2491c64d17a5241645c8df292072c444ec48f18fe219d245ad03d00fd19de2ec878311e119d62ec87830cea)) (q (ReplayFast.packedGroup 6 0x30a44eb47d59c3a1f544ef85e315771fac3c08b0317ca2ffa3eace1d008e1f544eb87810ffe2fec2fdc5fb157538764ec8e1d13a11f5606587d49c3b274c643870d0092276a628cab9117d308e2f9879e8fcb080c4338e8e8fab1f9401c87d494ef07441ca84748fab1f943368c511da2308c4ec80a113b629dc3ea85c90bba17544e88af513a531463f2866d18a11c46328864b0e22278270cc57b174a1dbc3ca82c718e1385639082071c1137f621d839308dd12ee3d284ba9bdb194c791868a978f194c5e34de7860a039419d48678ee21dd44334b0587821b2c36482031609379639c827a9bc31fb45c94dd785f6156433285c89b7b1784707471b8fc61c6a6d7c57b142536b68678ebe8bcf01a42f34b298d562ca205fc02b017d22f605b88bc98d703ec8184bdf816e2f7a5b0c6370f5d0af60d982bc967f0c648174aed98d60da23a5c6b30e950c7618e8b3e89570c4c5b0431f86362bb2084c313095503ee18e8108813303ec04c415d82ba02620b1c1630131047e08f809881e303c404c40f581ea0262079c0f3013105a60b4809881a3034404c40cf819e0262084c31f01310086010810882db00840b6401f803e05b26c2c9990c5a265a126c4cb0bca172a0c7cea9031e0932599cb330ecd35ee3f68b6d91ca2db2692cd25141535d646e8fe29a8f26bc42089d49a4b34945004d2f8b322d2a692cb3513c933e60e7824c99c31cfc4d58ba51361337e3f58a9899af16fc3d34cd1933619344cc4c6d88ee31b42384aab9556285247ecaeb0ca236dc47e4ca38f1643e20afc15f01310c8e1908322993707442fb869e99231e241b682d916d9166e3b887a70b361b223e3c42914de1f1a63cc7790efa0dc40fa803298db0b6c79b487b8f0635d211ec1eb04790a5643d8883104e31c4527806b052a193c2ca868698d7319c36f475d8b5a16c47b484b50eb9319e02380f70e5e319c0f98d4498cf249c02343bf943603dc05b8a2915d603dc05b8a290c9230b476b40f7808e2a243f883be8027011c00987b50be6102c78380f6989b2a5c4da4c4b9452302c50e4c478cce308a621c99f105a261a61dceb513191d5e3ab87590031303e506870d141d24ce49989b294cf299c4ff49238c46248a5fdc9d513a625ec64289a88ec33d4c3b0445d8bd611743ce4bf984422e7a5f6c6ab17912f767e790c2913f227c4f94bcf93ca16344f14ba1933216344cb4b9792fe16344c04ae99fde27fa018c9a7132227044bc8031137d036606c8098932b38b44d9495393c20c044dd47cd8f9a27fa05cc7810fd602e2499c9ab15ea26b2447c54d04ee216c44780910cae148a0d6c31306de2ba40d688f882971eac30683e502960f7a1a1c34306ee354c4c7838712ea24cc05b8ba101c22e5a499c98f1742266c4cc811b0f1639a44a98f511e3e0c74499899301c22fe41738ef50fb619243f389a30c4e2f4c4ca8bcb89922eee2f28a2e8687263c1c389751aa60ddc1a187ed174226944208b97972e264a154c31b08da2eec15483da97770c6c7c782c0868725d40e8898f174211d423882ed17420acc16081571e562eec1a189a497772e844208993063610041b689a319f61cfc7d2899e974310ec21789a51082264a5cbc31b1cd12db63c488f5197a2db2335c7890876306c65e87db0cd60b7400c4b9383a217dc3534205840a25fa5c6c68b1f821a225bfc41112371fcc3dd44198832246a5b6c66b00312dae5b988e518f2006218cc317063202625b0c0fd071e0d2a336c66b0cd91fe6238847705b60b02336c66d00310c8e19180988ae31fd4070433f81d60e1c390833f0b4e1fe43ba8570867f03ac1c380750d8e210c19f81851d712ca63a090db0ecd2c1652d849d14ad2bfe18a83e095fb0e4c5724aed88823aea560c93b1a892aee1d78ab894cf188c5054a3f875a2f6a2f3c7510e42179a498c9ef09a627a248dcc950f6524263c1907881f303e404c48fd8ca6378237ac6f514ce0262427c9ff13ea27cc804884e91f342640e948d7851a440a21fc43f087a006245bc6691e1d22d608185b09167263439d8986915f0ae410d48a18f4e28a244fc64d13e9224e4f3864d13e121e650e8a0d0c9a280a439cc8311d51d8e3bd8348886710cc1ed47558866006238cc25d08ed196e4e186231389026e3f88ace8133026404d409d873e34fc20688b48137027404d80188ae30614498455f93fe18b4505450993f618b450344e78fe6236c23844cf85520b02255c38f1cd11136081807e883f0c1c3b387690ae233847bb8b8b14650f46101800b00ea0cdc0c08d8486c719ec33c801885a71f0416987c486b31e0465e87e916ce00643358b6a86871e243ed4259889a0062125c3a31571089e29f85ac840b12944be412b8b5a16c429f875c80ef1fc403b40bb9a92139a03bc4070f6901263c187eb16ce2dcc582843f0cf635ca01cc667099d00de4f4870d13d5009666b89f6803b0cec19b8181054e306200dd0cd0b4500660248f45156601247a28077006e006c00e8019004a23e401c88a100923d140658e950ec61cfc47e8c271af500de00e8019003600e445080371c3201247a2850918aa092a01cc0371c32006400e801b004a23e412c8e7b00920f1c7a2402580923d1401b8e19160a396400e801b0032009445083d11b3e2b044844025840a006c00e80190256) (q (ReplayFast.packedGroup 6 0x7ec20887af139e16644b888fb12720d4406d81010932263440b887f095215ec5a880a5021a3ce23d7c3131f31126620881fb053a081c3b489a5073e307c1a883f982062bc2100c2131376104436581fb0d9228544b888fb127227fc24f83f9052e0a8c14e8201040e1dbc4d28573073e41644148349139e278417e8f091ef20f0a1fcc6c913fe127c4dd84110d9607ec3d18a1512e223ec49c8b6f102e206c52b886f07f212643bb85911b9e02940ec89a516a20e7c82c85731052273c4f08f770785126647d893905fa25bc1a4838b139d084e5148a1d0e3a084c123caab1141084e50e8a290e3a28544b888fb1d7627c42bd821313761ebc3558f6f1d8e34a45a842139452287438e8a271d7627c440a8a1517461aac1638a290e3a3324505897111f63dbc3648d29053a125424c8ec1131a091c4f08dcb196e0e24109424783f625c449c83fb062a20a41a78377073e0e2c06d89a5139e091c79c812f021a07040524ebb943a28a475ac71d0bae2e423d7c3f30c7a1eba759c94b1c653ab621890330a224342755c6b11d4f0c343bb4df3892a2b72408c8110e61306610483851832318c14f8e0b00a135fe2f08a72989705f40c0812e856f0adc0c9807e9697322c026804704aa2bac59fcb3910f2134c46e4ac1940a18b44fc404d8bf601346d18a28809b01347c84aa186461dfa026cb4b1542013450e85e30f06092c2fd83a31896011c3c18d0d0d561b5446284c10e6e173c5608b3e969726941148b4b139d312e514879114292d2e7f885fa809b01345a587d714512d2e0268b4b13fe3c947c84ba9911a141c7284b4b943a16645508b4b155627c40238c8114152d2e3eb804d93e22a8450a804d13fe2d2c533c0f71416299c6408a1c969701345508b1b9556312a026c04d0f060e5c36f8ad2809b26344f88b1b098226940268aa11afe285258dc5d9154228544f8898d0f06269476b85cf036e37cc2d9849517511e062ec87831dae173c0db878090f703d42d845f98bf221ea550caa1191626ea550caa11452032c2fd4aa1934a3b3c50e444389a62672220c3db0886110400c47859dfe28722fdc7830f0a17ec4ff8d7315411e163c28a290bf627fc55085eb0fea1e0c3ce83ad1f211e162fd87849543288c2fd878514521c3c50a89ff0872287455089f10bde2b3e2d684951a292a863878ba48f2332d4505478593fe288c47889a5169624bc832475b8fe20e8c208846f163611da2fdca230eb617ec3c28ea70b321f343c187f1159e2a843c84ea7942a3bac51447858eb628545118eeb1d4d17ee2cc804714461d6c50e870d142a16643e6897314521e142fd89cf0f22368403b87d48f0b1b6484545fb8f0a2874356870d16b627c475589bb07221fc42fd81ac9d5726945f18a1c8eb716643ad8ea70f9a322c45187908eb7288c38785990f4e18b43ad4ea7816e03dc5144df981320d2a611c3af184536d641f81530c2134161d184e498bf0bc43928ba284d309a436644399a0a1cdc60f871b18be10f41b141ad862606b464c843911f135ce2f58ed49a0b313c39f873914460d646828a17016e32d45024c4f8e722882425c7851b362aea18fc7850636342c18f4213816e41d445f871d04261ea4781838307ca338c1898aef03f63e62109c0b718163a0c38e88730f523c0c1f7830709a62bbc3a086ab127225c46fa8a57102e3ddc4258212920722fc1c18c8f1c7228ec47d8a2918163a0c38e86ab073a37d43b487a917aa3d0a37acd131476240a18fc7851882366c37a8169063e187c75980191f8e313a534c7ef0085048e2ef87831ff2173c33481228ac3271450a81e314750b0615982e10c36187c2b080188567059c534416b88760e540e88a7708e20acc160815702d532662088b6598da0d225a8c7670ede0a741638cb681df03bc0058df8958b2b144d647e98fea23242ef87830fd23fe42e7866916a237cc63d4b518f06177c6da8dc6946b30243cb90368fd31e0c2ef879d1b8e31ec64c88c9146a2d423ecd0a314411e066f98123097216ca352c19307bd115633386a086b3199c1ac87e90f02177c3ce87d91ae62d9422a86a49ce71d0c7394e9580fe1a7429d85ac9d03199c3ec44478fb61f64223866c9bab375478c816b003139f64c080eb13e539ee3328dc094e71e2c3348a729cbb17647ff4d51845e354267ac63319e90b6e16d80189cb319cc33780189c9710dc21c80189c830c4c85f41af8cda1f7a069c0d3035e007a069c0d3035e05b271ac11f0b992c5e5b7889504161b3a3a9cb170ea63a02718c4a50ee21b345ad82090416080c6e7880b16de14cc29685a909ba03ac02741c59e460712717c9a90faa27744de8c01209138b61be82ff1a690cae355877715de0cac3d447dd887e0d8c3ee4e2b9a1a02625deca650ee62f5255dc11f0ced1f5655d8bbd21921f5255dc9d913262ef43c087d50fd638ac4e885ef15762c0c4ef89a91bee088c4ed4e2b8faa2ef43f584d11c3b1b7c6e34c518f0636225decfb313be2ef407b89d4977b3ecc4ef8bbd13ae31443ea445d8fde1172628c7ef0bd6247a5decc2913c11f5602389d50faa38ac4eb89d30c4638744de87850b1a27641cb8c51177a2742628c5e318a138ae70e89bd0f0a1f541cb85df18a1387602389d50faa27844ec89d317f6322c1a9858d0d562ffe600877697f7) (ReplayFast.packedGroup 6 0x25543c5811b1c1e174c2f289290982135c4a8459d8b3a25522f6caf70d4511ee4b080ad015e11ec3b7896d0e1a032c4b245b392a216762528dea8ab3127407d450986363a62127cd83049d0de618984111f31025e3c48313012d093e1bc896d12b225c4127895d0933189c746424f8a1225a412187ed049e0dfc1c4894902d624f2127c0ad015212644b28d7b049d0de64b880ad015e1f9c3ff89450eda0de439b8b791291153e6c18970849f093c11489488a1302b4057876d08721cfc024897086f302b405483790e9d127625885ac893302b4057870f0edd11ee05680af08f5120640980d288ff12c42d943c9815202bc26d43c596120bca19ec3190139079e1cf882883bb079c0ee86bb0d7a05a43be86ff0a220ffc1f041e783ce3ab40ee85110a2e0ffc159801883cf0c8c19085191179055657c807e809b01340f38a8d02a9079e50e86ab0bf6079c4ff89f102aa2d6c065871d1451079e3f4815483bb253c45e41a185f201fa0aac1a102aa01344938a1d0d5633c450a804d034228744788791145106863c18155142a013450e8047141632d41d68ab91451055669785e313e227fc50a8a67163503be28c83228193120423f83eb06023c0c3d58ced1c7614cc064859902aa17fc31981a118d20cf401580db100e206c417885b01de0e1c2f68d4c834305541f584df19da38ec3d58f030a6611fc319802d1036216c3d68607109a1c74180877703ba0f1c50e4155819216641f584df0f563c0c2998e3b08fe0c9c0aa83c9005a0684121838501c21c5433f8e24834305541e48f030e3a0fac3d58e3b19da06820aac4811e061c7450c40c988fe120424c88f309be27ec2758827107230dc513850907d61eac7818301078e032419e859d01ca05543bb81e70789126628484df1e061c7471d83eb19da1eac1e4849913fe0f1c0d0c0c902f23db43d681d91d622162064c02d1e061c741f587ab0a6638ec676847f0602201c40d849d107e213442d8777041e1eb406481a089330f240168f030e3a0fac3d585331c7633b423f8301186e13ac40d8839104e21343d6815506720e14107800b0343076482b4155986e0fac3d58f0306021674072877702aa068424c43c987d6137c3d58f030a6638ec676847f060231a419e83870056060c403881b102e20fc417885b01de167407287770932079c49c8f2683cf109421381e70791126685486190932079a284c3eb0902137c3d58f030a6638ec676847f060217fc77b86330a1227fc46f891d100e206c40b882f10b60f1c2a78c69067a0e1c077454f87d61eac3198f030a6611fc180854f0ab11eb61f58301078a3db416588a68ab312743bb452f8fda2d9c40a44df890200e429783eb0fda02dc3338803143e1c3c3d685090baa309451c85ad09be15647b148038cce1fb4401884a8bdb3aa428440398a5e00e442585ec902b1fb440a484b8fda1e1c40acb73197a00622f6c52f07d60c047a685ed0672036c05b87ab1d522b0201cc52f0fda00e22f6c7ed064e0ddc1c28387068617b4336843d05ee11d40e8898711ca34622f6c37d0fda02dc19388f51a32270c2f68ef721591b0e2ae86a28ae71e245b5454f8c0e2fcc0ec8f6c8a5f02dc1f587ab202e2c7227ac7050e0209bc3bc8bf1078512062408f03079e0d6438e8a0d106e280a24ec2a51e7e07721e7c3cf016e361a240cd87079f0fac1808481079e17ac71f83cf090217ac3fa8b22879f405c1e74499811a05521e7ca0d07d61ef45548f030e1612045018f8b20e60f3c044854f1d96212c6a24481808e134c50184d31cea27da23fc06100ba020c042805f0102405c494447b8e3a1dba0eec6c303b90cb623f84808617384c2d18fd31d710b1e2588c090b65091668580988403273c1bf89a483830cb45d341bd8ae6192c344412f8d5604ba0cfc78b1525062e1f49054825f084c50a86cb0d9207ec24a819f031615b42bd89f1040204bc4dd8411037a26340e0868b0c920b1c2eb8244858f084c20881bd02e20b1c7fe839f09e90b1e26084c906320d241cf838b1a2509166618349073e015c36e84fa837b0e841a883490ec60404547831306321f3484e84c90bca128c2e4412f93e212545138a1512e223ec49c8209040626940de8599093e214c2d28e1314b61f344068053025e263402a8498825f070409741bd93e212540de42018af627c424a8639037b36c44ff418b82e21b2424a86cb03f606f40bf86290c721a3c50589ff0c9216b40c585db1c09062e3d184110f5e2bc40c541bd8ece1dbc16380650d9607ec4b888fb12721a4434481c1037a1e544c680911466218c1798ec703fe26ec20883a106a204045478d8d13fd067e51386cb03f61b2450a897111f624e40cf80690a4214bc24e85291b564334348876f0f2a067416389671046024443182f31d8e07fc1c48245137620047cd89cf061604341b0419f944e1b243658a1512e223ec49c82010412080c1058b5116de205c2bd880f00a611ec4ff819f1b9e3c4a097c387025d12662f2836909f511ee2bd89f1092a442c06d847b177e263223dc38711f624e409781bf1d65080651386cb03f61b241098a151376104410087af093211e423d831906920e7c689449983f610443d789cf0b3225c447d893909320ddc1cf83a1134a263410380a5102e0c2c086887f06c212a41228ba28933)))) (q (q (ReplayFast.packedGroup 6 0x8f611e84110bca01141d082db19860d243dc824f0c2e0ae429c42db849e128a11ec0450ffe010416482db0bca01141d0878d168a04ec098823d049a1b746a4423d85b60e845a2813108220d240e380450ffe1794020867d0032172c3da84c10992116c235823d01e607b471e82eb0e6e1bd216dcd67074201143ff84110bca093c16d877d0ef60c5418c8cc30992173c08c867d1a562ebc29f846d056a1cca16dc0450742093c38587ff08220d2415c8f650a7e14f40fd878d1b2e0b6c26086cb1a2621e457542db8bca1b7427842c98bca1df43bd8315062e0c6466184c90c92173c08c867d12be0b2433042d785ae133a127c411081e2bc20e4c00505a6315c5b840a98fe602a20acca0b145227fc5af8a1c822f0f0c1e581771ccd02be20e87bf1a4e11b2045c43119960b5c23640418082022c16d89cc8083022c4e68041138618b475189c0808301042fb80b70cba330c0e44041811601047518a4a808300144e2808b139a235426887ab07ca02bc17e8315063204044de847913820fbc020858d1386179408b8cc2815f271404589cd1d4a27045c4871d138d02a62088045074207440ac408b88220e8405489c3015e2d1475280db13820b4404589c4815f02a40808105015e2712082c4111e0902be4e189c10b1a0c544de8411024a188c05787b7139d02be002867f138628b452a849b0d160b4c3438966815310440228991016e3c144e789c5015e0c5408089bd01522702057c411073100fe2f2803f06fe04140578045049e0c2418e89c3016e0e843c683990fee2d921ccc3a1168a0d2407e81fb138e308457889c886cb085c079431d807e0dfc08289c5015e3a944e083a10c4616342d2831d139a036c5a24309815e0e8401f837f061227345a280db020a27141278ea513820d9416889c286cb00fc1bf80af049e0e8418489cd069207ec5a2813b016e273c1b289c71622147c55143658f1a0da2184c24f06110c764618eee861300fc1bf80af1d4a041466c82db9816271a127cea3007e0dfc20889cd020a0f9452587aa820b00fc1bf80af020a0726045838282d72f1423841058bee07443f686a10fda0e840e8866d087a11c420685851bc102be002803f06fe04044e08045063211e418a90a505fa235426880af020a271466c80410b1a270c2f28cc31b96045e05b86491b1e273a082c0af007e0dfc2fb87a31d2e0e0a057c03f06fe04044e080450742273420880af138a07440b54101863217c408040af807e0dfc4e68045062a42943ff89cf015301740028a55063211e417e88d509a236dc7578809111602a402e87770b22131c4b540a98d56271a01fc5e5007d010602e86370b463ba46e587a70f5614c41538c3c807f0174022803f0152266c18c8479062a264c4c888cd09a2045c4cb80af134a02dc4cc8ba10c461ffc4d185a30082372c74184e9187902be02280ae815301144c880a9020905ae3f981598f6611dc15a87f8822f0c64080c10108fd041602285f7015e37844d240af862a264c60e8649198502a60e88045062a264c18c83a10b0a160c206840f00fe02a44d280af147635e439b8917133d02be2c28045081e01fc206858303a20e844cc80af08ee11c417a801903720722057c00500ba01141d081d10b06161420680a9134a0c544c988cd0fe605044d140a98ef61fb465e847705b611c2003c1d107421a840038b930cca161400c840d20a1022e0e8804507421fcc64c40419b0a302a01fc03f07420d2c07e8045007e0e841a481fb133a1aac36581050e1a2bc44cf403f9d461034022841113460f944cb87ab0c6e36144cd81d10b0a17dc08b403d8fda05aa002c0a912721e1c002803f007a01045fe86d50dae24b43b9873716d61f6c489841d06c9021e3c383fb062a051c1ec836280131e2c1cc831c800f19a40e44005800a1fb4057400580ba001401f803d1176010449280a9219e1b5c5fe89390d521dc43b98737125a02dc3f38921126a189c66487ab0e161c8c38084fd0c22182c0bb86491d2211641dc8d42800b01740548939016e24843f389350fda2494313808b0012001c04380051176137c6648b4314be33dc867872311fe201c3b88db4815f24e4054c03f0082421a042c30920d1020e4e989df1dee2752040c28d050a058c0ac850f00fd018638e8a0c80bf18fc6af405d8102020c02f808500ba01840548969049e25041d68d8312e21fac49484ef12a22b442ce40ad8fce1f6a055c7ed08a902a626b80ad015602bc054894d0eda1cdc39f897112b210d43ed87e10fce1fb4324896d12ba189c34640a9815211ec4b640a9893216cc1f288db14e202a44a48307015a02bc3b78e390e161cdc39f873912e213d44b245b3815a02bc2d989710fce17ea2d9c0a91bba252226bcd8309ad153e0ae807e89af1e1c4b843c98756242a096c7f318ed02a62a780fb00be01840408083010a017449483c90b6624f407d84d7049e250405480ab025a360c08589710d363cd22d9c11b123240844aa85e50b650f2626084c9079225422a7c4d7015202ac2a7810b025a046c49e454f849e25041c98d8312e21e2459d44d788f625b426b84998fce153a23dc47b12ba12646c1895889af11ec4ae8607082225141c3837d127a135c4a44607815a02bc2fdc7b30e161dba26bcd7d010a020c040806100ba02bc02f86491c9a) (q (ReplayFast.packedGroup 6 0x12ea2aac00500ba223a2a3c05d0bcd0cfe002805d067d147e02e889489f7001402e8ff487a301741e844f9800a2e3227bc00500ba187220fc05d000a107a05fc00500ba02fa27ac00500ba3ae200ec05d003913c602e80051b8913be02e904e89d7017427544df80ba3f4226bc05d1b59133e0028d6e8947017465b405180ba014224cc0051ebd11fe02e800510c911ee02e800510a511de002805d1229116e02e864488ab01740028546889f017454d435b80ba0d6a0b9c05d000a05ca226c05d000a2e52207c05d000a3dda206c00500ba362a1e5c0051c15050602e800502810f0e02e8e908783017473f43b9800a2fca052c00500ba02921ccc0050b6d0d9602e8956863b01746e84317800a3632188c0051b9d0c2602e8dd285eb00141e042eb800a017470b42db80ba001470d42c9800a017473b42b980ba00146c942b380ba3892158c0051c650aae0028d8e84af001402e8d6c80230014008423d800a296a11cc005100107be0028a4e83ab001402e8a3282d7001402e882282b301740028c7082af001402e88088297001402e88188123001402e809082870174403413b80ba206a035c05d00d504e602e8816826f017452b413180ba2dba097c05d146d03160028310817711346f840af8f962772054c79b0f3a178c36f408b825e2872041caeb0f09012e4e089d3113e3072020c7c1008228b451d89d680831f046138a2d14762752003c3a1009607442f28ea30f1a001c32e83690b8a330c20682b321620d2c0998d1d09ed00fe67f87a6800f012c05483a1007e0fec00387ed03a23a8c2f280450082161445b869f0c92199400c8431163211b45058a290f9a157c16b814a8083012c05483a1007e0fec00387ed03a23a8c0ac8b19193615b402080af1565010618a83fb07421f1420e840f11d20f6a01fc04b01523a8c2f28041007e011409280830116001c3f68159117e031483b8d9c800f1794003408b8bca1a5c003408380823a8c02580a903a22a440458045010602ec3248c9a8107022c3d580831bba157a05dcaeb134a282c4f087cd0abe183418383b91ff5022e4ef8ddd1451012e7518041047a022c02583fb07ca16fc3d58083141227f450d8307030d012e1d0804b0176132409b40bb8742012c3b18351026217942e78133017604de18c8348817712bc279853502720d22025c13100fa011410d81fb026208f401f804507420c5c0f681ef026e02ec02585c10efd012e32485e50f1a012c0a186dd09ee04ec0b54143892a14fc29b87071b2e3e4c3668fcf0f81012e3c38363087a012a05dc3171e61012e3c685e50dba0bac05d846d00960bb412889a315de267209bc31707420d2c0f781ed062e2ecc18b8023026201ec0458ea3008200fc0228137003e0f843c685e5024a031426085cb02661b745a441378bca049408c84330796172a098c08b0bca0e840ea81570262095c0a181c70cfa352409b813b0682173a0a1c2570262022c0ea81570bca0e8411c81430b9e03f43bd876300fe0ac4155821708da0f0c0dc816d057219f211cc2570262022c0ea81571d46179402283a1023219f46a4855b026613c41a8823907420d440458041008a01e415882ab01a611b416482b987c22eba12bc131047a022c0ea81571d4617941d08cc3063a172c08c834b06923d9407e813303f60aac15c82b101a613dc23683e1092a2d642278d4f1b2e3e4c3668bb68263022c0ea8157047a1794020803f008a0e843c684c10992132c12b82db039a01fc09885cd06820d943b141318262039c10b835085b71e341d081250786031416d8119003210c446742db8286173407e8faf0ec5095e1d0867d038e06e446741578bca3a8c1d0878702ae19e41b1867b05b6073403f858705d613242e1831904ae05bc17a813b097a13ea17ac31906a2085c06c42eb8bca173c09b80ba85b70d8c21e86790bca3a8c02283a108da0bd42c3807f01fa050c1a885c309e208e6373821a82af1e1c2f28ea3008a0e846128703047217342658019087a12f42c384fb026e11b417a81570fc1091e06985ce83ab01143c686dc82d71e3410987f702d5022e3c683690bca022c1758cc281170e8416d8399081a1794159845503aa0f0c123801901160bac184440f991201fa184c455081a0e841a58fad0c35091e3378fa283ab179411e80b705b60e6420682b31d46010401f80450742049401181d5097a13c418482470d7a103c2c34455823219cc2e5440f8aba22a2123ce07018629241234309811639645dc42b3816e010401f8045024a13042648319018a0acc184439985b608f43c680b70bca010401f80450742049403e87f705d61fe41fd83990797130406243c381e6039c0a1439980f6419c2e540c580ba001468980c5060e28ec60e8423018634d42aa800b1ad903164ec8b831325030e02e8005060e28ec60e84231b3a3bc469a85551ada024406280c310b61ddc64b83cb05321ba218ec5e51986172c098834a86130c541fd84c90996006421882e119960a1c0b442db838e02dc11e85e507421e343fb82eb19862ee418e84cb06120b6c00c431d8bca172c1b4813709f10c2611e81c7016e01040dd8ea3024a132c00c82bf00ba00143c6821315d6410459c88bf1206194c183842320ea2e246b58b2b1b963a146aa42eb8c9208f43c680b715d6084a16dc3fb07b1) (ReplayFast.packedGroup 6 0x104c1d8858d1482262c1348e01137108d611a861884d30b041c881f513fa025420983b10b1a290450d86ab04d10ea61d489fc882707d402342c18582177c0fa8047143627bc0fa89fd012a0ec41d4c5bf19010b064f783a90582268a1d4c1f513fa104c520824317821e0c1d486df0f3d104e4e6898b13de104c160c3ad03ea1e0c3ce87f50581104e4f78a1b03ea27f43c189a3105a26e476a82c0877f037417a41f5812a104c4d18a1b20ea07d40138bd7139907d604a83bf03e910562be806b1139104e04a83bf075a07cc3f481f59aea284a0f9c7830bde32aa08ec509085e0ff40fa811d0475074e3c18c67124e366c6a28abb03e61e442598b551e221e840e986691bb10da66168a2e8583284c04a804705810d0650982c18b7e23745e940958582178c04a82c100921b644d18341139a3e8451040a98f061fac1d180a886830b0436c87830fd60e5c05441eb83d608ea160c9ef14361fac0248fbb21ca09965688c331b8d090642481d48467063406941ef83de211a041c0e501da0a92011cda314ba37dc077841102e20994452872b0e5a040c78a8f5b02061b6c3858059010616d475e84b90912122c01188af073e02741a082c108d609ac11982408583065423089431a5a40042e9408382063f7c1a885b50ef60c64234849509120654041894319c909966b380ee83bb0e84837417183860c5452e88a50e5634fc081809d08ae3bec0498e3c81df032c0b8840101de37dc0e1870b04ca3492077caf102c23a8407782c082e3032c52e8df71b46077407a817106d22fec07080590db60994385834788261ee20b8c1dd01ea01646d180cb068e2bc43dc81710e1610545088b3513d91056231841519c1118e4e88b3513ad105620a838713062cd44be44159b6e0f1c43984150e7e279c50687670ed21d442bb84a2882b36dc52a8eaf02b221747648aad07890da650089e5135e27542bd873f078e1f0455986530ca210940ac82a10eda21741e2434794ba01b446d845f082a0f946fb8da301960da4288861f08262f7c5e680e11f523ef463c84ec84cb032c52e81dd1b46338436d80f500b237dc1328413068e05c457844138826118c22f8c16868f17fc4398e710e7e1a5c57587670cae21e4449857702b21d4409842658bfe2bac43c8be319a1077607a80591bee032c6d181dd04ca070c385808a83bb368c6fb8a5d01960da4045870b0f720774209846308be305c7ee42659bee368c0658a27142a282c4f0895313762bcc07a898d070e2dec132862511f6287404586ab1cc61c2c3bb81390f72165411c83e504060cda132cda31bee289c4f880cb142a26ec50580f5131a0e1c4f08b7b11f62f4c0de864f10f2022c28f84f10e86056207ac5db01ea176c37481c30bb620546fb89e10bb613844ea80cb17f503d652e86e91bee032c3dc85b103860f94229845f01b603d453a80e11c5d03d61d5881714ba368c3dc85ad0b62118c46d84b30a6e03d4383834703e21b6c1324819899a329a40bc6bb0d7a21ea40ac81501fe2bc472188da902b37dc06580e081ff03fc40844e1a0ba1384578851111b5204e1c28d5a90230eac40f480987721dda403c70d1bc90a5639c87c904f636ac3b48295128d200639f8bbc8e37016c4ad43a7876201241d3899914060ec44008a090ffe1c6a400c3b10092280c38e83b106b228044b983b1100239744d7408787461fac0434801940a280c1d3822313311f2e355882a89031e0c1cb8ae5085e12047a3471b935e088c50244e58e8a07521d8c4e504aa013427283a71a8e1e3440043a7874e0ec44f98a030f060eb43f88f1d14ba1b645028af513c90e9e1d883a70e3616fa39ec80f02d519d63e58d44874f0e9c4f983b18cea0ec43f88a088763280c26987eb00990e9e39e8a09074e260450187830e3a321c1d889e48e7b1fc41d38cdb13011c6e1ac84e5897e01321d3c7830e3626bc1d384e514121cf478d8a008e7b1c6c4d784e514120e9c5ed89e5100e013439f873d1749201e38d89af09ca1ffc504473d8e161cf2272c71b135e0e9c40389e50db213941b3804c900f3114501471b940603ac51f8dfb13c90dae21d8c1b15321c6c1b185bb05ce0daa400ca89140d1fe66c08a048f9f0c543e7475b82d62144118425d91b6246a0d6c39106f21fc43ad825d03591f363f88d888f9731ec48286768f5b22240b5479b81f6047c0194791917219da3a7c6dd0a0d1c5633c8cba8e0708547f943a5874a3d6237ac0990b611ba682e88a48dcf2844324864d0c2e281a36ec85503a9096622582588d73088404b460382b21ae20dbc1b701a914962ea8a128007000c161c73f0f2a1f02001cbb105862acc0d38157112e075439f87c904f61ea43d3818505321494301813700061412161c73f0ed20b0c5cf46978e7e1a1e58487688cfb10e4701466981460e4c7258b2c8cc308540f34645830a0aca30eca1f136a0df44e441ab8ce606aa30cc28d2225184e309860f077218a409c430b9aa626847e689ca854b07bc0984085894a2a1c36482a509dd0016002808480bb001402e830a8c0f01746b245fb80ba001440845e780ba001460c45cb800a017471845c580ba2c5a2e0c00500ba345a2dbc00500ba39ca14ac00500ba0a522d9c00500ba38622cec00500ba23f22c3c05d000a2c122afc00500ba21d225dc05d000a))) (q (ReplayFast.packedGroup 6 0xd6a0fec1fd046d0a3e09b83990ecd08de502870f0a560d9c50587ed08d633b42a283e507b609bc6f241fd940a000e3878002839707f450581cb097d07f61d38a07039628242b6852b06ce26bc3f681af007227542238cfb191a28120e5c52b0fe6072c3ef80cb0d261a640fe8f051042396a0e5c367135e072c4e183a7140e0df4295867f141608dc2d0828f080212e2147c7f30ada1ba423981cf00fe1eec3968a051b322af450142378ada072c11b89c30fe614ac0e883ab08ea068423882f705f214f429a840113aa0a3c273cd79140908de1b383a70fe614ac6a3840119d23fa20e5c7f30ada14ac1b389af0396266411b8a0b1a8e100418d86e9140633a41118473140a073c769807e846f1e246ea41cb8cd61fcc2958367072606842c28059046e06bc0e58a0a846f0e4c0d0807d05ee08dc460826283431fcc46d84e708de073c0d041cb8fe615b4295807d0b0214f429a86e9003210040e5828f08ea3664693466b8fe614ac1b389af072a074453b847109ce19ac20085811416275442082f71afe0062334c1d10cd21a8a362c07b0f7622943fc452b8d8a14aa374c53d0f751b8e21887548d8b1fb462345a18ada33a2295c41d1566282a202c42f08090d9e36283670b42200c50286b30a561b144018a050e1e1fb4189838b08763244657846e8a57200c50286c511c6270c3878bb50e721e9c5ea852b0f523a0c3b4874d030a128a282c70d0d5a1cec55e8b8104be1bb46c08bb10a9614a423e8505059621541cc46c5820a28222b7c173044215ba25cc9d5074e281c25c83071de11016563840501a628f21b3c36714151ade38e8a028d532b6c37a44eb9b6e0564275469794aa1a26355875309750cc636583310f5119a6324866d15d6282a32dc5d1000d0d6e471873f0f4e1d9c2958644814b134c50586ab14020e9c50383e511c60d6c4d78f6f03f6252c59480a51302196c3d789c3070219a44ea831d060e05642108b8a8cd31ebc4e1831503ce2b2c1a7899918e62f5439b8a6a8cb725cc50041dd8302113a052c1fb07ca02940ee89f286b71aac36586ab14020fc41f988e31296196c5d1835a8cb73b1c2518d2906b518663b48cdd094517e63558a028beb08cc1ed41d783ae1d6a19ac6b70471001624f86c5000a1dda052c3a7140e02944f2800707ca07ec1898fb6814b1c742cd81fb11c630ac3d484a51dfa2d6c1f282a3204e036c19a86b10d5e26bc27780a506a2037c1d089808b4302dc4ea856b886a398229bca03016e28720c7c07b0baa063a278c5ad0b6212d407c807e89db37b424d855e875f0a2c00c41c99bda07221c8c777061e0e42018c031139a0ebc4e78359138a02dc4e18cb5138d00c61d789cf006213c43c185ef138e13b44c88df7049642345f189a689e30ebc4e787e3006213b470e43afa00a01dc4e287bd075e29644e143afa00a03dc4e640318062270405489cd008e01dc32d89c30b1a0ebc3c185e304963952018c9c7138202a44e684ed075e1e0c36f809b006113b627685d909e113b64e080a9139a1e0c1d68f1d138e1b6427689bf190e012484644ed8db226fc47884ec89e31e0c1d68c5b0ad50ebe3c183af09e201c429b87930be615ae55c83828a6f0ebc2f987831d8513c662883af8f060ebc5f789c101521b8a276c9cf138202a403b89c5008e196c5168bd2852b1f243a5850305290aae62b86890f4e1eac155852d0785138663f89fa805300a40168250815717840e880aa871f0e246f742a983a20e3c1fd842f055112e64c089d50702108c1838ce70b8112063ac836288d71dec740446985fe392222ec09110c5104e4da80eb130d056e11c88908247008407340a981521fd43c184130152048c36f8ad48247048c3ea80a90bea1e8c2cc8359009a056c546884106b2338a091c0a911461e8c2cc80a908ba0d64671838301520bfc2cc8047074e16343c187f51bb61ddc3548aa10992048a22ec5f506b2056e3c18ab7169502a60ad8049015218dc22e8c0b142d117677580a88347141c0d14153937e36844f540c5881a031205ec0bd02ea054a0adc0a9009a16640238c29074d02a6234815b08ba1e8c59c86d9015111a60ad845d141a1b64667445d941a1c740ad87a3167234143f589b117c624244cd415b8b32117450a804902b5118e05c87eb0f060e5c2d0850915ca15a45bb445d8f7a23b21d8c3ef05710d063268c1c858325f44bf8985172e2f9c4c14077812a0b043f7834100ee004e0098401090101de2b5870b14d21e0c22e807708c60ec417f89331369118e4e489c7137e27043568b5a876301dc3c1845d14d2118c1ac87ef00260ec46cb8a8088c727dc23189ac8683025416087ef0f06177c3ce83ad06ee1f5464588a318020d6407b83b101960d04234846b152e2722235c359009a108c54b8a65133d11a62c689f913823e845d04341868219d2231c0cb13f21fbc3c18223132e104e1d68cea87231ddc37586ed061a140c27f827105490d063f785f8858302542fa892f03eb1e0c2fa87990db20d64026824b019607d454487d5084609a684689a7138e2f8c4c841f586b2032c21c87c3009902560fa809504d2284c0238d7484d309a454681f513fa025402383b10b1a286c5a589b905822fb44e642c1a0fa09a20b1c16307b909a61348095082627bc0fa88c9068109a60fa89fd012a) (q (ReplayFast.packedGroup 6 0x4720dcca8d0fd104d613080a915120252067c7830be634446114043808601dc0548a6906b20134067904c80870124026873f0086025405480cf008e227c3e040438fe2010a07cc5690aba1a7a067c1b901f2004c3c18d03019e04d40ae82b4826b17642d6807b0962122482e8780819f04d43c18d03037203e4123807f18f6033c14282b586461bec5504285848e01fc2598d44819f033c68586bb0a1e0b52123c78301f2176409a83fd050a0f6c1ef877d0646402c526848f048d04d63c185d9037203e437882270de63c446e48aa107be0c7c03f82b50bb21e0c2d68c7b09120b342e7813518910c7e03c812a837306e419185d91b4624ec2d641b98f0603e452381b9050a004c685850b0bb20a3c33a41b981f2291c3c181b9063e342c06783e2863f06e407c877d062a0c8c384848b0b5a17cc60482cd0d4906e62d885b50bde232a07cc78301f20f540dc8d0b019e31ea0dcc7831a0503e63c18d0301f104766648b3881f3047407c845308a22b4208ec4351b460254371811d00721e0c68586bb0a2a0f4c3848707037215743858cc9167217ac3fa83d681f310d4026811d1b461b8c20e878306462a841f082850dee1bfc07c8ea9167e1f1207cc0f9203a01fc53f855b0aca1e0c2a085ab206d047656f86e28027004c18f83970736004c18d84f10f061dfc23185ef023a1d72231c01309e21e0c5768ad2873710bc3c186050736004c18d84f10efe06ac44282ad02d212446ec401388c6004a285c5f310f5004e28580130129142e3c1839715ca142c3d180391672189c01f85278636342c681811e879b0f3406c450b804e13c629384f10f060e5c2858c408a4f118c0098095009a02a44fc8783072e2fe4284450b9a061aec3cd44f180260254054826080271fc400944d98faa277225cc04d144d0dc61048ec710260cdc0c0851e80670c4c1b887490065077e5cf823103be003c29342578ba6088488440c3956a0c1c061800b04ad09360848259023619e412643a78ee23b82158c279022d03be2658018814b0ac4303868e8083314c3774039897227cc02089af014a1e2c3c389c314161cfc3e08a0b0e7e00e450088e30ca619442fc86d3045e0f040ea84df140502960528a090072280425c89f301de0ed402089af11c60e9c50286b30e722b8c20b8a0b17622acc7578653059e157c17f83c10eed0e9e25c80a5141201044d78df714162bac5058a030c921cfc4f9803914020e9c50388e3097e2c444f284c10b92174c2f2810b130239f41c381290d061a145d38edd0ecd12e60528a090972008c26880ef082e282c39f8041135e00e45008ab30f82069c32884d905fe10a40b588890bf216bc36844e78da61b5c35a84c689b30ed44e1855f16420b3c5f544b9808226bc50284e7140503be0528a09008200e45008a030972134426c89f301de40e450244d9940612e4252803914020e9c50386ab13aa01044d788e3150e082c10184d91016203418883090b4513663558a870412129426c804f070e38045bd85ca89b31aac543820304162d6c25284dd09b214b4261844d010618e42e585a6897f1294355857b150e3bfc104820b040617ec26e833f06123d5a25cc039140212fc5028a030d5627540528a09008226bc6fb8a0b097235da276c78716e62d9c3ee44b995d636dc52a8eaf09722c4225fca030d56010425f89ae89cf1aac25fc739046d12e63d68484893b0b4c276447788561f121f8c3f10e4a2d82235c74108ed11762bc8e448083010450480a5814a280a1f9c3fb062a0d3c1a5839f043501063ff8a0b00820fcc1108b0b140501064e187ff14161cfc020899904522314501404194060e7c3ff8a0b0e7e00e43558041105207ec365806f8e1601ba223c5ad0b7d1106189838b0f160424563846d024223e21f9c78b012e282c597836787160c4c1b6429b85362dd41458362814b00e438e8eff014a1ea21adc18d003d0b162538efe8077088401d428f893a13c2119c49d0de9073e18d844104660f8a01cc28f141600e46ef81cf14160a3e01c873706ce26bc50186ab046e200c50242378ea2088c3868b810dd61da4594894b0d2a159a0e7c1cf14121adc11b41cf9e1a1c2c11b8a0900721cdc1b389af051e073c4528a051406088c5d88d810e2e1da43ca81a7058a0ba622e83c4851f1c2c11b8a090fe600e439b8b32846f00e439b8367135e19fc3d38e3b0f520fcc11b41b985d206e42b4801883fb3674673810d025d072e7ba86b30ea631546c08bb1034e157a01cc039141204b40fe803914121fcc0e58367135e0e9c503837d070a0e1c4e18999130207447a4866883fb07f45028367135e0a3c4cc822314050a3e01c8a090a560a3c7688a0a851f0d6c1c989c303fa0a3a1adc367135e275418081fd140a00e450487f30a56238c0d0852106b636645018447157a1f041f283e707d2152415c86c4888f281450186ad0e1a2e0419c86cb092a11ec5a789f286b700e4504852b03421fcc1b389af141606bc3d88f0505ee14fc1f2833908ea2d3c0e88e7c851f139c4ea41fd8072032c504403986ce26bc01c8a0b03fa38ec14741fd87e61adc3d4403983fa14ac1d38a0706ce26bc3f681af0a5e33ec01c89d4851f1adc147408185160a1404080190a1634cc2a7428f8cfe1ea43d3873f046f238c3e087c3046e1a1c14742378c7e) (ReplayFast.packedGroup 6 0x142007c00f04490d0e1898c90800300041e843219906161a18fc62d14f104f6796847e8203040409e430b8bfe0ea2171c3ed07610b7e03d8cf885ab375c2c441558bd20552160c78b0f35020e0158082856b00bc27a42ad805a13ba152c02f099d0a3621b8c58846b0c8411a42898d76206207fc5f101fd0a1e1c58e40827f0e3409f428585ce1d8213ec39f06990206146808084ef2cc40b142659cde136212ad0af01a5092e80680a8848f42b406342459f2a12e2120c343031908ee30b80388427188401c41f99762054a0fbc11b1e9507d6081807683e70db41c5839301c1004e00984e083e3004c30e41ed80260c2a0e9c0130dcd073e0098212815f004c05741b9802634c2045c013011506ce00986468363004c14441ad80263fb20d5c0131f51067e0098d90831b004c4d04189802628420b1c01311e5054e0098a1e81ef004c4e540e380261fda06bc0131449034e00989ec819f004c2fe40c7802627ea062c013136d03060098988816f004c36d40a98026286204dc69b086e07e204ac32307b902263c38d0d016e0e341898d0b023e38ac06c836f069606c47aa40778b6216d42eb8c04809b27342418a1a8097288450d89fd14822e02024c44506361e2405b8049013e012c1ba80d705be0f6c1f18bab031a05b2025c049014611143c480b7039e0b7c171828716ea047c59085bb0cce12346cb8447080a00fc18d80e31f763b32024c31b016e1114024804d0f12012c0fb877e80af365c376899f142e3b1c4da404d855a01342fa404980ae1e2418d844506ea088405b823b03e201241f181b316ea1cdc83d40578f122bf2026c2ad052201e4069404b9ef601261ed835b07c5011e19181628063031c28184ff0189009e1f281fb0f5d004e3c18027008e004c01885d904963c9461d4031804e39740234013804e011c1d190c50f06009c02383a300ae134456986df0f06009c0238125009a012c6b980950092015c2688b390026074c71b80388027004c3ea8c1d0061012e12a80268093009c02383a300921fc456840498c9201343c18027008e35cc1d1801315a6062459f4047808e1f5c0238e650111011e0138047015202543ff8077008e02a404a80f70092171c50688790181012601380470152025407b80390b1a015c20883a30f95011e03b89f5004e1e3402384b9016e00e402489f914be1ffc04a404780ee009c0098783008e025407b809b035a012a023c0770f7a015c2688047109d01de6458027804e004c05b80f7012a1f541e78ce2804f033c0138077135a004c3ea81b90fe2297401c89f902a6327c0264153804a10e44fc87d712fe1fc44fb8ca911be0dac3da803107ca236c290837b00ae004c3ea86d10986035674e87171c8e2dec10182a480ef176403b892f0072009c04a8627002624dc3ea4077804e19fc03b85d90072004c3ea878301aa1f3404a88371a82319206ac05709a219d203bc05709a20352013c0cf00ae13443c6802713ea01dc06a84b880ef17643de815300ee24bc59c41538f7a1e0c3e68b3880ef004c3ea80310846176487b89b100ae13444c185ad06f6305433b4027804e033c00987d500ee03244d6402786b201343fa80130faa2b4401383ad20bd033e02b80a900ee025406787f1007216346ed8a6d06ba2832067c0cf00ae00e431180a900ee16642c684d10b4612942d289b31cca03ac16040cf8072188c026864d01832f4c02bc0570182278c054809500ee033c02680f70072224c57540cf8092030402b89e30152004c3ea80cf06a6025407b8bcf02a5033e02b80c113c602a404a80310fe20daa060c0cf018200c42f18cde8183033c73280cf0bc6316c02b80cf03da01243f587830bc62c0c36c80130faa0c1c05b803906ee067c3da83e503e6163462680c1035507ce4fb8997135a088c4fc419f8026067c04a41ed8fd62b320cfc0a90805033e02b819f0bc6004c3ea87830112033c12581f501c1067e2f1892f01130254054904080af02240f6804d04820914123831303e63a8c02b85ef0f062c0c72584531b82132c2ad9013033e3424683901e848f1cfc570812121ae2c0476b4245809a004c3ea8ddd006109060f985ef0482338c0268247048907ce1d681f2848f004c2b887d4848b004c65687d48483004c3ea87a311e201dc07041ed8bde1fac5f2804903da26744cf870d11c217bc2d641ed8bde337c01880491b2e10e45ea408981aa17643c1804d0112092c498408980261f544d580890fe206e606480948113004c3ea89ab03722b441d680888373004c3ea8077191603244d541b7816e00e20d5cc31130904f618c8cc3099206dc5494135868a091208ec6130c4a183a06ac7eb04c9033e3c183ad157102e60f683b2810f1c646364071827a23e2021c24104ed004e02180130bb2177c0238a89012a3eec66b4013951204d404a80a9002641044cb89f7010e3b3c4d640138086025421c8135002600c40388359009a110c6cb8bd480e301c4021872f023a00e406781ab0086004c3c180b901aa33cc3ae866f1cb20ff413e86e307b5035600986748173004c3c1832301aa173c24485ac80e3004c3c187eb18ba01c4132867b01720c8c06a8ccc817302e43c18c5d06c60b8c0388435010e0f8c1668c7a823b010c04a8cff023904d609a88f1012a06e40218cff0bb2319c01c83ad18b6))))) (q (q (q (ReplayFast.packedGroup 6 0xddc0918087004207440cb841d08e21fcc1c1419781ee087c01081d1010e091409181ed032e1fcc87382ed0f761c2c3b7856d0bd9065e0438382804303dc04382450246008412a824b134e0e1c46a81ed04860ddc4e2817f032e27343e2871d1e5a3a4c67b86530b6604c20bfc41d02fd065e07b802104aa269c4e2857b010e09141258387043e07b41218d81162a07c43e2865301ea091c25284dd0f86013c3a3873c82ff15ec08a8bd3164e06ec0bf819b08da0bb43b7876d0e421c7c3a380a4822b194c32887bf0eda0a8458482e8810f021c4e681150495021e0db80f70246092c10f89a706ee1e8c65a89c503a21fb42388435010e0fac4de41498582051e031823a82470f941258087022b008412a80f7043e23544d38115138a12fc4e080231b6638840f841158fe603dc10f81d10bc202ac3508b190489021e55f89cc8043008407b821f010e065c122824b138a134446a86ab0706236c2008c010146390c4e040a38e7e1b443bb8aeb0b1e16442a88653028d008607b821f010e065c12281ed00aa179439f824b07061aac01080a3092a1b44260811509e5028e0cb80f7043e0e0c125812301462702091c0f7043e021c4e2824b0d5623544d3819d0d9a3bfc31c83330406147c073c3110b4d00860cb80f7043e07b404389c5048a179402a84cb004213cc5cc855b185208ea010c19701ee087c1c1824b092a0084051c0f5211a3bfa010c0f7043e00840e68087138a065c122873f014601fc149854304961aac26888d5048e12f40ce830908f2384436840a38996028c10f85e503da01542bf8d0909e62d6461482c10475008615b80f7043e07b402a83770bca0a040a480211b622184091402186ee03dc10f81ed00aa17940a48281032e0e0c15b824501ce01fc6ae841d004203d46c081f08043008425e40e7896a12bc43080e6856f065c07b821f010e27140f680ff048a092c02a837714b22c4426081b58bca052465c803916b22e64279419781ee087c04389c5036e065c07b821f010e271426889a7049606d46fb81f1211a06dc4e288d504d7308477f82030416252c14a41b5836e03dc311819c832f27343138c0b0495021e0f6805501ee0ddc0e885f7032e05240438585034206d44e787ed076611c417c819307fe106a0dac0f7032e160c04381ed00aa17dc5a381d106ee04640da8018832f087c2fb819704d609120dac2f70369065e10f81970cda1b02135c5f703a2411c131c7f30d4d06d623a87f3208d021e2fb837703da01540e88149168e06d41ee8263152213cc64d82450cca2d04823893f05ee1fcc7b8808684c707b41bb85850b06006421f82f7048a24fc043c26b04c60adc82387f3010d0f760f680550bee0ddc0e88b47036a132c2e18019127e10fc17b824504d6138c61c9046833b1aac10f85e503da015426888d5134e0ddc3a88e1307ba0674348856d0a9215e41f180ed066613ec03586cd0eca222c24f84c7161d0f8e2d285a90b1a12540db84f3185a09120cec21f06ee06ec0ce814901b616942c7858d036e091424d83e1828e2c421eec68b0376052406d85a50b1a2bac53043d782c200e21c2c327070a09021eacea709310f4e7d683a286f7059c1b583a281830dec06043d18c920e8a142c7e7183610ec5bc82851ea10f3e1168c74872309bc3e740438596010a1baca3b01ed0d7e08380b8861f1934155401f82da007c07940b995fe0b8405c409f813e02e421942c186ea0d1400c40e98c7203a213ace4b1ed509ce11d9025007109c66ab8c6f21020e8a0f7c5f115f102b61dc8138806b1e2400881ef089600d41738366806b00d43c4844b015900d63c4844b1e76027c051870b1f761d6481a8097071600d435d82c083df00440f78fbb06c6116458981210ead07be1b18c1a83cb054c38680a883531c3c0a94147898e221c445823d0456055a039c57b164e1804348401180e6199c68780c50156087c73086670fda1e1c0a38c01134e107440189b5036e00444dc835f16ba042c3168ac4832f07b43f6843d05ee0eca039c9b1136606dc0088cb5137100c63f38572802300c40088417135100c60188417180100c63f380310ae626d2018cc1b0fce10ec3c487db0ad21cdc32483530eea1dcc17e89b311a206dc38686ed12c61b2c13781e5052e14042818031145618344d4830f07220ef4139823902fe05ac0d48197021601ca008c1b713661f9c46881ef08761e246fb87db136a08344ca87371a2a36ec3bb86ed12c616342ca827500223b4444189b1174a251a0f7c9b311a206dc4d381ef136237dc4da820d132a34543bb858d0f1e1d345298ba5197e014414a41ef934e23440db8e61086a34844d980cb135230044da820d0f1e36ec3bb86ed14a62a1465f859504e207bc65043b386ee3b6410f43b186c6048408f8c25099a00621d6c327070e0994064898a86871da4296876c85cb17745a08cef003104263fd82e5021101965a08dbc80a30194028430387160d0a000c30300010ea62c68a448203175c080401f8bfe007a0b6c5ff02d905be2ff816e8073187c01c43a38c3600e20b4c1690071057e0af80388737144c01c416182c200e20b3c16700710e5e286803886eb19cc01c436b8cc600e21adc65f00710d6632e8038869b145c01c43458cde00e2112c5190071018e288803880a3018c2a340298052) (ReplayFast.packedGroup 6 0x274c2a48609034e10940b9412d820604b44ff8a1d1446273c386810513760bfc54b858d07d504b60818d970e7e2a9409689f7138e285c6c08bb10da2294c0d38551083504b6081867f020a00840ed877515d62acc0d3812d074e163420582270a0a27220edc1051b2e2ffc6cb8105076a076c16a8bc9139110563d180e51bce0ce415183f6853b27e44d682611efd00163bb81d502b205ac17a85c5000a379a0edc9b5180e08346108769053a076a205c9db137a1cec3868af5170a10521d3c9f915d2360219dcd7718ee278216ac70d081509764fc8025135a1ab46bb840a844f36dc69a84230b81063e5d88d810c92107411d82af0a71040e19d80cb0fe63aa42ea878b0b5a1254081818f0ab2390c73d825d1c9632547358a9d203217320c7c5d50b5a063c16a869d0d4e19940e8858b1469040e2ea8ea916fe0de408182270e690cee2ea85ad092a3aa406d87f318ee032c082802118020cec3858da704190cee7ea8785115a3f0c5c0873b191d066632781990d15044641981d5022211a20f4c22d03d10cd62028a95056909ae4fb88df13f20094135430595e60cd43bb408381060e9c19d42e985d21dda020c04113810ba684882ff060a423422a42d38c960ba200dc6230c9a16346f6801b0b46182c1698e7108fa1d3a223c649028d0d5e180832f8d563abc3f28777062e0752007c00f03fe2a1a00dc635003502f62c680bc856b0d5c38b86ad0fca0c443bb8305056a169c1978f82817b169405e8b4c88370f0486e42578f161fec08d825686af2e3c20d402d897e2c2c35586530ca21f0c0518357059e0c042af402b805e00ac0168e7911a109de13b88d0888b2e042b3825e887f26d464f89b0887b075417583171fa510e62068a0e880f101c3d943438942125c1a14433860a0ad487986cc88371c5c09844058b1a18bc7e5429386b20a4a1a1c3d502610b161a18404846307540ac81370a3e0b120f0c1e1046110563b38b810a96129c301440d8fca010a205ce8f0e2e010a0edcc21121e076c02144098aee14cc3b7436b86d60062202c4150ed9100e2c684a70c550ffe00983eb8f920fa627e8359047500de3658a87006d010e5d88d810e761e540d38042825326fc4e48af51381043687f81071135037606e810d0251062e18083b9081a21640c58138808f1d5c61284c9008d0a56101829487c718a476d43df8e3e2e6a1eec181066d0ece1d983a30476176c16690ea858726cc4da820d1a29064e2d684b1096a064c16682c2823f1e1c2ea8667023d0ece72b823a8587102c19182c31d3e1ee21cdc5b103270b341cd819308121e5c147439b95e2235c1aac079051d010e0218a7a84e309c42d842738c9a2832138c27304e216b216ac53b05a903e61cd80f886673bfc50643198d5201fa0b7cd0b1c560d3a08fcc11167a309203dc07b06261c0c2da84b3023e328c06c8f2902dd0bee3558741154d0bce3858f0d142e283c559871f0e4223bc38587b903860f944ed8c691d5e0c0417982c904060ae4424817520a90bce180833907d2147c52a8db71d5e0562174c64f03a90b7e5078b8114190b0e39982c281a303445d542c380fe16c40c987b885772a0406342b78072231c1ef42938f621ed415d823b074629c4772427f85a2284a122c3191b9a02620adc77d0d7a1aec6fc412f825e05ac63a8835022104660e3811880db018c13f402182b609140a8802100da0b7c0e184d8850318e431a83f7028621b2125c63519ba16a2117cddd09b1056e0a8806d153d0546149802101ae092c38e815110060a020a8c02101ae092c38e815b0189053e65f814f0d6a08e20a7ccbf0da61b4411784f6829b053c0a68151026e04e42db8cbf04721ad426186d0852700840d64263970a1f041cc87c2811b217c45582f3011a023c32c42478e8e1392060cb8514c613943e0402180420df400889bb0e7e092c58583550f8501b603680c0832b1b2436786b105460ab20adc1b306610306010821f01820312036c247048a01b40ca80d30e1607b4149815b166a06220adc1d10bc2098c0ad4293848e06540d642638e5a0ada123c1b700da06540698021018a0bfc1258263048e0a4c6698df702a50a4e62280d684c71e1c2ed81cd0e5e098c297818884c7176c0e680d703e332d40db41cd8f6e089c46d406d832a0314010806d036e07340f8872f04c6031c72188db0f6d098e17f8599002507360368df7032a07b403681cd031206dc1258cb501ad07362fb880302b501b60f6819500da17dc0ad80cb0359056e0e882630e5d01b61228195018a092c010818900da07c40d98bc9193e1c2c07880c70be22b3a078c1630b22163c1618eff0d96097c101815b0acd01b60f68021049606540d680c506ee229403680ff048e03c40dac2ff030d03c607f81cd00aa03c42f28a43036a3ed42e183a2832b00841be801119c6065417481f084c71fcc14987330a7a098a174c02106fa00444dd824b1b020d54585419580420df4452806d039a032c4d8819505d203c44d442e9802226ec16fcddd004106560088c29137503c60b088d7032a03c41128038856f1fcc13182df0a7a01fa150cba501a5046608c8a4285270be415d90e68503035c12ac19b036d06761a6823a833733240c4419780fe05841d14123869a03e61ad823a810f1a7c17d855701f21c12010c0f7043e)) (q (ReplayFast.packedGroup 6 0x2832002c00f000a00741278020803b040c0078005012a0072014c2ff0fca0c5c7e98777082a0bd200ec3b5024a1e8c4e288e71336093c4d882ff0412006c3a2854b0ece1c7c00e401b970a1e8c17f8e2d0412204c0ac86fd030221a41fb829f0a3e01a4128876f1bc6135401440058802003c002801b00410016081834d000a29644e24005812a001205ec2c1033902e632680bc812b30a41a640058802003c002801b862a119a002c00f020626c407a810304c2239c39f87c1069a38b417f8b850caa100c202858d0009003e04a800f0492025400781031a460cec757864d003627244de8d81088a2154164401b82060254007801b0676348c329864d1d5e2e140ab8897088a07fa007c095001e271c016cddd13b1003e081801b012a00b44de89c5017227047578a551b6e05ac44481d512f2264446a873f0d562acc585800f1b56014418b80e9057100b6081809501720ef457586530ca20fa46ee802c817b188c53180c1107602f205cc01b0206025405c83bd08222bac324864d0f722bc411d822503e902e669e8c0101c2275c4ec88d9135226f44c9897b17c2339c4218eaf170a056411381d4812b025405c8277138e08dc4e442778172006c13b8a1705873e844ce4277812a02e400d823703fd09a62c686231a7108de6c0873b083a0e4453d41ff8e7e365c85b41db9336267c5d8873b04be2e043868eaf0c9a2e9453e4095803602e404a82688327272483f89a6812b006c08180b902ca0ed469e8095053a09dc1e586530ca2064c7e78a17130a26cc4ce87c301d60dcc2148e1f0879064e0c98c07041a26d4161898f132a2e1437586cb0dda24340ff855483270f5c6214095803602e469e810303b6285c0c9809483b7040c0b28ab3083a100401581db0f7214143858c95056e267c4da8de3059a2e720edc42b0852193421f8e71184e2ec406082ff02b222cc4cf8813077e0dc205cc0b903b62cbc200851b046d076e00d80b9154a076c4e389c1134e25e44c880eb102609ce5d38773043b0cfc76341db95d6040c00d80b904e634f455283b50f460f040ed9091130a26cc4ce8afb17b20a8c10e833283b70f0400d8d3d03b625dc4ba820910ce0b520edc3c115d6040c00d80b904e619445528b85065e20b40ed432f95d6040c00d80b904e6194c69e8aa5131e0bfc19743c1803602e44cb873f19522f521afc73f21850cce1408b6284e728344e289f5130626c4416899a846f0c5451e8ed3020e0fca113c2f506e102e60b882730045006e081833300362bac05c84d104862a941de86530ca20fa40168db702d621446ee89c70e7e1aac0f0c8c503c2028a016caa513b226f44bd873f073a231402883c101d208c200dc01b073e02e418a8b45020e2cbc51e401b820602e413b822700360cec124825d074e348c326873f1b2e08dc016401b8206008405c8227076a09841af83cb0ca2006c2058c07136626d44d38abd088a2154131440b820602e40108227076a09841af83cb0666134413b873f1b2e00b41eb909101450f5e3868717081900b60168a16879709dc01087a3176227244c389b505fe1f1c75b8bd918fa0a8c14084f886bf28345078c0f13621c5c21c401b8036327c1af4227820602e41e583d715d60fa4081802104ee3004113865103b61cfc0168c8e87d727644d4873f00590fa64e08ddd13a50f5e614835f93ea16341af43cb8dc202e4081826100360d320cec19d0746059c00c401b8b1a006c1afc021141a27144c189b114da0bfc7718bd88527104418a882906be2d12133c1290e7e0a4c51d826686670ccc08180b907ad0cce1e58411020602e43dc8aeb0e16193411fc23f06650d1e1a38a5c844f271411389d68797040c05c83cb07af033c58c83d184760e8c3b59006869b10043dc8af107ae08941a686f906461b8c49543cb879627d41308ae915910f2e1e883cb1306248c4be43d19362248c4d543cb8b1a321411f8e00877b27146ee89d68737175c13840b9873602e408085d70b622bac16683d08203390c04e877b02010e6e05c8e4311b6040c3dc8db10e161254575864d0665064e2eb81930b6109ce2eb839a8173008c08180b904e6348c19d86490c9a0eca139c10303861c2c372809597623604324841d076609cc20081c30e16325468a84950b6a0b3460480948173090c08180b91a46092419d8ab30c9a04542828da8867715844eb40b9873e104487881e70cc20c5405c809f07e6026469f81c302da1c2c39f818f217106860d087f306761a720d0c78b07261fcc5a08437051a1a6c65181a10efa170c6b4433b8726160c2c2833a8483429c120433b9c96068216ac98512ee2fb44bc429d853a27da14bc7f3123d0a4e5748ab284bb26d44d38d791351040e065810283b7269c690873f0da62acc57581a7083504b6252835d0b8a03941e5410382061fcc09681db13fe287451186ad183e09744dd833b0b1a0fa44b1425d8e1a0de40fd8bac83b704b41a981030cfe076c4fb8fcf142e04144d98d970da22bac2a88a531b020b3c0d3855f02e616346bb41db825a040c3f9867f020a076c6cb8aa504ba1634149425d8e7e1e2c12e89b51aee23144ed8221085e0c6c7908b570826261c4cf85a5067e2f8a12ec73b18422e0412f8d81176229ec48781d905960a5c1de855483b727e43fe825d053a2af412f8d811762) (q (ReplayFast.packedGroup 6 0x741bc8d97151501e6002801d0226033400e800507161cfc03c4113800a10442558af0821304240f587fa81df10441fc40cd87160c4c3c580d5006700cc68680cc81ab1e2c1bc8f150046390c7d8813480ff0b041d1407986261e2c3bf86bb187e328a01bc42f125500760028103003a01e403f80371f9e285c79089d901c21e2c08d869b0183309c1608c2f0ba5020608d869b184e00b6160802c80ff01e400e80050206283460783690bb6179411f4079800a00740818037141a26cc03c89d9078e1cfc57586490f16046c3e185cd022a17947064079820600dc506807f000900de00e80370009010e08d8bbb02321a6c0774037963200b608d878b185a174a014c8db15e100760028353020600a400e88eb141a26144d989f701d60b4401689d900563f3c50b8bb11b023abc329855f16120b3c097899d04961db41b98e1f071e1a047098b63089a163c152402d870e03ac47583c71b6e29545bd83011d5e07540ac816b1d6e2f64418880b106a0f9c10789290612002c2d4811309421f4a015c401085e244418d851b1da624ac145808100f100760818029000a00b400e8037048203840158043085e0c6c14e892b04de03046038a7b13690306120802b0f460f5c209899f10262f0c1048773174e318c1404037820600a4016801d000a1cfc614812f1d5e2acc01b8265059221540608445070e261a01bc103005200b4002801d0e7e04bc5758ab31d5e2a9406a82c9006e2154060412f872610042178911196211b41768db8806f29547578db703aa21540158037192604bc0aec2b5130d03064da843f088900de4fc87fd184e111200ec8e7141e260c4d889f5003a0e1c060402d820600a4002802d048203840158037008601fe200842f12220c6c28d8ed312560a2c0408c2900f3059c0b081690032229403f86bb0e0215a40a3404384823ef47f5899312f626a45ec80eb04e500de120802b130626c44fa899b01d6082440988670ee608745b1402d82060014014802d008601e42688aa504860d4c757803704ca36dc52a816b10a2064c0ae80a386021aac051419392fe0e1c4d6403782060014014802d1d5e010c03c84d1154a090c1a98aeb0ca603546db816b10a200dc1ab815d8e7e34840f0412f8602324c0758eb707ce0b6a01bc97f006e26b206ac3eb13a501e658884c1019e2bac3c58cc68087100418d834d04d20982016c24306a6260c4d889f5070e1f9439f86ab156623145758753059e069c3ad4029800a040c0148a0d005a285c5d886490c9a1e2c1d98db104763704637402d80520014081815d01c2276400dc911059a006a014c103005a010c014906301c23ef46104029820600b40218029000a1e2c03c812f083a392c57b8dc080f31cfc6138b19076500a64738a0f1306078c60789d7136200a487b838705be2af4196852901aa0edc6c0405780461e2c09785d71b36392c14784cb00f20b1c6354043808600b4002835302062acc757815d01c2264c86a805715d50576559841d000a008c097c3930f16175c651888506aa0b1a02bc6530abd010e016800506a6040c473898313ae26c41c383c7006f2dec6db87510d562acc58587530572109c3ad871f0b3d00b60028103122232c401b802d048100de081800512220b3400d8cb1005a0014217831b125609bc39f805714f60bcc106402d885e10041c9846d0e7e0bb468081c28053283c0f18a7a8037244421784010a362bc42da802309620572007c3070d5636dc3bb8f090b1e04ba002c00f138e0014016400f800a003c00d80070052099c014800f000a040c19d8d230c9a010a014c029001e006c0038005024a008c757803711aa26f44e089bf1b6e2954252857b03aa056426e880b009e385418487310b521a440bd851e806f001c09280370486093a01bceaf14c62e140ac880b1bba013c4e98ab113a100a600281030779006e002800f024a040c0108c01005600dc00d8d230c9a010c1d3825d005227244de80c199260ad2021c5db04e1006e081800f024a00140108c01005600dc00d8043137a269c4e08c931b6e295475787e505d60f9c1058c6880df1ddc09685e68087040c0028021001e04946008037003600a60158eaf170a34d40ac81d510d237744d4802913a500de4e289d71a6a108c0618a3a803703d40074005801e040c002801b1f9e283401b800713d201bc5d24037800a006c50b89c7001e42441618a17020628347e78243006e010c13087c317620304074c57b022903064758d970145010e50b84010f721c2c5d289e90be216b42588323031d00de6138a0c803700140078125020600dc00d800707420c54736902d168a07ec06d8c2113d627e40608a8680370ed4010816500360a7402180e90325010e010843f01720cd44e4401b804200ac1da859903b6010c28289c9136a3abc00d4043804210fc73882230036272201bc005001e0eac0218007062a39b48168b4503f6098406d8c2113d600dc060c77106b9010e00283b5001e040c010802b003a010c060826103b227241eb89a683b3040c1da801d0056010c060826101d300ac7578b8514c605640ab81d510d2225c0148445136903061d582430802049455987b90a0a10740bf8c95056e27ac2f885ad025612c419182ae808730a400eca0f03c6303c4d8871714f62eb40ec8042800b00141a681031852) (ReplayFast.packedGroup 6 0x1bc2168365073224a40a784db098a013c1be80dc80df1f0c0d3808f16120b3c3b686d30dae121c316865880bf001402a805f02a20e141c3802b1875019600280550cfe1344032805f11d6286c50e80c9186e38ec2749073156604dc3e081a710e201bc2168365073224a436b876d1ce208a4046406f811e2c241624065800a01540108385070e010c61d405f8036015e0028aa520ea28a446287c315061f0435587510e26069c2a882310836324c2af4055800a338a028cb21085e1aec651402d870e30dc0648aa5008218dc0168ee90b962744790897c808301e44c1403184c203244e9402d8c6e0ca45d3401b9d2600b45618031003500b63b98775005900c63b886b10d5e017c041402d8fca1ddc7498c37086500ae08d869b00c900966bb897a80470cd40db401b8fca3a4c61b90c702620c442198776800b00140828005019600b2002c01b00461ffc0128005031212e4015864d088e074c07790d9044a01da015c01b00461ffc012800502e200c40dc40258036008c3ff8411004a00143dc81e502a612e439d805507360c540c74025800a054c0c48c9f0971008e00280310036008c26c84110f6e010425c402380460d3400d8315000a10443db84b9018e09a40c4402380361ffc00281b302a60794054803101ee006c25c802b08220c5436581fb1cda0d241a7810715ce115c20c810d080d006e012801b031a031401187e7033e088c054402d803602a40628025005a0632019cd9717b900c60028025031a02a401887ff018a08246fb81e503661b2a018c005004a12e4011841106f200c433e87c3083a1e2c22080c106cd00c60118313004a0de41c5878b01aa04240194023800a02a4012818d018a008c016c22302a500a635580510c321b22012c025000a10443db802d097200a40f2867d0062015408085d71c863c5468f8fb1051d015600282a1031100c60028029004a10443db84b90cfa07940168189073e2e940698045052607e4614864900aa3c5468f87b9020e14e41094029804a00c406a80288063001401284110f6e00b40c484b900620114614834d00aa0c4c78a878b051a041c03f405589721364020c73f06e900c600284110f6e12e439f80d3174a1c2c6b3402d820a009601280cb000a00940a980a9005a031c0188af501a617740d04031800a00b4012815303ca031407b82ff07fd00b601285d5052d009600280250fce13b40a981b70d66031402080f705fe0aec01287e709da1e1c54f87b7039a325446d85db00dd00ae6bc84d8804b001405484b9004619f40a98189004a031c6e180d3018a058c015878b008600b405184d8805b0e4c200842f12220c6c5be8885125632c46ae82908057001405484b90046054c01280c70366079406280f705fe061c0788bc8804b001401184b902a600940028189193e37a41d94023800a008c25c8189012a06aa011c005097200c40c480a9185200ac26c878b0046046c04d802c804700140628031031212e401180c7015230a401584d90602058c02a84d1186216442c78eaf14aa0f8202ac005031212e439f80d3016e01645d2870b068d00c600284b9031203dc39f8c27069a08ba011c023004b390c46d8005015236c46f987b8800b00143ff801b800a006c4698031000a006c02a8011036e0a1403a8385154a0594012858d0c462d8c202815d00ad01d63c487e708761f6c7b08c1b050a15a43af82dd153e325413a88db00df14fc2da879718120342018c0050062006a02bca0d13ee36944c24055800a006c469804198361e243f3843b0fb615a40188f610ebe07dc17b8f49032237f200dc01b000a01540658d97002206dc73087870cce107421a8b53008230045404055800a01546fb8d97002206dc012858d1fa60ba2012c02504d640a45d24055800a00440db8a0d138a06d44fa401b8042001400887e7153e105c60087b507ca236c29f8b4e800b001400d841102061ee4385808a80530404011401b800a040c00d802900aa3c847ee4055800a28740818a1500aa27fc014801b1376015c47d84be80af010c4f84055800a2874081805501ea006e0028a1d020601540818005142a26ec4c6801b13fe32141c38029143a23ec015895301d5006e0818005143a015400281030052006c02b8fdc8053001450e810300520156511870d011500a60028a1d1376040c4e782ff004223ec3d180e9024a00a44ff8055134a038410488131ca60cdc6f3886701da01ba02ac103000a2874074802913fe03944dd89cf05fe008450a88fb069a278464980ff13e2278464982ff143a285447d85e50116398c1ce871f0a3e01d406d805480eb2c7c03a86c701cd015602a83ab024a0514408810b179a1bbc1d184210c92029207fc5cb0eee3584096402981ca0014081834d1fba008c07f81ef0051039600289bb0206273c17f8021142a03d44ff858d05a2188c0728199037a049447d84df022103a60818005131a28744dd89cf05fe008447d80e913fe03ae04580eb067e3b72074c0050206008c7218671011503360748ab280f33c844eb40378b2e1d6a00ec16b077205ca002c079000a00741c58379062610440818037019a285c6c0841d0f1611041b680c185b23cda01bc079000a007408180cd141a3f3c50b83130822347c1bc82150f160a3414880371e2a309c06082c102420f4a066c079000a)))) (q (q (ReplayFast.packedGroup 6 0x2f4c5e58c0c8083006c070812500823c84080801b01c20d4c39f8ab30f82107438886530fa20afc2af401b803600840004081826e128c131876c8037006c04040c993b232d44eb401b887643ec6a5801a8103040404080c913622344790859d1351044e08989d6819302040648f210211020608080c10196020401d412f8f1604bc2eb85c905821564146412f8992132c72590fa825b372c34b41278c4e27d208ec35907a1046606489d6822b0ae46c0411395921934313849c809f013c217810d099a43ea088c42f17e9043618d878b15fa0a346b14005800a09fa085c0050759042600288be809b0014026404b800a012a024c00500910416002830a820700142924101800a073a07fc005189d03d60028c3a81e300147e440ef800a36ba076c005126103ae00283a881d3001452040e7800a292a072c00520a5038e002844881bb001454140d7800a158a06ac0051989034e0028e2281a300141c140cb800a41d2063c005208103060028b38815b001448340a5800a06b2051c0051f01026e0028fba812b0014811408f800a23da046c0051441022e00280e2810700144e64075800a035a037c005137101ae002898a80cf00144fe4065800a284a02fc0051451011e00289ee8077001450d4037800a268a012c00513bd000600280250002286c4d980c913b210d473080050002286c01281b7136603244ec801b0b32283401486270e1633fc3d5843507ca00ec01b89e88077001450d86270f560f944758e3b00ae33d409c887f026e38dc2bd864f05a611ac25686911b7e06ec303812705da0bbc2368469133a0e4c4e340378a36175c38a80370902011a01bca6b075e2c92012c0011366006c0028a1d20e600945068ab314361f040d386490006285c20e80c913b238ec2ea803700ae33d47388929170a0b3c1c186d70f1630d201bc23b033a0894031828b00d500960028ab314361f040d38e3b11d63abc67b845d125204e458482cf11120092014c005143633245064001800a01bc0328a13006e004400d80050b3206dc02f86e10ea22a94355802900ce00ec4ef830116f61ddc57980010315017e0028751154a1aac7dd8c4f1f0228844a586cb174a0a5201dc005036e18a403387510d561b8401d89cd05fe0e7402f877715e6080c2ca83b9047a22441698083067205dc0be8074810718a4033817b02ea01d63468c9d023900a63a88aa50d5606dc2cc80290dc201d418087770b2a022c2bc871f1296020a045c30115e61aac3bb8751027204dc0c5887f040608ac00086cd09520bec03981bf03a900a60028aa50d563eec627894b1d8e00a43694075800a277c3a886ab036e1b8401d89cd05fe0e743bb859500ea15e438f80839d8e0c84744876e80eb0bfc355813902760ee442d820303d100ee27687870076117c2938ae480df2a9401b8011003616640f8806e80770c6c14d87370eae00ec4624037800a01940e787130d561d4c6718b39010641d43e087c31506194c0ac815710ba222c01b83b50abe0bfc5ea8777104a121201bc00500ca073c35587530e262ce400d859919c6020c83a87c10ca6052c61386d30f863eac45f824300ea108c01b4083800a134c0e7407f9e42263203cc64d18ad01de002875302d621440ab88971442241c64f81de80eb00143558d770eee277c17f89cd072610bc3c58ca316fa142457282210242231400c8737120e0a2424a8add1461019600d8065002219fc2cc8075000a019400d87870cce200c2ea85c9189e304a032c0050cfe006c2cc806519c601d6552806f8d563a4c38e8c0b06562bbc3d48df504060614056864480d70c8c7f2401780d20fbc00b4069864a1aac3a987a509760ae400a404f8baa1e2c18d828d009d019600289b90036001433f86ab14521c4c3a988f70baa41d45888ab30f8213040d386490b9205ac0b9878b139a0bfc65f880880bf0bfc1ee8b1e80bb001450d8a211f021f6412f8bb11b020b2c2a68523034e1b7202bc7230c621e9a027cb410b9100b60be83c28047061438e802d0ee61ab43588d35004620ec424886b10ae190c034827907ea108c08b8d9c8087302c38e87a9030a39c40a08cb50c62113c15182f10d9e1dbc12884d510f900b60c286cb1bea0a8c159401b800a006c05481ad000a035c02f80c680470754123854b1101006e0028023003627d44fe9041036e189c224401b800a008c00d88eb14363e1c50689b307e230dc70987ab09d2070409c8031036e00b2018c58d060900b60028a1b0f4e23ac09b846b110e28746f68ab31d5e24a41678b09004b36fc273401b80460094018801b0042017c0028387070a30ec021802c8037006c0124031800a008c01288f7142612fc4f7803100420e141c38043131500c60028a1311ee00c40db805680631f942c6862305a2101419a8403037a384c2d1805d08f6127c6318e9b04720f9c41e88910345009600289b915b226c2011c005004626b44fb89fd0e3a32a47638031132d008e0278023000a286c0db862d0f4e200c67f4023800a013c0db858d0fda00440118021070a0e1c5b680490876365c01281d11e9219b40d786c30ebd008e02780110046017e5af81b68047200c00280231441013e002867f00aa019402f88eb143627a450e907315d630dc0648e3b09d21f0c09c806b0276050c09b81a7101e22c443b8845038a) (q (ReplayFast.packedGroup 6 0x1cc1f181bf09ae1c844028c628103175c2d684950102028a018c00106261e2421d8097162608844628b0d01fe33042608d0b0b7631aa00ac01b001606dc55280c90062005408580ad017e28344c189c500ae3a0c3558c0b060e18cc3bb8137027203841dc40bf954a002c0db86271b96332455482a700ae32d40de8e37026e271c2078d5105a500c60648aa5002233fc37080610c4e372c55480e3054e163477785a30a6204c409c888d063e00c418680bf077611f4728410b8016042c75a8a0c821706dc313803f010300043c385d71a1a08ca00ac001010200545064081801a06dc01a8cc88037006c0328025001606dc03b80670b1a188c2d181b70b1a03a4040804c81871a4432786068037003400581b7019202ec0568077002200d400d40bb80020204003401b80c22a9400581b70c4e2aa46e580e307da16346158d590b460d0c5e9857b026e271c3b9801b05a502b64f48cb513cd0206126800080f331fc033406393b2271c66a89f6807300344ec8729089d00ae6138064804f00042e8802b0e350076006810c802f1cfc5b440158e3a2bbc01387a88017005400e800b004a017c01d806300ce020c355867f060e1ddc2c68078802b007400b867f007228744ec88eb138e005403cc423060e01e460e40398072005a03ccef1156a01e203dc00d1dee077477740799a6a05ca00ec01d000200ec02f878b019623143e18221083a0d9a00ec001003a19fc3c58079143a27644758db720e6050455987c1083a109c2b7836680f3007401cc67f00162a9426989ff13c21c7435590c70f4e18b435587290f4e1ea477f83ef0c8a127c098859b07a9007600b802500be00ec3c580cb0215005e0808aa502121674060400b8016005c00e802500be00ec01b80390106025485540398baa1e2c02f80cb1965007600585d500d2007400b8aa5001600e400a8108807300042ea83590b6216b424a810900f208ec0a38e4f044a0e8c05d823319863eb410b82830d7a397a00ec00b0baa01a4005801d02122a940a0401d8baa00e42d840178016005c02f803b0d560094047867f1b6e1d4c03d8083060e30744808d350eee08b400e407b80021e2c18985d5116a0204146807b1f3602460a4805c8103000410c82150631005e00585d5002e01a650e871d1721005e5528081021201a400ac015002e39c44e38c8f060e108c48080c315e607f2040c00b00d201ee000838d0baa29cc3c58313051a02745a0801900f617242c084cd08ca0912034c00b0baa16c408480390baa16b424a806918c214da034c5d50b5a1254034807999fe365c69d86c91d0d01a600083590476051c112833c80730d6453983d2801701a4031800b154a020401c89bd13c2264c4eb89d91ce237fc53180790975020655281090102273c50a8537134a344c35583071e5a372c6ff8bd514ca04dc2a9840e81032a9403f899d1b3e271a03fc325025a266c6cf89c480c7023c012805f0076019404180950d560c1c5c28ac90f862ad46c08a5512023674048814b018607f442d883f065a045c45386cc801701a4084800b007300e450e8a0d0682271a01ccaa5002e0402005c001073e090c034800b00fe1de43bd809d00fa018c0a48147007240cc2dc812a80172a9467f8d97007e002c7c68a1c801700343d483ed07de166404086c90d9637d417e832d055a04c43bb800b103901fe000839f02021b84552807f141a271c6db8eaf14aa0c1c4808d9d084607541168e8510762124158407f8002166403f83e507de056c3bf82fd064a04b43448d35138901fe19287ab0f5214cc09689c5056605e464b40779eb60002034c78b00d2009402f803b00ca1aac389807700be00ec085807f0159042e0008313118a1f0c110841d03e501de02f802514aa0d4c12180770002017c3c58313013a0a340a480cb184d01a6034878b02150436313830e8217042c0008aa506260e2c03f8cff1b2e00fc04087a9143a283450b83ef07da1d4c31d811480ff0004189807e8217000418989e11326072c4ed807f9b36342c04c8f8880d30004552838d06260d4c03f810b00d20f9482c834b021a33fc6cb80810051043600082150f1604d2085c11313c101fe03f80c580022a941c6878b0626027414685210582051c67f8d9701021ea450e8a1707de0fb43a98114810300045c38a23141e1ca4096407f80020e343c5831313b202741468b870582051c4ed40698f56189c31988e7142a01a4506400d864e000600680750002031405486ab0e3a0cc202ac3fd19f900861ac8147032d00562138014803729bc773401199921e9c31689f4801b00340088054801b0004010801b070e0034040856b00fd0206000800d070e1ef400080211e4203d2006c0010042006c1c2802b0215000e5c28159113221740ea885502d632fc1dc8057000602041e286330eda1eac2be8177029e1844006850681031cfc5c2808081f70dec091801880df1fb408f40418baa047200dc01b008201bc03583870001010600d8041043e0002070c22d197e0d8408785b68083006c02082410001010602080010022006c085878907262df4024843b021a0d8c79e404180aa040400d8001070e15d200dc01b008201bc1c280008083006c02081ed0001010602080111e42046400d8041002206dc313843b0f120e543e88f511cd20b9c07d87e10c92) (ReplayFast.packedGroup 6 0xdfc4f48073076a00543d48017089d00563928801098a10ac494400b8002006c00280270552001c816867f004601cc03e80150c82003487a84a5000a0ed438e87a91c12002c0ca402391be27fc4fb800f1382302c38e87a9001a2e1401140278002006c002902d011600740038027006200d4016c00d000a0ed44758a0d1f0e2e242bd87ab09d200b4348403581822a9431b8014806327a484f8c0a804f003400283b511be265c4fb89e313ea038c62f871d1e5a18f422787a8803b00041d083fb085e11bc16b811080370004002902d07f60114130801b0076011c00e81b7086a00c401a401d800200148168261008a006c02380e900760e841fd80a3004e007407580db020a0d4200ec001008a0072013c00100be00140228047011e090c1d083fb024a01940bf80f080370004002902d04c20fec00d81b7086a009c018c7ed0791009e3168005076a004460587230e4a23ac03d401b80020114002902d04c2006c012c62d0b1a00141da8c0b0b4623ac4f484a1006201ea00dc001001a0114002902d04c2090c1da801b010233fc01f8f8b10e6190431f844f009a2da200dc001008a001400d801d816e00041d083fb0bc20d64010821905f20e943b1826d0266173200dc001001a0014816804502020984121807d01822a9431b80cd055500563d587a7054e00141da8727094a026a004c0010f120c4c38a8259110a3cec1d8836e800b0004004801b000a007469e843b02160ddc01287ed00290096002801b003a03cc004810b036e32d4056401d8002006c0048005003a02c4086401d803600240db800500ee007401e800f0c5a302c56b401d801201dc09280bb004d006e002802500363c2c00481b700d600745af80e4804b0004022801d001206dc012803b00ce011c05580358b1a2f9c0324027801206dc06b80570022038c60587230e4a018447589e90af638dc69b80c2804b0004022801d003600240558009036e01e402b80390022038c60586e10e461c9403089c711d627a4031814d063a1ad40de8ba8803b006c00280771e160004004801d0fda17543338e97116a009474a401d800a006c0358009036e32d406f401b80020024189809704421e2421d851d06c6007479e801b007603fc462401b801a000400483130a3a1e2421d801d06c63cf401a801b036e00e43f68303004d00e602b803e804f32bc6fe401b8002002418980970442147404483631b2e2fdc22c400f8c2a265a004c009000a006c000800f0cfe00e400480050212031c013865b0402043406880ed06fe0212007c009000a040400781250072035c0808009000a025408680e101b22cdc064810100fe41ca04ac001020200141bb83131cd210743e28649000204040028377062639a420e87c304ae41ca01cc009000a01dc00dc0e7001f042c2ba83890885002600080390036002433f8243000a04240688091018e011403e8085001e017a042caa51fc200340a08a3b183a108c69b8db720e6170435587a5034a0f3c042407d81da27c201cc01b0012001401c809080370024084801b0002031c189835304861e2c146801d0142150c172807d00be00ec02380cb15d6034c0788db7118a069c0eb407d818e41ac2a18aa50282048c01f8ab31f1618fc171401b80020014004802706260ddc69f809d00fa055405b8059027e17543544009800a002400d809181a20e0407a401b8012006c084800100b202dc09f8101018230a4189878b051a00741608091019e02fc71a409180020c4c3c5828d0202027406280908037000408080c1154a30a40848a5509a20c4c1a982430f160a3400e8543025e031c6db81571116006c01d80cb01ba1aac5858e8b03ae1b3200dca5509d5003e04a80f08013002409281010212030406884230f8a19443298077018e2a943e1800f20e500260008313020200141bb8e69083a01dc3e180cb00360022086c03706fe020a035c083070201aa085c037071201aa082c1fb01a503ce4ce8389130903be1ad836a81cf26941c4898c81cb27041c0897e81c3266c1bf89c48193323c06487c281bf27141c0898281b3072460e80e68193194409e40bf868a3292056c99b0712260a004c00106261e2c14682c1003a1fec08d80090442174c26084cd01e603640af827d028e365c36a401d80021e2c6b182868037007454a801a813700343d581dd0b5101360068cff1b2a1ff484d90f50099020625b8d1a803b237c00e407993a2274c58389d880e72abc43940578c5a049a026c4a50329009603e809c803b27fc0a089d28037040400e814113ad002e103844e800b006c0128005001600040db880301fe02340378079060e020c35c80e4806318b439287a68037001400588030102002c002804d003600c40398e83154a06dc02b809b1b2e3e2c01f80630d920fbc3168129040a04dc4f19029083d020600280ab001501ce026800500161fb40db85dd1006026c01f862d147227e42b68bb4809b002c0378004807341c40004031801606dc02b8aa513b22f443558c0b0f5218cc01c401b80021fb41c5843b002b2db4181846f07ca3e2a002c00b00360054012806b00ca06dc01880670b1a188c00285a3037a037c00081b700ce1634047803b009a0414755849f012e08f41108887098e2c32018c065011e06dc01d86ab006201342ca85930102011c07782fb07be))) (q (ReplayFast.packedGroup 5 0x444049804a8007000c00d8005000e007c00e8015008e041c01140218c5a00843d3401b800a000c130801b1b2e33fc00283b50f4e190431f8aa50f5200343948299143a285c6ca827a80370014001826100362944016c005017a00a6218828b00ad006e002800304c2006c010c58d0c5a00141da87ab0b460a9c017853100f5006e002870b003600a400182610486001c1da908501ea03440488aa50042018403f8bc71d5e302c3d58723170a05ac016803d101e014c625401b803a006c17c900280530054028400b8f0e007c5d981b7003a005402d8039008e01f435f82bd02d9000e0228d970006001c002801f003a005402d8043009a00fc0fd8079001600a4721839700e6027c02c80b7008208ec03884610581002e026878b085e002c1298062808b000c00287a907ca007c00a805b0086013401f807d008a01cc03b85ab0a1e16f4249402980e61754365802880170074217804f00b9000e38e88eb0e4a33fc3858243000a002c03580d1210a41cc559842b00da39c4613800280d7001400f8bb30f0e1aec35e806b007f00fc03240818cae11da005c01f001e002c590878b0a4e1aec03e836f00d60f32036c01f003a005402d8043007e019403e807900da35c40ce84b31a5501fe38e8f86800305bc000407d82b6000203cc245000101de09a800080e301c400040738d520002035ce2b000101961f9800080c70d9c000405d8882000202dc6610001015e3e78000809b079c000404b8f5e0002023cacb0001011604c800080870274000403fa1e20002006c00d089d00f600683c2807334fc000403596260002018ca3d0001009e1898000804b003410840238696000200fc315000100761fd8000803708640004015873e0002007c38d0001002e00082150469001e0008005205a0e8400d800f001600ec03380150b1a00740e882a9000e016c023835d01b62fa200ec001002a001400d800f0016017c8168067076a019404580b9003a020a00ac001000a40b400d800f0016019c01d803707420fec00a81d10552001c025804701d2007c0538e28803f011c0338e150cfe023c002801f08b6060c77e870b01f617841ac81470516021a00fc71f0aee02cc20440158002001400d800f0016017c1d083fb062a022c1ec80bd00b9003e00083a107f606dc56584350f9e024c16b835108da03f40e3801e8017000400d8005205a009c15480070016009400688df132e27fc4fb800f0085002e00680010036001401382a90cfe40b41da802300e6002c50e84e9002a1eac3d383c30302096c1af4015801a0004002902d0036009c33f82a90046190400589c7000e28745c284e9133a) (q (ReplayFast.packedGroup 4 0x1409082e50021002600080a9000e000c00081b7100632d40c4400780020292002c00f0bae0022001c0750003000c000800b0076001400f801d086a0f6c1378807000e00140238107086a007400f80210119002e001803b0d56017c0008067011e00141da8aeb019603c436881a70aa22c2c389841b0abd0006002800d086a015c001803b0d56007400f800b006e006c049808317aa000407f400b80160012006c00300761aac006800500be032c00b867f0206006400f805b00e6010a006c003036e001401d80cb0d5600540068019806e006c5ea8082801b0074006837b00b601340b481fb01f203540148018802b06dc002801d000e022c078841d00ae00c4658847308e2005416b4017800600aa006c01f05c203bc1d14003801a005c0018005000e007c00e8047086a041c010c0550a360192001c003000a005c00f801d086a146c02a821b00031e1c000400d99fe000c0038005002e012469e87a9154a06dc3d386330c620ed4010800d133a271c11480b4802f001400b8003003600cc010caa51b2e33fc00283b50f4e1ea43948df5030a003200bc02d002e00840634017805a008c2ea8069005a000c00380050036034407a80811ce22e140ac8157108e222c269899d20e608a400b8e2709ce00946014023818230a4080401b803a) (ReplayFast.packedGroup 2 0x4002818d0012054c39c86b300062f5407b4003800e234c0008003001206a412a8006800b000c0008007001206a40db8005199206243f6811f000202a4004815303622e02002c001000600240a981a9000e06dc002800b0ad602bc0378012801700040cd8002800b00040018787035206dc0138035051a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461843 : (runProg 6 (evenMask 217) (s2461843,get4 s2461843 0) p2461843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h51 h52 h56 h58 h59 h61 h64 h96 h105 h107 h110 h114 h115 h120 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2461843 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z852,Z4132,Z852,Z852⟩,(R u96 Z1511 96),Z2277⟩,⟨⟨(R u7 Z285 7),Z3639,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1035,(R u1 Z1650 1),Z2437⟩,⟨⟨Z463,Z3940,Z463,Z463⟩,(R u57 Z1223 57),Z1866,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z650 6),Z4023,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,Z2039,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4160,Z898,Z898⟩,Z1546,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3703,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1073 6),Z1704,(R Z2484 u110 110)⟩,⟨⟨(R u107 Z519 107),Z3961,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1260 121),Z1905,(R u56 Z2766 56)⟩,⟨⟨(R u7 Z700 7),Z4045,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1413 96),Z2135,Z3103⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z950 u115 115),Z1571,Z2348⟩,⟨⟨(R u1 Z377 1),Z3898,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1113 7),Z1746,Z2547⟩,⟨⟨Z575,Z3981,Z575,Z575⟩,Z1297,(R Z1952 u110 110),(R u56 (R u51 Z2812 51) 56)⟩,⟨⟨Z752,Z4066,Z752,Z752⟩,Z1442,(R u107 Z2213 107),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3547,(R u6 Z257 6),(R u6 Z257 6)⟩,Z996,(R u96 Z1627 96),Z2411⟩,⟨⟨Z427,Z3918,Z427,Z427⟩,(R u71 Z1150 71),Z1828,Z2700⟩,⟨⟨Z616,(R Z4001 u114 114),Z616,Z616⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1999 71),(R Z2856 u120 120)⟩,⟨⟨(R u1 Z806 1),Z4089,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1479 u125 125),(R u107 Z2256 107),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3328,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z860,Z4138,Z860,Z860⟩,Z1516,Z2287⟩,⟨⟨(R u7 Z293 7),Z3645,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1043,(R u65 Z1670 65),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z472,Z3944,Z472,Z472⟩,(R u57 Z1231 57),Z1880,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z661 70),Z4029,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R Z2061 u120 120),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3390,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z907 51),Z4167,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1552,Z2333⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3749,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1086 70),Z1715,Z2488⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z3965 u114 114),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1272,(R u6 Z1918 6),Z2771⟩,⟨⟨(R Z709 u143 143),Z4049,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1417,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3489,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z972 u148 148),Z1576,Z2382⟩,⟨⟨(R u1 Z386 1),Z3903,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1122 7),(R u107 Z1774 107),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z579,Z3985,Z579,Z579⟩,(R Z1317 u122 122),(R u7 Z1967 7),(R u51 Z2817 51)⟩,⟨⟨Z772,Z4072,Z772,Z772⟩,(R (R Z1453 u61 61) u157 157),(R u107 (R Z2217 u105 105) 107),Z3242⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3598,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1001,(R u96 Z1632 96),(R u107 Z2415 107)⟩,⟨⟨Z434,Z3924,Z434,Z434⟩,(R u71 Z1156 71),Z1837,Z2713⟩,⟨⟨Z625,Z4009,Z625,Z625⟩,Z1368,(R u71 Z2004 71),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R Z814 u145 145),(R Z4106 u114 114),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1487,Z2260,Z3296⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3359,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z870,Z4144,Z870,Z870⟩,(R u96 Z1520 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3665,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1053 u69 69),(R u65 Z1682 65),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z496 u43 43),Z3948,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1237,Z1886,(R u56 Z2757 56)⟩,⟨⟨(R u70 Z673 70),Z4033,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,(R u57 Z2074 57),Z3095⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3422,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z919,(R u96 Z1562 96),Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3757,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1095 70),Z1721,(R u57 Z2497 57)⟩,⟨⟨Z554,Z3973,Z554,Z554⟩,Z1280,(R u6 Z1924 6),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u71 Z726 71),Z4055,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1421,(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z163,Z3501,Z163,Z163⟩,(R (R Z977 u52 52) u148 148),(R u96 Z1614 96),Z2390⟩,⟨⟨(R u65 Z402 65),Z3907,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),Z1799,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z599,Z3991,Z599,Z599⟩,(R Z1321 u122 122),(R u7 Z1976 7),Z2821⟩,⟨⟨(R u96 Z784 96),Z4078,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1462,(R u107 Z2221 107),Z3247⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3608,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1013,(R u96 Z1636 96),(R u107 Z2420 107)⟩,⟨⟨Z448,Z3930,Z448,Z448⟩,(R u56 Z1176 56),Z1846,Z2727⟩,⟨⟨Z633,Z4013,Z633,Z633⟩,Z1372,(R u56 Z2017 56),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z830 65),Z4112,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,Z2264,(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z4150 u114 114),Z882,Z882⟩,Z1526,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1065 6),Z1696,Z2470⟩,⟨⟨(R u107 Z507 107),Z3955,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1252 121),Z1895,Z2761⟩,⟨⟨(R u7 Z691 7),Z4039,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1409,Z2117,(R Z3099 u122 122)⟩⟩,⟨⟨⟨Z88,Z3441,Z88,Z88⟩,Z935,(R u96 Z1566 96),Z2342⟩,⟨⟨Z368,Z3868,Z368,Z368⟩,(R u70 Z1102 70),(R Z1742 u114 114),(R u57 Z2505 57)⟩,⟨⟨Z560,Z3977,Z560,Z560⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1941 70),(R u56 (R u51 Z2807 51) 56)⟩,⟨⟨(R u71 Z732 71),Z4061,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1431,(R u107 Z2202 107),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z189,Z3521,Z189,Z189⟩,Z984,(R u96 Z1622 96),(R Z2404 u43 43)⟩,⟨⟨(R Z417 u105 105),Z3911,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1142 71),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2693⟩,⟨⟨Z609,Z3997,Z609,Z609⟩,Z1336,(R u71 Z1991 71),Z2847⟩,⟨⟨(R u1 Z798 1),(R Z4083 u114 114),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1471,(R u107 Z2252 107),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1027 u5 5),Z1640,(R u107 Z2425 107)⟩,⟨⟨Z454,Z3936,Z454,Z454⟩,(R u96 Z1200 96),Z1850,Z2736⟩,⟨⟨(R u6 Z642 6),Z4017,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1377,(R u56 Z2025 56),(R u121 Z2936 121)⟩,⟨⟨Z840,Z4118,Z840,Z840⟩,(R Z1507 u32 32),Z2268,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3323,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z854,(R Z4133 u114 114),Z854,Z854⟩,Z1512,Z2278⟩,⟨⟨(R u7 Z286 7),Z3641,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1037,(R u1 Z1653 1),Z2439⟩,⟨⟨Z466,Z3941,Z466,Z466⟩,(R u57 Z1225 57),Z1869,(R Z2748 u125 125)⟩,⟨⟨(R u6 Z651 6),Z4024,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,Z2042,(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z4161,Z900,Z900⟩,Z1547,Z2330⟩,⟨⟨(R u71 Z313 71),Z3742,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1074 6),Z1705,(R Z2485 u110 110)⟩,⟨⟨Z521,Z3962,Z521,Z521⟩,(R u121 Z1261 121),(R u6 Z1912 6),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z701 7),Z4046,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1414 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z951,Z1572,Z2351⟩,⟨⟨(R u1 Z379 1),Z3900,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1116 7),(R u51 Z1749 51),Z2548⟩,⟨⟨Z576,Z3982,Z576,Z576⟩,Z1301,Z1958,(R u56 (R u51 Z2813 51) 56)⟩,⟨⟨(R Z760 u32 32),Z4068,(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1450 u61 61) u157 157),(R u107 Z2214 107),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3550,(R u6 Z259 6),(R u6 Z259 6)⟩,Z998,(R u96 Z1628 96),Z2412⟩,⟨⟨Z428,Z3921,Z428,Z428⟩,(R u71 Z1152 71),Z1831,Z2704⟩,⟨⟨Z618,(R Z4002 u114 114),Z618,Z618⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2000 71),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨(R u1 Z808 1),Z4102,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1480 u125 125),(R u107 Z2257 107),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z4139,Z863,Z863⟩,Z1517,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 Z294 7),Z3651,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1045,(R u65 Z1673 65),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z474,Z3945,Z474,Z474⟩,(R u57 Z1232 57),Z1881,Z2753⟩,⟨⟨(R u70 Z664 70),Z4030,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1402 96),(R Z2063 u120 120),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3413,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u51 Z911 51),Z1553,Z2334⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3752,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1089 70),Z1716,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z3966 u114 114),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1274,(R u6 Z1920 6),Z2787⟩,⟨⟨(R u71 Z714 71),Z4051,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1418 96),Z2158,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,(R (R Z973 u52 52) u148 148),Z1578,Z2384⟩,⟨⟨(R Z391 u137 137),Z3904,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1124 7),(R u107 Z1777 107),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z580,Z3986,Z580,Z580⟩,(R Z1318 u122 122),(R u7 Z1968 7),(R u51 Z2818 51)⟩,⟨⟨(R u96 Z775 96),Z4074,(R u96 Z775 96),(R u96 Z775 96)⟩,(R (R Z1454 u61 61) u157 157),(R u107 (R Z2218 u105 105) 107),Z3243⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3599,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1002,(R u96 Z1633 96),Z2416⟩,⟨⟨Z437,(R Z3925 u114 114),Z437,Z437⟩,Z1158,Z1839,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z627 u69 69),Z4010,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1369,Z2005,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u65 Z821 65),Z4108,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,Z2261,(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z4145,Z872,Z872⟩,(R u96 Z1522 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),Z3666,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1057,(R Z1687 u105 105),Z2466⟩,⟨⟨(R Z500 u43 43),Z3949,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u121 Z1246 121),Z1889,Z2758⟩,⟨⟨(R u70 Z676 70),Z4034,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1406 96),(R u57 Z2081 57),Z3096⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3424,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z925,(R u96 Z1563 96),Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3823,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1097 70),Z1724,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z555,Z3974,Z555,Z555⟩,Z1283,(R u6 Z1925 6),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u71 Z727 71),(R Z4056 u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1425,(R (R Z2167 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z164,Z3505,Z164,Z164⟩,Z978,(R u96 Z1617 96),Z2392⟩,⟨⟨(R u65 Z405 65),Z3908,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),Z1800,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3992,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u7 Z1977 7),(R u51 Z2823 51)⟩,⟨⟨Z787,Z4079,Z787,Z787⟩,Z1465,(R u107 (R Z2222 u105 105) 107),Z3254⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3609,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1019,(R u96 Z1637 96),(R u107 Z2421 107)⟩,⟨⟨Z450,Z3933,Z450,Z450⟩,(R Z1184 u32 32),Z1847,Z2730⟩,⟨⟨(R u6 Z635 6),Z4014,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1373,(R u56 Z2019 56),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z832 65),Z4114,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1500,Z2265,(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z894 u114 114),(R Z4151 u114 114),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1532,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3690,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1067 6),Z1698,Z2471⟩,⟨⟨(R u107 Z510 107),Z3956,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1255 121),(R Z1900 u69 69),Z2762⟩,⟨⟨(R u7 Z694 7),Z4040,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1410,Z2122,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3443,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z947 u115 115),(R u96 Z1567 96),Z2343⟩,⟨⟨(R u1 Z370 1),Z3895,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1103 70),(R Z1743 u114 114),(R u121 Z2531 121)⟩,⟨⟨Z564,Z3978,Z564,Z564⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1944 70),(R u56 Z2808 56)⟩,⟨⟨Z739,Z4062,Z739,Z739⟩,Z1434,(R u107 Z2203 107),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨Z190,Z3524,Z190,Z190⟩,Z986,(R u96 Z1623 96),(R Z2408 u43 43)⟩,⟨⟨Z421,Z3912,Z421,Z421⟩,(R u71 Z1144 71),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R Z2694 u114 114) u115 115) u120 120)⟩,⟨⟨Z610,Z3998,Z610,Z610⟩,Z1339,(R u71 Z1993 71),(R (R Z2853 u115 115) u120 120)⟩,⟨⟨(R u1 Z800 1),Z4085,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1476 u125 125),(R u107 Z2253 107),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3632,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1028 u5 5),(R u1 Z1644 1),(R u107 Z2427 107)⟩,⟨⟨Z457,Z3937,Z457,Z457⟩,(R Z1212 u120 120),Z1851,Z2739⟩,⟨⟨(R u6 Z644 6),Z4018,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1378,(R u56 Z2028 56),(R u121 Z2938 121)⟩,⟨⟨Z845,Z4120,Z845,Z845⟩,(R u96 Z1508 96),Z2269,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3326,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z856,Z4135,Z856,Z856⟩,Z1513,Z2280⟩,⟨⟨(R u7 Z287 7),Z3642,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1039,(R u1 Z1655 1),Z2444⟩,⟨⟨Z468,Z3942,Z468,Z468⟩,(R u57 Z1226 57),(R Z1874 u5 5),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z653 6),(R Z4025 u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,Z2048,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z902 51),Z4165,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1549,Z2331⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3743,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1076 6),Z1707,Z2486⟩,⟨⟨Z527,Z3963,Z527,Z527⟩,Z1263,(R u6 Z1914 6),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z704 7),Z4047,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,Z1573,Z2353⟩,⟨⟨(R u1 Z383 1),Z3901,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1118 7),(R u51 Z1752 51),Z2551⟩,⟨⟨Z577,Z3983,Z577,Z577⟩,Z1303,(R u7 Z1962 7),(R u56 Z2814 56)⟩,⟨⟨(R Z763 u32 32),Z4069,(R Z763 u32 32),(R Z763 u32 32)⟩,(R (R Z1451 u61 61) u157 157),(R u107 Z2215 107),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3551,(R u6 Z261 6),(R u6 Z261 6)⟩,Z999,(R u96 Z1629 96),(R u107 Z2413 107)⟩,⟨⟨Z431,Z3922,Z431,Z431⟩,(R u71 Z1153 71),Z1833,Z2707⟩,⟨⟨Z619,Z4005,Z619,Z619⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2002 71),(R u56 Z2862 56)⟩,⟨⟨(R u1 Z809 1),Z4104,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1481,(R u107 Z2258 107),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,(R Z4140 u114 114),Z866,Z866⟩,(R u96 Z1518 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 Z295 7),Z3661,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1048,(R u65 Z1676 65),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z477,Z3946,Z477,Z477⟩,(R u57 Z1234 57),Z1883,(R u56 Z2754 56)⟩,⟨⟨(R u70 Z667 70),Z4031,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R u57 Z2070 57),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3415,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u51 Z913 51),(R Z1555 u32 32),Z2335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3754,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1091 70),Z1718,(R u57 Z2493 57)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3969,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1275,(R u6 Z1921 6),Z2788⟩,⟨⟨(R u71 Z717 71),Z4052,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1419 96),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨Z161,Z3495,Z161,Z161⟩,(R (R Z975 u52 52) u148 148),Z1579,Z2385⟩,⟨⟨(R u65 Z396 65),Z3905,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),(R u107 Z1783 107),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z590,Z3987,Z590,Z590⟩,(R Z1319 u122 122),(R u7 Z1973 7),(R u51 Z2819 51)⟩,⟨⟨(R u96 Z777 96),Z4075,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1457,(R u107 (R Z2219 u105 105) 107),Z3245⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3602,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1003,(R u96 Z1634 96),Z2418⟩,⟨⟨Z440,(R Z3926 u114 114),Z440,Z440⟩,Z1163,Z1842,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z628 u69 69),Z4011,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1370,Z2011,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u65 Z824 65),Z4110,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,Z2262,(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z4146,Z873,Z873⟩,(R u96 Z1523 96),Z2317⟩,⟨⟨(R u71 Z302 71),Z3668,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1060 6),Z1693,Z2467⟩,⟨⟨(R u107 Z504 107),Z3950,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1249 121),Z1890,Z2759⟩,⟨⟨(R Z682 u110 110),Z4036,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u96 Z1407 96),(R u57 Z2083 57),Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3425,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z926,(R u96 Z1564 96),Z2340⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3854,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1099 70),Z1730,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z556,Z3975,Z556,Z556⟩,Z1286,(R u70 Z1935 70),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u71 Z729 71),Z4058,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z187,Z3517,Z187,Z187⟩,Z981,(R u96 Z1619 96),Z2396⟩,⟨⟨(R u65 Z408 65),Z3909,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1132 u151 151),Z1812,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z602 u5 5),Z3993,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1327,(R u7 Z1978 7),(R u51 Z2824 51)⟩,⟨⟨Z792,Z4081,Z792,Z792⟩,Z1466,(R u107 Z2250 107),Z3255⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3610,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1022,(R u96 Z1638 96),Z2422⟩,⟨⟨Z451,Z3934,Z451,Z451⟩,(R u96 Z1191 96),Z1848,Z2732⟩,⟨⟨(R u6 Z638 6),Z4015,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1374,Z2022,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z834 65),Z4115,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1502 u32 32),Z2266,(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z896 u114 114),(R Z4152 u114 114),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1534,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3696,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1069 6),Z1699,(R Z2482 u110 110)⟩,⟨⟨(R u107 Z513 107),Z3957,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1257 121),(R Z1901 u69 69),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z695 7),(R Z4041 u114 114),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1411,Z2124,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3445,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z948 u115 115),(R u96 Z1569 96),Z2345⟩,⟨⟨(R u1 Z373 1),Z3896,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1105,(R Z1744 u114 114),(R u121 Z2532 121)⟩,⟨⟨Z566,Z3979,Z566,Z566⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1947 70),(R u56 Z2809 56)⟩,⟨⟨Z743,Z4063,Z743,Z743⟩,Z1439,(R u107 Z2204 107),Z3211⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3545,(R u6 Z255 6),(R u6 Z255 6)⟩,Z990,(R u96 Z1625 96),(R u107 Z2409 107)⟩,⟨⟨Z424,Z3916,Z424,Z424⟩,(R u71 Z1146 71),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2695 u114 114) u115 115) u120 120)⟩,⟨⟨Z612,Z3999,Z612,Z612⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1994 71),(R (R Z2854 u115 115) u120 120)⟩,⟨⟨(R u1 Z802 1),Z4087,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1477 u125 125),(R u107 Z2254 107),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3633,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1032,(R u1 Z1647 1),Z2432⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,Z1216,Z1852,Z2742⟩,⟨⟨(R u6 Z647 6),Z4020,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1379,Z2033,(R u121 Z2943 121)⟩,⟨⟨Z847,Z4121,Z847,Z847⟩,(R u96 Z1509 96),Z2275,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3327,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z4137,Z858,Z858⟩,Z1514,Z2283⟩,⟨⟨(R u7 Z292 7),Z3644,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1041,(R u1 Z1656 1),Z2450⟩,⟨⟨Z469,Z3943,Z469,Z469⟩,(R u57 Z1229 57),(R Z1875 u5 5),(R Z2751 u125 125)⟩,⟨⟨(R Z656 u142 142),Z4027,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1391,(R Z2060 u120 120),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨(R u51 Z905 51),Z4166,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1550,Z2332⟩,⟨⟨Z315,Z3746,Z315,Z315⟩,(R u6 Z1077 6),Z1710,(R Z2487 u110 110)⟩,⟨⟨Z532,Z3964,Z532,Z532⟩,Z1269,(R u6 Z1915 6),Z2770⟩,⟨⟨(R u7 Z706 7),Z4048,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z963,Z1575,Z2354⟩,⟨⟨(R u1 Z385 1),Z3902,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1120 7),(R Z1768 u43 43),Z2560⟩,⟨⟨Z578,Z3984,Z578,Z578⟩,Z1316,(R u7 Z1965 7),(R u56 Z2815 56)⟩,⟨⟨(R u96 Z771 96),(R Z4070 u114 114),(R u96 Z771 96),(R u96 Z771 96)⟩,(R (R Z1452 u61 61) u157 157),(R u107 Z2216 107),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3559,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1000,(R u96 Z1631 96),(R u107 Z2414 107)⟩,⟨⟨Z433,Z3923,Z433,Z433⟩,(R u71 Z1155 71),Z1835,Z2712⟩,⟨⟨Z622,Z4006,Z622,Z622⟩,Z1365,(R u71 Z2003 71),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u1 Z811 1),Z4105,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1486,(R u107 Z2259 107),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z4142,Z868,Z868⟩,(R u96 Z1519 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u7 Z297 7),Z3663,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1051 u69 69),(R u65 Z1679 65),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z480,Z3947,Z480,Z480⟩,(R u57 Z1235 57),Z1884,(R u56 Z2755 56)⟩,⟨⟨(R u70 Z670 70),Z4032,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,(R u57 Z2072 57),Z3086⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3417,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u51 Z916 51),(R u96 Z1561 96),Z2336⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3756,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1093 70),Z1720,(R u57 Z2496 57)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3970,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1277,(R u6 Z1923 6),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u71 Z723 71),Z4054,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1420 96),(R (R Z2165 u105 105) u110 110),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z162,Z3500,Z162,Z162⟩,(R (R Z976 u52 52) u148 148),Z1586,Z2386⟩,⟨⟨(R u65 Z399 65),Z3906,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),(R Z1795 u115 115),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z596,Z3988,Z596,Z596⟩,(R Z1320 u122 122),(R u7 Z1974 7),Z2820⟩,⟨⟨(R u96 Z781 96),Z4076,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1459,(R u107 (R Z2220 u105 105) 107),Z3246⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3603,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1004,(R u96 Z1635 96),(R u107 Z2419 107)⟩,⟨⟨Z443,Z3929,Z443,Z443⟩,(R u56 Z1170 56),Z1845,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z630 u69 69),Z4012,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1371,Z2016,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u65 Z828 65),Z4111,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1491,Z2263,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,(R Z4148 u114 114),Z876,Z876⟩,Z1525,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1063 6),Z1695,Z2469⟩,⟨⟨Z506,Z3952,Z506,Z506⟩,(R u121 Z1251 121),Z1892,Z2760⟩,⟨⟨Z686,Z4037,Z686,Z686⟩,(R u96 Z1408 96),(R Z2086 u43 43),Z3098⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3427,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z929,(R u96 Z1565 96),Z2341⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3866,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1100 70),Z1741,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z558,Z3976,Z558,Z558⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1938 70),Z2806⟩,⟨⟨(R u71 Z730 71),Z4060,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1430,(R (R Z2169 u110 110) u122 122),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨Z188,Z3519,Z188,Z188⟩,Z982,(R u96 Z1620 96),Z2398⟩,⟨⟨(R u65 Z411 65),Z3910,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1139 71),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z604 u5 5),Z3994,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1333,(R u71 Z1988 71),Z2846⟩,⟨⟨(R u1 Z795 1),Z4082,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,(R u107 Z2251 107),Z3257⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3611,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1025 u5 5),(R u96 Z1639 96),Z2424⟩,⟨⟨Z453,Z3935,Z453,Z453⟩,(R u96 Z1194 96),Z1849,Z2733⟩,⟨⟨(R u6 Z641 6),Z4016,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,(R u56 Z2023 56),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u65 Z837 65),(R Z4116 u114 114),(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1505 u32 32),Z2267,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z897 u114 114),Z4159,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1545,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3697,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1071 6),Z1701,(R Z2483 u110 110)⟩,⟨⟨(R u107 Z516 107),Z3958,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1258 121),(R Z1902 u69 69),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z697 7),Z4043,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1412 96),Z2126,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z949 u115 115),(R u96 Z1570 96),Z2346⟩,⟨⟨(R u1 Z376 1),Z3897,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1110,(R Z1745 u114 114),(R (R Z2537 u114 114) u115 115)⟩,⟨⟨Z574,Z3980,Z574,Z574⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1950 70),(R u56 (R u51 Z2811 51) 56)⟩,⟨⟨Z746,Z4065,Z746,Z746⟩,Z1440,(R u107 Z2206 107),Z3231⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3546,(R u6 Z256 6),(R u6 Z256 6)⟩,Z995,(R u96 Z1626 96),Z2410⟩,⟨⟨Z425,Z3917,Z425,Z425⟩,(R u71 Z1148 71),Z1826,(R (R (R Z2696 u114 114) u115 115) u120 120)⟩,⟨⟨Z613,Z4000,Z613,Z613⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1997 71),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨(R u1 Z804 1),Z4088,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),(R u107 Z2255 107),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3635,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1034,(R u1 Z1649 1),Z2435⟩,⟨⟨Z460,Z3939,Z460,Z460⟩,(R u57 Z1220 57),Z1860,Z2745⟩,⟨⟨(R u6 Z648 6),Z4021,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,Z2038,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z849,Z4122,Z849,Z849⟩,(R u96 Z1510 96),Z2276,Z3320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461843 ok2461843)
