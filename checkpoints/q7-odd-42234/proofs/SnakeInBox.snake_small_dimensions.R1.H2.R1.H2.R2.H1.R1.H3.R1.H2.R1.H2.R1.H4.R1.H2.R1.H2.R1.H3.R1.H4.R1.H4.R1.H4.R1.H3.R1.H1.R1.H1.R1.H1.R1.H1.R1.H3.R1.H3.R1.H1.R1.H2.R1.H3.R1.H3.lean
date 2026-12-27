import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 13490495683) (lf 1908841)) (node (node (lf 1695919) (lf 15704342533) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 129207314784459) (lf 1076488969238724782)) (node (node (lf 963853893275631750) (lf 98966247473176) (lf 963853893275631750) (lf 963853893275631750)) (lf 103915996995733) (lf 118761551708356) (lf 3326211)) (node (node (lf 6375596055) (lf 136354072559706) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 6376087639) (lf 3522863))) (node (node (node (lf 565253) (lf 3539313) (lf 565253) (lf 565253)) (lf 89464347790445215167578120) (lf 56630687883331) (lf 128108608430249)) (node (node (lf 1812127763) (lf 12080701492) (lf 1812127763) (lf 1812127763)) (lf 91277957943850287122169894) (lf 5302214727) (lf 25233924200)) (node (node (lf 7969822190145161576596) (lf 119858042454056) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 170428463366166) (lf 122609976533143) (lf 3260685)) (node (lf 270367) (lf 8523341883) (lf 122610245099727) (lf 3522875))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58826892337187) (lf 8486430125394151096454) (lf 130857655943338)) (node (node (lf 29139004497941) (lf 16644104312) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 5436465225) (lf 2097405)) (node (node (lf 120407194820755) (lf 109963645616186) (lf 120407194820755) (lf 120407194820755)) (lf 11584825526706189451290) (lf 1117012018962530504) (lf 3277079)) (node (lf 11476967587) (lf 139650796044446) (lf 193520355377184) (lf 3375433))) (node (node (node (lf 1679533) (lf 11274616837) (lf 1679533) (lf 1679533)) (lf 1053937981860438178) (lf 119310502125705) (lf 69826438324327)) (node (node (lf 7822122132367603810436) (lf 14228267092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550840499) (lf 14430150867) (lf 140754603065566)) (node (node (lf 10805813403) (lf 139651399532616) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 122060489244826) (lf 3326245)) (node (lf 11611185315) (lf 6644342851) (lf 61029808365639) (lf 3473751)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391851) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427555) (lf 117111747322053) (lf 66527500755017)) (node (node (lf 270353) (lf 16912449541) (lf 270353) (lf 270353)) (lf 846773498580123812) (lf 129207314768067) (lf 909361)) (node (node (lf 18143619751945) (lf 117657945423896) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163571364) (lf 118761551593620) (lf 3482023)) (node (node (lf 12819112095) (lf 136354877866086) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 6376054863) (lf 3473717))) (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (lf 101716168335525) (lf 98531217821735768159698950) (lf 136904835670185)) (node (node (lf 10134659219) (lf 13422878792) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 14027448523) (lf 25233924200)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 999917878962077846) (lf 3211535)) (node (lf 88521290514576) (lf 8523341871) (lf 140202699612319) (lf 3408193))) (node (node (node (lf 6198790635083801870468) (lf 3408255) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994520702001000833058) (lf 1646665) (lf 1024045)) (node (node (lf 83417800140907063963435012) (lf 17046757502) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318457409680) (lf 114912791199888) (lf 17181941948)) (node (node (lf 981871590655615122) (lf 126456320278586) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399648939) (lf 1117012018828214424) (lf 3473689)) (node (lf 12013887651) (lf 4228358193) (lf 7181459523) (lf 3490121))) (node (node (node (lf 647185) (lf 12482723845) (lf 647185) (lf 647185)) (lf 3288703019) (lf 8560262142083443769540) (lf 69826438291535)) (node (node (lf 47830433718291) (lf 14630920282) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 14698602707) (lf 140203706269886)) (node (node (lf 12684894365) (lf 128657088397396) (lf 12684894365) (lf 12684894365)) (lf 8389107771) (lf 745557) (lf 3309863)) (node (lf 12148088997) (lf 13356277955) (lf 13208364209916567371846) (lf 3342685)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 7822338331541218279556) (lf 8121032745)) (node (node (lf 1319057) (lf 1187847) (lf 1319057) (lf 1319057)) (lf 4228259887) (lf 1053962173398212802) (lf 1657385142991847472)) (node (node (lf 1261025489527668744) (lf 136349643374616) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 846777897163456660) (lf 1540282755446358086) (lf 3178761)) (node (node (lf 14966579355) (lf 138554169589866) (lf 14966579355) (lf 14966579355)) (lf 1135011022429913260) (lf 8523603999) (lf 3408183))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (lf 128105521160329) (lf 118211393167559) (lf 7449960491)) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 13893198023) (lf 136904835801273)) (node (node (lf 10404224882845128286226) (lf 116560312827956) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136351858458776) (lf 119311441764505) (lf 3326223)) (node (lf 2617548835) (lf 69823216705583) (lf 1004422578034032798) (lf 3522881))) (node (node (node (lf 368657) (lf 3539327) (lf 368657) (lf 368657)) (lf 102815948431523) (lf 12101424440460528091144) (lf 8523735147)) (node (node (lf 99516339626131) (lf 11275477032) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 6107603027) (lf 210015244632126)) (node (node (lf 4093878299) (lf 139650460008506) (lf 4093878299) (lf 4093878299)) (lf 105015911276699) (lf 6107586635) (lf 3195163)) (node (lf 29140078338083) (lf 175926021685296) (lf 1900740) (lf 3391829))) (node (node (node (lf 1302673) (lf 14227767301) (lf 1302673) (lf 1302673)) (lf 3288703013) (lf 8560262142083443769480) (lf 131407411994831)) (node (node (lf 2080563219) (lf 15704662122) (lf 2080563219) (lf 2080563219)) (lf 1387141674136125476) (lf 14698569875) (lf 17249042680)) (node (node (lf 2214846491) (lf 119861129461846) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 6107602973) (lf 3457321)) (node (lf 2751782947) (lf 14161600707) (lf 131407277777095) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 47834058006599) (lf 15638257865)) (node (node (lf 1543675923) (lf 10201653272) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 114362968260804) (lf 203416228479026)) (node (node (lf 101715094446217) (lf 102265856147496) (lf 101715094446217) (lf 101715094446217)) (lf 1396149972701069334) (lf 1540282755446259734) (lf 3326217)) (node (node (lf 8191210140627843104918) (lf 139654889193596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 69825364451407) (lf 3522871))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (lf 8560118005452542083208) (lf 127007486173379) (lf 131407411765419)) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 16040714439) (lf 136904768684216)) (node (node (lf 102814874558611) (lf 128654940913716) (lf 102814874558611) (lf 102814874558611)) (lf 94902964506261946789871642) (lf 136903762026697) (lf 3227925)) (node (lf 3422871587) (lf 140200551866543) (lf 778321) (lf 3342661))) (node (node (node (lf 1417361) (lf 1089553) (lf 1417361) (lf 1417361)) (lf 129204361715875) (lf 119310502125765) (lf 7449927759)) (node (node (lf 117108525703317) (lf 12483436602) (lf 117108525703317) (lf 117108525703317)) (lf 417827) (lf 5839151171) (lf 141304358887647)) (node (node (lf 270365) (lf 126457259802696) (lf 270365) (lf 270365)) (lf 855787295844221082) (lf 122610245066907) (lf 3178789)) (node (lf 95119098552483) (lf 175925887369248) (lf 1605796) (lf 3539285))) (node (node (node (lf 1433735) (lf 14630469637) (lf 1433735) (lf 1433735)) (lf 368677) (lf 1486237360290619458) (lf 140203773452495)) (node (node (lf 118207768879251) (lf 16912621692) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447603) (lf 5704818709) (lf 3219847)) (node (node (lf 2080595991) (lf 138552827412566) (lf 2080595991) (lf 2080595991)) (lf 8389107757) (lf 1024029) (lf 3195179)) (node (lf 6912548903) (lf 46734143692867) (lf 130857454854310) (lf 3539297))))) (node (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (lf 96218610196643) (lf 117111747289283) (lf 8121032807)) (node (node (lf 927837191354318982) (lf 15704563818) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686309) (lf 120410416439491) (lf 1144045712696787118)) (node (node (lf 963857191810515078) (lf 102264782405656) (lf 963857191810515078) (lf 963857191810515078)) (lf 99517816152213) (lf 118761551708308) (lf 3350935)) (node (node (lf 6375858207) (lf 138553095848026) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 6376087631) (lf 3375413))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (lf 10920940888539839889416) (lf 56630687948871) (lf 16712016073)) (node (node (lf 5570224147) (lf 12482723847) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 6375989319) (lf 25233924200)) (node (node (lf 7969822186296669536392) (lf 126455112319016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396149972701069334) (lf 999917878962176198) (lf 3293453)) (node (lf 2214830105) (lf 516143) (lf 140202699612375) (lf 3277117))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 58827831877675) (lf 8486466154191170060422) (lf 1024107)) (node (node (lf 46731190542357) (lf 16912449543) (lf 46731190542357) (lf 46731190542357)) (lf 401453) (lf 5436465225) (lf 17181941948)) (node (node (lf 120409073901723) (lf 116560715481146) (lf 120409073901723) (lf 120409073901723)) (lf 11584834533905444192282) (lf 977398781112287384) (lf 3375385)) (node (lf 12013838499) (lf 1144019321196232862) (lf 7181492323) (lf 3408201))) (node (node (node (lf 918828892453732484) (lf 11275378728) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053944579064430763) (lf 128107668906181) (lf 61030076833871)) (node (node (lf 7822230220957683957892) (lf 14362001425) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170915) (lf 14698586323) (lf 140754603065534)) (node (node (lf 10537361557) (lf 117661971955796) (lf 10537361557) (lf 10537361557)) (lf 4094124085) (lf 122060489179290) (lf 3162407)) (node (lf 12148056227) (lf 5033746499) (lf 61029808365607) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (lf 783718705347707014) (lf 13758963909) (lf 66527500754985)) (node (node (lf 401425) (lf 16912523388) (lf 401425) (lf 401425)) (lf 1433647) (lf 981897982156300482) (lf 7449747505)) (node (node (lf 1261025489527685140) (lf 119856968712216) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846777897163571348) (lf 1761367) (lf 3514795)) (node (node (lf 14966595743) (lf 138553901154406) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 8523604055) (lf 3506485))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (lf 128105521160359) (lf 113812943986883) (lf 1117020816129196200)) (node (node (lf 10403094675) (lf 14227767303) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 14027448519) (lf 141303956185305)) (node (node (lf 50031738724379) (lf 139649252048936) (lf 50031738724379) (lf 50031738724379)) (lf 136901614182553) (lf 999917328870719638) (lf 3244303)) (node (lf 88521290481808) (lf 8523341855) (lf 140202699579599) (lf 3440961))) (node (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994736874783114616866) (lf 40136939708425) (lf 200119438622764)) (node (node (lf 83418980732527781374738436) (lf 10200743953) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318457376912) (lf 114912791167120) (lf 2089087)) (node (node (lf 1286173) (lf 128655343566906) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 1794139) (lf 3490073)) (node (lf 801734203301724323) (lf 4228358177) (lf 7181459491) (lf 3539273))) (node (node (node (lf 385055) (lf 12483338298) (lf 385055) (lf 385055)) (lf 3020251173) (lf 7969930299079227113608) (lf 69826438291503)) (node (node (lf 2080579607) (lf 15435874321) (lf 2080579607) (lf 2080579607)) (lf 837768498751226002) (lf 14430134467) (lf 141304359002361)) (node (node (lf 12684861589) (lf 136353669906516) (lf 12684861589) (lf 12684861589)) (lf 33539064504365) (lf 1024091) (lf 3375401)) (node (lf 12148121765) (lf 13624713411) (lf 13208364209916567371814) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 1630279) (lf 7047028777)) (node (node (lf 1450129) (lf 1105937) (lf 1450129) (lf 1450129)) (lf 7449485359) (lf 14027432139) (lf 811091)) (node (node (lf 101715094462613) (lf 138548666662936) (lf 101715094462613) (lf 101715094462613)) (lf 4228276263) (lf 12617996332616565440534) (lf 3211529)) (node (node (lf 12819095703) (lf 139653681234026) (lf 12819095703) (lf 12819095703)) (lf 1135011022429913244) (lf 52232909938767) (lf 3424567))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 127007486189767) (lf 7181459499)) (node (node (lf 12013723795) (lf 14630469639) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 14966972619) (lf 140754200363224)) (node (node (lf 10404368998033204142098) (lf 117659824472116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136351858360472) (lf 136903762043081) (lf 3424531)) (node (lf 2885984291) (lf 69823216705567) (lf 1144036915530088606) (lf 3547567))) (node (node (node (lf 368669) (lf 1105925) (lf 368669) (lf 368669)) (lf 129204227498147) (lf 12101532526851584983048) (lf 7449960527)) (node (node (lf 117108525670547) (lf 12080021521) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 5704933443) (lf 210015244501054)) (node (node (lf 237595) (lf 116561655005256) (lf 237595) (lf 237595)) (lf 105015911211163) (lf 6107586587) (lf 3244315)) (node (lf 29140078370853) (lf 175926021685280) (lf 1900708) (lf 3424597))) (node (node (node (lf 1433745) (lf 14228168788) (lf 1433745) (lf 1433745)) (lf 4094042157) (lf 8560262142083443753096) (lf 131407411994799)) (node (node (lf 5838659603) (lf 16643981329) (lf 5838659603) (lf 5838659603)) (lf 1387141674136125460) (lf 8043744303020015894674) (lf 3162371)) (node (node (lf 2214846487) (lf 126458199326806) (lf 2214846487) (lf 2214846487)) (lf 4094074925) (lf 8389353501) (lf 3506473)) (node (lf 56627600613411) (lf 14161633475) (lf 131407277777063) (lf 3473761)))) (node (node (node (node (lf 73733) (lf 3457393) (lf 73733) (lf 73733)) (lf 57727112241161) (lf 56630151028807) (lf 15638257833)) (node (node (lf 1812111379) (lf 11274616839) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 1695823) (lf 1728691)) (node (node (lf 119309428007061) (lf 109962437656616) (lf 119309428007061) (lf 119309428007061)) (lf 170428463464486) (lf 12617996332616565440534) (lf 3178765)) (node (lf 1318945) (lf 516155) (lf 69825364451359) (lf 3359035))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (lf 8560118009301034123400) (lf 127008023044291) (lf 15973834954)) (node (node (lf 1220629) (lf 15704342535) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 16040845519) (lf 1153058409375531192)) (node (node (lf 120407060603027) (lf 136351522422836) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051498) (lf 119311307448473) (lf 3277077)) (node (lf 6644129827) (lf 140200551866527) (lf 778273) (lf 3211591))) (node (node (node (lf 1679505) (lf 1187973) (lf 1679505) (lf 1679505)) (lf 129205167055019) (lf 128106595147973) (lf 7449927727)) (node (node (lf 117110136316053) (lf 13422362641) (lf 117110136316053) (lf 117110136316053)) (lf 417811) (lf 5839151123) (lf 141304358887615)) (node (node (lf 4093878293) (lf 128656283091016) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 122610245001371) (lf 3195173)) (node (lf 99517145063587) (lf 1597507) (lf 15570862244) (lf 3359063))) (node (node (node (lf 1695879) (lf 14630821978) (lf 1695879) (lf 1695879)) (lf 499757) (lf 120410416455883) (lf 140203773452463)) (node (node (lf 118208171548823) (lf 17046683665) (lf 118208171548823) (lf 118208171548823)) (lf 101716973740197) (lf 1531270608053633044) (lf 3227907)) (node (node (lf 4228112411) (lf 139652339056726) (lf 4228112411) (lf 4228112411)) (lf 8389107741) (lf 8389304349) (lf 3244331)) (node (lf 56628003266595) (lf 1459205866317692932) (lf 127558852591782) (lf 3309923))))) (node (node (node (node (node (lf 548883) (lf 3506535) (lf 548883) (lf 548883)) (lf 127004935774371) (lf 13758931139) (lf 7047274569)) (node (node (lf 1187857) (lf 16643981317) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 129206509461699) (lf 1144045712428351662)) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 972894631594852500) (lf 3416479)) (node (node (lf 10805829787) (lf 139652607492186) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 8523604059) (lf 3391797))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (lf 10920940892388331929608) (lf 98530627489893313900199942) (lf 16712016041)) (node (node (lf 5570256915) (lf 12483354682) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 7449731143) (lf 3080313)) (node (node (lf 7969822190145161576584) (lf 128654135607336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 999917878962176150) (lf 3326221)) (node (lf 270365) (lf 516127) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 58827831894059) (lf 8486466157489772093574) (lf 876589)) (node (node (lf 46732801155093) (lf 16912539772) (lf 46732801155093) (lf 46732801155093)) (lf 401449) (lf 663631) (lf 17181941948)) (node (node (lf 120409073868947) (lf 117660227125306) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559987) (lf 1117012018962530456) (lf 3408153)) (node (lf 11476983971) (lf 139650795946142) (lf 6913024067) (lf 3424585))) (node (node (node (lf 253969) (lf 12080021509) (lf 253969) (lf 253969)) (lf 1053944578930204834) (lf 119310502109321) (lf 61030076833839)) (node (node (lf 1237015) (lf 14362484822) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 14295916739) (lf 140754602934462)) (node (node (lf 12684861595) (lf 119860995244116) (lf 12684861595) (lf 12684861595)) (lf 4094124077) (lf 120410617757850) (lf 3211559)) (node (lf 99517413531813) (lf 5570617411) (lf 56631493189671) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 1035920284480454790) (lf 14295834821) (lf 57731273269289)) (node (node (lf 663569) (lf 17046683653) (lf 663569) (lf 663569)) (lf 3288719403) (lf 1053955576194228418) (lf 663601)) (node (node (lf 1261021641035644936) (lf 126454038577176) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 828761849185206420) (lf 47834326425623) (lf 3547567)) (node (node (lf 10671579287) (lf 139653412798566) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 6376054815) (lf 3522869))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (lf 128104447402121) (lf 118210990497987) (lf 1925227)) (node (node (lf 12013707411) (lf 14228185172) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 14966989007) (lf 141303956185273)) (node (node (lf 50031738740763) (lf 102266661453876) (lf 50031738740763) (lf 50031738740763)) (lf 101716906541208) (lf 119311441764553) (lf 3260687)) (node (lf 88521156264080) (lf 4228341807) (lf 140202699579551) (lf 3473729))) (node (node (node (lf 7379454313395251101828) (lf 3473791) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082665643) (lf 57729259986953) (lf 1957999)) (node (node (lf 99516071190675) (lf 10201735192) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 1728595) (lf 69826438225983)) (node (node (lf 2214830107) (lf 136351925076026) (lf 2214830107) (lf 2214830107)) (lf 103916399583387) (lf 6376087635) (lf 3522841)) (node (lf 1351717) (lf 4228259873) (lf 13060772241828601151522) (lf 3162443))) (node (node (node (lf 647215) (lf 13422362629) (lf 647215) (lf 647215)) (lf 4094009387) (lf 8560226109437932765320) (lf 110621361574202983892762670)) (node (node (lf 47830836387863) (lf 15436226662) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 14430134419) (lf 17249059068)) (node (node (lf 846764701413228692) (lf 138552693194836) (lf 846764701413228692) (lf 846764701413228692)) (lf 33539064504349) (lf 745501) (lf 3408169)) (node (lf 6641602578041397330052) (lf 14161584323) (lf 13208337187768711561254) (lf 3375457)))) (node (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 47833655337027) (lf 66527500509225)) (node (node (lf 1712273) (lf 1187975) (lf 1712273) (lf 1712273)) (lf 3154468903) (lf 13758980293) (lf 811059)) (node (node (lf 101715094462601) (lf 139648178307096) (lf 101715094462601) (lf 101715094462601)) (lf 4228276247) (lf 1540282755446358038) (lf 3227913)) (node (node (lf 14966579351) (lf 138555109113976) (lf 14966579351) (lf 14966579351)) (lf 1135011022429847708) (lf 69825364451415) (lf 3473719))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (lf 8560118009301034123428) (lf 127008023060679) (lf 61030076801099)) (node (node (lf 14161207443) (lf 14630838362) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 16040714443) (lf 140754200363192)) (node (node (lf 10404369013426501156891) (lf 119858847760436) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1531963) (lf 119311441666201) (lf 3178773)) (node (lf 6644080675) (lf 8523341871) (lf 1144036915530023070) (lf 3178821))) (node (node (node (lf 1206988891270283268) (lf 1089543) (lf 1206988891270283268) (lf 1206988891270283268)) (lf 129205167038635) (lf 12101532530700077023240) (lf 7449960495)) (node (node (lf 117110136283283) (lf 12080783412) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 5704933395) (lf 1720444884026638398)) (node (node (lf 2214830101) (lf 117661166649416) (lf 2214830101) (lf 2214830101)) (lf 102816351084699) (lf 12765570287405265141786) (lf 3277083)) (node (lf 10773096719422698307588) (lf 1441185969645944864) (lf 15570862244) (lf 3473749))) (node (node (node (lf 1695889) (lf 14362001413) (lf 1695889) (lf 1695889)) (lf 401453) (lf 1663051) (lf 140203773485263)) (node (node (lf 5838725143) (lf 16644186232) (lf 5838725143) (lf 5838725143)) (lf 1387137825643986964) (lf 1744981) (lf 3187075)) (node (node (lf 4228128799) (lf 128657222615126) (lf 4228128799) (lf 4228128799)) (lf 4094074909) (lf 1024085) (lf 3522857)) (node (lf 3154452519) (lf 945866985711370435) (lf 128108608413863) (lf 3490145)))) (node (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (lf 10920688686960707141640) (lf 56630687899719) (lf 136904835915977)) (node (node (lf 3422724115) (lf 11275395112) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 5436465223) (lf 1720498)) (node (node (lf 6789122479188201341064) (lf 116559507521576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 170428463464470) (lf 119311441748167) (lf 3195149)) (node (lf 2214846489) (lf 4228341807) (lf 69825364418639) (lf 3391803))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 127008023109831) (lf 15973834922)) (node (node (lf 29138736029715) (lf 15704580202) (lf 29138736029715) (lf 29138736029715)) (lf 3288719401) (lf 8781650092566125297862) (lf 2072701)) (node (node (lf 120409073885339) (lf 138550545711156) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455804051482) (lf 136903762026649) (lf 3211543)) (node (lf 87650737709102135901454371) (lf 105015844126878) (lf 6376005665) (lf 3227975))) (node (node (node (lf 1417373) (lf 10200743941) (lf 1417373) (lf 1417373)) (lf 129205167022243) (lf 110514274869385) (lf 8523735119)) (node (node (lf 117110136348821) (lf 13422960712) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 6107586627) (lf 141304358756543)) (node (node (lf 237589) (lf 136352864600136) (lf 237589) (lf 237589)) (lf 846779546229620890) (lf 120410684874907) (lf 3227941)) (node (lf 11342749859) (lf 4765294659) (lf 1892455) (lf 3408215))) (node (node (node (lf 1433759) (lf 15435874309) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 120410282221763) (lf 1144045712696983758)) (node (node (lf 118208171532435) (lf 17046839422) (lf 118208171532435) (lf 118208171532435)) (lf 101716973740181) (lf 119311307530437) (lf 3260675)) (node (node (lf 6375596059) (lf 126458467762266) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 1567320846086340636) (lf 3260715)) (node (lf 6912532515) (lf 1459212463387459588) (lf 1071984270166769830) (lf 3359079))))) (node (node (node (node (node (lf 548899) (lf 3539303) (lf 548899) (lf 548899)) (lf 127005338443943) (lf 14295802051) (lf 7047274537)) (node (node (lf 139273) (lf 16644087928) (lf 139273) (lf 139273)) (lf 12684992677) (lf 129207314800843) (lf 909417)) (node (node (lf 18143619768341) (lf 116558433779736) (lf 18143619768341) (lf 18143619768341)) (lf 103915996881045) (lf 117112082825364) (lf 3449251)) (node (node (lf 10805829783) (lf 128658296356966) (lf 10805829783) (lf 10805829783)) (lf 139100906021037) (lf 6376087583) (lf 3424565))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (lf 10920940892388331913224) (lf 98531217785703672605851654) (lf 15638012073)) (node (node (lf 82814444134824463330082835) (lf 13422362631) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 7449862223) (lf 25233924200)) (node (node (lf 7969822190145161560200) (lf 136350717116456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 972895731106496662) (lf 3162383)) (node (lf 270361) (lf 1040447) (lf 140202699612367) (lf 3375425))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (lf 58827831861283) (lf 8486466157489704943750) (lf 8389484589)) (node (node (lf 46732801187861) (lf 17046683655) (lf 46732801187861) (lf 46732801187861)) (lf 97318524526761) (lf 663625) (lf 2072764)) (node (node (lf 837756402579759250) (lf 119859250413626) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559963) (lf 1117012018962432152) (lf 3424537)) (node (lf 12013854883) (lf 1144019321196232862) (lf 6913024035) (lf 3457353))) (node (node (node (lf 385041) (lf 12080685108) (lf 385041) (lf 385041)) (lf 1417261) (lf 128106595131529) (lf 69826438324271)) (node (node (lf 1677910035) (lf 14630469649) (lf 1677910035) (lf 1677910035)) (lf 12550824099) (lf 14295916691) (lf 1153061708313116862)) (node (node (lf 10805813397) (lf 126458065109076) (lf 10805813397) (lf 10805813397)) (lf 4094124061) (lf 999919527894007962) (lf 3227943)) (node (lf 11611218085) (lf 6644359235) (lf 61029808136231) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 1035923583082487942) (lf 14295867589) (lf 8121032777)) (node (node (lf 1187977) (lf 17046741118) (lf 1187977) (lf 1187977)) (lf 3288719399) (lf 1053962173398221003) (lf 7047094321)) (node (node (lf 1261025489527685128) (lf 128653061865496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 846776247694688404) (lf 52232641372183) (lf 3383707)) (node (node (lf 12819095707) (lf 136355146301546) (lf 12819095707) (lf 12819095707)) (lf 851282596235411612) (lf 8523604047) (lf 3359031))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 101716168319113) (lf 127007083520195) (lf 7449960547)) (node (node (lf 14161191059) (lf 14362001415) (lf 14161191059) (lf 14161191059)) (lf 16040452267) (lf 16040730831) (lf 141303956054201)) (node (node (lf 50031738707987) (lf 109963242962996) (lf 50031738707987) (lf 50031738707987)) (lf 136351858458792) (lf 136903762043093) (lf 3293455)) (node (lf 1335331) (lf 8523341883) (lf 1144036915530088654) (lf 3506497))) (node (node (node (lf 237585) (lf 3506559) (lf 237585) (lf 237585)) (lf 129204361732267) (lf 12101532530700077023300) (lf 7449960551)) (node (node (lf 117108257235091) (lf 11274616849) (lf 117108257235091) (lf 117108257235091)) (lf 434227) (lf 5839167571) (lf 210015244632158)) (node (node (lf 1946378261) (lf 138550948364346) (lf 1946378261) (lf 1946378261)) (lf 105015911276715) (lf 6376087579) (lf 3162395)) (node (lf 29139809902627) (lf 4094042145) (lf 15637979301) (lf 3375445))) (node (node (node (lf 9961593105864873607174) (lf 13422862408) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 368683) (lf 8560262138234951729288) (lf 140203773485287)) (node (node (lf 5838675991) (lf 15704342545) (lf 5838675991) (lf 5838675991)) (lf 33538661720085) (lf 14698569923) (lf 17249059064)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 8389353557) (lf 3424553)) (node (lf 1368103) (lf 13624729795) (lf 13208364209916567142438) (lf 3408225)))) (node (node (node (node (lf 873787397950718084) (lf 3408241) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 56629748359235) (lf 16712016103)) (node (node (lf 1204243) (lf 10200743943) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 14027432133) (lf 679987)) (node (node (lf 119309428007063) (lf 98967321215016) (lf 119309428007063) (lf 119309428007063)) (lf 4228177943) (lf 1540278906820018198) (lf 3260681)) (node (node (lf 14966841503) (lf 139654620758136) (lf 14966841503) (lf 14966841503)) (lf 1135011022027194524) (lf 52232909938719) (lf 3506487))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 118211393151171) (lf 13355938164155175485482)) (node (node (lf 12013756563) (lf 15435874311) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715651750) (lf 14966972615) (lf 140754200232120)) (node (node (lf 120407194837147) (lf 126455917625396) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399019) (lf 136903762043033) (lf 3195157)) (node (lf 2886000675) (lf 8523341855) (lf 1144036915261587614) (lf 3195205))) (node (node (node (lf 1286289) (lf 1187845) (lf 1286289) (lf 1286289)) (lf 102816082649251) (lf 12101532530700077006856) (lf 8523735143)) (node (node (lf 99516339658901) (lf 12482723857) (lf 99516339658901) (lf 99516339658901)) (lf 483379) (lf 6107619411) (lf 1720444884026638398)) (node (node (lf 4093911069) (lf 119860189937736) (lf 4093911069) (lf 4093911069)) (lf 855787295844221098) (lf 122610245066955) (lf 3391779)) (node (lf 10773132750418740527108) (lf 175926021586976) (lf 15570862244) (lf 3490133))) (node (node (node (lf 1302663) (lf 14362386518) (lf 1302663) (lf 1302663)) (lf 4094009381) (lf 58829979639883) (lf 140203773485231)) (node (node (lf 84023517438318590189256710) (lf 16912449553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141674136010772) (lf 5704933397) (lf 3195139)) (node (node (lf 6375612447) (lf 136353804124246) (lf 6375612447) (lf 6375612447)) (lf 8389107765) (lf 696349) (lf 3162411)) (node (lf 56628003282983) (lf 1613893) (lf 130857454854342) (lf 3514795)))) (node (node (node (node (lf 303109) (lf 3506545) (lf 303109) (lf 303109)) (lf 10920940892388331929636) (lf 47834057990211) (lf 136904835915945)) (node (node (lf 5570207763) (lf 12080021511) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 7449747535) (lf 2039929)) (node (node (lf 7969714099905612644488) (lf 117659019165736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 170427658059798) (lf 122610110881991) (lf 3244301)) (node (lf 2214846489) (lf 4228341791) (lf 69825364418591) (lf 3440955))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 7896134315035445444742) (lf 15772237994)) (node (node (lf 46732801122323) (lf 16643981319) (lf 46732801122323) (lf 46732801122323)) (lf 401455) (lf 1712209) (lf 1024061)) (node (node (lf 102815008776339) (lf 139650057355316) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455803985946) (lf 136903761928345) (lf 3227927)) (node (lf 11208532131) (lf 139650796044462) (lf 663585) (lf 3342663))) (node (node (node (lf 1679517) (lf 10201636888) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 128107668906183) (lf 8523735087)) (node (node (lf 6641530511650192507012) (lf 14227767313) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 6107586579) (lf 140203773386943)) (node (node (lf 499741) (lf 138551887888456) (lf 499741) (lf 499741)) (lf 855786745484361882) (lf 122060489244874) (lf 3309861)) (node (lf 99517413499043) (lf 5570601027) (lf 57731273252903) (lf 3424599))) (node (node (node (lf 1695903) (lf 15436128358) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 129206375243971) (lf 1144045712696983726)) (node (node (lf 711652314142883974) (lf 92369177608216) (lf 711652314142883974) (lf 711652314142883974)) (lf 103915996995749) (lf 119311307415701) (lf 3293443)) (node (node (lf 4228112407) (lf 128657491050586) (lf 4228112407) (lf 4228112407)) (lf 95509714816837451367415836) (lf 1826911) (lf 3309867)) (node (lf 6912598055) (lf 117111478853827) (lf 130857387475110) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7416782f50f061c3c4228ae113fa149443884e90ad221e2570c57f15e6223437585a315c22222579c3a70da52bc62c58acb15df28642884ae5906e1f7a53ac8470fb51c1e383873110ba0ca453a8aa58d6a1adc29e853f10e221b454487d10e0a2a9253ac70714ea1aac300873110ba0ca4072885710a6007c00d80190c4a218416282270eda1c143e88a8910e2036c0918623009929d6398885d065229d444686eb11121ae429e8ae494eb1cc442e8329074e1ae44edc53d10e22a244ed8aca8e0f21d4398885d065214dc35b8707111a1bac53a8ae511111c1e43a873110ba0ca429b87070d7129d629b876f81b613842814707874e1804398885d0a6e039442b8853003e006c00c862510c20b14113876b0ede1c3c38388450f5629d41eb804d03360492576c5c30c062bae20e85e895d30ddc4444adb910a295600f801d059e29523b8c36906791d2e010801b0c1e2ada398c771110a007400d86a510761c2c3a58ada8e0701bc38187308ee303bc3b8468b8dae0f5c34585c095170dbc19e4a73898e170252bc7fd108e1f023b8c87514e61dc4297887115160e641d38a5695cf1e143e882f515731a5c27d4a8b8a5e2a2a552c7c315711dc6539887501ca1dc44388aa507322b9c52bc88d0ad2295c43c4ae781ca21d453983a7154b1dc4545c871003a006c0d381110e8e1c1c3d583d30aea0d8436288888ee3007400d87710e121d2456d47718d66180427085270826008400d87710f8e114c4368aa515152b8e1f4844094e721d40728a73111a1bac4448ae313fa2b962ba887095c7168c570c56b10f129ce1d38a7295bb19a43674a7390ea0394010801d003629cc297853310e221b40d381110e8e1d2438387090fe21f1c2b4887909d2131c2e084510afe104c2954a738042007400d8a73111a1bac44481a702221d1c3a487070e121eac3e383d707a60b141bb886110ca292c5518601156e21b2539c87501ca2b74539887095bf131c2bf85c094e7007400d81a702221d0c38788450ad221e42748a730a492b7643a80e5003a006c4fe857f0da62114387874315b7069c0884ad9881a140256bc3850d8d2b560a2835e95a7088c3bac70d0ee92b4641b876e959f018c20785d888cb11942ed4acd951221c2565c58b0da52b262d58ac78cf21b82562c4350bed2b0e51e87ec95832aec3a24abf8562020a4edc9db10892af655d87a89517007c00d86010c522a2a55dc8430f092ae6010801b0c022ade2638456954b14cc5524ab5822220ec559c7f70e9529064cf865714812ac655386a294eb29d4369887d0afe2abe21a8528955b1e3c555c8470f4d2a9635981ef140a2a92554c70710691d3e41f874e954f20d441b87aa954b21f431481f910c12a8e3148a4a95431b4c25386d0953f0d843624a9d85c20d62394c06f02661ca43a8c8410ea12a6e300801f00362a661628226952f12242b24a958d4a28fc3694a938a2212943674a918cba1b3a182c3050ba52a3e1c28358951b0c1c2ec4a8b84462182544c021003a2a0a543c1e90c4e174a542c839100617aa541c4cf09f52a063c4822314ff1c243b84a7d8b42121c2b34a7b8e1e21143674a798a5e1ae253bc52f0d6d283e010801d141d29d632b86d094e715fc3694a7189c2149a537c5330d6529b600f801d059e0bd418d8a6b93921e0a534c7050ffd299e3128a4a94cb16143694a638afe1492519ca330ee129862d2852a94bf28b43c74a5d83d2174a52dc64d0bf1296652982f08f1b1c343c64a578b461b9252ac2f514a71e143828a5190661a92527c70b0fad293642187d094970c9c35c4a4986ee041a523c40d0bb5291632b8a438d5229063688a3f906228f642388449477104c2fd4a398b4614aa51bc41b0bd128d63e38a33903a20e2518c6d1145f2114516c70f145720c43524767905e1d9a514c33b0f371c3c3cd4a2785a2289600f801d05e9282e1138a0b0ee1288e206847294431f243b94a1f8c2e1aca3e4c70b0f91287629c86b29437108c28884a70bd128663ef88371095285e21a85fa942b1cac3dec82f0f79284e2e186989423135c2c984230a21283e26884fa941b1384296852694171c2441c86a694131c3c41886a6940f1a9c4f7c9ef0f09281621a861d0bf5280e3aa877d90221df2500c2d106de0bc24ffc8470ff927f6270852f0a49041e167884510961c3c38387830f4e1e4c17983d3020e0c724fbc4b913ed27ee33d84b9010527e6102861f0bf527de15a808293eb095c1af49f38bd6087c3fe88470ed527c634d834b0ac127be421883293db03d407989bc93d70c6c2f589e98f2a200e40e880293cf02cc34e49e5877616b437449e3828a15824f0c0ef0639277e0fc831a93bb1c143c282f293b71c3c3e749d98bb2174431281ec93af07340e5471d8e521be602a86f90e39275632785ea93a71bcc00449d1891218fa4e7c00900aa1bcc41f871a939b0c6c4e5c8311393211c3c749c7870e1b1a4e2c4870b4e157a4e1c3af0da1270621a8522885710ac4dfc48307e926f60fe81ff1377002403786f710821ca24dcc72900dd26de05d80b8936b208c423883093670fac31d49b1840a17ea4d7c2f1135b07342ec49ab880e17624d4c40d0bb1269e34d84e509ce036c00b89a583b60c324d1c40d0ba1268606d8504933f180c350499d8c0624da4cdc60312cd) (ReplayFast.packedGroup 6 0x1bc43704c3f88262c7261ec2d105e130ee0d383d29873162c5d64c378dd61b8261ac1f90bdd30ce40a8c31858a1a42617c25d0c7d2cae42d889516552fce29c8bf28fa720dc3e94c2d891218ea615c66f0dc11d1e41b8746984330844264c29865a1ae23e2c8370f892f062968bc0984f193454d4c258b8619845c147998f661e62611c83710961b42610c8030bd1307e0f485d8983b0e9c47e4c1b80e2015c60cc0b7028d28d651a844e982f004c21d80ff0a553056274869c98270ddc1794c118c9a18f2607c85b112a2cac34e4c0d8d42302e41a883710962a6a604c0b106b1301e1cc83d6980b195c5cf4c03883a300628885e917ff200c3f04bfd95c21b4a5fdc2eb0d392fe64258af2977b2ef42924b778c9a2dda5fbc2050bf12fd630b85f897e7188c5114bf183861762511c095011e288a5f7c84d0d22206e40e881a97db18145754beb8c0a2fa620e84c7089d2f9e170869c97cb18644d14be385ca1a725f0c07500b600540e0848b0c7d2f7e41b88350d492f76270852297b707a430d85d697b3195c20e8bd795de1b3a5eac0ef16a20e9c5b7831c89e7004400a84f297a7186c2e84bd1862e17ba5e7c69506352f3618e89ed06351cae395806e9797107428b4bc9883a2c723efc7f1106e1f7c5a84bc79062211c3ed8bc589ae16045a847f58fee1fd25e1c2cd0d392f0627089c0977f122c31d4bbd81ca0c725ddc69b0912159c1aa89d09773024404783290a7a2e8a5dbc4cd0d392d065a0831c976b185c2e94bb389ca1a725d8c4e30d392ebe53a87ec975b195c3674bab8d2a17aa5d4c071112a044c05480fe908b21145d3c84710292e96342863a9747036c0934ba18c1e1a8a5cfcae10d9d2e763278b9b8b8617a25ccc2cf05e12e5e2978a1e972b0cbc06d8332972714dc4ed4b91874e1b5a5c7c6170d0928562128a1500dd2e3604a808f171710d430e853308e12e263118b878a661ae25c2c0c505e92e0e0fc85ea8e1f1c3c41182cf0d3129a60fc86990bd629a44124b81874e2bcc5bfc31b16fb212c3c9c8370f252dee4258b79906e20025bbc6510c7623c25bac6a510621c3c4228af296e70d8c19e4b7180b2216c0e181ec96df1f8c3fb87968237046c08b80b896db1f74421882496d700fc5b4c6010c2e23b40fc8b67858a08925b2c4cf0a2a28b651687da96c729d44184b618c0217425afc3f70bb12d762678b5096b70b3c179470b8e161f8a057c05710b602bc0714b5796ae0bca5acc385077929ae535831c96af29d43c14b558ca21b3a5a9c34b028d2d460778514969f0bdc5a6c3610d8d2d2e19386b4936b1a644da86a69693069c53947b190a20f4c386c70d0f612d1e2468564968b19842f44b438b161b3a5a0c0ef11992cfe16b831c967b10742f64b3b8c021a8259cc6610bd52cde18d821507a12cd626c86f4966703bc598c39b06392be60d38af8965f0fdc2834b2d89a613544e74b2b85c60b9400b478f8f1e211c3a14b298dd61b02593c3a706412c960d180c102152c8e00487650def210437b4b21834e0f6258fc1a50e3b1c740374b1d81de145a58dc27704e20f6258cc0ef063d2c5e52b844e962b0b3c18e447988f218da589c1a1074a0f5a588c3270479282650487fc950703145414b0f834e1702586c36307a5274e168836305e11c6e38d80548deb1bd44e94b0b883a144253ec0c505e51f362748a7c872720fc3e64391872601741c84b0989c61582583c70f108a270a582c0b301fd2c0e01f8110960325ec297896e95ff13a42af4afd886617da57dc85710a619ec33c808294e314c45384af987360f4a57bc4010bad2b9e0ee85d295c3212c505caa90d411f1e40e87c68e0b1c1c3828a5510c91f5e0f785fe8fa31f5c544476f880e1742384c1e30ba51c163b787070e62217450586a5106620e438287090fa21f1c54488710a761d2c4364acd83de0c6a552c3af1595282e398885d10ea14d443687070d4a20e438487c70e95269e52688328faf1f5c385c6a30e1620ea3b7caa50e0e1cc442e80e510ae214c00c86a5106220cc3878705108a1f443b78a8910e2036c0918a0b009a269c2814a0b954a1cc442e80e50e0e1a9441987050fa220c438788450ede2a2443880db0246011c505476f81ca008400e88750ede21c427d8a0f099a21e429285a30afe2bcc446476f8e621dbc42e4aa58e0e1cc442e83251417282c4304a9b874e1b42505c01f003618441628a0a93b70ca435b478586521ad2383c88513b61cc442e870710ca2b8443a8aa5003e00741958861059e0bd43c2878b0e0a1c2c3b687d715361acc29e8acc95c31cc442e85370d6e1cc442e85370e0e219400f801d0656218416782f50f0a1c143b68a9b0d65276e44289db15c129b638287851401276e38388650e62217400f801d14da14f429f887110da2a2457385750fae1c14444870b0fde1bac3c5888d05ee131c4ed858b07961702574c70f108a2b2a536ca6d0e0e219400f801d059e0bd43c187850e1e1c14422876d0f522bd44468ae90d7218944304a6d8e0e2194398885d003e007419586ad10c20b3c17a87830f0a1c3c38288450eda1ea4574888d074e29b436881ef03f219342fc887c95d3007c00d82c5043a0c5c3758ae907a12bd62c58af295c32214570887495cf008400f801d15cd2b86398885d0a6e1c1c43280e5003e)) (q (ReplayFast.packedGroup 6 0x2602666c6fb0ea5332e51e88a08e7f1cfc39544a1806612841fd8cc980121efa663c9350b0224ca662c9650b02258a661ca2f114132fe65f8cc18b0a162c4b84cbf92f616044c24c8185ae0c6a256c4ad096e11c2626c4c50e39305e0778518977f00fc1134b398ad62612582c2af0566072a464c2090bfd23164a688a1132d230612e863c917b12cc31d48b9807600dc29348b5895a1322458c4b7088d22b62e18b38915315ac4bf48a58322051a450c3af0da52276263803f08a922664a482d7112b0ebc19d48938b5e12ec2da807d032a1a142f88526911f12ec342888b80fa16da2d9c2e30d3916be2d9807f0b5d221e03d80770b6d220e0ca8102809b023c026487f81de242a43dc0150392122c320487785ca139c34e48738ad60a8a437c03b007217fa286c50d063d21ae31e85d91087070442148678c221a8a431c53910bf187435c485b87360f4242cc4e3080e215624483f490a714e4423c6230d71210e13f81ec90830b5c1cd81f9063620fe55683d0906f26cc2078bbe905f07e41128b51008520b62758b04802f21dc00b482b90e620fa414c88b106d209e443882e9047223c4164811910620aa3fdc86f10511fde43388268fd7217c41147e790fe20423f1c8630ff51e9643587f6854721ec3f5427d90b61f9a01ac8590fc5008e011803480572154015401980321e92041c2a304f90136011804c8093008c024404b8046012a021c087008501060438040808b021c0224043805a010a020c02d008101160168044801f003c041400d801a020a005c00b0105005e4588016907f22b400b4837918a005a417c8c1002d20b64648016905722f400b48299152005a413c8a1002d208e44c8016902322e400b47fb913a005a3fbc8a5002d1fae45a80168fcf225400b47e39126005a03cc079002d01de03b8016807700ec00b40398072005a01ac035002d00ae01580168f4b214c00b407b80f6005a01bc037002d01563d2805480131e9400447618f4a1d8238cc7a50e3101be3f5806e8dff1fac37f472190221c82380c8110e011bf640886fc8e2f204438b46fb905e1bea3aec82f0eb91cfe417873e8e7320bc39c4715905e1c523bcc8410ef11d6e420875a8e6f210439b4777907e1dda3b1c83f0ec51cbe41b872e814f20dc05347b3908631320dec84303791e8642187e68f3b210c3ce472d908e1cb2150c7b305411e063d987a08e9b1ecc3a647578fee1f8a34cc82d0d311cce41586988e5f209c34c472d90461a62392c8290d3117363fd85cc85431e0415041bd8eae06f2053c733014d01be397806e8e431cb403740558e4a015238fc71f00a91c06390805480131c0400446ff8dfe002237ec6fd00111bee37d800893db00bc4f649bd806226f2582c00f182d1bce00f86f295db193c5764a8f865632024fdc2e1151d10a601d89fa81ef00bc07b40cb803a032a0ebc01f03ad075600f81d4840300c4100442580661092213c03308510fee0198426804300841fd40438036010a020c01b0081011600d804481930074064427d812609f2571c03b15c5132e01b8b048993025426544478076111a21fc03b087d110e01d8442888b00ec222444180761102026c0350099037e04a84c8804b009406f40e1804a0382071c02501c50b2e04982ca835702440d54049806a01220d6c0910359012e01a804a93ef00ec4fb40ff806e03fa080c0370201083e01c820e841700e41054103806e040a208c02908210b2604982c8835302440d4420d80720832108c039042107b601381ec990b00946424c45892a311265ec6250d711bce2e285c700120754379883f0eb109f613e82c8872f01841cb4cbb890e157a65cc5a10abd284e42286d0904b210c4128a12996f121c31d4cb5890e32ce338863a9963121c25e4caf89d2148a40ec3e90bf5202e40e880a995b0ed43684a3b83de28ea655c2f10f0f20dc3c34ca98b2a2592404c8431011329e31d8ca5892a1742651c25506ad1c9e393806e994310746314b9b883a2e6a64fc27905e10ff622a845707ba0ff264ec29f053a0c6a1bec3b70b221b4a060c0c106fa0bca391c0550fd61c8a64dc4d70a2132662b58964992f174464ac3f7089d324e01e82b90479324616780ef063e2dbc28c4c8f92d2190c4b646f78dee0022646c36106ad322e05d82f299131a5c5a847b790821eda643c6290d693216055816301c5320e0e381c506ad3206023853f024931fe077890698fb28645a84c7b83fa171c2f54c798816176a2eac1dd0ba931de33086ce98eb09741ab4c73885a149a638c2e106ad31be20085d098130ba46044c6d885a148a635c5a30dd1318e63185e898d3189435a4ba78c8625a23fecba70ff92e1e3148b8698cf12141fa4c6589ae2592631c6930a2d20d641a883710961b3a630c40b0ba1317e03787270e213176155863c900320dc40085ea95570b5c1d7833c8783064c0cb89fc877f0f0403e83be8fb7069c5a883d315561f6a62dc609083a1a845b18518984717bc611880098b327bc178449d8b12170424e851098af017c030838e98ab0c34184816b01c1314e1b4894a98a30b5c627c39b06353136412869893d7170c4f54abf80722afa625c4e10a5e140a624c8c101052fee009801517f5311e2b0856307e61232393c83f0e4d31161f5848c9887260429c895696db1a645b685109883) (q (ReplayFast.packedGroup 6 0x36f63c58ab3021936ee61e8d29039e273a6dcc4db014214526dbc4070a0136d61688d2905e61c0404d8755026536ce2ba836a945334a41378a290f0536c640187249b5f1adc3118542952716745494dad894a14426d5c6490e3536a62ce8aef15b90dae1b586c11279369632b89369aef194449c40c381860442661c5350a4a2cfe0728b3e9607358c4dc46358b1636122e6c18106390dae31a8cc30d8224a44cc8da506d6244a1b6c4d309aa1bda1b5c0c505a217344ca836b05e61e2c5598783147a0ebc56586d312f215fc27485bb1606042c4af80e50a6614921b5c36b075e0db467e4cfb90961f4c27d83f70bad0db630b898b0cae07e467d86d086d7031416882f50f0628f44e4836b06da222447b88c3075e1b4c36885910b1e35da2e6c0c511ee230c16886a510662aec17a83af0b99369e0e2825e9b4b24a46d2899507420d8c6d389791a962b2a6d3c5370d66185c420898a94c71e44424831d0da603945314da591ee230c352883315760e842e689d29b470d8c6c44da1987a07342e98617108226326c7c53f1b1d367e267897a9b3b14d421a85269b37021c04582269b330a4c14e821e8ccf0a6438e45cd8d4a20c451e86d30b1e16443688833157635bc3ce8a4d03a6073c00f82d11ac62cb439189b90f66199c33582990b9a0f8419d82ef09f5365e1f087b29b2b2aa43cf4b37906220f44e4870d166d1cfe18e8c9d0e7e03da6c9c0bf09f536462998cd6940704cc501824a9b1f188c3594d8d8a7e335a6c5c4d30b921cba6c4c0c51876361e55e82f29aff094c31e489587421b4c428870d10921e74425878706c60e842a58c3d1b0622546bf4d85899e14526c1c36303420f4a44ac36b05a209ac44a4d8181de23fa6bfc84b0f0e35bc424879d05a20e841b1833d067630f4179809b036635f609987531af71d740ea4d79899e1cba6b7c2d106da031e06382f2998735bc3608cc3133135d6007800b0071330e6618929132a163c2c886a510662aec694883113921e741688d750d9a35e41b682f3029e0cf26bcc88911ee230c6bbcc9d0e3935d64ca8b070d49330e66189949ae71d443bc824b0682026c0994d71807e115a6b7c6350a961b044b689991ade15fc2c589791a9227f40728d710c2e35744c54d7185a2212c3c98cf09adf05344504d6d8cae262a0a6c8510e1a21243ce884b0f0e0b441d0836302991ca614c87289a9b032c39c872a9a1b12cc62246358c6a35346864d6b8b8e26ea6b4c6170ba11e063c088509a9b18d46a68d209acf0fdc4d64d6587d214aa6a6c6351a9a35526b1c5770df134a61688d289a9b1b046a689829ac30e846afc36319e9357632b89c2965b073c0e98b2c9ab71f1c3a44d5983821762618c4c71861355e26984d50de935564908d538ad224726a8c57f01ca27f26a7c4df0df535362c28ce09a97212c42887870f261c341d0836307a230f410a8c80884f0f742134d498a5e1aca6a3c8eb116e1c726a2c1a7021d350e55d8d418f5234fe162885a9a6719444e146358c6a34cc2c28d3d8d82260a583cb07106134ee33089c29a73172469bc4dd0f6534d60fb81f3137518d631a8d338d822662698c5310a0134ae0e689d29a3b19845cf46358c6a3472665cccb0d45347668e8d2b07421b4c425878719ff0d8c67f4d2f8f8e325a696c3f70ba134ae30083a106c61b4c425885115521c343508cf5124d34a61b58d0583a60bc231ac6350a5e1acc30b86c1130624a44cc898b0b0a3412693c2c516413496263895a99e7131c67946358c6a1b04691c96d0ad2260a690c96f1a3f15a44c24d1d998624ea68dc9630ad225c268cc5fb03de345e1d78c809a2b13ec17a8d1387ee07342eb4d118416343e0df85d29a1b24c4685c5691269342650c86ce9a0715a44b34635997e18d4360898312f2266426b8d031142212c5728b510d6614f44894d078e1a2142682c8a1075e07e467d4d038c2e188c4c58d0197b2257a67fcc3d19fb07342e94cfb96fa320267cc1f9190133de2e18c0299eb0b141e84cf38c2e188c4ac414d85e60cf461d83d3029a026c0b8813301961ce43a94cf1875e0c72677c5c30cc21ecc42486ce99cb1cd40654ce3897210fa574c40d0c461742462c6170bed18d631a893f12762ba44994635997e0b444628997111a231c495897b130a135c3528833107220c441d8abb0f421ecc40d8a750fea144428a83e706c6274c17981cd039e026437f85d30c6a173420e85d9081a258231ac5c3131a0f9c26b88fb118e2234300861912c21064263856d0b8205cc31a86910c8a0af438e46358b9618d432a8ce4918b32fc4628cc312ed231665f88c51986249a462ccbf19c622844258aa9199e212c55486a510a21c34462879d15760b4427a8885117e0e841b18c3b05e60cf419d8c3d07a204ac09781b303a60aec06587350eee1bd42e4824a99db18642e84ceb8c8a1c6a674c4e5080e0fd2673c6450df133962aa872b025e1bea671c2d1118a1ecc26b8cc31301332e6658830918b0cd441988490d4a2312670c2d11142212c42887870f261c341d08363166e30f266fc3b307621c72574c6a507422ba44184cdd90960b5c3974cdb825e273a66cc4c708a9335e30e86b299ab023404485c091d323a4007800b001a0a8a515c72d14552106162884099a7008400487b899a30b443d94ccf8d4a) (ReplayFast.packedGroup 6 0x2cde0a68b3712560b141b18e3712560d8c6d04e3b883a113a71cc7150e3d38de55d87a910b538d638687f89c6722542274e319366104259bc14d1256265c16883630d4a20cc55d89d307362cda717c4151c1d38b62068e289c5703cc37d4e2989c214b42804e27813203da712c5310a05388e14882249c43138c2814633837618ca70fc78705e538762e981cd1401211e29f88469c3715d448e4e198ba6176431184109c2f13842718cbe984319a420d8c2115b9385620685049c1f13642884e0995ca146a6f9c08d1899298e28c889594ea1f02394c6170d7105366f982d1029e233c44d83a106c6053448e88950afe16142c7858b1242247c2748d5b11fe14dc29280e514c60c7455d879d0f3235bc39488510da1225644a8569124105366f9814f066a05342bf85850b16248448f84e30a5e27f42b08503031a02c46f280d9028d053627a814f0742226c43086d31096212442887870e1a37c40a6892105a20d8c1d0879d067a04bc095833b170230f41798295036e09ac704414d89ea152c0a64d738a6e1ae26a5c4cf0a2105f630e8ac4829f0b446a583a106c60b141e887ab0f521e9c3c3879d147a0bcc61e8d29067a1b4c3688aa1029e073c0be85850cbe194445988e71ae626e26a5cd4b1c1d217e29f885e9c2707bc6404e1187ce0fea707c54b05a22bcc2c883a106c60b1436883d10cbe19443d587a90f0e1e7469482f3187a0cf419d809b029e073c5014e0d839a2ed24e0c5331381382e2c28af29c13032c39a87770dea34e41254e07914a1592702c53915b1380e6258de51611379e6f3855e9c031ce40654dff8bb237f6421863e9bf7210c2e94df982e60c726fbc777049537d6391880d901a192a6f9c6ef000137c61d08def86c630ea6f6c4c71bd705642e0442788aa109c6b84de9807e114a6f3c1910ac937960b180ab0049375e6eb86a49bc7058c2834de18f3a1ea26efc03f08aa109c22b4cd9806600b466c88a69bbb182c0fc86a3139632026edc61915891ca616882f3067a0cec05f817d0e51375e41d87f519a90a76326829c9b472f7c3cf429986860cf413682991605356e1688da291430a7419d4219843217ba1b5c04108a90a7611f863c80030dac000829d0ad624d214ec00106d624fc2a5829d109621243c9879d05ae0ebc450837186e209bc19d48a1875e15e446988650e361d3c16b831d1b961dc214ec00106d624fc2ba8931053a138c450857f0b1616ec2dc89330a5e27f46a48c4b17ba1adc28080e50c0202ec209811307ee116c480892f0216356c2274cf181ca2ef616b8cf0867f0e84670429d80020dac2ba8931053a212c554893b122e375c350429d800224ec1b5893f0aea24c45de88a1122e1a9441c8a7f10661e742a588d3113e21942bf85910b1e162c4998579075e1b4414e89b90ea21be41b8826f06760cfc16f8132853b19ac14e89370c2a2f04497429d852619ac14e8937044a2f0401f892e9bb314ec56c4bbd920224ec2ba893109c622842bf858b126614c416b83af0d4a20c44e48bbc9baf180430a89a3125d273630581f9139a1a8a670c3691875235646a800b001e00343fb400186d6000459c800106d633846e4c56b12413386000836b075e15ac47388b310f215e46e48ce09bab13842824dd38c02174a6dac56b1b6715d44b240019b6600044b784e3125623ec446854b05a20dac1b7839b0af236d43c189c90f360cf419d826f1ba31c043aa831d1b9705e405081329b6b25bc6e8899706de0b4417980bb0af223ec463888d1896140c283897b0a7a14e41fb891512c202f401f8dbb09b210546e58d290e461dfc61e81cf05a20cf419d8db500d605f43198b6c9ba3294c1b782d105e602ec694896f0af223ec4468bdf0a0e1c7c3cf840d0e720cf435289611b6a026c41d817902e2032c559803f021d373e0c185891371372e3cf87c515ca11442dc85108ccf294c17940019b660dac1d78001123a138c3334dc7801a1f8a333c861119e0b441b785790cce1b4c42588490f0e1e7461e833b04d606cc6bd871e8ccf162c48f858f0b2215fc2bc889b10c2233c168836f0b72199c35289270a5e312c6a4850117ba02ec30083f70826116c179891b15b71e24535c7c7089d199e168883310622aec3ce8a3d187a0cec36882790ccd28a600688268003372c271854b0af22b6c2bc82d106de28a400086d31096212442787870f3a1fd45128c3d067a0cec0e78cd50e46371a000c69f05a20dbc2c58a6b0002238c2978c4b14c602ec4ee4a6b8e0e29ac51240018b220dbc514857905a237243808001005e1d5418e81330f2236fe3ce833c95b7152c168836f145236fc56d8dd09b8f36d43bf8dce95b72b6c6e34dd18da6212c42487870f3a289461e833d06761c6c0e78db50eee373e03586430495371e6e38dc91b9b1a9445f4dcb8af2237c438854b05a20dbc6e586d3109621243c387930f3a0c7419e81791b69372e45588df10e2152c6e4c58f0b220b441b78a290df226e432f86d1109621243c3879d1b6a0cf2514c2d11451371e168836f106620c455d879d147a15e419e86d30b2236d26e2c09909b61452260c4c10b81370e05d8c4a9b8314bc29e89088c6718cc1254731803a006c398810c9b7f0b441b788f311be138c043808d0d4a20cc41c8abb0f8e0bcc05d850707ee103446d861508ad)))) (q (q (ReplayFast.packedGroup 6 0x3a046f6841504ce3c0a740c0270d361b1c4138a530a0e103c13e8e811e793cfe24a848a9e7b09f479882ea9d7b0a0475e4f37850a0b22795c027007200ec30086031e55294e5298f3c9c0f009c03b86c71e6e1b0434d827d1e761bac36c882710de1f9c30186a110662aec79e85071e7e0bac741838d092a381a79fc0270d360e1c1a583890aca12540314f3d86c20b3405d830105e61fda79dc0270d3601dc03d86ef0b6e3ce629788b89e6f1a6c2b089f11e6b05940a34f338b861cba798c0270d361b1c7418301081e141a797c0270d3600dc01d852b14e228342bf87eb16921fea796c27f04bd3c9e0138f269e5717ec3f34c59859e31643514f298cde17fa793c64d0cae21bc3f34f258a2e128c28a4d9983ee36642f54f2381de042a4d3c9a709f53ade3398eb69e43107478fc4d70b02144278ec4410a553c6e07685971b093c5626b8f149e3319843684f1785720f4278ac5950a293c4e0d3810a9e2316543694f0f89ae160428a4f0d899e145a785c55f1e1312ec31d47fd8cea169c374417782ea05dc369429b8ffa1a42147c29b051d06e60dc81b105e10a3e14783d09e0f2dbc28b4f0585b613543d94f038132273a346c68d07b13c061c2830e9dff19342fe4efd90962bd277dc4c70d213ba60728ee89a0b0dcc6824ef987720d5a591c41f16460802138c37305e209c41e84ef786ea05741794ef586ea06945ef46c38dd61b0a6eac5311ba938e671c80409de70ad41e24ef184b60ee41af4eef86ee0e9c167884b10a21e1c3c9870d05e20c6c10a8eed86ee0f42775c2cf074a03d418e40c786ea031a774c19b023d2c361cd8b0c9dcf0abc3714ee58ca21b42771c61f0d713b862c484c09dbf1adc359862506593b76086878f063d3b6e20e8c909db327243f64ed7841617fa1dbc3b7063a06043694b6396c6145a76ac4e30a0d1e8e38087a29da716543cb875716a13b463cc831e9d9f03d428a4ecd8b8a27b2765c72d10612a160fc8a8510cd29a632785c314d13b261cc857f0dd13b1e1cf8d8282af0f5c0ab83d09d8b0afc64e86909d87057c760c15907a53afe5a683d09d7b0d2412f4ebb817e0bca75cc3b5193a1b4275bc25b0c793ad61d3831a9d67065c0c8835a97bf0f4c5ef87aa9d631f243d74eaf8f8a115a756c127024603ec0d44eab86561ada754c1f9043d3a9e20e8b9c96af133c0628b5716a13a962ca8af29d47049c091818703513a8630b86b49d3f19bc3714e9d81020ef274dc5f90bfe3a6630e843e9d2f1a6c0d481851d22158274ac4b30ac93a4e0c783bc9d23062c0d44e2b83f21714715831e9d1f036c1854e8d8a2e2ffc2f64e8b94ae1152744c1f901de1074306803f163a1f843f28a7f0e9a1e64112810f079a0c8244ac41d007e2c7444a84549d0f0fc425584469d0b108421189ba9d070e2c1c680629d030e240314e7f87d2111a73ec589182d39ee3d987909cf303bc48a4e77863a27764ee87909ceb0e6c4a84c13859e304a739c35905020d7a738c3691081092614a81b7049139be16286110d2139b618e8e63074a1c9a735c69505e139a601986f91cc9399e0c680fe9ccb128c0c189b89cc70c7414d831e9cc3136420a85169cbf189c023846e93ab170c4ea4e5d801a003c01b4e5b89b21bda72cc527096e2b8a72bc4b915c53956046808708ae236a729c5990d9d394605480249c9f392419d4e4d818a199a725c9ef05e539260d9826b0495391e0da81d49c8b02fc37d4dbd803a006c3838a251b7a2172721c10f1c831d343f24e3f8c86263a66fc57319bd38de15f83d09b430fbc258843e9b2b2de4572873e99970cec6ca86a287630234045869080530ec432f86d0804f009c01485d8966f00cc017851680871c440214a05818a13ea39fc41d084f17a434985108533192421340018002368414c44278af21c6a14ccb37127e245c14c83a1058a1cfc2bf85850b22163c2c58935126613a4502892f0c26131c2138cc397de1b42213c4c7122e184c49984e9058a234c44f893f0c9a197c32886570e0624e43df863b0d3a122421389010a6e149405987f7189b072431e4427857600fc3d587c5084d28162998523082610d449b86070cae1b444258b7918691cfe1d086d3109a206c48b82c50e7e184c26386910c9a194432b8939126e18f44218bb48e7f0e8436988510e1a245c16283d703420f441b283670576213440d884b15ca2b44469889f10ca24bc71f873f126231343008607126e0b5c5c081ef0bf628142098d4b12651cfe49782c511a6227c432873f189b1a4462686f90e26010c0fa82248e7f181c5f289368577069c1eb4299966e24f449f88d3113e219448b893b1c6e24c466186150d4220cc418883d0f3a272451e870d0742332c55086d11596164415d82d7063a1cfc050829885770e840d38e3d07ae0d9415d4cc3966e24bc49d893f0d4a20c44e48a3d1c8224041d786d3159615fc2c28933126a13a46614e41966e24ec49e8e3712621a9441e870d106228f449f88d3113e219448b83a1034e38f43698aa107ae0d942c882bb85762c0a0f9c5c703e617aa71fc64d0ca2195c49c89370c3237ee6fd863c9c6f2cdc49d893f122e38dc49786150d4a20cc3ce893f199615fc2c28e17126a1584363812906c22aaa71bc93b145e38da71ec3a1187538de2068e29154a24ca6d0c6bd0dd9) (q (ReplayFast.packedGroup 6 0x49c2ec81e306063f7a057c6011f0e23d431286171a9e02bc5bc879315a21f4c6a788e10c2e23b431288d10c0207e415e88cd007e26b411142bd8c4a234430b88ed03f21804048808f065214dc09381250176039418f86950d2e17b427d844b16d102be3c988ed11a21124048808f00e601c402b807511aa0b3c0fc82bd063e23340728537023e02bc0718527002611027c3c60114161804039807100ea3e1c36385d906c207347f28fc103c63eca7f2c1cd06c201cc03880750d3a0bfc7d9cc5911a93e1e26387f111f2190c4788f870b8215d47d981a711c234c44664f8780e601c403a857f0ad63e1a7f1c36118b13e1e47484e90abe15842448f870d393dfe4258fe10fe2224404288570af2170436786f902ee3dfa7f0c58f15213f7e7e0869c9fbb0da469f4fdb83ba071c11b4fd98c4a3f427ebc0db1fab0c941864f5b80e601c403a857f0b0a3d6a7e9c2e91f092c460f48b109fa314f47e7c32b0d713f361d38f3a84ef09dc139821e9da3071c1054a5b83de296a409c0bb156604423d1ced1100d0af60fc82cf098e00fc56887930f8a0894111831f1ae2115415e81cf07ba106c409437f8f460dfa7e5cc5f00813f267d9869c9f8f13a451c4fb380e601c403a85750ad63ecc4704fc5873633827e1c4231cf93f0627684eb04f93efe167831e9f7b3dcc47048139122021442b80eb01ce26ea336c8130cd93eee16789e09f73004c0124fb580e601c403a857f0b0a23a47da85609f6f09d413d83d88983163c2604fb589123eb27d9c4e311d13ec65a68c589f5f13c4277827c9f5b01c402b8fad002209740a34fad80e6016413e814504bd3eae1f784409f5313b434e468b874e1f94572870d0fe2212c3454efd95ca3bf27d3c7ed0b813e962b986f89f471a1431e4fa18da605fc28a4f9f9dde2bca7cec091011e015c09381250152038a7cdc61b0bf53a0615f8e809f33039408f4f97937a17b27c7cf8f11a93e561d08c7d0da53e4e1e281c506bd3e46277869c9f1f03141bb82cf13ba3e0a7c6c05b0c9a19444788b770c7a12244218e18995b197c6564dad894e36b2549ca75147a2a4a4f1c4f113c53e2e0f1830e9f13184c54cc03f15313de63678b550c9a23c431e84891ef1306e2b0869d05c2306a7c3c0b718363e16173827c9f070e9c4f04f818912157a7bfc65f13713df616283d887e70fcc24584f104f93dee06288cc9ef3097413e4f77834e1a3634685c09eeb0b5c5984ab99c9a031455c4f738ad223a27b8c27507a13dbe3448ebe9edb15fc5a44f6b93da3612504ca0915d93da60a2835c9ecf133c6014f658d5e08ea7b1c1450ac93d8616284c70d2220647afcb79170538c605d811093cf181460140b5816a279a5d6c377169a23e2511c4e704f920d65d688ed1c62186c4688601106a288c46e8891010a215c07a80f30d5220c451e89c914ea07c42c58e2f1eba26ec1da865f0dad07c616c81f11d693d7651e8a9085430ed432f82bd03ea0a8277fc34d0d8d38c65118bad11da1a944188a3d0b161b3c326858b0a1601d45aa88f11c621744203843f0bed38c602d8e310ba120d67ae8bad11da162c7af85150a32104c3528831106a272477f81ef0a193d7e51188dd0eae20ec5d04f5d80ea016c7ae8f5f11c214042c584cd09c6139428a848b15ca212c5bb86ce9ebf1804350883114ea18d27aecf5d0c02162c38585149ebb162c5d688ed0c021a8441d8ab3106228f426788e1080e133430d8a2311ba20d45aa864d11e218f428188d101763d74466803f02193d7636580db019e000413e825d11b13d5e09281270152040a511cbad11da02540478619144611c44708413145a133c2c58510975b162c7ab8831147a2eb27abc50b0d42177404a808f00ea18043048f5711b93d6e58488e89eb3036c2814f5788e239fc2394c71870a31c2286c6970a193d564a88c251295216e1cd82d710b6378419d4f5385c20c247a8c3810706018a409c70310253d3e30f8a4a884f27fc53a84269e9b0c9c19480489a9f1384297850089bb13746a74f4b840e17e27a4c19501fd3d1e2dd8bde9e8b1b445508177052626e27a1cc4f129d3d0678282d90df51f5e1d789c3063619343eb4e9589c63a545844f3d919a0034007800b0fd53cee167831a9d0f11cc743846e9e7305ac0124f318c9e24e2797cd5f12893cae67c831b063a07e4077890c9d07245c49b8841125933e64b98cf912893a06161871c9c1f0f747074e5d8d8e0d841ec4027804e3a0a703c0271cb935d60138d74959f009c5674079804e01e2443c027110d01de0138076806f009c01b407b804e01ea01cc027007122e601388b88077009c01d486f804e21ba62ac02718a9276601389d880c7009c0314cf78d361592529c64f19ed1b562ca86ce882b14ec0124301804e1a6c79c42a3804e1a6c01b803b0d821b1c70382a3082a1bac4118f3b1e4e0e9c29585850daa005c425884f09ae2b943fa83010ff6294c2884301804e208c34d8077006e09f429c85030a0205ac180840900c606a43fb8025070e2a3c0a687a494a7009c01c80370076008c20e84c70fce17042fd819b034e1aac35681250fd5105616688270d8e3cac350883315760d8413e869b14a6141c7038f310fee0bc441d87f51e5e005c15184d710621cb40da82f3081a1fec53a802b006a006478785810a22) (ReplayFast.packedGroup 6 0x1b941cd857f0fb50fce07781a70b161a2c31a42f980ae23743118095011e14cc23984011656174c0f18fde8433015c46e840d11ea17442ec86010c4e2eb435488d1119a20f416281a70e1a3972057c01103c63152049c3771731016e1f684e1082101665a682f080af02bc17c84070126112402c805700b61b1c36086ef07e6185c2e982190d3a303c0e1838f05d209f210cc4e104310fce17c809311fa131c05783f711da181432b83f309c213f447243f3812623f447686570c0a01d422480af15c6016c17c86c10dde1b1c20384c707ee13f4472852f07e6312a27ec58b083a113c21387c087e7016402b85270d3a303c0548f85071d0ea6173869c80b723e432188f101261bb405782f9080e23f4039807500b628e4245883716ee1a141d483f311ea13f450f4a3991f2190c478864901261bb405782f9080e23f4263844909c60fcc32686570c7a23b47d68f5b147223d45d08aa91efd28e603a8617118a352421f43f3812623f417c88f90c8623c437684c7075223d41f9807300e201d4367884f0fea17040d388cd17723f6446a8eef11a10fce47e858b07e62e5c47243a98c92024c47e84c7015e0fdc04288570c1e2e84521883915520ea43e38f7f0af2288e734844e85f302bc02d844908220fac1f6801311c201cc03880750ad223a417c88f10c8623e4363869d00e2015c5a98cf685f301c40398075015e238402d844908220fac2b488e907da005402c863f04be1a741aa8cf68127288c47a8b2911f2024c2ba88e08127288c47a8b29012623c4057805900ae01d402d840705f2138c273848b04fa30bc1ca8be085f302bc2038a2311ea2ca447c809311e20be4476860500ea112457184c707ee01cc038869d181e0b3446a837714722c7c71d88e4963f1a7403a805b0a5e312c2938bdd015a2ea42d1827d0d6e1b6443d4a398f861f2c55d877505e20bcc0e680bb0ba6140c312853d11a22dac4664a23812623c417c88ed098e02bc1fb860f163e02bc5a084071446016402b8a8109c2303c51c82e7071d2d0604988f1144602bc224807300b6104400a83ed07d618fc75e869c9447024c47882f911da183c34f84c7015e0fdc2248891010a01cc038807500b6288c00a81af08222d041668b2b05ce070c46a88d90ba61a941cd83630c5620e4418883d18b2084c40d87c713921c3413c81d51d8a113c6c1875b083626e25a0c09311e20be4476860f098e02bc1fb8b4097c301cc038807509c623a4363856b11f1288e057844900b62f841f68a2308212f8651c88e10d8e2dc62ba88f89473024c47882f911da183c26380af07ee101c51c8b4195022c7e472841d146a1a9251cc27d012e024c47882f911da183c03a8449015e2b8c26383f711220214039807100b2215c02d82cd16560ba405988d511b2097c352839b0c7e18f441c8831107a122c326881b0f8e200c4e4870d14723b142278c7b1b063a1447242f9815e1124039805900ea016c33789b30c7618f4208848b09c62d0434e40938c8623e4363864311f22ca447a860f0c8a131c039807100ea0d8404988ed05f2234430d85d314ba07347d942f99122021442b82c50d5220e441e881b0e1a39bc1ec86550ca6068458f40938c1e131c05783f700b2015c32785c315da2394350883910361f1c4018e6f08ae17ac0f78093080e2a045958b70812723443508833157629341b080af07ee1124049808f010a01cc038885700ea016c470841107da1a747f282cd04660be446a8ab9018e38e2576c60f15da107458b4b719fa60e3a5a0c1c904fa0ba412f4a8189c21a72358c1cd18b10fce039807511fa1a1431e8fb50c75086603a84e709ca10fc13e81bf0bf502be2e88601015e23941f988f50c4a185c46888ed083a1ac42ec81e31502086428884cd099e238428383030d39086620e84c700e601c402c80750fc229d43e3880308aa086401f825f119a0b8434e8bb91f5e3ef2540c07300e201d42bf858111d23ebc60d46b187e623d405788e50bb2180431288d10c2e23b420e88430d6227fc75388f10c7a193461a46b18c2e23b420e86010c4a234403a807300e22dc45db805903da004442184c70122023c02b87c108aa00fc4668219100a1d5c28885170b020394474869d09c6038c08e86b1023d086620e84c70f82115440a8ea711e218f432682190d2120d6263858b0cae109c61943f3815e2394300844900e601c402c80750d3e2a0430d85d9168223c41f988fd0b1620d42a08547175a23540f686a5029a004441888d9147a30bc7bc8be0975b078c06d850709ce139413e43f380e6016403a805b0cde18f431d88430382097c17083f30d392d0646884c70892016403a8b4103da1a9400a81bf107210fc40d85ff0c9a39ba5a0c8e50122023c039807100ea078c32286a1107220c441d881b13921fd45d6858111d23ebc34e82cd05c20b9418182fb11b2040c08e839b16812eb62638891010a215c6f685c10e36068473786550ca61c9a5b4c58b16a92a062ec86010d3e112431581e9039a01d4039807111aa2eb462c42bd8d2a3ad2057c60100b2131c7c388f50c4a185c46888ed015e1eac40c82bd058a1a44326864f13b2176447881c10c79112e01f8a8117090af647688d11a9e238426382bd119a22440428857058a069c3488b131f6e196432d8b02857b024404783290a6e))) (q (ReplayFast.packedGroup 6 0x3e963868e53858a0aea671c5f919c617ea66fc1e30bb1291e4188a3d148e337c32e8e5299bf192466f4a47906228f401486490da62a842cd8fa513710426270810912f23f4c4a288e310ea291c5dcc39b1771291e27084e709ca005c308891f03ba291a12cc2590019281e50389d2821313847e9894509ce139400b810903c624cc0ee891f039a1b1c1b08c3d157620cc4334ecb8b863b2a084c1090d8d3e1e0e2826301022c14665c5ff0bf2186421f4acf8cf61b8a319c5c31f0d04262708fd3128a3fac4998acf148e01740a5836105a2138c4b884e709ca005c0d788e3115e21d434d84f50bb2174c1fb840d12aa3fbc0e5823f199625ec26386a9106620e441d8abb0f3a1f1c3fa82f306760d0422b844f073a04bc2098109082e25cc79485ff0cf6098a084c6f50dee1cd431980cb02121702665c3a119952b3e2708feb12663f4c4a284e709ca005c34d8acf0ba60a040e58fef83de1804354883113920e6c79d4fed8d4620c44e48f3a9fd71b1c1c5838d159d3f4e27184e11fa63fa67ef89789fcf190c4ba4fe5859e20927efc56b12e13f4e27086a510662aec27384e5002e3f040e681e312661b1c1b08b989f9318640424fc18bb23ef62078fb58d8e3ece1c48faf870e018a523c4e10c02183c5234b9586122e541874a47948e25527d6c6790dd212dc2ff4fab883a16544ab4f7184f63dc27a6c25106ad015e02b8f4c9ea7015c7a9402780ae009a567c057159d003602b800c8017015c005400f80ae003a214c0570851012602b80488097015c02549f780ae27da031c05700c528ae2678a2a9f3b015c02c800b001e003401d85fc9f1b036c0b48e8f0d36140a7c3c2d11d973b2c4cf4a2980ae003c5144c4980ae169c2d48c489f0b27fc4e48d831eff1a5418f4f7b874e0c725dccbb90d453de627680fe9eb728bc7884f5180ae3d427a0c6a507362ee2798c5230a5614d407f4f2d80ae0e241c3834700c612042b14dc780ae003c6e34f13896a2bfa762cebd0a4a138427680e09d7b02a407f4e858bf617dc733c2b3041538ce719851697ab162c5ea4e658c7e18ec157825e9c77015c006800b001e1e92703c39b179937de39b873c9b630ab412f4c399006213461c4da78b162f626c1c1f90c1a17b25ffc41d10ae2ffc28c4d7589620fbc2454a178c42285a6a3c1dd160934d617482e70fed33de33d86e896b306345ac4c558b2226e261ac197183530ce30c85f8983b10c42914c1b831e1582607c56912612fce3b1875886f30de47b84be18c8624e25dcc83d0e1a20c44e488330f3a0da416b864919020cf419d81530c861c6c14781b71bed2eb607e807686470ebc16b8322975300044964b978a661a2a5c6c20504712dde244843e96e30b5c4964b6b925a0da47414b598162051a504c0570dca28243704b5792023f144964b5380ae002c70344a99e6224da249c4a90926037a5a2c19b151d2d066d88b9c965b03147894b2b835206ac0b3804702452c7e2678b6d0d32108c210879917992bf6156863c957f16ac33a86e0950b0ad43404a69859e03bc06281a713c21e3c08549dd93ba2782521c057001a003c005882894730a9c11d4a09832627da47ec047047923e6159805980ae01623ebc2d70fad23d63038a6891cb084c472414d85da0532478c2cf16ad19fe02b816300c519f633e80810cfd23b634a8f4091cb1b2c00048e18c162a1246ec0331d090536365814c91b300c469a48d18c122822250c87d1a8d0f8e1f184a0919b12ec45e48918b862d1242bc6051d4d18ce0198e6484df09bc31946c58556369a345c4b11f5511ce0e48ebc84fb070479642198162399a04ac643130d023e02b800d0016003c3f3408595fa01d602b800b001e0034437407380ae2afa02cc00d1ae9015e02b88dd00b2180431186270c3223d446888ed058a267c41c8a7f03f2087c0e685d907ee1034231808480e307b42ec40598d1623e403a807300e2086446a82cf011e23d435288331576174c03a807300e2086446a81cd00b1021603a807300e2086446a88f511c21a9441988d1065e02147ce8f7a811f33f404740918e9a1f62047c68b11f201d403980710432235402b88dd17e623841678095011e02443d5856911d21b1446680c5034e2e14586878b11b22acc08580ef11ca14cc60a847305d20b9c200827c8d8b0244425805711ba2fcc10c853f1f3a0cac468885711da2e3450f88e50dd623f41d3858b1f1a1b5a048c07500e601c410c88d500ae23745f988e1059e024404787870f262e6417a8b8506c202ec466853f023e1b1407286eb183a0c7242bc2c500ea01cc038821911aa0b3c30381f9043e2ca43b588fd13923ad241bc6110b862a123edc40d0a0d021655d8a4d00ea01cc038821911aa2244042885709f61a5c2bb8b2d05e90be61cc86d084330be43ed88f9106e086447048378fb623e441b85d10fb623e441b805711ba01cc038807508022cac2b488e90d3a1c247d7483785f223d402b88dd0c02189c35488d1107a1c343638361070a34fc46c47db85f223d402b88dd0d4a20f4386868b0c4e23447ee88d905c23f22345c05711ba17442ba840d11c10be602b88dd17e6238417c88e50fb6211c34588cc8fb7239419488cd00ae23745f988e10d172dc402b88dd17e62384267807300e20fcc47e86eb0d8a0d841c28b5911b2) (q (ReplayFast.packedGroup 6 0x29d43b890f1a11225145a88902a1df13bc27890ed905243ae2ba882aa15f01fc62290ae9b7f36fc4194b7385a22dca874cae11409439e5f0814d205543960008950a1c7190c4c94a27944e21a274ec1891d3a13bc27890a300ee0ef274ec5610abe063c74e8c44a1c31a742b0855f016e437e62283eb00f543768118526a1b742ac28150d981aa01e286bc45b21ab0fa421f4ed78c3e3b5a869c3510d3943460fc89d4a19f1e4c58a50cd8b4e157c865c4ef09e201ea861cf350d8d42ee5ac90b982ca1b1a855c0ab215542b616b84cf11e9428e27784f100f13f9602f8061072906267f281892182003485185cf2171428e7f281892182003415682b500e6138c00a83990b9e103431e81cb2176311416682e3171a157c856812902ca15fc36390c31192428c312853d0a5e431c864c95f1322262c4bc90c51225431e5b590c70c86252c4928c531081431e4a490951bc22a2a851c073001a0ab40e582b505c60b3431e860121460efa862c0ef17fd430e28f843ea1470ad400a83990b4610fc464905fa146417a860c197217f063c58450bd8dda1ada85dc4e30022140c8558b8c83133f9400a81890b9e42c485c800d0286065c2b18c4509020974208863d0c321a1285cc2e7056242de12b81caa1630ee41dd800ca1273c645bd8c2483133f94858845b08ce118c1fb86010b9e1864313840b0c46424c62290b3001a065c859800d031e064c294856103120efa502c6d30da2195c83d41898d361334859800d0312064c1cc820f0396094c31c80630dc21bc4363802706c205ac741811f20b2293455d90b712d6281448850b7859e1aa4179883d0e1a425485b80c5139a247285bc9cd11fd42d64a689431c9a240a859c2b515f9424e1cc90ad216615fc0cb9015001a01cc31d82ad03961a6c16682e30aca04a40b281610d8e424c85a86d310962aa4354892711ca253285ac92b131a27344cb5093832e0e642d1832f1eae423c5b5909320b242243ce8a8aa167158c09b800d00e60ab40e5869b0abd42c600a84110b9e017c24a90ada15a42be0cb818f0ac542b6008800d00e6051c15685650d36072a855c163028d42a649b8933127e30e48504b3d92f6263459e8960a14f118c28150a585a22a2a576c4c715d9428e85186a11c7d428e41988390f3a200c8508a8b128225144a488571295428649b89331272215c4974fe59fca427e040807f077942764c7909b8c8626524d3c9a70d414266091812502ce038a84bc5c30bd542564a489371bde2432849ce3f0d4220cc3d98575212325a42e18966a11f26544c88929131642363278836a117190c2678974a11325142678942a10f118c22d8522a10b169c2b15083a0da2662840c98b20ff15d44b35075a0ea257a83ec9990b1625e283dc58b12e53f967f29070a0f310744ba5077931a25cc4918987121a3f4c5b45075933225e44c8898b1872215a839c643121d41c6040807f078941be10781ca947f1a8451f8b68a0db15d44b7506b985e19f425e50698396189c10750678b1625da832c6ef0d81418e184830f064a03827f2c2e7010200542d390631fca188c2e786170c4a1a7410784e3039610441a984950ac5418e830847b1f6941862b1905b868e1b1a7f2c2e71762173c2d382e7010201fc3788ac71fca189c10781cb06a6416c2b14fe58b9e0b9c00a801107321804208862b00be1254617855f0ac613342748353068e040c0e581ef045608b418480e31fc9417e4ca8fed92f2257c4c588d113213f962a0812320ba41647f689891fca263a82ecbe11279416e25a86e0a0b31e4441986a112223eec4bb50578712018a82ac07b00f2098440882810d8e414e3218a42a0a326f418d504f890218ea826c18d0162040a825c127197a01327c0c4ef1f01405e00690169683170c5a04f0185c23c025c6c4e31d2a31142b246678a0e02ec33341db83b62e32824c2530c7d411e33786e8a08b1a7417182e50075410e1028f9aa08317dc2ff861b041540fe27680fd0a5540f630d8ae6a0770fdc5ed503983d2186c2e95037821240d62988f58a067148c292843d01f62d4a71cc1a5034e38e2818c0db1ba9336e30d85f8825704ac66d502f8b5a16ac02c502d913a244a815c643129540a632284a0983b14b460e50279ab62432812c64312f1408e21d803aa0430ddc1e9501f91f217ea80ec6431331406e3fa85c0a03310ec2ff50178016003c41150158976065c15a800c8187068c06149d7847e275a364c0270d911d763ae871ea027122473250118c862042807c43b087a002c01d500d801e002c0068016a0170d9c6f950098c22248a558c6f10dc90b263088ab11ca50a0e11d823905060b22803cfe712f1401633c867b16a5400e0268124a00307ac2ec4fff809a15040914bf38b5614aa135c1b1052a09ac5f94ffd85ca0b8c4114ffb81de2cb25b1c4cf16c61a82781cf030ac13fe62718b091e07157c09e848100c508561bb828f07a20bc4138821517e708045f981d48bc70e9c2f185c51e053d161bb87ab10963bb41e982751e8a056437c4ff78f261cbc2e28bcc9feb13bc27887e69fe70f4455e82f09fe314bc5ee4ca3870e328a781c377059e1b4442588510f0e1e4c386831b063a09c417981b902ba3c0a150c2c510b60d9c1b289c3109a214440d870d05421a445898df29fdf078c1864fd390a2) (ReplayFast.packedGroup 6 0x45d484e86010b9e45f4090846308ce189c545908e8dcf31148ab85a70dcd2a2e2af85651b7e15fc094904d061e0cbc0918a8a8243427430086a11072200c88484110a824304315855f0aca36fc02f857f1d2204a45ac830f02422a2a8becfe522f710443139179a22a423a8bbc619221210442b2805f16af306434e4a8b96e21a844198831107a1e7453a870d21e22d5c1cd8a8aa2eb168c2af9087221145ce85a892ca2e305744d3486f80ea2324437516f83fe45b607988dc9c97392c3514f95899e3e52054c0a9006d45ae0a382590976158a8b4c63b055e18fa8b3c84915e5459612780790406072a8b1d15300f107660ec81caa29f01f4342914ea2c301f4342515f8cee093c31e515ba2b6411a8aecd7f00c5456e65a8e9f0b521b64794863d055601d28acc6e90abe455e25a8c44a2ab0dbc1a0515384b218f28a7c1370282453c0315151800225345cf89509b7f157c6df8564a29f35fc03b514da1560c3a8a5c7e70fc61e94413839b139945264bc898b1616257a5b8c2cf16e1451e4ba9141159545165c68e211b7f064485542b7873636fa132c20d04ca0ada69dc94f131634ec4c851438742253a8a0c3a1129544fe005814686a7253c1cd8352a27b15d44b44cc3998644ee32b8651130d44e612a863ea1a7434c2b3425f832e097a89bc69d05d20b9c45c513592f224f47dd89129963169c33a8cb0995f168c65743c385c20f0a899c19316a5424e4cb898f124e424c4c44edb9232254449689411292251448181f90b163b6a87cd0f912f544c626384fca25f2d0c4a2512d955a394a5b5cb6b127908c685983bc8243047c1188120a25732d430d869d0cde435c76885fea2531a742d982e500ed449e17182e5117143f603c90fca247190c4a7511f928a03bc48150c19322257c4bc8857131542be15a86e0a0b3072c03c4ded928625bc0a689309bbb0cf46d8c79d20b132ee4a78979154a2662522c93d078f0d8c1a34353929e262c4ca8ddd12510d1e4a7898b108224a212fc07f031e31142b34189873218040c4834704be42cc1a9840709c6430465d83c7223a01ec14a86170d0a291265dc4e3078e1b7c522ccbb0c790f1e27190d316110d4e1a390b304be06241cc8601078e0d4c0cb911d148a188c200911e948b0d4c0cb834721660f1c0c483990c02442431d84bb001e2e3c14a4353878e0d1c85985cf04be06241cc86011f02278c1a9906100f6208c24091091c3218645148a45011d0f1e12f8347078e1b7c31d863d0aae32ee1a7869c878f097c1dd83472166173c0c4839907ee18047c089e306a620ac03d8039006e00ec24091091e523f1c70c8627011e005c51487e3099e27344d382cd059e02ec46a83c39ea20c3a1a9c56306a618fa12fc3c321820d1c859825f078d0a56005911e84bf0f0c8608347216606241fb8407081a0a544668e3b00161fec01d802b006a0064039857f09c60e6430086df0b463ca431e80170d3a023c11f825f083a0b3413384c7089e1f0c3e087c70f3a29d421387f30686146432c865b1bda05e438e429589c642cc3008b09197604a40a387a5029601746d8863d078e193465d87fb006e00e401d802b006a00642af848707323f1c7948017011e1a7420e82cd098e113c3e187c10f3a27fc2138343067a17bc2c4858d052a09b438e43c3868e42cc0c490af032e23348918a4307861b02891c19721fb002c00790eaa15f0d1c8598189073218047c087710c4e188c8308cbb0fc6209c87686c706c21aa45538cf4997713c465d800aa0c3063c03b84f10ac11dc6884877108210f0e36e83c28ee3018473243478312173c8578771068e43f436086c7070e0e24031849520c21b741e250fd8ee243f427190d31719447e411857f223d43f60c485cf0ee20d1c85790fd0c46442489183c4a24b2dec78c51239ec643340079121a022290a87ec1890b9e1dc41a390fca23f1b4c5708826a233278c86f855ea1fb18042e79119215e0f121a3c081055a0a9c8518c451ec6159403c8347027a101487e511d801612cc7b1c4f11ec5446685783b92232169c007800b223743ac5215119877242bc1cc83f713c6437c866855f0ac6003c5218a29099a1a6c1a3882b10221a844198831107a269c55d89c90e1a02ec18788d5059e0ddc79d8825042b06e410a51179322262c6128928a22b15d45d350ada22a42b44995115859e05344a59089129223d448c50ad925a24e44988917215a24da889c52b0a4614dc10c511190962aa4887c6a12139443687189989eab25247aa8918a2171a0c03a4d779aee24fa884c49507d61042883c657129144165a98ae30a55440e3509101929a265c0a6893a99f333e448f47718ee20efa87fc94d12760b4419e50fd8512018a87dc94f1332053449e50f9928a053449950f7932625844bd898d083a133c2e1864f18013a76398885c8ee342bc0c48771080e138c5c6869d016e229603c83bc8ee342bc2e781891d3a15fc36e85a70dbe168c3608c4500e6435c2ff87710c4643d434e8565016e42ac452816505d60c4419490c90aea25a44b1895312ce431448350f589de13c4879d01110511dc674e86df215e169c03985a321ae17fc62286dd0d8215fc0c490ef0d3a159405b8129215622940b282eb0d3a0b342e783990c020ef403c84010622427431583250d52432441988310f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x20c451e800111ae24b44a8905906ee0e9c7a342a19d222e52127d1090c7618fc326823f2106303444288bf129a0a8449341ab82420e442e783f70c02093c315877109c6103c38b81aa9447058460c4233a19e212a0d5cb5709c6110451185b717623a4411980ad0166002c83c8a71035508ce27182eb15f607240e3915305520a2411980630a6203642814a2388822d5c2718b092156140c5118cb98a6208642954a2382521a747488a23129a265449d836f1bb9288e5118cba96af01fc7c3914f161215fc65d914a8e2f121c785424f881a189c090860106a645ec38b84e9049e121c65c424f8242102c300840d0c4e0d4c8bd87171f0e13a41c885cf210e15fc12790e50002441c8a8424f9d220c24187833301ae03340318afb049e2d5a843c4e9210d3c262438f08944741f451190e90742162c4a24a238d4220e43e38e5510661e744468951127e258432485790b7242941ce8a22a29725744c4899712ee131c32b84fca16b453c8555079a2d2156c0b68063049e0b1c1444771a21210443b8863b0c7e45a402f801122d601fc3424af982ca30621c8c6011fca0e4457c8619196a10442718e910d3932ee354883910621f1c51e8e5519764166579888d17722542748c2e305ca44a47484af987223f943008af90822138c5d882e305ca44a403d8e9180f22bea57cc39102421804206862715f2305416682e31d213e1e274807f229e16942b04e9185ca452a5abc63d11f241643424af98e2e2ade4ca8a538aea25aa38bd0830d5220c451e8a05074205a64a78575128504860c481210d8e294c0b48f87066205945ab4467930e256c6929079089d0cc62b085650b4e31120b4ca5302421b1c1b086c10b9e06241fb86010a96271455b85a90b461b6486b869d22a618ec31e915b059a125411f8083050211cc01380630d8a01e40a5816b02d2025c0598467082218ac27a821304660414198894d12ba26244bb84c7083a0e6c2278af906750cc635488390f8e1c5c0658e4b066224ca38bc8390f8e20cc3ce87350e761d3c38b804123020d061a08db1867605ec0994bc98e162c2a233c60108c6119c2068627023e3a0c8b9839b1b620cea55bca53138a18b409086c706c206241fb86010ac2411c2af812902ca12545ac8063004e099c8af8281227e18f40b781850282193403b869d035e0b3455b862b0882084c7e38bc91bbb25344ae898912ee131c20e839b089e1f0c3ce90fe97931aa441889c910721f1c40d83b1179225144aa887512e624cc263839b16623216725844f0636026420d841713792f2641c87c7179225045f48948979320cc41c8abb0f3a1f1c19882f103aa1d643bb9188866324bc5f489368467012c1988232956f04a4300846308ce10343139087190a3a0c08f90b507363772529c1210d821b1c2e7818907ee1804266869b09c613a42788ab717923cd46fa857f0b4e1b6486b886f1d2210443158c57231e263c4ae898914a625da8c7c6a5106620c453a9177134e02ec7ea90f105ae41bc3d985c3231b25cc5a8890ca0df25d45a8890e9d230d84300846308ce189c20580271d222534493884113113a4626686a9107a1c340818e8316e20cbc84c918d1c9a243c48688f511fd37d637491570ac52f2627183610b9e06243fe8e910c32189c5e4863b0aae1ba25e4c4f122ea38ec04788411b8d2ade09084e909c613c434d84cd0d8e0d842e7818907ee180403e85a91f0e01dc79b86e90c5a411c326906f082218ac8848c570c7e158c11f81c502522adc4a6895d131225dc16b84c7083a0e6c227833915f31e6c3e04ab78d4a20e4418883b107a206c3e38a7515661c3457c8fd5064a02ec11989a7007a2adc4a94af98d7a3a745e4894515f224225e4cdf512a6259c5e489069beb37d413a84c70b722d44482506f80fa1a6c2e7906e84eb09d4348518d920e349c48e4df5876245c46fa518b9efa248a8c4c341067a0a5c12551878de639aa837c627081641bc31c82530ac604dc031518592ba26244bb84c7083a460e58b85ee824304842d4818915613e1e2d4807d00fe173c622855f0d36138c27484f10dd201dc34086190be610440e580611f0d417e005813b22be018a51ac017104e1fec3f386a1098e107451a4afb9452003471d8a43003200d45dc41218242138c57d89c5081a062430086f120bd460655b8940a2b32894432505f9d3e1b94371857f0b46193433b800b18920034806808f0ff61a8420e842710612bee090840d09c606245c681290d3a456405b85a70b460b3430086f10dc62bec340807905c6417c84e86a11072200c860839b20552bee2d3867b15f631240068e3b148600d47a0517f9006360a08ec32f0239098e4a2839b19f104860c4812109e2098c3fe917d0cee454c851517d801a446a131c4e909e21a6c26685cf0c02098c2bf85a721ae427454586a1001a20e458288c9100645f4313908f0aea25a44b390d1123945f6300909d0d4220c453a8839100643042ba917792ce258c585895284c713c434d85cf0dd2455c2b1814700be017420886190c4e45d4340826320de43328bac69b160a428a090d17702422714748862706a645d48bdc94d124e39c44c451758aea43f646f88711e82250a826c57512c53a46884877122d20032545c5a721fa20a2090c18922ee1bc437385650242306402f917a8243) (q (ReplayFast.packedGroup 6 0x47c3f5422d8542173c2719109024230bc27486c706c20f0c278841100be038c34d818907ee18043159065184e32c40d4835f039615640f7822b045a1ba4093864d230a1a844198839149a1f1c40190a108ce425c4b38ab912190a86271812108163ed409081890c02189c27890ed20aa42042fa8c2f054117d6841869b08ea15742fa835f118208fc84e913b0d4220cc5ab88090b8618da82ac69b1562155c2ac8c2f06b232c41af4f7d904e20ac3fb8037134e03143f5832f21312fe67be89248beb1a6c8ab855d097b09741af43c3824212f42fa84ff0b9e103c1e145f58312048425e84e30a06035406e82e1081e3d440318357153a0954128814320a912f609082e1097a118c60a85f50c2e15022fac12105c206245fc84bd08c630547b1841100be173c56b85410c4a17d2842c8d1102137d60068203216d309e0a185a91be912f6090818917f23d8c56b82e10b9e12f430b86250c46386402f85f5a1d217d4862869d09d241d22facad705c21a742fa90f51962309c0e54cb1869a095c6fa90852119309e10781c5160a0d7c2ac86e88beb3d8c61790ec897b04840c48bf915ae0b84658917d05c22fe48a58601221a377430c910d1ec6173c208849705c20fdc300855f0ac6133427490f5028642743508831147a2d5c86b8c27097a17d40e5834d061e02ec4d386511686258a86bc4e90b9e435c8b9517d985e43be877869ca16f42dc006517390de45d4885514b8d3a1bc474f86e30dca2b3c87a8679211b16a40064cb182422b5c0c48bf91ec618048468cb1218a443489d909d20ea13a42af857f173d41d683a90f78c862d5a862cc2f00f642d631d91690d0932c6090818917f23d8c56b908d0822125c1fb860121c2110c65890ada13a1a8441c87c716ae190c8674cb1996245a4617807722f942362e782e10c4e102c7a883c306ae2a7433f825504a2209c3f18811211a1f9a5fcc2e1092a3d442e78357153a0f0c0a2867f04aa094486f488b8102222a59ec4e31b7e140a522d0ad13311dc63978bf88243291409086170c4a188c0268b3d0ee2138c36086c7081e1a7435586ad06c2009c1668503225e05ac056871700c63a5c1518025216a04946bf856101ca3a0c87b864d0afe431448c894903f22e441d38b7d1e7543164e1884b0f262cc23b8cb3d0242188c31286170b9e29141fb86011c32442402f87710d8e30641b08c1521ee43144a48f5518722512862d13b1386212c428870d115a34fc49148ad8f8a2de42338891115a2de486281f9083a247a87bc951131a21044954fe5a1ee25ba59ec1210c4a185c5228b3d1fca452a8b5cb71129e262c494914303f2195c87ccb7f138520d687290f90002250448c8949083a20d28a5c6250c2e2dac872814d1232253c4a486571dde2a6a8a0cb83122d34ee69d8998a25f138c6df8b8d188a01fc8555103926e439c48b50c7930e21044924ba5a2d21c5c5d250ad92a22634738892a9fcb138c43b85b3225d2cf609086230c2e173c5228e190ee2188c88485cf00be30647f290c70d3a185c31186250c0213a48568b3ca18f3064874830f09e236fa522c121218e185c52250c796520482862c95b21a2246a797cf2f123d2916090910309c6189434e818922820b3431183f70c022914355853d0a5e45ac3728c190aca15fc094813b05d6072431f90c9218e0e6c6a1c9411292251448190c51295291616684e321c2140c05d8a451282253c4a4892d128a10742638377229529166a18a44a29f27248734d4386d202ec166914f124624dc6a182f2a2d71aac37286e30dce16a42d3867700160034175514f86d202ec1668b6b229e4546420891ea29f210448d841d098e452e56d82f2a28321dc171912f8fc61e943f38e711051443e738891ca20705a409086232212173c70c805f18321a7431284f12206443a888d04d12f1443e5b583c706d215d44b388411239441e2ba898aa207017c7f290e9861e0c2419480e098331a6c2b28de71831439e0fc8c50a1c332bc63584b90881433e4c5897917d2257a833c36906ee24b2599c97912262bee16b8b32835701dc57d4121824241940d54d3ba22e2dec69d4b3d92a2264c4c6892b19760b5c0fc85c3167a1c9219fc94b13220cfc4874ec5874225025abd13d13210e4636991410cc23e1a0d5cb57035604841c88ec520cd424e60586a0a10f12dc2204ec58b9e1804762861b20f2443c605d13b181541e684389969d8b1804849908720f213a4285903706661aa44188a3d15e615fc8678b95061a05ac27f8ec4a0cf0e448338601221a43846eec57f1bb943868848afea19f0b8c87043918c020e42849c94d131e249c4ca89970ca2270c6838fdca10f23ec44689511772266283cd0e721f5419e30086190c4e419c83c894d075e424a83cc6190c4e419c89d86010d4220e44188803147a270c7aa5067932e264c4c6908d125541663e4881e967b200c59e4a6189d229827c3c3a112912d5e0d5812116ad367e0ca8d9e9e171f1c6b84e91a0ce265a6eed11115e506360c6852a9b3f06342b14b5780fe31145ab4cbb9b3e25ba5abc60116ae379a1c8c39122192d5e88684e9072342743508831147a451c328824e8543423c274909d0d42420c7f38831227628f45a1424f938644ba0d5c1210b9e18041c881ab0c32186c65a824f09c60a8488190fb2202) (ReplayFast.packedGroup 6 0x425a79ac0790d013a5e26389529bbb07e448e4d9fa12e17bc20e895a9a3b1e1c0494cb18736253a641c03b006e14a263ac98d1256264c4a890d113d2439a613c9411236439c4ac4c05855e0aac2ff41898d42453c4184025804a004c27783eb069606242af434b8d8e15946f3869d06963cd22fac4bb0d05062601283eb0242062460285a3080e0fdc30084010c2e17d2602c02507d615fc0908189080e180430b8625221a295e579884b16f2445488b4189804a0fac27781890abd1c5e79a914c831300941f584ef0026295c0c485651bce430a0c4c02507d613bc0c486011bce048438b85a70b46003c3788acf07ee100420390ac87230e443674a5794ae00941f584ef0aca0b2e16586c697df1b1c2018fae845b08b44ad4a57804a0fac09084ef0aca04f46f387170b4e168c00783e907ee173c2008407080a018c1268a570d3a19ec1a585ff054a0a2252bc60121591c5e01283eb024218046ee910c845b25a44c3897503b3133c585412189de379c38b9169001d0096116812103b2009482a4a3597de1b3a27ec9871326256c4ba913b078730e45754025824208b40ec80251a1a1594165c34b0d390766012822d0242062436381d922323eb41738f4c83b30ea46868f6321e500961168121004a41540c4812109fa15fc01281d90596062409084fd03b208b430b871719061a72012c1d9045a04841e18189058e1b1c51a89e30ac23c0c01b807900ee008c03d803b105204f412a83570c7a14ac5c786e51d2e1aac3568f57004a140c8754a358afe062409082c703b228d4165ca570b460b2c3f3801707ee180431286230fc61fec263841d03f2113c3e089ff14ea412a51ac18902420b1c0ec822d0786185c3128717174a156c1ac835b05d2096c03b8cb089fb30bc2ad84bc858f0b9c63a41d983b2347427e822d024206241fb86010b9e1c5c1638627184e369c24a8da70ab612f451a8a8b9b4e156c25e87170afe320c1af825504b6018c0b58c0515164472602c8270fce30144114c8385d20d2403c8fa2984f309c5aa8a358b460b2c51a4b558afe42d42ad8b5506b1309e173825d1906072a163cd1d1b3e1b1c11687170b9e07642bf84fd02420624300862b081a0b1c85a855b097a309a6d3c565069b0d3431f4d9f8b9e076468e84fd045a04840c486010c5610342058fb30e2e0b1c85a855b1b3e12f617384bc9517065405c42c78b520b2c54582e7058d0b2e2d482e9028a3bc488e42c791822c1400641d9878634746d38121045a3c0c12a85610286157c24389e309fa062430085cf0c7a19341658627221207641ab828905ce34d415c82c7220a209c3f388290ff6005c4cf8377083a20e4418883d100629d438685ef19420c5c1e841d98426157c243856102863c0c12a863d11f2193413389e306c227c48b281d91452023c46a802b0ff62a044cf8017107220c420e8c59100629d465085e901e61bca165c1211a3a08b478182550c7a173c835828905520b2a835c121045a41564f8869ca0972c2c34985ec9a3b048411683a91a393eb62af8561092a04f40314f9f8c0242743518831147a44347bed13b1535396e1d187269a3b048411691191a1a3d8c413881109fa1f9c2bf86011cb634744114e5b845a048488c84fd066216a42d18145027a005c41387e7102223443fd840d08162a2c4e380629beb050c1af4da7845a048465ac9c71e052ae6174869c94af32d40c4915b0cde116c635843e89fb08b409083a9045a13f40908eb714ae180455c8d9f8afe309a658c57f223a235480b8a431f3e371a613c69d16ab0ba441388231e4e2e7a55cc22d09fa048475b8a570c02278c781803b104e00dc41182550d5218f4418864d147a14ac5a1801694af06243378c6b225522b64dc84db1cb51f4625b84bb0bfd1c96104800c89fb08b409084fd171a051434e834b05ce1b1c87944fd8c32048411691091ec615946f3855f09fa1a7417385f289fb1a741a582e70d8e2a2a221cc27131908b6271822d0c2e13c4274812107ee180431286232212110c617863b0ff63fd400b87e30c9a107426381f92305110e11684e30b9e386424b805f09d2185c311844322121894278869b099a04841e183f70c021f4436086eb0d561ab452b872512b6261c4ba89931a4a44ec27e4725a152038c02687250286367c2b190990afe2ae46138b55115a212a392c1a920962ae489d8c270b8622b442586cf0afe41ac85b81ef13aa200c1678724984f0e9c83b4ab9931a24ac4b0897b1d12245252bc4e909e21fec7fa80171022208c32791308fa308b430b87d0947f369c4ad47d189c6188c27483f70c0217d687b90cf14ae43022f9c07900f601dc885422d89d2138c11684630a810a863e88870845b13c427184cd07860fdc300822d0c3618640268f7d045a17cc27186192212173c0908189185e0a8427484e30c0242745ab910d147e401a150c69b184e0a846418fad216d17ce27183c309e21864208805f01c6186c27484cd07ee18042f9882710561fdc01b89a7065e03147ff87ea8be7048436384e30c3244242e78189185e4194150c69b19620d7c0e585590be61ba2116c22d09e2138c87684e909c608b4150910902420fdc3008c2f2159119e34d8df4845b138c1e184f10542104402f80e3099a0fdc300822d104e008c41587f7006e01dc4d380c50352))) (q (ReplayFast.packedGroup 6 0xa5433b86750c9a009430080fd0d4220cc41c8831100627246e385d904fa274484984f100ee078c0b48c0d23b1424e34e81c31c57438403b4dc79c76023c007800d201a002c00c8dc7006a00ac2bc864903e60b5c4708e2b0e3d03f6274910521261a745a980fd17e200da8c8c3ad2369429e14a802523d219dc1fc85d904fa18fc240907903d6429a83cc4e315b241e458450d79d52246213fc27f13a10fe614a80250c564644300821323d219dc33a90e921ae0fe401282950cea19dc315919121d2435c222885523da17640ee807709e243860a08560a1af0a5427490b70326404c22090d721c1464627190e9232146d62e285c70dee23746e7851087f3257c4c58979083a131c47b88c3111225b43508b63107220c407a80ef01e61f1c4018a75219e11548da83f9008216244de87110bda171c37a51ef9ed24444840885716ad417e8a9905f00f147b6006800b21d547ae8ea86e8a3d3310414a4e079c0e1b928f3c42308420e528f2c675196d469e21191a69c0f0ad4274819321263c4c5a9439585ae381a140c63d05020e528f1d0e71311478620e90e713d2360a89fc9e300ed05860c28161227d477e2678824a3bb250c6ee8c80a3b723541b78e3aa3b315d449851d796123b540c790aaa3ab42cc8e9c63d04fa17628e8c4db0b1a26f2450c3690f3a22828e7c8eb232e236a8e6c377059e199a8e5c979237e244a8e0d1c112e947264a98955125e471e26791a0a38b25244a2894121122c2a8e1d08d091922b655d82d106c63b1c3d981b91159064e2d18193031e430c2b351c1921e46fe0d38f22a37b0d8c8ddc2d10ccd430e84990c2a373230403c51b789c615848558506a36b262c0ec896c8243122409050a7a14e018a8d9c5a30dc121562778854a36316a483051af877642c4007800b105546b607c80368f631ec478c47198e321ee28d5c49301be12bc31d51a98556071410851a7884227b2235c0df08d532361cc8c8ca34b09740e55127874e3d126aecd5d129d31b66369126a34714ec7ac51a185a21cb28cfc24d06ad09263bb8248a33b0d8c1e8519b928a0b4449951998d2627b42f65197811a021c471841d08a9465620e8c16a327138c28041e5870207941708308a3232c242af84810cfe3b52809c0152025463e2668560a30b12046175183859e1cba882c4892209429e271911701ba429a8c0c08901160f5a82bc00b1b8d328e8b28ca320ad45f601386c6a2e73d44170916586b20d5c09e914aa2b70394085514f937215e437c514d83f208928a5c25500c50dee41e870d06f63b02898c033006217b2866c481093141e676a853b1bc933c604a898a960f035476a4837906e1b1a14ad0650529285646e85e8906f0a1c0f180270902399214ec9c312850a5614a829d0c0241e2366c57b0e350a7614e89890cae0a544a680250c020ebc4e1884b10922de43ce8c7b0d9a307c4a6899511e6221484e893b0c9218b485290c502a608fc31e863f0e46121c3bf86850516092a366c29d052a45ec4ca429d853a0a540128601219a11243138a150d4220dc4188a3d160e2bcc366864d05ae20c44e488330f3a2a2c2ec863d0c7607ac0f1823f04fa12041a190a300f2018c09482e501a233c405c512b8b8a17a250ac9491232195c47086a30d2a20e44188803147a272450a4837a27620dc89586a29343138c4d0512ba2762c1a41bc949123220dc4a550cd853a009460f862aa12714ac22f8524942b228c46b89491232195c47081f9195a0edc36785c5063e17bc28784a3142935b60ee85d8981b2aec866429da1260a54300829d18190dae38a836a853b2dc435083af106228f43688da51ada2aa41b7829c97a310745e88ca0981b0a544a486570c023032849c601212544767fa8be30fcd445e27180dd0a0d43364d68a00853b1e7c425833b053a1b42862c36f05a20cea711c5c71c5507de0fb8e229fc744ec3684f9f874e265a7b4c95f0aea254a784d11d13c5120e24190cc984b257c20e897896ab0a1c3634b3b85d213c434e4295a0ca0a522aeccf51249155e0fc8c25059e27a475a42f985d23da214ac0250c023e7c2ae82f9052a2a2c41189e31e12155c8598197202d2a2e277911685f30be478485572166065c514455d85ce30bc12e910b0902121c31e81e100c61a1409e90b309790be617c84ef09e2209a17cd11713c6209a14acf9f004a180414a82e10bb2078c34e84ef09e23fd486286a10902157432b88311ea228f417c8a9c852b3e7c3008b3b1e1242d42448557073242cc0cb800d0529155e78490b50912156c2ab8481097a2a2c5aa4b3b96763e7c0128831147a176489584ef09e24314243855d1fc6097425e863d21661a127f1c4ef09e243142ae869b039a18043fb87e70cae1b441cc8fe306b144ae0128f9f0bb2278c89581e11e0544ae012911700f601e4342863d04aa3c0a88bc48907ea18ec25c90b4a21730bc12e81cb090e18f41598684a20b10b41fa50f789de15842af813d08fa018a876cb9d132143a60f385d8885710ac03d506b8bb2210c83581ec9453002c51450d78a5603ec2a450c38d1614aa85bc00f16a63c72856c5010a0e036c2a34483890601ea846c483001d41ae143835aa0ab13bc00781430acd412e77d89609f5f0ddc49d4fad8b1227b27d1c3af1ce90476026811c9e9b247c4b9897503f2) (q (ReplayFast.packedGroup 6 0x244c29f8979129e24f44af841d0c0a131c1b185d3039a487c5cc51e3a3c64202914c5d10ba644240f381dd1cc9488e3ba8820a3c715d48f152138f261cbc2e191f6a3c7484c07e8a5d23c5484e9099222a44f174c2e89109244b45a413e863ea44724c44b18953083a250c07e8e970c0a48862e981cd1402487e6978788a43b14fc7e7521b92c625bc4988df1920e0e846f88d07159548661948846a427484c0b45217a41e0baa90ad09f0dd1484e2ba920ca1bf437c2e852118d3a483e0e185d2a41b443c8fc920b8656211a8fcc39b23f14816534892ca3f3258c4838ce121d32ab457d4469882612fc234479fa1d2394a1a3c94f06c61e7c489832b068d44764a7893d0f3e25b26bccd79109543363978f449c3f387c7a24cd195e63344424502d850e018a66eccdd15e50386055816301c13e5629b8fce9d6339d4661c9151ab624fa0c9cf95122503f60c980fd1652330a73bc94512c6356c4844cc3832603f431188351e6a1aac36048358c4a188c3008cc3106933ce21388150d21330e3118625004a18048f08c7509fa0e9c4918cf3058a330a27ed13b09fa170c73b884b049d35066ad89049a7700044a4444b899e2bc21fcd0cd22f9064e07e844b131600943128193124624dc4a4836f181a35020c9c44b1316025407e844b1a76188c0c9802507f219d422288550bb2078c88e4d3b889634ec49b844b131a252407e86250299112e07e844b004a47e48c986ab23ae1b926f6c8190d212ea67a689e919f120fe41f8f3a935b0b14489902d1d622c82225c0fd0c46482c861920516e203f490586250c4600943008001175237b448c89411e6a07e429b8903135a112a905c0fd0c4a188c90286011069416682c8454878f0f1c4a7419389d2064c07e520989d215842af868b2225481e32b8998a2c301fc8b04e7796f239dc7a65205a3f200942718ed50d3a0c0c2ec5201a4021b92235c03b00f611aa901d13b0c9e264a8fcc0fd23f2253c3128929004a180416281f921ce1e5453f89ad043d4806370909f150947e607e86250aea478a8f9c4c7058a0a6c2f751e993da17ba8f1d10f128534ee07e86250c02478c69d91e301fa18948bc4c5398a6252a745ce8b0bd113f627e89750d2628fa8f1c02523c102be17180aea3c3176454581eb03c6399424391e121462f8c03c51e18d0a474a8e3cb7915ca258c2c5873e83273cd435586e516821b840c98abf056a42da881cff7109543a655690e6a18714bc79a50b9837e00e2578c41d15e13cd62748f34a0c30ebc4a14f358a461a2c2af466192d219844b74e778f262de45758c269adb254c8f0891c96831b843728f13150903f607e8d6d131e2d0484d4b9b898e262432785c311e622fc4428977173610742678b79180220642c685890d2209d415f8b02968303f46b68e770c4e257426382131312263c327894d004a23cc45f88850c020e6c5a090c312ee2e6c20e87ff100a2de43ce87c90fea206422a869104ea38e415f8ee10b8216342b086c7137204a41b08d6321fe42b44b54b4181fa39dc313895d1ada25344c780251312180426684e9183e25dc49d841d05a22d0273bc0fd124e35b44a6898f0c0238aa34cc2d11abe1c3434c4e2b9312478c4f490d09adb009407e894d131235b42ec883712760d8c7158841124d38ae2ec90e903ba404c4138e6509e212048f64d6d81fa26548bd80fd1c5613bc2788827004a35b2715c02501fa0a548f486750cee28a47c085610abe050409b8481104e41840314af99f0238aa3cfc39b1ab51c5e07980bf1ced03f68818af90f3e438479a80fd0e2e078c8ba868081fb03f4881802515f21e7c27791f500be47f485c8562a0c307842ec479f95f20a5401286e90f3e13bc2ec81e320c2428c1de479f852a2be4374839909c603f488184e90c021a84418883d0e1a1e7c363836123e633d48e3479f95f20a5407e910309d218043748399004a189c3cf91f50252017c84f8c4695f303f488191f921c22be42b051ff93a624e28e3c923124a170c48e891f238e245a8fec4b5091947e607e91f9052947ee76a8a8d951a1b1a8fcc5610dd230d457ccaf90d3947de4c390e71249099600a8265211947d636385d9050e0e3a8f9ccf51231282e0d3890e8f3f1a8450588391b8e1e7c4018b732141430e2b0855f2176430a79ac4f109de432c79a51f1950a1b9257ccaf90d8d22b614788aca3df193c4b951ed8d8e1584143816500c5440e07e91ed004a17640e688370c021aa441c8a7f21ae20c44e488331576274c88150d79292246416290d6a3db03f4300802521d2176480981cd03d2077436386a1071e20cc0b28abb0ac213c43d289d30fed280e04d828d87a20f4c1468171140547ae827917ca3b339bc492471789e21a6c25a90cb0ac6078c38b5179a05644163218c5398a6431a870c07f00fa1a02853c2190ac1371e4a48941128a23444a543f9804a47aa07ec3f901fa371c8bc5093885a3cc21fcd1e901fa424c340807d07f1424e6e380fd00fe0fe48bc4dc781fa47a414a8dc7150a2ac26e3c62701fa47a430084b515fe371c3508839100647ba6e3c07f07f300948db40fda3d219346e3898b07f2189c49486010d4220e440181f31062272414a86750cee290c0b7894f11ee222401280fd12f20b5c0fc89cd063e17bc1d6916c9b8f429c1fc862723d2) (ReplayFast.packedGroup 6 0x2f463048bd093bb0b3c4ee4e39811238e27fac60721a13fbe3378e9f15921b842d690b300e93f9618e80f501e64142417cb0b105d3e8e27190ac8bc700c42f1446b804611aa7aec59d1eb93e160f48dd29b53108c6d44b8f896a2e3a79fd145232538e600d8e389e6707e47c248958c1a2252215d0cb08553b1627385029d6300547424e7f8b462bfa598c2cf1661386633b91b89b3317749014d7985a245526b7c50b206d350619a8fa294470b8c7f74185830a288a69ac2e11a6933fe1f58f3e83f71be438d89b903f61bd25efc39f03422f7a527c99f10662aec67f4a158112022c1ec48ad8d4a20f43868839100620cc1b188ab11be21c44b3896921222e744ea842311591ec63d880e101fa152c44288bf11e626244b589771276133c1688363190615dc50a85c50b8e174c2e881cd07ee0bc43c1878b15761e6c53a8a4f0f5213ec76380bf0dfa1d54099919121fd07ee32d81fb0bd528561b182d112d625dc267898911e622142e985d1039a0fdc200840b05e21e243c58abb14fe200c52787a909f63b1c05f91ed09e2209c0d781dd0382249c31e86071b32193450a4d3b8cb226e2641c0e112d625dc267893b131e26242e191a10f060d8c61e81cd01fa174a3d8c16901c22adc3d88c83192715d449e4c838a960b441b186a50aea20cc418883d1316222446188f712f22aec3ce8a750e1a0bcc6b78ec7017e133c1688a2b0b8a171c37e8755026646445b947b1a1fa25b2332c885117e26244b589771276265c74884cf05a20d8c1d08af310962124572872f0f3a18d42e285c721fe15dc6e58db9199913f633281ff212d089e04d918881c303f43d880e111ca03f4070822709fa489a62acd6318a931f67628d41125d31e64b78eb112a113f627485330a4a148c2af842d0902386460a80b303860baa113c0e101fa489c07e87b101c2239427e91e30f62038407e85d10ba6102c0e691ab169e487429f88430c7a18fc32684b51cfe11c401e8001128a24642c582c5172228f469d86070ed6089a5a7c5d10ba607341fb8b4f18f2486c6d286570742409a5a7c943128a240c49680c515061f643c68b4e98f3174c0e6921b13863e8c4258e770f0e2b944e9924498eb0b446bc44fd81c21ec407e84fd11cb20dc2e944fda3c6038407e90e52482487491440e181fa038427e84e90a6e148c6418f348f030e844e1878116e522664bd898d118e23ec4c989610c9e170c302841d10ae131c7f28e8b16f216242c6881920960b1415f8fca89fb478c07080fd1132239489d84fd129221f445b88eb12ce25cc7c3907b130e270c26782d710962124572879d0c6a14442bb80f501e61c247fa856102520cf41a18365048a091c38f84a1083e1bea27ec0e11132486407e91e301c2226447285d303d248fc27e4b978652471c423895291cb0ca44bd898d1326193c2e188e510322da40f4921912c2181420e84c72096324c7454b69931a31d4303892a91cb0ca45bc8857108e258244cd1e316e22da491b91e316d244ec7d189c3109621243c387930f3a2e5c49b836311ca3cec5cc826b11312e5e8f18b692276270c424879d1f462dc45cb89751266170c5b987b30252463a5cbc0e123c62da47d1913b1386212c428870d16e22d142678f332276270c425879323ee482c51f4b458f262dc449891dd238e2cc4586895301ca2d125b4cb7112f625bc4c68951111a231c47d8993197639d449f85c3163e46843d385bb161903863d880e109d215842af90bb0a4a2e5c29540e1a3c603845b4895081c3478c7d18c7d140a21443868c79121239dc9248e5306c2247c0f4832701c131e68f18fa318fa28144258793248e133c16b8afb246a2432188cc79004d038618483110d3603842b05245920203bc31a4c7d92f6263448a89931976170c9224b69928a4224481894b0b1631f45b452499c7a2422923c96315f6241a922c2d71cf739ec57d5237929225148449236a48707ac2e9524192de48f44a84d798742270c6bc8e76a47b25ec44688c711f62454915893ea473181c2ab4c838862320a5eac945211225445ea8902a3c72ca43d84e779cee24ca83fc9631262241c63fcdef155a3eea636c74f02651f3663f89628f6348e48f184e90f621f343578f3518da1a72641d2330abd1f368f180fd0d6614cc90491e28f6348e48f18c83068e1ec43578f34868f25b41a3893c8f6341fc8f180fd0d6614dc64184e90f623e0434e85d30f9a070c875507fa3c6320c91e8b408f63420c83f857512861ec44834c83a3c613a407e85330a4a148c216869d0ba602cc0e18c82a47f1814303891a9e3b439c49447b192d20da41d081a70f611f3627480b701661f3478e523d89d203f47c0869d0ba6070c17580b701661f3491dc4411f8d48e68f18b8924112cd626d8b34a38f195c30291c6a46b48d448749dd818a277291bc94b246b162c6775233988a1742918c607179f07e45e78b82a45b07345cc521f99fa2e628f1c0fd23c6487c916898b12be18144a78a5d0ba624a40e682c521ce07e43ca922f94fe087a916c979129e48b4588c39b034e03bc57d87970f262acc3d5810f1ca60f5c01e892905722c42916d219122548ae1b182d1099e069c6ad8a7d073e0e743c1878b157629d43fa87a9093a0f644dc82c31ac5487e07e91e312da24f44c583470d72253c4bc839b14d2)))) (q (q (ReplayFast.packedGroup 6 0x19944ca8977099e25344c488bf11e61dc430080fd004a15fc624828b105e249c313895d116a2e6c1fc898e8ee3253416b8977099e23944c78835124e1dc473d8910906b26243038e2a8ee326240f483250e120a94023895d0c0a2e6a152c23d04720a9410846d7834e2bec3c78f228ccb064c52942318c0e24a20c9c0e10afe06ec0c98693046222dc4b3887d11d625cc4a489370dae2634579884b10a21e4c572870d0c6a14442bb83e701e61dc449181f11a7e1bec1b2871e8723372c555423183261a4c070857f0376170c1c88945125a252c118895117b2250431188e502d10e460c985c30d2a1a4c070857f037619945a78a6b106a23944c9839110961dc49094a6b963e44446a086950d2615d444488f7118626645358d5c969f038449f89311926000449c8835244e31d45a7466581c2169c2d48b97165203842d485a70afe444433286930aea317c48992192292257c3f087e5083a131c30287c70f32113c87383f7183e24a2332c8990cca25b25cbc5c3126224e446a8575127a1bac5ea4a6b9b52440a0c9c0e10afe064c4b389731292133c5358cdd131929ae4b386d78aea2ca44c54193832625144a188d710d24224070857f0462254432b83a70dae212c5728b790c6a2d448e285111206108c2108c7513da246430385ea84632ca40b44193837629ac5cb80e10afe064c499897b15e6212c3c990e70ee2247a0c9cd01037603845358b970462133c0c98d410afe20d44728b6915e636a4425884f0f262b943fa86350a22335438384211adb0b5c7f24d2996fa2bca680c1bb01c229ac5cb82310ee320d452e4231899e15fc49f8b710ee1064e5cb80e10afe1bb4649819304620ca435dc53f0c461aea5cbcb29172d321e1938c8699a327b44ea4c5f96a22dbc57d4b9781c216a42d3857f0aea25e447b88c3127a290c267828b105e24a45cb914912be1f843f28ae5083a131c30287c70f321fc460084550b822bec32c80410342317a417c607058a439c3ca87970f2629fc40187570f56286c4178b1318bd2e5e4bc8629154614fc5888912889739c448f42319a8208c44bc89990896257a118d04d05ae08c20c9c57512f2064c4cc4a6b81c215fc0dd893114d625bc579884b0f262e5c9234b1f92de03842bf8af3109625b45cb91f894d7334407085a90b4e199444c47b18fc20fdc5354665974e19dc4b1839b221e199416b862503d2254c74b88a10bae107430287c3192919968fc910f0a7e2a8a0ddc1bb13122c7c2e1898f129a0b444b58977099e22fc47988850f6215fc176854b0cca0d8c2d385a9189219dc145915322be404c41380970736210468087a70f0609c48c34d01939229d47758f3b0a2207f446e4b1f837625ac4bb894d0f62262416888bf11e622142bf8b1e968b28640ec45e38bc63ad2399d183109508c626787330f661d5c42481d904610d1e077890484632bcc4b041bb8f6215fc2a582310d261a541a388b712ce21f44b98949168a0d8c594898d1f0e2bcc2bb884b10922b943ce86350a220cf419d83e71b72372c0dd8ccc968b0d1c8404a3f8d2634044cc488f96de3eea1a3c3470d2615fc4478b451289223e1a3888b0b860bb44478001147e25d43128af18ba609f431e4a3f868e0bb400086931ada170c5788d2918ea18949138a3f132534a61768001247a18945a74af185da00043498d6d1a5231d46a086930aea2664578895e9adb250c4b1896f0002486c1d08c7515e2254a1a3cb29068d2f5633b90b30dc50d1e5ea857f02d244446948575068d34a62ba8d6c97ab16a42d386930afe250c8488bd519a32ca44b64bd5913219dc4b182ed241a3a5c4a99177083a18143f087c7089e0fdc8a9915f13b108c63d8823112e6259c26789490afe2f54668898c97ab25cc2d485a7011e0a2c4a4896711d621f445b857f0aea262c375922b121a363c87f8959124615dc16884cf23422db434c878308320e7c69484a091e32d4448a48998016003c87e42318f6215fc85d8231128a422444c88f1168b254432b88d710d20b3c1d38b9110961e4c5728eeb06360c7428881ff03fa45b2478c94f0afe1bac4a28d8f21fe47144a089190fc210748bf4899a176253c59482cf17a908c63d88b4505a215fc1768231000223c463a889912aa238c4bd8875115e1814263865715e633441b1884b109a134c3c38b79103617ac13a8577228b06e475d489991e204142678cd1113220d49134c758a7e011c31484ad0b6e06540c58a8e91e30bb491e865718e908c63d88b45217615fc2d488f1046225e4375836321fe4542118c363099e0d1c3758d8f21fe48fc83f841d1802193432786e30462431a83fc84112350d1e1b184cf05a20bb41a3884712be452430287dd0fc22aec3e382f309f2433a6dec00b001e00343fd48f18f622d142bf82ed11e20e6c73b48f185a236f447888cb112e2c7e1cd8b1e91e30d8c4784d6d911223dc4bc88c32456244a5a2c57f05da35b44b783a115e6486c42588510e1a2d126b6d0bb12da258c375907f1b1e35b487fc32b18d143f6006882aa1a3193c4b4507f85da0e6c83f50bb8d7a05a42ba8963241a254c20e89530c0a3a5c8878625244141ee009801505d541466f985c0a0973efc2f285169d771c6c75d86f4a06f0e7c5b94c8384f22e623d8c0e1129a0bb43d880fd244e320a813c6932369) (q (ReplayFast.packedGroup 6 0x116022869f032615f449b83e11652262c04a87d3969e1d841dd91e5011d1d865a787fd18ea023a1f0c69f032626341f091070c9a44ec31d84811f690f86840898d0b1615dc2678b43074e0b3c425884f10a21e1c3c98ae50fea1c347758f3b063a09c407983e1057e3afa1f0c8eb10fa1c7c28888b70942107c24e86fb1d7e0f3c0dc41b1899e0b3c775872d05e61cac2e285c71c89011634f8193008a0f842be87610aea230c47b8889127a1934267865b0cb20b3c0d8879315ca3bac7fb872f0bc2409c079851686d74794521423186e637ca0d8c7ab127a1f4c48982cf118623dc44485770fd206c41188929058a07e458989b91ac634140e9922f0f1106c63f8821303621814263836a8fd315fc2c685bb0dd23a04603436b883a07642e087e103421f1c1b5872a8fa703bc5348ec91c311d862be869f032601141f08575240d0f86594864d1b321d8431d863d2212095412e89d8814f39cc130404587c22ca402280a70afa1f4c2ba82308fa715d44448929118620643d582c516261a442bb85bf1f6e177c6f943e1808a029c425881907c2112491f84c716861a44162892a87c315f4053884b07c2029c34f819310962d0c4b087618c461c662e8868d88163ed215ec7f10f5616fc36383610d190116022857d19260af22efc3a3057e0f5a15ec045014e212c5a1893e808b011430280450afa177c0d88b29062e0af22efc045014e212c2be85df0fa60c5e0d380c5099e03bc7918e190e86272453a83170a2d177e053884b0e310c5e2ef850f1f7d01162be80a710321eac022841d0c4a1a7c18b87cf0faa27fc53a84270f8e04d42f78c630b12465c38389ec862f133c5448577062e201440387c90eae1e648cb8b3703b23bac2c48710862f107409a85ef0ec207646318589062e46044f64711898e1c421f0c57507c11d863f08731898e34ba022c57d014e1fc440c884b008a06c438ccb4319a51c46740869087c3266483e8b9083632ca49058f68808b084c26783e10fa603140d387190f9e1f644ff8a750e9a1e3409a8b370e622cb408880e9008a1c4437a85c705a617ac0d88b848e331f4c0d380c504261c643f087e510061d3409a8a528e332a2410987d3018a069c5418761100a2acc0888087008a1c643898e0f0b73358c2dc82748ec3069c0628213026a1c6401081110f721d143b08abb059e31ec53e8b8506e607523e9cb4312290f8659483e10fa61f921f0cb2907c21f643e9c74d0fa50f8659483e1100a2acc3e9c5750fd10f8659484cf166e04d415e8575034e2a0c3f488f7093a00843a182cf01de1ed44e48e6c857b15d448940a795ca15f42678ef1014e24fc2c5863516161444072892f0826188c15e860707c2245a15ecb790f261f4c48b914103f20af23e9c4cf15ca162c585892f0c461444209863501ca0f8672d9244814f029c303857d1de22b943c987d3099e2a241f0892b119e35b2529ca830e3204421f0c57d014e181477883e114a5396e19580470a7e2a3c72f84711656102c03f80de87c3133c16783e119a7482c4b04a538afa029c30286071de2133c5728b37059e0f8447d8e5b12290f8657287930b163ad42ef8510814f2de409a857d1de22b943e287d30d3e064c19a854b15120f84053841d03b232848cb8fad0bdd04d6210912a814f133c5728b370fa62a242bb8b790f260b3c7758c7b014e13ec05f813514a607e475a88fa826b0b3c49588cf02690f862be87d315122de457287c507c210740ec8aeb1942465c2f785891d990f862be8ef11f9e133c3e98a8916f21f141678c7b2416473c4b081358b160e9c55b40a796f231ec26783e109f2008466987b501e6029c3a781349f9f1d1c7fd8fce8e33011438c80209f9f1f4c5448ae50f26133c48a88cb1adb162c6b64ef18afa3bc46494e5b834e2b943c98747099e03bc5a885171e4a043c2c685df008a0c8472d871099272ca4649489d883a2272778cb290e8e15f47788fcf0c0e1814494895f24161fa27e7c8f711121e4c7e7892914a607e40798fbe9f9f23dc4448b7915ca1f143a384cf0fd2482c4af9149219e1074650858907c247a2778c5750af90f8621083e10bd1294e5bc81f30f2607e477585ef1e760e8c46e45e3859e178c5294b1f8b520eec37247e9922603148e5457d8d3e064c4b3857d10962c7c5a187e88afb15f434f819312ce2c7e32b87e9963e25ba2bec69f0326259c58f896f0f2624c42be8ddd1f9915f634f819312ce1e1c58f896f238e254c77889312416241c0d386bd0b161d1c2a58fcf0afa03bc592457d91be21c402a87e90af93f3e7db8a7b0f4d3bc6311893112da0ddc90f4b1f965225b43218969169e479458f8c75113139ee24091851ec6005a720c1a10b8138ae1d38a049c332cb47208d849adb14442118421059e0e9c7f24d01877631d25a7cb4f05d205147784c75828612f460fc07d0b522e5c89f4bd58c523f3a5cbc48920a92d3e33b825b1c3212243204b1f877246ba55bc79315ca3bac79d831d22de1442535c6cf0c9a2302529c2cf074e433241ac1430ac120be07a916c8377189452e4193832625340dd8977132e3a444c4896b099e36a4579884b0f262b9428884210742262447988851ad91dc60f483f98e120a920ddc193037624ec4c483f90b86263c55b8665906e239401285d887f3064c0dd893b12d6) (ReplayFast.packedGroup 6 0x12c42fb505593c6157c27790b90ba540462fc84b90bf53fee81e90cb13c6157c24390de9efb01147be86170e313df602286171ef93e3e20890d51d613df64f185d30ba2362486a8f55a17217ea652c563194a311a78ec43f007217ea766c3bb07720e6446a808f14863b3482b4b7b9316266449489911efa2dec7fa4ecd86ee0b140fc883e9c7b262c4cc893d1252481c16781f916fd119e03e8081214607742334d59801e003400590109a8f0b9c6a388c0995f2b9c215840100f52b561748ad498e70e9c1678c2783f2195c5bf424d93c6095c12690f700f12e5e521900d1132405c7c78f3c96ab1e0c5cc4a9f80c22762522cd5906bd0386070814313c612f403b40e180fa01fc5cb4045808a13a409285a301c229142998caf085a278c1d4868e948b011409285a324111986330896693b7220445d88ef0e391a3e01d80370a5519f678e894e892f149429180f9085a0ea445c4443917203fc63943e189d2444c2b343bf89d2429c292438b89d2148c292868b1d99049671e83e1071638f40928049008a0f8407085a50b4215fc579884b109a213c428879310361fd438683bf0cfa110c29986230d661bb447289db075e47dc23784131ff6181c47f8471834e170434783d688df11c4237849701bd276e32b89431c760a2c85d444387c238f409280e10afe2bcc428870d088619f67c389231ca62432221c12507c238f4070857f15e6212c3c9884d1036309c42787f50cae41d426385c11862069c47f43bfa0c20cb42218b89247e195c54f4125824a38f402286232432363c37685d3182a070c5aa81ec824b38f41f0812507172914872866516d109961948d72824b0f8471e80e10afe2bcc4258793184e213440d9075009a22d40228537077e16942748f5513b60ca437686b9004a16cc8f0867d2276131c34882b90d8e45f41c6838b093206a41328127015204927aac3e11c7a03842bf8af310961e4c613884f0fea2de483a804d008a41847aa90550aea45aa82ac53720aa489c87ec6ad0d813d560008f54a0c3259c83091dca0ab131c2e0819b024e049407c80e31dbf05ac3634e3d87c2011482a8533154643d463c862901c215fc76f86ed15e6174c0e686c706c22dc442588510f0e1c34178892d1c7a240287ac6291f2941561f080e10afe43d402590fd0ee24152881c7f520dd1dc631283270ee1415663c8af310a21c3482a89071262250c0d38b0ca0ab2bcc428870d109e1fd44258443220641bc82a8c7d98fa2502881c78716e2240c480885d1196225c487839b17020d8c13880c703fa362c75d50fd8c4a489a87ac0450a6e43be1958cbca19f2c5449850cd9c72170285dc869114624644818607058a394c0d385770d223edc1d58df2953f000452bc941186224622abc0590505110e7c3890d126e356c4a443e1808a13a42218a9f0dda295c29b910d07c22f9c2ab5075a47e248c30989588aaf0cb435a86010aad3f3e1d382cf16fd155e88a8991127a262c2ab892887c3110c54f804514ae14cc88685370dda31a41938fcf0afe2bcc42587471d3a323c8868af3109e1fd466a884d1036212c3c9913b222a15dc83783a7220e3da449e88c312262c5430283e101d61c427e7c0451f9e295e2218a9f0dda1acc3008625221a41d42bf8a56a0eb011435986231e6941be5058d250b8141560d384c715853fee89288909fef1b1c24c8fb2958717045618c76953f110c02284e90d3a0b3417382e9153e259c4b7882b0cc20e9c5bf8ddd0c4a362254fc04509d21a741748443153e0d2c17482e7102234d43f1882324721f9a7e7c53324113eb640d879486970d2c7a9c6c71e3311f47d94ef187de157a54fc04509d21a743128ef10a6e14cc54f8d898ba21b1c2028fb2953f012c31282e905ce0b3469a8039104601e43f583a7050636243578a9e9de31894274869d05d20b9c65e88b906563bc42d280ff0a4e3bee1f485d09de313a4291852507de3b3610c8566888701142748be7088508ee154823a9d9314cc73dc6290d652e9627482e705d2048445c4443808a13a434e82cd08861bb45d28967126225b44b7865706ee0e9c5bf86d11bba041c87f890699270e9c5bf4ba58aea110c02284e90d3a0ba4173882909122e92221c4431f692dfe5bf86d0980f0b3c6774443a30a120464990cb21690116221869f032639ec0228ad7180d39ee221897b008a06ec48f83a712e607e450286570c0e212c3c98b7917572eac18d4e5b93c643dc4084e4585b61bea6d7c0f51b0931d65a7800d216231d235dc5a9227d110e34f8193008a110c35d8ad705c21a7487a8d6d83c6308235dcad7169e06ec10786bb18c70b840f191a48d770b84877444398c61a7c0c9804515ae443464784cf0d761bb42c58af310962b945bc8d6d064e110c5a8906f1fea23fa6b6cdaf0d691aee37683290d7641d2631c0450d3e064c1708ad718c643ba669c32901ad324e2408ba481af0b847a88f53061607ac06b806298c70b840f1910a984317643f4c0250ba5011634f8193008a1fa45948c0792f23f9c541cb4f14a60eec8f2900c94a72d3c3fe8c7520191fa60229111008a25ec4b1893312e622bc47188750d3e064c1d382cf0fd225d42e18f191096212442887870f26362c782870d018e3cec13881fd139d1fa636381211cf63eca2bec6051df50f862e186051841))) (q (ReplayFast.packedGroup 6 0x360c2718e049b2b14e45514761a1d23f1236fc90d124625cc4a490e91fb90a9e36f8ecd220639ec1538b1f169e436437286e30ffa1d842bf85a30c9a3cf46de81a7201a18142638d950fe2170286cc2a709c60ea45a78b1f1d9a440c73d839921b21b847fc864d0cea0794047800b1e7a36f400790b711aa005c07786051f761e543cb88030eae328286cc57f0b46169c0478f3d201a36f4703c1a7083a131c60b8baf0b811b7e15384e30dbe1b94370867718360ef236fce070d823b348818e7b054e15fc2d385a90dbe1b8c32686771c76290c0478f3d201a36f47e286051b2a1eaa36fc5a9054e1b7c57e83bc98ff253c489893d18fe25e285dc32718d13b3615390bb163e2d3c86c91250c023b3437286e30ffa1d842bf85a30c9a415c52982c5143a36f4679c41d098e33ca766d0d9054e42ec36091190dc219d476651198b4e3b3286cc4e317ce42ee36082a72232436489280fd054e1b7c85d51258d661ad429e832ca177138c892853d2175449619686b5004a475286cc6c11c0e0a9c86c91189c0f35242d186e10a5e381c79a51198dca1b8c3fe85a90cee290c04790571ce238ea86cc4e3054e16cc88c85390d6603f42d486df077a140428189b321b1446684f84e3054e16cc222885910ee229689488a4a2270b3c74d5073928a24644a087a312050a9e27182a70b4e1b9437084b521a641ca881c53d1d55079619381e4a0e70a9c2d39200854f0a9c34086e10b52003c005800d1022414e36090529d370c7455690208f471e8c34b8e8899c327845568ce0854f01f42718e9b0dc21b8c8d983b900e60a9c29e9103225e1402153c57f07320ee415386c1143a43246a18d83009618943b8823717c20da40e68a0115761ea461d90729d373a6c29e86b31fb7138c7ed51038d66138c01285049d37138c74d853921771acc7edc0250a013a6e03e82b511f20aa41578e9b0dca168c22284e30d3a1b0437285a321763f6c17380790c4a1dba7edc04b0c4a1dc47ed82eaa17715fc2718d8305c20b9c03c8ce9080e156c2838f939e720d6a74dcad51d3539ee29c8e7a9f1f138c1988ed49d371b0437285a30afe28740258e9b0c4a08dc3b88d43219207345f08a010f16190c8814e9b943a1b0437285a30afe360e6a19105219128763118a1c913b181c44e47a3883a07e407787a31b053a663398f4a990f10fc2334c478ba617440f6806108211f464a0861312311aee83083ef08cd0e0e3398640835b011407087d100fe16a41dd8143163e411c37589e30d760054173869d06b20d7c2748c47038a0e0c0d68bd7087e185c2fd46bb828616a435d84ef0ac11f4602286170fa12cee00a800d087e19ec46447d181c21f442d38045174a2cec00583b91f262b525ebc32910bd2e96173800d216219ec6434b3b81c21f442d3804500723bec2334a978cf601e421785f68fa3038402289ad13c6185c3e849ad877233da3e8c0450fa242ec0064887925226b44af47d181c201142f9c0390be627dc67b800e8be719e421c85f6869701f403b82e9014d095e25b84bb0bed038607080450fa22cec1a5801505ce1a7460a855904ae01f40cb84bd0d06321c74c8bd686972cec070834b09de13a4443434b808a3a6c59d87d10696050c03b8a970c2e3a6c3e8834b008a2cec03b8f7d07de379a1a5c0450d3a2cec070910f06961b042db86ab17490d2e0228b3b0be62cec1a54e9b8fa203840228f8f0d3613bc27485592226095c03e819706be12f40e286831d35095e006825706be27dc15a861d087e2322889cf8f008a185c86f4f8f8752011430b87d101c20114376869d05d200e488785a51f1e10bc20088551ef9443e2db902308cd029e053835e9f270aac15785f88fa3038402280810fa212dc25d85f70c3e3e4c768869c9f27020403f869b219615647c9510b92f624fc7dd8914a177343c80850558c2e0112623cc47072f017c1cb44619dde1b42070c0e120e2011430b80e12216005482a804513ee1bb441a84e90d66118485d8f7d0bf210fc22c81bf0bad3cde67a892a88c301144fb814300fa0b9c12e835d1e6e18fc376804509d212047a886b50d6600540088f551b1e0cb44fc820503ba118411b510b808a185c070804513ee20d486fc4ef09e200e24fbc46700e627dc2fc5055808a185c07080451e5a42ec2fc80730286415285dc2b50d0541560708ca51e5b3cb436341ad820206b40cc4039807200ec2fd49bf887226fa630cc6100c5407e007800d0d1d3e76162883e9efb17ec2fb82b30d053c7630f82070bf537d680f886e9a8f10bc7584ca38ca225a2643c5f9041207146fa8f9c97af17fc43781c51be92e5e4f1855f223200ec0118493892611b24f8c58b17ad0d364f8869b19461204363834d0ac527c634e89f10d8d119e2fd88f90bed0f8630f843f13f23c72070c0450c2e038427483a90d3a0ba434790230bf617dc1f08eb1040e12d4244868281c3011430b80e120224184022861720a9038602286171efa1bb435a89e31f1e363c070832d05c21a74277846718c245ca233c6170ba6078c2f940e19efa1bb44f18f8f1b1e321c4f180450c2e03846528143172e119c10383a90abe17ec1f7807881c3278c0708f81172e351c03c4f8f808a185c50f854321fe3d542e884051f1d3d5621f8f550ba53df602286171efa404482a9061896a) (q (ReplayFast.packedGroup 6 0x138c4e2856123ae063c01289f6892f19bc2d189ad196e279403a418d86a2168c24b86790cf61fac271869d0abe15848ab8bf1016e46dc811818c8fd7138c34e85a307520ba434784070ba2186c501449786a2125c63584e30b46157c2b08b5923ae063c03a802520c1125e27185a30ac2157c04189ad13c6050c846868f13b6003433c8c4086a31fac1a88497208e3e0433784e3138a475c21f80250bed125e3f584e30d3a19bc2d385a9092e30b421f886f004a02b476a4a8398ba3ca23f5c4e315061fac2af8b6ba0c248ca541c02509c61a743f583510106158405b91b717e22a0c03b4b5989c6157c040807d188a46da588c67b18812b0633d8f4a892f174420384968fd7169c2d48b3b1582030400588110fd6169c2d486d920a52b0633d85a70b522cec1a8808309c61a74588843f158221ba588c4e315052b6e5b9894e958302b405b8f8e9507004c20390ad05d50d461a8866f169e1fac65b9047077601d23f5c5a70b5201d21a8c4e30fd60ea41a84a0389c61a7417083a9080e003c1dd814320d50d46271869d05d226b404185610906050c1a8800f0dca1bc44edc69d112b0b9c15147eb89c6169c2d48b3b0d3a0ba43f580c1054644823f5c4e30d3a0ba404185a90b4e2cec45a83b9159e01e420386f10fa71b1c78c8ff68f87433422a476f8ba20f8620383a90d3a0ba401c43c186ee392a108c20719b5020e1088be501050a9e4bc8929129e0a9c48942118106138c10885a313fa3fc421e843b07c21b7c337869d208e02cc18083c122a51b7e2af848d0ac2017c5ac43e18106168c7f8843b0a5e138c1d489e31171084604184e30c2e1a7410885d1080e125c10b856121aa321c05b85fb00fa0f8476844978b4e16a4643421189c6020c34e861707520ba410843bf87de17da1b5c39b054f43a472942178cf24852108c76f007103062d385a9001d020e15386eb09c6020c060836b0422168c2978ff10826085c4c589910c9e257c1c58605173a2de440c8c3121de24a2108c2a70dd6020c060836b15d208421b5c4e3169e0ea444a836a84230a9c37580c112be131c4c5860512f2107446188f7111243044c88805100e2de432285c30c9e2acc3fa879910322c447458c31127a38e44948eeb1dc23f648e5815d0e21030604184e30182168c2978211042f125c1df42118182168c86140c195d2138c04183a9054e03045a7869d0fa62a0c44a91e504220b3417482e11b7a280c0078035003228e420e83770c0a131c10b86251fb20a0c79e86af034e03bc2808e9b07ee0e942278e330f82136c4e48a750fc5085e27183a9112a2d3c8f2869d05d2003c2638605150610741708a391406040c1669057058a1b7c3f5853d11f23d5c08f86ad0176174417983f715b5030604a8b1117c20b3c10b8fd90c8619244ba895b121e282c20e80ef0f863a6c2c4858d0746276c5928ac101811f8e0778e6101de39f44de8fbe842f2c445f0837720ea013410b853d0c86192444088bb11de25d449282c503f220fc1d183a50fc6367c32c914e8fc70b3c3ff880715761e6438682f3063e2fe405d8ee8842f190c4ba895b1a4a085c48787e312492c462718be70105294e05d8502947322545a791e511a9280e005800f004523e60d481670a05225603f8c1e8f8741bc5d78c168dbf07e401f82250ed61dcc4e487c9063622741cc8a52842f243c4ba895b0f462492041c4e3010603f436f853d0d72085c4fe8ff1218603ec07c81130abe0fbc60e8b53006e375424a848d0cee454a10bc6df010603f429e86b906560a9c37589a116d60f1c44a907506ee085c4a289491282246420e82c503f220fc1cc86e90c9a47ca10bc6df010603f429e86b906560a9c37589a116d60f1c1bb889520ea2dc42a591790c5a464c1fb87c3124625641628fdd098e0e6c7f9883f0f56085c75747c386ee2dc483f84c70736210448f841d089e1f0c3e58abb0f3a1c3432482f111f20bca36fc08301fa1b7c4d190c291f30ddc81090c5214a06940d98a028dbf020c07e82a70dd61b7c4a7891312f20e6c5888c7e8dbf1b7c44ac08301fa268a3fec39b1c751f8e34988948dbf020c07e84e30fc61b7c34e8c5316111b7e04182a701fa012c36f88f90dd2012c27187fd096a157a3fec0fd09c61ff411d48f9a17e138c51c87fd8d5e436c58446df8fc60a9c04180fd0dd6138c36f8b6b11f20ddc34e8dfb0cee19d43fe856118a7050490b47fda0ae210471d47e38096138c3b885b30dbe23e443b88a50ffa111442c87e31ce21e92452c87709c616cc84f844510b2229247cc6df18a6170c88290728aaf004c00a82eb176508ee2ab88f9047528e684f83bd00e628e2041c2a70dd6169c2d486d90106360c4d0853d127a43bc1e34d83934214f42718d830d3a140c067915305d5381e06785049b0714f48779178934314f419489a11a87009435c408389c60a9c375857f0b463814041894f122625e44af81a715f6131c76c85c08107168c271857f1c0a360c15384e30b4e16a436c8d431c0a012c34e82cd185a0da48a9863d047e020c1cd833b0f361e9c7e28d3f1e7a1fac47f82ab015a3b143128f649b0725144a489411c0e240a6a1c5a30afe0a9c3758d830c4a268c86482a70b461bac2bf90d916e2350c5f086430736243c4ba8a0b01de3a6a86ccd831b2a3b3602587709b07) (ReplayFast.packedGroup 6 0x2fc407e8299075a01fc5ef43ad84be07ec0c680fd09c616cc1d68083216e1bc455f43ad89c62be42a34299831a1cfc14c8f8520e90a6639f808303f62fc40c680fd0ab62f343988c1f02de1a8441c87c7239e314c14c886d16790a6660e86a110721f1c8e788311392316c66c874b098e0a64227841d08361c9c1d68a5d19f1316e5f4894498a7063412f81fb0e7e2fc407e88e50781307e07e900d1b7a023c20e84c70c06267c69788388e63097c0fd873f17e2063407e88e51316180c4cf873110712fc639f855b03f6097c0c684e31ff20b84030838122ca0eec5f8860323ca42dc12f81fb1ff20e0403082e122ca0eec8f28dbd098e020c35088390f8e403420e844f183b0fdc7d14bdf8ba2174c5408ae3080e070c81f80768e63257c4bc841d0e612f3612f84e313891cfe0c681fb0e7e097c5e680fd09c63e042af8561090204dc0a080630dba01da5e6c18d03f6156c39f8bcd04be2f7c33a83c101fa38ec52188d5133e20cc5fccabb1c392f7e39f8bcd01061bc40fd86e0979b06340fd80fd04be138c2b0855f0a8e120409b8af914731b74031473f84be156c0c68bf10c062f7c326867518ea340451c8b53001e002c167802b247636f4350883910621f1c40189c914ea473c8068a550e7e04d45e8858917992fc612f818d17be19d4680808e97bf097c0fd8ff9138e020c62048a5831a07ec12f8b4f01fa19dc03e80832366151c37848558e4e0a622adc083031a07ec12f8b4f01fa19dc03e8c410a8f138c8db840f23da174a24bc6090c16297448d41fb8106168c0c685a7088a15fc12f81fb110a23cc4ae8c49131225dc5a78677083a1814263849f089e0fdc24b449f8c0a10743e089ff14ea109c5858e2f0a3219648cc449789c63b548c988551b7e151c24080cf01b2457403c41fb83f6156c24b818d0b4e16a404185a30de20f045ef860909c616cc24f80c1001606aa24fc25f031a19dc45286e2892f020c2d185a90b4e097c0c684e3169e36f4047900d0c121074263899f10721f1c64a90ac83f7125c2ad85a3031a097c0fd83c117be15fc1fb849e97bf21b44af88db167b3d044a0449784be06342d385a90106156c37881fb09c6125c8ea86e2892f19dc71d91bd11a90f0624b894883f716a42d385a30afe2d3c63a80c1001636f4047900d11aa290c01a80190056182420e8c5b0d4a0b3c1e084c7107220c441d809902ba200c53a84270fea144471786590b821a4c0d081fa8ab71b0404185a304be138c56d855b215a0094472455b84be2b6c2d485a70b4615fc0c68083167a12042ad854723263884363802515db05ac501455b84be020c0c6857f0b46169c2d486d915b62cf4240848909c60414576855b07ee1b1c01285d306c2073424f892f1683180c62c455b89c63b5406780d900c635fc2ad4aed89ea24dc4a48aed07ee46f259ecb3d0a8e13d42718dbf1daa0fdc0828aed1682229c46d8955125e25046de8603133e0d8c168828b10622f7c7258a7502ba371406587350e4e19642118426968313d42718dbf1daa0fdc0828aed093f182435088390f8e473c41e870d106227244198abb16e2456424f894512662cc42638ec707360d8c642449f8c121a844188a751072200c3e3841d18b638bc585844f084e028c07a8693093e3e5a576c8b711d625644b989371292023c30784c706c61a94168828b17be392c41c883102ba1f1c53a844f1b8a10646a64adb8b52138c5a78f0907520304151869c916b10740778b1d1cc23284349869709b619642f689e1056f0e944de41fb8c9207ea12fc25f056e063404184e30ac2157c34588b512ba2624302898f0c9e131c2e188f3117e138c4bb841d10ae1914745880516f21f243fa8819089e15f461883f7057e38e48568ed50b823b846f2858d020a3f2a4edc6f116811f4e49b8b7312911b9e6d18ada84bf063427182b70abe1a2c2b088b50fa6138c15b855f0106276c3788aed17e21b9c12f83bc97e3063415b8aed16b303f42e84aed93b6020c3e984e3056e157c2b089e302864234879800d096a31024edc7d309c60adc2af818d13b603f42e89157188a01fc1de86e88fd7180c3f54a0380c61b1c14385d293b70adc3e984e30ac2157c0c689e30286423444a8eff20b642341ab8fb308f6023c8068dbd001a421245accb91e691fee1dc86e88fa7020415b818d01061f4c37891f10dc11f4e04084c909c60adc2af8c4500fa15840c680831daa46dc05587d300f217642e881dd0c551fde0d08e808ab71e948de87f6892f21f44758f4113150d4649b836f13150ade27182b706a200942038b8d092e48448794497816e1a721a8c083031a168c15b849721390ade1a880830b46063479f85470ab60fdc15b895d12ee263c4c4841d0c0a131c58b8856856f020c2d183511e7e151c2ad840f22fa020c2d183511e7e151c2ad8b8d0252063436383611b8e0adc40188390d42267c3f5c60f12b10ade85082d1056e1a922adc4e3215a3b5406c91f486a3020c1a8909d0ab600946868407081e2e347b1813d00c643cc36ec1e10ba5156e0418351031a168c24bc4e3215a1a9441c8803218247348504351916a168c0c6808309c61b0436e83a906a20fdc68684071ec6204400b88270ff62bb43f3435189c63b542808547019e1f4c7fb889500f2156c053418d86a2063424b85a3208e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c2bf85a30d4220ec3fa8cd5106229d44e48833045a0a2c0588969110222ec4ba89871a96361408d86950bca0c6c77580f3204d046e2d18975010625a416784cf0f6502c62bf85a30d4220ec3fa8cd5156620e4401881b10662aec55483b90702077c224822d051611742ac897310ea22bc8f789d5173a15dc3218979075219fc36e8b2d121202c42ea82bd098a156c2e040b188261a8441c8803106629341dc83db0a8e01e40588c0901660cc41b08f4d1cbe316431380470236073415242bd884a1efc38181a1057a170236ec6a110662aec41c881b10761fd42bf85770cfe0e041d48a4d01ca151c2ea86dd098a07f42e0869104ea0f3c75d454787b60f742a346dd88920a2c21287bb0f7e07f438180f10ded19fe32286c70e360d840dc8d568ab308b40ef845d0d4220cc526883114ea15fc6c28d4b151220ec3fa8cd51072200c1d685588bab0b5416986f519d515663508833149a15dc4188a750afe36146a584cf166e2a2441d87f519aa20f4386883910362aec1dc838108920b3c2868559098a194c24e841f0ab71a4413a83cf228915663508833106229d46c284cf107a1c3441d87f5139220e440d8abb149a0b3c28684c50ca6127434883cd063514360728d4b099e2cdc544828b07520b3c28683fb07b6383c2a3c07909f6051417489b68a1b1eec3df870302fe13e61388d6288bb020c2bf86a110761fd466a883114ea20e440185a310e222ac4b189670c86193c4ea8b9d084625b409a845d08f727b428a445d8d4220cc55d869708ba0dd40ae8e4a88bb1914363871b06c206e459a43ada34e2752116c1df0cf608b41d6893b129a0d8c61981ef040e249c1cd8f9c875b08b433d81df0106168c2d485a70afe186461981ef040e08242338b71065e1a948518a971062272453a8ced0d3a117422c80ad01660c6c091839b21e10b2e3298e6e845b077c1dc83810b52169c30c8ba515722a5a0efc0830b4615fc2a082cb03be064c3f58dc70d4220e4418883b0f8e200c53a87f5214208b41b182d106a20eb47258e4d098e02ec27c84f70b82115c319819b007a25cc4868f991b090eb64ac85c32391077e2d385a30b522cec851867b0596020c1d686f10dc60e6415885ff087e0fbc2b28129222a077a1d6c3ad0cf6169c2d185f7085743542e843ad8b4e168c2d48b3b21460b2c01291f50d3a017c1758013016e2d1a165c5a30afe020c16586d90cf61b0482e8c8f213a0b3c7f686a51fce20cc41884cf14ea0254412822c85970ee41c08ab907721b8c16583818d3615644fa90a285971bc416585650d3a0b9c7a9807885970b2c378435192c6254c753896684a3241c74b8b0e83c323e408f41df83c226520cfc3bb0dd106360238236810706342068082828f2c84481413d8cee18f2041c19f027a063427189c51f02157c2b0848104a2468c88b8b071c523b5403180bb028e020c8db807703be1762041c0830286156c514414780fa2d3c0a34251833e41e40c6419f833e04f42718251222e3b546df848104bf40040314251833e09442d485a70106138c12f8c49148638ec46a91db23750cde31385d484bf04f433b819f09c63b546df84890b52169c34e80ad22c5067e2d485a70b4615fc09e8083169e31d462480c100b2002c806803b006a0064794813d169e023c4cf883b156620c453a89c9031a138c2808ed50a7602ec79e8b51182e3c8c26d83e50a1a108c0cf89bc84a304f42718ed515b636fc240917d1dbe47d20fdc0ad054504f60c6840d02790786373893c827b097c0c6813d19da2d6209ec083027a2b5c84e825f027a063420681fb13c60b84271855f0ac23b540a1833700c20e0412881e123850cde0a1867f08f6337c87b8e5b00f21f9c5cb85c30c9e189c470905684a30ee48cf424d849a3be209ec25f031a103409e41e181020634206842b0ba2078412882e720d107ee5f2818c827b138c2b089e3027a07ea12fc33704be020c1a8898e84bf0cdc1d68083031a10342d384e31daa36fc12f8013091a0a6484e425f831a169c12f43ad81060cdc4c783ad06a30d4484d433789c60cdc2d18351031a2b6429d840d1daa02ec2a3455ba01a156c79e45478d4a1b74352883b1566190c8e54351831a10348fd4337831a103476a80bb09c62b6429d85a31bca159423a85470e7e0eb419b89391322252c168836f0ccd0cde42c83510b862dc44cf864f106620c440489c90c6e190c4bc8913129e0cdc4f0435186a2252212fc4e3081a3b5456c853b1bca15940fd825f00ba12344d185d9002a189c0f643ad89c606342068ed515b214ec6f285650e96151c1d6485994a22aec5ad905c875b020c37883ac8e9716a42d3818d0182002c12f848c875b063420683b91dce0eb239fc61916d5151e271818d081a3b5456c853b1bca15942d3854705321cc65fd848c8dbb20ec55991c08ab71a940d3883b15663c8a2a3c4e31572138c0c68ad90a76103476a84159e721b1a1d6cad509c6140476a853b1bca3e4a14ccc570d8d097e02f840903f7138c28084151da906360418299075a06340fd80fd04be138c2a38f810abe158424081370282018c36e88268a8f097c8f2825f01060a640c68a29114a111442c818d03f60eb407e825f01060a645148677194e138c82f8560875b0a6412f8083169e47946808a28853307ec0c6855b0e7e) (q (ReplayFast.packedGroup 6 0x168c1458017169e064c350883114ea20ec3fa8cd5068220f438689c91072200c4198abb1a9625cc43a88af07360b5c873831d0aee0e04332893287030b5c1cd836317320bcc763827101321c7437986590bd10d06844886912922514288851501e603d446e85c705b228aa198c017169e168c04182dd03260a2c2bf896312ce0c464cd894305bf22ac46f887107360b5c3548831139229d4640831d03fa03cc07a88dd084e144432c84d907290b7600b82dd0de242cc74f42dd85ba005c041896b0b4625dc2678b4f129a19dc2bf82df0f4e0c44108892686232d3c4a686770736357c8f5893a85bf29d44e489770a220e6c2098e131e510b7635282df002e168c33b8b4f062225142d1883113920b7218bc3651be50c4600b883114ea19dc2bf8d4b08262a0a16fc083002e0c4416f86a0862318043088e9912390b7e00b8677169e20c44e480831286168c16ec5a7073632040f78f291866048421f40b186d220cc418879d14ea15e4323871b06221ecc28882df05ba02c2188c74f0d2e136c59a8247068102c621086f4804320c453a8d4b2221005e00b8083008a19ec2d385a30c2e23142fc82090ba2428c86a869d152e02dc1984017802e168c041802103260ee41c08be7016100862d180170162020c2bf802112e621d447188af12c625d48f7899f0c0620e441d881b10061fd45ce8251204a0bf64aa8973133e20e440186031e9a07a431383110d8d09462bb84c70afa106c12842b789aa134c6ab836d0df61eec15b8425098a09d438f42b7898e09d438d40218b46005c05880830afe00844cd84cf0c02180c307861112b2248c0efc1e90d4a20c453a918d064a011c1fc40218162005c1768083051615fc0ef89690d4222ec4778987099e20c453a85151a962c2c2bb842308421a844188a7516a203d407989b90e6e1edc01041df8b46005c058828b0afe0adc26786a1106220ec53a87f50a2a352c66a81df0b8603d418b82bc83bf168c00b82b70afe1a844188a7510761fd466a8833149a2a2441c880301620a2c0ef82fc8193108426786a1106229d459b8833149a2a243d982df05ba1bd446e87350f6a03b4010c0c90042269a0efc6a1106229d46a584cf0a2a20cc5268a891072200c0ef831788921a844188a751072206c26782ed231a15dc18b84c50ca639bc3488923057207a4313832511f90c5e26786a1106229d428a80f301ea2d4459b8d4b13721cac39b87bd01920fec70789a685fb133c6a5851501ea077c15ec57712b2106481442b7802e020c2bf89670c9e08b42118421133e237c43888391062200c4e48a7513aa11ec46f88710483136c34b82b71fc908b62138831133d077e50d842119a1046e4a48a1b19a1005e058811b002e2534041896b0b4625dc267867b0b52169c2bf82410a822cec4ae90a3098e1a741cd8c5f122208b4493804d058a077c0cd85c11c6a0f5a116c61b1581077e1728103023e0bf47ab40178162005c300867b0b52169c307861104822b0448d40178162046c33d80830b4616a42d3857f0d4220c441d89c90fea08b44a282410a822cec4aa90a3098e1a742e082cd05ca066c0d3839b002e040c48481df063508b6058811b045a1a844188a750afe19ec6a584131192428c2d485a708ce17fc34e802500e60b94567886f0de20fd423e917c84a31fdc2e0422d8106168c350883b0fea20c44e4867b0b52169c1208b3b12a6428c116869d0166220a120cc330c32082423390a3085e4112116c083128619ec2d185a90b4e15fc22484c70a822cec12885c12146066c34e839b059a0b9418d882b03bf07bc2ff8cdb07de01346df811e82370ee417083810d3902c60ef822d0162263c49d811b0c86262430389270c02168c041819307720e044b58977127626541208047062e2442120c5a30106064c1d48d890b46020c0c988b1104e05147b183310925046e4c4864f0b86020c4b5857f0b4625dc2bb84cf11e622fc44284490516300421081bd149a046c28a87e10fca200c3cc89d50baa07462108423099e39b40fe8eeb0f6a23740108d928237193c26785c31802108421188f3117e221414582cf13da03d407989d511ba26e44038799023609046b141bd8c9e133c2e18c010842108c47988850fba1ffc6688d848237108c77580f311ba26e40de81d11ac502c604185a3045a02c408d82bd12e625d44a289330c060b441b1863309ee392a15ec0830b4608b4058811b099e0af44ce86030c2221f445b898712920d8c35282d1106620f43d98abb0e1a17242e58e6b05e602fc37a875903aa0e6c13842bd816208b404185a30236133c2bf86a1106620e4418883b149a1e744018a750fea2a246a58d85166e335415e8939095224dc09a9097084627b215ec9c90aee0af44c391e712950af62bf8a751b0a152c1d684cf12920d8c16891a11c960f9c2e580bf0df61d4c6e5839b0fa5046e4b18931133622b44a140b1810615fc2d181df089208b41dc8381016218044cd899d0c0621f44758973116e1a942678577106620c441d883d149a2aec4e48a750fea1c3404a8d4b1b0a262c07283a90a1a0b3c2a3849d01e6046c138831b1d7e1c6c1e781b90de9046e1e58b99039a1a342ed40b18106168c116857f0d4220e4418883b100629d43fa8cd5016224c449c8865095224dc4998135084e425c2118f6a8163) (ReplayFast.packedGroup 6 0x9d473485cd0e210a2600b89ad077200844b98c6b0d4a193415782a91072206c27489e300fa0ea415e80792126256487b8c31070e0a240f389228193020c00b824d135a2d3c010896312ce25a48488931133613a44cf864f13c620e440185e908263f1c072864f133e20e440185e9082620c44e4881b10662aec45588df10e201f479882cf063a254c1d2841b1dee1c42010c0830a16032424e802103262d3c84e40b19b960ce2010c54b0106005c064849d055a02c407e91070aea00821c0c5890c0617142e386f701e62d8c2f085588043142c4cf883d0e1a20c44e48839100620cc55d894f05ae180c461888911ee0a2c873839b00420d4c18e8ec314ba143c1c0893c8163142c43888df1156259c4b6894307361a941b48f47051a170c05843cb86d20e6c7a342ad8192090600b83b9156108b62ac82408363163476740c9893a005c0d880fd0192046e03e80810cee329c8a9915f2026417c85185608193020c285849d045a06c40c9801701fa0a2c1e5899f106620c455d89c90236032415681cd23fe07a48fb42ad8102005c2ed8c450abe1a6c85191750dd20ac415681ca8193133c4cf883114ea2cdc4198a4d151220e4401881b0c06170c32788d10c662e7450d83b10ab214542bb80c88237020c285849d045a133c0c9899f106229d459b8833149a2a2441c88031036180c14588d71296170c3278a1b026a156408d85148797133c145887d11d622dc4c389490d4a0b2e41889c91072206c419839b05ae313c18e87b301e603d42e485cb0dee1d944dc8201098a0b2a0deca89079626e20d8c22d093a005c0d88989037a1814303895d0622249a0dec24d13122d3c4c7850b051606f42c68547124e156c3ff8ff48ab724ec49388bf110a2aec2bb82c50c9e0b3c7fa8d0516f237cc6f64547931e0c445cd895c837b093449d8b4f131e170c32788f3117e2214267828b18023d9c0de842312ba2aec18889270a8e26e41678d051ac5151e77589e91fe909361708385049906c624e81b1057b180c307861112b20c4449141b1802e1fec157864d045a2d3c267849d0d4220cc41c8831149a206c53a8a89166e0af42a384cf0d4220c453a8b3710662934544883910362aec1dc8c71169e0a2c1d8855b0b1a16242bb893903620dcc38e455b8d4220e440d83b11006133c4188a75166e20cc5268a890516170c50d85598b1a16e44dc4547851623ac4c3858d0b1215dc38889590622248c286ce6f0c8a37ca15ec49d045a133c350883114ea2cdc4198a4d151220ec3fa89c91072200c1dc80170ff60abc638864d169e0a2c28a851119aa0af428689391dd631ec8b6450d8482425a15ec6a11062272449b82cf1dd61a842bb898710662934544883910362aec14582bd0622248c23dcd051be639ba0d8c9c9036224e2116c08308f6127400b80fd045a16244b5899b0a1a020c4a188e50ba624c40e68a068a1b020c4b5899b1286259c45588df10e225a432784db8d5220e44188803139204d41ca447b810612744b3896b169e42444cd8083169e25a432786a111a220e44a988030bd63774188c6270e3108b6116849d0106259c4b5850b05160c42116c49d0106259c4b5899b169e25a4327822d11be21c44b586a1107220c440189c914ea2754120c4210846090423d449d8102142c249c67b002e33dc22ec2b10182332a1e5cec307590ce61b283d104d20ce21d6d1811d021be41b283d083730d9437c40c18bfe13bc77840178b52169c00b800d0182002c01d81b901060114198c61708cd06e62d485a7002e0034060800b0106446c00b85a70b5206e40478c49018216a42d3800b001a180c0418899133e20e440180350032168c806857f106229d46c280f31a96108c21080f5137a275440889c900560e5471d86c10d8e3ecc36c904e8373005c2d385a9001a0304005803b00b23ca489085a90b4e0304005800d007606e436c86c0837300348204017802e15d41d64017875a005c0dc8083008a0d041988e9f0dd619dc5a785a30afe25e44a7892905ae0e6c16282a70796104c6a587e50f321c3418d831d1abe0f5c0f780e5127a066c2fc8bd706520fe635590028797020c022867711890eb604181b9008a005c1988e9f068224745a789430dd625b41b4867707360b5c69f88a10f510d0630f8e988663020c02286770b52169c2d182b1055a27dc79486410c3a2dda16ec4cf106620c43d98a750b8e352c4178d848373020c2d182dd037215fc00b8b4f0042064a146c96312da250c1b4839b0d4a0b5c1bd8833106220f43ce89c914ea1c341b8833b067a32040db8db90519008614583c10622180c3508833106220ec0108a4d13921fd40199111084610845448cd5072a05a2188c31112c506e600b8b4f0b46020c16e81930cee16a42d381b90c0223942e99153133a0734851869d0d8e0b341b08a5883730cc416e83ad0066020c2bf85a30516005c5a781930d4220c453a883b0fea33541a089c91072206c33b81b912e621d41cd8c8104c6179c12883cb23d624ca1e5c9550c4e293a0dcc033010615fc2d1828b002e2d3c0c986a1106229d441d87f519aa0d044e48833149a2a248f386a10afe15dc4188a751b0a20cc5268a89107a1c344e48abb0cee0a2c1cd82d7190203cc07a81b923d624da0dcc03306c609c46af81b916461c721d6c0830afe))) (q (ReplayFast.packedGroup 6 0x200c41889c9056e29d41218833149a206c01081d109360af418a8316845b2e744ea81ff04590c5e3528833149a20f438688391036126c4188a751d860ec454484cf03623a0475f43158aee0c4e1d88a89099e06c41d1831199ce26e215ec0c10d4a20e440182b709520b3c3178a2a83a32a242678681033e0034005800f011e235401a82cf11a2193c2e18b9d026a275450d81ff03a10ade041896713363fd41a88311123907464f681d0848700cc0178f0d115d03268c082d106c63b1c5b9919d2342392c04d82bf0b92172c4dd40c18182263c064894d073625dc041896b11e622fc44280170042085c03a82432072249c16282b7057a208417ec70d1d7d0af649382c5129a0af417e84c712ba18642fd842f208a1c2486f42fd8d22180430985d112ba102c8be42bd924e0b141cd81ef19021e4c3d58ebe856f0b141cd8017004201d40b7864d0caa194c15b89b903de32043c987ab0553055c1d64243931e25341cd82d7099e23cc45f888512760cbc1b189270aee1c5c162869910b617242e58243139d075e39386f501e63c92060c1d705ae032400b8021042e01d415e81d707361a9441e870d1062272441c881b02de1774627831d03de00c438282b70c9a030436090390db60aa417e891e85531a9441889c9063a03946278031107a1c348c08839103620cc3ce816f099e3b0c15482cb048a0c5c2ef40c18d4a20f4386816f0bba0cbc0608f2f1265030635288311392313c018883d0e1a460441c881b10661e7455d84cf1d860aa416581f5055e245a03ac00b001a01d42f9864d0c3203020ebc2bd01061a9441e870d106229d441c8a7f0192422445188d7128a117416682cf16e21a7481c84ef09e224643d2861103c6075c67a8361061e02ec5af89a683af0b1430882d906260e8c18a821f1b0a09e46e7875b03ad117601080c9002e085c71d816f1296251445188690106422415e86a5107a1c3441889c91072206c23d8ec3063607bc22e9039123207d415b864d0a190ade66584ef056d1176352883113920c6c419883d0e1a3b0c0b788d7114621a453a8abb125a0cbc138891903ea11746d6871c88f705bc4a588a310d220e440d839907461ba4326845d207224643088e6f14ae191430c85d11be60fdc8b8445d82de228c4348839103620cc55d892d0aee0cbc23d8918865f186c65281370532280a15ec0830192250c16b89690736008400b82171132258c45588df10e217743528833107220c441e8abb0f3a206c4e4870d063a0c6c07281ef055e24c436082bd099a13bc1658ccb048a177c36d83178686066c0948198857b07bc041816f115621c434e85b305ca20ac15b864d057a247417ec2c519ea07d47378157062d0af630d881d17b50ade00b8c1b0dd10abe1b189d31abe09ae135833a855b16246a542a9873622ec440892523b233d40fa8316837b0b5c1cd84cf193a36b40de41a98736252a0c2c033005e2d8c45740c9802e008404180c907320eec36086db00ea3f2424d82ad055e0cbc0d482a9030a25aa0d4c04d0a823d5c0d4816713c6040c7ff42af97ce35b486542a98562150419786a5106620e4418883d1576206c4e4870d055e46041548881117625d449289391d863bac79d8f7103ea1c72158c60f0c22246a154c6a5107a1c3419a86bd23020ac443282a9122d0ac6352883d0e1a20e440d804d0562195415f869107ae066c7ab84c7034e2412158c6a5107a1c348c0883b156620c44e488390f8e20cc55d804d19b20ac41628cf507ae055c1b9819b03423d5c4dc8e9d0df10ac68c0891f10c23bac16784f913710abe43888df1156258c4b48e97126224747378ef5059e3bac32a8d050e390ab630d8ffa85533b0c67a864506fd0a26780830901760c948df8906830b25dc49d8a691221046e1678a2a8193032430c87188193032427884ef0d36005c37486790c9a00847aa80250182050c522834a8193005c4f180c90752186463780388193005c37486790c9a008441a80c19452003c6de8c871742131c30d883920ae206c7374021802e020c010804519ee42cc0108017019213a4041804500fa19ec0d68cf70562030437080810dbe149435589f681930204041802109260112010c021002e2ac415a8c40804300840648977023619dc8598c6a8237032408d8017004225dc15484e900fa02040c2424d8026424a08dc0c9002e00844bb84e913c60ea412688268193005c08d867701923102120c87111be25b44a1896906d21a9416b883310620dec3ce89c90c8e374419e411b8106032400b8b110042276c88840c9802e0324120828901fa046a144c017048219dc57e8cf6848303241208289002e0aa604080fd24662bfa144c24109d2032403e8081002e06160418cf70cf60ac406086df0ac23f1c29290ab086a152466d869d208a061408e42418192008400b8945048203f44b989750c06020c4b1899f1072200c4ea81ef173a20ec559881b1066170c8f78f4d05ae31ec3d98a4f126607a406182b90afa0bf2061c875115e238c11a8237064a00f448480c3056d09060408cf70cf61172064c241002e032427489e3075201e4126c9c721ed032600b824d019200844d682890d4a20ec3fa8831139220e4401881b10662aec5a7828b10ea238c45789751266170c8f78603059e17a47a680c70622255426382510836) (q (ReplayFast.packedGroup 6 0x2c4036801701f23c4c84f8c6a81f302c4036801700fe13a40c68fc70a4603e429a84cb182903e6036801709d202c40c68fc700420ea40c2816101f2120a0cfc9591862248a0c6c4e9097212c48698c6a830b10f433c904082c3020c2a4838a8163005c010806d09d2064c0588c1b1561038e15489b88163005c010806d0162061407180fd09d2020c2e992270ba2102c8f641418736067a08ec39b2129038e00b802100da02c42748193186a411a058c06d09d2005c010819301c602c455840e389d2306a058c02100da31ac00b8681031a13a40c9808301621b7c2b08fc70a4a05840a08137086a408c2a481b101c60cbc08e41b185c63052058c02100da31ac00b868109d2064c041843b1cfe2984291915701f602c20c9c00b203d06162748f0304aa0e1c17c89d1030a0b1c347418d80da13a4010801713c620d480f4185877642c4007868e819313a42b040b199da1522036c06d0192005c04180b103260084823866f031904d632486cc816301b40418185019244440eb80832102152c31681df0aea253c26786a5106620c441e8a4d0f3a272453a870d1512090c09a81b105ae0e6c62791811d860c740ff89b90ea202c438e41df92da0a341e5894283af061403680170cde31020e8c1c50415061600b806d019206140dec6752429067e4988def120d06160c280c9128a01b400b82d70d4a20cc4188abb1392313c0f7819f01fa19942e98d2b1265067e3378f811995061603680170192020c010819f0cde03f433285d3244e17445b881cd0802102c352818510662aec36391ed06c213c4178807703ba3a0a0cfc0c900da0084578802523a506368ea802515e1061671d88990016003404784cf003200ac01a86a50c0620cc418883d149a272453a870d026a06c40de84da819303240368017030a19d46204185830a0eec04180c90042290c005800f001a43aa0c2c0c9002e2ac2064c01700da032436086db0699032600b806d1e5a1ba2061c9910c06425a03ac71f0e361bec0eb80f31cc501b60368075213903060f190de80eb01b403a80c10c0633c2060c06d200e020c0368075191e33c40c280c916ad01d603686f10106005c2a585dd0dc21b94326839900ea444412080c10c02183c30880c3110223bc4c88f411295030e01080830732177489186a5106620c441e8abb0f3a27243868f690c8624a457d82d71226313c02381ef055e0a0c192893c81832d5c88886a110662934544883910360ec441e870d030a133c321894f05960afc2ef85bf0d2101d603686f1002e2b1c0108b1f00e901b6060806d0106064c4bb8989131e06343a287910fba1ffc40b8ff5124e030c49d82e1070a077a061c98f1312215c4ae8ff5124e020c4b584cf0362005c01080c3093623cc45f8885059e067c3ec878d018e074432284fd0e39067e24d8017033e074630082bc833f133c2bb82cf0362193c189819e831b020c0c9818d03a1077e0f48f01061202ec19291bf1221074656b893a833f0c6c0ff8310831b020c4c4897712d60b3c8ef40c38d02067c514406d8182020c036896912ea261c352883114ea030c09ac4230559030e04189690d4a20c44e488391006261c301818d18f604d406181ff07462eaa061c4cf106229d40d88839103620cc4c388ef117622044dc872b0dee23b40618f04831b261c301831481870e0416e406d8182020c00b854b031a03f40368875115e258c4a291ef12e6293c16b839b0c06267c4998ba91d9620e441d84d31036200c5598c7b173a27541b681ef0f7607a406182b90afa1a44262842480db0744267806d0c0621f447588b712920e6c16b8a2b0d4a17242e58833106220f4165879d13921c3403582451cc63b0c1a180f3199a04ca036c18500da032635088391036193c1d884cf0b8620c453a8803143604d44ea8833149a2a240ff89ed0ab23612036c6a110662934544883d0e1a20c453a89c91072206c3ce8185099e23ac4a482cb073606c4640806d0caa0afc2ef81f51d86032434885bd12461c4449b81df12b1074643888df1156259c4a1899b0c9e136c036858905bd063606080830042005c0e8887511c622bc4b191ef12e6180c4cf85c3107220ec47088031566247c5ce89d503de07fc322822d0936063449982e1070a07a4780830901760c9448481a7021603ac581418da3de25cc0418963133e19142e188e1123e20cc55d88af11c621d40108017059e031c0c6871c845b1a040cf900c831b020c4b1899f107a1c3441d87f51062272441c881b115e238c43a816f074a2c4c8068b15057203ac0c0890904a22554313818d13c6077424141d1818207441708385045a180c30889230d4a07a441d8f0106122acc05d8325237e2432116c1d10182020c35488391076200c5598289030a020c15086a91072200c4188a7510762acc14484cf1392206c15b85c3143608b215bc08305421aa44198839100620c453a883b15660a24267883d0e1a206c52682ed066a1af4010801711d60adc0d8849b062a0c5c761864506fe3a041e84317870a0b841cc831313f6052c0d2815f028a462c0f49062862b005c32686e907321aa441e870d1edd0a261c282e112ce27546ee81e9051108b632783b10459074606080170042074430086030c1e18444ac8923056e0af64f18cae856f1a040cf808e83a3030400b86a51072) (ReplayFast.packedGroup 6 0x1e361d183a50f4a1e3404747a58f1e405c007800d00160b3c01c8a29002e23a426b8035003200ac352883310621ecc4e48a750b8a171c50889b90dee03cc82547a387460e946ac803914521e3c80b86a5106229d400b88e9001a003c005803b006a00ac02c8f29011e2844393800b001a003c3c79017002e23a401a80190ae636aa3c7c3a7001a003c0058f27007228c4514478d801a003c005803b00b23e6a3b2c03914520034007800b0076016430086030bf6023a39bca110c06135c585841d1796165c39b475b80721a9451446db83f21b445bf884b0d2a3d7a198cf150b2a34220c4c4d70b2a2f6201cc3311b7a0034007800b0076008c0c4846f0072005c474800d001e002c1988dbd0a721d120c4c3310c4636f201cc3311b7a0034005800f202e00e40478657031100e630e80388313405c1988dbd0db60624806800d001e002c01d8023099e20ac29c862308dd1d2e2718cb48db70624806858b06621b3c4258ae51b7a0624806800d001e002c01d80230c4611bc29f8b511e790cc60c4900d0662023c302874b202e162c32b8c390db62baa3a5c00d0016003c00b8873165220a20c4c00d001e002c0c4882b0e960cc6005800d001e00ec198474b808a3dca3a2c56910551cfe3d186931d110626297818888d70e9c16783168313138445c40df8b2a195c51a406d80f601dc03c840d00da017c0308c6117ca176430086270c46023c82b81ed14522b5c0c487a480db01ec03b8079081a38a4806803b006a008c00c80df08d611b429c853b0c0218643138a291e7a023c14a905711d2122c35488391062200c53a8f1f1e1e284421080e901da23644ea806d0bb23fdc91244d989b217243d942319626177c11883d884e713041d383d307ae09cc2ef84c718aa17022f8c5f112f11cde07989ed0bde17b432d8d6a8e6b3d0c16b894e8a4314840ca84668a83258427a8c7d01c215a44ab44cb85c6132c81185408e3314bc194812701b63ab2257c435171605f42578f7c8e2f231473385fa8b5325142d4879310962b2a381c97b0dcf245462f89508dbf239c00b88fa83af138443b85b30d3a075c45c46dd877a22721e1c6570c0a0f0c2c586db8d262f62366c8c50876376c30b8bb5037e08a4623468d92a20b5c34641b986ce06e234cc9990b0a260a347cd750c7517c62f889128d1b16c44cc897b122a33844a846819672266233fc4ef09e200e41028ce28be3266483e85f08ccb2514323c58b0be118ce48989291306257c4bc81a7178a00fc0778e428be71d3408745f1874e1b4c425879315ca17522f0c03f034e1d1c3c987c5021e07c422a8d711bbe039c1ee8cc88bab32247c145cd8b162b2c50c8d4a8b7b32ec00b82dc8b730d741ab818f1de5168e4b1896f0f9a259478a8a190da10b762d182dd12c516c61d38e748b53320488f83208b4f21fc4b845a385ba31922c6cd411901162654d884b0f262c9a2adc45d15c601fc75e4493859e124a2acc999240e1b3a252c7b50f721c9c02a84a504e9151e57983a7046515060ca85228a1b1e9c51e87ab0f262bcc6a88f7a89f32dc45c044db90961e4c75a44d38c4a14bc2708d4f081e101c62585d303ce077403180d3117112765868aad1661120e89d8a9b10961e4c241449386c6361c586448d9f660e2c1ac448396e23dea1d6c93f12a239d45988aad075911ee6838dee88bb14bc2708e5913f910962708500884727f48438526883f14f42738e0687eb2de4572879304fd0f2e2818501019e036420784071472208a1dec7c114ea3c821d6c3631bde3cdc905891487170ba444a438186e62c6c5cc436d89ea14f473c8b0086a3105c20d89ba869b36d4691432f8b961eca18bc3771c3d0c567dd878f237d0c4e30f86b48623418424642f98d360fd216fc5b1002e16da14ac01705290b7626884cf12e10b2e27284e71045049e06e83290a7a3e3409342bd8d261e8a15bc1f913e50ab609286170bae078c86f869d17c63ff475883ef137e0aa62af8de7221d0a9e690832706560a360708c78851315a44b7427f8c0a22d2128c96f12f62c046a18d4e848b254449f850b06c60e6c10b415b922a069c47d88c7111a091456b895115f61b5c62f87930b1216343d585df07a626e40ad83ac848b2b5c73a424184021d943b486f700de13642c4841f0a2108b630b90111995085e88589150f261eac61d41dfa44e077c25c85f10d0a1a2c8b441df8c7618f41f7868b2212186c2ec81c11086408c276904483af1a6c6db41b18f263d1201bc5230a4e16ac2d680b3006e2d4c33b887a82eb19d4337844081f309fc8094083802e020a064c1751bf1020e2d084351ef901b6007800b001a2042010c67b0dc1005e03680170106011407c9047035a008474980c9010601b40d68021002e011407c90470cde0ef47c081b10c3a17e40c291b08363020c0368017008a03e43378f81004206c421f8f290bee3b5c0c2c1c50c7903e600b806d0106011430b8b6b15fe077c041806d008a185c0d680f903ae1a6c86f8ae716ae190c4a7818512520b5c1cd8bd7058a24f41b1883f1fe6216c0f789d683bf005c03681b1010601b4022861703ae13bc2788f5483af020c03680450c2e2dac00b855e8363020c0d682170089063630f8b4a830b253c1cd82a682c30fbc21f40f9965201b2058c96312861f34783924680db)))) (q (q (ReplayFast.packedGroup 6 0x10d43c58ab31d3a2aec3d487f5028222b446b88a31282240c46681a7002e09cc4a848ad8282193445684290dd616b43728399002e342c464cabb0f5237bc45dc569121522b63c18a3d0b62270c66141419262250c1b18141157a30f22acc4d30c4a10ec2e981e9039a40f41c080771f2a07bc1148313197a147c375850b0d3a1e3416680b70b62158427cc8bb157623242ac88ad09f115662b4890b0ab224d2466c9470ad2250a464cb011986254245dc7911d6a348245cd02f0be922d617290231d0922c623b871c8ff73a7c6158197119a0b7a3a2c7450ff522b62c28964914b255c268895291432484268891c9133241c268890a912b25ec26b898488f716c44a28909126611ec5794883926a134449848818742251a05cc0b900ed1cc62b2856109661cc243ec6e3032e1b8243dc95105a224fa439ce0b12fd21be299861d086a270425d845290c31a7416688510e1a213c3fa893f1262219444f88d300021edc649890103de069c50b8273125d217e48c8d3312490e7e1ce839f06ca402a42cc3a11c16341c15d40e387361e4c3d58b1301c5215e29984351546012400748559266331c2c58017127d11be3758d8e866303bc198400f801e11bc291852900fe3de23dfc6130f7d20fe912906119fd20d60cb82de905f0b8c415c2e500ed1d163c9874490530b1415b40d181a201da413c4131f35208e2e886b5065a363438b8c470872435240ec7090701205e3098c3090231bac3ffc6e50dc643843fec4bb05bd1fee6ee8eb48fef259c483804512ca3a5c0d387e7165225ba3f3c58515851f4e7da92248f7f30c442289c28f77185c7da92268f6f187c7ca47b585d201da1e5c01519c50b2e3da82ed0ba2103c16589990f4a388457686c685970b2c3db83cb12291ede4a8836f0ba607343da892b1346258416882f10f1229fc7c447b5859617442e9840f080e079c0ee80d380c601dc069850285970b2c57384e305da1e962e885d3244a210c3c7ccff096a18f2399c73309c60b2c12e85d107fe33fc617473387521a742e882e9080e01da215d011085617ea314c3810d3912363d583790af61be21ffc63d096a18fa1d6c73315e50e0627684eb00ed048e29e832901b6048a18ac43d04ae3fc2153c25116710a3621d904482b70b14309800c824b18a40ad896f0a721ae4092893f02b625bc29c84d312f60cac48a80ef075a0a348c98e2108120ffc05d8de5062a0e64246428d834e25ec07782cf118e22344c28cbf178a1f743f28ae50ada2aec3cc870d0fe2398c775838120a1056e27a82a709ea04940ad804501c2217c63c415b89ea2e1c2de8cbf051904960928d9512dd04961938b8712f613d4267878f197e049442f815a8f1f0c9c5c3897b099e2b5c3c78703008e1dc2146c4f5051a1e8e0228d1e888f14fc023862921322a3c0098b2b00fe111c237428d89ea217c3c78569051a26123c7c85f170e2b5c381478d85d23ea23b2cb8700950f161ae8357031e0f123adc6570da91d164258e0a8e832b24334866b87760ee4005466995921b9456785ef8b5a002a0ecc92f03b224ca2acc2cf170914862c888548a1f15644c544ef8b8a34da11dc28300fa08ea265c4e709ca01dc19bc40d066d12b61048b050bf1114e29385210a45105e2e985d103d6103c03142378d3a21dc11b42c1922a1944487427f8c3208e612b8466846f132c34d82e321b9082e27884ef00ed05fe2958525086a152203dc00b0d7632ca03cc4d702fd01de03b807b00f2002a0fbc2d7128907ce32685fb03de2dfa0d5c1bf0415064e7888a191e2905fe2ca8aef1e21023e01780311f7d01b631389a280b3184c53f87c716ce28ec229403b8d120f6201ad09f0dc612ec372402b8ad2258a011c90d1692256200cc52f086a18745e0800f895a11ba006cbbf1ace35c2005c00b001a003c01d802320ae0064047876510de37d432686191b7a1d6c41c881b1861006601c8a290046415c3058059202e1aa441e870d1062272451e883910060034007800b007600d400c802b16a607e41d381f106423ad434a82db15e601b436885ed0afe143c0c0866b201a26e439085290dee1d0420b80f71b7a14b441582bb0582358a036cadd0cd2128c2f74059802e23a4007800d00161d1402c878d1485010e41889c903f220e4401860b0bd61a5418f831b02fe17142f781f314ea29fc5e880ef01e6237437a804303ed0166007800b001a008c82b80391452182c354883114ea01b46de82a3002e23a479081090d39008e006800f001600ec02c8f9b011e00e451486a50bba008c01c8a290d4a20ec3fa800d001e002c3d1882b00762d4c8068109141a42dc53887a4804720c44e4802303263cec0fe81ff162a29d43c79017001e0034005801711d200d400c8eeb01e6237478f4023801a003c00588d503d21e8c41580231fd620a2011c059001a003c005803b1f36023c46a81e90f4620ac01c8a29006a006435e86a5107220c440189c914ea008c3008627035636f469a8fd71e7a09fc540900c804720f438688d503d20034007800b0326008c02c8239046e0c9415c82bb1e791e3600b800d001e002c43941938f1a403401c8a29001a003c005803b16a61a9441d87f50f4620ac0848a71141a064c3d2cf3d1eda36f23d1c78f202e005c7b9478d801e003400587a310521e343fe8ad711a9) (q (ReplayFast.packedGroup 6 0x1140b680830c3e19fc00b80e120720ba434e82eb016e0a64398416d802e02c4041823d008a03842d8816d0c2e071c000870921be3a145f1904507de10e415441c7929624644a086511dca211440b416d8162020c11e801701c243940228617055a1c2488490df1d0a157c25b90d4810708f4022801701c22f5c90585b10106000448c90e50182214416282fc810708f4022861d09d2020c4e041639286240c1f9894481833b948a340b1816213c411e80450d3a02dc2b285611a1a35a2058c23d008a0a1c00b80e10c2e02c460c8a030d8e174c34e80c118ad02c611e80450c2e0a1c00b80e1071e0efc00a80b104ae40442af856303de071c85c84e902c605942d8830f21ca00042d440b1847a011414383bf0c2e02c49078c148163005c11e8287008a0efc30b8f7d08260e3c070816d0abe3294266869b026e002c25681e30b6202c40008e77240a240a0b6c287047a01141df80150c2e105400b8f7d082603842bf82df1116379c0c581370bea13340b6822d0b621c0c05880bb217233ec3694415802a08f40228617002e05942b185d3111606fc2fa822c877f185c03b90df1bce157c11c825708760b7a1c7c23d008a185c13982e921be379c2af825705bd0ba630b8ae6850f08f4022801705d20a1c24a8d6886230c9c4d242e9847a4152143c287077e0c42151c43b0bed0a1e25a868323fa01f435d423d8d8e08f48c982e91daa1b0435585db050b05ac1438307071d08f617486c1002e44bc5c68e21189604a429e86ab0d5e14e4025840f05461b1c013816521520e3c1438285047a2da476d913b0f010a8e2718407081e338c501869d038e04ec15142e995ae16dc297853d1f7a3b5420a801105d116de2718fbd0a010ba62718017028a0ba44f18e95111616dc61a80a68b730cac18940218dca2b1c01083bb001515de3ef85c089db363c48542fb89c213a427684eb07021a6c37582fb0aee25bc4b2893112ce0b3c3a245778d360e0427584ed09d2138437582fb1a4215a449a897d0a8331cc49042fb9a42185c2e990b917ea19342a086170ba642e45fa864d05f615a449083a71426205a17dc6170ba60734497891b059e0b141d38ff300020d8417d89408a83254c4b2891d102e2114705451d8c8625fa251c25d07fd120e32b8c928887177448b893f1b4a0e9c36d42fb8c2e174c85c81c10b722fd207fc2cf074e3fca006c4e909c20d34007844300b603fc00685d281ff138422180ff09d213b427581cd21720bec30090750bf6147461442fb9a420bec4838ca30906247217dc2fb0ad2194448589210907205c9118a9888f335744c544719bde357c47f444389c213a422183930d81110e27084e9069910b688e891287271bac1a6438ba2a60e02180c6750cee002a17dc7bb12d100361c084e1001a43f405741df926e245c47a8938801b138427486170c02016c007814101fe003445d890681ff15044a9400d834e3664263800d124224ac3f38924801b131c162881710322b443e2800c80b7003c0c0861701fe01140ef86c10dd61aac11781fb070213ac276805b2212176442183ff0c7a122c342805f00fa0ad40a484bd23e9016e1c08dff185e0a6402d422f8d1637fc72b863a83f7148c2938195112622f42da41df81fe060456b86c10dd61ab435581df015e0e0434e85230a4e0b947a440ff83021384360869d0dd6353c30b840708ba02cc18081c901fe18fc31e807d171d060600785d3045e004c29784e10d721a7417d81c303f60e2c71087a4802717442e9922722122b5c6fe400f8c4a3e540078013030208be2e985d1080a0fac3e9401389d600540098533085a148c29381950885060626982730c4a3e543fb84d30c4a3e541398045001e06ec0a084eb07b61eec0c086971132134444188a510f222cc47384c7034e15dc11787490f121fcc5968b850b8203940e6857f1aca175a117c64f0c0a13442e18803101634bc32289d508361c6c1c98d57036e11e20c0c6251f2a134c13980450376060468588bb018a34b427d4181949a1fbc3ec874d0faa206c3128f9509a609cc02281bb0f7605042b488791166239c4858957126a193c59681a7098e18142be85c11a5e15dc25181811d01050627c8966801f0504007807682831894573400f8c4a3e5413987650f1a0504269804509da003c91387bb19fa2dc423887ab045e1e0c466839b023a23242e188830e5911c63c3822f91a222b2007c2730eca050426980450c4a3e545c3853308e2174c2e8822f244a102c6ba800e88e3134c76486eb0b6220b4022853316e2120c3dd8fe301ca212c42788510a4a149c5bc87f50e1a15fc209909519de224423888988ecb18947ca8771064e1d920a0c6251f2a134c67e81408fef1fdc4b4482d9d921bac092478d8c4a1e3457380768f7715a44bf44f98ad225f2139c2730f1a13e481e80768ab3081450b44f984e61d0456b84d30c4a3e5400a84eb087617dc43785fb1e3a156427c47418dd61d022acc7bb080a2a7a27cc8b90d0601fc41642738c4a3e54269850b04e617ec4628f1d13f207bc1c0886f244e40e445c8b710a4614ac5fd80770ba640fc05981cd200a30542d884f884e7134c3128f950ba607340f4855917ea05045b8864d207a0e0413988ad170a24b41cd88d1002e330c43089c291a32dc45c28d0a915b24044e9890284e7) (ReplayFast.packedGroup 6 0x9ee35e84a505b624ec480891711a62194162861105921aa41cd883d0e1a2c8413d856d06fd129649a82db1276245c00b822d0592240216dc32d05b6218c49988b9127e229432684a5126a35dc60a800102b230b420f45e1800206b40ac44a5865a0b6c48b8863126622e449f88a512021974252892f0bba219444f86131c16131c2f0884a9173005c49a87290a5e303a431c901094a24bc4318017126a135c2c088b5834e22b6263857690c72404323893e894b187443186b90d6a24c429989330c8e24fc2ba86eb12790b6e16d8931008a342a16dc917065a24dc0fc890111a6219444f8853125e183401f873f126614bc212845d01ca0b145b3876b14fe272479987ad06420c7c25283a305b60b641a848a592021b2c11689171fa61b42221c937122e1b2c303844291332dec449d10d074e44ec7f1884b0c861e4c5bc898724622492448c7171c79110e22189368cb7196c69d42b5856a44ca2f7cd110855165e0f78bf481db135c2cb80ed0a2916ae2d585ee9107135c4da407380e617f243bc5a50b42002a197c2d9065d21be43785270a4603ec11c486f93620e0241ac59f1f4120ae30d82948ff70b3c1db47e99fde1fea3e8c4b310691aee0e3866597ae040a252c3a5033a0f5a0b4c53d1f7105663f4895102b205a20b1c181085505660b189430af215b40ac815f02ba253c4a384e301061a7409082cd105e16c44968d8707a5099e29c8cd682d305a44a086bb02c62f944a1416982c6250c35d84c702d220ac25281c70a7a199440586bb08921f4452b865f0c9a21a446b88a313721be430b872917ea174c1338329102706fc0f6466588921aec0b18943094a071c48c82c50ff21c3440944a59056058c4a18903094a134c33244a5898e112443488d7114624643e88a57007e197c43787f90f96202c22a84a507f921be01f82c5034e1d343ba870d02223e245908fb705de1afc1bf482b82c6250c0b484c708921aec43488d71146206440f88210f8a1fd4386880b1d0220ac48181a70b8215fc2c2858b128e25142978d4f1c063fc41fb8f4f08261f44227482b8892204e35d81631286071c36585b1020624b41e88eed06c21b1c4a74169889219740b487d114ae205432e858f14f505a62c784c70d76071c2698903128a069c7ae8fa682c71aec27a856902d2251c041816309f5202e2c88e4089f7185c913416d8c3a13a40b641638d761874041801712a213d43638c2111ca0d8427d82732416058a27dc92d039a005c4a88919058a03fa086c6171a59016601f8a7f00b2344c7c4409189f60244086459d8b3a2a4235dc6bb128601142b489468d771aec4a4880b15d2246430381f91282040c481803f0e7e069c5b389450ee6204c625480b92921aec48c892d0fd231cc4a847e9802e251c3f486eb10151fa600b89470d82202a35dc6bb09a6251235dc6bb0656240c32381a712a2005c4a384d70b0215dc2b584c7129e25043758a1c8d77189453c894518d2214c28587e9002e1bac4a38fd90d751fa64a887e9105521865d78f20908b28247f8482d87ee1092415c6471205208e9128c208fdf14f435c47e986561fa43f786eb18d11fa63f48947101715ac4a747f792823c844a247ef92a21fa44a389491c16212c572800f128a3c8490589408fd30cac00b80450a7a42f43f3c53d0d8e464c71082850fd11f7e4d08044894f1a542f2831e8527129c14987268fb320bc18747d59fd6078c06a47698ed208023e9c6eb0dc51ed606a869c88f71b2c23d45a98b52266201bc017006d047608e89488f4b1a5471143478a160d1a3c6c017151513ae3238b38849b13ac126434b827e0d2a0e5c2e303950c4617183108f132eec20f44e78cde18ea0a4c4e51b6d0356272814880ef035403b4139827201da09fc13f00ed033e0678076819b033403b4145828a01da05bc0b700ed02b60568076816702cc03b414989ce01da055c0ab00ed025e04b8076802300440a44431886214d4294438b8a52149c2d685ab07151e162cb8dae8d33260c2c089788a1f1a642874781883e1a7235dc4d70b020d1c57287f10e661aec4af47338b02131c2e0856b02010b2e39982ca8e8b2484613897c8e630b744c1913512263b4c4bc4717874e2662381c9730c0e247a080c1a7122502d605a81008d7715ac4ab411f81b214f408f4347a31a145458583468d5b25e4225c973089625120e5c1e303951a0e64c896c8cff21dc5d980768cfb16144904479931619f45be84788beb30542d9882a8bb71bb450f45b78dda3632042ce99010916a632b907d12f2257c51f8c3917d904ee09d807685970b2c49f441f85ce1ed2042c00b0ce20212172d0432081061e2078498824716545a28f108207036c194853d009a049c5d18123030e107c38c810305ca103c747902d0619107e09183290a7a2e8c0c3841f2062040a278ce09109506c60d88f3a895b2df455244158e5a2d521f9ca1f21fe185c6c7853d0f0a208c687842a877f1bac359438f8c3a05b217ecf4506ee32aa175c18101050ba600a843b0e2d0ab630e81f3886a07cc56242a9832e27da143c0db1d4508f663b88910afe104c7f8422d874e24fa0e3c53d06563b8a0b6c86f1589038617188b48163243c4b48d5b1271020e0588083047a011400b80e102da13a43db86170d3a099483d85d30386311a0b6c0b1047a))) (q (ReplayFast.packedGroup 6 0x15bc4c841158426020c00c80230ad2255c31183a7059e2dfc3a281ef0bf60ab420985cd12e102a621a84af1efa045412b8430806b1c0c7a64019806a264c00c901c80af1bb450e401992de264c0118083003226342e180a900ae24aa054c993004626342e18ae9131a181c7b0896080af0494269896112f6225465f89e6803325bc30b8083004602a444a84d314f224ac08f826500ae006448a40a98152049426981c712c225ec65f88b512290066270801912c2184c61880b1103d02a649580a914f2138408f8ad704ca015c2d889150032394c4b080b10f5d047e2708a790a5e0cb41c7804d0ba20c5408f81130a05047e20789fd0b6a062c08f8a02815326144bd8cbf01522f9449f82cf12f624ac16288fb111a231c4b0842b0c2630c40f788190ada2b443c98ae5043e3bac71781cf03a601d2054cad70cca1b9a01ac17d1a3d008e01a802317ca0a1c054843d802e36d218cc08100fa0b7c4d6428781520b0487140a9858202a400b8083133102a6054803500460b04143864d118a10cc5f28d21186e0aa43e940a9804600d45f2834c806b1934011803501520c64803843d0c9a0a1c011803501520c6400b86b512be1a6426388c5082614443f087c70d0e325a35ac0a9002e1fba25bc95f0d32244c08088ac887b1934011803501520c6400b900709ae14744c14319986e1f4c0cb82df096e2312103c955169224220dfcc431692242a058c03f0c26069c2638ab30f9204446b880bb165d02a61608961015224ac30980b1006a25ec2638023050e19340df89150a7a1acc3768083112a32fc46284130ba21ec428841bf806a0b0426381a701c605f6041910c815302c41608961006a131c01181c7122a069c07180830151038e4bd8895197e15da058c2c10162020c69040b1806a008c2ed86ed07e6150a054c2c1221901ce58c897a806b008c16082870c9a00d453c80a9010601cc69040a9804600d41438ea114f21bb404ac017069900d601182870c9a00d41c085f9037e2ed201ac03500460a1c32680950d9a17e204ac023050e19341519045118900d6143817d012a008c32682a30bf200d44fe85ab1502081c417832c806b14bc0be84e100460a1c32682a3226e05642fc81ef0162005c04a80350ca619540728c4b0152081407181a91b9224a20d4c39b05ae44b418c40e39196217444b88ff07360b5c16280e3063105f616080b1203a00d2058c09500460b04143864d00e602c448a4073877e1bac61b87d310fa2b2428f80728163003c6ed88c5125617e44b0841303de184c01f84c708aa28845b3409580460a1c32682a306560ca429b809501060efc46285f9087a1b34058807d1a2102c62da800b13fa08248d640958a6e008c2ed864d004605f4195804d06520a1c15188c50bf210f436684e103c203ec39291ac806b0b041438993002e00d429b83bf012900d616089930046193448780b1127206a44c887d30e8200d41cc8def02b106a600b88a88163243c0118327124a0b1401a82bb0b2e06a201ac2c11326005c3d787f5006a02564548990806b0b044c980230c9a1bac61b8d910afe41ba011c2c1050e19344688095119a1bac3e986b50732008c32787bb006a352443181590f3e0c9c05840358046193c4ba80230c9e0b04468801712fe025446682870dd61acc4398539006921ce16088d10046193c3dd8a0b002e25fc26b890f0c9a02544668c370afe34942bb47bb80460b044688095050e233437586b3002e14f43dd40238582234404a88cd050e1bac359801712fa008c29e80358ad223d2011c2c111a2025414388cd0dd61acc32687d3073230dc2bf86b510fa24344398ad7064e00d449182df1ca614cc3d787f5004521ce48682c111a2005c4be864d012a23343e983990dd612a44398863111e25ca439c4a9058223443268287012a2334375890d0d661f4c1cc8c370afe056484a8d5b0f5e259c3fa853911d9025616080948fdf190c454459785c2207434e42c18d960a1c2cb82c10fde328c29e86ed0d651fbe27a86510b2e2d5a160c6cb05821b2c2cb86ed0ca2264414385751946352432389748b2f1944365808311f2165c1608873074e2144323870d12ea394c26989248b2f020c46a86cb22760a1c47c85850c9a1fbc1948d77059e165c5c048f99946020c2b488d58ca225fa143c2870c2e44ea143c287165223523cfc79f0c9e23e45c9836312711e7e32789250f3e243a47cc64f218d23d6868896691db008c327906e911f223c5e248e9926a24045e28b6f13c11eee32787bb21a123861b18ff291ab185c46842878c2e2352093c3290a7a049c14348d5a276233404ac8d1002e025432788a891a336644c648cd9316193c4c842e9a40e262a0c6c61705d102de29791150a5e02dc6da81ad02b201144648000816f1af46da818d222a36d40d6804509d20d0460a88770ac241ec81e80b6831b0114376818c9193305441780e1091210ec01282f8917b180c5e445258d361402186c5250619089e0658003044d22ee5d881ac8b3319742cc8b9e903b185c40e48b983de33f411145ad914a16b454648a58faa1ca628385ad881e45f2292c9ab105d01c6030807084ff367429a80fb04fe148a0f0c537143e1ca429285ad0b561b645fa869d0d9a082405681e090c71b8437183b90b551296579893e84f7129413d856b1279) (q (ReplayFast.packedGroup 6 0x1d543af877f0f66075414b80a502f504ce536801f06de190c160879d15760b4409a874f0eee0a5c09982f282f706cc6d841338af61e7416884f7017e1ecc099817b218a42941ef826e88130dbc230864905822aec2b7857312de21c4455871f029e30f42b982c10f3a0b442048478852f0dbc168833d1af20a5c7244461957611841688a2505823d02230c39b08c111e615487b288c31af40f68017213a1e74862823f0c7a18fc33a8cff181910c645f8885137510262a984dd036635e2154c2790eba391a0f6c1ed002e0cc4039862517f107b62b581ed0d7a0d34297853d1fd21d84485425784ae0aa20f6cabb1c3a0cc4160879d15760dbc168861703da190c32482f311521af41a68149003a02ec0ae85090a061c8c380840f01aa1dfc3aa818b035e462411f809b067605ec2b5813287bf01ac09943d59916140a198c79d074242940a982d106e20b041b78abb218a0bcc00e87230ebe28040d9814f03a90b0616082db8ad61b7a160c2c111be0b6c479808b01120dbc1d083d50f4e28f419880bb09250cc66258acb11c50b6e16088df1576280460681cd07ee10342e986010d4620e43e38e54858315bc36f806700ca013c3ce8abb06de0b441d782f3218a429405f84f702661ecc3aa877d04dd09f600b88b284a30f7c6cb41ed802e0a540f6807284773adc00541ed8c4a0a520f5c4090ccd056e0ad906512c2420c5f289a3052a1a020add0651332265c30790e303da24fc0f5860f0d4220e43e38a7f1036131c0e681e912560b14618815b043e193448a81ef0d02420c06d84490c76121c76a8d6f21aa0fdc012897b089e17f420e898c83db265c3508833157626641bb922d03d73084340414d859a26ba09cc4811b4d03e600a818a80bb308407c805d022b138c34e81c3015a388202ec52f00ba1b045748c21244a121c07c843f0a7a056424084e3002e04540f6868d029a09ec0f581e3027107b60ee81e70273018c09d8b08822b3084912848701f2005c44582df04fa18f434286171d4217ec894822906590176574853d0096056461092250902121c27184f5002e1bb435786ab106e47b434e8a030d8e222c16681c308e6017431e81ed0c9a08ec0f78115048a094208ac5b121f102a608a80c100e60b6c0a68159035a02a41a64115818201240548073022a0b0409c8045035a0cc40ac85b11386212c42887930e1a2ccc1b486430ab904e608a80a90182012409c88990663188c257413980e6045416080a9018204e44c189790662244a09cc073022a04e428e85951fcd04e608a807301822bcc4258ae50c8625a44878b5d12e9045631180a9022a08bc1a68d6d0861047e6548962822b188c2e985d103d6078c08a840b00c61004838811f1ea204e454e411f815201140398db508f104560228cff216903060548623023e03045eb80450ba61744205840119a6062c912827d010233fa060c0a90b6e02a408f8623008a174c2e88843081610040c540a98c4601cc0608461096a14fc2ad80a908860454491867d1142301c4924115889204542da40a99712188c05445b592620e9c1678c73055a259a2adc32d171114fe2308cbf00e6188c06084b508922bcc428870d0a7e24741d382c51d7d14fe2b48921022a24d225ac5d3108617443c7863e893f188c53744618bc203063118ad70182239404140c18c46174c3118c6f15ae188c1659219105e078c0398ad702b218a42d880c1109621443c9870d248e15a475f82c512410b2e2e992250ba233fc2058401010209f40c5407380e6188c00c8ae90ba611841658ad7106e3482165c92b00e6188c23082c50ba607342e8840b127e3ed40ac887b059511860398ae9210510c6105869c871f230406a422f9a8e20ba0e9c91512f632fc44a84eb0dce2b5c4cc4195803213ec0ca418189f6020a039c92b03a624544b0803f030208bc3e587750c2601cc30b88b9085508be0e9891512c206044bd892b0c26131c44e8d71021a2632039c0731319074e1178103125606044b0897b11f6223400c8613098e074c4c681f9083a0e3c2ec8c2107ee32fc24f844e871f24ac1628613039a210c10f863d15a2193440c8c3083a7006411781030a7a074a153c4e50a06140406c8bee845f060400c8195002606540fdc6ed07e506563d1896e8027185c0094181809a0654117896f0e3214dc153899900321b040c08fdb03f50b2e2d888e0854f01340ca822f12de1c6487282a7032a08bc4b784e10a6e063489b42a7832a08bc4b7850b054e353c625828782261172117c4f500320a1c69041fb8302185c11782fb03f50a1e0d68045119243920cac1950032016c8414195922a2584495819508260a1c4c681f9059624ac4c6860d007e131c22a85d90f96073456942cb850e0af60ca855b18950a1e2978a1f0032016c376419589c214bc7f88527032a3af462541d38c2e0b2a0c7c4070f0101ce4bd82bd12f603bc20e81f9163a3a343f286950f3201ca008c18f0021062e31e863f096a122a0bec64d05821a3c2fb411f82fa13d408f81d30032008c905889317ae062a0e9c53f130601140d68bd717aa43ea0c5c643074e24e4230892482fb015c647411f823e190c90c8019023e13440118889118623dc49e82cf0e2e1b44425884910a21e1c3c98d8b0e5e20943868271018e2c542e58cf1055a25e407989ce823f) (ReplayFast.packedGroup 6 0x38c46784d3026504960898087026623ca089c0e3119e044c81c88d28227088409288e3022623dc04388f301c6233c04483a72042444c3d487a701de0cc451e88cb11ae3c440e381aa824b044c47b80e3119e021c479861f024a292c46982cf03b60ddc3d5856b0f0e239c2ba84e907aa237a092c8f7010e23cc29781e482270884044808d044e238c08985c1024a1fe2113c0e3119e021c00788f28443038c467808711e6187c044808d11f61b7c16d88f70dd616e446582271a92238c09cc11309ae15da043c13900d2019c032804f00a2021c2508603044223bc4cf883910360ec432691a90c790886032806700a201a402780870942180c09c81ef01160234327829b13a9021e04388db0c1e038c46786a310721f1c30d8d2d1ca9021e07188cf2072234c043808917ca237c11088cb0d4a031455a422181c6233c09c820504420e04122c43504fd06566878380827304e40ca40278a0e103c20380270fb106560ca88db010e023435288390f8e0914209860f08a909160ca88db1bae15fc35288390f8e20ec559869f01c6233c034806700ca013c0288f9b0942182472a83f7048a237c2b488e7052a1742122c8e3010e02245ee81090a62141c71888ca832b065447580e3119e285c110c13911c5079e2658ad8832b180c045808d032a267c1cc83a7107220ec47d881b0fea1a4432686e90afe33520e9c62703d20c2457b882e832b1a8c553918082f7160466a41399bae044e2c0858b0dbd038e08988f300ca019c0288069009e038c250860b0d4220e453f806500ce0144034804f01c6128408988f30c1605ea089c0e3022604ce46f80450ad2239a089c22111b6074c47b806500ce0144034804f01c6128408988e70dbe020c27186570f7e235c36381391f65044e11088db00ca019c0288069009e038c25081d311ee084c089810311961b7447184e101621ebc09986c68227234c0f3822111b60194033805100d2013c07184a10c0e044c47183bd239d044e29e822111b60194033805100d2013c07184a103a623dc3038087011a13840ca8e5508aa0fdc2098dd50a4e044c35b8c730dd623ea0f3c22111b60194033805100d2013c07184a10c0e021c04488cb0dba238c297842503ce11743e580e50be508860e988f7044223ec37586df143a089e2b488de8443084c365821795d202a20e9c1d300ca019c0288069009e038c25086070116023440c86910cae0b6a0e9c06500ce0144034804f01c6128430381d283cf395441691ce83b70ddc50a41958f961dd40ca41d395a20656032806700a201a402780e3094205ee04580872299038e0e981cd01c6022c043808d032a236c0bd88f30c2e008c30981db044207bc2fd841320b20ec20bdc19511b618540e981cd02f5076e91183b0832b074c0e6821317ca076c0ca88f283b7237c05486cb0ad21b7a0d5c1ad11cd04ce1b08a14824b1c340ed40e383ce04cc47b81ab01c6085c46f841700be049450a91810ad60da41cc88e722e6235a10bc1330aea23da0f3c13311ee184c46d8be503cb15d446f41db874e46020d5c1ab03a7038c2e941ab839a04cc47b88d3011602241bb83d91a3a1eaa0cac61102f71a8c5198d9a8267038c0998ad702c7174c2e89225092a45f2099c21301c6045436084b5002e1bba08ac6c10ba61bac0b184b5108604cc4e881150152004a0b1c5d10ba62b5c472883e8267174c421863d0ce606ac2e885fb08b2058a092c0e30116021c3d587ad15a2206c1d88a5b0449038e30b861911b618044798087011a1a9c41c8a7f0f8e366c6b3845681a73bec758407b91661b5445740738e1e20c200cc125003201cc31285d30ba207740f38407081e0354069401980f624fc03980190d5e1b040998998803305ec03980190682049429c8961098e14f448a807b127e069c30f804b09ea2c04297831305061bb40f780ef01c63efc1228797138e3fe43fa8ade80f701cc0bd861f024a14e429e804b0a5e0c9c0ed801901aa0d0434e807b03a505ee092853d032a05ec49f4195824a14f448a81a7131a14e44b084f5160214bc0ca8985197e3c845d78a72832b065436086ab00322b5c4724195824a14f448a81a7131a14e44b084f5160201cc44688fb133215ac4c284e300321d841fa89510fe2079456f8f02824b01cc0ca81252105065610b819480f720bc2448de700f5085e0d68d2082f7263448a888d11f613d4297853906da2c044b0817b0fda1e9c3c18743042e069c0498b0d1332254400c8a730afe1d2c65f4217922a0bb444688c711f6069c8df8b2516363b84177821707460e9438e417b883a03bc4e48a751f7e2c7473091951f864742099d06d0a7a13d4580852f02662584176862506ee085c1d2891509d6138c3b0895106ee223447d814f131a487c20e87830f16272453a8ab30fc602f48df414f87c235a2099c6bd0a72420a052cabb06de30f4052879d06de07b423086430c920b042b9801f0e461dfc14b812f0aa61d7c380873b039a04cc27a8abb05a20bb419a87b31c8e084c0a79101118e18446dd82f310ce0f9c1288227107226a43e38de912c1029623082ed014a084c00040a594da1924321879d0149054e0e68c3c8267102423086490c861e74536813312de053c052c0a502a635e414b81b31af61dea052c01f06de192432182c10f3a0b4438087230552))))) (q (q (q (ReplayFast.packedGroup 6 0x138c1d48143032e39cc17085d10c4a41aa218c69d0876107a0cbc143032e2c22212c20b028a159220bc9771d22160400b898084ff155413f856d024910260d281a118da038a13ec69510622724021827d193a05ea1f0c019197e2bcc4258ae505ba346c28a80e507c245dc2b483f592fa2c2c4ab43e181520cac223406980d225520f2c1e50ea9034e4ef80d287bf0dd476043d593fe27245e743bd85361e4c16043b18352038a091c65702461b6c48f41238246195c0fc8c231f562e44425879316f248c2091c9211236048c48e406590961a54400402d805a0192027c04f08610aa602782a8873f00b40279126872b00b4027865a86ff013c01688b08527013c0168292836300b402781b085fb013c01682fc8373013c0dc436f805a0e7a1b6c04f09190d46016804f0a410d06016804f06a1010e016804f00850cc6027802d0e6d0c8e027802d0cd908c60168230848300b40278240864300b4027846a862f00b4027831680eb00b40278074826b013c09a4313805a2cd2184c04f156d0bbe016804f1d750b6e016804f0e210b06016804f0bc50a9e016804f1d010a8e027802d072904ae016804f02550a6e027802d1e890a5e0278bb8852b013c0168a468507013c1bf427f805a137213ec02d0f490946027802d1cd9090e02788dc844f013c6b14223805a013c38e4221805a37ca10ec02d009e373a0f6c02d0dfd0026016800883cb00b437e41db805a1bda0d5c02d0df506a601686f4831300b402789b882f700b4027872a82db013c016872682a300b4027872080df00b4027806e8273013c3804133809e1c8a02ac04f00a90496027871e8227013c37c40e3809e1c6a06fc04f11b1034e01686f28163013c4f6408d809e26f2042c647120101a6323890480670b5c4a640318c420212017c33b068605446e5402d805a01a4019402d805a22fc52f8031005e2f0c18f4069805a22fc08484cd145a2cda019c0690066231c018802f106227245934069805a3732033c621086a14d443740339156005c2b488b2805b019c45b808d114e2f94034802d14ea090c455402d8e8602344538069115e019c45b8031005e00b444b8bd7113e0b3c18f87970eae00bc01985191e1e162c058402d805a00bc6a2408d80d222bc06f88c701a6112403388b7005e00cc0468897038e226c309858b14c63362046c0df118e01a4457858b00d222bc224802f006614643f087c701c6023444f40e3806601a445780311921037e069844900d222bc016802f0066005c45984d70b02144c3f087e50f8e1d3466c861311363f6406f40d380ce22dc03488af115600b401984c701a6043422840d3805e1f0453a86350ad202c613e88c6811f185c52e408b81621dca034c067116e185c018802d0116230c139889b00d2364445385d30c26073466c8a21044501a604588c300d222cc01786eb118e034c2c28547113d022e03488b30116227c0478791157615bc6098dc31155022e0458067116e00c40178329064e225c44d85970352228a069c08b064e226c03388b7058a00c4016802f074e0c843ca8a7f1c1a0872034c067116e00c40178017118e01a4071858880d3019c45b861702da0bac461889f011e1e440f68159117606b420f806901a5038e30b864d054613a42fa408b80ce22dc30b8031005e2e2453c88a7011622cc00b81ad118e228c071889f06461e543e3808d811a3362071c067116e185c53c808b116606b44518d73112e22ac06282d1006200b40178edc811b019c45b802d0066184c263889b20761142045c067116e185c53c8569115501ee37086e3216616aa033c067117e180c03d408996ce29fc41c886680f7019c45f8031005e1a8c41c8831100601ea043c52d1c29019e033889b006200b4017860716ce1dac4ff807b93923dfc898406780ce22bc2ee807b0eca227a03dc067115e003c46185dd00d222ac022856f116501a600788c30a5e138404782cf0f220ddc55d83d480cf021c459807b118e022c03386eb0111019e04388b309ae00bc019808b0b02146c3f2879900ce01a404686071135037e6a28896811b2d2c047889e811722fc301806680f700cc04388b309ae00bc2ca851b15ca212c285865700f5019e04388b300ce02262b588c280cf019c45f86c1010e22cc26b850b005e00cc37588c7197e13c43ad4067810e22cc26b8066810f005c4638efd002e231c2c5802f00661462034c069117e180401880330c4633643e089ff14ea17b43498b3680d3177434f82951166135c30080678e162cda032c2d91c8901462d590328037013c00d802d0e39013e02886df009e04cc32388e280a3013c09988e30112023409c404f9196049402788f70ad6044c04388f311ce1f7c46984e30a7a294c02788f706ee285455e8c12809f021c4798125009e239c041805111961b1c29e87e71f6638841539185019d014609988e3009e191c36f404f824a04cc471806500ce0144034804f0226128404388f301c6233c04588fb0dd639ec46d886102f5022e04588cb024a021c479813311c60194033805100d2013c08984a101c6233c0c4859511b614e453380ef0a8e234a045c125010e23cc07188cf065614f406f88fb0116180435c40df810e23cc092853d01c6233c3758eaa811704cc471806500ce0144034804f02261284045808d01bd04ce089808711e6) (q (ReplayFast.packedGroup 6 0x24a44af8613110d08de114804d002e025424682370c6508a600b834d045218947e882728453353c3128fd1080e174c0ee80d504e614bc114845d01661a72139c017002625e426b84b68453077431286b90d6608a46718bf51f361b6428984288467005421c9040844b0b8c7c540fd81fa004c2c08fdf01fb03f435e80170dd9087610b897283db085c48f41cf83da1da207ec0fd0afe190c10b8975039e174c2e8821d197e1b84912867519fd087602e904c842f162c2c08019002e004a0e7c57f12ea073c65f86e50dc20eec33a82de839f073c0d640fd8afe085c65f80190b16190c4ba8617008a03f40e7c4e3039d085e10b8017002616043218975084e18942254217802e004c2c0857f0dca1b841dd82df0cea3f9a0e7c7890d39071e6ba8441097218ea0dfc43718cd06362bc8222827323043da41238cba0622087c37d1a0e2c4a082c3750441040e020871502f5022e15e8d4e8027004c4ab86231346048a02cc62315460c9c0f48d95015e11940814013802624d42248123091a012c02c877100b225f40098935024612344858921007e0b14302873f03f225c411284e10115016600989350246123448584490096185c81c8921007e01643a48d45046e169a010c41f0f69004e010801300321bac4c18105021e25c2091c02100260e4c00c4105820a242c010801300321bac4c188790fde19242bc834d0aea3f6429e8ae9124205244ab81230f5620647ee881702b219341c78780824704e439d82cf06ee1e1c3c98ae518262e6477580cb039e001404f8074820b008400980190dd6260c43c8105034e15d44b2812312e2169c88983a3074a19242bc822102262ba410e818912ae170420c87f115ca39f2091c013003200843758983021f15d44b2852f09c21fbc2808c4b02922a04207818b039202b2009c02100261b2c376406580ca1b42081c1e90c4a0c9c81c82a48027043c0dd810f15ae220409189711596214438681591242394c48592190206255c00987be8247043c56b81590d96003c490817d12ae1efc0118013091a016a009c0230cae004c4be410f8d9624d4087800f124205f40918c7312f905f600782168247043c0078123124224d4010895705f6205c34e88210e1a35840ac818d083d048e011865712fa185c25a410f821e25f430b81230c9a008c653817c8247043c4be86cb197e25c449a8123037e071c16e83a7059e2e444f8884b08261e4c5668f9a837f191c4854123821e25f43658cbf12421b3c426881b102e255c5f280a8821f24d42a086570bba1b2c65f89710c8e2e44485884b24163f6457282dd07e900860108019074e043c091897d04e606fc32b800f21761b442d38233126909ce01080191306048c4be810f12160e9c32b86d110961e4c5bc9231124242ec52489348247043c48580210032048c32389708247185c087890b004200641d3849f12ae048c1398115124225fc02c884d1dc9048e30b8d490699043e091810f12f9048e6c7895721fe24840108019074e21e430681f9037e260c0d889351726040c09141bf8bba248428e8c7302b22b5c221410f837e287a010c02112fa137401083051216069c08786e5058625f41cc80230b4e0dac49090bb126a444c69e436b9ca6181c1ea87a6860b0b0c4bf897d0b8643fc6c7892120ea132c4ab4021943e00840dfc53707e5008608786e5004205647508a1f0c2e0e6448581bf12e214bc4b28d5b126a0c9c12bc81d01c21a720dfc1a705ae27841b5879312421eac85d8b0d1269043e161802309da287c750861704ae15fc34f88790dc619a43fe897107e605bc0c8887f1216069c18290bb126a38644b28c43037e1fc43f9874715ca206c592810f182e113420c82da860b242c30b8921065a0dac0ac8305153913b62bf82c312fe25f42e1802309ba1ffc1cc85211242181c1ea8f610f4e255c72984ec8a4313744b882c312fe1a7c31290ff21761acc48585a7126a38645ff8c4312c91376161802312fe170c24f89570c0a3d84490800f0a4d0b0e21386c1058601ec33b85ab09ba0d32213c6170a4230aa161c9710d82260c4be82c30dc21b9433a82df077605641b487611082242c87f8920858725f44b886c1130615fc29f864d0a8e255c302841d098e33cc21382c505861fb43e087c28a8f28746d9453f8dc61f4431d45278c86260a290c2571d3d147616b83af0e89128e251838085f30be420f451b81760bda28cc9050ec22552289cbad13f908f640c881516f228f411e44f19896353c05d915b08b9132e0118f60891b14f4194848c826704cc4064049881a214c70286231d0e1424265804889d7204437582df150a21f226ec84513f9136e0d281a105b512be06a85068943138471244939036205a246c0db1eb2288c06a42378e321384297823680fb020403e8c8688fb134c1968a7888f3101c20f4085810a24ca16fc2df001642bc37243cb887633a2186c0db064a07a4186411987960352024c119009111ae26d8e0a879708141e5425f83d23d3c1938bdb09fe0c3206ec0dd04bd116630d8070850b0a142ec445183420a9a0cbc023032d111e26587da832f19444c7418f89c61e040908407002a063c0cb814300fa029c17085d1105641aa0c7c14300fa138c1d484471612379c0c785070f0211f4244806304c205ac759418f89c6063a223c4e3031e) (ReplayFast.packedGroup 6 0x3ec596890a8147028c18c89ad180a0e0421d851f226d028e4e38260800b19bc2738eb70c7a097482084b11aea33fc22c8ca68007026c4a3800312fe19bc2738eb70c7a097404b83ef2081000e05182cf0136251c43c8645043620cc41c8abb0f66206c317800312ca060c3c08171012d000e0028003018e2d34177418397ca101c4ab85d1102e186c49040a3859e004c4c0809b128e133404f84d50f0225944d58be5039a255c17a89ef174100ee009898110f200ec301899f0c9e191441c88311036200c4e48b9d059e3b2c1f284fd1fea31ec0b280a3013e2c5472583a506ea0f24110869082cb06a43ac80e303aa0dd45a0403b851200ec4ab8183002626044cf89830d8e0b3c00989810136251c4c18fb310662aec4bf887905e20acc4b2816503d50ace13c88331576031c0994291894e145a01dc03b03070d84363898280770b8c00989810d4a20f4386883b0fea20e4401860910f20f7c0d283d9052229cc01d818302ba392c34a82d305aa0aca171c01313021a944198abb10f2320c09942898c8636d44bf816506ee026c4a3821b10662aec1ae869c82cb059406a418b86261d620c2c3a9128d05c60b2897f0a4e05c43ea893482e3004c4c0809b128e1b1c1c3838906c23f0414486b082cb0d440b2818502e224d20c2c307030905c604d8170830b004c4c086a513060d440b2818502e305c44a3418590622724419801313020d440b28399030a25f423082d7126a273418e82e303c624845408fd70b4d05c612e90b10cea18f20b2c18512fa05944a3809b126a0b8c0b881e3150225c400989810d4a176441c83f7081a1f1c5f4895682cb06144be80150026260416384bd06c205940c58603081e08542ec86b112690c1e0f18fea82e306144be8013130218040b88497066e24820c2c35106b213840c284e706a219bc00a84b10c7a10fc67f81c50bf20c1c22f8508830b0d4433781851e510d66337835886a326141a88983002641921accc4d0d390d46009898110f21a941a88831128e28f44608a6b06fa19342c786d1076a19240c6435185ae004c4c0887916ea1a942c78831147a272475c8350860f0c1c4a3866f0176004c4c0809b189a24d406d869d12161b5c08443078cde2302159c3410bd103ae0ce80eb02150a2600989810c02183c6308956842b3d4420785d903c60c1c25741b186ee06c416782148317452c0c5427381aa017c20785071f723794056835883670b3c75c41718026260430a860b12ae2f944be4135805205b409a4155874a062204dc39b06c6086c41e870d07a60b444198abb05e605546af827113a61e7419d8b73036605c404d8d7c8437004c667410d841a318c33f40c581ea0c740c18b6481231a944188a930445001e5f28619089225bc14480910b7a001a048c6191bb610d427485fb056621dc853852a800f24544bd80ef127e031400c8997059e177408689c914ea442c18f827311e23c9428b818302f61d9c3de83fb000e0f7410080910436269a144c98517ca0a22173c2e723490f1e2ac8435070214aa1c9c6830aea10b21afc575004904860c78121083e05141af8e9504b6002a013c7d5004e13fc2ec438f8caa06221a7ca810dd218f41a784e10c7a18ec8ea81c90d16101c059852a86d720bc33f435d88f2053218ac5030a0203642078a02860b1a944ca42e99242005c49542df83fe0e8c18d42cb907a1c3441889c9074a03241e942c3a35a14aa15ec48d008a050204cc2cf10662aec179883d0e1a20c44e48271162a30ec09280991c0108c65178f4715e5057e2df83d902be08c2155c6770b550a96594801712fa15ac4c54273859e398a0e3c40f080e103427080170d3a071c01b425784ba0b1c1cb80f8847b0e9c19083bd017613342814161a0c20582107c09906390836106820f0566230211bc475185d0046008835c8453188c1654209841201120f2c1e5026108260d68823221235a20f0c4f50879074630b8256832f1c244178628821b1f3c3c18d14820306ac3bd40518cbe07d45bf403f895a2ef2012c02500a217c40128051007e07ec4c5407d80fa17ba01fc051004a04042d44025804a043430b803f1f2a065c0d690390859065e012834c821b01141a6403f80a200fc29b85da807f04044af89290c26131c489803f032e1f1c0868456832f0094426834d035a056402889990d3e270c87d88c9032d0096270852f0202257c02889990dda1acc50f86010c4a262c17489290f7e205c4a78815047a28f44c8850f0f0200943c6410180a20404376849e820301440e881010152482c489896d00a226644bc8717207224f439889dd035a0d8c0ac41d197ca0406028810124164864448410180a217c2024c539009101460808051134602520a4c2ab03a1040631180518202005c1a68051131605244c885c30046257c30282291ec224a20a4c1e10a7a0144114848d127a2a041e38149083d07864af8051131618142638017002625e46128f210fc2206c3e38be908aa0fdc01e81270452176449488431822205a028c051012904061148929002e244c08081e100a20d320f0c95f0c26131c00b801313161b741a6897909e2353c3a483f71e15014630b8051045210ac2e8840700fa3442028c237127a185c114804d0a5e138418a8453082610ec89b815906c609cc0f08051235a082433d8bf484e7))) (q (ReplayFast.packedGroup 6 0x2b9407c800d091a2de403e801100961dc401190751e9a03f401c40f98aea0e9c365801100fa06b4438896705ba047c160893122ee003403e8661035a004490c85a2818301f40068fe280732b943c983a7068e175434b88ff13be2432008c039002209840d6800300fa0034011907501f100e6130800d00710046130800d002200e600780fe80232e240088261001a0cb456b80fe80230304008853721de04840128ad700721014360841f05f61a72060c2610a6e43bc00680c101ff4454012401184c206b4008805f069a00e629b90ef04c200e4060807d001a008c0d680031a06181c07cc569027100e60068cd321de06b4001807d0d3e249449188a1122e170c16787b31092382c59480a2802314dc8778261035a01f4006803915ae03e4266869b070217642e881c1039a1804008836101fe249449189170b860b3c20a40ff801a008c03e82c5028224dc15280ff003105060fc82b7043e1a543b681df157639aa09cc967212224747b089528073098401c41218a6e43bc2ba8261123a254c03e857512ce18340069091099503e61d480f8818311bc06040f995ae271c4ec40b58a5e1384211407d81f202d430b8be51ad2101c03e841f1501046647f8bc5123d03e605a811909c203e208cc0b50c3e2f9408c80f98c3e053c05ac0b501ef06b406cc569000502d60d68003001a02d40128ad7004624c416780d90032382c235884d03de206c07b800f1f360b744b1841313e103de011891d0152205c4a940d9816a2ca401240b5801a2e9a058c6430049008649890cf07be027461d80cb1bee03da006c00d004200e60d6834c801b003401c83810a162b5c01081ad00061b1c36083610dd600641d380b10da2193434e83490c7902c6428870d10961e4c3c383a70ada15a44388931219e0b3c138810705e606bc089873d1c4d00e656b8021035a000c01c86c70d820d843758019074e2bcc428870d01620f441628d528163084c001802b05ba0064579884b15ca1e4c28a80f301ea1a7c38388510e1a1e1c2b48931059e2e641d68fcd007606d41478240807300840d6857f197e30dc37580390dc900ee2ee8003003200ec2779166807319d401c403b997e0b7400c83e115e6212c3a3879315ca050474e8d1b1d6a14546d480b0801b00840d680030d821bac00c8585004206b4001825d0d821bac00c8c2f08ea0ea41ff88c109e6133456b8a6b10921e842aa8129097a42cc80a82b50d0a00ec0068533155d00ee29b87b70a5210d417d4021804204e432680b5099a138c01d80d5097a04a406c8b290032385c07c40d9804202d406a84e301b2095a07cc6cf10921e8411b855481b3008405a80d5042a0b1a05ac781016a2ecc1aa863f07d6378c05a8bb306aa18fc1f582e102d102d63c08bb3016a03642838403041e018a06cc3a90f0202d45d982e11f7214f406c825500c6100c4ec40d98c7e0fac28040b5804204e43c083a904c203e40b580d902ce0d6c09080b504b618e4203802102721e045d9826105f2140425c8539088a002c337819881f31e0407c83eb0a0d03e63c083a90c7e03e40018bb306921b1c10d426189c21e04270852f1b6d083e20f83eb227104e631e8139083e0b844608255136627620ccc5af0331063e4d9850081f3096c12a818f1ff2002c2598e95084a0d547c84021841e008412e80f9185e230485983ff092a42c41304231925e205c48b402180422ecc1a286c7046109866b486848463083c110c003043715ac012403987760ee401c420f831e005c77984e3185a1e020f5c91f102e25520d7c1a107560f4a008c01106ad05a628081690a0d061615381b30f561eb4554881b0d4a38b427081830d821bac4ae81af030906ce15383d90bbe0dcc11141af8d821bac27086010c0a1dbc4c441858d22193436386e9068a1a720c1c159129905b61cd8b0d1bc22dca051c019132d004e0b68ce48007000c10d8831147a2a6c00180130cae25f2009c003074e000c0518935043620c451e86d30afe2b2c4b88aa1107a1c341be89c910662aec009894710f20b3c0d98b1504e206240728183044e25920c1c03b086214aa051c013128e2b5c051409d813a083a051c34d030a004e009898100060e8454a80131302026c1b38365074221e42c885bb0d4a20c441e8a3d0e1a270c1eb829301c5026e1d082308007000c04d89830026260443c83690145000e00189350306061601d8be7128d060e04d834c82e346b4538409b8026260443c809b128e1b1c1b080a38d4a0b5c1cd8833106220f43ce89c90e1a3dd419d833d07a60f4413480a10811026e0018ad7126900ee0b880d4800b1b1c1b08666800700ec4be89850136251c1448983043620cc55d82cf05da21e4001800512fe191405181af030a13340b887b312ca172406383b081470bb400989810136251c002897f043620ec3fa883114ea272441c8a7f103620cc55d80a3030608840f5828b063226b41088ddb203215fc49082b112ae07bc539881716ce06840d28653003507ae0f5904084432aec167809b128e21e420f87810c52133406a8971065e259426c8eeb018e01d20f5c23307e20fa4005869d029a0eec1b08eb30dd1060e4bf821b10762acc41c881b10662aec167809b128e21e432686790cf6002c1dd834b07b6060c4b280c7024a06ac19784cd05ba10ec2d5852b01ca) (q (ReplayFast.packedGroup 6 0x6dc15c8019007200ac00184d715ca004201ccaa510a21c341b1828f10962b9401f80f301ea0e6c02684cf00210066312800d02b20cac0a98234802f008c000893310aa00340ac839b001e2dc400b8019094a02145c0884b1fb2482c0f78ae5126207646a58827126d005e01180011266003c0068b71002e23a47ec90ff12621bac1af402b801a0174041401186120902007c011001e0092008c05f0071003e59480388003008c0068159001e00ac000400f8056004400780248023006400681590b620044285802316e215d4833893110e2029418b87910f5221241db802080570254008c4d3001a056402280110a16177401d802a808b016c270852f0046287c30b8045000615ac012831508f90116008801705d61bb2008c011004600340ac800109a600340118159000243d4034804502fa0e4a034c023001a00642d88b710559016e26980b0809b37c44b1404b883a135c5b64049825609fa01cc00d02b200ae000802380920ca4423804b00460124015800d02b2013402280030ad20d344b389532122181402d826517261bac00c86250071016e4a982dd12c63314601404d8092049c29e80db009a0c4406a850280af03f4660808300490126015804900ae3b3202cc0170005012602480250aea012c00681590046323c02c801900b601a42d882d716fe14340fc8fc511fd01a6024805900560304012405b80b20064025802b001a02c47c3907680b302d4024c057009600ac83a804900fa142c058803b001a056416b8023073601640fc83d513d6205440b895a80b3020c6aa40498096020c00180570056008c00c8585011e022c024405780b2012c015805715d202a4375849f00f9015e05a80570151012e0158069008a036403c804b00d200ac02280f700b61dc436086eb197e012206cc00d0451030607e804880d32ba403c80d900b606ec006815901b21b04375801900f200ac024806903da030410e40d9801a01741104049803200342d88d29009101e62468079012b2ca404a40b7834a114203cc02b037600642469219001a056403c89670cae00e203cd219091a082406c402b805601e400781d0811f000c00681590ad200e64a987bf123900ae03c8039001a056434f808f123e02dc05186eb0fd2008c01586bb04ce24240f5882107363e92015c69f016e028c00b8003007200aa05bc00d02b200e4047891f016e24245eb86bb12aa1efc27d8022816f00340ac83a103ee0144162810f0d96394c42c87ab0f521e9c56887930f3a28f42c68bbd13863b9455081ef0c9a06242fc87510ef2187401789551c923e2203cc039001a0564012857500f202dc4b180fd0d760da448482070ff21c34693825f123d02de30b80b5016d03de01285750d0502de01286ed016e1aca03ccbd70c3a215c01285750072258c13386ed00bf005c2b58002807303dc07f834d0a1603dc03c8617248604542a18c6100be0e3401c86eb0d9100e607c81d30071045635c83bf01f101e628583f301ee2f5c19480ff0006085c00681590dd600642d88af300f2064c425884f082603943c987f5022a066c68c861f07f104562e085691d2d03fe00b80ff0a1607ec00680f701fe2f5c0c040ff802e006410b8af310961e4c28580f7001a05649238575004a020c30b816281f3006410b850b001a056434f8327065216c457982d7007e212c42887070f9a03bc07a879315ca1c342678d4b11fe3b0c66e81f11a7e0f9c1b2807481ef03dc00b8019001a1aec285805d0046020c127802510a21c34321833e81ef003435d850b02b2000c07b825f0c2e2f9408a80250a321ccc3f887f915ca1c347ee811881ef1aec07b80ef121e190c01286170faa1a74394882f0606101c2eb40f780063c3c3f28799001a3dd40ac40c18cae1efa058c69f01620a9405140b1924600340ac839b058a02c46b082bb126e0af448640b1801a056416b87a70a1a28f40228e0b00050126006815905ae3cac5de8d8104c500ee01d80b10092247c00b800d0c4a174c2e8922519fe12cc0de40b1816202d43758a770a5e13842818d4f050e022a05ac017044102c64ba80b100fb003403e403b842600340ac803b0092210435683610d85012600684e10a5e071c54085050bb2070c0eb8557015900ee006803b004a012403ec811213e13aa024c213004600340ac804923ee256c7d688168093084c270907503f200340ac82d7212e201c3cc85ad063e03945fd80b4807700347388158807314e4054400d8d3e003401ac0a30023005c0018b290435003603e8011001a1b2c1d38039004a020c56b8a05197e212c572803505ba346c28a804907c200ec27c87cc809300d401c802515ae0b3c07b8930806b004403e800d00720e9c0128a0510a21c344258b790046012401a8fd912122d3461d40498072009407c801100fa0e9c502884d1036212c3c98fbb01820034011801100fa24340248fd920ea067a060c0390182009207ccad7001a1b2c008807d01f1030656b800d0d96004403e80c101f3012485440c1801a020c00184d7002201f41d38a0510961e4c3658cbf0d3e0b3c79d8b1503fa1c1c1844039874e030442588510f0e1e4c572870d01f200e407f82cf06ee3bbc79d8a25012609c40d8810703fa0b040ea823d0316370207fc00d17c100e61d380c110961e4c57280f915d20e9c060884b0f26) (ReplayFast.packedGroup 6 0x764038861b15ce025c01d85d103060d8c1cd85d3039a084c32285dd00b201f402b84c703ce13d42078a030296038c09287630e7207ac17b80cb03db069c6f7816d0f5e153c80d41eb86c60e6c3c18abb13921e6c3d48f3b06760a3c123820083cf0a6420841d987da2fea0c9c61b0ba201643638fb3081e075200ac1d10146016400a807197ca075200ac1d701060744051801700ba00ec034805900ae077c0ec81830d8e3ecc1c3840f0bb201c44098015030e19e42ff84b1095612620c3c4c90326061a0efc1d500b10766162839b06c6357c42d87ad0c62124a0ebc01703ae017441781d90bb20bfc36341d9880a45f20ebc1d10146016400b805d0d3a1f540eac569007d074e2708d308093091c02441d1802e0174365808a838f0d841bb86c700b9070e0a280b8816b00cc167803b15ae02d20e0c1610d3906f62b48058834b1914071417d8afe03e20a9c18102fa002a090c1a50342088a088c587003503a62b78ba680ab0524794404180b20064020892f17ca303a020c0e9127200ec43280590c1e131c35488391076206c3e387f5022229cc6f585690342069c32281090226015432987130f72205c02083fc8223160c2c3803b0c1e1aa441e870d1072206c321893d10ca04240598e5c821319140d284db02260e3a074c01900b203a402d81090afe21548238c0f003219bc540863d0d8e42cc239410981d2016c01d860f0d5220ec3fa80190cde18b42ee886500b229cc2b481a712622404076893309422a0429885250c7a26cc0e480ce81db183c354883b0fea29cc0d084c71bd6016441e870d106229d441c881b0d963c7c20c82db06460a7c7b740e98fd2006206fc54d14e502262e18663146d011e1c084a30cd60b1a022c5d10bb2189c421403d89ae22f200cc03b024224dc4328059007a24bc26386a9107220c441d881b0f8e29d43fa8f211266011c03c864d095200642bf85c10ad2069c49885311201006631e863b069e1ba402291090032475203cc4c70d2201e420d8089016f161c059c56d054d01e62638691057e09d473784551c7202da023c121007600f449786a910761fd441c87c71036131c02c8079042602cc22a804704ea1a4471c82bf016f29cc2c385830ada006a023c03b024200f43548839100624dc0598b9d1272193401280468167016401e892f126e048401d86a9106229d4790893310761fd441c881b0826106c02384c710ca09d434882bf011215fc2c38bdd0312089c4984089898e02dc2e0404780f2016401e892f126e048401d86a9106229d479089330c9a12a41c580470bb207741c0869d0166054c607407980b200f44978937024200ec354883114ea3c8449988390f8e206c26381c304620fdc32684a9089e104c023c9b30c76442424a8109006e1a7201ec0e9024200ec03c8047122e00f449b81f90111011e01e8059037a00ec02386271202069c3548831107629d455987f5022202ec06f8087181d037e49988551e3e11a42e0407981d200f4090803b01be1aa4023883b12022acc0d38111017603b4223807881db03b402c40e980b2048401d81bd03821aa406f862701d203b62968c0e81d320ec3fa883114ea24cc42a8f1f0ad2104c498846d0a7612fc587890081bf048401d86a9107a1c3441d87f5106229d441c8a7f126e219402c8917058a071c49988551e3e3c3c5088421181e14ec48081a705922c84076856d01d217041b780df0ad609dc14141c78a6a09ea0e0c059024200ec0de81c10d46048449b883914fe245c16289170bb2073475441c3922e00ec737864d10d612a20e0c05903ce303a0dec40d181d06ee41885c514ea27fc19841af81ea09f2040c679010106b610882e4833f152c279419b8a96123a0ccc54b0915064e2a5849080071594001418f8abe000a0c5c561000505160a28002827704ec0014137826e000a0a1c143000506062d2800282ff121c001417d8b42000a0b5c489000505a6240800282cf082c001416189d2000a0adc4e30005056600a843b1d09054e272818e829f0e9c1de4051876a0142069c69501a500de34d80368187030c02e4141878200aa040c0810465007e00f82a8810f13840434139854201f2095ca5500f9049e4cd803e8243267401d411f8ac6000a08cc56700050456015857d00ad043e30185ea8003000418240ff8002105a07ec00102b500ce000803281f300040bf404f8002013a07bc001156103660008f9e818300047d740b580024272058c00106a502a6000917a812b00045ca408f8002423a045c00120c90216000833281070004493407d8002221203cc0010a8901a6000898e80bb00044ca405b80021bc202bc00112b901360008976808b00042a4403f800225aa01dc001127500e60008910806b0004315402b80022622012c68b0c75008e0b085f680332794460825b00160e042d5848509620b0a00bc0011c7d004600086a11329003e8079040801b00043788e9e80031a7c01a800d02b20e6c008800115e6005c425400180021b2c0078023001a03f465f8057004a00ac104920b1ced005e00b8023001a2dc43c98eb503de1e1c008815906c60e6c007800115e611ec42880190e1a3c5a008c017001a05641b1839b001e084c000802316e21a7c10b8aa5007e212c42488510e0e03d40798b810f0e1e74052870d03de0a3c19d802507a2)))) (q (q (ReplayFast.packedGroup 6 0x18f40a48f2918660fbc88480451b41012604580590ad2022c002805910e225a43528833107220c441d883d10361f1c40189c90fea1c34024812712ce193c7fa8079123a2a1c4a940498f421e74002808b00b221c42ee8ad712860e6c16b8c511a72042c2a685530aa20ce402483428217022c02c82d71a721e741978b4d05ae05cc69f833d025e073a082c85515e503e607280f8820718f431d884322121762073c12b10c9034e5448874819f328c14e40ad85a20d8c72789d280ab0b3c08d84ef0b8e06ac07982908097012c23b85931e4a155407981e480970e8c0258154806b1a944198abb059e031c01a404b82f6076c3de80f31c22145a022c82f19be18a201bcc5105ae0b147378d3f03ea0f5c26181b90192062201ac6a5107a1c344188a75139220cc55d82cf0f0a0cbc69c827100e9009e15890390fd500960b38026800b16b4002803b0116009420680150bb201140e6863d0c9a0c040b7806d01060b145f2840d16c200ac03e82cf009607e410f876d0ed62b4455d89c9103239ac68282df020a1a42012c035000a16b401d808b00b20094069818300aa14c42ab8a8109c202b436384a118ae033c0a280370d16412201ac0050b5a022c01280d3015a00ac02b8059009a03fc26b8b0b0fc21f1c3638beb07ee17442ec817f006a077406a40ad80b2060c01d866f004618f4270869d0392155c02a80ad0941034e06980e709c21e0420381bf09923fdc363847f1f65039e015805700b200ec02680ff09ae2c2c3ee87e115761f1c0e38beb07ee17442ec8035039a077406a851b0a0d034e08a866f0046003e4f288c1001d01561cd8057098e07b401c4025802a00162d6808b0082039c002840d17ca17640368b61039a1a8c4198839157629fc4e990d6800b039c2d6808b0082064408587eb0d4620cc418883d1576272453a870d00aa040c540800506c6392c0a68407081e034c01b81750049034e0208abb13a60164298839b013a04740b8827101a5001654084e10fd61a8c4198abb144e20ec3fa88390f8e206c02c8949128201e4326863d0c760d3c0e4868b0afe29cc0d380050262240a081c7eb0d4620cc55d8a27107a1c344188a750f3a01640d1836313a604b40b98e4b039a174c2ec803507ee084c081895912aa160426b8f1f1b8a051c3d941038d4620f438688390f8e0164263803d08ae113c4b9841b0332040a0d1c7f7129101560208059059a0b44540894912823c848cd40238cde18f427380231b42186c02a4193896241020c8c0e70b5a022c020805909ea042c3f586a3106620e441d8abb10361f1c3fa8a2703221a8c4198abb144e02620c8c7eb129225044a5864f00f1051e2e382428217039c2d6808b008217740a384e116e2042a0a3c0e70b5a022c02084f50326051c4368190828f022c34e82cd0b5a01045d08833107a2aec386814706c6274c17981cd0176174c30d84a1073611c20a3cba1107a1c344198abb01ce16b404580410d8e0d8417882f3039a02ec2e984a10c36051c162891883271a7416685dd02171a944198abb144e20f4386883113921e7427a810b007a064604c8940821725141b189d30736320469f826a81330e6c04c403d8c1e00f402c40e781ce103404585ad00823f045b0810a81cf022c2d6804101ce03547e08191021707347d840e78326010205ec0bd01ce042a0c9c6c71f66103c0c94199834e02cc1ec412d825a40da0b9c39d1c6d00260da8009101e192a0b8c2d10f3a1ecc2a98b7281330d8c04c86a4807b160401e41318a6205c429182ab13650426167804081db0cbc69c83e3035615543a98130807b0164351883b0fea20c453a8f0f1e3e20e440d803d14e603b420c81730211064e16780048323180457382b082f30f441e9819d02f1061e20c8593193506160cc864082ff0a14283402389ce19bc011417983460a9a0b6c587031105561d18154813320f438683df013105160318edf0a0504f60bf818e824705a431f40b782d618ea001c0b502d23994001818f032202da08ac25b027904460ee820505cd032e32f8122816b19c405a40b7801609641c140b582fe18ea044c6070c06020a034c1a90349009e0a2818a802b01a400a802b0b86193c065802700ae012e206802b00da17645b08083039a20a2013c0cb002a00ac0e880a300b202d400b805d00d21914025881915ca3c8402684e110421c3440f87f516f21f1426386050c9e170c03e8b8309fa02240418121016e0444013803b07b22c4c1ba81b2822301f409083f708ae17042b68110816f00540158605016a0744051801700ba01a432280cb009620645bc807d09fa02240908059103e1fd426380b70b81012e22480690056193c2e18059102e0454041804b02f2074c27080270076131c015860500b201a403e8039034e05b45ce8805100e1fd438685c1161a15b42bf85870b0606120b6c4e1004e00e40d3803b089200ac02c807d0826106c0b681830d8e141c7d983891f7239445f98186804f07a4013850082f31384327860500fa0fdc20381930836136c0bc803b114a16cc03b4179880e016403e816d0f02060a0b6c49d02da05e40594193898e181458b8b9c8097112402540cb83a2077c051404b81fe015c025804c812f138481a407186160c3c0f48084802b0744051801700ba075c02c80b500d2005430d85d10326) (q (ReplayFast.packedGroup 6 0x2430c84350bf620c44e48195048a03e4003401d803a002430c8ddb086a19342fd81ef1f9d015602f80fd00122f9400ec01d0c02183c43682cf074e0502023c88d12c2254430782968087003446081930cd500662b7803e80130304004805f00b90026060801900b2010c07b810301be03b44cf84d1059e20cc41889c914ea0b7c00480991422031402a817a8013030407b80df0c06016402180ed09a200644cf8073059e3b2c41984ef0f6600241b180c30115002616786030206316472580bf04f20022021c0c10032016407b810301be267c16780470132135c0a28043016601b4048404781ee030400c80df133e20e440182cf00b220cc27786030206021c1b183750116030c09880fb008e01ca043c0f701be030400c82cf133e20c44e482df1072200c30181031c960b2c05d808701660274098812b00e631ec04f8340813b03dc06f80c100320b3c4cf883113920b7c02c883309de1e7455d81030c5a030c045813d021202b404e81fd020103de02f80c08187016c07b40739072200c06f80c1003204c409580c30bca01ca060c0fd028e017403e803b018200ac32b80d9029e0c8436884cd017613dc083803f0072389432b805d0182013407f83c31686015c427885102aa1fd43868f770071051e07e815901ce04b40a34159926e08b452041558ad6056c6ec4001800220c44e48a3d10662aec07880fd01e60b3c5f286191bb610d40aa80ed02b2193474285fb021629f420f86d1038a323207cc61917ca376c21a867b0bf616ac0f7819501f23efa010ceb70041057e7f0822282ab2f9450b8ddb0ab207bc3268381063e2e44072817c82a71664111404383f220cc41880430f66272432c81af063d0516301814503761a9a0a6c59f07661b4a0a3ca4101bd02962b780a4828b18244414143813204b47ad40a5814a24c200ec01d0d45050667e82fc81cf1a9455480e7073d029607680a5128503de55f88630cd60aac07b4005800a401a09ec00519610036002800c800300140004131800a2332097c0050be104b600287168257001487640c3800a030a07bc00501ed049e0028396824300140a0411d800a0a0208cc00520f900460028010816300140584115800a4432087c0052285042e00290fa811f00140474109800a1cd2081c005111103ee002899080bb001402e40f3800a24f202dc00500b503c6002891281db00144b640df800a262a05ec005133102ce002895e813300144bc4091800a24a2045c005129d00c6002803107760032035c0b5047501a61d381b0803b20cc5548abb073e00746094049995a1a944188a75147a20d40484025831e05ac012404798f6137c034403d807a188421a8181047100860b08153004100f60b08559078e00c410c8bad02d60462010c13d0316050c00540139262133c49940058026022c02c800503a9004e04580590ad200f4002812712ce011c04580410d4a20cc55d806b22b220f4386883b0fea2acc4188a75139220e440187c71036016416f809912d22d3472582f1059607342e980b3036a17642e28049120e004c01080bd073604544a140138ada004a05ec05912c600842d583990dd21934180807901f6254c22d8463021502ce002808b00b2011c020803d0d4a20cc41c881b100620ec3fa806b1576456441889c912ce02644b48b4d05e207342e982cb024e392c41e870d0f8e26d426b8bb7029a00841cd89430166107c32689b28167043c03c8ddd0c4e254a009c58114222f146e280128133049c4b388251a72193c7fa84df0c8a31ec0b2406b808e0424045403d811601642b4803c809702f4099403589a21a94419832f059e34e43d98a4d141e15c44188a750f4201ac30780350736012a035c2cf0d4a20cc69c8a4d141e15c44188a75139201a416784d1017e392c1b98074807b0014023808b00b200f404c89690ada01aa04cc0470116001433784e71bb644245e9810280d7010443886a510761fd402c8099128601ac2668781010210ec07680b302de068423380df0c32254a076c6010c1e31bc4a940b38d26016416788710d4a20ec3fa8831139220e440d883310121e840598583098a11dc32985530b821914348863704fe0f340db831a816721c402c82cf0d4a20f43868831139220e440d80b30366057c3488645193a0482035c2cf0d4a20cc69c8871107a1c3441889c90bba0cbc076806b074a2c4c867831b058a03c40e740ed8d4a20cc19782cf1a7221c441e870d10761fd45598049120e03b4308860f123a019c4a940ed8d4a20cc16787b310761fd441c881b157603b42c184c50ca617047378691003e0f3c17840ed8d4a20cc16787b30d4a20f43868839103602cc0af862f0d2102f61b98c9e8093069c05e85df0356076c0bd8049098a170201ec08b008e0104167800510e21a944188a75139220cc3d085dd00b21b2c2de89630b0215b401e8eeb1e1e14444a980f3082618642fb85fb0cde07bc4b48c5101d9042e1c582ab0a51011e0458059000a011c0ea40498b0605b2023c08b00b215a4002808b0092011402c8871024e259c4cf8839106220ec40d87c713921fd4085804702c6250c1cd8c5123ba07a431385d91d2e254c1fb844f0bce01e2023c385008e2f9a085c005011601240228967133e20c453a89c910e201644b18f1f142210841518ad71285011633784e72072) (ReplayFast.packedGroup 6 0x202ac82f0001014e5f380008097318c00040479faa0002022c095000101060578000807b3d44000403b9d1e000201bc0db000100d61708000805f078c000402983d20002013c3250001003e00082e10219002648e860b12cd001630190088007000c0458103001e001402c80090132009c059860f0d5220c441e89c914ea1c340c38109027a3dd407a804901220b1469f81f502ae0d941114027800a0164001800f17ca004a004c0030116040c00480b305ae183c3548839106220f440d89c90e1a01040488109027a0b1469f81f5006e0f5c0ab8365037203240c486530265002600780030c3210d42fd86a503de20c44e48108800b000c045800f017a0014059810f001202cc30780bd15c22992004c60f017a009c04c86a9106620c43ce8a3d13923d74014814d1dca345c5de815100de1d543bf8008804f183c570800102c2183c05e828d0d52272c3eb400985ae00bc0db824b04da014c1c84005800602f4045800f0c32001408782d703e6050a002c003001e02f4045810f145e3b9407d803d154a0262001c00f000600140218044800b0004007800300b2001481c8031056240ac1cd82d70d460da41bd8833106220f43ce89c90e1a0dc419d833d1eea32042a98705051e1cb4071877704dd000e0028003004e00242b78034801300040078005004e20f43868831147a40e4004811520561afc1d08cf510bd002600080050006009c4188a3d155203f42d88a9b0c9a02dc417837d15960704065896310ea0db2001c00100060014007903905621a8c418883d147a1c342d8804717fa1b443248cad0b361a241e883690d4620f4386886902ae054a001c00321c640ac35f809a800700142d880470002003c0ad80052072000c05a82b100761a8c2038831105e28f40e086d115e610fc326857f0c7a05242fe85cf0012062a022c0e900b1009e00080270d45010e02280008063139c337863d006205246d08f28807700040ad80dd0a0d00d643880348063000427085b30c7a0dac0a490188013000405b882f0c7605a431e800900c6047412980ab061d002605b813722a604ea002c00f17ca001402c80e9000f000402c86190cde490c6538c330bee1b14219842f030900160078be500861a944188a3d006220cc08a8a4d000e033c2bd803b15e600148458a930b3e0022021c0010062003c30c84351bb63df403f84bb049a065a018c00f17ca010c02586a5106228f4018404b801e186421a8ddb0bf619cc6888049a0720002021c001001e18649218be5007a16c402086a5045e20cc4188a4d147a27240038001001e186467685d3081610040f1806302ce034409d814b01722cfc01dc00f17ca00ec4a84041800240e4007403d800218640e080e100ce00f201dc94521121924024403592de0a544a1400382b6018400140318ade25bc752896280431a9c419883100421eca011ca5d000100864e48a750521004e2b480ec801f003c02c80130206037c301805b004202cc3548839106220ec40d87c714ea1fd403c8f210c9a04c403d80988043000454380b0803f2a1c000401380be003e00780df017a043c520400f801e263444689510c060a5a007c1210b622902004c643026a25a2003c0d310e100060048001000e028c02e805b0fd2005a003c6cb000200ec03e805d0012177406c82cf06420a6c3c3879300d21e9c51e8649195a2a841db815d044500060008041127e03cc4328009000e183c4978be51262003c49980130d4a20c43248a3d0af60122007c00100120104003860f125e24fc6ed822d0c9a28c2003c001000e245c1628041127e1a8c4188a3d195a20f438680f310ca08b41bd837907ae05dc0af40078002010449f86a3106228f408280090002010430d893f0d4620c451e8cad107a1c340798865045a1b441bd83790c9a08440d68bf7201e05bc0af4001800e000404c86a5106228f457a8007001e03b400080990d4a20cc55d82cf018e20c44e48eeb020600242ee80bd00b200d40254001800e003c0768001037a02f2000c00700121b2c00f86110c1e024405980670001007e00383a7059e003c07681030d4620cc418883d157628f44e4870d018e09c43fd86d10226032a007c007020600245f280b30c1e1a8c4198831147a272453a82cf001e0264775801f017a016426b802101f61364197802306e60dd403a4023800e003c04c800917ca02cc30786a3106228f44e4801f017a016426b8833004203ec19782cf09b23bac53a810318b2392c26b827902ba01d2010c007001e00245f280b30c1e1a8c4188a3d003e008c05e401f8d960464579400f803e001c00484e1001e02f402c80c30f020ea40408407079619ac0cd812703a609ca00fc007059e00245f280b30c1e1a8c41e870d10622724419879d15761774045813d055e0422007c4e10012001c5f280b30c1e1a8c41889c9147a1b2c1d38fcd0da207bc326901919b61e04085400780aa001c073800f0c22183c00f8a5100b2002405286430ade25a448e803112a5007e4b7897b0d4a046c419857b1576007c049400f80aa002435188330c86003c02c856f014a25a400ec66f09ce3adc021400f81ce03f2003c055003a001c007860f12c207844a9400f800e007400480550d4620cc321802100b215bc05289690cde3adc0074021801225bc02390e30ade0082003c01d0d4a))) (q (ReplayFast.packedGroup 5 0x348848029031e047c34d80112156011a009c01f001e0004001800d03c200fa007c0010056020c0fc80890146036432b8065090500360018001002e0004001800d001e02a2006c001005217641fb80230c02007c02b806d0072004c00680588027000400181a7098e192401580a301b2195c368884b109e21443e287f50e1a115c40584c10bbe15e400d400d8ad6000a005c00103a900260008014800b000403e400380ba00060008601000618440118090800715ac35280370006000430882e8800700a46e98001800a000c01a800900b2000434e84cd0076040c078805301da1a9c41889c914ea003407d80130132067c5ae80ef0afe164c28b89ad082641042b886790c8a19ac00581a5014e04fc092825107b600b2009c00300a60082006c0050002014c01d80f10d4e20c453a8009000600d434e84cd00b219bc009800d0132067c1dc8c3f208100860008005006a18a4020903d010900060048059000a000c19a803b020603c406f805301da267c2b88833107220ec41e880910062acc386802101f604c42e189d5000219140ff837f0c6e09240d240218076037c00280f100a6267c4188a75139220e440188330012016407684d10206009c04c8f1b142203bc5b184a70042108478282d9011a076c1ca85ea804f00ec02980050006009c01e8023008208ac0254053800a00ec07880030012016401a8a8101322f1c353403d8702014a01dc05f0013001401d80bd00121a9c4188a3d025a3b9407d8013025d0026004803b81fa1a8c01bc00510762acc74e8831147a32b43248fe106fa0632009c003000a00d43148a81022202140204011806a059c025825d041a080c091803d078900060028003006a06741d280eb07a60d8405d80008013016c06f400580120044002861100920242008c009000600d4008869d002600dc06a806f00d1009e01a808f0d3a083401340118012000c01a8059038202640088831147a00ea02dc12d148202f201dcaf5017900163f5801f0009009e0258380801315ac0138003001200d40e0904d00b203f43218649009244f43528e1b00d620c4308816f147a04e4656859d0319009e2b5800302b600dc01a85030a0e01bc203803b00d2045c0e14025806a056c34e400980121a94418856b147a016471580fc801315ac02c80fd00121a8c0128c0a8013009c039857500110096001802702c20834025805901fa1a8c4188a3d15e615fc012402780e6000c01a80270052007c03380470bb2190c8848405227a30bc02d400180e20002039c097000101be10a800080db0c340004069844a0002033c0d70001018e03b800080c3072c000405b819a) (q (ReplayFast.packedGroup 3 0x20c1628007009a000c75288510e1a0f441b08005006a011401787b480070004008803f0aea000a008c0250009001e0008003000a00d40e08a81003100160068005000e003c0188042800b000c00280010306003c04180a300660ebc1b482c51fba014442d87ab0f521e9c11f87930f3a28f40f88f751d6a2aac55083b701ca07bc09480a1026a0184027803f01aa0f6c02a80630171003e024800d80060004006803f00220784007401180060004006803f03c20004001800d007e15bc00080050006003401580a30cae004c06c86d110a21c3400b80290bb2442431d90b522c2126c25d801100721afc0bc40118026) (ReplayFast.packedGroup 0 0x9001a001400e80030016000405180d9001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h54 h56 h58 h59 h61 h64 h91 h113 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u96 := (R u32 Z1587 32)
  have u38 := (R u54 (R u46 (R u6 Z1925 6) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,Z921,(R u114 Z1722 114),Z2647⟩,⟨⟨(R u71 Z313 71),Z3929,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),Z1886,(R Z2855 u120 120)⟩,⟨⟨(R Z524 u91 91),Z4016,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1301,(R (R Z2164 u110 110) u122 122),Z3327⟩,⟨⟨(R u7 Z704 7),Z4137,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,(R u48 Z2383 48),Z3543⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3832,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z974,Z1760,Z2683⟩,⟨⟨(R u1 Z379 1),Z3948,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1132,(R u7 Z1971 7),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z576,Z4039,Z576,Z576⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2214,Z3376⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1538 32),Z2419,Z3596⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,Z1011,Z1795,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z433,Z3974,Z433,Z433⟩,(R u32 Z1174 32),(R u48 Z2016 48),(R (R (R (R Z3205 u110 110) u118 118) u122 122) u125 125)⟩,⟨⟨Z619,Z4078,Z619,Z619⟩,(R Z1453 u61 61),(R Z2270 u112 112),Z3427⟩,⟨(R u65 Z824 65),(R (R Z1583 u91 91) u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3652⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3905,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1053 u69 69),Z1834,Z2817⟩,⟨⟨Z469,Z3994,Z469,Z469⟩,(R u121 Z1249 121),(R u121 Z2093 121),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4112,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R (R Z2325 u110 110) u125 125),Z3496⟩,⟨(R u114 Z878 114),(R u1 Z1650 1),Z2606,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3803,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z937,Z1730,Z2655⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3935,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1105 u118 118),Z1895,(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨Z538,Z4022,Z538,Z538⟩,(R Z1317 u122 122),(R (R Z2169 u110 110) u122 122),Z3335⟩,⟨⟨(R u71 Z720 71),Z4155,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,(R u48 Z2387 48),Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3839,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z979,Z1772,Z2693⟩,⟨⟨(R u65 Z396 65),Z3956,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u71 Z1988 71),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z580,Z4046,Z580,Z580⟩,Z1417,(R Z2221 u123 123),Z3384⟩,⟨(R (R Z789 u96 96) u112 112),(R u32 Z1543 32),Z2424,Z3615⟩⟩,⟨⟨⟨Z188,Z3882,Z188,Z188⟩,(R Z1025 u5 5),Z1799,(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨Z442,Z3978,Z442,Z442⟩,(R (R Z1213 u96 96) u120 120),(R (R Z2061 u112 112) u120 120),(R (R (R Z3210 u110 110) u118 118) u122 122)⟩,⟨⟨(R Z628 u69 69),Z4084,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1459,(R Z2275 u112 112),Z3436⟩,⟨(R u65 Z835 65),(R u32 Z1589 32),(R u57 Z2505 57),Z3658⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3911,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1060 6),Z1846,Z2823⟩,⟨⟨Z478,Z3998,Z478,Z478⟩,(R u121 Z1261 121),(R u121 Z2102 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4118,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1485 32),(R u48 (R u46 Z2330 46) 48),Z3505⟩,⟨(R u114 Z886 114),(R u65 Z1670 65),(R Z2615 u59 59),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z950 u91 91),Z1741,(R u56 Z2665 56)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3940,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1118 7),(R Z1904 u69 69),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4029,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1321 u122 122),(R (R Z2191 u44 44) u59 59),Z3351⟩,⟨⟨(R u71 Z727 71),Z4160,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1529 u96 96),(R u48 Z2392 48),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z997,Z1777,(R u54 Z2704 54)⟩,⟨⟨(R u65 Z405 65),Z3960,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),(R u71 Z1997 71),Z3098⟩,⟨⟨(R Z601 u5 5),Z4052,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1424 u91 91) u96 96),Z2253,Z3390⟩,⟨(R u1 Z795 1),Z1549,(R Z2430 u112 112),Z3619⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3886,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1035,(R Z1821 u44 44),(R u56 Z2808 56)⟩,⟨⟨Z453,Z3982,Z453,Z453⟩,(R u57 Z1223 57),(R u57 Z2070 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4089,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1466,(R u46 Z2281 46),Z3443⟩,⟨Z850,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122),Z3708⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3917,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1069 6),Z1850,Z2844⟩,⟨⟨(R u27 Z486 27),Z4006,(R u27 Z486 27),(R u27 Z486 27)⟩,(R (R Z1291 u28 28) u58 58),(R u121 Z2109 121),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u7 Z688 7),Z4123,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1490,(R u46 Z2336 46),Z3512⟩,⟨(R u27 Z900 27),(R u65 Z1681 65),Z2626,Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,Z957,Z1751,(R u114 Z2676 114)⟩,⟨⟨(R u1 Z370 1),Z3944,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),(R (R Z1952 u110 110) u118 118),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z567,Z4034,Z567,Z567⟩,(R (R u27 Z1343 27) u28 28),(R (R Z2195 u44 44) u59 59),Z3359⟩,⟨⟨Z735,Z4167,Z735,Z735⟩,Z1534,Z2396,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1001,Z1784,Z2742⟩,⟨⟨Z417,Z3968,Z417,Z417⟩,Z1163,(R u71 Z2003 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z612,Z4058,Z612,Z612⟩,Z1449,Z2263,Z3415⟩,⟨(R u1 Z806 1),Z1575,(R u48 (R u46 Z2437 46) 48),Z3641⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3901,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1043,Z1827,(R u56 Z2812 56)⟩,⟨⟨Z460,Z3988,Z460,Z460⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2078 57),Z3245⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4107,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1477 u125 125),Z2315,Z3488⟩,⟨Z872,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122),Z3715⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3921,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u54 (R u6 Z1076 6) 54),(R (R Z1874 u5 5) u38 38),Z2849⟩,⟨⟨Z504,Z4012,Z504,Z504⟩,Z1296,(R u46 Z2135 46),Z3320⟩,⟨⟨(R u7 Z697 7),Z4130,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1496 32),(R u48 (R u46 Z2345 46) 48),Z3519⟩,⟨(R u27 Z907 27),Z1695,(R (R Z2642 u113 113) u123 123),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,Z925,Z1724,(R u56 Z2652 56)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3930,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1095 70),Z1889,(R Z2856 u120 120)⟩,⟨⟨(R Z526 u91 91),Z4018,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1303,(R (R Z2166 u110 110) u122 122),Z3328⟩,⟨⟨(R u7 Z706 7),Z4138,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,(R u48 Z2384 48),Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3833,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z975 u28 28),Z1763,(R u114 Z2687 114)⟩,⟨⟨(R u1 Z383 1),Z3951,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1139 71),(R u7 Z1976 7),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z577,Z4042,Z577,Z577⟩,(R (R u27 Z1348 27) u59 59),(R Z2217 u123 123),Z3378⟩,⟨(R u32 Z751 32),(R u32 (R u27 Z1539 27) 32),Z2420,Z3602⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,Z1013,Z1796,(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨Z434,Z3975,Z434,Z434⟩,(R u56 (R u32 Z1178 32) 56),(R u56 Z2017 56),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z622,Z4079,Z622,Z622⟩,(R Z1454 u61 61),(R Z2271 u112 112),Z3432⟩,⟨(R u65 Z826 65),(R Z1584 u96 96),(R u57 Z2499 57),Z3653⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3906,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1054 u69 69),Z1839,Z2818⟩,⟨⟨Z472,Z3995,Z472,Z472⟩,(R u121 Z1251 121),(R u121 Z2096 121),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4113,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1482 32),(R (R Z2326 u110 110) u125 125),Z3498⟩,⟨(R u114 Z880 114),(R u1 Z1653 1),Z2607,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z945 u91 91),(R u114 Z1731 114),Z2656⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3936,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1110,(R Z1900 u69 69),(R u56 Z2869 56)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4023,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1318 u122 122),Z2170,Z3337⟩,⟨⟨(R u71 Z721 71),Z4156,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,(R u48 Z2388 48),Z3569⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,Z986,Z1773,(R Z2698 u120 120)⟩,⟨⟨(R u65 Z399 65),Z3957,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R u71 Z1991 71),Z3095⟩,⟨⟨Z590,Z4047,Z590,Z590⟩,Z1421,(R Z2222 u123 123),Z3385⟩,⟨(R (R Z790 u96 96) u112 112),(R u32 Z1544 32),Z2425,Z3616⟩⟩,⟨⟨⟨Z189,Z3883,Z189,Z189⟩,(R Z1027 u5 5),Z1803,(R u54 (R (R Z2778 u38 38) u50 50) 54)⟩,⟨⟨Z443,Z3979,Z443,Z443⟩,(R (R Z1214 u96 96) u120 120),(R (R Z2062 u112 112) u120 120),Z3211⟩,⟨⟨Z633,Z4085,Z633,Z633⟩,Z1460,Z2276,Z3437⟩,⟨(R Z840 u113 113),(R u32 Z1590 32),(R u57 Z2506 57),Z3660⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3912,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1063 6),Z1847,Z2824⟩,⟨⟨(R u27 Z480 27),Z4003,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1263 u91 91),(R u121 Z2104 121),Z3291⟩,⟨⟨(R u70 Z676 70),Z4120,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1486,(R u48 (R u46 Z2332 46) 48),Z3508⟩,⟨(R u114 Z889 114),(R u65 Z1673 65),(R Z2616 u59 59),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,Z951,Z1746,(R u56 Z2666 56)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3941,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1120 7),(R u70 Z1935 70),(R u57 Z2926 57)⟩,⟨⟨Z556,Z4030,Z556,Z556⟩,(R u27 Z1333 27),(R Z2192 u44 44),Z3352⟩,⟨⟨(R u71 Z729 71),Z4161,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1530 u96 96),Z2393,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z998,Z1778,(R u54 Z2707 54)⟩,⟨⟨(R u65 Z408 65),Z3961,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1155 71),(R u71 Z1999 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4053,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1426 u91 91) u96 96),Z2257,Z3405⟩,⟨(R u1 Z798 1),Z1550,(R Z2431 u112 112),Z3620⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3896,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1037,(R Z1823 u44 44),(R u56 Z2809 56)⟩,⟨⟨Z454,Z3983,Z454,Z454⟩,(R u57 Z1225 57),(R u57 Z2072 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4102,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1468,(R u46 Z2283 46),Z3445⟩,⟨Z856,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122),Z3710⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3918,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1071 6),Z1851,Z2845⟩,⟨⟨(R u27 Z490 27),Z4009,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1292 u28 28) u58 58),Z2112,Z3317⟩,⟨⟨(R u7 Z691 7),Z4126,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1492 32),(R u46 Z2339 46),Z3514⟩,⟨Z902,(R u65 Z1684 65),Z2627,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3829,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z961,Z1752,(R u114 Z2677 114)⟩,⟨⟨(R u1 Z373 1),Z3945,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),Z1958,(R u121 Z2944 121)⟩,⟨⟨Z569,Z4036,Z569,Z569⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2196 u59 59),Z3372⟩,⟨Z739,(R u32 (R u27 Z1535 27) 32),Z2398,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1002,Z1786,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z421,Z3969,Z421,Z421⟩,(R u32 Z1168 32),(R u71 Z2004 71),(R Z3104 u122 122)⟩,⟨⟨Z613,Z4060,Z613,Z613⟩,(R Z1450 u61 61),Z2264,Z3417⟩,⟨(R u1 Z811 1),Z1576,(R u48 (R u46 Z2439 46) 48),Z3644⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3902,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1045,Z1828,(R u56 Z2813 56)⟩,⟨⟨Z463,Z3991,Z463,Z463⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2080 57),Z3246⟩,⟨⟨(R u6 Z650 6),Z4108,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),Z2317,Z3489⟩,⟨Z873,Z1640,(R (R (R u114 Z2593 114) u118 118) u122 122),Z3716⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3922,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u54 (R u6 Z1077 6) 54),Z1880,Z2850⟩,⟨⟨Z507,Z4013,Z507,Z507⟩,Z1297,(R (R Z2141 u44 44) u58 58),Z3321⟩,⟨⟨(R u7 Z700 7),Z4131,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1497 32),(R u46 Z2348 46),Z3521⟩,⟨Z911,(R (R Z1716 u38 38) u50 50),(R (R Z2644 u113 113) u123 123),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3791,(R u1 Z16 1),(R u1 Z16 1)⟩,Z928,(R u114 Z1725 114),(R u56 Z2653 56)⟩,⟨⟨Z315,Z3933,Z315,Z315⟩,(R u70 Z1097 70),Z1890,(R Z2857 u120 120)⟩,⟨⟨Z527,Z4020,Z527,Z527⟩,Z1306,(R Z2167 u122 122),Z3331⟩,⟨⟨(R u71 Z714 71),Z4139,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,(R u48 Z2385 48),Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3835,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z976 u28 28),Z1768,(R u114 Z2688 114)⟩,⟨⟨(R u1 Z386 1),Z3952,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u7 Z1977 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z578,Z4043,Z578,Z578⟩,Z1415,(R Z2219 u123 123),Z3380⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 (R u27 Z1540 27) 32),Z2421,Z3613⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,Z1019,Z1797,(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨Z437,Z3976,Z437,Z437⟩,(R u56 (R u32 Z1181 32) 56),(R u56 (R u48 Z2019 48) 56),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z625,Z4080,Z625,Z625⟩,Z1455,(R Z2272 u112 112),Z3433⟩,⟨(R u65 Z830 65),(R (R Z1585 u91 91) u96 96),(R u57 Z2502 57),Z3654⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3907,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1055 u69 69),Z1840,Z2819⟩,⟨⟨Z474,Z3996,Z474,Z474⟩,(R u121 Z1252 121),(R u121 Z2098 121),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4114,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1483 32),(R (R Z2327 u110 110) u125 125),Z3500⟩,⟨Z882,(R u1 Z1655 1),Z2610,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z948 u91 91),(R u114 Z1733 114),Z2657⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3937,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1113 7),(R Z1901 u69 69),(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4026,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1319 u122 122),Z2185,Z3339⟩,⟨⟨(R u71 Z723 71),Z4157,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,(R u48 Z2389 48),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z987,Z1774,Z2700⟩,⟨⟨(R u65 Z402 65),Z3958,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1150 71),(R u71 Z1993 71),Z3096⟩,⟨⟨Z596,Z4049,Z596,Z596⟩,(R (R Z1422 u91 91) u96 96),Z2251,Z3386⟩,⟨(R (R Z791 u96 96) u112 112),(R u27 Z1545 27),Z2427,Z3617⟩⟩,⟨⟨⟨Z190,Z3884,Z190,Z190⟩,Z1032,Z1809,Z2806⟩,⟨⟨Z450,Z3980,Z450,Z450⟩,Z1216,Z2064,Z3231⟩,⟨⟨(R u6 Z635 6),Z4087,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1462,(R u46 Z2277 46),Z3439⟩,⟨Z845,(R u32 Z1595 32),(R Z2511 u50 50),Z3661⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3915,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1065 6),Z1848,Z2832⟩,⟨⟨Z481,Z4004,Z481,Z481⟩,Z1269,(R u121 Z2106 121),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z682 u110 110),Z4121,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1487,(R u48 (R u46 Z2333 46) 48),Z3509⟩,⟨Z892,(R u65 Z1675 65),(R Z2618 u59 59),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,Z1748,Z2667⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3942,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1122 7),(R u70 Z1938 70),(R u57 Z2927 57)⟩,⟨⟨Z561,Z4031,Z561,Z561⟩,(R u27 Z1334 27),(R (R Z2193 u44 44) u59 59),Z3353⟩,⟨⟨(R u71 Z730 71),Z4165,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1531 u96 96),Z2394,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z999,Z1780,Z2712⟩,⟨⟨(R u65 Z409 65),Z3962,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1156 71),(R u71 Z2000 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z604 u5 5),Z4054,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1428,Z2258,Z3412⟩,⟨(R u1 Z802 1),(R u27 Z1552 27),(R Z2432 u112 112),Z3632⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u38 38),Z3897,(R (R u6 (R Z264 u5 5) 6) u38 38),(R (R u6 (R Z264 u5 5) 6) u38 38)⟩,Z1039,(R Z1824 u44 44),(R u56 Z2810 56)⟩,⟨⟨Z457,Z3984,Z457,Z457⟩,(R u57 Z1226 57),(R u57 Z2074 57),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4103,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1471,(R Z2302 u61 61),Z3446⟩,⟨(R Z868 u50 50),(R (R u32 Z1611 32) u64 64),(R (R u114 (R Z2590 u113 113) 114) u118 118),Z3712⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3919,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u54 (R u6 Z1073 6) 54),Z1852,Z2846⟩,⟨⟨(R u27 Z493 27),Z4010,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1293 u28 28) u58 58),Z2117,Z3318⟩,⟨⟨(R u7 Z694 7),Z4127,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1493 32),(R u48 (R u46 Z2341 46) 48),Z3515⟩,⟨(R u27 Z903 27),(R Z1687 u113 113),Z2630,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3830,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z972 u28 28),Z1754,Z2681⟩,⟨⟨(R u1 Z376 1),Z3946,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1129 7),(R u7 Z1965 7),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z574,Z4037,Z574,Z574⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2198,Z3373⟩,⟨(R u32 Z745 32),(R u32 Z1536 32),Z2399,Z3591⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,Z1003,Z1789,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z424,Z3970,Z424,Z424⟩,(R u56 Z1170 56),Z2005,Z3158⟩,⟨⟨Z616,Z4061,Z616,Z616⟩,(R Z1451 u61 61),Z2265,Z3424⟩,⟨Z814,(R (R Z1581 u91 91) u96 96),(R u48 Z2444 48),Z3645⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3903,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1048,Z1829,(R u56 Z2814 56)⟩,⟨⟨Z466,Z3992,Z466,Z466⟩,(R u57 Z1234 57),(R u57 Z2081 57),Z3247⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4110,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1479 u125 125),Z2320,Z3491⟩,⟨(R u114 Z875 114),(R u1 Z1644 1),Z2594,Z3718⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3927,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z1883,(R Z2853 u120 120)⟩,⟨⟨Z513,Z4014,Z513,Z513⟩,Z1298,Z2145,Z3323⟩,⟨⟨(R u7 Z701 7),Z4134,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,(R u46 (R Z2354 u38 38) 46),Z3522⟩,⟨(R u27 Z913 27),(R (R Z1718 u38 38) u50 50),(R Z2645 u123 123),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3792,(R u1 Z17 1),(R u1 Z17 1)⟩,Z931,(R u114 Z1727 114),(R u56 Z2654 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3934,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),Z1892,(R u56 (R u54 Z2860 54) 56)⟩,⟨⟨Z528,Z4021,Z528,Z528⟩,Z1312,(R (R Z2168 u110 110) u122 122),Z3333⟩,⟨⟨(R u71 Z717 71),Z4153,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1516,(R u48 Z2386 48),Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3837,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z977 u28 28),Z1769,(R u114 Z2689 114)⟩,⟨⟨Z391,Z3955,Z391,Z391⟩,(R u71 Z1144 71),(R u7 Z1978 7),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z579,Z4045,Z579,Z579⟩,Z1416,(R Z2220 u123 123),Z3382⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 (R u27 Z1541 27) 32),Z2422,Z3614⟩⟩,⟨⟨⟨Z187,Z3881,Z187,Z187⟩,Z1022,Z1798,(R u54 Z2762 54)⟩,⟨⟨Z440,Z3977,Z440,Z440⟩,Z1190,(R u56 (R u48 Z2028 48) 56),(R (R (R (R Z3209 u110 110) u118 118) u122 122) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4081,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1457,(R Z2274 u112 112),Z3434⟩,⟨(R u65 Z832 65),(R Z1586 u91 91),(R u57 Z2503 57),Z3656⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3908,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1057,Z1841,Z2821⟩,⟨⟨(R u27 Z477 27),Z3997,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u121 Z1260 121),(R u121 Z2100 121),(R Z3261 u125 125)⟩,⟨⟨(R u70 Z670 70),Z4117,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1484 32),(R Z2328 u125 125),Z3501⟩,⟨(R u114 Z884 114),(R u1 Z1656 1),Z2613,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z949 u91 91),(R u114 Z1736 114),(R u56 Z2664 56)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3938,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1116 7),(R Z1902 u69 69),(R u56 Z2878 56)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4027,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1320 u122 122),Z2188,Z3341⟩,⟨⟨(R u71 Z726 71),Z4159,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1528 u96 96),(R u48 Z2390 48),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z991,Z1775,(R u54 Z2701 54)⟩,⟨⟨(R u65 Z403 65),Z3959,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1152 71),(R u71 Z1994 71),Z3097⟩,⟨⟨Z599,Z4051,Z599,Z599⟩,(R (R Z1423 u91 91) u96 96),Z2252,Z3388⟩,⟨Z792,(R u27 Z1547 27),(R Z2429 u112 112),Z3618⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3885,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1034,(R Z1820 u44 44),(R u56 Z2807 56)⟩,⟨⟨Z451,Z3981,Z451,Z451⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2067 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4088,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1465,(R u46 Z2280 46),Z3441⟩,⟨Z847,(R u32 Z1601 32),(R u114 Z2583 114),Z3707⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3916,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u54 (R u6 Z1067 6) 54),Z1849,Z2843⟩,⟨⟨(R u27 Z484 27),Z4005,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1286,(R u121 Z2107 121),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z686,Z4122,Z686,Z686⟩,Z1488,(R u46 Z2335 46),Z3510⟩,⟨Z898,(R u65 Z1679 65),(R Z2619 u59 59),Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3827,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,Z1749,(R u114 Z2675 114)⟩,⟨⟨Z368,Z3943,Z368,Z368⟩,(R u7 Z1124 7),(R u70 Z1944 70),(R u57 Z2928 57)⟩,⟨⟨Z563,Z4032,Z563,Z563⟩,(R u27 Z1339 27),(R (R Z2194 u44 44) u59 59),Z3355⟩,⟨⟨(R u71 Z732 71),Z4166,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1533 u96 96),Z2395,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1000,Z1783,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z411 65),Z3967,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1158,(R u71 Z2002 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z610,Z4057,Z610,Z610⟩,Z1430,Z2259,Z3413⟩,⟨(R u1 Z804 1),(R u27 Z1553 27),(R Z2433 u112 112),Z3633⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3900,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1041,(R Z1825 u44 44),(R u56 Z2811 56)⟩,⟨⟨Z459,Z3987,Z459,Z459⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4104,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1476 u125 125),Z2313,Z3479⟩,⟨(R Z870 u50 50),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3713⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3920,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1074 6),Z1866,Z2847⟩,⟨⟨Z496,Z4011,Z496,Z496⟩,(R (R Z1295 u28 28) u58 58),(R u46 Z2124 46),Z3319⟩,⟨⟨(R u7 Z695 7),Z4129,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1494 32),(R u48 (R u46 Z2342 46) 48),Z3517⟩,⟨Z905,Z1693,(R (R Z2641 u113 113) u123 123),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3831,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z973 u28 28),Z1757,Z2682⟩,⟨⟨(R u1 Z377 1),Z3947,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1130 7),(R u7 Z1968 7),Z3052⟩,⟨⟨Z575,Z4038,Z575,Z575⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2201,Z3375⟩,⟨(R u48 Z746 48),(R u32 Z1537 32),Z2401,Z3593⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,Z1004,Z1794,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z431,Z3973,Z431,Z431⟩,(R u56 (R u32 Z1172 32) 56),Z2011,(R u54 (R u46 Z3178 46) 54)⟩,⟨⟨Z618,Z4062,Z618,Z618⟩,(R Z1452 u61 61),Z2269,Z3425⟩,⟨(R u65 Z821 65),(R (R Z1582 u91 91) u96 96),(R u48 (R u46 Z2450 46) 48),Z3651⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3904,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),Z1833,(R u56 Z2815 56)⟩,⟨⟨Z468,Z3993,Z468,Z468⟩,(R u57 Z1235 57),(R u57 Z2083 57),Z3257⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4111,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1480 u125 125),(R (R Z2323 u110 110) u125 125),Z3495⟩,⟨Z876,(R u1 Z1649 1),Z2604,Z3719⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3928,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),Z1884,(R Z2854 u120 120)⟩,⟨⟨(R Z521 u91 91),Z4015,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1300,Z2158,Z3325⟩,⟨⟨(R u7 Z703 7),Z4135,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1506,Z2382,Z3524⟩,⟨(R u27 Z916 27),Z1721,(R (R Z2646 u113 113) u123 123),Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
