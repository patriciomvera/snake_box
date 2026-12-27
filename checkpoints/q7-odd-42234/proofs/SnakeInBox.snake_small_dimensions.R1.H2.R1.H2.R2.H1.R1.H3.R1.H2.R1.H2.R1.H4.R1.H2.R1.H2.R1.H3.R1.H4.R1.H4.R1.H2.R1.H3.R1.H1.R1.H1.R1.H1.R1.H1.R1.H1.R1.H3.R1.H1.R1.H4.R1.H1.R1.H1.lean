import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2465177 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2023651) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 11274616849) (lf 2617548835) (lf 2617548835)) (lf 105016045559979) (lf 51682885648406)) (node (node (lf 647175) (lf 141304358772929) (lf 647175) (lf 647175)) (node (lf 26940786647049) (lf 123157382692916) (lf 26940786647049) (lf 26940786647049)) (lf 864796144299262110) (lf 12913288357382309134366)) (node (node (lf 7822230220957683957892) (lf 3178801) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218149) (lf 139653010145376) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 120407194820755) (lf 12080021509) (lf 120407194820755) (lf 120407194820755)) (lf 252230719546621972) (lf 14027432133) (lf 62129722712141))) (node (node (node (lf 1597603) (lf 141303956054201) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 15301640209) (lf 15235080355) (lf 15235080355)) (lf 33539064504349) (lf 1108007568553853078)) (node (node (lf 270353) (lf 3260675) (lf 270353) (lf 270353)) (node (lf 128105521160357) (lf 12483166266) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171377) (lf 140202699579551)) (node (node (lf 118208171532435) (lf 3227973) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819243183) (lf 16643981424) (lf 12819243183) (lf 12819243183)) (lf 15638077639) (lf 128108474179749)) (node (node (lf 6241624093) (lf 835589) (lf 6241624093) (lf 6241624093)) (lf 846776247694688404) (lf 14027448519) (lf 139104127639781))) (node (node (node (lf 1122439) (lf 17181941996) (lf 1122439) (lf 1122439)) (node (lf 99517145063587) (lf 102264782405656) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 136903762026649)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 10994736881380318609451) (lf 14631469140) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 4765294659) (lf 53332488618016)) (node (node (lf 84122774184073) (lf 3342673) (lf 84122774184073) (lf 84122774184073)) (lf 106114751783085) (lf 1044953874094915720) (lf 495452590436827174)) (node (node (lf 4228112407) (lf 11274616839) (lf 4228112407) (lf 4228112407)) (lf 3825541145) (lf 123709085573325) (lf 62129856929839))) (node (node (node (lf 630829) (lf 141304358887647) (lf 630829) (lf 630829)) (node (lf 56627600613411) (lf 116559507521576) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 68725987057693)) (node (node (lf 83417800140907063963435012) (lf 3244315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009387) (lf 138552827412566) (lf 4094009387) (lf 4094009387)) (lf 46734412128323) (lf 6913040483)) (node (node (lf 7969822190145161576596) (lf 3309935) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 981897982156300482) (lf 131407546245323)) (node (node (lf 53328528793625) (lf 15301640199) (lf 53328528793625) (lf 53328528793625)) (lf 136901614182553) (lf 50583239802900) (lf 139654017663182)))) (node (node (node (node (lf 286739) (lf 17114800375) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 12482723857) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 135804653084887)) (node (node (lf 1302673) (lf 141303956119745) (lf 1302673) (lf 1302673)) (node (lf 252227970163589128) (lf 12080513076) (lf 252227970163589128) (lf 252227970163589128)) (lf 1144019871287591070) (lf 123710025195679)) (node (node (lf 47830433718291) (lf 3326257) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719399) (lf 136354743648356) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 59930162274341)) (node (node (lf 981871590655615122) (lf 1572869) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973740197) (lf 1695823) (lf 59930565189677))) (node (node (node (lf 172037) (lf 1153058410315055288) (lf 172037) (lf 172037)) (node (lf 1351717) (lf 15704342545) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 119311441764505)) (node (node (lf 1319057) (lf 3326211) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123428) (lf 14228652116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728433) (lf 9371954918371161129118)) (node (node (lf 963857191810515078) (lf 3162439) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (lf 15638077637) (lf 8707908163813707907236)) (node (node (lf 10805813397) (lf 917509) (lf 10805813397) (lf 10805813397)) (lf 4228276247) (lf 14966972619) (lf 139104127639725))) (node (node (node (lf 1122313) (lf 16980476092) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 14630977560) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 16711884953)) (node (node (lf 12013756563) (lf 3260687) (lf 12013756563) (lf 12013756563)) (node (lf 129204227498147) (lf 128657088397396) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 141302345490641)) (node (node (lf 119307817394327) (lf 3342685) (lf 119307817394327) (lf 119307817394327)) (lf 864788446912544912) (lf 1486230763086635074) (lf 16712016041)) (node (node (lf 10805829783) (lf 12482723847) (lf 10805829783) (lf 10805829783)) (lf 66524279119913) (lf 5839167571) (lf 69826572574799))) (node (node (node (lf 1679505) (lf 140204310257855) (lf 1679505) (lf 1679505)) (node (lf 56628003266595) (lf 125355600674856) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705583) (lf 12839492374438441746460)) (node (node (lf 99516071190675) (lf 3277089) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 1785958) (lf 7315267629) (lf 7315267629)) (lf 11953868503918561476612) (lf 7181492323)) (node (node (lf 1269787) (lf 57349) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 5167996997) (lf 131407411962059)) (node (node (lf 106113677910169) (lf 15704342535) (lf 106113677910169) (lf 106113677910169)) (lf 1116994424494424216) (lf 14497259716) (lf 62129856946257)))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 14227767313) (lf 6644129827) (lf 6644129827)) (lf 102816351084699) (lf 122609976533143)) (node (node (lf 1433735) (lf 1157564758855778496) (lf 1433735) (lf 1433735)) (node (lf 128104447402149) (lf 12886425658) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 140202833862863)) (node (node (lf 2080563219) (lf 3309885) (lf 2080563219) (lf 2080563219)) (node (lf 4228243499) (lf 917606) (lf 4228243499) (lf 4228243499)) (lf 14430036163) (lf 486444291670442020)) (node (node (lf 1286173) (lf 14362001413) (lf 1286173) (lf 1286173)) (lf 99517816152213) (lf 7449747535) (lf 62129722662989))) (node (node (node (lf 1220741) (lf 68726792364093) (lf 1220741) (lf 1220741)) (node (lf 55528894275619) (lf 16643981329) (lf 55528894275619) (lf 55528894275619)) (lf 11658900734477227884572) (lf 16711885015)) (node (node (lf 1543675923) (lf 3227913) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 15302393956) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197630113) (lf 53332690051153)) (node (node (lf 31338296188951) (lf 3162443) (lf 31338296188951) (lf 31338296188951)) (lf 8781505959783715651750) (lf 15637979273) (lf 61029808365639)) (node (node (lf 1302559) (lf 16912449541) (lf 1302559) (lf 1302559)) (lf 34088618967062) (lf 16040845519) (lf 1135037413930598572))) (node (node (node (lf 6198790635083801870468) (lf 8523726942) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229502117) (lf 128653061865496) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 14899962010)) (node (node (lf 46730922074131) (lf 3195157) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167055019) (lf 139652204838996) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 141302345375905)) (node (node (lf 88520954912905) (lf 3318163) (lf 88520954912905) (lf 88520954912905)) (lf 434227) (lf 129206509478091) (lf 59930565173291)) (node (node (lf 12819095707) (lf 14227767303) (lf 12819095707) (lf 12819095707)) (lf 106115288703129) (lf 5839151123) (lf 61030076833839))) (node (node (node (lf 1417373) (lf 1153061708849987774) (lf 1417373) (lf 1417373)) (node (lf 96218610196643) (lf 136350717116456) (lf 96218610196643) (lf 96218610196643)) (lf 11732696719070832476190) (lf 69825498701911)) (node (node (lf 117110136283283) (lf 3309861) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 16913219708) (lf 11879686315) (lf 11879686315)) (lf 15369543875) (lf 7181459491)) (node (node (lf 1270031589472165906) (lf 139269) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 33538661834789) (lf 6241787981) (lf 1071986469458690250)) (node (node (lf 123705863938201) (lf 16643981319) (lf 123705863938201) (lf 123705863938201)) (lf 34638710399019) (lf 14295793812) (lf 62129789829168)))) (node (node (node (node (lf 1335431) (lf 136905775456441) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 1785873) (lf 12013838499) (lf 12013838499)) (lf 846779546229620890) (lf 999917878962077846)) (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 128105521160359) (lf 123157785346106) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744825) (lf 122610245099679)) (node (node (lf 84023517438318590189256710) (lf 3309887) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449600047) (lf 15704391786) (lf 7449600047) (lf 7449600047)) (lf 14564253893) (lf 128108474425509)) (node (node (lf 4093911069) (lf 15033171973) (lf 4093911069) (lf 4093911069)) (lf 6936804533563976614036) (lf 6375989319) (lf 68726792429645))) (node (node (node (lf 73735) (lf 68726725247036) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 17046683665) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187741) (lf 136904298930389)) (node (node (lf 5570224147) (lf 3195149) (lf 5570224147) (lf 5570224147)) (node (lf 58827831894059) (lf 16644571256) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595480224) (lf 53332622934096)) (node (node (lf 252215324504653832) (lf 3342667) (lf 252215324504653832) (lf 252215324504653832)) (lf 11215841098488869093392) (lf 15638143113) (lf 60480052543558)) (node (node (lf 6375612447) (lf 1187847) (lf 6375612447) (lf 6375612447)) (lf 1515577) (lf 62128917192781) (lf 1957999))) (node (node (node (lf 237573) (lf 69826371108926) (lf 237573) (lf 237573)) (node (lf 8412526040113556504708) (lf 139648178307096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401697948) (lf 53332555767885)) (node (node (lf 29139004497941) (lf 3227927) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064430763) (lf 14362132566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235342531) (lf 1153045214564843680)) (node (node (lf 119309428007061) (lf 3178861) (lf 119309428007061) (lf 119309428007061)) (lf 483379) (lf 120410416439491) (lf 495455339819909162)) (node (node (lf 14966841503) (lf 1785863) (lf 14966841503) (lf 14966841503)) (lf 136901614280857) (lf 51132995624981) (lf 69826438291503))) (node (node (node (lf 253969) (lf 141304359002337) (lf 253969) (lf 253969)) (node (lf 1384489) (lf 12886376500) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 69825364418639)) (node (node (lf 117110136348821) (lf 3195179) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 128657893703776) (lf 11879686309) (lf 11879686309)) (lf 14295867589) (lf 15369789603)) (node (node (lf 102814874558611) (lf 10200743941) (lf 102814874558611) (lf 102814874558611)) (lf 31339638464533) (lf 7315628109) (lf 1071985919098699946)) (node (node (lf 8264866511433774596240) (lf 17046683655) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 279256166205636634) (lf 52232641470487) (lf 811091))))) (node (node (node (node (node (lf 286725) (lf 2023603) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 11275477032) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 47834259308566)) (node (node (lf 385055) (lf 141304224751841) (lf 385055) (lf 385055)) (node (lf 2066251531580122365960) (lf 125356405981236) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1144019871287689390) (lf 123710025195735)) (node (node (lf 7822230220957885309060) (lf 3211569) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906349229) (lf 15301656676) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 59930162520133)) (node (node (lf 120409073901723) (lf 12080685108) (lf 120409073901723) (lf 120409073901723)) (lf 270245118056103956) (lf 15906513101) (lf 62129722712109))) (node (node (node (lf 873787397950718084) (lf 136904835801273) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 15302008932) (lf 12013887651) (lf 12013887651)) (lf 68723570860085) (lf 123709622509781)) (node (node (lf 401425) (lf 3285391) (lf 401425) (lf 401425)) (node (lf 128105521225897) (lf 136351925076026) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171361) (lf 9371954918371161194702)) (node (node (lf 711652314142883974) (lf 3260741) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040468655) (lf 16912449648) (lf 16040468655) (lf 16040468655)) (lf 14027382921) (lf 130307497435301)) (node (node (lf 10805813403) (lf 1089638) (lf 10805813403) (lf 10805813403)) (lf 846777897163456660) (lf 14966989007) (lf 130307900350669))) (node (node (node (lf 1237127) (lf 140754468831420) (lf 1237127) (lf 1237127)) (node (lf 125905424130211) (lf 12886147096) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 16711950553)) (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (node (lf 102816082665643) (lf 123159530176596) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 123710025179345)) (node (node (lf 101715094462613) (lf 3162451) (lf 101715094462613) (lf 101715094462613)) (lf 106114751783081) (lf 1044953874766020744) (lf 16712016101)) (node (node (lf 6375596055) (lf 11275395112) (lf 6375596055) (lf 6375596055)) (lf 8120639529) (lf 15101206735) (lf 69826572574823))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3154452519) (lf 117659019165736) (lf 3154452519) (lf 3154452519)) (lf 4228341807) (lf 68725718556749)) (node (node (lf 83418980732527781374738436) (lf 3277083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234859) (lf 139652339056726) (lf 7315234859) (lf 7315234859)) (lf 55530505150531) (lf 7181475939)) (node (node (lf 7969822186296669536392) (lf 3252619) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550840499) (lf 1053955576194228418) (lf 131407546245291)) (node (node (lf 53328528777241) (lf 15301927012) (lf 53328528777241) (lf 53328528777241)) (lf 864792845361676440) (lf 46734747664404) (lf 139654017663150)))) (node (node (node (node (lf 548883) (lf 16712130775) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 12483436602) (lf 3422871587) (lf 3422871587)) (lf 105015911276715) (lf 135804250415303)) (node (node (lf 1433745) (lf 1157564759124410592) (lf 1433745) (lf 1433745)) (node (lf 252227970163572744) (lf 136351522422836) (lf 252227970163572744) (lf 252227970163572744)) (lf 1144019321196232862) (lf 123710025162959)) (node (node (lf 2080579607) (lf 3178813) (lf 2080579607) (lf 2080579607)) (node (lf 4228259887) (lf 138553766936676) (lf 4228259887) (lf 4228259887)) (lf 12027664488512300269574) (lf 59380406698052)) (node (node (lf 981886983952629915) (lf 1572997) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716973740181) (lf 5436465227) (lf 68726792478797))) (node (node (node (lf 303109) (lf 1121531562716496056) (lf 303109) (lf 303109)) (node (lf 29139809902627) (lf 15704662122) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 15101272279)) (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (node (lf 8560081976655523119240) (lf 14362869846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 9371954918370892693662)) (node (node (lf 1253401) (lf 3211591) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 139654889193596) (lf 12819226791) (lf 12819226791)) (lf 14027366537) (lf 1044961022799544484)) (node (node (lf 12684894365) (lf 1089648) (lf 12684894365) (lf 12684894365)) (lf 3422871575) (lf 16040714443) (lf 139104127590605))) (node (node (node (lf 9739988966106397196292) (lf 140754468831420) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413531813) (lf 123155503644696) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 9150593986187843240088)) (node (node (lf 801725406134829203) (lf 3293455) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129205167038635) (lf 14227996756) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 123710025113761)) (node (node (lf 101715094462601) (lf 3162463) (lf 101715094462601) (lf 101715094462601)) (lf 864788446912512144) (lf 1486246156383649867) (lf 136355080077480)) (node (node (lf 12819112095) (lf 12483354682) (lf 12819112095) (lf 12819112095)) (lf 66524279119897) (lf 5704933443) (lf 69826572574767))) (node (node (node (lf 1286277) (lf 140203773386943) (lf 1286277) (lf 1286277)) (node (lf 6912532515) (lf 11275124776) (lf 6912532515) (lf 6912532515)) (lf 69823216705567) (lf 12839492372788570325020)) (node (node (lf 117108257235091) (lf 3178789) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009381) (lf 15705260138) (lf 4094009381) (lf 4094009381)) (lf 11953940561512599404548) (lf 6913024067)) (node (node (lf 32437539397651) (lf 1105925) (lf 32437539397651) (lf 32437539397651)) (lf 12550824083) (lf 6241755211) (lf 131407411962027)) (node (node (lf 123705863954585) (lf 15704580202) (lf 123705863954585) (lf 123705863954585)) (lf 1116998273120665752) (lf 118761551593620) (lf 62129856716849)))) (node (node (node (node (lf 1335429) (lf 141303956300009) (lf 1335429) (lf 1335429)) (node (lf 3615787041520735256611) (lf 14228267092) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855787295844221098) (lf 135804653068439)) (node (node (lf 1695879) (lf 1157563659344150720) (lf 1695879) (lf 1695879)) (node (lf 101716705222823) (lf 116560715481146) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744829) (lf 140202833862815)) (node (node (lf 47830836371475) (lf 3211583) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449468971) (lf 16643981414) (lf 7449468971) (lf 7449468971)) (lf 14430101703) (lf 59380406452260)) (node (node (lf 4093878299) (lf 14362386518) (lf 4093878299) (lf 4093878299)) (lf 103916265447573) (lf 5302214727) (lf 62129722662957))) (node (node (node (lf 1351813) (lf 8389492828) (lf 1351813) (lf 1351813)) (node (lf 29140078370853) (lf 16644186232) (lf 29140078370853) (lf 29140078370853)) (lf 11658900734476825231388) (lf 14564384921)) (node (node (lf 1812111379) (lf 3293449) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 1572966) (lf 1400875) (lf 1400875)) (lf 7121298999747529801888) (lf 53332690051105)) (node (node (lf 18143619751945) (lf 3195211) (lf 18143619751945) (lf 18143619751945)) (lf 1450033) (lf 15638143185) (lf 61029808365607)) (node (node (lf 2214846491) (lf 16912523388) (lf 2214846491) (lf 2214846491)) (lf 30789681332246) (lf 8781650092566125297862) (lf 1067481769849749676))) (node (node (node (lf 237585) (lf 8523726910) (lf 237585) (lf 237585)) (node (lf 6641602578041397330052) (lf 10201464856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 122060489179290)) (node (node (lf 29139004465171) (lf 3227925) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167022243) (lf 14631485526) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 1153045214564909264)) (node (node (lf 101715631349909) (lf 3342687) (lf 101715631349909) (lf 101715631349909)) (lf 3959857203) (lf 120410282221763) (lf 61030076801067)) (node (node (lf 14966579355) (lf 14228185172) (lf 14966579355) (lf 14966579355)) (lf 136902151184565) (lf 12470386349580669698066) (lf 69826438324303))) (node (node (node (lf 1679517) (lf 1153061708313116862) (lf 1679517) (lf 1679517)) (node (lf 92370185240710) (lf 138549740404776) (lf 92370185240710) (lf 92370185240710)) (lf 106115691405487) (lf 53332690001951)) (node (node (lf 99516339658901) (lf 3326245) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 17047437438) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 106993846205060452603936802)) (node (node (lf 1270046982769180699) (lf 1187845) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 33538661834773) (lf 7315529805) (lf 1071986469458690218)) (node (node (lf 123708011454621) (lf 16644104312) (lf 123708011454621) (lf 123708011454621)) (lf 34638576115755) (lf 118761551593620) (lf 508967238280806448)))) (node (node (node (node (lf 1597575) (lf 136905775325369) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 1786001) (lf 15235063971) (lf 15235063971)) (lf 855786745484361882) (lf 1108007568621101206)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716705222821) (lf 125356808634426) (lf 101716705222821) (lf 101716705222821)) (lf 106115691323553) (lf 140202699612367)) (node (node (lf 87421443301523) (lf 3350935) (lf 87421443301523) (lf 87421443301523)) (node (lf 4058562945784431853606) (lf 136355146301546) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 15637995717) (lf 130307497681093)) (node (node (lf 6241394717) (lf 15033475168) (lf 6241394717) (lf 6241394717)) (lf 846777897163571364) (lf 7449731143) (lf 68726792429613))) (node (node (node (lf 188423) (lf 68726725247036) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 17046839422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472891) (lf 123709622493337)) (node (node (lf 5570256915) (lf 3244301) (lf 5570256915) (lf 5570256915)) (node (lf 58827831861283) (lf 16913006716) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 53332622934048)) (node (node (lf 252219172996694024) (lf 3178833) (lf 252219172996694024) (lf 252219172996694024)) (lf 11216124826914795126800) (lf 1044953874766020804) (lf 60480052543526)) (node (node (lf 2080595991) (lf 1105937) (lf 2080595991) (lf 2080595991)) (lf 3825639465) (lf 12396644407632502292496) (lf 62129856929895))) (node (node (node (lf 368645) (lf 141304358953199) (lf 368645) (lf 368645)) (node (lf 8412526040113757855876) (lf 98967321215016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401632412) (lf 68725987057749)) (node (node (lf 46731190542357) (lf 3277079) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064422562) (lf 128657222615126) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235375299) (lf 9445746397715736690848)) (node (node (lf 119309428007049) (lf 3309933) (lf 119309428007049) (lf 119309428007049)) (lf 417827) (lf 129206509461699) (lf 486447590205374506)) (node (node (lf 8191210140627843104918) (lf 1785991) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288604825) (lf 46734814781461) (lf 110620845065368920025317422))) (node (node (node (lf 385041) (lf 141304359002305) (lf 385041) (lf 385041)) (node (lf 26940786663461) (lf 116560312827956) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 69825364418591)) (node (node (lf 6641530511650192507012) (lf 3244331) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685025453) (lf 15033303136) (lf 12685025453) (lf 12685025453)) (lf 15369609413) (lf 15772442819)) (node (node (lf 120407060603027) (lf 10201636888) (lf 120407060603027) (lf 120407060603027)) (lf 33538661720085) (lf 14027432139) (lf 1941613)) (node (node (lf 8265006124671624773776) (lf 17046757502) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 279256166205571098) (lf 47834326425623) (lf 811059))))) (node (node (node (node (node (lf 548869) (lf 1859763) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 12080021521) (lf 3422855203) (lf 3422855203)) (lf 103916399648939) (lf 51682885550102)) (node (node (lf 647215) (lf 141304224751809) (lf 647215) (lf 647215)) (node (lf 252227970163589156) (lf 12080431156) (lf 252227970163589156) (lf 252227970163589156)) (lf 1144019871287689374) (lf 123710025195727)) (node (node (lf 1237015) (lf 3244337) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 128658162139236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834057990211) (lf 59930162520101)) (node (node (lf 120409073868947) (lf 12482723845) (lf 120409073868947) (lf 120409073868947)) (lf 270246767524872212) (lf 15906480325) (lf 68726792478821))) (node (node (node (lf 1089541) (lf 1153058410315186392) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 835601) (lf 15235113123) (lf 15235113123)) (lf 68723570860077) (lf 14564384981)) (node (node (lf 663569) (lf 3293443) (lf 663569) (lf 663569)) (node (lf 128104984289417) (lf 138550948364346) (lf 128104984289417) (lf 128104984289417)) (lf 141300197728441) (lf 8265145767599913156766)) (node (node (lf 963853893275631750) (lf 3293509) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11745452199) (lf 17046683760) (lf 11745452199) (lf 11745452199)) (lf 15638143175) (lf 1062977070778040516)) (node (node (lf 10537361557) (lf 15704342533) (lf 10537361557) (lf 10537361557)) (lf 4228325415) (lf 16040730831) (lf 130307900350637))) (node (node (node (lf 1368199) (lf 17181941948) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 116558433779736) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 15101272217)) (node (node (lf 10403111059) (lf 3211535) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 125358553464916) (lf 129204361732267) (lf 129204361732267)) (lf 5570601027) (lf 141302345490649)) (node (node (lf 119307280507029) (lf 3178845) (lf 119307280507029) (lf 119307280507029)) (lf 106114751766697) (lf 1044953874766004360) (lf 136904835899561)) (node (node (lf 6375858207) (lf 12080021511) (lf 6375858207) (lf 6375858207)) (lf 8120639513) (lf 15101206733) (lf 62129856897103))) (node (node (node (lf 1286289) (lf 140204310388959) (lf 1286289) (lf 1286289)) (node (lf 56628003282983) (lf 14631108648) (lf 56628003282983) (lf 56628003282983)) (lf 4228341791) (lf 68725718556701)) (node (node (lf 83418980840616371454885892) (lf 3178785) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288703013) (lf 15034171488) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 6778806339)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148170915) (lf 1053962173398221003) (lf 130307900334283)) (node (node (lf 10625473221738958618640) (lf 835591) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1116998273120764072) (lf 50583239688212) (lf 131407344681134)))) (node (node (node (node (lf 548899) (lf 17114783959) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 1572881) (lf 6644097059) (lf 6644097059)) (lf 105015911276699) (lf 135804250415255)) (node (node (lf 1695889) (lf 1157564759124410560) (lf 1695889) (lf 1695889)) (node (lf 97318121824421) (lf 138550545711156) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421881) (lf 140202833862871)) (node (node (lf 47830836387863) (lf 3244349) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 139653278580836) (lf 7449485359) (lf 7449485359)) (lf 12027736546106338197510) (lf 59380406698020)) (node (node (lf 981886983818403986) (lf 14227767301) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996995749) (lf 5436465223) (lf 68726792478765))) (node (node (node (lf 565253) (lf 1153058409375531192) (lf 565253) (lf 565253)) (node (lf 55528088969251) (lf 917521) (lf 55528088969251) (lf 55528088969251)) (lf 11658617006051033448476) (lf 136904298930391)) (node (node (lf 1712273) (lf 3178761) (lf 1712273) (lf 1712273)) (node (lf 8560118005452542083208) (lf 1786048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197695665) (lf 9371950412022486253726)) (node (node (lf 18143619768341) (lf 3227975) (lf 18143619768341) (lf 18143619768341)) (lf 16040452263) (lf 15638143173) (lf 1062975421309026468)) (node (node (lf 12684861589) (lf 16643981317) (lf 12684861589) (lf 12684861589)) (lf 4228177943) (lf 14966972615) (lf 139104127590573))) (node (node (node (lf 9740061023700435124228) (lf 2089087) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125905692598437) (lf 125354526933016) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 122610245001371)) (node (node (lf 1220629) (lf 3326223) (lf 1220629) (lf 1220629)) (node (lf 102816082649251) (lf 136353669906516) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 141302345490593)) (node (node (lf 119307280507017) (lf 3211615) (lf 119307280507017) (lf 119307280507017)) (lf 864788446778294416) (lf 113813212455107) (lf 1925227)) (node (node (lf 14966595743) (lf 1572871) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 5704933395) (lf 69826438324327))) (node (node (node (lf 1417349) (lf 1153061708850118878) (lf 1417349) (lf 1417349)) (node (lf 6912598055) (lf 128654135607336) (lf 6912598055) (lf 6912598055)) (lf 8523341871) (lf 1826911)) (node (node (lf 99516339626131) (lf 3195173) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234853) (lf 1785968) (lf 7315234853) (lf 7315234853)) (lf 13758931139) (lf 6913024035)) (node (node (lf 32437673615379) (lf 1089543) (lf 32437673615379) (lf 32437673615379)) (lf 837768498751226002) (lf 7315497035) (lf 131407411765419)) (node (node (lf 123708011454623) (lf 917511) (lf 123708011454623) (lf 123708011454623)) (lf 1531963) (lf 14497259668) (lf 62129722499121)))) (node (node (node (node (lf 1597573) (lf 141303956299993) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 14362001425) (lf 11208532131) (lf 11208532131)) (lf 855787295844221082) (lf 135804116066455)) (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 117660227125306) (lf 128104984289447) (lf 128104984289447)) (lf 106115691389105) (lf 122610245099727)) (node (node (lf 5838659603) (lf 3244351) (lf 5838659603) (lf 5838659603)) (node (lf 4228243495) (lf 16912449638) (lf 4228243495) (lf 4228243495)) (lf 963883583311200390) (lf 130307766132963)) (node (node (lf 6241361947) (lf 1785861) (lf 6241361947) (lf 6241361947)) (lf 101716973625493) (lf 6375989323) (lf 68727060930637))) (node (node (node (lf 1613957) (lf 8389492796) (lf 1613957) (lf 1613957)) (node (lf 55528357437477) (lf 16912449553) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187765) (lf 136903762043033)) (node (node (lf 5570207763) (lf 3326217) (lf 5570207763) (lf 5570207763)) (node (lf 32438613270563) (lf 15705047146) (lf 32438613270563) (lf 32438613270563)) (lf 9445602264933595545776) (lf 53332689952801)) (node (node (lf 31338296188949) (lf 3244363) (lf 31338296188949) (lf 31338296188949)) (lf 62125695688745) (lf 14564335753) (lf 56631493189671)) (node (node (lf 2214846487) (lf 17046683653) (lf 2214846487) (lf 2214846487)) (lf 34088618868758) (lf 1712209) (lf 1135037413930401964))) (node (node (node (lf 368657) (lf 8523595838) (lf 368657) (lf 368657)) (node (lf 8412490009117514285188) (lf 136349643374616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7084401006900703232156) (lf 14698496154)) (node (node (lf 46731190509587) (lf 3277077) (lf 46731190509587) (lf 46731190509587)) (node (lf 837765199746654370) (lf 123159664394326) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235326147) (lf 1013431976446263456)) (node (node (lf 119307817394325) (lf 3195235) (lf 119307817394325) (lf 119307817394325)) (lf 3557187619) (lf 129206375243971) (lf 495455339820105802)) (node (node (lf 12819095703) (lf 14362001415) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 1744981) (lf 69826438324271))) (node (node (node (lf 1679533) (lf 1148553160883421374) (lf 1679533) (lf 1679533)) (node (lf 95668787273862) (lf 139649252048936) (lf 95668787273862) (lf 95668787273862)) (lf 106115691405471) (lf 69825498701903)) (node (node (lf 117108525703317) (lf 3227943) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992683) (lf 125359358771296) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 15772459235)) (node (node (lf 102815008792731) (lf 1089553) (lf 102815008792731) (lf 102815008792731)) (lf 29140480991253) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 123708011454617) (lf 16912449543) (lf 123708011454617) (lf 123708011454617)) (lf 2287666513556575436826) (lf 1761367) (lf 62129789599792)))) (node (node (node (node (lf 1335443) (lf 141303956185305) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 15033171985) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 1108004270018969750)) (node (node (lf 1187857) (lf 3227907) (lf 1187857) (lf 1187857)) (node (lf 97318121808009) (lf 12483084346) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744817) (lf 140202699612319)) (node (node (lf 118207768879251) (lf 3178821) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 138554169589866) (lf 11879702699) (lf 11879702699)) (lf 13356277897) (lf 130307766132933)) (node (node (lf 4093878293) (lf 15301640197) (lf 4093878293) (lf 4093878293)) (lf 846777897163571348) (lf 7449862223) (lf 110016382146554406048989228))) (node (node (node (lf 319495) (lf 68726725247036) (lf 319495) (lf 319495)) (node (lf 88255274378863047984037892) (lf 92369177608216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 16711885013)) (node (node (lf 3025491222364862709779) (lf 3260685) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 10994520702001000833058) (lf 17047224446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 436900847076114464)) (node (node (lf 252219172996677640) (lf 3211601) (lf 252219172996677640) (lf 252219172996677640)) (lf 11216124826914660876304) (lf 972891882010476680) (lf 56631426072614)) (node (node (lf 4228112411) (lf 1187975) (lf 4228112411) (lf 4228112411)) (lf 3825639449) (lf 12396716465226540220432) (lf 69826572574827))) (node (node (node (lf 368669) (lf 141304358953183) (lf 368669) (lf 368669)) (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 53332555767837)) (node (node (lf 46732801155093) (lf 3162395) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 14362214486) (lf 1417261) (lf 1417261)) (lf 1017924579749298371) (lf 1153045214162190496)) (node (node (lf 6789122479188201341064) (lf 3342701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 417811) (lf 129207314800843) (lf 495454789460115498)) (node (node (lf 1318945) (lf 15033171975) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 51132995510293) (lf 140203773485263))) (node (node (node (lf 647185) (lf 141304358969569) (lf 647185) (lf 647185)) (node (lf 22542605918217) (lf 117659824472116) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866543) (lf 12913153249393488019486)) (node (node (lf 7822122132367603810436) (lf 3260715) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906250925) (lf 136354475212896) (lf 15906250925) (lf 15906250925)) (lf 15369674949) (lf 15772442787)) (node (node (lf 120409073885339) (lf 11274616837) (lf 120409073885339) (lf 120409073885339)) (lf 270246767524986916) (lf 13758980293) (lf 62129722712165)) (node (node (lf 8265006124671624741008) (lf 10200743953) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 270248416591036442) (lf 52232641372183) (lf 679987))))) (node (node (node (node (node (lf 286727) (lf 16510632114) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 12080783412) (lf 6644080675) (lf 6644080675)) (lf 103916399648923) (lf 423386199232135190)) (node (node (lf 9961593105864873607174) (lf 141304224555201) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 252224121671548936) (lf 128654940913716) (lf 252224121671548936) (lf 252224121671548936)) (lf 9371810785588751483038) (lf 140202833862875)) (node (node (lf 1677910035) (lf 3309873) (lf 1677910035) (lf 1677910035)) (node (lf 1433647) (lf 15301738596) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 55531981545509)) (node (node (lf 837756402579759250) (lf 12483338298) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916265447603) (lf 1062963875027697860) (lf 59930565189709))) (node (node (node (lf 73733) (lf 1153058410315186360) (lf 73733) (lf 73733)) (node (lf 8338730055520019054755) (lf 1187942) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860061) (lf 136903762043093)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (node (lf 6789194545579406164104) (lf 139650460008506) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557105825) (lf 9371954918371161194654)) (node (node (lf 963857191877664902) (lf 3342661) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819226795) (lf 138555109113976) (lf 12819226795) (lf 12819226795)) (lf 14564253833) (lf 1062977070778040484)) (node (node (lf 12684861595) (lf 15704563818) (lf 12684861595) (lf 12684861595)) (lf 4228276263) (lf 13893198023) (lf 139104127639757))) (node (node (node (lf 1630343) (lf 140754468831420) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 117657945423896) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 136904298930329)) (node (node (lf 12013723795) (lf 3244303) (lf 12013723795) (lf 12013723795)) (node (lf 102815948431523) (lf 14227914836) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 123710025179297)) (node (node (lf 88520954929289) (lf 3277149) (lf 88520954929289) (lf 88520954929289)) (lf 797232803100295312) (lf 1663051) (lf 15638241449)) (node (node (lf 10805829787) (lf 12080701492) (lf 10805829787) (lf 10805829787)) (lf 31339638497305) (lf 1008921229322190992) (lf 62129856897071))) (node (node (node (lf 1417361) (lf 140204310388927) (lf 1417361) (lf 1417361)) (node (lf 6912548903) (lf 123156577386536) (lf 6912548903) (lf 6912548903)) (lf 8523341883) (lf 12839366271999003951132)) (node (node (lf 86321931657363) (lf 3211553) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094042157) (lf 15302606948) (lf 4094042157) (lf 4094042157)) (lf 55531042086981) (lf 6778806307)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12148170899) (lf 1679437) (lf 130307900137643)) (node (node (lf 10625756950164884652048) (lf 1106022) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1116998273120764056) (lf 119311307415701) (lf 139654017433774)))) (node (node (node (node (lf 9518817198302440767492) (lf 139654621749462) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422904355) (lf 1573009) (lf 3422904355) (lf 3422904355)) (lf 105015911211163) (lf 135804653068487)) (node (node (lf 1302663) (lf 1157564759124213952) (lf 1302663) (lf 1302663)) (node (lf 101716168335525) (lf 139650057355316) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421873) (lf 123710025162911)) (node (node (lf 5838675991) (lf 3277117) (lf 5838675991) (lf 5838675991)) (node (lf 3154468903) (lf 15704342630) (lf 3154468903) (lf 3154468903)) (lf 13893165251) (lf 55531914428452)) (node (node (lf 981886983952621714) (lf 14228168788) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996995733) (lf 6376005711) (lf 68727060930661))) (node (node (node (lf 1122437) (lf 2072701) (lf 1122437) (lf 1122437)) (node (lf 55528357404707) (lf 1187952) (lf 55528357404707) (lf 55528357404707)) (lf 11658900734477227950124) (lf 123709622509721)) (node (node (lf 1204243) (lf 3211529) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 15033958496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197695649) (lf 1843297)) (node (node (lf 18143619768329) (lf 3342663) (lf 18143619768329) (lf 18143619768329)) (lf 16040583343) (lf 14564237449) (lf 1062977070777794724)) (node (node (lf 846764701413228692) (lf 16644087928) (lf 846764701413228692) (lf 846764701413228692)) (lf 34088618967078) (lf 16040714439) (lf 1135037413930598604))) (node (node (node (lf 11342651529) (lf 69826438225983) (lf 11342651529) (lf 11342651529)) (node (lf 125906229469349) (lf 10201382936) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 14899962058)) (node (node (lf 29138736029715) (lf 3178773) (lf 29138736029715) (lf 29138736029715)) (node (lf 129204361715875) (lf 138552693194836) (lf 129204361715875) (lf 129204361715875)) (lf 3615931174303144902723) (lf 141302345441489)) (node (node (lf 119309428007063) (lf 3277151) (lf 119309428007063) (lf 119309428007063)) (lf 1466419) (lf 120410416455883) (lf 61030211084331)) (node (node (lf 10671579287) (lf 1572999) (lf 10671579287) (lf 10671579287)) (lf 106115288703145) (lf 5839151171) (lf 61030076833871))) (node (node (node (lf 1679493) (lf 1153061708850118846) (lf 1679493) (lf 1679493)) (node (lf 88859811084653856798556166) (lf 11275206696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8523341855) (lf 53332690001999)) (node (node (lf 117108525670547) (lf 3227941) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315365933) (lf 16644784248) (lf 7315365933) (lf 7315365933)) (lf 14295802051) (lf 7181459523)) (node (node (lf 10404224882845128286226) (lf 1106053) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1482805) (lf 5436448837) (lf 129207851638955)) (node (node (lf 106113677893785) (lf 1106032) (lf 106113677893785) (lf 106113677893785)) (lf 34638710399027) (lf 118761551593620) (lf 62129789829200)))) (node (node (node (node (lf 1204359) (lf 141303956299961) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 14362484822) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 1108007568621101254)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 101716168335497) (lf 14631256122) (lf 101716168335497) (lf 101716168335497)) (lf 106115691389089) (lf 140202699612375)) (node (node (lf 5838725143) (lf 3277119) (lf 5838725143) (lf 5838725143)) (node (lf 7449468967) (lf 17046683750) (lf 7449468967) (lf 7449468967)) (lf 14027382981) (lf 128108474425541)) (node (node (lf 2214830101) (lf 1785989) (lf 2214830101) (lf 2214830101)) (lf 103915996881045) (lf 7449731147) (lf 68727060930605))) (node (node (node (lf 1105927) (lf 8389361724) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 16912621692) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187757) (lf 15101272277)) (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 58827831877675) (lf 1572976) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545760) (lf 53332555735073)) (node (node (lf 252219172996694036) (lf 3293515) (lf 252219172996694036) (lf 252219172996694036)) (lf 62125695672361) (lf 15638077577) (lf 61029808136231)) (node (node (lf 4228128799) (lf 17046741118) (lf 4228128799) (lf 4228128799)) (lf 34088216215574) (lf 62128917192783) (lf 1135037413527748780))) (node (node (node (lf 630801) (lf 69826371108926) (lf 630801) (lf 630801)) (node (lf 8412526037914533249156) (lf 138548666662936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697964) (lf 122060489179290)) (node (node (lf 46732801122323) (lf 3211543) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053937981860438178) (lf 125358687682646) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624729795) (lf 1153045214564909216)) (node (node (lf 119307280490633) (lf 3309923) (lf 119307280490633) (lf 119307280490633)) (lf 3557187603) (lf 129207314784459) (lf 495455339820105770)) (node (node (lf 14966579351) (lf 14362402902) (lf 14966579351) (lf 14966579351)) (lf 136901614280873) (lf 51132995625029) (lf 69826438291535))) (node (node (node (lf 918828892453732484) (lf 141304359002361) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 95668720124038) (lf 102266661453876) (lf 95668720124038) (lf 95668720124038)) (lf 140200686117051) (lf 69825498701855)) (node (node (lf 117110136316053) (lf 3162411) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 15033221216) (lf 15906218155) (lf 15906218155)) (lf 125908377182403) (lf 15369789635)) (node (node (lf 120407194837147) (lf 1187973) (lf 120407194837147) (lf 120407194837147)) (lf 33538930286629) (lf 7315497029) (lf 1062978719843958954)) (node (node (lf 7084274890716363292816) (lf 16912539772) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 279256166205636650) (lf 52232641470535) (lf 62129655382064)))) (node (node (node (node (lf 1597587) (lf 141303956185273) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 15033573472) (lf 12013854883) (lf 12013854883)) (lf 33539064504365) (lf 9076798002144061472918)) (node (node (lf 139273) (lf 3252619) (lf 139273) (lf 139273)) (node (lf 128104984289445) (lf 128655343566906) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744801) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3195205) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 139653681234026) (lf 11879702695) (lf 11879702695)) (lf 14564335815) (lf 130307766132901)) (node (node (lf 6241361941) (lf 15301910628) (lf 6241361941) (lf 6241361941)) (lf 828761849185206420) (lf 14027448523) (lf 110016824881924623227781164))) (node (node (node (lf 581639) (lf 141304224653501) (lf 581639) (lf 581639)) (node (lf 95119098552483) (lf 98966247473176) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 14564368537)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 10994736874783114616866) (lf 117661971955796) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 53332622835744)) (node (node (lf 88520954929301) (lf 3244369) (lf 88520954929301) (lf 88520954929301)) (lf 97318524526761) (lf 1044949476048404616) (lf 60480052314150)) (node (node (lf 6375596059) (lf 10201653272) (lf 6375596059) (lf 6375596059)) (lf 8120639541) (lf 14027448525) (lf 62129856929871))) (node (node (node (lf 630813) (lf 141304358953151) (lf 630813) (lf 630813)) (node (lf 2751782947) (lf 12886278184) (lf 2751782947) (lf 2751782947)) (lf 9298023808193998979228) (lf 68725987057741)) (node (node (lf 46732801187861) (lf 3195163) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251173) (lf 136353804124246) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 1859683)) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 129207314768067) (lf 131407546245347)) (node (node (lf 53328528793629) (lf 15033491552) (lf 53328528793629) (lf 53328528793629)) (lf 136902151184537) (lf 50583239802948) (lf 140203773485231))) (node (node (node (lf 385031) (lf 141304358969537) (lf 385031) (lf 385031)) (node (lf 26940786663433) (lf 14631206964) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866527) (lf 12913288357932668928030)) (node (node (lf 7822230218758660702340) (lf 3309867) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12684992677) (lf 138553498501216) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 1053967672365564066)) (node (node (lf 102815008776339) (lf 11275378728) (lf 102815008776339) (lf 102815008776339)) (lf 270246767524986900) (lf 15906480331) (lf 68727060930667)) (node (node (lf 1335331) (lf 10201735192) (lf 1335331) (lf 1335331)) (lf 279255615845777434) (lf 51682885648454) (lf 6577340466))))))
set_option maxRecDepth 524288 in
private def p2465177 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cec39f88510ff2140c33685e30c3218944c64969931204144b489b5101a22044cc8131131a18946394beb8c4a2faa098c02d005204c25f5c3c512d60094496899d17f225f41e7824f17d62ff44c283f9083a0e6c1b383650c3a14440114bfd86c610d41cd4beb878a2fe44be834f0ff60d645f54bf984ce2fe24b4cbd9135a0f144c4898112d2200c4d08be9075a119c5fc898512fa10d41e7839b049e31d24b4c02700522f644d683c5027a042c082805912e232044cc81e711ca26a444b88c312d221443158bfc92d325c44b48c56990321345ec882f0d5e222a63fc02d005219b435985e5131a189430d48ab810e22ac4664c7d9192228c4a7867c97db20345f64bd9821e2f6263dc42307f131e6402877298ef268463ac92d13392f664c88bd90c620ee4405882b0e920f044be4bd9932218c45ec4c4d8ffa178a5eccc4d13222f644c44c73932a1a5c30d4bd99016312c4c0835117b131364c88105005a00a44c48889110a26644d88c4d135221fc4da880b176219b463389a098e319b43104c6f8cda1afa636c441109131ae0c2841a98d3112c4224c678f862142632c7d710a1000e087800298c713f43924c618f86317e370873898bb1b8439e4c5b8dc21f0c39d4c598656026a62bc7c90f96021a62ac5030e71000e4c880031311314e33a86bf18a316444284c4b87a620a2624c6830c352f66405802b00522f6441440039896000c62483b907820f144be89ad1016313e3a488269897000c016802918920f041de83c512fa26044d68889110a26644d88c4b189b04c44c64c4b9016189c5fa4c498052009c09e4c4790162ec2622c68d10e1310e1a78414988313e42f44c3f89120c9c20c48dd92ca237261ec1d9091130ee42a859d10a530e620e8844986f1a7c04d4c3586c6105246fc96711bd30ce43886971329000e087800298631e3c5dc4c2f8ce22152616c55f0ca930ae2ff859b10a130a63e48850984f0a0c4be4c2588821052611c3970e5930860168029183f17242f14c1d8d2a306e2ae8656983313cc2f44c178f5a01da5fdc80d17f530561ee88268263196c2f24003800604c44c84bd78cda2142098c131075200ac0148bd7131211840b48c15136a119c5a28984982b05a44ca86970ca1304e405862d182322244124c0f8c4e20a2606c66d10a9302e1e98826981318c44124c07805600a4602c3510701300e1ee8c018e922fc25ffc47716892fd63a48bee8007000c0988bf497fb19b430d4bfb8c461a3430d4bf597ea25f45fcc02b004e0a1a5fbc6990c412fd61d7834f0ff60d441ac898117d726144c483cf086a2fac4ce824f0735000e087800297ab113403b400397aa04c40dd810507560eb40014bf3910a20a25f8c80b0c6220aa5f7c3d710552fb630d86831329000e4c88003101a26844da8be9913e26a247ac3cf049e0aa244fc7c310a5000e4c4897d005600a4001898517d22684496899d070226041e7843511e9000e4c4897d005600a4001889f13420fdc1c0841d13020f3c49688f5133924b63708bea91eb25ac012824f073620141b383650e5613c4011489f97d225f242cc74713521e3c4ce40039322016c4b88005000625a41878859010e2314463889b113e23e447a892d057e09bc37489a90f76142c39c4beb805a00ac38748fd8d2e188242cc30f00b601640018001134226540b888e3114623f415f86e90f9e1ce428185990c42216434b89b497d32684016802b0e8e26745f3c6e10e1d2f964b188f497c7021c2c4809a97c321ec4204bdf86a62f76015802907012f6e27e8544979b021c5e688c497b30f4c5ebc38113012f5613389a097a71e844214bd18c7a20925e7c5090bfe167439c4bcd9136237c0b84bcb918e2f264b1892c978f189430e4bc5910218ac34686da9787112c25e4bc192be23f25dfc35308460df25dec6eb0b9e1ffa5ddc35107760e025dcc6e10e192ede404887d0c8e20a25dac7950f2e018a5d9c4ff0bce0e84224844700ed2ec6313861a975f24c44b2891c974f16bc5d34bad85a61de25d5c6e30efa1d5a5d4c6e30f0a1d525d3c32f01352e960be818503062e9401182c7059a01dc2a7809a974b05f40c185530ab201dc161809a974715fc17b807697431eec57b4b9f8afe19525cec57f10812e6e2038650973311fc23e809a972f1be44034b95822e04545c84b93949603745404b9184d609b459ecb3d001d2e3e4618086971b03342f04b8b86fa2e26114872c970f203423f86a110e92e160668380970710545c0c1d90ca12dfe0c2865096fb2dcc43a4b7b88ea10525bcc10f07612dde13383ae96eb1054401886e96e71a7434d809a96e322640074b55801e08e45aa4b6f888a2d2a5b6c36906d6008a5b5c7730ef20c0c2bf807696d30cac1134b678fbe1f7404d4b65918a2d8e0318b61913622e25afc7bb0e752d7644b80d716b722540074b598df6157c3bb4b57801e2d56031889512ca22da5a9c80910ee21b25a6cb4d11852d46404887710dd2d3e4988b4d92ca24ea5a5c7a90f4e01da5a4c55d168f1a6c3274b4586c610d420a4b4388ce214a5a0c50f167f156426e4b3d810e22644b388c4967723140434b3989aa134c3b84b378a8615042c085c6966b03dc2f74b33849e1caa598cb2f16620f0c1278a5e96630ee41cd8b2f877e29e2596c031018206940c3808900ed) (ReplayFast.packedGroup 6 0x28bc698c7bd10a134be3718d2d8efa1c32695c10f0c0134a623088549a4f10744244d258dc6348e3c2870c9a4317242f04d1f8dc603943864d1d9476346e43f8a0e9a33078435f48b780c6152449888b69a2f21ec5074d1586b2344e2e487fe9a1b22145074ce99a1a33a45154d118ac6195a47ec80d11f9343e00e801f0dfe201a686c0e51456342e371870c9a131f3439c4d078f7a3406338885099cf172432d85e099c302ac054808b0112209c25d88090915336e3dc8cb184ce1cea453c46108ce12e421d8a0a90771f3439d40e594561b8c4538a03046e281c66d8ce101ca0e4c507844b146e1e1467f870a81cb229c5018ce1046e281c0728d0113fd039641d88a7140633841dc8cdb0baa08dc503822d045228ac37189b912e6339c1d0834f19ae173c2e8810f0766003c658827d112a04ec44b819701c9339e41d88a71406338466d8a2b019a043c65848a38b9e2d6a335c063117a228c4a3866a99c719b43274cb1877202ac0548139026e09f431b8a1f141e0ecc1da87fd08c2180425c86710d6628ec43d8cb1146d338666d8ce3146620ec2fa88a7140608dc503822919ce27fc1e68ce107360e8c1a780cd021e0ecc13e813899e733cc5034ced821e04e2670c41d114e280c11b8a0719e63382673c0a9014e02244de80f7073e05741b3812899c3339c5154cdb99c620ec4538a03046e281c1168235045228ac3718a130b9233bc66b8ce119b6341c1cd4cdb9456229c5018235045a08dc5038ce31076284c6778ce10dc6172466b8229011a01a4032897719da28dc66d8d09074203f400f80c10ac6195450d4d09945608a44538a03046a08b411b8a0719c620ec3718a130b92335c6778ce11a0f33b467accf3146d33b650f8a1319de172437189b912e6027403289770f0a1c2c272864513fe337c2f0866500c622dc44b8895001e02bc07e83a1083a3392670c6e31426172466b85f504521abc3258ce10bbe178438480cd073e0e8466d841d107228da670c6e30b92335c4dc8973013a196c32e8a3700c622dc44b889519b633b42728ce099b7056466d83a09077229c5018237140e285c41d8cf51a030f445074cf5942e28ac6808a1319ea28dc3c2862b1a0b287c681c65b106533ee3158a1e99eb338c4538a03046e285c41d8a070e0233ec67a4d018c4a285a67fc4df0be133f63bd884899f7112c1f54cf784ce1cf241dc8a7140608dc5038229145633dc51b87850c4a18cc5098ceb083a20ec315865b143d33e62e585cd16ad33de4538a03046e281c3808cf319eb01a403387b3109133ce2258a0e99e30d941b3802299df1b8c3c384e70e1533ae032897707360e8c1b380fc99c728ac3718ce319d533b637185c919ae178c066839e99d71c2c674c77d145d339e51b8ce58f0a20d2671c8a7140608b411a8a2b0dc626e44b9809d0c62285c31e86430c92284c50f89ff09ce13942e48cdf0bc2197403188b7112e2254670c00f06ba1ffa66fc9b912e6027406880db16ad3376404880699b711045058cd986b21ffa66bc34f0ffd335620e839a99a721dc4204cd1908228da667c3d3141d229e4538a26999b0f745074ccb945e33263718c6f8efa1c2a44cc96711312dc61ed8a0e9137226c2728b708fd71ee43f58c6f10e92d965b2808681cb233c0724cc7821e0eca453ca2b0dc628bc3be87bb04f208a44dc89730156029c04e870b0e761ce43f787f104ba0804260856f0b1a0b941538cc70772281c11d83d511d623b447889ff112e226c4538cbd112a22bc492800f009a13a40688138998f09e44dc89730156029c04e873b0e721fbc3f8825d098215bc15383b9198e226c44c88b9123e003c03184e906ae03542e6837f03421782663c309013a240c19c4cc586a20ec2661c75d0eae15b42a44cc181b20dfa60fc0dd183d32fe1e78a0e997b26e44b9809d020e042c5c84cbb84ba1cea65cca17196f1a5c50d4cb58cda1942659c8b700c532ae3368caa996332845174caf88ee12e2656c5c9194932ae3278a1a995311842094ca78d0e286a5adc89716b5329606e85e0994703741bf4ca18efe20ca64fc0870fb6232c4a8896092632594498445989a615f4280445788b201c422b4c9d818e048a5eac44f17a9326664c8c9b8f56210264ccc171081325e0f986d6992b21b4438847b174d324e42087ab0f5a01dc648c44f1089323e1ed81f502c93236225839c991718a430e4b358c7e2cd2644c4f10e55321e19682ae990b0efc6034c838482320613882ac98ff1dec3924c758f722142639c467185d315e27e85ee98a30f644144c33864a09da613c64910552fb6324882c97d730844c64be981ee17b25ecc1dd02c9000e087800292e323244af891692d316d436c494b8dea201a001c00317b226b41e58c0680b3163c628400397b226b44c08969078a26440148027000620344d089b5027a07745ec89ad078a26246138be8800704145ec89ad130225a44c4800300b226d44a58c691361252e4c8894b133218ac5f6494b93222624098898d13422fac2308c3280b326044b4802700522f644d683c5132204140858989027a077402c8971184e214c42a859d18fe079c4728897129619f2613c02b004e11841d68467130a10d425c84b706660f3c6134bf992ca252a4b4c991020a00b4014898912d226c443d89b5135226843e1889f075a)) (q (ReplayFast.packedGroup 6 0x1f0c3f887f50f2e016404388c512ce3a5e45c88ed176a08f406c83809d2b12d41548e93883a3a46114837c9c871d1c08f8633009e047415782ad0686090c04d80230a26390a73fc747166e2b4473e8a7b06a204147488a45077a0ecc12e8e8b1596274c4c787c31cfe36ec25981230666073c3f884150ef620147464e919cfa29ec3a38633009e3a245668e8f877e0d441d9825d055e0ab42588229170a059a744c80b10552cde3a389d31426203459b886f10e21a84346869f17320d0c19684b509760abc21c814703f12cde73e8a7b06a21d1c08289d3131e21fc440887b159a2b2c56783bf0766097459b8e7f1d123a2c6dd84b302460ccc1a18097170e073c3f887e5082a1dec37a8e8d96da13c43924e8b883a12a47404e89901a274c50987b90f762e1c43a8ac90246327434f80c508360b4404d4b37959620344e98a13023e18cc0278b37055e21d419987b916ce1fc4743c77f159139f61278bfc966f1a7c3088b369c5b274c5628e2d15a239f473b8e85159e2b2c3e18e829d0b10ec25b8dbb0392048a741c78f0fe220d4199841d096939f65628e691c5a2afc73b8e7d15953a061be8229055139fe0e484ab1b7939f656889d31426263c3e18c610a0639fc567878f106a39f420e88030c262b042098415174a193a73fc43b13a636ec09181cf03ae19445604dbb86d636ea73ec82f111621443158e7b8cda185a73bcacb009e2b147168ad11cee2b3c21d8cfd1cf31f0c7384e7795a21f0c3c78e709c73144430b4e2d957e203471687b18f6221c2716c6e1157e21ec5658acf0f1e1c341148e390f721fc439d83330612097471682a89ceb39b4738c6e10e1a1fc439d82291ce139ce34b88749ce30ccc737c25d054d39b64068e6b8f7238da734cc01157d399e428866d0c2e39962818c609cc7071c0d181f89cc313ec03b4e5f83da060c0ed4e5d809e07d432281649c8f391c39c4e5b8e161fbc72cc4df0b6a14f272bc7f104520ccc1534e558e8a209a729c41d106939463c788349c9f1a545604e4d8e9220aa725c43508720402724c86f10e216c40eb809a9c8f1fe43014e458b6a150a721c4f10a81390627d87249c7f106c20981a716d538f61dc83bf14f638ee21a84b29c73203471bc8750f631a5c56047af8f5e01d43d84e358f1e1fbc3f88bb90b6e0b94719c339010e38044804e2d955221ec5678acb0f7228444e88e2d14c21d1c5638ac50dc21e3c386870b0e721fbc3f884c10b1a0b9419c8e318a1638be480892992ca24a2716c267158d38ae38687130dca13a2714c35908ce0fe2713c07300e21eca712c845176319443278303034e2e7403b448583aa07645d84483890a02542414ddb8cc2376c41b4e2388de388633d88549c3f19bc35f8e1d8b1a17fa70dc07300ea115270cc77f0fdd385e1cf839b035a03f270ac6e90ffd384e01a872a9a73112c69c4e1184861c9a62cc04518b1383e23c8aac9c1b00c401a85ee9c17276c04d4e098c4e17b25ccc09b17321a844384e0793e6026a702c809101a2b7a701c6e10dc62c3a700c965118537fe26985629bfb18f45774dfb806200d42f84df990ea21b423b88929bef20cc6fac78f145d37ce1a9837c9ab321ec6ac4df18f261c326f7c6e11b2d37b6133873e9bd704bc3604cf192ee26f46784de98e4a172426f85de9b5b18f46d64de78a06150a6f2c2371775378e43f88289bc31e144194ddf8ede195a6eec889141d366e2308d9a9bb7066435d4dd98dd21f346584dd78dea1c926eac76f083536fe3e18a26829f118405580a908ce282c507843b0966053c6df4dd3849e0a9a6e8cd171475373e04480651b9b03240c34dcb81ba17926e4c7b90ee5371e4bb89bd19e2201a6e2c3db096536c66d88a269b8712cc6e0c46110a536fe04489bd1b7b048c64e8dbb818a10526dcc7bb145536de11b83809b6b02b405389bd011a150c2a284ef0a2936ce1b68806914f02ac05488a69b631f0c39c4daf86c6252a6d6c74317b702b40538bda9b57022c04686f50fc936a640686169b4f0d9c4034da5901a21b25e1c0ab01520f4c5e14d1f94561df468f4da3977a36861d88b95075d35661df8d59140d231e46380869b3f137c3854d2d81ca34b26cec881141d366e08283b09b33157c5ac84110cad365e3c7870a9b2b1e3c5114d938c7a20a26c8c77b0e4d363e05580a90966218c25e4d8d884620da6c5c8650ee136263bd88389b0f099c1d94c0f9016303a6c2c6e119ed360e3c788329b031fec39d4143811226f40a180bf024535fe5a28a0a9afb1f9c3b84d7b88c210742594d798152029c1dc83bf078a281c4ff862901ee059a6bbc77b10652e3e3dd86e90e71225e44b826d171d35d61a8837c9ae71dec4214d7188c221ba6b5c0cd1ad535be07883a09adb0f9407b83ea9ad7137c2f74d69846e2ee26b3c4df0a791dae3b5841a9acb1dec3854d638a162f2e5e580869ac308a46afc0dd070135763a187491446280c6adc6e11961356605580a907722f0c5074d57832e1aea6aac43b141d354e03389770432094a6a8c3510ffd353e00e801f0dfd353608286009a97136426a853e9a9302b4053808d137a01a44bb85150a0214fa6a3cd2b13fd35160668d209a8708dc5f34d418a0614f269fcccf140d34f62e486009a7708944034d398882120269bc6870db134d62e485de9a67) (ReplayFast.packedGroup 6 0x1fac15882af0452093412e837d07020ecc0ce810f022a291407181ef11a601dc4b185671176018c2148acf0f5621226ddc3510e8e20ac3248a45021e0ef41d9825d055e012409d42a5854a107421d8dbb159d38f65668e3d06fa3a2c114825d05620ecc0278e51821e29126ddcac51ca22b2a152cac51b761ca425981dd1d422b343f582af054a2b44565825d18b62b1a152cacb054a2b1a5becb7d15813a863948e8f90fe2b445658ea1158d36ee5658dbb083a10ec7288ace9b771ca43a48acd15962b1c25981dd0fd60a947588ad0854b12cc0ee887b11022b3c1528ac28fd701240278a45021e0f1409d42a58f1e2ee411486e10e16274c508898d14260a9c738825d0f721fac39e88750fee141c33685b90d7613a433089211582258c5b988bb064a018c209823906c629ea0e4c7290bea274c15281c910063a3c2548dbb1d653a3e400874713a6284c4c78eb5159e3a8c20e8439086e01dc27d87251c871dec41a41c9854a39f453d83510e8e041439485f513a6263c0e48343068a12a45658dbb025204940e781d7009e309c56683bf1d1e19141d9825d055a090c01186f709e2390c75bcad11d5f3a64752c7c3158d390e43a841705ae1d8c39241c9854a39f453d83510e8e041439485f513a6390c56683bf076609741578e8b009e12cc0e481269c87274c2fa887f111220ac5688acb15861924338812506d6252c75742a58e5217d44e982a5095236ec09481cf1c86200c20a4e43854a12a44e987290bea36ec092804f15962b147218ad11d622b1a721cea5158d0a961528ad11c862b1a725c0bf1c953ad621d8ea3896636ec0e48128854b2b14152810510fe21ec5668acb159e1e3c5638bb904520aa45fe825d14f60d441df83b29c872b2c56286e1054a1ca42fa89d30f863a644438acf0f1e390c0278e709d431f0c4448e989c8704940938ea3003a3a82152c7290bea274c5638acb1c8612a41528eb115a23a946dd88031d6704a40e784149d631f0c74c88871ce23aae3c78ace9d4b274c43d8dbb159e04a43c781d71ce21ee443a4e438e922b3456386e11596041439485f507da09e44e98a1113a2390c568887b11022b3c561878f0e1a08a45fe8a7b06a20efc1d983b104ba09b4153804f024e06c47548e349c872b2c56387290bea274c3e18e99110e2b3c721878f024e075c0e48e710a6e14e436a4e4395962b1c508898d009e19147214e999a022b0a394c729158d39861d981051c9e1882716c25d07652e6636684b2966f394c2594729957e09e44e98a11131a2744509898f166e38b438087471cfa2fc453d8acd06a20efc3948b9915a239a425a84b706660d1456587c30fe21fd43bd85b51cc2291473b8843159d39de1df87c31cea0d44429846f08da3a6273ac26b0dda1cea730c7470c66013c0f78e610a8939a6509898f083a10ec21c843706fa2b3c03b822909f620d4643c77b0e5d2e66406886f10e239a434f804f17320d0c64347298e8e2fc473b833309522b2c3948ad10f861fc43fa877b0ae6212461bcad11422274444586af10a2214c02c85bb038a11b45a64729959612c41a1874713a6284c4c7880d10f639d4567877b0efe2b2437a8c3710c22d9c310861b03b605fc28885190046090c3944c37901a30da73bc7471cfa29ec1a88bf1159a0efc73b8ea515962b445f889d31426263c755843b110e3a6c259880510062db473184f10a22137420b87250c421d9c3368eaf9a622b22755cad10f86284c4c7888b0c5621443368eab087212ac21b80771d5b171436a4eab896607b474ac98f13a618ac74a8a130826186428185130e72026c37482d115913a96522874717e22b3473e8a7b077e0d441f689d314222744509898f109a21ec4408acb159e3a9420e8439086e3a2c1be807704ba08a427d83b3075e042c754873b0dbe20d43bd87289d531f143e38971810e25c42384ea59d3612cc4028b6d1cc613c428884170e4a137417b87671d0715fc3da4e778c66013c0b18165019a12c41c08229056138b655f89d314262b1473b8e2d1cd22b445658d738f863a0c567843b096a0ccc6b987f09cdb398c20a4e69901a21bc43885b10d421a345cc8343096a12ec21c81f89c5b39dc59b8abf1cd238b47368ad11d4a2b2a753c7cd10a12d365a680869d4b2b1437087c318b60974751833309521fc43bd878f10922b3a751cac51426263c15482290e1a1df43c78ac9159e10ec4438e9b09660d8c1b48e6304b20b2c20b4e6d958a1b844e98a1310f62b2c567878f0e1a08a473a82a904ba39b439d4ea1812a09da73ac80d06660d0c3f887b9186f2e1c61b88749c5b2b145658e2d15a21f0c63085031cea18ac29c888b1ce210ec67e4e4f93a6284c727809b0d322b0274fc2d3082539d673a8ad09d3b16c404d4e9590063a5273ac8510cda1862716cacb158a274c4c7880d10f62b3c3c78e2d1d3a3a5429c8e749d3b21ec56788811426394c74dc4151cc612ca716c2a51c593a565b68e858a22187273fc3630825390e3e186e104f239c43c8879318b6318412e826d0a060a9c114870f09be1304274853d124216d44b187f5120a0ce2716c78f1ce92cde55f827913a628444c689d11426263c0828e2d0e021d1c73e8a7b06a22cdc5688bf1159a39fc1df83b1076611bc236825d04d6390c5228e85159e3a541998acb1d33))) (q (q (ReplayFast.packedGroup 6 0x20d4419870b085610a432f84c51c9f018c27488bb1243258c4904be3957e07241ee83cf14f6129413c8a1113a22f8c5688ea51866221c5618e31053a2b1a725c1cf0cad0a7662d826d053a3182718cac113a6284c4c7877b0efa2b2471882d11c9e193c5d286509c63104c5ac8b6c98672b3c3c787ef1b06309e2b88c3697c70ee41e78a7b06a209e4508898d10f622045678ac30f1e38dc3dc88350fe21fbc21584290b72018c45c896712060ce4394c30b06120eba152c5f50dc228444e8884d10f622047518acf0c96391c3c785031cb50a763708bb90e161fc43f7823909820ce42db8e308393284c4c7829d0e8e39f453d8351054a29141de8c27068a2f8c40081c9083a10e41be8077045213ec39541c98e520a94522810f053a39f453d83bd06a207243a38c27068a2b2c5f18c33159a0ecc12e880310020d0c509898f096e105420981dd03461fac03b82ad09f6090c39287a305ad30ce41688090c863ada5f1c29d1cfa29ec1528a45077a0d443a381c90e5239545668be30fd6077473484b697c709e450889d1131a0a945228729053a072473e8a7b077a043c1a8874707660974156822906fa107425b81dd02760134456896511860ec418a8c2715960d0c19989d3142630cc5688eaf08de07b45f14c339caa17d44388eb10d8e192a613c29d1cfa29ec1528a45077a1ca43a381c91426263c25a84bb083a10e421b81dd00ee13ec74887eb159a395441688011006190c392872b1cc607e43d182430836025416b42a5853a39f453d83510e8e0724509898f009e309c400880312322b341df82a506860d14619807709f61c9439587a30452090c16b837d083a104a619c43903de12da613c98f0392309c561804f053a39f453d83510e8e1ca44e98a131caa2b341df82a506860d145658c331c9607bc0f48077013613ec2df853f0b5e2b1c4378b7d15a1392e25b8e8f16e710745a6c0cd06fd0a9625a8e9305610a760e48ac5053a1ca41528a45021e2d3456683c51c962b2c7378343066617d45b9491f92ce247a725c4b50976107421a81dd14f61fac1a8837d1c960eca5a6c29d03921ca44048749105a2b1c56886431699309e0278c271cb90a9639485f503920a7448c8ac5054a2b2c737834306662dce40787f113a6284c3dc8b7310e539be3bd878f1ae62b3a152c1c912322b340278ac50e520fb450889d1096a107421a8a7b06a20a9248cc74917d90a7656281c90e520a741a18acb12322b1a6b9c43b108d24664e98a13123235cc568886f10e21a4c74e429d8e520a74522810f039212d425d841d086a077453d8351077a313c566837d07661fac725c2291cdd0a760e48729053a0d0c5658c331cba24645634e4986d6201a6f3c77d159124666f3891915a1379e4e98a1316e621c2619c1c9009e1ca44e98a13131e39245688eaf184f19140fa81671c9612da14ec04f158a072439483ed1422274425a841d086a29ec1a8829d159a0a961df837d04520a9c12e8ac715960ecc62d83af0dc2045c754873a853b1d2461341c98e5217d41f6898f03920a944018ea1159a30cc25884a9082a3a2c73e8a7b06a20efc74d8e8f148a043c1d883b3101e1d1c5658333100217d450889d1109a22043258ac71bce3a8c14e8eb39b221fc274dc0c1034a0402745c2a5100630cc2548acb09620ccc3948ea1159a17d40e483ed158a3a2c1ce8a7b06a20efc7478a45021e0ec41d98e9b101d3aae10b82589d3728444e8884d10f62b3c563878f1d461fc2747c04f02b93a2e1528803186612a420a8acb0e523a842fa898f018206940808bfd04522b1c4078bb910f63aaa619c7291d422b340e482a510062004509898f18662b143a38e7d14f60d441df8e8f148a043c1d9825d055e3a2c3f581dd09653a3e3a3804f05620abc1148243049a0e041be80cd083a057420981ef064a0b5c03b87a31c8130ce3948ea1054a30cc2fa880e9d0310ec4454c3398660a944018a1310f622045658acf1d361e3c7294c338e523a840e482a5009e39745618c3315a219c45658ad11426263c698888b159210ec25981ef1ce32d2c4244c33900620044e98a13131e21ec42d8acb159e2b1c3c78bb91ce208a43dd82a7159238fc1698c32976b2b1c5688b4d959624665be8ac2854b07243948279142226344e882a506660d0c25884a915962d345628e7d14f63a3c566891915a22ed45228eaf110e2b3c73b8ac6976b39f453d8acd077e3a0248cc72903920a945a68ac5068612a47478acd0bea39f453d83bf06a22b2c258833307da28444c689d1109a21ec4408acf15863a04522864b021e0ecc1d883151d621fac0f181e108e2244c48c896712a222e44658bb5010e1fc42c887f69d6321343a383ed142227445638de79d461fd472385b51bcd3a8e7548737038a1812740ca7b06a21d1c4e9804f02ba03341c08229055a09dc71ec21f043a104a5bec7c31a012d361528acb06860ccc3948a1113a22df45688eaf0d5e221c567878f1b061fdc3f88e230ae201642dd87cb169938b61de83b29b77013c324816496fb274c509887b159e1e3c3f887b916f92dce5b98ac0854b1ca415287471cfa29ec1a88dbb083a12ac71e83510e8e20ac3248a45021e0ef471683511d013a461a88e91056136ee1528e7d14f60d443a3872914222634509898f096607746dd8acd077e) (ReplayFast.packedGroup 6 0x13aa274c02d09d116ee05285ba8097009c02545bd814a16f2026c0270099038601480e09d5f1d0c5f84eab85e63aaa242c80b090935ce4428d729d4b0f4c5fe4e7d879e39f25e1c885178532760218c9c8a2b011c28a45c7815a171a07dc03101f503fe01880fe81fb00c407e4101806204021a3c0ab068d0d2e055834a869b02ac1a641f7815207da0fec0a903f90146020805083f302a40fc4ba7808e2e9a091c0430245049e0218126824b010c0924275808a09d2094c0430251040e0188102869302ac1a4425b8066096a0fdc0a903f509ce022827284ef011413b4501806a140212cc03304b10956019825484af00cc12b42538066094a731c0a91cc53a6e0188e9a9bff15f46ff4459806a1162751c74510553a86120824b05ad225637086eb0dda003c11e889512ca23aa74ec04f02c93a663de88529d2f16fc29e4e958ce2215a749c55d0ee13a4621d884483932b2c0e4847715a2118442981c908ee2b443de8ac9039211dc56889d3142611cc23a809b08c221543368ac11d1b15743274e8b8ae21fba73dc55d0b6539de1de8b789cdf11b44294e6d809e059a735c7670ca931f60d184b6918b202443748b99b7a1f4c04388c512ce22e463e878d0f16018a734c7a30ee215f43924e6783a61052730c2e705ca0df272ecb4b1085391616584129c6f067c41b4e019c02021a71ac2f705ad31164068c449c6316d435f4e2d85da0df26dec661085620da63ec835106610ac214865f00c531c618c8317075d30de2378c338cee2152613c0d908560dfa5f1c19f06fd2db663e8086917f018c4a888be96cf1fe438549258efe20d2461c351021e38b23f5c363100d1ec6405863510510a9608283b2853b197c419429b8dbe201a0e4c1c907b629141e78a7b06a20a9413c83b90f622b4414d810f076227444c68a1108da11bc14e8e5b10a10a763388679010e2324461895f12ca23a4456804d027204ec06c81e685372b1c55f829d1596200c3f5827903920ee41ed8a45079e29ec15287b115a20d445098b6d124a2b143a3829b09722f8c5b3429b90020ccc14d8eb297c7274c0f688510cda36f474a49258dc2318462d8e6f04da1c2c2608924853b0a74565497183e612e230fc835159d0a7655f87eb04f207241dc83dd159a0f6c52283cf14f60a943d88ad106a2274c508898d13a2263c73a8b6d053a18ac30f89711cce1ce456286eb0dd21d1c4298ac9075a38dc5f18acf03ba39dc19984b8853b29143d88ad1157e0d4414e8c7096db107421d8acf106a1e3c56287471cd10a7652287b115a22b0c73a89d3142226344e88a13131e0a745628c93159e39dc4298333075a12e45b381dd16da12fc5f1429d957e28444e8829c92e3140c73d88508c3f2f5c30f47eb84f207241dc83db148a0f3c53d82a51d221ec61a883ed142226344e8884d0fd61ec408783b307620c545638e751c8e14242838be3036e25c25f1c13b026e013406788af113322640074b679cda12e2492ca11131a39bc5dc870b04721fc43f783390ade241c27488cd92a224923d8cabf101a1ec23f5c7b910de21cc406866d157e2b1c08783b30e6e1812152c1c9079e29ec1a883dd07b629141dc827914222744466810f07660ec418a82a515a211bc72e88511d3219e4443808715962b3c4618b6712ca1e5c3ca8901186e0ce43fa42a583920ee41ee8acd079e29ec1a883db148a233408783b1076617d415283ed10f622045658acf1586192c71887ea974b033c05e47eb958e0d4408783b107660c54562874704f228444c689d11cea391c28185070a122e9469585d1172206dc3f58e450d7d2e964268a11131a19cc2388c331226259c71a48cd8392129455f8be3119a200c406841508262b444e98a13131e2b045d2891599c62142466c1c907ba0f6c52283cf14f60ee41528ac50e8e2afc5f18279158e24545658ad1157e2b141a889d3142227444c78c27110e2b0c638826d1c6e2b246988e150dd219dc33a8739010e132c466850b123624ba71bc6f50f423a344a54c7187661cfc082850318e22142613cad1159a39d41a88a11131a27445678e7710a60c2c5b387971c6a0ce44b3890296cf2b3c3f78c271065187e1d9873f020a140c30f491590f622045658acf15860d444e98a11131a27445098e75122a09b471b8c330f2e1dfc5648b67036238d44b388c51206021c19c85b70fe938d63cb8e96986728444c68e8a922b39d442683ed131a27441d9873b075e1cfc0e081070dd6140c007889d12c6398448a830708e12f8e74e8e6b1d210a960e483b907ba0f3c53d835107b629141f68be31866043c1d983b11d423a4c18a8a45021e2b3413c8a1113a221ec4408acb159e2b0c5638e35054a06dc3f54ea18bea203c718ca1113a221345658ea3158d30ce5f181c907ba0f3c53d84a504f22afc4068ac71d422b2c5688abf14222744619888715860a76718829c9d432f8c74ec80d1d232b4472dcac70f862b2a5f1c1c907720f741e78a7b06a20f6c522827917c6043c1d983b1062a396c7488e9395a23a644438c3315953a46508898d10f622045658acf15861e3c745c7f10fde20d42dc842b08522d8619c806316c2240a72dc10f0f72396c5688e5d909e181439b8ac69cb728444c6887b110221d45658acf158619b43c78d2b0ff2396a5f1cbe3159531e663c84129cb7)) (q (ReplayFast.packedGroup 6 0x3e9e6fd8a231e722c146988b069f4b08dc6f94fa39a622c827d0c77b1f3f137c3894f9d908a2104181877b1bf6283c22a8bb1034e06b432a85f10b52137c6ff87a115623e5e11b87129f23113c5ea8b9d0b0a19547c885f09e9337ec5018bb10cda297c79c8f4914d9229e7c188a7159e29cc5958edd0cda19c45708c47020a3e5a7cdcb231f333dd458a4f9787760d4c7a848a787da229c51d8f8f15a1229e4538f8d9f1a29825e6c31317992ec64228bb110813e364c78a131f1a2b146498aa89f1b263c509823715522b2c6978f391591229e1a983ed108a3e3c7c688a69f2b069c0d686550be23e4e2d48dfe914f2114420830307da019450b8455114e30ba7c7c84510820c0c6fd8e251f1e06b403b8b9d0caa3e460608ee89f1f18f42f64f8d883a202c3138e09105203341dc837e9f171bac3768b3c9f131ef45a14f8795ee1f0c57d4f8589be178a7c1cf7915e53e0619987f49eff197432c8b629efb0f247aec3531eb93dee1c085db8ff2176c3874f7995d23dde5768f758f862d0a7b9c22b046633e27b8c80b0c623d6a7b7c5cb0b9a2d6a7b6c627101620927b5ca2513ca2d927b4c2371ad71c3c6b583809ecf1f345a14f6583ca1b027b1c26504c22cf27b0c6290bd13d7e39587250602094a7aec41f04660df27adc74310493d6620e884a9eaf1e844204f5587be2ab27a9c3df10593d4623383b09e9f13dc26e4f4d88d611a45b24f4b935e28cc79c8b1a9e9334c45374f3f8c823cfa7a3c0a501421afa705ca1b1c153d16275800f124d3d0e3708ae89e830d4c3ff4f3f87be20a279ec85515e53cee40488709e732104422844f16953cde46c88c69e6b2e7426e858510813cce0f28f31915223a2797c3530ffe0e046f986e50dce037c06b841f16b632cc796c6591e57139c2ef4f298dc21ffa793ca9715e63c7c76e4f258d76314c32c8b649e47297c1e48a789e430f0c1df8a5a9e3f2bcc5728f1d8ce22b4a78dc359075d3c6616287749e2f168c2d685429e2b3bdc26c861c9e270b4c71f4f11935a2bf44f88a311642295435d86b903c60784787c5b90b6e2d92786c601021e2942785c0f908920e72784c10f0c093c1e1e283c314793c160e681f89e070ca419682269e032a8c76e8b289dff02642d48efd8ef2275c16a4efb8b5a16a426e4ef9811e024c3524ef7808e010c30e4ef583ae049a779c5ad0a2920ee374883a9de33b745484ee79dce3bbe58f878516193bb658f8b25162e3bae3dd87549dd3074c0c34ee7963e3b7c5864ee5811a02243554ee39c061e143854ee192ce255c76fc6e30e153b167628b190f0a2c1a709c0331c253b7623388549db72c3453a8d85162d3b662d887e71daf02543554ed5806600c41cf4ed38dfa1a9e1b288068d471a9c04b86a29da3024c04786aa9d9f1bec4034ecd83ae04a25d0cba115f13b2e1b2880704360e6a764c39d07460d9412a4ec784be0eca762c77f0f1e2c12761c1870ca93b06008801306d93afe3c78ae69d7b043c5244ebb8df61bf40114eb9952e20d42118a7e9d6f0d1c17e82f10ee53ad626984f313ed3ace6c688330f1e2a0a758c073030d3aae0198031074532663ff873d13f717ec1d949f78ee2275c3db49f38ee61cb44e9c21713a527be11b8bbe93d70e7c1ce82ff04a9279e37a84f713c7157c26e49df8c7a276e3a1882a93af1dc417b877893a70bcc12949cf846a2ee24e5c8871931008e4d58022938f264c4e549c3931e271a4dfc98b138526ce4d989be937b266c4de49bb935e26ea4b5c9b712d5259e4d3896692cb260c4b2496392f6258a4afc9a312bd255e4cf895692ab25fc4aa4951930e25424a1c9971285026e4bb809a926f25dc49b493392ea24ca020c02f008100de4b680369237009448d496f80663aaa028c02f00a1012e04f804a809b027c026404b8072012a026c0390099026e4b7809a8037006c04d40198032026a00bc0170135008e4f780229397275c01149c793a6008a4e1c9cf004526fe4fb8022937b277c01149bb93e6008a4b5c9fb0045259e4f5802292cb271c0114963937e008a4afc9e70045255e4f1802292ab270c01149519396008a4a1c9db004524de4de8022926726ec01140918122008a047c08f0045011e0238022808b011401140418082008a01bc0370045246e4b580228127024c01140438086008a031c91b00c5003e48d800e9213246c48448f3923623ca45ac91b1169021e4a88086914b2544452492392a224da459c951116522f64af88bc9153257c45448a192be228247cc95f124522764b1889c91df258c47748d992c62362469c96311a522c64b188b08de7259c37948f792ce24ca476c96711f123464b388ec9197259c46845d392ca174a464c96511ed1bce4aa86f29183255c37945d39286174a043c8cb010d22f6464808680c7230403148bb9176018a454c8bd00c5003e454800e914b229400748a19142003a44ec89d001d2eb637e8bac976700d45d94ea98f863aa25cac03b17292e4601e8b909a1f03246874c95808e325244ac02b112939a637a8e6892330f8448c4c158e8a30526ddc3e11b7530961b18c24992f221c64b41198076046219dc0a306750cf6051833c83cb02840f241e78142079a071c02901c50ce60518338847700ac11d423d805608f2137c03d04dd142e01f850a8a1b00fc28644eb805a) (q (ReplayFast.packedGroup 6 0x6c00c896482671f2c544400d8cb62cec700808720062d8c4808961001200343ca878b0ae615dc19d87db0d8217947b18132a0d33f34700904511ca15cc7b2506796762d8c3ca8a88a037196c5604c0f981e29d41dd901aa0cb06ec05b8170a037406c6079065114d315e31e8c56a0cb417c53a506386160a22830c1c50cde2cea82fc42315a23e945868353206d303e80d88a7181e299c23383bb143a266482ec3530846363441a85791eba41640ca83f8a0b3199c4548946a03f108c50e899906a6363441a8be30af2199c4a48f7d00c5303e80d88a708ce407c5309059181e215282dc01912a9303e1dc867114c63c846078a70a0b3215433a86771b7a27044be8a011fcb108c6c688350cbe3f9282bc51b0c2d3f961a98df307ee214c1768fe4a03f0eec80f5055844e025413a504d803226ea80fd051207221545a6c353084619c45ee901f142a2d34704501f9b7a0d4c80f803b076140e681c904d190a26b2829c5bd0d7d41461dd8dbd10aa2744508898d203f19d433b8d8d0cbe3d745b1901f1675413e508898d159a0f24826c353084636346de83f910aa197c33b9028a09702c42e88600a08b2d8c8228b3aa0931bd43965047819a17b2822c6751f9a0164821c65f1e661afa820c8e903c940fe3a882bea07b00a40138003027140ee27e872ea0730d4c2118a111f4a288481bc37f206b0334819c4fd0be14096234846b204940c627e85e8a05f37cc7ae902d84562d5a812cf5d16c62cec33a9024a05713dc2f4502986a63d741bf88a90166409e4718170a04b239c59d805903ca1afa80dc8a7203640445805023836e1aea810c7430e55406e45384672022406c42a8353084606fc1fc501ba036407e429835308460c4c1fb501ba036299a80ec8bf11fe0afa80dc9dd133228741dd8c3b203338046c686630cca3d746594ffd94ce0d4c2118afd07923e9457a883507ee214c3bd874f05661ee47fe877315f11d4e3a982bea02f035c0b84c2b8cf230aa80ac59b0bfd404e33c8c64a023196c6c6500987920d4c2118d8d106a3df46f98e2506fe15e411580d70bb232cc45d889d0ffe237446486ef02e20afc1fe4fcd8cea3f32270ce0109c22cea453c8a720122a3a7c8c841108a3e445d85009951a119c804500f8dc62a1a804d00914f1403654487c31509402e54387bd1511402650389831e722a2474c8a86a00f08d4801ce0116763dfc80190059fee1782801c0db01a2138665984e1113140062a488f71675226e7ff87ff0e1e0d7c44d4fff8dce1b9444c4fd98ce234f2453c8a715fe2c047ec8aae9ffb1bd47de4ffb9a4215d42f14fd988ce3f644294fef83860ec27ecca1f13363ce47decafb0f7a2be2453c8a71f7a29cc5958fd91fde295a7fccf7f194a3fde2e585cd11313fce37a87269fdf03741e38a3513ea0d4c1c084671141087610e82d49fb329cc1dd8a73136228d44fa812b1f9e119c1414fcf9eba389411588a11fb211ac234884f1e493ef645383531f7a29d47e78b291fde0f1c55e8ff314b13d6e3248f5a9fe71ec47f98ff58b922b8a7f7ca751f9e2ca47f78ae30b920d4c55e8ff3947626dc6498c9110822c345a58b1f1fe31b8c3ff4fef86a62af451d89b719261ec45868a591fdb08dc6af4fcf947628e44fc89b5136e0f247978b0d19262af2792cfcf03ca3c92141c3530702037406b8f5d1c4a2f7442988550cee19d47f38fd71c022cec45688e5120232cc46f8f7f03ca05c436083ff0b720824025833b05053fae458804a9fd3027c051828a856b0ad41fe4fe7861a0c5c1424fe586262d927f1c7ff0bc6131c4604fe192da26e464989e09143215433a867710a63894115802b06a62284119822b046e00ac1a986591efe3dcc45f8b3b0ffe1f543ec83131182131c1fb837b0bc53f7e4ba809d19262882450cfd51142172c2ef8fdd898e1ffa450c8a1113a238c463817106260ffa7edce01167632cc7bf84e70bc93f66712885110a619dc33a84691faf38044638b3b19663dfc2708fd511393cbe1a982371ef63cba7eac5cd01ae1782270c5cb09c2177a7e9c35306fe035c4f88a311e6f0ec46388f3702313f4661c837e9f9f23944738e011efe3f3602c86b89f7b3e0c1dd8fbd16853f2e0b486509f7b3e0c7de8fc9908a3f1e20e8df29f7b08dc7e08fbd10813f163e18ab29f872ad46988ab69f832acc3e18ab69f7b3efc7de8a230f4228bc3de8a2a9f7f267c3d089a70f7a26aa7decc9119262d2c7ddcb070f7a2c127dccab50f7a2ada7dbc6e315b51ec61ef87b09f6b18c42a24fb38fe21fbc19a8f0e9f631b8c7d7c2370e193e0e7c18b429f4f1bf416487729f07297c4bf8a0314de1ef479c8a6c9c4b0d4c21080df06fd229e7c188a71c4a3e9c5954fad839a12e27d5c01b002e01127d3cedd1f2b0d4c5a1884f14e62c9c1e483af04ce2c52099c133051115b63ab856d0eb93e3605981709e971bd43d2872c9c4b0fb471289b7147629d45688b29079221144208bb1083a0c0c7d28b0d19261e847ca84549c4b38947c64f498f2216e43f746bd83ca1af2712cdfb1e9238941e48a3315723d2c6498b0916423e7611b8d2e9c4b3d244228841060610746fd83ed1f3a19b471286510c9e01a40468b2d1f4a17c451187a11bfd3e767a48845083a21046fd83ed1f3a3e947d38c931f531e84699cd331455) (ReplayFast.packedGroup 6 0x221455650818b42171a827c50309b940e620e8cfd0fe1407e7748654a01318f48184fe59c1201fc3284f259e4a193a01cc0391fca29c41dd8afd20124044566500995fa40e45384ffd91323d427f2c0391fca27744cc8a1d14ce407c5618ffd08d611a4804501f8baa0f2480f4fe5877e00e482789c112fa28042338855187619dc6de8fe4a09f00e4808908108ce413a840c039207317542339038a0fb274c39350798cba037c69050739ee6175c2dc86b8a0e306d41d850258bca178c32c8f729fc72c6c3718b089e631aec35c81b503ca16e4798466b8d7e16e433540398072299c57e83c908ce1bcc57b4fd38dfa201a7cac3c91f4a3e5c20e8cfc807300e476e4f6580fe1952792c1d30ca91af678786bc9ce3079445e88e8979b1afc2b886ba813f15d435c407f834a030407d40398072119c4298b210f862c4a01ccf9500fe0f2c338866d00720d4c1f6809f14ca298c31282b4813f01fc01c8f7d08ce214c04f8aed165b1f0c574409f879619b41a983ed056a19440b483ff07f210744248b2d0142027c09e837b1fd12cb6189866d0c9e19446fd86710cea19dc31289d5142e2cec4768add0f7a2b6c15f855f169607fc0bd89c68de7099c78d42b59bf617a42f686510c9e03340d280c1030e134c2be837f012e022420e8e710ac501fe01c813311160ad433886750cee0d4c03f8f1f13b228645328a490c520f242f684671686033479b83b1075e0e046388009001602e4133823716762bb43ff87bd0de501fe338866d06a60fb4328864f02d22f341e4807f13fa285431485e90bda38a42be80cd165a10741c08849046e1eb45104bcd8cda19440b4864f1bf619c41f68a0314c628f431485e90bda38a4269857d01ea03ac20e81871092025c5a5856280ff0d4c1e48bcd07923c447be866d0ca205a433a86770baa0d4c233885307fe0c4c59d88cb11da01fc3de82bf001208ac07183809e230d4c7e942b58ce219d433b83531f9e0ad44ec8a650792119c5a18f3707623c6c6388009001602c405c8267167641f457642b59f9e19b432881690cea19dc1a982b512fa27047908b4318e238a445e8421083e23a48398a6e856b0d4c1e482b5179b00ec01e83b2856b0f245ef8f7d0cea19dc1a9846710a60fe41ff8421062622f4474907300ff3c6c1338b10807300e457f8afd1dba299c1e48ac3143a26644ee835320ea3df403f846710a630ec141841d15f61ef457c808115ea08dc1c080d70bb217743ff87130dce1b942bc8b5685070d4c1bf83f907ee035c0df8bcc80ff299c1e48ac3143a26644ee835320ea3df47ea8afb08ce214c61d87cb1fde138459d88bd11be253c0b8867d07fe172410887fe80730ad403f8a6505062b047888aef0cba196401c428395822154141865d0cb226544ec8a1915de0f24812428395de3d1c792407f8cee19d44ca89d9143229945608aef00fe3df483a828308d23d4445e8f7f11d207945768f0f0d810ad615a8f651db902063d08848807303741e3885508d211ac42883531efa2f7c1c08f47046e08ac01c88bf010231943e98f731fc53f4e2108be29ecb0d4c3368f6514c219440b489c112fa280433a867708ce214c1ff83f905c20c4c7bf8b3a9ecb1ac433a8f65078e3f4c4c68a1113a22b347be88a1159641c444f8ac6a0e3213c7a887ef0af22d8a7e9c3c70d6603747e9809f02793f4e1e386750cee01fc4d689f120e2214c59087cb16763d747bf4f658cea19dc33683531eca28444e88acd07923df432881691596119c5a18f1b18e20ffc3de825f167623b415f4f659eca28c41e484671e36099c5124f658ce219d433b9079135a27c423383bb16863f4c20f8f7f16761f2c59042b59dba0d4c33b86750ce20ad4500897d138229c45308f2108ce2d0c7ea8f371e3631c406e8ca516760e041008ff6856b19d433b83531eca0f1c15a8a1113a22b347be8467168622841d88f1b18e2041c12f8b3b1596237c47687bd02e241fe15f83fe856b3f3c03f8467056a2d0a03fc6750cee00e4234807e9ecb19c433a867706a63d9450889d1159a0f242338b431e6e0ec478d8c710012002c05880b904ce2cec565907d87021ffc3de82370de53d967e786710cea19dc83c89ad13e2119c1dd8b431fa6108420f8b210f96380478788e51ec941e61a98467050600ec01e83b685070f245ef82829e230f1c42a846908d641e47ae812b1e2141ee1158380a0f33f3c7e6803899831e8439648a186a6108466042b596421f2c3368fcf00fe26b44f886770cea2cec15a89f1078e03747e78b3b135a0d4c1c0822b1ff101fe06e83c70cea19dc1a9803900fe22841c042b586a6107c65286511fee05a415a403981ba0f1c1a98f7d17be0e041159003007600e409c507784ba1cfa792c85508d211ac1e48f7d20ea2f7c79286bb0d72079447389ed0b722d8a7e7c0a501421b02141c3c91f9e0a0a83ac3c91c4941ce7878f64a0e3213c5a1506f884a20d417183f69ea311ac2348b3a939f1e6c4e74c0f820a0ee4453c3591ea104ce60788a7151e2a040998edca0cf2154234846b106e20cc35c8fcd084a15cc5b24133940a27144c086770cea419c32f866108ce214c0998b3b11be2d8c212883505c60fdc1fd836102e1419e33a8677140a27144c0883710661094213846710a604cc833506d8c7e40c2835ca07002e))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc1434f999f122d727bec0a52119325e23490c6982f1eac60b4b5d96ba269c6494b5da19e1bd43d08033006a1cb22f9c031006a17cc4c74a1b815202b436e4997935628bc64942b5856a421247ccab71f8a214215acffb20fa3b74336907f056a26bc5198b2717622bba15acf9907923df41a98bdd20fa23e415a8e25132e286c11b90d11fd20e045b180dd0bb622bc3ff804b0dca1b9c143803d16b9286e336899f14462ec45734997a0fa19b41f68a1b0c56265c7f080a9015a1b6a4cbcc970022265c86a865103da061a7f0cc971395286e4c98a1719250ad61e48c3914360d4c33683ed056a2b1250dc3530cda0fb486648f987920d4c5ee866d0d5e286c2e487ff11f208dc86886e50dce3fa45ae8fdf807e00ec30148f987920d4c2e487ff1c4a23e47ef8fe108ce3a6433c867b07920d4c5ee846710a61f2c7f550d99c02435e456804a91f3172406e8cad0bc6131c2ba84eb0cd223e44a34a1b87920d4c1f690cd056a30e456242b58c6e0ad43698997143617145ea8844a19b4334509898f1925433631b82b5192e265c50d89caa0ff19b45908b2320fe2b741e489a913da0d4c7be90cd1596435c5838237070203742ed80d7113622bc481804b05160a1c184833aa1af18ac64b89ab145e272a866d0cd214e2c1c26f8d43162141fe1e489ab145e28b44d489ed06a60fb483f8aed1f22324c5658b07046e3e9420e88470ffe1dec37286e71f2e139c5ae50d58d061b5a869c5bb00c625025aec3531eba38941c08b5d1965434627387911f2d433e5e9844f139530e661c8fa4a0ff26ac51785c915963e445764ffba0fa41fc8424feb918e3fac7fd50cd8c5640c215ac637056941fe4438f9a9ff72cec47688df1efa0f241a985c91c4a0a0c3ff8b631ff60d4c1bd80d7050e05c4106907ea19718dc81850c98e721fe42ff50c78f96214a862d0b9218232cc861c65f0f2a20ca860c661217f109c41b50bd8f2e42ee19b87f6a173109485bc797106942a61768834a147109441a50a18f1a20d2097c12f051141f60999075951e41ce7f78a88a0bf1bb4130873aa04b41f43b94fef9eea2a1262bc651057301fc2f84133807229d409983bb14ea0ae44f78b0c85732c0415c901115a10ae653a82b91652108c1a9837f019a315a15ccb010792404482f4133807204cc59582b91e5f221455e466b916222ea15cc03914ea28e44fc89b516022ca41e4866b15a20ae47978b0c8d7b1ae40dc86c0857300e4595866b0d7a2c045948ad102660ae44484cff9176248427547818b7215dc3f742b9965629d459290751efa0f2451c89f9136a0d4c67f8fef163e41cc06b9025214629d451c89f9136a0d4c2e58849057210743c0902ea0e7349c1bf4fef879228ec4db83530dea020420e8bd506fa08a427d872c99ff2c9453a8a3913f226d41a9877b0f422c7c67f80dd01ae409415c87ff0de21bbc44c889d11ce22ec2dc86c10372079215cc66d147227e44da87f915e6193c2a3875b0eaa0ae415d859d09c207147f750258bb242a437887fe99ff2c7c3808a3913f226d41c0902519fe17843fc8f730ad23bb267fc6590bae33fc45d46bd807204cc5808a7516522b4485090751efa0f2451d8a3913f226d44db835311222c9483986590d7a2bcc20e883f17aa0df41bf822b1ee6035c51c89f9136a42dc3ff8b1f0dbe155c3bb8655056605a41fe5073947226d479886bb0d7216e445488e903ca06dc1d846bd81022c7c52c90751efa28ec51c89f9136a26dc1a988490ef61eac3d6807703de41cc06680d7035e05a485b82bb0d7a0ffa85bd0a90d7216e46598f6f16b642d637787fea15319642ec88bb0ffe1bbc44e46bd947227e44da846308ca3ecc3df86bca0e741d41e48a3913f226d41a98381204a41cc851c7ff0dd22c5a850c70120ea3df41e48a3913f226d41a980dd21260e0420e9025164a41cc6528659010222ec58f8cff92421ffc37784ea8cd700e45958a75165219ac8508cff1619428601c8b2914ea04cc44890a121522962335c039165229d41e4813311222cac1a9866b214600e452c90a914e942ce27e90a6a1530f2451d89b706a642cc20e8bd506fe13fc85450b3947626dc42487ab0f5a01dc858c0f5215f18fc2f6466b807229d459483c916560d4c33590a299ff0f241a98cfe8cd700e45948a7507920d4c27e866b215b1074855c37f215303342f8466b807229d45928b29079222847be866aa14f18942f4466b96022cac2ea8a39136a02044248b1f0ef6429c0f0866b0d75429e53a8a3913f226d45808fb30f762c5a852c0b10231428e5868cff846e0e040668cfe9f2b1b8458b4cff99fe3e52850c039025642845794b8584522e12850c66d0ca201fc819509f846e411c1c0403980722bec81fc46710a61f0c57b5019837e4062108c211207d42766c6883520de0fe43ca819520b11fce2dd87f2a13703340b150998c92276a01cc03908ce29bc42990978f8629aa828c3390fed3a2648383390fe900e6744803908ce404482850958e861c9a849c3c719452d362e785fe807300e47448edd08ce0eec5a65091866e1e5c3f8508f8f2a1fba846c0a30fe9421e0528f0e9d1300e409990871f3518d631a8e88a117041469e50898b9217fa843c88521091af659d88bd1efe23a435e5085956e119c7e2885297b31afc0828bd8a107) (ReplayFast.packedGroup 6 0xd3c8d983b108c245044e18e0d0c4a264c2e886010cda19c48b65141802a004c00891b30b9a45042f089bf235e469489e89b2a283005400980110cb645044d95163802a004c008874722c6257a8dac4af136e22044c551b39bf6263c25789b7236a005400980110cb646ca8dac0150026004425789b7235e46ce4d991b190f6262a8d7d14b106512be4c584af133600540098011110e26cc8a58835083a37ec4c791a5128646bc33686831326045469e51af9bf6263c2e68803069e005400980110ca205a405e8105022a041c4e3897b0c5e186a8d6c015002600448a588331bf6263c33188350342008c1a7897512da0094233906f1dba325c61d83b116c6070c59d514b802a004c0088023100a00d4019914a895f213400a8013002240844dd86af1116224489e84af07720efc8d5ceab130512be00a8013002200d401884af232946a63008992895f0054009801120422134357888b112244f401185cd234a178c2f08943109212bc3bd8fbf133e02044d391a78fde1ac469851a581ae03444c1897b23470f4475544af8e0201bc036884d2042222c448913d10921ecc2e68015002600441a785dd095e02f41d8816908c2119c32a895123431d9c20b44af806200bc00a80130022041408a8107138e25ec319815f095e058a8cfcb3b233b11b46388852a337005400980110cb646028ccc011002600544a151978b9246562f889c2a32730ec5b65165a2ca21c28c8c7031065463e4cf8015002600444d387850dc620cc770918d8bae1ffa8c5c7070bc546267cb8237230f17741c047038ffe1c0c2ef518587021c242f2518383c61b028c0cdfb13853b0623b8ec0a2ff07640e98416a2fb19b476e517b802a004c0089164a2f318b48bbc889189545d637286e716b545ce11b8c30a2e31f0c3f8514790de1a8434f847901354086810899f228e26aa810c805006a00cc810514d8db2207436a5147a28e00440098015229a200c4df916f9112459e3218824a28f00440098015228e26cc3c7916712ca005400980110e9225546b4895ea2cf45348b388891315459e8b3914d1006190c414516d90e226da8b5c99f21e2257a8b4cef30a79420601a802f00de15048408544a2cf0f4c4c551658d3a250a8b1c26712a9458600a80130022457e34d8942a2bb18f4706515b90fe26fa8acc80322af11dc43f8870a2ab1e3c01151539faa08e411880df22a3139c8a7c4e516ad45366fd898f0022004c00a91471366266c32d8805006a00cc011883322971dec3c7872d133d452632d8836a28f262c4429145a27a211289cc1fb038e44e432851438b5219528a0c845227a262a89fc1d1090144f600980112277112c21d836ca27307340fd51378c4617b289ac2391a1544ce3d287a300ed44c613386eb0766045444e512f81ee0e72896c41d074144ae2838509167944a6228845300ed449e7c78845224b210422184450b0a01da891c17d0ca944861a88b1710162b8c1dc8abd07be0f7452c8a75021e361a88fc4d10a2944763378f08a2370bdc20c51199006105420d82f508bd445e20a82f5083544560e386d4a2270c3c10482bca22330d420c83271c69443e1278726a21b1b7c885cf990e1544262b89058a20f1c34882c7fb06f9440e0e681f6a20315a427450ff849e1e943d1839b073e06b403b50fd943e006400b89bc96ab08c45aa50fb88521e6c41a50f98dce0d543ff50f18dc21f0c8788738a1e700fc87950f18f8621442cc803f10a643c40e286e10f1e3df43f78e01115624ec497870b0b3213042b7850b0ce216ea87bc903067143d640586270c2d43ce5b190e6a1e30c5462d50ef8ffe0ec41d786eb020e042c5c850ed87a22ff2875c881188943a60e78122a1cf1664872c1c51675438e1d8831507654386067835706fd437e3a3804f0a812d7e3748b5ea1bb1c7c39085869dfb201477e50db89f2429a867c0190036010a866c1f502cd3e961e48fa49f33137c2f449c18d062ec215ad07d056a001c53784671f3221544e0897d1402108c1a98d8d2172198c3328b6307f2325c61d81bf1675427610182df057d3e664be8a010d5e3e6282ec50d0c051d3e103823c800f0ad483e8edd0e9e119c1dd80069f33108c1a9909c800f433482e8bdf1b1a199485c8663117e23fc21188350efe0d4c7cc83f7192e001c15f505d97be4174866d0cd144936461148d90a19b1f0c7be505d8d5e41724adc8891e7d1d3e2338a2d135243341dd84231b1a20d433186651eba22fc4ad874f13de1e723a7c3530e9d43361dd86af145a26a482e50198d5e41627ccc42306a60fe464b8c3b2031265e3c787ee8e9f0fdc3a78852856b41f415a899714e629bc86686430cda220c1f68f99110625fc5018f391f1229b2866ca6f14be220c4bf8a031e7234c45364fc98b9229824cbc2b520fa3b744cb8abb0c86220c33683ed1f331b5c420884503560c0c22a4997932e3e6a61cd08d1675265e4cb8643077622247cc8c389137041c44d4c3994362d0c3de8c391f9142367ff87fe9f93267c79c8b049f33222450d8f98932f0eec4cb8b07046e3f2283fc7cd10a53f264448fc8932f22244cb4ffb8b9234aa7c1c6f11139384e4288d310f862c3a4e5c8890c86286c3a188251002384c64889ca856b0ad452f82b514e641f44438f829fd724ec2dd4fe989be3f8606685e29f8b)) (q (ReplayFast.packedGroup 6 0x260c00a8013002245944dd91a3132647161c38031002a004c00880331daa0e7c1d0895f079e0f4421a895512c6261c8e1c267021e46be1ac83b2a347260c23d880d0d420e64438513d9152243c2164399870e00c4019839f094a0e82037c01500260044755847b012e0e644e3880d21d61a844cd887110f626cc0378943070e00540098011227a36344a881832386195a89ec0150026004432d89c30c4a3832037c01500de44f21ccceab0732468c8d7898f238a004c00a8011012e472c4d98841239a250c8e7c69d0c9d473600a806f0ec2158a8e5c99b002a004c008901112a246648e4c69d238f060c32851c5931e266c1c380150026004443d885b10c226cc01188070cb632844b387691d81470e3b6841aa35f45940d887b91c1a46bc4d151c18dbe1ffa8d7ce75235e46fe31f897aa35f004c00a80111376266c1df835112ea25b4012810f1a56438c1d986030cde099c8958e01019e22b40268138a3473aac1cc8015002600448b289bb08f61ee4440869312be46041df8e7503da17d41a881b112ea25b400a8013004a004436b864512c6049408780dd03b6438c3018169017a44aa48bc97512da009487183b1117a380448b90c508e1459623d801500260044404887f22c9458e018802f07be057289ec56322790e6600a801300223aac23d917b0f7206c48b188710046025404b838712be09dc3f283991296267a8b1c7f912ea00540098025002220344af89930ba2173c39c873b0a122e421ccc7fd0ff225b400a8013004a0044440887b10fe266c4d989bb0f1e32c44bf839912ca0efc6c187ef0cc243ec3f88729210d0e661c38031005e00cc1e7839909520a9a755c7b9235e1f7c191832d1d560054008801312be269c374802f006632c439d897f22c60aaa755d1af065211e400a87df134e004c37f8eab234646f600a8011002638544af4eab870e201c42d88651d5546ee23b91b98876104a8dac387006200cc22583a09dab0e1c1dc83bf1da946c61c383b907763b5676a8982a3470054009801106b2468c23b8950a35f026c2d585b12279468e1c38015002600441ac835112a2260c8a0c435082544f600a801300223b0632789429d5700d4018801500260044438880d232e264a619c323068d25de2358c32895b0f2c6514387869e005400980111d560e1c1d88977100612b48a089bf020a3b044e38621234644f44db51a390f6325289ec0150026004401191af0f86268a760d1410026005400889bf095a44f41a78eab070e0ec4087897b23463b044db8845110e30bc4cd4ec1895a200c43d8ec110e146be1c38852a34b21e4436514b8ade15c469a5145834206746904387870e26dc2569141100611848d88870870f0054009801108da119c23789bf12a20d8c1c389649bf7269c00a8013002245121c3c4ad227a00540098011004625d44b68dfb108a21244c788870ef6266c8a583871676463e3e4867510a1452e25680150026004440280350066267c3958081134e45168b1883b12bd0e1e1c3834f12da00948a55141895a004c00a8011137e44f43368023228226dc6988967070e0d3c4ba896d004a37ec4c7884901021dec4cf914508da119c237895106c6259442887c91676452e7ff87ff0e1a08c47fb51458cda450442a89b6a043101416a4eab895a00540098011204226ec1dc83bf137e260c89e8eaaa283450400a8013002212b48a289bea28346c4256c015002600444d984ad2282266a256c011002a004c4d991a512a20d8c4b28dfb131e008c8a5897512da00944198835137e0684331842916c6250c8d589b7231e12b4336885110aa1f2c3e4846f167512b60088015002646944a889430ca2193c0c191b50aba026c3228013002a004481089bb0046452c8d2895106c625941df89bf236a07d48d789430ca21044206834f006200bc0b3815f0daa12b408285b507661fbc12e87b90661463e00a8013002226cc1a7880500da00d403780330f6a1cb48c751b58022005400991a512a20d8c4b2902113760efc6fd898f229620cc4a18651106a10a40d0866310060d3c4b190e9236a46de4ba80250b92043c69583b121c643cc30151af8022005400991a512a20d8c4b2902113760efc6fd898f2296008c4a18651081a20d420e89bf100646b44b190e901ba46bc0ee8137021e46d64e391b38c56186a8d7c4b90db20ccc2da87f6a35b07d432286d6a357200c23b888123531a1c43851a5a34a45044cd83ed002a004c008880300d626fc4a191ad136e220434388710ca211ec0c351a5a2960ee441a841d084646aa8a0d14b233620ca89cc887108912be2118834870f00540098011204226ec1c383b9077e26fc4c18eab083a44f44d9914b10690e1e00a80130022450408a8107138e25ec1c389c30c5238321c3d141020e25ec0088015002604544e380b10172041425780150026004440183870c5e31244a14387802a004c008834f00d600c4017899b0bc2196c4a189b3108a107489e837f2272260c1c3815c895f005400980112282041c4bd8115138e041440184af136e250c34b916d8c66186a8a0d141133646d41a78015002600441d884612282266c6fd898f0b9a45b44db846708de25441b1896501ae02f42f1838106fe064c1758fd512ea00942ba8cb311ba05ca8b6c80310e2311433691a8a283005400980111006) (ReplayFast.packedGroup 6 0x1bc4db809b13450e1e444816f8c8620b204dd0f1135501ae06e8de4804b261c1c38031006600944c18435074100964c3806f136e0054009801100d6255404d899f02de00944d9496d8fa63802012c9a3077e0d444ba8035002a004c01280110066099c1d7883b08da259c37a872d0ef620cc41a8023085610a43e187ef10a21cfc2b890f282df0d4400a80130022255404d816f133e25b43bd898e92db267c4b6898f806a00cc397872d0dea37ea4b6c99f002a004c00887a11f7e269c3aa88510a8e19b4760416f933e00d401986df0ff21cb43d091bd134d026e1f6809b02de242c11b83bf06a20e041be819d0862018417382ef05163ebc7cb86e5123a22b402580dd09d106ee02c85ba82df00440098015046e0efc1a8896d004a0e041be816f1f5e1b9c3728b5b01ae46020b7c19d12ea00941778431122222fc3c889aa813708dc1df835107da25d401290fb07020df42158703196622ec46e892112f6026c06e80cf02de06ec3fc870f098a13a24bdc46f0762070c42a47038f323e5c2f9c5751065026e11b809b077e43ec012835106fa10ac4ba88330f3222ec469838112da17cc4cd870301c602c487190688be717cc381c5db0e0517ce2f9897a813725ec1df823706a20df4215841d070243ec1c3897512da00c401780150026009400888311f5e46247cb86e30dce1b944e1857512ce2d6c5b180b10762438c23090451676104c20a899b0b120b440fa863b0136073c0af41bb86a225b401287ff21f21b945ad8107174901ae03789b700d6263c0dd5029885242da755c57120a1321e237899382160ec24c7c015002600440118eab131e264c3a3916a932700d401780150026004401985450b6a257c87887c3133e321c3f7498f877e0d4400a801300221914315863712c6264c4c78ca30cc6199421491b69d57466c4cd41bb80d600d400a8013002200cc0118d83133e328441989670ef64122035c279130e01bc4db8015002600444d9806b0376258a18dc1990b7a1b020ddc011002600544d9843b07da3aac4cd9181077e0d444ba802501ba328c1c082eb03760c6c32e865900d90c6e61b82eb1f9a0c6c456890b2046078c2185023809a04f218dc97512da00947b78e010402080c236872918e20c6a755c0110026005489c89b2837703744ba8025194a178c0d0857500db10c4454890e80d70054009801107b6008c03789b70376266c4c3843b077e0d441c3897500da00c4017802500d605740b181e91d56126c1a184b108260b5c04d8bd30b12267c4af86e10f86316c39c863f0c66263c4c986710a0e3b565ca8d3c9d57004c4c3843b070e00bc01982a704ba0ebc2308413064a09da035c3db130e10ec1df8351070e01b4035802f00260044019810507620ecc230825d082a104c15381cf063a04a40c482d70136368e34a8e8c8377261c21d8031005e004444381f5037612dc0ae862f08ea04a24c3c06f1b46261a2f9c011002a004c4e1863b0be5368e00a8013002226dc2338023113e268a5a9c46706b22de24bfc663106506ee018802f219901be00a8013002206ec5a9806e922f0e7c24683a08b2f165c1ccc4c30a9101be0dd80110026005448b89b300de2174440899b00460e644b2916512a20e1c00a80130022466c65089671296267c3c7883d1286107434e869b08260b4404d406f8022004c00a806f037625fc4dd8035006221bc406899323321a7434d809b060e465c0098011002a20344c9895f238a25943368da292ff202443f886e922f01bc43d89171daa26bc46281bb002201bc7558ecd122e3b544d78013002a46d44b283bd12f6458c8d8897f077200bc019847904ee126c1534e0d8922211248bc0130022005403781bb1d56264c33689171c1a258a755c87b101a451a706c10f006a00c400a8013002234f48ca49178026004400a91b512ca21ec0dd866d00de00d4018891708c221bc406895f132645848bd809b060e465c6d1c35112ea25b401286010bfe045c08a912b176f1bb43ff49178026004400a91b512ca0d4443d891710de2d4e23c847b22be026a48bc66d12ea25b40178015002600940088033101a257c4c983af07620974136826704d6045c08a912b12fe17fc1ed82a722f6173c1a1809b0b122e420ddc06f006200bc00a8013002200cc755896506a206ec439846108f211ec48b89b316a636944dd899302523b544af8277075e0ec4133810f12fe25ec1ed82a70936057248bc013002200547558965122e266c6d183bf077a26bc5db897a9b4706ec439801300220054755896508f211ec04d858908c20d444ba896d004a3834406895f1b46264a706c1bb10d9362624b86d6976f0f7c5db4917837621cc23b89870026004400a8eab205225920ddc01300220054755896506a221341c3888110f621fc4cd89b31376008c76a81bb22ca254443a8801101a257c4c9919b1942259c6c482d12396383448b810f237d245e4ba896d0762408c48b8ea90a12391a811c6732045472e0088013002a26cc4c791cb01362d244a151a3822e18026c4c4130ee610746c45165933640a600a8013002240448c041bb802a004c008887b136622044cd835112ea00bc012803308c211dc24c849d075e0ec44c3825d0846363486082a707f2197c4aa81bb20513aae1c3803100660e7c1d08399091a21ca037ceab00de))) (q (q (ReplayFast.packedGroup 6 0x492e25d847708b949263438e0aa48f02a40538089247941ee1aa907aa48b11b43e58856a11b2cec4dc8973022a0ea4846524387b60592920c409109148fe26f8c7f106548e691c8a26a47b05940b380bf025148e691c923b8ce2287c054866d015a1b5291cc8510f8628ba91bc6511c1548d60318b6312822cec6f29052a467193c7055231863244aa917c70f0ff60e02916c543223e1512915d0f1145d38ee05580a91c7548a63d184f50ee216bc26e5227889e2d2a912c4411cfd488e3be875493f71ff44fd5221954e376454f521f803e03f290ec2d30eed48561cf839b035a485290dc3630736486621e843f00ed485e1b286f9073e0e6c393872b035a161490ac30300ed484e18c86711fb217240e085ff0b36327a908c67110a217fc2cd850c96d31bf43b0830116d238fa907c47d05a21f7c43a88010ee548361688413065e1dca863c30b218d482e41988370f2a109c659520987ae0f640285207887205f40d7520585da0dd40318cb30ffe257438282070f3a1bbc5ad520380a214fa900c6f90e5947fe34c91fd830219428fdc6270bd147e60d18188a3ef068c0c351f59696114c42251f388f621c28bcc80b22f147c6016802b0e2547be4d7835b113947b6031895d0f3947ae07880f90311450e8a18650a3cb27fc00c801b002e258a8f1c1ad01f547863dd8a86a3a32b643798a94a2a719547055127883a118405580a70876123450583511be60ebc114823704ba0a9c5014d3790f234da5a6c4c1169900460089126a24b00448925129802244a2867c011219d305e0088c16a26700448994e5d802239724e0c011138143fe00890fe976300445d84fab80223eaa7c8c0111f213ce60088f389e270044789409180220242768c0111da1023e008808e8087004402140938022024a022c01100893bde0088ef6808f00440234f1580223c5271fc0111c7d385e0088e16992700446494bd580222f525d1c011174501de008807696d700445b54b4b80222d2a5b7c01116dd44ee34b8e0a9a6f02b40548d369df3454c6904ec18ffe20cc6de84c50cbe196c727402f80223b044ab8047005e44ec3bd804123c6479429f85831df100be008802f1d8244ec49b91d1108a14b42f881ad169647828e8c0111006010c02391d1178e271a8e8c011005e3b044ab91eb0d8a17d48e88ed0805f44ec2f48ec109be255c3bd802e9df3004476089570126171c36491ea9d830044049913b0f421eac2b18937182e200c02180471d8247b45e384fd0c6e17c477c81a50ca947b6008809322761e843d58563126e305c401808f1dee17b40d281ad0caa211477c88790d593b06008913b0f56024c3d085631d8147ae008913b0ef6024c49b89430ca2193c2bf8563169606948f285f0a3d315fc2b151e78c7e03ea8f2c4df005f00bc38551e380221c0489d8937108a478479c89bea3c30c0c3d98e2709f217a42f8863f071e03ea8efc63f02bd475e008880323ad47760588b5aa3b715f42b0502185ea40828ecc2fb069144ee424913b137d475e3138ef6a3a7069c0c35001802231a443d844b011e02448eb848b200221228e2c2f305a940068e28c6910f625ac22591d3073600448e28c6910f625ac2258091126e46f48e98301073a40044ab824f182e0d1c0d484b2a3af31a443d896b0046112c8dbc84906c646f48db87bd12cd47160088c6910f625ac011844b012212648e2895106c6104c42491bd1c6947560d484b89aeb0efc6ba4dd3879e374a872c58f21c9400601189670f7a1dec01b89330dc634c442981c50fde01643858755175615bc26183112001474e1b1895108ce46f44b38e99004546f600889371696114c01187a10f521dec42291bd23a321ec4df51cd873a0e841eb8254a37b26fc8de896aa3970d8c24551bda37a25448e2cb43237f1f0c4af51bd88a60d8c8de83cf04aa0e840d28845093230928dec95717fa08a45dc895ea31300448c451b78022024471a8ca910a546d61ff826f841209ba8d8c6710d71466e43c884096ab139c2728b54a15b42b44245199862a00528cbcbcf0a0e152c26751958c0616643004fe784ca3f9c39d5193821a18040dc8136a313221c79c5181850204e28bdc235045a2d5a8b5c23106aa0e028b2c10f026d38c6718853ca2c710ac06c8384a2c343c4011515f911612da8aec7fd1949451e31c887d105143362d78872a16f21fc41350818cb634d2834c885104d41462e48602a05b1bac376889c9f7f193c7cbc5b10ee137ee3ee869b10e937960db81b910a933061ab87fe974b07b436a420b841608041be49b78dea33024d7c35d135717343ff49a78d82163c2de498b88820e82008c0111315268e23e8412933f18a42f7499b98763cda4c7c6110a79261e477823c9307166439c4975865e12224a3c2d108fa106a04dc117076101be119902c806b1b9444e40339152251c334402f8dc2257a012d19310a9005644c90e6802720a4412874507c500464c380110026005401789b3087600944d78031910a2112017c0130022005401289af005e45744e1402f804a26bc037899f005e266c444803500661d0c321872b10022092017c013002200540198987004a26bc7528965005e258c037899f0d5e196c65689c70e8618c4840402f80de267c01289af0c9200944d783df002200c4017816302ce07a4757812880df) (ReplayFast.packedGroup 6 0x2343858bb901ca1bf437d8937015e34e49198ef920d548de0d0837ea467283c856c823146e335438d80ab0152112c25983cf0e9534e666a8a2301ca1bf437d8937015e08a438d8a17215a281c3a580ab014e022c04482a7079e34e424450ad9996284c66a8a23137202744b98ef99df22d542ee81a1224d34e66658823146e1c6c045808907aa34e43258879108933a6045822104ed332e38d8a3319aa288c4118a370dbe022c044808d19d2137c26a90ad0bda033466586fd126e03ac07889ff20d60f2c385877b10921074893c35106fd332e5158ce909be33546658a22a15b189450b8637143e42b451d86711a7f34fc51750ad904628dc66a8a2319d2137c36f870b1dab1dec68b88409aab449c4374ce98112022c0468e0b104628dc66a85f1144617a467486fd0df624dc07589ff0e3628cc046808b011203c483583cb018219543b290ad10920d4c6aa8a0a99ab01a404686f50dee158c04580892466335437b808d246e145450b866d144e1bd451586df015a029c04e8973145e1eec29f84fd142617242ff85070a123b5439d52378cda022c044808d145e34fc89dd13b1475365689d8da499ab28bc36f8a270dea28ac3dd873b04ba1c6438a8823146e02ac05388411092335450182a71a9312945074cd58dbe289c37a8a2b199f1eec6584cb7830a1062411cccf1046284c2f4903119a9208e411808b011202340348d95196e208c05480ad199e1b5450f865b0baa288c0458089011a20cc70587850ca228ac6a48e9a996f208c05480ad199e1b5450f85ed1426196c65b8a2ea40b137c05680a709b214f28a7c9371c6f031491b4ccf9046022c044808d00d2333c6cac6f50dee348e2b1923299ef02ac053808b04ee0f0c1df8a03141e374c5034ccf9046022c044808d1446333c37e86fb144e24dc0578cf7077238dc8358d231426453c6ca8a170c6627fc06e8e0b16fe282c1a9915388460dfa8a7c6631fcf1e644194d95a1f63f9c06f85c9137202744b9914f16aa36528a7c0df0dbe26e404e89730e161c3c3c792049fcf17244dc809d12e645ac69085e30cca198c8a74d23811a022c0448ccf0dfa335437d89371046348a71bcccf1a931bec37e89371446289c6a48cf7100a019c71b8255074210746fa88349c6f3524411882f100a022c044806700ca02341e78d9504520e8422d8dbf96fe382a67bca23144e1bec37e8937100a33dc6a4839f045236566188a2e9a93208c0458089011a030491b4cf794461c6c5198a270df61bf449b80af0e9a1b7c045808900ce023483582591a921e643cd8d9514060f244f782370e1e3f9c6ee8dbf098233da6dfc973013a22ec4dc8dbf04c222726eec42b1c6e0e126dfc9b9013a25cc45d8cb3113a23241aa82c10425365605580a7011609dc1534d49944e1bec37e8937015e208c36f89b90156029c04e808b011225cc04688330e1a1c2c6b482390462137c2ba8a03054e097439e84c116b632cc3328a131a47382c2f880c10ca1333e51186df145603946914823904628ec3368ccf1a6534b63418e0a999f208c51d86f52499208e6678a2f104617a45098cb701160224046865b1a9132de6508a2b0dea36544194823811602240468069196e34b451186f50dee1be42b18823126d34b665b8a170cda1b7c0458089011a1e3c68f870b0dfa1bec5a68937106634b46a4d249143d34b62ba809d011602244b9808d0cb6198450984e90be203c4493906b21f6018a667c08b0112023489d8ccf19ab288c51784df0dbe365a667c4d50116022404686f50df237fc49b8a2f1047492405786f51456289c50b866d0112023450f86a524a61b7c4dc809d12e61eec3bf90c9218a1d5c28382bb16b51c6e05680a7011a333c4118a230dee402431886430e86284c50b8515143e172429f84df0e3633547728cd3146e347632d85de99ab208c51186f50dee02340348563011602249194cd18cda48ca411ca2f1a5a334451b878f0e02333c05680a700d218f491d88231a92136429f4823999e18f45098643143e196c51388230e9233545014cd199a234745034d2d8c62333a68ecbc3141d334666786df1a3a18c46684d1d9a5a28aa668c6fb144e1c04667863d1a921d2440e8a031ad21dec3c78cd09a1b10741c24ccf944e333c68e8a2f1a1a288c66790f11bb934366868a130bd213542f6808b0112023403486f50df2158c49b80c122a5343651780690baa343491d8a23199e36fc68e4cd5900a1b7c3868d69107a08a466a523b89aa14026dfc0ad014e14f42818c61144d34fe6df8850995720040458089011a01a4336923b142e185c30d8cab09b2382c2b186510dfa031449b4d0d945e333c6868d3ea4a7282c928c1850ca9343637a8a2b1a1a28dc927c65b194134366868cce9bbb343451b4d3f9bba287a66accd5140d333e40088250e86288c046808b0112200441288291a7e28dc420877b199e41ac513874924a134fe69f8a3b249b28bc5118daba1e2289a69fca2f100220943a18801105234fc5118dab249e28dc4008829077249346668a02a49b27bc5058a0f195f02ac0548cae9b57493c51b88011052022c044806700ca0234926886f1b56289c511878f199e41ac22f83dd24a335a4501524d90024934414524f908a2004414884100ce01a441287150f661d7c437924d891a283a69bcd371c15)) (q (ReplayFast.packedGroup 6 0x35746da5259946e37d46814b6796ce177a7f6cfed144d48ae1a88d5e9fdb283c0458089011a48ac51b8bc320d649641dc83dd07be3fb292cc84d011a022c0448a0f245628dc5e1906b110a02ac05484bd0876282c670874905693fb650189ff06a23fb292bc08b011202343368e0b24a6194292ac5790ae61b02929c55f10454936370873aa4931e143718ce524671c3420e82290735481638d907c9b571e4c6594ca78156029c1588215055d208e04480651046007416981869047022c0338937030a0b5238dca2f1046284c31b8ca7147640c4511871b1b5628da653c0a9015a208c5098637194e1b528dbc0cd06fe03dc5034eb589ee3ad289dc2d5211b1f9c3b95015803a061a50dc41308ce282a411c8230c8a286a803c85503821802651c7b91b81286e50d8a3b011602240468ca29f53199441b4d9d9016491a6a6c0a9014e01946a3c16702ca02fc0804d2d9a9a059250dcd9d1046191450d48239a5a208c33680ad01521b62411c8230b92351a696cd2d141d38de3e58e6e9a7f22ac4a9867e9a5b1c6c51b8d2d0cc6199441185c913fe1abc4dc809d12e622045178a3b185634fc3e58dbf167638045b1893b0f2e06ec41a8dd185ce1fda6dfc10d0cf6180269fc71b146e1abc428867b1a7e36c63cb88351a930b9c3f84d3f937202744b9806316c6250459d81bb218e1fd269cc59d202934de12483a09a5b28bc41185c913fe1c6c51b809d12e617842ef88371066036c2bb82ef0f1e018c4938d9d147613ac26384c11b61328e6518e0a9047285c05680a90116022404688229a471a04328880706c6373a67dc80d100d208e315882299eb20345138c67147533ce07e83a0929f163c2ce87ee8e37253c38d4ccba316357a655c55f0c9d1c6e50d8ccb14661c6c1e2864513fd1c6e05680a90db2022c044808d195633cc38d4cab995628ec42080ad01521b643368fa899e721146798a23143633d431b8a1299eb172405680a90db219b450d8601108a10742e489b9013a25cc32289ff0212037465685e3070a45ac2728b55046e22640cd88af204533562e486011372027442888550f961f240e0908c9997190c50d4cab811602240468d36994702b405486d50d0648e450b48239a5a1b5238dcd2d142d1a065138823146e1a0451d8ed519aa288c6518bb901ca283c3408a3b19aa288c38d8a33104628dc400808b011202346ac887b10822114634875f1aaa41aa340c6811a7d328e3408d391956332c50f868d1a7e28ea626c3cb194603746264ccb8e3628cc6658cd500d248ec4118a370dbe02b405580a70a7a140c39e825d19f62104424841d1a92099c50182a7045235d4503882319e933ee36f8cd50e36332c034923b015a029c29e85030e7a1ce46558d390c2213642a280a919f627fc0b28b710e9533ee69c808b0112023467d86fd14561f3489d4cfb99aa288c38d8ccb14261dec5dc820104521b7c38584e5062e09744dc80ab014e02744b98937015e28bc3a588990f8a09e415388af16760ee40268ce98216078409d4cab9a72200430b861b09b232ac0458089011a01a449b86fd1a4532ae0458089011a38da4a7c887141d1a068038cd51446332c50986df0156029c6e882290d021c2c272894f195633ec1168201040a280c67482a707720eca655c7b90cda208c51b8801011602240468cab240a28ec436887510f628bc3dd8a2b0dfa12046df893699f7253c2ce866d1a7217d466a8a230dbe26e404e808b011225cc046862b01ca287c37e86fb126e02bc44c889d1256142c39e8317118e33ec705914f8eca193a4a7c66d1a7217d466a8a2310021b7c4dc89730e721cec28185990a16080430b892b01ca226437e86fb015e24da340cdd11996284c3368d3910021b7c4dc809d12e61dec17686810e721cec28185990402185c319862b13fe287c67d826d20051a0666a8a230d021e4451746818b3a1dec3368d390bea200436f89b9013a253c39e85030c2e18ac8a78a1f129a33ec59d87d90d01374666a8a231996284c3368d390bea200436f870f0e1a139c2728dd10e7a1cec28185990a16185c8a7892a9ba3335436f8a230e1a1dec6658a130e1e1394273866d1a7217d440089b9013a253c39c85030b32142c30b8bc90c56287c67d826d118d33ee4118a37108219dc6e8494f862e253c8db8a3b195619dc67d51b790463b5451b494f8b3a17d44dc809d167622f44a7914f19561a028a7c6330c5627fc50f8a2f1996284c66a8a23013a25cc3f487931efe460c5b1500799aa288c6658a130cda34e440086df020a070c30d86210a06149439c873d0c6618ac2ce831713fe287c803870f09ca32f2803c25d1996284c66a8a23137202ac053809d12e608a410082ab200e280a69cc08d1df233545118ccb1426285c2e48069247602b4053808b011214fc29e8d39020a18043368a2f1a3e1bf437d914ea15b03143284ef989b2145269ccd3907721c6c5198823146e335451180a9014e022c04483c5077e28bc4ff8a0f140e347c0ae8d59215a112c37e86fb01d228ec8db848a9a73285c4118a3719d234e43bd884919e6208c51b877b1092107438d8a331aea33545118ccb1426172436f89b9013a25cc072870905da08c43a68d350bc615e406f80d7117632cc44e8931232d34e666a8a231996284c50b86df13720274045808912e6) (q (ReplayFast.packedGroup 6 0x2240468a1302861ee418b906b108e1dec1c44847944e1c6c50f924d0fde1fc42db83091af10e2669380dd189a1c241c2431782861ee401a8a3b06de3b54513871b143e1b8439c8503249a284c408812b015a029c5dc870b0fde1fc407284df09ca16dc172827b047614f4475864b125217d428541438e36289c408803514761b840958681015a029c0458089011a050c18b8a07108e1c2c26f853d0c96347c4068ed3100e33c41b183891df9211e01a8ed514750c5e38d8a270286204401a8a3b0dc204ac05680a70116022404683170e16137c507853d10f6365432543178e36204401a8a3b0e0204ac34080ad014e1dec3be8a2b0ee2116429e864b101a283c43d8d55108d050e5098a27006a28ec37086810116022404680690a061cf439c83170f8a1eec5158cd50a2233f48358d790ef61dcc0a187709af3289c38d8a1f01ba45ac4dc809d12e635a45dc82391ff2400c45781e1204533f601a8cfd1475335650b85c919a933f6340880d19d714446e34cd58a06022c044808d142e14542ff84d719a132f632d8d8296e7008428048d7821e208e1a883b28713157c70541438ac21a5c411865081cb1b9c100870c806b0234045808901ca41ac0a18a33013a25cc1c489ff0796235c5018237006a1fe43fe8faf0e1e0df41c08d5f05de15dc26280d91c9d04ce49384e8806b0234045808901ca41ac46b8a03026628dc01a87fb1bea3eba01ac973013a050c519808d01160224072906b0e36287c1c489ff079604cc51b90fb1b7a235c5018703117643e411b89b907021ffc06780348267050c519808d01160224072906b0e36213446b81331416280c11b838913fe0f2c507843b16e60e046af80cd142621247d085f096e7283c046808b01120394835871b109a235c0998a0b0876280c3fd8cfd1f5d286e21d884891af050c51988d7011a022c04480e520d60d4c5b986e10ffe1c6c50f8a1b071227fc1e588a112ee26e404e846716860ec478d8c710f9a32f459d84c511be23b43879065213a0ffa5b9c71b143e050c51988d714360e244ff808d01160224072906b079622844bb835304f226e404e846716860ec478d8c711676231c46f8be520ca46d250dc71b143e19d476e48d78e36287c50588d70cea21443e48a2e91af050c519808d01160224072906b0e36287c1c489ff11ae28dc87d8dbd013a25cc5b9879916c6286a629c7d910a60c549264a1b879626e404e8a1a96e71c6c50f8dbd079626e404e89731066197c5b18a1b86a2321c8cf48d784f20234045808901ca41ac0a18a33071227fc1e5871b143e283c21d8351190e28bc50d80cd01ba033c5098cfd0bb62dcc3f888d704720b9c1be4b73811a022c04480e520d60d440a18a33071227fc1e58c87137202744b98c71167617c47ff8d9e94370234045808901ca41ac1a8814314660e244ff83cb190e1c6c50f89b9013a25cc1c0837f047233f42ed88d70fe21fdc6388f0f118e0664458902291af26e404e87291c65176e2db87c90fdd0e26507808d01160224072906b0712286c1a88a130256050c519871b143e26e404e8973077e30dc5b983db140608dc1c080df01ae176c3ff8fff11ae239c08c81e521c6314c59d4b73828628cc046808b0112039483583bf141e0d4405580a9014e226c114823714060a9c12e83af0766118408284b316e6057250dca130e36287c3388d3d185e0ea42e4871b143e19c44dc809d185e21443ff86e10dc63354909489b86a202ac05480a71aea0e0420e80cd0966366c0ae43898c7e0234045808901ca41ac0a18a33141e48e450b8d7906a20e241ed909f14050e2605580a9014e05940b38105236e35ec1d840e591360e2451b8a2b0f0a1b8c6758a130e1a1c2c0728f98913737dc1c48a370e36287c517878f11361ee43f786b110a1226e38d8a0f19d6284c044808b011a382c426868100ca226c3bd8a1b0ef2195432788231dca007c0c38363100e182492f4a1b8e36287c1c48a370ef620d420e8c370112022c0468df71c16198432f855f0ece33c46bf8461143535fe4dc809d12e6214c61d8a2717721f641758b6491371a043b887731136495c42a8edd08c235fa6fbc3891bee28da8e5c1870ca133ae38d8a1f0712496244dc08b011202349298e0a8713283c22588490e36287c92e8a130152283c22580ab19d612cc1dc83cf140628bc8e589ff1372027403289730712226c11a822d24ce0e8407e80c1082a282c5a1897724c1499e38d8a1f137202744b9834f06c6321c5058b4324c3325c3e4900291371dec9304389941e1dec38d8a1f24ba284c054844b015633ac25983b9145e0f3c8e589ff0e0226e404e806712e608a41c482550e1a085c3fc87fb082630dc5058b4308ce325c3e483b111362cea675d1cb24ba283c22592670ef631a424c8ceb04524982933ca0f24cb112c424526384521c328e5ca0f0896213405580a907a212cc8e5839b045233f4930cbb9144d472e045808923954976507844b19fa28bc92e871b143e175451386e10f862ee4630873b0fe23d24260830905ca09ec466c33909d22334483525d941e112c67e925ca4bf17a426f925d944e496e370870a9fdb0d4473b4db59e7e312c07d4d5d803e03ea0a1cfed1426283c31e8a27145e43c43e18a37110a35744058f6d1c1247ec41481430a362f1a6aeca270c7a) (ReplayFast.packedGroup 6 0x32c45178a2714761f0c37488511456367c6fb460b941e00d4511871b0c16285c67a8a3b247234cc27e84f1142632fc3258cf10b9224dc1e882491fd134ce38d8a1f0c16285c338803514461a043928d9f1a6533d63058a17141e3354668cde9146d32fe5098a17141e1c6c50f80a9014e48e432583d101d232fc0ae460b806a288c340860b09e233c4403880d1476289c668910f1406099c41d8a2b101a33d45174cd1811602240468d9f145e28ac6ff8cd11a61182e34080ad014e182a883c0352166288a84fc3591c2933ae2338f1a8c17151429f860b19d533d66fb8cf49bd31adc3bd803514461a043928de909fa284a6dcc77b1b3e36e43f84fe9806a288c340872b1fd20e7a6f4c03514461c6c50f86810d6e196c3bd8de89c2f00741248e169ff30da44034fd18efe1ada7d0c3bf06fd3e6606783809dcb08a46ba4ed59bfe193a6fbc681011602343f38df58ee6495c3b84dcf8722201a6cfc03514461dec3d08d9e9b8f007407d4d9f8d6e28da6cec01f030d33de3198544995f21ec21d8cae999b2d8c8724cbf820a3f6244dc0dd077a0dfa35bc89b0d6e284a503c3bd1abd226e01a8a23113628cc503808b0e8a02ac0538ccd194f0abc65382769137022c0448065011a32fc835889b1c1633dc07d807f018620d4257841d1416283c5bf84150cda118423b8855147533de01a903314452dc633a8c649137281c5b880351446281c6ce824319ee08a4046808b011232fc835889b141d36765038035144602ac0538b711b2b1d1c1584d8f81ee35ee1ea839e997f00d45118a07049e35ec6788835083a32fc1cd4d7b806a288c27b8a070d0235ec12787470e5535ee01a8a2309ee17c42f4801f00ca479a6acc3bf20d535561278cb9879e0e6a59bce09017e311a503ca030e36287c4dc809d12e62cdc5198a2704ce0f0c5038cb90e7a1cfc41a88330ff61bb4682865f0cc20ecc1d78b63117607048988d55142e203451d4cb98e36287c1e18267137202744b98cb9142e203451d8833186e20d432f86611a0a2d8c6aa885110a611b48734d55937202743ec87d71675341617582e7050932e6281803514461c6c50f89b9015a029c04e897313f613f429e863f13fe34ac087867307660ed43fd835b06ba48c439d4a07966e28cc5138a030786099c340808b0112023441a8807069e382c1d78461140e28ac374883b1c2a1cec39e8a3b13f61ee465c8874940f1a044038a07006a288c340806706d60da41b1893704a613dc4f3872b0a4a17a2503ca0b1b9e108c32a8d05140d346e4fd8d2a9a2f36744154b37806a36b45114143901221fc79f40359a2e00d451d8b371012050c4ff8d551a3631426aac14313fe192459b4d17806a28ec59b8809028627fc68b8877141e3cfc1ef86491a99345e59b80351476346c59b814313fe00d451d8a0f07be3562674c21704a92cde01a8a3b19d2345c59b4c5598aa14f2691d0870fed2cde674814313fe1c6c0458089011a28dc517878f1126348c8358b3707b6280c6b48a26966f33a438d8a2f112628dc3c78035147602ac0548d5508ee2cda6aac08d01160224691906b145e28dc3c784af1415348e674871b145e224c51b878f028627fc01a8a3b0116022404683d1106a35ec20e88031c16363c6914cfd88ee38ea674ca33028627fc05580a919fa28dc6fa8ce9141e0f446aa4d7b828627fc38d8a1f106a20cc20e865b225e284a674ca0f006a28ec046808b011241ac1df8a37028627fc6ac83db19d2280a6acc0ab0152019c032924b097933a66fa8035147627bc674883499fb28cc046808b011233f48358d7b14062104422877b083a35626bdc14313fe2dc4046808b011233f483583bf1af60334046808b011241ac1a88fd09aff00740804d7b811a022c044814313fe02a40538e8f02ce041431f86331426285c69e866d1c1642b40944cfd806a33f451d4d7987aa18fc07b8e6c9ab30efc11b91069a3f3804284911c9a0b1a042af8dc6908f11dc4374143828628ba35bc71b1a09050e5078143146e360c4238035147621fc5198a270dc2050c51b878f0e16137c38d8a1f0256022c044808d0cb6284c70585f1019a347c1e286b69a3f1a04032880d0d2e201c69180c301f5211e51386e1028628dc3c7870b09be1c6c50f80351476022c044808d1a3e28cc42383c51b06196c5098e0b0be2033435b880d0d2e348a35bc71b143e285c08781370d661adc69586050fde1cdc4fd4847811a022c044906b028628dc513878f0dc21c2c01a8a3b0e02283c42385751d6620f4674ca0b083a32ba423c71b143e050c51b8a27079636f487d86e10f1e1c2c04e897300c6249c67488470e7213042744ce9828628dc3c78a271ad21c6c50f83cb1b7a25cc04e90fb16c622bc0268cb313721f1c3e28ce91c01347e5138143146e1e3c6188229011602240468d5920d635a468f8a029ab3050c51b878f141e02ac05483d31aab394c25e4143806a28ec0a18a3310ee210467e877b144e022c044808d20d635a45dc8a030452347e68f80ab014e1d241554d1f806a28ec4048681011609dc10f8806828700d451d81431ab2283a0a1c0351476050c67eca0f19ab21ec6344143806a28ec76a808d011602248358143144e1b8438584df141e00d451d887b108a107421d8a0b06a642aa1c4c927062f242419c41438116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85c8e2408b818a43a2044c5410b421512034c00d0032005c00d895e80cf003400c8017003626fa032c00d18b100d600c8faa80632b3c5958fd915c10036046808b011200348358031006a0ef44ff403580620ee401a8a2300ca28cc3a186491a2d00c6046808b011200348358035144601945198dad14261d0c507868100d20f7c4ff8351006228dc35b877b1ac21c9a018c0651466283c03483df13fe019c01a8a231b5a284c3a188851d22282c018848d126e202443888250cda18c47fd8a16806301945198031141d01a601a8a2300ca28cc3a18a0f015602a40348a37110a338421d84bc80d300d45118eaf142e1d0c6f4406780ca28cc50783dd08e10196507808d01160224006906b006a288c38d8a1f0d02019c034806514061d1c04e8a1309fa2f6c883863f13721cac50b89ff1b3e08a41e58a2f14561ed46838a3b0be221ec0668d0d10890276046808b0112003483583bf0e36287c5078035144601945018747054a28dc046808b011200348358681015602a4053809d12e602b432c865d1c160d440a7822905620aac393872b07b609746cf84df1bfe27fc1d78c4d08c2107417584b9117e21ec488864f147645f4218414f811a022c044800d20d60d4401a8a23145e1754054838106fa357c066841d13fe211404083db1a9a21ec5158e8f14761ef40a78852815b00d45118747011a022c044800d20d61a0405580a7015a08a4158872b07b6137c6e589fe815b02340458089001a41ac1a880ab015202b41c0837d13fe033420e83db1d1e366c25942a58e36287c01a8a230e8e02340458089001a41ac05580a9014e1adc32d877b072a0d4448989ff07b60ac4157822904ba0e0406682a51d1d244e046808b011200348358035144603746af85e50452137c3974471806a288c3a380ab014e022c6534395811a022c044800d1ab10196238891300ca28da056c08d01160224006906b22ba357a032c6b70ef626e4509808d01160224006906b079209e401a8a230d0202b405480a700ce019439387251aa6094c26f801d02020e546f480dd142e27fc319854302be185440349b9806a288c3408c62922711c4046808b0112003483583c904f2283c01a8a230d0228bc4898a0b126e21ec4dc84fd0e5621141148fc6937302340458089001a41ac1e48279126e2f846cf8a2b10f60d4c01a8a230d02284c422841d1be60dfc8498229019a27fc39584df13e626e450b49f3801a02b405480a7101a18cc6a6854302be12343088870937302340458089001a41ac1a9837f01ae389438d8a1f137202744b98d350b9219643ff86ef205d24de00692049227283c6578a3b08e209e4006803514461a04045808d144e1f9c4898a2b1b3e4092489c7c30c171ba46584471811a022c044800d20d60f2413c8a0f006a288c38d8a1f137202744b98a2f144e11c451d87e720fa1f0c5058913146e10ec3058a17220e02044248a1314561dec6dc86e91a6220ec3f785db0eaa0cd433b8937066e3c3a49bc08d01160224006906b0e36287c4dc809d12e6037c32e83951faa130c7b149138d021adc7e8877b145637d4428460b806a288c38d8a1f145e00343408d07247228ac2968d9f13e511c6305808d01160224006906b0792289c38d8a1f04f2204450789b9015602a4053809d12e60fa4133835107660ebc0828461038211c451b887b195e12e4505841d1eba118c6ba837f04560334058815f23be18cc5098a1701be3f5c2e4912b0cde17fa238ca2f011a022c044800d20d60f24513871b143e0d4413383b3075e070442689b9013a25cc35b8797126e1e54754905f19621cfc3758dbd00c622ec5b1892f2262244c285808508e124de046808b011200348358353006a288c38d8a1f084640441bf90351425182e507860b145e02340458089001a41ac1e48a27137202ac05480a7013a019c032897304ce0d441d983af020a11840e084b30976107443d837f06fa28dc22e80cd016208cc11586b707da05743ca8ea913fe32c461386eb16ad182e517800d144e1c6c13c8811147641f43e18a0b1b821c6c05580a909663a0425d4395811a022c044800d20d61c6c50f89b9013a25cc2f185e50ffa196432e8f73070100361ca8a33001a182c00683b9006a288c05580a7049e3652305c3c314050e5600683b9006a288c3a18eaf142e283c5e18cd0801b00d45118a0f001a2f0c3a183d3146e3abc6f48a16801b283c01a8a230152029c3058747140628bc5138937072a441c5098cd5146e099c00689ff0c660f440b28cfd020a46bc505400d8d6e1e5c3ca871b143e196c006905f19621fe43758cdf0bc1003635b87970e36287c32d89b9013a25cc3e287c70fd21ae436081b903c600321caca0f0c1600d45118a2f126e289c340808b00ce285c65f87b90f7628ac6cf877319e213f4396824905aa11dc71d83950be133c650b8cbf0f72283c305871b143e00d45118a2f126e289c3dd8a2b0d02367c3b987c70f8a1d1c50189b9013a25cc50985c904ce33c41e889ff1a56043c33986030766231c283873123dd33c601a8a230d02022c0338cfd05aa088c1248e170e5a14b49234cbf941e182c01a8a23126e289c3a38a03137202744b9905f04ce32c439f87fb226214241d983af0382043c46389ff08c60f4467e8a0a926f00d451187471406289c5178a3b0f86) (ReplayFast.packedGroup 6 0x11dc03352e997220eba972c17d1016200c328866d0d32184c3048017209a4ba49728414a5d3005c020841d23c206ac0d6906b0bda057c1a889c3095a4792973c2ef16c94b8e16592e3224601da972cd2925554b8e16882d3100201cc2ab92e30ee21e8c5a5865503060614955801b00d22f0c8b0d16112ad4b8e165869524f54b868f08fd0a5bf0cac24452dd839e031409452db80e601d422e52d991324b5e231846516754b5612783cf07454b4e13287d10e754aae00c92aaa5a31e3c386498b86c6262a967d1431bfe1952966d28507414b2e42288410f42305c0d381ad228619546ff85f0a59313b429f857b09b94b1e03b927d25014b161b087fea58720141cf52c184960e8a95fc1970141267e07b899ea57b116429f52bb9b7a40a47d952b9884624927d5c6251f554ade1188b5aa56b1b142f451a58d224692959c343054d4ab695492aca5633c1425c52af97aa212a956c1d90b620cbc955c017003625aa954c5b103b20cbc00c52a7884e2d82952c5a50a794a8e47788baa543157c883529f835607da94ec01b002e00644e3529b889207e294cce01252f22b40265295855e0ab417c8348a52701dc27f85e8a5230be41a3528f8c7617b2946c249073d43761cf839d13d6437493e528b84a2485439652898a261862817c689205d4a1e10f821905554a161b3836512d54a0e18f8346844b1dd43b8822505a925b63ea896ca50303cc1ce527f8132025c03b81890aba0d2c3d78304a4fb11242238076a4f71944327817d0aae01da628c64918a139162218e44a4f321e46225277878a290a881c6dd22061b4a1fdc3ff07f60d7c1b08427084a2d5a93ac2430e5549ce120839aa4e33804905526f80a214f2936c2cf003149ae3528874a4d3305c4245267883207440c45261887210dc03b525f90924976222844300ed49664228841088a305a92bc39b1ada0e8264fc8531876327a929c63f0bd213e42f687e3244e03d40c681871dd2025c3278dff169621242268a78a4970b1c209524790de21c419485b1002d48e620790e6a4630ee41cf8f20a44f03ac857400d801a489a904c00d241148560069214a437003490d5203801a480a90bc00d242d46260069188802300340085125801a4492894c00d2251305e0068c1696bb00345ae5133801a44ca72ec00d1cb9270600689c0a1ff003487f4bb1801a2ec27c7c00d1f1d3e460068f909e73003479c4f13801a3c4a00cc00d0031005e00680168037003400d4e3f801a38fa649c00d192532560068c9497ab00345ea4bb3801a2eca5d1c00d174501460068050974f00345d34077801a01da5b5c00d16d52d2e0068b4a96df00345b7522985de44f2911c5cb0b9a2e4290ec23917720bbc1be5219873e0904021521385fe0962902c30107414136006801b2099381e006869b0d3a381a8fbc5850be147d6006824f221e1cac2c29214a3df099c57b51e1801a48628efc30306020e8a764c0f307a23b228e2c00d16961dca8dbc6170c4218cc09151b5801a01dc2a9864ea0b7003400d905aa35f16ac327519f817e048a8bdc47d08260ca443a4e6783b2399a8aec01f003a140403a8258a28f18dc2f651358d36316c595512b8e1a2b9a890c00d002e006c8de51078eee1dc419482d4a203003400c801700362542874c7710eea1bf4873c32705a9439600691f51081433e00688851e713dce1ee8de315122a3c54287c31ee6202c53e8749219e20b27b9c3dd150a378c5478a8910523a8c4428f72a19f22246808a809bc720246f150358042156c16b502f801a155c03b81770ca103565b1889901aa05ac05e502586d60da44b250218c561b5a6a6c1cf1a99406e3bf8a869fd307647b54fd182fa10627e3c2cb0ee53eae28986169ee72a0c8788a8c9ed707443284de983b237a27b1c5b70fdd3d76133826b04753d3e37487549e6306fc1ff4f15a22623246594f0f809e192a77fc47b08f241aa771c3e11cd93afe0878a3e9d6b119c1ac83b69d03073c06291f69ce341f453b4e3ba1e22a226fbc62d0c2d37d632d8de0841f083c15f4b69801a157c2ab817d030a01dc5b480909bd31a148354db98b920f7c6958a3e9b5b0d6453b4d9f955e2adc5588cbd155136565508a9b14ba45cc54e4d61953608dc52e4d5989ae14526a9caa10f1e2a6a6a6c0c5030d28be0068871145e21b2699cebf15d9345e0068017219d343654491e11509342680d8ae499fb0474080816699eb0b342094cf18c9e33862cf857b0b8d337e22c864e99a3047c30d4cbf835a117a657c69f194f1f744364c598fbe21ba5edc32f0fc92f0e00680190036005c4d94b558a2a28ee2a085430b02140251bc47900d128ce19082ae945f07545d34a2b809e0ac2513c32d006b003401a4a238f1e2b7250fd01b1065001e13c8006856b213415a403986de00e249bc6fb126d285e3a68ee294271e2489a4a0f90023c523f1c00d034a01da3f0c7e101321f8a505cf471e61280e3fd91ee800f213400349ff805645ea4f9c02b16a926e601f912a856b0dbc15a4039909a00e24b9c03d1ec524de2a6922881430284738491389aa3ad238dc9a11ed51ade37192228d0316c477f44718dd234221cac0a521c90a9601f90e6843b1bf490e42119012451a0a7c4c3220102b6404912081570b8c10840a98dee3d3a053c325043902761119020811b)) (q (ReplayFast.packedGroup 6 0x4e7600b8022a6e712549c5939d08b2118426f93730c9d4e8600d8017273f259c4ab8cc900454e7622c936509be2d1c00d801717864e6e4b389570f0a3b829c5d2fb08b2118423e938b0c9d4e665978ab8a717137c336938aa72f204c40352fba5f611649b2848b08b22d1c9c6c6550036005c7588500a5f74bec99d938ca72b124436e538d88b2193c97d938d09054e4e8e98848a723069c6a6538d90c6210297dc4590c9e4bec336938ca71f08a4153538d89be11849c5c85526f14df624c937ca71303049af52fb88f21a1c97d5387954a2c745678b1515c24e161ac93838b9238529c0d323267d4c7e5668b2715be172498f537f818a022c9af8166a6fb125c36e533f98de3b1499f537b9d8a20d29add0f116413b0e039807508b5125624a8fe900324d6c761501f8e162ac2765c81f10263b2a761cec3092a3fa400c847d08e637fc80f864e9d8712547f48ec300314de65868b1f19922c929b7cec526de2c2a9b3c8351536108c5414ec39d864d6e37e92a89d870254761801d26b64b3a761c4951d864d9c37c872126ea4de400c818303b2194c6ff82d321194de61b4832b26ef0b34113537588fa11fc00c53679d86125422c93670c9d4dce336937190aa3b9a9b7cb1d0efa2c8a9b3c1d9003211f4239901f8cda118442a8abc9d87008400e8ec30e2e140422c8073203e193a761c4950a6214b426f93670e421d1c3a18ec31bfe4aa400c81d925523dac00c536d90aa214c99287c326514da65518a93095a2902954c32f064e1dca761c4611d86193c33681d9255200640328771064e089c1a783650caa05a40d381a310924da442a936b94ea2ca454783c914ea2ddc58b536983b2118423c86870d2e0f9491e935114f22e4c63d9342a6cf0084280845900e63b0e761936583b207443294ec3803a3b0a9aed35d26c741f45538a9b153a43c45505361848a01da9afc1a5030d4d7683e8aa4999f09041134495999e125404b801d22864d6e0c381a5269314b42f6533986a631ea667c4950132025c26f93390df21c849a485a70aba16ac2cf85a90a5a14c43a3848b1b52333c36988810901333e6678be109014d660b18165035204028e5c6e90e75333e00e8481025209d49a891cb069e200c1b2865110da3a6c24c816317261fe49a1935526ae2b245638ccf14c14d5e2e48ad5202229f29aacacb0b922b725c9c7ff26a634745c985e2a6a72b243748ac6a397007411382d900e2472a9a8cb23163a29cc58a934f8f76182a9a6d1ef14cd4d2e5658a89183e294a9a4c4950132025c5a3848aa68f172456d534597aa21229a1ca950b922a4a82bc52d20ad4d065958b1d10762c5299cc4950132025c010801d0a02116403981872672122a99fc70b267b20cc985d30b15894cee424849310814ce634d8652a66f026404b8488a65f1c3c50b8a87046e29b2897c3d1225d3b9e7738b2aa6574c8c429870f1f754c063878b0aa26b1c3c586449586d202649809143081e125437c8721172f1d149904495a60244d48a18403109205f42078b97003a118426f932b0cda1a542d4821d0a5a14c43a484f90bda01dc24a8245265e4cca99ac3d724e54cc61eb839aa6570da498091352286100c424817d081e2e5c04c8097003a118426f864f0a9e169c2ae807721ea14b429887490bda125410d8245100e03ec4098489266646b4995932fa6624cba999cb0b162a29cc6a18a8ca663384c993532f964a2c4458c87cd10ad4cae992932b265b2cac570867115fd4cae993932921e24c3e9878ad6a6532bdc3388ad8a64f29d45868b1722e62a3a992cb2515ba19c457d44958132025c182834b092a126c752923d01f544d6980874322694c765928b1110762c6289ad301172e008426f850108b201d42c0851b0e9244d498e53239c062c143748b02a26b1a1434a866d043a118432a840f08064c8c12d8c6d264a2c8c5858b1514e6099c89a53238cda026499186df10924c9c637cb23163a31bc585532788c24c9642a9316a6470da4990c275044d4c5e9908ae2a6034c5c37c8b9706d24c0434a930ca6034c0498b532196024204568531f959a347457e531d843a1f842d953018e421be49805319844e1d1c13a5317972e450c2078403262e153c0be931900ed4c5656e8afb0ce24c5298dcadf0ce22bf27d8cb1914de2c1c7d88a88a633026404b874b091208fc1a28304a62f450c2018849172e137c10e864f260e19b423088551dcd4c5642a8b24a6272124420843b11214c465918b1d1a5e2c2a987c67115e94c364078806a617196c57a530987360e841ea80fca60f2c8c58e8cc916154c165628ac919922b2a979cf9d14c149fe56b8add19922b6a5cbc3690d364c149798809172e1a6c98292f3101211dc1b4801d2286103c201817d0c9e201c2a7821b0e9249fa982d3030a9e497a981c65308062122979d2f30e421be434d930186d202643a38275044e103c32852ff86a22dda97ec3511c294bce979840322854bce34d92f30e96337c34d8369228613e4207817d0c9e01dc2d5823f10da0c144008295044d4bee55d92f99d8a4bde41992f59552196c55752f38d36193c42f847711260da42ae84590c6e201c55d8ec5221a2ac2978ca89150e332454152ef888a01da976c09301220b5c4b380750f7a158c48a50ef82fa06b420c4f8ba1de1ffc2368f8aa5d7) (ReplayFast.packedGroup 6 0x3bda9fdc69727f6501ca028492a80f1a6c1b2836726a24ebe04893aea80b3634a01ca8919422a1aa00cacd14aa372c54553ff86a612b29e3c097278d4ff693e92d4a7f72a4c9a185dea7f3125c24c86daa7ef089c04853f595262b4415a8a7aa7e721ec6494e87803a089c094834f06ca057c5c9934326aa4d5c74353cb96122c4c37093caa7e331cc59553e980324fa29f7cda71da6023a9f6ca91106e4fae2118a78a7d32f0c00b806927cf008c9f2cdef12ad3c8e7918ab8a79f49f41ce539b9786006c00c801727354f2e5848b271b2e2c829e3c09909154dce69a8ac4a6cb1254983485f98de12569b7883289272b3c243cd3515c1102e42f84930e2e4aa4243849508c2102c9b281d9275a13c49f153658816217c24987172552121c24a846119562dfc7b5809312d601a444f80228817124c38b848710be4f2c43588690ee6102c4a54ca3a3c20e82249d37326ca3fa42438ca309264eb424a846109de4f8a9b9cfe9090e328c24984770d36019a249cca30cda4d947f4848710be125423084df01320cbc239847d064e4aa424993c7100220140c28557083214b428d8529244e47842f6919f01de2f1c03b86ab0886440c446874926662154993d3271649328e7f4848710be125426f8cab16fe49ec328809112ae024c165840310922f0c9e58ca30ee61b7c9b94ca3994625aa9e5c49510be121c5bf8cab08ee26fa9b2c48710be1254230845926ca49443278493278e21ac2d8801b27c54f1e3ba840f0ca9124e1978b390121121e24984fd090d44d600b93e2890f217c24987172552125426f913503b21a0427d93c7178621049a28486a78f076400b801b0cda11849e593af802e006c4e186970d0e271c84090fca26b217c24987172552125426f8cab0a5a146c29484fb1ed64e540218619226a4d144df53959d1a005a89ac9c31366024c4e385c90bbe196c87e86d50da6127c4df50e99956270c049929d0b92137c32881870a5a14a40d186d5279d124e42f849521d23fa489a93951092210491d8493090f218c2435395a26a3fa4245913510be3fa45a48bc3092a217c7f491351692006c00b895700d21b8426f93738036005c8aa870aa4774dcc3285135892a217c8748fe909be0264197832706424aa497d8b390dbe20042ab80910a5a14c428d8529244e17b49c480f1017e03bc3288bc700ee19b491d86ab226a1d2412b8305271a440c44193c6a71b22249ca537d90aa4d6e5538a8f06a60dfa89ac32106561184241937d0e960a9c1149134a6772c245948b2726b62c4a89ac855226948ee190832708f2218c42093c704521c3c55850e988b24d9497d93030c9e1a042d8923b00ea43a2981c45927194bee1978f1921d1217e24a92fb0e424ed442f93af267621044248443088a10ec03b857d2606218c244533b892a4bec42f871708c24cec27b92cf278a0614206880710d24f8e606896aa7c3259c0118955269e257a99dc49525f61c8442f93af276a118499d93c50cda4eb49e5801b0d0a21549ea53cb90aa25aa9e2cb7f2756193a99dc47726754ebe04c8327064237fc92886550122100c0be84f527894eb600b85a924a14cee9da84df08fa4f2c23e93b516fe4eac9d6485fa75e4cec42f53df95462c6c5938b2125722a2a6b7c3671add217e97d874310bd4efe9aa85c9277d4f7658e8b151bb229ca9edc8370cb62b244928acaa7b32a9c58f8ad1151e2c5c571835327054f5e48b8a7ca6e32a7c9a18e151539245e53b8a8714f64e14542485f90be4ed424580991bfe4ebc97d872108c24dc4401864f0caa19b49c4891710aa48c6553923116554dc642f92fb092a11849b8866d27ae1d1c9b553d5a7aa2caa9b5c85526d54f5e24a92fb275e217c9b893b5091602646ff87210a5a14a427d93d924fa1aac9be93d6a7b31c84296851b09e23bdc30e8367017e245a9ebc3a3271219529eacb1f15a22c949278b00a6e31c5c9b85221953a488452e536b954e0d649b5500ba0162a3a6c4c4991b114f3654e87c315414c7e5518b29056a2a2a918cb1f164a4ae4547485fa75e4bec24a84fd08f24ed4390871708c2137c9e68803101a2024434885f0c9e19446ff857d0b3e05a49c4852d0e8e1b4c98f935124624f449e991d121022a4c99c8a7aa3a3474453153d395f62bdc57c934f14cd4f4693e83a0a79f347487e53cda76a137c9b893cb8d364f2634386970036005c5e190fd253a42044e153afa75e120a9e3c0f101de115c9e2c30500ed4f0e5528b2b056a2a329e0ca95056a29f29dfc77f15b540f607680ca92f340f44bc53bd953e1dfc55053bb963e1dfc59253afa75e21a497d8717276a1a6c6ff8495100e19540648481277313c404853b7a6862a546958a40a76b025c6ff9364a76741f45534bdf97be26129d8cab520fe2aca9d7c6510c9e07446ff938b813212029b8c8070ca2193c06493aaa5f71254230938b259e061420188492756193c97d847726e14bee97d938b092a4b3c0c293ab1fd24ebc24484ef01214ebe23e93ad968e019a9d5cdff09a6024a9d4cd6114ed4e9e1df8a8ea74b03c404853a3953e2a6c6648aa0a7430f541ce538ba5f64b3c0e89373a7124d2297dc45926ca4bec9c593732606210443193a1110a12229d0d2fb08b24dcc9c5849509be286c981884110c64d94448868527414dc633684df26e1))) (q (q (ReplayFast.packedGroup 6 0x193c32a945f0cda217496e93d1297e077435d865b1062530e54994c1895e29eaa5fc4b702be0fa2a5dc4b509720f6c73154b789be502c3908717112652f4327865528be1a6ca5b88031b9a032443781a3144e1f9404883290a5a14c43a393511d0e4bdaa5bd40b0e4252ec29685310e8e4d44a5b8ab4a97b37fca3c869b10e552de327865528be19b496e83a107ca058ca5b54bb883a1d1ca5cd35127b64f4aa5bcdad15664edc70a9357155151769b48a76a87f1c3c385879326fb4a8c11d51158bc6067c2ef4ebfa6463362148c2911d7e025c7928dff0aae21245ea852d0a5221049be88910d124454328537d85223afc79284590a5a17b40668841012e37fc2ab8849083a14c4894869d0ca251740e381cf00fe1da442d925302ca201c1dc834f06fd490e08a89b89d7f0a44a1f8ebf248652dc42488412476462420e86c50cda1a142f680cd28be06b42ab8077225214c417d82ff0e9652eca328f01137e489c93b94b926fa4d6c23393cca9771ee451382a7077252e6428935aa96f3afc92182910a021164039852d0a62193c32a945f1a9a19b434188410d9a057ca2bd3b71dba4c0e5718ad11ff6296275fd43f0522102c29685310a364c0c42484f90bda210491d841d268a44a40669389035a224422a91430d2e218417d82f528ca36b455c89bf244e005c198825d24ee0dfc1d98ebf14f902fe05f8042a607140422c80730c9e1954a2f8d4d0cda45740b4869b0d2e4c0c3ef877510922f84159841d03f6057c9db835907f950fe148944f09be14b4a2b850108b201cc32a943f0cda4de4a5ad43d10a150fea1f8186a9673fec52a542fa85e2b12a1fd43f108152c63449484a95b196c57b548f879e0e7a148c291291e1a24328852d0a524452a47c291248652b433684df291d52be3b883290eed4f8e23393e2a95b193c91d8458a9572d0c54d52438d0e193c328852d0a52116436a81c724750a4626f92430cda0a44a47d48f1b2e52a6a5087c3294f3b7455054a19dba2a72a47c8511b2d458600b91609b2f2c347ca8d96a2c32f0c034801922c24aaaa0fc2c5221a024289dc01922754576280845900e601d432a8f251a9a3ba400e91071002187476c86ab10bf1dd404c82d48523137c42f874b0a5a490c28d8529283e102c298941d22ba4f2c27c869d0bda523c06694a1052201da886c271044d0a4620584df27d21f7c19f82c529160cc414883051b5a1074a5194a5221a3e8454654a59f422a0a886c78f2219528e7d08a88a94303bc9f387df293b5194048548f8bda03c407c807727ce1f7c7d38090a7cf2f0c034801927cd491e6f78022a2bb1a7426f850108b201cc03a865528be05a47748dcd289200743ef91070eea1b7c40082b3014e491c18e8893293a45746d682a707b6523ca4fcae1159e2a3460f8a56a91f523c985870b1aa620c41fe549d879e0e741cf841d04521c3c980930b106d490e42f924319be13e42969492a9372c8c5708b1515fe2df4595549996462c545959455113d525e11f8226a92b02543f3945aa927193c2ae85ed24765174a48c0950fcd523ea468eb31b062a6aa46caa11b1a2a22a45c7df058a1dcaa44c181011d521e3c784aea487217c328864f0e9614b466f84f90a62102c2f6923b28ba1f8c06081c70f721db43b4808f047e490c401885b044e097414c829509760c1420e94871616493458a5487906a2ac4926878f1621490e0e781c727de21c403f92431125521632986d5038e061aa41ca9f095e2a1a9b3d36f260e1c2c9b3548190ea51e4327547fa6de137c22c864f0d0e4c14983930b0e163b7c3fc8ac91a3a2be242fc85f0a5a5112a3ec24b073551ee8788ab6a8ef0d0c25a5471895e2a0242fd47710be14b4a38485fa6de137c22c864f26461a1c42f8c6f0e164c2aa22d457288951e62d58dfea8ef137c22c8f670c9d51d63448685003151ce6958a56a8e3511496785ed0d3a4e22a37d07d152151b65538b2b151e51ae21183fca8d3187405f8ef6a8cf119c5bb54658dfa49b43b9545b82ee0604a2d8076a8c741f44288aa6a8c301dc16a80ef0121517e32794510ca95176328923b0fc60304a2dcfa7011d500657e8acd0cb65002a2cd389074136b61a88daca8af4b3c2f6945183a64e227b3c66d1dce3d9ca288854a8ab119c552545188ce5142a29c52d0a521b4a7b3caa5162a3d9c58e54519536285c54f544f8c9e511422c544d9f762d0aa25c23715194e6e34d869d2735512600b8186a88f398c25c54458c9e48eca21c0971bfd51065628ad7261634d2a1fc85d1a1d50f6a1e87c30f7a2c3aa1ecb110f9a2c62a1dc3d3073950e634285b2a86f1c2c5828b071dd62c0aa12c363284950d61938321060950ce9a58adca8632ad43bf8ab6a85f33245645305a60a34d493f542d877e2a0aa15c2cb0eed365e5868b251b2e2caaa14cadb0ce22be27dbcfb715ad509e0458618a84b0da412b54238d2e50745d38da4a8430dac1b489bea83f1a6c3ee8e7aa83b1a5c6d44ca386c6328aa0dd2a905961dcc3bb855d0fcd50662078656a82f2c6c5388b13269e2c82a0acab519422adaa05c69728154f069e08ae2a8272a8c6c68a8aa8230e6c1d1836701f9503e87e8bc32022270aa06c3c316ed502e296851b1b5150164428c92a12729d4547909314b14ef6a0293bd10655026401836506ce) (ReplayFast.packedGroup 6 0x10c1b2946518ea4eca309c6ab100e184c9e08017295e1934065946300ee4f2407381a907d2457aa31c2c527c70d0418253c1a9ae257c4b58951137625549b5c35922770f0ca334e8785221d1c298852d013a1c5c205865129ba4b749c4880f100e03246e6807118fa520489d83e91da60242452c097012a52543f38eb70972073432842d99b460a4427e87470a5214b404e871709be0b649fb8e870cda1a0c4078807069e4dac1b3801727ea4f0418388a5275f52a4428536b869e19b49d793f527820db4a3280190f720c1c42888a58b923084689936b0bc634f42ff904b038222929d7d28506ca4f8c4a84e87a7ee0a4404e87170ca25374743880f0192201a6d1c29109fa137ca6493af1b46027414884fb09be13f43a394c9275e534c16a87210e2e537433694d5279b4ecc83e93cd28c55356a6a839b07420fac07980e900ee019c1628ed4a9bb13eca69851b0a5a1c8438b865120ae186440180c50086535e9368ed4a9930274446945328db19b4a685027a4da089a7cbc55d1f2d230654c8671152913366d68aa7164a2cac547946d204e02cc1bf42d585aa0274148870109be14b428d852909fa1d1c27d94c924fa0b6498f8dad27ea3c849df94d72782203c2e48d131fbe178ca6c93f729b61944336936b1a7a412c2ff81c1099a0db400b8307114a52843988850914b28e458b86ed13711336266874d03fe0064a3288a5060e1ee44608851147226e2a6dc1a71b99536638b8806a9af1a0c9c854d590060d941b393ef08b553467788abc88b7024403342d588ae3b0c04e888d05221c8438b84df0a5a146c27e8abb29a24ebca69939105aa0d94a6742d58d2a19b420e880705aa184c00b94af0c9a032c0d6845b29aa0bd46e454d5955221448a48b00a72319449c88618a9a7025ca4a86990ca153461488457013a1c5ca298683101e201c76994cf86ce26faa66ced90c9d532620e84fd0e8e13ec93e93f520fa4f0c8a48a98a98b4fdc34494950ca14fde2ae86850c9d0b5676a926d05ea0b5276ac773144e4fdc3f342d98d122e9204ec2910e2e0b649f988411092466c04e8ed5298e069c6e68807101a2174327857d225214b429884fd2989531e32886550d3637faa62c41d14f236b40d3938925ba07eca62409d85220b64424841d10824fcc38b8b4929921a7442e8861100e51943b88773069e15f417a809d225201dc04881ad0356031ca6354cb87ee06f40b854c78a5a14c427e94c6a9932d2414882d91092107442093f30e2e194432781a70afa353403b912929160bd4a2491c5038e216c403834f0a5a14c427e8e9b298f29e4a62c15f15522ae42568a42a96f2b646958a4e9e1b3c3456d43f586b20fd2174c7f505d21fbaa4fcac315aa2a0460f8a4aa8170ff41fc8311057d50060bb8076a6972a548748d8c85b30b6434e82911daa02543908717239e19442be818128b6023c3b6934b10064c629a5c2d90d3a19440c0808f03fe05dc8e7857d05223b54a2d87b9039e071c3a68717100e4fbc1a784fd0afa01dc16e865102d2137ca0581010a5a14c4294874702be1b54a4f94011e424efc9a594b708462a64549908115294d2ea2e83fd07f220d441b8311057e43a42bc88ff11924d2c7be88bf218a19945614ed58d3a025c76a42d9852213f416c54c1802e05eca458076a97f4fac5485027a17220d441b83fd07ee15e423288a9204d4efe5ee898098fb069c63e5357956e4fac4928ab49d0f061c0d1852d0a521b5216cc2d90d0e0a44390871709be502c32786510afa4e2429685310a521d1ca2986d51102068c0fb8077030e35346e6812b02c60b7405788071d0e4d441f2836f0742107441a8aa9106e198c33293bf0bc600a407088d5141a22a268ec01921fa2f0c68e89c29b174d3c5304b9395f22d7c57b42d985221c8438b840b09be502c16c8b490a5a14c43a384fb1b16200c5c98e870cda2174432864d28ca1dcc16d801729160c7403b93af279236b48ea80cb020a3bd40f7923d07724d5c5678d3d15c147560d691d4a6af19b40828ef503de12e420e9357280f2b1c6c38a60a79303b49e84e878e2e2d2427d86511d0e216ca328773279201dca459448a79301c40bd82d581220b526c5c2910e2e0b645a484fb0e8e14c4296940b09be201c1a793c91126362c336886128ca1dc43b982db0c9a0acc05780c3002e0d9c063948b00ee5204a4f9481280e5002a40c1ef02bd501e0c88f2127f652040d781ef12f24edca038423296f29f453d9081150152060c8841d0356057c4bc93b7280f0ff41fb8835106e06f40b8857921d2238c9a590b911514fee7a38a1c9b171c5c4038b492816102c328887501921f7c6c553c99692102c26f886f1d0e1f7c00c93c8a75f2aec5548aaf21022aaa9abcd3d22922b52874cad50cb62afa743cb492816102c43987df002e362e00c90e917852e4e6c5864e85b30a44a0587210e2e102c26f82d910065204336869b1bfe1954a2f8dcd0192068c29685310e8e501c9fd82db043e088c96e935127a6057c743865b29824eda16dc69b275e26ca16cc40b052252dc26f940b0e421c5c403852d0a621d1c27d935127a64f6c20e94bf1bfe52f404c869b04ea19449c492dd27a236b416c8077030e007416d83050962057c5c9934326ae108c53d42d99bfe0264038817b05b2089c9d554bf883a)) (q (ReplayFast.packedGroup 6 0xb1c20984372a8f52d455e554586d2193c3288dff02fa026403b82752a65550e04e87172a820da44038721090e102c26f94c7101a060c0be95430c9e1a6c343885d26ee00644208e3d04e21074296853109fa13ec74d935100ee10dc0fd83e502ce4f6ca4f5543a98e05f438b83690e4215f46ff807701320b1c98c5541813a4f147c9925112ce257c3369541004625ac3dd8850aa8302749e284df298e1a740c2817d09fa13ec16d953faa6a01daa9ec183083554ee04e953524f554e67249537804625ac8df8850a73f137c9cf553588862122a99c2c7044d350e5868a751a862a3aa25d44b14e554b64408ab8aa435484a205529aa062b2aa92c2d308354e06045861c890f14b424352ed86c610d48974487890e17b407880f9013a31b420584df09fa13e41b191e100ee104c16382cb2a4a255a70cc7bb1c31334e2f68cd301e203e41b184f923c201dc20982cb058e52f434393c499a703c407c836309fe478403b841305960b1c9e2868712d64bb401144878a5a121a148c2910c9d32ee1d081590735121e04e840b090e494463684df19a61404294851b00e601d49c08749197654b4a5e941d2a5154b610e952d086a54c6991952fa6de407aa96c3630826085ca80552b8cb62b22a94c9c3136626f484089c69977494463683632352547ca5e821d26461f84a1c9161059a104c21a8abd069a50f45598cbb0661548699f86e329a95106a208b0aa7035484669809d18da102c243925109be549c10e9380aa4f0244049808f27d154964b38a171365548e6298b64aa43027420584872a3e334c280807318da146c294925109be1d2ca8394bd043a09049b787e1287245841668271066233cc1998ee7287a1fc455b551f83061a24329551da6ee09c48b0551b86c63372a8ccac31a022afa9bbd377003133ce1b1843521da33ca669c09d0816121c9288cd2aa2f087404995158ee252bc3f355078d0e193a96dcb5f1565334e39083630e8e13ec8f08ca3082630d43f182cb058e4f82243c3630afa11648f08721082630d465181850fc60b2c16393aa813b137c04e84872a0e334c4208883110a4b6c3a48a7920fa544e54d8a5d1a862a7296dccd32a0e02744248453225215f4a7f8841103e1d249cb945f25b64b0aa87caaf0ce22aaa76bc0991dad217e32786551e4a3b6477486ab003a217c687515da8be17b2669d15d2a0e121c04e874919a64d72a5ec0910126023c8b054b190062064a8782ff0739524e8788a9a99a714b466985ed2a16334c27c809d0a5a17b407c807701e2146c8ae8487292652c44058ed328d152c67688ed91f4d4cae15a8a82a2bb0274a83848709be1d248ae8cd309f2027431c85ed081603e403b932b07a649f44449177096a200c17c839aa657027466986390bda03c407c950717d213e429484872206204ca8594c527ee3b4c048916099a7334c04e95070e92121c26f915d9b2e4376a8990732889334e04e95070e9214b428080730a36116424390dd19a62004327865522ba343c7744cd389be01cc22c8cd307a6365ca7f94bd083a35f49b7883527b9334e03a80731d86334c1148255042e1ddc55e93dd26561254a42c4672791437604e95070e9214b4280807500e61164294848708164374761948519a6086c12a50dd8e9214b41e9888922ee514c401945f0caa437400e8ee8a90b1164280807500e63b0c1a68cd304aa085c10a801d0eee52c4a4287e10d0a0cc48b055139f362a92839c2b520e554463e1873eaa1f200c40c839eaa1b32c452d550ba8be4b3c6ff92f5812e4e226bed4af05b235f28e6ced3137d334ea7f945f0741121e2438cd30139121e205809d1012121c29692f51bc621fc1e991cca88b365453b51cd90e21a6c34e886f288a17b48e6945f0ed2201a97acabb2a0e4bd2a5ed45f07394bd626f8ab3156e37bc55852db843627aa8e6c5ed28be030ca5e836d0fbe0062243c40b013a46a440484df2a0e140422c851b00e601d42968749283a121c43f8c4b10e221bc96d869d186612d425c83df03f1121e97a91cd090e2b145678ac71bde2b2a243d3ed090d4736761807329fe01d466e945f0742086c8e655098cb62aeaa83c74301395416a568ac6a5eb46a497a50e9a1d22b8297ad2f51575540e591865b15f552b6a568b14aa030e841cd83d901f953fe32a8f251b9946a6404887d235153f63e38e00a9f72d0c55154f998ce2a827f7cd8d1fde2a3aa7bc1e907d1536e047806685ab1ef4a7242918c12201a04ec291013a0b54a7b8848a2fb203c40394db22fa1942a7bc74709f644a45ea8abd29eb2a44a79c2b514f153c631d8be8a9ab2c7456d8af921022b2216ac2d5013a535414854ef895e2a3aa76c6830c9d53ae3de94e98efe1fc2a73c39f09420e82a72cb431521538e93e8cb89d0f3b747438a9ea9c319b477854df8a52146c29686830daa18640f994dd9a9a1942a6ac74729a650f45a19220a9a72c9458f94c9962e4d3c53a549595420ad45445481953e0ad45435467818a010a80dd01b15114f265528a990cb62a4a725c1d71c954f0698d8b289feb3fd45684fbf883a2492743cd311541368e8af82a30971229607a85ec8c2703d494742d585221c5c16a82d98aba3efa16ac40b05221c5c390809d05aa1d1c6d182d9111613ec452851b0a5a3a1c33686ab0c26200c30e8c9d023a) (q (ReplayFast.packedGroup 6 0x50ce9ed8af9282a2494a94542f8d2a1a6400d524b8d0a1a2400d4257813a134c26a82db04ae13c426f953084af0274269865502fa3c94243840b18f21a6c43f801b27c61d24925802104ae50ba63cc09d09a6135416d8c79090d50be2768716a7cb54ac57c53e386c610d41e9932ea7ab2acc9c9cab128f62aea997c413063a12d2925c72109ea1c5e930871700ed31f663e8ee89b6b47546da51bb9006104a298c53110a1121e04e84d3090e193a7b3d0c705ce33325ccd1d328b1121e04e84d3003e121c5cc86551e4a4e4a5ccc09d09aa134c16d8b991ecd331e6638a44a2b719b4aa34f67813a121c26984d505b613c426f8f66a2b30d0c25982990661121e04e84ed090d33d658d8b0916421df467a4487813a134c32a817d2a7e027426984d505b6121c5ccc69709e213bca3f4487813a134c26a82db0caa3c9433684872a8d23168f08412890f121c26f817d118a13bc8dd801b08162e646b9c4ed00ed2e665cc82c31a871c5ca12841299eb2c6c76f8b0897330d1467a868500361c5c1508b99096933d644594ba918b137c39084f709ea01dc4628b2b27aa4eec34288350036107438b8abc918b19b47e188c5172f10dc38b48c580361a54336801b0d0a53546988813959654a469a8adc8e2f0b0c9f1448789da498216dcf2505b252bc00d41fb95122b745659529195a294a04ec1fb013a121c26f82db118a1074409864f0ca24f14aa48b9b1bfe102422182ff0132456438b8b969027231416d81fb013a121c3368f930caa101c67a8d73108221dc40994d909be1d2455994b51a8533d604e88c505b63e4c32a840703f6121c67a880929b2107426f91598e924dec9994d1d996229a267ac1fb05b631e633684df0e8652d477348c585b607ec04e84870816212446293c52a920da492548c59f2649447928c790d3623141b48cf50031231604887e522b6231263ccf930caa05f479284df18f20da420982c7059a01dc00c86850e864dbc991874909f231bc419932f261531e67c9925112ce52f4928896b0e8a257c6ec895485b707ec04e840b18f20b6c5bf864f0ca249eca9d8b9b0306102417f8d1d101221c443a8769272d34762ae8d1d0dfa535a68ec55d01221f9c3b9871729790b6e63c81fb013a102ca1982db088a110c420807710ee204c40e88830afa4944202cef71da10b6e205809d286631e40fd84df05b63b544af802313661d0c9f242db88160274a1982db285e0b6c205809d2866121c2be85a90c9a375422c92610a5a17b420281ad2232201a63cc1fb013a102c74f88491a3a2dfc93d809101260b2c2098c790fce45644df4d1d8816027474f81fb090e347476a895f004625944d9874312ae1d248b989549a3b102c04e8e9f05b63474a17d25129793476326841506d652f216dc74303f707ec04e840b09be347416d9433296650bc6ea92510caa3c94048809308121dd43f3886110824fa2a17c4df285e15f492e9433241e3b54a9354b385b6102c04e81fb1a3a50cc26f94b31baa21249289526a9670b6c205809d03f63474a1984df05b252cc92895150ee221844259526a96707ec16d840b013a3474a1984df0c9a212420a836b2a4d50ce10e864d273d3756402864d1ba93a7e1b48e9ea41f50bc326939f05b219b4202841b05960b4403b81ad2a6e483c9d6440586d61014048908ca5cb19b4a8a864d082a0daca9b42db83f64b94040871705b21c8468e866d013a102c26f84fd05b654543268415273e200ca9c542f8caa10243bb52e58e421c5c68e81fb013a102c26f852d0a5213f427d925d05b20b6ca8a864d25ca4e7e1b49524a5cb0b6433695391006106c16582d100ee10e497281ab035a223436e8ed10d56483e0eb80ca85b71a7476a82db06d24e7a76ac69d06d606144a393ac9a3b07ec04e840b09be2dfc327865124f654ec2ae81830596347476a841306d202449f44ed58596060c5bf8b9b05fe483c76a86fd2979483e0c1920f27d14e7e7898f03003134760fd809d24f60b2c5bf840b0e2e1c8468e939f08260c141b48345137d4e7e327855d0ca2060c93d82cb0ee6289c5bf8b9b086e525c4df4d1d813a07ec93d82cb0e2e1dcc3dc87212a7619440c1864f0aba2dfc20584df273e104c18283690646257c4aa87e7069632c427e91ab0ff234729cfc1fb013a193c2ae8651030649ec16587170ee6289c3908b7f173610dca9989be8a631f3455a42a384e20cc20fdd541013a4e7c205954d1f261954792817d2866212404e840b090e55049cf81fb2a9a3e4c32a817d1e4a50cc221807709f210ec204841d0a6214b43f0874b09be4c4c00e81010cda1a14341801904e24b7419882a326b207dca17543386d2137c983937b083a104c16382cd00ee006427c91bb8d2a1a14a9041fb813a531c0be8183273e0da400e9541090e102c26f852d0a62146ca0e954d0cda1a6c3438019059a104c20e954b088646ec03b81fb09f20404a17d2dd25e2057ca178acd29662b7aa17d433285e31345288cc91499552e1b494c70306553434d8019059a104c20e817d28fe13e4aa58076aa9f20d455d554d86d255241638413083a110caa5c4372a8b4dec55d539f813a55049e28f9324a24e7aaa1c3510959550604e95410816550c3a39544aa93193c328857d02fa01daaa2c71706d21c8427d95450cda3e4c32a817d00ee) (ReplayFast.packedGroup 6 0x27e44da8a3914ea534c1e1874d16ee119423190b904563e6c3e28e01218a482c58090cb15a23fbe332866319653e6e58b826707862a9c1ac83b316ee118c23289b5147232c473a873f0dd6140c7cd924315c53e6e0828b25154e27e44da8a39099a2c048628b5b020e29641e88f9a899b1a0c315861884572c945538b2b14ea0f0c85c8b1706b22ddc23189b514722a3c7f78423095e2efc7888795045640742664c0f981e2c4c59087c3052253ea7cdc71d0c663e6c30e88032b5d358e12786f521fe1cb2607d59f05221c743a38c0f1ac556be38f87a324293e6e37a872d1f360944124855d220d4b1e07983a29f371bd4ac6872d2a2a50241288557258d303ead48f9b168652a42ce884f0f720d648378c0f0ef644cc41981912b2656b43e187cb14d62b1c1e1866312f61c6aad6ca6f1b9350345884c0f86b21bd4ac6872d0ee61dc46e4825104920acc0468557083a0ffc048807702d20d9c07680cb181e0e72ad5c6eb0e71358e54e8aa114ba3d3c3e18cb10ff6358aad4d43d2b3a5692ad3c3c314de1dfc53655a5953a29743058a9eab470b9c879559f85221d1cacf55a18c42149430d559fa92a36b479090731ac727245048a9d14ba1f0c65882671c6e25ec42886eb07661cfc2fe85991ac52e262578bbf0ef62e22aced43d1685566e1df8a7aab3326fc9638962ab2f0d64a0655959b4e257aac9c0f90be156460bd86509b930fdc42982b31b91554e0e1955292e7033c4b9558b88460d4c1fb50638dda44c2132c26520c556265c48380aaa706e409d53e18ace01da7a7c3c314b91c7638e809c8e2b376452d42919b820a443d191330e2a05f41b191e11cd6106238acdc1052244cc3d287a30e8e05f47a7871515793d3e93086550ece157ca598419196e11841b495528e2b23e4336927a85233d3c6e0871f0e3a1c543a3958906c64f843da80730afe49441488cf2a7c310d41b182f72b0e32dc23a847304ea54cc9f08b4100355626ac487b50afe534c89a864eab130d8c21e82f708261184ab194d2852317a44038291101d558ea1e88529e9f370438e87151e9e1d1cab15587886e55be17b8412aac71f84a69956f287a558c3da857f2acf55dc327556380ea10dc17e82f7082652cc1b481832acd3d3e6e0877b07da3d3c3368fc31656562c5474f4f9576193c2a39589287a2ad47a78ab288b71be437b845aa75b05f422f52e586a24e0a907d3ad16fd2d1eab18b469e2b006416b4dc1813a3c546e086f50e5a56349078081088a01dc2ab92512a2d483e17f80809b831d1ca6987471b823c54989943d1082221c89a95869b831d1c78a809d0e5a31b4a1e87e113a6483c123821510824c4c4248887088a0d3403b85c50b0e153c6e09048a41f1cb4636825305fe212289ac66d1f8541261b4841b0662060c00c4cb786d632da78acf150dea41247cb95150abe483c23092a903b2006489a520f9f2e54542af864d0aae4e7c90792e4a093027478a90490dea2dfcac8824724f5564604e958d012602443f387732b1f0b2c93d558d8abe13743b885af2a2952e610e82d3044e15743b9832d0fcd3c56a5c8b2b1e2a1bdc37c896b162e2c7c37493bb1dda151c9284f1587da562c547809d0e5a093c53a8b1f162e2c943dd86e9277626d451c8ca1124a3bb43ab90910e7606842b58f14ab172c7c58b8b250f761ba49dd89b51472328449290291dda1d5c0d0856b117e23fc8898b5eab132c5c58f86e9277655ec77654b9a97255dca1e87472b0f2dfcabc54b9aaee52e404e872d049e09245bf8251287a1944327817d00ee154c4aa895f0c16259aac2c51109b952e63a394b8ab0755ec3aa55818ca2193c0be855300ed55fe58e8b8f164555f63bf87592af7151c32754b9a87a52e4abc957716fd55e637c86f70dbe257c6588954a97352e4abbc66d296952e6ab7809d2972060c39689d32aa20da420d556fa87a3702a5cd575013a55dc1298369003a274c209841b034e555403b91e7083a094c10a89d30fc255bc00c83310952129cab694b8a3cf17c48f385e8aadf0274ab7557793a650f43f082f905fe091cab3cdc108260dac13983311682006c82d956700d12d065a08092aaeb02743965573886e38f4a9955718da612ac36a556f8b7e153c2c3556d8db214cc36b555193a65544129556b87a24b1a826c0172099428621490a0aad348a441b433b9c02240419d55679bb2259aab2c22b06aa098410955638ab2024aab0c5590035557e61a8419064e0b5aaaec363100e556e37b86f9137d5566615871aaaaf5534403555585fe117aaa9c96512be26ec4aa83c325fd554617f8416aa9b1bdc37c8042aa970f4c4f555478036060c32b5541958e34d456c50579016415aa9fc4b705f612eaa9dc467157954e65318ad90c162b6aa98cac327062be2a95d1e106c65402a92c26714c1548625c84b503ea0fa2651c2fb06612316651836305e62312a6cc271292d535e02380430c3152ee3388ea6a967498420b547fa6461c2a9cbc8851081204e419878f156d124e25c881f0965121ea5a8b248817124c4098ca129a9095e61b871a813b027400f84d309aa121c20582570c9d31e63208be88817212442086551e4a4e5c20391d284af027426984d505b6121c00f840b09be095c63c94c70d3a3ba48e98071034613c43a49531101221fc25c8c3310dd))))) (q (q (q (ReplayFast.packedGroup 6 0x28944198835034233343e58e01120225146e885d50cce01847554dd195b219e451289e50cf626843c78833106a33343e58e0112762b1caa095bf0b7637429afd4df26bd3aee2fa8b1516221e3c4d089e5144a1abc4198835129e33343e5884f2a3a2db475d8a84999b06843f887ef10a60b9c8638571199954761e78b1516221e3c41a841d1066253c31585f50cda279451286af287a1f2c9fb8b6d29da19440d881c30372155c034935f158e465c52783c512f604dc3fd85dd0e15465e1a181f5009e059c2598473271119ae335919718ce2c8a8cbd1972a3955a636a85292b894ace13892b2aa3b592c3358b23146a26c4370939304564cec3a58c6118b6140c2cc951d151a56dcab44669929219a2adbca3513ea1abc2fa84cd020a3314136961caa3b19b459187c32a3955a6b24867b0a0e55a2aa9c6452aa555a64d78b90aaa70f3c0fa804f02ce14f407985b50b8a1fd403b83332c6154761e78b43154a593c5fe466ba32e19aaa6fc4f92b894d7e31b8e3929c65714b2794dea32f1b848cb466b845619ac37095c310a252d442a8461204e592c37095692c91409e3dc958529523ad678995ff297919aeb2590f113da26a451686e10d5e4e4c115933b0e9656dc2f98b192b86314c75a87d7109e19ac54490fb2b963aee0e18cc5877e331275ac6e110a61e6cae6466ba1e227b44d48a2d0dc21ee43eb884f0cd659243cd95be8cd719b44f68a2d0d5e17d43158e392b0a2db40d881c31bca19ac75a83c514a53ad631583cf03ea013c6478167023a02fc75d82412a3a2a849af8eb5183a0974813551d975a1574a8e466b838626a451682792cb6294caa981370f36013406d866aacb718ac1e781f5009e323c0b3811d017e229c1da8ebb04822a8412e965985a6089ab2bcb1116062c54b2acac7295a360a9c9cab304564e4ab29c1a903560e72740c62b2ada1b4c29084cd1d02194271cc8031c725022b28c17d01f9593e12582412b022dfca5e564d8b8a1b4ab25cacb21e22b3ab24cadd21e22b82b23c26b16b5465eae195c497d318fc5f443618dc21ffc1af83612b76199465989312c7e2d6c50b9196ac8b363454752c59ede4b145ad564387962962b20c2550436085cb01563f89ca175c3ff836106be2d6aa99c3692a6558f61b484189f5b07647d6563b864e1052b1cc2c308251b1e36381f524dd58de00d90fcac6b498423984b89ef73dec3ff5633803a03f2b18c3cf04960a9ab17cd4f1c9158b61ba85e2ac572d0c549479b8f361c341758834ac534984aeb55e1a1465782b13c26d249933e62f285df01be33e2b12c43d04960d8c1cd56238afe193a851c79b214558864278fecac3f56044b3561d838a2db2b0dc0930ac5586687d8cb2a543008437d92a0ac2f0d941209308ac2b478c2f85613847e0b24182561184ba583e9268ab2ac1b0f6c0fa84bcac171bec2af89d6ac13155c10e56079b7a548ab02c9c30cb626f2b01d2e10aae1dda970c36325c201dab00d129108957fe0c2836b16fe307420d95fd8d320b4400b4f138dfa0da478955fb843a3a7cafcc55724c134660318b6312823462afbc7d70a121ce268ccb3b0b7a3462afacb4d09d157ce23984752099561637d855f2b094d26ac980f9269157c676e8a98abdf56d4af6c3a70ffd57ae3288cab29ea17c4a2d935eabd300644ab55e7802e416aaf2c58d0e714bbeaeb8e4525dd578e8948848abc343047a655df9c02577635f893b0b7942fe33290beabb749f425b55d9a3c20d8caebc415082605f4ae85541958e139c3319540863719d433b865b1c02411441b893b0635278e37d89e2abab15e438555d380ee07ccab655d1859601da2f9c7990be6496aae7c03f007a1cf2ae6c6e12b76314c496884f038a493439c803d0b32572eadf8b6c9cdf1f6473755c98aae161a9b9cac513c228844ce95bf0cc64dccae3c57710653ea62158fa89fcf197c7f355c58c6e17a2ae1c4df1aca0272669c6370bd213bc6694ce985e633a2ab4cd3d0752344a833cd030cb6376c8339568ab83140c0828618ab7f19ec59d8b632b7b19948a28836ab77139c3cc870aab7316541cc55b79a4a285c6f08ce508e2314c83f82eb0aea068487955b58b3217dc265850aab67161404e55b1838e567e0d181f6a9f711c42cc883b142633bc83f81c5062a43cc59d80df22d63fdc6a854d38be218fc03f528baaf62ea27cdc511008d370603a928a84573e6c115871d29f6324c44394d30dea1e846e0872d22fa4ecc12682432b5e441aa69cf9b0e8e534aa7dcf9b157953d607885f0a2fb567c0404f9b8e3a08aca7d87a10dea1cb47cd94f5048609348838557010221049a288910aae01dc0d3902f0ca21a0c8be8a90a9eb1c7411594fb0f421bd43968f9b29ea56c42258080ab631e8437a89d30eee56be2ab9344a9eb1e8442494f52b3f0bfc3d086f5049244a42ab9106aa1f151c3aa52c787724b1c78354fb9f361d1cad4523196862a8287fc6890ca13e6e1158dc1182e05f43d08f9aa03b29b46588b0e9f3750f4607ccb510a10a46a878fc28457303c5958291154e1c7455e822b1f361bd480e824f079e1cb46b187a3250a4ff42af945ea03b2ca454793a717113e6e55e8b2b164a2c5c58f93bb0f761ba4918824f079e1d542a38925083a517c1d1422b8522303c553835916522af45958b25162e) (ReplayFast.packedGroup 6 0x194412b94f12b8a146c669c08b0999095ea768459156e095c31586831c721944a7695850aae44a4af187a916961f8c0bd83a10482535a335c24b00ed095ea1e85470d6e2ad20ddc1bb04562c345928b2b162e1b843358b010e96095c6698a8f0f1e26d451c8d97186208e46a04da393ae49ea6a0c83506e23b02669cb01164a2c34595878f162e1b844da8a39079e32f4968822917fa365c55390c12172360c41a865f083a22ec1cd8921250a12fc274466b8d5e06ec592822b161a2cac3c78b170dc226d451c8d97186219ac0dd8b2b04562c3458b8b251862365c357878f0dc227e44da8a3906de251641a883305d606842ba829520b119ae5478239106a20cc21583710aea463482c4295906a20cc1758665227a58fc6594257957a06ee0dd822b04ae2bd43a5829515062c2c5838b030f862784510899d04f240a46de8851231e19dc71b8375810e421c74442958456095c5858b0716061f0c0dd8af511164e4c3a5885110a619dc2308295295610d461a8e631b450a5657a918f06de1f0c4f08a21133a2fa4562930b1a0620dc71b8e7516861e54914819d200a2cea12bc1bb04ae0a541ba866b21e21e3c51289a115ee2a149948ad910a221548c788331b7a43ec3e5865f19661c6c49481c10c0218142e7850c86eb08ac3a59393079e06ec12b82950cd643c43c78375144a27944d08af7128a21548c78833106a118432f841d2bc2457c54e8e63186919ae58a85bda65a319a1bad0f117d2595a14aca2d135227b45918b1115f64c9456e86e10be6376c3cd95f718a648d212bc1bb272608ac99d874b0cd617d414a85bd06ea3334878878f15ee2a14428918f106636f487d87cb0cbe095a1bac9450dc21f0c8788aff14ae2a3433a8677079649346308a3513ea09e44298315075a231c4588bc9009a142cada813909821ffc1ba870e8cd708ac3a593930376222c14a85bd0cd633341ed90f10f1e2a1475586950d3220d442a8069083a1184a3b466b8cd627d451a8b1515fe2a3437087c30cea19dc1a8924d04da231c5e48c61133f56d43ff466ba1e22bdc54286750cee360c32f866121f638dc38d45bd95f62a245888b230b7a2c443708b2313da26a451685f32b8643ec6de8851296a21546328f4d0f7256142308eb5154116f64f689a9145a19d433b85f321f6581a14ac3cf052a16f4335899f199b319c58a499f8c4a1e3c2f685e9106a03e427c84ef083a01dca04947c8cd716f463396568b7b28b44d489ed16462c4457d86e10b7a294c2f98ddb0f36314c6328d188b7b2c4437089ed135228b41b785f32b86419c4cf8aca852b0a542de866b128b2c5457b878f0cea19dc6c186b10cbe19843fb87ef106a0c34173871a8cd70dbc2fa82790dc21f0c87889b113ea28d457f8a570cea19dcae18f4918c2316c33590a7159d19ae3708e7504da400c463805d179250fc272850a8b7b28b44d489ed16462c4457d8a530dc219d433b85f30f36314c700893b196616f43309182852b013c5f482952cad0c6e8788afa852b1b84319866d052a570c6308cf11a810a565888afb18a62c443708b2313da26a4516812b0be6570c4cf964b0f360c6a0ddc22b0cd62c1c58187c310a219ac115874b26764e4c4a28ad716162c0c58387c313c228844ce86af0cda0a545418cd3149a06ec31b865100fe17ac04e877b1066333441a41bba05219e4510899d158a4dcc7d48cad218e198c3fa8b63127a06ea669cb0b0f862b5c429846107b6191402781f502ce05943368cd329be03d403b83450966194493081cf2711334e54190290cf219b49b990c70daa16d43fa42958cd608ac3a5933b2726251456b8b03160e1f0c14a885308c2374466994aa9ba32c0c5838ad7149a19ec56285c90f86214c2308a21133a52ac0878e751c6e10d461a9051137205a41ae80d101790a561e794f103ea19140278ac502ce05942e480cd020a178c82884df0a06214c29e955308c2171414a927d096525165818b070f86214431586830bea2c2c5818b070f862784510899d0d5e09e44a28a831ba229341e5902910a607141a88e37184e2db475d894f158a1dec328809d00fe17aa75dc7c310a607141e583511cea38dc6af8b6d047a253c4788795117d3746541862b0bea278451086af07b607d4027816702ca50b4066811f06a20dfc20e88531c6e25ec2308b6d096616241a18d16928b1a0c9af8b03160e1f0c4298461128a52ac1e78683086a593c61a8b7f2ca20e8a4a2c853038a11841e7862b0bea278451086af03ea013c0b294ab023e38dc21a8c3516da465c2c48d168cd74e4c115933b0e9619ac5888b150f1e25146e88ebb150a2c54588878f134228943578833106a43ec25788511c26215420e81a1153a1ee43e587c908c23c4c8458a4f204e175431b90590ace575c2f4836b09de54da845c3db03ea1914027816702ca12cc05f8343249632aa75dc22b0e964e4c335933b162a2c443c789451ba22b64419883510a221540d087cb0f92118475d8a4f204e334ca50502795b226844f28a25158e550469e81c102121c6c59d8fff0f353aee1e794f103ea19140278ac7211605926e8c6831ba22a14755cb15162212bc4288e1310aa2a743dc8cab08c23ad26e8c68316224d7c4288e1310aa1184a768459204d251658a8b110d5e09e475d8ad90cf619e43c789a113ca)) (q (ReplayFast.packedGroup 6 0x26a44f68a5316320f2ca7d8850a6d32adc49695cf18c2290c55490d587960374652916b1fee384c49595b4a00b0f2c1a98977192e22848c784ad1abe0bac7eb485f813a06ec1158cd3200a01cc03a85571d1257242df951510024c4c42f50058376095c226809d268a401474490d4a00b4354ae28849083a49745218a79200a0d449b4500586a64012669c09d089a06ec66993450aae57246be86550a4214cc4009380a72328b44d489ed1512294c57d8acb15420f2c06e83530ffe3dec1bf85cb0b9a08c411c8421113a27cc45d86590bc9334e0dd844d19a643564488840a0cf1944ad080c523a5334e04e95851d121a0c31594c50ca2567c36a852119a540162568aa89f3f33842e385a50ee139e65a18a769caf29dc1e58a40931f0b2c65b444d889a2c844c78d2d96362c4c3e18ea70cda3aea5eccbb913e604547ec498fa0ce06ec2268b13131e08ac3a5908b2636319c590498f84561d2c0dd906721160f6c0278633131e08ac319874b03762f64833444d84561d2c0dd9067089a34b4587943d1622338e35b8d310a8e338a718c2b3175534b68458af71622279451283db1a5a14cc31f852d0c662b1c9948ad90b9218040829393169607bc74780cd0bc613948c7936d10a248440e08f9e9a5b422c57b83db009e395c9948ad91c620274ae18b4b0ff207bc6964e318bd22b1c69e85c9020a17fc0b2850303ba38c272bd08b07b6013c5ec898f8f4e2d2c0f7816702ca03d40d28c1d131d2f661ed804f109210ec5ea844f0aae1954a2f8d4d02c51136115874b20ce0f6c02790d5089a1dec73c444d889a43543e186e104561d2c0dd906721160f6c027939117b218fc4968f7d18b63184a8c825d1cae1df457c8adb1fb257dc62ac50717292f66115874b0376419c86a844d2722027484583db009e17a49d090050efa315457c8adb0b6a19c45ec8fd8a72318cc424843b18c2384c281866d27214e863e181c92c55113686a822b0e9606ec83383db009e1134299852d18b6097472b877b27272124ae48bd49caf1f0c72b8bb8a6bf2d0c54a444d84561d2c0dd906721164d7c21d8bd5089a113c0068557013a161c29085bf2a2a200442f86551a9a18729afd0d504561d2c027935f0ef640124c7c5c70caa194422c898ea6bf21240dd5197830a024a86ac22b0e9606ec833908b04ae43548cb8633264a52d28cbc22b0e9606ec12b906721aa2c6454486e1232e2b2cae185e8a32f27b44d48a2d0dc23a9c1df94faa1ab0f6c86a843b17aa00342ab809d0b0e14cc420945f095639b286ad08b21aa465c3199235a64a21428cbd0d521162bec37083db009e21243d38b4b03de059c0b280f5034a041456595c30e723f642818add0a7a30742e350d5a1162bec54489ed135228b437087d70fb2435431f863315962b749aa8f2d1fb221243bd8b4b0e1a496c0c8823913e62d8c0898b3aa1ab1f643eb908b15f62a244f689a9145a1b841ed804f10921dec5a5819103de059c06680f515961c3411c8fdb24b619dc2739234a1170f6c027888703ea1914ab690d50d1248f2833cab320ce08ac3a5908b156e013c9af877b155e2ad48028633232d4d7e833935ea6e718fc2f450679566422c55b90670efa2ad28cbcd07155544863fe85e0a11706ec8908ab721162dbc8cb508ba1164d7e44888410375498e17f82fb054d422e55b908b156e44840dd809d1d1249748cbcab3231b1f0ca7251838aae4972890c1bb22422244422512183762adc424908b8ef62acc833c22b0c8a1d2c02790058f861fbc2da8c558dc21f0cae18c549d572d2c42442919f82539212bc1bb04561d2c12b844b079e44e41489323287a3aac424877b1c4e401475a8bfd073653fc2a3875528523a1a802c3cf200a2ff41cd83a306ce53fc1b280fd2756429a802c77b2646498a755d323089644e41e7804f1092389c75a90ed07360e8c1b394ff06ca03dc8008ce108b215fc26b87b30a7a0d14b18815504ee0cac25942918376095c225913904561d2c1e7829110921dec7559005204f08a481350058e1a2ee43fc86e5144a27945888af726522b64527918f10a248446df8f9f8f962f2a755c44b10921dec1e79027045209048028eab0dbe1b8464688032b2a3e7cac2502788960e6c1d183651d55401622588491d6b1dec9314eab889621243d38b4b0f5235ec076945f0abe40026bdc17d1cd64b82148c3cf0896013c4248b4b01e607bc0d781671d1e18cc96e42578376095c6bd889121ca0a426bdc1bb045635ec31b85ed2b8a03e475593232b8535ee0dd822b0e9635eca1e8eb50882539275dd57b0d6d3ad6a1e932310921dec713870d045253941b19309003a06148884d7b8456095c3a581bb1af63aac03995e30ef63ad475d822917722aca75dc0732bc6515c3368cab1d760d9c1b291bc9d7732ac03995e308a60e6c1d0829901da06948de86530dfa1d9c1134eb580e6578c038836325de4b8493d832705a61a1434491209af70f5475a8eab26463aec89495b3225217142208eb5009e191429e8ec10b0e1dec93194ff28be35ea760c54f0aa6145275dc8490ef6498ca1e839b06c65392755cb4b013a3aac4244eb58c8a0f5407981f11cd93aae8729129107e3a262e295c89ba321249d080f31695095e0dd822b0e96095c0dd889121ca50f45eb8bb09b2f118491242578d06) (q (ReplayFast.packedGroup 6 0x2c5c12b8b01135627045688b29013a212498985e90be2107431f80cd2c864d6a5ecc1bb002a08ac3a58b1719a626ac5868b25163e1df4370844b079e21247138eb507362ff4a7f85471dd927065928b1f0f762c343be89f9136a28e46978d2726f21fc45af84e505ca0ce4100890112062d6c4688f7f1faa08ea4d5c01504ae2c041158b0d162e1b8459289f9136a28e40dd874b04f227045478bd90ef62d2c0c889ab15a242c438682391a4e570c85385f100fe19448a186ab0362421c3f787f70f8a38ca4d5c6e11355349e3e3924d06121fc25ecccd304ae06ec04e8bd9002a27045478257165206ec5688d4714b203741e593131a4d34b63c88d2d196536fe4508cb29a8f2704669822b03761d2c79c83db009e02749a2884900e6572425585331a8d349e693935a9a5b45ac1c08f6f0e12178a671ca0b1a791af63e387e90d7a2cea4e0ccd3002a08ac5868b170dc206ec3a5844b079e21243bd90270e190c3e06b89f284af08ac00a8b0d162e1b845928b2913f226d451c81bb105e1d2c3578cd32116221c6348a5913822a3c57183cb2b8657145688ff501ba32b48c9916b04ae2c7c3be87bb171e2d7c18787f103420c2487089b884af1abc41782570ef62d2c0c8830e99a7005455e49ab96ce0d5c4d54ccb9d223e42607c8451082110489485850afe082ea2f85f0802b06ec1158015144227845838b0304162bd46079323160a11c45af8ea720fe463c33b8315115624bcaf74c0f802a08ac0dd8b03160e1f0c60787a910a219b493d94aa981f08ac0dd801515622c0c58387c310a219b4ad7864e84172c0c58387c313c22884357820b160a303c541885108e22d7c83f8599038a0c545b685f725f9303e558844d889644e212bc887013a3a24957420ba3122ac204fc923120d005600a8b211a5a00545898b210f86113452a8257151606ec04f820b16961ea455c800d19962b34607931b10a1303e3e186250bda01fc6074ccb83221dec3708a3113e2332c5518f410b9a2d9e3708b66999705f493d866d19963fec56f4ccb983a1954af991a097972dbc422420b813e06ec04e820b17962f662f89313268a155ca2f4bcb813e005458986e104ae2a2c0dd8acd26262a8c66988b496cf2ee44f9870a916b2b7c42fc5c91e81082e00a8ab8813f06ec00a918915710056115820b0ef600544f28b11013e4c8ca1e8b0f0e161fbc3f886b71a62214c2b78059218e0e64334c8f70729027e12b8015150a11345278b110376082c3bd866915ee176c42f8ac7013e214433693290ca21894869409f83760054105822b0e96095c2268a85149e2c44334877b15ee176c42f8ac7169606444f28a250f721f2c04f87f90dca22d456c86250bda01fc0d681a90ca2450c32a88450cda1a643b3889110aa01a42309158916b48446df8bca813f2a1457b85db1342279438695c30e1608e485385f1265201fc32891430d5606c4843809f0e35217e57b87a907962c444d089e5144a03748b59005153a49ec3368351248a321c2568d5f05d6400a334d18915650c3e1e580dd01b21fe43fd8cca81b31c3438582390cd10056115874b04ae1134105877b04f22d9ca1e830f1ffa435400a85d517b2217c671805f14a2496c63083cb03c60364260813d09d2013445a8926802b50f4370827917b2217c02e87ef002a19743588ea715914356a1e830f0dc2435491a92cf0a5a434e03f85ec9ffb08ac0dd8257089a1d2c1058b67287a0c3c3bd82790d5e3ff442fc85f00ba017c3f887ef18c2316c184858d062f16ec18b89409ffb1b8455b90d5110e18dc2f695c51d22542a7a8c07f259d2d9e115874b0376095c105877b04f22d2c0c88b671ea22f663e186e110be24b45dc925b1efa1fbc3c095cf18c208e42db80630982249c49784e917b2142a7a8cf5104561d2c13c81bb04ae1134105877b169606445b386e1145a26a44f6870d0462570c92d90d30be2429c03f81ad264a2b7432891430caa2d34afb86ab0ece45fc5508f4126da17447fe50d38ef6294c3868239079627b44d48a2d169606444178acb2722139c4f983ed117e438448884309ea308ac3a582790376095c105877b169606445b386af1ea2217e3e1892d1772496c7be87ef18c208e42b7885e9ea31abc370882f145a26a44f695c31772496cae28239159619a627389f300c619a47ea4b678dc22a248068a0513022d9c540870d0fe23d2462d82e501ca4df25b3d18914f1217e2c690d2802b50f442f90d526d200545618a4513a228444c68ac903920f2c5498cc90bb6227c7a8878111422d8a42fd43d151228145408a8714f62d9c67786b70fe23184a5a907f231e0e6486388f70549082e2268257037608ac04e885f264650f41058b1119c62c3a105d43d27260c3c91a820b0be201fc3288f598cda384a105c20b287a3d643be86b70fde151c2da858726893d6662d95cf287a24b45288af915920f2c00a80dd22d650f47be8e132ac6463c3588677062a0ba4801420b91223d641055235a87a43548539234a72750f4ae2830f109210741059381910e21028ccca5115924ffc54f420ba1aa50f44968f7d2b9e318462d8a430796082c8708aa9189a139470991992ac54356a1e938115950c3e5448ce3150d00564968f7d2b9e318462d90d514a21df46648bab1d4e41fc7ea80e509ca0c3c00a5381945a) (ReplayFast.packedGroup 6 0x5462a88012c86593c7448867100605ac3a594db19561944327818102ee071c2ab876d011e01dc1a29497053212ea3ccc7b90dc249343c78a230f32573c39c8a2d1966142444b54db802a1f7c3dc874b156232ac328864f030205dc2ab876d29b601dcb089496ac9f00540b5894510e5591eae19368ac87025c7444ebb8aba27da62ac16b002a21c443687b9065e0adc62a8ebb0fba4cfc23d963f803657da99fc2952ad1315600a816b10e225167b58e8886eb142462a42b7865e4014ad091af1a2d05ae0b58015056e220455d416b802a0adc4408ab3002a0adc440816b06ea203414a4375802a0adc440816b06ea0a52409c1cb03aa059214acab10dc224b440995cf15224e3c3c78c3124b612bc2ba8a0d052a2aa21bac0150c565684a0e852103e3194436a8d4d03e2022a15bc16b0e9609e44a2932326de0dd45918b1516162a9458e8acf0f76349c9838cef0eaa1d5c3f787f10b160e6415b809f813e0ce21bac94502d64cfc00a962b06ea1ee475dd36f106654a49858ebb21a958ae9b79323101a48e4ab488332a524c2caf0c7bb251525160b5933f002a57843dc87df10b6251459189b113ea28d458a8b0b154a2b3c57f8bc30dc249347a481b10e720d6473a826d2c3a2b842e485090a0e2cec5ca95cd81aa51063c9870d05ca1fc24a2d33f02d60054af087df10b61ee43a59569195657dc0d895cd2c3a5104a94930b21723df4370892d0f1e30c4ae78835095e496c69387ef128a06848435441a88220dab0ec651039e5682ae6d3c92b99581e0ce85e0abef005c00c91552be758144195441884e109441988592be6288458394410f2a22ec49084eb098e130439c55f38dc21e3c9c75155802e00648aa8956abdf0f3c12083a2999f0d9466755e1912605ac99f80152bc22c5458592630dc248ecadb53cf879e4f3aaf0c89302d64cfc3a5801506ea200c40686510c9e155cab483611d36572e3f183cf088e51f2ab4cb112caa2c0a1b0d30106c21b84583930b106e3acc20e83cf07390d86980938f06c22b5c68a8ac486c342e449692d11b061e3c11490e9095e4f441b08a7aa71f4d5466c530195362a8454c8cbd15250dd63a58015271e21d20b5c16b0f5e0274ae2816b06ea2c8c58a8b0b163a1eec75d437582d64cfc1ba91cf8fca02547444375912605ac3d7809d0e960054744847b10ea200c9bd841d0ca217c42f481c70c7e01fc1e784b3053e0e6a0b5c16b0ca218dc74481c72ad105ae2ea933f0e9609e400a88932b96473c5918b1516162a9437095c324c61944327855702d61ee43ef8bc3036205dc03b82dd01a505ae32785570ca232ac43a88031d1217c42f4945b0fc618fc18094e300fd034e5708aff16161b8439c85070a123d249268a3513ea26c41ac8e7504da2e545c883751c0217440b588eb123a02f427480d304764c02931c47908f62f0a8e7c0150e964cfc449938f239e2c445818a9d0f1e20d425786510c9e10745428557079e2fa46698e6323bb0d1425951cfabc21ee47448cab0ca2473c0c081770aae1d843b6808f00ee02740ff823f068a0c1420e84a5088e498c12e8dad249a1cec4ce8a2113c22c1c54d8af5150650b4a5286eb218a47744115263a4c614e42f455e190ea20044018e891956194479281c7030205dc2ab808f00ee516c1649497068a0c0c14c84b2ab9b354c419538f912611e423d849d0932006c00b8069006a00644ab804100461b849c792d0ab972034ad094fb1ce61f7c68b95bf839e1942a7dc479200a345a99fd4fb267e0054440936f2646193c2a395b39566550655a87550f762ada99fd54129f64dbc99195b3267e00b491c95b7106620d4a9493c9261643a4a828575084a06842118d2f16be0d847ae8a11254556de5528acf1a2a2b82ad9c0152b3f2034ad085130c2e5656319955381161942aa0d4fb0f5e0274a9bc0971c6554764068faa8bd7194431b93890bd55466a468eb3152153ee5a48014a9ef4fcc55c54df96fe023aa62c4771a8d512632886d9038e068ca245459897212d41e88e630ca1515e20e93a1097253dc25a543f8dd232629ffd3ff270650a654995251e354ffe91c8a6d0ff62dda8e8d1d10786298a9f2cac72a4a331a9d0d06b084644029c9d4590ca14e4653d865b15014da632885f103a24e229adc6f525524d263b9808d0e594ac621a92ed2561368e2ae8da2a637153c32752af9a262b3291dc80d1ce548e65648adb1a2a2a7a91aca6919330f0c13383591931336e66d8872a423173c2e89646a343006400d89569a4b2ad455d8ab10b2f378450b8ce50f0a34940168575083a0684175841319660acc49887570b2e1d6a8acc73d07561ffa86ad3e51639434e3438bb0a11755842b150278ba22262802c69703aa2034ad0500388fa3c4c0484ffd95763bb65488eb5a7d620d2744d23b1c6719449c485f085b71bec2af82da9bbf06146ef8cb69a8f11f423f806699a74d2403b4bd990060e724dfc6fb137d270634b8da4935711ec34e887286c317247ef930b295a196c9e48a1d06c11bce08e804284af1bcc52f422b90c648e432b41bb883a10ec1bf8353154d005600a8b2504562c3458b874b04f2095c58089ab163e27045688bd90376389c6698cc909be17c403f80fb2286195400f91e899a718fc2f484df26f106ee00a8bd9151e06ec115874b04f2)))) (q (q (ReplayFast.packedGroup 6 0x1184acb4eed802a0a540698e8d0e3a4734776927115761e8c3d288812ba5473638e809514461e948e74eed802a0a540698e8d0e3a473440192710ef61c7c89986512712068c0d3956d0742220477652718dea1dc451185570abe49be4f38650a39b005414a80d30dea1c74436887511024d6c3bd8eed1956201c32880c923992d5e3ca8b569d271f7474951cfa05e193a66dc7df00cd0a5666d82950f72034c16791cf24de4d443809301081620dc419802d0aee0bbc38c8897084e3df465088bb12422c3c91c86eb09d549be8e7829519b649c43f28095059e1ee4069871d002a2034ad090ad2af24d449379301aa52541486a864f0efe358a937d26f00864bde28891b6a39f0a5466d92710fca02548e780d2a4e346bc14a526f90661dec39682492779473e38e8e32a1fb192c9374cdb81a61d1c14a80150fbe1f743dc90fd136227d451a8b15154a2f0c53981b120be473c406885b10ce2b8466d83590786099c5bb91310e7e118c28488c6a39f0a543dc90fd162a034c3a38a7320be00543ee87df178606c45528a3513621c749808ae106b20f0c1338b7707661cfc2319242a1fb4bdc0698747052a00543ef87dd0dea1ee438e91cf101a216c43390fd1cf61cb4046929116b249c41249060a4e33c849a49270a39f4bdc0698747052a00543ef87dd0dea1ee438e930121fa39ec396808d16b2473a9a4d3c917124e428e7d1cf100d43f688080690036006494e801721fa246cb02905b126600dc01190c11066424482f879506b20f0c658933fa26222ea980c6f52b0a56844038d17039e0484021865704321d8439652f7802a034c38e86f5052a1f7c7198e7b0e5a02343bb855725ee094466952f7a062534c3285271a7da515c41b51cf843241868fe808e9e532a545c48a7c9dd70bcc5ac4e7ba2661d840bb86529b43224c7b58870946f09347a5429581a60a5451b874726a1358e2a389d6946f034c38e8533052a0b3c53983c3162a099c552835915fe28d44fa89b1159e28dc5bb8ae108ca118c2e483b3022a1ffc37586ed113226e483085fe8a6714cc71942cf8e8e034a14cc6ed16b50a5606982950e8e0b3c38c8da105324f4c6b193db2182102c4198d0d084a00b42bb95a707de225c6508b0f145227a45368adb2472418c45d4897912e2c426d0c0150b12034c3a382cf0e320a54acf93d327b643042128d63081620cc686802d0aee1194231871b112e328451489e924e1358e9e995292a0a435432d8d8a9a1b474438c88332b4e0d649ff95ad18ab32845874719ab4a2a7455087bb153d0d86402871907350b3e00a80d3052a1d1c51b8b490dea1c741b08c5510ea200c16793c90c9e194465585571a1a02549c489e70ef61c7c25793d127213436511877b0e3e44cc2578177034a4f4483542cf8dea20cc41b877b083a1dc43b98a230e5a155c2af82c5059e02544e989e700ee0244076839d01960f440934c5588f611e49ad801b0032005c3bd95f286c30a5406980150e3a0d8251bc2990a2633c473d4a238dea4d224f3d465298202422f5c3cf1ac50d86449887326b61dec97b4299802a36941b08892852b0054069871d052a224c9b48872852b0a6406980150e3a0d849b48875100238cc3a3871d036214cc9e990310ca2193c2f8863f02ee06042a38f0700fe25e414a80770afe154c3968249011d0a561b78f0705ba0a54128865f0cc21cb43bd88350bd6279c51289e514d62c4456c8b0f149e2d8c7d9835916f21efc96b49e7912e0d644eb8a2913d229b456d88bb20c632624ebc6e91dd5225e56e8b1910b350fc53745eb941244f2299d0310ca214cc29281772266279cae4945a86c3203473994fb2b410a66069871d2a6d0a56419877b0e5a09449de416b8aba275a069c01502d6034c14c8295162a2c2c3708361056e56da1b0c36116150a5600a816b01a617ac8d782b70f720a6414a88590fbe1e640f6956c90b34c8c9b7958324710a5614a8ab28f334404034801b00324a7400b89c312ae0d643b6c5c91e5117ae00a816b01a60a6443985eb0eda2acc4d58a368edb270414a89ab08f2006c8808019002e45549f489c312ae0d6441985d71e5117ae00a816b10da21cc4e080d30532025c04c848116924c8c9b7923926460a649bd841d2ada194432784972712151c5ec87551b5a34343ff84af26850a6632894532ada071c2f540d382d6005414c8b23136227d451a8b1516162a9457f86e101a62b3c1b087b91e92493439c83591cea09b415b8ae10b9214242838b951a7a19ccae68b3a856f203415b887086c31b844e095b681a70a645528b230e9609e400a83610f720d642ea8b1516161b8457f8a3513ea26c4ae18f49249a1ce4281876d15c214242838b9504da034c2328da1198a0f145468b3514ad034e5858a3513ea034c7008793123a13a492d476d8c4a50721b0c299162a2c2c370816b002a591c439429982d61d2c00a8c551002200c40682992c5655a41b087b910ce1f743ef933f260258fc0d887992a524c2c65586510c9e30c492681810eda08a412e8227011d1e6641b88331b1a1074212842710b21e6456b8ac515063484a2c80cd053e539a1b0c299002a05acab48c552c56203440188010e9621cc6558b490ca2193c0e893890aae57dc1b092a90ef61edc1808303106a0e849f593c92a310a66b21964f239e) (ReplayFast.packedGroup 6 0x2a9aabed47b157954de321888907a645dcb2688011006574c93e839b048a0bcc18082f916b21dcc3bb84b5097a52f4197855d03da005a97cd2f9154a2b3c57085c92a6e55e684f8b1caa6f4be406285bd29f72aec99ec80910fe3cec43687dd24c516f659185bd16554be606287492a6e4dbc99e80c529f65464a9b92f910124dbc43f886d0f7255e468193d2aaf34a2c5645537818a1d24a9b55699562555e404887f1e7621b423c847b0fba468600b91a0aa3354645865537a9f60314a9b8b0d1562202443f83d3192a378c79d886d0a5a11e423d87dd13c6005caf45537a9f6031437095191b3e202443f8f3b10da11e423d87b90fba416e00b8cb120b554665928ad1197a2c02a7dd4d32927524c55054db960a2bd46838ad6a9a7534c9878edc99c734ac67154d3909a43c49928edca8b308540224fc99f92298aa2bd44d1535514e2338a92a89f3eec5865417956a2ea455853ff8fba334a9f6c2f905fe12e29c5c80d1b4a49c44384497a3e626aa15bc3bb1515031615b8747018a125ca0b506195be2c6c589906115454d5e08783c1076541869c28acc8a6709341824497856e031400a94f7018a0adc38e801519562d24328864f0aae14cc3ef904d030205dc24b4533802a193c2ab8651169232ac9ab80c5164e0adc37a871d27161c7c899853302ee05ec566904d08f221cc43a888110062bf45cc865b20c14e461e8839ca0c3504c5934497937601dc1238f4a856f03145899061272203145848aa326ae125c58986e1002a21ec7c882b727fd41869ab8015122e4d5c00a80c5092e1f743ef904d16121d2c5908b270f1e32ac328864f030205dc2ab8761137601dc1a28e532c2527066559060892f03145898b090dc22a8c00a849726ae4fb443d8f9113824ffe5668d1515bd4fb65899391964e2c2459095e116350c3e06f830e892f005424b891726ad4e2ea2d89e720994d5e0628ab899a711e423d904c892f03145848b21164e1e3c3a580150ca2193c2ab8ab926ae2a2c6698acd1a06125c57e4cd3a4fa0f3c7448cd308f6071c8ee5357818a2c245908b270f1e12bc55153498dd22aca96dc5ab0ac5419e2f89593182e308e6118848a00b4d2455a4295982e212439682ff08a9034e0398562818b00540698295018a1d1c9f98ab71566297c9a78ab49b67008437b8db29ce736b43ff40c581a60054062853990f62ec2062c2950a7247cc00a86510c9e151c2d580c51d124012062c80d2b4235340628073236e14442b14d0d956e34bc55845398e960a5499180d3002a343466a864f1ce6151c29c8a9120ce2ad2802ca9126464014833d38f26b6345483345398c9e513c74485e90be2025429c8ab526ae21241cb839323b20a9c12e92db156d4d6e56b8add26021ada9abc5470ef64d269a48ab6a6032b643dd8adca0cf2b149808ac69a1b0a540698015289e2ec4328887b1b363434739c651101a56847398d4d20ce48e67138848a00b4c8c91c4e73901a4014739533f812e007c2ac81870cad4c063dd86b6a2630df453c429581a60a543a587a10dea1c74396917d13a61ddc2ab8f298102194473dc2ff146f069c03b429581a6005414a871d0f421bd451b93f30e5a093c0408455034e1942667c87917610a560698015122e005414a80d317621944327885b0ed2155c3b08807013a2124af1834f0192474cb0e8ccf1b37534c2f44c7bab4231ec0908d169a1b36b46674c7bab0a010cad0429581a6005414a891790f63ce21f7c5752ba90b3e54186e115090a5600a80d307de005406982951b5a2cbc167891718f5333e5548ab115661db45554c7b95362a74549876d15290b3e6d682ce922f2ac45598aa914f22aac44bc6e110bd0fbe3288cab1692193c2ab95e316961d943b3817702f646f400c8271199d0b3e40695a11b3639ca14ac6511d1232ac32781770aae2d2ca2d40d39cf60b3c9a88015059e31ec14a80d31cf6432c48b8f2911020adc38c91f30f72225c85c8f7d2a72193c328956d0a8e16ac0d181f5030e3c1c00f80af12f2158c2b383ef1a1a2c3c4f48a6d159248e482f86650ff64cfa686d0b9124a1dfcabe81a10eaa275c15d8cb30dde27945ad43efaa72225c7be90b91a1a20dc65083ef084e2c3c4f48a6d247222ec82f9130a4e346bc5ed4f298e3249c44068f28a3333b0c2b1491798f6034c14a82cf219639ec00a871926ae1c643dc8881056e225ca9c89172ada108c0fa8925233131ee00a80d3052a39ec1678c7b2602125e440887310da26ac328956d2712124424b8bd8a603005473d82cf0e324c044069270a693275c5595301802a034c14a8e7b059e31ec38c8f2924e3225c327854715662ad4374877f2a813ca631595a11c7242b4aab4c7b8e32432c38e927118f620047908b89122e3ca263dc86d10ea220423093eb18f62a1c4928a88a4e31c644068e7308c231ec5438a8515124d3c52d4c7b86a63f2c63d5199a3322a1a8f9c097012a1f928e6c09727153bb644091f29cf7005477687df0f720a5406986f5059e3a3438e91cd101a4c0473d91cf0e5a0bcc1239270a603006c8808069002e006494e905b1266246c1e1835904ce32645bb86ed08c6119439f92430765473600a8eed0fbe0a5406982cf1d1a1c748e686f5100e473c3d28f4b05e60864938cb5920c147368808069002e416c033888110e2)) (q (ReplayFast.packedGroup 6 0x202c316861b1bee21f451750ddab422e3486e95689ea722243238f52a1bb222406286432b1a20b458b83d307ba4372ad0cb8d2ad222240628643105a0f4c1ee961d2b1b2224321882d1b1246a2ab4d5691561560e327865108b24b74321804f1b761b442a25569aad22acaabed35521e23fd2ab6c80910fa2092ab4cb8d0c8655a443e957caad303144128ab71012560aaabc4590a76135c2d385149b3f0ef45214b8d971a367c43f9557162a2c2c99e86e1271656daaabcd9f2aae0ee41e983dd288a55a4ab695292a0a4c2c32d878f150235a4533556da88a3acca465569958a29ec4f78a60aaaf2e344048d9f10fe03144134d9f9b3e2aeaa7dc65b1b1a2a425c6cb8d29a62acca698abb29a6575218dcaff15ea2bdc18d8b00a9a70f4c1ee935c971b2e34b2b51e986a60ef48a94b8d971a47a42de546fabe621428f4d4931d87534ca8c4e7bac962b125f8c0fd073a0e7c7618e7a971b03145f840fd8182069407e481d87c220aa0e5c34f0ffa2e341ce40c5818a072c1a68f8f103a17b432885e9034a02745a5950a869b072c062834d10ee2ec27e2cab114be099c7e2519995061df45434e718c9207e21a6c0c50e8603140e5834d1ce2220c42288410606466422a81ab2ad946664228bd5173a193a738c0c50e9239c4062880b069a072c318864f0c2e135c2d3946f272e221479c91e89ce303143a4834d039603148cc94fb1ce2433c6b55199a3322c42a9bd07d153953ee54d8a83254b0ad45864e719ce22a3c53a8f9d163d39c6738907d29023e7452e5199869a2a845838a8926aa1b847a0434d818a1d2406281cb069a45348cc8d6b10165684318864f0c2e135c2d3856300e653728ccc8830c862114b269128a29b221463450f7a87a48c274acac915b63f6457c434d818a072c1a690e5219e220c6b5ca911a232abc55e8aab1f82119c74a41cb818a1d0c06281cb162a2a746b581cb018a344487b863d2b4a2aca87bd58d03962c5c54e80c5229a43dc542514d83962c545818b171a224664587943d2515344606287430396344458a8a9d018a35ae3a48b03150a58445354d11818a1d0c0e58d11018a20246b5887d0c86312c5594d118396344454281cb162e072c54e80c521ef1d2415a50579e9a214a688c0c503962c4482b8b0f21ee344455950f7962a1dfc5638d0315ed415e062874320ae072c06295371565415e06287431ad7595c0e5c0c50e86072a4a2ceff14f1225e53b9073151d072e0e580c5112e25144058627188e43d46b58a2f1b5a1d2482b887f0bde29e40668abb288a454c1dd8a5e9ad7031444b81cb0e9243dc9ae4945818a225c0e5863d0e9225145528b0b14e62a34a2586e106a60eec6b54945839603143a4889721ee4d74404863d128a2ac443f9557192a050c79d886d0f5e2f6c028809d254925160e580c50e92225c87b935d0c7a45343c794451d6a031443f89451e7545365508add15120d4c55b887f0286378c79d8a53077211845bc50f7ab8a14a48a68651038e3a22740c89921ed225e0e580c5112e2024a7d87492b4218c46d48a2f10fe2aec55894451d022adaa7dc1cb112e03143a4956916462c2c5398a8d29f63e7458e5569818a36b4b1f8ac515ae172470a9568ac7f03143a48dad2c7e1e3cb23878f0dc21d246898a7d1ad2298ab23ca7b2c8735a4530563f8dc258ae9c78aa0aad355a4582532b802e255a740c78f1d69225e062874903960314995935d11123a04b0e8aa516162b3c570889715195876a4990dd161a29d45479611877627ba995d4952786524c9958abca92b5254592532ba1e24caaafbc32b04ed57ce59187c3165557a658387c31619524604b9490abab2adcac18ab0ab9b32b452c55c99616512c5dc55ad87a655e2ac6c7430189072e062874303951a9e37c86a6aaf32024ad641cb8396031431e95792b1a552aad6cf3b10da47345ed55a587a6378aac6c8091da63b2c26f809d09f213bc3bd87b706060c046b7925b12ad55e60e580c50c7a4664aa5c7af296302742f4539da9562c3297cd43d0f762c7a8ccc0c52332027427c84ef0f6e0c0c1808d6f297a0d947698819242946660628ecb8c7a17a270bc6390bd1288e00c939c839703143a181ca903f0d9470b476f8dea1cb4ac682510492441c2ae876f1b4e02423b7c7e71445072e3b78b0b1646072c40f8b2b0f86031440586310c2e140c62f476f8396207ca49876f018a1d2440f8b0d069a513240fc0c50e92031440586312b4236a471c864f0a261444517880710fe207c63d86fd23323b2a63dc0bf13d51dbe062874903960d34062880b0c62185c281876f21e23b6a3b7cb190ed32c94241cdd914dd0d36062880b0c62185c28885131c72568482b8ed3100e193c63d8273017e1da43b7954b09060cc41a6927185f20bec1d041cb818a4be40e58acf15c249c4404864322ee2aea938c5c9154a55e406295371575072e97c81cb24e2524ca58959fa89a2c32938c0c5101246a443e927110d952c60e592f9018a55f4688c64311120f4c8bb964d1006574c93e807129620e6c17c84b5097a4f1c0fa81ed01fa4e2400f8d1083974be406281cb2ad20314a9b8ab0ab0743c455e46db8aae193a0e5d2f9018a190cac18809235221f48bb886d0f721f7c24081cb0db616d454886e1132e4e3aac1c0c525f254dcabe5493a926) (q (ReplayFast.packedGroup 6 0x4d12b27cafd20222c9a7dacb5b11ca24747da856f09d5592e06388b5959a22d4551564781be19742f0563f9e5a58c45b18f7f01be1782b18c79304722ee26a0c02b1a8122e63ea88b8a41742e4905536d909a4db2a60c181298100e635780389d9311247644caf901a32ba64dc8872272326c5ea52e98762045c08a92e89a5b1e4c69642838b3a0a0a68ccf471a3103567fb80d49f673df47d94c958dee3252b0ec01b27d136e61e98db89af735ec03b4e2ba3e238aaa60ce932981494e5f492528d8f1b2c363433b81460cea997c473265d557e1b1955eaae70da4ab9537f839e4dfa8b0c01b22c14b8e40692e296d31d9c5b44ec980e23b22888c3632221001e1b7800684d31bb41345155803645529f1c47327c54b1e9638f20918b01d4462537786d24dda969c6e925a5400e3ef90029ddb1a4c77655b9868a58c276aced516fd55963769564a8d70d4ca35533586ca4cd283dc3c920f52d764438b5cab5b1a1c66755798ad256e2aabc36f27314a361b2928ca06b026481a43998ad20e62956c86b255940961b19024a3f3071c8fc51db89a6476a9f8cb6319662cec1348b5a9fe70f6c5154fb58b92329435c86c10ce60792517c78109d51f463d08ff28a97031c55c42698f8e09a439d45178f8a2cea267c4cf0bfe19bc2a541f18fa209b48e5414b8166502a063c1f1145e03149f880c71cee145c40586311056193c9048ce108b21512063c1f1145e03149f8851710164fc4318861b1056193c67080c708b23ed40a59552818f202c37a87a1212a201c063821906d94fc64418bb09ca3433c14845179ca2145c0f88a2f219e3a0a9afc85f15553a0e548953b26d939de37a87a122fa1c9a728c51703e228bc8678abc9bef4c8c3ff4ded9bb22972609c6490c9e3384aab4c098afe1eca5c6c5a70a8528be51781f1110a145ca9c4a2f976207c2410d0f71649145e0f880c5101221dc413851721ca56b228bc1f1018a202443b88250c623cec2308517219e19246d68aab14f239dc521451783e203144048877104e3cecabc848d10890e1e7288abe83e303145c68387101620843168a2f182607c4a9c86f51c72201a0f8c38710162084316861b171a03146098a2f1bee54e437a8807018e0db410c872b0a2e07c2410c38710163a0c41083d307ba3024a9b935f0c2e140ca4a93b320fa1f0c6f68a5ca6bf18c41c34c099016031443f8c0890433a0c1c3880b171a03149af920927e2208430b8cf10c9e3ed471c8513129637faa9cca91157a119c9d853f1870e202c0628c08a6bf0e1c4058b8d018a18c430d86170a261444327935f0dea201c06394d704321c9c3bd8ffca6bf42b46ff85632a9a4fc2741c3871d5e2e3264ac7251d0613725f8d217049e0ac4156834304ed0e1e0628bf1192a0f4c1c3935ea7e315fc392535f818a32545f883d3216e526c0628bf1192a0f4c85b93f115b22b7457187c326bd4fc69f8961d27e254e4a548af6aa7354e49f8559987a642dc5689599157d228e2e888a2a42f092490b55d5abaa587654e8a9916fa2a82aeac5c92a724ca4a5b55a18e6a0edaaccd5d515254fc60628b8d17e232541e990b7162e2a9c5808ff515a22c9432d93d70dea4fc452c90991956200c41b8833083a1dec5ec839b0e4a03a4128824909f656629f8c359147227e44da93ef8cb61ffc69090c50dd61bb49ecc0d116b54dc612791f50e5613c494250b7901242da99ec49d055d459ea828d8c992b2fc45c680c51b5a32547a99167154a2c545678ae1151a295c2e483bd021e4cf44538b2aa2cf03147a98dad27de03147a9888922ce4dc49ec8a9d14ee29041de810f0c8620b41ee8a5d27d7099c41153d9a7b2225c3218f72a7b303147a98dad27b24fac2338e771eea293a9ecc6f51ea62224ad084df0e4a44cc0f986430dad4dc66d6937122ce56749ec53eba7d6294a0b7c3dd02dd29165228ad0a2cf03144449166a7df2afc54a8a7d148e108c44d53eb88ce39da522ca7b28a63fb45224c959b5a2fc464a8aa5162a2b3c57f8ae10b924fc499ed33d1c2a2c7264acc9527d62a6454a94a9154d4fae9f78c9527d62bdca548b16a7d732549f59539a9523dd457d54a98ce252a468053eb96022b448088a8e9dc7192477153d796024eec6814c9597e22e34062880910fe3cec4368827182a325423c847b07be4f5c3ee93eaa7af0f7c02887b91b5a1f949eb85a50a7e137ca9c83df07724f942e48c1f14a2385452755d598e62b0aad0cad1151e307c52c53efa1d2363453e53eb80363bfc94e8019002e4794b028cad1385421632393ea97e32a445f893ef2109533e32383d9105950ce5489085a10a2af29f7c0c510fa459e4049166a7d70f844164bf197e22aea688d4af011a1dda5f8ca9117e234429d5d09f15693f2e1ec909897e32a444048b8d018a2fc44ed8cf1275648247e553ab8a86151488f85af239a21d25f8cb8d10124fbc32488211f961a9c5f886f51956533c4034bf18d4e03149f5865117e220141b38dcd00e601c43da864f27561c929f5d1f31ed621d27e5d3eb1f96118443a86512b4250cc6fd8cdaab4303148f9817703021bd46559133011e201c10c87269f9736b49f58fcb07f156361f09098a7df202479d886d065e3dac24050dd99564fba5c6c0c5171a4374ac68c131575563686e8b152ad32c2c37095b6945f) (ReplayFast.packedGroup 6 0x304ab34cb49128e2f0c995c47f2cc5400e99596632342251e801836b030a251ab31c183273e5942995c47d26ea11fc00d932aaca3025434e954729bd593e324881d8e922072aa3c55f2a8d400e3ef82d120061becb21c55f0ef1575637087391e92141c27455afa32a1432accca7915562aa45589531156555d642a885108c21ee478955318b921b846a84eef95a22c045958eef1a0552b6321874310594ffe06386870cda4ffca0954a9897a0c8425b53ff9dba4ffaa3dd64915ad490e08b9242a7ff3fd49cbcb0d25371b8466c4e7b9cf62b4244bc76f1112031c34386432696225a3b7c76f15213bfe33688f898ab190c4ed48b5a8f62ac23b7c0c70d0e22d21a6c76f069a2ca455193c11db90d3662a876f15be2a8c77f93f316264a6c59086df164e2b3457e93970cda0d3491fc65b247e42029f7c5c927dd4e5e4f88a31135a1bb437585c90c024e3608a8b5b21894abe43893ff10d94a6e5668d1515453bfe589835916121b849574ec3849e485c18f4eb78f4245f4aba8e7698ab1dbc55c431f85620ab418f82768edf152c063938d25361fe43fd96731dfe0f4c75b8af7158e2b64a568b151d8646448408d211a0620dc58184df019a1dec20e8bd90ede31545884ec390121a6c34e887f216e01a423c886f0fbe1d0c9914eb7a71a152c77f929b2ce6031c336939728de152c9c6929b1dfe4e5c37486e10dbe3b0c54a8a991d6e2a6a761d397018e3b64b398ed70dd21b7c76194a921d22b6c419877b0ee6023484a54a9ab32031c76c83d31d6e2c0457c87432baa39a47e5927d10060e6c128956a9d6f031c76c8ed707a61d0c90b94a9163e4dc475b86811cd21aac93e81d9039a12ca9cbc6e90dc21fe4ad280c70d361a741e990b7101221fcb37866d0e864e5aa8cd5312cda58da9cbc6491a56293277fd29b018e2a1453e8a810dd22a1c62c8a8f201a340262cc8090d361a7443f8eff18b241aa94dc0c70cda4a6c57b8ac7150a453458a93972827528458b539790121a6c34e887f00d211e4588886f0fbe340c3bf8b0ea537504c94d93972cd62a529cbd14d2536031c336946f2536031c336939725364534a8c8d152b331d0cacc5519863631cca8c53979dba2b8a94dd14d018e202434d869d10fe4a6cb38939715414a6e43f880925363454b37957d95ba53e657090e919414a6e43f95a510120f4cb2e847910de0c8c25d84b50c924a6aa09ca7d14f6503e2e48e72a71b2accb28854b1ad629e4063866d155620243fc96631f9634ac521509386ca0242627c3d7189d32465ca8b5e916b19b476e8abc8a97152c0b78b13154622d43438b291eea2c8263ec6b719de152245ac16f15462c4c566854b116a1b7c37086e916122c6c63e8c912c9e1e847cb95af2a2932465848afd06de4fcc593865b282522d60b788b498fb2ae40b7c54b0cda3244343816f18fa53e454e4c7d8d0e31f4849938d162d424e849938d9112190c9afc2b526970f743a4882ca1271b84444909316194a960fa86472479424e32187431ca131f6336868710bf23e455e44a382f606ba0b7c85f0a963244343866d29f2152c648816f11062104422830326be50148678bd5181216142c186850c861b749c684a3105a1d2436386550a2a007c63e4e519ca22092522c3e3105905be1a9854b19221a1c1b7935f148a05bc6898ae082df0dbc343935f148a22249a5816f212624643a192a4a1271d24849416f91123d4c0b7909388460d4c1b782b521254d2e1a9957d0ffd459e028922c948b2b4455f8e7b27ea1d147a98a449ca302b44164c918a96324472891672ce62aca8b3ce51153a459c58a4e518cda503c7289673269653e6a7c8aa6a6974d2ca07836f20fa590c33696612cd257545805669a02251bea378b2aac87590c55f54fb8f421f4404687729ca3503c37494fb157a394455a540f8dd2202434d869d2cd221fcb38940f2ce750148679322ace32a7cb369100acdf2b6cb36929ca81f202443f86e9281e11e443787df163a43546c6540f802e006c00c940eacd31a7434d94fb10ee202437486e10dbe019c55a8ab10f421f7c954886ea9f72aa455d94fb155d598e3708ab09923324442fcac715b2217c54e4c918a9619b4b318c912cd22b8c6338adcacd33244b34966b95422a645be8aa6acd3217c648836f27ea590eb30836f1489324634e869b2c8659a454a91012cd632429cbcaa527923282648c87f148259bc9cb8c9103f159be9e48cacacd31a6c34e96432cd659a2b36c47918b159a643f869d0d3619b4b348c911e0a4e5cb36929ca72f4e5c867940510fe202423c886f064612e45ea857f0caa343c8e9566d9ff64792b34cd1515c243a46c6564390fe2024549965d08f221bc19187df2cd250149cb8c91158a1decb2181f92cd70f7c3248de2ac8712ec1ee9642acd32b2456592b9159d599e3249358a6974d2c57056659a562962b2ec01700365972b31ca9126bf4d7c55456618c92013c3a48f170d56075c0e68dbaacbb00644e1565195222aa4b25cd1515552d762c185c68a97031c58996510a96592c5908aa30dc22c243748b5d164e59747ba8b28acbf516c0bb9132acbb2a8c44091ad08460d4c566889b14a9596e1a2824d1fe507ae32281eb0dad595627d8076aca3031c5668aa316260d34b2586df0dc21ba45848b1b0a96593c3d0872509f6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3344de8ce716022be453391ef107552e658a8b2b265a3a9c58e53d7886a0d8cb4795d70fc6118423a847325fa4aac6179636a5fb157432a4d8195ee2a0497e8af892d73c34a5d96648b7b05ac2de896b101221fc60a8d811b172b1c5658d8b159136060b585bd280a360499ecaf716222c3c9278b149b0320441a6816b12d616f443f8497101211dc438869b1b022a041a895189b0305aca0285bd12d620246c0865b267a493c99881faa67b2a1c9989099995a29426c0c5c9151a4bf458e496b8b7a05ac408834d137a25ac0e48bb595922b44a92883a937b2bdc5888b171a0e2c3a4b5c16b280a16f44b58a8125ca2be24b5c96327ae2caa4b1d43d1a0116f60b5940510220d342de880910fe11dc4a396791bf641ac1ec965d1786006c00b9605195a4cc44b145bd976a05ac408834d2d1e4984a0285bd150a2c5ca828cad149e4db41ef84612bae200c84c45bd82d620441a6968f24c21bd42de8d812bae3a7c1b589bd160225ac40b8f978ef6340a4dec811069a05acb4792611b02575c1b58e9f0dea3e5c4de855f102e448c8994d819b0211848468a8f14ea0d441dd8b76a11b11849b64f9782d620441a6936d08c24234afd8f97273d42360b586f50b7a4db42308d8110220d34b4792612bae0dac681877b102e4cf4049809113a6423299ec6f5212936062de86f50e8a360491f8b009b0320441a68d8106d60da42de86f5267a537c4de866d0abe205c7e8c6571f2f05f48994d818b7a20441a6816b1f2e5a3c93095d708e609dc7e88a8f1b022c027e8c5bd0dea4cf4a844f978dea0b4c1218fd11f2e52e2a84c16b10220d34a6f866d2d1e4984aeb847508e63a34b1b54df98ce2bea99ec745247d4cc61ef90989fa31e8cb044f97a26649847e84d8187ba1d1432d8cad14b22fb4027933c8b7b05aca0285bc902f157c6cc8ed90ee105ae0b58aaa87270f64b28929c845736041d7416b95522adc1c98811069a08ac0b58817155e2aeca848ca115693b465bf961e9c8b0d7444e4817888221dc422416b872605ac7228abd02d6205c1158811069a11045578393003a0d8c6368e272a02085c91284611f2d205e1c9816b102e39169b7831b1cf6340c55d4817872605ac408834d04560d8c22088171a9e39147684f978ce23e5a722c39302d6205c37f8811069a08ac220836307ae4cc41ce824b2abe5604b3080fc902f20441a6822b08820e4c1b18e45030a32dc403955f22220bcc421881707353916408834d045611041c9816b06c63914768ced102fa540412a830118d93e5ea1e88569da30d8caaf841900ea01c4674952a9c8b20441a6844106c64cc412596992abe31b42c2857f0306193cb4f8ed09af706146ef96a50cad0e4e408834d0726251c5a48c5187b2594403343d9928e00649ba9662872705ac408834d04560d8c1ec88010df61bf421f831b111e52f473d8185189e314455d8d7b0cb639141c98ddf186a3b5c7338488872706141b191e10726155c0658ef50cad39166a292c29af733a412a82ff196d10fe1b184411af6263c72280912a350f660b58811069a08ac1b183d905a63e5c113843f04ea0cac1968e3e887f20441a68363266210f421f8b6b1db249ea73dce7b158d3e5e408834d045605ac1ec8f9705a60904122964125c21dec2bf8bad1db2194c0c189751d3e1074aa74f9785a600741b18441244a4cd420c817d16965404a0d964087b320441a6822b06c6537cb538f9707360e841ec80fd083230d41688fe909113e5e8f0843d0aae5a84a5e81852d46195c7cb9514ad4f20441a683632d4e0954674830105fe506c20956a790220d341b1824b2d4252f40c296a324f63e5c35595151cce5a962ab91e0ad472e7c3db56a18abe59cc3db858519563c94b4fcefb0d5559ce2af8d7ca9bf0d8c22090e529be0e6c40b8806aa37023c24454df86c6537c12a830128363912a6fc24b1af731b43d38d7a9cab1a74a6f416bace620441a6816b2a365a7c3a186f90dee20441a6822b2ab63954b5083d92d3601d49288b7f0b52158ab50c6f710220d34961921b01d22dfc27d8ef30e5e160c9014e55830a20241b183d71caa2dfc34d869d10c6005c20d831d064a0aa2b4fd51b0df220441a6822b2ce605acaad8251101220441a68363030a2dfcaaf869d072e032c7e58126aa3720441a6822b2a3659cab4ec07300e21ed20b5c80902d5596637a836304925962b4dc36316fe061477a955f0726032ab4cd1e100ee05f4aaf5695a4a225aab39d673157a5a545575697a69e28f2b4ac6711f855a4e3a18826ace708ac408834d2d1e5764230967326da2c02b48c3d92d155a3e37a87a30aae35f2b46c74507ae47d2b45c36323c2486c1ce825101e601da5f6c74317d95a263d192e0ad0f1e8463656858e5a0274393422b955608ac5595599928e37ecb318068845720441a6959904565a0c404816b156e1eec55a56839f822af2b3ac6f5247d08ae554959910220d3455796751576196c6808abd101250540b5c6f52d02351c34d87dd02d615744368bad04561de2b40c9471bf6598c0335675955e59d46808abcacff445c16b55ab8a0e56aab3ec8ad1966012c119828a9d271dec3bf8af90dea251c749932b2c6d59ee0be841aacf31a7423f8870acef085413b567590ee4962b39cabd1f823402b38c65d2cd7078c35d4c138e92) (ReplayFast.packedGroup 6 0x1c9aaffc0990dea0b44aff832d2c124ee4635c36b18d55826b048e9ea7734ee47af55ff85a21bd471f836b2bfd58261b4935926ed57fe16886f51e261de47af84d3012157363a194b9268209d4033868516fe50849fb80669fa315747e85421aab65824a1095cd09e213ec39195ff012557363958f5f13a65732a10c7250e4e13c44e9942108255826b04872b0e4a5a74aaa560989e213eca10809326b21c9caffd5330f694d664e9967b2aa947663a1816b0c86013c84283e123b2025491e86cd16fe04a49ac51d9a52a09dc1218e3d23b20ac2afec4090ca957361b48412aa030d8c61a841302fa06146749500aaa7200c40082d11c7d553e0be89beaa570c04a9555478d0a1a2403340ad815a2a3aa9bcb7f059a0b0cac08090aa372a6c54e8aa7154243c45525519868258d2a3bc3dd28ed4a961ef92a4aa2f07cc0d755098dea0b2c8998776a9a7220c5e554b991064962a3dd35d0e4a15fc03b464787be07d43238160a8d351ec56c489b86a2226aa0eca4f14a643c45264fd199562dfc37a8fd12a2d4f363d2927a916b22d4559535d8e560c043925341830643fa7cbcf9703062dfc9cf808e9f2f025404b95468443220c42288411d22111492e8583173a1b64369951f0c8e07da0b5c16b101607ec34b80c722ae18c4a0e861b0a06144c28882211a2e11f491d8b7f0f7250bc7fc8ded9562317c559440588ee21c2110c097170e11fcb3191f283f705ac11081fb080a3e5c6f68e7b06364dbca698c01268137b60fd816b0c6208842028885229a4d2c9d9907d290237b4a9b4f9783f605ac11080c70cda3e5a202c16b0442031c33681fb1016433c3188f9729a630049ae8ed3080a3b3c4f594690a064ebc76d4f979d5e0f4c1ee93cc9c772c943c78b0c880b20141b384052979300e5428a8f151a38ec54144058abe59cca7f807300e21eda110c16b04421a6434a84052972300c0fd8f971cf60c6c9b793419a062c54539826726813e5e318880b1d5e3fe499887431f2e20941b58185002e129484c422182d618c4a5c840503f6202c72486170c360f7c08f93310a2614448568d170fc252f423982cd06d2104c4058829100e12a41109048aa0b26944f48a2916c9537e4ce89e114422d92a17c04700861882202c16b03f652e4601950529be1a64318880b1dfe10147cb942f1d9e1bec2af9585266252bc1b184df1cf60c6c3bd8d0326655416318880b0c2e144477f8b7f29ad537e34c86952bfe11cc00b54b9976a07eaa4dc04f1fe60abc4b782152426104aa02cc311619300e0b58c0303f54f5e5468351151a281c52b51ef84ee0aba8ccc17d2131456e2788f5e9ff31be47fc5099ac761062846c61b0c2e0474288954d1ff23bda7e9d6a50ee93e5e77b81231d093bfe1b48fd29d43096418f4e718b9633fc2f24d818a8615042c085c683f707eca3680c68c6b0f8431a41fb82d618c40fd816b101636048ad8e49aaa6186a6efc54109aa28ea6c0c1fb102e05ac1f087490c6930768cc8a88820706b40814817957a10fe5598a5f1bb22ad20fdc16b101607ec1b18ed31296201c767843f297a57fc0c28d7b183a1a6400b897505a232dc8f0843d0aae5a8c3ba41fb955207ec40b882f1bbe360437d86fd297a4c9c77f8b7e84b70bfc12d4ddf902e20bc447816b101639c26c0c81703f620bc0b5880b1b023fe44058e4929793606417831b1f2e59ca4dfc30308bd205e0b58abb102e20144df81851b02307420c95fd1bbd26fe37e89be902f202c4038817284139c63188db98e9220925e5cbcb1081360692e855724a135de1b4836b1dee205e2af82db22462d2a0fdc1fb111e05ac405881710163d6a40bc631002507eeb4787a124bd05ae408834d02d607ec40b880910fe11dc4388c592cf22b7434d90e915c23284b37481783f6205c56b8ae315b205ac408834d176a592240bc1fb02d650148748811069a50145708add102e328456d4817a80a2b846c086f506d20dac4e38d77102d3606b478ae3211a58a2673cea119d126f657b8b03161e37d458a45bd9aa22a3a0fdc16b10220d340fd8ea5086a0f4c2de887f08ee42dc9f184b5053e4a422dec1fb02d60f4c408834d06c610d41ce80cd0b7a45344de8c139cf6541469049bd8b7a05ac0fd914d1cf60c6c1e98811069a0d8c21a839d019a339c4de4b7d961a57a468049bd82d607ec8a685bd1cf620441a68363086a3a94595932d2be647bc4de8ce90826118442b41fb8b7a05ac408834d16fa304c404887f08ee21c424b886f0d361f941918c591b7217240fd8d809b732b1c0e48a7b158a2b2c567917314c107ee43f880908ee21c43368e7107be07ec1ef8db923de196c9279098a3df3fec52b4e7190fe11dc6f184b5097610e47384c5990fe3a42609c5bd16fa304c9b7831b1cf6340ca4d4c1382d620441a68bb5910a3a425bec16b10220d348678b7d101221fc23b88711692251cb34967918b20f6400d96372cba345c32d8017195a01048f283df2ccd2df62de816b219e0c6c73d949b0cb62df45479327137a57325bec65b0b922df45428b0306a246425becb7d160e54c454449bdacc2304a2dec16b0b7a0f4c4de880910fe5a4a4dec16b0b7a0f4c408834d06c610d41ce8ea504a239f49eb89bd176a2b1a4dec16b280a20441a685bd1cfa3a9412883d306c610d41ce93d72972)) (q (ReplayFast.packedGroup 6 0x2d1e8ea80fa92ab59b400c869b194d0326404887f173e255440380c9168e0dac7c780c31a872f4460dc5f10e3a1ebc04e4b47acda005c4e3c69b183525565a38809100e2e7c43f8d432cda006c03489c71bd225524e3c14323ca006c8eb89c7021e0d3c6c3c3c11b0d350e6a18de987ba18f46f14d7b87ba21fc404847928ee0d0c43884bb03563c126a1cb9f183e02442778eca983f579c00d80691777008c9a78966973f21fc34e847b1e752e6e78d8aa0972f0254047836b12dd26fe2a98654931f157c792496facfe106a44bcad71fda293240ccae3151e3fb452c48178f7a1ada409c6e30ea91ec600d8019285d1dbe5588ab50e2f1df455b46d18132025cab0864e8d8f0d44541462d9f7a2c02203cb7f0c9e4f14023804119c214fa201c80724f62e6c3d48848824b2b1456b8b0d261e4222063c12502d61a1c06391a9101221f48ab8643080e351a110c07524f504960b5810310161a0c316812511121ec4724412582d6040c34180c704420494842416f86d24124209841b05f64eb2092c6830c5a202c8468e48820705ac408810302de1dbc44b888907a64534a5693ff2a35040e0b581031112190c9a5812506c63a9421a83d327c64a44a5684bd073a33a40fa80fd083104960b5810311123a44321812508ea11cc20191610c8f1a14203c5c30da5100e239847508c22224321934b295a0ee46c486851bd2579c97f8068824b05ac08188890c864d2c5da8403080e1ebc09286850d12458432388030da21c5c04e8819265e49842c386dd1d821b1a38bc8890c864d2c7a991668da3171436592612a32466403b4647880605ac092868902062224321934b176a1a148b084070f5e2094414809d07be0144323836906d6509407f94bd0da21c5c0f992068c8f1a143238ef9100d191e363853d0b8a4984b1a8607863a104a092c10302d622243218bb50806101c3d787e116fe593493081251002200c3288413030605f44b780772ae62e5ca5e935922c10496081816b0c862224b26926126962ed45bf8403080e1ebc41288292ba60f7c0928e5f0da6170c8b095371a85101e081816b176a100c73d93b9131e19b4342916105a231ac20381291006106c74d8647260651a47fd8493a83a295a203c10302d62224321934b176a100c9dc898f0d0a458416889bf0ef631ac3368813180639ec41483df00a2205c5cf880506d252f42af86550ef2101c19184930c0e140c36384df26664c9ca0e8c1f28d1181e6018bbb264e5074a34810f0b92181a5ddcb0b266629cca2585dd17752e7eb148ecf0b8a16148b449bf98d657ec5ac94bc931f05ac081864311122ed42018b7f2c9a498474f8cab2979205e73d8817264e51a4656941c902f572458a48139112190c9a58f53104a014440196290b8a4fdc916440382d6040c444864326961d0c7a9882500a2200c20188130d0a1a2491685c50d96498425c8413063a0bc478a48138c8622243a18825100620049a5964d24c21944209817d13a601dcac3909488075a3cb1441038206100c4df881702d6534c5cf88131af647843db8071131e54aa6bdc5572a3e49444ba8489175a0c9ca5e86fb0ef1204e5cf836310261bf437d94bd030a35ec342868922c225d41938fd321312e7e37a968f10261e9497082d10ece547c24449bf8806040c4df9501088242124dfc403020605ac3218743297226fc5cf8801252a4a7c2e284fb0a8a01448ec8abca53f0d8c8f0956f0f694a5639387250492094427d9698a3b32e7c40087432d2201cc27d947b2acd31563748756973f0d8c0b58fcb18aa557400e8185222e5a6a4dfd68f2bb1204e954941b09121a2493d4403820605ac2018abd0c860d8c5fa88012d1a22d2368c5c50aa6161a201c6430e920f5c41688831575040e0b58103102626fc36891d911062114420925d08062e7a4dfc9bf1027040c230816b29722aec55e95630dea204c197832725521de43bd91330abe05f47298fd1a13232dc1b4809090274d0424446d18c86013c1f0881309120264368410382063f444dfc16b137e42169ea8abc9fa33f4404a8099020605ac94a91d90da3190c3a4804f210a0f8491686d124794a560b588831796246440b4fd182d63f444df81030c864a543f0934122c21a142e18b7f26b252f41b4929f082a56c436a529fa53e1b52a10c83316554d662e1850f2ac250e294ac16b1fa226fc08193b922c21a142ae8b7f252a52f474f939f2a9e087294ac16b0d0a32aa881c8b515793f46081816b1fa2440c8eccabb116a4c9a881c16b0e92013c84283e1252a560ca3a82769fa3551c11049bf8c86220c422844524ba1714881410382d6190c3a194b923b2040c0288a45137e026491686c916fe4d624dfc10302d652e43a189bf04ea4d04033868516fe50824dfcfd102d5040e8ec8743137e0254093955b06d6061406581032131556eaad95cd8dee1be4048555b812a0264aad809104e2090c9bb555b89e24d74ac0866d10bd26fe0b594b90e863f449a080670d0a2dfcafe955b2b9a090cb4e89bf0e5638f427d953300ed57f637b86f901255736708955a937f5a744df555b968213c40494fd1a772019c3428fd0a7731a247cb51d982d652e43a191d92682573404c95ff26b2007c1b581852132445c20d845f00e6158cafe5359aab64ee41b482cd0826106c9ac817d137e) (ReplayFast.packedGroup 6 0x2124420841d05f60bfc17a88631f4a0cc4158825d11ae28f295bc0af003e1a6c33685f128be158c2b3857f1dd24c8c2ea8dad252b4dbc9b3802d0ffe13149fd84e9123a248494a93bd26f6361c33088bb084a10a453b5295a62227d458592b715193ba66f48e1b10912d1e4a2869d168e137c9678ee923a6389c4249181a6464d9a5a3c69b17c2171c4a280c90bd217c48f3863f28be06b471380d30a8e158c26b884900424dbc9918ee106da201c42e88692b660d0c5a34f91912621ba770c74b24052f8603984f923cd251634e869b0d2e19b44a282112c6e005c00c929d2342008c4b3877d1a5e08a477084df17c22fa42f891e5019a0f140878f091a5604e44fd806704fa2ff41e795e697c3137c34e869b0032005c10889670dc624cc8358a131a822f0c6a385f123ce01cc7c849458d3a1a6c23e894506c62f848f08f8f08260b0cb4c4be18d2e2fa41b18be126de4a5423e869d0cda01cc27c81f90be2033499193fb1a4a2d1421a864d0826161c159831d0b6a12cc1dc83cf25c22c6456d8b0514a22c7453692d10fee043c8c052e1a53e165c3ab8b070f762c0a94fcb23162a2c2c3dd8d4e9a4b4c8c692494597c211f44a2929f10ba4bbc93092e1030a2dd2977c07309f2479c2f88185019a2dd495cc41d224f449c95c529f928a4a7cb1792e18d361a749308f8f012213bc9918be126de11f433685f123ce03340d4817d1f221954a59834f0a8e0acc18e84b327f60ee43ad8b0f15f22c1458e925b150e42ac1c082eb1a814ae65438a89124a2a32893c3bf224d4a7e27c80732c5e479a4a2c0c917c24dbc23e889310de200c94f92b9128a446295cc18502fa01dc161841305f60cc412e91e709be371294fc07309f244640c291e697c34a545f08c6d1092107492e844509f2479c2f89227019a49dc8938a78a52b11f42ea877b0f5e389c94a836f06c633549128c25181e0b0c166818510ba01dc04888070ace12fc36f8ab5156223ce5598edf0e1a13a449388f3156e4a5e3dd8b5f0fe20b947ae52958d3a1a6c94a8d9b0ac649749288f8f0121366e27c857f1b36195294ac01f09de479a920c4790fbe21ca91cd1332915424e995904c93cf1bd44f391330e4605ec8498b98a41f2c445428a9d290e2c0a8ecc2511e95475e91d8da508f6224a68fc10f078a438c68f51d58dea4d728e6c4af0ef61dc465586510aae516a8d4c7a92a6946663398e00a32f38048624dd58ef63ef2017c85d10c2218c34e8947241e3bfc108802f100e4bbc6ea87a70eea490432a51699d6a2c428b3c0c90a722ae288fc893271542565878de1160536466c88bbea11b1be41238726a093305c03b884905fe1c9a7fdc41d26f53f4e07b83a2928b3e444a24fbd9566496c5584f918d3605f40d68655213208442b14f8f86d20064166937508253c561ea91f49d6b2a1495c8b149cbf2a142118b149cab343c8e992391dd137a643d8f909b8b4c8c3858b03160e2d7c582428f868a12cc14783049b73193c04c80951bfe38ca6dac86d08f2224a6d1d4171b2b2c8c58e86b71615364e5848b2714e22a8cb088a8a9b132adc5588cc91569361ea388a989af715fc4244d4f8efa1fba6a3c369005d350e21b83410965307e2159058975346845d48bc2983707a46e24a17a4c2104a4e3c63d1d96542c2f6481da23e3602108c69b0d3a006a064c21110ee032455d9009103a03244048a171dfe5a044e38d46942f2ac431e8ab50bd2137c50b4a3391464a5a4e3c69b0fba15746d186570df6465a4b2c9c7128e259483586fb0d361f746d149ef802e006c02049c7812e59424b2c9471caa25948358185138d20764f7881d018a2024320882b07c20844064887718f229e455d9009156e2acc558917314bd27be40e880913de189c72449ef98360842240d1cd09020194519481d842221dc0648809183e190463c8abb152229e440e8a5f077627bc8048ab098b30b1419f8330983f084434b8c1b90ee0324404900915662adc5488a4315562aec558878f1836297c5e88eb498370d640878d8697eb1eec5594bd18c7a2fd2108c80912aa20241088bd101925a0460f8c1b10d9307e3ee8d4698371a6c6a34bd1901203245e88f8f14f22aec37f8d95156e521c5584bd1819208444048bd110e221bc6fd869d19b52f4610888091da63e3c064863d104a031434e886b090217a42f689132749034e2f8945f01f6136c0694211901208443208bd1002300442f44bd18c8220947ad954a84232024108875f0c7a1bfcaa58824973f478c20b475f981e211400896148423202406482111b4e1d7c4aac63d1b712516a6385f08ebf0f8c6c9421190121d7a064c87f1012032434d9157018a2f42064c21101922e7c43f8809002e59b43afcd4f0dff1d0c5e8421190fe20246a1875f019225141088b9f028621fc40486ff08f235ec438886f00a21a5c1918ef90c7a36046da8c1a8dff006437f494590fe31647c846ff90fe202400d86ff182a307a3afc0c9173e21fc4048f390dea1bf437d966d1366255c049875f10de11dc4a8863d1bc656941dc934b2bce27bc4a2475f8df61bf404982110ebe2552108c6390d0e46a46c4821092ab011c020863d29623602064cb9f10fe202406489550032350e34d91af10d92556404887f173e03244aa880706d23e3c1b2801d028611e443783231a86))) (q (q (ReplayFast.packedGroup 6 0x31b485385f10c9e060c93b877b18120bdc18080cd0a8e0b74209925708fa09e4ab08ab315622ad422d870d03fe08ec47588f1119222cc026886b15ba33b4529486b8f76349c15e875888b731b432794f50afe586a129c0d304a613f422d4863813213f4afe8b4126ba091c1638369263121666588a728e232c9caf08b1288b719445bf817d23cd0a8e17884b284b735d4546425381a619440be864f16fe03248f384df278a55246ff9479058e0da404c82531bf24dbc400825b292e09746e2425ba6de0da499193210452096c388841308ee2ac2129cb7f0ca205f48f3932309be2f8429c925d10921dec80f40d38546094c42c80d309fa032458d8b210be2116ca2f8b270a8e1dfc4eb8b1281a7094c42c82a3019213f434d85f128be034c00f8563168e4f7a069c0c90d3653dc06948598192094c70382a309fa1a7423e8859166a564c1b181f929ea2ae421a8b9f0825216606482531c0e2c8458d82a309fa40c42f8863f00fe21641b59099083a218c4928b2690c70324a7b4859a06218fc27e85f100fe19540648e0708fa21ac16689bb09ae53dc5d48b7484a70a8c27e869d0d361a5c33690310be218fc129959329ea116c431945f0a8e338497788590a7e51ec37c95cd13dd21663a38f0710b22b6c54f8b0f14a2470c53648599e0e303c4798b1115ba216455048f391e61dfc49289d715b22a74a5b87f90ffa2de41f8875a981f2b8458a8a73287e2a92431c2a304a61a74818863f09fa564c0fc94f50d360d8c4318477086a39f47c78413173e08440348bbb9776579a5cfd5cd063a201c42e84b890c70a8c12983630d2e116c818863f09fa53d4ac985f10d3a1a6c336806708fa5734431864d082a106c1cb8ba30e59218e55a8abb156e249420e8f8f012202a42818b8f15b23c24527445b89fa53d434e869b27e6116c8334253854613f42f880cd206218fc34b807f0caa151c4318b9f04a62a1c58e8a9f14a20d4c2118baf879642aa129d12704a62fd43748bae97eb2c8c544842315412ebe6d687bb13ae1d743bf8ae1151a295c55283bf07e22de2129ce5f1539034e27e85f1206218fc03f865523ce2f8406980712d3a158c631872d00421d1c1294b9f854613f42f890310c7e01fc32a8b9f0d2e218c97780c9019a11f45ba8ba906d64ae484c4ba989fa21ac18e82cd058617c4818863f23ce478c04881a9096632543a383e896eb03244498b74973f1a7434d8211002e2f842b14b7589fa17c4818863f00fe11f4435832910de2dd40d6911890c70a8c27e85f1206218fc03f86550d364b2c42e8863168e158c00f8db2968f1eac774486385464fcc55b8ab505464b2c43184fd10d60acc2f890310c7e01fc32a885d27e6151c5a3836b100e1b7c5fa875c968f0a8c818863f09fa17c403f86550a8e4b2c431886b05664fcc8f188490ef62fd43ac48f3ad2e293a435cc6b173d0a8e47982a289b7578c71387b31b9a136a2cbc1e1210d0a8e43582a301922c6c5848b210efa17c458985971ac6517a2cbc0c916362c243718e07146211f41b18b470b2e2c9a5a3c0c919aa2ae2435c86b11e7137c06482a319e921ae06482a310d64f7c0648de9157121ae06482a31636032459080c916262c24703847d0f761df44358b9f05663152435c6e318d6494415985470eb50a8e34e869b0baa0a8c3dc8861168e21ac1089637002e00648d0802312ce353c5d4939b0b6e053e0a78baf073121ae15188650d3a1a6c479886b09de13e47c986551a1e02441b2880704362e648f08f8e90d723cc34b80c90cda0a8c4308b4727f61a74ac98b3503f20c8c43587b90be2303ca2f854719c24bbc6d18ee1079e12ea607c36325623492479c2a3065221845a3886b0f721a5c33685d5181e31ac4794c0f85464c8c4308b470f721a7434d86970cda175460784df09de13e404888f31f1e4984a974c0f854621845a387b90d2e19b42ea8c0f11e74c8c47993670aea380c39c84c109d224744988d3b1b2b164c1cc4d3ba6de1d54a418d94981f0a8c194886b173f17a42f8863f00fe2e7a5a3cc0f108221146cd894586061eca479d36f10662a9454683531f490a8e34e869b0d2e19b42ea894505460844b1b801700324a7488091a10046259c48d80370efa1b8c38584df169a4b84274891d125217c4a2f85470eb61d544eb82bb0f7e228c28685fe85472d1c151836729ea03c499184df09f24b3c0bd807709b64dbc3858b05160e2ac458193cf0f76347226dd5e322524812151c94511e64dbc34b8b470d3a0a8c26f84ef2a164b3c04891d306ca0e84991822904821c349d18b03246a2b5a151c8f326de1ebc0648697168e2fa44a2869d0be2564ca2f81f90a8e3384802847925de3b841e783430546217425d42a388f2136c1a1809105460d9469d44db8192136c2a9880700ee0e3c1c8838b067e50d42598f9091e72d1c4a2869d181e21744798e55259d23ce5a389451bd21a5c2f8945f0a8e0dbc33685d515622ad49ad871711e54bbe26b8ef291e72acc371870b13ae2d3457d88f325c315d42b786b8a56f24a4451850d0076181294acb1d0dc62c2a7d2d3230ffe2c745918aff15c24a7c2e885b92529380e9078b14968f25145a39227256e137c27c950b259e17b40bd852d0a5e01dc8c08697019237a493b83e725e24e8c93f8ab11f4a380c3854fa58ef6) (ReplayFast.packedGroup 6 0x61c14a802f09de034c064863f043e2034a6b801907b31f7c431421f805e13e485880770c7e13f40c3829509de137c06983d9018a207402086fd00322f84a454187819200bc27e829509f213bc26f80d31762194429c8187030605dc04780c500ee2d2c37e884928b636b420e82fb05fe216c403821f168e0f9c1548f23173f29e4a898df3156208dc52f4b478ca242bc92980cd2aae0dfa0c3c2950a72194401784f909fa137c0698187034e2e7a0c3c0772352061a14ac0d3005e137c27e84ef168e2ea434e869b052a1f7c048946517c31dec701925b15062a6c2578b0a975f11e45584ba98d3a1a6c1ecc94707b2400c034924717852d1e069802f0d3a1a6c48b8cdb168d2e7e5588ab310922dd63bd925a968f13bc27e84df00ce02446ea946496832c2c62f8b1493df36b459189b1146a2bfc5858aa515c2295c5468d1f1e920f2c6df48d7937652347598a77152a290472b88d693772b8452b8a8d0796235a4d1c80d19a123ce54d8b0b08465292431cdb510e900be01780d3169232ac32786510aae3384431959329ea429c03b88b311e638cc04786fd06ca091416480c50a2a3d2c990822729c614fc12e8297242a57ac3dc8965ac1e2ac2479c0d30306230e97595d8916702544a3818690c700bc138471195ea2a6c5268ad70b4f347c86242958d3a1a6c5e1910120d64554257402f852a1a5c069802f17d2564ca7a85f128be157c2ab8ce125de01dc8ec869d0d36034c0648ee109b600d400c89ef2b72019a26dc091058a1bf41b294d8867f36b454489c5150228fc53b8a8d14fa43145bc825388ca347a0fbc07300e227dc3db855f293900be14a802f0d3a1a6c06485e90c7e07dc7038bc3220241ac8f293a106a62eba0fbc2950be2517c06985570abe00bc34e869b01921f7c0fb880110ba21a4129833f01de48e403b433f8be217a431f91e723c602440d494650ef60c4c1f484b71ff90c4e3a3927484a707dc434885d1002034c3ef8697052a17c4a2f92ef19c2155c2af80cd0bd218fc017869d0d3619b40648ee10626094c07783431e0a01dc25c8303291507de06987df052a17c4a2f855f019a17a431f80c9005e1a7434d86970cda07dc37a8807069e030c8f391e3012207fc9369465043e08643bd872b0e8e169c0c88307258e4efc26d93fb08f20cc4199833f151227145408a3f14ee2a3453e90c5114634aa19fd0ab07022fd417587f7067e1c4401e88c313a91c4638884af1b0e2a548439165036e2de2388caff154a2b84843846516f10cfe52b84af14810a3e58a8a85095e2a720fbc0d30fbe1a5c14a85f128be4bbc67085570abe03342f4863f019200bc34e869b0cda3b8418980ef01863c1403b8807058a1b7c3b285a71c060cfc6d681f708f20cc412e828f0e7a10743888813877e0f1451f4711a15628fc68d8a7c862717a431f85f100fe479c18980908b4f2a2c5518b2723d2295226dcdad165e29e4548915315750c4e03896a328c90a5634e869b0d2e19b406980c9128e0f647038211002e4a74b1b89331236034c4a3806907b20c4c4b28be9052a0f148f2431381a6251c03483bf052b17a42f8863f019a47946958f0922ca174426589fb0a1207845c8402f8d2e034c06485e90be218fc017945f0aae0a54ac98b4b2bc50a5648b83130dea0a540d680808627033448b866d04a72ae455981f7a7f636b459793bf15622a4437095cf14f245ac5558a431e1214247f68d2b0a0e409c96b402f805e2f2a069c0d30d0e18dc32890cb199e193c3d782531bfe027404b85c30b4e1b4c36a85431102068c0fb81510bd9094eae280d3862613f406982530e2213e426d84df26464dbc3278547286d153e1b3839c89b7542c328864f2886136a189c71104a6034c1899593018a153c3e7c80128f6193a2a7c6510a9e38ca189c0c906264dbc1298711166a034c327865129ea38cc9b490a70be2151c67080970a9e47cc439880311261f3c9bd841d102635647704813879e572c1cd824105251f3e58e8b2313ae2c5238bd28b160d0c4e388836f04a6034c06486510a7238cc32794f51b7206c42a3854f1002200c833932315622ad438b88130e1a1d6c11482b3062609e49909257052644a2189c75b0626080c16f8ab30476573c4eb87cf11d628b470048139562204c55a471184a6218c38884fd09be4602431c71109fa137c06985391b111c4606982708a9f47cc0e88874880f0f6c74e429380e6154c047818684e34dcc62b425381a609c412984fd16fe0d8c32786510be2060c1498075087a116c431908a8527060c3f1854f0afe0a4c1a5c24924010a4eac08ed10122257c01184070dd21eec3a3905a84e303241388b1b16122c8406991670e2109c612980d304e222cc3d784f923c213bc1b180c90c9e4f14aa4886b0ac616ac16382451bf2104c182921b100211dc149834a9167094c13884df01a614e46ea8c6c88b711f4b1c427188b61ebc06480d304a62cd41b1864f0ca253d4670818304e201d421e886b2ac2586c96d8563058e09146fc85a724360c144008ee105270a4ca4b486baa6e268a138c6510306193c67085470be2429ca7a936f166a0d8c06487e30a9e3b04770886b26ea00647c78271048254dc21a822711262004438486bab023b444af89d70045116e06480d304a62cd41b1932306de0fb432885390882)) (q (ReplayFast.packedGroup 6 0x14bc2d381b513da2bec58c952916462c4437485c91bb634845e78d3d08ae1aea0dac2c513d22be458790d51a4234f484486bb025a14240da92be858b34f484493fb04a730842e48253249e2c5437482c51629169e1ec802f0d2e4fcc99185932c560f6433683070a5e4fcc69e93fb211217247ef8c212646169c57c8b0f160a2f3c79683750cba355c69045a787b2164c9f99323067f336454e8507067d164e43d8e908a5f00bc4c68a1115862b249a98acb158e1eec86485090a0e0e249f98acf0efe376c65089250eaa53a432f82e7116d0e263dd8ac50efa34bc66487f116be5754172827b0711136eabe8ada894706dc6624457836a04b405043d98d2e0f6455543eb8b9a172c7fb889d1256142c2db86b905d2196445d43d9956a0f6455b43e59a56045c08a8b3b1196247c07085e325c213aa1ecd349043e19b49fd90890b92180461082c515650dd62838117022a4fc44dc8793045e1c32162cbcf05890cfe54e8bcf19210b162838c9085771b8c66c42979252180430288a30a1a0aec3df85930eb105960b28ab284a72bdc1ba8b92843f00bc554416586ea2d7a089cd2f04621df48f88cef142633241f685c91fbe422469e830f03fa41e44f98cb3022623244988fdb057a1efc0b241fd8b9233242728cef15ee2e845e78c7d1a9e2d3c2dd41f98dc63d020fbd0891555071e6648ab0830f2be457a8a811f3a299a0b2c7591b2a3b7a090cac31a422b52069c4b902a612d2064c477235658a2017c02f0d0e194431b80c9018217b2064c0d3005e1a1c32785572196333c3288cab169218dc06495c5228e137c090808f038e3b4c36b885b11023754a2d41218242230c9c440c981a600bc34386512196333c5a48cab024218dc0c384df27ce023c0e386d50a5600bc3438ccf01a62d2499586370ca2071c36b888108ae1b542da80c921964f2c0e791cf0c9e451c066807f1b5a05941f28e0317521ee43b0961306661fd45fa94a2830f57140174121812a1f7c45980910dfa07da017c0d3030e087c01791fd272900be01784fd09f2048410f80d3030e07e40fe80c90fbe14bc400886283fb07f43db41f9803a27040fc421f805e13f40c3812109f213bc0698253052e1ee410f808f17621bf41b282c9048a089c990825d29c6259210fc02f0242061c12984fd01a613bc27c821f1d1a137cb0e4297805e04840c3825301a613bc27c821f1d1a13f426f80c92c3a4cac0478bb123ae031437e836500e20b241228b6b07360e8411393210bce0a5c40e425381a613bc27c821f1d1a13f404a89470fbe0244a3283650f6e0c045cc8650843f032429c95e322522fa45a591bd01f20d941d0839d04820faa0c3c121005e13e406986970d361a740c3836701e2005c3ef92271dea032c326817b00ee3c640fec303060235ba0fcc0f1122e578c894922703fa128c5a541878d3a1a6c090802f09f213bc27e84df01a6061c9f480d3005e13bc27c8121030e1a7434d84fd01921f7c04894650dfa3b4c1b287b705fa0c0c18081f710ba21a490a8be909b60e840fc84b91ad9061eaf190e5237a21747694121867e061c06980c9043e094c406951d0c4a186c09083d9002d094e129833f030e034c9ca833f23fa061a129c0c9005e137c27e821f067e034c0c38ed5279613e43ef8863100236b41628e0313de14bc3bd925b1442094a297d4c10ca10b1601784fd01a61f7c27c821f01920cfc43188010132171c0c38ed5018a007431f90b1245a01dc02782c5291609cc17e83310b4e2eba10fc33f030e007401784fd09be034c06486510a72270476a92271d1203042f6852f043d169e26f8e030dc2570c2d3804f2459169e92d870f173e512c11b878f15110cfe01784df09fa034c34d81870d3a005c4a385a701921a5c38893cb1c0627bc33693fb0fbe00746d689a308f20cfc129cb07133a278457a8a83149a2c2c56b889704a6431219fc4df09fa268c701925b0dc2570c19f83bf15121e3c546433f89be13f492d86e10e1e0bb411495cf125a27bc9fd83070baa0cfc11b8b9f068628f412e88d713761cec39e85791e2241643c7859b1a32294a51ec4f909de316419882ab28c228f25cfca730f1e29ba4f7caa1154a37bc54d49a3956e3ef4558878f15751c4691381868b4f034c34d81870d3a005c4a3801d005e032448b9227157236b427e84df165e3ef43bd8849013a107410f8a790a5e0a56823837e843f0f9c55c8b2f1f7a1dec424841d24260c7c5cf418781a60a5474680c9005e13f414a84f909de137c0698187043e4cac0478bb100e24f2c38880fb0b4e23ce31285ec8e23034c01784ef043e023c0c3932b052a032431f89a311e5169e27c8bb105ba03140d884fd09be380c5d487b90e22097401e89ef0b4e303c51ec52f0bd9169e01e8dad1e0e4d34a2293bf04ce298c5008a3d0b4e29ba607c23f17c11c466d6924d13762c1c4ce8a2113c21c425f0c2ab055a0d141f34bb1a8021942479c0c509fa13e426f863f2162207403b804f1b26380c5d487b911e6033485748f39b5a2ec44798a8297633c846d686e12a1a1c3c1bf93a90846512a5d4c6fd1f4e1dec92d8a8315364734585421f843e061c064802f09fa0a5427c84ef09be034ca9386fd003249b43ef886303ee1dcc5b5880300ee07e43bd82fd0602089c7de941f00ca2d1e1f484b2843f) (q (ReplayFast.packedGroup 6 0x22cc7fc92f7012122ce23e923b0f7206cc4a38b7f101a025440ed3230a5f1ce428191b6836b06cc0da82c582b62aaa129c41d06fd05960d981b51565056e01785f502b605941a6894707b1059601781b302b6094c2978165018a207416287df0dea218c45988b7247e2bea45bc8030dea0c1c426923f0b923f7c6108a1d153242e41ac864d0ffe1bac37688c3116e0f0c1df83c514ce2a0478a8a4a91873f7c3e2858f0a1246543fa873f022a099c74048b786b24ba42328d3e9167172438085f5060e2c8c51a89b113ea2bfc0cb87110cde2cec2d395b68e630f0c1df83c514e62a3478a8a568c0b414439b83b28b4f19bc37586ed1132045482887310d350b1601781b302b6094c06281650bea14bc40e8701060e22cc3dc82c510d230842e485f5116e2be4a6a8a9f2182065c3c090b90c0a169a45bd24f1c2a0d6454c42c5963a2c8c51a89b113ea2bfc162866f2b561a6a459c81d0bea218c400885d112f172491f8a99213e2be242ecb1d0dd256da40ecaf7162a59d499e469da3ea29aa297cac3159e2a4c56389d1142226341838acb218a14bc337919882cb05942e48253005e056c1838c212cae3f7c32586970cb61a745838a9b1442482c42e81970cde380234ec5f50dc232f4b15469795324a6c57a464b8bea55a4b2b4165805e2b140178ac704a62a4c0ad8acf158602540d98acb02ca1e3c61887df106a12bc1148863083a29ec401939287cb4e2432843ab81321944327817d1bfe51ea129c02f02b6251c23e83ab07ca1c042e48307267a133c12990d5163a2c64419883708ae1e543cb91450ce61816337950484a74cf461085c907da094c5168b232a06385441b8d21106645141b9878b2451094e2e486e9179e1eec5c795ab04a5133e57f8afb1d262be45d084cf18aa385420e82b3069e104a129c5c91fbe30847be869b04a61802267caff15f63a4c41a43e5860e26f40fe83e5163a2c6465e8b0487cb0f945918df5160d0f9661087bb16be493c1008b0a83fb07f457d43ab82b6251c017837595860594567433f87561cf20cbc673234505965648ac714222634565877f0f7632849ed89d70fe21fbcad5865f0cc20b9c2c588b682b706cc1ba85c902ca03140ad93f309022acc9d58a9082b717d40b2815b156e2a8448b864a82b700bc2fa83750b9205941a681b31fbe30840628307012a026419f874d0fbe245c5598a91155e283455886e11e5a0d645e7860506de055c230940d14be065c33988ab12720f941d883b902b649da1f2c6730dc217242fe81150e7a133c5c841978b923f7c61083e50cba065a302c359141a30842e48a79165e58fc59d92d701350cfe302833f19aa2ad219fd3230b923f7c61083070d2e20745e787bb171e2d7c7be95ab04021a6c19f86008d2f336454c4605a646503a0b2c1b306ea172418389470d3a06d45598aaf141a27344c48ab9156e2ad408986e90f761c045e78b8f2b56059411dc69b1a7906d623e887b087621c4401886a82274c8c2e48c211fbe044c5e781fd047628a45828a870d2e41e430081b50bfd08ee2e48fdf18421eec5af95ab1efa080434d86010d8e50b41d692e884033df4697877d19de08043f8827b05ca0ce45b0890320f2234411d41fda6462bd40fe8af8822717247ef8c21264628945878b03150a181408948699542192e58c8b110dd200bc9c74481812a02643ef86f50f4239a4a4592a124dd056e027848082af00bc43a864f1006338422c855f0aae145489482110a76192c0ab815b0739133e27284ce903b3afc54e469d86c61104435469b8ce622ac59d8927145e34d435882e91efd1a5e2e48a2915f22c645828a870ce658fc59d4605944a2c3c5818cef161e2bdc5818a850ce619bc509907916c90dd6017830715862b1c554891727e62b241c48aca8423338495e41f7ab2247120d9c69d0d3606cc00c8211002e58dc34b929d005e19b40fb8bc32c0a01a4017965d0032005c499891b006e008c0cbc5c90bbe2d349708d211a7a4224695904b0d76045c2848197014206d41348f4483ef06cc34d869d00d258dc34d869d0032084400b8023005e1a6c34e965d0d2e4a7400c8211002e24cc48d80370b9219b469e908900ce4fcc80091a120d6591c0dac1150a12141c08b8b910b921b8479683750f8e49320d9c1b5128e1a5c01781f7122e1f7c183866d0c0a2b5454a90e915c22b741ac89d51322360c56b8ddb0dea20cc85c86b90d761dec843877308ca06cc15983fe8c0b18140da894703ee245c336881d10bb0c1c38884578cb617246ed8d21211234f47ef86b90d76163422b4711946a2c544d8871115490f9684485070b922f3c69e837507c9207630281b5128e0c1c3368af71332287454c871186b219362e487ff0dda42249218d3c8c0b06d44a38697005e07dc48b83070cda263450889d115862afc5638acf1526179e565852f86b2376c85c90c50a5e1424700811708ca180490883b68b4f196c2e48ddb2172338a297c6051e12045c5059087208507de10f866d036a251c34b93fb060e2a440fb8aab13122acc2e48d3d06b2045408b8bb7137107de336869703ed0f6658d8b27159a2bf49278b20836b00bc34b81b5157e2b6c56a8ad907b20c1c56e930129f22d7c9f98ad724fe1df46978d4f09ca1fc462a827b05be16dc04f8c7c836b00bc1ec83070cda) (ReplayFast.packedGroup 6 0x3e5c01781112b3237ec43a88712cba2f0c00d80192c6e1ee448d8037004658144498d351a421e04ad58e75019a0f64380881d204a41ac21a839d07a247940688f4487b300bcb2e8bc3197a400a0fec6f5080507e60d991c702262d242c9811100cd044e0fc8113005e0f620fcc02f0226136c0d981fd018a044c01781f886eb59dc7f941f986ea05342e4938703f21204a818a2d15f62c644f689a91186259441985df0ef61c5cad341f9a70e17240a681f9099e493c58783592382225a0fcc1f915f107f6089802f09b600bc0d981130a5e268c5bf8111137607f457d865b08ee00bc461843506c62d14209817d13821252461c8c3163107f601781130a5e06cc4d189bb08ee2dfc08881fd099e26f421a8363168a104c0be89c199e6092412882d6937b196c2e481311a424cf4a018fa9205220cc01d8fcf01ae0d443ca87ff205a22ea267c65b0b924dbc9828d21249e425441e823b160a06740cb8d271862139c175950483fb172457b84cf03f926ee4fa8aff163a2c541008b2293470dd455f496586b2344c37786f1106e20cc8608197084a1e2c459409b8efe0d642e48d13106a1bbc3788427084a328433188b308ca026a46bc3bf14f923461df8a889187196c2e485e10052500c419803b1f9e0d447ea80df0f161e3468988bb0dde3e0a45bc6e302b522ce45d8cb3113a0b1408a90e290c705c41fe481da0f23f547da8d348f072ad45548ab30dd2592c548471789be093c397452f8a5e2ada29cd23f155d14be089802f155214bc86a9415163914be557924f15751206991962a822706cc29c811287cf46bc439438983e20e2219fc4c10bc50a6617982d682272ae455a8aab02262c4410f8aaf03e217240cb8c210dd228b49c1835d06b626e419f86028227044c55a423b8a120a62089c02f02262aac554803b03f22acc100c7bb1efa17243748bcf2b562d7c610819704da2e5459d8d3d11a21a6c3be8d2f2c7e4a5a0fccaf70dd207e2089caab022611041b1802f04021c045988beb1552172401d823b0b9211041b18af7143a2e849e98b930dd256ac5e789af049e2e444c5839b019a0f548c98a4a840300bc55483e718422acc55887bb16be09b4100411382261c0410f85c9184200ec240823b956628343dd86e92b562d7c5e7826d172a08ea293c17d182d120657b92e51501044e0178aa91566044c55887bb2c4d0f9e0fe8ac2866f1e0c19b87f0858b38045ad811523290a66337908883f32b5468a8a98807700fc01d905113a907de94e80170036006488091a120d617240fc896682b70d446894111805e031c0d9815b02222bf47028299164e07dc590847910ea1f7c58d802f249e2b3214cc15b022238140d981f708f221ec43841f782222ae20dac01f25ed048e7ae83ae822306cc0fb87df005e0444091815b012a026443180c51002200c4068abf15aa43a45708a9515ba404453e8d8315562b5c4198e690ef65194a458725036a32acab5807713ce049c81e41f7805e048c08881b3029a056c26d880d10c60c8c04c8095144e1ee488f80c503ee2b2c57d8b2316322c4438b86e920222a2447a8cb114dd07de0178123022206cc0a6815b09b6203443187b9060e07dc99e8f7d058a0f9c05790ad11fa140cabf873f0e7204c4862803d0dd60a621f3c02f022206cc091815b09b6025440688630c9e0f9c3288eb125b50f9e0d9880d25ed0b167be899915fe2be485c8925194253a49a78427116d07de4c68a1115862b1c5678ac90efe431441989d70fde2e3c498865f0992162c2a4414d95262a645528a9f249e2a82088c14d122e2adc29381b30246053448b87df058a48ec230832b0642087c4068111036a07dc8a792fb0aae20340d980c515660d64a068a5f2bc62cbc1d8810511fa0f9c30d411183661f7c91d832708c220340628481122e025404c86fd28ca47143bd8191100e3b4c1a78ab3155e2cbc9df8307139a28345588a790762503492d963116ce139c5b081111a45149e091814d122e2a421f3c6330a4e0abcaf183e6858b053448b82c484b7116467082111e1e14ea0fbc7df10ea0c9c0fb41b5995602420a6c1b3029a4e2c43d8ab7029a06cc9c5887b156a048c0a681b3271621ec04c80c5036a2acc5c785030c9e23f42a38dff215a553463f89d6836b06cc9c5887b15661eec327854702cb1adc558414d8246056c54a8ad915b600bc55f86e9260227544c883591cea26bc3ff85cb113a24d40a693f31555053656e930115ae4d6c6a7858b18f9048e23e802f02b6251c0b281b509b648ec3dc880d03662dfc0918acb145a27b44d48b232a062c6437487172b9a1fac54483510ffe20dc4198fa908521e2c6598e751edd048e4598165036611f4017815b128e06d426d880d10e2224c91d83230132025451387b916fe230c7be881d2b9a048c86a8b1d0fd6500c73a8b1d005e43544f489a503663f540a686eb1f5220cc8148b56829b20342974123805e48ec3dc88c3101a2dfc9278b8f26a2140c73e88fd0c2e048c0a683db02920a9c2598229083a096a461d353039232c453048b3836a11f40d98165005e251c0ad83071586266450e8ad515fe2bec57c8ba1101a1ba44388cb11126299c4598e7d150232847d4902929d222de3318b6091672bfc9458af4836b05940178947267a2b1a0b2c165036602540da880d16fe))))) (q (q (q (ReplayFast.packedGroup 6 0x444343816f08fa21c443988030652104c20e831716362494590431782de0444343847d10e60ca4438880308261074123802f062e498421a864f0af655c432283ab069a2b2c544954314a50eae5648a872a8629421a6c77f06990c5e0b78247156e0444343847d10e60ca443888030836104c0d3841d105e3efc41a877b26de11fc201955504923b42123c16f048e0a4c58a81110d0e00bc9c5885c852756b4088424782de0444343847d10e221cc6228801048e4d4413c8b1d02222c543748ae1164600bc56787b9060e1abc39c850905264dbc5859311253e1fc467782e5062d0a4e08886870e8e0eaa123d0d3022105be0b7811110f2220455d8ab7156a1dfc55986e9022255042a394ec82df00bc08888810f0604444408aab005e04444408879155205bc42d8687048e2dfcae687eb043e2ad455985c9052638541a6835120350a4e1a793491a25091e99185c91576335c7fd917a82df0a4c23e81110d0e21d4401887916fe05bc1928413048e11fc18196230f6911fe4009684848f04443439459080656020b7c47d02221a1c43a880310f22dfc4408099048e100cac080912a6e09240b7440385fe116a1a6c1110d0e20d420e886a8527087c088888110f21a1c5bf936f15624c8c23e81110d0e21d4401870d0452091c1928ffb0825091e23e81110d0e21d44018801012a02649bb80912b02116c1618ca2843f04444408879157508462e483bf243a41e4796823b032e2d92088c02f018e04420d9c01b0032194432780170526158a089c2110c9d044608981b30222203430b959511f9055e5678acb1b062b12088c1110a26044a088c1b30226044440681f9043e044c0d98111101a07e41a6932b02ae11fc23d923b018a14448ff86511e4a011c0e781770aae1d8430d80770a32091c397415782260d3401781570366044440681f9265611fc23d85a724761ee4b2b840309b6140c10f44dbacae1ce45a0873f09b61fe437086eb0dda00f4583899d14424c2c52685e727b217822d3c80d0b2111fe089880d036604440fc8da102af06cc0888113101a07e47f481b30222044c1a68157018a48ec23f85a70dea1f4439284fb1e51169e0d98113101a04440fc821f069a044c91d87b9122e140c6f64591823e45b226dca9b18be2a7223fc7610c9d0d3608981b3022220340fc8f6b06990fc65508a9b154a4f246c1434d8fca48ea10fd5bf17ed07e600b87b082af203493d87a90596110c65b8b5902ae3a7ca174157901a11fc9ba801b285d044e01781f9069a06cc0898e8d02ad084e0b8820307f9055e089821f0dea00bc0ab81f9022206cc062853909b6264450a89d515aa43a45708a9515b20d648088a7d15ba20dc41990c50ef61c94887872709be298c8e882290bbe099c1f887f904263dba26dc02f022607e40ab821f09b6169c0d98111018a14e42c885fd0dea031491f45fd8b9226644ee8a1d153258dc57d835903621ffc37586ed0bce14bc3e382c48bcf42e47f7920a8b4f06cc08886f5018a00bc29c85910e022f0c931864b10061cc42f387b91cd2169a2f3caff04762a941ac89b1146a56ac2f392e88b4f03142c88aff164608ec0d88aa506b227d44d88a350e021f1c30287111676041408785fd0b4e295c39e81e9172a076c25f965e8c9706cc062859115fe08ec5528359136228d437a870110ea1ee4ad585e725d20efc86e8a8c8bcf2c8cad58aff04762a944fa89b1146a118c34d87108b231bd457b923f162914e64c68a1113a22b0c55f8acf1526597456381b11596431429787c529f914be1ac8e752b56228c1628b5b04da118c08a83b689b7044c10f86f5005e055c0fc81b315562aa4062853915750e4e1c98a988807263450889d115862b3c549965d158a2b2c86081b1249a3d2485c878f186203942578fb326f9087e01781f902ae595c10f90e915c22a542678ad6843f00bc0ab811103f2595c10f803b0b92308434b823b0726100c3cc865b210220dc86081b11f9e20cc212857716c62cec2678b070d7a09a41ac92d704da56ac9c683b6899f1b846c1938e880700bc0fc81570c950f663e3962687272a9454d8cbd1541087e088802f131a28444e88ac3157e2b3c549965d158e2b141ac81b10dc21ffc860821f0e7a17ec2fb83b708c6179a10fc5d10b9e09b41358b91114626e4337911d11ca1ce40f285910d7d055e0d981131d1a055c08989171555055e08981b303f203140ab93f30dea3adc3e88dad165e08a4040841d2261055e08989170226055c0fc821f00761ee461085c9155e065c5488359141a2adc5598ab1047639d4ad5924d04da2e543708f2d1676510406a415783f2044c08881b302ae32ac062851507261bd4a7d4393805e044c0d981f9018a245c088913f0cae11845598a9106b2503412d8a5e843f245c10f4157805e07e408981b3122e21d432781110abe2004062851529f62acc22c8ce10a7e055c12d8049165e3f1453c41f9822604440fc8b49072507e608981b307b207e4400886708061574a0c877883f307e408981b308061f746fc4403a98a0f660898b490806200c0fc81b316fe044c7cb802f022259745e1801b003258dc0348515123600dcb0284cf0f7233c40118d3509be3484ad58e75019a0f643808067103a41ac2f58435073a0f4487e44cf90062004ac78e3e880707e40d98b7f0226) (ReplayFast.packedGroup 6 0xbc66484df0bd217c40b693a7078a03dc52c416d819a2b8c6648b4d16024b84697877d13f226d42ea816d151e13a40b780f7123a2a9c52c810f052d05be11492ed17fa2964b3283cf021e3c2409c89fb04fa29d20b6ccc9169a4b84697877d0baa284c1a88f9d046205b43f88729119905b65a692e1136a17543df84e90c7e247495b966482232adc336802f02223f0c58f41118cda34c406ac02f157903267438b1e813734c4594402f805e031c088868701363a340c080c902221a1c04d816d036600bc0b780d50a962a2c36d88031002334c9208403209906060648ab882df03240b681110d0e026c9578ab882db03240b740d58192026c4a390928193026c08886871d1a026c15480c902da04443439241036600bc5658add16220eac9958eed08f607b45508359239e03549f6847f0eda2c1a0b6c0c9156d035617e83030971032604d82a9005e0a4c088868703660324062874d043e0354110880110061b6c92083b707ce1ee4433818102da473c16e8403051e00ec6d681b10f721d347be84971322235c53e85e71cea108c1bf8fa911ba232480b940a892f1ee47be81b1184214bc2f3428f950a0efc147440382221a1c8e781ed248200bc93e84b9096e0d1417c82f105fa539c1e8932116b202fc07e81da851f0a3c5428d91241d05b600d8017003201a494e8933123600dc2e483590ffe42e42f382470dd61bb44648b5b0a5e020c232816c8303026c154802f052608841f3886702221a1c06481b301aa490436d965d03da06041dc95db2b350fee12887268303026c154802f052608840888687019203140d980d5248259748e781ed076e0d6455f86db100632ac32894490dae46b40c0853501fa4f9466389c3279e097460743e7843e0edc0888687005e032414981b301aa490443989ab08c232acb2e8017003201a494e8933123600dc2e483590ffe179c37586ed16b60454ad09050876f0444343802f01920a4c0d980d52482087c54989851392282454a9343153a44040d8847b03da26ac8e787b905ba56ac73a95bd076e0ee47a7834509750ede18b8cb311660d745ad4221805e044434380c9052606cc06a821f0e9a21b4438966d0cde3bb43dc846119560f9c2e49101002e00640348933123600dc1ac87ff0dd61bb485c85e7048e23242978b5b010605b60b682bf07f5087e0888687036603240628293005e2b3c58a8aa515c22aec93188730f721f7c36d8bc3036207b48e7821f077254fa10fc2dd1cea56ac1ac85c913ea26c451a83171166389488a8a8d09be49f48ea84b916160d14370885883670444343880d188a0d340fc81d5036503260888687043e088406442a981362d2415443ab8036288a18bd14b062e1fba154c1111102026c55b802f02221a1c4408879043e031406a83ab0c9e157c0828a9115660d641db8d170fbe48ec23080650642503452f83b107722cbc93b82af055204741208040876f044434395be8757203408881b38c56312206acabb15562a445068aa9139a262455985c906b21ffc85c85e7048e1bac3768b5b022a414406a919503650c5e2bb85791a69087e4a38c508137026c590809b16360a4c593877f08062c4a0b7d52d0221026e08886870c9605bc04d91af1b49026e18b816f0b12087c017809b15922b6c54f8b0f06b2172451489e9134a2c643ff85e72172091c37586ed16b6045482880d503671cd496b83b68137026c0888687092e192c0b78ad90dd200bc18b931b043e2b7498083ab196249f453183cf0365125e555809b843e0c5c0b7849709b6026a0d9c09702221a1c0d9886d07ca2f6226dc6e9005e136cb15409b82221a1c062931b105e00bc4d08a25158e279454e8b110b920d648b4809b1fe20ee41e183c5160629ac527921727fa2fc407480f3267e010224bc317005e1e0a0d9c5ab2a0e04420b7c64b02de044434381b3101a31147b581f88367192c0b781b30c0a2ad43f289aa8367192c0b781b3253a125c55541b3862e05bc32581b28d2f290444d8a76836700bc0d984970d2d06ce088868703651a5e5488aa9270a2aca337d29d1dda2aaa1f3d65d1dda2aa218bc64b02de044434391c907ce203462283171b490f9e32591c902de0444343866f0c0a0f9c55a466f82de087c325866f02221a1c34b83e7156d1a5e325816f2392087c00d8a230cdf044434391c907da00bc337869707cf11dc1f346978efe2aa45068aab13122acc2e487bb1c2a3284492824718aa0d440d082e1227919be3f2806708ee21ca325c11111022ad40888881043e2adc26d8ab28c0b006c00b801912cd17f62dd87ee8b4f0cd47004519929e38743f742478f2a25fa10fc16f02221a1c10f8247101a31146d28f6b062f07e45d385ab284623f432b862f0115091e149802f270e05bc10f829302221a1c55d8477092e21cc8d78bc282df0444343816f069a00bc18b824720c10d36622832f1b49091e18b8869048e0c5c01781110d0e05bc183878308f221cc3dc834d159226944f48a29153e2b6c58783590b9219343ff90b90bce1bb4464852f057e1194798434d82de04443438247005e0c5c3c1847910e2200c40080c5069a136e3bf840382221a1cabd89d687571dfc6d694c31c2a24942e49343084629f21a6c82f134228945638ad913ca2a742e483591d6a026c7f883b907861a745814317848e)) (q (ReplayFast.packedGroup 6 0x153c43d802f15e234241f89657099e2b9a2a7c4b708f6153c094464b84b600bc31f8645083a112c305caf10a5f342441b425b809e0f6c0a285db0c6618fc322810504b60e8c20e844b0a5d176e3a38bf08a5f39ec18d91490061096e1ed81050c8a051431f86330bb6096c29745db900a4b0c6468229049e162a12dc24f045218cc31f8645020a162c12085db008618cc0a2804f089604a40ea8c1b053e096c96445db849e08a4319863f028a191408283db06ce32342c5c1571cf60c6c2e4860100623f649929405162d16066848af08a5f18cc96e824b028a052493e81af00ed147e8f784d1813202541a182af00ca12ca254c3db009e39b42a1854103de160424ad27d258201da12dc3db009e096c08e85130a22047c0218c831a2d096e1ed804f04b60abc7f98215071b09dc04c80950929096e281810507b60d0c1c684a909620e8c96a95ef1af239b4114825b0c8a0d9c1b18ecd008e135c287864f0fce3c7c77e848f81922b9c240cd2f09010e3608283db009e096c1b38365063e04a41c681d503d212da12dc3db191a3c540ab90511cf644bc2538d7882af51a457140a787b6013c5ec80a7055e12a425389191cda18cc407804f07b62f6405382af094e05741a18803100247d464693cf073e0904199848f095224646bc8e6d02ae345c3198129003e096c77990cc82af191431981051002046c0eb880f008600bc43992c909a2135c3dc85030a3e161c3bd8b411a121fc40ab905115b9029e1ed8803100247d429783db10060e7c12080a68a5f0f6c401839f04822f6402781f503d2124425589190a5e058c319827701320cb4407802f0d4a21ca297c04f029209dc04c8d810c2a125628a801f0251029e1ed8bd9088e10d4053844910063234400804f1dc635e40ae8e6d0c1a19144078277005e0cb45b593870817342424a425b87b614bc5ec8447086a200c646880123ea013c1a184a9094e005c48c8d7902ba39b42df860d0c8a14fc12d880f09be16140179107081634249c3454b965614d66188b248a5f046c0f48e8e89b70f2c1ab8f98892f284c3718de119ca0fbc60f44878452344436f870e88ff21042c186dc88070f4c78543eb910621021f3c74907ae4dc2154c7fd06ba0d6c301819713710a5e1b1839d243603e418080768527031c579428193e6178a100c0c7152d06ce0178a968303276450c9197152d0596401802f0ef2088c77e90e70132025493541119dd64a8206cc0d914ea2c5c37492f919610366a1e8b43153a182c52e40d581aa00bc5958b23163a1ef4585929526de27d435b8d4f0b164c1c3ab8d3110a60e64188866881ab026c06c8b07163200bc592864f01aa0444371864f02ca137c2be8edf02db1dec9a241658c9e151c2f4862918ae112c424877b287a1d52088cb07005e2c9458c864f01aa08844f68a2d15ba4c940d940d98136193c06a822101b2044457c8b0502ca19c456d90a709be15f49918d6526890596582864f01aa08840178e8726261dec0b290a709be51fa0b2c22118ce0602088c0d90136193c06a864f0a8e1ef435b82210ca234c49878625214e17b46ff857d09de542c58181a501823eac9a2807729ae227c400830108c255ca06cc09b0c9e0354110802f13f228e458f8b0d16021df4697937909be17a42f880cd01b2253c853863f15c6296433983c5021e459409c86b51a9e1fdc3e08281253103660178b0d26f2137c58f809b0c9e035411085d5214e0a4c0b640d5956e151c55a80d50f7a059204dc0d9164219b458d802f0135036606c802f2aee2c9206cc0d9022219b4017820119360aa2100c29701b20444abb83e7005e27e458f8b0115a20fac00a8b170dd232c439d820114ea097457188f50d321a541a192aa87d700bc1db43e7aaee19b401789b513f228e458f8b0115a24e9c5478351076e2c5c374873b1cea1ce40f8820107d61ae435d85b7036e0f9c9118ca487d719741f58e1487cf0d440db80a101be06641bf43b7a5f22c5a0dbc1b720e10aa65958d3116390a5e7ac80d90cda00bc580802f162e4be458f86e90e721cec14b93a7078a2fa452c4297805e2c7c58b86e925f232c4859802f162e39d451c89f9136a2b8c81884fd2b56142431f85f1172a29644b580cd146604e210fc4fd0e562e142f840d98cda00bc06c8b1b1f462ca206cc66d005e0364595816f963a34c459140d98cda00bc06c84870cda00bc0b7821f161905be0b7866d1c264c8c0178b1713f22c7c5808ad125f232c43be8739040234bc6a785b71a4e4de43f884e505ca0ce4717850a82df19b401784872aee1754336802f162e2c7c586816f05274be45808b0d147227e44da8ae3219214242839379249a39d4aea8b95123a228c30040d982221a0c4438c6904420364147cb19160e2b2c56e827d916e2a2206cc1110442221c63486830d5e19b406c88871d223a1a06cc02f136a27e451c8b1f161a2b4457193a7151e4de4371877d1a5e03641a8830f228a0dfa110c8871995087e6988b0483671b8c0178e871dba214471193130fa61f543bd8b3b0e1a3b7c47688f707321d6c10182df057906060178e871a624c4c57c8b0515b61dec2ed8e231a622b6c51489e9134a491459d81810bd2137c38587f91ffe04543004181945249144f488c717922b6c31f8f0d14a2173c2868f0882df332426f90a682db) (q (ReplayFast.packedGroup 6 0xaba089c04f07b60314319863f0c8a176c32586450c66034c31f8649009e075408940c580860f6c0278163191e101c06680f701d207a4062811b091e0e3426a84d90c9600bc0fd81d51b0113660218407009e0f6c0b180e9191e03dc062811b091e07a41c684d5008e135c32780cd0c95135630c851129ad123e08d80432512046c2b2848f09aa0d1498d807689ab010c0278c8f07b6058c07b802f03f607540748565055e3fcc10a8045049e092c2878ddf259201da247c0c50086013c1ed816301ee0334647864a82370314021840703ba013c1ed816301ee0334647866d02363c5c3a3874903aa123c34f84a90b5e1aec6848ace891f2bcc1f8caf115d20e2657390f115d9046e021840703d2013c1ed816301d2323c069838d1f36013c1ed8043080e07a41c68c8f02c603a42b2811b07110e3612092b300310e2602783db0086058c07480f707121d240ea894287132fc451d411b81a60084507861d101a202c3548015063e4b2433540c58086101c0f4804f07b6058c07480f70aca323c225849b200203140a2811b00ee092c1a28ff30e9214840ea8cd50d510516288850f01a71a9401786aa818b013c1ed804302c603a407b85650936400464780c501a6047601781fb236a0054125831e81a7010c02783db02c603a407b85650936400420381e90a1e006c1a185110896323c069847900ca127c2398f1f1ba60a9c72e8229091d034e0218407009e0f6c0b180e901ee159424d900103d2143c00d834309b2144422580d310f622144078dcf009e0f6c021816301d203dc2b2849b20021444647840703d2143c00d83430896034c43d8f1f23f2309426c84d71fe64c241538747069e0cb4192877901922b9c1c4851f1fe1031602783db0086058c07480f70aca126c800844b191e186408d8077049656e498490ed100a200c1a28ff304ee0cb4192832b018a0c1443a804f04ee0cb41928099238a2d746b38f1f019a3fcc3a380c90b160e2208dc4ed0a7a16fc5ae884880870f6c0278145071a1d240ea811b17d2047408f856507e2112c24d80430a2214a471c91b7191a0e6c400813f04960a7c03b84b309da1354297853c8a5305141c6874903aa046c5f4856507e2047424d80430a223354225811f009e148468b86a90686221cb0645218132168c13b853d2b7235ca1f8c3f10a42135608d811f023a0e343a481d5028a15940c483db009e14a42d0834306560a9cadc824100ee010c27685550a22135426e45a19a2e122c289843506c6106416582d300ee010c2768e968a5311e468b85130cd114861f88145071a1d2408d874717d2047c08e81d507b6013c3d785a10086148412084df0a52146c22c92b31a2e19a499187e10b661a2c9b28d0918dd19a634f8da88b4305142b2811b071a1d240ea804f0042144426a852f0a7a13b493e8077049656e4a1a82768acb0f6c079853983de39b2297c52909ba15ec2cf856489ab046c288811f071a1d240ea8145009e200440284d5036a14f42d18d1700ca11e4adc86a90b8a55aa1f8c38d0e92046c3a38be9023e04740ea814507b6013c1f885210a2214f42da85390b8a16fc2bd8d1709ba0d0c37d936f0b4212cc20e852f253e2c722d0c8050dbe04fc961839d04521074386852f161514e60a283db0a7239b40f784948a730f6c079813f0a9d1486a04804304824acc68b85130a7a16fc93e839a87e3046c08f811d028a0f6c02783f1027e07bc2908d17092a13b402182412565148604c8521004213b413b95b900ed1486a04921887e3046c5f4838d0e8e146c26f8749023e04740ea814507b6013c73680cd01e6153c27680bf03fe09049598d170a4239ec29c888b063612dc21a85e307e21fe42e58af113b228644ca8aed258a431229cc68b1d591486406869f236d04a60ea864a82372fa41c6874903aa1d1c0a2810507b6013c08d923d025207740fa813f06ce323456084a915a641442818af11a12420472c86c083ab00bc00a411b871a1d1c0a283db009e025c08d81e91cda033407985a10a36148428a84d703aa153c0eb8095012e4b7436a8e4b0b0e19a45a285af0a7119a62258cd5184a2d2c2598f1f26460a7c98480c9069e0e2428f87fe87132afc5638acb07122b0a2d0c1d50a9e03342d080bf09da14f42e285830af6392c932864a8b4307542a781d70e8e126c75685a10a7a3384725864b958216be28f85810bc1168624d84591c96102cb0b458b8bc6147e2e48ad289532bec57f8af51a12360a24dc24106ca112c984440b883a182a1c6c14507b6013c1c68097023e07a45f88d79081600845aa440b828a0f6c1c681e91cda03cc6bc811f009e2fc404b922d039e075405f851f063e15041c8824b072e3be426b80770b8a160c72584151a2221242058af0871b051408283db009e192c73684a90bb607d40f7838d1a2e144c78b85af0b4204a42a2801d06ce323418f82770452092c15780770962126c27c88730b150e360a284a9014e0f6c02783431fe60abc120838d023a1444308942e8c9705141ed804f01ee03a4079813f0c9602fc28f85410a2204a2325c0210482485c64080190252144c51d451f817e13b493e8077068a147a2a7d27d23ba01da267c5bf0a7d096e57381499b062bb20a2c63304b6192c0a2847725ba30d20a2c25b07b619140a2863f0c66052402785db0c96) (ReplayFast.packedGroup 6 0x345c33680d310a2215464583192c0a0882155c417105e194404d8e6b109108867e680a10d7507de0fb929d0032006c00b80471a2e19a20fbc6870bea006c00c8017044226cc0fb89428443213400c801b002e20bca5e82ab0442404c03442ab8e8e006400d80170c0a432c4e182ab066653ac011422180d21d1c42686af0036006400b89331236432c4e182ab06660d1401187e70f86091c3fa8e690fe216ec03b8797127a06445b141f78036006400b9001110e46241108e91193607dc4e142ab8036006400b8041006a0abc15583b9079e0f6c114906b24564792022c0670cde1a74022963711121a6c94e866b1ea620b48f283b907ba0f4caf3906b021e4fac034466b8d360114b1b88890032005c00d8041254a0114b1b8019002e006c33589430ebe1354a5e469d808a190cb1b40458cde006400b801b00464aac03487c30d36011494e469b8c62006c405801700323bda343d2ab0cdf00bc705466b818e382a334c4cd1c15192e7a9888900fe0f4c41645db8032006c00b929d29ae3bdc034866d101a4aac2dfcc67075516ce40085af8f4a3f1a2d0c5cf2169163e01792ab100620042308e3f0596163c03b85571229163e401846100e658a4033458b80d215963e183aa8a9f2b4432d8b2a8a9b0d64552454b81b61782297c7fd07960dfa294c0cd01ee178456845259112190c9a54521879e589228fc2db2d29147650c802f147113662c28bd489ab1c7470b44cf8c7217b2254c4951579126e0638aac892b00bc556449195aa172456144859fea00bc13b44818832104c0e8897487271184209838daa762a42192cebd15a509de28f8ac081f7445c65f8414817f02fc27e91fa817f47ec3a486351016189c5f78277017e202c5e3851310ee311c44180fb0d52074c24284f909de2214192818da4ba063420a4325a8da311a07dc66d09f2221443b8627101617b4192869900fe3e4c07d94d086932a8454d8c61153903ee6bb925d187e575a05fc7490c6a202c3138bef09de09dc442838d21ea147407d80711c122cdc8f180bf233e02541a492871092201c37e8e2681f70e3459b862701f617b21c6c62703ae467c2f64375a8fa01da192cf650bd909de405895484b31e446d541dba7d62c5a0c6c36b1a8d0606260850a82ab2ee43f880e505ca09ec9be4129a89e4e72089d65b2ca9031615782ad068a0962053c077182e3902022cd012555010e1c680c50c6618fc322864900860f6c0278045014e1d1c29685250226125403b80e902aa56e424d95f70a9d044e22583db02263234af78367200235ec08e411383aa112c1ed80e902aa126c8008113068612cc195832f064e11cc23c82a71e3e08a409486fb2389044e074849b200205540ea844b07b609dc08981810d460c945fe839b054e063440281db093a3cd2192c1d503023c7c04b87e700ea08a414f84b308ea04a45a58555044904a60648481160657a49ce411381d2126c800815500ea112c1ed801b0312153408e8cbb053e044c259411d900a1372089c44b07b60a7c1c884bd10f6122c6e8955e814f0114225838d018a18cc31f864907b6013c0898345068601dc08e80e902aa126c80080a71a960dd4094930d030321ec23d84b682530e4418f411d8896010c1ed804f191a3a3caf7836703d20dd48004113808a112c1c680c50c6618fc322804307b6013c1578ff30452093c1208113191a3a3c5ec811b100a0d9c1b181e90726024419683251dae471408e8f1f10922b9c3bd8d0b0191044e7f9824107b6013c1578045089603140aa84d104ed029e22585831091011608980cd07b6010c06286490c8a18fc319838d0052013c2ed8e8f03ba07a40228491025208a40538b1516162b3c57f8af10dc200bc387932d0bba1aea053c04f07b6044c06685db018a19140218e8f03ba18fc31980a7005e39ec0ab831b0cb620ccb2b8b7d0d761e3c99240a7809e0f6c08980cd0bb603143248645008618fc319838d00523a3c0ee81e9008a12440538367095234240c086bb031619b478f8477086a45ec43884b1023512461b381d509522bc468481810d76062c3368f1f08ee10d42098bd9074621d48bd80170fba339a022c04307b6044c0668e8f03ba013c2ed8029018a18fc32486330c8a01140ea91f909522bc40c0cd090d761b0478f858f15ce2b4c5748aed0ce60f645ff8180808b010c1ed8113019a3a3c0f4838d092a013c2ed81290452090402282af06860dd44d9895f12ae024c8aa8bb886eb13b4248801a808b010c1ed8113019a3a3c0f4838d092a013c02284ed06ea0194248c50f099d0dd606286490c8a010c1ed8113019a3a3c0f480a702520a341ba8393111612d2247cd0910650e4e06286330c8a046c04c832d0656034c43a437582260334094828d0452010c1ed8e8f03d2013c2ed80c50c7e18cc3228435092212ac08d8099065a034c4398e7b02ae0c6cb2b839318e6152c586412980860f6c74783a3094e3fca089c0c50c6618fc32283db009e044c28185db0c9600bc73d8157063617242f090890cb64cb2089c3750226026406286330c7e191432483db009e176c094438d80860f6c07981ef1d1d0dd61ed804f0bb6013c04a80c50c6618fc3228649025304a408d81290666192c0178e7b02ae0c6c2e48c130bc6137c2f0853f2a52196c2da95f30fe9046e1ed804f06ea)))) (q (q (ReplayFast.packedGroup 6 0x20b44138b170c7a200424283e7272d0556b18879302a9074620c841303a21222433ce27108521760638ac090b71a8400d485995a632b4524481d8c724a4c2f6902b0fcb03bc04747e1818e2ba23eac351140d1f0633b91968f7f32ac5bf808e8f6351bc58a479985a658f23c1c7d908d2214a00ac47b08f20052189c4fd06251db63478ba48ebf13fc03b473381f217b2398c30104a91ca69188b248e3b47c44ce411d823a0e6a38bc80307351c4623a84128db7439c19386b788ea006a1bac07300e2112407992d50f6d024604887f1246102463f88b24811f023c0484093879e3c2c93e83748123024c048801a8d5713bc2f846a583a212ca351c54f10651a760bb86548d0f07d4343469b834234b2343c645080d19be4438bd5096d19ae0178ad28cd300bc5764605805e2bba2edc2f1068d16fe5888d5b14dd163e07c80768b173b742fc88a6867f22647fb833e87ab0f5402787471d85005e350869f002d0c66428831910a915963a290b6894f1d1c631443f90123bb443e966d00361a44653440987a6222441643ab94a62464537436d87a62fca1a6c8570f862bb2155c5e90bda16143f14297852e02ca153c3630882499c91242978882221424d8c6d054e0f5c14b85851d950a9e442849b0c7a31b44428877157a17b407c8b4b087d07de78b8d80816711044224069962e00bc5744067901621fcb368caf0cde11ec3508f3a80731a341a640379bce2b1201ac78b1065008e1c0837d033a0bbc036401b80d2005e03380158cde4aac1538015002e006c00c8037136619bc9558023231258dc01c803510a100e63378565255500d6336866f2556006c00c80170ce200d2011c0150032006c00b803912a219bc01192aa802b006c00b8019002a2eea01cc015002e006c00c803713664004835866f255600e4b1b91890c0a119c337907f255500de0fb80190036005c05989c3008a413400a95e70cde4aac499891b006e0aac429885518761f641e18267281a0ed402387fb06ba0d6c5019159038613044dc88ab0bbe254c1b642ab8cde4aac2df81f70032006c00b80b31386011482680152bce19bc9558933123600dc42781c520be0aac1e18267008e32c402082650ff61bac45583b3113a254c05885e106db196c33e42ab8cde11b495541f984ce09920fbc1f70cde4aac00a95e70036006400b8933006e099c236846f04ca231a0fbc66f054e4aaa059c0b3002a579c33792ab0ff6162c65840b3808a413400a95e70cde4aac1338265078602cc00d8019002e24cc48d80370ffe50344bd86ed0dd611b40fb88c703f22272132cc650fae166439f41f9a53a0054af38045209a099c1e183b3020e479431485da83ef25ec8319013118d02ce33792ab0166162c42840b3808a413400a95e70cde4aac023c7fd0ff232c4427940c8083099c1e1873b0ff60ecc1d781c10dd61cfc82f810f022a26e45ad90d704c9008e01187e70f86163c7054035a85e4a7200ac0670036006400b8015006a254473e866f2002458201ac045209a07dcb1b866f2556005c00d8019002a40045e1803523ca0f1461b8933123600dc1ac8b4318e20db470090c5075500d60218015808a413483583bf20d607dcb1b866f2556006c00c80171266246c01b894306a2011c64380b312a2005421b843b24c210745e1856706fa20d46de877b05da32cc01a86051172214c428846d0cea380201ac55724f61954336840910a21ee43ba40158036005c00c866f255641ac02380b312a2250c33480150c0a19bc95588530cde4aac428866f255607dcb1b866d0ce24a740fc87e70b1d005683580470cd2006c00b801903ee58dc33792ab008a02cc4a889430256010401a874d10a62144230866d0ce24a740fc88030826005416b82f317c10a9e44f83aa81670d44643801b0032005c49980371686229c23388a11e3631c461d8b3b11be23b4034906520fe09ac1ff8e2905c20afa023d06b06a2005c00c801b0082345c01a91e5008e0f6c20e837d06fe08a406682a7094e0572023c0190036005c02389b3055647941ed906b1286011433792ab008200d4059866916862544209866b05ae02040ea80c48cd319bc2c592aa816707dcb1b866f255630dc3378461255607dcb1b835101650db633792ab0f920eaa059c3af0762006c00c8017126600dc4298c2f18763cdc05c80690e661ffa023d1e503ee58dc33792ab20d6006400d8017008e24cc01b8d17016611844298c2f10aa30ec94e866d0cee18641a883af1e6e18a40348733135e270a059c66f255607dcb1b906b0036006400b8933006e0d444bd836d12a24e843348b4308ce31cc1bf80b313350db615591e507b6006c00c8017008200d4209836d05ae19ae1a282f3054d19a600d8019002e25449d08e2886db006400d8017055647941ed89430cde4aac0fb80450082104caeb82cb0aae0db437a80151d410db6165927b100e19b40698c7525c50aae00b8019003641ac4a181f72c6e19bc955834f100619ac1b682ab02fa1a1c6de897b0cd207e494e8d01237e0eaa343c0450036006400b89b300463aac302809b1a0e07e494e466b83ee58dc33792ab08c2200c00d8019002e30bc42a929d0cda50ba155c803069e005c00c801b20d6250c0fb9637008a19bc955836d05562f0c6de897b0ca219a68f296370032006c00b8047006e) (ReplayFast.packedGroup 6 0x148c12481270b6a18ac36a4523844e4f441959283168d0a36121910c84474084446956b0c5e1b542da812707b639b2045c6830ca200bc35391b3011618bc30b86d50b6a148c9bf83db024f4f0c98f949510f236b40938a9d0f861fba093c2b514b644ec54240ef8abe13dc10540cb8f4a032c00e881d018d032e89980cb018e03e426740cba266031c30984cf201203fa032c7a5226605f42eb8065018e19a430984cf103a03bc8f1879880cb4f3433685d7226605f401786f5051a1a0c344868500360b4432a855f0ec20dac1118e3f21de107403286cd16522a3c57187d9011e032c08281271a7a4a3c56847d99dca4dda366d3cd226605f432a866d0d990a36334828d005e1e849e6866d22661dec3ec881510aa2c042a7883c902b05f420e881503b24bf400d8c2d04451f66899817d08c21f6440ac41d1cd6105a3ecce4305191b362af876706d634a420d4669a79a44cc0be8668851b175c3d093cd226605f45918aff164e0a3456786698caa450c2af876706d6106c877894b03b217b430480d2851b27d40178b2b151a26c433681910cd20efc92286cd0cb228d44d883ed03222aec14682eb00d90a3654683bf06a24f5c14683808d9b0d4435d86b9036e16dc84382eb0faa0282334c351077e12b455d8a5706fe0a36066828c8baf44cc0be87a50bae1d9c32b913302fa1e8c8f083632132399c97e801a8baf1bd4b4496028a0f1724615436b86d20daa282c3d12d15115e0fa86450da90eae1a88a89069e112c1cd82290ff62bb4424877b06021c34583824901021eacb4c835915410b163fc88330bae1c2a0f2c66926490576334863f15961b3408a85f526aa065c1d5810508ae1abc0958a2d13da26a459293251dba422455085070fb22a241a89647102a196457688c307b6013c4e689dd1c3e14140ee81e502ba239447380cd058a247c2f1916b09d5277651689ed0142577a4e6c46d18e2215a461ca89154210ec2fa9355159628b44f689a914de230c066828d10921dec7558c171f61230e1c085e3169a01ba40ad0891a6a1aec35c8b4d03ca163447289290a191f6621d83d106c643b4646822901e63aac6368b190ef6305c6858b068a0f17d43579325164a3b74550863f1596031459090890d9a04549aa8197075604ac51689ed135208ec2838b91102a2a2402190ed14de08a402082870fb2436240ac5f50d5e4c945928a2d13da26a41a8964725d211b470080a112762f3482946cd9fb204ca31ac4f1011d115e33486af0c7e2c8c2fa8acb164a4c9418f432186424a421d5c0c516420f0c1df8a6f00862a2218fc31908ad0a360f79206818b2adc57680c721620f7c8048b0717d22a2458886e10baa19240958a2d13da26a41a887ff0c6a29bc1d585250e92593c600888515f6200c56e8b231b7a173c2e890fb0d9a03147f388ba818b013c544812b13da26a4469889d01c607fc1c180c5063e57dc5fa828d29351b3611482311fe622741a293e1117518d61a886e107763da21f0c43517fa4f8c94884bc842b085413941338cd22c92007c00f026502fe05f89dc85f717a42f692cf09f21f8a11fc63d118505be3a480c702de0f841eb89cd038e00bc0b783d718060f74063888f0c7a4f54728416f818e0bec0e3816f005e18f4416888f0bd217b427c92cf09de1f8c060807f011e0d14027823f056105be063816f0c7a20b20b7c16f005e071c06382fb111e2f4499a8803102a2f6404980f11832023a17dc16f018e18e42678e17105a20ac401950b259e030417d947d266a5a64279808e85f7031c31a8e17259e4b74267863900fe0bec32786cd1b750bee6ff859f009e2e320b7c0c702de385c267950b05f613e48f042fb818e05bc31c81c70f5e385c04e84cf259e192c0d6807f2aaa117c1f082fb145518d631c880b0d0618d45f78fe482df10740e3936f106a05ba4eec62710163db44eac9d5105505be0e380c71616071c0178b2b02de4cb40e38b23162a00bc595866d1cca43d24eac3dd111d273626789c99ea2385a351cb010d462caa0e3c1c7018d271e74c8ab488ab06b417f839708a9071e4e38ecb176a2ad455b84df259e05f40e384ff182e497a195c32b04e9270e15a8a9c8927124c52c49c18fba1f7c00d49bd95ea2be43be8afa937732c453249b39592385456349ab9b3e29e24d1d44f1a39266ea298ad092ff032c04746978d2e2a4a4bad00f150525ce43781d910d925ae23d84b8908f202443f8846854f0d8c220898b083203040d282a692470af447f89232af1259e0178a6492cb07d432286dc92bf114c040491386ca244a4abc3c116ed165e35d85970d71254e443884a92a316ac8ed486788a6219a4a3cb0d128700bc573493394fa29fc338802f151d246e1b2869386ce023a348c0ed011d0f1e348869282730f1c09d813903c225ca48ccf3b10de47cc2d8c5b101a5245640088032d19244e1b18367220e134c04748fd896e12f419083468d271a4c00d42239fa24264111836b86d6023a47ac889157923368ed85ab0ee5230e44788288f2740bc792469b81ba0f2c3c988c30bc631343fe869a918703741e5916b0e12136c1c281a122a122de31b862b0909225e3e295e50fdd224e1b1841890f353bc553486b922647ea1f3c3e7151e21a456887490c7a3cbc72848698baa0a4a1f3c74907ae0a5c6008aa71e5e)) (q (ReplayFast.packedGroup 6 0x23a074c0e9011d03fe0c2808e8187030c04740c18182023a057c0af011d007e00f80fe8203007c0804189803e06220c7c01f031d007600e81888a47144c28ac6330c311296390853c86eb1e8400c8af082cb00643d0877b007640240b28375091b14945564375955a16041ee856510663c7c3d84165803200ec55683dd1d5d03b61b5894a81234f5c5674067818a294a009c01900262bca01dc03b002600640fd8af2807700ec1ba84610e860244009801900ce190c318816481231e8c37a92611d3e03b4048880680cf1d0c804846106ea004c01d801900ce202c0768165111220b405681c3a0e62a5a0b2c1c3276503b640191330f461bd49308e9f082a3d7c0bc863480cf1d0c3d0877b0dea276c41284a5111241f40338e9f129602468ad836a80cf024454c401380ce03b44048743104a21fc01d80130f422aec3bd801902ca160429140678032019c00980190f4a1e8c556880910fe59b41a3854e81db05940098809109a00ec00c87a50f461e843bd86f50e8619243188051090a0dd443f966d216e0d1c2a7804501da1074246886f0fba2d742eb84df1ebe14fc01085148baf16042ef861e808b21fc404966d10da21c43ee847b008903b6b368fad003616c4076454f90fe20248ab884724c23eb42d84523a97e20e20b2c01902ca21fc556416590121bfa076c5a902ca201a009c87d10123d6c01d843f10fa20243218012807700ec076864306cf1d0cab640ed81da0d941b3808f2266148c07c84f70c7a17ba291c03b10123f2c3d0801901da0d8c1a7803b0a46019e0338aac8a47202442684850a4621fc3a18c0a8a4716045548ab70bc200a45558aaf14322bc45748a4913b24fbc54b450f8492089a201c87d10123cec43787df078d06a66d38ecf011d03b637a8cdd00770dd437a803b06c61e8cb4891e10f4a44cc20183d31d4a207c1ce872301da1f8c0478419082a1d9c36d850f09b900ee01d81a906ea0f4c4ef437580322ab20d4c019155a1e8400c8af10f4649f41e9803b0f4200643d291330ef6148c3a2871f074606a41ba88fc8a470f4c413837591120c862c0883284470f4c55641fb95da032e59688528077200c00c87a522661e8c3d0877b0196485439195931006594c48a880b04ee00ec93e956b01de222478f8581106651cc57041c39e3e4eba077c4bd064212da065c01907a600ee55e8aed231a2ba200cd133005e019400c803b01de07ecac980f901961c8c2f6880310360e7a0bdc461096d03be3bd913300ca00643d0803b03861e943d180ef0a46200c2318223005e20d420e83750cda19443f1817b07420924047452381de00ec37a8da70d4e023c231c4f12b090dd641993af062f153c58040ef83aa070c01d802f0f420064032877b0dea203c06580ef04921cac26f9317106652149b640ef8dea00ec6d3801900ca00bc047855f19563b3c76c8ed71df9032e37a80ef01950a3600c802f160200ec03291330f42153c077959301f24a143918bb30bd9088e27e9592838700bc3d080652931068e59595f310a5032e40386a70d2502469e18d0327e900ee3d0801900ca1dec01d8091005e5262048c02f01222a9c54e8a990f861fbc42886b11065024601784af151e2a0454289c513022814045cc670cea325c3e0403b964602445504019a196032c3d0806522661dec045801916462c84550803b012312bc544403b878629bc1e28ab706ea294a00cc019019600bc3d0806500762c9c4f88b2915462b345898adf0f86325c111403b81160064065802f03aa1e84032913303221bd401d8a9d158e2c5458b8ad9134228944f28507051900ee3bd81a3012200ec4e841a3877200bc5538b2b095e2a3c1e1937114e902463e1809116862a92048c7c303221dec41a8091130a2824549824718ce1fbc3f88f6710a502463bd88330f8642e474587c303221dec0d18beb1efa02420d1c7c303221dec4c88a1501232d8c3f78c9710a20e54429408b803200bc3d086af00ca44cc0c8877b011600f40d1809103862b844c88ae3142a2b6454a87c310a2253c12390b920ad02465498acf15a226345088091158d070e3bd87a12266064401780650032022c01e81a30d5e070a111c851146226b40178b290cf619e470085e6838717246108223154e2cac28e8b17048e42e42f38b6317f224f4231894f0cfe070c18b860288c7422428483178e6e17f2111cc210b9200f46158223153a2c54512828d992e091c85c871b1e9a3882111c5c9185600f43e1889f18ce3df418b87ef038a0c547008fea834726a40d1408b803200bc3d08065226606443bd808b135227b40d1ca2d16462c945658b11154220d441984250cc632cc3c18add0a0e3d347108e00803344cca768683003219442af812782f6023a045c08b158e1e8458a8065153a44cc0c882472172268451289e5005e2c5c09387c91e9a3c6a093c02f16862c5a045c7a1005e1abc032913303221dec0458a93159e2b444c68a1101231f0c3f7883321724422045c77b0f4244cc0c8802f00ca022c0488b2b28aa3c6a048cceb13f214744da8359075e119423185e71c021f143f7858d0e7d022e4c28a09154a2a9c3e188510122431c41a82470e7e568c429401981961e94032802f22661e8c3d0877b0dea53b434193f7205e1d9c32880190fc6069c0d19021111a022c4018223051a) (q (ReplayFast.packedGroup 6 0xc5c5868af303aa2af45928a2518c60a341db4b379e4a034c3274a458e4a4d743da4a35a84213f418b4a258dea0eda4e5c77b18c6271e0ea8af292271bd400c968491eb1b9c1afc35f0ffd2336478823c90d720141a78b8a80db08dc1e4806d1be20b9c8ba967c8d3b06b434e855f12fd1e36b228aa68f171e2c3c647e1a8be03048a1856285ff0bfc0d680768c87090c1268077024e19422ebc0ff0caa460c4a143f187e22ab224dc43f1605102606383e195da00ec00980c707c10fc6009803b018e45341f843e195ce02b621f8af08077004c3a1849b007602b41e98eaf018e175c3218408815b031c0568af1015a126c1f088890b0200ec5768ca115d5175e78f94b487c300ec7b88a7f04ee0d443f08e1515d500ee063849b0bae1bd43a183d3242e00ec393872504a213ec278891324fa0f8403b45d78e86059437a85d690bb171427d85448c8f3f0442945d790ba1c9a056c7430bae031c323886b015a28941f18eae815b004c3a185d7018e21ac0568b4890d71bd43e887a110bb274c39288cd0eed191e5da85d7036641f4056c7431106272c05645d78e860a5c2eb8e77038d175e8a68743052e0234009838d138e2bb2046c6f50fa21e84688872523b613ec2788099011a0e4a009c01320120a4a009cabd10d2004c8678b2a8027004c99342a986d6201a009cabd05522c34009863110160db443483d3162e2bcc063880b1da61b8439e924d0a061ee430e886b0bad0aa658b826714e9004e0098b0d055221a48678b0116562c943c78d0317d22b42154cae3161a2c5c53a8013160228e44da8a590782043c1338b2507b20aa21f0c691287503ae07585ec802723d458b8a75002621745478267157a45e41f081b306b20a4ca788a3514b10f863218c4b10060f4c75293e3086a0f84674943b11261c440fa80fd23d6191c00d485d957a21a48c4885c8027004c434485d96560dbc43493270027004c37a874318c60a4a2d5d17316490fae444907c87271dcc3bb85ab0ac102b605683eb018a2ab406390092109088e78187e6815b088c321882d299e2d1c2e280c5104a02b442e93d51006031459b94d324ba1ecc17b83932ac5004600880c690bb031401d885c84472d1c2e28643105a03145229601210a40240638222968f190c3698643105a2d1c90480c50c8619b4416882511f202b25a3c6431e2e190c412880b24591ab604c80950d59217642e8869168e17543a193311ea6031c4058b4995ca3c74a5a4b4790ba175424d4b37a9e606ca42ed00910b928960e39083038e3d545f6486990d22b448048b1f164a21a45128b2b0efe2b44586863d166317a4597c4df1dbd0436086810916792076047839c87bf0f7c40e4a3d92ce29d251ad35715c528ce1e990b694572bb43de8aea944b071c5794a078c7245da3e0d43d026650f43e089e9163d1f06a1e87bb00d1048e017871d0246546a38ed5f31629048e1ac8c71005e360c85c878f0e3a20d42578427024628944f28b172942229c3e4897b0f821c6c59d8b6d07de04547ff412386b243c461887c50dc227e451c83ef16c622ec96b88ef02451ca6a8d939d0e523df45a189b516562c5c6c190b90f1e1b841ec83ef0fe220d465892a6940b3b6c5a1834892e72c043168b429287250c84c86510caa16a400d494383062e0a43ec42921524412438ce35082d217e3f787f705ca0c345b044a98ce212a20a5c0e30012052a40fc02f10bd125624a8517982e03e422985f10e4613dc3d844958a2e125461187c78df2207a28bc5f1092b13fcaf1443fa1e22ba21b3c2f7082d031632183670189100e3e38516818b12540628403078e190c40491770fbe28aa201c0c50c8621f44048495008a20a443893f90b862f6a062c0c51012190c8bb8494818b21f4404802f018a2d448d289731c1e006a062ca050c8621f44048829128600bc515840310da10fc1e383e3018a281c532843f146635a45594a33805e1e3c5784a2b940a250c0178a7f1452299223ec86f10da11f41e34a2995da288e7ce8aea941f03745274a09949203745604a0788f229e2502c6430e9255b24fac70b09be47ea4f7c09d1c2d27a60178aea90b71a7c42d478d8f1a3a9c83f90f308e1279e2c08cac93c3060c5a249df8d321a5400d49d18cf6401a4e2c3c710e5260e4c181cf0039260ea3381cf031125ae0f6896a927b32cc12c82390e25247e63287d7130524562148e2d1069239e06f83bf06a248dc2f248e584621c3a461c3bf06a225ea44bc351077e005e2158be3106d005600a801710e121e63839186907b18e460848399da6023a413c6411ab9080633c8c288367080480481b2903f1bdc04741b38366207a154c2a90765207e54e9493154a2a5c0788a9089b3220c31c85e9108a1364420481d8c8220aa40dc7fb0e6a0eca40ac2310d9a43e23ecc59d061a38023d8c91b07411d86332854a8e6f198cae38d348e3f17cca9146ff8cee379435d46db86ae035c1c046cd8ff21ff47bd46938f76315233fc88112c919a631d85ed205603aa141ce250505055603081548c931fec83146358dc2225a28fc02f0a3d187e0178d7c8bfb196c41e45d7923631ea2b2c02f2a29153e0bf8b968a1f0d942874103805e040a29fcd9906d506160178f4281e3433c0e3408f81e2023a0bcc179011d05fe0bf808e81cf039c04740eb81d6) (ReplayFast.packedGroup 6 0x14c02a842306a60dfc1c183b9045228b41dd83bd140227f432081430e3628e48788a21095e1d14751877b10021c9a186c42306a60b940668fa085cb0984508851d0bda0b9431b8a1c85cb3d1c3128671142909866c685d5143209840638a3084c3108c1a982610bb23e82130c26106a6108c257877b102228643ff82e501ae0e0c1148705144207547c2872e85cb0d4c3ff84af00f601e402982e511c223ec0b880ab28d50b961a987ff00aa108c477827b051b0efc6f9427b8e0a1d3a130c51d095e01ec03c805308460d4c1e4846706fe562c99c80d70bb205c43ff88e3178202aa117c02f13b1078e2628fdc83c300bc0ea80130e8a07520efd3c51f2619520dcc373224105ce0c18b7a827b0204586412d817a2af4096844b10921dec7ca800e825b2b44580865d0cb22ca45928a39136a27e4547813d02e604b43fd93a710f104b65948b2515a22a3c51c89b513f2003c096869b14b105ce49e85e30ff223947b7413d951e2b44580865d0cb22c9451c89b513f2037406b85dd14b224f48ba812d801e02f44178abd16522c940968ad1151e1e4451c89b513f24e9c1a8813d0c6606e40118709046e239c0b98a7483732a3c51c89b513f241f4712817387b6013c84d8d2c827b2a3c568815b15c504b605e8b25001e1df458f877b157a2124989844f17aa353457980db8aae195206accb104ce0ecc1da83591d51003e5948701017a20bc55e8b010e1a1c2c11484df025a06440dc85b5001e04f4547844b03be29640f186bb0cda036c0b980d51e3d05ce31281e081b72af405e882f0896077c52c81910e022b4406d85e1090a05cca0883cf1dc105ce281851102e5078671c839b079e01443a5854483bf0f441d1839b0e2e03dc294891b090a2bccac285110c66026c30b413d89be2ca45808a39136a27e411b823114ea077c2729079061e3f5444c8ae315e622bc026813d14b2013c0df413d83c604f20efc36f09be2c045688af30bd209c431f866d2cd62962007c19100be137c5948701136a27e4358865d15e62b442f885e901aa429c31f8a8f1aba2b8c6e38231169a02bc00741b9832201745948b250e16137c3868701147227e43fb87ef061a06e40cd865d0d7e2bcc568866d0bd203545478c57046e18a419c8ae3120219cc3ec40d5905e112c75580d483731fbc3fb830d00ba1c341148a39136a27e436086b903c6077c4a78a59010e2cec48383391f5e08b4547844b07a20e8c07b85291fee2b42096cb2516521c343858b01147226d44fc812d00c215d4271856f1e924b8436087f7129e06e418680a1118e021c4838339045a0f3413d889d06ba04d608383b2825b2ca4592870b0e1a2c0451c89b513f204b411b82310472217c65988bb1162013409a8ad113e63dbc660413d879604f20dfc63303aa151209ac4df0be2033409a937314b104d61e589b513f204f40f0828c825b2c9438682290e161c0405e8abd151e112c0968135097e13040b9c91b07360f3c76d41358baa28e44da8e4f089608a417282350fe229d41e783b7074603e4755412d817a2a3c55e844b164a1c34114870b160228e44da89f915a2139409682df05d60b9411782350fee29d42db83cf17fa0e6c553834f135e4b641fb412d8e162b442728a8f0e1a08a44178b01147226d44fc8cb3117622fc5b18911086604b43ff85cd1ede27fc1018a7510be0f3c2db8bfd154e4b5c1fb412d936a27e450140bd964a2cac096878f0d462cac592812d0f1e2c042ea8b29147226d44fc813506de118c57182610ff21fec37386e10dca360c41a86610cbe2fa452c84a30e2638ac26f891d124e17c446e917500c603340848425017a18040df817289470bac9be8cb313fe24a408495af0c050986571878f0baa28e44da89f925a21c2c26f8b3514b2360c41a86610cbe0bac2f88cb3117609840668921079a08b427488a3169a464c4a786b11c020cd43fb446396561e3c3128f95221504d6096813516010a368438d27162d098632f88bb10be248435895f4826b2cac592878f151e28e458b8c312c621b846a0925a825b2cac586828d277604b437a89ca825b2c34595828d27762c943cb879516520c5c0968135138e0dbc56886f50ef628e44da89f90e4a1c9c88784df09f613c4124825114ea177c2f2891b078601dc3fc87fd15e6172c41b80cd0322049c9148cb312fe2c5c962810504c20eca09acb2b161a1dec18b866d16022b4437a87970f2a28e44da89f9151e1e3451a8fa914b222ec3f089210d822bcc3f481d50a7e282c39293170bca33e427880cd03fe03fc379897e825b2c045928b29051a2b4418b8b2b0f2e1e5451c89b513f21ae435d87e903ba128c547846314b259c42cb88bb1242282c2ef85e50ffa04b409a90e2941728bc26384c10e722c5a231cabd051a2cac9dd8317161a1bd43bd83d108c6137c4e3872488c72b4498b85e50c662bcc066816108c64a3437944a396022b4435d8a39136a28d47d48a0b09463cca51ac0dd0bc23ea47384a2588e652bc2ab96288fc322a40dc9040851b2cac4198b0d146a2af457983170be207545128b49051a2d1c52287b5100a1bdc37c830305ee1f840608418969317c439286df0dee1be437a80c1163e543c32a4b47862e2c3451a8af30bd218fc85381d50be22af42bf85830caa082c3278b3700fe16b473e9202944b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225c5b087f084c3019c13086fb0dfa1d94146c0ff0ca90986033877b04c20b442398e53082509864178013051a0984b1487bf0aae195405e924b01fd098614684752556157413087790802103c4a142618aba019c956865724f6098407f428d802620bc169828d25564fdc05e4293848232e2146c4752a79019e03383690dfa57ec10e8a2508ea1574955406785b60dac07f80672bf2250a130c55f2c16561c956864e84270064b5182cb083107861e78bfc837b1e3c5924171868a01da0a5cc4100ed033e0be894280cf087428f40138526004c8048b0c8027004c1f38b2516561e3c58b86e10526019c88540bf8e9202fa05ac9430abe0daa033c63d0525001e121800701562c92003c00700ce02ac5904007884602d4055835306de001c0a58afb02e23ea40678379294505c6055836f095e108c41b8579016a0bb4015826106a641640cf94a2829702ac417806706de12bc21188370af202d41768171025600ac13083530d5e40446de9529115222fc46a88ff037a33940a594a2837b2bb43bd8229160e075481d4171816a00ac055806704c2108c1a98b2114a6001c2578837079612b461390e105da15e445488bb20b205c447188ef19ca08f44bb821282e312bc21188370af202d4176802b015609841a983cb184e22a445f905923da238c47f8231281625dc0b840cf86a6098405a802b084620dc257857903c21ffc17686af079a0dfa05dc64502c102d61a98423070600a40558261095e20dc2bc819f01761c0405a80cf115247b447187ff0ea20c32067c3530486019c83780cf08460a32067c467165102d61a98423070620dc0cf84af1be609842ec80b5019e0b8c83783fd037a05c447088d30775033e05a85d9033e15e401488a911aa0eea05dc35308460e0c41b819f005237cc05d85d9016a0eec2118837095e15e4121826106a6233c46a88dd115243ec171906f161a0ff4235817081770d4c2118383106e067c2578579005237cc03382610ffe02ec1e580cf13e22c248ba961881770d4c2578ec50e9a108c1c18df300ce0dbc05d942d161102ee2118837033e12bc2bc802904c20d4c87d90f9115222fc47188d511fe052c172940a815702ac2ea8423048620dc2578579205209841b780bb08d200ac2198279079241f47889018886702ec23484af0f1e108c41b9029124a10ca05dc3ed06de20bc03384af0ef61e3c2118837015617542bc9029124a09841a989ad15de4f7c58486f503aa1c9c1148df30706067c45488bf11aa23fc23140ab84c2019c26089ad04862b342f388c911ba3ea45948423106e12bc1a9800701760e0c2ec80d705ca1ffc05583f88983090c257878f2052108c492883708d213145688007086702ec0ca946b0866080c4c388fa817700ac257878f084620dc2bc9029124a09841a988a9117e078447188f111fe1ffc11e843301761302262c469005612bc3c78423106e15e4814892504c20d4c7d485e7117e237446488f108660b941bf83c9047a0024260c20329950b967d48423106e12bc1a985d901ae1ffc0b881bd05c911a62118243106e12bc2bc9029124a09841a9836f1be60e0c1e58029033e22a445f88e311aa23fc0a585d901ae1ffc17293a7015711a423580ab10c50b96ac5933905ca02aa121c02f04862ab2219c42306a60fe4a3583112139090e017806700722bba0b2c8812cda1302037c68d110249042194039848600bc1df803902ca10cc0378aec8983220413d8eed09471f7400d4433910220346578eed003501be1a98bdd205209842118837095e15e4788806312920dfc5df82430d5e00bc4ec866715a62ba406b815b0dd601bc0f04165886627a201cc433005e2bac183809906a6090c1df8bdd110200bc13087df248259b401c866d10020594574864d15a50596017842306a612bc3bd816523b642ac5c48acb0f1e2b12219c02f0846249457643cd8bb241621b9c9f1135a2cf213dc86f10da11e41e34243848600bc0338423105e0d4c41b858115ce2bbc1df9036848700bc1b941658eea1dc415988011ae20fda033c165095e019c69941e185da4a8c13d4067805e05940338b0d290e2c920b2c06703c2090c0178869005e031c3208a590846059437a9685045210ca121cd8d00ce078457980c5102220bc6fe858083c3019c211882f06a6090c0f0882b077212bc41b8bbf06fe1dec11480cd0e4e1bd42f680c715d616043bf80c5164907861e6806703c22ab21e6c42306a6019c12182950026378c1dc837f019a0314017882f106e17b42c0430d87ee0ff40de8f8c852b0f74751424380ce108c41783531002202400987451ca212bc41b877b0e4e08a41c180cd157a17b4444831680cf108c1a983cd00ce18e414a8067048622241e6863908460ee4416882910024024233958b056612bc9bd877b0eee1dcc70b89ef12a1090e1e680670c72108c1b78ab7095e24943c7877b156a2ac481586f5061a0ad43a287271356090c075430d86de2efc11487270e8a53ca033c261084612bc41b85790946521c87d8ce515f6019c4d48661117e22a447f88e31c52119c1de958b177e438418644a3879a40244268b032bd20fb4a554463877a052a219c3bd1be50f360638f7887770ef40714373a90e2bb2186d09d05cb020c0b84261941a098406682e484c30984508830d146201f403d807900ae) (ReplayFast.packedGroup 6 0x8bc02183d1041a5a2c5798ad3007a014c7118ac11842141c5328af115da2b9c39b95bd1c6e1e3c700893b196616ec85d420d95a62bcc5608c210a0e2a5c01e80531c460d648ce8af11c02179c57640678c8a07d41fd8ead24fa44e4a7886af045e010c14480670036170c36a4067a4fa06c4033836302e5019e01e805300ce2a945538a95130a29745498aa11c6e141c39b88ab167625042dd95bd0799019e029803d07a20d6403388a7233a119c675820d1685019e029803d06b226d45958ad100ce2b8c2428b2527762c7c1238d13217220cc41a85a10de2068445942898c8a07d41fd8ead24fa44e411783d1012a48f402483d103ea1914756927d080253c4357804305122cac568806715c612145538b1f08ae0d6415d85370a56344c58686df14890a26029803d07a249f420083070512108c1ac88a719d6119c5a1897b041b041461d802502c222f4043858b01e6238c47f87ff00ee083416e875303270fdc1ff819320c9108e029803d060e2a9454a8a931542388c2838737115625042dd840f113e2a72207c461109e3e0425942899dba0a2442a43fb902219b4342868900360fec04d918916563b74552843508e60b4473f43fb87a21a14344801b0c8a07d491e80490cda53c4117804310220fec76e885110aa1ee4144841d24fa10d441a8d531d0e0754734428988c210042598a9514ba2a4c1998d3d075a0a22200c4731cfe0c7425943fb808629d40338b25163e4d3c58b43e7a28a48a2125c24b225d0f3685e8b62871f112c02183d103ea0f32117c3c3045d0e2e12280e886d319140fa83d107360944756956a81ef246c31f80f6845f010c117836314ba0da4533838b0c7e18cc5308a631f920e3c5398cd518e629d21c7c91b097e0d8c52e834f12fa014c32d85df2322430441988370aee0bbc67f438b808608bc1b48a67147a010c1b18a5d18e63b74531866d1c710da648d836300860f440fa864506d249f4224838f02c235344df8a6486d30da41c543cd90860de625e82fd11f9092e48d80f781ee092a1b4c91b06c6010c408913914e629bc1bc836900e6154ca7f437986f229a21b4c4f106d10de60178a7521e229aa1b4c80503aa1c9400c8a44807f07d41e886d7007e259434585c5003649f4a54422f80860f44117836914d20f34539839b1d9208a47558378879b0da40218a6914d629940178a75077743c4537438b808629921bcca6d1a5e29ba1b4c043045e0f44408839b073a092407980e914de29ac1b481d514c90da627886f70e4a51ec8998a6d209e2e3a191ca6f12ce29d484b8b42845f2fa4117927d0086112c539841d102213ec5308835106e1dec32d8a6514ce07540fa85c50c8a161c36a853b0d064bba117c043089629cc20e8a69173e20d201ec03d13c907ae406843506c61014997885a807f1a3c0f5403d93da00f411789f8807b00f401f95108023031c31c888300210c5e1ad8e4485a7014c69e81150a0e215418c83a9187105fe4998a8082eb0b4c165817f02ea155403b430d8cc63caa0bcc10f07660ed43fe81c51a5502963dd87ee814717c427f84f722521ec203ec747049e0e6c402807b9912246a03cc41500af05e403b4055910e3a42029ca2d00f201ec02a807d00a6015c38d80a3014a1fd43e1851c85b313bc2f442939d8a20ca130d68722f9092e27785ee8247214c42881c50246276450c8b3a824719e456940bba18e0ce2033c0670176048c12588050dea1bf4586826105b62a9c0038a8f0126023c2ab948f0be2137c2434261947226d40338aa7024609e412586f5161a2c5c56880070dbe56ec130883517720b14213842511ea4df2130c24b0dea38ea125c067154e098409180bb05b6019c417829305b2092c688855724fa0b8c03b8691024e19440d7866d03ba07cc58083170d750b6605d829305b2048c1e782db105e004c05e8379255652bc2ab927d0746518c34880768527048c05d882f04820b6c48d8013017a0a4c9fb830c85270b6c48d8293088e1e4a186d4651e064aaa091c0bb00ce2a9c4178013165229d459280bd000e2a3c0ea830d06460da41e1812316190c8e16d891b002620bc05e8b250dbe1bd437e93f7161a0de4955832328be1a442ab807724fa518c11492d0864727ac1dc812382461ca2186cb1714ea1ee418686df19610c3603380bb002620bc05e8aa7000e2a3c9fb87e706460ca416d891b0aca155c93e838b060a3c0c186438b8026019c5538b25000e2a3c05d882f017a52449fb85650aae49f43f38329144e075458b82db04520e2c1dd8b0d05ca0c321ddc229164a30c458b438b8a1e50121c1c7f10a32169a1bcd48921fd0da63b8855724fa1dcc16d872705ca085c186c0770d22049ca8b42e58dea0fea171c91b0125082e4d386ba8177004c41780bd05c602ec32a86510abe1d94341891b261902ee03382e30026006441780bd05ca1edc3c980730aae193c2c293891a9a53b4336820b26060f440fa80ba85cb019c1718013105e02f4038830105ee111c17283cf061a0da46ce92cc86d3074c65592cc861b517c9c4838b0abe1d9404a932129110b9617e844723be4e240f686a485c7019c5538261800e2a3a033c013165220bc4da8a3900ce1dec00c8b0d04c220141b1836b151e157c419864f0caa10443bc8b25017a1ee492587ef060e15c458b96311ad2)) (q (ReplayFast.packedGroup 6 0x7fa105d28100ed07fe106927d07a20f941ce41dd8d2a1b420b9c0670c66036401780e1037e49f40908be90bea08bc02183d1025600840ff92170a0214ec0b981dd0dfa082c2e3420d823e1a6430c420b8b4a3aea0eed221016e3bba0b9c40113be33c2090c02f00ce18cc2fa822f00860f4409588110a0614440ea891b0396485c0cc8173024106fe07080d9102200bc03386330bea08bc02183d1025601d4445813d11fa10d40df85030a2206640e581d5242d072e07486f302c106fe03994dd0c310666029803d1db606641ac8b431dba119c05b897b0b3a002479b4199953a2a6c6c28a5c816f014c01e835916863b7423388a7233a25ec2ce8f37010e02e405b88ff0ffe38a41ff82e10ea504c63198e390c3204fc1ce412186c610d42888513003611cc84c8e7f059a03fa070c1e900ce00bc06c863307a22044445813d1c7233c4098851301c2048400d41318c6618640ea81470a8503861e8806701b207a4408802f01c204f43198e3903de07745f4812b0a22144c0ea801b060e04c4946839d0de649f430d84fb0f9d04c6029803d102202f49d78e7b0636546c394867706b2119c38e8d0324aa04c4860906f208904f603389df0cda00bc06c881111160f4409e843506c64cba09ec811005e4ebc05e40e1805e204444580bd17d218cc1e88151027e0754070866d13be07dc2818511123603a490b8edd0692048621a932e81c30754319861919e214440df80e9242e337a06cc0d900ce18cc02183d11022048464680e11c710486033844b0c66010c1e8881101e6038471c839b24d2212409e864f06023022070c82f027a026a06cc04300ce335406480d90896019c319804307a22044646839b02a204fc07085130a463c5c2d1853d0e421d2a070c0d907a2323409f844b073607a4021806719aa18cc354801b0c3221142818511093e12c410a80e90492085c91283310f72281206cd26507a2010c0338cd5089618cc09e80d9100a200c1b1891b1c72144430e811f0d523bec9e3858509e212cc17e87b281b3010c1e8813d0ef6112c646839b01e6305c114932322550326319880510060d8c1b2891b1c721444336861d023e1aa434080c901b22082033c06719aa019c5f480e10241051602f819904150496074839c824300bc5768121024904b618e85da824b00bc5788ad3005e16041b78ac1106e20cc12382dc8243014c2c0827706b2182c57888332172109c3ca812515823084090412580a6264455f812180c6249c14440e180860f440fa86451102038493e85c50cfd038647e80ef06f212dca1a83c70dad019e5f48053007a0834033822f00860f44095812d024204940a290e921aa388c070919d0b42072c5618acf1a0e19c468086610cbe1f4c4b680a12bb9072e029803d233a388c68985070b92308437886e91156231c49782a71139038686a90e90ffa30ac0e58ac301c22bfa0e5c7fd0ce230bc1d4860081c3014c01e835d06b61ff4711812b06de3084332824b08da0ea47008b3b0c06233c070833e828b088413083590396107421a883715490496092841d24fa10d42ab8145044220dc2a68260828b4f241ac84671dba0fe433681690ca504960928abf158608843388c7310aa4f24230836302e655d4aeb84150f7e03fc0a284ed13c504960e58125019a0e741d1836306ca246c08880190e61049640890e90a0e388c61085c90bc6137c2ba82d3069e0d649e48173062e04940ea80651bad0c5e183846d0632006c429866d0aba1ee45d687be824b014c01e835d06b6231c59d8317067e139409242d380a600f42838e23184217248ce8d1303c638044558b3b123a24bc2758fff0dc20a9e08a905c8397072c130c03d00a625ec8ce826115aa2bfc4cc85070e6e20dc41995bd25cd0986029803d233a25ec7e68e01118e2cec48e88d904c226445318ae11a060a242e68ff702323b1a144c5df2322078c2bb84ea84c3014c01e919d12f63f34700891d1a2646c42e48c211a6a19c4263914b05a613aa110cabf15862b3c7118671044104860218121027b112c75580811d91048601e820d00ce112c09683d102422b6c56489a51d2a2be463985c9022e19c454f8363191a03cc93482d316090486029803d008608bc1068067089604b4095813d024221243bd824b08da11bc13087bd05122b0c5338ad50a0e0e0c3f7893b0ae216ea144c7bd234d098656e8afb264a2b2c28386590cba2772125ce99262904f6029803d0ff21ff4248935512f64674683918f0f7a3a647c48abf115611849a185cb127239fc1598cc28243019c106812d07a204840668c8d069e0d8c3ff8e870dd24ca2090c5e102422b2c6838abe825b20440218485049604b41448b1e825b112c1e8812d0a5232341d1836306ca246c1308731022104b6096813c85132c9402194c88497204405e4221807a0c646ed8220841b019c0218347088e083431f824a841b111c1e882771e4e083417882f907460a9c066858105110d1e03380431e4e083421a8363068e11cc303420d9e3e0f44106844b1e4e0d8c8768c8d01e62bcc4248c1710aa33a46cb42898bc22b02106c811111602f476e885508c212d421a8a9680cf08bc02181f500ce0aec14480750b8a115c33686ad068e53c41e8820d086a12cc2308f3c85bb014c61083e68577221c1c742898c8a49f412580670d5e) (ReplayFast.packedGroup 6 0xf402988bc810f00f402980868283014c454413f80a622fa031c05300c504f602988ba8263014c5b1412580a632ca090c03d1129040e01e80531d5103ee029803d117103be0298b90819f202c08188091006200406784cf1c2e18e407792cf2a16060c07d82ab06060c0417b841302421354815864b01824b7c11341219c2e05bc195953309de03fa07dc80b0206033c70b80ef259e18e426789ef0c9603ec0d2902b2526423406040fb819e004409040ef819e0044404801301de03ec29293d481f703bc067880b27ee040c31c8e17099e00444048803100203ec399812505b6187c047855700ee09141118fa6824b20242c2807706060c0438b83d3210903ee07780cf10164fdc0818e17099e004440480131006200460182b503664d0400d82d121de03ec2c280770606084caeb8b69065e27da07dc80b27ee040c9a0801b05a2133c00888091006200416d861f2552483451287730aae03ec17f8223018103be4059009020503a6079881e819f03a440581030c7a310407788090026033c074880b02064024090c80927aa004a067ce83019e0382074c809002603c44058103201203bc0ab831b0ce203a49d7411d878229ac1dd8a6881e72abc2548aaa81df2024009880b038e040c804831b12c6055a074c80b0206202440080e900ea155c32a927b0c3e2cdc76c85ad0b0a2eb42f88b3f018103a6404880b10062004b14847308ea006c75d855d2999033e2228803019d03868d4807681b3163c8a340c983a616c2007cb17161a1b840074067879e01f2024cb43152d00fe1e88067009207d43198be9102200fc34181d51d5a38e493e80e1024213341ce81410a821164a76403f8092019c0648435007e22041b181f50c6603a42e286d501b22bca074c0490576019c1e880c9086a00fc440836303ea010cb458af301b2115c2da80e901de214c38e8aed113e126a077c40f109e16fc58340e986c610d41e8885508c2082c151841281b319b4347868b296a215400d82d1195103260338049057618cc2fa822f008604ac064927d01b203a4070803f11022bcca8d81992b82229a01fc633007d03a631986c9007d03863198e3906d10366033804903ea2f145768a9715e63dd457440c98092019c0fa86330b8a2f1436a866d275e2bca024cbe901b20384205806707a20124064851101dd03261e880490e2e0e8c06480670c6618740a080e901df246c1cd40e989da14f42bd811c8093032403a80d900ce2fa4319822f00860f44408804904aa13ec07485110dee13742bd85550a7a03bc5ec839d0c3a1fac1a78105029a501c1d9933d04ce0c8a077c151028203bc30e880d111503a648d8124809308a4064806717d20364117804307a20d941248217043603a407980490c1e201a024c66d0c66204402481310e9615040a8813c8263137c2c2857d0eee4c8c773870f289e2142024c80d10b611e402440f386ca4e42024c8110c661d2c0ee81f7096601241999657051629bc5398c3114d103a61b283d1073a086c10b824906ca019c67d83650042032403980e100ce2fa4117804301d2007420c88110c6617d409581990a0618640a0874b147503a631985f50256047c38886190a060662064c0e100ce18cc1e8817301d204fc09880c903d21aa478b814702a22f6430e40c9826204fc03380e102e603a431983d10192058430e80f310061c5c03b82f905e6091425981cb03b206240c586a8819304c409f806701c205cc0748be90c66010c1e8811f0d523c5c2d181410a760e8c0648077036a06bc90b84f128cd03261e883a301c2019c021807105f20bcc4c184b30192062e20c93c6826304fc06c806701c205cc0748be90c660f4471c81310c32047c1ce839b2ad603cc0a0822905e60c0412882f913061504259841909be116424592fb26463b9c3879456827f019c070817301d20364319822f00860f4440885030a22144c0c5818f03de01dc09f861b17b20e2c38b413f827e1bcc12283a2831f20442fa83d10256072c90b8199031e047c00d847322bd063e0b0861b01e64d8438b418b87a21aa40f481d922bd03a63198be907a220340c7869f10b61a840df81ef00ee171c0ee85110c22246c22d818b03fe05440748545242e14020ffc91b074609144bf41dd8c6618740a381f6837f216c23c869f0c662fa402183d109660d042e3807701e605841d186110a7606d490b84f1039506d65b98254831f20343198be900860f446d48591036a186c28986f30036485c23c85010b8e15140a384b3068230cc43a417381c2019c117804307a220440b981ef00ee07fc0ee880d03de01dc02183d110221a7c42d834108f212d443085c7031e144428d874b123606fa0c7c34107a207bc319818f0c3a0bcc1808251048a04140a3898306621bcc29e8b4504ba137c59c83b306b24e8a0ffc1e901c20364033863300860f4440880bd1116077433686a910aa144c230818f05f212d20eec6331c7204c428d874b037f0d846e0418f87461c5c09f861c82f7260c30e417381c20364033863300860f4440881731c720e6cab582510e9505ce1e888110cda04f4406885b0d4211e4259834100ee03cc0d7874b0a0a1a9c0c781ca827b204405e888b02f62152070c81103aa019c31980e1027a38e2070c3d101c206fc93e80670c66048410681730396077400d8401027a))) (q (q (ReplayFast.packedGroup 6 0x11d698781e521e24ca2234c8ed02e5118e0c488ea872b035c06f839488bf2be456d845b8ce2111c0094457870614fc4a54447805e07aa21fc3d11fa510ce48b9189219e4c4c1b18f390f422d2c3d38f0b01f2024c24c898b19d2489205aceab02fa02d489143c98c520d9c48b9189219e4c4c314843307922a5a219c43307e23aac86d8bd48867245c8c4907c87e303d414b43c9914a4574755855717a90c861e48db6852f0f6c29c425b8cd6055a0f5caad015a07ac57888771e72096c532844715ce02b40f58af119aa28a453f41eb95da02b4062844715ce20bc3c78321015a2ab4576825b14ca111c57381eb14fe45cc57441eb8c7a5692064c3d310fe03141c18bff080a07ac0648846815b02b45728383052e0fc45038aac852f0a5c009825b03850fc614b825b0026070c12d83f0852f0a5c578844715ce2bb421f80128747281c1d14297815a2b9412d8a65088e2b9c576829729a6288c53f40ad815a2bb20a4c3831dfd02b6009844715ce052405643d78f9205ca0a4c14915820e0c4088aad110a0f5c0d984331bfa312a219c6af04b641f20a4c1490866453455644338026052412d81c3155a0f5e40884328293111c57385d50d5e2bc42c0814884b72ab412d838307ba1d24834425b87ae096c246858084b7096c56083d7955a0f741c188111bfa393212dc25b14920e0cb27425b8706115c53f825b15e20f5c5728883189d0f5e22b8a7f07ae116c22f86af04b62bc422b8a7f070617d478f8877189d117e22b8a7f04b62bc41c18c4f10ee221447c801288b73004569425b888e096a22bccad15a630041ee8aac888f0e0c2238aad110a22248048ac10b02115c22d83dd1cfa29fc9988c0110b1116e2238aad201221fc01d44578366111c556887f1ef2004a223caad088e0e0c8048f5b1ee21d0c13b8a4915a628cc53f835108ae3d5c5758e1515d1115e56080c513cd111e1c18c15071510ce5da8aee88473a64575440f86c645021d4c7fd0751102e2f584ff01250f061e08b528813221479f440397920582200c063124d0fee1c1891887f324c409243f786120c021f2c08f0bd90d9e4528b4a85e313dc1b5415f8de6057a16bc1511fd5075e0eb8c9c83bf29fc9128a96800b00140ecc7c3129e2142002cd3103b2227c0e2814d127205cc3e189d718aa20d441981a105c215ac09880050a9107663e187f1061220ea0ead0c70fe1056611984291ae903b612081e0813706840e9409593462c0a032c0950306019401080ed01360d8c5c0896e813703b40c18159105e071c04d865082b303b4017934102b2060c0d88cb515762af44288ab514f22abc4c480fa82b3060c0ac8650839b2c6c1df8a8682b303b423a89e100ca00840c181cd1e4a077c2a985f10bd20b5c93094b300e20bc46ae81590965008e3c3802281db263c03240cf961a493458b406583061944032836b03b2075c0678f2480cb0dac04b91c703b23c942b180730306153c9678e670be217a4076841d00ca060c4f08c252a8903b631f8dc680cb060c04b83e500ca0dac076841b1002194479281d7019e158c2a7857f042e5a12067c183082a445c2ab939f0d3a01da032c0cf00ca0b6a067c4f70dee008406783e5030602544b7836303aa0b5c32841d583aa4d7216bc021012a0b5c79285f122fe154c92e81ad24c2117a067c183012a033c7fc83670ca23c940ec83e70be203b42a9855f00ee0b5c0d6917e81db3fe4076854e87cf13dc07692ce86cf033c0c1836709ee0dac07693b5222d0d9e0678ff903060f9488b880506c64d743a295510e5a0c0c1b343e583062e021f0c3bf06f90f3621d8ab8877718149e042b79e420adc53842238ff60f0c020822318e205821d4d1590c050e0e40480cf10160e0c78f801315d2319c576438ba01200ea1c1c0cf07160e0c8c48c9b0f824c8c29289bb15d10e0e1d482790706033c40483e087530e2c067852514c90e8e2928408872b0624092438f82a204921c1c3830717033c556438994d643c4534438389b2033c404801320120e0c1c48af08707033c57443738666498425a405380a60dca06ac05323d900f601e805301a90de60298f3280db014c01e806c86d3014c884410d807a014c086436180a61e2a012c03d00a600921a4c03d00a6100a045c03d00a6022a1a3c053007a1c7a0aac05302a90d0601e80530d3504e6029813884b3014c12c433f807a165a020c03d00a6010219dc03d00a64542140c053007a0a02198c053092d008e0298022865f014c01e8d1e8647014c9be4211807a014c108431d80a6179a18bc03d11450c3e029963e8603014c5b042ff80a659f217ec03d25890be6029803d061d0bce01e80530d7900ce029803285bb014c89e42d380a63502166c03d06750aee029803d16d90a9e029803d193d0a96029803d25ad0a8e01e9174851300f402992ba850700f40298f8a84c3014c914424b80a6488a117c03d0729088e01e86488443014c152421b80a6431210ac0531371084e01e8ff6841b00f47b7420b807a3ffa0ffc053007a0a0a0fbc03d00a63f5a0eec053007a3f6a0e9c05320b1072e01e80532089028601e80a0837f00f402984e0836b00f48434199807a014c79b418f807a22620c5c03d1139062601e8b5a82e700f40298b3a82c300f402988c682a3014c01e8e00829b00f402988aa828f) (ReplayFast.packedGroup 6 0x10ac13d83111d160fe6098822f0fdd09ee3ab87590dde15ac2ca83f90a910896575877f08f2079c579888104f6249475c841d08262ba415986928387079c53f81c315e2089423e86cf15e613042da8ae921e21f0c57387ef0ef61dfc57586f50ee2167c2bd856120560464560447d95d2089457981c315e2079c2468a970b6a11e487887c315ce1fbc3fa877b0efe0ccc57586f50ee21dcc2bd82cb24c225c403b422583d62bbc0e18af10b6a11e40f38a7f1102271401c8a9708fa554c5748e1915d5070e23c88870386326c43991890d861b2c8cd913908fe25120e1c1e714fe07ac57783bf08f21abc57982250386128421d848a8943221c2da84cf097207cc03b884b0f521eb45758a2b1a9e2b9a0e1c5b5110e070c64984c6838716d40e1834317aa128426942258b6a070c443847903ea0f6c25d8171096e0d0c1a285830af610ec54b82251f122baa0e1c1e703d6221c23c81c30876326c263952082e3221c5ea866f096a07cc0b844d3910e16d423c80750b82160c2bd84cf003610ec0f68225097628ac7c0447988f207ee579846103f5108e039884b1696108a267c583109511ee23986b688f311dc23d8479152e006c26785c308f20f1c4408e0d0db1133e0f58aef03ce29fc01c8af0898f2b9c1998aed0fee1dec3c7884b15e112a62468a9683cf2bb40f38ae88947253c15d41e783d62bbc0f38af3098e227c3e18851038a43c457386af132a38dc7ba8a971cfa2994020826703e3099415d41e7899e2b9c2518aeb03ce2a5c1608ad3080a2ba20f3c4a315d607c43748ae8836f06dc0f341f1898e128c575899515d21dfc05287bb106632c42b8883521721fc40f881a10601128e2678ae70952128c54b44cf898e1abc5748c310dc213043c789951b0620d41f782eb040e026a266ccd515e5130e3be86e30f7a353c66488170eae3a6469880590ade130c2a4831111ee08ba263c44d15e1122e54b81eb15de122c1ac919c898b325c0a8831c898307ac2608aee897f1b8448f8346891f07ac57783bf14fd0dee0038a9686e30fbc04d42d38ae2026a160c80d06510a068788af30dc22b940f58aef083a26541608a7f25a208a469386350502292424783c5007a2a5c10d835902a211944c9403d949207ac5778aad078a0d8c0f08bff074229948f58cb103621ee401e8b8706490b06370870d0dc22b9421482d2837f1b848188ae682332ba41a8891503d62bbc5798351233a230c7d485d5132a046413582c102e60dc47ea81be858326540f58aef15e60b041a8919d1f521f5c02c8aed048e0c043fa4119932a07ac5778af306a246744618fa9104609942ea815102e6051c092837111b61cdc4198fd50aee372c08c42c186a246744618fa9000e17540ac82671bb209940b988ed06e20b047ea9565037d0a060f584bf15dd081e3c782c5132a131453f842b06f608dc1a885e10502081c4d744c5955a0bac0f58aef0f1e0b144ca836f007e29243b0830d024a0b741ac87ff0e0e0a8c068c0d10bc513061df83c514fe292425fc03f155912c669c8518895300bc0f58aef132a2134037816515a6200c0348359073e28f4a06822388ca326402087c504450e7e017884d079e17ac127840b073e137c56084851fc1128e23b88811cfa10d420782d1025a27144b584a2880b00bc42686e90f7612a46588a7f1cfa28f2194c02f109a2a5c23b90eb15a601a44408165080a21bc57583c70652103c53f84a9805e1ba4426835102b6385456088b72061126e24d802f15ca2ab424fcc9b15e1126e5808abd19362caa24bc1c51a7911d66158737071d09c633682711e3d01ee1e7807a86271be418944018bd217b427c87e500ed002e5e5800b06d6175a178c91b03510b6e178886a816b1dec899883501f244b2005c0b5107e0b6a000c00b000210021b8c9951582198c098428b92d21fba103c6650cc6178c1c0837f10f2081c21489870279081656087d503d62bbc56080dd132a178c23a80dd0bc2199433183cb205204f4490812505160dfc870820503110a2e06e83cb0bc2198c2f183710ffe21e42754027804e00ac14543c382a204941e18d04891b02ac53f448b94922a5c1e28b5308ce0d64643802480f7093c03d91f484f7200c13d4487810e241a23ac35103c5117e1c18749111e209201ac65f00690f9e2e880ee865b00ec0628013105e40249ea432b8c720e0c70b83e720563fe407f4275831624d2080c1010de509ce139827506560cb47894401880213aa22bc5d50075111e56d8add14c64d3c56c4011802200c2056c18b11f500460628011015900c6018803a84c7098c1d7411187ba0442018c447006202b21c5c5bb00c62502088c3830c7a3932018c447070618f4018811112aa1d244ea409d8e3a32c2018c0310706385c1c587af013a20f455d438b80620e2c70b84ef09be133c1c1883926650e2e2928aba822329cc0188b0b088e2cac58a826718b62c8a01dc447018e02b2018c447006218c414a8aba8063111c8048ae10e860e0c01d958d14ae043c55d811100622bfa14ac383052a0e2a088c38322dd03ce37b84d30e4901161b28d368033006422384868033111c00990090032117c987401981e60e0c33680451e3e004c23a801912261bd422b81111a22201c0d985571236190c83e4487818e3c7a22fc84d1e3e117c3e0866d2515)) (q (ReplayFast.packedGroup 6 0x7ac57784c100fa2bac4ca80b51eea2b9c579880d15a60e7c532822316ed00f64ca804915e21304576803d152e42e401c8ae5218201f45758ae9016a2b9c0f38795026222bc3bd86f5100e246c0f68581009613c4396404b952e0d645768ae900722b94114824f14ca099c142828707661fb46f5804a83db246c03e8aeb0dea13dc39683910be1079e37a803915ca287c00e81a9123613dc2f8839101f244cc39640b5807202d20efc28124b500f6574804915e201f457584351b5e2b9c37090f1186207545798229158210fc01e41d5898200e4572878f1862081c2fe41c3845230c45734165886a0d8c1d0839d079e0952024ccd515e601f45758aed08962ba43e1804914ca099c926811981022b9a024caed19aa2bcc57487c302322b9c73e804882330f3c5768cd515e62ba43e186e100922ff4114870d01571dec63640a5886a0d8c417803907a24bb41ce8ac10b02351203ec07d15da1d341b784cd14563a647c48461152e077c1598bab15ce39f4532934f15d101f601c8ae515da1d34578877f1066196c492841d15d202949a78b8f13ae1634532814f079e01f40e1401d8156079c57880ab003a0464573816503aa2a5a0b2c4c103d62bbc055801d08c22ba437e824306b229fca0683b106ca09245328cfb1b1e0c9208cc4c103d62bbc055801d08c22ba437e86e102322a5c1218a7f06ca33ec569835919320ec453283250482363a08cc0ab03aa0072055c1fb003b02ac5738ae9003a2bc401c8aed016b1e3c92d8281106900760f38af315d22bb47ba8a971e263a7c9cf9491088a0072055c6fd03da046454b80ab14fe0d9412480b50f42086a05acaf1016a13f439640ab955a245c57880ab15d9046637e802103d62bbc74f939f083a069c899811909fe0594102872c83db07b454b8f131d3e4e7c0d39491003908167728a7e83db2bcc0f68af106ea081410dc2492bc613fc4db420580720c4c83e41ed95d200e4572899512ee2dc43c1815104362bb20f3c9171559075623b8aac83872b9c5758ec51dbd00e601c8aac8363070424b41858b96062a0b2d1e109fe1cb41cb85f081df0b64200407985b20f92037c2d10dea38fa01cc07915e600e4037866d18e901e6037866d15da00e43dc81e714fe1abc42688810d1a0f1c4328ad3060e1f7c5748aeb0dd243242848079108a2bc4003809f06522b9a03cc41d124a126c5738f9d0efa58c466489d7073215a449c8931121224ec19c87f280df2bb4574807915e600e43dc81e714fe26540b28ae7030a493462f809f15d601bc4e08ad3036256ac284835101de05d62e887fe813f58c47ce877d19921d543f886351a4e027c1cc4165807201e457981e714fe326c5788007152e2bb41608ad302ca1f743ef801b03da05d445b86370c8a0814524417580f22bcc44086d682cb01e45798ae915da1014575407983862bc457681650f2e1e5403c8ae915da00e43dc81e714fe265444f8851106e07142158131024a240c236822f02a21fd413282670175032e03a80730c764a4a03cc17503862bc40b2807903ce2bb43c78ae70efe2bac37a81d50f2a1e5c35789950196175431d81d32056064408c807525250466ae8839281972b040e18af1098221340f3811914fd01e60f58aef03ce29fc57684c10efe2bac3c78ae70dea07543ca87970d5e26545248079083a498441b80cb158212b43fe82048197175427f81d30e5a08a48b1407983d62bbc0f38a7f15da13043bf8aeb0f1e2b9c0ea80cb0f2a1e5c4ca8a4900f22b0450482051f52172c29780631062249c27585e480f3079c03c8a7e8197118406540798dea3a7c112827b09ee0e4c1b582cb00f109ee39685f10452033403f8c430701089603984ff0be2357403f80c3082907562548aec83874e040bac77b02ca2bc457680390f72079c53f817503e62d2c60b8aeb15ce3e746988e9914261fc44a781c50616121c05d41758ef60594578888715da00e43dc828a82e3118474c416595da00e43dc81e714fe20cc814883508560752091c91f057503ce4538c87020e03ba02bc351233900e6576803915e2015402b81e7091d015e0798aeb00722bc40f38a7f00ae299464d8f9d15cd015e0f38a7f152e0d4c0798aeb00722bc423c805715e6326c93c8ae715a64c8c6648d1319b2137c56088b70bd1015e09186af00ad048e0f38a7f152e0d4c079803915e2221c23c8171024605d40b2841d08ce108a0bac039093d05965758ae70dc61df4664837f0e1a137c17c90ab1581048e01c8af108f205c444381e714fe2bcc4e2884122720d0c2c2841d06fe12ec85581f5141103ce01c918915e1015e1dc83db091500e60f38a7f044a00e4579848d152e03cc814805681e713040c8842b106e20d47d4819f0ef61e3c560838515ce0b6c11486f512961cb42d9875e8073089423c81eb15de079c53f8881138a0594aa98039152d015e11281c308f2079c53f848d152e3c4c13d877b0f1e2b9c37a87710ee60b441fc8123106e107402b841506d603cc2ad8b3900361cb40f6955105420a7c259405785a20b2c0ba801b0aa240d402b4123932a1e5409886af1062074c71b81e714fe05cc2c487c90036048c3b6889b0c5e29221fcc1eb11862bba13dc833165a07564ca885110a63a2c0ea83f8844b079c53f899515d61dfc1128a2b205224946508e991a62) (q (ReplayFast.packedGroup 6 0x19401d40c7923638e428881d7178d019631e83831da601e200ccaab002a00bc009801908b6002c76e81b280332abc008c32d0021002e032800b003103161c183dd17e5002e06380c506de002c01d8639002a27242f640c7818a004422b832d06a20194005838312b6031c13b89b2818b0054074801108ae0524554882f018a004c19593d4829303a422b80c50026002c0a48a87150a29ec31c8f730e290526008882f018a0e0c1d140e980ca006600c80e900290066005814900ca00c400c800b02f652d400941e7842e0a620bdc065001621fc23b83fa82df11a415e40c981d6070a032c00b03ce03ac0f58065116a004a032c631176a05bc0f5803108ae01945658e7b158e298456280c922e629ea032c1eb00161ebc00a817b00ca002c1c181ed1c920bec34a89df086e0b0c23d841283db0e0c1b58c9d1d0905be0f5800b02de00520f5d0090075079e0a4803082f70e0c32094b107bd05260e38014801700ec1c18eff0292034c005414987063b3c1b1800b09de17c42f481a5104d03ae017801481b7448c00a400b8706036c00581491d9e0d8c0758763082e0c0c5b7817b09e613dc3db417b8be217a40d6882681d70e0c77f800b01b6052400a80eb16b105261b5876b055103fe1658413082e20141b5942b16b2135c0bd40db80160e0c78980db002a03ae16882cb00ca49ec00d85a922860a342088ece81b7002c7898383002a036c402964306d5036e76780ff0835002e1c1800b081a052476780d381fe0052005c015005e0194069848900160c9c44980db23c1034e97e847a80170e0c77f800b006200bc99b86510caa157c075832d07063bfc0058065005e034c313845f07c608fa075c64101d5077e336801503be0e0c0fe81c683bf19b41e688490a4e19420eac1b31545028e3e380a28387004c59441bf845226da0dac2371f5e0c841be819d04b1028e2f880a309fe1c8caf141b18f8a3d8a0bac21506ae05d20cccddb179a04920cbd255053902de61d8359016e00240cc41198ff2462a046c2bf032501f626f925a807b0d5c0c54015955a00545744039836a0de435f401d84de064a00ac1eb15de00f453f803915ca265400e8af100fa10ec0cb8ac1002a118423b847b15e616241a883bf20fe0ebc575826b04da023433b824b2c8e07dc90e8118811b11841a64015803a2bc40468197158201f421d803d14fe0054401880d15e62bb43e1885115e61f0c01c8ae508260acc4ca86770cea06c40df873b04da092c0b9830f023106fe370811883632bac37481b0802b0074578803915ca065c560807d007a29fc4ca8aed002a2bac37487bb2396164c5798d3116e219dc1a881b984961ffa00ac19715da0074578808d00fa10ec01e8a7f002a2bcc6338af315da046433687c3158200e457281eb15de318428186170c4218cc0828a4914120f2c09b86b30d6a44848c287ee83632bcc01c8ae50cea2bac3e688530ada1d7423891cb062a13242a488f704410236569801d15e201f401c8ae5011a2baca5d859315e5023601c8aed00fa0074578808d0b262bcc78f834c811b065c5608ad300722b9411d8277003a2bc403e843b07da00f453f89950362040c0468af310f62f4c573924d061e0c540b9408d909a02320cbc01d15e201f4576859315e61f0c01e8a7f00722b940468625113e21440e2867506a211b40b08bc9037e267c39c41798e761cfc375850a81630f64108401590f62034657966d002901f603e8aeb152e007457889171eee2bca046caf300723c7c633407d80fa2b9c370803d14fe2bb43dd809e80fb01f400e93f315e101f600e8af1007a29fc54b835300722b94579907d0e8e023457587cd0dd21ffc39c8ea70f0625dc5b884032b69007601e8a7f06f60074576404988521e5c2fe401d80722b9401e8a7f003a2b04417858100923ea44ca8a1f048e40a40988125009601f473a820c80fb1ffc2f086ed0dd60e52025c7c505e501260dc8836803b00f453f8351007a29fc260801d0096012441a878f206e2b9a024c03d14fe00e4814807d0f8a2b944ca80490f2a20c40584049807a29fc2608279009205e457386f50e8e087a0bcc03903bd02c609882f280fb00e46de8ae48097007413c8049007a29fc01c8ae5009602948148dbd00f902962dc908e80fb13044ca830106120c2c115404b8fe21dec3c78ae70dea129a024c03d14fe00e4572899515d62d7c3dd803529d240a46de83f6803b0fb453281eb15de00f453f84c100722b944ca8351269e099c8b98159075e0ecc5758ae70382007437a81031cea32c4375889705121dec3ca813d031602bc05884f72b1100f601c8ae503d62bbc4ca84c115d200f402583ed15da02949768a4900922994133807d101a2bcc61b8b710f86319c658873f008e1fec40d8145820e0a0a03ec267149200e457281eb15de26545698325028a01040bc810280930294576804b007a200c574804915e201f4575840b038607820a2cb79076a1fec3fe835b06ba0ea4136819704290296576804b07da00f4574804915e207ac57784c100722b944ca8ac10b0207545738e7d14ca099c0a2880d15a609dc05280411d7a065c08183b4828b099c57881eb15de00e4572899515e630dc5b88e3718ce20dc12383c3008e581a05ac2ef121624ec0a2842c80972bb454b8359009200f44018ae915e2) (ReplayFast.packedGroup 6 0x150c78b8e9b0b3e09021e6c77b1a06044208dc3cd077e204c0b8877b04560894145826f02361e846818a8c8237204c11583cd03de23441df82570ef65a74227811b066645c454243cd91a20efc12b8c1722662a340058005150905c612b822504560ee41e68813077e234454081f507ba18ec309913300164a4c1a2830302e212ca1eec3cd077e2a041ee83b700150f7e41a824707be1fc21eec26f079a0efc11582251502326c546881303ea095c468898104f21d343de969d07ba01dc2b38ca10cca2494a7483df9c6e0b9c18043dd84ae1ef4112822b07720d141818dc2879b075c1ee83cc863f0c7c3aa43cd84ae44cc3e0822b018a0ef405f81f5044a0ee41ef8075068a0f3442943df80ee15fc1da43dd83ae08ac039807119360edc3da43d3853609221e6c46108ce12cc93081d4878f0204124815517a90f0e03b83bb82fa0af21dbc29b076b0a7c12443b1a52603d489b43a9886e10e494943a38cee19d442787f505d2431c1cfc48700b90e4e0aa8248814f113c05343918f861ce43ff8c670b9617242e685990cee09a21c1c20d0bc50b4e4098633044a013c11583b90e8e044c86f80890a06006c1a19077055d04066bf810084ff18cc0b38e9b002a1164670853c82370ee4112822b1026013c3a384d1023506c644386dc80070dbc0518003219641f40d8827f017a52d409c932d000a079213fc77b04fe07ec9d9427fa96a07ec460413996221dfc58a400381460e0c02884fd0baa000c3578637193609fc09c8b1713422c445358b15287a20d419b87ef05a620ca09cc6e902721ce4281853d0b6a1fbc3b4427f934a2c7c56d8b0f14da50f40204003800606c658f8adb12c62be2001c003162e2c449948e1280070efc00181398f9a0dea001c9790dd20dbc1c88b0114ea2c945718a590362417c39d95ab0fe24b4c001827f02710e0e032816b21960e740e1431382f62112051c3132066028c27e87470e5608a459980cd2166432c602839e862741b43a384fd01462ccc409906d0e8e13f40518b330725028e1c1906d01460e541c1831320661bdc3f28c17109210743a384fd0e5e08a405180cd2166432c1c2839f81d60e5e5428a87151e29f4a5d8a80870741b41c180eb219640cc03f8396873b03c4a5d81d6872f02f41a994b4872b204c1c9c0c5077a02fa1c8c27129690e260a182231a610e0e3a384fd16661f1c2f8437b876e2c921bcc47b08290dd606982bc86bf19b412442fd86be0bf21b6c2a106cb0a7c00d435d83060a8415e40ad8ff217342e582490a8e1d74889820901590d6e236815086a719b415e432b865603221a6cb4303a90cae19582f302210cf66ec81ea86771be470843118566103a0b7c31102dd0cae0d9877b14360caa196c065028605ac9a781ea865705ac194c143064f3e240ea41e781fa079a192d63300890c8e68380f0863f151c12441e7912642640f3430f8cba152a184c24928a2005217fcf931bfe4bd415e42fb8c7e3102179c16b0efe050a134c50b125624bc0c7826902990b963a3872e85b71c94396874713a502ee3f885730fe9017605d833c80b7017402d42d98ce20c7a063c625018d00163bf8004858301c4a8440158caa005215ec6510029049e0938014856f156400a417782ee00520bec17d0029060e0c180148553154c00a42a18d12005214fc68500290a7634180148537157400a42998abe00520aac5570029016e02d8154804f009c17f4057877e015a131c46d04c503dea518142818f03dc063414b8c6e052a086c0290729000e001810c82271d1c0894295805a0cea146c02b06450a2e31f83f085131d1cb2d428788e6350a140c7a505c909ee46b80f084ef50b401d426fab3603a212bd3a70385095664281c68493193c00a424393be0052120c657002908fe6668b22847703e447941cd878a293a005c00b039908ae0059398844b002c15b422380160eea10fc00b0c0902f600580bc80a7002c029421b80163c02007c00b001d085e0058fe28423002c99d420780164f7a102c00b28b907f6005931e83f7002c98941ed801622320f5c00b14e1075e0058afc838f002c4d641b380162ae20bdc00b112105ae0058b1a8293002c1f4414380162c8208ec00b111504460058b2681e3002c56f40e980162b32062c00b151502fe0058a5480fb002c407406580162c4a01dc00b161100c654e8c5d153500be03e85e88033575c00a40138382040a008c6471579002e01d802f01d602fc1c1801100ca18f41b6900917d200c4063800b16222c0c3c7829b13e9002e009800b0366119c1ac8383002218f4032836d20122fa42498031003203144ab8388818b004c00581b308ce0d641c1801100ca18f41b6900917d2124c00c895714dd019600c863d00ca004414a8c0300260314008800b07d606ca062c01100164d7c0d9406580ca004205fc0eb0c7a02fc008829502ad02fe00890cf018a111a017c02f01d6004431e80bf00160f4c1ee81b320e6004a05fc0110706276c6f1882917e6222418d402f805e00441c183df081200c40a186af00161d249988c7926c500be0088019005e01960788014805f40240758031001606cc0098493021e047445340198222004600c80eb005e004400581b320fa00ec00880be805f2acc00a80650022002c0d98383005e05ac0e38bd1047e0ee41c6825680cb))))) (q (q (q (ReplayFast.packedGroup 6 0x137c3368fc326f10ade15b83b486bf0d7c7e143959c6248921b2c45108a6052a1a2cecf10720e821a1c84d1d0509fe13f807f002a0af42be92b484ff17b42f886c50afa092213bc7b300ee17b40d688488363399c1b2410197aa032c31d888703ea06c42c188408197032c0808bd510aa214c336824902aa50f2080c10110a909be00a8ba3082d06364248eab0f4e05f406d85a9053211ec0c641018cda04020d2c1e51d322b6a080c2bd2ac63aac0d288f326d9032e426817b181a023e42088450606092415e8b9d146d022648d9273011d003640286fd0df62072005c0cb0192032c13f884d0422032c006800b04fe04440a18395044a08ac1dc80a304de34c43a3804f0112088c0fa8645247a01947ba83e88113493c0eb81f507ba0402006c0cb04fe04441ca8225009e003411583b9068a19b404482770e8e1bd4631826f0cb6075c12b81f50c8a1a1c9bf82bc84ef032c13f884d04210226065827f0222050c0448d8304ed02261a2827f019600341ca822504561bd43a38c63051204440a1884d009e03141dc80650f8636340ea885308c2095c08e82230c660d0c0f7811300ee02241bbc1552a290d0e25b843906850d16065814318ce019213fc22b001a09fc9a24339900a1bec069841884ff08ac13f8073019608941ca800d06720ee41bb834504450dde065822b04fe0e54006887b067207ec10d4345a1b60d0c2558848868718cc0278cfd07990ce6443895312ca17145ea41418cba19642188141121d0b4e32c87810bc909fe006884084f738dc428822f10a509d61a28437059614ca12bc6f503ea0edc23d8257086e477212bc1f5040e055493080e700ed081ea57801b05420922041c903129a0ce404180850cf9077eae0873e823f1f2c1eb40cb81960efc0758a8f001a08ac54288d1201a047c13b8c0321e210741df8c5b18c20f647ba83a500b610bc42b890b0b3205444a986771501047e11283950456081c08f807705160efc0ef8a8d040e047c03b819101d62a3c468900d150a032c4c0826f048e3dd41308d4905b9077e0ef800b0196093620e8080823f0efc0758a8f201a2a14126811f0015093637a83bf01d62a3c468900d150a032c20e89811cea3dd4737885314ee11841d2846f1d3e1cec39f826502c21bac281818b015e13d42aa84dc840f08941df80eb151e4034065841d001a08ac1a2824d060a077c00582cb1cf1077e1df80eb151e4034542811f823e472a05ac14d12ba054432d8d0305de02d43ce90c102cf028492a411f874a214a065c3bf01d62a3c806811f072a059c31d822b03ea0efc0758a8f001a0ee45a18a7703be2a3442888530cda118436a85b511a21fd44cb833304ee12cc065926082cf0efc0758a8f001a08ac5a18a7702ce286c5464167877e08940758a8f150209e441b885310a21ac41d18a88823f0efc0758a8f201a00341df8167151a047c0758a8f168607ec53b411f877e059c54680eb151e0034115811f168629dc0efc43b12a5047e11583bf02ce2a34075811e82cf0efc0758a8f11a209bc4c088370cc619940b38a7d0b9230ac41a8e371c461e5c1c74167872a08ac1df8167150207d4317829d0daa16d413788370cca198c11283bf01d62a3c468898104f220d471b8797060240343fa41718a0e388c0b94167a29209ba08dc46d08de072a006c39501d608940b3811b045600343228171231208420b8c1f502e21eba006c25702ce050c062811b04ee003400582171aa21dec0ef80e90c7e2cc20efc1c70b9a172c03281d924b61c3440b823104ea0e62006c22b044a046c13b816704ae077c1dc8b4b001a0a2c0f7804f01ce081c31983cd04fe4dfc30882bc840f07540eb8c7301e107a60f780e683bf075c08880c5038e1dec87d88351a063f9c6de806306ee249c715416782360efc0758c0311a2059c0ef800a82e3221c0b887b30b0606c20efc3bf01d62a3c08d82771d320e9462d8a8482cf0efc1158b4b001a07bc0b380e714ed059e075907481cf05f43cc81af01ce0a6400a411fa312402a08dc1df077e03ac547900d044a046c13780a3023609bc0ef8813044a08ac14591328237077c1df8981044a03ac547877b04f2046c89987a111a206441ef8a8c823708943a381df077e08942ea8813023608ac1dc811f04f604040f481ef05a62a1208fc1df045608944098289009e0efc0758a8f001623446838a810c8a217464d87b4820318cc02783cd023e059c00d8101035a13420efc0eb018a0ef405f811b0ef6089411583b903be0fac08e83e503d207bc00d91330686044441a8207083a11ec25a43e583be03ac1f5811d0222050c12b80c50236089411583b907e20d0c00d83f7096e0f9423381d508724984899857f00160d7c69843e59d3221540b5866d07ca44ca1fbc77b08f612bc0ea43f1897a12ec181846108f6215422e866d034f069c15e43eb83be044406283bd017e046c3bd822504560ee40fa83eb00360d0c003883503aa107423984b287d7077c08880c5000e0fa61ae81d487cb05dc15e43e3800e07520efc0eb04ae1e8400587c103be050a08fc11f0799077e7c4885103be07521e6c633080d0c8e027874719ed046e075811a82e30d14181960c8237089411583b904ae05c408d8143018a0ef405f874720da09bc1e687a1182e002c0f7832307bb013c28986331cda) (ReplayFast.packedGroup 6 0x2a1c7c48a76805b2a14167900d0e76227c63381c50059015613b8055161a2c9458f877d040a2b44010823500162a3c9bc8d0b05f206ec89c4055840a4c8ca1e80ad18ee01545628b03160a41fc753873916be05be0e285990059015610280ad18ee1abc11a800b02de1ff47099563038a01541488115035905be11a932300aa39ca056d43d264605bc10289a915962c1c58c823500162a241a88f7b051e26bc40a82390b9633bc0c4931d021a049414e80ad084203da06bc82f01ae1b6c1bf82eb08610a9e5648a7b03924bca0d6ca9f0f7a1df471b81ac85232b244cd8e98851f3fc4583405580aa00820b7c02123120814991816f090a08d42de416fa646081411a828f02de0a44562815b15ad0a4615383511bed05be541829102dd0a9e261934715910a4653d85c914f905be543900b183a29f46978ff11d322eac25889d104060fcc16f816e822b325c4bd84671dba2d0c4538025023e04542fc823084ef462401042699a623a6433684610492561c6044255856a520454d8d611a5d08d62268020840b00844438e912312210464d8845060630245ea830923ed0086075802083ef1b845b888150ffe05ee1098172806f1b8c3c482350e1900c610987fe805b092caf64021806e00840bd8f5700422af4018898915522abc55b8ab11f822acc015cc5b0dc2214c1d38390805300b4014802b245e26020e8c255130106ae6108990815702ac6644037806e54e2055c399102d00de010817b24b200840bd80310156057c3b78036815700c43bd80ab006f0fb455e803707da2ac41158abd14f22ad455b8d0d047206020d3c17303ee084cb23417f83022be201bc0371595057e220884281eb402c0bf8850815700842208312813f4674153408f853a023a010c1b300420e340d38dad013e52540558b17281a29d2055ca79113e270a04fc1a7004236b404f80ab01ea1bd43d0862b00621d1c19d88490fa21c9420e8e1b08aa08a427890490356057c10281d1040e35d47ba8a8e840f2b1c54284ad149d07465658a89095a294a0afc04f02bd069e04f80ab04ee03d6a9c8021813e081c55e8021015617d4018943d156e26245548ab5156629e444f86e906a211bc70a89af0b96247c13487388043008404f40e18b8a13ec0e840ab957a038404f80ab29ca3bc43dc866d0dea1e843b987711092055417a81a700ed038604f82070157027c0188aa9157a3ee455a8aab0b9253940108a7906a23854559402186c6110407a8c6d082a42640109110806715d401940218f5630f499b80210ac6090204fcabd013e02acb418b4301c22a420dccaa113522e6c1ac897b037102ae55e80ab05210ace05d82b884ff05cc0a8813104b2139c92d40ab813e00c45548ab1155602ac559953114f107460aa8586836317dc0e840ab88820d8c6368eab0f5205f413f90990361027e55e809f156e0b5455a409f957a02ac55b8ab526462ac4a1e809e835b1fbc664805909ce0b5a0c0c81501c502ae05581ad287a2adc99185f50d5e00c41598ac9160a2c3c38587ef18c218d427381810b762f2449f42b39d32118491282b318aa2aca0d6c2f700621dbc0d6409f9566027c53c41ad87da06b213ec0c501e2056c07441ad957a09f456d8add15ae3edc0d68a7c84fb09f45548ab5156229e42e48ff11a1a0d5411c80e2806f00dc564427d96322b2c13e8b0685ef2af47dc8ab5156e2ac49d88461072909de3d08277044d0ae61c587f4854319ec08b8d3c84ff09240aa829924ba01dc1ba817d0f3109de0aa95e2840f1bd43d083b71092081c0aa925c81c30a7411382bd02aa05f4070427186b225ec012423184161ffa113c29d0491073e0be9268806f00dc5628a7b0dc606b638682390462038a0bbc1c50575052e1dd8c1681eb03d463640e39a623a643de894f038a0d92060d63301fa4442018c0eb00610266464812480632af4018809902f63d5c0d6403d86aa00f2018c0eb157a00c407194e0806309c485384ef0c4a17b407182c721b6052c04c82bd271201fc06087e302ee073c2c886fd05920c4c30c8803238a115428187b9044e09745a1803084e302641a180e381c62af20e8d0f902e9038e04c814b04ee09fc07186250572429a071c09904ee09c407181d084ff0bec92e831281c709540a5822b0baa0c644288531156a2ac437187d315560d4471187ff0b4205cc0b085d111962f240c7850d22d608c478480e3033a0df213bc17b179509c60a5831324ba13e41384253981207ea0d6d135011d03be2f484ef09f203bc03f81ac81eb05f460b409981d62af413f863b0296002c865809903a209dc6d6928f019a03d41298eaa84ef0bec1b3925e83a3052c53c409984fe18ec163827f0c760bec2f4925d04ee13bc42482f706d6074404c8dff06bd06b692e836b04ee446c42440ef80fe0a840d684431b8e03ba150ceab0f3201c4077427f85fe18dc0a585e90bda13bc03f8015057a0a6c33682a10036534413f836b21310bfe31b814b0bd20ae62f6807f05fd09fe92e827f173a449415c801486cb05bc5d5414b81d6052c220912906ca436c6b542c7858e17b21b2c365029703ac0a58eab01f243948a3817a829703ac0a5914706250bfe00a8f930579052e189863702960b1e18482ff0bd1052e63685170c6e01e407c814b0042246c03a82c703a202642b185e90492)) (q (ReplayFast.packedGroup 6 0x2bdc42886e9113e07142368122804f009c01482290061009e8068b43004d00c6005803101b636b2018c01d049a0df2014c01d0e8e1f42013c0db14ed008e5ea8eaa803b0084011803f003a009c550835900aa2bec014801d0062009c550846700460084080803680630154013801d056a2a841ac8afb004600841e4802995963b7433b81f6803b00740138030803b008c010803f004e008c02a800b1b5a00a40728061015602b400e8254815703e431482c680c302ac02a80230256009c0058dad00520394417806120fa4ea49fa8a5d14ee35d436686db1e5a591c036406180aa009c0058dad00520394055801d84f200a48c78e3712f605440b981611216237c5f2801d14ee018454940ab804e008c02a80cb08ce008402a83c900d723049d740278046008401f802700d6015457d80210876008c5448351006e2b2c61b81f6806f2c6402a8afb160e21243bd8b2f00423d842f4815d15b9009e0108023007e01ac0138b0500461b1c07a805515ea008401b81c9133a4c8c0ff403780422c1421d88490c7e17a4277836b04d1009e03580230256015401080d7007e0fb4010800b030e009c055828e804f002c1f685d5006e130c543918f004d035e0118021007e01ac011800b00aa0fb406b802101c60724055c029231e38dc61b8151029a05cc485893900c202ac54340e3804210ec02a80cb10921184713826f0c7e17a415584ef06d6561a06bcaf90c5a26f45408a131756342c10180e280d70154011806b01ad01fe03f8a5a81af2d2c0fd406b804210ec0f4406186a2205410996470ffe035c105402d807e0082013ce37105e0d444618237064205446ba819d121610c41738061004d00ae1218182804700ac011802d025206b402a8023005a00ac1538e870cee463c71b814d127202ac035402d804600ac0168a6f00b72a841ac84671b9100b6011802d00632a6c233889f160500b60158f0700aa008c016897902d2016c15c8b4319d6229c1ac846718e625dc05b811f070e041c531820b04be00c202dcf0702d225e42fa93af0cee19d416f805b192e3dd467588a706b2119c5a180b702e629ac12f8107042608c2016c02b1e0e0154011802d1c6e05a4065918f186e119c0b9898514ba29040a488c1152a3c2469589fb0b9e174407741498042112c11d8eaa805b3c1c6d6907d15322a6c4c28a7714ba29046b08c8709b6463c71b8151005a05ca011c02b01b606b406d802b00462c1407aca69269e2c0a011c02301b60084015806b1d321ef42308311175503be12f818e80d750f4991901c806f299c53688171992463c0a7402381b60fb40158f07004220bc0a4803713522c1c58c8a6f15123ec41d58237004500de015805501b6061c1f68f07004203bc14781d102fe19dc33a8037289e2c145268a8314d2214c06e833708da41ec0d3403780d6402c60e8a8725e2296c4ba8e370eaa1c343ab8037045a248a035c18114da01ac52840ef8056015406d8187004210ec07780f529b62124261877b14da294456d8faf0ce21fe4695407fa01a32c4542402d841606d2015c02b00aa01fc016817b160e2b2c5298afb1542119c1e2867516221b840dc417b80aa00ac016807f04f205a433b867502f60b5c02d8f75039905ee0b486750cee0b7c02d8c9702c2051c5f288e3003b3dd467588a706b2119c00e405b98ee2a6c5208a9d0f860f64926805b04960c3c13f4169a07e2a62016d3af0057008401583cf00fe036c0f3402b80aa01fc0e8802d00560a9c0b4943d16860bc20b4c291159500ae016807f00aa002c0e8802107da07240b481dd0cee19d4015800b160e2c645448a530dc60d4406e87ff00ae45ac0bd402b80aa002c03f802d07da00840e4816903ba19d4015900b15062a1c6a780ab11ee09ea015c05500fe002c01683ed004207240b481d1287a4c8c01581810d8e07fe1c88b0283031df4509818080572c140158b0e83bb0744005817f160e2c645448a5306a2273406e84ad190e357cb38885105d61f4c0ee417f83a2002c4178d3114a22a1c1a889cd095a357cb3882eb02820cfa0b4caf515f62be44de8a81142605fa016c05500fe002c0e880db1b5a03943a682d50cda19dc16f81f7005a05a415e41f7801607445838a891622015c0fb402d80aa002c0e88dad01ca0bc433a8677192e00b404388ff1686213c3e181ff07fe2c0c20f8815057d0bc654d8aa1153a1f0c01542df95960b5e5498f75158d0b5606d93ae859f0bac0a0418387a60af40c1801a83cf0084225836317fa079c64642b991824eda129cb431dba213c9b640e595ea2bec08a8a9881b7008421d88491d56036c14c829b0ece0dac23d91b880ff039403f82c70c4a03e602a82531d0d01fe072805501f201fc9d782538572230203fc6250bda4ebc03f835281f3008422583cf001a031c755807d01f23b4c35582f0818f008486d80931006031a072c05500420394219852104a650f45eb824881cb0154010800b03a206340fd80ef1c4e03d4167836b01ca0794a5a40e58ef609a457c8b0514a22b6c1a8897b021e208c3388f091a56214408f80e5099617440c742cf89de35742f840ef8c4a03bc2f6418d804210ec0c683bb1d550ae623380ca856b0794a5342a792e62a62147c2a7158901560108c9b00a908e60568a88837700842258d54835b2c642418b10815b) (q (ReplayFast.packedGroup 6 0x8c0a48222804700c4013804f0042003c00181c3086600da007c031004e12540188027009e0084225800f0006050c424816b0386008c05f803b001e07ac0ea82c707821894078403b86c609a2016c22d0509009e0108031089600b40408003009e070c0b58329000600b4018821f004e02b2016c0030076075410f81c3005a050a01dc0db01d6000c10b816b065600ec01881c302860c9c010844b06c61c3411490ed07360e8407e8c250932219c060815e806303ac0188003001e0cb201cc003018a003c0b581eb00763e740a14033a6460252018c0030062003e00180c90072003c0018021006605ac64d8003071100e600180390191013e001821e8073000c0a1803902d6003c078804f040a341c0eb404f8006019401c816b001e0e74001803b00ca1b84007823504f900e60018033019100de76e81d480672134001800f04ee088c06d821a801f003c06380030042003c1e78029043e050c0e1804303ce07547c4816a8053000c10f8028805b3dd4032400f801e0084443808e801f03ac0078003005a05ac00181c302860c9c00181c3028600cc030400f8006050c01d81c3005a05ac0eb800f01d2085c19580c50016019473781d91aa217342e58d31102a19dc02940338cda34c2007c003001d00c606d81fc805b000c014c1430386019406d801d9eea0752007c0650042436c5ea80030076429c42484df16e9000e0758003164a00a453a800f004200742258b17269e020458f4029801e0084019801c801f000c010801d089601540074023887e44bc10c8730801f21243bd800e803b000c5928023163e5324014800300462c7c00e8a8f164a00841ed8b1706f62d7c12e8747009e0ab41578229066640e46ba40298006008c58f8b25299201540018b01151e2964011801d0e022c944da827900522b4444d80dd0faa0bac58b837b1cea0b4c11e88eb11e20834b23813e8053008c051801c804700740018a8f06a2002c018401d80062c945868055003a2c7c3be800e803b000c5928b0d151e01541a8800b136a20bc00e812b00462b440148a7520fa08dc19090d106fa1b6c06f806c805301540018b0d003a008c5688b25151e0d440058b01136a008406d802915c602c458b4029954e38941a88b25161a2c044da8633162e003c90e83d90f22096401680cd005100b6602916b0e120e0a014c04f07b604ac0b18297020a353466282bd08ca19b401c402380060154010818d27660a2c17d8022803b01540018a59164a2c345478351001626d400e8ad1001e03741a09184803b000c5478b25161a01540058a5901b62a9c4508b0106a226d400e8ae31032119458b800f065e096200ec02121b605b40074003800600b400e402780420f44b4587ab03f5007601380030256007402a800b00522bec5448acb00ae016c57d8c37025607ec01b8c171f9a064405086bb0cda018202dcc37154248c42338c73016d00de544835115f626a40058021105e0fb421d81fb182e07bc0be81af019a03dc16783808053015402f907d00521c64010843b00b6009c02a805f20fa00a40058003003a20bc0fd8c17006e06440f7817d134a2a1c5368ac9035e0d44066837f070241ec119814108623f542f081851219017e01480270006007402a802100b6017c743866d0ce2029c31982bd04923a6c670829702260c8a053cadb1f122a5202fc00300420074027874707b600a40058055087649640fd8c1703de05f426881af019a00dc5438c0504520ac4156849d1c7a21c202dc029003a015405540379a6219b40a54029803a036c6d6800b00060154014907d14ee00c60408021083a2f541be84fb037d00a637a802105121d1c0534027800641b400e4003803a01540138a53000600a40188a89015a43da018c05515f62c6461b8acb13520074380889b0faa015cace82eb01ba20bc0a08ca51faa3f342f287f90b9605440b0814d121625640c589390862080c1cc805f0f3e1d6a014c003004e294c565801d00622a240148a6f01b6016a018c24d1135009e00e8055004e000c01880372b5202b6010844b0166079c1b18499082a05f460b81fa81572be41538d310cda052c0fd4037804200c42258081003900c601b80550006009c83e8031015619b400e80610e3102ae698817f159100de0188055004e4f4a018c003004e015483e801d0102036c20e86968007007424a801d00aa008401b803100060e5a01bc01d00aa00843d086f5006213f416d87731db20f1a013c01d0042009c019c44b00cd00a60dd891b0042112c96a802912be487a013c279003a1c0402a882f004e074405580ad006600dc33886770cea24cc56d8a47157e06942368f890f7a037444d87d502a2053417588eb1272050411e85e50de2080cabc875c806707445258a8115aa527c56180dd11361f54690914505d600ca056c0ab01460072055c055004e007401480db04a60ae2053c0a7010100a637a87a1094d009e00e8027005200c401b866d00c208e40138029006200dc336800b287a0074055822900c236b41488d5f16862902055c027005200c401b866d00160744a1e8279003a01846d682912ac60e8c2dc86b10e8e02ac393872f0dbe137c1c88a0f0bc902ae3bd8c170fe206441858e6106010186010843b039e0af201bc0211d0e3b740bf81c8806342cc00e4029804e17d402a8af90c5a) (ReplayFast.packedGroup 6 0x31c52793291c6e30dc19f865f0e3504060e88b1114a6079456e8b7106a2043c61b8d2b177a0f9c1d94035817a09e401488130bea00d44cc8f8715ee2bec428889f06a2071423680172052028609c8795094500d605e8279014207446de80352052463c0638e37186e0502063c7c3113e02942368138806b00a44098dbd03a2008c5888e6f16e20d4401a8c37163205cc06a80c702610356214883505da0f82063c5670cbe4984419877b0ae609d435c80770cda05f408040a1817a09e40e88007153a2a843e18e6f1b7a40a405281388053035401480eb012a0efc02f808306a2099c1d98105017a0394428873f0cda031c28185148053035409580eb017a00a44cc8f8715ee2bec533934d10a2227c02081c5006311b40f84029806240345428a8914b63404428889f04ce19dc33a846d00520582018c225014205243e18d0100610526535835104c6005c0ac8c37231e0506861871a80631f0c44f88510cee19d46de9029014a074401881ca8143089458889a914de0d44133940d02b2005c237846d04ca02840b98197026103e60038aa081ab03ac005802304f204ac05e80f901aa02b407280950102020c024889f06a211bc23688510cea41b40b983a31cea07243588fd507221bac0c740d5825603e41f680bd0016008c13c80d5130240345408a8515123404428889f14fa02941d185b50d620c8c41988370c6640c426f8261033a179453d40d5825603e405180bd00160f6c13c80d513323e1c57b8afb113e0d442368461002e40a409c856706e602ea09cc131060209ec3fa40d5825603e405e81d11b7a04e40e48d030cb603543ca86ff205238dc0e54139801641b401140d58016196c41b84291f9a1bfc6818dbd03a2008c3808b11006a39bc0b380d481f302f408d80f9025302bc041889f0091046e5428a891eea29da07cc0f91b5a02f4005800703a22a7455087c3113e005c05290290235048e8608977097d0476461805700490466374831e822702bc429411193a23ea4737815b10fa11d2080c24105320a6c1b5837881f3001c54c40359b7a428401a80f9024903ee01180be81f330dc07d885110a619d41ad40f7800e0272001c003027103d6001823e81df000ca8d40bd800602f2072c0030e39038e001849281bf000c0d140918006024206dc00302ad035e001957e819f000c99e40cd80064c42065c0031cf50326001831a818f000c99640c1800654a205fc003042102ce00193dc8163000c9e440af80065152056c003136102ae00181ec814f000c58e40a38006047204ec003022102560018a8c811f000c52b408580062b3a041c003162902060018afe80db000c595406380062b82030c0031615017e0018a7280b7000c552404b800603141f18110804703ac0118a831562000c5818b07161a57a458588510cda0014582889f08c2001c54d80378492060c14c815505a2016a018c13d062a00a65e48178804703ac00180370046175405e831b180631dc0148b1516223f9c00390fb1b7a463ca8d84c3161e017c015932904b60c64018804a80bf0c1c461871a8053000c01b80bd18a61b8448f8c03063600a4af98851168219dc0a6892f06a2267a014c003017a31dc18d90fb1b7a00a202acc7104da033a018c7f90061012e4e89558807327ec62e403781d6000c35780230baa00dc0258c0318ee00e402f8b2500aa22d202fc6e121f61e3c6c183711069015600180390baa1abc63b8331000e546c8788b1900aa0a74015824905a211cc14c815500b70dac50b4055800631dc370815700aa005c3fe8d5080ab17cc87d80548073000c2ea86af18ee0cc4003951b21f609e45888b17161e1e3c6c188b5106a06840e9803906d2159c36f89970fee1ee402e89f712020a6414d82a308f63c4c057404b80062a3400186af162a1b845958c53123e012c2fa8b230e3a227c0bb88508097000c58a86e11656314c4d88ae116461c74630889f10a207140d8403bac423c2201bc037009600ec58b85ab14e900ee00180230baa1abc025803718ee00ec8788a6f046e2f9c26f805b02ae188c2f4405b846e17cc87d8c770baa377402a403ba1f62c445358d83046e1c0c01d40558dc200c46a8404b80062c54370809d14e501260018b228077074c0cf81a1070900e60d0870d07de0bac0e9402380060154001803b00462c2c9858af515062c1c58180491f52091c0758003160e2c2c419899d0262012c4958b0d16fa1bfc44f918f29be0c540bc4023807600e40058022807303ac01c40238046000c5468a81197a2a2202ac0eb1cf500ee01d8ac51596000c5678a7b15521e3c4c686af1b06001c87d8835152610ac0e48a610e06074a029c0eb009f000c842403b81d6000c01b86af001600ec4ce8b0b160e2c345818fa92052091caf4889f026221440278221045e05c439f87f504ce020a027c085218e0aca01dc0230073000c63b871d16562c54926885316822144370816e806f000c601402780062aea011d0fb00464efc01b802680471fec3fe8022806f1fe437386e5061a043408c8380804720543ff90fb1f52008a018c5cf0ba2018c0928927031213a447240298dc2247c4618346804f205487d8fa92b76049410687ff00470d5c14a962d0e1d00864e88474801f092414c8374800700840018c9b000608d40148038800700c4013800f0006)))) (q (q (ReplayFast.packedGroup 6 0x214c0e283cb06a2099c0238265028a208a001c0eb0002001c047800300c6020c04a83cb015a039403680df10a2071408780571cea391c40d81748007005c13c800101060254003808f0796008c01486af0bea00c4072806d00ae39d48658853012a023c1e58851038a008c3808049010a024444d82eb057608f402c88ef120a000a01ac0e5022601b2003c0eb0002025400383bf00be020c056802901ca01b4428866d006a010403140358c5e099c0ef8822800f03ac0038017000201240418095015a00a4072806d006a018c44f885106a20714236867902c2031cad58e750316029c2e88e14806b000403680e5000e005c0248083005217d444f8851038a11b435780c70576166406b4017800202940008128800f002c011400385d201743fa40018016000c542800101d62a3c8068007113e11840028a8710a219b401b4003800600d456c8001005201a41a88017007629ac0ac82630402388c037871a807700a40008023006a0d4400b806900062b64003803b10a219ec33c8e3700de40a438d406f80461cdc8658ac680770d440348ad9287a1f2c3e480c7149e00ec8148c271c462de4281871b08c21cdc0378ac706d60a64054406f8f7250f4037807e807b05cc19a82b2806b0004001800707da03ac01a803d14ea2b8c4da81db06a2010408b8103281900f601a80010006008c38080290d5e1f0c1a88bdd219600f402080dd157d00f68148a6112fa298c7d482472b5600f201ac0eb000240a400180230e0200a413c803515c626d444b90cb15a2091c0ad86eb007b04fc09e88f1007a344c376810d047a0e0201ac27920521abc3e183511cde225c5ee81390f2a091c41983690fdd00c623b90ea804b40a405040038bea001c00080290d5e03ac14e8031162e0d4401a8a6b04c6230c0128461006e000a05dc4371d3e0dd2001c0eb162e2c3c7098003094500d6018835101d62c5c4d085f50046000401486af04f200d48658207158e10ac214811d08de11b41238013023e04e201ac279006203ac58b89a1000e008c000802907b618bc0638035287a2c3c56380031f520f7a018c029053a001c0758023000202ec0188a7501aa0d44a068461006d00c62fa86af0f86227c42880dd219600c206ec89f0f8621440e29029048e3ea41a8846d17ba0aec0fc80e680630714a928030817700048148029053a001c07580230e0209e405d89b506a2225c06a80c72196296456887d5048e004c09f810111990356075837b2776046458f40bb84f240a486581c9048e3ea4050c35117ba039a009d029048e3ea40984007800e03ac08d8a8e800f000406e80a1000e2f7c54e8a5d152a36b4133940d0082004c41140a184f2000401486af01aa36b407580a1002e001c8148bdf154e404c4bd80e70f8638dc1cf80ba81bb000401480dd000e2a7452e85f50d5e03ac55387c3113e21440e28dad04ce098c0f840e78f8638dc09c40dd84f217d400080290d5e0354050cdad01d6005c003902917be2a9c71b93af11861f0c05040d5800e2a7203fc35d076e006a000c07f14a62c445448001077e29bc4d480d51596037483d80eb164a0d441338c871cde208c1328173020e084c14140d595120efc073407f96222a241df80f9135201fc56e80d515964d5407581111649035654483bf004600a4075866900fa3fe203fc12b16222a2400083bf14de008c07c89a9005217d4317835104ce0564a0688971046118408281c100fe2b2c075829d164a186473782650a06051c0b9873d11b604c43fc90a50cc6178203fc62f17f60ec41d4931d00e20b2c3d291bb01fd0006005827915122c4401486af000e2a8403f80e703922a244d480eb164a294c011870106a203543ea88c31cde0d447d480dd021631943eb859900021fe42e685cb0e8209ac231823c80033ea406e8ca50bc61ffc33180010241042e0a3816111d222c40db902281cf008c865802880ff04cc54480071542008c588802900fe0d440638b191c2a4d54588802900462a240038aa1135201fc0e480c716321ba4a1e8e6f1f520a741b0831e818f0f6c0fa8257226610e4073407f804600a431d9030809b19ec2358854806b0a740fa83b106ba1b5412482870b3e006a014c029006a02b404a80810106023c02483cb06a2013402f82671046042c083807f014b03ac036407f98ce2dc40238282809b00d4014808f04f203ac0418049012a0f2c04080bd01ca037c633846f08da2dc41d1867102c21ad44588bc9009a031c0bc40358052204c01a807f1502266457b8afb14ce4d345258351000e0564a0680170766042c0838103196239d4375818b027a1e54745883280ff00d40148813014a26040758a85147e2a245478a5b18ce01fc13386770cea1fe43fd81350505029601a802901d604bc40980bd02921f0c633889f03a20d4433b867508da005c0b99029014a04c2097c813162226a45378a5306a2056409780eb017904be13383b3020e042ca06826508da0a0c0a882cd008e04bc0cc403581d600d2080c26b1cea0ecc0858348806b09e40148813017a00d48068a81150a28fc5448d0110a2227c237846d0cea05440b088ad17920e8c02681790d6a031e1d6813a806b02f413c8029102600d40e880c71f0e2bdc57d8a4b15aa39d41a8810f1c6e321c1d98e470e6a05d2063c81303a236f40809029231e) (ReplayFast.packedGroup 6 0x1bd40098155005e44cca8a402f812e0a7c80a8240805b000412782e48053002c1298008804b06ac4c64023958e266ca14400b8bea002401280010016002400393af0cda0b7c00a897900521bd40118071089200bc018877b220e0a6448d8d5500a200b2018c8331a0605a4060402f8002011407e82bc805b000403986f51f3e01c488382990536246c3488127100e4f444bf860d0c2a12946c04029854e50f4067808b2461008e0009133004613ec1a580128047000403b828123b20af428d852d284d005601f8000802701d437a913302aa441a004c00700262a5400a934315262744ade8985153a2a84004801f9c6e11d200ad0cb00d5004e003800b00262a7455087c3000a227c4288a9f038a000435785f5009249f47378067057607e452e401380062a4c4c28a9d153202c4681883705de2a8412382dd033a178489087f90721002e859800680131f0c6d84007800e009c0038abd000e2ac40038ab3000e00243708c770f36002c5488aab009a12fc85f8aa88017000400386e1123e314c3cd8c770be600240058123002a1e14555804d02e612fc4768427106e067c0ca819b155e53c452181370212004c3fe85fb28160ff41048c5c80271b843ff88f5041e08541fa8739109e17fa005ca91000f0024003808300b601b403080630dc20d642c587fe800f00040048007161a2a6c56b8b53007e2932003c0030012001c58b89b515c62a9c37083590ffe1e6c01c826b062e23ac7ae8534800f004c004800713422a7456c8ac705420d6423382d91a260454371809e800f004c00486e118ee1e6c629891f00161abc00f8a952686001c549400b98a61b843cd8c77001203bc091800a80270004004801329e2008c54e8ad916a6293a011c0130d5e1b8463b879b123e03bc00fc017009a0d1c213801f106d004e000800900260f3c07780232652504a011c0091686428c03e892d0f9a008c0918af880172b545618491000d002600485f500b601b400580258d5e005a004c5f5004a1abc0048b0d1536005e2338359005a3b72004c0250d5e00240148b1715a226d455381bd002d00a601286af0bea00a454e846706b2504c016d19d187600ba014c0250d5e00242fa86e121e2314c48f80ef0052119c0dc4029933609c2012c003001200945818b0d15ea2a6c4ce939d158a4c2c3c18c3701162dc41ac8ceb114e1f3441b80b504960512012c0bd0012009454e8af7158e428c32d90c1186e3f9c7e68359005100962fa86e1125a314c3cd891f01de048caf88359005d005e37095bb002b1b843cd8833106a496c213809b09ca049416282fc80130054004808300b601b402f80af2b2d002600a80090c4631dc00b8b17154e2c3453a8edb004a0d643708267139e2ddc02a83b319621ffc232859b099602e41668161005a062a00bc01500120004311829d0bda17a426f80ef002e0e4c15e80d900f238e49c4824505921bf482a401580120054041806d00c21b8402d86af0bea1e0c48f83591dba00be4bd82ba804b1e3c0174015801203bc31185e909be005458b8947037a496a00ac6230bd2137c00a80179d8a4c8c385944c802b000414e824907260a6417188b4801317d40058009002731dc0778013162e2c044a38a751db61b841ac8fe72182273c6588b770262166c152401398ee004c581936b14d1004e851801315ee504c7f390c112ee0d648ce8675071d004e851812326d6299a005c0ad0106016c0368061010202bc37083591cde214c61d907f12ee33ac4538087028e02dc07988ff11c6078c0c9909d0e1d0026077800b00020f3c13c85f5001200944008803012601d40aa801707260054a5786090555002663b8ec526460a4cacf8003106a109421385d500261c2c38683ef069e078c14681250ffe00242e9402580020f3c05e80238e9a31dc0118b0315ea1e0c5b8897706b233ac453846702e609ac83788df11da0232011c0010e9a17548518023083a109c0068807069e009457b94131fce25dc33a8029a33a1c6a012d0a312f612fa011d0a3106e20d42bc878f00464304091813f2826258433a8359233a1f6c5a1402383a6007e0ca8e28802f090c1c94013800249245878b1f15f21e6c091400b956626245588a91157a2abc851812280070dbc000c0eb000206cc0008abd000208ac00186af0026005c00f800b156626247e08aa90046010439b8fa90049008e000822b15660374554401f800208ac01190cb0007000c00bc001004d000e05e80010456004c55b9029180e23e45578dbd0cee38dc0014013800229e2005cab70003002c0758001018a00dc0748029002605ac03292e501e1004e00080c50286070c01b80e9005203dc0ea80f100ca1f0c05f80170d5e071c04e801f03d60d441338fa9075e11bc8488013040200f200fc0c700620124930807703e605f40d78799003e030c84c807e80931e8c07040298002070c03280bf002e00a400081430f86027414e804705e604640b54047853a00ec1608299053611ec05d403b853a0e4c1e14037800202fc865801680631e9413a40298002012a00bc0010386050c03287c303ae005c010cd0101e1005e000809d038e03140a181c303ae019400b80e9002630dc71b8b7102e5005e85980fa800f56f40104003a31e05cc8618130800303ac000800300be020c04a8007011e02b4072806d10a2)) (q (ReplayFast.packedGroup 5 0x1c018800f0146037c230805b007a398c25c84b7005a04b2001c03721320db415e400181d60004005803318ee4c8c762800707da20cc41a879b07de06840014001809e000400f8013000e003403f4001800e002c00f804f006e00c403e804b000233a4035401f802e013a005c0eb009e002c00381c9003e001c006800b004a01fc0094025800e002c0e48017003f4c8c762800707da20cc332866318ee20d4001879b05c22c0c5868b051f76315200bc007002b00ac006c47305a2016a005c0eb009e03ac00a8007006200b402e801700d200dc02a800d2646001c01b82a9049219b40058b03161a3a9c5824015800e00dc018802d00ba005c03480151d9e03ac03e401581d6013c003803721b60152006c0150f1e3b143bd800701d60034558401581d6005200bc05100c50056762877b000e2adc006c037006200b402e805500a2018c006806906ee48340c184f31df5003e00b801501d62af4038801500ce012452f800f1f824242007c00f004a005447c802f155656f433d85c9003d00be0128abf158e396c020400f800e003c029806f002a20d420e862f006e03ac14e804d044e0af405586d70afe05f402c807702a600bc01c406f800e005400780530ef6013607580ab053a18bc01b8227057a0d7436b86d302fa15ec2cf804300b201dc00d8153005e0b0c026830480a700540294049802a2ada007c06700e200540078d8b27a650c4681400f800e01bc0338273009200540758abd11f219b4007406780ce01ba038d06d00df0054075910280d71bf419c4001868a0002006c00d000101a6044800080cf0f54000406382ca000202ec0ed0001016e207800080b35a2c000405783c2000202ac093000101462908000809b49c4000404b8fd60002024d6590001000e00182dc808b23140004043a3c2000201fce7d000100f65a2800080730e84000403786c6000201ac43d000100c621a8000805f0944000402d879e0002014c00106c61bd413996590351008e6d78000802f0054013400781d6001a005c001246620d2003d433000e002a009c0bd0192036c065867105b203d2003c00700260ee400b8001049e1d1c033807b24fa4b0c27d802d0afe0c2200bc3c501c5004e02180008017001c00a8f0680130c94000400781d650cc01a8009154e2c5c592800700162b4485f89b52172091c09e8131063a0d643808001124226d401f8a59020208343ff86eb09d603440c5400ba19602f2004c029000e00240188073002500260008009001600a435780072196005c93e80311aaa4ff4017891a802f005c0128023009a141c2628b1126d629ba018d59d001100be14c83088027) (q (ReplayFast.packedGroup 4 0x75401f833c800b3dd400340038002019405f80050006070c03e80230015000e000829d000600240b5800700021ba40e187c3063d002600380010386005c00e4003800e000c00081c30f860bcc00b800c800b000400381d700ca070c3e18009000a003c0104005800600041798004801f001c000806503861f0c00a800d80020d32005c001003a001a004c0070002075c03281c30f86008400090b3017d001e0008142800b00040018d0301d1000e04e800181d6001401380050002001c01f806d0166001c006802b00050016000800700220024a5a80050cda01f400540098022001c1f689b5162e4eec58f8b2506f620cc41a8b5f18aa275c6d881a1222615ac04c400580220004ab1846100122acc55a8005156d0026003800f006200fc02d803d025a05f400990cb01fa002402280d300ee0aa411340138146511a008c001000e00dc0098011017a000400380178dea00dc023803b006a0b2c24085ae8023000400380370022004e03e894a80230004003801711f219b400c801308c2004200cc6f502aa1e8c1bb821d048224dc0694013808600dc00c400b80963fe437b83748007001c01f807d005100060008027000203ac003806101060394370800b000632c402f40038062000c1ae805d00ae034c11482b7019a003400d400b81d6) (ReplayFast.packedGroup 0 0x1036603ac0008065038602fc001816b000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465177 : (runProg 6 (evenMask 217) (s2465177,get4 s2465177 0) p2465177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h110 h115 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2465177 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2936 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z795 1),Z3981,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1456,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z294 7),Z3300,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z963,Z4055,Z963,Z963⟩,(R Z1581 u91 91),(R Z2408 u45 45)⟩,⟨⟨Z472,Z3545,Z472,Z472⟩,⟨(R u70 Z1102 70),Z4146,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,Z2541⟩,⟨⟨Z619,Z3907,Z619,Z619⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1944 70),Z2756⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3097,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z834 65),Z4001,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1487,(R Z2222 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3323,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z992,(R Z4086 u120 120),Z992,Z992⟩,Z1624,Z2427⟩,⟨⟨Z513,Z3635,Z513,Z513⟩,⟨(R u71 Z1144 71),(R Z4162 u120 120),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1831 100),Z2583⟩,⟨⟨(R u6 Z653 6),(R Z3927 u115 115),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1320 u122 122),(R u71 Z1991 71),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,Z4018,Z873,Z873⟩,Z1514,Z2265⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1028 u5 5),(R Z4114 u45 45),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1644 1),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z555,Z3696,Z555,Z555⟩,Z1191,(R u100 Z1849 100),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3945,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1383 27),Z2039,Z2810⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3245,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z902,Z4037,Z902,Z902⟩,Z1534,Z2345⟩,⟨⟨Z442,Z3445,Z442,Z442⟩,⟨(R u6 Z1065 6),Z4130,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1698,(R u57 Z2490 57)⟩,⟨⟨Z576,Z3824,Z576,Z576⟩,(R u57 Z1235 57),(R Z1900 u69 69),Z2729⟩,⟨⟨Z746,Z3965,Z746,Z746⟩,Z1421,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2853 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3026 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z3987,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,Z2202⟩,⟨⟨(R u71 Z301 71),Z3309,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z976 u52 52) u148 148),(R Z4059 u120 120),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R Z1585 u91 91),Z2412⟩,⟨⟨Z478,Z3551,Z478,Z478⟩,⟨(R u7 Z1116 7),Z4150,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2560⟩,⟨⟨(R Z628 u69 69),(R Z3913 u32 32),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1297,Z1958,Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3101 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z845,Z4005,Z845,Z845⟩,Z1499,Z2253⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3327,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z999,(R Z4091 u32 32),Z999,Z999⟩,Z1628,Z2432⟩,⟨⟨(R Z526 u91 91),Z3642,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u71 Z1152 71),Z4166,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1837 100),Z2590⟩,⟨⟨(R u70 Z670 70),(R Z3931 u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1334 27),(R u71 Z1999 71),Z2788⟩⟩,⟨⟨⟨Z141,(R (R (R Z3209 u110 110) u122 122) u125 125),Z141,Z141⟩,⟨Z880,(R Z4023 u45 45),Z880,Z880⟩,Z1519,(R u100 Z2269 100)⟩,⟨⟨(R u65 Z411 65),Z3386,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1037,Z4118,Z1037,Z1037⟩,(R u1 Z1653 1),Z2469⟩,⟨⟨Z560,Z3749,Z560,Z560⟩,(R Z1213 u120 120),(R (R Z1874 u5 5) u45 45),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z717 71),Z3951,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1390,(R u57 Z2067 57),Z2814⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3256,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z911,Z4041,Z911,Z911⟩,Z1549,(R Z2353 u45 45)⟩,⟨⟨Z450,Z3472,Z450,Z450⟩,⟨(R u6 Z1073 6),(R (R Z4134 u45 45) u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1715 u36 36),(R u57 Z2499 57)⟩,⟨⟨Z580,Z3895,Z580,Z580⟩,(R u121 Z1260 121),(R u6 Z1912 6),Z2738⟩,⟨⟨Z771,Z3969,Z771,Z771⟩,(R Z1425 u91 91),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z811 1),Z3993,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1471,Z2214⟩,⟨⟨(R u71 Z309 71),(R Z3315 u120 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z981,(R Z4077 u32 32),Z981,Z981⟩,Z1616,Z2416⟩,⟨⟨(R u27 Z486 27),Z3603,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u7 Z1124 7),(R (R Z4154 u115 115) u120 120),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1774 100),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z633,Z3919,Z633,Z633⟩,Z1303,(R u7 Z1968 7),Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3178,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z854,Z4009,Z854,Z854⟩,(R Z1505 u32 32),(R u100 Z2257 100)⟩,⟨⟨(R u1 Z370 1),Z3353,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,(R Z4095 u32 32),Z1003,Z1003⟩,Z1633,Z2437⟩,⟨⟨Z533,Z3661,Z533,Z533⟩,Z1158,(R u100 Z1841 100),Z2606⟩,⟨⟨Z686,Z3935,Z686,Z686⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u71 Z2004 71),(R Z2801 u120 120)⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z188,Z188⟩,⟨Z889,Z4027,Z889,Z889⟩,Z1525,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z425,Z3413,Z425,Z425⟩,⟨Z1045,Z4122,Z1045,Z1045⟩,(R u65 Z1670 65),Z2481⟩,⟨⟨Z564,Z3756,Z564,Z564⟩,(R u57 (R u27 Z1220 27) 57),Z1881,Z2707⟩,⟨⟨(R u71 Z726 71),Z3957,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1413,(R u57 Z2080 57),Z2819⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3260 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z925,Z4045,Z925,Z925⟩,(R Z1558 u32 32),Z2388⟩,⟨⟨Z457,Z3495,Z457,Z457⟩,⟨(R u70 Z1086 70),(R Z4138 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1722 100),(R u57 Z2506 57)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3899,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1274,(R u6 Z1920 6),(R Z2747 u125 125)⟩,⟨⟨Z778,Z3973,Z778,Z778⟩,Z1430,(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3087,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z826 65),(R Z3997 u45 45),(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1479 u125 125),(R Z2218 u105 105)⟩,⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z986,Z4082,Z986,Z986⟩,Z1620,Z2421⟩,⟨⟨Z496,Z3611,Z496,Z496⟩,⟨(R u7 Z1130 7),(R Z4158 u120 120),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1827 100),Z2571⟩,⟨⟨(R u6 Z647 6),Z3923,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1316,(R u7 Z1976 7),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z863,Z4013,Z863,Z863⟩,Z1510,Z2261⟩,⟨⟨(R u1 Z383 1),Z3373,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1019,(R Z4099 u32 32),Z1019,Z1019⟩,Z1637,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3670,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1184 u32 32),(R u100 Z1845 100),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3940,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1375,Z2025,Z2806⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z896,Z4031,Z896,Z896⟩,Z1530,Z2340⟩,⟨⟨Z433,Z3425,Z433,Z433⟩,⟨(R Z1054 u69 69),(R Z4126 u115 115),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1682 65),(R Z2485 u110 110)⟩,⟨⟨Z569,Z3810,Z569,Z569⟩,(R u57 (R u27 Z1229 27) 57),Z1889,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z732 71),(R Z3961 u45 45),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1417,Z2124,Z2824⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3293,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z951,(R Z4050 u32 32),Z951,Z951⟩,Z1569,Z2399⟩,⟨⟨Z466,Z3519,Z466,Z466⟩,⟨(R u70 Z1095 70),Z4142,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1730 100),(R u121 Z2523 121)⟩,⟨⟨Z612,Z3903,Z612,Z612⟩,Z1283,(R u6 Z1925 6),(R Z2752 u125 125)⟩,⟨⟨Z787,Z3977,Z787,Z787⟩,(R (R Z1451 u61 61) u157 157),Z2183,(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2938 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3982,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z295 7),Z3302,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z972 u148 148),Z4056,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1582 u91 91),Z2409⟩,⟨⟨Z473,Z3546,Z473,Z473⟩,⟨(R u70 Z1103 70),(R Z4147 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2547⟩,⟨⟨Z622,Z3908,Z622,Z622⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1947 70),Z2757⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3098,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z835 65),Z4002,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1488,Z2250⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3324,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z995,Z4087,Z995,Z995⟩,Z1625,Z2429⟩,⟨⟨(R Z521 u91 91),Z3637,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1146 71),(R Z4163 u120 120),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1832 100),Z2586⟩,⟨⟨(R u70 Z661 70),(R Z3928 u115 115),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1321 u122 122),(R u71 Z1993 71),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,(R Z4019 u32 32),Z875,Z875⟩,Z1516,(R u100 Z2266 100)⟩,⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1032,Z4115,Z1032,Z1032⟩,(R u1 Z1647 1),Z2466⟩,⟨⟨Z556,Z3697,Z556,Z556⟩,Z1194,(R u100 Z1850 100),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z704 7),Z3946,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1384 27),(R u100 Z2042 100),Z2811⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u27 Z903 27),Z4038,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1545 27),Z2346⟩,⟨⟨Z443,Z3446,Z443,Z443⟩,⟨(R u6 Z1067 6),Z4131,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1699,(R u57 Z2493 57)⟩,⟨⟨Z577,Z3854,Z577,Z577⟩,(R u121 Z1249 121),(R Z1901 u69 69),Z2730⟩,⟨⟨Z752,Z3966,Z752,Z752⟩,(R Z1422 u91 91),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2854 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3028 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z3988,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1465,Z2204⟩,⟨⟨(R u71 Z302 71),(R Z3311 u120 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z4060,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R Z1586 u91 91),Z2413⟩,⟨⟨(R u27 Z480 27),Z3598,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1118 7),Z4151,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1768 u36 36),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z630 u69 69),(R Z3914 u32 32),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1298,(R u7 Z1962 7),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3102 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z847,Z4006,Z847,Z847⟩,Z1500,(R u100 Z2254 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3328,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1000,(R Z4092 u32 32),Z1000,Z1000⟩,Z1629,Z2433⟩,⟨⟨Z527,Z3644,Z527,Z527⟩,⟨(R u71 Z1153 71),Z4167,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1838 100),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z673 70),(R Z3932 u120 120),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1336 27),(R u71 Z2000 71),Z2796⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3210 u110 110) u122 122),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z882,Z4024,Z882,Z882⟩,Z1520,Z2272⟩,⟨⟨(R Z417 u105 105),Z3388,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1039,(R Z4119 u120 120),Z1039,Z1039⟩,(R u1 Z1655 1),Z2470⟩,⟨⟨Z561,Z3750,Z561,Z561⟩,(R Z1214 u120 120),(R (R Z1876 u5 5) u45 45),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨(R u71 Z720 71),Z3952,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1391,(R u57 Z2072 57),Z2815⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3257,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u27 Z913 27),(R Z4042 u115 115),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1550,(R Z2354 u45 45)⟩,⟨⟨Z451,Z3488,Z451,Z451⟩,⟨(R u6 Z1074 6),(R Z4135 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1716 u36 36),(R u57 Z2502 57)⟩,⟨⟨Z586,Z3896,Z586,Z586⟩,(R u121 Z1261 121),(R u6 Z1914 6),Z2739⟩,⟨⟨Z772,Z3970,Z772,Z772⟩,(R Z1426 u91 91),(R (R Z2165 u105 105) u110 110),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3083,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z814 u145 145),Z3994,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1476 u125 125),Z2215⟩,⟨⟨(R u71 Z310 71),(R Z3316 u120 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z982,Z4079,Z982,Z982⟩,Z1617,Z2418⟩,⟨⟨Z487,Z3608,Z487,Z487⟩,⟨(R u7 Z1126 7),(R Z4155 u115 115),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1777 100),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3920,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1307,(R u7 Z1971 7),Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z856,Z4010,Z856,Z856⟩,(R Z1507 u32 32),(R u100 Z2258 100)⟩,⟨⟨(R u1 Z373 1),Z3357,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,(R (R Z4096 u32 32) u115 115),Z1004,Z1004⟩,Z1634,Z2439⟩,⟨⟨Z538,Z3663,Z538,Z538⟩,Z1163,(R u100 Z1842 100),Z2607⟩,⟨⟨(R u7 Z688 7),Z3936,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2005,(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z892,(R Z4028 u120 120),Z892,Z892⟩,Z1526,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z427,Z3415,Z427,Z427⟩,⟨Z1048,(R Z4123 u45 45),Z1048,Z1048⟩,(R u65 Z1673 65),(R Z2482 u110 110)⟩,⟨⟨Z565,Z3757,Z565,Z565⟩,(R u57 Z1223 57),Z1883,Z2713⟩,⟨⟨(R u71 Z727 71),Z3958,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1414,(R Z2086 u45 45),Z2820⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3261 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z948 u91 91) u115 115),Z4046,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1562,Z2389⟩,⟨⟨Z459,Z3496,Z459,Z459⟩,⟨(R u70 Z1089 70),(R Z4139 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,Z2511⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3900,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1275,(R u6 Z1921 6),(R Z2748 u125 125)⟩,⟨⟨Z781,Z3974,Z781,Z781⟩,Z1439,(R (R Z2169 u110 110) u122 122),(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3088,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z828 65),(R Z3998 u45 45),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1480 u125 125),(R Z2219 u105 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3320,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z988,Z4083,Z988,Z988⟩,Z1621,Z2422⟩,⟨⟨Z501,Z3613,Z501,Z501⟩,⟨(R Z1132 u151 151),Z4159,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u100 Z1828 100),Z2573⟩,⟨⟨(R u6 Z648 6),Z3924,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1317 u122 122),(R u7 Z1977 7),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z866,Z4014,Z866,Z866⟩,Z1511,Z2262⟩,⟨⟨(R u1 Z386 1),Z3375,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1022,(R Z4100 u32 32),Z1022,Z1022⟩,Z1638,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3689,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1187 u32 32),(R u100 Z1846 100),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3941,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1377 27),(R Z2033 u36 36),Z2807⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3242,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z897,Z4032,Z897,Z897⟩,Z1531,Z2341⟩,⟨⟨Z434,Z3427,Z434,Z434⟩,⟨(R Z1056 u69 69),Z4127,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1685 65),Z2486⟩,⟨⟨Z573,Z3816,Z573,Z573⟩,(R u57 (R u27 Z1231 27) 57),Z1890,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z735,(R Z3962 u45 45),Z735,Z735⟩,Z1418,Z2126,Z2829⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3294,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z952,Z4052,Z952,Z952⟩,Z1570,Z2401⟩,⟨⟨Z468,Z3521,Z468,Z468⟩,⟨(R u70 Z1097 70),(R Z4143 u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1731 100),(R u121 Z2531 121)⟩,⟨⟨Z613,Z3904,Z613,Z613⟩,Z1286,(R u70 Z1935 70),Z2753⟩,⟨⟨Z789,Z3978,Z789,Z789⟩,(R (R Z1452 u61 61) u157 157),Z2185,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2943 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z800 1),Z3983,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1459,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z297 7),Z3303,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z973 u52 52) u148 148),(R Z4057 u115 115),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R Z1583 u91 91),Z2410⟩,⟨⟨Z474,Z3547,Z474,Z474⟩,⟨Z1105,Z4148,Z1105,Z1105⟩,Z1757,Z2548⟩,⟨⟨Z625,Z3911,Z625,Z625⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1950 70),Z2758⟩⟩,⟨⟨⟨Z35,(R Z3099 u122 122),Z35,Z35⟩,⟨(R u65 Z837 65),(R Z4003 u115 115),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1490,(R u100 Z2251 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3325,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z996,Z4088,Z996,Z996⟩,Z1626,Z2430⟩,⟨⟨(R Z524 u91 91),Z3639,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u71 Z1148 71),(R Z4164 u120 120),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1833 100),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3929,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1327 27),(R u71 Z1994 71),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z876,Z4021,Z876,Z876⟩,Z1517,(R u100 Z2267 100)⟩,⟨⟨(R u65 Z405 65),Z3384,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1034,Z4116,Z1034,Z1034⟩,(R u1 Z1649 1),Z2467⟩,⟨⟨Z557,Z3742,Z557,Z557⟩,Z1200,(R u100 Z1851 100),Z2688⟩,⟨⟨(R u7 Z706 7),Z3947,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1385 27),(R u100 Z2048 100),Z2812⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3254,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z905,(R Z4039 u45 45),Z905,Z905⟩,(R u27 Z1546 27),Z2348⟩,⟨⟨Z446,Z3469,Z446,Z446⟩,⟨(R u6 Z1069 6),(R Z4132 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,(R u57 Z2496 57)⟩,⟨⟨Z578,Z3866,Z578,Z578⟩,(R u121 Z1251 121),(R Z1902 u69 69),Z2732⟩,⟨⟨(R Z760 u32 32),(R Z3967 u115 115),(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1423 u91 91),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2855 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3037 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z808 1),(R Z3989 u32 32),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1466,Z2206⟩,⟨⟨(R u71 Z303 71),(R Z3312 u120 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z978,Z4061,Z978,Z978⟩,Z1614,Z2414⟩,⟨⟨Z481,Z3601,Z481,Z481⟩,⟨(R u7 Z1120 7),Z4152,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1769 u36 36),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z631 u69 69),Z3917,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1300,(R u7 Z1965 7),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3104 u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z849,(R Z4007 u120 120),Z849,Z849⟩,(R Z1502 u32 32),Z2255⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3351,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1001,(R (R Z4093 u32 32) u45 45),Z1001,Z1001⟩,Z1631,Z2434⟩,⟨⟨Z528,Z3645,Z528,Z528⟩,(R u71 Z1155 71),(R u100 Z1839 100),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3933,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1339 27),(R u71 Z2002 71),Z2797⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3211,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z884,Z4025,Z884,Z884⟩,Z1522,Z2317⟩,⟨⟨Z421,Z3390,Z421,Z421⟩,⟨Z1041,Z4120,Z1041,Z1041⟩,(R u1 Z1656 1),Z2471⟩,⟨⟨Z562,Z3752,Z562,Z562⟩,(R Z1215 u120 120),Z1879,Z2700⟩,⟨⟨(R u71 Z721 71),(R Z3953 u32 32),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,(R u57 Z2074 57),Z2817⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3258 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u27 Z916 27),Z4043,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u27 Z1552 27),Z2382⟩,⟨⟨Z453,Z3489,Z453,Z453⟩,⟨(R u6 Z1076 6),(R (R Z4136 u45 45) u120 120),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1720 100),(R u57 Z2503 57)⟩,⟨⟨Z592,Z3897,Z592,Z592⟩,(R Z1263 u91 91),(R u6 Z1915 6),Z2742⟩,⟨⟨Z775,(R Z3971 u120 120),Z775,Z775⟩,Z1428,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3084,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z821 65),Z3995,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1477 u125 125),Z2216⟩,⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z984,Z4080,Z984,Z984⟩,Z1618,Z2419⟩,⟨⟨(R u27 Z490 27),Z3609,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u7 Z1127 7),(R Z4156 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1798 u115 115),Z2568⟩,⟨⟨(R u6 Z642 6),(R Z3921 u45 45),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1309,(R u7 Z1973 7),Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z858,Z4011,Z858,Z858⟩,Z1508,Z2259⟩,⟨⟨(R u1 Z377 1),Z3359,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1009,(R Z4097 u32 32),Z1009,Z1009⟩,Z1635,Z2444⟩,⟨⟨Z539,Z3665,Z539,Z539⟩,Z1170,(R u100 Z1843 100),Z2610⟩,⟨⟨(R u7 Z691 7),Z3937,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2011,(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z894,Z4029,Z894,Z894⟩,Z1528,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z428,Z3417,Z428,Z428⟩,⟨(R Z1051 u69 69),Z4124,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1676 65),(R Z2483 u110 110)⟩,⟨⟨Z566,Z3767,Z566,Z566⟩,(R u57 Z1225 57),Z1884,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z729 71),Z3959,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,Z2117,Z2821⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3263 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z949 u91 91) u115 115),Z4047,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1563,Z2390⟩,⟨⟨Z460,Z3501,Z460,Z460⟩,⟨(R u70 Z1091 70),Z4140,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,(R u121 Z2519 121)⟩,⟨⟨Z609,Z3901,Z609,Z609⟩,Z1277,(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨Z784,Z3975,Z784,Z784⟩,(R Z1449 u157 157),Z2170,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3095,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z830 65),Z3999,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,(R Z2220 u105 105)⟩,⟨⟨Z315,Z3321,Z315,Z315⟩,⟨Z989,(R Z4084 u115 115),Z989,Z989⟩,Z1622,Z2424⟩,⟨⟨Z504,Z3632,Z504,Z504⟩,⟨(R u71 Z1139 71),Z4160,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1829 100),Z2579⟩,⟨⟨(R u6 Z650 6),Z3925,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1318 u122 122),(R u7 Z1978 7),Z2776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z868,Z4015,Z868,Z868⟩,Z1512,(R u100 Z2263 100)⟩,⟨⟨(R Z391 u137 137),Z3376,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1025 u5 5),(R Z4101 u32 32),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3690,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1189 u32 32),(R u100 Z1847 100),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3942,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1378 27),(R Z2034 u36 36),Z2808⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3243,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z898,Z4034,Z898,Z898⟩,Z1532,Z2342⟩,⟨⟨Z437,Z3441,Z437,Z437⟩,⟨Z1057,(R Z4128 u120 120),Z1057,Z1057⟩,(R Z1687 u105 105),(R Z2487 u110 110)⟩,⟨⟨Z574,Z3817,Z574,Z574⟩,(R u57 (R u27 Z1232 27) 57),Z1892,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z739,Z3963,Z739,Z739⟩,Z1419,Z2135,Z2846⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3296,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z954,Z4053,Z954,Z954⟩,Z1575,(R Z2404 u45 45)⟩,⟨⟨Z469,Z3522,Z469,Z469⟩,⟨(R u70 Z1099 70),Z4144,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1733 100),(R u121 Z2532 121)⟩,⟨⟨Z616,Z3905,Z616,Z616⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1938 70),Z2754⟩,⟨⟨Z790,Z3979,Z790,Z790⟩,(R (R Z1453 u61 61) u157 157),Z2188,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z802 1),Z3984,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1460,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3306,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z4058,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1584,Z2411⟩,⟨⟨(R u27 Z477 27),Z3550,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1110,(R Z4149 u120 120),Z1110,Z1110⟩,Z1760,Z2551⟩,⟨⟨(R Z627 u69 69),Z3912,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1296,(R Z1952 u110 110),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3100 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z840,(R Z4004 u115 115),Z840,Z840⟩,Z1491,Z2252⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3326,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z998,Z4089,Z998,Z998⟩,Z1627,Z2431⟩,⟨⟨(R Z525 u91 91),Z3641,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u71 Z1150 71),Z4165,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1834 100),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3930,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1333 27),(R u71 Z1997 71),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3208 u110 110) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z878,Z4022,Z878,Z878⟩,Z1518,Z2268⟩,⟨⟨(R u65 Z408 65),Z3385,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1035,(R Z4117 u115 115),Z1035,Z1035⟩,(R u1 Z1650 1),Z2468⟩,⟨⟨Z558,Z3746,Z558,Z558⟩,(R Z1212 u120 120),Z1852,(R u100 Z2689 100)⟩,⟨⟨(R u71 Z714 71),Z3948,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1389,(R Z2061 u120 120),Z2813⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3255,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u27 Z907 27),Z4040,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1547 27),(R Z2351 u45 45)⟩,⟨⟨Z448,Z3470,Z448,Z448⟩,⟨(R u6 Z1071 6),(R Z4133 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1710,(R u57 Z2497 57)⟩,⟨⟨Z579,Z3868,Z579,Z579⟩,(R u121 Z1252 121),Z1905,Z2736⟩,⟨⟨(R Z763 u32 32),(R Z3968 u115 115),(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1424 u91 91),Z2158,(R (R Z2857 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3050 u91 91) u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z809 1),(R Z3990 u32 32),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1468,Z2213⟩,⟨⟨(R u71 Z308 71),(R Z3314 u120 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z979,Z4062,Z979,Z979⟩,Z1615,Z2415⟩,⟨⟨(R u27 Z484 27),Z3602,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1122 7),(R Z4153 u115 115),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1773 100),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z632 u69 69),Z3918,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1301,(R u7 Z1967 7),Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3158,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z852,(R Z4008 u120 120),Z852,Z852⟩,(R Z1503 u32 32),Z2256⟩,⟨⟨Z368,Z3352,Z368,Z368⟩,⟨Z1002,(R Z4094 u32 32),Z1002,Z1002⟩,Z1632,Z2435⟩,⟨⟨Z532,Z3651,Z532,Z532⟩,(R u71 Z1156 71),(R u100 Z1840 100),(R Z2593 u122 122)⟩,⟨⟨(R Z682 u110 110),Z3934,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u71 Z2003 71),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3231,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z886,(R Z4026 u115 115),Z886,Z886⟩,Z1523,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z424,Z3412,Z424,Z424⟩,⟨Z1043,Z4121,Z1043,Z1043⟩,(R Z1661 u161 161),Z2478⟩,⟨⟨Z563,Z3754,Z563,Z563⟩,Z1216,Z1880,Z2704⟩,⟨⟨(R u71 Z723 71),(R Z3954 u32 32),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1412,(R u57 Z2078 57),Z2818⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3259 u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z921,(R Z4044 u120 120),Z921,Z921⟩,(R u27 Z1553 27),Z2387⟩,⟨⟨Z454,Z3491,Z454,Z454⟩,⟨(R u6 Z1077 6),(R Z4137 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1721 100),(R u57 Z2505 57)⟩,⟨⟨(R Z601 u5 5),Z3898,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1269,(R u6 Z1918 6),Z2745⟩,⟨⟨Z777,(R Z3972 u120 120),Z777,Z777⟩,Z1429,(R (R Z2167 u105 105) u122 122),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3085,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z824 65),Z3996,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),(R Z2217 u105 105)⟩,⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z985,(R Z4081 u45 45),Z985,Z985⟩,Z1619,Z2420⟩,⟨⟨(R u27 Z493 27),Z3610,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u7 Z1129 7),(R Z4157 u115 115),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1826 100),Z2570⟩,⟨⟨(R u6 Z644 6),(R Z3922 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1312,(R u7 Z1974 7),Z2768⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z88,Z88⟩,⟨Z860,Z4012,Z860,Z860⟩,Z1509,(R u100 Z2260 100)⟩,⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1013,(R (R Z4098 u32 32) u120 120),Z1013,Z1013⟩,Z1636,Z2450⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3668,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1176,(R u100 Z1844 100),Z2613⟩,⟨⟨(R u7 Z694 7),Z3938,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2019,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z895,Z4030,Z895,Z895⟩,Z1529,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z431,Z3424,Z431,Z431⟩,⟨(R Z1053 u69 69),Z4125,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1679 65),(R Z2484 u110 110)⟩,⟨⟨Z568,Z3773,Z568,Z568⟩,(R u57 Z1226 57),Z1886,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z730 71),Z3960,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1416,Z2122,Z2823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3291,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z950 u91 91) u115 115),Z4049,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1564,Z2392⟩,⟨⟨Z463,Z3517,Z463,Z463⟩,⟨(R u70 Z1093 70),(R Z4141 u115 115),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1727,(R u121 Z2522 121)⟩,⟨⟨Z610,Z3902,Z610,Z610⟩,Z1280,(R u6 Z1924 6),(R Z2751 u125 125)⟩,⟨⟨Z786,Z3976,Z786,Z786⟩,(R (R Z1450 u61 61) u157 157),Z2181,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z832 65),Z4000,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1486,Z2221⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3322,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z990,Z4085,Z990,Z990⟩,Z1623,Z2425⟩,⟨⟨Z507,Z3633,Z507,Z507⟩,⟨(R u71 Z1142 71),Z4161,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1830 100),Z2580⟩,⟨⟨(R u6 Z651 6),Z3926,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1319 u122 122),(R u71 Z1988 71),Z2779⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3199,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z872,Z4016,Z872,Z872⟩,Z1513,(R u100 Z2264 100)⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1027 u5 5),Z4113,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z554,Z3691,Z554,Z554⟩,Z1190,(R u100 Z1848 100),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3944,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1379 27),(R u100 Z2038 100),Z2809⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3244,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u27 Z900 27),(R Z4035 u32 32),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1533,Z2343⟩,⟨⟨Z440,Z3443,Z440,Z440⟩,⟨(R u6 Z1063 6),Z4129,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,Z2488⟩,⟨⟨Z575,Z3823,Z575,Z575⟩,(R u57 Z1234 57),Z1895,Z2727⟩,⟨⟨Z743,Z3964,Z743,Z743⟩,Z1420,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2847⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3297,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z957,(R Z4054 u45 45),Z957,Z957⟩,Z1576,(R Z2406 u45 45)⟩,⟨⟨Z471,Z3524,Z471,Z471⟩,⟨(R u70 Z1100 70),Z4145,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,(R Z2537 u115 115)⟩,⟨⟨Z618,Z3906,Z618,Z618⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1941 70),Z2755⟩,⟨⟨Z792,Z3980,Z792,Z792⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465177 ok2465177)
