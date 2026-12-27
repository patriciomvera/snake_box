import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140204310388959) (lf 286739) (lf 286739)) (node (lf 10994520702001000833058) (lf 109963377180726) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505183301) (lf 1826911)) (node (node (lf 810733705035423890) (lf 3227943) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 132503030849705) (lf 136354743648356) (lf 132503030849705) (lf 132503030849705)) (lf 120410416455883) (lf 59930162520101)) (node (node (lf 14832345243) (lf 3457359) (lf 14832345243) (lf 14832345243)) (lf 66524279136309) (lf 12396716473473078771788) (lf 68727060930667)) (node (node (lf 55528088969251) (lf 3424633) (lf 55528088969251) (lf 55528088969251)) (lf 16980025501) (lf 51133398278219) (lf 1974385))) (node (node (node (lf 630813) (lf 3326211) (lf 630813) (lf 630813)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (lf 954875284611965122) (lf 140202699612319)) (node (node (lf 100066162565266) (lf 3326257) (lf 100066162565266) (lf 100066162565266)) (lf 3959840787) (lf 6241787981) (lf 1062977070778040484)) (node (node (lf 6375596055) (lf 3342685) (lf 6375596055) (lf 6375596055)) (lf 16711622839) (lf 6107603027) (lf 139104396091627)) (node (node (lf 125906229469349) (lf 3408255) (lf 125906229469349) (lf 125906229469349)) (lf 17114325179) (lf 122610245066907) (lf 8892402629997261095088))) (node (node (node (lf 1812111379) (lf 3326221) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 1736788) (lf 1433647) (lf 1433647)) (lf 1477224663142154308) (lf 123710025212121)) (node (node (lf 6789122479188201341064) (lf 3309881) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387139475112869908) (lf 1695823) (lf 136904835899561)) (node (node (lf 53328528777241) (lf 3539301) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115755) (lf 1531270608053633044) (lf 9298240007368016167084)) (node (node (lf 100617059377319) (lf 131951596797976) (lf 100617059377319) (lf 100617059377319)) (lf 1564833) (lf 68725718605901) (lf 16712130743))) (node (node (node (lf 46730922074131) (lf 3490073) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 2080894) (lf 12819226795) (lf 12819226795)) (lf 119311039013001) (lf 7181475939)) (node (node (lf 120409073885339) (lf 3162439) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579116744491030) (lf 14966972619) (lf 13355938164705535475754)) (node (node (lf 2886000675) (lf 3342701) (lf 2886000675) (lf 2886000675)) (lf 855786745484361882) (lf 123709622493337) (lf 69826438324303)) (node (node (lf 97318121824421) (lf 138549740404776) (lf 97318121824421) (lf 97318121824421)) (lf 97322144410151951708749891) (lf 121510733455517) (lf 1121531562716496056)))) (node (node (node (node (lf 1597587) (lf 140204243271902) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 123157516910646) (lf 129204361732267) (lf 129204361732267)) (lf 11953940561512800755778) (lf 69825498701903)) (node (node (lf 1237015) (lf 3424553) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 136355146301546) (lf 16174686381) (lf 16174686381)) (lf 129207314784459) (lf 1603340847750594596)) (node (node (lf 1286293) (lf 3375445) (lf 1286293) (lf 1286293)) (lf 31339638497305) (lf 123709085573321) (lf 68726792478797)) (node (node (lf 55528894308389) (lf 3539321) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148511) (lf 52232909840411) (lf 13577312605488510795824))) (node (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 138550948364346) (lf 3288703013) (lf 3288703013)) (lf 1026937276964864197) (lf 1144037465621381278)) (node (node (lf 10330428896601853558792) (lf 3473717) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12148170899) (lf 7315628109) (lf 7449894951)) (node (node (lf 10805829783) (lf 3318163) (lf 10805829783) (lf 10805829783)) (lf 12416622761) (lf 6107586579) (lf 130307900350669)) (node (node (lf 1026919682631049378) (lf 3539327) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 17114325167) (lf 999920078253867162) (lf 811091))) (node (node (node (lf 5570224147) (lf 3260687) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 128657088397396) (lf 7449485359) (lf 7449485359)) (lf 1477224663142137864) (lf 123710025179297)) (node (node (lf 7969822190145161576584) (lf 3522875) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148170917) (lf 7449747535) (lf 132506789159081)) (node (node (lf 123705863954585) (lf 3457383) (lf 123705863954585) (lf 123705863954585)) (lf 1414162721943142426) (lf 121510330785941) (lf 9298240007367613317292)) (node (node (lf 100067236446375) (lf 98967321215016) (lf 100067236446375) (lf 100067236446375)) (lf 1515697) (lf 53332555767837) (lf 3080313))) (node (node (node (lf 46732801155093) (lf 3244315) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 131956025983066) (lf 16040583343) (lf 16040583343)) (lf 8560262138234951729288) (lf 811075)) (node (node (lf 120409073868947) (lf 3342663) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 16040845519) (lf 130307900137643)) (node (node (lf 11208532131) (lf 3441009) (lf 11208532131) (lf 11208532131)) (lf 2072763) (lf 136904298930377) (lf 140203907735787)) (node (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (lf 13624729795) (lf 139103322218709) (lf 25502392428)))) (node (node (node (node (lf 40134926082057) (lf 1148553160883421374) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082649251) (lf 136351656640566) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 12913153249393756454942)) (node (node (lf 1252030385236402194) (lf 3162411) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 3691421747) (lf 138554572243056) (lf 3691421747) (lf 3691421747)) (lf 129207314768067) (lf 130307497681093)) (node (node (lf 2214846491) (lf 3490133) (lf 2214846491) (lf 2214846491)) (lf 11511025036863824265240) (lf 132505178579145) (lf 62129722662957)) (node (node (lf 95119098552483) (lf 3391869) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 12765570287405265141786) (lf 132507192074449))) (node (node (node (lf 647215) (lf 3178761) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 119860189937736) (lf 11611234469) (lf 11611234469)) (lf 1468216364308684866) (lf 53332690051105)) (node (node (lf 119307280507029) (lf 3408183) (lf 119307280507029) (lf 119307280507029)) (lf 12550824099) (lf 15906480331) (lf 1612349146315407398)) (node (node (lf 12819095707) (lf 3440993) (lf 12819095707) (lf 12819095707)) (lf 136901614280873) (lf 14698569923) (lf 139104396091621)) (node (node (lf 3154452519) (lf 102264782405656) (lf 3154452519) (lf 3154452519)) (lf 140200551866551) (lf 1810525) (lf 2023651))) (node (node (node (lf 12013707411) (lf 3195157) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (lf 128107132035271) (lf 1013431976714764496)) (node (node (lf 50031738740763) (lf 3309887) (lf 50031738740763) (lf 50031738740763)) (lf 12148056213) (lf 7449731143) (lf 1080992018976014504)) (node (node (lf 15100813469) (lf 3391851) (lf 15100813469) (lf 15100813469)) (lf 12819325083) (lf 121510330671253) (lf 8523751535)) (node (node (lf 31338833174565) (lf 116559507521576) (lf 31338833174565) (lf 31338833174565)) (lf 104465954111648) (lf 68725718556701) (lf 25233924152))) (node (node (node (lf 117108257235091) (lf 3211553) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672361) (lf 125359358771296) (lf 62125695672361) (lf 62125695672361)) (lf 50032947060803) (lf 15772459235)) (node (node (lf 2214830107) (lf 3490121) (lf 2214830107) (lf 2214830107)) (lf 9076653869361651925158) (lf 62127843434569) (lf 129207851638955)) (node (node (lf 11476983971) (lf 3391859) (lf 11476983971) (lf 11476983971)) (lf 16980074669) (lf 1117015867454554312) (lf 140203907735727)) (node (node (lf 8560081976655523119240) (lf 123157382692916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235375299) (lf 139103053717709) (lf 16980476124)))) (node (node (node (node (lf 11275534473) (lf 3219847) (lf 11275534473) (lf 11275534473)) (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 123710025195679)) (node (node (lf 100615985488019) (lf 3309867) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 139654889193596) (lf 3959873587) (lf 3959873587)) (lf 5436448843) (lf 130307766132901)) (node (node (lf 2080595991) (lf 3440987) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 1080978823360118984) (lf 68726792429613)) (node (node (lf 125905692565667) (lf 3506557) (lf 125905692565667) (lf 125905692565667)) (lf 11732696719070564040734) (lf 121510733439179) (lf 132507057856689))) (node (node (node (lf 1695919) (lf 3195149) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 131954818023496) (lf 15906250925) (lf 15906250925)) (lf 13826056386) (lf 1585320401457348640)) (node (node (lf 119309428007063) (lf 3178809) (lf 119309428007063) (lf 119309428007063)) (lf 31339638579221) (lf 14832738501) (lf 136905372803301)) (node (node (lf 14966841503) (lf 3375461) (lf 14966841503) (lf 14966841503)) (lf 16711622809) (lf 51132995624981) (lf 139104396091565)) (node (node (lf 3691372583) (lf 119856968712216) (lf 3691372583) (lf 3691372583)) (lf 140200551833759) (lf 53332555816989) (lf 1859763))) (node (node (node (lf 14161240211) (lf 3227927) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1917034) (lf 11879702695) (lf 11879702695)) (lf 128107668906181) (lf 1013431976446263456)) (node (node (lf 87421711769747) (lf 3178821) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 14027448519) (lf 61030211084331)) (node (node (lf 2617548835) (lf 3178861) (lf 2617548835) (lf 2617548835)) (lf 105015911276715) (lf 990909030104334484) (lf 69826572574767)) (node (node (lf 31339370061861) (lf 125355600674856) (lf 31339370061861) (lf 31339370061861)) (lf 6644342851) (lf 139103322218715) (lf 136904835801273))) (node (node (node (lf 99516339658901) (lf 3522851) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 138553498501216) (lf 97318524526761) (lf 97318524526761)) (lf 58829979607107) (lf 15772442787)) (node (node (lf 6241361941) (lf 3293515) (lf 6241361941) (lf 6241361941)) (lf 9076653868811560468630) (lf 62128917192781) (lf 1062978719843958954)) (node (node (lf 15235113123) (lf 3539315) (lf 15235113123) (lf 15235113123)) (lf 2072757) (lf 1117015867454455960) (lf 1144046262788374702)) (node (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 9298167940976811344028) (lf 210015244632126))))) (node (node (node (node (node (lf 548899) (lf 140204310388927) (lf 548899) (lf 548899)) (node (lf 10994736874783114616866) (lf 116560447045686) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 53332690034767)) (node (node (lf 954848893111279762) (lf 3309863) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16174686383) (lf 138553766936676) (lf 16174686383) (lf 16174686383)) (lf 129206509478091) (lf 55531981545509)) (node (node (lf 10805813397) (lf 3178833) (lf 10805813397) (lf 10805813397)) (lf 31339772715033) (lf 114912858317001) (lf 68726792478821)) (node (node (lf 55528894275619) (lf 3449251) (lf 55528894275619) (lf 55528894275619)) (lf 1135009372759752860) (lf 51133398278171) (lf 62129856946257))) (node (node (node (lf 147339658756124) (lf 3350935) (lf 147339658756124) (lf 147339658756124)) (node (lf 3288703019) (lf 128655343566906) (lf 3288703019) (lf 3288703019)) (lf 1026932878649893058) (lf 1144037465621479630)) (node (node (lf 1253401) (lf 3375413) (lf 1253401) (lf 1253401)) (lf 12282405043) (lf 7315529805) (lf 1044961022799544484)) (node (node (lf 6375858207) (lf 3162463) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 5704933443) (lf 132507057873101)) (node (node (lf 125906229502117) (lf 3441023) (lf 125906229502117) (lf 125906229502117)) (lf 12819292335) (lf 122610245001371) (lf 1085498367919390896))) (node (node (node (lf 3422724115) (lf 3162383) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 119860995244116) (lf 3288719403) (lf 3288719403)) (lf 12101424440460528091144) (lf 123710025212113)) (node (node (lf 7969714099905612644488) (lf 3359035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363446580124630417428) (lf 5436465227) (lf 128108474212521)) (node (node (lf 1297054836638056472) (lf 3359079) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1414164371814629418) (lf 1531274456545656852) (lf 8855504637150434525356)) (node (node (lf 100617059360931) (lf 136349643374616) (lf 100617059360931) (lf 100617059360931)) (lf 12819308721) (lf 68725718605853) (lf 17114783927))) (node (node (node (lf 46732801122323) (lf 3522841) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 123159932829786) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769540) (lf 6778806339)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 16040714443) (lf 13355938164705535279146)) (node (node (lf 3422871587) (lf 3285391) (lf 3422871587) (lf 3422871587)) (lf 1532085) (lf 136903762026697) (lf 69826438324271)) (node (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 139103053766861) (lf 136904768684216)))) (node (node (node (node (lf 1597603) (lf 140204243271870) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 125356540198966) (lf 102815948431523) (lf 102815948431523)) (lf 11953940565911115702338) (lf 69825498701855)) (node (node (lf 30238247673875) (lf 3457321) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174686377) (lf 138554169589866) (lf 16174686377) (lf 16174686377)) (lf 120410416439491) (lf 1603336999258325028)) (node (node (lf 14832345237) (lf 3391829) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 132505178595529) (lf 68726792478765)) (node (node (lf 55528894341157) (lf 3187075) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 12765570287955625001034) (lf 1657386792661942320))) (node (node (node (lf 13691617436) (lf 3514795) (lf 13691617436) (lf 13691617436)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 1144036915530023070)) (node (node (lf 10330428900450345598984) (lf 3506485) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550856883) (lf 14027432139) (lf 6644359207)) (node (node (lf 12819112095) (lf 3342687) (lf 12819112095) (lf 12819112095)) (lf 12416622745) (lf 14698586323) (lf 130307900350637)) (node (node (lf 1026919682631073957) (lf 92369177608216) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 17114325151) (lf 999920078253801626) (lf 811059))) (node (node (node (lf 5570256915) (lf 3293455) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 131955623329876) (lf 3154468903) (lf 3154468903)) (lf 119310502125765) (lf 123710025113761)) (node (node (lf 7969822190145161560200) (lf 3162431) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12148170901) (lf 5302214727) (lf 136904835670185)) (node (node (lf 15100813471) (lf 3506535) (lf 15100813471) (lf 15100813471)) (lf 11584834533905444192282) (lf 121510599237829) (lf 1957999)) (node (node (lf 100067236438178) (lf 100066832859176) (lf 100067236438178) (lf 100067236438178)) (lf 1515681) (lf 68725987057741) (lf 25233924152))) (node (node (node (lf 46732801187861) (lf 3277083) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 136354072559706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443769480) (lf 811043)) (node (node (lf 837756402579759250) (lf 3375433) (lf 837756402579759250) (lf 837756402579759250)) (lf 135802505322663) (lf 8781650092566125297862) (lf 131407411962059)) (node (node (lf 11476967587) (lf 3457393) (lf 11476967587) (lf 11476967587)) (lf 12550840493) (lf 123709622395033) (lf 132507192090831)) (node (node (lf 128104984289445) (lf 116560312827956) (lf 128104984289445) (lf 128104984289445)) (lf 14161600707) (lf 123709890928797) (lf 25502392412)))) (node (node (node (node (lf 145138219417609) (lf 3162371) (lf 145138219417609) (lf 145138219417609)) (node (lf 129204361715875) (lf 138550679928886) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 12913288357382577569822)) (node (node (lf 87421443301523) (lf 3195179) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959857203) (lf 139654083887216) (lf 3959857203) (lf 3959857203)) (lf 981897982156300482) (lf 130307497681061)) (node (node (lf 2214846487) (lf 3539285) (lf 2214846487) (lf 2214846487)) (lf 11511308765289750265880) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 99517145063587) (lf 3416479) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 122610379350227) (lf 132507192074417))) (node (node (node (lf 148439304618014) (lf 3211529) (lf 148439304618014) (lf 148439304618014)) (node (lf 1417387) (lf 123158724870216) (lf 1417387) (lf 1417387)) (lf 113812943986883) (lf 53332689952801)) (node (node (lf 101715631349911) (lf 3424567) (lf 101715631349911) (lf 101715631349911)) (lf 12550824083) (lf 14027432133) (lf 196819158614054)) (node (node (lf 14966579355) (lf 3473761) (lf 14966579355) (lf 14966579355)) (lf 136901614280857) (lf 14698569875) (lf 132507057823949)) (node (node (lf 3691323431) (lf 109961363914776) (lf 3691323431) (lf 3691323431)) (lf 140200551866543) (lf 53332555817045) (lf 2023635))) (node (node (node (lf 10403111059) (lf 3227925) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 1785946) (lf 7449468967) (lf 7449468967)) (lf 128107668906183) (lf 8302034753247350751392)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 7449862223) (lf 1117020815994978472)) (node (node (lf 15100813465) (lf 3441003) (lf 15100813465) (lf 15100813465)) (lf 12550824107) (lf 990910679573217476) (lf 7584211023)) (node (node (lf 22542605918217) (lf 1376296) (lf 22542605918217) (lf 22542605918217)) (lf 4765294659) (lf 105180088500219139439820828) (lf 136905775456473))) (node (node (node (lf 99516339626131) (lf 3277089) (lf 99516339626131) (lf 99516339626131)) (node (lf 1369121227842879528) (lf 128657893703776) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 58829040083011) (lf 15369789635)) (node (node (lf 1946378261) (lf 3162443) (lf 1946378261) (lf 1946378261)) (lf 9076653869361651925142) (lf 62128917192783) (lf 1071986469458690250)) (node (node (lf 12013854883) (lf 3424627) (lf 12013854883) (lf 12013854883)) (lf 16980074653) (lf 1008925627771322520) (lf 140203773485263)) (node (node (lf 8560118005452542083208) (lf 125356405981236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8338874188302428700867) (lf 139103053717661) (lf 2089087)))) (node (node (node (node (lf 13423018121) (lf 3227907) (lf 13423018121) (lf 13423018121)) (node (lf 1053937981860438178) (lf 1523770) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 140202833862863)) (node (node (lf 86871620378770) (lf 3178801) (lf 86871620378770) (lf 86871620378770)) (lf 3691405347) (lf 5167996997) (lf 128108474179749)) (node (node (lf 4228112411) (lf 3490139) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 1080987069898670284) (lf 110016382146554406048989228)) (node (node (lf 125906229436579) (lf 3539325) (lf 125906229436579) (lf 125906229436579)) (lf 12819325111) (lf 121510733439131) (lf 132506789224625))) (node (node (node (lf 13825851550) (lf 3244301) (lf 13825851550) (lf 13825851550)) (node (lf 1417381) (lf 136352864600136) (lf 1417381) (lf 1417381)) (lf 1646665) (lf 12986944728738600452128)) (node (node (lf 119307817394325) (lf 3211577) (lf 119307817394325) (lf 119307817394325)) (lf 29140480991253) (lf 15906480325) (lf 132506789388489)) (node (node (lf 8191210140627843104918) (lf 3391845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 46734814781461) (lf 139104127590605)) (node (node (lf 10846928735012546469922) (lf 123155503644696) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 9371806279240076607646) (lf 51133398294605) (lf 1728691))) (node (node (node (lf 7748434236364146507923) (lf 3277079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 1966192) (lf 12819243183) (lf 12819243183)) (lf 119310502109321) (lf 1013430876934635680)) (node (node (lf 120407194837147) (lf 3195205) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835947558) (lf 14966989007) (lf 59930565173291)) (node (node (lf 2885984291) (lf 3195245) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 990910679573102740) (lf 8523735147)) (node (node (lf 10920724719606218145828) (lf 128654135607336) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033746499) (lf 123709890977949) (lf 136905708339416))) (node (node (node (lf 117108525703317) (lf 3178789) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 139653010145376) (lf 11879702701) (lf 11879702701)) (lf 12175256455500821782594) (lf 1053967672365564066)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 62128917192777) (lf 1071985919098699946)) (node (node (lf 8338730055520019054755) (lf 3252619) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 2072749) (lf 1794139) (lf 1080995317913600174)) (node (node (lf 58827831877675) (lf 138550545711156) (lf 58827831877675) (lf 58827831877675)) (lf 46734412128323) (lf 9298167940976811278492) (lf 210015244501054))))) (node (node (node (node (node (lf 141841429446674) (lf 140204310257855) (lf 141841429446674) (lf 141841429446674)) (node (lf 96218878664867) (lf 1490998) (lf 96218878664867) (lf 96218878664867)) (lf 55531042086981) (lf 69825498701915)) (node (node (lf 954862087250813074) (lf 3375401) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11879686313) (lf 139653278580836) (lf 11879686313) (lf 11879686313)) (lf 120410282221763) (lf 59930162274341)) (node (node (lf 1319069) (lf 3211601) (lf 1319069) (lf 1319069)) (lf 66524279136297) (lf 123709085573325) (lf 59930565189709)) (node (node (lf 29140078370853) (lf 3473785) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 52232909905995) (lf 1657386792662171728))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 131953878499386) (lf 3020251173) (lf 3020251173)) (lf 1026937276696404162) (lf 1008928926708908190)) (node (node (lf 13745439023113) (lf 3391797) (lf 13745439023113) (lf 13745439023113)) (lf 12550840499) (lf 6241755205) (lf 1062975421309026468)) (node (node (lf 86441664369572614550798358) (lf 3211615) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297257) (lf 5704933395) (lf 132507057873069)) (node (node (lf 810742502202319010) (lf 3473791) (lf 810742502202319010) (lf 810742502202319010)) (lf 12819292319) (lf 120410684874907) (lf 1085498367650955440))) (node (node (node (lf 5570207763) (lf 3211535) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 123159530176596) (lf 3288719399) (lf 3288719399)) (lf 1477220814650114056) (lf 123710025212065)) (node (node (lf 7969822190145161576596) (lf 3391803) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387137825643986964) (lf 5436465223) (lf 136905372803273)) (node (node (lf 123705863954589) (lf 3408231) (lf 123705863954589) (lf 123705863954589)) (lf 1414164371814629402) (lf 119311307530437) (lf 9298240007368015970476)) (node (node (lf 95668787273890) (lf 138548666662936) (lf 95668787273890) (lf 95668787273890)) (lf 12819308705) (lf 53332555767885) (lf 139654621749430))) (node (node (node (lf 29139004497941) (lf 3162395) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 125358956118106) (lf 12819226791) (lf 12819226791)) (lf 7969930299079227113608) (lf 6778806307)) (node (node (lf 120407194820755) (lf 3227975) (lf 120407194820755) (lf 120407194820755)) (lf 135802505339063) (lf 14966972615) (lf 13355938164155175485482)) (node (node (lf 6644129827) (lf 3375473) (lf 6644129827) (lf 6644129827)) (lf 1532077) (lf 119311307448473) (lf 8523735119)) (node (node (lf 128104984289447) (lf 100067638165556) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 139103053766813) (lf 2072701)))) (node (node (node (node (lf 13020446866) (lf 140204243140798) (lf 13020446866) (lf 13020446866)) (node (lf 129204227498147) (lf 128655075131446) (lf 129204227498147) (lf 129204227498147)) (lf 112713432342723) (lf 69825364451407)) (node (node (lf 30238650343447) (lf 3506473) (lf 30238650343447) (lf 30238650343447)) (node (lf 1080961229026328744) (lf 139653681234026) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 129206509461699) (lf 1603340847750348836)) (node (node (lf 1810589) (lf 3424597) (lf 1810589) (lf 1810589)) (lf 66524279119897) (lf 132506252353743) (lf 68727060930661)) (node (node (lf 10773132750418941878306) (lf 3219847) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823216705583) (lf 12765570287955625000986) (lf 132507192107241))) (node (node (node (lf 385055) (lf 3547567) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 116561655005256) (lf 7315234853) (lf 7315234853)) (lf 4899528771) (lf 1843297)) (node (node (lf 10330428900450345582600) (lf 3522869) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12282388643) (lf 13758980293) (lf 196819964149830)) (node (node (lf 14966595743) (lf 3375457) (lf 14966595743) (lf 14966595743)) (lf 16711622837) (lf 14295916739) (lf 139104127639757)) (node (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 990912328639266970) (lf 679987))) (node (node (node (lf 10134659219) (lf 3326223) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 136353669906516) (lf 4228243499) (lf 4228243499)) (lf 128106595147973) (lf 123709890961617)) (node (node (lf 1269787) (lf 3211583) (lf 1269787) (lf 1269787)) (lf 12416622757) (lf 7449731147) (lf 1117024664621449416)) (node (node (lf 10805813401) (lf 3539303) (lf 10805813401) (lf 10805813401)) (lf 12819325107) (lf 121510599237781) (lf 7584211051)) (node (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 1450145) (lf 68725987057693) (lf 25233924152))) (node (node (node (lf 10182981046451145187346) (lf 3440927) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1450033) (lf 138553095848026) (lf 1450033) (lf 1450033)) (lf 8560262142083443753096) (lf 7181459523)) (node (node (lf 981871590655615122) (lf 3424585) (lf 981871590655615122) (lf 981871590655615122)) (lf 135801968320663) (lf 1712209) (lf 131407411962027)) (node (node (lf 12013838499) (lf 3482023) (lf 12013838499) (lf 12013838499)) (lf 12550840477) (lf 136904298930329) (lf 132507192090799)) (node (node (lf 6789194545579406164104) (lf 1474612) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235342531) (lf 139103322218701) (lf 208915598770268)))) (node (node (node (node (lf 145140367032329) (lf 3187075) (lf 145140367032329) (lf 145140367032329)) (node (lf 129205167055019) (lf 139650191573046) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 123710025195727)) (node (node (lf 100615582834835) (lf 3244331) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187619) (lf 138555109113976) (lf 3557187619) (lf 3557187619)) (lf 1053955576194228418) (lf 125909316706469)) (node (node (lf 4228128799) (lf 3359067) (lf 4228128799) (lf 4228128799)) (lf 12416639157) (lf 132506252353737) (lf 68727060930605)) (node (node (lf 125905424130211) (lf 3441021) (lf 125905424130211) (lf 125905424130211)) (lf 11732412989545260630046) (lf 122610379350219) (lf 132507191877809))) (node (node (node (lf 1433759) (lf 3326217) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 125357748158536) (lf 15906218155) (lf 15906218155)) (lf 13423403202) (lf 53332555735073)) (node (node (lf 119307817394327) (lf 3473719) (lf 119307817394327) (lf 119307817394327)) (lf 6863008549520194945170) (lf 14832771277) (lf 196819963920422)) (node (node (lf 12819095703) (lf 3490145) (lf 12819095703) (lf 12819095703)) (lf 12416524441) (lf 981901281160872082) (lf 132507057823917)) (node (node (lf 3154436131) (lf 116558433779736) (lf 3154436131) (lf 3154436131)) (lf 140200551866527) (lf 53332555817037) (lf 2023603))) (node (node (node (lf 14161207443) (lf 3277077) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 1835104) (lf 7449600047) (lf 7449600047)) (lf 119311039013061) (lf 1013431976714764448)) (node (node (lf 10404224882845128286226) (lf 3547567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 100949364644900102929465414) (lf 1117024664621220008)) (node (node (lf 1008894837821505688) (lf 3457387) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 12550824091) (lf 990910679573217428) (lf 7584210991)) (node (node (lf 31339370061863) (lf 119858042454056) (lf 31339370061863) (lf 31339370061863)) (lf 5033730115) (lf 123709890978005) (lf 136905775456441))) (node (node (node (lf 117108525670547) (lf 3293473) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369155862660497452) (lf 131956428636256) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 58829979623499) (lf 15369789603)) (node (node (lf 6241361947) (lf 3195211) (lf 6241361947) (lf 6241361947)) (lf 9076626847213796245654) (lf 53331750395977) (lf 1071986469458690218)) (node (node (lf 15235080355) (lf 3473779) (lf 15235080355) (lf 15235080355)) (lf 1482925) (lf 1117015867454554264) (lf 140203773485231)) (node (node (lf 8560118009301034123400) (lf 128654940913716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 9298167940976811344076) (lf 69826438225983)))) (node (node (node (node (lf 13423149193) (lf 3260675) (lf 13423149193) (lf 13423149193)) (node (lf 1053944579064430763) (lf 119859250413626) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377215173) (lf 140202833862815)) (node (node (lf 100065759912082) (lf 3211569) (lf 100065759912082) (lf 100065759912082)) (lf 3691405331) (lf 7315497035) (lf 130307497435301)) (node (node (lf 6375596059) (lf 3178845) (lf 6375596059) (lf 6375596059)) (lf 12416639145) (lf 1080987069898653896) (lf 110016824881924623630434348)) (node (node (lf 99517413531813) (lf 3359103) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 121510733373595) (lf 1085498367919587536))) (node (node (node (lf 1204243) (lf 3260685) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 138551887888456) (lf 15906218149) (lf 15906218149)) (lf 44535120453701) (lf 1585320401457250336)) (node (node (lf 119309428007061) (lf 3227961) (lf 119309428007061) (lf 119309428007061)) (lf 31339638464533) (lf 15906611405) (lf 132506789388457)) (node (node (lf 1318945) (lf 3424613) (lf 1318945) (lf 1318945)) (lf 9150418326558640242840) (lf 1531274456545771588) (lf 139104127590573)) (node (node (lf 96218610196643) (lf 125354526933016) (lf 96218610196643) (lf 96218610196643)) (lf 1564857) (lf 68725718605909) (lf 135255098540210))) (node (node (node (lf 1220629) (lf 3375385) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 2031736) (lf 16040468655) (lf 16040468655)) (lf 128106595131529) (lf 1859683)) (node (node (lf 102814874558611) (lf 3227973) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835947542) (lf 16040730831) (lf 59930564976683)) (node (node (lf 3422855203) (lf 3244397) (lf 3422855203) (lf 3422855203)) (lf 105015911211163) (lf 123709622493385) (lf 7449960527)) (node (node (lf 10920724715757726105608) (lf 131952670539816) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5570617411) (lf 121510733455565) (lf 136905708339384))) (node (node (node (lf 117110136316053) (lf 3227941) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 128658162139236) (lf 132503030849709) (lf 132503030849709)) (lf 12175328513094859710530) (lf 1876069)) (node (node (lf 10537361557) (lf 3359055) (lf 10537361557) (lf 10537361557)) (lf 31339772813353) (lf 12396644407632502292552) (lf 1941613)) (node (node (lf 1351717) (lf 3375481) (lf 1351717) (lf 1351717)) (lf 2072733) (lf 52233044189259) (lf 1144046262788145326)) (node (node (lf 58827831894059) (lf 139650057355316) (lf 58827831894059) (lf 58827831894059)) (lf 55531042021443) (lf 9298154428528259072156) (lf 1720444884026638398))))) (node (node (node (node (node (lf 1335443) (lf 140203773386943) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 119858981978166) (lf 102816082665643) (lf 102816082665643)) (lf 11953868503918762827842) (lf 53332690034719)) (node (node (lf 954862087519248530) (lf 3408169) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132503030833321) (lf 131957099724906) (lf 132503030833321) (lf 132503030833321)) (lf 129206375243971) (lf 1603340847750594628)) (node (node (lf 14832378013) (lf 3342673) (lf 14832378013) (lf 14832378013)) (lf 66524279136281) (lf 132505178595533) (lf 59930565189677)) (node (node (lf 55528357437477) (lf 3506553) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 52232909905947) (lf 1657386792662171696))) (node (node (node (lf 1679517) (lf 3449251) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 136351925076026) (lf 7315234859) (lf 7315234859)) (lf 1026937276964839618) (lf 1144037465621479582)) (node (node (lf 10330428900450345598996) (lf 3424565) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12148170915) (lf 7315497029) (lf 1062977070777794724)) (node (node (lf 10805829787) (lf 3277151) (lf 10805829787) (lf 10805829787)) (lf 136901614297241) (lf 6107586627) (lf 139104127639781)) (node (node (lf 1026915284316102818) (lf 3506559) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 17114325175) (lf 999920078253867210) (lf 1085497268139327664))) (node (node (node (lf 1812127763) (lf 3244303) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 125358553464916) (lf 4228259887) (lf 4228259887)) (lf 1477224663142154248) (lf 123710025179345)) (node (node (lf 7969822186296669536392) (lf 3440955) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1387139475112755220) (lf 6376005711) (lf 136905372803241)) (node (node (lf 10805829785) (lf 3424615) (lf 10805829785) (lf 10805829785)) (lf 1414164371814563866) (lf 119311307530389) (lf 9298226494919463764140)) (node (node (lf 100066833784994) (lf 139648178307096) (lf 100066833784994) (lf 100066833784994)) (lf 12819243169) (lf 68725987057749) (lf 2039929))) (node (node (node (lf 46731190542357) (lf 3195163) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 128657491050586) (lf 16040452263) (lf 16040452263)) (lf 8560226109437932765320) (lf 876643)) (node (node (lf 120409073901723) (lf 3293511) (lf 120409073901723) (lf 120409073901723)) (lf 101717107859607) (lf 16040714439) (lf 131407546245323)) (node (node (lf 87650737709102135901454371) (lf 3408241) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1532061) (lf 136903762026649) (lf 8523735087)) (node (node (lf 128105521160359) (lf 102266661453876) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 123709890928845) (lf 208915598770268)))) (node (node (node (node (lf 1122313) (lf 140203706269886) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 131953610063926) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 69825364451359)) (node (node (lf 1252017190694215698) (lf 3522857) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1466419) (lf 136355548954736) (lf 1466419) (lf 1466419)) (lf 129207314800843) (lf 128108474425541)) (node (node (lf 1302559) (lf 3473749) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 123709085556937) (lf 62129722662989)) (node (node (lf 10773348923201055662114) (lf 3375485) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705567) (lf 12765561280206010400794) (lf 132507192107217))) (node (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 11879686315) (lf 1638472) (lf 11879686315) (lf 11879686315)) (lf 5302198343) (lf 53332690051153)) (node (node (lf 101715094462613) (lf 3359031) (lf 101715094462613) (lf 101715094462613)) (lf 12282388627) (lf 14832738507) (lf 196819964149798)) (node (node (lf 10671579287) (lf 3408225) (lf 10671579287) (lf 10671579287)) (lf 101716973658265) (lf 14295916691) (lf 139104127639725)) (node (node (lf 2751782947) (lf 100065759117336) (lf 2751782947) (lf 2751782947)) (lf 105015911309471) (lf 999919527894007962) (lf 203416228479026))) (node (node (node (lf 10403094675) (lf 3178773) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 138552693194836) (lf 7449468971) (lf 7449468971)) (lf 119311039013063) (lf 123709622460577)) (node (node (lf 50031738724379) (lf 3277119) (lf 50031738724379) (lf 50031738724379)) (lf 12416622741) (lf 6375989319) (lf 1117024664621449384)) (node (node (lf 123705863938201) (lf 3359083) (lf 123705863938201) (lf 123705863938201)) (lf 12819325099) (lf 119311307415701) (lf 69826572574827)) (node (node (lf 26940786663461) (lf 109962437656616) (lf 26940786663461) (lf 26940786663461)) (lf 12416589985) (lf 68725718556749) (lf 25233924152))) (node (node (node (lf 99516071190675) (lf 3178785) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688745) (lf 139652607492186) (lf 62125695688745) (lf 62125695688745)) (lf 1663051) (lf 7181459491)) (node (node (lf 1286173) (lf 3457353) (lf 1286173) (lf 1286173)) (lf 7010591510958326464662) (lf 53331750412361) (lf 131407411765419)) (node (node (lf 15235063971) (lf 3359091) (lf 15235063971) (lf 15235063971)) (lf 16980074677) (lf 136903761928345) (lf 140203907735759)) (node (node (lf 8560118009301034123428) (lf 119858847760436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161633475) (lf 139103322218653) (lf 16980484317)))) (node (node (node (node (lf 110512261243017) (lf 3195139) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167022243) (lf 109963645616186) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 140202833862875)) (node (node (lf 100615985504407) (lf 3260715) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187603) (lf 139654620758136) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 130307766132933)) (node (node (lf 6375612447) (lf 3391835) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 1008921229322191048) (lf 68726792429645)) (node (node (lf 99517413499043) (lf 3473789) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 122610379350171) (lf 132507057856721))) (node (node (node (lf 1695903) (lf 3178765) (lf 1695903) (lf 1695903)) (node (lf 1450157) (lf 128656283091016) (lf 1450157) (lf 1450157)) (lf 13826064583) (lf 1585320401457348688)) (node (node (lf 119307280507017) (lf 3522871) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 15906513101) (lf 1612349146315407398)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (lf 16711622825) (lf 1744981) (lf 139104396091597)) (node (node (lf 3691307043) (lf 1245208) (lf 3691307043) (lf 3691307043)) (lf 140200551833775) (lf 68725987057755) (lf 1859795))) (node (node (node (lf 12013756563) (lf 3211543) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 1867876) (lf 11879702699) (lf 11879702699)) (lf 128107132035269) (lf 1013431976714698912)) (node (node (lf 10404368998033204142098) (lf 3490115) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930791) (lf 14027448523) (lf 1925227)) (node (node (lf 1335331) (lf 3506539) (lf 1335331) (lf 1335331)) (lf 12550758555) (lf 972894631594852500) (lf 69826572574799)) (node (node (lf 26940786663433) (lf 123156577386536) (lf 26940786663433) (lf 26940786663433)) (lf 5570601027) (lf 123709890977997) (lf 136905775325369))) (node (node (node (lf 117110136283283) (lf 3391779) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369155862660481064) (lf 136354475212896) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 58829979639883) (lf 15772442819)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (lf 9076653869361651826838) (lf 62127843418185) (lf 1071986469458493610)) (node (node (lf 12013887651) (lf 3506547) (lf 12013887651) (lf 12013887651)) (lf 1482909) (lf 1117012018828214424) (lf 1144046262788374734)) (node (node (lf 8560118009301034107016) (lf 131953475846196) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734143692867) (lf 8265136760400524181660) (lf 210015244632158)))) (node (node (node (node (lf 368669) (lf 3293443) (lf 368669) (lf 368669)) (node (lf 1053944578930204834) (lf 123157785346106) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 100066162573463) (lf 3309873) (lf 100066162573463) (lf 100066162573463)) (lf 3959840803) (lf 5436448837) (lf 1062977070778040516)) (node (node (lf 4228112407) (lf 3277149) (lf 4228112407) (lf 4228112407)) (lf 12416639129) (lf 1728595) (lf 132507057873125)) (node (node (lf 125905692598437) (lf 3383707) (lf 125905692598437) (lf 125905692598437)) (lf 12819325087) (lf 122610245066955) (lf 1085498367919587504))) (node (node (node (lf 1543675923) (lf 3293453) (lf 1543675923) (lf 1543675923)) (node (lf 1941677) (lf 139651399532616) (lf 1941677) (lf 1941677)) (lf 44535120453641) (lf 1585320401323032608)) (node (node (lf 119307817394313) (lf 3277113) (lf 119307817394313) (lf 119307817394313)) (lf 1387139475112869924) (lf 8707854109071898132676) (lf 136904835899593)) (node (node (lf 53328528793625) (lf 3457381) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 1531274456545771540) (lf 9298240007368016167116)) (node (node (lf 100616656707747) (lf 128653061865496) (lf 100616656707747) (lf 100616656707747)) (lf 1564849) (lf 51133398294557) (lf 17114800375))) (node (node (node (lf 29138736029715) (lf 3424537) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 2064508) (lf 11745452199) (lf 11745452199)) (lf 128107668971721) (lf 827491)) (node (node (lf 120407060603027) (lf 3342661) (lf 120407060603027) (lf 120407060603027)) (lf 11437233557518980268054) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 6644080675) (lf 3309933) (lf 6644080675) (lf 6644080675)) (lf 102816351084699) (lf 136904298930389) (lf 7449960495)) (node (node (lf 10920724719606218145800) (lf 136350717116456) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6644359235) (lf 139103053766869) (lf 136905708208312))) (node (node (node (lf 117110136348821) (lf 3309861) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702697) (lf 131956697071716) (lf 11879702697) (lf 11879702697)) (lf 113813212455107) (lf 59930162520133)) (node (node (lf 1286299) (lf 3408207) (lf 1286299) (lf 1286299)) (lf 31339772813337) (lf 12396716465226540220488) (lf 62129722712165)) (node (node (lf 29139809902627) (lf 3408249) (lf 29139809902627) (lf 29139809902627)) (lf 16980025517) (lf 52233044189211) (lf 1144045712696787118)) (node (node (lf 58827831861283) (lf 102266795671606) (lf 58827831861283) (lf 58827831861283)) (lf 46734412161093) (lf 9298167940976408625308) (lf 1720444884026638398))))))
set_option maxRecDepth 524288 in
private def p2438119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a223e8c7d115d61a2264ac75b0fed324e3308688992312542d74c8f98b6100c5b34c8d92721a22645c75b0d59322614c8ad8990f31dc553caa71279321627d878499071d6c3574c818e961aba63fc4010d0d31f630085a698f7171c3f34c7983661aca457c5230a4a2b02382c6610e0a1014343485d915e267c42e4c778e061fa263ac1b305bd31ce3df87bc98e30a643d74c6f8cc231b637f8686902f263440b4acb959600ca372c6e50dc2127423d4c6b80ca0b02634c3a71015319e0d686ae98cb1bf45904837906e008a631c6010cad318641287ea98bf2e1c3e64aa99552260262ec0690a7d316e201868698b330443434c57861a1f3240acb670d0d204e40a881298ab1c0c3f34c538f9201a4628c98716d214fa627c3a707a1313603482c09897100c624c687188f2aa449e4c458fce20964128990921f100c343890f0a79310e23c847515813106034818906120b0a61fc3e5095a109a173c16905ce0b4a61ec52b0b512e365b78737171930ee3f5898f105e26745584bdb8a262f6a5b7c37d16dd30e625b84b30d3d30de18e82f0986730cc2f6873b0fe130ce5c88c32986b05442f7865498671fc42f78b6e9617202440683ab161530c625c8420985f28bc2b48a54985b12e42134c2b9846309639d873d184930a66118c278e721cdc612c37d0055308e3f88c2186f62b4a60fc309002202b2569c5e515a5307627184d70f49306e3f6898f129f20bc4a7896f0dbe16143d74c198ede142c3d24c17874e203260ac33502a60322609c56b0cb1304657587c8981f099c0fa4c0d8f4e09743ce4c0b8a3e242e2a0890b104b2094604c97f0f91301e5d887c891df25b44774c058dfa1a7a601c41d0ab530065b0897e97ff08ec0154bfd86661f7a5fdc3330fb92fe63f38bf7969a263a5fac76915f92fce593893897e300cc1ca88cf9092258c4674bef8ce21ef25e0c4c71781248e1948ba2909b262c49148238066208c4264bed81d216ba5f5c7ad0a812fa631a844897cf0a44161488f8e6600aa416c82d111d22264c1888897cb2d3449c4be38eca1fda5f0cbd70fd52216457882f110a07725efc41d0d3d2f7639b87a697b71ccc3d34bb98e6e2ee25ecc7c3074e2dea5ebcaa7114d2f56553890c97a71d445e8c65f0d592f3e32f86b2979b197c3a886ae97430e6c5d04b3b8f822cea5e5c7f915732ae44ce4bc984ca00ea488c827126120ae48887eb105626625e3c60d0ec21ffa5e2c31b0fbd2f0e304863d178313243fb4bbf865a1f7a452c99311492ef65b687f69777264c49d4bb98e7200aa430c93710c12ede59a87f8976b1b143ed46b78eb61ada5d9c4190aa52ec6413898090cb262c4324baf8ea21fe25d6c82713021f2a5aec6cb16b9219e4c6886697571c345904ba9905e26745d3c7510fed2e96417899d0ff52e8e14583d097430aac1794b9f85a21a925cec76f0a1a1e8a5cdc98515c61aba5ccc41f00552e5e3e082a306360bca445c82911152e5624785ae9727104c2a94b918e7a00aa5c7c3370fb92e362f887f097171f3c5c4c7eb170f25fc5c2c99313212e0e5a688a297032294412888703b92dfe412894496fb18143fd4b7b85460c541794b39967207725bac52b16e92de659682be96ef20bc4ce87f896eb17542d448ad905a22b25b9c337051607d25b8c97f0f992dbe1bd802a96db2d3c3e64b6b8a822da6415891096cf1504487c93f12da243a5b2c2c316c7244449b88aa96c3264c4854b5f969a23aa5aec3310fc12d6e56d88a896b31d943fc4b57865206840f74b558ea22d4e3e88b518ff22d3e4be8b4d933e26725a5c6ad164e25f25a4c981130625a25a3c5b70fd52d1621786ac9687197c345488192f622025a0c3210fb92cfe1a188c3905e230a59ec82f12fa1f3a59dc3210fbd2ce64458829130a1f3a478c82b11e12cde2b187da966b260c4d14b33865a1f72598c84711cb25ec4724b2f8cce1eba596c7cf15d32ba44524b2b85461f0418d82f4912f258c44b4b2985260afa593c99f12852c9625c802a9647100c3454b218cbe1a2258fc10d0bf612bc25e86f8963b1efc2b687de963701dc2aa4b19883e2c5e1bb837500552c5629087ae95e712bc5794b1384860802588c3d5093611ec20488f391e6262c46c4b0f8d461a8425d873500552c3635186a109761082585c4e715fd2c2610b86fa960f198437f86e0960b198438186de9607263c580c99f129d2bfe134803a95fb1efc4044afb8cc21b9257cc1ad02f52bde108836095eb12c42d64af389621fc2578c7bb06aa16a2577c6750f792bb63b7880895d724ec574c99312fd2b9e16d86af15cb22d4571c96d12912b860be86a495bf03a42d44add8d0e2b6e414893e95b306cc16d4ad78f621bca56ac6a50d3e1b040d24abf800a062c55f4ad38bc600aa568c37315692b3e37a86fb047e2b36258802a95972114564c0231033206441c4ac78e9a1aba409c81300092b1633b84910df12b0e0358ac1800a2afe0118813131620da55ec7cf05b625f455dc99f115d2ade55b8842957320bc4be87c8956f262c4814ab58e5e1cb40154ab3891e187c2d34ab187161fe2557c1b703722ab60028033102e26344224aab908a00ca554c7e7154f209c4ca4aa58f5e1f2c4b7899f12f92a8e1f383e50de52a860c982d2953f01f42ab4a9d83421a8a54dc0fd0055) (q (ReplayFast.packedGroup 6 0x8c40d248d3830e2c82011c8d30045001646980049143234c450483591a620d2019c9290065207e494881e91f324a447c48e79252239a43ac92910e920f64b1883c9043258c410481d92c6207240dc97b103522f64bd88bc90fb25ec43e485992f62162429c97b10a524064c6895a91eb263447a4893931a224a428c98d10a1232e4c588ca9123262c4484877930621da47fc9931a95059e4c9816691fb264c48b48c593262312425c99f109523564cf89149083235442048c991aa2322431c8d510c50f8649b83e091af24dc48d44d592da13523d7c9790f5d21e64bb87ae90ef25cc3d7486d92ea1eba26ac90109a9212e47e84d4909323fc26a43e191ae0f820b3c87702cd210643c8166824b21b40924033909600ca41ec8490065008e4208022907720ec0114821907a008a002c8210009207e40f8004903b2074002481b903600126eac4bd005536e63308adc919f1d444674d338cbe34ca02cc05700b132462998c909b2319c46dc42e7855a0b9a35bc6670d6d354619d8d90971f1b045c74b13863e3542111c223162534d62568d349ba71b043f04dd18ce21ca43504dcf802e03226e6c48f0b4d372e24786f89b930e145e54b2f8cae19440a9857692e3264c4b88b2e9b8f123c3794dc589d2136c3d24dc38f3e13743d34dc1891e13aa4aac96d12a936de6db87cc9b7f005c0654dbd833e07da453c983114d25464c98950908b1efc40548399ab21d840198845131a20e43f4870b0e12008a6ddc20704d536e639486f3095a1a7a6dbc99112fd36d62898656814f017c0534db38eda1dac01d4db18e461c940154d399a7200ca205c44708920f4c2054daf84aa094c16d4dad872636ae30587fa9b5303e4160483f804624a441f4da78f521a1a6d2c7010fd1368e2db8a429b431e7c25b87a49b3f04b41e84d9d9ace1e126cdcbf719e936662e587e69b2f1d445254d958cbe291a40bc817000922762db8cf4903309cc0118819113923764bd88dc9b27091c12282da91b7263446d4d918d96363e2b787e29b1b1b2c3ee4d8b802e03026c4c5b70fcd361e5fb87e89323264c4c887e89b0b1d2c4084d83836e19ac35748cf8ea61d5401988cf072d360625887449aff13fc55bcab7006535f630087f69af705f415f4d798e0229226bbc14b01ce04ea6bac5b119e935ce3c3817d04da07b26b8c6c70fb9259636087dc928725944a14d6f83ca0f426b6c667149135ae28a87a49ad31e1c6b3c7e91acb2e144b34cc588361a7a447c36101fe2b3a421c98b10861d4c01947418e6a223a39fc73f00521d0202cc0591989358e0198d39113523864c588e0928f260c4a386ae9ac30a641c583449abf009c01287429abb14ac2ef8c3d05ef169c11f80ff15e600aa177c2f70f6a0bba6adc9951ab317343f54ce199c22ac25dbc6b5176e251a6abc5f30be200aa2f7c5ed0bde00aa6aac4fb0e9a1c043c24d5385a604240414d51874a025c1794d4f896e145a487c65f121d35363638c9a9a9725c43d74ae78cce2b9a6a4c1950d41351e3b883b31015351614087710f49350e2908ca69a831ae43534b1585260a444ff4add88062b7458a4d3f896a1e8a69ec1891a6e330a1f7c5a90b560fbc24a4d3b81fe16b269cc98b10852b7656e89749a6f2d6c15f4d3587ca1252699c6ad17e61a1a698c109177134be1d088109277264c49d4d2d95ca0b6a695c7bf0fb534a637e87e69a4f1c342018d258fce2f5429e490d9306243249ec9831279217e4c1885e929325244d248ed930623b2691c6670eb632d245bc8d5116d2d2e3e4865f1695348637883609a3f015c0754d1d8cbe1c3462d4d1b85561ef268cc74b0de92cf659e89429a2f2d3c3fb4d15866e1b4259ac7af0fee2cd44b94d138e1a3112688c38505e1343e4d2878b12d725b44b54c018f92300429e4d0d85521ef2685c6bb17bd34263028cc09a0f1bfc6494535800e002c29a4d058d761e9a423c8470065340e5a587c89a031f641e8494992da25243564cff806621244b18873028533f63a587a299f70a8c3de4cf98eb6330267bc38b05321fec65782dc982f1f0c60b4935926e24d267ac7010fcd324600480e9192133ce58186e099e3103c3664cef8f761244562835f0b5d33b6386868699d70c841e84ce990021bca673c98f0fcd33963e5870d1551338e593898e99c31e144cec99d12cb267c4b24cdf99a61f9a66ec07d0195336e5fb87ea99b31f9c66bcbf70fed335655487ca99a72ea44c74cd18c02333e3a88cc0999b2e14497493b92762c82584c74d0cce1ab2488c911196524ce33c8b08905325ac41489330c6d332e14882be99930e144054cc780ba0fd42ab4cc599521ef2661c18916411bb6376836099832ae43fb4cbf8e961fda413c947104e268c3fb4cbd99662ea44964cbb8efa1bca65cc6fd0d0d2cc62188b310065244648887c8996f01a41614cb583661aba659c4fb0c6d2dfe0d987af0d5e2dfc4b84cb185b632be4d188b3930622ca656c9a31957260c4a34c7183120afc5ad8b2298a331443e740b9817a02e402d496f98e20b6c4b88993116120be417896f0f5d32a600380090cf526061f683e708cd24464888980978b1f045e24ca7880614f2652c74b0f41328e0b787bc99431d3c3fb4c9f8e96202249fc829127e2c8a64ecc111645326e19887dc993304fc31e4c979822) (ReplayFast.packedGroup 6 0x1e1c3c2826f1c453b9e35c87dc9dcb148c33688769dc719e410686f49dc30a4c03582c09dbf0b0407983449dbb219c44982030692010406b4edb91262aaa76cc6710e561a9276bc01108913b5638784f90f093aa60c4865f19861d9c754468d83121a32766c2f706fa2dbc57984bb0b5a3b342ac4ed38ea22a4217bc7f105ee16a2765cc211cad35762ef87f1047e14ac6ae8ecb0e4e1cec01580ff021216b42ac8ed189c234d2767cec506893b2e2ef87f1047e14ac6ae8ecb021200ac57985ad1d9b013c6fc4ecb847e14ac2ef85550ab2158c25d842300560f9469d4ec98cd219ac5564ec78e9e2ac2762c8c913513a5674a87f70d723b0e3a88a749d8317242e28ac89d7f0c2c749c2931d253af6161853b8f5214ec3454ebb8ea22ac275cc17f030a22ba75bcb5b05852d960348b6518b93ad6291852510253ace2e284f49d631d6c3fc4eaf9d4623fc756c52910353aae1c58c889d531a2c55584a715913a9e38e802312c12d3e3e58b4f1be13a960c48cc7977622943458cc705853a8e3368ea18a4e23fa74fc1b1035e2ab274ec1cf190513d627a86369d371a8c34f823d03493a6661c85169d27061415f4e399aae1fc259ac5290a4e034455641d7950e13ec51b40f19c72075c52f8a61166a38bc5208a5d13a6294c4f68a550a4216cc18587cd12fe25f44c38b6111fa2d3449a853f0b1a1fec03480d101e12cd65308e2f1482294c4f68a550a420a4c2d98e971d262cd452c4e978d721afc52d8cbd145d3a566f885b514113a4e33887270fe21a7c25c85f7821a17da742c0690b6614fa0ebce391d0a075c52f4e919be20e2c17e8e8f83663a3a0ebca6103ae27b2747ccaf1c59075e0eb8a549d1b1ae43504e83967628125a0c3390fc5075e71789d314a63a0c4d189a5134e24d44b58cab11da22cc14985371c7e296459a85290a4e0a4c0eb85b5140a0e2c72f45b58f822d020ebc75b0cfa1ae435f8c8314b628bc0d784fb000a18dc3c588df0b6a075c2054e8b87160b7259ac6670eb62cd2744c9a10fed3a1e71f8a369d0b297c74289fd13e227e44f78e3f13ea1d6c6844e8594c238bc52e89d306162db4741c7f71c7e3a063ad8a589cff14b420b83f29cfb23fc6044e399c72295a73dc66714f939c6137878a9cc31d6c53e4e398c460cfc71c8e711cc139e645282be9cef0e3c1c68aca9ceb1ee41794e7386161f2a738ce2f14c2297c4e989ed031238fc52c8c951346229c7388a0505fa2ca2738c1890f82399c4db8309165139b63e08e6c9cdf1f042b38e6d864e1f7a735c0d3158139a617d82c09ccf159c72d4e6590a620ea731c26d027a0f4271fce571c7b17c45b74e399c720e1471e8a1b1c7e295c730ca5d13a627b4729c30b1c6d392e3e68e4b12fd38fe71f8a5687bf0f7c29f853d00c610f424f8e529c7f38fc5204e5f85fa2b6271fc7bf070a274c52989ed14aa148414985b31c7e22c472f89090cbe20ba72fc53f0a7a01a420189b7145e15bc3ef82fb064e2b645024e3d9c7a286a72ec29311fd38f65208e2f14ae298452989ed0ff6148471e4e5b86721f7a71ece3f134138e671c8e3d1cb31efc4064e3d943627b471e8a409caf1fc472ac37d156938f671e8a569ca7102446c866b102503c61c680f09c7b294c71e89d29ca30ab40e24e4f9be223fc4d04e3d9c5e38f2439c143104221ca726c00511d138f60c4852114c2297c52a85b31c7e24bc4d087fb071e0e3407883091c7938fe1498e3e9c9722945944e498b8a391e202853c9c8b0a4c3e68e3f12fd390e47f8e418cbe295a71fc65f11fd38e671c8a5c923321bc0a140f18a4216cc31b8639178220f4439814301e203dc2c6853f121a246271ece3d1262229c5944e3d8ff60e341c782930c6e2f0455588f516de2ca424b88a311aa20bc2c586630cc211f271cca1b1c7238ee4e9830b13d938e64f689d314ae38de3e6897f114a25d271ac9a3176238ce3e58e319c620c1418589e49c63272418089ca9c5f298452a860514a538b614c82da9c57082437b4e2994ee16dc5354e2789b613942354e25842e223a711c4f909e62b2a710ca5914b61d343704e1f970e31da70ece1d13960c3c4d74e1d860e0c144d54e1b8f6615441f285ac9c3328343818a0a9c2f04cc0764e1594f616dc5374e13825a0552708c7410056383e20f86a49c1b098c133817a9c17085c6d886f49c1336c43794e078072138437d82350431381627284e107e5380e09b809e9c03139421c4c838cce320a6fbcdf71bff2a343818a849bfb37c45078ca1141937ee3a686de9bf304cc0754df7951a37cc5424df58cbe1c0c3434df38cc21a1a6f0cde1150e1c0c53f4df187161fea6f7c0350ef937b6274877d1bd700d43144de98cf2189e15387bc8c47189c01b86229bcf14b433b87bc9bcb04dc04d4de3883211926f0c7010e1a29f26efc25f00753776505897513c9376e52985b714a9376633b86790019375e2ab810b0aa5352e154852f0f7925ce2ee8972933f08bc37a499387ca104c4bd496d800e0aa44b6498d8e1a25d44c5cbd70fd1260e01380ea92f71bcc11a874892f31bd44bbc6a5122b05ac48a497583122ca24b9c5950bc208d4015496d80ee258e169823b034d256e2958491091216542118552926f19c42958417125312441f9491b8ac6245e35f87e0846b1bcc11a86fa922b))) (q (ReplayFast.packedGroup 6 0x290c50185b70c0a1fac4ca898f114e2d344ba87f7148e16d435c8d969dbf3c3c5218a4d023316dc5c540478232011c06b40a7814e2982732c251048e077a5ebc11f022a02aa59fc11b1e4d24860208045069223fc1268630814f029c52a483985261fac3f484a91072247c07a80f9068a0b0445388c6923f174c410891e912f03e442dcb2d058114ee25485d312423c8c01140a78a7603c405389d31482216c17e830b0612217e7948a5c90b715ec149885f10b626544c788a711862d345948e9305820d141a187f90ff605fc020824f0c16225c06b485b90b6217e1498b3e90b70a4c3f587e90b9620e442d87fb134626844d3885f114e231449a8b2905820d141a18ac9106e20840bf80411e4e24144488855005a00bc08c811100da080c380863d0156004427f4b3f9ab226544c788a711863b7a437cd5917ae31aa42dc6090c160a4c3f587e90b9620e4564883f1556257c42d87f91346268445388c51e4e0d1242dc2930ec6093c3ac83430e36231c453897490730a4c59f47619cca01b2053c0a713a513d64cc89350c7111ce2e584f4814f14ec07880a708e629041c583091e511b76564886f15551ac635c85b48c6b19c435244d58eb62a22239c0f10a763be405341d3830a0b12053cf370af6029c79a80918526229c160805f18d62ca40bf8e93071a0e3c0488997131e26644aa88c3169a24d40e987f708e63c9c41b834911221d8469c44738fee0e341c782930b963bac555875b1db9074e1c6838f052618243fa88471556206c5648edd08e61c2433686de81230a4c45382c100be31ac4ba8e9316520e341c5838f0fd61fa42e58f27106e20fc7978d3912be18240488349119226a43fb88390eae1c6a048c8a718d6172c41b8d390c122244410885b02fe32ac42f8631040621dc41c86dd07ba1fdc04889a509aa18d405581d30d613cd61c58a411e533a0c78fc567136d21be3048eeb1782172c439863c8c631b6c10140a78af6231c4ca89a31e7222a445188ab1116218443787eb0b961fa46ac857b014e1fdc2bd8be30c61307e24485168c630e341c7883d155621ac79440a7871a0e2c1c782930c1218c441e8aab10d6216c56482270692035c60f80a690df15ec79c88a91116228c4ca87eb0b9616c43f48d591346231c1c6838f10de3cd478f87f71e531fac2e587e91ab20e3c1498ac9030a089c115834901ae012c794882e9e6b0e341c782930c0218245558f3514813ce64ca8f329e6f3ce479b89949e7b107435347618ec2080a79ccf391e6f2ec479b4f3b949a14ac2aa4f398af63ccc45689891e6f1f3452e4f359592089c1a480cd18793cce4d188c70fd6172c6ac838d071e0a4c5948e931e4e05fc564883f06922aac44c8609040620e43fb4f31883a154a797cb291d263cb60bf8ac09e57105c2a94f298d52076a793c2931d260b0441080411e4b21ac06b4f1f934624c44388f1f15553c8e5968ebe90df268c498886b10ca20f443786091e3f2f040a1863c8a772984078853b1e3e295278dc2931e422d644d189a1114e2e144628ee11d261fac1a285cf1e36219441b4f21852620f469c886b1e421fac3f485cf0ba220dc59fce93044e2cfc4514f21852626544c788a711863c6c1a24f1f8b8e1fac4c78b4d0ff6182430587f90526230c1a1824f068a2654453890d0af63a5c41e8aab10d6035c03582c50a7e056c7814f1d80d60b1278dc2931dc20b0478cc06301ad3c46162853f02fe3c0a74bc52500c614fa29dc0f11e2214ec52a4e6395c621b229dc9d31e1e0c2417d85c70fd6266449a898f169a265c4b58995114e24f41c6838b071e0e141498eeb1d2e26bc5558e63137a062416280630a75398e2da86bf0d7226cc4e084fb0ea2398a74bc999126a265c4b58995121a24f41c58e9703123bdc78c453b9e0e14ec43b4f199d0615bc5174e97870a3a0c78c856f14ae3a5c51786b90fea296c27d8e638f16398c31f4f198b6a2812788cf1113ae277c78bc5c718c13c461c6838f0af63c4453b830b0f963c56185829312fe25f45c288a5118a1fac3f48ebf16523b8416084a902fe018c29c88371076206c4178865112219b406b8f1384060d22788cef91e1d132631c87f70c6e04f426483d11a7208dc437838301de050a787c5c70fd6266449a898f169a2654453890d071a0e3c1498b291dc23a4c160817f00c60fec775c6091dd50fee69c83fb155503c607889ec9d9b177c3f8852b1d993c3633089f49e171d444fb4c519a722aac7608f0b1e063142785c06700c20fee41b83fb102d3c2647a8aaa9e0f199433188169e0b1d6c53940f181e2297a781c5230a4a205a60fc04701212fa6455886116d222a44778adb00d200442018ef717d2307a780c6710d4131960b8821881e303c46328a60991b19844178c8c9dff0ab4157800c9dfb2ae43fd4efb857a2c8a77cc30b14b93bde201853d0f522c8a77ac24904a6076a779c3d911fd3bc6292806318a10fee29183fb0a79225e43588970eb6080a775cbc10c6d319614989d306fa31946148ef118453a7664a8a5898cb0df46118e9d0c023bac0c48c6512722ad452c8661105e147c3f782f69d3b1fdc4d2896b134632ac49e8c231d3a31947754e9d86fa062474e4ef1956a3bbe52d874f14b13bb60d68c829dd730ac52b4e9d98561bf46148ab514fe29f474e87869dd3) (q (ReplayFast.packedGroup 6 0x3e941c68293175239dc41d883f0eae22643fb89a31342229c4628b2905822cfc0bf886f1036149c7e84ec58fd61fa47d2870117521c4c1c68fd91f0a1d5c59f8ec50fed2ea66d48ba911453abe149862d1e421fec4d189a1170a23143f587e91d160d0c1a28eaf05fa3c4a757c0f5095220fc4af883b114e0a4c4ba8b2905821c6c0bf80410db6206c7578ee5123d3c861c58f139676283a29dc94f012214ec7ce49a980d639da2bfc60f0c1a0a4c3f58fa50afe17042e183451592232455589a91f7d3b3e1498f1b1e4e3b3c7df4e378526230c5a683451f7e2d6408e8f208a7714ec52e829306161f2c4bf897d170a22944628b4d0fd61fa47d282bf1f7e1c4c380817f175e36a41498837167e22442bf8f128a770a4c3168a8f061638dc7398e9512fe25f45c288a5118a2d343f587e91b5212a441f895f0e3614ec36cc3430db21fe229dc97f170a1fac3f484a9114a0c2c6d4838f071a39dc3068f150a753f7e2aa8fdd8b621faa7edc7eb1f4a3f662e885cf1ced3f5e2e085c31ced3f564c788d50b153f4e464899a9fa319a443b494f929e274a7e7cb6910f1394e0a98654988317a42ad85550cb619543d984db09661f6c22b8518929f394c0488c41129e297a747c44d07c6108a687caab157a343a61ac52b0baa15524a7c29314b6253c2b6855f1f5e295c4db8a4103120c240348fb9058629644548adb1a0d253e1498b3b186a253c17e8293167630d44a7838b1d1e0a4c59d8c351d76253e3008a0b1f9e3ee4506874f0cc21bfc683894f12713f3e50385d91846194425b8b6e9f970bf47414c358c0230d2748c6550cb6136c28c4c419ca6024452d8a5f05263ebc7dc8fcf134624f44538e910ada157c6208d0714ad310653e89bf18822922748cfb916763a447e58d078312341a748cb3b1d213f3e6508a589f9b2d8c2a04e919d2228327e5ce911415394e72989d29f9331bc5f28ca09ca7297c0488e5314b93f1e56d886c9f8b25ac3c24e539f5e394c52b4fc38806295a7e0c18903b93efe1c68fbd8eb21fe25c8c73b17213eee2018c6e915723c44554fb99cae3ede1bd85ee9f6b3ebc0484fb38e9e1fe261acc3518653e7652d8f9d14b93ec627e8023120d3c761498f1c9f3b0c2c7ce4faf86fa30ca7d6c30b16e116ee2dd853c9f5701a42a04fa98aba17542958f309a1f1d641378d0e9f4f3e946ac88370b961c4c3f34f45855a3d127b2c4fb196611cc31e85cd1ec93e9638a87e884a733343f342498492094c0ef4fa383be077411482749a1f343c3fc4fa187162d527cfc66b035e1aba7cec7cd175225f27cdc3e51f3312b42114f978b523e567a185589f273bfc3de44f589ea1faa7c8c637022e18fa7c7c4f9094e1e127c6c66d10353e2e02e85589f1300fc047463182ca18c27c3c5cf0ba23ddc73b49178ade245a59fc83f11320a4c59f4f85914622b45a6899b0fee1fac3f487570b9e174438a8e769e672aac3a78f329f072e144584f818d421a9435f84209eff0c246264f7d8b8e29027b6ccff0c712cfe5948b3f1ed93dee2958e2e92931d94217894917c53de620e855683a7000402081d304053dde13887150f0d3dd638987849ee732cc66687ea9ee31fac66686369edf1d4452d4f6d869205fc1014f3989f63ce27b5cebb14253da627d878a9ecf23544964f65827e2b2a7b1cdf90b59074e14981d29ec3158c7984f499e92169a7afc71f0d3d3d7618589d29eb7171c5c54f598d4a3d5e48a86f89eab14cc15787bc9e9b16e47a64f53957229727a8c2ad1e9f19e43de4aef855a2bba7a6c0cf0b193d2e3ad8a8a9e9304cc2d64f478c7a128431c4f4583860bc27a1c0fd009e02027a0c4fb0f0a1e2c11582729e7f037c0064da9852636a279cc7510f093cde1c68927871e20f641e89270c213cd65558f339126080a794c7cb12fa2aec6444f238e4e1a92783c29318d53b7e18587cd15d23b8274ac30b1e453a2e3f48227068539c63ac8e70957b0e3c1c68aaa90bf0a647454091812227b2264c1b3157911c6255851681e3061c38c8b208123024453040a788e2162a048c9d30122029c07882fd06160c24264885f14c6282453b89bb1cde38bc52287fb1b4716f466d485f9e1e29ac42f8e2f175a3be2264c09106120c2c17e80a7052603c41c7838d0992298c5048a77137639bc7178a450b7a14843f58995131e21dc46a8b4d0b1616343fb84cd01a62aac7838e9514e1217e5038e6f1371132604882fb05fa0c2c18480f1014e217c1c6838f070a0cfc3f28bad0fd6263c4cc8b4d126a38bc2644bad8b8e368a048c9d301222952490c669103524664bf897d118a2d341a2857f0ff521be46289208123029c07880911e1e294a048c091115a266c24cc7eb01ef16dc52940919dbe21bc1c6838f05262ca474982c102fe02442db86050fd6263c4cc88d5169a24d424c87eb133224d44c78b4d1dd618e469c80f7123102461c58a071e7239bc04889b890df0e341c5838f070a0a4c3f2833f175a16dc3f58995131e26644538bb111aa2d3449a8b291d260b040bf87cb1e521266437805f0c0a3bac31b8aab1592205c24c85270b153ca6508860513860c7c2644bad94d6317c5968bad1e653b7e1498edf1e1e290c2e387eb131e230c5a683430ff21fec5ac824f0c163c82787c5b70c0a3be63f58bf70ff53b7e1c58edf1e1e) (ReplayFast.packedGroup 6 0x1f2a80cc74d0cce2dfa80bc25d051936ae1c78daaa02b0c3420550138eae18243fb501186a60862807c27f04d5403630b880ca01707041d182eea01320943f44daf872236bc3fc5007842a1bd2802cb850fce2d8447f867f0a791f4618581890cc21f42801c1890fa1400630d8aec9fff3ad443d818c9ffb197c0d98e2d116222d45dd888b11de2b8c34381df08921abc37e826d09da33f27fdc6630cca204a5f4c18917d20b0a7e6c18908062c8c16187a91f993fe63a88d689317262c1604b2d8ada2cb27fbc7210de53fd61d0880c9fe7094c6594ff1880a0ff45604fef8b8e1faa7f6c82f131d3fae27085ac9bab08f46ea4c938316324a7f4c72b0e5200aa7f3c6c508d93f961f584d908713f8e1bf838100552c963f8837f07022c927f0c7f10d4204345ff4fdb9aba177c3f8837106e612ec0154e858a423a127ecc51508d53f461f184389f97265449e86869f8f25143574fc584660d827cec2910cbe330c0d98939164e2aec35782df1f0f0b6c08f88ce96931e145a487ca9f0b049c3294f37849605841004f3583421a82687c65d0f6e343c3434f339776259a4adc52b186a17547a185a912b616b2620c5e90fe208fc620802b096e0f2c32d4c41820a04246204f278936101a790cfc70d0d3c760d08f1b8e561ca41698f15821200aa55fc183157d3c4e38c87e89acf199414a88fe887b1c3432f8751087a1ab44c88944887b1c346b3843c92870c6c178443d8ea23c4c3fb84cf087a1fe44a181230cbe1c343c28d391046240c4748f150d0e2b6c4cb87e7094218bc27e4f15899e0f4c2184f138e1a361a21ec43d0e1a359a788cac91d2510f63a8865f0e1a1e1421e8edf8d0e3b7656d89970fd1250e3a8870d04a2091c5e689430f0d3b3e55d882f05ba0b6c334808b011a2aba74ac5bd05822d8c29f4e93899e39ce0918aaa9c6f0b7412882de98bf017c14b82c0975315542ab810d17312b1e3338ac6967f1a6434d84be83a738dc04881d314ba0e341c78e73167e3b744db856114812cfe149830b0c5a102c76741d38a76024419f8e370fca0e2c1c28e9503a628445d489c283a738dc59f830b012238dc62f81d2965b054c06541d386162cb43f587e909520c2c3168e931b521f2c4be8b4d03a53a5614983091d2a3b7c52e4ee58c1a2f8a76fc0911c6e18b47674edd92fe2e143f585bd1e293a562058a5c967f0c2c1c6838f05261f2c4bf8e951dbe2e1445288c50fd61fa416085bd0b9e14e447f8f27167e1b6c1a44ecf861239cc74a897f12fa2e144528b4d0fd61fa478384a903a739dc0e98be29d8b17ac2f3802a9d5f0a0c01d4e378a76024471b8a5e9d07157c59d4e3786fa0dec2f78bb90fe1343e1fa855299a718343fb4ba982a60c7c1e8823707060434084865b0196145400e4b5f8a26196a574c7310fe126a6290894f92e22dc2482c5210b1922ae026808090df144c328483980ba216a36cc2890f4514ee01789d2881701a462b8ae9058107660ad8225040505967e28996814f057c0c7402f929e024429d80a714b60764017856d0abe0594205457f96ee263a205c293148215fc4ca88a7081515fe14986d91146102e7bf89b6805f3f2c01743fb81ea247a017c3fb052600bc2bf83fb0db2228c20546d98fd616f471b440b87f61fac2e885cf0b7a0a4c767811d02420d1446388b305ba3a0a017c02f0062183478d43fb852618b41fd840b0aff26544c788a711862d345948e9306860d147df87f902fe0474799440b8afe20e21fdc60d16b22fdc41c41d994b6029c149862d0fea102c2b6855f07f60c244da86d91fb62af44ca8997131e2434453896b169a3e1c7bb81d91e221c4c4d443fb8526290436c83fb115a266c7ed43fb871a0e3c1498ee116520b04749817f00c63f647ed8bd507f51b6626784c7185e26dc0088f7f1156111a0ecc8a7121a1fd43c28bc1157a3e1c79b85210db235a47bb81d91e3a2b2236cc49f0a79102e1c58e8283a7247c3068e7681a7231c4d186d8814f0a4c053856d0abe15a452d80d30ff6268c4d088a7170a23143f587e91f4a0d0c1a287130e02059407a883f11322ca40bf8203005a3c9c0e8c5bd1481034e0698165861226da069ccd30fd21c4c7d287eb131a2ea406987eb0b7a3b12069c9b5145a20ec73b801111ba1d5c27887f716be102a053c2930c5a3abc05387fb1346268448688a719562e1446287eb0fd23e941a183450e261c0407a8821107e2b2441b886b1132241406985bd03a205941018eb5005a1d6412580d700c61ad468784fd087a15020b2c8a702fe0594162853910ed0746017803103a6035a069c0f5106e32ac149862d123e1d447cf80d2814f3abc669838d05261fac3f48fa50e261c0405385c31fae20fc41b875711321fdc4d189a1195623147cf82030692034e06985831fa2204a053c7e90e021c4c7d287eb014e0e341c78edd0ba23f647c28821107e21ac44c87570fee26944b589a1118a268c65582931f3e080c1a480d700c60b140e881d910dd3b76149862d123e03e407a87510fee268c4d088a7195623141628f9f06923cd40ec81d10eae1fdc4d189a5195625ac437c78b098a1ad2053c38d071e0a4c4378995131e229c46188d5169a2ca41608e930fee32840bf87571556224c101834901e601045648edd102e170459a80a690df1fa438087130fd6)))) (q (q (ReplayFast.packedGroup 6 0x11a423584b3084d46a600b81f6a34f005c0fa51a584ce00ea87bc7030e1a29643b48a5a99272eb43f343df8f520f7a0e9c2b703a500be0e6802e97d30c245f4453b8fe614ea3bcc2b721ed11fe33b847e8eef1c1c64945f98eee00e43bc45f58bea009c2fc41d3839a074a625c65f189500be3f9802e8a770adc29d50f78fe6024223fc47f21ed3a561498e94a0070c2c801499387ce264a877c66121dd381e2748e069917199c64550eb8cf243aa83bc7bf20ed402e18e900a9e4f0f5479351a38f7e2982318c2270c6139fe3398e7e98cb097c63251018d224402808c1772021427e0b5909ea11f014c84751a180e2016a8cfc1a50d494676233800b0871466e3e187bca33326543f55197864e245a8cac41d0ab145ce18a9172a3270a644b85191871638b28c7c0070336354a8c6c2b10f79462e6ac8e76a313017c1614759848e1d62831d0630f092fee5fd8572a30f1f0c15583b105e146160038080970300445c08cb6a3070a8c6a98beb000e425a8c0c6b9166545fe2e38cd4a2fb01a417f82c0a2f701f48bcc32f05a545de2d88c44a2eb1efc73351098cbe44228b9c3a705e11a3617e81890d1a2d6c59451718aca15528b7c2170de9369e5b08bbb1b4d45b60df82f0a2d70cbc2b2807d1b7d3e763868f9ca2d31da48b3c3a11015228645082729b4f369c29e516585220b7a8b1c40322c3171c624515f8cca0564344515d874e30da8adc6610dfe325a8acd1551a71455e3048be2a2ab1d9c3fc825120e9454e2798757169145461fa868692771f2449d897ea15342a43e4514f8ab615542968422910b221416f514d9cce2efc040514b801202028a4ccdb0ff1451e25484a30c7d45161518942a28705a40d351418fa6154a4a3c1b3128d44fe39087f08eb31d643c54ae18dfa2b8289ec2910581264e20b8992a277001c07551398dfa1fa289bc5d10fd544d62e783ff0a7939461798e5105dd44ce29887bca2631d641c887f895bf14cc56f512f934626844868b850a7a1f9c602c3f518092f565ea9050a22b44544bf44c7898e134c3c2512d8922169a895c65f18b544a633386e0a24f1d445e54beb85a601346a9440b861a102c0348beaa24b04fc31c43ed87da10e2891c2f903ce0bca890c7c915d61a2a88fc7030d1144763dc87b1063a0bca88dc5c715514466038857898931c3462451178b8e34963808d24a22b2e14889c5bd0fcd44461f38426a21f03a42d6510d9aaa171c4b38b8519e9442e27d84030f0a3ccc34351098b8e312a883c935196544161f38422a2070bf469e510187ce42b287fc335019143f606580c9009a028287dc07d0aa943e62358fd108d9220e0198883037543de39484150de6139c1f950f585161e7a879c7c10d8e43c619287dca1df1bfc36f4f9995463e62876c9ff1456348c5115097a12e0bd2875c2170df1438e169810921c543a61b5836d0055439e153867505a61a84351810921cb12ec871c23f0055438615890df856600327dec7b10de9091e1238fbca1bb1ed41b0810d046600aa86dc3310666006286cc57321af006423350d591ae269a869c6750d49434629990cf8a620032866c4bd219704340154ead8a4e3ab2482c6050f9225fc4be89871a12300447e8b4d126a101420189050ff63bac31b811b04aa35fa864d0c706e217ba863c7f106e62ee2862c5211549430e1c08ab4a18314542ae865098ff1c5c63f50bf8756203285ec6730cea003285dc28b0f4d42e628a865aa16f008c4b0871aa16b1f2c5758c6e9fd714ac7f58c3c80ab01546f2507f8f761ecc83f4fe588da3f9423450b382120202858cc89143542be22c8c309f3b0bf47ce50ad8976108a855c565010142a64bf8bbb20b5429e2b280c2a14b12b4249501184664042851c0ff01d5427e1188218975f0e145d74107820e05525bcc30105222de2739c4c71ce52afe20283fd157d234e59088d3213d3bd60d88ef50d5d42860c3909f83022b0284ec183052a0b0a84dc31d05dd4266362908ca12f41a41794b6780d22d9a84ac569207d424e36387e2a1232f84594508f825e026a7e6c12f01d91e3e3c7865696cf100c5b38fcca11b15a43ed508b8b861faa844c60f0ff5421e133880aa10b052c1e8508384b20f42840c5bd180141fe17882f5074a026a7e6c1891f9a1eac591507d87f2198c345507b8872119a83cc3b1101541de2af87dea0eb197c357507389ce203a838c6690cd6206a837c5a720db13a4379506b8ee6187c4084117822a045c3fd506984ca0712833c2670389419614b88fea0c7301c4b4506182462fc282fc14b0ca53c8e3388f22a0bb0a7429288fea0b7197c3435059898a140282bc3f71581415630d88089903320440750538b7a1faa828c5210b7a14fa827c29118e9413610a8360a09721f40c75049899e1ab2823c21507660d82796c1851e5941161fe881aa087205c7494be980d22fa242ec0a910ba0b7a820c1b31f8d40fe36287e297832f0427e412187260b7409087faa07b1c5c346903b894a1f9a06ac04101a940e61c9808d05b940de13381caa06b338c64150338a561562818c0c7028e0282817c5cf0fcd40b61de82d2a0570c047ad502987aa11ea813c66115493a562908e94a04b0f1432a4b1d86722c72811c7b3101140862e38d12a03f18842d3501d8c3a203274ac0691d29406e0d983051736) (q (ReplayFast.packedGroup 6 0x392c87bce3f14b1392e330874f10da25545834e458a8a286c6c28a570a3e39144f64c8d9c7a151450d837913da0a4c0be8d8514ae147c3f88e3f0dfa323452c4e1785a601f44db4d858a8a286c297852d001a36140cd89ed032a274c185817d1c95383e4a78a589b0b0df41bd8e0e999706fc36a476386fe0e0470746e38c3a00ea2a2c52b14a61edc927897f12fa2e145a686e31b0a29842a28385069e1fe45ac87fb24b61d2c3078a5f0fd21fac37e84a90b861bd452c870b0ec62b2a2a2d24f12fe25f45a690f714ae1b8c6c28a61130a2b8c5c2852f0a5a00343dd87b70a8a03bc1b980ff14be0d843f487eb042e05ac37e84a914b21a8438586bd1592274c3ad8c8319163ac43fb81b11d251516927897f114a25f45a690f714ae1b8c6c2852b14a62e14925852f0a5a00343dd87b324d20d8492d80ed1c2e297c09781270fd616c42db8a550a8a05f40b4819b05f227b46658a048a8b1d043db86a50a8a1952934c7b702d6082c7085263873a00ea7e6ceb114b136161d090f714ae1b8c7e6924f130a2b8c4bf8b850a5e14b4006852b14a61eec3d987b71b0a0dcc08680ff020a297c1b087e90fd605ac37e85b70d4a1a8452a854510161e4432d4d85801a1d040159263033208cc52c817b06c206b470b86671b0a1aba7e6c52f0a5a003429587bb0f661edc01380291c2205f40b4816b033627b45bc8a0507620be47e683608dc7493c4bf8b8506d2297c89c86e2a4a31dec40846e38f661eec295852f0a5a003487b8a570dc649443db92678d4a499620f9260a4c7085c37a90eb0ee6124a930c36724bf0d94015525d940a0a444b8525182fa05a40b5819b13da0e841b0836701da2de409782f9140930ce1b9837100552ebe3f8837317211b8e52d90f714ae493c4be8b4d12fe25445c2852f0a5a00342958a5314c22ebc52c8ca10e9e3dec3fc8c3303f205ac10586e324a2297a371ccf50e0215f4371525186e6383e3db802b1722383a619c3850f760d8407f8da51866297a5d7ca610a56296c927897d169a14bc29687bb0f6e2ebc006821706c2498c44750f7a49e25f45a6898512d625fc4a8833f0a5e14b400681570a56294c3dd867d24a243dc530925d14b6498452c925f0e961fe41c2836124c703fc0768def806e37ba930c6610dfe32843a786e10c1e18343c382431556224c111525f8f6e24cc37a8ad1047e12c43a4525da1ee29842958a5324a2493c4be8b4d130a2b8c4bf8b850f6e496c52f915998ee1fa43f58a590dfa1c6438b85c30dea20dc3a587f90fee048c3069158a4b729842958a530a5e14b400687bb0f6e432452a8e2f16fa1fdc1c2874b1c4a3a0287bd0f724b30da452f50f7a4a2493c4bf8b850a5e14b4006852b21ee296c92ac70d0fd143de92a90f70fd149563db8c7714b21bd43918933092613848115251a49e25fc4a88b850a5e14b4006852b14a61ecc0fc8211042e2964330925114c2495452f87031b121b8452a874b101620241da92578c3600ea92ac52f0a5a003410b8a59041607e4927897f12a2355c8638a5b160e494453083a10e961ecc40552538e9a296a928c52f0a5a003410b8a59249e25f45a6897f12a21d6c3f9852f0a5a003410b8a590cc207e458386e10fee296c3818f7b2192297a927c7cb2497492c5028301249b0d8c4f6524b85f614bc296800d0f761ecc1b189ed0616274c0df924987360bc2923c8c51ac14916274803aa4870bec1698e30a4831db401d523f80e245c291eca770b6629aa91dc5230a4a2aba91cc18b057d48de39086f6a46b17842ee802aa4671eec296852f05a6064c006511f8cc2447a918c23b035148be30f922d8c4200ea915c80b234a0be2914c1a11e6a1a8c25d90e2a44f06cc50452258f621ecc6ea52238caa196425a8518a443171c62a44ef82024722223c42f09de111a69bc2fd0cbe062469b868aa43f197c890521d8aaa15642ae8422a4370abc0038b2b063601344b152198bba16b290bc6f90de6098c10c52118de6484437b52158f62200c37952138ed2382437b880b242319e4907c261043148362f18fe2a187430c3f84dd5883a3cc434f86a31bae3752905c7bf0fbd424e19b9092a413122401585db01b616a2903c1951c194816158800ca407002404d49059a1216cc29087511209472609791c8a40303ec32b51ffa3fe27da8d3c6c9234d47fe4f9843d13f547f618389e4a3f704e48ed51f9836606dc0c651f782a619622c7c0170ae903562c7858b023a03528fac6c90f4d47ce1d591f1875200ea8f7c13500b5094e3d2879f09da1bf41298636a3db0cec6df447189ae11c28f5c9a115610b861c5829905c147a60a5803aa3cf192c0a88db10f4547960e08c369a67100c69951e391fe26843ff51e199ae31528efc46f160947763ad89f4a3b7185401d51d986420bc27f3c6c50a2a15a481f865106720cdc00c8fe708d60f8c61651d7895e12528eacfed0fcd474e5128a21139a3e744ff51d1944206244e64ddd9bba272a8e7c5af0b4e040407551cd804a17fa8e5ca250e1a28828e4c05301d5471e32f8c48975b2eb452285bd14c5471625a85fea387135c255851aa38330fc2d785a7020212e42ff51bf9cc62c228dec1c105e146ee19291b986c205c40e251b7826e46928dac3b7236146ce3b98808a3631dd440551af84d21dea8d6c4392357) (ReplayFast.packedGroup 6 0x320c52c530f9526209c5435309839205ea97dc2eb0742002c1fa8427187e109425990eb089a1b2c98392591cf6180497d4e7b8cbe39ea97dcde1070a0e6c53087fb134624f4655868714fa27646918a0aa5d72a644138a8a85d74c0c97d869b0cea0e8415883f525d6138430a90eb06d24c3428f87bd05d616b2975d2fb0d3619d41d083f525d64c1422c844d08ae4c1c24793090a3e1944986d11714bd4c2e2e38c00a6130ac43de85a905d71f141ae82eb02f54c1e87585f909d54c161d0800b08424b8c25690eb0bf14bee97d930386a23faa980c7c925ff25fc4be8bbb169a2e9c6fb52fb87ea30fc97d52fd837e05ea97dd0eb25ed4be63e287bca5ef4bcc97652f58b8e29c2979cadb130a4b7a978ca9115322a2c7e48a82a5df291c5288a491f92292a976ca5714b631bc52c511794aa290452d911714b14bae974848118654ba61a885aaa5cf0a4416d52e59402283c5068d5514114b8e0058421095a12cc970c43509d54b7e3e48a5ca5bb169c2958427084a12cc22684eaa5b718640958652a5b3115425984209d9f17548604ec99d9e20bc1c88ec8a5af12f437952d58056122470452d3826a04bc1b052d1825e014c05052cf8dfe198479052cd804e00a41c152cb902e4b12964cb3d20e94b1e1598360a25b14c489652c5870e0e2455552c38dc225444a252c183621d7c35752bf896612e432d51bf8cce46fa95ec27f25770e8c1e852b98a563fac69a85ac907320e42ac52b78a7a4ad62908a52a567103423384ab07e54ac601a80370ef5304e28a8c12a55f0a8441752ad8f720b4a586c195161930164b588ef0f0a301422052ab9066004a954c123098e00cc46883989cd7033c73552a7987e119a952c3b90c3a20427e9c7e91fa60d12612cc250fe14a8e3b8880aa54305541e8529f803607b294ec1c105f14a6e0c18812a533155c6eb8080a52f15640588552a52b09fc0f652938a32196a948c25b0f452bfe274813915fd4a3e142821ca51b1374232528b874a4a261d1803aa50f21f441d52858922485a82cc37702a91116222905908914a0e151831723794a06015841f0aa549fe6a98083004a069a93ecb851b112ce61878011167149ee2b08ec50aa949e60cd82d2967f0b4c4b18b3f162d49de0d190e30d4949d61d88810a41318649045273855249c6153800ca4df1bdc37981790431492e18f8ba0a2b30eac4054fd79fae16a2858c52b187a3f5e2d380e11c2f12240154c8da0fe06fc0064b5b8be23f8a0a4cd0716b625d209dc1490772025c09d4aa1832a1a8a413c75b104e320a437c5eb1b611cde3f887371fc51aa619b8549940a42c44e94547996628ba2a2c19b0d4912662958a530a8a286c6468a5f093229843e4854715423f5c502838524de49c492589ec8a8f1f244be8b4d130a2b8c4bf8b851c2e296c24c8a61191a297c2a28a1b0f8e14bc296800d0a56294c3db86a902e205a42a3838b140a06fc4e981d313da0ddc1ba91591c22295a2a3c52f0a5a00342958a530a8a286c6468a5f093229843e4897d169a1aa40b481ad1576385c52d87bb16fa1fec9388e2d14aa18044f68a05062a0b4c58b85470a9221ba354c7c912fa2aec5a6897f093229842a28a1b0f761ecc28f926d24de281414c838b05b61aa447f526f8f9225f45a68e1714b612645308c8d14be14ac529854514361f1c29787bb0f6649bc1c283a3074a2df43fd803b14aa1804286927113da0c5483f856123ed49c64bf8b85052624643f5526f92fe2e1453082f1186e0c544e989ed05261fac0e98918a4db29843e387f915620e1450282f1186e0c544e9926b83a627b2925caa1140a0bec297852d001a1eec0b481bf05a6274c03e830f136d3f5e5508a0505f614bc296800d0f761ecc9254e17893229846468a5f0a8a286c2958a5319a6385c3e54cd392fe25f45c28b4d24d63f5c3ab8cd29faf3e947eb87eaa4d725f45a68fbf12fe2e147d287fb16b249ba70bc781093229846468a5f0a56294c2a28a1b0a5e14b400687bb0f661edc17d8aa1140a385c1788385074a0e8c01d84c124d627b4149853b24e20d0c0fc926d02f549c646288c91342266c7df87fb1f4a49be3f5860f0b82170c565526d832a49a2935c7bb0a5e41fc24c8a61191a297c296800d00fa0b4c0cd9269887a295a70bcaa1140a0bec24c8a610a8a286c297852d001a1eec0b481bf13a614ec1878e1713d91266297852d001a1eec3d98499132a2ec43e582fb154228141d3924b85e20bcc0df89d306160c3c4f689b700fa0b9a725c76f0075126624c924b14b62a8450283a71c952a8617d852f0a5a00343dd8301060e0c144f689b713a601f4550524b991a297c295924b14a512666468a5f0a56294c24c8a5b2497492c6c2c7b31b0a1dc43b7925b807640761d5901c8933151450d851f24b60ea41d383ab140a00ec14c849914aa36143b98e0e8933323452f852b0931496e6468a5f0a56294c2a28a1b0a3e392c5028299154a492c3d98d85101a13a430e803b0eea493e3338a589c97323452f852b14a61fa43808a591c96492e5a38a549c971ecc6c2880d236a13a43714e4580321192109c213007536163d99023101604e430d91f0991b0de46468b8d14b6361452b8545143614bc296800d0f761ecc28f87b713da0a4c722830b0602274c50281bf186e05ec1d381f914c2))) (q (ReplayFast.packedGroup 6 0xec86885a70c2a4cc419086c50d96297c9ad82a3167d4e7661f939ba1a216b29cccc3f272f00ec9cac61f21a2169a9c4cc2327114e4e1e0865aa7232a5c6088a85151a31bc5495389806a30fc13090d10b5a260c2d38601070a0fd49c483a907464e4496dc6cb25b54e461c2930187ea4c029c7c04f26b14c0630092f117ca3bf4300930115254e361f387bca71739ec99aca5d0f9225fc5dd9334a713096c134936f0f454e1e299800ca70b39ec6ff87fb1346268449e9335970a31b46f09334a707297c21e8a5a98db2a0c5458c6d152137fe5428a51147e2a646ff910914f54e0621e8a8ea6ff4c7c9becab926e137de6fb8a9893071094214800913054dbe22b84b30851135612d8269162e12cc3d142eb8c023bf2130c26105d613549bc9262a6bf1b143d184b30845098617584d526f200ec130826926de19d434d86f51a6a4ae407f935ea6f71f244bf897d118a2d343fd834514554de609c813118794dde0a8802aa6eb157c31453639bc24d8c54153739bc21fa29b7d36f0cf24daa9b7c03509aa14ac0058007257203ac9ac802725d34d5421144d585d6002c26a92e90cea1a6c985936f0076039c09c85ab1a6a122410b84210dea1aec3be536f856209949b2c21102f54c2e1d983b500754ba626a82eb187e4c2c97452db9cf63d8c96d87fb134624f43438de126c72a2c37f8a90a61704e493152db93b229f45058eb1195a348a7b1c9e315322a345498a151bee06cc49c8b27158d1356005800709aa1edc3478427187e009c7b185a689ab0bac9b1845708b20fd426a869b0d86106c35f86bb26ca34d49b5803b25b604e49b5803b02620e142d4851f26de0e945b7930b26e2268c5d88b17012238cc51353719ede1fe29b7d36b26db0eac01d536b84d2098437a5365870a4d7c9b28601027200ec5e4826102f60a3c15382ad07524d9c3fd89a3176238cc4ef8a2726d300bc4fc536793c62a5c4fe830b13c62a5c2648a14a6cb16ac06d803b179209840bd87bb0b4d1356175936308b2002c1fa8427187e4d84013935f0052001c01d80eb04d21bcc8f885ad0f6613543658bbf035513563f8817d070a39ec5f2912109a92f965f28a9689ab13545424adb92722b6c5a689850ff61f2c54b53638016109421086750d36009c256935fa6be4d8609c81310b554d7e003803b179203ac13085ad0f7605ea990c77914522734510932114454d76947935b812228ac510843d14494d6607e80eaa6af1b049a0528f812228a288bc2ad0daa332c18e817b251e07b2175d11705d600dc00390a31fd54d5622c8554a6a32a0c9a88a90a6a70a4c1a2535198de2a2a99bd2df12fe23141a28a1aa64f1ef40bd87c30391445e1758039006e002c1fa93270cea1a6c99b8481091e135c2708f810842116436186bb222e2c5c9a7c6512681445e32887f1222d4d2633386aea22f0e9c0e4934526920a9c88b87a914b64d345248a4d13a2280c3a6901aa69b295452e934b940a40ac4f65349800e05ec10e802501d616a49a3c51f222d4d1654a8a9115162784509874d2677199c80d5227a44e275a99bd3270d3619d41758039006e002c003933707760ab499d8f81004e00a407585ab0c0213a4379821d02f606b43f886b914be0e149878a610ff626845c28da514b14cfe4138a48a6770bac993803700724cdc1dd869b0cea4cec99f861509d21bcc99e86c308364d0e58b93418122286a99ec2ad00161084665933ca67f00dc00390a30b554cf60bd802904394cee01b82eb00724cdc1dd82ad264e1a6c33a800b000e0fd435d8c290842009c01480eb0b5616b4300861509d2147c96a930b043a05ec0d69339904e296299bd3270d3619d41758039006e002c003861f2666169c07587bb004e0094210844d08ae1b0c2758773043a05ec1d381c8a64f0bac01c80370016001c2138c3f084a009c22c80eb26660eec59d9326a66b1a1c3f392f5a5ea291a993c2eb006e30fc003800b084e009c075802907ea4c9c2d585ad0c2a13a428f92110fe24c32999c61f0b554c9e2138029004e30fc1c283f525ba16ac2d686010c2a13a43db851f25aa30a4993930aa6631804994532f87360d8c69b8a6126564cb64d187faa65724f452b93039cf61a2c6fa89f50312276a175d30305d54ca698f93279dfa2f92992ca89150237d454a532387861e8a990c70320052f965448a81152a3ac45f28df4a63f2a5c54c87c915d637da971ce610ff1135673d931f1cc2448426a42eb85d6002c97186c50d721092971c2eb07ea4c8c33a92e32642180430a8c2905620e141cd87c50f7a147c9858a5f0ff6268c4868bb10f92293453b85c70a794c2e54b8a9914a24c2c53d532185d64c8c00586bb084212b435e869b0cea0ac401c85ab06ba4c82971c6bb0c3e1dbc971532385d6002c2138c3f084a00a4364931b0f6e4c8c1b181aaa64700e4158834f264305ec1cd81c8a63f1fe44d1893d17621a2c98ec7c915014b7630f876f25b94c6e1a885aca6332a5c8908a8485d74c0c175531794be39ec6f08a5b260a2e9c98ac9a3262724f43438a56a60b29ec51f8a8d1bee3ccc6aa4d379506278450989fb052234da97dca5b14be49a43fec9e3150a27f47ce8a1485d70bac1d082b100160e1497d86750d7e1a6c2109305095a1804875834f02f606b452d8a610ea21ff44d18cab2623) (q (ReplayFast.packedGroup 6 0x169c2d587b706ba1be27ccc2e51f321a3c9b5826127264f2e09c93c99c0e00ea9d2c13900754e4e1728f990d1e4dac130912d263600346e6c5331b9a00ea98dc131001a14cc2d45105a76e4c6c2104f99a726098417293a526f214ac9e39105001200ec7f584e9271e4d547cc510584c20b949d293790a5644149cbc40f001944167cd85ad01d6009c0129105242d3e667cc939708454f1e29585a70b523e6c9c79354a727098417293a526f214ac01c8269262a3e6422c84570aaa4e3c61e83a9272618a29c0ca81152e4e0454a53c5927a2ec434587cb2787282c18389bca77f2d346f853a5987e4d8498a803b21a2169c70384e922224e5e0149210a63700a490b531584d238ac9084ba5882e4ae4496c0e90019151e300937b26e22e9452f89a3125a32ac9d98a410b8e151c52d510fa73232b475842e584c20b948879315248632bc6f0800d0a624c6a921cadf219e47ee56f8de10b4d443e01c90d11a6a4c6a657c03b09c21356299910e85cb1fc498a84d524860b94295841f23f64e5c1dd80391a6a2c5c65793a50c5132be657855f26ad4e5e58b8e8326ad4ca65448a951b4a2a3a8fdd24323f60e1452e9317a6fa29828fdc4d505ca107c92183850d7a4c5c9948601162e47ea994d315272e0eea98bd24309aa1af4172841f262a0e141d193170c022c5c9948f530ff54ca6515803b0c2a024298bc26109aa0b9420f852b0b4e4ae469a84e309ae378406f92db8db200aa7e6ca5d0f9225f45a68fcd14c10b96921931509aa1a6c3478261070a0b941dd803921a234d499486b90d824b6c3da85ad019a4e3c8169316a5b74efc96d53c1a73a29829dfc601070a297c53087fb13422e143f493bda6fe296a9ddca8b1426348c4f053b98fd6171c5248da514954dee5468a9914a228fc549910d14f54b6e86892daa62f4e745158a9913fa4c5c7e9c2931fa54ca692182e50f8a4ca2992ca4d15124c9454a51fba3f6297471a87faa6cf106c58b534f816e07b2876d0ed139947ee5158a1505324d9a172d243262a135434d8385074647ec3d987c105ca4d3c9bd86c308362c5c9dd537ba76e16b4066938f229e180452e87c912fe25f44628b4d0ff628ac9a989fca69f4c5434d85a727624d3a8fdc3a324864c5426a869b04c24ca436086bf038a4edc9bd93b923f64d5a9dcc3211656460c8a780b11cd94dee36081c506421a6c34785ab271e453c9ab8b3b0ada4e2417a87bb25b54ca69218385277218049bd9328a77747ec9a05369944e2a5c9b489dea6f7135492193b904c21a3c35d90d1276e18041c287bd051e16b4066937b14b94ca652e8a5f26521f229dcc26121a21354347826125b54d3e69a84d7276e1164361934ea76f12b41f28420a7632c5c18a84ad229e4e3c2d5533792fe25f45c28b4d0ff22a346d28a92a48713541308385074e490c295841f257203349d887bf162e4cdc58acb1513d94ec61d384d50d1e09843de8057162e0ad2921c3a9074e4c5434d868f070a43449d887b50f7e20142d385a9095a0f949c784210d86297492193b58f9225f455d8548a76729d45398a092732275a9d8d31525b64eb630f803aa753289c9a989f8a74728a454c853b13f54e7650d853b13d94dfe3808a58a65325fc4be8b85169a1fa43fd9316a64b28ec53b910d151d4c5e546870115254c5601b8d3526c14c060488a2aa5b71ef42d485a700ae378226ad2db09aa0d4495c52e9870a0fd49944de187ca003226ac7f125b64de42958261070a4c9426a8de107764e7497493a526014c165c29372a5d34de46f083bb23b700e431451d195324c145494de1a6f20e8c6f091db1bc218041fa93a308b24c5a8a7c2a305a53bf68e889e69bc33784741938d26f232bc69a84d70ca137869bc838507ea39ec70d83211dfa116452f8de114b64c1498a93709dfb1f042958caf0aaa0f947cd800d0d960abc02690969c374dfc5f24caf8a564eb42d544d5a64a4b6c9bc838507ea4ba49d483bb04d2096c9ce87a32742180422b84b308461354363914f00ba4e3c70d8bbf0fbe298417d8a5f2656268c3ff8e612606250445691dd162a0b0226ad2db26f24c949d483bb273a180426a4adb995e1ffa26ac38507ea2f9456d84d51dfa4ebe50a830113f94eb69c78554a7534ba496d93790746476c96d92e91d060e8c9929379070a0fd486086d305164ea29d5c29311860d129d4cbe50f9225fc4be8bbb169a37dc3fc874b0f46143401d53a7862a258a9d1d3790a564e8a974d32525b64de4974862909d2136c1df87a2a74b157c9d1d39f0aa94e8632387a2a73f4e3c95c539da5b64e5e29580391a6a169a9c6c4590d994e26029809a8fa302445118a211452289c4e689e70e061f42992d2db257204c499293858c3e47c2997c4570966145a992d2db25d34ae4098938f0a56169c25683e525d14b6e9c48369264a4e2461f936104c20e141fa9397273e4cbc9ce8601271a00ec30a92db27094e369cf82ab0f824e84298938ca74319ec9c38d1b8f82346a997c26127124c949cf9397187e0e141fa86c50d8e109429885a70c024cba9cfd397070a0fd4998939d987e2b7c86785a695d72bac6fa539983662b1a992c39d27112b6e56d8df70ff6268c5d887cb26494e2613093890fe24e629cbcc3f26c24e5a9cccc3f26c24dbc1c283f527320eec9ce8983271e) (ReplayFast.packedGroup 6 0x1be4247877ca7df17642d8838521d20e6c887934527d32e2471953cb89724f2a9f1d0eb00194f2e2cc8b9aa72f1d6c506510f952e2a244ef8a8f221e284298bca0d0e02283a2ccc37115a50eee1d082e384c212e4171868f0d360eec9b58599262e4e5c3608f810a5617542a893e926813e4e3e08f92a62f002c9e59316a72f09849cb85d527c54fae2ca86f309d21df2857c54b215d4f8e2cc82e304c216c49f18b538bbe2d4a9f4cd790f6a40b29f1c4b918621b0c9a1459987760b8c347826127c616629f3c7bf177d4f8e2ca88070de516661dd82e30d1e098425c931727c6176c01593e70a66166437c820d00194f9e1d5936b27cd4f8e13083bb05c61a3c9b593e30a5617841d593e7a7ba1ef490a848f23e54f7668f93dca62f14c498b53e387760b8c347826127c6166437993e58ee647ca9f1d36b09720eac61585ff02024f762d7848f0075132618284c89af31ef46f48d78a7b31f0c67d5317801212449ec43bb85c6098425c83bb262e1ae436093db962e4f029e6c9e313fa3dfc4e3531785c64c5c13053c98b622d4a9d3c5db00554de65178a5514b2443452d43bba6f20eea9cbc26105c61a6c34784b91f024c5e2d88c2b16a535e6154800c877709841dd80090a624f92644c995131e2ec45a687c90ff22a5a5a9cd6514b90eee171869b04c235e42ea855119122d4c98b83bb26ad4c5e2ef85d5083a0e1498b537d806e4f9a98bd3171aa94c5618b914e96a732241308d7905c6175425c83850d7a1ae458b80911446289c4e68a2b13ce1d6c1858b52991309846bc85e105c614ac34793d319124c543df87bd1a3e16bc69a84e310114c5613085df05c610742ea85b11aaa359694487c89aab2a2454a8a7714762a3c9948d651aa949c65c28f298fd6297a644c26105c61a3c6bc852b24e2177c2a885d50d3616c41c286bd0d724c5499784dd10121ed48168a5d1c6232247945315a46a14ac1d493dd27b549c63e18f929af30b8c1308c31215e115c6bc5111878a19621ddd02d077649c277ec17b0019386e50c8a510a7627aa6bccc2b1af20f0432c4c898fd632244ca4dcb8632453a6bcc4b9173704342ff43bb855240b2174c17b054e296c9a68d7885c7098470d8b9b0272165498a82e3248a2a8a171ce1b04c22e6c2ca93150272444491a8dcb0bbe15442ea85970b2612e41fa842308ba115c77e937d0c520eec00684e91dfe1bdc02d909f045e0b8c1748b1703da4d729bec13927593bf609c8dcb0d8a1b249be86290776381c77f865d274e02445108a271dfa44829bec8070db1444625c8c2d2222002c9e44b9b9c36098425c8e8f07ea4ba422e8457279a14ac2ea85e10aa2177c91a840f27d64f8c5cd937d0d964e5c01b8035026a04c49e88ee3001a016c154935ca72f48d429583bb04d24dac77187b11cce4fa29bec5df266316c494487c926332a0432f9396a5132e2452f5069a2422a0a5cdd31917361b2c3e0928904d24f446e5848f1dfe0c8483485af23920bd2944cdc125114c6601b803527de1df47714b9b8b624c643a582690076123c3678285063a08ec11981ed0df206b432e8b9b0f924e5a6e5c20d007619e46e553198b620e146e08ee326622f2412d936b262a003432e87b90b3a1b3c02d82e303da05f498c937d272d4f8e91a85d50a561b1436493f10f8a4fd43b683bb026216bc37593e326814fd62ea92351dc64c8c006896d243f02445108a271dfa487a9f4d3e907754fc69f8876d0ed60e9401d53f385464e9a9f8cdc11dc64a249f7c13502620034157805aa7d7098470d92e908ae12e474783ab07524cc43b9803aa7d34dac98a800d013e1ee42ce805aa7c7352c6f4800ca70b016c00653319b8200ea794ca2914262a5479489e0991322cc5d887cb144e277c6448a10a5d312e49f484289c37098499885d50a964f8c70d8139270a386c30093e304c24cc42ef92e8a52309a49484e1ba7c6098499885df0baa12e42d8838507ea386c9f586cb162e02445118a2114521c0c9714e1b84c24cc49f185df070a0fd470d933127d64f8c13085df0baa1b243e893ed89722c5a9f5c26109724cc49f4c52b1f36108c00493d8a7cf00e41dd53e3a6f24cc4295826127c600249f2c3e527b14f8e998852b27a6098491a85df0bc212e41fa842308ae0ea49ed93e30f7e202427185af00b203aa9f1c5b127ba4f8673d93dfa72e30247ccd3631f314f763b786d8a7b74f4c01d53d985ca16ba9e9c037026234d42d7539795022a546248a8ea663098425c8b6f26614e16314803916760eea998c261097210a46168c3f0b620e141fa938527a64cc4362939714bd4f5e14c8f20a7a709849e6cc3f185a002417285310b5d4e5e9b192e2a72719641e287dea5c739ec3f38995131e24f45a68df70d0e4b8a9c2c00905ca14c42d7937982724e127cccbbb170a1f9c63642e5820204c4075426184c20b947cc93930d1e4dac9cb841726f24f34657800ca72f0b949c9868f26d63e6413093d7027232bc9cb841100194e5e9eb81391f320b949c9868f26d64edc9e95393a7264de47cc93d727b232bc1728261272e3e6c57f93cea7b30e747cc47fd8ffa2a4a9ebcf9905ca09849ead12d279b2b7c00653939f320b941308c3f26c213549c993cd27a749149e753d18d8a1df29e7c6f30dee1edc1ae85aca79b09a4551800ca727))))) (q (q (q (ReplayFast.packedGroup 6 0x347c01d80070eea485c37b865d0f6207e497f931920d22c5452f93918f9225fc4628bbb18c24bd43438349239541a619482d3018e05f48345319952a29dc52685c7263141a68909069278a4bd48cc538d832205ea99ac335018d4cc601a877d17c9386617183f52662386298ec77504121bd287fc0e5001938663e885a90b4e487c17186cd08b2470420c845d04c215549e38e191536013c09386ef0dd600340c890ff0f6a05ec6b7c1e71add43fe09781271af243fc7a147d185c60fd49b187d10a5614cc6168427084a4dbc61f802708b239ec99a93770c02185c98e53778b56194c09380eaa5ff0c8c01d52f1a6c61f244bf8bbb170a1fa49a8432383820bc417c832327114b26408926d0b4d1ff69b183f525911f4617183f5243e4ddc3e8938d0ff94bbe505843d141d1f463e883f5084e30fc01385a70b5a3d246fc91c900b24bbc30a803b20161f12977c60125de4bc473d8a5d27be1f242e392ff14e94c769c88eef0fee268c49e8bb10d0e4c729fac43d14954f8621e8a748fa30fd43e893778b624f823e8d377271a1f429bbd36307ea30b4964cc3f0b4e39ec30b8a5d27be1f244bf8bbb18da1a1c97a47fd8ffa4ae49fb8554a4db138c69a521f85c61b3a3e8c7fd25721554310938e85c70b8c13083f50fa21edc3d987bb0a5614cc6168427084a30fc01486c90de61be490b8c650ed21e4c3b5816b0426487c30c940ca43f487c93683d1028e354a936c74b05f60c549368a271442273496489fea4db1d2c52e87c912fa2d3493647d187ea1f449bb84b91f324fd4a0d5419841200ea9bbc7d105c60fd49bb8f4909123e6c9fa84592832506e58b921ea833052c85c53778fa20b8c9bb93f50d920a2c0138029095a10949e985ad206237e42aa80071b664e848edc6f723b60862a0ac34914554dde1718db305c61b4c22b84590fa2505420c93c70aaa40c4247862921721b649bb54178cf2084c37a5415884e30fc01486f30dee19e4853821897cb036c0728be500554cfe09780e505f205c400652c983664b2298fc02b23bb01d400650318b4e4fdc2d647d185c61da43e884b9185a48d421184570db11f46171876904c22acc3e88457101e1e8c3108eae9c3316a454d804f17cb3b8c00647d185c61da47cd84230de6009c01487b124250b8e13083f505c640c428f87b30f7614ac2998c2d084e10949b78c3f08b211743648c29004e2f943008e19263e1f4430c8615102a003401d831f0386026c17c481585e200340e1803a8fa3180473d800d0fa2477417982f1035a0b9c99f805d282a2a045448a950e0620525f2c5ab01d647240938653263e1f445bd8be506560322a09c38b140540c66149030a7ef04cc9c74e1994c238645408a8913be2a5450893f71be9386670c8a60a643402c01d5031a0620b8ca0951dda3ba289c18a8090a3bb39ec99082fb0f9625f45a687f7062a4772a09c60107ea504c98f54158f9225fc5dd8a57281e297a70cc7c912fe25f45dd8b4d280e38643fd541394ba1f244bf897d17762d343fb8e611e96503e6fa8a58a81328a41c58a129c3337cc1c58e18a0630b8c9e986c9281e3e64a06496d819625b48184be5a8122f92a08ca85151a2a646fb8aa718a9503e9e991c108322c5c3e8540d88b2502e22b8650a81338743e4897f130a25f45dd8ae3157643b49dd8df307161522a03ca291516284c3ad8ab09c3338645104df39be6282a70ccdf5144537ce5068e191be54f4e7cd84230972169a96ed1c922452f965138a1107162f92171c26105c61ecc1ae4547831227ea171c2e3067b1fc42ef8c2c85c70b8c22c845725ba151c130833d245e4f463b890a785061e8a19ec6c908ba470440784190ee21dbc3c987fd1a6a15442d792d1162e00ec09383d1214e0cf296ec6170ca23e662ea8c2c8ffb169c9e380371a69151e13087c306bb20341adc621069b187c951803a85c73e6c21186d3096612e496e901f00761dc414087a284c3098425c82e3069a1ff429883e507ce0d749e98f990822105c35c86c11a360d6c1b28531070a2b4c01580e10bb6151c2d752e3a6f229027ccc2e304c2501417187fd06ba14c49e983e707ca0d3413084b907ea10a436286cb0a620d6c2d883851a360da47cc52458c2a13aa7cccf6326c639ec9718f99128a4eea1adc531275a1efc1ad47fd869a0b8c13084b9077649143fe868f0d363e0491a83a127e11ff6922826109720d341dd82e3067e16c41c283f5084e108c29585df246a1b2c10783a127e219e49e8848f21d21ff41d783ad00751ff669b87fd19b64dc29e8c6f704d24f442748bed97da0032922c26109720d3417192450d1e1a6c7c0940586ca48d2a01c2fd13a5491613084b9069a0eec17185b107ea109c2ef83a12489500673d8995132e24f44aa93ff8d0e29f46fd8a7ea48b39ec9b183851f3226849b892e315310eee35c86c508450d361dd82e30a620f9c1d0839b0f8a0d343de435d87ce0f9429886f926d62a8c1ae85af027249129fec3f525ed4eb61d993ac86b716bc1ad87bca7f7282c18089f2a7f3083c37c53f797e6348a676ca85152633b454c53f58d7a1b2421153d382724f4a1ddc261077648d41b282e2a7df1ee433c93849b83187c3b98dc0a7971da437a43bb84c20b8c25c8c2d18621a3c36186bb07764f2c2ed802b27de4fc69b5820f0dea) (q (ReplayFast.packedGroup 6 0x14dc2aa8109070608843e4934f12fa28a454c93bf14254d3e3e4897f12fa2e144528b4d0fd21fac3fb84a9145627f49d78da9123d1bc69db8421220a1bcc37c9421004e001c37880370ef93d6e05c80c30d361a3c13094251eb61b5418e93ef259a108429594271dfe4d3c24786f31bda169a9a7d423269d509e01b803526621df461e86f5026e08cc63282ee9eb71074361841b162e386c04893692746273450f89e706163d6aa12c0b901861a6c347826127b61b549f792cd084214ac9bb941b28463bfc9a75423863a00ec0e0900b04fe025494f541ba6ee186499885a8a7df2c5c1ba82a3262a12b481886f9242e1ecc0b88c36a7b702e406186c308364f6a9bbc48f0c2a169a9a7cefd0426003277ec6f5234a3bf282fc61920bd49468d282ee8173030c61580b8a40316a42d6861f1a6945e61a4901f8686046c06b4e038076380c006434d902249b42d5422b8f1608ac3c240b984c202e43108c75069935be1a48345049a080a400c0db00550d3613080b90c42030c0b9834d006a1a6c347901f0b5212b409380e517ca003437788010f6a05ec6b79326900302e4310826110190d363108035006e34d42d387b324a105ce310803704c220343d9901f0b5212b469a876917c902e6061868f04c205cc295841f083a02e430b8c3d0b4e20041a68ab30a32377c90080ea9bbf00ec06f931d00550d3630b834c9003185c70c87618ed2203a05cc0c302e6107420f852b0d361a3c3b08ab322f24ddc3da86d5100200ec3ba931d284609fc37a802b0aaa377c06f80b8900305cc3b093770a562acc8518c3d10024bfa05cc57901724d3c02d53778ec209849bb4f259f4a1fa43f58349068612a41c488211e494dde4068fab101545e60b9852b0ec22acc99780c30d1e1da4a0b86f50f460a2414182188ec3030c0b9841d083e14ac29b869b25724e3c2aa937727de1ed43e186d50af2028c8bc8b151aaa1f244bf8985170a25ac4f68a5f25ca0c0407f802b01d6088401e8db70fd6216c25480f90ec14fbe34793eea6ef030c0b9852b25721a3c13093770c3e4cbc9f788010f460a0c91753ef8f7a4e4607f8d1ea6ef14ac1a6ce190b4d05ce13081730c2e31d40b986170b4e50349db417384c205cc3d9834d20d600ec3ba941721a10d363d9851f07ea31d41a6930ca5934d1c52f4e038f761ecc0e182f89a1f29047be8c0098eb1ecc406445d8f763834868417381861a3c0b98ab305d2116422e86c308364b243da87c319d2343c40085a3282e003401d931d00562c5c58a810900b6380c0a690fd05f6297c52e87c912fa2aec0448f85140631d44e8533fa82e3cfc834802aa5934b240b953199efa1faa964c2611016343c7d5c775245d3e167ad8a549efb3df452a4d0f956609844078ced8eea00ea674cce90b4d0ba69db8177a84200ea0b9c0c30d361a3c1308d0f14ba33b43da92c90c3e34d42d68d1f00ae009c21086c324e600340b98177055a4d1471882e91b6d33b60618d0f14ba1f244c28ae312fe2e1434d868f0f7a1f0c67686c3268a4ee49d94ceda76e108436a903119da4b3270ccd3524da187c4074d0f81861aec9db84210b4e12cc30f93d100751f46943818c8647242c07c8c0085c7013400640c3867a0b8c13083f50fa20c8c3db852b0a6630b4213842526de30fc013802908b2117437986f92842485c37880c30c324dda061c037213e07e4299852b0f761ecc28f86cf0efa4c6431085ab019a049c097933f0186021c04183290191030e3e4897f16c2030c6768b151a1e293c4fd8fab1389343e3e4897f170a1fac9c8865f25e933b619482d28de303ac10984e90b550c8e6878f99064618649e985a908b2115c7c2432385c61f446878e191f3209841fa93ef0c02185436686cf270200ec22c845d28361ec43dc8679001a0c8c20c8555206201d437586f1005609e413581c119d90c8e30083f5187e16b41918ced99da1f229faca4727ea293aa0dc03b1f320fd4a108c3f0076508424493810aaa508c3a5826704ba506c3e582fb03da04240158191001a013402882ef25f1508ea108489282e1bd4104931ea8431bcc13186f8a7df343c7cc85a7278e30fa90fc301061a26ba70ccf990c2e4f4c2d385a908b2115c61f8653024e4f1a687c7d105c609841fa921f0d9a38643008d0f2702476c20c9421006e00d409b81330efa508c00693ef284a1ec43dc87c9224633b2a12c2330de94fbe01a802b043201d49f786f4a84719e477186f518ca05dc3de909b0f89508617187d11c32343c6f686290072123c37986f70cf208cc10c4ced92fe25f4a0d8bbb169a33b4a0fc751141e37c4512541b92fe25f45dd8b4d0fee33b6542865f19d9476e6168427187e009c01485ad1e9237e40038ded23b54f7e37b80390431343e17183f51a1e3b7a834d31d00753b7e5408a95151e197c3868ede9a1f0b8c3e8921f0d9a098422c845d1c32113422b8dc120d218846879235278b165401d8e2b8eea38aa687c2e30fa2487c3668459089a115c6e08e190c42098422e906908322c5c2aa805d278a00ac60482611776229401d877504f2082498e826b03822c54a0d941d1a1e284c9ef89faa83b282c9ef89f29a1f1c34687541b941e27dc9efc30105814f1603a803b0eea4bfea0b800ca0d318841fa8c2d084e30fc01380290b5a40c48e480cd1bf2) (ReplayFast.packedGroup 6 0x4c3c9b98995131e24f45a68ba71bed2cfe05b9091084a109c0138c3f26de30b43658459065a2efca0687b30f6a40c42d68b3f000e37e2a0cc9a3195629646418a05282b06cc4e953ef962a28a454889e113f6284ca0481b30ea22ac417e8cb0a7b714ec4fb89c9135a27940d9875106060e2c6588ab0a77f1ed43ea82d2a12302dc36086b905d242449e053bb939232d44f2539f8a5640c495c8d35006e4e3a96ec55f2681424658c9090997750847ad8cbaa12302dc34d868f05d209847c08029004e1afc61886c10d724f0435f93b71a3e1b0435c869b0d1e0cb416990310f6614cc0418bfd01760f44146825704b205ec8684fab8ada2efa1aec6c127810ba617480b71aba1fc425c8c2d15a608ec3478f8085d3098405b87bf07ea0ba47d5835d273e1164365920b05f60cb4190880d1016188430f92dd0b62297c84891d3a3a6279a346c70d0d1942469dd8a7f13ba27dc0c49090a7771fac4ca893d114e32ac6ee8ced260629f49cc89d8a5bb203430f862125ba202a9cfc52b0f7e3e6c21193d3004e4864310861f1bf200ec8d8805886bb1efc1ae53978ee200ea9c4c2a30636453c3de816f12c53eae05b82e90a5609843df868f0f7a3eac9c48a5e9f5742bc7d58d3b1a3d4e263df82611016203430f86210c021a3c35f86c10d72030c59d92dd0b6216540bb8a5b0fd626544cb8999195625ac49a93b325ca32cc9a1ca372732273a96ec52b0aaa40c46768e189f571efc406880b1f563862174c0b70f7e0ba4213842508b22efc96642e9816e1efc130868f0d361ae435f8f8118624edc0138d1f0f7a203440586210c3e1174174877aa5133df452f500d9522171c53a4d1f8f7616b47a48d1e81871efc80640b7818630ac05b8a5c9c971dc472540b7816e1bc62d88d6481734a2471940b794ba02e437880c3016e09849cb9343276e10840138c2914c23bbc36a91050f9225f45a687f70c02169c2d587b30f764b72378c0c3017202dc9a1868f27121af43789397883e2dba9c4d34318521b529a1c41b16dd3f369dd8cad280d0fee1c58a0483d300e40e240b78172030c05b86bd07f607a420f934314ba15ec7e68a60a67b1e6c1e84fcd8c5a1f244c2897d15c62d3452c8fcd0eb6322c64187f704a2133c091883c815f0bc405782f883d302e406180b70d7607a41fd93b70842009c53093110c02491e2d5924701d54c4696f92c992fa2d3474e52478a66169a05bc3fb017202dc92351179b4a283a837c7010f0d37f66fe906f144540d65588a04816f02e40f483fb01861a6c34793db25924cf4295831d206a4e7c2aa93110af202d404a80b7257a445c00653118ac24e2495c503584c202e41fd92c914c2426c0d690350f9226145719310a06b2a2481a9328a67b298477793b70842009c99e91c90b5618049c8cf530fed4cf69db900b267a4344818931525994b269ed86d4843b014c00641e987f602e4061869b0d1e098401b8d3503d21aec35e92c9006e34d401a8421005212cc10e939103924efc00680e50b5618045308a5d0f9226144be8ae3169a43b46f893970fed4efe0bd87bb1e914e469d7905f25f24e429d7c7b31e914e465bd9340a68f28a450f85c7143107a61fd80371a6a02e406181e9259314ac7a4524794c22974882ceef140a1f244be8b4d1562286a82fc137272107a601b8d35006a1a6c34783f5220a4d1c3618421005212cc10e81e925923d220f4c6190296417c2d580cd01ca04bc0068f490a3e1eec0bd857703ce07a4060805d14c229743e48a05121625fc9238a18a72304bc2d553478daa441401b8d3507ea116422b905f24823d229a2d41f0fed49069a39344a20b00dc69a80350d361a3c88286c3267a00342998f48a20b1b5422c84570836417c58b8e1b27464da404889e71446273450f8a2506161c048bf506f994228921fdc0c30d1e44142958f5b083e02e41fd869b27224efc92086f5282e4ebc83753bf8a563d6c92086f5282e4ebc61e823304324c7c14193a10aa94ebe79f94191c214e460619105083e02e41fd86bd26864d3e30c8c3d17ca049c3c88656a20b030c1fd86bb0d1e0fd49db8421220a1bcc37c84b30ed6084c97c8f490a3e343e52f8d0f14b94cc66f889e4a5f318642d581270cad41be3148c3ca0db01ec93d4f5b891e41ba77ec2131df93c96247906c991308dc1c143fb9eb602e4061868f04c24f6c36a86f1083e0fec97c8601162e2c5436b8f25144e28ec54a8a77152e2a3c50884fb0ea20e2c6f88ce11912268c4d089a50e2a3e9c65588c512d622446c183430f16090c1014f258c022c5c2bd87c912fe25f45c288c5169a37b437a81f9046600ac0779331283e4ebc58a8a2b15262a644fe8a15282a3c94020885aa6634d3c58a8bbd266228ac5498a99142a50540208f24a69f1fdc9d75331977a216c4fe52f98a56169c2d4848f26624e4497c43fb962e14ac29b862d26ee506c3e287bd272230f430083fb00a200ec2aa827f0c920f4417d8a5d0af61f244bf897d170a2d349df874b0dea08cc01580ef269e28a454c8df114254d3e3f487eb0952247c38a822d141e2de44fb43fba72230f4300852b26ee18b429b857b056a505c01d874b04ba4d3c5138a95152e2a3c50887f7071630ec4d08b85118a3e943f493a909520fea9a7c601269e19241e882fb277f2ef4530534f8c5a))) (q (ReplayFast.packedGroup 6 0x34d41ab837104760eec01c833d27a630fc9b184590d961554a0790b30f6205d405792011a6d0cf634786c1281d05be05b8369016e0d342d08ed10b5a0d5c1aa80e11e9213540b990ed04c24b6419e87bf0c3e00ec9878c7302de05d473d92eb26c60fd494f842508b21b2c59d8df310894a7e73d93630f7e0fd494f84590d9610642aa802b216608dc057826b1be734dc3a59373132a24f465586871be632d44ec529f8da245d413f8337253d4c3e34787bca5d71efc6a3433d816e0d340b985a11da216b41aa826121da4b641ab8f490c020fd49af833d18db39eca008eef0fee268c4d0893d170a4dcc636433d8c021a3c34d86c11a361ef40bd940f0faa06b401c82590c524c3c9ba92eb24c20f4420f81531482296419e8da5052226544c788a7169a2e9c9e6537593fa209c4fa535f8b42098405b90ed069a05cc96c8ed10b5a0d5c1aa80e11e92135430083f50d721b1436383bb084a500401484b303564dd401c84e926be0f24a0787b102ea0bc474e8d36a81f346c9845375a84a1ec4733808126ea155277eceef28321fda74ed32b13463a722d0c34d016e168456f85a70b523f5c57880e70476123c00686791df916861309431016d05ce0b9834d016e0984a07942d0b4150c6a16834d0b4150b687585a3285d16862d0900d1a431ee42d18d208b4350c425685a0995f50c42d1942f21be0d84107821500560424006942d195d168686f94310b461682a18c5ad06ae1be2a17c2b1285d16861b0820f0b4150b609b805aa81f05cc05b834d06ca3f5a57bc1bd04d505ce57b817307ea297c52e87c912fe2eeca078a56a847295c3818a58a8032a145468c871531345e7778d16a61b3bbc3fb5201a8024dca0b9c68f0d364c3490086bd02e602dc1a69422a8530a4480a4173816e0d3415881732852187c30b932f284950a615885a724be34d41058039264d480605b834d2402508e1b2925f26cb1804988d31114c1497e2d385a9095a03840155201816e0d34347930d05621a6c90080e701c2508c2d3861f26ca00ec0de86d50836497aa11d20101c212b492f530d816e0d348fd92d99da2403626a800c869b02dc2958533201a30fc9f180b706d214ac1a6900d1cf643b421286c508b2147c1fa936314be1fa459d8995127a4b6443b52f39dde335a96ccdf3245b0a444f6500d8a560d3429980b70d7e4edc9f180b706d21edc1a6852b0d363e0425986bf086a4edc35c80b721da09841fa9387201a17e4295851f261a1eec28f87b7245a49149b29423035a27b452c833d0522199c43b89952483296c6d28a5ea01b1ae434d87bb0f661edc8064cf38e0233cc6d2500d901a211430f8e0d0ef50d3605b83690a560d3461f8533016e4f8c1a6900d0a5643b421286c907ea39ec52b92f30a8e321c52c45478a8e2782806c34d016e14ac61f853327c60fd42b8ce7b14ba4d8c62c8a56869b14cc00680b70d360d3422c852b25b24edc2b8922d0f761edca16852b276e02dc21a87b304c21b549208615101a4c1a687d00d14950d3634d8533069a343c00680b70a564edc916842109661eec3db9429285b50b459754298a564edc05b922d084212cc36a92410c2a1942a05c9510dc1343e2958af70a3e0fd468752418f761edca144af786d202da1a6c52b016e106c619869b0d1e02dc130844d08ae1b0c20d86bb15ee14cc00687bb07ea0d34530940b21d6490452e943125931f2430092c8a86316ac98380e72845502e3dd85a506c208cc2d0c36700550d363dd87b32816167c2d090eb069a0d82a05c7b31a5e50c42d580e124bd2bde299800d0f7602dc130940b0c2a18642d08af7007550c63dd926d0b4a50be10b8360a85b1854a12542b8f66169aa14c03b037a4d92a13c5c71491321e6438df4a84b00ec9b28e0d04b21e8aa11c03b03864d92979ca5725e61a2a807c1bd201d4f7e8aa8acaa45b039c30c85aa869b0d5c108834d266648b219eca0f067a284a671cce31b494d969b2803aa7631da496a50ed86c602da59fc6f328421df219ecda5132a32ac56340b7a1220cf405b468da0be026a05bc68d016e2cfc295909105d243b436283bb1f36009c01484b923b61f4c2d385ad1e9237e4314800700b200e43b593b09bd700e46f550ed8d1a02dc59f909105d243b47cd8423004e00a425c93dea8374744a06ca5f24d349a452d53df8a56476c3e993bf8b4e16b47a48ded1bf218a400393df00b14ec610c86f6a3b714ac8188554a1db1a3484882e9016e1b2c876935ca2c308ec9df468d816e2cfc2af8c3521223e64295868d0d8a450a346c0b7167e157c61a90911f3214ac34691439f3640c25fec3370fbd1a3605b8b3f0abe42447cc82e907ea115c36590ed1d06196c0a98bfd150a28ac54c8a9313c627f43468a14a1db2cfc6fbc419162d2cfe84882e9016e109436286cb167e4d7459f80b72122109436586c508b24dbc61682e90cb6054c59d8a6117fb2c549f793db23a52cfe05b9091084a1b2c3628459084e009c61f8c2d05d2098459f8bfd0f621edc2d385ad23b601646fc4bfd87ea00a40138c3f1bee450c68f8bfd26c63f3477787e9132a263c49e8cab169a37cc55890ec97fb0cb465d94210df21ecc299909f17fa354a8a1ca8515322a4c5288a7b0cbe45826fbcc3f07ea2e5c3e082a31286417c0d69143276218046f686f314be) (q (ReplayFast.packedGroup 6 0x226c13a5313847648d2988d2f70a5602bc2ea8b7515be169c2a985590ac23d0c85e86a50346066c9888a9aa5ef1aec35e92f706c64c4a995c6a503364342989ca6114ba29643e4897d169a2614571897f16c21d6c6458c8314aa1fdc267928913a6290451789ed0c163a5c2168e9ea6231214006530f8916003297dc48b0075473601491cca5ef3a3c35d8b2f25b3144c930509183360032747c5d724c1109e6458a8887770cb44b142618a6200ec07385ae815f308c0574173a1da00ec05bc771101d02be05784b9016e0984213853102e647042ed8c3f0b5e0024214845926de0eec07581270cb1098661180af097205cc05b83bb212214c41f284111d1e0d6c00482610b5e0404075802b0bfe00dc09392230fb208dc1e852418fa6488a8e8c1010b5d3a3e6158e8ea29b274c52c8a0503664d22747d3c9015d166e3dd859b1f89378652284fb145936ee073803a8d1f27440d98a0287770eec05744158a1a49121ddc4b924c102de0b98261082a39640b980af0d1e0eec2ef85e10a5616c41fa8dbb016e00241f283e70b5e03ac01b8b3f1cf6297c52d8c4914ad36ee20a8173015e12e43478e8f0baa0eec2ef92350a5609841fa833f21d237842fc941b1b76115c20786cb01d21674073800d09d6082c01d92fb0386451611b826a9bc348d46f0820f15890eee20a8173015e12e435c83bb00121b147cd85d5246a178429585af228a49840758037006a4cbc3bf86d8a28b105405784b922992a8e3b48aa2a1db1dbc4074f998cce1aca7b1c1bd2719378691a8de10f7219e44968fc49bc34fe42ce8f629b7716bc77e8fc50566378220ac0af0bbe1a3c91a85b1082a451452f8a5d0f9225fc5c28c87a8461f9a20ac0af09721052347c0af0972105c20ad261016d0d6e35c86c508510ba611986f884f726849864173984609ec1308173018602bc25c8b9b06b609ec20a80af0a9605cc3df859309724984174800900160f9c20787bd0da21a3c198920a8d1f0ad4192920a882b02bc91a826102e61efc2cb8593261e105c87680b684f7308c05784b9082a2e6c20a80af246a321c207827b06b618042d883f51bda1a3c52f91d114b23bbc8f08a56990f02bc2cb8261190d1a3e057859515461bdc10780b6882b09ec1ad80af0b2a18042d883f51f320f9c3fe9421248109ee1ad8173015e16542c986010972098434786c10d7e09ec6f68deb0de64b6421084151b754b66057859704c2105c91a8c879ec602da13dc1730d7e1b04347835b015e165425c82610baa19042ed86150c3210840158b3f0076002c2fc827b1676071c119826a86b705cc130835b015e05cc35c84b90d8a10a42ea85df246a15442a586c707ea4b649308c8722c22efa643c091190e4a3a96cc0af02e61ae425c86c50852453691a83bb228b08cc5624173a29a45141fa92f7229a02bc96c85d902e618042d8841114ba296c52a8911145d4b668a280af0b62453494fca5d14be296c3e4897f170a480667a8a58a29b48048a28601229a4c42920d41114b2296c7e48a56a403451430b9364a29b187c917932f27a145160b983e7015e16545518f2528421d2c01d86210c024e445304173815e09840b980b6a1db3bf486f41738972165c86e859321da05cc21350ed8b2e48d47b1cefd21be3f1277ec2b104160d820b9d0e1261d02be057853107ca1fc40b985a69a2f157c32a417382e6345c0574df99cf64c4a68bc3e51a2d36ee6dd8a5f001637e43e081c5228a4d6a6ddc00b0d8207146fc935718db1f048a247fd8c2a186401d441587ce1b0468d8df882e731b405783e50ffa0f9c0b7817315d610543658a4126f2297a20ac4151b753a7650485c7140537fea138a729bf30fd477e937b0d7e3d8a6ddd261081a1b42636c0af07ca0f9c0b7826102e6030c3fe8601082a0fd46364415882a49821adc7bf06b51ff605783e50ffa345e29880091a2d321e5118c871441345e2d6898381fe37e23fec7f10ffa05cc36286b9015e0f941f3816f1a2e14c47a489830d8e002c13083f506c637fc30086290072071474e8d3705561f048ec4d17815e05cc29883e51e92260c2d680e10ffa104c0158629051205da4c1c61f25d600ea3fec7f1015e05cc3fe83e50a62186436286b91a2e260c2d64d178abe476a678c10922991ff605786190c2a00ec0b983e504c2030c1f394210d721b1c30083f50ffa192c14183630f461d2c53087f713464cac52f4aeb882649823fec3e50a6216b407086190c2a00ec35c83e70ffa4dbc32d87d306aa1ef23fec6c707ce002c2af84131a36196c01581c70f361e446dd4173815e0f9429881730b4d10961828a02869b29847408bbc82e705cc057853107ca3d2400490a30b590cf668b87c882e70da405783e507ce05bc29885ad01c23d240b9861f0c2e00ec9978425067a33c43fe433d815e14c41f285ad01c20f9c0b781730c2e3d2430f803b265e10941fa90ed069a103452f8a5715d62a2451d8a4d067a29da575c7c915d629621a6c771069a00aa876c4250ee2103c20986d3005609e43d14425882a00ac2128df394ba31ce3e4897f14b22e1492045a19b4a296a212c771069b09f43d1433d8e0644220bbc4db09d21e8a0b9c0af07ca0f9c9b2816f8a623d247ad8176815f05cc1a680b721da09841fa85a102de2b7c2d385a923f6497c578846f095a) (ReplayFast.packedGroup 6 0x32ac6454d199dde25fc4be8b85169a445a665c9cd14464cec4ff4c3783c60db449586970daa44140d086710d4a2cc63948b1683c70db449581e30d864e720f5c9cd13fe1d4480d81b3226204843fb86690d6a133c59841e38f920db449581eb0daa426c50d86711a320e1452f81e30f661eec2988533001a332c61b4d1992fa2d343fc8d1905263c2a0f1c69706da24ac0f586d52136286c4be8b4d12fe2e1433883851da61fdc785831d0fd22b8437e830d084e1a940ca81e3001a0bbc04a89b69da725fc5c286710c024cdc3f487eb0dfa16c47694ae1914a2e143f48ae116514cde8968f530b6234a284dc92b03d619c41b68b1509e21f241fd8d189da71a942d385a9032a067c244800d01be00aa68cc97d169a1fe47698b5192fe2e145d887e90dfa3462278c36d143507ae1b6892b0bf24f0436184f114361f24777869712fe25f45a88b85118a2d341c289ed14be4c3414987eb0fd218042d886fd03d61edc29886a5032a4e1a0f5c6970b4e16a4066834903f207ac35290bd00a644720f5c19503c607ac84d826b025e014c987d30f00753e56a0092351f2913c62bd84f10f923bbc4bf897d170a2d34a0391179562445c506497993d60c0450144f19dde28a450b8a251446279c4ff870106021f2c5a48bbd266e13ec2788393072220f2495ca610d2e25e4495871f0ce21a941b681a3033650d2a1ccf3f21a250de08685a8a86b19c438f92172867122458b4d9b8a56366a686d0d11a1a00326cdc07f1b3549ae06f85a892f325e452e4d19918e268c1a187f903f234624bcc36d12561c7c35e86971436274c3e4867112f249aaa18c293068549ae9358b50a85b0c2c18789ac92f31d2c4bc492b94c2297c1b68a5d0f921af44e98a1b12fa2d344c28ae312fe29645c2857b0eb6199c6458eb125821fdc26787eb0fd212a4385838f104639dc49585cd0c21509e23d88f5157950964e6830513fd1a5e34b80aea8371ca493054199dde1fe21b6ca5d06da504637e940f8f9225fc5c287e914bd1a3617c82f1063e1a32a00d23518794fc69f88a3ca7230e843d8880d0c3e18849c853f1945a171c51950ed86c602bc35286bd06da08ec0d28915074205a4158836101ce4f8c01d861f21d94f8e3b8828304d54e466a3803aa6bf187c57653078ede1e8a931c5070f45432e11d93569e4b2e7401d436d86da16662cc87f0995f17643f8459f873e498a213c5311ea50db6213867106da432c792859f26d64e922cfcf25167e12442cf8595091232ba865c4270ce20db486585310a664f8c24785a521a2085ca1786f526d61df2865c0af06da109c31a86711ea64d7c9f19307091206648658fd6a6bf0acc074910f15be16bc9f8936b0912123c015935f00754c1e057800d1ea712441f986f309ce2cfa213c36d084e2a6454b8a8d15264b246044dc997f21fe2213c363084d366e91a8558884f0db421393070f721edc7778dc9151e2a5454490bd221e2b7c1c285b11b361fe26e4c7b90f6e3bbc85e8dc9221d109e1b68eef260e109c1c28f530ff14c9667986dea60f18047a9930c867b180419e4427884e02bc98386a5033e1eec1aa85a90b5e12bc8655307884e1b0c1b680af260e4e443528195264a2b7c9e6c00d277314c42d485a701c212140155325a46a4d5c9925307884e4e449838195279a0d8407480e10056003429893b914bd4f3686887bd06ae16a42d784af21b94ee624285a7274f16c46305391884e02bc0cf86a499e716c42c9c46f0b4d109e1b68eef0b26109c32e87b10f6e1ee433a90bd01d2443c1b08fc50c0207e410d930d04be268c5d89391151e2a546798a88a7232ef471982fb05e1443e0748adf1f8a16bc91a9357021a12bc2ff50df8ce60032213c36d0b261b5405784270d4a245488780e721bd443e35289150b2608ec0d282b106c2165c2d19261097e136c2878deb0075109e1b68593015e109c07386a5122a437e1d782b106c1164e7778593221d109e98380af06da1b5411d81a50562055c00389151dde0cfc1b080ff00564dd486f89df151e2a545448da50e02199c4ca898f1ad233cc6558b4d04e209bc1008427261a1fe44498e92a1bf06940b489150daa17e486f803b04d60f349b2936ea6eb14ac91a85592156154a9b7ca5f0f9225fc5c287eb2772343c6d28a72a6cb4d5c71a5307815e1a92964cb851b49443e1c2839b221d437e2818481260e10ac3e4898515c6322c52c4e358cae117c32a4593870a1fe41cd8e34875f08ec0d2436d875e4b2433890070d7a02bc86f82a50d4a068c0cd81c526ca04e409b836d21d20b3496a848905de1e4425f87c50b261ef286fc671200e4bdc4bb8ac50df2168c01d8139285e437c1b043afa59219c480392f70d7a02bc01d936f054a1a940d1819b075d4d7e09a935ea6df19c497b900700761a94073823b034a0e7ca1743afa1a2039c5f78fd70b5e1f1424483af21b94d96338900725ee00ea9afc10b00b5401e3b69006a6af175c9d352f7891e1dac37952c994c24bdc9648a5ca62317542a952f794c24c449ab92f6a6b7154c2ac807d0af14d5e52e8a5f0a564d6c2d3846f14b21f244bf89510cce1d6c36f870b26ad4d6e3e4897f170a16c491a87e7044229649abc7c912fa2d344c28ae312fe2e143ad8c8b19063ac43848a550fee09446ac8f10a65f3f1491a42759a72)))) (q (q (ReplayFast.packedGroup 6 0x2fb2085c10b01c216bc247800d0566443c8f7803aa8c71804803810d0bfe122487586f90f6e2fb2803c67709224bdc8038260a8c303842d7545f80524982a2ec0af287e4982a2dd0070075516600984a3089150fe289943ea86b3f14a004e258cf20ac4712528f8912498264cc2b3221d13fe0118ac9120e2aac27f8c98a163071417743db87b62972553c0f10e322a9a754d0eb12592a9e5538c7a9aff48d485843dba66e35fc5c681e30da60f6c6bf94571d521c943cb8db1246a4a3c0f186d326aa024437e865f24c2279c80189cca6ab48d42958d9b00fe4d52947c55d0cb6040c61a4ea983c61e0436983db1afe515c75480af28b24a3c4f089d7286a024493089cca86b10ec3e4897f130a25f44c38bb11ab650cc5718b4d126a45545f194350442514e6cd802aa51f078c36983db1afe515c7549459162e1f24048878128ae10eca2d945d28a64a3aa2ed45724c1516e9308a1ea8b302bc0f193110da53aa60f186d307b635fc75494578e46122428884190bba12fa754c3db1afe18047548725246a500454d8c110cbe32e48194ea993a62ae43e480af0cbe078c36983db1afe1804767857b12fe26145dd8b8515c651149308ea90fea1ab465a8a5f01e250cc2678123006623441ca918b10793aa64bf8bbb170a1fe4a2b8091251e279c50f80f11ab2182c75454578ff21d2c4bf860126b249c62d8927099df33bc8705359987a44b47a9903317ca4d626bfcc291afd515626286aca88718e431b81171a72240c27f840509461a1aa20c4890a2212fa6bfc1e314ae274ca20944303c61b4c21d87811afe293c52287c928a725fc4c2897d130e2ec45dd943315c62d3449a8d5b01e251145f19434a0cb2f8c73b87fa9aff1f246bf830f06160c1432f944303c60f6c369897f12fa2eec5c28b4d19721fdc3fd874b070a419401380290e46122428892d5097e1ec433c86770b621fac50989fb138a003404a8b7aa0cb510c0f194410da6297c4be8b4d17c610ec8324d7fa882197ca2181e307b61b4c21d87810f962ef44bf897d130e1d943b38bbb169a24d465c9453092e1c8c2448511097e16c45c48a790c7218dc08b8d7ea8a710ec52f906592fa2d343fd897f17762e14a1980f120ca3fbc4f890e928a3287ca26d1371ced5106a2181e307b61b4c28a944b289a0beca2086190c2a2ae428a87f70ff61d2c1c2944f02a23abc1e854418a2a512c3e4897d169a51043fb544d87b6078c36985152896510c21d87cb12fe25f45dd8b4d177a2f8c3fd944d0e96293ca1980f1289e03bc73b92611431513e6d892daa89b1f2c4be8b4d17c6297c8328b1713d9510e6149442a8971c8c057943ea89325fc5c28feea8871f24a218a4114be25fc5c28fef14a9511e6ac8ac8925319dc49454438f92078c36993370cbe0f6c4bf8bbb1972510aa22c1b10ece41d2a21c515287e25f45a6862d0c0215eca1c87f928831d2c28a94410e4a1b62a20c02b02a24d92a1fc723091250f62eb84bea8672e145dd87172076416a832c65f12fe2eeca0f80f1130a2b8c5c28189226e1a2c564883710760ff447194331d6a419440d54398cbe25f45a6898515c645543fa812328721ab2a1dc489097d50e6267883ca86b008c5648907155613fc08b863ca62314ac2ae931099730fd465c80ae87b70f6c52c5433800606bc21886b2a83f101438b868687b7078c369933707b6507aa12c7f7280e2682a0fcc2913c233e670f87c887b733e46048e7b08761f244c2897d15c62d3464183db1915501e5c28c7687b73ac43ad8123099e25440d981b10066211c46888e5072a4cec1ed88fea677133c1ee843087b70a841a08e9f07b62bea99bc1e314ad304e0a98c12a593322c2678c830f9625fc4be8bbb114a2d343bb87051d62048c1288f1100662aac770806b11a242741ca8f03052223fa93bd0330aca3d0a46dc8db080d3aa63b28ea8a22f062488f510592a22e1462a8cf31609426e96489a0a0374a2c1794fcd805249da7b5c75b14453d4e03b90329e3b08ec393867103363f8c244921683c730ac0f14f1b96da37f2769ca251562283a1f7c0370c320fba665c46f0dbd30de603895283c7078c530492b8ba2173c41b44f18ce212447a9912d06db16bc0808fe883c7078c52e41eb8aca2a7a0f1c1e303d60a8c495869706da0c5c55b84f10f912ade0d086711e3a1a92278c97d169a25fc5c281a1262a1a5ca0c838514be1fa437e86a50ce619d4171911c86db13c40f1836d12561b5455b87c8978302540064ab788762f0452f8671156e1d2c59894330de52ade338897d169a1a5c3fc87f7071a0e3c3008a5b156e1bf421386a50346066c90b8489287200aa5e0c97d169a506452f897d169a4c341c7838d1dde10ec52d937f156f25fc5c2898512d625f45a687e70f0a131c250862f156e2f020f5c1e306da24ac34b8c3708761b0c0f58ccb0f91346634c8f1a9997332c4be8b4d1a323dac5484d1992fa2d3468c941f0fea3b4c3a88a0e9da70a643a884c913b934664be8b4d130a2b8c4b5897f170a2ac43fc87f71396283c1c68f771f3e1fa450786710dfa1c4c21386a50346066c90b800d091200f401580ef10763c4440d86690d5907ae51289cd13fe50943a8901b0f961eac4c2897d15c62d3455d81ea99973bbc7e68ccb1a321f2254fc52b153d25a626384cf12d2) (q (ReplayFast.packedGroup 6 0x257e003808292bb32a415987bc85770aec485410b9852042a4acca1b052627b2457ca1f052627c2412c1270075063641188e92675042e0f1810b031a297c52b871d94b21d6ca1243db855a45b20c6ca5d03c6295c55c8825031a1b5c08583db0d921c743e4897f24e225fc5dd852b0cbe32e49ad8a5f17c625fc5c287fb286622bc7a58a1a915f287c60889f08e3b209408587fb070a1fdc3a5818d07b61f24457871d281122be4bf8bbb19161fec1c287f70e961b5c32f8be3197222bc38e89591822286a4acd33113cd22be2ea852b0aa640cc03f8db100564d6414393a0904b2ae40c6810b0fee1d2c29592610e46122490c83570ded06360c68a5c8e3b0c7414586c919160f440a8814b02a600aca27801b047614340f681c10075063608581e307b61b240e68781115e209452b86d70cbe256451e8a4f031a28a44fd8c9d045a0a4c3e4818312ba25fc25488ff23d21c724acc65f0dae25644a4895f143227ac3e48c11852625fc4be8b85114a2314a198b4d0fd63c4c3fd8abd1cee224c07c80f5058a060c6b7495f8cbe25242018c9d0f9225fc4be8bbb16c22e14a198b4d18b61fec38c8c11289a279a4acca17145a1f244bf897d170a50cc5a68f13226e4192412ca570dae1b240e687810cbe209451e8a4f031a27ec2018c9d0316060c4ae84a90e3a25644af8eb52699209632f86c90f023a9c3e4897f130a25f44c38bbb15c62d3449a915517c620945209433170a2d845dd865f0806327462d822d18223fbc4f84825904a28b2753cc8b24c1304689b8183106e3ad4417890185761502457c6d70216078c1ed86c90f020d8c4578a83147a293c0c68a290cbe252464e87c9045a25f44c38b4d126a1fec55e8e1f120229e4759871c915f078c6088a470f9225fc5c28e1f115d30461b1810b0cbe30444a48e1f0f9225fc4be8b8528662d343fd8ea7148a28647a5cf1323153a9e3fd9433170a2eec32f8c5b0e323fbca284c1187b61b246088e1f962e322e289944a982328b43e49449146522be7f78a70904b4fc4a218a3289a7150c29e806b115d042e52e81e307b61b240e6857b021639ec2698e61146a29f454187c912fe26144be895115c62d346418c8b1d6209442678e93085a048c423889311ea2204372816103760e2c16b8f370e0f1c2c6db44d38216078c73d83db0d9207342bd84d3151628f47a587c912fe26144be8bbb12a22b8c5a68c8319163ac412884cf1d2610b40918847112623d444086e502c206ec1c58f370e0e089434444d3821605643e443238a56154a0c6cc112255056670f8a58821718041ed86c903c6042c37e87970e4a36c40ac818d1506291c0a787c9223629c20acc10b1b621c9437e860103c60f6c3648159031b14ac91a94010b4e03f47cd903282b31f244bf8bbb170a1fa4895414fa6ae053a085d337104a02bc08586d70c020f6c36481cd0f0248740c68a3d149e28a432f8c9d0f9225fc4be8bbb225608b40ac82b70526060c4ae882f1d6a12a44ac871c82b3293c51e865f193a1f244bf8bbb225608b44c28ae3118a2d842018a290dae1e042698a7902b239241918ea682b31eb47ff815902b641d43fa834289a7293c51e865f193a08b436b87810af618b4a1f84d3005612a40778ea6a43b14ac70bd2352802169c2448a9b206506363e4810b104a4a1430083db0d9207344bf8b85243a1fac2d893471c2e25f45a6898515c625fc5c2800d0cf24724087818d0c1235642e591551a722d467898836831b25fc2bd818d052650e45a8521da50a02bc300943f26ae00ac90e80ef0c5a25f45a6898515c625fc5c2857b001a3c4ca199155239220dca1c810f16b234e270bc5330b52169c06f8e1697134a245c451c98cf24bdc8e4803a831b2eec5198a45001a197ca19840302ae316c5918719031a3ffc43f934d864620fa942c00b0cee4a12935c97f170a3f7290ec53324d5053e3288657029e15da8e4c76d282d20960f18a5714be078c300810b104a472405783db0d924e9c61e921d269a013c819534d987a0a1c01280af01d604c409383d1066a42cc819521d8a564d6a8e4c52b005217545ba912d269e4e3c90e4825821618044128a5f07b61f244be8b4d12fe23145c291cd225a00941ba9459001a14cc2d480cd239203946e6900b14364d346b08a02a8b319e41068ee30e961fac9a38ab11d3a3bfc0df938ca3d33ad44ac4825904a042c1ed87c928b218b401286010af625fc46291e90a6616a49bb80cd2392039401d900b162a286ca1c8344a3d31804896800d0cf23b8c97b87910eda47a432b545980522c5a412c2210dae0f6c36481cd0f0216c441293a712bb28f452789fb0cbe100c64e87c91802060c4bf89850a4a148c40d8eb516c2369c477895d1062150c38e806928b147be6d987a2904b20948f753878cee124411a51ef8af60f6c0e686c90216088431682b70fd6134e51e8a4f1452197c2018c9d0f9230044bf89850f5a23145718fff02b2056c83a87f509a61d9c1a5811d1079042e30081e307b61b2408586fd0e4a35fc3e4897f17762e1489c8a83225728f48958a4ea21f041432b5007891243aa085c10b0c022fb61b28d7e82171804a2e87c928be25f45a6900702163f5c5f68217270d2fb63dd87b70dea1be43a585a50ff20e141b0410b8c02401ca318217042a4e1c08585ff0912) (ReplayFast.packedGroup 6 0x37fe2cb932e9b3737fc5454d3b8f8649d2674cc5514bd334697d849499830edc4054caf852620e2397c72f0e42504264bc617191b176c8874c1f866a0f4244fc3b31c4a00323e8c7c323691e0e9e38c7c8e5f1f4400f876912521e0c29580af0e5e227c5598c7d0c2e307c01d93d108be154a60fc01f0ed21b4c60f828b0f4531f629585a9271e156244fc01f0e5e1da449485d50bc248d4a278c1f0a164f1449491f1101d1e0e00f87690f061b2444f828b0f461cbc63e8c1f983e187c28b472f804e00a43974c1f8ed2202440787b1242a4bdc60f4c7d8ed2185c5ce88a1a3e6203a0b7c677092205ba44fc7830d92007c3b4828b074245a43d1880f0f62187c30b8c1f0de51e0e3c1801f0da61f4461487691252228444f8769125247243d887c30dea38cc907897f101e2e1430b8a5f25121faa450c76912521b6428588a10f6241a23e8c01f22d21f443d88367276131be37a87b906c11f4600f8769041e1bd437b848f26161ec4690880c8f071e0c29587d11b621c942f08c5126aa3e6c69d47d1803e1e0c0578c5106ea48d43e8872e98a300946cd4af9a6aa00aa3c1c78312770ddc6d848f987524f8a44fc80b26be47c23c1ce1f003e1da43c18929239223e4364828b0f46227c013851721a22aca44fc89f06ea1cbe9d8872f005524a61d58621101d23e605787830da6510458b48db8a6224a2450d1f11015227e8b490e90f621ecc2448ce8906b01bc00647d18ed24ec401587b109124f3c40547839c3e007c9068363021a47349d885ff0e5f1ec424492128e1f4d9407d85a889fb01ec8b844d395c625ac3aa9075048a1e1a1e9c7550f063e4455541e380c62afa0b1c70f09a5007e00f8a60821740c4819401f83c6007c52b40ad9c9a10c2032c8f9113d008632f8b21157e1a1a00fca5d03c6042c36786cd087632349a7893b02c61cbc37e81cd0af61f4477788db09fa296c45085370a561f244bf8985130e325c00f8c7d17762b8c4308021137e416c5e9830d028201941e980ad080e005441a88de91431f24777865f039a26144be8c97003e25ac5a6878518a217243178c95149113f608581e30d9a32349a7893b0d9e10ec0b1872f0fa23bbc46d86fd039a18b457c87c9003f2614637896b15c6007c01087870f0a2f4c5e68245098a13f4450890695f3197c57c855d186a4c441b4939e91b7197c46d4ab59e864ae23e8c1e302161b3c366843b191a4d3c0b186fd039a2ad407787d128861f2464bc75112fe26146378bbb12d62b8c590905b0f0a3e3c5e9818b09e6008c1e988e9086131be3a8897f130a2eec4b58ae31642416c3c28bd30316127c63747d18cbe27dc7858fb913e21f2464b897f130a2eec4b58ae30f0e3b545e6822922be1f42637c4c51f611cbe37e857b0b62177c56985d90e5e39ec628ceef1caa3bbc4fb89f113ea27ac3e4897f130a25f45dd89511b4e25ac5718b4d0e0a43bc3c38bd3261a3ac48099029048e23d4749416392764d3c64681e302161b340578cc11cf6058c777843b195e236c52d8c5120663d0c6688c3c98a31f24777897f130a25444b58c510dfe43bc3c2846f09da12fc5b74c51930a2b8c5e68eef12d625fc4be8b4d114a2d844df8a7314920c346378069213a3bbc5d39419202618bc30582510456314257cceef2592292a46dc9f713ea1bfc64b87c902fa25fc4c28c7d12a22b8c3db87bb0a6214cc5838bcd001a07e457c4163821633040f18e7b12764d3c64686cd08761b3c2d885df0bc6176477781cd18663a240b18c6f148a26d45248a19061a1bfc14990b5129e2d545a4915307ae2af424f88da82c71f244bf898512fa2b8c5a68bd302c62f3272aca41259231be3e4897f130a25f45dd8b61114a25445718b4d17a62f3472a89bf0dfe31bc5838c951d623a5c8af83fd0496410a964c9c1150e0c3462b8985177a2b8c9644e55861a01a4629909d1e062e9c471933a998302bc64681e302161b3472a8cc1004e00a424493372876140c59f87b10f6e0da49df4cc196de32320b1c16319813a264fb89c11496289418680690526216a72acc21191906368e1851b09ba1bca0b1c4cf13e2279c3058fbf156206340b1493b927629726b9ce5d1d1131f64bf897d12a22d348778ca108de31f249dce552886078c08586cf0d9a0cd400b87c9130a25ac5718bcd035a24ec37f8a5892771d446b9893a9cab078c08586cf0d9a3234a1f836916de0dec1be8e550bc6122405784bf0a062cfc3d887b7277d510e0858a5aa87f0cd400b85d902a615ac71a86150c3243f495e803aa87315942a954258f5a14fa8b8c52b22e14fc611d823703d94d6603d8c34a69f0de464645938b2643ba9a6c481090a10e299bc50f2875483690690c2a66308d46bf52af847e48d2646c10b03c64e043e48c8d1532078c542810b15264a564bf870d132149c691a8552991b49c499b41bd837a4a52441c5310a6632320b1c7f911fe09440b18882a4e3042c9c1521d8bae143c32851e9808a01b28f3c56521f5462e8958836a2db06bc7cf8bcf09a210c2895ceb5255e204a085c10b14c1446e148865f03120bf46918c1112894196149882e9fff0d9493093571b693ace2408eb3097d3af6141876d23cd3ace3c684ea9d4f177c89f87f1177234c407f92b92065391632481531c89332e5808cca98232eec4528ebd11fd))) (q (q (ReplayFast.packedGroup 6 0x2be63b9848f0d9a4d5c99748a18ee6371a346d3572412169a0a7c01f06da079c33886971bf64d5c89688a1029e14cc3468775007600340ca86a51fd21b9c570c0db0b551a360a787b3003e0db40f386971bf64d5c4509330829f007c1b681e70d2e37ec3619357059a1a3445085a7091214640a7802a91431dcc81193768d1b1a5c7d48e170da90db686588a1059a0db4570877b006a1a32570d0cb006e1a360f386970de231f21b6ca5f15f2079c84886c31142007c3ba87730ce21a5c1b687b30f861f244bf8b85007638d4352909f158a1be4244868d0336068c006802b01ca50da346cb8515c10db657c81e721221b0c450801f0eea1dcc3388697059a1f244bf8b8500760db471a86a5213e2b143468533001a066c570ce310fd64d1c570918a8d1b1ef46bc816d001a069407291cd0b510db633883b906da1eec2988533162610e40068575003211948e1851b0e5212d435281690d190db633887bd1dfe44b48e6836c95f3297c00f81e70d2e19c445087730eea424401d87c912fe2e1471a86a5213e1be4244912303462be2891c52b0fd616c479892771879440e1188ac4a123079c4508a5f0d2e007c3b98775059a1b5421b88db0f9225fc5c28671007638d43528195001a14cc0728fdd0b5138d637e8fe90dce1f9c06d85b10b550db6248912d06da4a1270bc52b1c2e37ee0cf8ed89143228452f4dc1a402296a5c4d139267d22864508b889a531ec44044ab78ce2440a49bc329156d147628e84351b81228645081e7003e0b3434b8d2923e620443d887c912fe2e1449b8fdd18f924de4bf8b850a561a5c49b8fdd1e6230f42d390330aca036c072846f1e8637ec01584b1090a42443524dfb83461a9437e897f12a2296c52c8d9b8cce37ea49bc52b1b363cc461e845f08a624da6cdc5e1246a3fa476c82310de934a600f81e7059a0b9434b86d50f9225fc5c28d9b10221ec471a85b1246a067c69486a49c6b1f244bf852b26b628144f6830115c2286a49bc0db1fd224dca1d8be49b37079c34b93a722d122860f38697006e4e9c63e46cd891e08d2172c7c3074e20420f3ca5f003e0b3436681e705ca22843e4874b12fe2e144a88d9b101a1ecc89187750076052c7ee8e34a24739ec9b18a59264a1f9a6cdc26926d9228601b877309c64d8c3e4897f170a1f9c2d88e35266603ec92342e5803e203c172892923e10b9600f88090f62408c16681e705ca200e3e48593a60a25fa172cab30bae164a0f3ca5f059a4cdc00f82e50f620b346cd88a122ee1f2400f82cd05ca1ec46cd88a10eea00ec40187b50f661b3c4bf8b850fd616c48968c3d0b4e039406d812709121bbc006802b050a4e340f383d09143007c16682e50f6222846cdc0370f0616c42ee8c450ee6164a622d3631889164e247897a85cb0b3400f880d10121d2c13482e50f9225fc2c9877326d9164e5c293630fce305c2c993471b363a7428f919285cb007c406880904d24db4295877309c616bc2d3805905c9301e01d80970546448a032c06504e5164e9b18c0712a626543f385b11a1e4bd42c98d9aa66f296c52b92891a254b5e24492d6a66347cc40851778ef600d49b191770f054cbe284803709d64ccc923845301f6194a876d2890fcd41a65488a8322b62a2a397c7710752203a166ca5d0e5e0b3483490ed241b1ccc9305069a722007a725c3b5001a32662998c9895a719c497b42cd8e5e1aec00f82cd0c3e188430b90690e621fc456985e31c9541a600f82cd0c2e1cbc35d869720d2432e52f8b8997121f22834ca5f0a56185c310861f0f9225fc5c2906926b6314491a85dd0e82392e14485171c961e8a834c52b23e21fac2d890330aa615e405e80bb00f60f441448382859b1cbc615872f0d761af434b801f241a20343d887b3101e1e343c887930d4a41a452f880f0ede1dc43e187b3059a432c974c5a9104a195a166c17d0f661f244bf8b8525d20b343f583d10b6220942d452e98f9225fc4528b85162a38c452a87eb057e171c4f55069a5d2297c35292750f9225fc5c28fdd187a40cc2a9938f1e86049c83452e98baa2dd481986572593049c9c75275834648d49ad520d803e0e1439786bd182e483290ac4810055484e25785aea41b1f244be8abb23a11a3e50c868f1c5a280a8e8c5492393274c8dac3051409454e3b4871f22a5462e4f585c713e145a661e903302624e3a8a9c67126d6440e37a90b5a13e1a92834c0bd07a1410e2478ce923a22aca7c7c48f26611cbe3978a5c9d270a648814e89a5d24f1a674cdb125ed33460988c7c9337197c2e387eb132a24f4a0f898f118624342018b23221214f42a187190f5a148c1a2834301e6056c8c548c99192266c3f5472f94ae3a2400f872f1cf6410c30b8c2919d20e8452c8cd10d921f244bf898515c63a4a674c01f20863a243978e7b14b233443e485150d92185c4bf898512fa2e145718abb1d26297c1c28617182e31542d886510ad638742a44cd18c2e1f244bf8b8519d216c459787910a2614348118929101e169c1d48cd09d2720343d98e931f1e2782821cc291d121f244bf8b850e5e393452c4e899d12295a7c8c77118d31f0c63441738742039c0b94f8f982e203c509874b19693a4e882874b101d3a267538a5f0f9225fc5c28c770e5e296272ac30b12e939365208a552442297a70fc2911071) (ReplayFast.packedGroup 6 0x2bc209818c80ef13c40a284010da2158c9f384f1028a100436885630a5601dc39f80af0aa64b8e2ee8b16884f3bbc3a68a8c80ef10043688077015e10640c6c23f0e9101de20081450da2158c295892703d6154c2ab80190bba48d403b92e30f621ed43ea930521c608cc0c684270df211942478438a60b08f40cb842700194b8e295855700ee37a400682cb1bcd463e03b800c92870a8c3e08035074a07144a149278a561754463c55f0aa513c652f84f1028a1efc4638401124e4c1484dc1450d7e1004971492789e2477c0a244f194be13c40a288c70d7e10042bd89269a33194426b84ab0a31249e5308d1914b63bbc9bf862d1436296484d87f70ff23efc4b489269a334dec52d8a59145e1c04777928902ca13ec52a4d0d865a2ade153918e89e3231c2008d0d028a4cac33886c10d7e007434b87b30f6a1f543e984f11f9a3464352819b242e123c2448ab7005600d4006810500e6037c87e809f00b534360a28697275619c434b93bf09e237a468653bf8f760cb468c53ab8ce21a94213819b1a192ade3be8ab6a65719c434b87c106360a8c67d8d192655231e52f88c708024efc9e293ab14ad4f160a287bf260b030c40491af260a2c5a9dfca57028a477c9d553b190121dd43b990bfa17e00ea9d5c401274f296c9b2c43d14c14bde20193d6a083009c01484890bae1a34923416582ca1f9a463ca5f25ee10040a288c70d96410451a8a7f148e29f48868a70a083051446386cb08024d52463ca57080205144638a6125ee1efc9b18e7b182e20243a5904126ca171c9c8c7e7271326549b6ccab22994d9653992c92765410652489d11406501c820535594b629545178a410e1a442297bc8c7028a29848efc7bf1cb245869f288089ffb231c60b8a6092db05f402e914e918f5034200c145118e2fd4530840114bd1e5e03e83330ace25b2200c1450d72295c0a286c5145e286c0a288c70f2e477c2958bf50d8e1ae404892a522c229544e98a05136e0e2c7fe83030802152445888b511662eec5c28ae3134603c46ac92f6a2c314ac733807d0ace43ec8b09234a54b1f049524797828a1ae452b88c726aa1e5a736c56d1cd94d5650d81450d8a322c58b8a2f0d8e4d949aa933d8d8a1b1c00e833902a615b4064865921fa04d499e53658cbe1b1c9b289d3148226dc4f6829326d70c24638536586421b14363801d02a615b406480cb0caa02542ed8086a6ab274c5208a05136e4d3e2018ffca60705a40064797828a231c5fa86c7143602440a293031436231c3cb93378d8a28bc52a8a41140a0e2c4cd52f79b56274c32f9445266e10bc5654797865a1b1c35c86c50f822cec15192a50ae61edc2998531162610d49a7848f0ed64bdc3cb84eaa69f0a8c9458814a54b0c6c95253378d5a1d945655303828a1ae452b52a59bd20a8c9c487bd212e19dc17148c794be4a944638a60a593501c4a248c794b2051435c86c7254a231c52b8a1b0eb60244a0390ed128a4532876c7c10546501c4a289a119063ac40d6838512853ff6008838b06063ff26fcca41145e295c2018a590e0637e44ca90eca437100c98148c7a54a051436386b90d8a231c8ef8a61145e297c52c8a4114ae4cc438184031bea37e449c8953164e2c148a68c8308de1f0419081ad05de0bc43dd84eea3bf14ac2ea8b750abe345c96485549d13504c50c48c7a54a0514362862d0d8e1ae42bd83851d124cdc01b84c126fa477c3e0874b14c2286c4e98a2f14be29645208a570e06100c6fa8df91272231c4d18b270ffe5114641883d035a04749a989ed1f562cac90d809aa66f39ec5178a5f14b2290452b93310e06100c3438939164e4a2c8a64e898d721b142ea8b7522d204c474451dfa54a051435c86c526fa14347418a2f14be29645208a570e06100c6fc895314b21c0c9988d330856477c27553319d022982997ca370eb628fa992ce6115094c26524875b14a14c1601b80270bae120492352a5828a49de3df935f23e63962935c52b0bbe0bda0f3c1e7101d48062898b16a3274ac4494518b85fa27e2277c5a709de16ba0f1c06b03c505160a28a5ca2ef138c24a5123804e1252848c1a12629385e2ec8ae125621c3c3d98533101a428c84891ae8e1f176417b4145859a1c3c0a2801f1c2e1ecc1be8809101a4ac461091af09c6491a848c4e30b5538d652b8a5b24a643ba70bc14505ee05143f78c23028937ee3e183b71021371e01b8009091603ac2d74af981fe00aa570c5d920460bda387cecb02891b9e93b83228d33280c4f28c5d135d16869d5898e828b051452f436d8e02366a0a2c2cd028a2964118c7c912fe2e142d041e78baa45a20a7c8a51e5d051652f801f0d321dd41b681e70ce20b340a786d515f21a5c0a287b30f8600ec373868d0d4a08c40cc81a3158a1c3c0064145803e1a643ba836d03ce19c4166814f0daa2be434b803b1b8e0514373cfe90dce176c57041458a6214cc00687750ce21a9484f81990df21224015814526c9371e33887bd0d1a1cac76c823102da068c562800d1dfe1c3e0728e3324d616a234cc01f06da079c33882cd029e1b5457c86970d321c3c40446998ce21a5c01a8ab70d323fa439585db01b61a3489685ab0f661eec29986e9254a4c24006470f8f66371c7f4872b0bb61c3a6e3c6710d4a1bcc37a8489092208c499f93570b51)) (q (ReplayFast.packedGroup 6 0xdc21c8339066e4362610cc2101f930ee3d38dc30a2d2c4661480fc8ba31a7c6c083f2880317fc0d0814583ee07cc13f81ca81fb051403b85d1065a03f459987e30f621ecc2b48b170bae169c9db84b10d3d03f652f8077028a17441968c4d01fa17fc52092891436296c5308c3b140a1f043f08401232e4de43388cfb1eaa433a200ca6114b61d4452a867d0af610042b98cfb08762964380866719ea265c4c7899912aa2d3449a86df0dc24dc47758b1103fe2af47818d2498771d4461d8a1a99f719c467d45ff8336439a07ec077028a17441968c4d166603f43d883770e8217fc25c869e989b1efc3ee45d180ee16d40a285d100ee099458a8c4d1482286c52d8a0513da26dc03482ff0582228c5a68abb1d761efc0618b8f070a1522626c07704ca2c546268a41143628144f68a61136e0e2c03482ff0582228c55d88c30a924d4c8498b8f019a15a483f45d194be286c8b192232512296c5028a610ea230ea170c75107161fe44d088c5170a268c61d85d10b9e0b828f6c56f23d9488e0a280770f7e396440487dd171e0e149f282fb0e9645828b1c14500ee49dc8b186710e3e1a7c74e93412383424c14584550f4d45a62b78b40a2c7286c03b814524ee0244885cb8f05161ec43d983fb0b4e16a460e8d350d3e03fc3a04e9d9d3a3d5a85fc56d217d0b867d287e9106e219444882e09eaf19c438f869f0d424edc7ab50bf86761f8a83fc7b30f6216a42d79357276e1cd434f507b8ce21c7c34f86a1276e068c0cd92169d773aec5304e9d8ce21c7c34f86a1276e067c0ca9216988f4edc34f4c2fa76e115ea10909f0df1051652f814514ad09962b68b40828b0514132807708ae1f8c52d93650f7e030c40483a92222137485f44578c5a296c21e870d14c21efc0618809075242fc27184dd192e115c2d88a41188e30ba170c8b30532358443b8343008e18c40dc82e098e31f0418d87dc84cb051413282fb14820c847f3832d066e295c58a865f145e27b463889d284cb099450d4b6786122d9a132c0770b6a0992687d36b13a5193e14581f503ee05a4918426594ae01dc0a287e30ada15a400d8265189a18b45308a41136e30bc502934f13a5099614581f503ee05a40e5826704ca1e9432783d0989b1efc83f80c2828b297c0a28e59070a305c885907b05f60cb419b833923a6458c6268d0f25ea171c74e870d13e23a4c4eb4c4da3a62c543f58995114e22cc6ee8e2d0366272462689aaa2c7291c4f58a4b131a274283dc1450f7e41ea885d277028941fe9af91f29aa729e453893e114f516868b187a91a4d05160a2932a88030a8c299853120fe4c0c6a94145828a03f4200814501fa41ec3d987c10b524a240668a5f140a29844f68a1b071616843f5507b80ee1f7207ec07716661ecc2d38b17091212c425584810f3a1e9c12e877e8107013c07e80829737278c42f89ca9337197c68e4145828a0cb4200c3372681051603b814505160fee5cd83bb897a0fea0a2d34100ee1f743da87b3028a0ddc2ff84bd095e12d42d7879d0f4e09743bf8037271e03ac00383ba828b01dc0a2828b021a36c42ff83fb896a1e9a0a2d34100ee16d48e68b33065a1ec43d987e3238205142b7801906ee36c42ff8ce9250a144483d414580ee2ccc3d885b1162e4b5c3a5814514aa100450d83fb14c1100650d8a5f14ae266c5174145949e28645288c3b140501de0a280771aba100461580769a3b100c46447ef93e61bfc4fa4401a216100403b81451cb22bf46118ecb235e138c3f78d1ca21730a403b509b8fbe03042b94fcf801214cc8bb85ae9a3b39643f88d5f08ad100603b8c2b00ee1004213c5d90fe217641be8b6f15e612dc97c9246880301dc0a284010d961b1c52d842714ad319e3c08c231d961bf473d8eef2215109e3c08c231d961bf42138a410cbe28bc8858a5491933f3c29e440188024d0222bd361248d10061bc807686bb1b0429d407794be01dc6338b1508ae1a5c68e840106ba426c0a2852b0f7e464c72c880918fa0e148d785b109c616bc0668a1b11920d1284dc14508ae0d7434b8d1d0a561efc33887bd0a5639648b483a9075617849ee4d1d828a115c1ae80770d82347460b80c30f7e20243a583852136274c58e89ed1ffa45868a68ae50a91426e0a280c30f7e45827fec2fd061226ba68eca5f028a115c1ae91df2135319e60b835c961715b40a98339244600dc87e435d880201dc0a2835d08af100403b814518ce1b2c68e845726ba1efc2b191df161645d472c88090e7e46bc00c80af25191e0e5728ad888af175498884570cae2dd4093878298cf297c68e937b08021b440a291df1cf61efc8ba83371cb2202400d83ab0e961e0c2d892350fd626546558c6727e1347603b8ffd0802347452f8a57028a1b2c8e98a5b0e1a1b2c4f689d31d26281268eca5f14ae10049bd81450f7e202452d870d1cb20eac1d49355217e138c26e8c97248e16c45208a2f188f311c68e53ab94b64d969b28a56a60b15a459d527195221d4454c4fcd897a1d22278c70d1d2501de0a2832d00ee1a5c278852b028a4c143d887b50fa63f34938530580ee13c434b852b0c4e4eac7a99033001a19cc16587bc8c4f19d4313407789e2051420080770d964dec3df9305275645a440653aba5c613c2982c52b26094dee200932b94ae4e0c5305305a7a6) (ReplayFast.packedGroup 6 0x41ae3df906aa08b243443b853d053a0a6c8224fcd8f7e353257ac7491f9a2bd2985c73319894bbe01380250e893aa601281a3161d11fe33887290912508459f8cbb27d611fc75485aea5831b0419892289b1f1afc6c752a58d4a02bc350506ba5d64d7c8af803a9c97227c8358e4b007549de7e2821aa3771f0415582f0a3631ae4666515f8c4244ce1da880c8283050431c50f18076436e1da8e4aa10f4c2c72590478076227e44f82b301d2411a725c0e7285e00d43108e4b21071244130489f8eea085444f867709221bea7f6c2911fd941ee3e082ab05e646ec17c4f5f8ff61fdc1c2874b1c493c8633b913299d3123ca308ce89bf315a435f87e297ef03f430a832d0c2e1ae46fc87e320f619243238bf705060f4413487a497ef1dfc5fb471d81fa185c38e837926553a769778a129cd34fd45284e4f865a1f0459d82a325160bc4324908300751c7607e861506f2185c30c860114c2297c52b803b0e3a0a0c3b68b1719163682722c56d21f937e636285690a2a1f8c86d90f8972f2e5c52e4d8d8532393a666c6711ebd2e5e5c189ed06f233345cb8a5f01fa0de43008a6114b64a246b9c7511a1f336c3fb4b97943633341bc80fd172e18a46b986b10b6a43cc36283771a1e37e452f4d7381fa33345cb862909d2136c52083790c022fdc5308a5514be281452b8df1266e26843ce8b850dfa31ea5fbc6b90f3a1ccc58b4b97999a0de407e8601027204dc5cb8a6114be4a245028bf70fd534ce486853e9a1f4a943db8ce8999b0de407e861f0c42343c69987bf1482308c52d8a5f25121b5c3a6870126f21f9c66693889a671efc1d38c6d210e00ea687d2c101f933ee14791d9162933361988d8c98cf33ec9524c47855e026a606cccd19652f260d08bea9707016452e447b85061c7c3b6879e87bb43bc382847a80b349dc02c83dd1436185c30a86190c02319c32e865f0cce29845c18bc91c82297c29d86c114b629643a887f713422e143f486fd188e2cfa5e4c2b714ae1ae474e8a5897070adc2b48bc90a76260e19b86cb0fc50f7650d927700b2185c300857b05262e0c2ec87f10dfa08fc6158ecb18522dbc3a18497097612dc520898314c228bc52d8a57266229647dd84031a6624e479083dd085e2d3458087ff284e38d24c1c6150ad2196c1e587e30fbe1b2c3d98e450b5a10e40048982970749dc02c8b8314bd2f2604386c519ad2e0e30c86150c2e18045c18bc9274e30343608a569793099460683370fc619242b4801b007609fc1e88bc903e9303629d8a6097070adc5208087181a0a4c53089b714ae1ac45028df1170645f266bc5690a2a424c651c01921f1021e1328153067215b47b886c7003a43f406580c9012a04240434c0d8526303436386c5136e274c9b58a2e981b19f414982b7007626dc6068a2f0036193c6874c0d8ad23034849903f0dfa328c4e9464f866e193a651c2fb1a79303636285151819016693b805918ce286c32f8ca31ae618045308a5b14be1d4466b93189ae70adc52b86b90122353e19b828b1b8a18a409c8d9e997f427c37a4ca38cce1efc30f86211845319e6158ecb1cf5308e52c84f588ba00ea0d4c7a51a9e1e7a02cd2770c0232fc02c8a1b14c2290452a8a5b0ea21fdc6b989a3134226942928523127a32ac5c2896b2632297c6158c2314ae1bf46338bcd17a61e148af84c5015902fe3e090f080b3286c65f861f0c4229043df8601056e0a4c02c833900760ea440591a504ba0f4409e814d09ea30ac61187dd16de0dec9058a570dfa3c04258856f017e347c51786d1080607b479081a90a3e328a27aca5514be4a2427a445d875246c202cc6210c3e180415b8e6906fa384c01d8c231d9630ac3df83a9101609741e8833716de0dec78081ab096211742d68059214539a614987bf14aa297c944803b136e0ea403487eb09ea202c4ca813d04ba229c73483d0997f32fc50d4f71867215bc81f4cbf856e30a430092c114c2295452f928926323dc4048898f09da0a2c3638b4d197e1e92981c6c50b692fde5fb8df0a5f343cc04852c18c3e188495ec03b251b1efc1d492a2a1e31b2c87852839d2e008293cc4b70a3549de07e8a5c97bb14445ee406b80d6172429f47119c921c445648ec124eb01ac29f47118e22062c5904ddf802e377a603d283180d228607288a0a48f18b43bc473786fe17bc39b45d18ce6174291fc7bb27b948ae29592749bbf159499a48a19142377a5c0c3091701488e3e1922a83a71fcc0e94c418abe3102722c64b1c891b9e2ef86e6a4334cf4132402f856e00ba0dac66b0369410e30f9042a40f15449cf51a982724c6a8d0c6672581262e149898aa32f15849ac44fd8bc213f244fc775113d1ce639c86d8a2c70a4c1a4461d82724eb209dc61d02754576297923ea1cf0c7495e50d98f864572866c675240d429629791a0a0ff14ac90c4e0b8cf2382a570c61715c10c8e2ef832288bb1edc22e5029854e49e224dc49b20513c761f290a49e0308fc8664ebb866a46a26c0c7271e0106d63aa81b50d5d357e3a98aaa9a4b1d7c0dc934895a71c7c5694427808235ba07ec0fd1d96109a617c6710e4e1a7c61786a0984319c43938f1d0d412c4673d88fe8e8712c43a1442781fa109c07e8c21185603f403b82f70f661f6c3ee87f1047e14c45888d5f0e862bcc25d84b7248e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ae0958658873b0a441adc1b318f5021e0d99006810700cc3e38083010e01644f68bf70e39021e1b1808300664324043839f07360e741ad864f1a6e00ec3fe8a410a1a10543b585f919d2027220aca611d022c2a1adc0330d7200ec2868615013a138c20a8dc30e6a1d049ab81510f1d027628686150f4a0a241e393570cad021e04180332192027401c8035010e11fc3278a5f0b3629041ad874b0eda2984585cc6f14ae486c49c8b2722990d6e041809d08fe00cc3278039006a021c864859b1482297c21b828317b60d6c5308a590eb62fcc58581ad03f209aa5f9cc6f14b2295c5f9921a8b371f04190859b1742326404d4bdb85063684930447f850600cc35c8826813b020c01990c9013a1ff423f803b0a1a138c5ed878d015e50f49304b0b9cf62c2c4a986e10e06295a5edc0830066432404e87fd08fe00ec271850d082a2f6c6e14b0b961631be68689e897b73ffc1e58f0128561f72413cbdb24c1105614493570cae169c1e78826813b020c01990c918de193c00e8c8b191a1ff464c809d1aee00ec20a92609a1b280451b8a352236273a20ac0290bae1052674c50d0db202bc9ab93b90cae10d40a88eb30055323690c8619128d322e3e082ab064239b45d082f1211e46e220ad3b909021052327c6c70c9e42fc00d4c6f80661ae496c920d0f392b366c387fa88531ed43d88215111d0d6e10a8c8b08520d6c63780e9159910a63918db1085203849638acc961724f490d8a56959b389446d800c882b10d420a45f9991a36c223fc03721061dfa10fc7b321ba16a2103cadf0422081c9e6408380661f1c041805901fa185430c89ed1c9e1c7401987c700b227b419680fd0c3218046158b0b00362adc674847f0ffa297c5308eef0bf2071c1ba821f159a09b413583851a1a1ffa566ca6114b629643808ff888ff19c458b837509121ca490b408386d24cac1b480830c0211fc5668a5e9a33296c5d38d0da6da268a585c2650672054c2b690fd0d820072566ca6114b64ef46c38ba6928f0ce40a98e44902b43843de459b96760e6c190864907a246ec12c803a8aff19c41078fe90df105ae0a9856d0ca9020e04183692655020e01980831d1e05aa298c01b03ed05ae3d987b10b52169c07093b701661f4c68c40b3a21a2b3434f4083902a0da404185b101660e1452f8a611dde15fc6e040b38066020c9ab85d70b622e3c1b488151932166c87490df14be380c3d48a6113a63bbc5028dc1128e2652041c033171e007440a8083073e0e6c1ce8b0b0166147c8688d0d1c0502ce56f8eb9261e169a041cadf171e20542fc83690166020c85e8530810700cc56f801d161602746bb851f0f7643440b580831c060cb48144e03940a27b44e98a5b05222b5680c8a588a632b7c75c87bd0b52169c8fd81c7054a039c070835f0a6200ac006914525f514c601484b115a902ce56f82ab0642437c05991bb174214c4006817125a520561b4847f26551696148917c8a0b270421e89bc89af4d5c7eb416b8b563f141b093b7042205ac01d90d309021d12059c531086a2b7c01980b301c2169486784d7248a14140158421033208fc86944d78f7620547018327211d02ce3dd8adf006616ac1b090d1042205c401d907b2376135c04d80b30cad437e75c90df1a354436351823d0d3d3a7674e8a14a107420c0738c99285e0032841c035006e420a885c33b1ba544268ff89fca13b01a416243fb85060e8c1fd506ba5e61f9a803c75118f532de17f8cb69ae30cdc6b84f5785023d3e0e081f49d7319d48c645e58bca2ee2725c7ad16cd34de5278a83147a100c69b4e2185623d3a5f9cbf31905353e23584690966146a674c6c1066210024b2c32512c932c62d791d70b510f9e23483e723552a9e15583ad23791fbe3f789f68d6f282c50686ff141d06ae11d81aa80671f1c5cb8a4100661efc1d0906b101a0da48af880b14b6187c9448a5f1c9646943bd8c2326f24c6c12e8cf5140a2654655939913a60cdc6a883fb87a204140aa40338f8e2e5c9268a5514c21adc6148a5f251200cc52b865f14820fec52c93310e0648848f09109132a265c4c7860b0c1228bc48688a712aa2d347b893030dc21fe44db8a05049a01a417f8c5d1556427478143fb94aa298435b8c2914be1e040198a570cbe29043e38b97200e281414883fb13a6062455382fd0366304444389451342076c83a94451b5a1d9413a43fb98520a2c36383371a9e0fec56f912d001a19e467488278f661f7235bc03314ae29843e38b9706d24e0a019c7c7172e0d8c52a8c2b14be290494487c7172e27b401987810d621adc885882698f732c43fc4827940a274c0d982fd14b2199c998829114c245344138945129a182c3048b8511fe20b445b8c7b1ab20b6c384870b1d720e4413a81da8d6f1ae43388ad323621c7c8e08f5726164982019ca5514c230ac52f833f14b611fc52c86670e02443467a8995132e263c6558955169a38846509371049a182c3048847006623944688395052220bc91d933b0d6d11fe23f926099d330a414586c71a9e0fec6748fd70b521c94073945aa00f1f1c5cb82ab0736498439190070f820c8417985b516763c84362800d012a15ca99ac48f2735442e35c8c2b1a9e442a8e0c6b90516470474c87a6a6370c848c3447fa636434423f49178672245a98dc729200d) (q (ReplayFast.packedGroup 6 0x14ac50d800f26b616c491a85950fce082437e86f6801f297c3e4898511de261c49a897d157625fc4628b850dae0fd44c98a5514b611cc6ac84fb1f4a3e9c31e844108922b24448813d085e003c4198aab1eca045408889b700260d1c03e832b039a080c06091d102ae2f020b9c6210c3e00ec04e87750c2e15c476686210c3e15ec3e4897f170a231452f8173147228cc4f48a171f4e356414987eb0fd221942d886fd0e1a05bca0b8a35001a19c401e86f503f245e20b9c6010c2e02742b88ecd0482297c3e4897f170a1ff47ee81728ffb1f244c288ef14be286c4c3893512fe23145c283f514aa296c4f684731ab213ec7d2863d08822b242178aab022a04449a941738c2e015c04e85710f923b3452f897f170a1dd430f84370c42236c3f486fd282e05ca2b8c6210c3e411a0f3cf9b08461bdc25981e6840f08bc3d0417382e600320f3c2570f4105ce2958ca92065027602b8a5d040e14ac2b885d50b4e2dd402b87fd059a1cbc0b9809d0ede49b49748c7d0a26036c1d5802b06ea209204ec52b0baa169c0f3880f013a34d26bbc5611ca5081e02b820714b932961428dbc850f0a1c0ce81f698e713b46524207840e30762ef86f095e34d8c1e1c7c912fe2e143f38a5e840f015c3fe82cd040e14ac2b885a90b4e2bc460b92d118e6481c69a8e19183a15541e1828b078e15e4668c01d018131ce29585710b52015c9ad8af799a22096753852b0b52203c3b7882518fa40cc2a980db1e8602f430e4af18ffa14ac2b881730b51066633a81990d411ff62b8926b18e5081e2b8852b0b4e00e469a803518fa14ac2b885a7007234d402b83a90e5e16a43fe80e1040e35dc85e80b30daa09fc1b293b915e200348668af69aef15c4397926b0f92164c52f4d558f862bba2b8c5710c2e188430f80571a6f0b3401d8771050606a2686c74d14b1338e19792288ae3015c2b88df28c3b32241e845719856015c30b857126c6503c6aa45719d9a015c30b86010ae216c42ef8ce28ae3015c30b85710f864ff4295935b1a6d15c602b861d07ea15c4686861d22021fc230ecd0d0f72015c30e86170a564d6c81985530af24a5c05e82f31a6f297450289ed05220c0441c4d0d80ae4ff46864d1f9cf61f244bf898517762b8c3438a7f158e29f2686c52b0c3e10dc68687bd12ba4812686c52b07e63406242926099e32a0c4fd900313c133a64ec8305141513c65408a9513be289c50884f113f1338e9b18ce3147629dc5478ff31529338e3e4897f170a1f9c5488a79122228f266bc6ff20c532a688c85528e072a2454087031529328e7e88d4e993314ac7ca4c918ace442a5cac52b1729322e49e8baa972b187c3b9848f1f1e16bc33b892c966f1d346ce4a9f8ce2375213cc20904f209aa27ac0710aad122e2b3852b21f64abc2b38333153e02bc3f043f19f361bdc7cd91010df50c8e2958559206202041f8912282db440405741079fb60c8a061d2352065015e3df80570c3e3fd460b8e59101201dc1c2874b0ee6313417d833722c1015e08380570f72122c0618c91191645d43df803b07521174674880b19521d2c8d282b523b205b215ac6bf166d05b652f8a5b02da280451b8ce3268505b69bf87e91b3a265427d8cab2765041e64587bf0a56041c30f8ff50569041e0b680570916030c6488c8b22ea1efc686803b075233a440580190e9609741f68b95001a19d427a85631a9e33c408344f58da213d25cac0570f7e45d46458c9102da343401d83a9101a0fb4405825d0e96030c674848b0a5619cc64c8ca309eb2ccc66b448b86d23b320b6cdd900ad030e2ea855f0c2e030c812907680af322c3df852b0f7a015c00382b102da00ec30f82b59012138c8e7416d8f7e322c02b82b50a561ef41588d5d02da0a9c1568007192245d41d480c3101633a43a5825d2166041c3ed856319ae1a8435192ef1c32152c68f42b588ba00ec30f91b280af1efc29587bd19160ad402b848b09ea187c7f588090bba3f3a27ac52b0f7e322c15a87bd00ae122c1598d5d00a23d546a58009192245d401d8cb10752185c4058ce90e96097408387db0ac6335c74d854b2571041e29581070d2e1cfc05741078ab2155c0838d008917117401d861f17290ad664587bf0a560ad430f800d09163fd48e742b58f7e322c8ba8d0d09ea0ad2686cc8b0f7e305c1d383211016379492842b5991645d415a833720ee00ec674c3370f7e0ea413f880d07a2041470942b58f7e14ac3de8c91191645d401d83a9001a030c406880b0e96097464c843719462ccc15a836919ae105c74d4cd794be39ec52b936313a627b466b8cc31e664b9266bccb513da25145dd8cc2994714ac3688e7f0d2e16542ac855302121f649504c99a2ea103c2b193e72531324664587bf26be4af2646c7bf074e0c847284c8b8c420eac72c4c6fa4fe258a5fbc6fd0d3e4d8a080c5af0b4e04046e34bf3806a00341598bdba4ee0d82585c20f0e4a1bd23fec0e915be484c648471d880628ba07ec9f30522282a02cc0590066185c07e87bf1fe917e636390be88ff1d2c8a44415864a2a9a041c0290bae3f5a02cc0330f8e020c20a805913da0cb46fc871c882b00cc041847f1ee21b1466b86150829166e2b4898304ca328a23fc369265600cc041856913061afc1328019082a185487c850f24c110562b4921d24c1) (ReplayFast.packedGroup 6 0xc8c00780b9083a0fd497840b980ae2974159800f080e1ff42ee9235035601dc88686750a5619cc3dc87b101720b948bb84ef074e0be488e906681730acc00784070ffa48d40d580770bbe16c405c819f070d101e007843b00ae14dc2bd8adf0b62177c9b1840715122a3c5408a952652265c4aa874d1b362cdc261836c880f101c56fc2b315471ff4007495da56204c440848f3866a373a3fec52b2872184a373c19b21a506ae1b181aa89371ec44064323856649aa0d5c2b30356003c20e940506450e1e78086a683570acc007843b00ae14ac29b857b03562a245478a771502198437f926b152a1d3488289670f0a13cc1b685b10b4e16a456f846f01c22c144a9893d22a214621b6c66119ea31244cb895509362c12191c52b0b522b7c070851885630ed40738fc4835750140d5420b8dbe2c0c9b941ab8a560acc2d480e10b4e2b7c007851907ea47ec92f8d3524da082c158803924d634bc9b187b103564e340d68d1e83570ac40d593268567015c52e8c1d001e0e1c20e852b206630ac159903108de29643e4897f12a2297c1b68a5a85670d8c1c3800f083a40cc02e852b1e62159430f88f3245e0acc1918051009a1b9c4fa8a23137e0a4c18688388dcf0ea437387c320160be44ae81ad0f9a26145718ac713ee32bc51244738e02297a191c52b083a40cc79885651e8616b428c847306460094977849517be1a9400586c303490ace1c3852b001e10748198f310aca48bc479805d0c42187c1d987fd0566013491186e78dce27d45518a0c8dcf1b9c4fb8a0f1547487c70f46e798122e1445286e71b4a487c89e8a128ffb1074819852b0ffa3cc2479cc2b070f015c1c38a5c89373c9c479849a919716c4604936317762e143f39350870f0e1c203c5df0b622bc21c3c6210c3e00ec0078407070e37dc7a94387870e188446580570a56003c20391e7070e18848198c51206205548e183a9094a1664194827f07a112961f48e00893f129424f863692bb0bec71883a905e5236e54586611505101e1c388db080e0fd476692f0880f003c01e8009000e187c21d852b206640c40288495092e3b3473d867b233614dc58a87c925e225fc5c288ff07ae101c46c937320d22a0c94d89fa91b70e1c31088711197428c95c4871801e2096295855320661ff62b290b28b331b3c86b4473804e106428c438786c60e1c23987c324c2003c013802908324dd4819915d00ba1f244bf8b85114a16643734473a4c211cc00746e793ea27dc6d289fa8b33487c160829126e6284a239c4190052009c29584728a3314ac2a990ab20650e1e1c3859888e725749ba43878e7e0de41c343998e9a2b1c3c3822923f10e1e0078c330a56106425886e70b590dae35087a104af095c84f420787521dd440741019fd24c7204ec70d1fa5003e02b8a5d001e027429581010baa2dd4559912d0b4e12241038769108620243d8828107321c7c99f4281961635fa103c207013a003c08085d5225a2dd4295828100ee0dac34680e50e560664006436b813a14ac08085d5156633b4080852b001e17542d38b75040e027455984890a3244b4338933f192e3fa2140c00f020202742ea852b15662dd444f8dba840f14ac04e81010baa2acc00785a709121464103803525d1081e00781010a561754239838701390406007809d00ae04043b482cd040e0a041b586710e3e2b4c6668ea91b222a8c99f9400850314ac01b87fd1085081e04e81010ed2015c16684730502003c295836b006e209440887b11086178491a85dd1b62145c10386f4908744b42d385a90912036c6d88be4904b0274080876900ae0b34239828107560daa140c6710e3e2b4c74c86a10dea1e8484f828112290dae04e81010a560dac080847300ae0b3404e800f0ed20e643fec5e10bba36c428b879c873314ac1c3d12d27a631f21b5d0430f624d7a0b9c1a31db104061cc8057013a003c1b5807702e604043fe803b1086043c51788250ce20e1c1fa922b0d450e1e5028a5b0f922614477897d157625ac4bf8b851436295427d8fa7088210bc69c8755070e1e148e886fd1e69210e007809d0a561f0c17282a31ea2379c6bc800d0dd620ce07285ae904b296c3e4898512d625fc5c28a5509f63e9c52b870d0f0a134c42147fd80ae0274007839906d601dc52f852b0bbe308489693d326b50dae1cc809d001e0dac6bf463d8ee6123c4998b948c2714ac7cb439988e61ff4007807702e6027429587f30202209401d810f0f9225fc5c288c514be184c51c8a3313d2285c7d387e90fd6232c37e870d0b6228d42d486710d4203340be935322c62de412683988c27043c3a580770af6286c52a8a5b0f9225fc5c28d59130e24d44c2896b114a13ec7d287851f4e1c34389884d159221c452b867112d613ec3c286fd180a1a84217817d13da184c594863d061a050a412c47302021ff40078173013a00ec1d588110f62297c3e4897f170a14ac28ec7e90fd61bf42d886f3225a16a42448be48203003c04e852b1566123c08085dd0a391ff6007926a88e7003c5f6809c868f34e47d34173801e49ac3e4897f170a297c007809d0eea0ea440887b11fba02743ba80350072003c295912d0b4e16a42448b88801f015c52e80570c2e188430f8d370c42187c01d8a2f0c02185c02b8241013a227c7668a5f0eea05cc3e4897f170a))) (q (ReplayFast.packedGroup 6 0x42a04ec00900a2003c26a84950a2212c49e84081801e027420c8b1701010276310861f00760204971808118a2188400781eb02aa0144819828307520b3c1e840818c42187c01d800f0102103c20e805700a23a9c3b8800d013a16c491a859704fa081405c80e50752403c1668e7b0f3e1bf407589f9144e2a045088e9313bd03ae7198aa919e103961d98efc81730edc0e1826a813b01443b880811da2003c20c841d1d4e015c14182cd0f4a1e7c22a874706ca476a040d22f00a21dc402b887100eb48d413e82cd00b73c043cf405180a2185c0078b750aba016c0278c3480b702e4028861716ea003c7d4926b0a561754559912d00b600ec02886170baa003c2ae8b75024e195202dc0350eea03ac006867900e9014600780511bee064404080b90a5607c402d82e5013a1dcc37588330075016e0f8805700a206441fa800f083a06ac05c80811dbe14ac02d877301ca00ea02dc1f10356003c028841d0322020405c8209042637342d885e1246a154402d421380ae01441fa800f083a06440408edf0a56039607286f10b510826007841909fa45740158d29001e106420e80b90d9a25ec01d859d0126131485241f180ae01441fa800f083a06ac0c880b901023b7c20c877506461ec40f886fd2152295a0f8c8a1263a50020d5d26b0323187c04086210076003c028841d07ea015c0d58edf03220abc04e81010cba295c85491210426151c0c4870d13ed064602883f5001e107405c861f0102188401d889f0356015c0c88edf0c021dd400383a914ae42a40f886fd246a165471541f187ea1f244bf8bbb0a5615ec854865f197207c490f89f70e1a27ea0f8c3f5083a42a432f9121045a05f43e4898515c625fc1048987126a2294120843b0a6e27b40c4821304fe07c40d68d6514be1abc35984a91b52247c38684d109fe27020f8c419081e09e40f8931f08b5084e4f0870d13b908265128a2906da28820c8c057001e014420e81ab0172187c040862100761dd444f841907ea13f48ae802b0b2e16544b982091c5619743dc86fd0472429476f8089012a2c541d4826b035a064462c93fa83231f2c4bf897d17762aec34382df1415020605c8519010214ac31e84a48103015c0078051083a146420c840f07ea02e429585710426436c00684f109de009476f840701020642203c52b0172003c028840f04260034278857121b6146402b8406832310642778077083a0fd429587c912fe26145dd8b85114a2b8c28e874b0bbe06b452f8f290b3216c40c8845b88b615522ccce1d23a650546ee4191832216622efd07514ad166614281f089df2004a00440780ee107420c83f50a56159427e8ca30056005c2038e3312fe2eec5c2851d0e96166402e91710b6213bc32f868b0fd6151a2ccce3312fe229458a941d1c6626145718e31162a197c42d93ba8a3b19e477186fd20b6147454142138ae2003c028841d081e02e400686790076084c3ba8075159d15c6935851980ae02e402883f5001e107420781ab0c42187c295922f0eea0034a0b84f10dfa14643e4897f1776416c54193fb1b6d14665408a951dba416a1b6c70d2151027e5e88a82813b1f0c7aa405b81720db402b852b0076027c91f86cd00b61ec40668811070a359454789f9144e2a0404e8a9489e31f0c7a844ef8fd62a0a028c05700a216c45a944c58f6a0eac40844a5806e123c8e7440789e22a3a1b6c63d21e10c8e1d4881080a3014405c852b0b4e122458b832281d700d444f80ea86472a8c028c0510b2a48d405c922f1e0238aa028c3230172003c295805123ce31447a990332062124424491c3094a00ac0b986210c3e02e400780570b3200ec00682090cf20a9c7b141018382436203ac027004a25ec3a4849125fd014691783230a5640cc81880b90912003c02887b106da209403a810100550e1e3618aa086db01443d880b90eea0c8c295903320621224248800f0356188430f836d00ea00ac11f931c80a302e42959033001e154c2b283870ce21ef402890b2870f02e43ba83230a5640cc81884a52386124402e800f0aa6159402b81ab0c42187c2cc836d00a201342038387151e27e45138a81152a28444e182ff0e1a262a203c3b725390e1e58a83870787487c8fe89ac870f20e44f6436d8a56154c2b290331e861464006802515ea505a191c571017106ae71f80b9801e14ac05c85d50c2e15742d381ab1a6a0ace2848650835702e4988800e8173003c02b852b056602e41918a89151e06ac1fa841d08322a0473d8fe30dfe2a543a68c491bea16c449c8ccb0b4d06ae02b81ab06462a2453b8a8f01720acc007843b0a6e15ec3a684070f860e1c1e18a810b62177c37f8a9506da13cc0b2440780ae0c8c5478a890e9a06ac1598077001e02e421d852b0a6e15ec508926b152a101c9b18a81220a25144b38b09158e4e643c28787098a06b44ef826d06da0ca42d881ef05a240ca191c00f0646107415980b908323f8c1fa88cb1cf64d8c29585a708de1f244bf8bbb12a24ffa191c0b903560acc191840798a214ac03b83870f6202cc88692350b4d0e1e03b83c3246a068c1c343c38a5616a44ae8c7c86470c8c9b184070b620f0a203c32326c60acc29585a708de1f244bf8b8512a24dcc5458d9b152102e6007805701720fd420e840715122a3c54086610dfe0c8c7e59328880f) (q (ReplayFast.packedGroup 6 0xdd41b187b506f21ec49148017051609fc1e6803b1aa245ac0608dbf0a0602542b5846702221f1425d800f242e4a7c1eecbad14bd0e6604981471b150db6186829723110cf60be84570cba1a2a191c4dd09d21962166c19b055f14b4297800c84831afc2b19224847301fc1998567020a032a10fc7f10bda3f8a103c53700b108163388fe90d4a068c0cd9217095e00aa08ad1032509044e3618400816f045408982dc8107297419e805794c2003e007805900ae185c05b82050106015c30b80b7001e087c1208207170627e43d99041162d087e02b8617276202da103d087016d020e05b80570c2e020c102c0390ee6087c1024083816e020c02b8617040e296c3b4832284631c944cf879e810702dc02b8617055e020c11882390f66410410382cd06da0e6401d868d04422c5c3e48b15021e1d2c36b857b12fe26145c288c515c628140d589ed01ca360c42d913710ca224478c8d6e876f068c3504399801e29021b6c0570c2e081c191c92900750b360418a1a8473015c22e925a84633b2c52f408380ae185c93083a118ea020a10fc48f0ee6015c30b893321a2135c2d79387125904c63ba8dfa816f297452c821f00ae185c05b8077047208c409840b794b202dc02b82af0076281433383ab2326052c494874b059a0c8c4e98b3d19690c8e01d805702960eac0078a410516248c10989ed285226da17bc97f18ad0b3650281ab060a248c4e942af80ae185c60b421f80ae185c15780b7043e00ea11cc50d26be1dbc3ce87a50f6608e49ab86570b4e16a407d921485631c24385883a855f0e84406880f0f66138c74785a684fb1f0c1d8880c84f31c4c817425b8e9a2d22098c13114bd087e02b8617076a039c8af821f0f66175c2d441318262090405b80570c2e096c70b90010075096e02b85d915c2096c863877a84b7015c30b8241101a176457084e306a24cca098c0570c2e090440685d902624d8457983ee816f297402b8617016e1cbc52d40b794b2015c30b80b7075220343d98c090e02015c30b8b8512a233d46798d9a816f096c52f80570c2e02dc70b425b80ae185c1d9880d14be09063d980570c2e1c3a109c147183d015e007805900ad08260738cb080b7293c5258d13148d015e007805b00ae2e5a102c809091e1ec43d986cd0df612940038218839f1f240e1c97f170a4c62074c0d702b60d2202bc00f00ae432a072cfa512561faa032ca571a26296a02bcecb00ad016e02b8065001e0da48438773091e24cc86893950b5e473407080e90056003433b92d680af29740328c17001e039402b8065038601dc5208a5514be281452c8a1b26de0a6481589ed00b6073c4e9830509921f341c28985101e2b8c3a5914c80b7295c02d87c883e33aec0f5c1690395073e145832916ae17fc0e541c381ca015c032800f07424dbc406880f0f661dbc01d80e7043e32c424285ae8357281418089ec8323204c40d883710d207ec075c0d7069103960728c2914b50396007806506d22e5c6158e7b182e015c3c091930f9225fc4c28bbb114a25ac571803b098229045028a5914ae4bb450d80e522b60c04770905d157d0396584878114ae4bb437f915b1f760ff41cc843111ce21fa02bc00f00b22974032872f00ca015c3ba8dfb001e03ac0728077148229549448a5f140a296c81589ed1a26295c6c88b1681d7019405b8ecb01d5044661f91c3013a163c23140eb81ca019450d8c1714b2003c52087c9130a2b8c4bf89511776199c929857b140a0a646c1905d11fe148c40d88f71856296c9298a571c6a335c26183dc81cb01943978369113e003c9b740b9961e067c01540b78ee20b3405b902304b61e7c2f282f6813b470c95340658c42187c01d800f00b201943ba8c6900ca227c0078b971d961dd4120860114aa286c9448a5f140a02e404e8a5a81730a643e48d1312fe261c5d88a57170a231449a8d5b0ce21f9c7d286370c721bf471186f5071204440fc834a813b0a0c166879f0dfa4022032c00f00b2297402bc3a900ae30a43b88283059a297c6d0879f0dfa020417d8db680af003c5208a5914aa09042bd8a5b24a61f244bf898517762e144a8896b15c6015c5638c2b14ae4bb437f915b19ae0ff43c39129039e0894279806507b902061e89261162e08fc082838280eb1f0c660405b970e393202bd28919ea297a028cde11495003e007805100ae185c767405780a2016c3b48057059a01d42f092351b62020203ac52b00b62acc04e807500a21da4421803a813b01d4397805080eb015c02882cd00b601d4917408185121e7a03ac051001e515c3b4852b050601d43d285e1021240cc22a855480eb36c4015827d0f3d016e00780751bee01d4971805b00a2003c03a81eb00ae0b3429585a7162e1444258934d0f4e119c145801880eb016c02b800f00a20b34753852b00ea107420c80812792169a040d26d1a6a142c60c879d05121d1a03ac05b00ae0144753807501024f24028852b15ee16a2040c07500b6003c02883a1101e20343b787b50ffa48d4158803a80eb0144397805b80a2187c310803b0ee2015c1668075246a09f402d407580a2187c31080810076003c03a84192572037c015827d013a3b443b891db08aa11643d2407580a2187c310803b0ee2015c03a80510c3e1884040803b0ee2002402b852b013a0a0c1668da1092a) (ReplayFast.packedGroup 6 0x15ac2b78095066a005c0898d8b05da098404981f107822dea03cc095066a01e40a68d8a87cf025419a801707ce1b0c20082a3074a447491443e7812a005c19a8147018202c4088c5650ad615bc176811104c30a2c0de41f1866a005c0f881f4813b02c42b2856b0ade0cd400b809d00de00ec0898b1704fe0984176c6c9003e130a130c1f5234a06f428887a10976119a0dec4c30177003c995409d816215bc04e80bb003e00ec04a8017066a030413f811185a23aea05dc0b10aca15ac2b783ef002e0cd40de80b10aca15ac2b780950176130c990840081770cd400b8287022200aa04ec017066a06f405885650ad615bc05d8113162e027426186c9022102762b581c10aca15bc00b801f0222027400690d1081a169c25a84668223005c2888467081a0032058c095066a005c0638c15016201f41bc83e702220bb4019801f04c10bb61768261a1f211a46a784b3050e00aa088c095002e0cd4063806f04c223cc0a383e7037a0de403e80b1182a00341f583e908660444176c6cb05d9044604a88f3002e0cd4063806f182a02c403e837904c20f9c0a381bd001a0fac1f484330076402c87c814508020674015851102220e62219c033003e169c8e290f887cf09841bc8017066a0254063806f00fa01740588c1508a2003c019801f08720f9c142802b0a06120423683f50972106c2d39381181639a21f3c095002e305419a80c700fa00cc00f806f016207d475d8169001a06840ce90d108660f9c959802a88a335441bc8095002e0cd4063806f00fa305417684390732113620090bd0546338a21cc335002e0a2c28581f51d7611ac0b4843300190bb636186c9073109861bc809511e604f400b8335018e01f402e8c150c02098471384e509b61b0c36486cb003e11941fa82ed08721f245478a4d152a2a0491e91c6887325fc4c38b61126a116c31c8bad149d098604a88f3028e005c60a81c0837b064c0de803a83831894007862881630cd403c814d1b7d027e5478ac7151102561bc81c1012a143c58b40958162025404f837903821b24361932b23ee1f0c1d3861b180d07060e0805d04c20254365801f07df1b2436184c28383098404a86cb003e1b2436180b1066a07046df426181620cd4130409f81620cd404f826180fa48cc2ab93ed23cd027e04a86cb003e1b2436180b1066a005c04f90fd0383054c1bc8398803f003c00f409f812a1b2c36186c901620cd400b8037006a051c09b8dbf00ba0704215844d08a20fb421c83e90016027c8fb83ef04c20dbc2fa43ef80ee0de42fa409f962e00a409b80350ca6417c25f86fd06f20bb439f836304321bec3a584a51212243459389951926027a0e0cb1700ba1b2c36486c303820b8c20684650a1e12d4255905f06f2130a0e0cb17026e1b2c36186c900160de40e083ef08ca470c25a905f09870bb452e87c912fe2d84252ca4108b74ad422d853e87df0de40058c3f185a417c1cc42ed94ee29d453c8a71175a344a0e0c50f08ca30b4329409581620cd400b8095006e025c0a3840122d6070400591ac838302c419a8095028e36fc04b801705a20512088cc4d265502560588335002e04446df83ef0226070401d8e270866139c1768007012a0de40e581f505160f1c22cc80f2655070605883ef066a005c13f8ebb03ea064c0e08458822302c419a801700de044417184a508d210cc01d80a104fe3d3a252c2e3081a2c5a1ccca5f00cb2eb40328a5c816302c42b2856b0ade0de400792df12fe2e1452f82c9975a1faa153c335002e3aec0f9827f262a072c15382d28163005c19a80b1022615942b5856f05920de41cc4113a122044a1ccce691aa64e043e4897f170a3fbc52f42c981620cd400b828b0d92469c75d816903422c5c1bb82c90a222604006867b073236c46d987a08593064c0d080b1094a00341bc840d2656005c36485110592119a252c1a101620cd400b809506f24cac36485110592064c0d0846709760de4995828b0f4240dc0fa445b975a16cc53643ef802e11ac23484b3162d0b260498335002e0b240fa8ebb02d20fbc22c8b13012a070401d843305d911660e58039006a11621f7c2a90546072c01a80a085930cd400b83ef05460a9c164814487df0a2c1bc8ce326550bb600681118142064c0df81f281270cd400b87b10f661ed4914837905a62c5c0c982ed03ea09b4145827f077e0f346a8916b018236fc049803b02221f1404a800d08664aca088c017066a0bb40fa83cd018209fc3da87b124520de458b82d3032609b414583bf1aa245ac6df809300761ecc9ec80a1001204447009072812715ac3d987b1012e024c09b87c5001a003c40792b307c60fa42fa874b0856113c25f86fd07de2a0c5a58a9487df35a452d42ed866a1ed43d8922908b6005c19a80c105da1ed4169819307de00d40e5445b866a1ed416981e1032605f41bb837506c62c5c1bc87b12452005c0a981470782354422d8ddf094a00e40e082670f8a003c312880e894b31943d881cb00761f0c28184a508ce139c5678da12702354c73490690b8e3112252c3f5187e12ec90b87a72715116e00b80b505da072c01c82671b42353c22cc439080f002405043ef866a0dd41b18c6506ee0de43d8801723da45ac0608dbf05da15ac3e281cb001e00e41338625159e1cbc52e8a5f175a3112088c3350732)))) (q (q (ReplayFast.packedGroup 6 0x2d9c5c6839907761b1c1b4928d0f7e0a445d186c5025a0e141d5803b0ede2bb480084db09c21ce45b4854905fa29045ca89d496d31c84908412d96ce2e341cc83bb0d8e1efc3628455101a202c5b484e903821e4c09683d106721d225d1c45514ad2d9e7538058935f27944e58a03135e2d9c5004b999d5a20ea5cac9db13ae273c33085b31a392e263a489ec8777309c1dd4b83806e00d43bf4b7b91664cb25b4d2a315fb1b8c4064adb9e1a27ca2f8c03b03821dc457e45ed94560a4c4fe4099813200322efc38b14350eee2ef87f116de125c1dd85ed0bc617c425a83790f3a1d2c1cc87bf1c5e16c422a8369051629843e08b6913e627645108a0b05fa06cc1c58adb1c592da63e08b150cbe21e441788ff16d2228c4d087ff1d1223241fe89ed13a6286c50282fd1dc23a5c797464d99a215ca2efc7f116de1f741e483ba88ab1ae422a85df0f620f243ee45df8e621ae42ef44558e621ae43d38b7b0e621ae43d387b10fb61fc432683bb021a30ec0158455047635025bdcc391fc11e563df91668c9327a47dd89ea87f700d41fd46458d764c2a26bc2a3074e1f0c17884d70dc6203c3b791a5038a052c0b483d1162e460c3ca85e70cad135e3e183a717b20a8c3978b4b1e8a192c32481050c8a4f4426b8741034e2faa5bacf9116792dce14183a907a12d5e57b880a96a7001c0e24b4b85064aea59ec7c3182e407492b425d8f860e9c60b901d1016186c12e803a966f054c2b5865a8b5f16bc4da4b2586060d6a578c4e31e391cb63968af0963704e40e0473d8d82326a2fbc5f70fe117be33a81a486ff0dfc1c08b910bde1fc2102c36f0e4e430c592810d040901ce039800c876f1cf41db46e38c361b8a582ce5910162c0e9588af789d2070257ac6710e3e3a32578c6710e4e1fc4086802b0476113c7c0472d8e5a1fc42a0caf30972150254fc99d0fed024e35f8092947f158c54f43ef9e3a138c37a414794f60fbc51f84fb028d095e3ce879f0a1a3c7412b86f695cb48247a442c798ae25fc4528b61081601a41868685058d1e163a994550f0925be14c896e95c31edc37a84e30df12b7e18e8ba0958f12e42ab43ad875a413255fc07b021a1552063c567066601f40634ab380b238ba554c44b125d2a8e51c8a3d087a28d24b2c7c112c92a865dd8b612505267e4878a569303181466c497b8bc201624b6c55f1196155479591dc92670a4465b43478c160d1a252c90d094a2952495cbd5222524a629090510a7a44d4033806120ad23de3b3838d0ff123ce2db8fd51b11239e3348ea08a5f14bc296800d0f6e0e1e20e838691973b1494048a18d421a7c0d18b98913f01fc11ec5eb0aa9069e11e81a690e33b4c549485b938e0c1c50a484394be298450d8a5b19a6294a41cc4bb0ab120ce2bc855a895712ac37940db81b616b20f5c6c70ace43cc00d81eb03e9209652685bd14d515de32b86550a2a15da400c00f14a51d264db89d3145e29045b38a568e8f0f4407f8c888e37286c14c8a048e1f157479846f180124a62375c52123a91b3691a91e68d1b348c5728570821748d408546878fee09543fd463d866a2e8a314c6c1189918963618bde8c4313ec2db81648c3f1efc30bd01d08ba17f601d861b2365179633887270bbf1fc434f84b91fc116e625d85528b5f100c4d9459d8aa6155425d8a9a8b33389c6a745978e1a36222caca350dfe28da24fc49f0a79163e0d992e68ae30c1475545518366151e5f18765099e1ad22a0c7270ce23d6228eceeb1ed9146614586c91ad5142e3638b728a07158c5da44fd8ad213f227fc241123513f63628fd889eb143c6f144f184ca3d0c277c32d0fc507ae0f581f689af04dc04d80551635135608685fc898b12cc25c865689870a8c914448180ce14fa235c01908d911963e0826502a648644a380372481116e273846a88b311dc3ae86de88a315a44c1444f9e02043433b86a509720f94174802a889b14b420b85591e021a92225cb8520a510e62a987f109762dba219c697124d103609b80c88803157c61a43ef9c2a2a621f5ca5501ee297a026c963009a31ba1f4ca57140a28bc73d92f687cf29840078399a56a2902176ce2d14350ace8288541147a100c54142a78b7a3722130c1b3085e1d4c35a41f38c2a0aca0f8ca090c0a281a0f0c4fb0dfe1e120dec5670a5e13d20a3ca1503660bf414887e702ca26544598f87209e28520a0c42d085e2ab2052c2911272250455d882d115a45940ee80a50585044e2dc814082230c0414890c48163359c14a871b0cde23fa04ec96d0a81025609b81c0812700ac5c88cc480cb0de403240798f721eec1f9406f874a0bba032c0b10ade15942b58335002e01bc02e8113012601941458079234d019652f8017066a01bc02e81130176005c19a806f00ba044c058856f0ad6159403240938d92007c1cc407980de017415381e10126025419a8d8b028e2c5c00b8113016215ac1e08b7b03e200e413381c11b421162037c0b10aca15ac2b78335002e01e4215806f022606f414591a7035a044452e406f816201e4227844b08a610ac19a801700de0274168856f0aca15ac19a801703e63aec0d6828b0986003c9c081118f9226145718bcf14ad02760d085ff0d4626040064079866a005c03c806f013a1b0c226409d8162044403cc07907ce027401c80b10aca) (q (ReplayFast.packedGroup 6 0x40c00e8385029a2cc47f487290e4e1bf452d833924c202041368109165a4c047fc93a2820703dc0a68b3100661c9c38f86fd0ce21afca0d862704ca4c0408193a28c4f2cc435f941b01ee053401987270e3e1bf433886270ad21932313cb310e3e189ca0d939d2345193698081030a65189e35f87da81ef03dc0f8c6bf0482158c20e8a3f122e00647f240f7829a1c9c0198b311fd203bc394871f0dfa13dc07b930127de1fa44cb898f12d62d349a281f102461fd4313838b10e23ddc7748a1e81ef1c7c3948fe909ee0534598803301de1c9c37e80f689ef17ac2af826182a23a4207bc0f715222a645369271147a098453c40f7867e03dc0a342618c0a2a7c64240f784c2275c4ee80f7139d098652d85fd14c62824519875107220e4c27b85c10c9a2b245558ee5195a0982326c2711ff113de1c887e702ca33644cb84f71ce625ac7bb8ac88bfb03dc5188751130103de07b84fb0fce05944cc87f5220d051e54989fd028e278a1adc29105fa0d6a0a6c7bf029a1f6c0a687270066187c3df871f0dfa1afc9058a5b077a202c3a58ae514bd05365cb8b250bfa187c3958fe90e521c7c33892610ae61efc22e814d0672477c14683d102120eac326803b0142001c7034b97964a17f430f87bf0fe62cc401987270e3e1bf433886bf0ade00641f38c4d077a202c3b99279172e0fd48ce8e9a972f0f74520853d1226243445689950fd227ec50985a513892c9659286bf0b692c9659d85fd0c3e1efc39587290e4e1c7c2b9832708ba0e9c14680808bfb187c3df80330e4e1c7c37e82b50bfa202c3a58a5f14b62b9652a8a531563188451745fd8f7e187c01987270e3e11741d5803b0ee620243008a5b14be1efc15a8a5507d63dcc51743b98fa20ee42fe498b8bd625b24bdc7bf1cb2202c3ba86e2928f27844e8911313a9189e4eb860513a914ce54c8a2913c22714a048a13053249c459244658ea23722081c3dd1c5e0e6406f9345225e1ce206fd37107ba2fe2019c72b1fd2506c29980df08ca00cc4bd852b18a201fc081869d0aaa1ed43eb82d2820719c429581031a96189a1a3ca9924e22f2a154ca2b14a2271c4f189fd061201a44c540df8e4e1bf4a0780de81f71f24667897f12fa18245c28b4d1f7e0d1a06fc71f14b6037c299941b172d037e00787270e3e506c3958fe90dfa48d408180df152a2a5c51393690ea21fa44c78b4d0fee2ac43fc860114220e1461e831d01f61d1a06fc00f14c2297c50d87511b0e14ac3fb8ab10c0230f406f8a05055200323cbd35715c9189e313800c8a670214232ca5d0e4e5042206c7f71ce61fe2081c52b0922105c08540858e564d5c04280070a6625b402c40859fd2021402c807f08010216042852b00b102167f48059232e10047f481030e564d5c9bb87290e3e02147b0855f25250aa63e08aee84b31f0c1788259167908e63d887b905ea05d484b41bd8672054c4a3840d08c9031e03e83330ace007411c8cdd018e04a40de80a10f2e0aa420f8bff05a506f606383330ace337409481bd01412e5603e8dca930316dc4c04b898522197c17e8ea483b706cc44388b1128a26840ed8121288a151c13a4b6783660bf47e04acb81a22b2a1b8c37115a238e246fcbe1057d088e46c88df112234e440980230446181c2948f4c953714ac91a85530aaa4ae420c8a9a867702ec36380590abe1f8c02c833b06622d9a5b4cf0514f506a6363833721260a2c2b181eb007206a2245c3310a56122c2b3807d21f61ed498982d296cf2ad420040bb96ca02ea55ac9270baa2ad25b2c05906d23572029c2ab076209f440584e925621dec911826306c20dcc02980ec96a7272480c89f4961b1ae469545f78d8217da56ec29116c926ce6b8809090f30e2c787479b8cbe2b723ccc9b913662b744de44db89b629ca3c6c77319d919264fb864913e5136e26d8a488e3b138437945f78cea2c3226dc9bf14ce3a144fa43d9816a157c62087de87770a4c43c40b5816a2e34520412d8a6e2e2205ac379077602d41ec86c51746309c1b487f1162a16c4502812d133627a222ac369162910d617982f116a6379205acc270fe23edc5b3853706f60c8459d84db07761b1431185730f1a17dc05a809706f22d2c01d8435184e2da221ac32116960eec3e083d90d8a1b1c22a836907a22dbc3cd879915e61fc493784eb0b6239ec21a800b038a33ec52b871d119117de3c683210f8214dc5b383bb0d8e2e543f885f716d212d48538e50972b2cec1dd86c50a6e15cc5dc814d07760c843e085370d8a1b1c00e8d3121352da629b8b670fe217dc1df8d3e8f1b2cec1dd86c50a6e15cc5b384db1c5e0c843e083d90d8e007422a874b0f1a1e4c1bc83690fe216c45b485df0ed639ec5308b951ca20e141e087ff2136268c02e8d32972b02d41e8838512b2478a5b4c26904ce2d2c05a82ee8bbf00ec04b83a51ca1136e1dd86c7251a136c60b8c6916ea32343b7809489b70de41ec8a05025a27b21eccb67171a0e62096cb8d077604b41b485df07b21b1c26d45df8bbe298239cce8914a1136e1488e5f13a50f661b48ba3077622c44528b6105221b1c22a8b111f72395c5208a550b62286c4e98e9700d6392429e8e5d05fa0f64797412d85222d9c22a87bf171a0da41cc812d11622c447dc87210ed22fd44059159038213841bd9210825b) (ReplayFast.packedGroup 6 0x477c3ef9099101a444428491ae8f37003c1cc8ae514bd1cf64e98a5f28463a4a396c7bf108a0eee82a915923e1040e4bd8a1b0fe6157c1f385690ada003c5178a53148226dc3968a05020627b417f8e9500d2297c63e837f8cbe100c10fcb6b0775040e4bd872d0e3615b44db855f1482003c5298569145e040c1c287f307ce1efc39e8a5f06fe087c52b86fd0f351cf638d8a05143616f44cd8a570e7a274c0088303036615244b788b1116a19ac5b0888b121e077411481de8e5b0e9c0814205840a1cb24bdc3a1020524a67fe89ad06062792487c5bd125119064dc80691485040e4bd87f30abe0f9c2b4856d0f7e003c5178a53148226dc32085bd133e040c52d86b90fba0bec4878a1b1d2a46044f6490fa5d631c2081c55f12f629043208a590ada26dc3df874d020627b44878afc82072964380800f020519064bd8a590cce15b44db855f148215a451787f307ce297c05a8e5924a61b8c320890f0fe227b437e8069191e31f67d78a5698e31b8c72c490f92f629642af8a41001e294c2b48a2f0fe60f9c4878a5b016a4bac7e68a5f0b7a199c4cf86b918e21c6c63ace632299267ea11899e921f25ec52c855f148215a451787f307ce199c4878a5f06de0dfc4228a5704ce3eec636893918df1c6c417490f86c61efc2b48a2f0abe29043f983e712f62964380800f14a616f44878a570e7a274c01a803918b631b47278267101d316e38d90191409311650287c11ae2295c4e98c39140a3a0c3e08d7118b2311452c4c5986420fec6468c1718d213a404a4c45940a3a0c3e08d7114c20c8487689ed0122445c50d893907362c9c77691ba9883157c3f14c3f91b23c9a61cce6f140930b6273877e985702bc4934c299cde2cc436380c698430a440c481db11fe147c5c44c1d8516307260fcec52181307628a91f498334f443b885150da61e7a60acd470dc62022608cf0908f9302e290840321010cee02c833b0351301e3cf8dc30efd301658b83bf24c5300e2b590b891933f0c4644bff8546406a5fcd42314bd04be371880e801300240978006801308740978008918f1ecc4634bf38f6239d25f6d1f727a21b8a2a1cbe30eca4122009c4030f52448462d81890316060c75a8831106e12a42518543089201a40094b878f922e1c89b4be586020a440904be182a618f25eac3210fc52f2e2978dd49747157c3ed41358d4222840d1819b0a65026e09a809a972f2b643d58cb496831ae43ed451b883a49e428d8bdf0d4e00a42f742b584820ad2598c56716812cb626190910bfe2c96339918e95cb1efc1ec4a9f8abe424c7b88e67152700740de44398bd2157c3d9843894df15bc72d4a6d8ace1f82355c7ab0d560b7a4b6c18312da359a491c153063e0f423b1c3a717b2248c0949058859b0b343b14a3f9cf62a92518d43327bd27f630581170c7127be305912493170a5c03182c292db1ea43d68c1092bb3fa4450411d823a048c9d449478296195a06cc09901b24e12438c5610aaa037403847859b3615f43f3472b855e1ef2366ca7909f62a42105c6d70415014e0078052814b0c0c052464d8cbe1e12313c0b51609079e3b681e68bfb003c65d45f7855e25b2085c52b021517ae3e381d28b1f04cc4ae4533855e262a296c0bb003d13de00585f688b3199c22c446581c62fca1d6c52b0d9903b615583ac81bb14b4795400d81ba003206cc0d90019038e071800c80e301c4006404f809e003201ec03d0019002600480ec800f001c076409b800e026a050c00701410d6e4da89b920a62712154cfe915c104c601c8035038204c2153c7d11679098603d85eb180507c601987270e3e1bf4598808701be07c452f86c104ca290452989b7125601a44f641f187ba0cdc3148626829b43845f740df810e037c7f487290e3e13dc52a87270066021c19b862914be1bf45298d89131e2d34530808701be00cc38f86fd26e217f452d4147866e374a06fc6c10a5e28fa043c729029a021c06f8b311d0603de930934081bf1c9c0a68b310e521c7c06f92612745037e06f80870e4e00cc59887290e3e1bf407b89f713de3c2c4f585bd222637244cb838512d61e1c1368321010103de0a68b310e521c7c07b92611c3503de38f80df010e1c9c019814d0dfa03dc0a381f10b7a444c4cb898f12d62d3452d89d30ea20b543c3826f1dca14ec6e490610fed07c673689b8828f1bf4019810380d224ac52940f787ba1f9c52d898f169a38bc5d340df829a2982043c72700660534598871f0dfa03dc081814703e20aa437e871f00662cc4393814d01ee040c0a380df0d7e15a46fc87db05f6090452d82a7010e281c1308a02810f0a440438a4104c316f42324087810e2752081c0f7029a1c9c0198b311fd21ca438f86fd020613dc0a38261055327f453789e3142a29442de829105fa1f9c7c18ad884c3051c27b8261054f27bc78582a713d509860a38f6f09ee1fe46e489a3134216c44598b8504c2251c2b68ffd0b1e2812081c0f7029a1c9c598871f0206051e54c89fb14262784938835a82070534393871f01ee00cc59886fd0122040c15487fb134626844d288b3170a25ac29989f11412051c4eb45339b1229a479c8a30855300cc71741478522397a081c147153103de08180f7029a2cc4393871f0dfa506c299939d0551189e52d8e2f14c2337c52f41038e3e))) (q (q (ReplayFast.packedGroup 6 0x1fb4a1886fd284607e41c04225815e0b2474180f30abe1fcc4628b850fca0bec3f187df0f62089474e838b286207e43f587e926e616c437e86f90dea231c6158af0844b157c17d87df0fc63a0c15a86c1003a06f40f340f3815e0b242af88c5114a0a4c15b8e8321262a7c0f38b29058205f402e8c35044a25d411e8a6511ce37746b0838b01e650c211ec55f0d722d043d887b3047a2c3a079c8a51d06157c8498a9f03ce0b0402080f302fe05f45c28f2d1036170444a87ed0dfa1c240ec824b049e0b6c45989a30ffe161c47f865d1d1a295a112c8a50526079c1608b29118a2e144e589ab13aa35841c5805f11ce50c4112815b1cd6204c2e0887b0fda1c5c0c741e7856e24a44e582ff135502be52a8965059202bc0be85310ef102be4b280af170a1fac2d887e90dfa2d1c16488a505262ca4162805d14a60bec27f9033083e1ae461d828b0ef102be5c287eb0b621fa425486fd1ab22d1c4b2878105922314452829328461b5c0f38a65216e08b474582c5071601745059033015e16d20f3cb850fd2508c36b87eb095235645a3896505923c4c0f3883f1042226442a842302fa062429889d4884714dc46288a505262ca4162842705fe0c2450390f313a9079e5c287e928461fac2d886fd12ca0b244528293067e14ac0b78681058a01742ac8555015e158c2118f9b03ce4f4c0138029192e41fc7a484e9227608641f84681970a1fa437e87eb0b6205bc164852b1e261b5c2548d59168e2314149817d0312060c340883f104222644358d6f019a16a43008cbf198a1f047a8803d01ae00b41c78203286132fe1c58d8d2862012c65f4cc58a62272a660c2ff19ed32fe0ec8cb1805a035a4b2ca55170a1fcc3f585b10fd21bf416488a505260cfc5a392690ef21b04529852b195e156420f841712ca19c464d86a11bda37ac65f496585922e143f585b1067e2d1c4b287790d82294c2958293114a1fa437e8caf0ab2231498b8d61019a4ae24b2ca5b170a2d1c3f585b10fd21bf416488a51b4a0a4c19f87790d82294c2958caf0ab2105c52c82e18ce23e4a164c059114a2e141498cb11972290c53282c905c226e42d28f7f140e25944ea42e1948639b41328a070d720e641708a6899770f743f54cb98896290265bc17d15e932c6149865f073223fa298d0930d8e0cdc14585670ac614c2657c05d058a05f495286a70ce2481a053c681014d0f5e1eb8ef2995b129c81d444580223b5c22284a309421fb2600c5c31715122e141815307a23c04948406b8f9225fc5b08e97180201ac7f842878d8e122c00d8286942b285418289e2995343449218ed10b5913ce27986030c6d06be0d782de99474a3ca104c9b8ce22b549524c979e9207042d34c8b8862132c267858a9863199414f882e889f1c9c2f28f230fe2113c3618c3082c72d840b18da681b74344086810901b612449c24c3d8baa039c30c8c3c991301c42ab4c71801619e45ad4afd84763c5256ac195033e00ac79f940089df0de4208d32b0127298435f8093076e104402c84ef1c5e0f7457e8a5e89df15a4277441180b20edc35f85b513da296c502839905222b544e943b780b20edc33886bf010e4d9c34f43b78d7e07c433883b687df427c01c8f1c876f1a8434f8915083610445ad438187de1be2049c36901263ed450d40938d7e024c3d88b3281271afc1db83810125316e3388d810e4e115c34f8f1d0836104401c909f16b52fa62cb8c8b13292ea620b814c8eaf01f43ab4b9f9c962fa25b5cb8912892d6e37a86f909c6124a3bece0d0ef9041e0838058964b15a47138b1d8ad243e257eca5b26fe41aa28dc241122e146a111c2231e4d146e27f832d066e006428d4ae5945e297c5208d2714ad29b619c8a6c933f0ce4626497b865a313204ecbbb16c2027434548458abe2efa403cd0d14b51e6ea0287c105563c8429587c11a363d449ea892d01da16b47f5803b23523482146c74f21dd01d61d38923046e0a3480b80748eaf11340d18ba8889b1134169442780da0004213451b883a1afc2b1846d08d2136428d473b8eae18345de444d8f72113493942cd96b60b341c08b90859b0b3439d8775973e1d5633a8b24859b0b342ac873b883e3f8a30fc7b924e6105c35245f780521cec8cf45098dc644cc01d43cba41a1a9a1e2c5c31075040e58e8102829f29649299160825725442c08d9a82071efc08187df07960f140a787950e96040c0958b3b0f7e2d0469586c114b63ebc30f8a5f0c364074611850902060f140a79261257e0d9c1b2812b1f5e297c00785b10bee2904396c5bd14a517de08187bf177e04ac2fb91850ab50f1630f87bf020604ac3ef8b41101239648d783c50645053e081812b16761efc5df901d0c3e3ebc3ef8d2b0d822d04371861b14be296c1d4880b0e96286c17d87bf001e308c4f6850914a6274c8a685c30b82316c4a285270a52053a284c701272112ce3aa8d5e829300ac76286510966154a095c72d020634ac2848e5904d205243b78791025600ea0a4c7bf02061f7c69581491a2914263df81030fbe34ac0a4872d0dc61dc468a41498206260c3df8bbf0e5a142437187751cf6099c403874b167605243f283690f3633ec63a41498e5a1424371810316761efc3ef82fb13062efc3ba877114ae27b45028a5914b6297c4e981491f39142639681030f7e) (ReplayFast.packedGroup 6 0x11429c851f0cfa03e42d884a90dfa017417d8821216e215436b806d01460c3417f8309149a28444ef828b0d7a156420e801b1eae301a02fc8a505260b145c287eb01f22ca4127805f0a720114075815f00d9108e410886b149a147c2d880cd0b06247c06b8a6b0c5a043c2d482db9fd60702075cb850fd61fa425480b1118a0a4c427885510ca208478982271d162a141a4838f0b06035a02fc8a505260b145c287eb01f21fa42548b29049e23fc075830d00be2a047fd8b5081d70a4c47f8b850fd2508c36b88a5058a1fac07c84a9014e02c446282db150a42dc1138e8b069201043358669103a207c4358855113203ac829806c85b72e143f580f90fd212a446282931e26359c410883f10d6215444c84271ade16f416d427f814e296a079c7b70f661eec157819501e64bf2053c24f118a22945c282930fd21fac6d28fa5095209fc29b84230b86029c59482c5104220fc42a8899084e057e1868a5c814f108c4628b8501621e046d28fa50fd61fa425485c3107e22640af858310fe0a4c47f80a7005e2982211c27f0a6e2e1405887eb0fd212a47d288a5056e13fc21181cd061602446d486258c5a247a211c4ff08462e143f4870d0fd63e946d288c50c9514c633892a489ff0cfc15b87e5170a093c05887810fd21bf438687eb0b6209fc29b84a91f4a369446288a5052629ac9948a8126d219c4312801f0d4232bc0be8f3b058a03e4410883f123e215444c862d0a62109a13fcb85049e18c40588781149a03944488865226e2a5c13f87eb0fd223144528293005e13fc162853900c60b6c47f80eb068918c613f8b8501621e043f4870d1f4a36943f588c5084618c4528802f0c9713fc07a916302be056c825889489ff2e143f4870d0fd612a47d28da5118a0a4c410883f059221ac43f889911fe063c0af804b09fd18c62118b850fd21c343f584a91f4a369446288a5052644dc072883f10ca224443f815f05b60b04185818f000213fe0ad901e85b72e1489b87eb0fd22314149853900c623fc06b811b05b5108e5c287eb0fd212a47d28da5118a22941498b29058a0c3407c8821107e20ec42a8899084e14e4031907111fd03ae1c6838f0c6203aa16dd43126a632c4318427f970a093c05887810fd61fa42548fa51b4a231445282930af6414c2e1882514a2208441f883b10aa2264017813b16520b14186842682772e143f585c30fd212a4462829309fe04ea0ecc1d92861057e149834522c609340ec413b859223fa058c24f14ba108c0588b85027609fc52d800f14a622945c28fa50fd636a446282930fd212a44108855058220fc44c9053084e317c41d8b2909fe23fc0af892084ff0bec185830d13a61fac16d86e3075209fc1e88153137e1f4490f42db8b620c0400782b7182e487c5038d7720a625e209dc42301622e143f282b7067e369416d82fb06160c0418689dd141e27041d3815312461d1c873828502760e0c371803b025e191e08684dd0cad0b6e00780b1170a369453488a51652092e5c287e90fd6170c32540b18846003c4528b8505261e043f487eb0dfa12a412586d70e16508c323877116520b046d482b10046258439780b105260b6c521853900c63e3447f40b18e1612a405882db0a72290a397c423170a1fa437e824b0dae508c323872f0ee30bec18589d305161af45ce879f0ee200ec1d590848e5f2e143f485370e161fac254862d114a2ca46d4891f0c970ac416dc4a9118a0a4c16d84ff11fd191e1278a5c8c8325c485b42db8cde1c2c16d44c5a59a02021f1c7710dc613121ddc80f23e62e742868289078e3b1432b43818776202a125c423001e093c46288a5170a0a4c12583812846299c53e83e30fda2ca42e085c3031620ec27f8b108703108c00787f3049e23f446288a505261da41c0846f0e5e202c3b0812f0c961ecc300861b27a20a0c17d8f1d0c86191c60c82c10aa60cd41f3864111fe162c32f85bd148d1cbe1c283a928621b8c0fc8fbd1011192e3b48761025e3af45b9424b8846093c45282b7049605f459488c707c72a241f1830d02a626fa26ac67127950f8e544830b06020c344e98a0d137e0e9c31e424b8846092c1d583a900761b8c5ce850d0ede0a241e3879d0cae196476286bb07c634a435243e3a15e4edc1f184ea8497108c3f2824b0e5e203c262c76f0076192c262849b0d4113160a584c5001e1e4432b86590a961352325c49b0d49092e21187f3114a0a4c30d86e30ee24f4414186430c8e192c1e882fb058201744b286a50ab619741254965801e23141498f1d07022962463c6710ed21bd448a887b8d7a43d2067c8c528624d4c0fe80cf15951dce2708f1d0d491a0635e828b0d4e370c3d3841f083a145a2c3c6bd05160c740fb4531814615e216dc8c51d461b6c16d44ff8b063ab40ad916288472e143f5800f1bb50e0637b86f303f21ec4664834285b739ac1a442c9845a4a1c05340af801e02bc530424f815e015c5c287eb015e29840818dda84970f9c47f4225901632343b9809481e707e40b88d11068502be4528b8505260b24057855f044a0b0402e80f30f663f7a079c2c9015e3a0c125829301e60adc7338b8f27b5092e05782c901e6157c12587df066e14ea125c0af0592157c4528293044a0b0402e8c351d0603cc3f988c5170a1f943d887b30aaa155c74e85b10716)) (q (ReplayFast.packedGroup 6 0xbc46288a5170a0a4c3f5827f0002173407a8da901e60d144e9838505160c044918a5480032e143f487eb0952010411688c505262084435803d0ef2073416488ff04ae0114000815b06860d241c780d6808b01045c287e9045a1fac254883f113220ec43e882110d62314149818f18ee35bc02580d7005a046c0ec403d80822e143f487eb095208b441b827f005e2314149862d02a603cc16488ff13a618f41c2943126a6056c2c18eb5123d00be02080a7049e23144528b85052600f454789c1005e1fa43f58257061a40546358c5f045a12a4410883b123e03ac435887d18ae31dc0c7897d02b62d341a48dab01ad00f606780d30ef2073401e8257170a1f943f583dd0a6e1de40e687e90952010411688c5114a0a4c4dc8a63061a31ac62f8c57104220ec075897d10d621f463b80e8807b033c12780d30ef22e143f587e90dfa01040be8b610af6007c01e867d0d4e0fd407c86810ef207345c287e90fd612a4020822d118a22941498a45136a01146ac830d18be315c158882112fa21f443580e9969a063c6d580e8807b15ec0698b85019e1fac3f4804116c2508c36b803d25ea1a1402280f98b8e102c4dd4045914a26d41868c5f01d500f65c280cf0fd2508c36b857b01a61de40e687eb0952010411688c5114a0a4c29b803d243e0b046d48821107e0b2442a889911fe109c02280ea807b14dc5c2824f019e1fa437e87eb0b62508c0b786d701a61de400f857b051601040be831d03de06fc01e89b701d72e143f487eb0952010411680a7118a2294149830d18d6208441f891f216e21ac44c8c57030635bc4be80d7169a36aa069cb85049e1f9406787e90fd612a42d88041045a1bf40be80b1118a0a4c4e18e2914ee15ec00f8fef1ab2293441f889901a6277c164828b11fe03ac508831d03ee07bc00d81bf1e7a2a04381818318ee05bc6b7803d084503ae0208b850fd21fac254822d104221ac12788c5056e0cfc6b0804b01ae011c08e8cc081a70adc0e68090819f093c52e80d3019e18b44528b850fca0cfc3f580f301d636a407c40eb856e0bec90f80eb13a503e61498041170a1fac3f484a9059223fc116862d114a0b0429c8257123d03ce0208b850fd208b43f584a9014e231445282931caa17ac1859353058236a485b80f30a7203e2069c62d0082029c4528b850526089c3f487eb095208b41218e550bd60c2c6d487cb216e2ec40694243849e090c12b801f1371095e0208b850fd208b43f584a902760f12121c041170a1fa411687eb09522294149830d202a31ac48f813b1075089e020824f118a2e145dd82931386007c535822713be1af43648a811476062c0c188e70cbe23fc63f8ead1cd6225441d8d6f0b863152113c24f0082007c53588a5170a0a4c0c48309150231ac62f86bb044e28ec65685c100221fb4251849d048610bc3068765109623ac2214243849e010400f88a5052606245408b8514d60c246358c5f044e17043f68709030a05fc473881b112a23146b780d11026240c40b86bb14760044656862d014e2af474f8aad2862090c0ef888d11e21112113c8e71e59033e28682270c5a095c12784c1006e01040538b850fd21fac37e84a9045a007c53585c31cee033c54490b71b6606243d1828b13bd095e2608041014e093c5c287e90fd612a4116801f058a14dc12b89b90496170c85b883b031204ea12bc041170a1fa411687eb09522294149830d18d61f2c12b891e858b01045c287e9045a1fac25488a50fca0a4c1ad830d202a31ac3e58a4304af39dc48c42278a1a01040be824f170a1fa43f586fd0b62370c3ce82890ed613a4a11910f044e1a9c015841b165d089e28682271b861a9c144841f1d8a443c01542278e6a1d04762910e81f3160c48f40eb85164a2c1e884c50296307401d801b1ead017e2868dc30f4a3714780878e80830a4c07580a7170a1fac3f484a9114a0b1402f867d01f2010432040f3970a1fa412788c5052623fc0e986db286101064528293058a2e143f580f90fd22ca4058824f118a089c74583490236010407985bd213a035c43488bd04ae2a5c1c584fe84af22941498b850fd623143f48e8b01e642742e38537070a1c2c110805f04fe2ca417d87e50616274c35e830104ae26ec4df835b15a6220c23d87970075095e1c282570a6e3df2180c30b13a60c042e940f3914a0a4c16288c5170a1fa4113834900820334745811b070a1c2c075805f0fd603e437e827f00ba2ca417d87e5071a0c2c180830d11fe274c036865d109e219406b857b168e03cc2e9ca0917c2487a079c0f3136a0f7412bc28b124503ce35e833f01e61a8434f8195082e3bfc9c28bc1013226ec4df8db304ad0e364528293058a23145c287e9044e0d240208e8b0fd603e459480b1049e2a5c526838b071a01b442888bb09ff074c189438d84fe2e143f486fd00be093c3858a890ce2342c14988c51d1602c454b838b14220e3445282c5044e0d2402080cd023603ac02e8b2905f6028c184801b13be161c35e80f3032a1a7c7ab841711fe19ac3348eff155a4e14260815f813200ea075c05f114a0a4c1628b850fd603e42d887e909521bf413f805d1652029c058824f118a14e402280eb0e16089c74583490236160c06b886910ca214c48e806d0ba6028c186862d151229345358671003e3cec5ef857881d7) (ReplayFast.packedGroup 6 0xcb481f41958f7e2d9402c817b04824caa0bdc195047e06540bd87b104764a920cac19502f6016491a819b03d607220cdc17b032a016491a819b03d74ae420f8af8833705ec0ca819b00b248d43d987b12066154c3e985670d463d0c2d684b115f9066e02c92350f66066c0f585ad257212c4a2941eb80b248d43d987b10b3a1f4c3eb85ff03d6314481980b3009e325c70285a683d71ed420f869d21c5066e02c87b1254a066c0e486972572105c79f88a083931ecc3d891410d3d06560bd80590f6a1ecc3d880330a62072491a816f1eb6325c244802b032a01fc0cd82c91e7e0254a00419580b205ec3d980330f62072491a8f5b192e12240b78531032a00ac3df81a5268235fc0708b1b285d07260bd8033047614c20bdc7b1081607ac140872505d2102c0f582351b661d2c5b287bf14c21ed43d986ef02f6039c1b08385027216a42d8914914bd05ee0f582350dde3e6c248840b0ed60a0401485170e4a1db402c87bf0f66286c11b8557067601643e087b50f62463c0cb817b03920cc414342378fa608dc3d34281881607ac11a8db300b248d49d784891e2a101a11ac1eb081601643d987b1050208d491a840f192e169c379810b07ba381a207c7b103d6102c11a92d500b21efc1408a1b1f36314419dc1a9012108d63d88725046a1bd4238822f0f450a0602c87b30f620a04585897325aa03842d68109080d07ae2058b6500b21efc3e087b314b2295c52f933106761804882894503d6453219dc7bf081601642048a61267206cc4e981eb8d8e424c19d833705162cc40f5801b181d102e5b287bf265510263e08a04835306a4849833705161db42b181ea880f1ecc81985550ac63e6a1eec00b215906563da87b31936067c0ca80950b4600ac8ee938483331ec4350855f0f6608ec76288cb02121552025c7b30f622d6c37a82f51b66012c0cc8796875b1f041d643b98c8a2c5a1d6c56d15250bd62ea8058835f43ac2578c7081370bd404d82f081df1f0c3b487d1077204ba041cb2b18da39b404d401f86f203bc502801f01061f344bf8b85001e297c52080d7a0a6294a041c07d0656159406b8379162e10642ab82af2052156c78087b705a60d8c25784570b62147c3e5897f170a0f745c288ff0fd6236a00fc083003e0dd41d6401f803e28140778065014610ec530837925121f344bf8b85148206bc1eec29906c61fac51441af94aa1f344be8b4d157636bc0908987126a25fc7758d39108e2aac46c885913a6297c8bf83dd0a4a3c0c04781ae87bb2d8429e900507ae129c204434d94360e2c9b84083803e28140778e2f01060d3453080a306f238bc1ee87cd12fe25f44c38bb1169a24d43fd839314be0e34522844b14c50e363438d5b0a390d3650280ef0656159403e836301ae0b4c1bc8b170832155c2ad87b70b6212f4257864508ae2db41a68b8b15310d366f88a29058b508c6db4083803e38bc50280ef058a03bc2b2807d06c6020c58b8a610832155c2ad87b7097a12bca108f1a858b38bc3e5897f170a0de45308b4f06c60b12041c0ef0656159403e836301ae0b4c1bc8b17213e298420c85570ab61edc58f8f1a803f0de400f80ef01061f2c1b188428107007c58b850f06c62cdc25784bd0ad6054c95f86590052020c3ce8463064618ac5c183ed1c020b2e005921681070d8c195838d162e143c59b81530ad6196430084af097a00a4077834d24de36cc3c9813907a1007e0a9801f0ad60b2c58b401f940a03bc19587c70c02185430c803b071a007c0418fb915322d3c1b18a28803f0cac30a861900760e343008a0501de1f1c53087cb12fe25f45c28b4d1be21fdc3a58b1706c61fa48e58dfd003e36421c6c56b02a6145424590b88597143c2eb8652818b054c939832b071a0b2c06240efa36a03ba1e2c44b18110e363da901d080d035e93987bb00fa035a1adc153180503be03289d280eb03bc03a434986521af40d0828b03ee17fc58b83770e662c3c3538673255a106c41a801a867b3cf40cf8d56820f01642af810683e701642ea855f0a2a07cc2cd43138f6e19d43398c8886172d4c4fb4301948216cc52a42c9a1a23cfc9c242c5943228a48298a1c85631b2487a427f943640d44d0824f14bd09ce3868a7084af173c723424b8bce2d7a121c6c90a2a35143718519183a1dbc01d814b1e02195a116cc151a8e1dbc28442278a5e3cc20ecc7550ab1074e6138c1c80f71ecc2b0927b00f6232a0cec00116e1056e18b86c3165903e608e80f8827716c425e8cfd229104768bd8193055d03e603e917b033a49ea079c2ab249103be18a84d7182e1b8c0a98b4a81d71f0c151917281d3146c04940d7881e155a069c60d14a5033e1238272816315641fa833c809743fc30c85a8808b00047d6404180563b145d9403d8d3e1a8420f8195033e14cc015402f8e821cd48364001816229840538001005e01044628b850fd21fac11684a9007a012ca18815b008a07340c490b70db601045c287e90fd612a4116883701620a4c15b824b11fe024475a8624808b2e143f487eb09520104116883b05260b2409d804511fd012e0208b850fd21fac254822d005e000401e8821117e215412780a3114a0a4c1c581d305920c4c16088ff0a7247a201ec24f118a22943f28293056e0cfc07785cd01ea36a453b834505f6054c1c2861c8003))))) (q (q (q (ReplayFast.packedGroup 6 0x336c3fb874b0ff60e143da87b1192a296444781f9197a296c5858f5f1b5a1a1c5f1884705fe0a4415b87d30ae606a412981a513a609b457a81b30022077c7208a57110e23fc0c481671d590636498838c82f71ecc87d807d158e2c5a0b7cb85197503de20480f705220a6450d836f13d903de05a87bf007a012c717840914c205bc07b92b5073238fc09a88070ffe268c4d089a5195625444b58a5b14aa294c52b8a5911ce14a46c18fc90dfe38d44098c85187d03de0b780b50f7e29847b780f682df10243df8a61071605161b48a1a81ef1efc01e804b1c5e29848f187ff134624340a280f714aa294c742816b86f227b20a2c1451cf638fc6ca4145948204d671e8c2481ef02d452d89a7126a1efc01e804b1c5e390461285b114aa26dc65983391b1e28ba025c03d0f82012c1cc80f7016a3ee47d788071cf604d42288c7501ee02d4025813508a21efc277922d081104d607b8fb701ee3ebc7dc8e7b016a201c01e804b073210243df8a610f821fc41b483790dfa286c58a838b0f5e478c4568601148227b40b585a50f3103de01e8409026a05ec52f89ed05221cb43e087bf081200f409a8145031a073400e816f14c2012c0bd8a5f1252034c07b89b7081206cc0e6803d07321efc5308069145e1d245c0853f02fa242457a8b270291034e0d9839901a6294c51789ed136e16f4307829100d2004442e853f01163b24484418d8f7e063419c8f711b1e4caa0c6c145039a012c3df8019082215a43628515212a13f40c6859b09ca0f3c32c41458096290401e8a53028a065622889d2828b04d44f68135009610243df87c114be274c19b819509ee1b04132801b136e0514034817d20a22d8c49941958c9e4caa09ac1bd032e1efc0258135032a00740b7817b007a0e642048a53145e26dc52f89d30b7a0c0c00881b303324cc40f5817d03ba221c5dd8b610a7a3bdc1fa81c8833310243df8a610332268c3ff838b04430d8c50d41bd832e1efc0258135032a05ec52f87bf14c200f4069801d02de294c4e9860f037907ae01e804b07321f0457a836314ae1c6c4cd41bd881206cc51789b700220c0c01e8a530f021efc53081bd0ece07ac4ca888903ef07740ef81f3845209d20f5c03d01ad07268d88a56837b16f42049199033306cc0088303121a222465581dd03be360c114890e832f1efc0258135032a00740b7817b007a0e642048a6113a6065c52f81b314a628bc52d89b70b7a1d4418180112332243444488b31956414489a81df172e1ad4033827104de3c420cbc7bf14c206540258135003a05bc4e98085081105be3e0816e832b1ec43da92c10f7e0654849932a832b1ec43da92c10f7e012c09a87c10fa615b400d932b065a0a2c28581f702d2072c58b82671b4105ee0258a4082df15b40de4135865a114484a84ee810f29fc05a8a8280971efc53084090096157c8498087026a25340a4c9d31a46296209ac82d026a0904517855f0096424c20487c1153e04d435c8c4105f61ec44db89d3002206cc0ee817d047a04245874087809604d435c8087033104d60b7855f0f66227c025803d0f7e2c5c1ba824b029204d40a583cd02ee18aa0b7c04b0f822a7c0b78ec50442012c2af817a831b1b1428a84fd1ad6139c58e417b94ae27b44db840905fe197c3df878114c2424c61089d282df012c2af84090f821ecc2a983f514ae27b454f9093136e274c0d98189014a2d0a09ac7b31d8a16e4015404b8872012c17d87d5065a0cdc19c816f0f7e09044e98409036628bc4db93c113da0044148813502fa077473c8886826b1ec435186a1083e07c41b2874480971efc21c932b0abe1f8c36089d30872157c3f182410d821f04025801d037a1ecc09a92ef047e232a025c04b02df1efc21c932a8097012c0e6855f0f8209040f8801d037a04d6120803d08121efc53087b1036604d45298a5b145e26dc3078751060600440bd818d0d5e360c3d58c7b07220e2c0a08a1b011605bc442418d88121efc53087b1129a20b445b81dd232205f49338a1a82f710240d987bf14c21ec435a8bb7129a0e2c4168a1b03ba05be0be9266826b090420487bf01ef2984042cf6f03661fdc4d188b319561abc6c186b50f5628bc4db830318f640e4355839101160502025c9d30f7e157c21c87e30d824caa01ec0590f6603dc17a89270abe00f495c804b047e1672025c05901ee249c17a803d2572157c2008c2b09e100f602c80f7124e0bd43d987b1007a012c04281350bfa11447cd4135809603dc01e8059124e041c25d818c810b03dc01e82f50f664ddc02c855f124e10043df87b50f62021444f90e502de17f48c784890056065c3be8ee2810b012c07b803d00b2249c20081070f7e2984884853b1436042487282f50f664ddc02c8c3d00761ec4651404b81ee01644938401010a107c57e8530807b01642af892705ea1ec40bd80850866037420f8af5007a04d448a804a82f701642af817b0bf21b1c62081f30662256a0bdc17b1ee20eb20bdc059124e0bd43d993771fa2157c3d8801909fa256c7cd889f275e36cc70440f780b205ec2b181eb0f7e072407b8b6500b205ec0ca82410f7e06a499541eb8f6617745d941c98f7e2d9402c817b0482158c196903f2655066e4ec843d13b9065602c817b0ac606540cd817b032a01642b18a9b00521efc84980f68337) (q (ReplayFast.packedGroup 6 0x15342a7910d016617442d5938f006e10da203c32d05a63c0434e903281870cb43aa92ad06ea1a54061407786c601da13fc20b001e4f9c2b1824f94a6100452c8a5b100e1c045588a54841727b4016860104fe38bc7fa8a1b0526294c2008a59049e508c52b86610816101c105857d1835102e13f8a5713da00b43008e2f1fea286c20087e5188a35c439e424f93da00b4300827f1c5e3fd450d824f128a22c414991750802296417489d308161ac450281e70cce06cc56c83851901102e13f8e2f13da294c204c02d0c023fd450d840114b2296c6d2898f1186265c4aa8701080e0ba44e9824f12ce25143f98d692732366c13792a90b124d4a13fc409066e10040168d7101761b0448d8c910036329491a8807001e298429589ed0fca180464c9401082e107c92f802b04fe2bbc79f440993a627b400780911436102450282fd052210042958a6114b200b4300875b036631ec1c2842714ae3ae4205872b21c2105c74d842906721f643784429801e2984300840114b214ac4e9809114361d6c2048a050366109c52b89ed05220bf463d8385005a3ae4205872b21c2105c74d86b914b6199c3ef85670d5e25145c28d750c25102e3dc840a884f199c8828fc6881314ac016860106420e6c68d82ab01e605d40e2825f06c224b41b2923527711006016860123be38bc53084270a56100401982410ce2102408a84570f7a286c244927315aa0242213c60123be2aca200ca570802286c3f98e2f005a180403b843d14b62ccc4d944018fe638bc016860100b210f452d85030801108e3808953132a1e12208c0ff0011018e0318ac2881f0164295802d18cd102e339892d2869059e69c8166881300b402c852b19de2fba203c02d193d100601e8d7f1b661c9410786f708e21b621f6c80d10121dbc8f942138756084a189c41d0626342a1eeca5f14ae296c99585971001088e3a68d9b22523b541118786879f10a4097431b8c02477a156c31b005a0ab47d5918283b7062414882fd057e34f4452871903b50ede96c87a2875b157c5fe439f9ce226747df438d8ce619d43db87410d2247741b7cf010ab10896016845d02060e9c112433d820602d41d3827080f301e4870433b807200d40e043338a6a37a2198d34914b10cbe58c893685eb0c0c56c42ef9e9a3d9c08942e9866e18a2110c70104410b5e1c58264855b157c5e2409b855a026a167c4e7086d0b261b0825f17b50a1e8c7894324050a0620e846908da13641f68fe51ba909c60168b0484db159c199823484cb1e0c9cc42458d8617cc5c8833c848300cc298423d8ce225720c9c193262908de8c78554846b01f43ab9029055d088627d8829190904763dd811c841301f419781a1089907e6016855f168107ae0168b8e83ab0c5c59641cb8f6e151415741c983421b0c79e41bd8ce2115c35241858d763cf20bdce3d0fe103de07b86670ea225a43fb89a3134232ac4a886ad0996366a07bcab9194230dc07b91270246211c440875122521fa44ca899719562ec44b58c830f961e1c16b816103aa06ea07bc6670ea205ec4d28fb3048e093407b906e82f71d444b58ae30f0e09146414179925a32a209bc6730cea20d206dc52f232902f60c28b78807b00f4295940502f500f6073803d280243841cf8fc4807b00f4870852b027204dc6ff80db1e9100f687080e7006e14ac104813906c211940bc80bd007a1ef205ec52b21c200dc10481391bfe3d2424a802701ce0d84232817902e21ef4007852b01ce4ae42ac8137027202f416781bc817b003c29580e72572154c2ac81370272461405e81bd85de1f1206dc0e71f8a1224a1780db005505ee6808f4882cf1c2c384883681ef502c4b3404b9c62277c8c58a10805b1efc01e80f7009638bc53087b114aa294c1f58a5f02ce06f45c288fd0392296c995802d0732324c67a858b197a1bf452c846f145e0edc3798b3f0ade1afc00b84dd08b500b63df803d01ee298452f804b14aa38bc0b380a30392296c3a887f7134e24d44d2896b134622cc99581bd170a0fac52984091e3e09040bd8a2f13da13ec7b482911ab23e94310863b0e2621cc01680b705fa20620e4c1bd02ce03dc52f803d14a63dc465c8c2913da06f40b380a308121ecc78f8b3121261ae44e98b8914ad06f60b380f714be1efc530804b007a0fac5298e2f08121ecc3d889a11be232543fb8a1b14b21d2c3a88a5b1ee249841b387eb0e4638244c7846f08e212b425788d50f3a162c3e985530731059e3df8a61009600f4717840902ce27b40de89a11be208820decb8501ee297c025803d032f0fac3f54167936e03dc52f804b14aa00f4529840905fe059c0cb8199970a2d1a0cbc7bf14c200f4529804b14aa03dc52f840910f2286c71787c113421fec64a87f7070a29643a587511ebe10a452d81cb0d8a065c849850b051611843d241978f7e298401e80f714be012c52a8e2f13421fdc3a88a5b14a6102443c8a1b0e961fec1c287b50f62325452c888f05220adc1f589d3122a2bd452b818911bd059e3df8a61007a294c0258a5501ee297c2048879143626dc17f8291056e0fac71787b30f6228bc65e8a5b19b632543fb8a590e963d7c5858167212606944e98af50022390452b8b9f03122d9c5208cc7110d059e3df8a61007a294c0258a5501ee297c2048879143638bc1f589b7145e) (ReplayFast.packedGroup 6 0x2c92056c0050ad2040c29b87e500b202b4076845102720574982813c82bb040c884413d94a616f452d813d132a1f9c3868a56827b229c52b89b713a628140c48932827300142b4802d1cb503b60168b5d09dd02b6016909880e700b4190839b05e60bc41b38009285e03b40e2400585ae04f49f380050ade1f9452a800f14a601cc52d85210b8e14dc0b78ae4800b0b5c09e93e712f629540078a5304a601cc52d85370ae61afc5028a571c820012039c2d7027a01cc362897a80e704f416b8537005a01cc58686b917f501ce129813d001e294c0398139015a286a09cd4230a420fa2056c36305ad01ce09e82d71f9a003c29b802d17ea1da440581390be202b46d8872300e60ccc8748e0680e71ee433c8677034e01cc81640ad97ea1384016876910161bcc37b81770cf208bc1b1920e800b14842e385970b421c345f48995132e2e148ea8c4902ba32ac4b584d3053a0ff42028005102e193405688fb15561d34303847d11e50b5e129813d001e294c2908a550fca0c9c16b8781140a27b41ee8e411fd90b5e19382d704a604f40078a530a4229542e38a5b140a295c4f68e41052220bc7b889091a8628ba193c2d7027a0c9c16b816f94aa01dc09e800f0b8e14dc01687e5122e28bc659816f125d0c9e52d86b9133d0b5e4f689b704a604f40078a5314aa3a1448988ad0b4a2812129c13d0a6e2cec129810b0ae5094e59d856f145e01dc09e800f14a6295416b832704a6295a193c5c7155232ca16bc13d001e294c52a85c71056350a085c321189a02fc362810a84a700b41938ee714b504f616b825314aa298429b85c7005a35c402c8a530c0a04f40488338827b2954530853705ae094c02c8a530c0a00b46b883210b8e2aa431c813d16960f240598c6d070a3be21e4c53704a6016452983210fca453c02e9053094a265219cc53700b2294c29082d520a6343c4c78b4d11aa1fec343858b0b1a046c2668bf085af01dc53082d7174e296a16bca550b8e336a129c53705ae29542e38cdb14aa298430285210af6094c29b85c7005a0f2429e83f507b246c48c0839d0672325426d43d994c21fdc3a5930d268a19c40f8869f0d4a1bd4360836312290f262e3882a84a7094c52a8a610b8e081c52985210c0a0f245008a0b07b2197c6258909121a356c4a487170e322d3446a8ac90ff61a1c2c6811b15550f2652a85c719b629542e3882b14aa171c8cc8a550b8e298430287f7080e1b5c6d686870a420f2451a913522ae14f455583f711ea11f42c588d713321faa1e4cdad0c0a1a1c290865f22ae0f22203d32f1a8639821ecca011a86282a129c2530a6e016452a83d90d8a298452985c7005a2ccc7b88da320a6181434385370a4226544cc890d126a1a6452b8eeb0cbe36b41e4d045108d094e52a83d90d8a298429b805914a60e746d186050b8e1fdc3a583c904a50fb6181818915b90f66530853700b2294c30285c71ae6296a1cec02d1dcd0b5e02c8a5284fb1e54016832104fa03cc5d084e9236d087e7cf8f77121d065652f83690329079e4f68a5914b628144e981e705ad065652f819518fa0de401683d9043d0d0652c8a5b13a6062475b8d06843f286c5208b6514a63ee413f80b50a42087c4d689bf138216bc14992ce843f040c5b28a530cfa02d47dc880714c2087c51c89e9146e165414986610a4225c443689a112aa0d0210fcb6514a6148433e80b51f72201c2018e7b073a01a410f439d8a4219f44fa8adb0fde19246dc8c8f12720a84033839c86831b7c370847708f211d40fe81ff03f60d04417890907da2b242df848087db2af4555860f23c50d061508341102e1ffc3078aaa873b2c0441786df0dc20a7c23c847503f62b021aec35d14c109fe01682658ada396a0caca5f0ad22cec083c02d0ad21f7c17d87db0d961afc0818a61016a2efc7dc810706d2286c58a838b0d6e27945058d3d1395041e05a8569020600b43ed86cb0fbe0bec5df8fb914c2041c54389dd141e27dc69181b3052234b2083c0b50ad2040c01687db0d961f7c17d8bbf1f72201c530810713b628341ce89f4820f06542b4802d0fb61afc3ef82fb177e041c07e82651415041e05a8569020e040c01687db0d7e1f7c17d8bbf1f72201c73d8a530876298437f827f13ca341c0c4893912822d345938b0111aa20b43ff8bd11dea0a3422c860f104616142be847911d2322a13fc569005a1f7c17d8bbf08aa0992127c65f16d632d20a3c02d08662e8a074c6bf044a00b45da814701d10896016908c8417424484b40ad928a259c5e88d830c9a02b2085c10b02cb08948ef410b874e040c13840b382d2071203bc0771566042c059800f14a6059420489ec82cb003c08580b3005a2ccc35f824e8217100452c80b314b61c0440380770fca1cfc9348a61001e2eb42fa8a4114ae33d43308995132e24344aa86df08de042c95b816507ea13b425f8b16821700b430080b324d229847fa8a1b0802296452d800f14ae198403b8bad19ea263c1f3906513d902ce03b80b30fe62aca061cb8f012102ce530802d0c020fb203bc40114b200b4300820b00ee35348c089d3188a02cc1f68a608167295c9648d2280ef082c20087e50c0209fc7178a611ef649a428d807706c6030c2039273082e314488680b30215101e0618363065a00b403b87e10bfe0ddc4508407231e))) (q (ReplayFast.packedGroup 6 0x1cc02781db021a379c1528155229503ce0798ac4821b04240168073009e076c0f883e5021a15620f8c02d00e6013c0ed8de70cee0d4c37c41dba1c21bb440a41af8f7243841f293f882eb12f42dc404f809e0d4c71f802d00e638941578bef0f2a298452f8061140a00b41b1932b0f0235c44f68a5703b6274a079c215041e00f46bf9235007613847f5900d06be3c82027c0731c4a00b407981751bce013c1b0417582ea03cc0398e25055e1ee415290e10df60f940bcc5530ace04248a540f381e605d693084bd095e1bda079c0731c4a0abc01685550ab2158c5d483f080e70d4401680f31c42085c0398ae10b3d01ce03980f302da085c33c802d1c42294c37e8ad114be167c1d0836724c20f041548a61159e36c425b874b15fe195c4c08d5282db085c78081ae81e70abc0398a53070a00b471f859f0742297c530816d029a49841de84830fbe157c3118a5501e616dc23f416d8742298471f8a5f0b3e01cc529802d1bce19dc24683590df61be43a58aff0ed6137437e81f11302354c2af939282ab00b473340f3a65600b4281850725c101ce016852b1c42167ca02933480c30fa4039879b064201cc1f480610ac60d9454d406187d201cc155802d0a561ef40aa806101e619d433982390fbe0b8c0b6854b02f105b603983e90a5650142ac4155805a157c493816d0fc103ce030807305560fa4016852b0f7a00f411c80f3070a46ec0ba867b1cde480a079c07316ca297c007807728462b3453040618736018206fc6c10d8e14b2030c02d082a0c9403982ab05aa0f6c1798bdb00c2423a039c27d24b20c84039839d005a03cc06f821c825304a40aa421d805a0c845d080f307360fa415583f70e5619cc10e82c887ef05c4129c36125a60d9c00340df87d20aac01680df0ce21cac10b825280e70fa415582d5005a4eac6b8807318890fa61b483d994be0c660028a4084b705f4791420b89f6096a0ddc67922dd05860dd816100061b92021d1471b3100fe021803e826f19d43d8813717820c6410543d78f521a0c485409d813a30c41fe912a8687080c1a1437390162bcc56b41878ed2061c4058c3306e61ec45798e0887a70a5c40d42c78d5e1ad4334843082c7100c32f87c909f63274854897f130a06240c5818311de058c22482c71d824aaa0dec72716de2bcc20d81bc879309445f843bf8de611c43d043b58d0e089a1d9c75307a50ea627c8f74870f172c3848cd486eb3c4c518435da85e04cc1a7c0ff000d08d62b0831904690ce62088360866736d45b743278a2a1aec3ce4313a342199c2a18d231d62418464a4309896e12aa053c0a716e10bc61db81511b6108be8a7822f0aaa05a43d9809a85af01f407c87bb06ea49ea117c2af172608ba159c1530ac2092c58b40e59f7e34e407242ad9ab23c4c14ecdab0537197c2a18a3084d31b0c3388bca84cb180471792350ff9094e37c86f51bde138c8d242378cea0e1a117c2af046d089e4c3893501063bac5f8418d9762020c0c642238b6e244210fcd9b08b211e411142078aca0c4a0d3c7c316ae305a0c3c3b5076600ec3b78721030e2bb4270834f0ded061e39087b1069e1bd20b7c3ab0ec105766d88db30f3a1b64229802b090613aa09eca111386289c5268a6b13f20bfc74a4139826e4ab2096cead0b21035e1d483ab00760efc780930681a70a4471b40ad8a2a15749e886e3183e1964144814b1e4902a635d841d0aba1454044846d033e0062044c6bb083a157428a8ec5044e11aa041c987126a25f45a689fc80cf2d843d48d6d0a7a14fc1eb83ff0cd6018a030cc3900b101365718cab134a108c9864005809a022405680050206298429b802d1f5601845c7805913a6294c0548995132e2434655896b14b628bc4db8751043d018652b8005015a013429b810314c2081c52983990b7a414c4ca890d0fca329c551403f807e0b72026c089005a460429b8089000a0164529802d1f5635340568067065a01340698061027101360168fab1a9a0ab415180b31656020c0264067811200b46a6853700b2294c2de803500ce1d2c6d9826704d2321c636938880cf14dc044800500b2294c0168fab1a9a02b414192010f461bf4069406194a616f429080ad0a6e243429f853d14ae16bc33f84030e320184033887714020a6c7f840d38b7a148429b91131256265449e890d0a7a295c2d783fd080a100c030806711a6273a044c20714a6148409e80d321e6035c04480ad025904f605680d7011200140818a610a6e1f9402c8a530a0a442429080690566243409cc99520a5035e0698e6d0009034e002802d04ca0014044810314c21f94a06820714a616f429080ad0112001432780a9132a24f448680d701a6197c62e89bc81a716f44f989e9135a272433280d31ded035e290890d127a14dc43b80fd135e0a4414d89e9135a272459180d3830e243a054c20701ad022605486b9005a00143ee82fb168215b429b80ad0112081c0f5810314c227b45028a2f13a626dc14881b301a62e0465b93388153022410381eb015a00140818a61005a274c13289ed140a0bf429b80d3010902264f68005020616d436086b9040e0d7450d80891cda26da044ca530b7a1484056802d00d2274c18483211742022429f891310c602a40088a2e815b00142b4810301d202b2076c6c50a2a3dc42288fe70032) (q (ReplayFast.packedGroup 6 0x1bfc52b4093805a024c0278069016a38fc4038a530c0a4c344d2896b01762e3c52b8a5b03c2296205dc0690fe618b406840938fe601a431680071436297c97c806914a616dc302804f010f3dcc52d406994aa27b400280071436065400088b1020629840168a411cce3a0c2af89b7140a1f7c1c582ff0d510016002819514aa01a44f6800714360a4c720804f14a616cc29088c880d3001452f8069016a065429b8a530a42001c01682e9040a0cf45028b150616189c1c29403000a297c05a8007029d01a652985b3000a06540038a1b005a29843028087018601a2043ca610c0a013c2d9800514be02d46a18b61125e32cc52d4069800a013c65e8086809f28bc049804f02162812027c04f00d202961bc83d880d3013c04980a500d21b2c0168a6f13a627b408187f307ce29040078a53136e295c18083ec80d345a405d800714360a64016831914be02d43ee82fb066e02fc5208a57136e01a41a040bf805a1fcc1f3831914be1f7419b80bb1cae29042d88a57136e0fb44e940bb92f627b2052c093001e1fcc027800705d21afc2da897b07ce281458a831914be02ec05a810c8127013c0038a1b005a029435f822503d6024c8c08090814b013c06380bf01e6001c50d80a501da0242052c0f3000e286c36280e90fca029207fc321005a0bcc0948cea81e702fc98184ee81db15a45ea40c7809e281407680e9020e390402c8e2f0732298400380c7143503b602c839914c2001c50d80b501da297c71780051b2a3632074ca5f000a39a2027c04f145d02960ca8090809f02945308563005a140c0748bbf009d03a6074932a809f001c4ac8a1b005a38fc7338b3b009e079a052c563005a140c0038a1b167645d49f3920b140a260c15a82fb13da296c4db89d314ae06cc0c4898d014a297c68390f681bf013450240d1800e4d02063cd8d140902ee00386bf18b501e6151802d12c60a1c84b404d820600f402689d3035200f402689d302062954517800f14b638fc8ef82e907d60f743008c0c80e719dc90b404d807a00b451789d31ae2296c40389d30206295452c800f14a600b48ba82e9136e295c37f80730c4e0de41c289ed05fe0132039c62114bd01364e982e9009a296452d8a570dfe040c52a84fb100e001c50d800f14a60a6457381b9036e01e416e808b011a01cc0a0845908ee2544424407994b2296c4e982e914ae1bfc403810314aa001c50d800f14a622c445a8b85114a25444b583dd1c6a2c1c3c4837908ea07ec4f68f07103101ce0db81b90cce022c0468141155e2c24293847907f20f844a5404d94b6201c0818a5514b2001c50d800f14a60a6401680770c06181c52f862706f20e144f682ff15ce06e40db88471d5a25c48df88b10282022c16e403d82060b54003802d039a00f4026917500ee26dc52f8303016a189c1c2814e809b0c6c01ec03d0dae06cc0e680071436003c529810305aa00b471f917514be26dc51783eb14aa0c0c0088079009a1e043b491591016308c1c284c10a9222c445a800111162b8c4f681df03ba46041148e4104ea0924357404d8022295452d8cb309f624c4497888911da2e1493e81dd1dae0f7437e817d07ea18d201ec1cd02060b54003802d007a297c05a88070c4e0e148b0917506f224a201ec10314aa003c52985b7036607340038a1b05aa00b452c8a2f0cce00f44f680c7136e0c0c008806114b64604a11807300f201340fe875f2586468203cc299027e02341c480d105be22cc092404d9a72211c44d804c80e7116422388f112ad01863a68220809b06cc0038a1b053200b452d8fa32302221c52b8bbb12e2447c0c08eac807b199c0d9800714360a6400082fd110e22c44a2916515b231e46929399023e45d42178d39136e226c0088fa2800f00b40308a05000e4934148804d007a0da452f800500ee01cc3c08079148229644e985031cce06cc17e8a2f136e004499c8a611fea1e543a58af72692043c4a5894d11e220b445b844703be07746c981f280f3013452a4073809a0da452f8077007a018407f403d87d2013492682b7000e00b402785670ac6006c1b483371ae203cc53080730a5600f405d80df194a3ae491a8ba5246a40cc03c8c98809f00b45fe404d805a0654002804d075a2902026c27f249a0adc003804f0abe013455a8c34809b294c0168195249a013c5d1855f020629840038061140a049c28f8a5913a64cc41278d2314ae1ae40268a5a824f49340818a6100c228141488007024e39ec4368ae30291049e016924d009e2e8c0308a050522001c35c810d900e274c9278b7e81ff001c07988071a322982079c007074209c2071c5851c69033676d820080f33d0c16d4073800e297c03b88070fee26845c28a5914b60fac67a404f86320652003c36914be00145208e3f000e01cc03c82af285e14ac066835d14a6147c0278a5f0802477c53080f301c643aa079c6fd1b0e3d7a071ca6108021d2c237810d0b21001e0398079055e50bc29580ff000e049c0b6835d1a2d01e60168e2101e601e402780e30f1a36cc0a68e3f2655043686a87f681e701e401683551bcd01e6016804f00e6076c6f382a500f23c0457581790ab101e60168073009e076c6f38e21021a055407985570ab20dc42af807881e7104c0d7802a80f3158c01680f31bce013c2a585fb090e0b3c03c4155805a) (ReplayFast.packedGroup 6 0xc5c26140df8aba13d206bc1ab009903462d38a52819316ac529404b9522333c0504005800a012a063c0051065030e0028576818300149ad40bf800a2cba05ac005270102be0028a76815b00142ba40a5800a2a3a050c0051529027e0028578812700145264087800a27e2042c0050f8901e600286d480ef00145404069800a1b3a030c0050da501660028059001e297202cc769030e1c8489f837b16de0dcc2579210801f002c52a800f14a6297c02bc7c9005b06644bf400b8ed20e0400583ab100a47cc02c8077005a21bc056402d80161da41c0880523e60164609802d0742015c07787f307ce013470e87cf00d2018203bc50d0ca2443c0ae406992763012030c97f162a390a02cc005005a002c8f9850d0ed20e0440283a100ae1ec407787f30da61e741188db1221e0ddc7628b1500960f9c030804c805b002c8f9850d0ed20e04402828b173a36c406b910e8017015c7dc876907021ecc3d880ef0ec200b40978ebd16e60bec00586f31c121bf4780837702122c5402c83f5009a1f3c4bf8bbb20b62a0c510800113e5016600282fb0fe615641f3806114b9002e3b4812f0ec23af45b982fb0c3600b402b8fb907021ecc077800f0fe63c740348db10e461ba478083770212124c47c8b150ab2002c02c81c680d3001417d8283001e1fcc9e8879f2742145490086430da62c542a98059866a0f9c02c80618f9e390c4bf4059800a04f454a40578ed2003c338871f00ae1bcc02c887b00c21d8409784e127a23c74900897680c31da402c838100c219c438f86f3064e454c40283bb276d016602c80618ed21c7c0dd86710de6003c1d0887b06c61d841d7877280b3018402c804d0ce21da438f86f300ae003c03486bd0ec231a41c28e1d276901a638f867100d1018633887690e3e1bcc02b800f00c21aec034c6a107de3332030c6710ed21c7c379805708e20dac33887690e3e1bcc238805900ae1af400e876118d24f440b786d926461e8c84f8219078e1a9405080c9276e153c06040598ce21da438f86f300ae003c270833b1e3a42d202bc71f09a9013e0028cab17621f2c04f40338a1e119a004c2ab07621f0c00482f9006605c412f835717b500ce3e1800915be00ca01ecae3066100ce01982ab07620d843e1800905f2003c02b803d03d2013a02bc7c30b1d013e15583b1244500ce00480330f8608b415583b105f2013c0e28267067634ea027c7c305560ec41b0800f007a04cc40640338f862b7a004c3b10556003c19c804f001e0aac1d8800904c600ca004cbdb04360094004404f87620aac007825304222cf452f82ab001e0ec41fb918705f601343e6897f170a065a026c00514b900f61a7836080671f0c83c402d879e08b2003c56505010016019802d000a0164422804f087601340e680790da2021452f80770066013c21d804d039a01e43688085005a001402c8845007a297c0348011000d00f6019804f087601340e680790da2021452f802d000a01644228a6100ae00f4502807714b629541f5816500c22962042c059059a001203cc02d16660012003c0071436296c52a875109f61fdc1cf89a3134a269c476896b126a111c7bb8f6480d326dc02681cd00660164002804f087600b4536826d0da10136016800500b2013478f8bbe809b028c016800500b22114027843b00d225ec0268a0513a603ac15183a703ca0ddc07f406980d200cc4e981eb265501a61bc8004806700b40028d4d00d200cc4e9406980b2013c21d8005185226da019c069036601e4019800f000a00b48c0800714c2286c1c583031c8225ba03cc02d000a35344e98059009e10ec0028c29136e1eb4019800f00b229840038a1b00d20e2c002802d108a02d452f807716f60bd2034c033016a297c002802d1a9a460402c8a05081e3112019c02d000a2efc02c8845016a297c03b8d4d2302013c0038a1b14a601a453080790f52295c52a83eb1e3e00cc4e9407980b20014196806914c2294c0168bbf108a02d452f8077009e10ec6148d4d2302001c50d8a5714aa0fac78f89d31c8236348cc82ef140a24f4655887700f203c463f829f0542026c41b81ad102610b45e7406980b2013c21d8005185200b44228d4d18b2037a02cc0a5000900ce4a49199127a32ac63f80f1288a00cc4c78999169a24d43fd81131ced00ce0038a1b1ab23d2c56487fb1556269c49a89ee800b001c50d802d000a003c02c80331ae201a40fc809080d30014007803300b200b46b880071436021403485d5012102160028059005a00cc6b8800f000e4b72034c00500b214ac027843b000e15548a18552806701a4019800500b2013c21d802d028e399c2af895a806700140348b6514be01dc4f6800f16ca297c5308059000e286c05789a1268a4cac2958007048200cc08a82e080d300140348059005a051c2968ba280d30014007806916ca297c5308007143627c403b80af04f501a60028b6514be003c5308007143601a498689ed015e2682034c00516ca297c3168076800b0014520804f0876021453080691c7e0cf406f406994a601a452f85b70c5a01dc027808514c245d4049808721e63162049c08514c2013c21d80de810b01a452980071436024c502808510f2297a042c0071436024c5028a5300d21814027843b005a02d471f8e6714b6201c27d808513a629646708b8f0177)))) (q (q (ReplayFast.packedGroup 6 0x514066805101220da450b89cd0f9213ec4c2896b1ce20a7c5118ca11f66404c14a4051814e03341408161028a07340b18eef06d21fdc3fc80510f9226144b580cf09f60a340eb40518f9226144b580511b2e0804667415594b60a8406b815516da281452c8ec7143505560b0815502890a860a2816102c5096e5b782bf0836096a14fc36900f230ba053ca5b019a0da49a081451c7e03340e680a71dde1f244c2897d12d62d3452a93710fee0a1c517416182c2296a057c23113462ec468480ae851b27a450b82930377199c07641638e4e06e20b0c0cd03761f220a2ca5b06f2295c1408163051a0b540668145012207347778e7b0f9234244bf898512fa25445718b4d1f7e36ac80988471046220447d8a5902c22f320b1ca57019a0a0471f8145012207343e4829f1c8227b4149816301d90a7e4f5897d169a404c7df8dab108e239469c889b130a2b8c4b5897f1b2e36543fb8bd31e824cec72e42958c162fc2146c369047d0a1e27d80ce8503033452a423f957208fa0ddc97d169a1d441184147a85a274a066cfaf0199034e4a78a22819b3ee453080d306f2296c3e489ed1cf6295c4be8b4d12fe2544066851f01c629640a381ba819b25fc72e80cd06d2288a0ddcca1051a18040dd40cd8dfe033213fc685057d038e2908a4081a73ebc0698e3f06d20de45308e7b13da3bbc50d87c9052625fc4be8e7d12a22d343fb80e314b108fe1a68a0481a717a41b48e3f025206e47d7823f0e862dbc0d58838816f181c05b8638811f215c555808f01a5018e03183d7058503f66ca88fe8043099c47f80fd05220a5c35b802084fb494c8a642778b661814290897f12fa261c0418b6111fa2d3449a82770a7a162c3438ee507aa304213dc65f0f9a25f45a6897f22ae25b473e8f03155509de2e2849e84eb1494291898515c625fc5dd88372142238475a8b23000509c664a8a7284db0a5c7f889010d1509a60c485210cc21f3c813897f052a0a5c5dd8b610eee1a2c1338ff0849f1d6c29087cf12fe26145dd8b6112a223fc4b68ae30eee099c12782971906310c4488f3715f5093e133824f0eee20da133c5210b7e49d2131c15d097d098632f811081cf039c0a7817084bf048c1e442538322094a066c97f130a25f45dd89511ace25ac5a68777019909660a7803a84a73ec43c5424f8a4210142dd424d834201e2066cca11f661d3c26381230199082e52d820b14b1092e5b6823084930a541e940bb94ae296405d818a848b3e6c0d542418cee121c3794239826e05e40b7c16f01ce36ca066c0cd160d08c63fb860514a908b60bc8ed102e104763d982af023a026e0df809a845705748c7406d82a61584125403f807e01b2057c7c9015d07be0a08b1683db07b40f786c9003508a609b86f8844b068430f832e844316f4375416f81c204ec705816e827704ec33b86f2839307245f0421f800247aa10ec269014d086e09b8b3e8403033c3fc413da2621032012c13d004a43ac10042178062184210ac96b169a033a108c6f3161604dc015420f8fee31cc31b420787220e4c36e4205851643d46e193968403052409981ff827a053406841f985d6195a067c60b0c121fd43c5822b048e358c067418d92fa2d3430285b7031907265b7837d06d22ee47db851326fa4a449d2833281db1d443e48d031cfa333c4c285230a4a133c3058ae301d9062e3e4915b215225fc4c28183031623f44a8896b09a6087a095c13f02521c3a053c0a7048a3092053c12b014e01345308a5f14b603dc52c412b8d8614bc20e81c9153a1d541b740a79002297c0ff804d014e296452d81850f9625fc0958cd4814f01340ff89ed14be08045028009014e07e44a740a7950e029c51142018522383a0ffc9ed03f607f6026830d136d07ee3618017000d07e61498a1a829305040a4802a83e71434271910f25b507c614182670f4507ae14182630f45078633681e083d3145468241e78d7a0a2c41341e18cde018a0ecc1cb03b1054614482831d8a00ac37181510ca9077e3e187b90ce619d40858f91038a026417c4155975e055461941dd82521fdc300817102da49820edc6751a91033612680cc838f19cc20b869e837b04a47a185590aaa107404f41bb88de03420dcc7f102aa2dba0d7c66103fe060c0db8840835703449fb817883532f6c19d81708327257c0c9418594b611cc52c40bb81762962076c43111c623a440b81b5104502a6333875d1689022604480ed0e82081a044c0a901121cd40c241a78d861a9a0ccd1150f91065e1b481bc832b0e9c3b7880a83231e1c251878a819f033c13b4113862a044a029c7c300a503de38080f681e319cc0784025804a15fa0c3c57b0c5506062bd853482f316b452941718b52294a0b7c92d14a505b62ee8a5282cb178452940e181c2294a073c0e714a505762428a5282ab178c529414f8c32294a0a6c61514a505262ed8a52828f176452941418bae294a09fc5d514a504f62478a528277124452941378912294a099d0d114a504a62958a52824f12d409d412585260642001c00322d904561a380a082270a8c12c410d9f5e0f8a085c3a7034d031615180c482130c7c2ef405b80b6024a083d1d1009901062ae804081731af405c40d99dfe0362081cb750ec503fe3e480a081e70e8c8f240f1a4e604da077c31517fd03b62b2826081d3) (q (ReplayFast.packedGroup 6 0x1f0c1ed92311d76271467c89be80a3014403189ed0092020c53d80670cbe0f9c73e408380a227b452a85c70f922e1c4bf898512fa020c5508ae3169a1c648ab8a3080cf171c15c882b2849018e520800b00a2018c54192f51715018e02889ed00c6200402c8e7b00ce508c110880100b202ec033c00b0a4229e454587cf0b6625fc5dd8b611ace1ddc13380670a79018e3e6897f16c22e1445280cd1e2602ec03180ae81771f344bf87ab0f5a02ea066c00b0f9a261c49a897d169a2614571897f114a2a6453c865f12da4554066827b11fe48e4305811701063ad47a385c9106d018e3d486650cc6095c03140cd80161f344bf87ad0f5602ec52f405180a2013205dcbbb16c22e144b688ff1e2644dc13640ad804620dc48388130a020fe4216844080a301445204095912e2e2a010c021136101a60708db102dd014652b89ed00d2004e024865f0f922e1c4bf898517762d8447780511ace004c517406993da02540568069009102be3e7897f12da0142056cf5d06b63c0460e409593da01240fe80698f9225fc4b6865f00a31f244bf8b851e262eec5c3941f106e3ad473e82971fe20aec89040498016297a010d06519cd002e0248faf06f201340058b8d0041002e02880491f720134034800b13a6295c02490c9001602b452489f514463d7404a40ad801638ec33087cf12fe2eec45289ed031209a4345868914320a4c13f40958a420a4c51f404986f2012402640679d2e3fc2024c021171a27b40108049015e1cc41b48095162a01a406b800b184a038c2d88b6f06f6125c25c80d3015a1aec3e7897f114a23fc4e98ebf058235b403381e1146d02b634f85ef0d4d029e4eb8a0914f629cc3468a1e809300845c6802100d2008404a80d701c601241b48059014d02561bc804d13da025409a8051012a2954057836900d2002c05683a7184a077c5b784b90bee06046aa40af801644fc2a08b6e815b3d740568a8d0bda26a452840ada48e3dac684409586d202b404a804d00a2002c5c689ed01c63d7473d87cf12fe256447f409580a20164024c3692682002e0058faf00a2002c39886bd21760a2c05d8bdd16dd002e0288049012a02bc39b80d7009a298450289ed00162e3414883e7147d02be028809500922dd453040958092014404a8379009a298450289ed10022e3402c8a411cf60442053cb15147d0256024805105160c745308c17074e367c085404980a202bc864809500a202bc3f981450e6e035c053804d162a295c5028a59143639ec4f689b707161f3c4bf897d114a23fc5a68abb1e0e464442f9039009203347518bc7155d033602488c517762e34520870512da148c09240af815a029c02687f302a9029e7dc8051171a0de436b8095009a02b40538a40815b01a40284095819a01340568051015e074c0348a4101c639ec1b48a5714b2286c517816b20ca02541bf89391df502be028804d019a02b403487f3015e2da49928905261102be0268051015e01a2056c05106d21c840b0874b015a06e20b0cfb90e420da414587a3056211c47fb92370f621ee433c80f306f60862056c04d1f720de40668161087634240568a4482c301340288fb90e420de4066816121762dbc28880ad145905863648d091465055652a93311a1105160a981c8819b2e34028c051009902ee3988c3b096a2ba2056cd0914e214844f88a33115e287c32f837f218a21b415e893e814f035c3e7827714e227c41308a08812b1f3c4be852120ca093a047c14b074a0f42034cc270371014e3e7898515c6023a028c37900430144010805300d23ebc1d387c30216202c95885e5032e01e2034c9ed00a63d743e6898515c625fc452845500d2023e13e8a5880d327b40298f5d0042179412d807880a701440108faf012a115409a87f307ce035c3e6897f114a383c06b813513da0da42278b151af5008602889ed0fe602ec7ae802100d239ec0298a1b0526023c02889ed00d2008402980ad14360a4c05d8e7b1eba029a056c06900a200843e183a710164ac457b8c1680d302ec0288021182e1f0c1d3880b09d21d2c4f68f5d10021fcc1538e3f0fa20f9c08487cf130a2b8c0348a71148e03344de4069815a00640348bd1085616643a440cd8b66314a05dc05100420e9c3e18095167a097480e81012016248c6234095982e1f0c1d3880b16060c741d38c170f86202c27487d11cae025478082f3223a404437c84af16dd029e05d817a80430144400802101ae27b4507829114fe197c05390c51495029e01080d700a227b4507829114fe197c0538a87100205ec1b486fd144a1f3c32f829112fe26144c488c512a223fc7518ae3035e11642948d25102e2cd49628344814f01443f98e3f011f0f9c5524021814e01440478fb91cf6035c4f688010fe61f3c4bf8bbb16c20f9c0108a40811f014406680d70f9625fc4be8abb130e24d406b89ed10021fcc1f38369162a03f452b8b61177628142d984f31de23a1405b8711011d033602889ed100229c450482611489029e06b89ed02f638fc1b48e7b162a029c05dc5e916de12ec5b888a511fe0b0428f8f8a814f014471f853713da200452a80a7087602ea053c051100238fc06b817b0dfa27b41058537146a062c743405194c20de452d8ab9028a0584028836908760a040538163148229644ac81ba80a30a040aa82d5014e) (ReplayFast.packedGroup 6 0x279200dc04d14c20594012801b009202bc3e5897f197205ac0f387cb12fa2d344c28ae3067e059c0f3814b01c205bc96c8c62815f0094024806902ca006c0b581e702d60cfc3e6898512fa2b8c5a681670ce21c7c6d980e1015e2c2c37986011d8a120c0f940af9b6600ec14183670e820eda034c0af148100960268a6102d6006c0b2802503ce0cfc0b840258ce21c7c03480250b3e05e4a178db30266039c0a0926082cb0594026417b82d227b2057c0af0f99006e0268a5500361f34520897f170a3fbc024417986ce08420b2ca1b13da0674024401b809a298400d809114aa05ac3e68a1b12fa2d340b281718f9a25f44c28ae3169a059e4e9831314b105960b2802081b725f45a680da82cb1814070c6710fee3d7c3a58b0b034a0d9c70840db96fa18142db83b48037006c4f64071836e080a028c707070e2b2200dc049051605ac35e801b02d2036c0428051083e105c870807114c205e40b8874102520382038c6bd0e3e2fbc0ed82ae80a3006c06d816b02d20a2c35e8ccd14c205c40388129013e01441c6855302da05e2038c6bd199a02140b4828b02e204a475c920d038e05e4038816d0ab102de6c485b7016e059a070c0e102c905e614586bd187505960b2822c818f05940b6802a80a31f344be8b4d12fe22945c2816b0d3e1a8c37e817d0fce16c4063805d1e862f9c5048a0d00a21d6c0ee40db94c205ac00d81690f9a25f45a6897f114a021435e841d199a0a2c0b880db0796067c34982650fee1d2c3d0851124c105c63e6805116d2092a06dc52f083a1af45ef86a30f7a1d040be828f02ca0b0c02e80da82d31f3406cc97f0002286a00dc28b02d61af40ce80d9073605e4006801b083a14bc11b87cd0796067c132817114c1006e006839b063a0a2c35e801b013e07d42c38169055e499435e85571bae1d04455911d0d3d0036155839b0d7a48340ed81c7055e2f04038911d270a1a7c006841f017105e635e9265199905c64be8b4d05560b543fd868704e2089c02885b1037a06a206cc2d505161af43e5897f130a25f40008ae3169a287c515915702e2288c338871f199a076c0e3841f17be0abc05c91dd01b236cc1df41719d62325412f8c8282df0d947624111822238120b5c0030099002e00581848097002c025400f8016003a004c00b0011058e00583dc82c3002c5fc4115801604520acc00b0d990206005808080b7002c02d4155801650320a2c00b17ed04d60059270825b002c6a9412580164d1a08dc00b2811045e00592cc8223002c4c9410b8016284a07fc00b13f5034600589c48177002c54840ad801629e2052c00b1479028600589e081270284043406b9076091c12888e500d5021e094813f01a1008609480208007000c52b40518c0a0142010c09324c1000e00580a50042000c53c80bb0f95008600180a5010e02b40108a74815b20043e5897f170a165c52d40a58016000c043880100b21f2c4bf8a5f170a508c6c4940714e5021e001808700161f2c4bf8b8507ba354a043c04913da29843e5897f00022e14789897d169a261457180030026455452a8d590536182c6d68086812705b43918238810f25f45a68c950ff6089c2db812914b2281450d806912fa2d3416a82270b620292001c0490006008452d40038006004c4f6804916e2021c121805928461e0432f88010c5a000452c8a2f1436024c03089b6810f016404340038006034a010d2950f95000e53080210006012400987cb12fe03fc094813f13da00040568a1a81ff197c3e5897f170a3c4c4be8b4d130a2b8c2a18abb019a27b48458a31021e183c5f28db30ff60e141458a1b140a0c7417883d0819b1f2c4be8b4d130a2b8c4bf8c01016b2e14789865f0a8650cc5188e77211102b603480a582f2028609b926081272eec590818312a211643bb8b8518fe315c0498985052e23bc05685c30fd9024e452897118d62e62030c06d24c1008602481590f95000e530800b0092024c4f6932b0026274c3e5897f130a25f45a68bbb15c6000466186fd0932286c0018061145e008409f80a480072eec0c48b4307ea50cc5c28f1311fa14dc21d80a121160a6c41b883b0c1e238446e87fb00063c9c08d812c814b039c0b78db302e21e7c0a68eae814304fc094855d0aa5024e1628048810f508c73d87cb200625fca0389da80ef1c4c2e08cd480a3261c49a897d169a25fc5c28d890b6e1bf410740218f9625fc5dd8b85207a3c4c845883b114a062483e8249057d004e0058013004201dc05a80a50016028404988010b7a197c386808718921f9c4ca893d121a2eac0f1800b0142200482880928043002c009802100a229145278e69100216dc02d405180a2295a035cf69058d0146009802100a2033406988010a4216f46048b851ace3c4c3f3806b0e1a29d2069c00b265503360058013004229e407f80bb92fe2e141ee40af889625fa028c00b13f627c481089f68043290452b800b00a2200429089ed002602bc06b8f5d061a0a9c00483a71cf64d8c02485bd0042054c49190e7050a1b8c09783830c8e1dea057c0490cbe02bc4f640838ff2048c018824704a21e2c35786b507be16f430840678062091c129405180164cac009c04d1482295c028801313d90146520805114ad018e109820480a3002c03180d705f627b47ae830d0d920a2c0288059074e))) (q (q (ReplayFast.packedGroup 6 0x233c65a8d830cd2206c41d87130fce12845a4400793da00140098001000e20042db83c31715001e00b83c314c200840488c57004a1d446678b5512fe2614148860b0c120e445c2896b012a2aac7d283a91591000600280130786000c33e800d039a001c40089ed000229d450489bb0f9601dc148897f130a25f44738095170a22945718abb1f4a008e41f883b159221fc011818f06da206a011c1b71b060b7c04684b28003001c4f68801039a001400983c3000619f42db80170f9a25fc4c28987170a229447e800115c624d46ac8fa51b1222742798713107e008c410883b159221fc47d886b140a0ecc1488d8311ce3ab40c7847d01aa0b0a00acd25015202da003c1cd000a004c1e1800d14c2001c78589f113ca26b44fb8bbd0f962d541c983910c1226144be89871a72211c4b58ae3169a218441888e5050e033c00a82c70c660b64055400794c20734002801314aa0f0c3e6897f170a06746ac80171f4a1f344be8b4d130a25ac3a88b55000e0ea41c88080802727b400281fd14aa004c08c8800802727b453080130122005c52a800505aa00960a387cb0ea22d544bf898512fa2ef45c2896b15c62d3430586091f4a35641d4806b17e1004e00281fd039a298400b8a55001a1f344be8b4d26e225fc5c28fa5033a0b546ac80078f9a25f45a69013130a2b8c4b58751199e0ea4305828715922fc44718251058d0016024800701460034009800500421fcc40089ed004a29d450489d7244e1f2c03b80bd05221324022897f130a25f404a88e712d6222c5718abb107e008c16f88d111d2047c46783970d6a00c46c98e650862012e21f878a804b001c00980a3004220042db93e8804300140068a61004227c47618a751412275c9138bbd0f962d5414880bd024626144be8391012a2b8c5a686b50a8e3c4403b883c8043001400680211e1627944fb89c9177a38cc5aa860b0c1225fc4c2839115562e144b58f770752511a010c021000a1f2c3a88b5512fe26144be8987177a2e144b58ae3169a24d430586091ab23e941d4806b0db90086002800d141e27743e58291036613244bf898512fa261c05e809507260e445c28ae3169a24d42a38cff1556010c5644013800e004c01083a70f860c7c00482ab230e04c458981c50f1a3892010c00713da3d740b44013800e38ec52a8a610f9a25fc5c28d590146001c00b8fa50f9a25f45a69013130e24d44c28ae312d61d4466783a90c16274c36e80231ce206c447484fb058d001e0248a55000e200400980d70231005e0068a5a800f004c06b8003039a00345308021026a03fc05680bb0096042c5aa87cb014a0a441c98391177a26144be86c3002e18244b58ae3169a001c55580cf1b0629043178ef101da19a440b402193da028c0098021001a298406b81cd004a3b0c53a8a0916aa1f2c148839112fe26144be8095170a25ac5a68fa50102125c93040819592206409e878a804b004c012934b14810096009800d14c2028c06b8003039a07ec52d87cd12fe2e146ac8fa50f9a261c49a897d169a26144b5875116aa333c1d48287040e2802010c00d14c2035c012802102362d5405d402581ae00344f289f71f42279a010c00d14c200847618a1f043e2822010cb15001a298406b8025033a1f34512897f130a25f44c3875116aa2e144b58b4d126a02541d48fa5040d004e19a800d004227b43e183a707b602bc00482ab154e492c5898bc10f1a00ec33b8811091a1bcc040941b0025020633b82af022100864f68a55009201b419f8081001a298416a81cd014602d43e4897d031a017c5a6874b1dde4dc401082551482171c11340b583f63c5c520404b801a02ec0568a610f92056408a804b130a08544be4081801a034a02fc97d169a4dc44c2896b0fee296c517828714a9008633892610e5205b420f8137061212fa00dcf8514810036010800d00362dd406b402180be006c00689ed00423d7402640218036035c17d83a700b2002414583d1022e041404080b90042384c24d405f809a003400d80d7074e016400489ed05f60c347ae828b022e020401080d1137e33e44de40218516305c10981770381003602689ed001a006c1868f5d136e0a2c00d80d717c2054c945805f0a1a1af400985610646196c78087a2801b01344f6801b061a26dc010801b1eba035c0068a4114aa3c5c024400d801a02be024806d81b21f22010c01b01ae004c53087c912fe01240108063a8462642010c7c912fe00043e482d51436008406d8a5480c3422c05a402f970a356414e402b8b6e291200dc04d0092038400d89ed00562004071802f0f9e49744bf402f80b22962015c16701c2006c4f68059100205ac044806314b200ac3e7898710c225f455d898515c625fc5178a05136e274c05482911a4a06cc4a782f500223a8c59c852917ae05fc556402b80c6059c0b580e1003627b40308b150ac236140178bed00da05445ce806100b22964400866723e62afc015823b04660434407812f0c8609ac2aa8871035a01740ab82c11152228c5718abb105e1acc19885290a4e13445028a1b2596041a031c16702d6006c4f6806303ce286c05789b680c70a2c35e8d85005e018a034c0691001059e024801b02cb039c400414b92fe2e146c48a5481cf046452a40e1809a012400d89ed00b200240b440af80020bda012c9ff033a) (ReplayFast.packedGroup 6 0x1f2c6698a5a80e3000420f80290ce21ca403d81cb008100de0a08027006d004e00083770002004c50d801700e2020c58b849702821f2c4bf898512fa2e144b5808d006f19c40338137006e3fa459f4037806e053489d80c8811b2d3452d8a41261a50647d29137011739dc00584c6810b00040d081a6810700040958129027e01b458b87cb083e25fc2ac8b850eaa44e403dc001114209343524071802e286c3e6897d17622d349b8838b140a01c4118800d1d8501c600080171436004c18a806d162e011c3388fe900ce04dc37986e7205237bc6f684b9271e0322023ca5b01ee03ec53940358002107c094816d0ab21d542a98bdf0dce117c131918e802f00040098349002e039c02380350f9625fc4be8b851576414c03d403580da00043e5897d169a25fc5b080e700fe480418a8741162e00d425c80bf0c021fdc3a5879d0d36453c02ec05d20a2290201ac001162e1d043e580e700fe48041a486e7006a01c44be8b4d12fe23f407180bf097e180423787f70b1616f4984403580e200049008315017e12fc24384e12516061c01a8099216101fe000837700020d2404180190d7648043a08b17064e07a420d828308ce333461640478026009600083770e822c5c20f85e703961dd42ac401b9762003452a401794361f2c4be801b004a18b400b403396321562012c001003602143e5897d169a004c50d90350e961d6c0128a590ce21c7c09d86f30dea49cc09b87bd026604a4373820d008d0096000801b00260d2450d807f0049006e00087cb12fa2d34009801b2402022c0368741162e00cc0a080bf0c0205340a787f7251600ec3a5828303e207ac135403380020d24041801900fe1aec9008741162e07a4193814108360a0c01984bf09be1dfa045c001240204a41bb813f0e822c5c20f86e7097e08ac2ac40878002019c58b401b8026020400d4083800203c41dc4081800204a41bb8741162e107c0b6855901821d54685407f8ce21914022407b8e721a3a038c5b1171501b61bb800080cf00a43388fe9026e485a023d3b705961082012c7cb12fa2d3447b8abb12fe2e140538d591b56455c55588671126014401285711419011658b8000805f000419481a1089a01fc7f48224804b25f455d897f118a2e145cd89cb008e0a641c5919106963a2c03840138092295c530806d0026019c3e5897d004a18b402240258f9625f45a6898515c625fc5c28f13004a00bc52a4013802601b60668a1a8027004c31680670f9625f4022ca1b002f0114502401380ce004c3e6897d169a40d44bf8b851e262614571875b002e00bc539406794ae019c530406b80020c5415183771b622c5c000812902da04dc0d580b105a5019e50d806701a600043e5897f170a3c4c4c28ae312fa2d340178a551b6e0c5401f828b148244dc4e9800112fa197c4bf9433170a3c4c41b82750139019e3e5897f019a25f45a68b851e262614571802f1b6e29540698001284604a409f81ff007e2c5c14181370076053c043404587160a645a68abb1be236bc5ac804480970004145920103de251c0184045824220f201fc00124020c5404780318dfa47bca114025824a2e2a011c4d1258900865c28f13005e275c2b88a08802f1b5c3e5897f12fa2aec5a688c5170a005c5388a0b11ee455c6d5829923220e2c55581b71d16224c1a140178a6e1f2c4bf8b851e2625f45a6898515c623145c587e9095200bc504891f01ea3582009c9ff1456287c510865f0f9625fc4c2897d170a2b8c5a68f130a8636b451885cd171500362db91988013508c3f44005856e0006000804c800736243f385bd1489000602489ed0006035c000806d000a000c06b806d00120c3400b8001001a26dc60482ab05aa2e148458fa516c203dc52c87c90ce210f43a8833f0c5a26144be896b15c62d343fb87f91dca183c5f88247032220dc1b2884d0106290424c807b0f790036006815480132004530800301ae01b400b82d500021f243a8897d00422dda001c9ed02f6000c33e801700020024022806b0f9625fc5c28fa500ee422c4528ac9119a20ec316833f002625f455d898515c6222c4b58a61140a0a446c188e71d5a253c0338a590f1a043c01181b3172e1ad41cb80311b2639940258024804720ec40d82911042215441f887f1592233442b818f00462f9c4c58f89007e38dc1cb406b801200040bd862d002e000c33e833f00261d2c3a6806794c229641d083cf0c2d011631680030cfa0cfc0098005800a2982012caab04de094a009c7cb12fe2e1484580771f4a25f45a6898515c6222c4b588a50ea22d5439d87f702462b2441f88cd155621fc89881b504a2004c357818f0f560afa004c80114c2005c3e5897d169a05ec19f80010c5a03dc3a887f70c0200940048a40804325f45a687510fee03dc4bf8b85067e18b40228021148101164be8b4d0ea21fdc300802581262962011c291004500265aa8751177a048c3e5897f170a3e944be8b4d130a2b8c4b58279226e00841c8883d0aa20022010c0211f4a09e489b8ac88043048c4668925042e0e52009c75116aa2ef430783950eb206c40338e65087e1ad2004c75122620202003c55d04390016153800880030124002800d00260f0c000800713e229d450489d7244e26ec3e58291008a02f4264897f130a25f404a8b8515c62aec16f808d0116)) (q (ReplayFast.packedGroup 6 0xc3c0cd403f809200040028007007e00c43e4897d169a25fc5c28a6100f24dc450d838b140a03c40369139114100fe000807d0aca2c5c20c84990aad001e0038a61000a08fa013c2d70001001e0248001000e00c458b80270027125c00287c912fe26144be8013170a25ac01b8a61011a286a003c00100622c5c1bb9091004e00140038755083e01ec37e90090091009e0058027007e013e502804b860e26da01fc001004e001453081cd00160bec01f803100da2c5c04f80430f922adc02f81351dde003403340438002424408e8755083e05d403d403f80020a8c013800514c2002c17d803102b61b0c0d080e9162e2fac6e8841b17e602141c286fd283226845c287e9022900c600280d2804f0014530823f000200140328a61039a009c10487c9009225fc02f8b851d863fbc6cb4027800a2984096805500910096085830701a10026050830f01a1001602480090096009c018800b00420024002802500ae01a2013c001000a013c004c0010062001400582fb0012387450a801f02a6009c1e88b17070a049c28981f8804f000415982830512010c0a49201017d00260008031000a002c17d920100da014401080270f9225fc4be8bbb170a2d340048063007e1d0458b87a302821d2c6be80be8013002c17d8051004a01a4012806b0011009e00582fb000a01fc0308063004d01a64ec830f1379018e02882830512010c0a483cd018500fe4bf8b85007e1fa2030c001027e04a42ae8df70aa50146000920102a62d2c02181ef0cad010e0a68258806300040058349008600c4028885b2786015e50d87c912fe26144be8b8515c62d340304051800200c4002804f8566012e1e28a408063000400283492012000414592010096053c0184043800a00041a4828b004f00fc804402193c60c3c4e3401b94060c1c4da40058036009c0218005001638743e482fb03860004094807d089a068c0638032800b002c50a8e1d0f9225f45a68abb130a2b8c4bf8a1b000a0c140108a0a8087000401381cd0692010c53080058f92001452a40438016013c4d8830713fd0016002897d169a455c4c3893512fe23145c2800b0146286c6ac88f71b5634e467f88b900860c4436e829907163a2a00dc01b0f91009e52a8057004e2982014c30f13a5009e0138081039d009e034800b0f9225fc4c2897d170a2b8c5a680270082286c028830f055a2762013c0690f92002c17d8063008a009c0148723026e01cc3d88e09045236cc632809700dd01ce000872300520a8c5898db3048249bc01c8001251604240778f45178101a652a8a6100020d2400582fb00aa01a43e48063008a009c0148723026e01cc3d88193242d01ce00082a301e601cc3b5926e80e7026c0398001054603cc04d815f01dd018e031897e80d3000408e8b1702da01a404f80c1048a08ba034c001162e05b408e828b0832156416881ed037e463c0ae81aa80ab00140e682d50016028c18888b911821f2443a897f12fa261c5c28b4d126a286c6d58d5902862f0c47b8d3880a7275c1828a08809f1f2442d897f130a25f45718b4d009e282418389ba809f2e146ac8dab00a20c1c0278a0a80a336ac5c28d59137a013e8ab83748083275c18789ba802725fc5c29053002500ce0198000807b285c50c8c0b144100ae2de802a802729440098a18801b2ec4530800d143e334c53a401399a6292a005c0490026002c034402f94060a6407e40118002054c19583a70226313a005c051007a0044009804f14b6286c00080411002281414c800b005e01e41bb823c80171f2c4bf89510016296466a8d9b0b02253a027c013007a01440278011000e0104029404f8002107430b81730f663b143874041800203ac5ec823500da0a9c0d68b170052107c2f38041009e26543f486fd03b201ea028c013007a004402a8a5b0f9625fc5c280951f4a200403b8bbb12fa2aec4c28a57000a2b8c4b5870d19ca2eac32685c3159220ec43e8a05258a014200ec0010ac201f41958153018a032c07c801c812b00443e5897f170a472c3f44055854e0252020c5e70a1e157402080550ca102562c987ca8127058c53a925514e100f601e80488123000420e807d0aca3de42ad8f010395022631f860710e501761e28a4a807b0594009402381d6008c5ec40038002200400f82a30f8603ac5ec8b130046000c37e942302621e3408481c505ca19e438e4023800201f417393f2802f09cc53a401594aa25fc5c281628023012400080230692004c02c8781002a005c5ba803d14b21f3c4c2897d1436222c5718abb145e02a44db8a051a4a041c4e98389036600440fb403d8026005c5ba802300b2200404480e30f9e25fc52c871b12e1005e000801500460d240098059007a286c52a87cf12fa2aec4bf8b851ab2296408389d3140a06cc00b403d80020d2402c82a3062a1f0c1d380eb07f606b421a87cf05ca26143a5803c802b00040098059002a0acc52c87cf0cce02444be40158002008c00980591002017400f8a0514b21f3c4bf898512fa261c50d8b8515c62aec49a829914aa28bc6ac801480bb00041958349100203ac60b833b0f9e0714059897f20522e545b0805c8123004c5ba880101c631ba041c97f170a000a028d1f905d9008e00980590589004e0098048802f1f2c4c28ae300a23e6401193488027298400980171436) (ReplayFast.packedGroup 5 0x9a00041b1800b000e000c01489b68007012400580070006002401f8005078a2002004c001000e001403a8801000600ac63040038002000c003800500160bec03e902923920004157809100fa2f6407580f1008a2f0420f8033095e0fcc0e28039086d000e0248001000e0014400800b0012000c03a803f0b7a003401a8d1319d10036000800b000e0024002800300ea00fc400805902c20662001c0050012028c003800d00221f244bf8b8500050036002800900b2004a004c001000e0014006801f003a001c002800d0016200402985b70f9225fc5c28c87001e0022006c0230001001e00288010016001c0068015004a0f1400d401580920004002800d002a002c17d81a1027220043e4897f170a005c1fa86a50dfa07443f3401781c642045204015802a0122008c005100200ac3e4805d0022016c689897f130e1c4c38a8017146a2e1449a84fb044644dc0444015800201940068007000a200401e87c901c625fc5c29053005d004e00288012846004604187c8801b0004003800b001a0824027400d800e00340088a04801b00340138008801b001c002800b00b20034012942320110046025800a801b012400280592846009c400814b0f91001e000800500160bec1518bd9000e00445e4800c80230004002800702061f0c00582fb074e0f6c0758bd906ee2c5c006909102b60754021918f03ca027c0479202801b012400280070002040c00682a7100500363e4897f170a024a003c0051002001c008800d0f9225fc5c2804900561faa006c00100220824004c0150f91001e00082a302021f0c58981950075001600980190016001c0238041001a00c4002802d001200843e4897f130a25f45c2896b169a3e9489b827919a6011401b941901164c32023c9d1061e26d2020c00b13620c3c4e6400d8f92000400582fb000a001c00c803100262adc03680090042003450d8087008d00fe21289d0806b283c18289dc8027001c00991c90015004e0248031008a00d400c8012806b000401880f1000a29840368b17092e296c3e480351436011c7f48cd3043500d6260800514c200643e4897f12fa2e145a6937120121fac38a8125071e39dc0728d59148900b64e0830f13b900660008007001600fc00c800906ee014458b802d006a000400285e7083e002c17d807900e217fc15785590eaa051480440358bce157428780df01ba3804328402d800201440058007007e2c5c20f8009008200d43e4802d025205b406040358f920004028800b000a001c01f802100820ddc58b8009005a286c01a8fe9008d0146003800b007e008400280090a0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438119 : (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) p2438119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h43 h44 h51 h52 h58 h59 h61 h64 h94 h96 h107 h115 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3254,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1025 u5 5),Z4065,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1705,Z2382⟩,⟨⟨(R Z468 u66 66),Z3501,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1196,Z4150,Z1196,Z1196⟩,Z1880,Z2548⟩,⟨⟨(R u70 Z668 70),Z3684,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1379,(R Z2035 u8 8),Z2755⟩,⟨⟨Z849,Z3860,Z849,Z849⟩,(R u94 Z1526 94),Z2281,Z2859⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3327,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1057,Z4083,Z1057,Z1057⟩,(R Z1741 u66 66),Z2424⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3551,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u57 Z1235 57),(R u6 Z1920 6),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3749,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1408 96),(R u57 Z2070 57),Z2781⟩,⟨⟨Z886,Z3882,Z886,Z886⟩,(R u96 Z1564 96),Z2315,Z2908⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3380,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,(R (R Z4113 u43 43) u107 107),Z1110,Z1110⟩,(R (R Z1820 u44 44) u52 52),Z2462⟩,⟨⟨Z574,Z3586,Z574,Z574⟩,(R (R Z1292 u30 30) u58 58),Z1958,Z2688⟩,⟨⟨Z752,Z3783,Z752,Z752⟩,Z1439,(R (R Z2141 u44 44) u58 58),Z2801⟩,⟨⟨Z929,Z4028,Z929,Z929⟩,(R u96 (R u94 Z1616 94) 96),Z2337,(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z425,Z3437,Z425,Z425⟩,⟨(R u71 Z1150 71),(R (R Z4131 u43 43) u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1843,(R u57 Z2493 57)⟩,⟨⟨Z616,Z3642,Z616,Z616⟩,(R Z1348 u59 59),(R u71 Z1999 71),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3817,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1480 u125 125),Z2262,Z2820⟩,⟨⟨Z978,Z4046,Z978,Z978⟩,Z1661,Z2362,(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3258 u125 125) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z4069,Z1034,Z1034⟩,(R Z1716 u2 2),Z2390⟩,⟨⟨Z474,Z3510,Z474,Z474⟩,⟨(R u96 Z1204 96),Z4159,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1886,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3707,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1389,Z2042,Z2761⟩,⟨⟨Z860,Z3864,Z860,Z860⟩,Z1546,Z2291,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3335,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4088,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1745 u66 66),(R Z2433 u107 107)⟩,⟨⟨(R Z551 u44 44),Z3568,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1252 121),(R u6 Z1925 6),(R u51 Z2607 51)⟩,⟨⟨(R u71 Z717 71),Z3756,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1412 96),(R u57 Z2083 57),Z2785⟩,⟨⟨(R Z896 u66 66),Z3886,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u96 Z1569 96),(R Z2325 u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3386,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1120 7),Z4118,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1825 u44 44) u52 52),Z2468⟩,⟨⟨Z578,Z3596,Z578,Z578⟩,(R u94 Z1300 94),(R u7 Z1968 7),Z2692⟩,⟨⟨Z772,Z3789,Z772,Z772⟩,(R (R Z1453 u30 30) u61 61),Z2150,Z2805⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4032,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,(R u96 (R u94 Z1624 94) 96),Z2342,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z437,Z3445,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4136,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1849,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z625,Z3651,Z625,Z625⟩,Z1365,(R u71 Z2004 71),Z2736⟩,⟨⟨(R u65 Z821 65),Z3828,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 (R u94 Z1511 94) 96),Z2266,Z2834⟩,⟨⟨Z987,Z4051,Z987,Z987⟩,(R u65 Z1679 65),Z2367,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3263 u125 125),Z161,Z161⟩,⟨Z1041,Z4074,Z1041,Z1041⟩,Z1722,(R Z2404 u43 43)⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z3517,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,⟨(R u57 Z1220 57),Z4163,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1895,Z2573⟩,⟨⟨(R u7 Z688 7),Z3713,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1396 u32 32),Z2049,Z2766⟩,⟨⟨Z872,Z3874,Z872,Z872⟩,Z1552,(R Z2302 u61 61),Z2891⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3351,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1089 70),Z4104,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1768 u3 3) u43 43),Z2439⟩,⟨⟨Z557,Z3574,Z557,Z557⟩,(R u121 Z1260 121),(R u70 Z1941 70),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u71 Z726 71),Z3760,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1416,(R u121 Z2107 121),Z2790⟩,⟨⟨(R u51 Z905 51),Z4018,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1573,Z2329,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3413,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),Z4122,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1831,(R Z2482 u128 128)⟩,⟨⟨Z596,Z3611,Z596,Z596⟩,(R u94 Z1312 94),(R u7 Z1977 7),(R Z2696 u115 115)⟩,⟨⟨(R u96 Z781 96),Z3803,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u94 Z1457 94),Z2161,(R u51 Z2811 51)⟩,⟨⟨Z953,Z4037,Z953,Z953⟩,(R (R u96 Z1638 96) u128 128),Z2348,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z451,Z3470,Z451,Z451⟩,⟨Z1176,Z4140,Z1176,Z1176⟩,Z1857,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z635 6),Z3658,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1370,Z2017,Z2745⟩,⟨⟨(R u65 Z830 65),Z3835,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u94 Z1516 94),(R Z2270 u107 107),Z2841⟩,⟨⟨Z1000,Z4055,Z1000,Z1000⟩,(R u65 Z1685 65),Z2372,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3320,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1051 u69 69),Z4079,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,Z2412⟩,⟨⟨Z512,Z3524,Z512,Z512⟩,⟨(R u57 Z1229 57),Z4167,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1909 6),Z2580⟩,⟨⟨(R u7 Z697 7),Z3737,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,(R Z2060 u72 72),Z2771⟩,⟨⟨Z878,Z3878,Z878,Z878⟩,(R Z1559 u32 32),Z2307,Z2898⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3373,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z4109,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R (R Z1798 u67 67) u107 107) u115 115),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z563,Z3581,Z563,Z563⟩,Z1272,(R u70 Z1949 70),Z2684⟩,⟨⟨(R u71 Z732 71),Z3775,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1420 96),Z2124,Z2794⟩,⟨⟨(R u51 Z916 51),Z4023,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1579,Z2333,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3425,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1142 71),(R (R Z4127 u43 43) u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1839,(R Z2486 u128 128)⟩,⟨⟨Z607,Z3632,Z607,Z607⟩,Z1339,(R u71 Z1991 71),Z2704⟩,⟨⟨(R u1 Z795 1),Z3810,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1465,(R Z2168 u122 122),Z2815⟩,⟨⟨Z962,Z4041,Z962,Z962⟩,(R u1 Z1650 1),Z2358,Z3098⟩⟩,⟨⟨⟨Z459,Z3486,Z459,Z459⟩,⟨Z1190,Z4145,Z1190,Z1190⟩,Z1869,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z651 6),Z3668,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1374,Z2025,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z837 65),Z3841,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 (R u94 Z1520 94) 96),(R Z2274 u107 107),(R Z2854 u115 115)⟩,⟨⟨Z1004,Z4060,Z1004,Z1004⟩,Z1696,Z2378,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3255,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1027 u5 5),Z4066,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,Z2384⟩,⟨⟨(R Z469 u66 66),Z3505,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u96 Z1198 96),Z4151,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1881,Z2551⟩,⟨⟨(R u70 Z670 70),Z3689,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1383,Z2038,Z2758⟩,⟨⟨Z854,Z3861,Z854,Z854⟩,(R u94 Z1532 94),Z2283,Z2862⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3328,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1060 6),Z4085,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1742 u66 66),(R Z2429 u107 107)⟩,⟨⟨Z527,Z3563,Z527,Z527⟩,(R u121 Z1246 121),(R u6 Z1921 6),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3750,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,(R u57 Z2072 57),Z2782⟩,⟨⟨Z889,Z3883,Z889,Z889⟩,(R u96 Z1565 96),Z2317,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3382,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1113 7),Z4114,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1822 u52 52),Z2463⟩,⟨⟨Z575,Z3589,Z575,Z575⟩,(R Z1293 u58 58),(R u7 Z1962 7),Z2689⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3784,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R (R Z1450 u30 30) u61 61),(R (R Z2143 u44 44) u58 58),Z2802⟩,⟨⟨Z935,Z4029,Z935,Z935⟩,(R u96 Z1618 96),Z2339,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z431,Z3439,Z431,Z431⟩,⟨(R u71 Z1152 71),Z4132,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1846,(R u57 Z2496 57)⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,Z1354,(R u71 Z2000 71),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3823,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 (R u94 Z1508 94) 96),Z2263,Z2821⟩,⟨⟨Z981,Z4047,Z981,Z981⟩,(R u65 Z1670 65),Z2363,(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3259 u125 125) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,Z4070,Z1035,Z1035⟩,(R Z1718 u2 2),Z2392⟩,⟨⟨Z477,Z3512,Z477,Z477⟩,⟨(R u96 Z1207 96),Z4160,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1889,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z677 70),Z3708,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,Z2043,Z2762⟩,⟨⟨Z863,Z3866,Z863,Z863⟩,Z1547,(R Z2297 u61 61),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3337,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,(R Z2434 u107 107)⟩,⟨⟨(R Z552 u44 44),Z3569,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1255 121),(R u70 Z1935 70),(R u51 Z2610 51)⟩,⟨⟨(R u71 Z720 71),Z3757,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1413 96),(R u121 Z2096 121),Z2786⟩,⟨⟨(R Z897 u66 66),Z4015,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u96 Z1570 96),(R Z2326 u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3388,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z4119,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1827,Z2470⟩,⟨⟨Z579,Z3606,Z579,Z579⟩,(R u94 Z1301 94),(R u7 Z1971 7),Z2693⟩,⟨⟨(R u96 Z775 96),Z3791,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1454 u61 61),Z2154,Z2806⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4033,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R u96 (R u94 Z1625 94) 96),Z2343,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z440,Z3446,Z440,Z440⟩,⟨Z1158,Z4137,Z1158,Z1158⟩,Z1850,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z627 u69 69),Z3652,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1366,Z2005,Z2738⟩,⟨⟨(R u65 Z824 65),Z3829,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u94 Z1512 94),Z2267,Z2835⟩,⟨⟨Z990,Z4052,Z990,Z990⟩,(R u65 Z1681 65),Z2368,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3317,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1043,Z4075,Z1043,Z1043⟩,Z1724,(R Z2408 u43 43)⟩,⟨⟨Z501,Z3519,Z501,Z501⟩,⟨(R u57 Z1223 57),Z4164,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1900 u69 69),Z2574⟩,⟨⟨(R u7 Z691 7),Z3715,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1400 u32 32),Z2051,Z2767⟩,⟨⟨Z873,Z3875,Z873,Z873⟩,Z1553,Z2303,Z2892⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3352,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4105,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1773,Z2444⟩,⟨⟨Z559,Z3575,Z559,Z559⟩,(R u121 Z1261 121),(R u70 Z1944 70),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3761,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1417,(R u121 Z2109 121),Z2791⟩,⟨⟨(R u51 Z907 51),Z4020,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1575,Z2330,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3415,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),(R (R Z4123 u43 43) u107 107),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1833,Z2483⟩,⟨⟨Z599,Z3613,Z599,Z599⟩,(R Z1319 u122 122),(R u7 Z1978 7),(R Z2697 u115 115)⟩,⟨⟨(R u96 Z784 96),Z3805,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u94 Z1459 94),(R Z2164 u122 122),(R u51 Z2812 51)⟩,⟨⟨Z954,(R (R Z4038 u43 43) u107 107),Z954,Z954⟩,(R u1 Z1644 1),Z2351,Z3086⟩⟩,⟨⟨⟨Z453,Z3472,Z453,Z453⟩,⟨(R (R Z1184 u8 8) u32 32),Z4142,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,Z1858,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z638 6),Z3661,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1371,Z2019,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3837,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u94 Z1517 94),(R Z2271 u107 107),Z2846⟩,⟨⟨Z1001,Z4056,Z1001,Z1001⟩,Z1687,Z2374,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3321,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z1053 u69 69),(R (R Z4080 u43 43) u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2416⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3545,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u57 Z1231 57),(R u6 Z1912 6),Z2583⟩,⟨⟨(R u7 Z700 7),Z3739,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,(R Z2061 u72 72),Z2776⟩,⟨⟨Z880,Z3879,Z880,Z880⟩,(R u96 Z1561 96),Z2309,Z2904⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3375,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4110,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z1799,(R Z2459 u64 64)⟩,⟨⟨Z566,Z3582,Z566,Z566⟩,Z1277,(R u70 Z1950 70),Z2685⟩,⟨⟨Z735,Z3776,Z735,Z735⟩,Z1421,Z2126,Z2796⟩,⟨⟨(R Z919 u3 3),Z4024,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1586,Z2334,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z417,Z3427,Z417,Z417⟩,⟨(R u71 Z1144 71),(R (R Z4128 u43 43) u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1840,(R Z2487 u128 128)⟩,⟨⟨Z610,Z3633,Z610,Z610⟩,(R Z1344 u59 59),(R u71 Z1993 71),Z2707⟩,⟨⟨(R u1 Z798 1),Z3811,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,(R Z2169 u122 122),(R u51 Z2817 51)⟩,⟨⟨(R Z973 u52 52),Z4043,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1653 1),Z2359,(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨Z460,Z3488,Z460,Z460⟩,⟨(R u96 Z1191 96),Z4146,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1874 u5 5),(R Z2537 u115 115)⟩,⟨⟨(R u70 Z661 70),Z3670,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,Z2028,(R Z2752 u125 125)⟩,⟨⟨Z840,Z3854,Z840,Z840⟩,(R u96 (R u94 Z1522 94) 96),Z2276,(R Z2855 u115 115)⟩,⟨⟨Z1013,Z4061,Z1013,Z1013⟩,Z1698,Z2379,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3256,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1031,(R (R Z4067 u43 43) u107 107),Z1031,Z1031⟩,Z1710,Z2385⟩,⟨⟨(R Z471 u66 66),Z3508,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u96 Z1200 96),Z4152,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1883,Z2560⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3690,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1384,Z2039,Z2759⟩,⟨⟨Z856,Z3862,Z856,Z856⟩,Z1534,Z2287,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3331,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4086,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1743 u66 66),(R Z2430 u107 107)⟩,⟨⟨Z529,Z3564,Z529,Z529⟩,(R u121 Z1249 121),(R u6 Z1923 6),(R Z2592 u122 122)⟩,⟨⟨Z709,Z3752,Z709,Z709⟩,Z1410,(R u57 Z2074 57),Z2783⟩,⟨⟨(R Z892 u66 66),Z3884,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u96 Z1566 96),Z2320,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3384,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1116 7),Z4115,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1823 u44 44) u52 52),Z2465⟩,⟨⟨Z576,Z3591,Z576,Z576⟩,(R (R Z1294 u30 30) u58 58),(R u7 Z1965 7),Z2690⟩,⟨⟨Z769,Z3786,Z769,Z769⟩,(R (R Z1451 u30 30) u61 61),Z2145,Z2803⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4030,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,(R u96 Z1619 96),Z2340,(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨⟨Z433,Z3441,Z433,Z433⟩,⟨(R u71 Z1153 71),Z4133,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1847,(R u57 Z2497 57)⟩,⟨⟨Z619,Z3645,Z619,Z619⟩,Z1355,(R u71 Z2002 71),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3826,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 (R u94 Z1509 94) 96),Z2264,(R u51 Z2823 51)⟩,⟨⟨Z984,Z4048,Z984,Z984⟩,(R u65 Z1673 65),Z2365,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z3260 u125 125) u128 128),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1037,Z4072,Z1037,Z1037⟩,Z1720,Z2396⟩,⟨⟨Z480,Z3514,Z480,Z480⟩,⟨(R Z1212 u72 72),Z4161,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1890,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3710,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1391,Z2045,Z2764⟩,⟨⟨(R Z866 u2 2),Z3868,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1549,(R Z2299 u61 61),Z2886⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3339,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),Z4102,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u51 Z1749 51),Z2435⟩,⟨⟨(R Z553 u44 44),Z3570,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1257 121),(R u70 Z1938 70),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3758,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1414 96),(R u121 Z2098 121),Z2787⟩,⟨⟨Z898,Z4016,Z898,Z898⟩,Z1571,(R Z2327 u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3390,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),Z4120,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1828,Z2472⟩,⟨⟨Z580,Z3608,Z580,Z580⟩,(R u94 Z1306 94),(R u7 Z1974 7),(R Z2694 u115 115)⟩,⟨⟨(R u96 Z777 96),Z3792,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u94 Z1455 94),Z2156,(R u51 Z2807 51)⟩,⟨⟨Z951,Z4034,Z951,Z951⟩,(R u96 (R u94 Z1627 94) 96),Z2345,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3463,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1163,Z4138,Z1163,Z1163⟩,Z1851,(R u57 Z2505 57)⟩,⟨⟨(R Z628 u69 69),Z3654,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1368,Z2011,Z2739⟩,⟨⟨(R u65 Z826 65),Z3830,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u94 Z1513 94),Z2268,Z2836⟩,⟨⟨Z998,(R (R Z4053 u43 43) u107 107),Z998,Z998⟩,(R u65 Z1682 65),Z2369,(R (R (R Z3183 u30 30) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3318,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1045,Z4076,Z1045,Z1045⟩,Z1725,Z2410⟩,⟨⟨Z503,Z3521,Z503,Z503⟩,⟨(R u57 Z1225 57),Z4165,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1901 u69 69),Z2577⟩,⟨⟨(R u7 Z694 7),Z3733,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1402 96),Z2054,Z2768⟩,⟨⟨Z875,Z3876,Z875,Z875⟩,(R Z1555 u32 32),Z2304,Z2895⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3359,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z4106,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R (R Z1796 u67 67) u107 107) u115 115),Z2450⟩,⟨⟨Z560,Z3577,Z560,Z560⟩,Z1263,(R u70 Z1946 70),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z729 71),Z3762,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1418 96),(R Z2112 u107 107),Z2792⟩,⟨⟨(R u51 Z911 51),Z4021,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1576,Z2331,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3417,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1130 7),(R (R Z4124 u43 43) u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1836,(R Z2484 u128 128)⟩,⟨⟨(R Z601 u5 5),Z3620,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,Z1979,(R Z2698 u115 115)⟩,⟨⟨(R Z787 u72 72),Z3806,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u94 Z1460 94),(R Z2166 u122 122),(R u51 Z2813 51)⟩,⟨⟨Z956,Z4039,Z956,Z956⟩,(R u1 Z1647 1),Z2356,Z3087⟩⟩,⟨⟨⟨Z454,Z3473,Z454,Z454⟩,⟨(R (R Z1187 u8 8) u32 32),Z4143,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,Z1860,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z642 6),Z3663,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1372,Z2022,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3839,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 (R u94 Z1518 94) 96),(R Z2272 u107 107),Z2847⟩,⟨⟨Z1002,Z4058,Z1002,Z1002⟩,Z1693,Z2376,Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3323,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1054 u69 69),Z4081,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1733,Z2418⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3546,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u57 Z1232 57),(R u6 Z1915 6),Z2586⟩,⟨⟨(R u7 Z701 7),Z3742,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1406 96),(R Z2063 u72 72),Z2777⟩,⟨⟨Z882,Z3880,Z882,Z882⟩,(R u96 Z1562 96),Z2311,(R Z2906 u128 128)⟩⟩,⟨⟨⟨Z368,Z3376,Z368,Z368⟩,⟨(R u70 Z1102 70),Z4111,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1800,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z569,Z3583,Z569,Z569⟩,Z1283,(R u70 Z1951 70),Z2686⟩,⟨⟨Z739,Z3778,Z739,Z739⟩,Z1425,(R (R Z2138 u44 44) u58 58),Z2797⟩,⟨⟨Z925,Z4025,Z925,Z925⟩,(R u96 (R u94 Z1614 94) 96),Z2335,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z421,Z3432,Z421,Z421⟩,⟨(R u71 Z1146 71),(R (R Z4129 u43 43) u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1841,Z2488⟩,⟨⟨Z612,Z3635,Z612,Z612⟩,(R Z1345 u59 59),(R u71 Z1994 71),Z2710⟩,⟨⟨(R u1 Z800 1),Z3813,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1468,Z2260,(R u51 Z2818 51)⟩,⟨⟨(R Z975 u52 52),Z4044,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1655 1),Z2360,(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨Z463,Z3491,Z463,Z463⟩,⟨Z1193,Z4148,Z1193,Z1193⟩,(R Z1875 u5 5),Z2541⟩,⟨⟨(R u70 Z664 70),Z3680,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1377,(R Z2033 u8 8),Z2753⟩,⟨⟨Z845,Z3858,Z845,Z845⟩,(R u96 (R u94 Z1523 94) 96),Z2278,(R Z2857 u115 115)⟩,⟨⟨Z1019,Z4062,Z1019,Z1019⟩,Z1701,Z2380,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3257,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z4068,Z1032,Z1032⟩,(R Z1715 u2 2),Z2386⟩,⟨⟨(R Z472 u66 66),Z3509,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1202,Z4158,Z1202,Z1202⟩,Z1884,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z674 70),Z3696,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1385,Z2040,Z2760⟩,⟨⟨Z858,Z3863,Z858,Z858⟩,Z1545,Z2289,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3333,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),Z4087,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1744 u66 66),(R Z2431 u107 107)⟩,⟨⟨(R Z550 u44 44),Z3566,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1251 121),(R u6 Z1924 6),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3754,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1411,(R u57 Z2081 57),Z2784⟩,⟨⟨(R Z894 u66 66),Z3885,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u96 Z1567 96),(R Z2323 u125 125),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3385,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4116,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1824 u44 44) u52 52),Z2466⟩,⟨⟨Z577,Z3593,Z577,Z577⟩,(R (R Z1295 u30 30) u58 58),(R u7 Z1967 7),Z2691⟩,⟨⟨(R u96 Z771 96),Z3787,(R u96 Z771 96),(R u96 Z771 96)⟩,(R (R Z1452 u30 30) u61 61),Z2147,Z2804⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4031,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,(R u96 Z1621 96),Z2341,Z3052⟩⟩,⟨⟨⟨Z434,Z3443,Z434,Z434⟩,⟨(R u71 Z1155 71),Z4135,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1848,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z622,Z3649,Z622,Z622⟩,Z1356,(R u71 Z2003 71),Z2729⟩,⟨⟨Z814,Z3827,Z814,Z814⟩,(R u96 (R u94 Z1510 94) 96),Z2265,(R u51 Z2824 51)⟩,⟨⟨Z986,Z4049,Z986,Z986⟩,(R u65 Z1676 65),Z2366,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3261 u125 125) u128 128),Z141,Z141⟩,⟨Z1039,Z4073,Z1039,Z1039⟩,Z1721,Z2398⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3515,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨Z1216,Z4162,Z1216,Z1216⟩,Z1892,Z2570⟩,⟨⟨Z686,Z3712,Z686,Z686⟩,Z1395,Z2048,Z2765⟩,⟨⟨(R Z868 u2 2),Z3873,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1550,(R Z2301 u61 61),Z2888⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3341,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1086 70),(R (R Z4103 u43 43) u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u51 Z1752 51),Z2437⟩,⟨⟨Z556,Z3572,Z556,Z556⟩,(R u121 Z1258 121),(R u70 Z1940 70),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3759,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1415,(R u121 Z2100 121),Z2788⟩,⟨⟨(R u51 Z902 51),Z4017,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1572,(R Z2328 u125 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3412,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z4121,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1830,Z2479⟩,⟨⟨Z590,Z3610,Z590,Z590⟩,(R u94 Z1307 94),(R u7 Z1976 7),(R Z2695 u115 115)⟩,⟨⟨Z778,Z3801,Z778,Z778⟩,(R u94 Z1456 94),Z2158,Z2808⟩,⟨⟨Z952,Z4036,Z952,Z952⟩,(R u96 Z1630 96),Z2346,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z450,Z3469,Z450,Z450⟩,⟨Z1170,Z4139,Z1170,Z1170⟩,Z1852,(R u57 Z2506 57)⟩,⟨⟨Z633,Z3656,Z633,Z633⟩,Z1369,Z2016,Z2742⟩,⟨⟨(R u65 Z828 65),Z3833,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u94 Z1514 94),Z2269,Z2840⟩,⟨⟨Z999,Z4054,Z999,Z999⟩,(R u65 Z1684 65),Z2371,(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3319,Z187,Z187⟩,⟨Z1048,Z4078,Z1048,Z1048⟩,Z1727,Z2411⟩,⟨⟨Z506,Z3522,Z506,Z506⟩,⟨(R u57 Z1226 57),Z4166,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,Z2579⟩,⟨⟨(R u7 Z695 7),Z3735,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,(R Z2059 u72 72),Z2770⟩,⟨⟨Z876,Z3877,Z876,Z876⟩,(R Z1558 u32 32),Z2306,Z2897⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3372,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4108,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R (R (R Z1797 u67 67) u107 107) u115 115),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z562,Z3579,Z562,Z562⟩,Z1269,(R u70 Z1947 70),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u71 Z730 71),Z3763,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1419 96),Z2117,Z2793⟩,⟨⟨(R u51 Z913 51),(R (R Z4022 u43 43) u107 107),(R u51 Z913 51),(R u51 Z913 51)⟩,Z1578,Z2332,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3424,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),(R (R Z4125 u43 43) u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1837,(R Z2485 u128 128)⟩,⟨⟨(R Z602 u5 5),Z3629,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1327,(R u71 Z1988 71),Z2700⟩,⟨⟨Z792,Z3808,Z792,Z792⟩,(R u94 Z1462 94),(R Z2167 u122 122),Z2814⟩,⟨⟨Z957,Z4040,Z957,Z957⟩,(R u1 Z1649 1),Z2357,Z3088⟩⟩,⟨⟨⟨Z457,Z3479,Z457,Z457⟩,⟨(R (R Z1189 u8 8) u32 32),Z4144,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,Z1866,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1373,Z2023,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z835 65),Z3840,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 (R u94 Z1519 94) 96),(R Z2273 u107 107),(R Z2853 u115 115)⟩,⟨⟨Z1003,Z4059,Z1003,Z1003⟩,Z1695,Z2377,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3325,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1055 u69 69),Z4082,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1736,Z2422⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3550,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u57 Z1234 57),(R u6 Z1918 6),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3746,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1407 96),Z2064,Z2780⟩,⟨⟨Z884,Z3881,Z884,Z884⟩,(R u96 Z1563 96),Z2313,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3378,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4112,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1806,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z571,Z3585,Z571,Z571⟩,(R (R Z1291 u30 30) u58 58),Z1952,Z2687⟩,⟨⟨Z746,Z3780,Z746,Z746⟩,Z1428,(R (R Z2140 u44 44) u58 58),Z2800⟩,⟨⟨Z926,Z4027,Z926,Z926⟩,(R u96 (R u94 Z1615 94) 96),Z2336,(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z424,Z3434,Z424,Z424⟩,⟨(R u71 Z1148 71),(R (R Z4130 u43 43) u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1842,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z613,Z3641,Z613,Z613⟩,(R Z1346 u59 59),(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3816,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1471,Z2261,(R u51 Z2819 51)⟩,⟨⟨(R Z976 u52 52),Z4045,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1656 1),Z2361,(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨Z466,Z3495,Z466,Z466⟩,⟨(R u96 Z1194 96),Z4149,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1879,Z2547⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3682,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1378,(R Z2034 u8 8),Z2754⟩,⟨⟨Z847,Z3859,Z847,Z847⟩,(R u94 Z1525 94),Z2280,(R Z2858 u115 115)⟩,⟨⟨Z1022,Z4063,Z1022,Z1022⟩,Z1704,Z2381,(R (R Z3237 u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438119 ok2438119)
