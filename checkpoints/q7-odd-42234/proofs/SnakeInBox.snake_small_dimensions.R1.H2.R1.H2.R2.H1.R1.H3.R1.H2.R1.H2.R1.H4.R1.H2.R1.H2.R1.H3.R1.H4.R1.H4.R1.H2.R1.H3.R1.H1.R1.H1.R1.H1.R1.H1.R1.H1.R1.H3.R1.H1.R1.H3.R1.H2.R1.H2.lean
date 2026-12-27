import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304358969585) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (lf 17248542897) (lf 140202833862815)) (node (node (lf 9961593105864873607174) (lf 3277089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 1712325) (lf 1603340847750594628)) (node (node (lf 2080579607) (lf 3391829) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 139653278580836) (lf 417827) (lf 417827)) (lf 62128917192783) (lf 1941613)) (node (node (lf 14832345237) (lf 3408255) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 123709622493337) (lf 140203773452463))) (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 12483436602) (lf 56628003282983) (lf 56628003282983)) (lf 6644342851) (lf 53332690051105)) (node (node (lf 1187977) (lf 3211569) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 14631256122) (lf 15906250925) (lf 15906250925)) (lf 129206509461699) (lf 1612349146650951718)) (node (node (lf 10330428896601853558792) (lf 3440993) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464594523139899412) (lf 5839151123) (lf 110016382146554406048989228)) (node (node (lf 12819112095) (lf 12080685108) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 120960977551514) (lf 16175177905))) (node (node (node (lf 1122439) (lf 3211529) (lf 1122439) (lf 1122439)) (node (lf 31339370061861) (lf 16107315312) (lf 31339370061861) (lf 31339370061861)) (lf 55531042086981) (lf 9445746397716005191888)) (node (node (lf 12013723795) (lf 3359035) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 16644735060) (lf 11879702699) (lf 11879702699)) (lf 13758980293) (lf 16712081637)) (node (node (lf 1269787) (lf 3359083) (lf 1269787) (lf 1269787)) (lf 1396149973103820838) (lf 990910679573102740) (lf 9298240007368016167084)) (node (node (lf 15100813469) (lf 16107044869) (lf 15100813469) (lf 15100813469)) (lf 12685058221) (lf 139103053766869) (lf 208915598770268))) (node (node (node (lf 1679505) (lf 3178773) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 128653061865496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687948871) (lf 106993846205060452603936802)) (node (node (lf 117108257235091) (lf 3227975) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914660876304) (lf 16107913328) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6375989323) (lf 13355938164705535475754)) (node (node (lf 1286173) (lf 3473779) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 122060287959238) (lf 69826438324271)) (node (node (lf 12013887651) (lf 12080701492) (lf 12013887651) (lf 12013887651)) (lf 11732696719070832476190) (lf 53332690001999) (lf 210015244632126)))) (node (node (node (node (lf 286739) (lf 17249067249) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 2031751) (lf 125905692598437) (lf 125905692598437)) (lf 17248526513) (lf 140202699612367)) (node (node (lf 1302663) (lf 3162407) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 117659824472116) (lf 7315234859) (lf 7315234859)) (lf 1777801) (lf 1603340847750348836)) (node (node (lf 5838725143) (lf 3539285) (lf 5838725143) (lf 5838725143)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (lf 15101206735) (lf 68726792478821)) (node (node (lf 2214846491) (lf 3539327) (lf 2214846491) (lf 2214846491)) (lf 105015911276715) (lf 16711950553) (lf 9372026984762365821102))) (node (node (node (lf 172037) (lf 3227907) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 14362484822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570650179) (lf 12986944728738600452128)) (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 128655343566906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053955576194228418) (lf 16040911047)) (node (node (lf 101715094462613) (lf 3375461) (lf 101715094462613) (lf 101715094462613)) (lf 103915996995733) (lf 51132995624981) (lf 132507057873069)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 68725987057749) (lf 811091))) (node (node (node (lf 9739988966106397196292) (lf 3244301) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920724719606218129416) (lf 16912621692) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14295802051) (lf 9445746397715736690848)) (node (node (lf 29138736029715) (lf 3178813) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 123159664394326) (lf 11745452199) (lf 11745452199)) (lf 14832771277) (lf 16711983273)) (node (node (lf 1270046982769180699) (lf 3309933) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1396149972701069334) (lf 990910679573102740) (lf 9298240007367613317292)) (node (node (lf 2617548835) (lf 16912449541) (lf 2617548835) (lf 2617548835)) (lf 16980091037) (lf 123709890928845) (lf 1711436585126035516))) (node (node (node (lf 1417373) (lf 3227927) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 139648178307096) (lf 129204361732267) (lf 129204361732267)) (lf 14430036163) (lf 15369789603)) (node (node (lf 99516339658901) (lf 3244363) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702697) (lf 125359358771296) (lf 11879702697) (lf 11879702697)) (lf 7449862223) (lf 131407546245323)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (lf 1116994424494424216) (lf 122060220711062) (lf 140203907735787)) (node (node (lf 29139809902627) (lf 14228185172) (lf 29139809902627) (lf 29139809902627)) (lf 17114325167) (lf 69825498701855) (lf 141304358887647)))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 17046757502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1153025970829459616) (lf 9371954918371161194702)) (node (node (lf 1695903) (lf 3522857) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 126455917625396) (lf 7315234853) (lf 7315234853)) (lf 1486230763086635074) (lf 15369543845)) (node (node (lf 118208171532435) (lf 3473751) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 138554169589866) (lf 12550824083) (lf 12550824083)) (lf 16174948557) (lf 68726792478765)) (node (node (lf 2080595991) (lf 1187845) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 9150593986187843240088) (lf 1657386792662171728))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 783718705347707014) (lf 15033573472) (lf 783718705347707014) (lf 783718705347707014)) (lf 13624729795) (lf 123710025212113)) (node (node (lf 5570207763) (lf 3522869) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 7315497035) (lf 1892581)) (node (node (lf 119307817394325) (lf 3506533) (lf 119307817394325) (lf 119307817394325)) (lf 828761849185206420) (lf 1531274456545771540) (lf 139104127639757)) (node (node (lf 8191210140627843104918) (lf 1785989) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107373) (lf 68725718556749) (lf 1859763))) (node (node (node (lf 237585) (lf 3162383) (lf 237585) (lf 237585)) (node (lf 12416524453) (lf 98966247473176) (lf 12416524453) (lf 12416524453)) (lf 125908377182403) (lf 7181475939)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 131955757547606) (lf 16040452263) (lf 16040452263)) (lf 15906611405) (lf 1974441)) (node (node (lf 120407060603027) (lf 3408241) (lf 120407060603027) (lf 120407060603027)) (lf 3825541145) (lf 47834326425623) (lf 62129856929839)) (node (node (lf 6644129827) (lf 1187847) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 139103322218653) (lf 140754468831420))) (node (node (node (lf 253969) (lf 3490073) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 117659019165736) (lf 102816082649251) (lf 102816082649251)) (lf 15503909063) (lf 15772442819)) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686377) (lf 16644833376) (lf 16174686377) (lf 16174686377)) (lf 13893198023) (lf 131407411962027)) (node (node (lf 10805813403) (lf 3391869) (lf 10805813403) (lf 10805813403)) (lf 34638576115755) (lf 15101272279) (lf 140203907735759)) (node (node (lf 55528357437477) (lf 1785991) (lf 55528357437477) (lf 55528357437477)) (lf 1144019321196232862) (lf 123710025195735) (lf 140754603065534)))) (node (node (node (node (lf 1335431) (lf 17249018097) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 11275477032) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 9371954918370892693662)) (node (node (lf 139273) (lf 3260715) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 138550545711156) (lf 12684992683) (lf 12684992683)) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 963857191810515078) (lf 3277151) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 29140480991253) (lf 139654083887216) (lf 29140480991253) (lf 29140480991253)) (lf 5839167571) (lf 68727060930637)) (node (node (lf 6375596055) (lf 10201636888) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 122610245001371) (lf 16175194349))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 123710025113761)) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 125358553464916) (lf 7449468971) (lf 7449468971)) (lf 6241755205) (lf 16175128745)) (node (node (lf 7969822190145161576596) (lf 3424615) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228325399) (lf 121510599237829) (lf 139104396091565)) (node (node (lf 10625473221738958618640) (lf 15301910628) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665309) (lf 123709890977997) (lf 16711884985))) (node (node (node (lf 630813) (lf 3293455) (lf 630813) (lf 630813)) (node (lf 58827831877675) (lf 14630977560) (lf 58827831877675) (lf 58827831877675)) (lf 125908377247941) (lf 6913024067)) (node (node (lf 83417800140907063963435012) (lf 3227973) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 15034171488) (lf 62125695688745) (lf 62125695688745)) (lf 5436465223) (lf 61030211084331)) (node (node (lf 120409073901723) (lf 3506545) (lf 120409073901723) (lf 120409073901723)) (lf 12416622745) (lf 1540278906820018198) (lf 69826572574799)) (node (node (lf 15235063971) (lf 10201653272) (lf 15235063971) (lf 15235063971)) (lf 69823216705583) (lf 9298167940976811278492) (lf 1153060608667254972))) (node (node (node (lf 647175) (lf 3244315) (lf 647175) (lf 647175)) (node (lf 837765199746654370) (lf 126455112319016) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489704943750) (lf 59930162520133)) (node (node (lf 7822230220957885309060) (lf 3227987) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857203) (lf 128658162139236) (lf 3959857203) (lf 3959857203)) (lf 16040714439) (lf 1071986469458690218)) (node (node (lf 10805813397) (lf 3506557) (lf 10805813397) (lf 10805813397)) (lf 11584825526706189451290) (lf 14564384921) (lf 131407411994799)) (node (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819308721) (lf 123710025162959) (lf 141304359002361))))) (node (node (node (node (node (lf 155655) (lf 141304358969569) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 16107044871) (lf 125905692565667) (lf 125905692565667)) (lf 17248542881) (lf 122610245099727)) (node (node (lf 1302673) (lf 3391779) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 139649252048936) (lf 3288703019) (lf 3288703019)) (lf 1777861) (lf 1603340847750594596)) (node (node (lf 5838675991) (lf 3424597) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 128658296356966) (lf 417811) (lf 417811)) (lf 62128917192781) (lf 62129722712165)) (node (node (lf 14832607389) (lf 3441023) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 16711885013) (lf 9372026984762366017742))) (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912548903) (lf 14227767313) (lf 6912548903) (lf 6912548903)) (lf 5033746499) (lf 53332689952801)) (node (node (lf 1319057) (lf 3244337) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 123157785346106) (lf 12684992677) (lf 12684992677)) (lf 129207314800843) (lf 13208364209366475784230)) (node (node (lf 10330428900450345598984) (lf 3490145) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608667668) (lf 12470386349580669698066) (lf 132507057873125)) (node (node (lf 14966595743) (lf 12482723845) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 122060489179290) (lf 17248952529))) (node (node (node (lf 1237127) (lf 3227913) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 2031633) (lf 26940786647049) (lf 26940786647049)) (lf 11953868503918561476612) (lf 8302034753247350751392)) (node (node (lf 12013756563) (lf 3391803) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 138552693194836) (lf 11879702695) (lf 11879702695)) (lf 14832738507) (lf 1974501)) (node (node (lf 32437539397651) (lf 3391851) (lf 32437539397651) (lf 32437539397651)) (lf 1396149973103820822) (lf 120960776315028) (lf 8855504637150434525356)) (node (node (lf 15100813465) (lf 16107217008) (lf 15100813465) (lf 15100813465)) (lf 12685058205) (lf 121510733455517) (lf 208915598770236))) (node (node (node (lf 1286277) (lf 3227925) (lf 1286277) (lf 1286277)) (node (lf 10994736874783114616866) (lf 131951596797976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027664488512300269574) (lf 15504023779)) (node (node (lf 99516339626131) (lf 3342663) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318524526761) (lf 2031834) (lf 97318524526761) (lf 97318524526761)) (lf 7449731147) (lf 13355929156955920744490)) (node (node (lf 1946378261) (lf 3506547) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 999917878962077846) (lf 69826438291535)) (node (node (lf 15235113123) (lf 12482723847) (lf 15235113123) (lf 15235113123)) (lf 12819325103) (lf 69825498701911) (lf 210015244501054)))) (node (node (node (node (lf 548883) (lf 17249067233) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 16912449543) (lf 125906229469349) (lf 125906229469349)) (lf 17248526497) (lf 140202699612319)) (node (node (lf 1433735) (lf 3227943) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 14631206964) (lf 3288703013) (lf 3288703013)) (lf 972891882010476680) (lf 15906676963)) (node (node (lf 84023517438318590189256710) (lf 3359063) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (lf 16174948559) (lf 59930565189709)) (node (node (lf 2214846487) (lf 1105925) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 15101272217) (lf 9372026984762097385646))) (node (node (node (lf 303109) (lf 3260675) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 1785873) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 1585320401457250336)) (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 5436448843) (lf 1071983720075411622)) (node (node (lf 101715094462601) (lf 3391845) (lf 101715094462601) (lf 101715094462601)) (lf 103915996881045) (lf 46734814781461) (lf 139104127639781)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 11658617006051033448476) (lf 53332555767837) (lf 811059))) (node (node (node (lf 9740061023700435124228) (lf 3260685) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11342766245) (lf 17046683665) (lf 11342766245) (lf 11342766245)) (lf 15369543875) (lf 9445746396616225063072)) (node (node (lf 46730922074131) (lf 3277117) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 125358687682646) (lf 12819226795) (lf 12819226795)) (lf 15906513101) (lf 1876137)) (node (node (lf 102815008792731) (lf 3342701) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 1761367) (lf 1957999)) (node (node (lf 2885984291) (lf 16912523388) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 139103322218709) (lf 141304224653533))) (node (node (node (lf 1679517) (lf 3277079) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 98967321215016) (lf 102815948431523) (lf 102815948431523)) (lf 15503777987) (lf 15772475619)) (node (node (lf 117108525703317) (lf 3260747) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686383) (lf 126458870415456) (lf 16174686383) (lf 16174686383)) (lf 14027448523) (lf 131407546245291)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 14564384981) (lf 132507192090831)) (node (node (lf 55528088969251) (lf 14362001415) (lf 55528088969251) (lf 55528088969251)) (lf 17114325151) (lf 69825364418639) (lf 141304358756543)))) (node (node (node (node (lf 1335429) (lf 17249050865) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 10200743953) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1153025970829394080) (lf 8265145767599913156766)) (node (node (lf 1695919) (lf 3162411) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 128654940913716) (lf 7315365933) (lf 7315365933)) (lf 113813212455107) (lf 130307497435301)) (node (node (lf 711652314142883974) (lf 3490135) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 837768498751226002) (lf 139653681234026) (lf 837768498751226002) (lf 837768498751226002)) (lf 132506252353741) (lf 68727060930661)) (node (node (lf 4228112411) (lf 1089553) (lf 4228112411) (lf 4228112411)) (lf 855787295844221082) (lf 122610379350219) (lf 1657386792662171696))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 1035920284480454790) (lf 15301640209) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15235342531) (lf 141302345490653)) (node (node (lf 1812127763) (lf 3359031) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 117661971955796) (lf 7449485359) (lf 7449485359)) (lf 5436448837) (lf 15504023721)) (node (node (lf 119309428007061) (lf 3539301) (lf 119309428007061) (lf 119309428007061)) (lf 846776247694688404) (lf 1531270608053633044) (lf 139104127639725)) (node (node (lf 1318945) (lf 15033171973) (lf 1318945) (lf 1318945)) (lf 12685107357) (lf 68725718556701) (lf 1851570))) (node (node (node (lf 368657) (lf 3211535) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 102264782405656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14295867589) (lf 6778806339)) (node (node (lf 46731190542357) (lf 3547567) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 16644751446) (lf 16040583343) (lf 16040583343)) (lf 8707854109071898132676) (lf 2039977)) (node (node (lf 120409073885339) (lf 3441009) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 1540282755446358086) (lf 69826572574823)) (node (node (lf 87650737709102135901454371) (lf 1105937) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 139103053717709) (lf 140754468700348))) (node (node (node (lf 385041) (lf 3522841) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 14631108648) (lf 129204361715875) (lf 129204361715875)) (lf 118211393151171) (lf 15772442787)) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855234388183685070992) (lf 138553498501216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14966972619) (lf 131407411765419)) (node (node (lf 10537361557) (lf 3416479) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051498) (lf 136904298930391) (lf 140203907735727)) (node (node (lf 55528894308389) (lf 15033171975) (lf 55528894308389) (lf 55528894308389)) (lf 12819341497) (lf 123710025195727) (lf 140754602934462)))) (node (node (node (node (lf 1597575) (lf 17249018081) (lf 1597575) (lf 1597575)) (node (lf 2751782947) (lf 12080021521) (lf 2751782947) (lf 2751782947)) (lf 4765294659) (lf 9371950412022486253726)) (node (node (lf 270353) (lf 3309867) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 139650057355316) (lf 15906218155) (lf 15906218155)) (lf 129206375243971) (lf 1612349146651181126)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782372) (lf 16913465468) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5704933443) (lf 68727060930605)) (node (node (lf 6375858207) (lf 11274616837) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 122060556427466) (lf 17248952559))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 15704342545) (lf 26940786663461) (lf 26940786663461)) (lf 46734412128323) (lf 141302345490593)) (node (node (lf 10403094675) (lf 3506487) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 126458065109076) (lf 4228243495) (lf 4228243495)) (lf 7315497029) (lf 2040039)) (node (node (lf 7969822186296669536392) (lf 3457383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228276263) (lf 121510599237781) (lf 139104127590605)) (node (node (lf 10805829785) (lf 15435874309) (lf 10805829785) (lf 10805829785)) (lf 139100906021045) (lf 139103322218715) (lf 140754200232120))) (node (node (node (lf 9887797121271134814212) (lf 3326223) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827026554915) (lf 123155503644696) (lf 58827026554915) (lf 58827026554915)) (lf 8412670172895966150788) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 3342661) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695672361) (lf 15302606948) (lf 62125695672361) (lf 62125695672361)) (lf 6376005711) (lf 59930565173291)) (node (node (lf 120409073868947) (lf 3359091) (lf 120409073868947) (lf 120409073868947)) (lf 16711622837) (lf 1540282755446259734) (lf 69826572574767)) (node (node (lf 11476983971) (lf 11274616839) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 9298154428528259072156) (lf 2089087))) (node (node (node (lf 385055) (lf 3277083) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 128654135607336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630405) (lf 59930162520101)) (node (node (lf 1237015) (lf 3277139) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 131956697071716) (lf 3557187619) (lf 3557187619)) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 12684894365) (lf 3539325) (lf 12684894365) (lf 12684894365)) (lf 11584834533905444192282) (lf 136903762043033) (lf 140203773485263)) (node (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 12819308705) (lf 140202833862871) (lf 141304359002353))))) (node (node (node (node (node (lf 286727) (lf 17249067257) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 16107233392) (lf 125906229436579) (lf 125906229436579)) (lf 12685090977) (lf 140202699612375)) (node (node (lf 1433745) (lf 3457315) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 102266661453876) (lf 3020251173) (lf 3020251173)) (lf 1613961) (lf 1603336999258325028)) (node (node (lf 47830836371475) (lf 3473749) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959840803) (lf 131956831289446) (lf 3959840803) (lf 3959840803)) (lf 12396644407632502292496) (lf 68727060930667)) (node (node (lf 8117414157133615939732) (lf 3473791) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 14564368537) (lf 9372026984762366017710))) (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 6912532515) (lf 14228267092) (lf 6912532515) (lf 6912532515)) (lf 5570617411) (lf 1585320401457348688)) (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 125356808634426) (lf 15906218149) (lf 15906218149)) (lf 129207314768067) (lf 16040911075)) (node (node (lf 10330428900450345582600) (lf 3514795) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916265447603) (lf 1744981) (lf 139104396091627)) (node (node (lf 10671579287) (lf 12483338298) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 1810525) (lf 17248952497))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145828) (lf 2031761) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11953940561512599404548) (lf 9445746397716005191840)) (node (node (lf 801725406134829203) (lf 3440955) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819243183) (lf 139652204838996) (lf 12819243183) (lf 12819243183)) (lf 15906480331) (lf 16175112361)) (node (node (lf 32437673615379) (lf 3441003) (lf 32437673615379) (lf 32437673615379)) (lf 1396146674166186006) (lf 118761551593620) (lf 9298240007368015970476)) (node (node (lf 8264866511433774596240) (lf 2031621) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16980091061) (lf 139103053766861) (lf 208915598639164))) (node (node (node (lf 1417349) (lf 3277077) (lf 1417349) (lf 1417349)) (node (lf 10994736881380318609451) (lf 16644243480) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12027736546106338197510) (lf 15772459235)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 16913219708) (lf 11879702701) (lf 11879702701)) (lf 6375989319) (lf 13355938164155175485482)) (node (node (lf 6241361947) (lf 3539315) (lf 6241361947) (lf 6241361947)) (lf 16711622825) (lf 122060287959190) (lf 69826438291503)) (node (node (lf 8338730055520019054755) (lf 12483354682) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819325087) (lf 53332690001951) (lf 1720444884026638398)))) (node (node (node (node (lf 548899) (lf 141304224751857) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 16912539772) (lf 125906229502117) (lf 125906229502117)) (lf 855787295642878112) (lf 140202699579599)) (node (node (lf 1695879) (lf 3408169) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 123157382692916) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 15369789637)) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 131957099724906) (lf 12148170899) (lf 12148170899)) (lf 132506252353743) (lf 59930565189677)) (node (node (lf 4228128799) (lf 1089543) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 136904298930329) (lf 1974385))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 1786001) (lf 127005338443943) (lf 127005338443943)) (lf 13624713411) (lf 1585320401323032608)) (node (node (lf 1812111379) (lf 3473717) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 16644522042) (lf 3288719403) (lf 3288719403)) (lf 5167996997) (lf 16175128805)) (node (node (lf 119309428007063) (lf 3424613) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163571364) (lf 51132995510293) (lf 130307900350669)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 11658900734477227884572) (lf 68725987057741) (lf 679987))) (node (node (node (lf 11342651529) (lf 3293453) (lf 11342651529) (lf 11342651529)) (node (lf 12416524455) (lf 17046839422) (lf 12416524455) (lf 12416524455)) (lf 117111747289283) (lf 1859683)) (node (node (lf 46731190509587) (lf 3309885) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (lf 14832738501) (lf 2040049)) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 3825639465) (lf 52232641470535) (lf 62129856929895)) (node (node (lf 6644080675) (lf 17046683653) (lf 6644080675) (lf 6644080675)) (lf 139100905971869) (lf 123709890928797) (lf 139104127525053))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 102265856147496) (lf 129204227498147) (lf 129204227498147)) (lf 14430101703) (lf 15504007363)) (node (node (lf 117110136316053) (lf 3293515) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686313) (lf 128657893703776) (lf 11879686313) (lf 11879686313)) (lf 14966989007) (lf 130307900137643)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 34638710399019) (lf 136903762043093) (lf 132507192090799)) (node (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 69825364418591) (lf 140203773386943)))) (node (node (node (node (lf 1597573) (lf 17249050849) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 10201735192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1153025970560958624) (lf 9371954918371161194654)) (node (node (lf 927837191354318982) (lf 3195179) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 131953475846196) (lf 11879686315) (lf 11879686315)) (lf 120410416455883) (lf 1062975421309026468)) (node (node (lf 963853893275631750) (lf 3539287) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1482805) (lf 16644964464) (lf 1482805) (lf 1482805)) (lf 16175079633) (lf 62129722662989)) (node (node (lf 6375596059) (lf 1187973) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 122610379350171) (lf 1657386792661942320))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 1035923583082487942) (lf 15302008932) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15235375299) (lf 123710025212065)) (node (node (lf 5570256915) (lf 3408183) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 14631469140) (lf 3154468903) (lf 3154468903)) (lf 6241787981) (lf 16712081639)) (node (node (lf 6789122479188201341064) (lf 3359079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 12544200348022960848916) (lf 139104396091621)) (node (node (lf 53328528793625) (lf 15033475168) (lf 53328528793625) (lf 53328528793625)) (lf 16980091067) (lf 12839366271999003951132) (lf 17249018073))) (node (node (node (lf 630801) (lf 3244303) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 116558433779736) (lf 1400875) (lf 1400875)) (lf 15369609413) (lf 6778806307)) (node (node (lf 46732801155093) (lf 3178821) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 138552827412566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1695823) (lf 1117024664420122792)) (node (node (lf 102815008776339) (lf 3457393) (lf 102815008776339) (lf 102815008776339)) (lf 1405154423310975000) (lf 12617996332616565440534) (lf 62129856897103)) (node (node (lf 11476967587) (lf 1187975) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 139103053717661) (lf 1153060608667254972))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 123156577386536) (lf 129205167055019) (lf 129205167055019)) (lf 127007486173379) (lf 8634112179769926238370)) (node (node (lf 7822230218758660702340) (lf 3342673) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 139653010145376) (lf 1466419) (lf 1466419)) (lf 16040714443) (lf 129207851638955)) (node (node (lf 12684861595) (lf 3441021) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051482) (lf 123709622509721) (lf 140203773485287)) (node (node (lf 55528894341157) (lf 15033491552) (lf 55528894341157) (lf 55528894341157)) (lf 12819341473) (lf 140202833862875) (lf 1153061708313116862)))) (node (node (node (node (lf 1335443) (lf 17248952545) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 12080783412) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 1843297)) (node (node (lf 401425) (lf 3326251) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 116560715481146) (lf 11879686309) (lf 11879686309)) (lf 129207314784459) (lf 1612349146651181094)) (node (node (lf 18143619768341) (lf 3375457) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608782356) (lf 17047683198) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5704933395) (lf 68726792429645)) (node (node (lf 10805829787) (lf 11275378728) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 122060556427418) (lf 16175194289))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 15704662122) (lf 31338833174565) (lf 31338833174565)) (lf 55530505150531) (lf 141302345474265)) (node (node (lf 12013707411) (lf 3522871) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 128657088397396) (lf 7449468967) (lf 7449468967)) (lf 7315628109) (lf 16711999657)) (node (node (lf 7969822190145161576584) (lf 3506535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228276247) (lf 121510330671253) (lf 139104127590573)) (node (node (lf 15100813471) (lf 15436128358) (lf 15100813471) (lf 15100813471)) (lf 139100906021037) (lf 123709890977949) (lf 2072701))) (node (node (node (lf 1286289) (lf 3391763) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 125354526933016) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 7181459523)) (node (node (lf 86321931657363) (lf 3162439) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215841098488869093392) (lf 15436824678) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7449747535) (lf 61030076801067)) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 12617996332616565440534) (lf 69826438324327)) (node (node (lf 12013854883) (lf 11275395112) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 9298167940976408625308) (lf 69826438225983))) (node (node (node (lf 647199) (lf 3178785) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 131952670539816) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1712327) (lf 55531981545509)) (node (node (lf 1677910035) (lf 3342675) (lf 1677910035) (lf 1677910035)) (node (lf 3557187603) (lf 16644866148) (lf 3557187603) (lf 3557187603)) (lf 8781650092566125297862) (lf 1062978719843958954)) (node (node (lf 14832378013) (lf 3359103) (lf 14832378013) (lf 14832378013)) (lf 105016045559987) (lf 15101272277) (lf 140203773485231)) (node (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (lf 17248542905) (lf 123710025162911) (lf 141304359002337))))) (node (node (node (node (node (lf 548871) (lf 141304358904033) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 2031623) (lf 99517413531813) (lf 99517413531813)) (lf 17248526521) (lf 122610245099679)) (node (node (lf 1695889) (lf 3227941) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 116560312827956) (lf 4094009387) (lf 4094009387)) (lf 1777873) (lf 13134568224772871192612)) (node (node (lf 5838659603) (lf 3490133) (lf 5838659603) (lf 5838659603)) (node (lf 3959840787) (lf 16644882534) (lf 3959840787) (lf 3959840787)) (lf 12396716465226540220432) (lf 62129722712109)) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 136903762026649) (lf 8855513644349823500462))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 6912598055) (lf 14362001425) (lf 6912598055) (lf 6912598055)) (lf 6644359235) (lf 1585320401457348640)) (node (node (lf 1712273) (lf 3375413) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 126456320278586) (lf 15906349229) (lf 15906349229)) (lf 981897982156300482) (lf 15504007367)) (node (node (lf 84122774184073) (lf 3195235) (lf 84122774184073) (lf 84122774184073)) (lf 101716973740181) (lf 51132995625029) (lf 132507057873101)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 53332555767885) (lf 9445818464107209818288))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 10920724715757726105608) (lf 16912449553) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 13758931139) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3522875) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 14631485526) (lf 16040468655) (lf 16040468655)) (lf 14027432133) (lf 2040037)) (node (node (lf 1270031589472165906) (lf 3457387) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1396149973103722518) (lf 120960574849172) (lf 9298226494919463764140)) (node (node (lf 1335331) (lf 2031749) (lf 1335331) (lf 1335331)) (lf 16980091053) (lf 139103053766813) (lf 1711436585126035516))) (node (node (node (lf 1679493) (lf 3211543) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 138548666662936) (lf 102816082665643) (lf 102816082665643)) (lf 13893165251) (lf 15369789635)) (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 17047437438) (lf 132503030849709) (lf 132503030849709)) (lf 7449731143) (lf 131407546245347)) (node (node (lf 2214830101) (lf 3252619) (lf 2214830101) (lf 2214830101)) (lf 16711622809) (lf 118761685827734) (lf 132507192090855)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 17114325179) (lf 69825498701903) (lf 1720444884026638398)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224751841) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 17046683655) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1153025970829459632) (lf 140202699579551)) (node (node (lf 1433759) (lf 3457321) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 125356405981236) (lf 4094009381) (lf 4094009381)) (lf 58829174300739) (lf 15906676933)) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 16644915306) (lf 12550824099) (lf 12550824099)) (lf 15101206733) (lf 68726792478797)) (node (node (lf 6375612447) (lf 1106053) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 16711884953) (lf 62129856946257))) (node (node (node (lf 1122437) (lf 3326211) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 15033171985) (lf 127005338427555) (lf 127005338427555)) (lf 15235326147) (lf 123710025212121)) (node (node (lf 3422724115) (lf 3506485) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 6241755211) (lf 16711999717)) (node (node (lf 101715631349909) (lf 3457381) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163571348) (lf 1531274456545771588) (lf 130307900350637)) (node (node (lf 14966841503) (lf 1785861) (lf 14966841503) (lf 14966841503)) (lf 12685107381) (lf 68725987057693) (lf 203416228479026))) (node (node (node (lf 6198790635083801870468) (lf 3326221) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879653541) (lf 92369177608216) (lf 11879653541) (lf 11879653541)) (lf 125907840311491) (lf 6913040483)) (node (node (lf 46732801122323) (lf 3277119) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 128657222615126) (lf 12819226791) (lf 12819226791)) (lf 15906480325) (lf 16712081577)) (node (node (lf 102814874558611) (lf 3375473) (lf 102814874558611) (lf 102814874558611)) (lf 3825639449) (lf 52232641470487) (lf 69826572574827)) (node (node (lf 2886000675) (lf 17046741118) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 139103322218701) (lf 140754468831452))) (node (node (node (lf 918828892453732484) (lf 3424537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 116559507521576) (lf 129205167038635) (lf 129205167038635)) (lf 15503843527) (lf 15504007331)) (node (node (lf 117110136348821) (lf 3342667) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686381) (lf 131956428636256) (lf 16174686381) (lf 16174686381)) (lf 16040730831) (lf 131407411962059)) (node (node (lf 6241624093) (lf 3375485) (lf 6241624093) (lf 6241624093)) (lf 33539064487979) (lf 119311441764505) (lf 140203907735783)) (node (node (lf 29140078370853) (lf 1785863) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 12913153249393488019486) (lf 140754603065566)))) (node (node (node (node (lf 1204359) (lf 141303956250849) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 11274616849) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1153024871049330848) (lf 9371954918371161129118)) (node (node (lf 1187857) (lf 3244331) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 16644472884) (lf 11611234469) (lf 11611234469)) (lf 129206509478091) (lf 1892455)) (node (node (lf 963857191877664902) (lf 3277149) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538661834789) (lf 138554572243056) (lf 33538661834789) (lf 33538661834789)) (lf 8855446076609906966672) (lf 62129722662957)) (node (node (lf 4228112407) (lf 10200743941) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 121510733373595) (lf 1657386792527724592))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 15435874321) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1017924579749298371) (lf 123710025179297)) (node (node (lf 82814444134824463330082835) (lf 3424567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 123159530176596) (lf 4228243499) (lf 4228243499)) (lf 7315529805) (lf 1974503)) (node (node (lf 7969714099905612644488) (lf 3408231) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825623063) (lf 1531274456545656852) (lf 139104396091597)) (node (node (lf 53328528777241) (lf 15301640197) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665325) (lf 123709890978005) (lf 17249018041))) (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (node (lf 32438613270563) (lf 117657945423896) (lf 32438613270563) (lf 32438613270563)) (lf 15369674949) (lf 7181492323)) (node (node (lf 46732801187861) (lf 3195205) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (lf 5436465227) (lf 1925227)) (node (node (lf 120407194820755) (lf 3482023) (lf 120407194820755) (lf 120407194820755)) (lf 12416622761) (lf 1540282755446358038) (lf 62129856897071)) (node (node (lf 12013838499) (lf 10200743943) (lf 12013838499) (lf 12013838499)) (lf 8523341883) (lf 8265136760400524181660) (lf 139104060407996))) (node (node (node (lf 253959) (lf 3195163) (lf 253959) (lf 253959)) (node (lf 129205167022243) (lf 125355600674856) (lf 129205167022243) (lf 129205167022243)) (lf 127008023044291) (lf 1876069)) (node (node (lf 7822230220957683957892) (lf 3195219) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 434227) (lf 126459138850916) (lf 434227) (lf 434227)) (lf 14966972615) (lf 1071986469458690250)) (node (node (lf 14832345243) (lf 3473789) (lf 14832345243) (lf 14832345243)) (lf 11584834534455803985946) (lf 16711885015) (lf 131407411994831)) (node (node (lf 88253503491431971867082756) (lf 15301640199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17248542909) (lf 123710025195679) (lf 140203706269886)))) (node (node (node (node (lf 1597587) (lf 9482770506747171700960) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 12482723857) (lf 3154452519) (lf 3154452519)) (lf 5570601027) (lf 53332690051153)) (node (node (lf 663569) (lf 3178801) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 117660227125306) (lf 12685025453) (lf 12685025453)) (lf 120410416439491) (lf 1612345298024710182)) (node (node (lf 10330428900450345598996) (lf 3408225) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363446580124630417428) (lf 139654889193596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5839151171) (lf 68726792429613)) (node (node (lf 10805829783) (lf 12080021509) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 999920078253801626) (lf 17248952557))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 31339370061863) (lf 16107044881) (lf 31339370061863) (lf 31339370061863)) (lf 55531042021443) (lf 123709890896033)) (node (node (lf 10403111059) (lf 3309881) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 131955623329876) (lf 7449600047) (lf 7449600047)) (lf 14027432139) (lf 1892521)) (node (node (lf 7969822190145161560200) (lf 3539303) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228177943) (lf 120960776315076) (lf 9298240007368016167116)) (node (node (lf 10805813401) (lf 15704563818) (lf 10805813401) (lf 10805813401)) (lf 139100906021021) (lf 121510733455565) (lf 68726792364093))) (node (node (node (lf 1417361) (lf 3522835) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 126454038577176) (lf 58827831861283) (lf 58827831861283)) (lf 56630687883331) (lf 7181459491)) (node (node (lf 99516071190675) (lf 3211591) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 15705260138) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5302214727) (lf 13355938164705535475786)) (node (node (lf 981871590655615122) (lf 3424627) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280873) (lf 122609976533143) (lf 69826438324303)) (node (node (lf 15235080355) (lf 12080021511) (lf 15235080355) (lf 15235080355)) (lf 8523341855) (lf 1826911) (lf 210015244632158))) (node (node (node (lf 647215) (lf 3211553) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 16644374568) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1777863) (lf 59930162274341)) (node (node (lf 47830433718291) (lf 3375445) (lf 47830433718291) (lf 47830433718291)) (node (lf 483379) (lf 138553766936676) (lf 483379) (lf 483379)) (lf 1712209) (lf 1071985919098699946)) (node (node (lf 12684861589) (lf 3383707) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 136904298930389) (lf 140203773452495)) (node (node (lf 125905424130211) (lf 15704342535) (lf 125905424130211) (lf 125905424130211)) (lf 12819243169) (lf 140202833862863) (lf 17249067261))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa2646c7ef0fe60fac5c94c8b899a116a644cc850e761cf46444739990a1ce439b8c8996ca01bc643c3c90fa532163e787d1078e2d92641c19f0356104a5b2c5c716c932062c5864898ff0f141974c7d88ae31ee2c28b2298f311c42b34c7784321aaa63ac3d7188d31ce22b8544976f20e4498433d86c21eea19cc9c5176e0ce419e499792521d4c41e897d0fcd0cf619e89970b1e31ae1a587ba98431f04454cbd512dd0ce64e28bb71032270440289cd06721aec4548c6b137522a636386bb11512ede4e28bb7067a265c605c3670b1e1eea5dbc9c5176e302c4028819139a27042f186c70d7626dc61089ba976f271407d8bb71355302e40d89b2976f2edc6054c7192fe24a25e0cbc10aa531be4b4890e98db25fc4854c45975e24a2605c6c70d7631146054c6b8ea624bc3f08837130931164dd8c45136d233e42b894d119d31a633287b298cf17043eb44dd89b6137219ec33d138931961848b66981300b40148c0898c70c241d7832c98bb0d5c178840c90b70204418885a905b215c41689190bdd0cf6081833c985b0e841ba4c218ea631545fccc590fbd2f5e3d886f8978f056c2d148a9937631544db433d867a1b4c1a8899a867b26ac2bb833c867f22ac1ba883511890cf619e89ab01f600ac0148c39133e0bdc5eb89cd178e0cfc18f88a9106622346054bd7935e18142b24bc79872267c17b802d0052009c6108bc7134e229c45488af107a20cc41c897d10da241c0928bd70a6e2fe44d9433d935615dc61683d1135603ec016802b0052009c40d8811103226cc4e489c118ba269c2d485371202240c4838833106a20e4436888d12ea22bc09287c50f8206cc1cd8713136e0cf420686c905ae09244cd433d805600a41ad899f067a0c7a62ec819138220144e68ba50ace11742ef847118ba26ea616c9ab01f6206c4088805103226cc4e489cd138200b40148c2d134e16a429b8903106a25d43e087130d8e26da616cba5177a177c23889bb0ea61f8c4c18835116e24e46164c6187761f5a622cc4518a9317e0ad839891230f143e9483b9076224262ec7530fbe260c41a8939176e1a82616cbbd08ba2edc6164c5b8ec61f7a62ccbd51251315e62987c498ab00b40158bd098631cdc6184c53964e22aa628cb271205313e3a98c4d8c9e1a6a625c64f0d3d312632787530d39311e2f187e2988b30cc4464c438efe1fba620c7df187f2f5448e4c3d859e025261dc45d0d35137626e87de919323241d64c0b8056009c3698c0a98730d6c3dd4c3792e622a261ac5f10ac92f1e0158029178e1eea610c02b00522e942ef87bb06b630844cf4c3392e624aa618c73900dd21c64928870977f2efc3f04c2f8bf61fca351c75d0d4530b61a087ab0d4530ae229853e976f2edc615487592d621d2615c9bb0da6088c4cd4c298fc613a43f04c278b4a0e6c3e94c2586120e4a43bc96d10ed308e3898baa98430c7c60fcc1b114d30763ac87de983720f44be87e298330eec1c9432b86561a5260bc02d0052305628c8532911f20dc4474c138c06304625185a2981f113429f4c0d8e7a01ba605c247133530262d4853690cf21dc4b68866980f177c3ef4c058ba61f3a601c97312e130065ea88a697ff15b43dd4bfd8bbe1f8a5fdcb45114d2fe631087e297ef0f9c59c4bf5906624da5f8c57317e12fce2ef856497e317ec2b24bef8c0e15a25f6c4a50b452fae2db859c916320ec4584be9878e01ba5f3c839120d2f9640887ba97c714cc5f0c92f12ae24125efc31f120e2f7649288ae97b725cc4804bd996e622b25ebc5650be226ba5eac97f12f92f4e302856897a3193c342488b92ce222a5e7c373118320f44604bcd8ffe1f3a5e5c02b00520c7a5e4c4711779209e040882710a52f1e1ad831f133d2f1639587d0978711842a984e90d35209e4138877028d2f064878bbf92d2260a470c96711c12ef62b5856697770f1420b4bb98ffe0f143e84bb788e215dc2b34899929a22625dac2f907420c6a5d9c2f7069a088c18f869f1763229c5d7c97f12692eb6266806e9757193c3414ba9900616343dd4ba78e321c6c02d4b8d89862e325d2c56d0ac92e8e1568260974310742568491088a2e7e472896b11a92e4e27c8b92973b1e0427c8094973709dc37f4b998ca21c0c3704b978ca21c2436f4b9592de25064bf894097270b4c04a4b918cde008a5c7c5570206296a5c6c4c50f9d2e2e1c2859c9713099c1ca4b878cde1eca5c2c109020e2df25c1c3410d3a2e0645c8b7f92ae24ea5bec225044e2cbe597800e96f7031c2984b7981821eca5bbc393035e16725bac15b0b392dce41b892e96e3040c1a14b6f84460d025b6c58f14b52dae26886f696d320cc454831c96cf19ac3d94b47801e07d45a34b658b8a01ba5b1c3bf167d2d86187831100452d7e37c86ff054e13140374b5d8af2159a5adc85316b3016c5abc827108d2d563a6869c96a7208c0678b519042003a5a7c671094a1bf25a6c6710ce6008a5a5c0d71693003c5a3c05b104225ac4224b4592fe22ca5a1c7f90fdd2d063fc87f0967f1ccc398806e967b128c59dc6090b352ce618483af07252cde1eb87e0966b11c42b04b3388ce2cc624f8436965f0204412896d10a52cb64138b2b90a60202594c7c1164f20d44ba4b25885e10b437b4b2381da1512590c031017605cc0ae808300dd) (ReplayFast.packedGroup 6 0x31c445940f980c2017407c8d210bf618142eb4d219a4234a66948a409a5b1bc41cc4d2b8af60cf2694c6cd1489348652685df1a41349e05380a100c2265424584391a3a1b1c49a8a3508b620f459289291a4b1c043404d21948a3484691c6bb147134863a987df130620d449c8d1d1489347e06a831e9a3b1b1c3698a351432193c66f4bf584461ebc34e8bf512b9346e1a08d11930620364b488b68c5f260c2edc969127103e6043808301f218bc30c40f980c2017407c85dd0bea176a07cc083010e18bc30985931a22177c07c8a45144a28a428c85a50146028404189d500ba265468e8d1b003a0c2c07b8a1d023204d44068a149a371ec451485a513aa265423f858f090610dc50a8d1b004534761b38a251452285468185191019346e28c830d143a20364858caa86ff244c49288ba81f31ecc3268083010e18bc30985951a22177c4ea8995101a28e41bf86670cd2008c5228a29144a146404189d500ba265468d836706b6045c07c80c49a371ffc05280a3082a105c1e883e7078a1b245108a1d1432088c1a682f91a33332c1a0895d12e622d21bfc7ff1452344405280a3146a291441b87b9082a105c3f687cd06fd256e41e895b0f5d345e00e801f0ce920363ff87b30c9a2894514851916ce198c5c88a35101a031407d86a50fe20f9c510855719963456486897312b92e464ea89950cda2e42317c62f1a232914043808300c2017468886330c321fe42ee4d119a221eea689c39b0f8934465148a250bbe16946888367142920e641c890719fd34461ad8ccf1439343e0f983229a1b117405380a10d8e122c51a84391a1707cc5e84d0988ba122a681c35b1439333e28c80d519fe242e48588fe886b340c18e437f810a017c3f887ef0fa21f3c21a837f04f20784664c1e30f6510d604380610df61be42c98435094d20de3a38a3d0ca220dc52487090d0624b441a89750b0616246678a24906f1d1c51e8651106e1a0c3818cbb8d9a290241bc6cd106d24be28c852e906f1ed402f867700c21d0c3e78cbb0b4a24bc41b8905125220f44ad87b9101a28f4328867700be265428c86d31956287466483310422341e0ec87b29a0b1d1c51e86510cee018402f85830b12289451887b50d9a29043a187030d0624bc41b890519fe16942d48cc497f72fec1a14d0398da229a680c74f0fbd2fe632887030e9e2fe4341490b907a242c67ec1030aad20364068ce5942a163c522480d99ca203467e8a4499ff14642984cfd947a19443a3858914622924341892d106a25d43e085a90b06289267dc805149933de0da862a901b19dc08d880d19ee2914030805f00ba26543fc87d10fa61d0c29d80f901e6007400f830d0f661ad433a4cf7945a046c4068cf719f6021c041806100ba26543e9853b01e6007c05d84a90b4618642bb8a4499f728b467cc5bb0fa533de4088a4499eb19443414ce5947a1c243818a491482204c6724ceb8952168a672c80d0e0228f438487d114912036522839b023619dc51e805d132a339467587010e06290440686b50a7603e4079832919e7007400f8cf18cea1eca677c97d107a33b6494868299d71d1c51e86510d0624a441e89350da61b3435d8a19148228e43a68cde99d31d7434d4ce78e9e3372672c747147a19445248709104625d441a892d0d0533762f187de99b32c9c4114747948a1d1c1b2835b143207cc50e4821903229023a3ca3d03ce19444108833126e291466c8a1903e6287433b80a50146018402f87b5082e0f1452487470d763372671c10314293386120879299bb29143da8a19104220cc4a88937147a194405380a51472337452087a70e96337e111869c99bb28e43848a190ca21d3434e8cdb84761e4a66cc0a50142094c10c86cf0d7a29045aa8a38964f2c9c4964cd787a20f5c20983b5144133563ae869c99a7147c5a84cd18bbe166a667ca31199b16a43e048219042291265ec2230d3d32e628d851d169124ae185830d00452116328870b08821a02410ccbd143207cc50e81eb03e22574495890103ce28f432888210f722114514857b0ada285451286810e021c2438587031492290440685a50a6e14bc28d8ccc908b28f44228a25147a194434087010e121c0c5248a4119722032422c6510a32332429980c70661208e38487c2904332f450c81eb03e225744808a3d0ca227444c880970aee28a42c185890b1e28945188a15088210fc28c8ccd0a6216ac02d88451046208400783030f5d33364e88991012e032c0698b48901b20343e74ccb85fe1eba664c2f50f5d331e1cd832c998b1f3c5244cc386822efc45b4cc18ca232fe3818680904b25b44124b5b836e047a44ecb5b010120c644e8491106223ba65ec6d3148912c637286e10962124265dca25197317045164cb781a20c7260ac0d5182932d63028a2c9967177c2ce4cb1908a016a657c5df0c8d32962ef8ca4995b0f9c2094cab8aee163c5148a1519531464653c0d50a612cb65968846994b166c5164ca381aa2f8e5f1868096a3208c5a84b299652240a650c0d50639327e3408c9d965224b264dcbd90d0523964b588e4980b10b4260845a8e6f204c64d8be90e6e301264dc7d30fa217546184c998f8a325e4b7883d12fa2cda64ac0c102252fa61e48be8991f323c649c5cf0e761f3a647cc0d191d32460e085d10c89323e3e787d10ba2)) (q (ReplayFast.packedGroup 6 0x14642f187531b06342421c86d30a5e28644838bb71a19240e6c0855290df1bd45168d570b82289407c85a512061fe43f983d1177628746b2886e92fb2e041a0491d83ce2eaa481cd5710221aec51c86cd148229343a98a2d1aae16ec51886f50bc616942e08a2517761f7c50e898312d2240c655490f8a32028c050898312fa25a44bf8903121e247429885570c4e0d6c063811d01f604d450a4d9f823a33fa6abcd57197536466108cdc9afb1c243e04d578d7628e407c8d570ea6356469dcd3b1499355e35d8a391492355c3638a350c9e1c4c6be8d0908721a04494897f126a34726beca490e261aec51c864f0b4a35be6a9869a9a13029c0508d089abf088c3504d578b0603e405380a300ba01846ab85dc9073035441c89789ab31d2c3a987ef1499355e2c48d9c96c325a44814971871e1eca496cb290a5d20ce3c8883312a122f65f08680916f25a4496486f8b1e285237aca29148a15dc37a483d92d221ba37ac0f9145a28a452286f50ac211742b285c1144a020c4ea808700c220445dd87bb143a0d9c1b28a150226325450c80d51b261ecc32686650cd628d451c81f317651bd637a8a4514520174030856d0ae6177237aca491452291407c805f00ba16942b280fb1b3e20f450e86f5117a28841e78d5b12ea25a445b8971149a2d841e88b91900a1fca5b0c2f706860d2c5a6c8050f7525c65108d5b12ea25a445b82f7014a028c04280830fb60f5c1f883430696103245eca2d01f228a42b28561014a028c4ca89d516c210c421585a30a8a0e141c58d4f08191bd62d28a2d148a292407c8a290aca20f44ca89d50dea04343d98b91169a28e451e86c7146a1c243e0897512d222f46ab8a4c917b291407c8d3b0fde1d2c6be46f5943a0bdc2b280fb010a020c02f899513aa021c0308a1502260d3c05f8d59149a1bd41a188b5117a25cc46989711312356c3e087c50fc22884380839b0e96350c6c88d6e8deb021c03086f49ab3159405f87b31b26168c377892b900a1fba41eca2d1b3e291407c8a290aca020c4ea808700c2169441e8d5f022632542a280bf125629343d98d930b461bbc69d87ee9257159405f808700c224ac37ac3d107ae1bd4510492b8ac224ac40c8c388deb350c1cc87b30dea168a495ca4908ba24ac3f0835b066235643488a349b3f03e452280a70146017403085dd1b3b206c324492b94821d4c6c68a3908ee24aa6cdc7131aa6313a59ac56b166905a60b486269b33195c3ae8cde9b2f20341a14d9591a622f26b7c7b30dee1be425281e11add364e00f80bf19d536462d186f5072d363e37a83989b1b1d4c3a78a390cd628f26c5c08300ba3626061815c925726544ea892b0f65361e49b8713106536160f9831e9b07154c34d8d8196fe24426bfc3130f6531c651c87bb146a1b4c50c835b18e228726bec9391a3935ee05380a50e961e9c35a872514721d7451e4cd7814a028c66b4d798c5e1f7a6bbc0fb026e28526bac3f7065935ce1848c689ae326143ca895592ae25526b7cb6104f135b604280870cca198c3c34d6b861a1eca5eec90717ba0c726b4c70319e9359e1bf83429acb0d3c6b24bbb814a028c1ad8bba9acb040c06a82f719fe0d0c5a288fe90ab21540404d638f72105261fcc3f0c4d35863168923924a248a6afc08313aa03b407381129abb1c143e04d43803e056c6754d3b900a291269bc4390d01338e3818682996b2e543704c57894a2d3c1c785a2907b028c05083610b0e350a41acc57063503e669b8a45100a34ec5248cb5145203e42d2883507a20f9c51082ff107a356c3e28a1d073622ce1ad8d5c907b25bc41e88b319c6160c3dd4ce386960d9c6718342906b32d45148d37148a201405280a3082a104c1a5835b06ca0d9c1cd8a1d1432285417b81031abe25bc4ba883d106a22cc45583450636088c0f98a390d5e28d26afc39b1a7629242d287c49abb0294051840d0fd6105a6adc3a10f8920ce41989710f81354e49a883d12de1f026a6ca3d0ed21e9a69dccb501f2021c04185c10b96184a69bccb501f2021c04186190b6e186a65ac0f91a7632d45ff8a44996b34ec65a8d371492293407c85df0b4a29142b68d530ace11746a68a350d821abc3648a41147228643a982230fbe18bc3504d4d9ab235346814d5992fa260c41e883512de24e43e0871314821b3c35a8a19147232f63278cbc9aa70d2c07d8d53146a355e36686bb148228e438987530f8234746aacbaf12dd354e36086af0d92290451c8a190ea6088c3ef8983106a22dc49c83451aa31eac34e4d4f8106275409480b90225353617b834b014a028c3f183d108260d941cd8a190f8a07cc4bd88b1063534ee65a8d370bbe169404380830c66185c2c985951a7629126a5c7911a9325f46a3c97f129d34ee40c87b7148229345248d470f8225bc41e897d0fc634ec1e883d7167228826a3ca41010e021438087130e0a28d451e86af0cca35163c586f69a8703b409f4d4191521f1269fc7c11a7b22a43ef4d3b814a028c02f805d0fbe1f8c680874b0ea60f4451e8a39081a19ac37f83cf07061eca69ccc03123d34de07c8087010617042e586169a6b1d3432b869a98e3193c1a587f907e61f4411182f70e0234d46388d2e9a63031c6984d35916624d41a0869d07a21d2c3f84d3381ce0cca698c4390a8934be0f98baa9a43) (q (ReplayFast.packedGroup 6 0x2eaa4b6c815191d008e4e1802292d726b44b54969935225a24b3c9cb12cd25964da896492c7271c4b14961939e25824afc9bf12bd25764d0895c92af26644ab494d937a2532493c9b9124d24964ce89249237269448d49139362244a04ac995012923f64ca88fc91f7264c47d4041805e010201bc98d006d234601288d0842b00cc10a404f805e013a013c099004d012e04c804a804f00e4013404b8072012a04ac98f0129006e00d80948033006404a4017802e0252011ca05004525ae4f6802292d327a40114967941a008a4b2c9f50045258e504802292c32844011495f9402008a4aec9e10045255e4ec8022929b27f4011492793f2008a492c9dd0045246e4f28022922727c401148fd93aa008a47dc9d30045022e0458022811302240114047808e008a022c045004501060208022806f00dc01148d19316008a046c08d0045010e021802280b7234402d400f91a2003a040c91b010123b648d88ec90972534425482f929a20ba415c94d105523ae4a688ea90b3259c42c482992ce20a2443c967110d21a64b3886890c7259c431484392ce210a330c96d0cc1217e4b6885e91cf25b4473489592da2252449c96b112522264b58888910b25a444248d392e6257242bc97310ad02de4b980b6918725cc461484f91a6213a463c8d3118d21ce469887291f3249448941d392ae074a3d7c9650f5d23de4b187ae910b257c3d7488392c21eba330c9270cc1148e47d852290bf23dc291485d91fa148a42cc8f90a45074e44281d290af220c0e940b790ba02da427c85f016d020642c80809097215c040405b909e016a424c84900b520be425805a801f20bc007482b9056003a414c829001d2e6e3398b9a87c31d4c1f0497f8c9e25fa5c2c03b17092df601e8b7c9923030c6794c8d808e323239cc8130e711a8e32b86a298330c2460c4ba1902a32425cec0471739042e01d810a85bf027416f42e1813a0b820dcc09b0371036e01480da85bb027416e41f7805607da0fcc02b03f108a601e822888c700fc2314465807e1192222c02d088914160168ba0888700b42214049813e1412013c0270091141e04f85068097009c02540d98052036210ac2970429385e4088de09c2b0d6c6314dc586ae37125ddc8111775322e01a8c8a992b010c64a4479808e11e228bc0a70a2d03c601880f081eb00c407a40f3806203ca07bc03101ed0bce05282f2809f01040274ba385062e8a0e2c0a303892e4e0238b928227010c08941178086045a08ac043022908d602282348463011411841198086046210bc033042d08ce0228232846f011411b445b806a116a108c0330421084e0198212841f00cc1074db9814636e26eec0311bb931c62608c70980b00d46024e13809a04f2708c4a30df9383e1da8cf89a9335243f04e0d8946166a705c4a30cd61ddc37b4e09894613f2703c34f16e1251e4ab89469c0b15c42b04e0387ba1f82700c04d027d37de37685a0915725a4455494392e6250a429c1710821211e6fc875f0102214c4b688471bee1c44387805a9bff1c9c394806e9bfb2cfc3e84ba784de0e42596c7590eb62e9c6f98b2d1bed21464288080974f37cc6fc8ba69bf70a6c13d4df98b5e0ea43e24df78f861f041d483a70b5a016a6fac2bf057a0d026f9c3df1be317a43f14ba7965a2e9a6f7c0d107520c726f6c16d063920b64168080909b016c48d884c9bd71ea43404de98e0a1f0a1bfc2f702060d3c1a2837f0ab5379e18487b296bf2d7c3c848a9915235726f2c64d0f652096412800e96af0b7402d8b5711412f5e5eb839091b3259c46c4de385620abc1a048d792da235a6f0c3b50fa1377e18887b29bbb02ec0b980f6842b075410a4ddb809a04d26ecc1dd03b60e426ebccdd1bab35243c94dd3852e0e426e8c7750fed373e31d840c919f089432d869c87c31d543ab8081119e0f826e6c75d0fbd372e13b83909b9311a42b34dc786120e426e2c20b18c5370e3698ac09b830e6c2074dbf8bbe15826dec4690ac136ee30287f69a8f11746a34db9833a05c40e24db7837a05640d84d4789fe122a49acd47126936d625084369b67260c3ef4db18f262d7e3e18c0312a11d061cc839102ea2d7a39fc73f00da1d0246ec96b11b936be34186890ca6110a6d6c2ff07ae0dd26d5c06b00d21d0a6d4c5c10fa6369e2ce859b054e05d45c6806e9b4b06ac0d78ba482d325d449085af02d21f126a5c3df0bda1f8a5dfcd4b166d24e65df89389b4717542e9806e9b43173c2e8806e9aef178431584d90aa525764ae87ae9707195c5c14c3d808a30f26b2c77307da1fc26acc031006a15126abc9f10129349e2b685429a2b0d34655c1f3195634ba686ca090129342632786511605332e6658d1519f921464b5885099572f6418d4c71885a12a25dbc58315c525fe34d8c450d0124ee3d78d150aa5244601880350a8d243e1f387f6920f1bd4522490185f20c6a437c52f17c21a1237ac6cd14821aec51c86c7146a193c43786f5145a355c2e08a250a3216ec51880f9010a021c2d28901143a241c526878b0bc61d4c6c1890f08ba34046938a3c920f1fe463887f2920328d43278a250a32028c050808300ba26540308907149a1fe43f98d5912fe342434d8937127625cc4ab8901122214c42ac80c701aa35da4bfc45b180a007c21785a30f660e2c0ae49078c9e) (ReplayFast.packedGroup 6 0x2c5c7638b089dbb0d344e48a4714160be40f98e9914ce0f5c59b8343116a30dc698831f0ca6195432780c9104a2c2459586b50eb62c5a743c2f9130620347544e7d950238ee7568cb38d762c22590c36b164229346d48ac496432c8451289a914de32cc2f18ab31d0e39f471d4edb8572209a743c34b06a61eec2bd8a549cfb28944d48cb30bbe369c2e385c51d0e260c73e8b3f18622af47688abe9cfb26a45128e7c9b4f1f4c6d387ce9d0f07cc4d48a25116e22ac480839b0fa21f4c38085c7167e33d455e4cb3935228946598e3b99122ae2659c9a9144a07cc39c8abf17f22af460fce850b8a171c7434b2185f20dac2e087d30f9e0a9c6d480611c76349c60f8b2119653b662798c709c7717043e9839b145238ec2ce8cd70282311c4c4c98906e936a62e087d30f9e0a9c4888da91daa05fc0378b8d0b423b5e05d8e3e9dab1704769c5830a85307e153839b122215b4693853f0f76031c0bf84cf069601bc18e8cd7183d18463088a8a9da31d3c59b4989918e2622766c1f31d9a0be418f8ecf81aa3af452d4ecd86960d4c3dd857b14b53aee35786c115d61d4c57746118c222b9a385c1f31cdd184638586111d7629ca765c5ab0b4e2d6275ac2f91d693b2618f8ebf8f5214ac3424ebb95ca3aec7188ab515c63afc56d86af0d822b745708ec78ea62cda75fc5df05f23afc0f9835301aa0c7c4568b7f0aee1aec366856115ba2b84762c45d189d3b0e1a98bdf81aa2f7c6534ebb95c62ad475d86c715b53b0628d851d16a13aee51689b113062d8417c8ebb0f52194456f8e850b4a329c75fca591d7b15ec7444ebb83e6260c4c088d30aee22ac45b87bb06961a14295831e9d5f1eec1b38a5d0d5e3ab452f470b95161c2c4d88a2d15ca3a4c56f470b94e62b9c757861115ca0be438585df15b62b8c32881f30ada15843dd845d069634c449b8ce9166a2b72385c70b1ce12ffe51b89fb11391c2e56d81f317f2194417c8c33186e234c342841f17fe0c7c058870a97ff0d2c5ff89c7148a1cdc58a470b83e619446198685005a1a0c386870b186e0be469889010ada0e7c5038a43109220a412f821b10ad3ae60f98d31986630dc3428d31063d3ade3ae8b369d6b0e740f7831a9d672dfc4c28b369d6323946584e8f8a32260c4c38b6118de3a3c44246118c223abe3638ae29d5b38c41eb834d04463aae6888e629d530f5c1a14ea78cae1d744698ea593021f7a74fc89316a219741314e7397aa38c2308cadb0c220dac74f8e729d470f6c1ec889c9d43271c5228e93161d3a7e7328ac70a4a2b9c4d789ef136229cc5168a8b15ca07cc17c8e9315be1944718898311562034442851f0a420f5c1a683410686240418f821b02060e7c06d882b10c93a7617f8e7e9d370d2c18e4e998b0e3a2274bc86310913a5604f809b0c553a4e74285d50ba63a1e59f8e7d97d21f42739ce7307a23a1c73e8aa09aaf28b46ab4e7d9cfa2b8a747c9230aa63a0c3124e7d9cfa2b6a746c445001e236a741c42709b214c429780cf09663a0a73ecab5158e0f4428c89af13de28ac5398a8b15ca07cc17c8b431d1e256c3d7892911fe229c746852f087e0d3473e821b1d2336541a04e8f8c9e194456e877515bd3a362d287cf0fa61c041cd86870a5a0c82743ce8715413a2e17c88d29d0f2ad47328e87158d3a261b387ba9d0f14645738ad915b626bc4f78a2b14e62a2c3f181f313020d347374e738fe62a845458e7315693a163e787d307922cfa739ce7315b53a0e22288d511ba2d4432d84649d0321a442a4e7f91a6260273ec2f9063e240406b80cf07360e7441487d3109216947354e778caa194c327803f19fe033c73b4e7b837239e641788809cef119473ac00f11c539ce7328ae715b229cc563834d0a3207cc51589ef135e39bc738c9811c6139be17c8bdb186e234c18f89010ca6195406b80cf073a2d446588e6d8b4e39ae220852e9cd320a44744e6790fa06e2732cae715b2178c5634e6385fe0d02730c2690df51d0613b87409cbf140c280889c9cbb155c0818a609cb72b3c5688acd0e9a1b8272cc0ef07860cba72bc1030ab539560d181c49ca708bc3554e51955a38c458e4e4f84ee37fc37c4e4d812613cc725c6ff131e09e2724c089011a184a723c0470086159a722c1ad022d390e27b847899ab195c66a4e3d9c7a2c4c3848b009c831d3436f4e3f8352057271ecb131c662c0271dc0870106186271ccd091c6f1c243404e3592be249c719c6510d01387670e8b0d0e122bea718c3d70fc538be1eb8372997b2c045418cbd161538b627d878b1c57023c30c4e298ce6185618587b28c23185404886109c4f023404486189c4b1e6c3cf86f69c4719c43d94e21835a04620ecc30b0f6607641964e1f865e0cd418582109c3b1c143898af89c3705742d04e198022004c1894cf38e262b6a647c6710ce6008a506ca0d154128462a281810a7d276607c85bf13b128363e183a11515282617982a1052a1be2502c42d089a27824eac01d061a2752500cd5b0f821c4c54749fd88fe1aaa4fcc3a10e2627744facc530f8527c6035815c93db00cc018833493d3011c02286aa93cb15441a249e18dee263c3a4498b83aa262a4eec1f3176927662c985c3131e01ba4eac0e713a70cc419782a30421272e2528436931f1bdc14d86fe93170a5c107497383e2)))) (q (q (ReplayFast.packedGroup 6 0x29a43808b3f03e60354589831f0ca2326a012c02514fe0d340e9482b8af231e23eac74f161d074e01281d314fd0af604c809d0491074e1eb81d284af095c1bc41d39cde3a043f187e1188e177c2f385e9148a271c17c87d51ce6229c46081d305020e745b28ef083a739ec73988ad16e622bc5f38871114e23045a28ad31486281c4e282f9057a1c046978b0708e23a7c2b085690a6215e407d87a90a3614745328b5b03a50af652289c71909074e6bd82b9057a074c4154e9f9486281c06780d513fd39ce5218a0705f20c7c06780d51ce622d44ff42b385660af41224e739cf6290c5038a45138e27146198e730e151f565218a07138a0be42d285ab0b4e16740a087d5114e23041ba837b073a0ae444e47d58b4a290c50389c51d6a2404765839b16561f543b0875b161e1c9458a4e819cf6290c5038a45138e271417c8983130222dc455870b1ce60c7a737c1f31cf520ae415882910f621540a38e6e9cf7271c5228c8915f939ce3d4852b0d0e1c046424e6f85720dea6bdc851165632c476584410a6d10ee28d843b0a5d21ae17c8a07148621ac4538b4511820d0c4ff80b306e921ae17c8ee5063a033c5038a4313fe21ac45a49ff868637d4740810a90d7230c1ba8edb06e50a0e26e862480ef38bc131402585060d340124065959e3af4530402585060dac03b8eaf13fe177c2f485e70bc61f7401280650dea35ec5208d8d0b3a362c3d9406585f20dac03287d30736240445388c11de1019674f87010b4a01944d68ebd10d62662032c5a51d3e1c04643873900ca21ae06a8ec3063e1ea464d4065967e2d942e2874b00ca1d3c56785c516ca2cfc7748a60804b0be43e887cf1cf60e6c1e385a50dea229c5b28b45118200944c6899306ea0dcc15c884b10aa21ac1a183410166042c10d88290a363b0a4ffce731d3e27fc37a8cd70fa61f8c1cd8983115624024ffce731c621c0464382f9130626044c388b71156248c5e586830f52194474a8e6f131a2cfc4ff4e738fa20e6c4808e73114d3bc61ba81410b393abe0f98e9f0fa21f3c1e386f516ca26e436086af13861d4c4de406580ca298c7748ad09d3f3abc74f8a351af61cac520874f14793abe4dc872b0e6a26fc3a789c29d3f321c6448739167e2bec3a78af880ef0a0c03b85e91de62cdc17c8983130a22ac4aa8bcb1dca3ad4480839b0fa61f4437a85c71d3e3abc7784e9f930622ac480839b0fa21c043e986f5116e171c17c8eb51dca2f2c4c2895513021a0c3288ef5131a264c74f4ef58e021ce459f8b0d13fe28ec7774ef3966e0a0c0f781f3005601dc2f185e90bbe0be44c18981130a22ac46189551dca39ec7578c871de21bd43e9839b0b3a050466b8374990f171c6434eaf8e0226344c989b90e6a3bbc4e14e7b8fa21f3c1cd83c70dea0c745b2823b81aa26b475e899880ef0a0c17c87df1306260445b88ab17963ad473d807100ee08ec480831f073603543e987d10b4a1bd43808e9f1d1e3bcc64489ad133215ec7574ef394ba3af45654e9f8d061ea4737423b87b61f7c03d807700e2260c4558eb51dca0be45e589871246260446181e91de608ec3e9839b063a0dd41b980cf0312189c2d3852919623a7c442423b83e61f7c4c1898512aa176c37a85c70d8e1c044dc8739167e2bec57c87930476335435d8af69de70f6c4c088c31306203417c87d107360dd40c883429cf70f5c14187df1306260446188ab1dca0be45e58e7b0736240418e837503e607a4067814710f20f1c1e48ef313a21bd451a88290f9e38bc3958a3c9de707cc4c188ab1dca0be45e5898512aa3bcc0f481f303ce260c45582f9179600d44c689b91052146c4428ef50c9a1a52779cef116ca1f3a73dc2830fbe260c4558ee505f22f2c3e987d10b4a1bd42e38ef5063e035438089871246260c45b8ef30d12110474a8e7b0c4d3bd64c188ab1dca0be45e581f31de726144aa8ef10d8e26e2778c701186232244fb8a3315f63bbe3c9879105b2397a775c23b1cc538be28d865d11090a0e14185e314e238bc1a58e878aee1eea717ce2f1d0d3ba62bd85650ac2043c086815d0b4613c421884a91c8e2cfc773c67304da1be2743cb37133a286414185df1b4e2d941408c8914ee17145f487d10e6629ec3288701130622dc45586831dca3a1a141c2831c5f267450c873914fa1d3c7754bf98a32155a141c7df130a25544c088c3133a286417c8bf905020e745b287cf1c5e1c0414182590f2629ec3928a7c97f31f7c4c18b611dce0d2c5fc85ab01ae3ba43dd4eed8a322212774c57719fe29c25fcc99d14323ba4644873914ee29f45fc8eeb983e29ea774ce870fbd3b9e3ef89831156267450c8ee51d0e24041cd87d30fa2171c59f8c31191229ec53e8bf914ed3b9617c839f01ae0c72743c98512aa260c17c8b6113b626744cd8a19142e322439c8a7714fa07b476b8cb110923b0444286530ca219f44148a7b019e3a142d28534964318445908e871635011600d801700893b8e18e816306e93b8659a8b089dbf02b40a34edd8cca1cbc34a4e87963a3a1c5604ed78e2a140c3c84e878b82244453f8a451d42369c64487390bbe2bf458a81f317f139f60f98688971b0f245f48b8d099e168476b8546964318445908ac315022c7c1a68e7d0bbe17a42f385e315aa15b45d280fb1d0e3b7457f86c10d5e) (q (ReplayFast.packedGroup 6 0xae42f4814710f221ec431889901b6098c3ae86dd110a21640038f0d14663c2e3578a36831339cc17c83a11ab61f0c2d68bcf00061f8c4c18981130e22ac4618923179624041ba837303d23a545ac884d0311000e6ad85a505f20e842f18bfb0006289c2b68d2717e6031c5b44bfb86722fec5e540038bd20e843e18bcf1ab616b473982f91e1620bc001803b10f60d0c0a388b511860dd2739c2f9074239ca787c2f907423c3c4ba896f115623045ea8bcb12023ad418e837506e6311c3f087e303d202b415c85e9028e21e443d88631132036c13186dd110a21640038a431e193c3e17c83a11ab61f0c2d68bcf14863c3c78841899d9e23cc44d81889e1f27147874f118fc6260c4c089871156230c4918bcb12020dd41b98b59196207a476788f31126062603d807d0312098c38285070c553c3e5038f0a9dc72b0452ac34d05f20e8452a8e739bf225d44b788ab11823b8a52aca23134e0be41d08a550fc6260c4c088ab101a300c46183431ab60dd40c885ad1d9d29564f38a23134e0be42f18f0b1e1a2acc6018e7314a937be6fc8c531bdd3c362f385e905f20e84785897512de22ac4608bd5063a0dd41b987e101923b6a785c5e70bd20be41d08d5b0f8616b45e78b59109a2cac4a48f0b0fc2260c4c088ab11863b3c1ba4f0b85f20e843b082b90eb60dcc39088c5115627725e7c2f9179d3a5e74b80da9e1325e449186269e0f031c1904f05964e1f0a781c75d160d3c0636d82629dfb115c29f4efb92023ad40f48b489deb114429f4ecf85f23ad418e882f015a21ec0a3443b804a10ec57a8a83069a3b3a6bbc1b91aed3b3e2d48d5b12ea22ac4ee8b1d14b71b1c580443b85f200941d083d7087626cc5178a7515e23bd403d8ecf06a6296c75e8ac90a3217b477e87e29d9f0be41d08ecf0fc6260c4c088ab18de300c461831d1ab60dd406a85290322296c2ab8ebd15913b3e17c83a1032a17b41ba8ac9118a22ac767831c9deb2bc453a8efb069a28bc4d982f907423bfc77a87e09dff1d6c3b28aef0d6a2baa77dcefb14e93bf64c18981110a300c4618d5b0f860dcc2d885b30db60744144884d1136098a77dc9f3136628bc1a68ef880af0be44ba896f11562214460837506e6074436e826300ae07bc0a380cf06413be617c83a11dee30a477ac983130222ac60188c31dca3ad46ad83750b623bd443a8cb09def0be41d0884b10a221ec77b8d5b0f8616c42d98cb1179f3ad41448bcf114d3bde17c897512de22ac4608ef506e910ee17c83a10b52356c4b788c117aa0dd41b987e10fc60ae46fa85a91ab625bc5ea87e30bce17a43f083a105f223041b982b906ea25e4491897511562d846018c0919c210ec50b89db10962cac43d814701ae0c8429881cb1dd110ee1a6843a8c23035c190443b96c233843f185e90fc20ae462388ab05f224047728eb5063a07a406a86111ce610ea6fac5e70bd237d453f4ef585f23b9418e8eeb819e051a6fac5a91ab625d44558b6105f20e846048a0714862cac43b8ce1028e035c190853103d23ba2670c51d019e14c25e0cb7f11052e362f58bc118b510ee4f58a270875184650989d70877034c141c5e70505034e428843b165500961b58611004a2a6c4d08a1d1532034c54386238b821f3c3e98b8d1b4d034e54c8a8d14d62a5c1eb80d3143a26846428739183e1c0454a8a930e9e1f844c18985116e25546708df481a7034c3f18983130a22dc4068955143a26846428739183e37d43808a9515261d3c775879281a728744d085df0bc62a246d38b65050217a450d89df133e321439c8c1f1d7a1c0454a8a9314a21d3c3f08983130a22dc41e89551bea1e4477787930486188c06981249de71f4c3e8873d16c910ee658843b10493b3624888e716553abe32a8653104937d650e89a119122a3c6428c1f0e0233d45494c798bc62fe2012c61106d600945798a3118f22adc6d48af098f329d451889b505f2322457481f315e2321460f870115da194434189291266256c45885191d9a2b22590c19906850096590802515022c7c63c8a67163603541a989c9148e282c17c8df5063a229c45788c117aa2f9c75781e903de38c42f485e71de22cac1ec837305721f82778cecb194e3ba628d851d10493abe06a82f906a62c6c6fa831d115e21c44538bd51182291c50583d706ea0dcc62387e30fc2065415c8ad50bbe179c59588770c42047c07d85770ac918860ca81b70c42051c28e8ec29beb0d4c6fa83d703e62bfc36086af162e2c24755c75304463aac3f04df586a6035417c831f115e2f9c4538bd5168a0e741cf89c9148e282c1eb87e30fc217a42f38343068237d407e821b1d3f21445958855105232c4765843a9d03076c13c4c7995020d3463c4e738af62fca63cca81163631e40f98e6f8d8e2bfa63cce6f18f22402737cb1b114e2f5475e8c7515a931e65408c7916352fce45a898106861f8c07d8bf298f30e741cf89c9148e282c17c8ebd15aa178c28c83d70fc6260c4c0880d18de221438585570aa63a3c21385a719620d0410d810716a1009659080250c21074e0138246804b0be40128a83163a074c1a98a691d7a31e4676c51915ad074e5418b1d03a62b5c28c82f918f32a0c52689cf1912321c6428b010e022cfc0f98b130ca22d6e4ad8cec83a70be452689cf1912321c75e8c851602) (ReplayFast.packedGroup 6 0x23045ea837506e61f8438587e2884f2bc42138a7e8e170ae46fa442787ae39cc29283d71e1d002e5788a7f069a002a0f7c69513161bf2005c00b03de29fc5608983084e290c50389c501a7179c2f488ab1dca3ad44068b6105f20f5c1a0821b043e2cac7658ce101a5109e53f84271d5a2c1a213ca7f15820be43ee8ac114fe299434b898311563b9475a8a43140e2714406898105f220ac56985190e16260c63789810a32154c74788d31d96109c43f88df133e11923eec9831156035418f81f3067f1ac457e41ef8016260c45582f906d61f742ef85e314fe2c6c5718ad307ae07bc1a9833e8fbb1f74571482b910220aa4ffcb0f0ca22bf24cfc9871246260c637807d1aed22be3138625031606e42818e78910303ec75447dd9636002c4c188ab05f2170453f87dd14ca0d342c285431dfa031c6c28afc8fbb002c53f8983101a0be41a987dd07ae3ab41a18b0710d703ec5e447dd801629fc1a98983101a0be456983d716e1002e0058af08f7f19cc3d9400b801638c2330c1a90b4118860dc884b1101123e0b980bb01e1002e00580070bbe178c58d8ad307ae1f844098b150ea62cd458341ef95c6178c56985df14ca0d342b781ef073b30dc5f9433f8ad607be2e089110a7e150c2ce859b018e05cc05d815d085a130418e809101060e6c2548b3f0fad009617c81ee80172bc457180070016009471842578e561f5a0f7c39f1bd9009653f81ef1582290c1a985e70bd2177c2d282f916362714503859d028200943f08813162a1d6c5958ecb073a0cfc75a41ef9582290c2f185e70bd22c6c4e28a0707ae0d3459b886b073a3b2c4098b2b0eb62c52005c0071c6229fc0f78ac106a6179c2f482f901aa026458d89c5140e0f5c0058b3683df2b0452185e30bce17a417c8b1b138a281c1eb834d166e21ac1cf839d10262c543ad88511cbe21f40dc862d12422d844068ce113fd047601d803d06910406395869481fb0be41cf8cb68017204c58a875b00162d844558ce11d6a3b9418f81e901a5002e2ef835301aa02644e289c7148a281c46285e90bce2cac080874b05f21d4c3a78b07161e19ac0058161073e2cfc07e837280172c1c587866b140e0d4c06a8099165621dc49088c5138a0be472f862d00160c7c31088af06f62f9c12a8d7b0df21cac57e400b912a21dc17c81f303d2098c7748ef106f623fc0a3895b0016198204cc09f013602643168125107a2482080c2f905020e740f78b651d861674774814104ad03f612a86f8804b1f7459b4007800e009454d811d150e286c4ef899f151a29ac76d8e67130626044068c031186250c78c85ad0b5e0bfc1eb8f1f16b232c443a88931dc60d441a18e63020203f4059821b043e0dd41bd8b5116561efc131865d0ebe123c36f4f1f87461f0c14483729e3b0f6c1ec8b2a9e33300c7718f1915120f5c17f835116e13c662b687bb06960f5c731822315221ad43578a0115293b8e74c8a509ccf001c0128a9b023a2a1c76d8a8d1cce38c42d285df0bc63b8c5444e67823a2a1c5468e6712ea203478c8e309e371c7c4b94f198bbe178c544856d174a1eec07d834b1dff0bfc7544e679c62399c59b4edb800e2a5a44ec7e307b20f6c3e287c10c4a0a0c1d184b7113926ce2c28efc823b29ac08e8351152e2a342d48a1b133e294476d89831302261c5b08c6f1806248c3e287c107460e9475e8a890bc614644d94edb951a0f5c5288a97188e3af45444e678f8a1f041d183a51db504765468a9707ae04744b78c0317aa311c54482ff0aee2fca08eca8d14d62a5c1eb85a91436277c4cf87c50f820e8c1d28e671dfe1f8c4c1898716c2203449186270c4a12dc65882ff0686398c08e821b1d8214c278aca1d002e006c00c895c9dff2a345358a971cce16a43e283a507461f041eb8a1b13be267c2f485e705fe3b6c3f0898316c220341a18e6301fa086c10f80d29db72a342f385e91436277c4cf8edb16562d6438e8719151e1b0454a4edb8eca1d6c54886b51529399e52885a90f8a0e941d187c107ae286c4cf8ebd1512178c28c8c471306261c5b08c6f124626ce49785570c4e12ec4178881031606e221dc5a91569064674a82830c4e21440b38e66800f001c541834d087502ce0c880b3028d10ee21d800715060be401283a1163a26cc4ba88ab063a277458080c7158a3b4e2c18c7293672b145418b1d0742356c4d988ad16e62b142c185a50a7e10e477e86bb1602342c58549b38b4a0be418e80c71da5001e21d8025000e29d41eb834d104f28bc4d989f305f20e84578891712ea25bc45588c117aa0c741ba87e10fc630a40b180ad1dfe0654413491785f20e846ad87c3097a2f3c2da816502da0dd418e88ab118916d62da882f122d001e21d802507ae001c5378edb069629fc78a8f17869e293a78ac5870f753c4e00c89249db7266c50b82f9074239cc76d87e3130626044558c031186240418e8d5b06ea0dcc14281cb015a16b4424884d105e221c44d887b03f2051c4118f1180f6098a76dce7313b6285c17c83a10bd2179c788897512de22ac4608bd5063a0dd41b987e1015a3b6a788c5e314e2177c6ad85a514fe3b8e2b6853f10b311ec2b04007869a001a36ec01912c5001e77182f9074239cc787818912ea25bc45588c117aa2f2c4808eb5063a27741ba8373188e1f843f181e9015a))) (q (ReplayFast.packedGroup 6 0x3b0c5f98ad09e530be418f890101aa0e6c76d8abe9abf206c6af45d18ba21f4a71dc0ff1a723ca47978e3a9e63146467e406590362be403281f3069a0c7c06380d51dee2af26b4c1f31ad137d640d8df50e561bd43e74f2f9036162435d80f90d8e3cbc0f98f311e023cb46848983116e1a0c3818ead16053cc675689bc9e5f3ab457b4f2d8fbe34043a98b029e5715fc3dd4f298d763ab458240ff81fe29fa780ce850ba23c02793ccc11e4b31646804f2389fe1922790c1f305f23ad4772831f16b2033c7508eaf1e332dcc4414f11807200f44fb8f0f83e6091a771ced11dc5286e04f8a1a87b30f64786c75b0fc1303639d8c0c9dc737d456f89bf191137d66fa86650e5600cc01a869481f303e47714549806200d44d485cb0a9103e605180a701f2192a77bc5cb0a85357e4e18a4119122b8207fcd5f1a7203fc2ef89c7148a2c6c77b8ae29e0f3bdc56d4f019d0a37f41e38da09def16ec6d34ee38146029c3244ee1974200444d885bb1cf616740de815c9db7172c3e94e518e9e1f8241fc851107e009a124c249048e0abc16f46118cae234a07fcd5f162a2c6c69c836b01fe29940e1858b1ca226043088ad315c639ee2dd85f10c8918461b582f91db62b0428c8c33186e234c30886771cf52d4e02d88f48c23290c50389c515fa07cc32986551d420d345a9439f85f20e7c3084b5385f23ad4772831f16a632c2750c4410e2a39f26facbc5079225b207fc2f91a720dac1a983d70fc6260c4c088b716c222ac6378eb501fa03fc5698df51582035418f81f31cf739ec5714df58b9637d44138ea115fa10e466040ff9486281c4e283531db62b0406a8ca90a322fe418f853311a603fc0f4842109722d2276dca45138e188c5714ec39386290428c8abf0c462b82590cb211059357e6af8d389beb15c42e58efc9bdf15f42db8efc9abf205458d4d39800e37bc40c8def1a722a6c5468a6b152a37d42ef85e31abe2a226b8c75b05b235c275dce791d5232c42d687190f813aa62d78e67874a1f126afc5770ac211742388a910ea60f5c6af4df59bea34e454a8def1536399c5354e79874639ce38d87c29ccf0f5c3f18983130a22dc2ed89551cce1aec5488cdb0d8e2a3a6cfcc6f16c2367c5fc4cdb98921c4c66d8baa9ccf1d4c35d8a909cbf0e8c3e14df59a72001c54c88111bdd35c66b887e09abf1f844c185db1abd37be69c8a969bdb088c7314d858cb6087434e4d7b8b3a123c2a34d39800e000c5418d39069a2a0c58e8d85160227e46bd4d858d8e2c726bdc819163135de7848d5a9a73000c0038b1f1022000c58e4b2d8c4a063c316484b8a0612ec3c848278ad614fa005c5c10a85000e003800b1032000a02bc9811806245a001c003000e002c4088af3074229d451789f305f22bbc1eb8827156e212c3f18c290fc22cb44b788c106ea065402b4b2d87421f0c3898ebb15d129560ca8ef690970e844c08c030f861c4c3638ae883a307447804827869a149441340d385f21f8c4c080999806230c6ad87c31e3e0dd438c81650b69000e17c80d30f7a0e840018a1713b6026453785a91ab625d44b78b6111822f541eb837506e61f8c61487e1032a0ae42ef8b2b10ee29cc0a08a6f0b3a168c26185dd02c233840a340998006034c005800707ae026440c8a7c823b13042d0409993b6266c50b82f901321f8c6238c290fc2177c2f48a710eb61d3c3a9856d0ac22e9442a8a7b14f211dc07d888b0cd61ecc0608925038e08a41a48b2d180622d204cca731336285c1d082f9130626044558c031186356c6fc87c306ea0dcc78f85a50b5a1c04382871302820954424882f109a29ec53b888710f6226c33286f90b3a168427a8099028e002405681f9064102660c3807b0c32098c69381cb1e0d000e069800b000e000c1eb881907420be404c8d390bd2179c2f18a550b52356c4ba896f180620345ea87e1023a015c5098a270af60d345f9405785f225bc460837305720dd44ba88ab196602044258b2b113621ec02b851d1dd2051c0f486109a730e843f189811806356c3e185a9157e1c4c650c6c7157102661d082f919421f8c04c85a910ce314e6298d5a81330d4c04c82f91bde269c4f38f0c99430d4c04c82f91bde0e844c189811156300c4618cb310ce2ed475a8d5b0f860dd41b98abf03d216b43828899909a3b3c44d8f1090cf0d4c650418998a60c7204cca230b52035404c40038016034c00381890bc617a41d082f911320f5c1a680031ce625d44b788ab101a230418e834306ea02b40858867016532de16d871b0f2532ce014802b0641267e38c8790913317a440c83a105f20d4c6f7899f07ae000c4ba896f1156230418e8bb51d6a0dd41b980c903d2051c43d889917aa1f843ad874f04c5286e04e8794933f0be41a98def1406270451f83d71e1922066ad8d390c49062600580d31c62260460183d7069a0622415c09f1cbd034e005800701a6204454040d38016001c4158811158627245238a0b1102260c71d834d01a5220640c8b1707ae1f843a98cb290ff237c231482b80160be400383d7105621fc4c1880d069a0d041118cb290ff311c56a87e30bbe1f8443f8819162d21fe3a98ee09057002c40880068fbb38fc2d0470b8b063bf2330c48f0b39109e330859a8017002c53f834d15e20e8417c842707ae2b042d48d5b12de) (q (ReplayFast.packedGroup 6 0x23c44718a2d0d022dcc4bb87c1096a187c0244a2d89ca106c25984630bc601224d8c7530c9e1c4c4c18981130a22dc2ed8c0312aa2eac3408c551892336c3e087c314361e4c14784b9055e05bc5ab499b8ada15824c4c7530e260aec1588c49126b24d43c9497b86b2318a4a4c8051d7924664058c2e922f069408948ad8cda19bc4af489989ca21de0cd8b2a8db3032417e831c8bdf195c5aa439f8f62392a1cec453104d0ae600c801b00850a160e1813e839b10e429f407d8b7628b44d88da080f3144c325406585de1e9a02bcd3900ca001453e83d700ae162453f405793b6285c1d082f900ae29fc0e687e307b21f84614874f0ea629e403e897512de22ac460837306ea065403c41cd8742260460187c30e261b1c53b4079965621dc44a809906420e7c775405793b6266c50b83a105f2187453f807900ae26041ec87e118521d3c3a98a7900fa25d44b788ab11820dcc1ba81950102226c04c8bb50696034e40d87ba8133072c142826280fb0e843e187130d5e29da03cc99b142e0e840694077839a07e2002c0651a720e7444c807707ae0d34002405787420be404c40058db2015c45683a105f201e415c8057115a0014453807c800b356c2d98e790b62213444d83a10f861c1417c88c117aa25ec1b983d9000a098a03ec0571ab616cc73c88ad0b6220bc48c83a100f20be430e831d0a52295476789890bde0dd401f803b118a31bc2ac407980fa01e403f8ef880af22b436c8056915b0be45fd46d993f228cc78587531a92286a02bc3a105f2187402b8917057325d44b788ab101a23045ea8bb51d6a0dcc1ba83d90fc207a40ca874f04c6226c040803b0685015e02b8c2881ff206c74c40779132280c4e08a3f07ae03fc2c6857f14c62afc1a9807681ff28fc4e08a0301fe0d3403bc3a105f21b644ba896f115623045ea8bb5063a3ad41b983750fc230a40f480cf032a0ae442a80811052226c03b46d987420be46ad87c30b6216cc5e7884d16b2252436c872113ba229c4608bd506e60dd43f08c29032a0ae459546d985f21b644558e2f063a033c77d46d9918a260c36c40ff869a2afc1d082f90c3a22b44ba88ab01fd22b651f89c1122d21ce439891491330e8417c88ad07ae1f8c4c189811156300c4618cb31ab61f0c73c837306ea1c64389870502ca2e841a68898986b18742da4ba180e201cc03a8a331d5a1abc5ff489991560be41d08bb503d2059465988989643073c12248ad87420be430e8a03138228fc1eb87e31306260460188c31ab61f0c78f8375069a059425e884d1292212445583a105f227745da831d0e4207a405688291c5e16d21cec0651a7222b458a8b21186a0e745218a07138a357c4b7897b1741357e1ce8a43140e27141d082f90c3a356c48b85b30b6225ec4538867131229942f6857515a530d61a98c34873b0e8417c839d12ea22ac2be8ac110ce30d62c58a64873b290c50389c517420e742f5857115a52e862be8ac096430d341eb8b151486281c4e283a105f22b8c590897512de22ac4bd831d1582031c2a74b21962a290c50389c507420be430e8d5b0f86245c38c85b312f6229c4c48a55832a06641ba8d97118926261d082f91df23b3c4c483d892f70e8417c88c117aa0dd41ec8c2914a9231e38987908db30dcc36c87e0915b01941d082f9162a0f5c3f18983130222ac60188c31ab61f0c73c837306ea1c64382834d02ca0be41d08cb3176a07a45218898911f16946ad439d9ab639e42d985b11d450af6463897a81ff0c74063854f15c1019669c80ff00ca2a0453e82bd0b120e7232ecbe711ed0e762ef880f133a286417c8f0114f61d3c1eb87e11306203432e8343069e0e7232ec80f0bbe03ec32e856514e119762ef8103073b29cc52785bb0386191215eca7d101e267450c8f0114f634044c18c6f057a16342bf8573149e29bc7988a70857b203c4ce8a191e0229ec6808983101a0be41eb82bd14e21eec1a5834301f630d453942bd901e267450c8f0114f634044c1880d057a31ac1a142bd901e040c7448a4e80cb03fc69c8e3b00ca2c5c2c482bd15fe07cc32e8ad51036177c17c8ebd0f76299c1a583d7111e0e7418f488f818e0354561856108f6151232ecae50bd617b440d8589057a2bfc4e48a471416177c17c83d7069a19744538b4517aa0d0c1ec8f328cbb07cc4e48a4714160be418f80c70a9e2b0c28c80d51e42299c59581c31e4635c22a7c5b70a850af63578b0907ae0d3475540659abe16241a682f910362e842a782bd130622dc45580651ad2206c07c85df13723c1a15ec81b17420f5c2a780f907b22cdc614874f0579019640d80f91d8607cc032831f1e0208ec2a442bd9d8607cc17c861d1e5e22b4453888f168a0af47888b208a9f03e417c85ed0bd60f5c5fd8f35130622ac40683431cc600ec2a78107043e086c4428f2f0ca219745198b2e9e5f3b0c79781f30736240279ac3d70bd617b417c83d9166e1d3c76181f31e5e0e6c48088ad114e223c5a282bd1e220d0c799cb2b0a9e041c757895a9e5f3cbc67c8ade9e5f3c04794c7d31dc716ec4d84ec393723c0457c4ba1869a206c35785df174203e47618983101a0f5c7318223137a25b2761c81b01f23b8a6afc5891036270c5208f01161a0d346af8afb03e6194440d83d705f20dac3dd836714c63ca44538c3712b6) (ReplayFast.packedGroup 6 0xcc41f9833289c7138c7a6c41d0921018e0088013002a018c70c89629da736541a24e19900a1fc204ac3e907d6386404a4ec380c63b0a767c3fb0c892ea61b38ba89d871fbc0098011002a20144b149bf8212155a1d5c82f11960eaa031c01500260044031896307d600540098011100a3b3a09ac067006200cc7a7406380c61dcc16683e90efa1e047618135002a00440098963006200540098011100a1fcc4df8ed312d13b0e0318781002a1df4009867500ce1eca4dfc0150026004428c8ec2826b00540098011004625344df8f4d02693d561f38f53876a0e427a8c067006200cc1e283329e9f0d6c1984f4d802a004c00882ff1e9a0f9c48d41359e8e1b2c4ce4063812a004427a84fb00c6271c40287f3026a0f9c0ae4f4d80ce0054009801105fe0bdc48d89a11e970ebc1c84f498b36244a09ac0150026004409a4f478e9a195c5fa4f45858e0bca6f8c3db1be13d0e3fe87ee896b12cc25a892e9e8305bc0b58cfe9d873b0c4b5422d845a0ba416a4f3f87ce3ce64058f198bea1fca785c8150fa53be62bc85649dd71bb41ca4ee384ea1be2767cf190fe519e660186790f813a1e296831e8cf32f6c46986790a5d2f7618f867f0a6d08ee4b48035006208ea4f6c1af03520e5211dcf230a8d04d62d1891280cf0054009801112c62f7409a8067139e201474340678476268418489a50022004c00a8bdd13da0f144b3839b026a3bac4d48e43136a16a43e2896f11822f5403380630bba38c46d685df02823c2a721c5731ab3206c61c4bdd84760d6c4d049f59ab21f4a2bdc6530caa2d4211dc011002600542bd8967102208ea4a4cbdd0a6d08ee0088013002a15ec4b381350aee1b1c36986bb0f7626e4492894d03e608ec4998d2f0e023be43e8423b869604d477589a90a960bd4458823b063d15ee09a8eeb1352152c17a8015002600442bd86c70da61aec36689b9124a253401181f306761c4c5d589cf126622c418f8805047515ee2bd834b026a005400980110f7627d44cc834d133a252440c86c90d7a273c771802293eb0d4c4fa899d0d9226e24fac015002600441a9899d100a206435e89cf1d9e008a2bdc135002a004c008857b069e255a09ac6c7137204d44e1c6cd1385264e32387b50c8526364fa831c826b004400980151c86259c3898f3f12ba3ce417a8f411e66004400a80131c86259c79f895d0742246c09a881b07361c4c79c8993131a0cec1f089cf133a3c841f383650c0217fc20782e901293d0600a801300221b4c35d892519562532797cf2f00ad3cfe09a881b06b604d42c487ba9e7304d479c89a11e7b206c79dc58918713ce61a58135006200bc1a789991e6f16341424f2f8d921af4771c9b91d9f0cec4a644358a32035421a8cfc9c8704d44078ecf1dc604d26acc5bb12250c96721848a826b005400980111ab2259c09a8be5135a004400980151ab2259c79783251e671aec4de4325936a0054009801113520c942c789570d8e26e43278f36826b26b40088013002a35644b381351e4626d44d483250b4a0054009801106ce255c799835b06253cde28c82f511a63cd64868cfc9e67005400980110612333c4ae4f2f826a004400980151ab2259c791c5c112253c6630589129c33182448943258bbe178c4e787f90fe60f9c70c83251e31356609a806300ce1ef42ee85831ab13c861f38b909e231c4c01149118882064621f8b48826b24444d48011002600547888967136a16a44d687b1131a00d40198135100a20644e7802303221f0438087130d2a26e20c8c5e30b5214644ba896f12f22d846378bd5124633fc67e8d4b19ba1d6c0c84135935a24444d48011002600547888967136a16a428c82f5026a0e6c00a801300221b1c35d89b9129a193c3e28c0b92b625ba09ac5a9135a00c401780150026004478c895d0626302c4e783e70fe61fc42ef8e2109f6333c4cc8367026a103c0dd82c701293c661ad89ec981726b42f185a9199e302c4cc4f1190223b3a785c59d12253c1e27985a09df70b1c20a4ecf9df21f4a192ce19064a3b3a77cc01300223bde1e283b506253bae2b68d589d9f38641e289ec9d8718144894cf583ea33d275ac72f0e5a01ba756c2230cb20d1408388289d5703b41974e4b88be11845974e3b87960f340374bad8fa21f3c1e583cd175937ee6d485c10fa61f3c1de83bf099e01ba6d0c1530b4119862a785b70cc1366e4ba87c29b2f25d445b86809ae324dc34e4d5f85360e5a5b4cb69116935261c9829907310f8617b864f1a5e088c4948baf168a1a741a28341032e0f8266dc19d0c8532ce15a81cf04c12fee6128397059637ea0e6c64d039a1a025e7c6511e3235a25d0c8b711561a0c3d5831a96ab172c3e787d3054e2d5403784cb080a192a5aac17f1ded2d1e256844294ab3c643404a2d9462006400b89649363195417d8884931307b45a348d7874e1c7c3e148cd8caa0bec469433b8e26193c3a989b10fc2262419d869b12fe366c49b85db005a12e46198c0312a62eac3e18a1b0f2605bc147884d114a233416e8d2f07ae0eaa19dc75313621f843ef864f0e2600fc2728a2d12a6254445b85db18062eac3408c5518921f0420d88d711be118c2a6833a91af12e40e488d7104a110c28e833b86762212516c75313621f7c272803f0fc226240cd864f0e26286c3c8885110b6))))) (q (q (q (ReplayFast.packedGroup 6 0xbe41a98caa9f2f10541f383ce9f2b088c3678a189f270d8c09e4f91814e028c2ef85e30c8628c27c7c13d027e02e408c4f8d81da150a7c5c72d089e1bdc27c84369ecb1acc7b24f8987922cfa6e3c3bb1b8d3e1e38186de93cb1eb44f24f8584ee1bf27c1c309065a0ee61db83b900dd3e061f6877d0fed3c361588f0c9eff1f043e28719074a32c27bec3b302a606127bdc56d0a7d3de6268818300dd3dde0b8815c9eeb2cfc1e687d29ee714542be86409ee3183c7b7c3eb0fe53db63ff8f6b8f020fa43f84f699cf22d5a7b3c30b061a3d727b2c6b90e913d7e28a881d0c95252e016802b0d111c8602d894b0e4131de1eb8b3706821d2c63b4f079e0e16724abca150032006c00b89569e9305fc0784f239e460d041a182230206297a791cacd1bda2a7a77bc6cf00be018436487430d7a021411b81dd0f7d3bce2d08d56975b08641298a18800f001c5d64dfb800e37ea71dc0071c750ae600382b8981b001c6064eb5800e3ad26fec0071bf93a4e0038e9296ab001c5aa4da7800e369a770c0071de5307e0038c1e990b001c6424045800e0112311c0070c453a160038e849c9f001c7274741800e1d02045c0070115389e0038e2693b3001c4ec4089800e0222021c00700850236003808c9c8f001c7234047800e011a4f4c00713d1368e0038da29bff001c6ff4737800e1cda644c007191125b6003896c97d3001c5f44739800e1ce25b2c00716c901be003806e967f001c59f4b63800e2d8a724c64f12b530c60c1817707290f861a683e08c37186c2c189628c37001c30d8f231dee23f47708c31167e3d7c7244ee19e46150c0bf8e499dc21f4a30dc007011a3bdc395873b095223f46068f230086011c7a4861b177a115c2be85471c9205cc2d0461b800e023477b872b0e7612a447e8c0d1e460224723854302e605fc2d087d31c921ff430d4f49800e3c8c77b873b011a1cac2548f489ec713142544f618b0a03c27afc2a70e8636ac229853f0a8e161419480f09ebb001c7ae4ef79e463bdc3eb4f5d8ada391a7adc17502b93d660c085d70a7a14ec2454f51852e09e2780c0071e013b0e7618ee19022258a761c0071dc20f140458f511d860d5c17982a10fa13b0e0038f511dc20f1404588fd11221f4476182a109a20bcc03787430302082c19a4f51878a1f4c00383c51eb2105c47e8f511bfa3b8404487d1181a13443a182a5066a3d6c0988c3912c53d6e0e285cb01e53d661ad89629eaf0f140be87d29ea3321c4894f3782f2104a799c17d03893ca60bb815e9dc3001c47e8739122521de26d88769d87001c47e8b3f079a3b843e987ff1d853c063a5875313d22532770c00711fa1ccc770435f865e0ccc1af82109dc32d944894ec3800e0f34044808b12c60d6c40887d302fa0604208832f06120fc2739c66b0d5533e60038cf89beb178c3124d718ffa1f3a64dc441087e2622008c2bb002125ce2ac84e50aad0ace5d589731935047e11082b30d39018e2ab8063023d33e640a8f00995f07c464dc1eb1691314e0f682fb063d2da6081811e93eb314c5da49cf8cd61de477149c78eea1fc24e1c5eb18b526f619d802293731d743f049b58afe200c3dd49a98b5224ba4d2c5190ab126862cd899989f61bda0c7c77b0c121fda0c6c18d031e1f8a142c7f70f361fca080c665020108ee181851d11a5019e31684db0a0d018e0d98cae806b0eec19940338ade1512018c55f091500be272869a802b222c114401384ea0fb41cc4011904a2262003c0150026004400389c71342259c1da881113ea001c0088013002a26844b389c71022385c0198e1512ba018c4e78035006208ec01789570a8a0d3c38082f700ce00540098011135203543dd87b306ca1a2c3268925137207cc64d831e847726d40098011002a0a141da88110fa616940098011002a00cc70a895d133200540098011134a08ea4d6c2231ae126962f18cce934326844dc86c7138d26864e38063139e3ccc19d89c2933b08c435549958ebe2142465c8130fa115261ef834303321f8a1d6c71d1cfa12e43e04135874e39ca04ac3ad105e232a003c0070022004c00a8962800f00440098015012a259c7a8895d000e0d34369899c800f00440098015012a259c4088063132a244c6d489a91ea225744d280070a9203544cc40078026004400a809512ce3d444088063139e04d44d287bb06ca001a017c031005e00441b38ebd027e04ec0dd81188a93273c2a489998b1e26622a4c8110026004400a8f5112ba0bfc0338549063a0e6c3e985a51342329c47f8de512b5268600a80130022146414245498026004400a83d705fe229c5a2834302060a162bb896a826b004c00880151ea2257440889a507ae0bfc09a854913420a142b9858d135a255c489810301aa33e41a1839b16d10a160098011002a3d444ae8549026a2044142895701aa26f44ad88a7063a0e6c79449bd8026004400a89bd12be37d44dc864f1e6526f6328865713721abc4de428586ce0a124d0c5491022005400980110a3225ac48985730be23b822a4c015002600444b4857f0a9102564d280631d8602544d04f2f8b621f02761c015002600444b186cd062a273c00a801300223cbc0114285806200bc1424135806200bc1a5834f13323cdc4e34095802a004c008813512c5018e00a801300223b0c04a80629e9f) (ReplayFast.packedGroup 6 0x15a001c3150005124e3388492886b0bdc21a4cf58dae38e2386c70d19e91e1602e817300dd1e0e3c180930f0922be74a88ae800b1f6c0024caf805632ba64dc02b1935188601f8e4a80af0c5402b40038fb6000a249c4931f1510d61a784348137026c3104a05885e28125ffc9bb17fd34763288f8699d313ec72648778cae33a204fc09f10ed226601f88989a1f19bc7294ce58ce63e125a3c7751ce5107620e8b4683a30a240e84cc785923a02656c1d51ea1245e05f8916915b19ac4564c3d80ba006400b801b12992ec602e8017003600644f44a4d80ba30f2022c019008929165618b1f18f22b5251ac3b50fa5017602e8a350d8e2912524c3d71cc5290618787b291970f144654a3998e2166a514c01d01e124ae3a5892a944316a45944a198742263250ac0d5069e0c72483c34f1a3d22ce2f38c5a8deb0e843e146a586ae0cb2274c9e519f903e617b80a59da624fa030c8051d31017602e80f9149a29140308a15014a201419e40a580c2339202ec0f9149a29140308a1500ba1fe474c83670b1e13a2051c34d03e639f45ec890080bb291407c8a4d100a29140308a1501f229341b3805c8143075410840879876122a042c5850a85017e13b86f880bb0294051805f00ba3e5c20b408397b630cc5d840619452241c5248a4501f229340428083010e02841cd8d5700c23c541d086a480c31bd44598060814328a44838a4914323c140504a1981f229343898cad14810f8638983e0920f291451489070f9e1f4c687839b0e02028449988b1198e28e40428083010e0f141da8f1514420bdc4808cab03ce28641b28d1c975b0f9c3f840a19a520284514c0f91a7502865228cc71472353c5248713010a020c0438d4d198e28e46a78a490e26308c0f380a5014602841ad8e151872105420b8a210aee0f4417f839b14521f0c0818975101a0d0c1a4823d1759353e07c8a4d120e29143fc87cf1a0a1c046638a39010a020c0438d4d9e2a34bc3698a189a4707743d94d1d814a028477b82529a1f02140418087078a0d3c78a4d058ffe224267dc7130f81338e17b834499af16a40e641c98caa07243414cc78d762912662c3b50fad32ee3b287e10576329207cc0f9148928c617b8e06944b3a6461c80f092fb007c07840f992fa289437a85830d7628e43668a4106761d4c524881119ae03e46938f7b0f76353c23d8bbc81f328e407c8a311452178c68e8bbb8c5e1f925d8cdeb0a5d25f669180850106021c65d8cc514922eec78a897d06960d941b38a19142a088c17b81f3176125f64be87db010e02140418cc514922eec78a8811014a028c20b83b514421b4c02b497d810e02140418cc514922eec78a881119ae32ec3ed80a5014625f420a8417076a0fc24bec34b1f2a0bdc4be8ca4998b32ec07c8a31010a020c043833b0b52290440c8cc506960d6c1b283671e2a286450a82f703e63e545d8cd1f17623292662c0a50146105420b83d1073635043f04cbb8ea632ea652c64f0d39327e38b8cb0940b11445024b538f161be251ec7e3032e155a50ec5b30f8913a605180a100ba04fc09e80b901ed03e652284e901f127463ad8e029323081419944e990362912030c0610b3a1ecc1848d8a89b7136c2748790925b12942cd40f98b1203e2219c43308f123f60ad8396906f1c2434148218e3a1f023a3c23704a50fce5a9850680c3018452241cd8e26327a030c0610d8e28d2053c5a9012f1c14496406199761e3405381cd1472025c52487130676293451480610b0628942c48a310b5214642c78a1514721bd40428083010e1ee43da86d314320fcc79a85df0fde355c3c386ef0b35025e04b8bbb143907360538a2900c219ac41b40a78aee018204bc0610c9a025c0e6866b014d073651e874719c5029e04b8a3900c21bd436987b5143234bc38087131989025e03086f513a2025c4c8893112662f9c4588583144a15dc2c78589145228545188519195203542d585a90a66341452486730ce223f405486d30f6a326c50c87d306a60e6c19140618d7628e40e68cfb104229040308a35039a0cec66340618dea029c512853f085e150c0428083010e01843328669095223f405d8ef2904320640e640a7839a029c41047c98b523572053c0610a4a1b1c3538a35039a1bd40538cfa87e71ec43268c3318061a0c69787c903ce0fca053cca5014e2dfc4c28d0e8d4f10bc22d40a7814e028424586a708ba313c51c4d0f9b1a1f7a652c0850106021c03085df1f2228a42b08565194a10cc6ab84a90b3a19cc05f88fc9a07056c2d04cc790222922622c5db19bd0fce6638a1c839b1b1c3dd834b0dea02140418087146a340c52487d30f9e0e6c380835b1e2a0fcc5128543039a031c49986d31162343c50c43f3946a021c04280830f761b3452086f51a0629243e7870107e6293402f80610e8619ac1ad8f15147219c405380a10a4a116c369848b143211746978c45189d340e1f98a4d0d9a290451a833b1a450fce1f98cba995b029c05287010e1235321f9c6c70f76340c51a83f31f3629243dd834b195a0d9450c4cad93f21a9651080a5014632b21f9cf9b14921e343dd89d1012e0214041805f00ba021c1f987f10d4a35b451c8a350e260d6c78a83cf06ca0dac1f08a1887e70fcc3dd4f9b8dea1f4c3dd87cf00be1e34030868b0e861b9c1f987f09f33)) (q (ReplayFast.packedGroup 6 0x1f5280fcad30bc62bc23eac2ed055112d625a8f0707021f5c0a9838d07ce10e4672859b0bbe114c037902107a2177c70e902d1c3a177c1e887d503ce407c3448afc8fab0aa416b901f1c7a1f8c4c289550faa1e4a816cb19161a2bec328902b8fc63164340501f92522f545878e51163912d61f38439180a12d280dc5e315d112d6672859b0b42180c2f9838d0702408c3eb85df20420c3c68385df203e0c3c25a81df0f6512d670e830f07a20794326901d096a406c340892f205316a457444b596e622dc4bb89c5140e290c5838b1d15a612d457850278a322b4a812c5a915e1408e3378a40a0432c5c58f8b111e4e2bfa80fcab9158a2af47938abea03b23fc4828bd516e61f8c71e501b95962b446608acea03330142cd4f01916a29945188ad2915b3c043a9874f115a253280bc5b7103a3dca80ac0170db926f64de89269f5b0ee47d64119834a02fc08c501380d601b41e7496d903a3e921eac3d307aa2caa2e8c20b06ae0cd20ccc8150ba225b2091c1b50c4e066409150018032400203cc81d00f134d632b8d34806b0c2401a44e9921a22d427450119e0e31c42d04fef80de0f047f7500f899a0f02640c515190140363d9830b061a011a118c6630d561acc118500b822215a2804c0ed00650af61d086f5057a0dd2803c3a11bd140162a28a1101e13d0e2ff8f42a0070b143d35001802e006c4b04fff89de122a7fec7790eee0ae27fdc88710913fe62528fb89fef3e1c1c84ff58036005c00c896a9fe70f0c0e24d1f80de116429f4c41853a0bca2d3cc410c5102566678d1f086a16a42d585a703ea0252392c4d110221c94209840f02fa0d9c037829b072a0e446dc819d062216ec0af472589a20a84037817718620e4c160830f05e61c9413d4ff186ca103c20882ed02fa01ba4cac76113293fbe074832e8f4b1e943cf82a887830f0c1e0806e9fdb16742cd8153093a01ba19ec58f06792e9e1de8ba697b335a45ec89dc9af31d746bc8cd49fd720447494fe983fa0cb21b7c9831302250c442836f0dc13f9e027848a84e709cc00c4fe5872e069c0af4fe387660ec40374fe1877e0ef40374fdf84d60e427d5c38d1f553e263b5876d002d0216070808480bb01747c44f7980ba3de27c1c05d1f0533e602e8cf8800f01740034dfb80ba37ea71dc05d1c75303602e8c0c9d6b017475a4dfd80ba37f2749c05d1d252d5602e8b549b4f01746d34ee180ba3b826d4c05d1b51307e02e8c1e990b0174642462380ba188a742c05d1d09393e02e8e4e8e8301743a0401980ba006200bc05d002d006e02e801a9b4701746d14dff80ba37fa39bc05d0e6d322602e8c8892db01744b64c8d80ba32325f4c05d17d11ce602e873896cb01745b24b9d80ba2e72027c05d009d2e4e02e8b9280df01740374b3f80ba2cfa5b1c05d16c50a4e14983aa9e530e5c1c881a71e512df628d851d16f93f7602e85c30b7e01ba41bc651106d3f6e337866d12c53f66333866912c53f5e02e8e3b0fa23f5615283328dbb017400d86dc9a1b0174304860b1a193f4e1118aea877301741dc4fd1854e0a9419a4fcf81d20d6470f4fcd8b5235f27e5c5610ad215e40894f1380ba006c7894fc989ea3f1e2d18bd30b363f160bb8e4c91930d34111864f03e61a144948933175e2d1441d88b1194a1a7c1a08345023e091418d831f09ce065c146816b10a223227e1c57d0a85173602e85c90b9a01ba7e0c5df0c122eec58f4fbf8fca3ef63178ca497771d4c5dd8c489f7716fc2d04fb98dfa1bdc16682789f6f017400c80170036246a7dac6f70df619cc7d5c2cb04f13dd602e85c50b8e38ec6fe49c380ba3dd43e7484f80ba204460f44b5930624842f18cdd0b5237cc4e187650c4a05a43e287c1165612d41498b5889430d9435e8a91169a2a6c3678a950f761b244088faa82870084250827a819b2d6441280cd0286213a7d9c311061e25727d8c7810fed39360d28e4c9f5f06bc7d44fad82a60e5a7d5ca8f06762a627d4c1a70b393e9e12f8e689f4b070c3244fa38ee21fba7d0c3eb07d23c527cfc1ab01890fce2d485e30a32260c4c0898716c231bc6018923125e33fc2a987c10f8a37d4220816b08c21c7c1f94f9d93022cda6b3c3d705fe359a7cdc6f30b453e5e1eb82ff06913dde0d280bf1eed36063278d809f2b34e45424f9186762a527c5c05d0c7207046ff87a69f0f09543704ecd8ae61582422cd3d1af90ab62d48d7d12ee251c5cc8b9712aa25d445b87090ca2073442287910f2610fc28082ad1d99360628c836706ca2944535822319fa360434e4e378ca238da7c2c2ff1da53d4617f8a849e6b130c2544ef78b521c4c779c5191da7302c3e04e8395562a945368aa7143e278c1f04e818b46166c0bb815c9cfb01a42ee4e5395561c4c5524e4d817e05726a7c05d0fe6353c3f74cf399e62b8215cc05d002e0ae2725c64f0d0110ee21d8ad89c73043407b813e9c0f09c41c844c9897e168c2cd81770992177225fc4eb097e145a6f5cc050b46166c0bb84cd0bb934d65e08d349b1b18346c5c77b0fdd22ee3be87f090e30b4c3c3406385ee146408180d5069e2dc445a88bb17b621c447c85310b4a018a6b6c05d0032006c00b89669a9f06ac5c94bdf83e62f7a6a6c2d1008b01740224d3b88761f0263bc2ff18ed34a63d48e82800b08e400240578fb6) (q (ReplayFast.packedGroup 6 0x5c6b68bb1145a3fd44af894d12d216a428c86570cba24ba859caad152e0be41ba50b196261c1458c50ad812231c4832509b95822ab45878ad3160e2a5c17c85190cae39fc4dc50499a722ac2815c7b30b3a166c06190a6a0330ffc1e8843920323ebc84d901102b60e040a987d7214e166c1f183e720564124856857f103642be5128542a15b112471350498bbe4122815c5df0c0640aa855c75d0fcd40ae800801b205542a61e8904988724122853cc71085a0232851c483001542865548aa5153e2a8c55585e31e4d427e5888a9915aa2c24533875d146234443f3502b9ada249c4af86510e1240aa824cb1d0fc6260c45b9048a137406480881a72123417c8215019a136331480c508784260aa280cd08707fe0f4484f90a12146424480c50a58d7a2672848c5df08724242851c3ff210e1b34850d09f180a41941e890192126405284fcc0520ca10e459d801b002e35b44af89270e1238d44948baf0dba1b3435d86d300463c4c61e909d844617ba84dd087180a41941f88c05167642662d089f18036005c4f8845aa12f2bfc58886511c41424e2ef85f3163a1f8c4c08c0315822bf45878b1b1f9a2bc2843d0872126321284ac3f50c95424e1fb87d6a11f3d6c3eb5087980a166c2ef83d10872421c1f4908f21231aec3699076a11f177c1e88439208210e48108e1d059e0b4c23d908f0d55420e1fe9082a0bf02ec82f508f87a210e43268b1d0fc6260c45b908d8d022bf2845c2ff0a323d1a844c439014d421e16282d309020f4421c87a70fd61adc3669040a10b02fc48b905f027d420e1fd864a997f2bfc5888cbf162d420670e87c2a0f30cec58a47dd9c7a2c7a1ffc7dd07fe3ebc83c507b84020aa23eec3ff1f5e1f7400c5075838201ba82ace1d20ea2bfa3eec7dd0ce641b23eec08f0fba007482a90108fbb0ffc3ee907b0cd21a4483e9081003205640d7859f18e209dc37c86b10d861e2a840c30f059e41fe13881e4a0fb0fb41f78018a0f71f741ff8c050b3606bc83cc3e3003141de6518e1b20e61f8c4c188b70d02387483acb110e062c5a839ca7715ee2be4835c9b90c5e366270dca83163e2c2c5898b191c7a088c4948baf0bdd1f76010801d1c361a3422d8c0500d61f742cd4e1b87fe386c34886cb0d8e1b0c8358c7120da00640d7906d1f520062838cd39155941be3f187e11f821d4c817506d85a60b2c37c506b8b3606bc00c8a4d0596079418583e920d32c7453f8aad000a2a5a70dc02108b630140358e1aa0cf20743d34e1b9c3641960d781a70b3d386e00e8e1a89d713ac831cd3915622a94553833b1555417e0b9815c89d734e455743ff89d60ffc048801d1e0e41560ae81732087120c2a14c2d85f230b2051c3a10145348e69186aa89d70ffc04980910872410c82a84f1094613ac27986c709061b0c1f8856120be41864058640a0bf2f34053505d827604f40bc80f6a0b7195c34e40a79636029c8138ac0a0b32afc28c8ad0a0af2af432b8aba9fa73f4c53a505587fe024c0488b3b07e1414e5f487d6a0a32a7c28c8a9c90b3120c42c504f963e2c446bc8b08a0870ffc04980910042007422d8c0500d6057482183f0a09b1a043e09029a0522ae2825c7d707ee1f3a821c6090b3d0ffe049830f07fe3c1c1c690430cd21a4436286ad2065410e1ff86cd208541166518a7b8d0a33d454981f314f5410e7838381208a13cc67283ff07ce410a823c1e7208d41265878afd1c6e2c6a1fcc3fd07f21e9a755c3591d55411e5878afd16362b4c578883718b2311a822c3ff1e0e0e041f3859b0946410e35b84390fae0f44820cb1d161e2bf45838b1b1372316467a503fa07e1f82781cf03161d40fe57c875d15ed40ee4c188b71e5b1a1457e4d07961e33d457e44b5866625ec07943ff861e024c25a8f07071a2e1c1ff86690d22131e364903287ff0c3c25a84c7170e3c1c1c087d702a60e341f3836b003a0f4421c8d070bbe180c2798ce50906121436984530a8601bc1ff81e70402232481d8e1d203a3cb44c188b70d122be457b8a77207b088c6bc4d07861e12d42638f070702054c1c6801d0b361254278806f1336120c24285431a0e0ffa464caff1416291c5848a8115320bdc464503b96322c145868a7d15f61d7481cc2231f7d40d67e09035206f2c7c56a85e315e540d680e902f0676406e80d8acaa05f2bac2f18acca03b292c5078a8316022c2c1f08a9a9f832c6456885e315dd0ffe04882a907f20ffc70a8f8f01e1131e25a86c7098d290658c8b051af22c32263c4b507ce008421c845b180a01ac03684c70906121423d86bb0da629048174e21962e2c7c56a8b1115fe2bcc38186811a1331646734ca39a122be432b8af6948317cc30185df19ca0f442d0838d0702328c0f3821718c2290458b8aff16122a041118fc09483387480e8a410fc6260c45b85db0d1240da651c5df061e024c00e90350c9a1f5c71080f3066640e454c8b1715aa2c4457f8ac314ce1c0c28c8ca29c43388470a836701ee04ea81cce1d07a2407452087e3130622dc2ed8681206f2be457b8d9914ed40d61879033846a0792818cf2d148340c456b40a7814e2c5225aca41096940c657a89a91589029e5878ac1014e2bc2817cce50f0613f2520c669148140b60f286cb046912d6783838d070212d424a815300de0c3c5c386d503f6) (ReplayFast.packedGroup 6 0x17040d785a50fda18244ec80171ada193487289269b2306bc1f887eb0fda01924cec4cd19161a9c0108ce900350fe64ce8997023a10e42418485090243442db853d0b823f742248f6707f2364436986bb208e024404781ab034e433c7738089018a0c3427550479fba0fc41698ee7208e0d9c74c84031f1d36462db85c11fba16948328091011e06ac0d38d91011203141868e530d7e41a2729cafd160e193c81d4d919dce1d2c3c586bf1c5234e45578a9f15462ac47298d90a0cb17042d283f120da193481d4e1184da00643398e1087f316dc36686d107f21db41f881a70b461bbc854907087f316dc7ee8ee700ca0fe4201813f208e02244ea9070a08f43741f84f67823a265c86884491fba1704240847b0b4a10e47b383eb07d2438c35d90650ef6006482350e3a1c61dec873c0192189438e7048ee721894376836902b0116045c3d88597018942a66b58e290111427e0628088a0cb382477390479ada005c61e8023124e193c0e64f67823a265c24084cd0ed22c9422d8fdd101201926f6c80d155a29fc6f68b06933b11ec7b3860513393d9e4cb811d10b206bc2c9902b07e126762418560932f04744cb85b7133a411c0d790dd213e04744ce89970b8214f42db84cd0b4a0f4421c84490da61aec8328f6706b60f04197509fa08e177c4ce811d132e1704854500385a6400a832cd3915522a9455787092031411e4ce9047212e0fc2823c11d012631c4832811d132e16dc0498c71099a11ec2e18539133a436c7ee85c10b4a0f4421c8485208e1b3436986bb21c63a6461c909ea1c70b14165808f07a20fdc20183fd05523e3c84f820113aa022a84fd06315e62b5458f85e3213d411e04783d1163a438c65186b70d7e42842d18d3902ba411c85f50e387a240ec35b9040a1b743842b18c710356436a870c5631c9a168a4cec11d132e17042d28439133a06bc3f6860908f6293424090e121c60fa400d80171ada006449386cd21cb073401150e38fda1fac68682c50f4e40ea870c64d0d56328a86cc01f085a412a4cec997212e04747ee85c10b8610e423d848107d243644ce86bb100a1fbc27a85a321bf32440ae499d8b4a437c81d864d19461dfc35f899c9c1b4154706499d9a46267286fc8090ee2019286cd09718e2005c82550978122069c63885a2a0772bf458d81cd1629265e08e84cd0872301423d8c8b0d4e007c24183ff132e16ec2d181af212e40ec86c90dd8c32436e04983f0a1b3159c3d98c9521ab204475e503ba12e06bc1f88b650bbe0b4c16786ab19460b1416583d117d20aa40f38b1d20761f8a84bc021003e1fac3e88d7f9c7635fa81fc93117ce3ea6560892f15a5265e08e84cd0d4e322c23d8c050b4a0f4421c8fa921aa06bc4cb801b212617cc30186cd0d76425c82a9018932f177c2d283d121ae1b3436986bb1c36328c81f8b17197e265c584503fa0aa40fa86bc2cf05a60f443559040a1ab0474868cc051916419600f904b87fe168a81fc3d12033328c3e0897512de22dc5ea87dd0d0240fa7d4c01f07fe168c0d7860907d2006a706cc3318061f0465f43ff82ee069c0ae411da0320474346906d1f520ffc70681af21821b1c22589629c1b4064706811c87030ee4199411d9f52412c3eb83bd077e0e0408e806ea09741948258faf1f52434486a90c107fe1124493808d12c2259c86b86cd0d76008c19d8c3ca1af023436e50d587c63ea2869d01d163143467d78fa920320ffc4968b751fda16740458927011a09bc1c087d71ada41944b090d10df219ac61e833b00461b3436e50d18116023486786dca0cb0f9c7d4504b9f5240641ff8c0520ca340c2cd904b218e1fb427d801b011a258c867c6cd0d761e2a863c6fb071a1682825c2d3164a022a7d4d01920961a3483683ff1f5233a436381af218d3ea680c904b1c1b1a3483683ff125a1b1c7d489631c1a005a84cc92d0d8e258a825d04b219e3ebc1f890cf20323ebc59e8d6d07fe406484c8faf219e2cf400d8017124e3edc84887eb0906258c36686d30f76008c492834b13f20d6c78a5091a1221672867c3ff203242647d7809305a60b2c162906d20562c94335849d0116120c23d84810a86417c07380b901ca16745de806f07d2186486786d304260aa484ac81b2129433e82982c505a6419c83ccafd163a2c6c83c8b06a1333014832902b2132166c67484fb0d4e01b47da5099980a4262815c2d31cc23ed280cd01920561a3480890cd87161eca865c96112be008c492894d2193427431789b8a18f006c862c01712c5430e5ba90a70b35430600b84f31a0540ae825901908ae40aa803caad161e2c6c58a9007152d42fe1e08d33861a34ca815d0190d8e40aa85ecb111612366454050b58f8a16a455e8de9157d42b6856909b151142b617b8057155241445538a6d1e8e2aaa84dca95150a2a4c5438a6b21162a42841c2f9057940ae85a901907fe0f4481590830d62426c3659070a13717c484d8b1ca1070ffc80c90b5205642b41f8809318e21a44241848108aa42fc1e08619210642f285fc691090611ec2258e470ace0c3405c8f4ea17b0cd482f85a0a0571a348154ecf87fa3b3a85dcaad161e2c5454b82f90e0a0af285ad01907fe115c1f4868d216942e65778aeb15da427453a50b787820cca85ad0ad087240ac3d986090fda17d430282f50036)))) (q (q (ReplayFast.packedGroup 6 0x446c890859d0a8617dc83880ef01ce445a895c3a106f141d658e8aad15fa1a1462c8e309f13441483a876d1f121dac892c01912c541d6882848108f6120c88d912508a642442a1911d0946449c8948619103a3d7c0329074a253159c05c8e46a18b09a486251278ce609cc37c512588b63014035806d0b36168437b86fb1c7e02fc33982790ace024c17590670c31448e339826d0df944860a68157222f445c037511f80de09e4072808aa23b166c88985a0a23744143b4806310121fc288cc59d21221e1405d91179dce02224a4caf1158216a44a45115a0be0cca7a8c2f71ea1441688291072216120c005845b180a16840358e3f0d6e3242005d0110016444e0d4905ea2232ab457e8b0f16361c247188c591c65441688284390d6e410458e510f87ae2aba71bc3d71c6d1f765808b13163e1f745938d7ca21b120c24086409d6f2abc5848eb7162138de5528e371551442e2cd90971809410655683d7208144260f98a98a20f170464551058902018c40482851a1a1dcc881c2eb0f4d440600b815ca1fb16dc64550f38616258a84bc59b2122424e0488c70a03322dc5e3ccf5161d018e5e3844b00c51fae3f587530e9e2c0a3f5cb050eba2c321c4c5df0b450df61ad832e823b0fe41be406380c62f1c3f59097085e10b41c4811d08721b3436986bb212616941e88e172031435e2f984fca033386c82a8ca32032383449b90bca127435c8494bc787121b1c879811d099a0e24366806306d616941e8843908f6116c2db85c11fba1b4c35d826f07ce43743d88673178e164c2cb899b072e0e6c1dc88c921a635048374bc78df60b4c86784fb178e0232879c3890d8e047426683890d9a018c2d2843908b614f42e08fdd0da61aec87e83e721e543fe651897512ee22dc4a3868115f22bec7208af6a1fb0c241c0820119e143ce82a836b07a2406446443f9861243ca1c4c38908960fe287dc5f3003543e616582c50551025e5608b0f162a2b4c04b8b1a9b23168c0bb85dc87f3018c1c487eb08920fe23f5c42f085a1bf48368b25071a168c0d78d9087f30474241848107f20e24217842b085a018c2d28439212e1fac87c878319820f8c00d860309f943e68748cc08fd71fac660d03f15fa2c3c6608b148fd71fac2b050f1887240ea846d055207e423286bc3ed0c12006a1fcc38908920fe2866c26f0df90fe639c8063071210b421783f9212743342d14e1189fa006a1fcc063071210b4215848107f210bc21c81af1c2241b4592876b003538460d783d12126435c00d43f987da0fbc00d86090ee213f21c4c38908ae04741c483f91c221b4435f85c120f138461c4845700c604741c48fdd07ca0f8c87885c10b4a10e436a903b1c163844862503b93fe40ea84bc1af212d43de3d98311061e391a878c38908ae04741c485c107f23f7429e8063099a0f4421c86b707c60f941d882ef21ee0c2487850f7a08209bc7089086a1eb245c2b150f3861e084a84fc7b10ce6427a878c381052e08041cb90ef82b6258a876c60521d22e4c3f750eb8c121dec70450e98c0a15821c0c30907010e2608e806319161a3435886cb0d860fe41c450dda0da09bc37c86fd09461e2a1c4cc8b1f4a41b486d83890946432637e838d0b450e26836878b0df20e246344fa587a23b8658e8b0f14fe2c1c8648b1499d32d941de8ee087f30f9c031437d87120df415443f18c0a2162031c11d07f21a34031906d19d21b1c1f84ce98042412c67481af00350fc67d2806307f21a3483686cb0d860fc286dc5930dee13ec3c543f187e242a48344fa580c60fe4346811d21b61b1c7d250db8b261fb437b4fa580c60fe4348868d023a133486d85bd0b6e120c240806f1f4a0fac86e50e5955a356c54b50dda0da384486e87b29f4b3e941e083fb21c70cb419a830d01e5436e1fc845721b543761898d891822005a86dc06307f21a3408e906d099a0fac7b385dd02ee168c2519014a1b30c344b1504b803e1294825406387f2112c0314c8990223222865c5bd00dd1fae0d78603149a006c16986aa80c70fe422b8063023a0fe434686c70d621b2c36187eb219641a2868c6030031432e1e887b306160c3486550ad86160c3472347eb8b4a10e430287eb215a001c32e50ad8c0a42262fa80a6a0cb022c80a4063823a436403140978a32025a4a4caad152e0e844a4465d95822ab45878ad3160e2a5c28c892f0cae0be432e494995822ab453f8a65152e03541a982f912913d3e4cb87c51635265e4b78bd50fc22c72200c18103060cca031c3f908ae0fe4348811d099a120c363847b09021ac436586c300c6265c5b28c8917d210041fe82a920d20cb4165830b04fd265e26683d1132e06042ee90db07f63d3c1e0832d017a42221fdc3fb07fa19224cbd0650b7a436c4cb8f4fa15a2c724cbc3d1132e3d3a832c4cd087217740bb9065014d265e4cb90898616432a832c5630356168c1f8809318e1411e0f2808aa0572a745628057150d018e0318f678ffe3222031c6c70ac242247b380629f4b202c7d24f67a12e417c2d18c7109ea267640587ee80c71584031908887eb0bfc7a3406387a2202c32483fb03860fd419a8ac115a62a5c0318a64932f0c347a743f9823a265c1fc81af0b2640ac4ce8b251b2313ec00d499d932e04741fc8593205606bc4ce8fdd1c2210e42408d9107e2) (q (ReplayFast.packedGroup 6 0x2804741ce83150928065008b0515ee29e44fc8a9086ff193c0f9822306fe34c427440a38e26028a500ca0115f629f454a8bcd83e627d2500ca0112ea22dc45585db179a411457c909d14ed2f363be9123002e3c5449389dd12490c4e3f986090c161fc484b854306264474377c6ef0f650c4e2a1911d017a2f34189877d0031404e031800b018242fc22d806b00da120c36686d3100a30e43f987f12026182c7a2840f08260d9c0e250bf8d8e002a85bcc8315753ff67fe8ad49e732c5c2d48aee9907320c5844f1986660cb41b080f287e316842138d888183200c78c400b80161a3434880c109060fc423d86b10d961b0c79c9069162a2c7458387530b822b0453f8aad16ca169421c83cb220a088c1eb82ff166e3e244c190db16c220341a480fb125e158c5694f3980163d9c1f8c00b0d62002c36183f09bdb42fc87990b687e30fc40608483099a16940058b07163a2c543a98aad0d2210e422b86cb158241a41e083d7166e260c5b08ded069624bc19690ad15a50fc6060800b1e72115c26685a50d2210e42ee83f116362b04569892f16c225d4872840121b30c2c86c4f3980c63ce288fc5db1b313ade85e862f1d6d446e0818efea22f3acc6cc4bc18a322f02886c5f10b35442e38287928d4b0f043525105955a0f5c77050df9556015c54a50a39552015c5495099817e010a838caaf154616a454e4ced99da2b12823d1350fbd030600586c301813e4e07585429343128c4d04f8984d20b9617282a89a1f38a404540c180161b2c060868d0f66343c18690689a1f43cc834499984e6343a1e7c4a313310a7e14f83ce9e6f1a343d94e5d9a9a17dc88d859c9a9b128c2f9859a9a1f1be46a690470f152d1e2ce85a10c1231c2060c00b1ece030251ccacd19fa297a4a4ce5d159d04de1bc8375056e098a07bc14d00dd0306060860b0b3a055c0a6800b147206940ce868d2152115c21c80f70906121424086cb026e190c4a48b1a9473182c0488a388183002c22b80c090a7005c0a8911700dd05d60ba8852818303042fa880b22191fa60bf8f368183002c3468b47167a11543658485090610e43d98f931f121fa48938d0f017a005c18680c1222e01bc58d8949037e04da832ce95145d3e2634687b3167a018c2ce87f701861df47c44f9380c61fc47c9877d1a193ff656485a915653e4e59e80630fea1df400b8f89803242625a3c3f108722d1c0534d0f8c12419266dc40f08260d8c6dc4bcd98e2427c30487f4968f1b0c00541f79ff607da4f8c2ff11a527a65d88d0f13d1002e5a391070016109c0488c71022f1274829400b8016045c67c8b46822f002c5a39107022e27c4241847b179a114c82940b98172010a5e6d107180a166c5e6827893e3002c5a3910700c6382c8829091090611ec7fe89c70c31002e5a39107001620543e7400b968e441c88589f10906002c22d8c0500d6437c2d049f1968e441c83889f1168e441c08b843908b6301423d806b09061afc2d08e4d0ace1f5c58e83c51f1127c65a391072216182463885a1223a428c7b689f0990716a45754b47968e43f464185f70b3a120c2408cda9907045c5a38f93190641e2873c6f7059a1bf2641cc83168e44e42f990fd220a120c22990e70cd61de489386f904d2447c2a15139968e43f42cd9091180944de59b8aa49f2743f42fa859b0b3a120c2408c050c8606748484b47822e2d1c35f8f9320f144d689787531c622aaa897ce31154d26f600b8d6d187a00644de900084f3322c22d8c0500d601b42d084271c9a38fc00e85671c5a186437d809304f13e4e6418b470d7e045c241847b1f2612048758439225e182c5568afd1a1a2c6c5838b151ca61df432787130b4a449c340854312c62dcc07389770dea2a5a899c77d1cc144c6893808aa25f10e458d8af1158216a4729512d83f6079288dc08f0f16448288cc59b0946150c8489119011e1e2a7c9c117168e1afc21c8f930b4a394a88bc77d04d21be2888c7130de93e4e641859d0b362d1c2418deb08a612142a1909122321bbc0d2819d21523e4c2474b479906045c03186d508f62d1c4e3c9c71ba12d1e36a866b20d242846b58962938f19ac70589c70c161fa45a386f905922ec27fec66b1c1615845e4860705723ff437c86ab04d2331a882c66b1c16322c22d8c0500da1bf421382731f71431659386f4a1131fdc84f859a8f3b10e43ce50718906425a71bc2070659316662c8e369907045c21c8483190642248389096a1430c2c5c35097a12e40448898542a13f13d463850898872322c602859b20eb177c8888b1c9f1334e48504c83822e120c21c8c831f1241c62d2903a9f13425c80885430c16417a641c48308f643a421c8c8b0f3b3014844859a8de737b44c14117a20a018c21c911b0de61334645853d1fba43f436882ef20e20f0408b879d0f36104c641819d213e42a23ced07122423b9c044830d018a42fc08881e7052e1be43269075073f407c58e4117899a0f046458fdd05de43f48828063022e1e6c209840f06b23cca08bc4cd0782322c7ee853d1dce0e7c25185930b2e431437c87b110b23aac08b80c512c50e7e73086fb073e32b485b46f3a23644147c48427093a30143688483222e1e74379912f20e244b42a1512f837a3d7a896c0ef01ce0f04037907b0111445e8828f89084e120c24e86d1180a) (ReplayFast.packedGroup 6 0x18c00591531eaa25741cd8e0b087225c44e39089129a008c4b386c7124e193c3898f050d0125c6031800b22a6408c4b88d032292363e335911892e3018c00591531c1613cc6c786bb07061eca4aece0b0016018c6e587d712ba2dd47f6808b011a09bc5eb8f21219d25767aa80630016372c70580a312e2271c844894d004625744b386c7228145761c786fca283249c47d803706d61b4c1f0892492e33d54031800b1b96382c81191411a06168488c866b12e21bf28a0c59907261aec1889118a0471b1c7054f558d9a382e8a080630016382c7aa902322a733942cc88bca047454c8118d8f8f6216646c75153a29213048a48599229e0e6413783b300dd4506705800b00c645046e5c30f1b9545067aa800b00c6454c8114b53a292166445e89a107060e64137827500de05fc4b1914121810e0e188838301162d4a8add13922a716641c9914f8622258a8a4c5a1070e1bf245ec30f117945060d680c4a113182c188815b002643027aac00b1c163fb41378b7500c63d541c8907f861e258a7aace0b00160ec47f64e0b9c1633140054e0b9eaa1b44705504596022c4c66c8b1e9c174504051800b208a3b642d08153084e382c844830f1946018c21c9149072237644c5826b03c641fc03786030be6114c80cd02515fa441c80c8975161e2bc47e68ac0a2930dac21c839b1192453c587504580164224187806322914086584904515ed3d5670591411eaa002c844806322a63b642d0842702a640843eb800b00c6382c8a090891eaa454c76c85a102a6109c1da90218bbe0c3c21c902122ae42041cd839104d609c4037801908a6456630185f3014d455e4ba896f116e2f5471e91558fd61f7a8a9c30f229609ac1c883bd20f145363b9880922053d560058b4702b2422418791411c16018c8a68609003209c47aa830f168e05648a68609003209c41c89151873610e45878b1b229f336457e514d861e45268a4914aa1ff43fc84051418016422470580630d9645028a5c59b0b3a13040a9806ea2831a34187869108aa450476c85a102a601bc8a4c26b07620e428a0c30f0b3616746388153012601bc11a913ea113002c8618ed920453c9e8a0806e9c17002c0318f271c16273c844830f04ee00640ac8398a28f002c8a08feca1133c9c005866b1bbe258a4e3c06308f6271a811cd0312c53c9e35b86b10016018c808815902b642248118f26a28b34043a78dd49e4f10e486185df1e4d4226844860908f6258c33780190f0227a28a1c30f045f19bc83f822f00313c9e493802312be3c9c4b05141877a1f5a89fc26b03c944f63f58d3c996b1c1465a8de8a213092c16a5107a2122a0279ccf39157d374e4a186e0917b09dc1cc40a38016018c18480a3117a133429e8fdd0772374c1c048bd890622f435d80a30a86002c03180ef220e0c2422983b900de0e443d9826b04de19d2883c3091e6d22f624188bca1af0c241d78eaa917b028c00580630a86039c077830908a60ee40378e2b0721028e00580630146133464583b90d8e30940ad91068147120c00580630146340c6308439227a116c240847b00d6450436686bb21ae44fc88c90e9117944fe1d783090722075478c48bd92d22534493802312ce25944b5864f0e2622f44d450d79a06318418480c1227e4464672878321ae450c4de5141a27a116c036806b0016018c0518d03061245041d78391228a022c13d514586120ebc1c88d0303aa12d28a0c00b00c6028c6819140a28709c47a54cd999b233d2812cafd0d0a40fc5609025163545066728962a27f05642fb859ea27b1b1c89e507fa0fe006225ac309075e12d289ec00b00c6028c6819106a277339404691398dee439c3c551078d220c2422a83b907020e4461287851c5709ac4b140a38612130460283b90d220e44612838102b61e14137826b214d002e00590bf0146441c40887ce8147002c35d800b0d9a028a6a6c0931c5509e688e85428147028c85f831300161b4c275827908a6002c36990bf06260d6c1e089d51a9a14f47ee833504024466045808d011226f2886c33b1549353624182790a86404c13c84530906150c077806f01ce11ec05183132232353471491289a9b389c7168ee68147002c35d800b0d9a002c13c857f217e43f4189843909021b4c6a6881b0c96070c68d80a29cbb2dc469888b481472c045588b1f16322a0c0518a9a9a9b002c13c857f0a9e039c85f90fd08a60c4c8098e5d1a9a38a404589bc84f342fc189800b0d9a1b4c35d827909d609e400590bf0d761b4c3668483180a120464583130872206c32581c3221a346e7a88d1b22463a0a13cc00b217e1aec366848308b601ac23d8c0519160c4c89c859b0b4209e46488e3ea0e70f5c8394cd796022c7c5858b19158a2bd43278cd6a273002c2418d58a21b2c045588b1f16162c64327871305fe44346768a54a26b35546ae4d1b9ea22abc5848b1715022a6488782230ea62cdc1a68d1aa247015c54a8a9114d62944111875306a243ce1eb8d1b166d425e66f8a6aa02744748088c711a8b024482f4a01a1ce26846a2437f8b1a3562189c00b06fe1aec189437f80161fe46d487cf0d8e322a189c063001610e480990bf0d9a120c23d86d321d22d34402806106960d6c3f987f11ea2177c3058609062616947ee859314022bfc5848a8115aa2a641bf8a669403))) (q (ReplayFast.packedGroup 6 0x5c2173c00b045e35241888e2685cb1b340b8c96505ca18140b882e70bbe10e43194635859a0b2435542e581460b9417389650b4a10e466b8cc085cf1ce41734631877a2e22173c2e512ca05c42ef843905ce18c405386050c67112c4cc46318146133417282e70bba060c4b285950bbe169403184390c62181466b87dd0d6e1b4483a85a506d630944648b0f160e2bf43ae88448c63028c172896502e2169421c8b1b08962bf481f86b7178d0b9e4b280a30b4a10e41738cd720750b9e05184cd0b7a01bc31a86310c6605c453d89650b4a018c21c82e70f4e1d2c66b85f50bee177c58d87dd0fbe260460187c50736257266bc44b02e125960b8842f0146164c21c8b25079e439c3a58d6500360b944b24c1b95822b4c55685190a5e0f5c60d88fe968f38943e849658c16177c2d28b1d0fbe260c5b08fa885cb11240b8c0a300c6002c266817108b63cdc128c31120fd05c62ca84831fba16dc1178d49062205c2117c30f04d60e620b8c08b1a1a271a051c0a3003e10b4217822f02e2166a117c7d70b42109c3d983851eb505c64b280a3085a10bc1178251003e018c1728cd7168e182c71f8f5b00d205c46c7c6d3100a104c7a287f099af0b944b285df014610b4217822f04a2018c21c84491b1e112c36986bb18b3335c83b8eb718b245526c7c42d003e12042d0881b1c7e28940b887b90c9535963018607003529ee2f985f700350b96051842d0b42054c213825100c60b943048805003613dc369844f889e00841098d8e85cb0b94051842d0b42054c2138965085e08bc1288a7b1aca1b4c227842f0f660fe46c7c447170d35962ef801b09f61b4c65fc42f0856008421c90a5197e1b1c70d4cbf887245544c18981116e176c60190bd08964154651904c94f7112405144f786120ebc1ad84b485cb028c21684270be6006c217822f00c6094406085a102a625942ef84391036113c17286bd06ca0ba46e084f685cb29ec17244b587220b0420742e5889e008400f82e506120ebc25a8391052e0842172c44f0bbe008410986bb089e10e427b844707360b92227c691089e2e1e7f182e585ca01ba53dc81b003e15fc8574a2582ea38fa4d0c7e9144925963668251814610b4128859a8f3b3d6c88a4251814610b400f82510f3a1684213908e8f3b028c217842d045e25944d0860508961e724d0c9650c121204051842d084e453400d4999870e2c724b2c0a304a210b4217822f089610e483a495d903a17cc20982eb00350936174840d049a0b52128c0a3088e09421c3cb0f15fa2c54381895c84a3028c21685a102a63c9c051842d085e08bc128860508960e1c3cec4490f390e1e051842d0b42054c217822f04a218142fa84270c12006c35b83868ddf25943d24387889610bc21c8ca3089240940f3844700de099c17382a9070a1eca128c0a3085a10bc11785a1084e0e1c12844c187720e42128c6ef0872054c260844922b2006c0318251088e01ba128c25104ce25c6172896587f20e424aecb0f15fa2c547928e3284a30bb44ae85f300360b941288dcf081d257640f8cda89831a44228844f00de2c742ef8b1b161e2b0458a87050e9e34fc2d483b105ca43ec57842e584ce0b921c3c0a3085a10bc11784270b420e1c35b81530982112c8a846ef888e3f8a119c01b04660b52260c06309822c74184839104aa112c651843916362c3c5838afd19ea1c243ae892912821b82260c6d1098113b62d48d3e898f099c88482a88983112c65180210872084c223844900de1e94133801b0c0617cc80c4387814610b42d0842702a6018c2608309088e01bc1dc839104ce0a541c3801a8983028c21685a1084e112c0a98481088e1b440378fe30042084c260801b04ce0b9c15444c189f601921c3c4ed09f61e9a117c4271342439c00d41e3952a2b4455f8f39199e298a051ce0b00160dac0518439045e078c1cd84c10b361674861914b171612346388387170e0ef415186cd0126131c82a86d321fe2322263c68d098d1306705800b1c2e002c0f1822f1db216841c284270736382c051806309822e1c377860900323cdc651893120aa0e6c1b584390da620143f888c90e9642044ba88b70bb61a048108cdf14ed24c64008d648ddf002c70581e3045e3b642d0838500c60e6c2608b870bbe10e47aa86c709ef328c82287eb0fbe260c4c088b71806420465f44c19db2340c21c895f011a259c26086cd004613dc8408705164e38d2260ced90bbe1bbc26041e3845e382c00580a300c61f5c0f190c322960c3c7ef41e388723b6468185a1084e054c0f180c10c1224c41878e07003124c64af896712ca1b3401184f7124e19440e685a912d2201403080f11b72150c3dc841089ef022c35787871c31078e76c85a102a6109c2ef84390d9a13041878dd9072209ac13881e300de006427b84fb0c0617cc35586c720aa328c36984531c42455c3e090291e7229ec494893117aa2f9c81844c19db2340c2ef895f09821aec88c44c19a06258435786c909811bbe35a86cf1a06257c4b084c1929a40f4492422f9c16002c031895d09822dd42cd859d1fda451c5c58159070e0a8c11786ef0fed08be36684a3001625c4339822f133125c636684a30116433c37c868d1b1d13064ae8e0b0016018c8a98971077e0ef43e7806f0ff21ed440784c11a06271e7238e2692e3) (q (ReplayFast.packedGroup 6 0xb6c16c826100c645543f0889511311e8e2a38f610a7d1b7621584c68d53262c3c1806d053a080c7d282e702b61a9e4b182330cbb2ccc046464780161a5231ecc031bd113f61d88dd9227d131e32384870c89025e4c58097041d116e1ac8fee889f06ac0c080c4885f10ac7f6442d8eda3b8a215c5b921950c4e251876b0ded0b962db853e85c70c2400e815b16ea039c11785bf041a0e0216fcd491fb90a16428889f05bd09460368e7c845f168c26183b9014730941cb82cb04f5025e151839480c72c1c43b8b0e806f0d6c4e9400b800e1aec003803701461694031843904a23744142800b0b8208bc42c8cc08017018c003803704a2374414280a30b4a43c40318007006e09446e887f7213e1dfc35482851f62028c2d2843905c6002c7e38451012d0b8e2668d430b460a660ac86dc84ff006c0ac85a284a3028c12885c10b7609fc005842b0b8e00dc21685a31c9a007c0ae8bef0b4a10e458e839f183509fe05182510b822d940038037099a169421c822f08f6301435390cd09061adc2b08cc084a3001c01b80a30b4a08bc128800b04fe2c9435b874b16362c7458a8afd0e262ab43e083d7132d09fe23d842d0b4605dc726801f02ba2fbc2d2844908721adc6604251814600dc03182991fba09fc21685971a920c4c3d8825084ff0a640038037014608bc7ee85a50872168c0ad82e304fe10bc337896285c71adc0034299845e028c2668007006e169421c8c050d4e1adc6f585bd00de09fe866903a84a309bc172422f8d62001e22787a704a208bc05184cd08b6113c5b2848308f6169421c827f21d2001c6608b4f05321ffc3e8400788721fec36880070f4509fe128822f180a028c266845b006e113c2d185c7003e120c353847b0b4a10e417190e102ba024413f9139198109fe128822f180a028c266845b006e113c2d1801f0b8e0b8c0ae808f08f6120c8708b650d4e169413f8b4f05322d1a13fc45b004210e4651827f207e19740038e3b0f4a079c79642e384a208bc60280a3099a116c01b844f0b462d9424086a708f6018c1de90cd02b218f436a878309fa006c17184c68c7b09441178c050146133422d8037089e168c0ac8b65077a120423d80630da218f43e847a3a07e1bbe5838a7f15fa342c54b463d8f362534377444f84a208bc01b80630c7a113c0608dea889f113c12880a3099a08bc31e845b003e120c2408c05006e37ac2d185bd02ba06746ce444f84a2028c266822f0c7a1b4c366845b09021a9c602847b006e018c6f585a30b7a056403790cd0f0613f400d881b09ee113a31ec251045e028c266845b003e120c2408c05006e169421c8deb0b4616f44ae863d02ba067432488071ca518f603180a3099a0944117845b006e37ac23d895d0c7a16f40378c050b461a9c2d2843902b2433466087a3100e006c3b987f492bb028c2668251045e116c01b8deb0b7a30142d1801f09061204353847b0b4a10e44ae815d21c202440ce864912ca389489c496599462074846495d92ba028c2668251045e1a9c60280371bd616f403790cd0b4a10e458d903f1a0d2576128822f180a00dc6f58483090211ec2b190790b4625b448b422f845e112c85f469194e22b34567868d8446416a117c6c70d223d9c34886c30d1a094401b80a3099a018c21c848308f6120422590e912ca43ac11785dd02a630c47cd87f6845f3e042de806f219a165c1178d49062225724b2cf3f014d18f6617863d21d11a46363803701461334031869100de054c0c18c3107260c3c18885a3214e1294251827512bb022436e46918d861a3401b80a300c611ec240844b07061e0c34884fd0b2e0c4a348c06301461a34361844b070601a43488037099a350c5c386dd02b208bc04447dd844629ba128c251006e1f740318b908663081c19847dd8fba112400547dd84a200dc05184cd133211ec4cd85b712ca17047ee853d0b4a018c21c836b0982257465187dd1c1a1b4c4c0903522a925767ee895d04de2d3a4ccc6c704a12596366825089830e04184829709811e8e3b887f50f4613f2115c22b225925762e08fdd07061ec43398d4902b644621c1d0cd04de165c251822f1a920e0c1ca494d84ce3842319c0470086158a189c5a3045e352418890a684a311240518fdd099a018c0058fe304a20e4c1c8815b1c55084e7f1826f1b96084c0b842e59fba1bf42cb822f229e35220b8c2ef1fc60aa201bc171014616542c985df099a018c21c82e5006e17c430286030c0e0c4c241847b0d8e1b4c35d85670d4e0ae489c86330f4e3162319c6330c622d92319c5dd02fa060c61882c10f6d14e653e8b0504462902189c0370c0a17c4051859500c614e47ee8449001635241178311138d0b9e7f18394806f05c405184cd05ce00dc5b287f90fa20ef4189801f004210bc6bf403785ce018c0b880c105ca028c26680370bba01a40be81831b1d00de0b886bb05ca0b9c31980a31fba05c40318595006e1124189403786d63524184822f062211243698fb3006e23ec492802312ce249c1f0894c85cf05c417387a790223212173c2e502e2028c2ef84cd0c661e9c6a682e708b61a9c36986bb1c5a436c65f47b788261edc20642e78f4e028c7ee84490146165403182e68f4f18cc17281710146164c2ef85a5087243f42178a7b21ce1aec3ee8ca322aa38344c046338d8e) (ReplayFast.packedGroup 6 0x177c1cf85e30bce17a41eb837700d612742d18e4d08fd0dde32783770eca24e41104377965621544708376885b3c6c38f842c86ef225436b8b5902c23aa41d285dd12ea25bc2ce85db11820504610826306ed0c4e18483af1c4238946858b390722127470d815904ea19c4189801a9c4b2bc45608b1b148627143c683d110621f8c251876b07e6339486386fb15a609447d58c129c43177c1cf88a90a1620c46858b39093a386a418c3e307ca4052285c76b0a1611b470442998a2a0a6440e8aad106217dc2f990150eda440a418c515198233a43a58eb319bd0a6628a8cc10772342c14c85f70be6405441882750ce619c416889629c3733948774e198e3a306c216cb2719990a661dc83091c322dd4496859b12c6128c3398277085a0a641cb4e19885609bc5a782d1072e258c2cb8ce49c233f747f64e0d84da41ea454c671094a22a2354c1530d51382e7ee894d01de410a08ec7df0fc61d2c1e885111fc6335c08e82131b961ec418888271fda1bdc2528e269c0f002c17245118e4e127428884530b7e134a183c3070c4104767f18fdd1b82084c177811c9b833f741378dc10df5376600c89269b9f005c78944d989b21a6a6e0c597072d36c63138625031a21444788507088212dc3404d9d9c761f5a6c7cc5b1d461f8a6bfcea91d4534962d98e669a170ee41848cd787260e440a98cd699831c9c0058cc0939719c44e5422184421d946524d07897a1a02674c515103a1b74032c72900c91b7603781c10db9335e137806e99831c9c24e85b909a532fe01f803d0d3d32065b28fec98b312742694a1d87522872410c5ad10410b962be82e4800f10e4692800681430a5c0504c21801a0874231869e9837110438e868089c313847a648458fbe26044a18c03130622dc422883719ea208c5cb84b9051e05bc26f8eb11e991096272854d084a118a5f7c81d038632025e3c5150ae219025c8c5470b0a123a5c4c81d0a2a15c42f8806508561902592c1f3106d18f64a18c031afa1fec5cb436f93020dbc31e4097812e2c721dfc0e70a8d025e1df879b012e2c94332872b0d2a2e240ff82091f722d9408b4b89955a33e469c83c5041a2d9412b4b5d80d6414a592cb25012e1b2c8824b538fd62cda599c5f70b39025e36583bf012e30340a98b250e561fac39d870116652d1e4a3898496672c1c587865714fe2c54770909d07a224dc17389431f0d2c9639c83bf877e2c72520c5b30b6232c24ccc5f10ae2158a4c5c5a302ee3ad21dfc6cb160e1b0c58a8753077e2ab459b89830bb6233c4c289551302300c40683d71636290c50389c514fe088c65b8f970d3a398c35080fb0cb20d4422e8a6516ba2b4c2308109020e18844128b5105b223cc75d8f7f0f261e5425e804892bb196434d44db89b613944a985db10ed11fe2b4847f0ac92536077895c91fb0e8417c83729133196c756479b8d1e001a3a2c3a119310efe04b83bf1d6a054c0b0872f0e5a1b0c38086cb138a281c5218b07162a2c7458d8a7f0ea61aa42d2842b0f8234fc57889770bd2255465b8eee8d533f8c2d086ed094a0e5c168907e8d171fac3f043bf8d86025c347868b0d960efa353c3b105360e421dfc783163a3e941df8745098a13442cd85df0a7245544c185db160e2c3c84e8a7e877f01b41d882a105360b441c882e7061e0564353438389a2166a119cfdd0b39083e8608b74841718247d140978016082c04b86650d2a08cc10786a909560e0c5b28257077e01bc24e8d0322750e0e33282a321ba0e0c12b46a98cca1b143cd898b0df1083e67487ce812f1b0c10580970f623f64365815b198a2d947d28d48812f1b2c105800b0d2a08cc3618783131633145b282a304060b444b1898b041e0a8c168865d012e0f941f1801a889f0c3c1cc82d502b20062168c31111f908ce630820d16c9025e107829d1316025c0ac82328417002c361820b0cca0b4422783cf0d5220c683681af20290b46332830f19ca09dc168849d09461be4101806f0f16054c83688bc889f12ac22789628d530f3c89c84a50b32164c24e88bd16a6456a227c31102b61e945ba85a321ba41b424e84a300de113c00b44ab894a10dc37b84f922710b46672827703ca128c37c82d10f15082e58e86c30fd61aa4105864d1062177c8aa8983130226142ed894312aa27145038b07162a2c6c5878fd900c635e438280a90dbe1b843c884d70956108c24881cf1cd120c618487eb113108be61087e084171aa436187eb06d6002c34a820b045e177c8aa8983130226142ed894312aa2c1c53f8b1516362c3c0318d850e0a195c8a286df0dc21e445d184d70956108c418422f8d52002c34a8205041a1b0c58a8b1b161e1c1458d894d12c6201c4a689630612169411785970f8210dc4ba899788ba25962ed806292bb3f742a3494d8612056c1178b74915311a421b46a98d961aa244ccb1516362c3c7ec87a516ea0f442d288a90fc121663fd86de900f16742cd8153093201ba3fdc5a5091a166a354c6c30fd63e94354864d0f623f640ad8399072609541cd8b15163632d458747a582b62dd46a483930b463f74215818309861772354c6c31f4a002c35481590d2a262c04b830f07311aa6323800b0d861aa4107830f038e262c3f5836b07220e6c5218b0714fe2c5458d8b0f1bd21c1432b897512de36c465a85db17aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47436a8b07162a193c3a98119078a0d5c28387d701c62c3c6d58cd118c60cb455683f11bb62cda071c35701c60f143eb870103ce1a0c4948bd5078a1f5c3998b3f0e62065c167cb3715590466583811d162a1d4c73e80970daa0d7402683c502320b3c3eb8b0f1b5633444bd832d155a0fc45a98ddb891a26044a18d1c99a31c04583864f03ce081c341806f125213145ea8cd122a90b3e1ab83c516ca081c17689b1065a0c2c11b82cf0592103c3e582a881c70f14196833506160f143eb8731167e1ccc0cb80e3223a1294761419782a637dc0cb450786ae0f142e08b650b8e081c871411986ae0f1402685070fae2cfc07481bf030a04fc6ed85790231141e16583c516ca1f2c10382ed0a0d3ab628b848a85973dd44e1420f8622056c1688393059609bc1f28fdd041d39f604b811d20f139a64c78e109ccf3f447ee468586321a12713c5792012389c22490ac9cc70cec5774e27a012389c8078eaa842b0854129417b82f205ec19749998ae2131c320847d13323ddc2ce4dbd9b7a42b272fc5b90a1e190271fcabf06762b0a71acad106762b52715c0b101b5389e2c28f8c823b047458e4e25861e0e5a710c1530b4213cc41883929c370bdc32781f3069a3664706ccb9126d381e16583929bbf0be44ad4dc185d61db47c54cf784ce0e4231bc63703863f9a674c941125128b600d8a2c99833f8c1f18412997330cc61b8ec911a529ee00e80f293630d5c10382529273345c6ef4845953e0be454447a59fc6335a3cfc1ed026d0476368811c8f331c3459388d68e8f18f47ce46f3844e3292377c5370a5e035c65c46a984de0b4421789628c530edc10383090659150638f8e5e8a23235c658450b804219c47fc4507885e3e241ab8746885f07ec13682a886ef0d8c0e18416862719c4252898e83cb0c443d28f9f002d065e1848fad00dd047639c8a7f012e2bf45838b1b062604740f281970a2210e4820411d86262ab458d8097023a1e643d0879f0e0229fc57e8b07148627143c687291bfe1c9c0b083770a162bc469c842f0366141c7058ac08a0f193c66685a91c3210b44b7897916b22f5449188f30c52316c283450b955a29fc583842b03823d7c2c58a65085e2a5c1d08f98885f2ab41e1841708260d2c1e886f31c610dde0b08aad14fe177c1bb8e0b202e34e21bbc5df155a2c6c3278a43140e2714560842f15e2178c2f385e91c3210b47518376885f177c67443139636025c53f8afd0a1604743c687291bfe1c9c1898fdd0d510c4e04b8b0715fa29fc58d842f02c21c043278a43140e2714560854115e233342d48e19085a25d44b7897916b2176c5ea892311e6088462d83128a8310ac354442f82a60584380864f1486281c4e285df04662b042178af10bce17a46668e19085a25d45ac85db04422caa08ec73914fe025c57e8b1b023a142a288c5df161e405c1cf88270b4a35f488f89748a1707942ef8b07161e1d7431e83ad926e36620f2cb07161e1d7452189c5108a1f7c3178062832f2b0404b8afd163629fc4e28a0714862c1c58781918e12193c6cc89371866300c11d8cf5183635f421f85b30565047658d8097001629fc57e81e5152e07cc0c88197023a2ab469c83a105f215f42db89390a82260c06388ab0641047604b81e514fe2bf454b8191032e149458d800b160e193c52189c51c0e2bc408e8983130222dc60186ef1e3637e41d6805b11b6110c20f821385ee22120cbc5110016177c80b8d39073e2ab42858fe31062372c660419183ca2a5c58d809700162bf4583864f14fe290c50389c50f1a2b04109819115e234e42d48e19085a2ab47128a7b16c231bc2ed822105323304569851907e631e42a98ce113621f8c0cb8620998322a44b18b8982b60c443d28c130732181c13a80168e8319cc187874094f724844ba89831bf2316c3ef805b16b21d9447a83139656141c0c686288323079404b8b0704262b0458d8afd0c9e29fc1898ad30a3224e44c188b71e36306c0c849398fc624e41eb8aac83232a5c57e8b070c9e290c50389c51306260445b89b1110a300c37782fd143a064249cc51519823f8c3ef87e30e960f448338ce922a6335c1758a7b229d0c4e40e85150be215c45c4850b0c921db40de90148427002c2ef82131a720e7c55688a90a1620c411a8963053333946e5849d1fc508d618887a48427177c54b8b1b0a2a330440e8ce90dba1d2c3b5876d0426405455681bd07420f5c26385a51e9d084e418821283cb2c6c04b800b15fa2c1c3278a7f1486281c4e2878d053231ec1728a6515e20c4c55681e5046a2b4c71889831302261c45b85db1806248c78d82211d523084410805b16b223d449c4c218ec6118434d49399656141c67b42358a220f042b588a9104e15147ee80e705de38344b141e585ca177c1cf856b1152209c85685451fba039c319867304da080477381e50eda08d2189c51106120ee4685883109461dac6e090c685332c6c04b800b15fa2c1c3278a7f15820a641898aad1272193c3c68c210ec6316c6bfcc4513053086578842d0c9e38642d48a43138a35fc4c089871806248c754805b11ea30826bfc64f15e238642d48a43140e27143ef87e30eca35fc4ba8979116e248c6d84c2195e2141c3124939960e025c57e8a7f16362b04327829915e210b40058313155a38645218a07138a) (ReplayFast.packedGroup 6 0x1e4a04fc8af17f1025e3ab878f165a2caa043c22510ad020e1378087169e2582031c5c10fa61f3c1dd8e3b099e1314018d11d0a8d004604b8afd1cfa025c08e86d50472038c0188b07162a2a5c532875301062c3c38180b7046e004404f8ac1041e407c1c38dcd087226042a38943091e347424685a080232bc45878703160e1d4c50389c5047216942e08b6515820a0406a835d0bce178c008851b0a3a0b3c4c188b70bb62eac03181ed1cea118a167cb6505360a843e587cd0fc20f4466d8395059d08de041803101c639f42dd891d023a2c540418b0f0e062c1c3a980e3152e025c36a8239158208dc1c38d791b9a451422089831302261415788b7128625543868d1d0f220b7426b84079e9a23b445242379cfa20542ef80fd8b76369a05bc11d162a020c5878703006229940718a97160e39f404b86d50472002c05b8af101fa027c56087d7041e14fc3e78407203e122411b409f95e21c0c5218a07138a027c6bc8dcd228a260c15788b716c21c340e482dd1de2228204fcaf10e061d4c5218a07138a177c2cd848d1a3a25144a38943116e2d842ed898512a22eac3868c490fc21e440f682bb1de2027a07ecb0f160e281c4e282390b4a17042e28b6515822fa414082ed01aa0d742f180fc86bb1c0c6bc8dcd228a260c15782dd116e2d8444f81c91d82329a07ecb0f0e062c1c3278a43138a179c2f4801101fa1a0c4948baf16fa312207ec51b161e2c1c3a98a07138a079c0f682a91dd2095446f8b9908c625944a24011961e1c0c58387530c9e290c50389c517c614c421f88ff17aa2ebc4ad87e100c6312417d82fd002102de5878703160e1d4c3278a07138a16ec1728ac1102a1f645f483b50a1e134c556848d05f234744a28947128622dc4428e2f130a25445d5851d07b21f7c3f0879103da209404f4083960e047458a87530c9e00c453280e3152e290c50389c51cfa376c57880830e022cfc39981610b8e017405b8ac101fa2ab4107901f15a6313c3ef85210a3e260c4c288b712aa2eac76b8988841f1d4c2b588270a861214247835d180e167207ec5c71fda054c1078e210b420c3c252861a816f058438087530c9e290c50380b7155a03f428d851d08fa24a45ea87df0bbe24b4243447d8c9e11f2243ca43140e27142ef85e70bd2166c2ce84a3029a054480a89630556071c59740fd85f2313c745895b12a223fc3c8861f194d02de06a81610e02193c5218a07138a054c7f685df01fa2b4c28c8be319fa02dc48640fd982616844188eea810739f400580830b82151c6629053093a4472041cddb160e047458a87530c9e038c54b8e7d1582020c6628aad01fa393223ecbab19361a0207ec0831cfa33145ae800b1cfa39ec5f4849d18b2168423e84871d61020e0188a651bb62b040058b07023a2c543a9864f01c62a5c73e80970daa17145b28bdd0d522fa41768aad085e393417c85a51486281c454896301520d3c59b8983130222ac65c808301fa326a5eec03114ca2b040058b07023a2c543a980e3152e39f404b86d50b4a1aa45ee8aac9c9b407c5698519189d2f7617c80d5069e2cdc4c18b6111562f726edccf91cf9265e2478542923b15f42a782e50c5f123c80841db897e145c27786f6810f09bc16840319cfa025c08e86d5009a0d8c6ed8b07162a1d4c0188b0f0e0608dc2ef839f0af2076c1ae89b9166e0f4455683b50c5e166c24684bf1a3a251445b85db010d18be5b287cb05da103a11bc70322aa35e48a2898304320b5c11b41db83b6002c08e8b1500622c3c3818b070ea6025c36a8e7d1bb601342bc835d1b9a177c2cd848d097e347424589971289076e08e8b1500622c3c3818b07012e1b5473e8ddb06c601342e28b6517d20bb40ed901f22aa35e44c18219046f22dc48e825283b7002c381804d0af2065c0f382a904a6052616481db046d00c6583811d162a1d4c32780e3152e290c50389c5012e1b5473e8ddb15e200c480f8ad30c5e1c0459f81610b8e06fc7268585158214646c18c4f08be11845568f7d018e2f8c05b890d126e2fe45c28c48816f110417b864f0a32313c6198bab03ea326c4178107016e21ec63c814918de064c4c187e49c9b39f40718a97160e193c018862f0e02025c08e86d51bb6407c58a8753009a0d743ef462f95a6025c08e86d51cfa376c80f8b07162a1d4c026800b0c5e16145608519189e2ab466286a9876a2d9417686a90ce212aa317cad3203e2c1c58a87530c5e14fc5608519198a2ab4627ce8b1d4918be569901f162a1d4c57885a50b8217145b28ac10a32360c22e848b09fe12fc28b8df509de247c37d8e8b04de2ab2018c097023a1b5473e8ddb06c601342bc8031012e04742bc8b070daa39f46ed8363009a038c0058e4d115215e458a875306c601342e085c516ca2fa4176842f0d52258c556810d0276377460985170916117459b862f189d00c63988b3f0b8e06fc09f813d01d605cc60980309c9b1f5c1da8be9079212742d0911d1c9a04ea758ce4d0acd00c628b85a10b3a30140184e7b8fae39f26fbc15b0119376e1b1804d0b7620540e1858b098e39ec2fb8f8e99a3176c66a4b538b0a14fa1aec983130a22dc2ed895506b9141e075854e86bb1e4427f80878c9e1d4c0038086832f193c3a98bab125230cc5d789510d36351c3c84119967e1f5a071ce7d012e)) (q (ReplayFast.packedGroup 6 0x24dc49f8c031b2a401c63d8a650517040c1a8834484bb422c56041c782223d9c008412b84120aa208ec11100223d9c088879b002204ac4968b3d0b3a166c24e81c70efa40540ab814d0239071e008812b0b3612742ce8b3d125a044433288531d6a0534183901482572c6c08886650f362ab424480110b4a04ac3bd877d202a071c53f828b04ba202c2cf8ea50d2a2a5c0f3834d13e909765568b1b0ef61df480a83eb14fe0974560874b0b4a199458a8af11c9a42a45698aad160e290c50389c5152e439417c897512ee2d842ed889712aa24bc6708cff1b0a196465b884b16950a2e3be877b0f36392212ec5a51fba3b740f382a3053a083454b89f506960d4c20681bb14c904ae08886650f3612240088b6b1bb6071c12e828b060e405450483eb021a202c26485dd1c9a060c0be817708f210340d88591025604b4245430787d21fda145c4a31cfa364212ec0110fde202c70441c78d96044208ec96300de080c76e4111960e122400886d50222097457e8489162a04445878703155a04743a58b070c9e1b5411c80110ffe188c1ae8ac115a60bfc28c895b110a34d44418a551252253c4a28461016e11045d587931c0a0a2c203411180223b24008811d0ef61df480a81870e962c1c57e864f09121b545568b151486271458d8713022224b42ce859b02ae05340d2849d0dd2258c23f806f038e2b4c17682ff085e0e6c3e1897512ee176c4ce888482232bf42448b1516361c4c556811d00221dec3be9015030e1d2c583864f0daa290c4e285a50f82394c4ba89770872176c48c8a9713122b040888ad3112e02dc34d8305060d0446714811093132c1c2448b150e2616943e08975116e308c0f385db030e193c2df89890d4a0bd44678b2c9233122458a87130f8225dc4aa8793160e25d445b8c2305161e442ed880d16c200441f581870c9e290c50389c505f207b4596891908fe043c4c48af101f629945608501069e3bc41ea8342965b1c4c3e089750bb625dc583864f148627145698ed3133b02dc34d85210c4126260088c3b19d5047624486d5002204747738b0704bb2c6c57e8b15161e1c0c3a68aad047218f44a8879305ae09742d2859d0b3612345cb8945128e22dc4bb8c23200e37a40f3835707360cd482f83eb033a103212ecb15161e1d3457e87030f261e4458d903b1aba12cc4ba8977116e251c6118e0517320a2c12e411d80223b2408e4853a242214c80a441f85fe228a15ec3e907d6405208ecafd09122c5458d8713155a2c1c32786d50022107c59e859d0b36050424e82ff165a2b4c15e8a97023a2b04451899d15e104761e08357055e04741f5819d16b9228e2d48ef2857b2bf42448b1516361c4c5568011057a0f443fb441f95fa122458a8b1b0e262ab436a8b07002216943e08e5312ea22dc61181e7083e0d5c4518b6b13c20f0425290d90659228e3d887ef1aea1fda20fcb1b15fa2c1c2448b150e2616943e089750872193c0088a9705f2107c1728ac1112e262459648979dda2b4a20fcb1b15fa2c1c2448b150e2616943e08975116e308c54b81ed03ea0be44b788c112ee255432786d50472281c4e2801115e202dc442841f112e2dac66d8b2d15a6409c2908829001e228c46d82dd0886140c3cb48978dae281c4e286730ce21fdc4b183d1015223f4414889701313c1639e82030d293bae1068694895313d4254432b86561f5a12ec4d704ba101e20382dc9dcf1ffc3f74ee38122007c24f815d0b453b862dd87fd1b4d2e465c8853e822311fc770811105713b864548043808611fa764c7ff183d341e25c8d069d872a3c3278a909d6f42745354eb38122023c3c34eb190163dba2cfceb50dd216f42cf4ea58cca1a54656820d0dfa127436e4e7d8ef6128c68a842b0b35167e0a6859e9cf713e47e44e758cb21112734c4691f95364e05f8d930b46130c2ce45918b223f9a726c92d04a2262a724c665115211fc3d982b9034a044402185a303ae1ba434a4e41852e2d3a4c5c4a5125a262c2854e0b9aba2c0a704ce0b08da132470448a58cca2292429d12710a6022a705cb2d0021381632b8e409bb7170c7ee8eb51dba0a5c37c4b2d9b762cb423f4d158946263a42cc8590f8133ee16983eb1f6e30f400d80191fea005c4b4892705fe1464724435d86ba1fca675c56b21d1336e25189e086bb0b4c1ae847f17263f2415c4c59802e00647888926980f0d5c0fe833497c72c1457b90b719f527c682c89f096d712745b54bdd87d20fac6b64b5d85da1032596c3e906ba0ae24c4c46d1c091226361848892cb1dcc1f487f492c30fbc11a8088929b130c2d1491d8b3a151c0d3905e914b1be46568694851f30cc6018943051d215e2518e6889131ce4244483187d60fa41059014891300445838afd1636202441884891a1a187e3b987f08913193c3fa861f0ed2122449b483180220fac1f490151012082a354c2ff07423452244c489161d187e3fa874b0d3a088c271c6d114fd122631e874b0fe9121e00c801b124d0a3e6be8cf510461c2441b802d09720e6c0b7828f072232c412a88e50dc2138c37142df8b2a0b7a23ec5f501f90e1e880801b19d50d7630281ab08fd0b3e1f6874101150abe84882378b3a417c2a3420f80d2253208ece0b00dd04361f5860b0fe9038e08680428023004458e40b796fe25543ab8ca5055e) (q (ReplayFast.packedGroup 6 0x4440c58b0912322c1455384c702220abc30a86a98b06145a30ac6151232062c5858aa702221aa420f8a908d53062c5848af712322c2c1578aa70f5e2c0c3f58746855f0444363818b055e2c245538919160a0444263c6d315ee2a446aa8a78855f044436382ae890302f407942af855e044424088031e7512060c58abb055e2c9c5668519161224645828af70e26044455390b70902328c7c24481a16e2c245828af70e261f044b788050fe61fbc3bd8cfa855f062c1578a9103162c2c0c58aa71232044420fc6d300ad0abe088818b154e24645828b0b055e2c0c3f58f3d16121c1455d8aeb192e3332157c41f02221b1c0c58aa716160f5c48c8b0902222f8c4b78bd520de1b4c497418b82221b1c08884c709022e944cd8a1f0222131c0c589190da60abc27544818222131c0c589190b061b4c15784eb09022abc58b8aff15022a64883864f05f20d344a78d31162224dc84e44819232062c08886d3098e0abc2758583090220145968c8d00c21fcc3f7873f10e2013c0058ffe890324640c581110da6131c15784eb0b0612043898e830d523d443278111100a01845a687f30fde0d2c1e888c50e96169449a83a119561f1c5278975101a28c249acf5114d6425c5c08f228903193c5558ad114fa2a540f982f9100a01845a687f314c60d2c1e88e5c855f16dc172848113262fac0ce82ae9257002c29f48c59f5e0aba263c111098e2c340c58f51098e246408886d3118a2c5c57f8ac315022b5454c8519129e2f3c58848c582221b4c7a888c515f62ae453b8acb0a323d1c49a48c582221b4c7418f5112561c4c4cc88050fe61fbc1e8874b0e26193c36986a90a3226b452a888512b6234c2c48e5f005a23144ba8929126e1b746118cbf0502425c1d08c2d1a5e1f1c50b85b304ba051464d46a995121aa453849ad8a32234c49b869d11463f4a4ccca9d150e1aa4537492b8c9e2aac49589ac926b2cb457c44c782221b4c49a818b12320444275881b1332131c0e18d1b155e2bfc5618a8115aa2a64675864f0a32088c74589371949346e1fa8d351a362c045418a9b1aab0d344fc4d35a1be2c6249ac1110da624d2675cb170ea62c7a66dcafb0ea62c025a5c4d10e9124d6088893506960d9c5a54bcd8e261aa25a5c9190316169468d8a9b1a362c7c5588b01179a2a0a0cbcaff163e441c0cb49359232062c27581110b12034a30ac6c70221062e08886c703150ffe334861483170444369818a870f0224046808b070d0cc61df830d01ce0cc47ee418b831604442c183ff0a2f0d6c5a64047808e023475643ff82220d6c0c581111232160c3d7873f00161514073853f0b7e31ec027878b041e415465183c103b2446477185170916117423484310b4636e41ff87b705ae2d2c5e089350d352f063f5874d16252d2e7e085388f5f24643d7800b08a611243a482a7054a34cc71491188f5f2464088858318f61514073853f1fba1e2c71491190ce2388c82584a509560c9c19485a3054236e4206478b8b6e15fc29f418b82221b1c0c541918cca1a54255820d040a3ee425181911ad6022a0c8c78b1149062e0c586d30221062e0c88aff12322c5c0c58b27163e1d4c5578111150215dc23f856101f61174626893f1b2a1eba0c8c18b164e24641fa819102221b4c5938b01125e41ca593c111161b15dc23f8561143f20146a749f18172274a0c8c1110da6062c0888e431232062c49781110aee158422e819106762bd45628b13197a35547e64191961a2c644e08a03147e2afc0c88a7c925f04442bb856108d236f423f8e29017200da20fcf3d0221062e0888f3d03150fd64978ab083172464088818b155e2c5c5618ad50a321b4c540841f07ea2c4220fc18b15fe24640888a81083e253e40287f30fde1dec5ee441f8c9e2c5c58f90370ea635fc3ef418b92322c9c82a841f143e2aac5548a9f153a41444f18aa5154641c43a682ad0f8217944ba897918de248c2ab818b0c4d107e08886d312322c9c82a8ca3129e2ae4574841f1595253e48c8111129e26745939055194620143f7874b169526b653e89f113592d2e5a58bc10b521f044ba85db083e1a425e0caed0b3e42e25a5cabd14de18f44d64b2782221b4c5934b2d900a1fcc3f783e907d61dec243c017090d26764ce8b00964f253c0888b27156220143f987ef07d20fac3bd8fb6964f253c0888b27160220141ad8c8d169a1fcc3f7848307d20fac3bd89cb002e3762593c919129e0444327899d100a0d6c6468b4d0fe61fbc24183e907d61d2c3bd89cb002e00647fa8f1305fe337c5e08968933b193c58c8ac515ae2bd44c4c713083d253e48c8853125f4434555485390a626dc57d8ab915d240a480d8acb0ea614647188d3f1932260c4c3871b074a31bc4918cfd013d214e3ed8e351c7e0cec4e08a3f15de3f0442949198d9a0442429c3f31c611ebe1118f968b3f18f449b45919f9a2c9c71944c9a0e62a92244cabd0eba2b12203c77b0579097617f864f0a32220c3d78a5516fe110421f869b0d3a233c2308227170a033459541c78b82369a086ceb3021904761a68a96822304443658489162a047458781c716361c14088879b160e29fc12e847f05521234702835d928a176c84e42a98b363f142d1425d94fe2c545878b07155a2b4c1548ad314fe2c3c583825d15590aa6111909d05fe) (ReplayFast.packedGroup 6 0x203c23cc7cf0fa60a9c644884f0e722fa450f84cf099617cc2c4864b212a101436986370b4211e400f8a248c2b0be407e84350bea177c18a89a30c2a2b5458f851911a626043668ceb221e1f9a30ac3150bea177c4d186cd12321b4c363861492330be448c895b11a625bc4c08d5b143a1bd446b85b10e26280c4e08a3f1b1e2c624d1cac50d9a12a4364902a886b03f421a89a3062a278c36988c493c718243058805172230f24d1c7ab0bbe193c5f38ddb14a6278c54f89a3153a2a8c5588aa520e23a3c3ef87530d822aaa529ca5317cf18243058be69bb732244278ca295532aa455b8fb69b832b3c55b8ff497cf20143278b8117230fa43f8877d0d8e328a5c0c0170036006436389269327415c55b8b7a91ef2d846378b910aa510d607e85df086a27ec5758abb13762b34553851905f2264c5858e8b110a23dc48f898112ea2f9c6c88b81190622745844b81909e1ce45818ce71609264e304860b187a20141f487f10efa2c0c6138b05159a2aec28c8aa715d62e044c98b0919122bda4c9c2f9179e1b4c53c443581fa10d43668dc11562376442782f71325376655786c707e9370621a8a53862a269e3698d38886b182c30486cd134e10d454f8aab1f6e32ac5294ca995522a8c55790710e0a3c243e04a53900a0fa43f8877d14a632a46488c87038932a65548aaf20e21c14594cb29195110d636686090c16269c6558434956f0fa445d4435900a182c30485df156e321c72a8c91086a3fd2648c7a7109e322440283e90fe20b1c2098be9191613142d08c911eb510d621a8956956f0be44028ab715922b547fe8ff514ae0e841f480d51ab635dc3f8897503660b1c4558e9b08292ade28c8ab7171f332c5334ab78a320be4469890d17022e3a4d3c805153a2dec17c83e90fe21d2c163877d134e32243d38c8715721c0455b81c519570d9c650c58f16992ade20a841306960d941cd8cab14dd269e55e82f913ce269c55b8ab3157e2b0c1d08cb50e0a42d412f897512ee22dc44289471332381446a841d0d0232826d7c58f20b92e0628c8b80984f0fa46134b7b802e006c5bd4c279002187a21ac435184e333a5bdc01912d124ee28f845f127511165788a07138a2c6c2d483a10cb6196432785190f8a25d44bc8b61124626a46c88ce116a221f446a8b7b096611125d5cac117562ab26c8c0d70b5614c25d5caf115a614645838a43138a2e0458d8ddf125223fc6c88e8b126e36bc7b38afd1b4e2eaa6d7cb1d073e1d4c6274da79cda1c5c5ac8ecb01ae14c25d5c519140e290c4868c0b1786369c59547178e2e07d45d54da78eae089c34e4d9195e22b4c28c8b8116361ce458a48478ec2211a1b7c70506dd35ae73c8f7e99271f6c8374b55901e2d52392c7251c2d0f0e1e18d6a97831e345e04199902a06646498be8913b3a5444e4095869e0252066cee901990ace4a582b29437286c7774d8187663882694c35b1b0107960ad81e4972300fc6944b8d929636ba023c041008d2d562bf8b548c7311845c646378c7218da142c5c11721027604e8284896b0f8c25a40a38612028a27ec30f09f9348e0d29084937b006c4de47cd8cde348a392c7cd0e4935d60368fd69ad701a47e74bfb86122fea002c3150009316600d8c588c7718ec6e04d558cca376a27bc3e309ed05c60368170898301b42604d358a7a404a698c6051f8d286617c8a188a0f160428342cf8efa0b3a68dc6011d6126c617689b097831a5c5e04d0985f244aa67dc4031ead334e3398e4e92cb20244b24cad8cd23c1264dc5f51dc113862e0853e895b12b427041438126050a646c4ad1e99322e1538f78981724342f2810917f12e0617c85a91816356a5bdc519194e189431685e503712d0e4258444965b178c6e640ad815a04da593cf51110928e66378a38961b41645688a631f8233f24c9caa715462a7c8288992943f13143a1418b83162baa4d6cd111dfd26662908cd2819716a45ed8c0311a633fc75d86590cb6032c5a848399072356a497c75307ae1f844c088c31806260c1d08c990b6616c449749939552178c753492f826a24bc37a494fa1ce24d665686fc925f20bc426887b1136203417f8dad110a0dcc05981d1044e3e5a48cd059067633b2429caf315d22bac7318af48f730d6c1b284ea8f6b2c2c4dd8acd205e14644518553050639da3d7c71309df0be41a78a18898f214c4ce44a99c7e2ae2079c0bb02e603ca240c2f50f5a2dec197418b95d22adc57a8a8d14ea386c57641118222062c07e8da90b821ed42a1859d0a7e05cc0058b3f202503f624080fd1ece062a240c18b01fa3b8408886d3123203f40c581110ff21fcc5a187a7191a321c60f83eb10e213d4277859b16ca1f34150847f0f720d9c027848b1dc6322a23fc7bb082e0cf62c781c48553007c25485a281fb0444363811103160aa440780fc85530cf4088818b08fe15dc1548561086213c43d38811183e3d8a19ec1110da60cf40c581110d9a12043d7884f098d12062408b04918b34e455347af8f1a2a94547861580ae2c02263c4c715622a6c5418ced16260be45e744c78f1a3e5469c90a3153e29b45518d091ad1120619e818b02221b345558afb152a29f482c864f05f2256c4948d2f0e021e9a19ec11103160abe3d3881106b6321c1e2889116ca0cf41528fd109020cb20c5c1110d8e)))) (q (q (ReplayFast.packedGroup 6 0x204451a85a50bc618541b283670e4a0f443f285051472260a282c36706ca178c28c87e50a0a260c63785db1b3e25245864615902228d42d283b5081e105c1e881b30a0b178c61f87e484bb1b1c04b884f04ba20141f387f30a0a004c30f88a50bbe23dc30a801b145a2dec15c85a9002e333c020895706ce36ba12ec6c7109e214c07e8105012e0dac12e86d321a509762d4851904ba2a4457b8b0505ee1c4c33c8ccd121a247c4c0897516c21ed212ec5a913122bec54a8a3f1406270412e49898bc616a43a9833b19ba26dc4fb8a8f05ee3a3a082c6c701fa214c5848a9915fe272458f9037148e282c58b8ceb020a262204ac2f70a3233f44868c37012928062d48cff11fe2d845ea89750f8242c44f1c5e322a926a625185a0933b195c2d487051aba228c4ba82f70bb63ada4c9cccf14c11f7655e8ac50bc61f746bc49898da62a024b0c4a518ae38b437b495d959a088c5688c930ea6260c40685db1aa20d024accae914ee2bfc57c909d0b5244d23f2c5e30fd61f9230ac013003241f430a40fd81fa2aea255c4a5140212ac87390db1bd525264a4909d149d24c61b080e890031994396849d21ce44e450090db0926168c0ad913a81d30c241dc8f83065e0834074806e841724c4400820b114a3fd248cc597072924566a4827a9177117c4ae48af96a223547468b430a0635844ac442188be108434d48a58c160fbc3f941059b66178c32785191b06117c23088b716c231bc2ed87171d42369c6c88c79044236144248b2b020a20a2158c2b1114a2d5a2d5c5ab036e189a452c1f50e2e0a3449988b1064120c660b8be118a91a666198bdb1b4d187e28280131ada0b3e1f7861480270b3c188815b002518560ac88bd011e182c4b085d1894a09fa167c77d04ea0b3c3388553894a1bfa282c609031e128c3bd8b3b0b4609445a5838d0df512a62828e0487ab09445a5425d87e6311c2f185190c72193c17b888512b60f7449089291b61064671a8aca81fb12a456240cb8d8e04442fa8a9b15122a4454786cd152a0cec54c884f0da6426a04bc1910022064408b8a9715a62ab412e8f67160e025c3618b1516362b0457880cb0bbe03f2065c677140e290c4e280cb019b1b2c53f40cb8f56032c32d86590b52088c2a9890d122a31bc6018d95124205a473c87c10c4a22bc38c8501069203341ea45538cb6196428c85570aa6041c34c8b5111aa3aec4ba897716c225545a189a88197146406544078fe6101c3f7409795822bc4556825d1ece2c6c2d48519160e281c52189c505fe234c4ad890d123e24dc47f896f0a62031c2638b1511461f1473c8ea90e320e6c5ac85d114fe2f0c04b8cde84bb2c1c57e864f158214645788a071486271417f86150ffe1ce46828c1f190a2c545b28b0f0e020a043a6825d11a6302a30ac2ff15fa193c5608615098f2024263820b1a1a0af430f461596362bc477b8b14898f202441887f28323045c08885df114a1ea43d58ddb1232131c5758abb159a320c58489e3161618545ed8c030cf226a46668af708721c0436081911c162c1230ac981225d131e08b88a51bb6193c7378117114a2464366864f0c2a22ec6ed86c7098d22ee32b864f1bb61eac3d481110c12182c402899313122f7458888bb1ad9262628b81110c12182c36688051b822aa42ef86c715f628cc4db89f715d2163c0658a5c923322943638ec291ef182430588051f4222ec78a48a58222177c4528aeb15762b345538a910a320abc58488f716162a9c74e912e91ef2b34304860b100a30f461383e9160a1fc417f877d11461c1458148a592320abc4c486cd1bb20abc4c486cd0222177c4528ad515862bcc4e48a47163e33ac28c87df0c72260c63785db148a23dc2a948a5931204443668e2d055e35342ef899d15ae2b447fe8e350ea634fc56587010e0a2b3c00588a4933b262436682af0d8e214c4ce84a90a320bfc73f8c7493472d842984989855e0d6c08885df0c12182c40286cd13122aa47db8aab0dae0fa465487f103663bea4c4c8050a2e268c4c48dc115a22b547fe86d70e9a1c143e086d3137725d42ed869093131b1c28c898919962db24c4c5191312163c5c749898a3226ec4c48ccb0b1e29724ddc5191996163c53149a3900a145c1ad8b7b07d21fc41638415081e163c7f949198222177c5448a870a321b3454a89a312322a6a4d1c11115121b3454a8a87151a14642ef86090c1620147d08f150fe21d2c3be8a931ea2268c6448c8719222a3c0e28d291941268e5438a9912b616a44b78d5c819733f4065890c91ef117c240cb850d3911e6486893717f22e142f7444597b6300c4698d13090110d674e8e30822f03f410981170bea004208bc213155a2c1c5698ac101fa10d4326864f0cae2bf458784791a9a11143958739079e44e486d811688f32bf45788519155a27142ef83151ece2c6c2d490e5110223dc4ba44359756084e07e8435042611e4553864f0c2b1b1c55244798bea11e430a8b0a88f311e430ac6cd083d11e63278a5a842703f421a85f50bbe084c40d8615161216ec23c461595762b3428c86cd154e0e8458582f912b625bc7458981146e26ec4fd8b050dea313c3e28a1d026a1f8c25e87591d45084e07e84350bea177c30a8ab120a21b3455587530fbe084c4c149198ea61f7c59389828c2b03f421a86150b76) (q (ReplayFast.packedGroup 6 0x65e366810510361b4c0cb83091c2a0ebc1ad84f718821b1c20b832f0142070c11ac0f3072d065e082881b1c1e16240cb83e507c61b1c4de85f30a120fec3dd41978d8e041411a85f71036162436983cf0be626f414c873f20aa0fc41b587bb00160d9c0cb804f0b4a10cc187831107f203d488c87a7170e07047be44338be612ac21987b2895718dc245850f1fc633041608390846b04142c4881b1cbe3f8c36983cf046a1b1c14c873f20aa0fc41b587bb0dba0d9c0cb81150b4a36dc3208509137a14144b843258992299a14cc1051036162436983cf0d8e12ac3dc85f3137a09d414c87010ba2177c1f880fd06d61eec1a58367009e065c2d283250f620c3c88c84a50b421bfc1c282c70f6e06cc296845d0c6e10e446490d30992064428c890b182914b61f8852d21a613240c8810301aa14642ae887316d114b65848aff11922a04883864f0a5a2eca192c7a51c46143c26783248533174414c8b4f22311ee6082858910361b4c1e786c707e20dac11a8e5f1fc61e946e591190f7624b462b83670b4a1c040cbc0fd009e065c8698191165213220cbcb09162e232421c81968f6b195c37047a78a1e1c9624c84d28c9b088c66142d187120b44187808a8c671d2c117461f8cce19a404546158cce19a404644ab8bee12aa2e8c31118bd14165ba827104ce201c04544ed8cca09bc75a86fc8323064456644eb85ee2852264ca5f14c60cec52e44bb82b22cca255c3a302b208d445e80888747023c04885d0867b203c7074105820a044c30282af9e420442127c3e70fe5044e08981110bbe093c36686c719460abc07e885320aa1b4c27642af8d8e1b34089824f055e1b4c81590491a72428c26488c5150a386c536424f820a044c08885df0a96213c2bb86cd0d8e03f442987b90da613ac2558e290b52093c71187b313a61934063912908ba0cf458c8b011b0e32f219ec0fd10a616a4823898118060cf43e287c107ea0e941d185a9208e10d44c189870a362d842ed8923181214dc65f906509762d6465888df1d820894467869f0ec6118a255cb09163e2a0457f8ceb221e40e2127c7b1061a093c88c43f195222a6c54c8f91151d093e25284ab07aa0fc40efc06b00d21d22089c1df0bbe093c08986d30d9a1b1c07e885319464154276c539089e16a427687c116162a0c4ba8bc1188913b689e87c0889f2c245408223209d077e08285770226093c10b85610aca0d9c366810f0d8e11b42348d9305721e0c88c83e304e20c3c1c887bb0f6610240ef844e8913122455d424f8d9a041408986d30986093c2ef857706d60ce44e38d651c4619c425288a90d8e09d487383090dfe10e407e88530e021d2c46484ed21a5130e2bb85610aca11b423483390c6602e45c483e303c9093e303860317120f8c00b41138da60414408884f19120f3c75e893907ca0f8c2bb811321a2093a23fc091011e0564044827f04f6130c17343cf90221c9451a43899c0e0e5a089ce470226372219cc30f0f7d085e2b08565042e11b419c433d97c62c2219cc91704bb168c79a859c849f159410b89170226168c2ce80911e69085e2b085650862245c2d1420b8546085a0f1c9192199041604b8105159a078c40283e704161fcc18c88a515a218247fe8ad51b8235744ba85db213a093a0f1c6cd020a078c5658ad7159a2acc71a884f055e2b3c5448e1b049f1b4c53841e38d82041404b81e31b8a2b5c6448ad51ffa2b345688753049e2b3c4dd8d5c849f37145388ad71002342c49883d114ae0d444ae41e3820a32245598ffd012e2a2436081e2831306243e241e395922b5c6448ad5159a27ac51389ab15a2078c56786570e0a35744ba897712de176c4a38bd51cb6340464982b70bd2179c42a88e105ee256c5be84250d45078e6448ad503c6199456b8acd15a21d4c187831112d612944b087011d6a34fc0a9838883c720043328ac915ae1e941e883e507c6324c7fa89810946300c6668701079e4322086c3d1188d04163668097020a38541d7835b021a20141f384f7081e093c620410d820a0d6c04b8309075e0cbc06386c7055e043407e885315ee2c1458490b70e26288467f410d8d8e041415780fd10a60d6c04b8309075e0cbc0638e1503ce0c541b5810d0b5233fc47f890517b62d845ea8c6d16e6247c4ba81e318461f0438e8fc112ea16a43e287c117f2419419c81690525078e5808cdb19b9043608282af0d8e025c18483af1c2a2bfc58f903719d61b4c0508a810722088c1e88fbe820b1b1c04b836b04ba041440283e70fe604343f886090f0e0b1c18c833d03c62bac54689f3145e2ba45778af307c21b4c53a433d86d62aec51189e71b862a1c55c8abf15860f8453741e3a0aa20141f387f30bbe328c0f18a9108fe2c220f1c80507ce1fc43a5836b067a0d9c0f1836706ca256469488310a0a16a44ce89928a0b291c04a8a66867b20141f38b4d081e10541d9833c88ff0bdc451431987ce20141da8a350b8a062e7f88724820b1b1c12e8ca30316415442980fd020a228c50085a90f8225d44b788b717aa278c54d8b0106321a0a0c5c25d0d8e11fc369818a88ff097423f8abb1b861f7223fc097102228d43d38b650542169412e86c70a32141454d8b0105ee11fc1a5836506ce2a0c5ef8a6888ff204451a87a716ca0a841da8c87081e0f9423f45058a32) (ReplayFast.packedGroup 6 0x1eca0bcc45701e20b042a38efd0b0a1e8c7a48179081a1b2c1b440f18ba203c2031c0c1161e2c5457e865100c610e411680631db2114c224843901822c3c808820b090609e2138c2d7221505066ce8dab0e86362425c406380c6030468682ab15fa2bc458a8b0f140e27142ef8c7b14ca05042d28fdd0b820a0458d8d7d12f2248c3128627036f06dc0da882a8283182c031820f18f607140608b0f15fa2c543818d0d05562bc452189c50c120efc29f854702822c1c3a68271155a44742468e050daa251c4a1823912ee254476b87930c462c6c7548f6884e303045878b15160e1d341df820f15fa1c0c3288d0d14860fb41848d0516361cfc14789510f2213fc13883990722166426983b884e3099c138806f0e4a258a0a0c7811fb627f43d98a4d05860c9c194840c80c703045878afd162a19440318439028208b62d285c1039a2c6a0a0c0631db2114c224843901822bf454b8b0f162a1c0c328860515a62bc450389c52022082c55682f902822c1c3408a550e9a25fc4948c330a42147c230894112a238143da8ed71f4e12420a0c0c1161e018c21c844908a63b64808820b155a050454b8afd162a34343c086231636401c403897512de0f4445b88c11ad2342453f82550459082e57e860b0c12340c0a9896300de23dc1cd8fe105462c6c8a18cd880c7030457e8a97161e2bc458a86050a4a018c2d285c1163635f44ba897712de22dc2ed89551ad229fc158820b15590ac6060852d1a19018e0608afd152e2c3c58a8af10c0a14940318aad0c462c6c803897512ee25bc45b85db12aa35a453f820b8d7e0e8457e8b150e0619445698a07138a2c1c66c86830e9a212c210844306c22352031c0c1161e2bf458a87031a1a0fb40318b1b083a082c16680f08417030457e8b150e0634341f68b1b083a2bc410580c1160e181457e87031a1a0fb420e82b11b021e8a158c74d0e0610741b58a971486281c4e282f50a7e151c3d180f10b0a031c0b0825507c21ed44a189511e021e4c76b82b08417030468683ed0c161824164820a883b19442e88d030622056c12a848d07261b8c1cd894712ee208a105c9630d7e23dc105914280c71ffc0314285883a2e7c64640f18a7e151c2c2848f01e1018e2e080630f9e1f4c14282a70e8514b61f687be86c319441b08dde8973367471d8fd4896712e42598624898b11ac21b42c9889211ac33686ab086e0b24296428588a6131414285a092370b3c80a4919841a3b7248ac3eb1b7513a63bd84a3173613a2485c659127524163ff8e9291ff030426341c78ffe071a19ac0ed066923de187801904e241f41c8429f88220a7c20a46238ffe188a462c15704b922a63ba8dd10cd63f7468a8857114b0fac5d848738cda19bc044468f8d1e002a42bc3e91f611ff63fe81c6906320247b54807a1762c6a400c6090c162ec23f4c0e70f350cf6336833d0035186e187861a8fbb0ea42da47bf9fba16fc2ca826705cd1e9e5878afd163629fc3dc86511afa1e9c4ba47b9961e2bf43848b1a8f4f22dc34181f3152d1e6e1848381076e0a5c1cb46dd8a7e15142df89d901c219c402346758c12182c00d44e98c121dec25188570b4619c46fb4041802e006c02044878e9a2d7a1b0c1ed13310c662c38f8d01da0d84733858700162c8a159c64f1996148417f893b0206088c1a882af068a1f0475488b50b5a30cc15942af92ea300c63784e91cad0aa66fd84e081e33d241ca40c38c12310a060c6bb0182182415740c18182030c36e8805002e2adc3638d1681831b7440280c10c123c8415440c181e2030c18c80c10d9a1b740308805090e0fa43f882c70b0626843cd44878032121a18cc8050632188a243c80500361e1c33a87f10d920f9c3d382ff123503c606186cd0dba201474986650ce619c46478ab712ce249c04680f10fe20f9c48d8583169a145c1a586d31b9e27e47d040f18dce03c2060c5b70afe17d40608ecf136903c62c1800b00c21ee2061c6dd100a1ecc061801d061e03c400c860905531fbc27a8e8081e3201436e80c305521ecc1878da906160074366806107d203043f882c70f361fa407842a9956e00643048d8a81871ecc36e8805090e030c3df87dd0c123c1c3f785bf05511f7640286dd090e1ecc06187bf062236a405e801f0d9a018400b825d07d217d43f882c70f371f743cd87e58e7e002a3eec5470a8a3ccc6b147bf956e005c3048c10890f1b742438609011a127c7908e80890f1ecc36686dd100a1efc7498ab7003630f46b684870fba2492243c06112ae006c7ae896b02060bd41a88223068a22d461986c70b06121c62c85171a5e3c523dfc7bf0fbb0d942c18b4c8f7f1ecc17a86cd0dba018440287a70116018422485830f73145c80247a79b9e006c4ab8c3d0f0e008c4af909d0fe2088c1a8893f07a23a4236ec8050c163dba320c7790dfd18de1f68fb08ae7023c04483110a0915766a087de8a5b166424c82e68a0b24541cc44f782b20972264c15b16ea25346a141e587120792261c2d30f1112ae3a787030ca211d636f8b470fc110ce0c1859c867b11d45984299902228d2109c6bb0195078e2e28fe116ca171c59f826f03c5065e3d98c8117161ccc3eb410588d6112c4e540cb819604142fa82ae8197041406585f10ae6044419e881b1d7a130c10b40cb820a065c1098f3d0195))) (q (ReplayFast.packedGroup 6 0x11405d854e808b011c02085f50b6e166c24e8beb0afa01147e18063033a202c32240638282417a022c047008217d45f58def0ffa16dc59e892d008a03040318439224a3ebc6e880410bea1ff402385b7167a0b3c0608def0499018e1728040808b023c3be80a5011619cc0ee4041808e0104042822d00c62414022811080c70104042822d00c6114c224804701e2071c044815d01ed071e0208063010a03c40608047046e4052078c0470892114c0e3823708ae023c009877d0116449c1858749054e0a943ce83330a7a1672042c0630082114c02386050c12182c078830d01ce005c3be822b010a3914062859902a201bc73082a7054a34ca115cfdd0b2608ac73040f18182343402380410892343c031c0c1008210e422b826900c608b402380f1049a01160098044845b011c4548dd10cd61dd459e8faf045909a603181c6845b293423d86aa80c7010421c8457008e1824078860b002e004c03180c1049a182430580170efa19ac5b389d9017a410a078c04701e208b411bc4e903b108b6060804108ae03c41168439008e08dc13482cf049b2c5457e8b1b0e26093207bc0f7046509a611b80c10082115c078822d089210e4023827112c619cc00c82730efa09a437c42718026405211bc0f1038d08b62248047115237443358775167a3ebc11640f18182011c020843908ae112411b806301e2182c3048d0d0efa022c89382698e02093654b8aad15fa2c6c58390c51c9508de30586090cd61dd4116c47b13d108ae6458fd484071c4c3278d6e82af2bfc6268b08808b13a416780168083011c0208045115204440608047008201140ab85c109d2246a0ecc09109463a020abc0470efa0c1a022c041008e24b42cd859d093a011410783bf00de02940ab8237123a02246e8815d8ce60c2c100826d0d4a40ca0abc04702830f9c68540a5811e004c0ae4045814a010602381410082164c0228fdd0b8619946aa8eb51dba1df449a40458082011406080410b263f7430580471e6634343be826922662764645866b0daa0fa412640458b7e011c2c2854501c20a3c3be89d90ce61b72020c141008e055c0ec820f077e151c88e84a5093a01bc48c860b0c12011c06086d50406011400c80411361080e04582690ce60c2c11541dd80d601a44f08749094a44c20ecc0c11a1a011c3be81410a8e447425280c70a7e161406080630c1618240ee86650f6602f404591270e0207620eec1410a8e031c29f85850182018c58a8a97155a2bf458d87af14c9055e023866b0eea20040a0815683b32a5c5568b1b09de29920abc0470eea19ac29f854716ce447405e84a5011607744fe4141808e0304078c0131a19018e4828047808e16dc2fa857d0b36018c638850920c1018e172804780c6011c078814102ae011c031811082af03c40608063041e011c5878b15038e2c6c101905510ae2bf4328822d0b4a16fc6ae81d912ee1d2c3bf8947202a1b7c2468156845b030463d81c716362c542ce83bf123a151c6dc8fdb0fee1ecc3a58329064e18f4206895104e1050622b84530fca34d42e0859d0b36424c0a041578b46055c43984c50f660c2c1c341d990ae083c3f787f707d60ff41fb833d03b20e1c19889d481e3011c06080f10872115c5878b1515fa1944381822d1b2e401a116c063038d03c6023806301e2080e358811081e3011c060852501e216942e09055161e2c5457e8a9716362ab480383a112ee251c1018b070e9a381424384d70561080e0608afd152e2c3c58a80f10b82011c8038975116e35a435f8a7e836f13c4218825c81e3018c05240cd86c6384a052cb531af5011e03180c1019a029422b82e30d62083c0db80470b3612345878b15160e2c6c382822c808f115c1848fdd0b7e08341db80f10546080c1c088f7003614ec02341b78b82303463040a581822c3c57e8b150e062bc452189c5019a0c246f2831506d6018c29281c7163606dc583874d0c7a25443c987911dae140415885a50b5e166c24680a5051a0eaa151c3ed19ed033603180c10586115c15185a50b821ac45878b1516362c1c6ae89750bb6427406642038126115c30a865d040609ac187902c8587018c0608525161e2c545788afd0ca21c0c0e38b1b036e2c1c3a6863d12a21e4428082b10b4a166c2ce8b75091a054c5cb8945116e34dc3d142b18ca235740e68977128e0a145cb42a38b3a2dd40a987a2836f030458d8b150c6e243c3a5877f202a05642ce85a30b4a12346ae8b95172d03c61f781591a91029636f8b952101018e060860500c6115c5878b1501e22ab40db8c7b14ca2b4c36586b105fe040c53f8b07213a088c1a880a4845b1b2c702835d14fd06de0608b0f01e22ab468682ab15e22c5450389c500c6177c54b82f9045a16947ee85c105022c6c80383a112ea22ac2ed82a314ca22040db8d768547115c2c286b10a8a2c1c063874d03120c84365905b047a29fa116c0c1161e2c5422b8547223a123431186b11636401c58381798e0a25dc4a38e0481e30304686806308ae03c41518309077e08b2078c0c11a1a0fb43df80c11a1a0fb458a8b0f00c6115c77e854701e21614247825502f20c441058389160e0e6c32b874d1ece32d458d4179818234341f68178854716542df8fdd06121e6c3f483b7071214ec147c60b0c1219d400c8046845b187c3d9420b8cc6) (q (ReplayFast.packedGroup 6 0x2bc0b58b4881e30f1440887d081871eb418183010ab206dc31040bf84262b9a052cbf11a9e3b3204bc013154101fe5568a19152d018e720850a8083049c2b1401381e2018c00985f5080e004c2fa807f00c6030c0888063002617d403f8041162a1dc41f387f4808301fc0318091002617d40208c2f014a1fba020c04115822b4c28c807f00c6030c587809716361c14583874d0cae03dc55682ff110a25144ba80be81ef3cfc009407f80fe405468d8012817f004c2fa885881531c6479740a5972613d48768bd30b4615d448b407f802617d403180a5017e010403f80a915822c3c5698b07022e2ab428c8657152e0bfc4ad896f01ee259458a40f785fe3d1c6f48a7f07360ba41ab83e9081d02fe61782d30fdd02a600985f500c60fb43f940a58f021fba04bcc9b002501fe0318b1b08fa004a031c80b0025010e2008f18802703c40098063008201fc5788ac100862ab40978b1b0b52025c0549015014a2f4c698900b021e12944b18a6505fe03dc1ff80be81ef01fc0318041025e025c0098043015240540528bd3035636ec3b48b15034a1674698849d0bba06040c18dd1160e2ab417f810f14ca1294805896315e22b0458d85a915fa1b543278713180e07347698a970a560e841a78188815301040c7877b0946304c59e81d902a209442ee83831f690296009901501ee131c052845d15e20104560812f163616a403f89150e9602a207bc043155a0bfc0099015012e2bc40208ac1025e2c6c2d4807f00c602dc3328a6508d2403405fca9707420d3c06a818881532c54583820315f9025e5788041158204bc58d804300fe2c3c0cb8d31091a025c58380a9098e2c52054c1790f91025e04b807f0086065c0318e7b002602a43e6823081530104560812f15e22c6c587806300fe025c02181971a621254048828d162a1f244bc892312ee251c4ba8b61116e1c1473d8dbb091a15845e983d109aa16a45568a43140e271457e86511a3a3f2c2bc86e30ea202a405f8a6504be09642ce85dd02c23a7c0da862d0c4e140c0ca88370b22420c07b81f6832f01fc236809780fe018c0099015012e36ec3a58041158204bc02181e31a62065c2468b0f15e22c6c1468b150f9225dc4a38b97067d078e03f80630026405404b8dbb014a065e2638786825f3b24021807f00c604bc73d8ee6825f018c03f8013202a025c09740438026018c0f18043032e246a021c4c703c601fc031890f0086024427a84f90b46056c7e5404380c6243c00980430f0d078e0318268832f1dec48740b7821e3be2052c47100fd025e0d581a7008a2f4a021c07f00c6004c26480431b76010404b815904ba1674010825108fd010e1f7907d0036010a04bc2b9173a2f4a03fc04100fe029404b87750cd602dc2518d150dfe331c23786aa816f01fc05280630082025c3358013016d061e73c8a411ad5050617f88cf117626640a08b51044e0f4c0838348816f37443ba88a4814f1d5c37940a580fe004c0318041014a246c3bd84a317362cec2d1825102a6056c03780b712c50296052901507460fbc053822c816f19c45b540a58ef602943f740a782b222f405380890de21742053c1e3032d02962518b3b19021f2c13786fa80ff0104031822b15e22b0403f8097155a0a3458d8ad3161e2c5438282ff1146194419f407f845601040c38b07098e2c6c5878ad315822bc458a80a7014a1c143e4807f12ee251c05b8272830f08ac03183e716362c3c56980411582146457885a9140e2714009828d0fee2c54053874b0efe1c143e4901512ea061c0ac8b6116722a5c17b8ca71b2233844518e2f0cbe19445a8887d037222ba146c76f10121fba139c705095109c633789d284570104031822b012e09a63ff824e849b0a5c13d423782a63032116c3ef0fed08ae03187ff0fe6310c15e41dd807e00ec4d289ea82bb1c1c16d8792828321445a8810712e5004e020801302ba032a009c06300262bc456981dd1636131c58a83e90fee1df458787051f622c1c0208ac10f9225dc4a38e05091a1d2c4ba85db0cae050461d8d308283023c3a58093099205020eec06307d204ba0e3c01f1cd1050634d845d1f95004e15580630082152c0a0815d160e025c0098965014b2c6c5878ac115e2290c503854b162a029405387c90e0a17842f2897710b6251c4778c8d1c0906de2f289be82bb018c42b41418082152c7b6809700c60fb4097c7ff0fe5018e0788d0d00c603c6020821280c7018c00986050082025c0318ec910622bc458a8b1b00822b042d4860515a6146450382ab0bbe03c4486891f17f233f431286270212140404d816902ce268a078c013155a0bfc302804115822b4c28c8679067d0306395864680c7010403180cb100a3daa031c6050bbe01040608b07012e018c26380a5961e2c6c5608ad315e22c543e48c030149018e3ff83e9076a018c3e940c18c0a2b4c0208f6d106218142ef80f1161e2c5457880a716361c142d487c112ea25e445b8b6118de248c67f84b30c4a189c2808167018103de21f8caf106d03065218a07138a1a5c35f86b114fe2bf441b843f03e232bc65880ab11ba119406040f180822b02060c5190aa902963a685190cae360c22f84611486271423c408591ba118a031cb650b2a18c2023c413025e103a020c8ff008101160db85a2808301042fa8beb0afa) (ReplayFast.packedGroup 6 0x26046018ccd08562b02018c66500620c32107c31100260efc0c081051d6a1cbc396870107fe2c745568af1203e38c44c08c03199a2b04018820f01de1a4c6f6442b88ae083a1ffc66507fe12944c584771aca18d432043ff8cca0c363d983ff06190efe1df8723020a10ac35d801320d110ae1df872b0e5a1cbc7b243bf80261c8c0c08105077e2c6458a8aab152a10063648002877f0efc009872b030204140658ac116362c745568b0715e22a5c3a985a90e890efe009872b020a1cbc3808fdd0e162c6c58e8aad160e2a5c3a98c970de906060c081e58d6200420f0c3d905b237520a8c151011100c6252845100610606397842b030200740f041818e5e10ac0c081e1877e07820c0c181061631a20f0c6af0195060675a86b10196141c151872f08561c2c07a4105820a07941094105830204142fb85f31d6a054c397842b00461684252872d1fc60782082c7230302177c39687010622079458a8af1158233344b78bd500262c743f187df07a21d4c3d28b07020a0c3a0f2ceb502a61cbc0f243118e562c6a0f2cfdd0b4212941878c6883033ad40a9818108660fba0c0ceb502a62fb4187872f0e5610041888089191606040f243118802128c2d1817702b601bc2498088861f0c3c18842db8386162c32142978302368c2e080e7052e0b6a293c7a90f82149c340433d867a3f0207dc0fb19c5088607585c30a8503e657086bb01961b1c57d8319152a2c142c780f90442164e17b864f069a3ae207ccae10d76032c18c8a9505ee1aec57086c715f6004c58c8b05023628fc50180f904431b4c53e40f9930224dc45a888d04460d342c8822101f2152441f459184460d34787458d867a2c622b1c2f703e62d6a2acc3e7082115567ee853f0a86404422987848a5b14b42d190a7200914ee3c585b70c5d14b600f8091118914ae2c68e8889c3084c29584e11a6a3b52270c58309c114ae2e082988a171fe451a8e1707ce13440c54325864a29a227ccabf14de2af47a38aba89e315fc5aa87ba89df173c5f440c5818a0222274c7f1035e1fba272c3d7215513664028bac899f0c241dd8035072e02ec0b982da899b098444d88ed095913260e1881d082d1076228869485871344645841c8203070c2c5864a81831cac332810101820b0a263c74f177d13161a8864c839b1f4c0e687d088430f34210447f90220f1474280f11bfa1ccc23f44b980262b6a259ca891516178c0098a9a8953040c1a88d6719f91256185830d861a0222243c07d1ae10b0e16187d685a317fc168448181e60cba179c7f30fe23acc0ecc4fb03b10b162088417058a0bca23fc18106b61b4c70f42d18c02008a0f0c2d107120784188c311011111f63b5876d004511e63aa84d90f2111be1a6846e887b209421e8b5888df0bdc6978d2116dd11b6184839688cf24fc6ca8b6e88cb0bfc68c445f8df213d437e4313940a0c4c7ee8f7a88870d9c5f2443b8a4a02fa210cdab0fa1062e7f18811031510761c986a702ee01ba1dfc57f077e150c77a80e581ca0222203c2f7120d10064968b75011105ee0bd81c487df09dc71243e987d60f4e1f48022877f173468f43a3854a08421c3c94b136d0e0e1f2839086c31ddc3bc80228497092c355427387ca008a045c74f16290226044808a811b0d5c72c83c104e5022e046808b00450d7e2678546829b05342d0435d9fc60f94209433fa0aa283219ec01315c10cc614a82f2865315f477e416b83da0024629831b02d63a5a193c60f0c1a008a018cfdd00610c1e01d803d19c50afe3ef82bf0fc50ba635a86bd00ad0b9668d8803156e008c2ff8d8a85c70d6c5f24235865e028411a404390220eec3e982e30086170410942e387761f443e984d1040a0c2400e82e31bfa01bc5fd80bb1ae90b8e034818106bd010e1dd87d10fa6134410283091e520a6c6d1806f008606040ea835e85b70c241dd8fe51b8d081618483bb0fa21f4c5e28c0d0e7a05dc200820501450b3e585801315b909764028ab71b1a3dc416741ef87961f4207ccc5b0ec6139435040d38e5619940f7401b803608b2011c0172029006e5b1825c8033240c3504017859e0b6c7fa900105ca0b8c5168019002e006c36680231ab222b40698f1506960d941b38dcf12ae040c00d8019002e1aec3638c3d124e088c07c8ca485cb0b8c2c48a2c85c70b3c00c801700361b3401190010d7630f43a986bb187a0b6c7fa90010bc61a5c3ef8983116e0b942ed82e285cb0b6c7fa86cd0032006c00b87a90a3225a448985830d8e249c4de800709c10b8e16d8ff51176178c00c8017003623ec46887df0c72260c63785570902193c5c042db8aee006c00b80191c8d0b3e0098d56859315142668d268587133419984010a7a175a15ec3570c510ae6515801314950ac6347878a85572e846cd42a38afe153a147cced002605e60bc8ab484a33f841288392851b16947bd42739c6e01ba134c715193d09763e9873300f909660658ae684a30c4430d423183e61c4c5d0422d8fa21f3c1de807c845719b426242038f6210da0fbcae515ba2b6c19d8ae083c711a423381d98c26004c30c41cd89a2175a0d5c1bf1c01065e2ed8191962a2c1c2f78b0e831f1afc3698ae30023004c00841798a322b1a097c01315c5049e21d8ae4822f064456b40f798661c3460186511afa208c68387dc815f))))) (q (q (q (ReplayFast.packedGroup 6 0x51a1fcca430d9a0ffc0638a3f07f2288c5218c3718060e8437a87c51bd21c0438985a5147628cc3328415176a079c3238a2a882b0d3c50985870a850ffe1fc8a23148601d4039807100aa01440298c3707420be418e86cd147e0d341a78a1714261af40308bff14960cec3648a3287f3149451582b91486032c1fc8a330d821b2402b43f9986e1af450b834d13b901de33d807687a7115c2be8544866f004c4f74313902a3a4a175c2eb103a070c26484151916400a182c01301050ace224897d0a89020e369808285631b3c04142afa1863b642d040118d7200420c1c6650062191a0a6c655060a256a062c18302fe053425280c484b316dc25d420981c215120ffc0210ce60f4a0a8c1ff041201bc0a88232841f1c7464e8c1a83ef3cf404186c70d76032c0fb80c3878a204423f80bf88420732041c6c7017e1b3415880831fd62c7a041c08315361b3458c86bb16162a0c58081f30e26308c5b989770dea4072053c30f0f65020e35d80a71602020c2bb82e30d9a2c6458f871305620d6c585864f15ce084c061828d126d030e714864f0d3e329422e874b0ace0c4c10740a79616088c541408396162a0c11183f916022c2c32780830d9a0ac423f8b1f163209645d7869f194a1d5c57a864f163e1b3458c8713055e31b456b8a4b139a029c19b80c2855f2b5c4518ac506322b9a053cad715ea292c4e68b4513ca31b432780a7036e041c310830112b509663898b0b1252392c21c8ae718f6032a053cbaf168a31b405383fe81070fe45808a83161629a412c858315ae2bd45258a0f0d9a0b8c58c82b1163e1c4c5738e29055e177c0888e11075e38541d18082855f38a41118351055e0acc3e187c1012e0e6c2d28de706120df41688671017510f62c989368877111449b4405837a0d721fcc81b0b120fe461c8a9a834f069c00e43f98d9a0ac467c8b190d8e2c0435d8b0b15062c7c5e68b1f062a1b1c86943d38df21bf427a84a685530aa406542b185621b4c54142b187a62a6c5898b19056225d445b8d6914b50f4e1588977128e25544ba88b716262c6416786c716021c0c68e83d3163e38f479e8af50f22140405f852505090ac615884050e7e10ec56283f90bfa2b9a202c43b158a10cc1fc42b188762b141fc82b115cd0fe63638b13163210ec1e98b1f0e0a2bd45628a4b139a0b3c5808d7d15ce16942d785ad0da62a0c2c1853f087238cc4948c33128225445cb8b99196e442c3c8848d109a016c280889b11de12440068ba306d609e20d0c81106b60f142078417034233ec0e242718f6219bc336808904e10fd6336866f01110fb62f18df50c4e1e3c6cf897519990f4e2708ae6879b15fc6ac42cf8d761fac2c686bb0fd60b3c2fc8b12859f1aec3f5874d059d0f2e6758b088037203c00d432b874213aa168c2d1071216742d084f300450b460ac8b76858f1d3c68e40ad81b6002405641b983720a3e6d183cb051d06e61638c0d01de0f342a3869308a206e2163c2d1058e0cac172c66907e90b462a382c788b23672147c5d51b463034106828f06661ec420e8494851f368c10685d5181a14f434a8cad07e9055e33590f6814b1b1c40185890da6356417283ed05a21df43c08ca3014a12e400981570f7a142c1e98f5115160a3c38087d1078e121a147c88316e61a0c0f98a7282af029417283ed05a21e042c488030f762ea43698d590efa0b3416387730fda18043a580130fb6415439f8609009e328c21e82f5061e0fe40ab806b038233020abc15f12fa2e1c1ca850f088e0e6c202864b091615142d2845d051e220c4ad8b7f12de1f1c0ab443d87220e641d9815f003a33c21f6c2e50b12200c00b87bb0d9a1aec3f983fb0a1221c2052c8030bf60292172cf3d05c90f4e0098179087a2b92172c80305ca2d047a184e907a50b96172880307da182636985890d9a200c3dd834b012e12e40098a8b0c1229ca1f6c7f10fde0fb4168460995ca2b845ec8ade8c0f0d341a88a508c0b1f6c69c45ff92ea260c6f98846851b30cc60186810f8210e414645fd80161e2a2fcc01315bd17d60ac8b388bdf17e42fe80228bcb181c30180228bc3344463a45d78f7a1ee43668e1c84b7096c25845d18b163d7a2e7c5ed1479166682a86cd0f7106962cc81a50039166684c81a502bd09a6658826903ea1a22017cc5b0ec600ba2cac6b3002115ce33e8e86812f1aec04b45079c520222278c58712f911e62f58c1c812f1b1c04b43f58cce022204bc09707e9110e6a7899a887b200c27843ff81860d121fac6cd154e0fd41ff4433901e13c2215c58f08850ffe55780e715410fce0f683f3119906e624a8332831b06340dc43f38f521eb465c419b9d5e1a0c34081ed087906560ca819b21650fae2e6853e877f0cec1f943118f562262186c64f08f102be01480ae8107004c041420f892a27c20c5c1550ae506060c5829882b7315c18740e7909e1382044c0e70111053e0a7808882ab055404440dd81ba0222070c0e10111037e06f808881eb056c04440bd817a022205dc0bb0111007e00f80f482bf007c0af401d803a057a08aca8b00ae2a82089c0f914c5005e4028ab70fde1fcc3bd83eb002d04165bc811480631cbc009810503020efc107830d0062044a186c6af041f1c043918eb5020a06041df8311041e004c5838b15163a2ab45788753166e) (ReplayFast.packedGroup 6 0x1440a0418780a2061a04ac051012911160038998875701441d5409d800e027221ac051000e20b220ac051000e1bba200c0070af50ffe003805113290efe02883be855b014400382ac8527014414943f980a22df2188c00706210f86028862087a7001c02883e08787001c7744379800e3b021bac0071d5d0cde0038a1a8663001c0288f1c865701442da409b800e026a190c00710550c1e003889c801f001c00742eb800e2092174c00710510b460038b50858b001c0288b2a8583001c02888548573014400388508563001c028885a8103001c028808085530144426405b80a2016a14fc05110910a460288b5885130144658424780a2001c423420986a229e453b833b14f907661d78382835306a40ec41ef85fe2ab20d2cb1d155a2c1c57e864f086904f658a8b0715fa29fc58e875304460f5c7df40bf80260f143ff80be8077070c2bc803b1ebd043e0dd810f0279064e0d2856682eb0f1416280ed03dd0076404801306b20ebc1848bf707ce064c0ba81bb02be007406f832e83f30b041984193875e15620b0c3c50232095c1e140cb8b0a032c755403d892a161401e40ed882e0a8416240cb892a00f60768160807714544b682eb0bdd00e60e185d0800f281c00386bb13f5001e50380070c9e1b1c4fb4007997e24fc41d81f9000e064c3698a06800f281c36989df197e24fc4ed80cb000e27ac5038d2b13ae365441d803d007200ec1a8824683f324fc6ca883b140e00f401c803b03f2277c36489db0412091e12381e7068a0bfc70a80968413032c00389eb140e34ac4eb86c906a2276a0fcc93f1b2a281c183834d0d92276a0eec3af0612093c25a832683a315ac63940cb940e032c40c8a0281970cdc50786c713ee0cec4088a0a807f032c2bf880f0551001e34b803d007600fc50381dd13ee193c6258937127a30cc47c81d113ce27bc0098007141e1e2c4f985e30ab507763638a0683a3152c0ee419393ee00e42c889da82db19a43338208829712cc546407984ee09bc0aa814b093601ba03ac78d0e7201ce57086cd15c501c62d88e6a80ab172403c4053829e01ba028ca4300a2064c523405182da1b3451f807100e6014c03a805100aa2ffc15c833b0d8e28ca0cac4490a7d064e0738a2a82db1aec5214161889215120a3cf0d05b904de0418b1c81b715ac2a140b59b0a087462584e708c5019e0338626816706f431f847d20cd02c61378396815b0d5c631407b80de1734615407785a21294187402b8afa3d7a001c2b10056000c58e402b80060ffc50380b1015a00ac1fc88c318060e8437a87c5052212f405983d711fa072c03b823903e61c8436d80ad0056300c37a83a10f8a12f414883f919620ac417c831511a634e47608c3480ef300c37a83a10f8a12f4056802b07f20be403b807b11a502ce00183ff162a230c61b83a10f7a0be418a836b02c216bc0b2802515e20dd41a5881d03860f4414f407b815a300c37a829107421f1425e83f90056213444d8849110e20bc43d88c305f207e44118137016a051c03d8193080102c61ff8003162a300c00180b10dea0e843e284bd015a00ac15883f905f229945788df901b601dc46980ad0056300c37a83a10f8a12f414883f9105e21ec00188c3062a0dac6d680b5028e02cc0ca82e881b70c5411c8d388163000c53280b100060e8405681f315fa30dc17c886715820d4c18e80c707a502c600184e2815b30dc17c83a1064200a41ff83f91186300c37a87c5097a05b405686770162036c417872110f6234c36d832a81b70be460182b10006230c78f83d7163902c661b82f907420c8460187c502da1bd448083f9118614a405881d105123c7c1bc8193028e21e443180da83a302c4294816d097a00a4417886501b502b661b82f907420c8460187c502da00a448080ad0a5202c406d8c0307421f1437a84bd05620fe446182f910c2219443a882f11ae0a2478f8b0106f20f6c0a340ad986e0be41d0832118061f140b686f5097a00a400183f911a602b40648a0715fa15ec28840ad85f2300c37a85d70dae30dc1d0832100062bf460183a10f8a05b437a84bd00520fe446182f911ae2334417884d10f6219444d80ad03a204da1ffc36b062a300c00182b10f1a1bd43898ae315fa165483441d1980628741d087c50dea230c17c8529019e234c0a3819311fa30b41ff81d08803026447e4373940e271459742b180262b8c001c6c718061bd400186cd19e501de1488ffb00ed000e00986c700062c0460182b122222c62195c37306f2064c76f4003986e300c1d082f90656000c2bf8401063a031c44785428803000c40d832b0afe31aa089c3150c0e3c5a001c1130d9e000a174c34f135a38c2089c3f9118630dc60183a10dea1f1425e82e92222235c4118aef022627042d7884d105e226c43d8dad07ae0d3c47e8bb50db21052174c2e908022ba2174c2e90d8e300c1d087db0f8a16bc1fc88c315ee26dc57d8cdb1bd204d475d887511260e841b591371b5a0f5c4c180b311fa20347cb8225044e098a06dc34f01b50cae109832b18061abc35a8adb22222b82195c3f9186e300c2228ab515b62b74223845106562962228c81b135e2ad475e86c102f224bc57044478f7a049c6ad444595ba0e8417c833b0c9e234c55a8ae1088a1b3c5394445986e30cc0f98ebf0641105604c83ff80f6)) (q (ReplayFast.packedGroup 6 0xc3c07080e30722100c1fe8138808315bc22484690ce204ec01981db0362010424540f18ade03c40938aa0827711cc6da40f186d6049c18980f106c601340758b3f0302048c0ba867101c2038c09d418182320e745f441758ba6048c0ed8175006604ec22480e282eb03842348f5881e324141898d3881d703ac07841278b82088413c8119093a2fa2091c5d31b46170413681fe81e30d8c0d540bf8466118a039c01b00e62b943fc86cd0da61b1c05f8a8b01e22414742825d002e2ad42d28ac70bbe333c2158a5881e31b4c53986c715b6006c366807315ca02fc54581f30302025c3fc8ae115be0b3c6b4892912662ebc4a08b4511622e64078825914b20d4c480836d213a28c456e8ac71ed60c9c0d640f1803601cc57287f90d9a029436380f1073604563e88dab039903c63638adb0d9a2b84369801b00e62b9405f8a8b14e62b7c6b489331162060404b82f903e60d3418d40bf814a03c40d08175017d01ce3668ae1003602943638adb0f7a1c4c039825d002e2b1c2ef8123156a049c08a8a8b0a2e1f044ba858f084e296208ac01b014a1ef40918127156a01cc12e8ac7022a025c41c8cab14b10456039801b0d9a2b843698a730d8e2b6c1b58114824701cc00d88050d9a2b843698a730d8e2b6c74c8a590d522a2c1a989f9012e045626c877507a62b72039c07315161b341678adf15c21b1c56d8713003602943de8ad90da629cc28b8115156a049c69d82ad12ea25dc4bc88b7107a2554491858f106e442c52c82410486048a08ac01b00e62a2c5db851681870d6c40280a517ee093c0ee81a909b101ce36682cf15be2b843638adb0e26006c05287bd15b21b4c53983151ad224a45b98805128225dc5cc833f1bd234ec0c5825507ce0e6c2c18e990b4a265c1ca401b80e61e340618ad900360f340de401b8036020c3698114837b006c36980830f1a04543c681f681db1d6c0f0401b81da0e6c3698a730d8e2b6c1168a8b03e6006c57286cd15c21c4c1a682aa81db08b454586d314e61b1c56d8235037a1c0407683d108de0faa076c23501862b6440b80ed037a37fc0e087a1082506f6116823501da1b4c363835d037a0dfc1f1827517ad06f60618ad9046a205c076847d0ece0f940de8add08260b5c122437f8d8e1b4c076822d046a0d740618ad9102e0dfc16b824507d71ad456e4245845a2a2c3698a73069a0bdc0618ad90d8e2b6c0f9864f044609144468c3319722f4455a84390afe0faa1bfd0670a1a144c202802286bb01b4177826f03fe421a11ac01b15ca1b1c56d8ae106ba020a116c6c701862b64369830906b60ebc70a837f079a08d2076c0c315b203b454583cd094d03b656f86c715b6006c57286d314e603b45708b2512522ebc04186b51b322b72076c6c715b6006c572836b01061b4c53989af0e9e35a43cc892916e630cc4a0897712a22e641638d5d1bd2442c46384af07520b6426b828911262394130800d0921006e0618ad90da629cc3638adb00e61b344078043086608b400d8a8b156a2b7c0f98d69126622c414c83b500fa0a84076840714b1030e06186cd15c1030e04186c715b6030c1ae8ae482fb1d6416240c381862ad44088181012e05f45db8c3882fb18744d340c38886030c23341758d9a20441ad83c502ea270c0be81cc81871b34292861d0d8e030a233c08308861b4c3668181022907de36981f68887020c57286c715b61b34570835d86760d72213cc6f1e6110367de87e0877310c4239913883032b8c14c8e1709a206041e8870100862a2c3638adb0da629cc237835d8d762b72101c203061d0b7e1848f4a855f0d445b7429586a2446c6888ed084f72fa43ea425990223a620ddc3d7037508ce47082c083cb177c4cd8fc08377119c84e41a190223a640d041b193da185a0d6c443174906860d088910542368a0d1c0890a85067e3bb86fe82df1f2c7c98b3e82670f14785412da1f233da094c0ef05ca3bac0374105835a3252062c6570ea6136c3ef89831302176c4a1869b09be3812045c2cf011502460fe80ac808b0ee41c4402182de0caa008c0c50042079412c815907ca17d416f80110b3a01142d285c1012206cc0dd819f0a5a15a42c18b1b031625e44918af1025e189a048c3e50bea0564008859d0b7e0b9c119829505be02442d18c7107620314010808f0a0a1ec40d8840d025214b42b58104825304b4094854480230b7c1f285f5018a00840ac81a30022109c15784990a8e14fc13d8fe305ce01a414a897d02661032008c2df03460f940ac85f503ca09642d285c11fba16fc1d882e7052a0d740d180130f6e207c00887a685bf0f940628159094a109c7dd8fdd04de0b9a0c5c5d70f8103160ac80c5061e08cc1f28d48818b062c18781af035a0b7c062842683170c3c0ac809109ee06bc1cc8cc90315022e0458b0e89732c6c4118afc818b05641c98d49093a22f4062806e83cb1b1c0f2427b8042023c7ee827b084e27b424c8fe2896b03d42d0439f8e221c3c144412f825e0e7a08ec11d14fd12ce600832281db206c1b381c306ee03b2253c6d30d9a07da243c2d1051111fe15c828886e729e419d8a76868f040c1a8834680a301441b9426980a209a2003c00700a217fa0cdc051000e066a0b5c05102d502be0038051015d11460038051122103de02880f6888f014434c4141800e) (q (ReplayFast.packedGroup 6 0x153a031c1130d76002c17b8011002e084c0bc86cd09f1013e00581130d76029417b8011002e03fc1098dc302f2415c2448abb17ea29ba005c00b0226029404186bb002e01e479e8a9315222a1c2bf84a114d6088c6bc85df0cc201ca005c6cd002e02ec02180c30da604f435d8011006e00c400b80430a720b3c04191551306176c3488063130a255463790d7009e1b1c2eb873f064a1e44039800b1a8e395a031c11300861aec031858301f9018e031813c822b075412640f9826205ea061c6bb0d8e0fc2021c0110d76005c40283e705e500ce0b782608037004c09b40118d9a15dc36986c70d76005c00887bd09c2010c86a83b510220a641e78e17003604546d18da51b560a6c0c982b302ea33c2008c6d30d8e1aec1b580370226004455f80fd157629bc55c80c307a62a1a008c6c7002e1cfc00885fd00e5004635d86c702e6214c041801720aa1cfc01b82cf0da601cc00880f921ae053c1b9800b07e216947ee834d00660bdc11787c10502031c1ef897512ee263445b895507520e1c19b40118022005c0c982170aaa180c2f283b104ce06f41c84193861e32546e441739e4201843078173061e32540f1856682e713647908327059a01841f380c307320e4424782291fc5057e2e18072829f161c49540f5802e02ee270807280f3206c2954017827a0ce400b822d0325005e00b8339029d005e0c98e23070a0e3c05d80f50e9601e438081731862134459f806f054208cc00b82a3103606740af423380f2064c711838f02e630c459f84d10e0202ec07a874b0a7a005c3c58072802f00dc2d280170bb234fc18241739c460c240c984490a8e14fc0b984f08027004c03942039b4201ca0c9c0f500f208dc711830903261bac1ca8c8b0406113417342038a8e14fc0bf84f083270ce403c80f5046e053e0398233169d02ee07a8079067202ec0c9814f046d064e2b68449142102ee101833901ea01e40c9806f045202ec11a8237861e34b405342358672080c0c9806f045202ec24d8fbb00e502ee05d8e230ce2126c8ae419380f215b410183b104de0e441ca87b1061e43345a784310325080e07a86e70dd21ecc053844908d2080a07ac0790e8203d4039823384ea09bc0088e111fba008c2798f07096a0e3c71140f580f21d0403980f50f62154c18740f59c4603d41cc407980f20e2c19c8e23045b03d4039407980f201ca114c56d059101e60de89a9094616fc7ee85a31fc609bc03c83970f623452110c2850d0d05d60ba8390843f01cc2ef83b50fae08dc2ce4211812e2ab2072cda301c907fe76b828880bf19cc02f41f7801e21720f0c667083907760c0849083b70bf417441cd800639c20e3c69d0d42196423140e3838e038a0e4c8cf06f106be281899e83470ebc1848333065e0d5c108419d833a104a0cac0c7098103960ca80e4828706540d1407380e62b8a03cc2d3035e13ec011405384ea09bc03c8023092e050c02941bd87c609ca0ddc2f106ae103a0d8c71d052106b660781a280ab070c2c080550782032a0d5c3d90572061a0d4c10707c1005600a82c0834f072418083408343072411440e58a7e150c22980e500dd067e0fc839482d324844ba898302d218943e087c5060e12dc1494183889612520c0c2e911d105d60d3839682ab0b3c69e818a82a3020c35d9046829719e44c041138a4a04f201fca89159e2b445388acd022606ea00dc037014a1aec01f801a812b12a404a4037806e04f61098072827705541c941398eb6087c66140378d9a1aec01b41238bc23bfa01bc123006e006a093c04900b623d201bc6d302461b1c2c18aff16120f2c54080371532015e327843d19bd00de5408123163e1b1c57f8b090c9e0f2c0938a6700ae38a41a8822319be24fc6ca8a49155e0c247118089006d015e02b81230b06049c22785df042e40da02bc6c70f161f940918b1f0d8e1b4c3c5844908720a8c2838a9900ae2322093c6d31502161c3638aff02462c7c35d8b0904463a6440c8b17189224dc57283190b262a6204dc09b0c55044649b8951189a233c18682eb10fd03c618589908063005c09d85df0062206436786b50d8204f409c811101e2020a088c5df0fb6406c3ae8d990b3e3992018c12301061b1c018406386120ebc6f382e506f900c600b814b2035005e2ef80171cca020c0ba81110062060c332812700c6253c3d98097093a12540a88d3882eb177c00b82131cc9044680d8175012e1f6c73287bd0bbe044433587b30d9a0cf43898181092a129449685a50b7e0f5c31989e08303406c0ba81110d7a181404b41118fb639942ef811082eb1f6c73285df042638441378175205e0cec3668fc082eb19ac05384a5033e190413f414b867a0cec81787130fb639942ef813b0d7a04f40ba8097042606040a58d6912522dcc4a08977058e1fec3e0418186b609c46f341758fb6399409d82cf0bbe1d1a0b7c8950589056e06780d7090d04e65758139159904f653a813914e104ee5768acf0273178c0918082824f056c6344123802601ca078c7f30fde1dc41f440e186b20cd203bc13d155900d61e28e93061201dc01a8cc51b4609bc5d384cf07fa0a5c63f403586123a4c3958b3f0e623964077808d07fa00d40508dc680ef170408c815300ee3682020ce930ade05bc482831301e233141da8da30ba61704091826f0082) (ReplayFast.packedGroup 6 0x2405d812f165a260c406803321ae3714041811702e3088c1454033965a260460189830bb6041404b8df91d4e0e7c4678444801301e4061870f0e221c0436281170a96195c061868d16fe0024441400d84aa0b7a004c525020a00cc004800d03c100ce5bf89850fbe17a445989b9126e250c32b836b02e200cc21486e482e3195c1b58105126e2dfc6018943130a1f7c4dc88b30bbe17a401986e509621234477817b00b605c46fc809680670adc01941e18cae148c0fb885f11d608746c28d79126e17a42f3894304b60b1201bc70103c20ed401b420b80f203d407f909d022d078607f827b00c61c0401881e100f21b0c07a866304221f5c1cd83c517d2025c22c85470d2a031c35981e7023a12cc76841e1806209ec03187db003a1c0434b827910261f5c3c183c5078e2fa41e483f7081211642a381e104da020a0f0c09701fe1d74108811b091e28a4126827d0bbe37344c1880d07ae0d3c6618b71043202ec16a817881c71ac403c40b7846e0a12057c0f30229014e2b280b701c500760b7805304f6018c38082f7012e0ebc1ac80e9003a08a43eb401d85ee025c13d806300a60d646e2811703c202943d687ab022603fc06182610b52007409b843b015d0786029816f21ae065617b809680a709ec031870102de0bdc04b8053032a0a3c061826102e309040af806f041a05c4135838103c202220cac27b00c605bc17b80970e023184078c0c30d860982057c6ad04fd014e17b809702de014c13d80631b8a045c1d780a502260bdc04b870118c2030c2d480ff0e1e1c4413d830306020bfc04182f500c604140098137041601e40058223052602bc2ef85e90bce26e412683dd01e1014e052827b00c605bc17b80971b8a045c1d782f50e020a5c0618bb9119604dc10580f50b4a0bdc04b87ad01fe01e4111909d00a624dc4c18bdb0d1608a411b853107a2065403742978b4a029413d82f7012e0c0c18082ff01060bd4031811301fe0414388870f002604dc10580790016088c14985e90bce02bc4dc83d107ba3094078c05101e61064078822c815f1eb44c1898116c2176c60185310a5e1a8c3e2841b015d0a4e3878dcd0aba261c14989230b550a36246817a850b08a4037411588da0e2408a427f9b3201e2047c08f022a0e0a13dc67704cf099c2cc8701102609e63e887cf04522fa2139c17b222601ca138ced918e23514126426d8b0a30aa133c0ff01ea1c0c031426181fe1c1407a425d8f2612dc3ca40958a3202520a3c14705c1000617d8000833711dc0cd42598f5615ca01ec56b007900fe02f803e849f01a427640738b4201ca126c59d00e5091624f8072848316fc03942378b8e01ca11ac59700e5054e0a9807282b305640394233893201ca114c5c500e5086e2fb8072842f17cc03942138be201ca104c5bd00e507be2dd807283cb16e403941e38b6e01ca0ecc4a300e50756301807283531294039416b893a01ca04ac5e3012902d600680b4800300040b5413987ba04e20cdc6710771010e4a5819a807b00f402141a5821206a203dc57d00f5056e036827a805300a40ad402d805a11420cec06d0f3503ae2c280ea832f0c240ec41938cd619020c8c5d3073905ee2cd807282f3179403941758b4601ca005c00b1e050476005811c825f002c0974173801612e203bc00b00ed05be00581ee80a3002c0284155801606920a8c00b13fd053e005819080ff002c03f413d8016225a09dc00b20f104c600590b28247002c8344117801629fa089c00b15e1041600589c481ff002c58740fd80160da207ac00b1629039e005881e8187002c58d40bb80162b4a052c00b1581025e0058a968107002c532407980162c1a031c00b15f9018666b807280a7002c0cb404f861e04ea01fc6f900a61bda01bcc6700e5002e09e804f002600fc03086cd0d76160c17186c71c4e0c9401b86d30106002c04b804305fe0f5c0318b0515ee29e4389835117e6379414640638106002c04b83d705fe1b3435d858300c20b8c3638e27064a00dc369806306e61d4c26240638106002c04b83d705fe1b3435d80610b060b8c1e686c71c4e0c943698a7d15f6088c15788b9101a2dfc4c18c4b02a211740f240618d9a1aec03c86c707e2020c005841f012d00fe35d80130106160c366806105c600fa030c6c7022d00fe0058845012e3fac12c8063007d013e02786bb00261b342c1806100160d6c7a8836706ca025c891808280c31b1c5a687bb17ca206c429404f809e3a6440c8259006e018430e800b0d761b4c3639063063201ca027c6d3009e01e60738072809f1b3435d86c7002600dc005809701060c9408182090245010e24a8dbd08d204145de40318b8201ca00bc561020a159a008c2cb00e5002e3668011009e03d401b80310da61aec00b82cf0086020c8aa89830bb601e4348800b217101e602780f5006e005c00886bb008600c436985388017013c07a80370086005c00886bb010600c48aa89811806002c6fc80790b4a16b403986c701ea00dc00b80110d76013c0218083006245544c08c03001604d409e8983101a22ac36982f719461cfc1b98885029e0d34290851f064a2f2c081829f068a086c1744079809e03d401b80170022010c04180310d8e0552031c36517c9013e089881b009e370c1b28f2a809f013c0058315002e018c2bf80730a76)))) (q (q (ReplayFast.packedGroup 6 0x89445b88ab110a255438b8ee506f207fa034c1370d96010435f8079006206445f4856b00c603d441385430fae10e403487011c9608444948bd51d8d03860708eab03ae0e8a09fc35901d21cec09f41838e56080c05b822904e5034e01886cb04ae2fa422c816b01a502be1e28205015e0c241fe839301e6054c2608c0d016e3312060c257016e24641068183018109ce332823503b2093a11bc203046e060206fc0a101be19c40d486fc82330f1407780310231060659f866b198a0604114823500dd072e1da82a282b305e40ac40178cd61ecc24a81a908ee072c241801684e339443a783d1001a2e62134c3b5061200441018237045201bc1378ba708da0ff42404159852e09340ac8022815f0f141848c63015e31fa0cdc1a9033610da129c203076a08dc1148b3f00de09bc176842f04a5080e1da87d70232080c0d481d90dda0c3c0de8f5282af19ac0ab87b308ee005a01ec03d0119087629082ea82930ed40188149051e046210cc53304d2033c20041ef843a34020cecd011ca2177c1e8817b0d4e287a099c1ef026503ee40a85cb146a0c4c13c81991db60a9c50f8be904e60d7a05cc21901f5028e48b80b9033a028a136cd390421099e1dd87d084bb15c4238825c848b143c22a824484bb084c2b0425188e239ca093c25d024d09160b584d2824f049c3ca404f84ee013a104c2130411076e53d80f317f506de17d81da82ff06a40ad40e582d601cc066c0cd02b211f2034c53f0892114c034848f1fc20c3c0db8d5f0fad01a6247806902fe0ef451480e480d304641f7806901c908ae2a1827304e214fa113c24504fd087616385df051907ee7118507066506de3a1806f1b46150c0bf87d682b71124115414980621f5c08c873102a6080c27981a9037a094205fc00901fe04dc03c800b1b9a195c82d8877005e1b7c3da85e9056a108c05f40b383ca042c1e082ef0e5202cc20b4089892a3fa4044411d89861e2416682de82030ebc0c089cf037a008c0ac8c24819b054c03e8cd30459024e3a580f501161d4c02f807880fb06a433886f680d70f743b282270819013608e86d1009a006a02ec16b2271014e5b088851cea14d2026c04d0fb6047436582a0809b01740358be90fae00c40098137014a06dc035811d043a0174026834b046e01bc176826d0d7e15e406681010366056c0fd807d0bbe014a03ec11d00d608dc037805d0696087402682ed036e09b435f810102b6079c031807901ea1d4c2bc810f0b4a01f408980930fbe169c4c184ff116e2d842ed8ebf04cd024e08e823700de01740ad81fb0fb62fa40a481550126085422f802284db0474035823700de0bb43ed81b717d2087402e807d009a03d41a580bb025e14640a4842f0d7e05540808253842a117c11a42158f6219c41168396812708dc037809307c608d43d88ba680d7047435f806a8293025c17b80ff02a239fc680406b8452094c035811d043a017403e834b042a052409742158452094c10e811d00ba0d2c36587ff042a02ec1368cc502a909b628c826d0149085603581498322033420587d68203052410a40cd8af2013471c80cc80fb205403e84ef0202143c5f4423584de43340de823505cd09ae0ec81bc84a7017413c412b85da0ec4137812a843719940e18253037a086c1d88b5c8437070c085821b02d63f8c06e806e8437439c011821b02f5094e0ec824f0515017e4e7866b00be1bdc0ec81a902d606f40118fe3009d05f63ad817c837f27446f9817d0fbd0606335877704f501f640a83770fb20bb403e413f8452331202ec11d043a1b4402e41118212041c028405d802604740db805d0b16044467c82a08223070c135873e80bb04dc07a8097036e018c380811d06960a8402e80ff011636ac0a8813f009a1c0408880a50b0a00c4136853f00de10e417682a51c66094c49486bf04322ebc62480788223041428c851d0a361afc03c80c5022230cc4a18e4b0d060b1c0f68181191904fe17b88d312b6220c52a8951130224a44a387931a022cdc341870d0dc20b1c78680eb83da133202ec11d036e0a841a58b3f00ba03ac052823701d606fc02680dd055a15e4066813f1a46157c12642ad817604bc28c86bf02a90a8e0df823701b90a8635f813a84d720541508743099609aa06ec15307de061406e81a900e5087e76887df043e0842066c57901990a8617682a706ed06de365811c813702ec0db809a853716941464299826a0a2214bc1d902f50a4e037828f82a60932145c10b050b076413fc21702f509f60b5817a827f15e409f8ddd00e6301425f848a84f7076437b426b902a01f432542678a6e10e4009848b1d8a04da12dc1e30651087604b834f010508260f7817a83ef08b412641cb8cda11dc21b410b83ca082403740f18436085c01140098012099c0cc80f08067056410d824c803b0f7415c40098036002413d86b100c5002613d80630d9600cc108811701fe01e432b800b0012029400e8113044607841e883df07ba2fd46bc8cd50a3a146c28c85e7126e24fc16282c100a230dc4a18d9511ce21a4258825503960b7c04b811d19c6101c08541e1822e01e483580fe8067045c07f80790016445a004c27b00c603fc00482110d62002c03c86cb006500de0018f9c8067445c08b400984f6018c35880370186098413d8063003a044c07f80790016) (q (ReplayFast.packedGroup 6 0xaa4148889b00fe177c2f385e902f60b142468475172e0aec668894480ff37346bc89811966374a03ec1370226149436b802f008702bc00b81bd03aa01f2017c00d0c9e025c061810504220be400183a1126e26040178cbb1be20b0404082c510c6226c02180b90f8601fc155897512de026444288c11a12058c71540b987420be438f80bf1bf216bc4b78189106a23040b1879e80870034061809704220e8408280b9017e1f0c03f82ab12ea03240fa88b7008502fe38f81b081730e8417c85af01a2062205bc017015e09ac0394071903a01c205ac7e307a202be04a80171fc60b9c1c9826f061e01bc0d4815f00e500d60f68034812b090439380e48127005c1c98389037a05e403ec1d902e901c60f182131ee500ae40e81e300663dcc01582170c76008a034c5df1ee5019e28f852103c60bac7b9833117f9017e5e480b904a1012e0f98b8c802b0f5c5248c29034e005201ac317088a234a018cb370dc20a1c1d5401b8e0200d42eb4019809a004c03180a5003603d400c88b512a22604006813701861c4c04b810505ee15244e880750062012c4ba88b716c2016414880430a3a01c202cc3a703ea2e82025c8d701520a42018c2c502fa13744634019801a018c061801b01ea029404b8105180602a438987c1143a30cc2938c3717b6006412c8218804f05f43c9401b809a006c0528013001a1adc03c80c30226025c03181050f1a04dc013802d8da2045a013c64f0b5210b40f98e19005a01d465c829f0522223448f89371302210c45088f3023e0a0c1248067058a06d4013402d8f5a0bec17e8031005a21ba01ac76700bd006e009804d0d6e006c052403185f61eb402c8a1d0b66035c0188034803704dc03c809700c6006c0ca800d012e030c034800d0186025c03a804a80ef16c41074075875216cc06b81888097003440e85710a96145432780c3020a01d428e851b04262f1c5f786490b4a020c0d9820f01aa0a4414f884111be0ba41f9886d126e049405a804a80eb003432780c3020a234c4ad88b5126e2604494802f1976306c1488549058900c61d485b3006214c2034c71f00af0e9c0fa82aa806b314420a403192122d844588975064619fc3e3401b801a02ec28c813700f2193c06181050c72006448689371302173c65d82b905ee04f44ad89751252235c50e8c1b051100666198bdb18060fcc46988d7143a0bf401686850a65005e0a98dff019900462b88515178e192c31d85ee801b00340cc800d02660034008873701f500460088cf90019004603a8063014a025c0a8801b01ea063c08b80ff1ad224a44a08009001a0b1c24680110a32082405d4011831e158c08b400d8032004400680350106005c09781190062036a01ac3c50195005e00c80110026003439b8137006a08447188983101a06e40c7807707ae045c0b7835116e23bfc43580ba801b006400881b90032004400983c5031e01d401880f511221f5c00480ff00c6054409b80e10106003407f818f022e00c4108822b052a15ac05d400d8e9e0c24020819d03ce2604631894307fa0034370401180320f1400880c10022004c09b818f022e03fc00b821100ea03d402b8ed0802f004400c813f015d0046052818f022e0064031806900ea03d40098137012605bc108807d012a01e4008812f002d02563a9864f17e9005e00c80a500d201d40098093042204140c7811301ea04dc03e80771c62260c4c38b6118de248c00b811b02c2169405b85310c4e0a040b3809f002202ea00bc1170106005c25480ba80fb01d40098137031e03d408b87a90a3202ec00880790ea635fc76340118022063c335801702c20d643d987cb092a066c03e8483090a043c1b0409380d200640c783090022080c13487cb016e0d644bd820101be31fa034c01302a203fc0048063014a044c0c78117020a006409b807501ea01a40b7821107ae131c76884ab0a02140c4c1898119de38bc11d81eb03b901a61e283090082079c4bd832d066603cc60c83fd0842076c133404199de1a0c67482708033004c00c804101a6010409b8019031e045c07f873701ea022c02b8031043d015e4c185db213a038a020c019031e010403a81490245010604b818f022e018c0f981370032044c00480ff02a21cdc07a8d6919de24a46738d01175e250405d85df166a02fa00cc0130032010403a80568083063c1368097003204dc07f804101ea0bdc0c78117009a024c03c80691e8d024e358801880d3029428d851d05ee063c08b80ff008203d409c800900f2082c0f08223018a24dc49f83df00a20b0461b883b03d2210c20381d28083204c39a8de08033004c03180a5012e044c0c78117020a04dc0348075008203d405d812f0246146404a808303962cfc0c0809300f2088c5dd8c4900320f741ef893708c2111c1624069814a025c0c7804d00ea04dc07f81510012045c03181f305ee044c08280f5011604e45e78d6919de32e46f987df0a3a146c49989510bce0144458815d18a6035c19b4057831e015a020c04100d2015e0c181228083025c034811700c607cc09b80f5009a048c17b8041014a015c03c82230c9e3834624405780d208dc091404180c6045c04b80f5008215ac0ab80790ea6015a034c069014a025c02686bf0d9603d409b80790ea60bdc089810500c6193c129821107ae3b1c6618983130a) (ReplayFast.packedGroup 6 0xf6423c81ab12ea22ac09e831d0cb2196c0678050803304dc0038079018200040148019022e001c07a87530172084c01a8261003a03fa01ac2130cca011c036824f0e5e06a40ec81bd00690066014854b026e001c07a80790ea60304000861d0172012c13080ff0cae0314109801913021f7c3f089d107be10d2025c037008f084c085827d052500fe00380c104b6000201bc72f025500a6003813701ea01e43a98097006e02e2000c0290d620002014c113000e04dc07a8097020a02e403c87530096045c01480bb19ba260c4c08985101a176c60189551b0a22ec6fc8135035e0a2414f8445036e0c444424029800e012c0918117026e03d403c8753017e044c04b80b90052020c01f80a50b52035417b822301fa0624661839b07a210442078db9033d00fe01480070096048c08b813701ea01e43a980bf0002025c07e82f70446330c1e880970172001c0e88457018e123c41385a503120e6c1ca81f9081d00a62a580070096048c07a8079022e04dc3a980010cee02fc0898097020a02e417b82230272330c1e883df007e029403a82230ea6011c4c189810bb6300c6c28cdf026a02a432c802900b1011e3a988b300ae0b0401788e112ea176c0e3403f8ade025c17b800701ea041405c81d108ae26cc063816d0b4a06241cd83a9074e011c19081f910660e543808261007e1a5414e8f4480b316a43a980530e32140c41940538ea60a24148829f00ae23644c185db0392014a02bcdf313a222cc162404b8d96000201bc0370421010e16282d9024d00d61d882351b9607da017c13501522874148402b80660a14011402586c6070c10d872f1d6a042c1d980dc804317b41ed87e2800f0134003401d8cae006e1d680199806250c3e0829b0dbd001e3618013000b04dc003861d012e018c05c81050032149400d80bb000a002407f805701ee25444c0801d01ea022c68084790f26078c2f68f0d0572227c0a38d69125225040f7401d800e20743c680190a4a025c082861d00c602e407f80f713022234004805702a2078c00e86b9022e07cc59282ab12522dcc4a089771afa008425786df0dc61d843af85631a96147c290809d1642014200ec0ff00f201a46e64005803604dc0038019003a030400280158cd6078c0198285014e008a002c0b900c6025c09b801b003a03d4389833b04220be48888003000a25d445a8981116e0f642a48014803b1adc003881d0176025c031801900f20074012802b0421009605c864f020a0be400183a10dea24dc4c082ab12ea30840f680671109007603c80bb0172018c38e871f0c9e001c30e8097003214940f180b704220be400189371302308465d86d1022e07cc4ee83d713ea229c3f1801d12b6153434f401d8172025c10883a105f20414195802502ca229c460895b1a1204c428f8521039e0f6c028401b800e006c12e80c080370064038800780260006003809700c6006400d80b901ea1c4c05d812f026e044c0828525003a25d44bb896f12f222dc455880d18de01644aa8bd512460afc23c82f7037e352c00081f304621a0c18f83a90f520dd419080c90135000623c8d4b0582222c15c889f05ee0cec389814703421e5c1a285030642040c08385af00020dd4174851f1da5007605c80f506761c4c082852511ae20846fc82890522016c44488db003a260c4c288b7101a255417b804b114200bc3c98de305b900be3ad817d03420f7c1a0401d817203d446b8105104237e414881be8037001c05d812f026e044c04b80630172041400c802f0086084400d808701fe054400e897512de22dc5ea8837057e1f7c0f6875f05ee352c4ad82c50a3e087200ec063012e02e400c80bb0036021c07f879902a2041406688211bf20a2400e8983130222dc01a8836803b02e40318821012e006400d808701fe1e640828df9003a0a2200dc01b0171010e09b8043012d00be04b80b9020a149403c802f06d6017c04380ff00162cb44c08c030101021e04387c10b4a02da02fc00900be021e4b78bd50169017e05c871d0e3e1c241b5864f020a37e4144889305ee01ac132805f13062604442844503da021a02fc8b31a960ae2017c09701720844017875d006d001e05c8063000e03d438980c1026e044c04b81050032035c08b81f305560e9c1d4805f01fe05440458d6919de30cc4a88df3066d017e05c813701ea1c4c08b81f305560ea41d3811301a2084408280d312ea25dc4b7880d12aa2f546f983370e96017a069c66b01a6029e13a81930352029a06bc6bf0181034e3e085a502b1034605c80f52222000c4fc8975116a260445b813701720cec3898df107b2005203ec3ff1c060ae200ecdf3048e1f7c3f085e70039010e0e680b8800f04dc0898063003201f403c804301fe054404b80630172001c4ba88b7164a0342003c063012e02e43cc8105104237e402d88ef01a620dc49488b717aa250417b800712b61f7c5cb85e708521242069c1f301a31ae408b40438032010c00c806300fa01e410886b91a71003600681de819b00340b940cb801a0f52061c00d16950306006813a817f003407340b9801a030a057c00d0bb90266006873e80fb003409b8113012e030c08286970c9e01f400480ff00161e6401b808112ea25dc4b788b70bb6251c5ea8cf50d062e5c3da8cbb01d61f7a040c7990c9e20846be8df90b4a))) (q (ReplayFast.packedGroup 6 0x4601680b90006044c00280a50b5201e409b87530182004469f822f0bbe0f441eb821100ba0182008c0b9005a000c0608005014a044c03c81370ea61c6c38c86cb022e088c014808306a200c4068817902b201740128177002209ac0ba4031842205bc87940298006030409b80790236011401480d101ae05e402e4029817200b408285a90ea60cec108816f1d8e32641d2805313060a7c40688631f2e02ac02f4005805a000c0898079026e1d4c06080290106001405d812f19ba040c4c1880d18de155c3d681710d96045a002c0030172030422b80790d9600142b5882703a2045c0778a110b4a088c3808eb51aa6053a016c00301e9006605c85190b5208440b7814b18e9005e05c88b7107a20dc09081e70161000606f80cf01b62f24336800080071adc009800280233f8c04d815301e602dc037400f8172019c05285a9199a08bc4bb83d1128e3fda005c1050172195c05285a9199a08bc4bb896f128e2f5437088b304be0dc419883c31da5000e3618002800f02e408285b300160aa444d800700fd002e05c81050b6216cc14840078bda17ac16240038172041403c80630c9e04dc0018007014a004401e80ff0012002c36881171b3224dc5bf8c33128608ec4c2883719ea1b7c37081eb087e095400780d911de0f4425687e68023001c0528003103a01e4031864f026e08440b783d70da2045c1118011017614645fa846500160d2c1a880b30072020a008c07904460f5c00880ff00162e0c1a583510076020a008c06307ae193c00c8083055e22e45bf8cdf0e96207428a801100ca042a003c003103a04dc03c805500e2020c05d8007007a028c07f80090016045c1118d99126e24fc4a18d950f6a0d1c12a83d101b1001e00180710176015404181e3103a04dc03c821102de001c07f806909ca260c40681710059001e00181e3014e007a001c1050172018c09b80790226001c00180a50b52005c4c083bf180602ec01b818a802f015c0188017006e021c08680ba806302e4033807901fe0024005818b137225dc1e88947072209543da4003800e044c09b8079008e045c01880ff1b32176c4c181050172018c4ba8821128a01e432780ff0012002c0c580cd0b5e000a023c0070a4a015c033807900c6193c09b8047012202b4046806d03ce090404a80e7011203fc004800b011e03a402c80970bbe0f440de87e308ea13544c188b70441001e05c8105022601e4031864f026e08440b78007014a063c08b822300d6260c4c083bf0bb622146018cdf0d3e146c06287630109031605c8063104201f2035c0b9020a018c327807700d60f5c6f888b30fc60ae415888e300fa25d42ed888507f21094625407d817204140318d250a820a22003c16f0422044c031813700f2001c08b822300fa020c06280bb025e31d40aa8983101a176c7cb8551189501f605c810500c601ac11183d706a20abc66188b5101a1d8c6198c0313063c6c4108ea91be211fa003c0b9020a05bc108811300c604dc03c8239000e02ec0978c75121605544c189810a42203460188210a823aa414482a905a222fc1128a491f2e040c03e40b1818e01d202ec66502d61cb402e8ce502ea124c11640619fc6019c0304059848208cc0bd403d807a0164058402b8cd6034403380f700560b0c085802f037902c60338017016200f2051c05703c6028c04880e5045a089c0de40a380ce0e24078824c8143019c02b80470122023405180890466056a018c06700ae033c07580a10061013e02b80d507ca013a068c3e304ea0362051c0d101c500c633982148003028c0004003800600c2020c041000103f6138800081f7047400040f9822a000207bc101000102ce059800081df04a400040eb83f60002044c089000103a607c800081cf06b400040e583760002071c1a300010386001816881bf3194000405580aa0002048c091000103761fa800081b7428400040d985be000206bc0e9000102b6056800081ab065c00040d3892a0002046c08d0001034615e8000819f379c00040c99b7a0002062ce27000102f600183aa816f130400040b587820002057c45b0001029e7148000813b3714000409b984a000204bcc5d0001024e0778000810f2ce40004081865a000203ec00306a901d6199800080db0cbc00040678612000202fc00301b101661db800080af0ebc0004051841a0002026c2070001012e0fe8000808f0d5c000404586b20002021cd73000100f608580010612005c01e403fa1ae000201ec073005605ac022403780020ebc1848092804300840d5402f8eee07644c74007800e0002014cc7d00010096000806f015e2464126847b090643d200fc0010afa050a00cc001042620740e183590aea02cc3224007807a0016120839c80070c54000c04d0026000435880048003025c00380f5026e00fc05280190172000413080ff00f2195c05d8519020a02e417b80750c2204f47698ea7130225d42d885ed0bd601f414c4001812e001c07a8137007e029400c8003042202ec28c80790ea60304000861d020a02e400f811705ee088c09c807517ea330c32d83df004a254c4ba8983196e00bc23c8042804b20342ed8ce3034a1a8200ec1e50039007e0128037021600747f1806f0382054c0c283ef003e02f41c4802a803b1cb41224003817601e408280b905f2000c1d089810042) (q (ReplayFast.packedGroup 5 0xc05c810500c635f484085b30179003e00380090006002c006821100ae04dc04581510002003c08980050006001c02b8067015a013402580f9021608b4336822708d603ec1254001800a000c0168009000e002c006821100ae019c0a8809900c604dc01f8083000202ec0508103022e0d4402081e7002200140f1803300ce015c03a809301ba02042be807b003e04b48a184fd01e214241fd40118006001c0168009001602ec041808b0226339c6eb89830486005a006c00701720414004802d0016000c0a88063026e022c76883d713020dbc11784ab180610a425790810a820e9402d88ef0922135c5df400b800e03fa004c009000f0014358801300160014001802d01720294003813700c61c4c01580d101ee044c06585a9199a05644ba896f12f202ec0978b6118de2f5449185190b9e0afc3ef85310506189c15c83ed02ce21f40c6400b800a001c0bf803f000a000c003818f0cd6005402b80d101ee013c05f800d06c2008c0e28a09005e076420980c30dfe0e34039400781720414016800b014a084409b80630e26063c08b86d7002202ec28c80ed02de0f5c00c861d000e260c4c08985101a221460188c312aa194c32a80a900fa34942a0889305a20a44131810706f63e5c1a18145047e009a003c0b9020a00b41eb818f00c61c4c08b80ed0a32352c23c82b90356001c478897712de22dc406888512aa053432981111f2e0d0c11f823d0f2e1a242208048803302ec05280190225004601680b9000a02940318713031e045c335825d08e2044c666897512de20345ea8e3118ee36fc1a885790105002e002817f01a62d9a003c02d017204144ba8983004100160098003005a02e40028079026e1d4c060825b014a002c05d85190036004407f8657003a084404e81171b3224dc5bf85db180626144a980a90f82274465b8006803b02e401686570ea60dbc7634011800601e40608005001602ec12d80a5002204da00dc003017201e40608005001602ec12d80a5026e0984008c6cb022e088c021802d017204143a9821102de3b1c1eb89831302203463785db18060d240c381090281002e109800b002203fc365802d0172195c09b87530036045a008c0b9005a002c10981370ea600d4108816f1d8e0f5c3658983130a08bc08b880d12aa16943c882af09fe0b6c041400b805a000c05c82130ae2032409b875304c200d400e86cb016a045c111803106960d44040808300a202ba002c0b9020a00b40898079026e1d4c00280a50b52002c00880bb025e3374070855d1a7e261c5b08c6f1e821c6c4918f31013d002e016800301721d4c13080ff0cae002c1088057001d) (ReplayFast.packedGroup 1 0x260014358800701720024005802d001a08440a88063026e0004052800f022e01dc02081f1000625dc4b7894717aa03f2001c00b000e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h96 h100 h105 h116 h122 h123 h125 h188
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3295,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z3970,Z876,Z876⟩,(R u96 Z1622 96),Z2418⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3472,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,(R u116 (R u100 Z1837 100) 116),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u27 Z480 27),Z3708,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4152,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z2019,Z2753⟩,⟨⟨(R u70 Z677 70),Z3882,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2262,Z2850⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3988,Z905,Z905⟩,(R u1 Z1650 1),Z2439⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3546,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),(R Z4081 u45 45),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1890,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z551 u44 44),Z3760,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1294 u58 58),(R u57 Z2080 57),Z2776⟩,⟨⟨(R u71 Z720 71),Z3908,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,(R (R Z2327 u105 105) u125 125),(R u116 Z2898 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3352,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z962,Z4008,Z962,Z962⟩,Z1710,Z2482⟩,⟨⟨(R u65 Z408 65),Z3589,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),(R Z4120 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1938 70),(R u116 Z2684 116)⟩,⟨⟨Z580,Z3801,Z580,Z580⟩,(R (R u27 Z1344 27) u59 59),(R Z2165 u105 105),Z2801⟩,⟨⟨(R u96 Z781 96),Z3931,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1518 96),Z2361,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3412,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z4027,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1763,Z2511⟩,⟨⟨Z451,Z3645,Z451,Z451⟩,⟨(R Z1189 u32 32),(R Z4136 u45 45),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u7 Z1973 7),(R Z2722 u61 61)⟩,⟨⟨Z633,Z3839,Z633,Z633⟩,Z1417,(R (R Z2217 u105 105) u123 123),Z2821⟩,⟨⟨(R u65 Z835 65),Z3948,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1558 u32 32),Z2387,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z3299 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R Z3974 u60 60),Z884,Z884⟩,(R u96 Z1628 96),Z2422⟩,⟨⟨(R u71 Z308 71),Z3498,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),Z4053,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u116 (R u100 Z1845 100) 116),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u27 Z493 27),Z3715,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u121 Z1249 121),Z4156,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z2042 100),Z2758⟩,⟨⟨(R u7 Z688 7),Z3886,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1465,(R u100 Z2266 100),Z2856⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3321,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z3996,Z921,Z921⟩,(R u1 Z1658 1),(R Z2459 u64 64)⟩,⟨⟨Z368,Z3564,Z368,Z368⟩,⟨Z1105,Z4085,Z1105,Z1105⟩,(R Z1901 u69 69),(R u116 Z2626 116)⟩,⟨⟨Z556,Z3775,Z556,Z556⟩,Z1301,Z2124,Z2783⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2341,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3375,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z977 u52 52),Z4012,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u100 Z1721 100),Z2486⟩,⟨⟨Z424,Z3598,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4124,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1946 70),(R u116 Z2688 116)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3816,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R u27 Z1348 27) u59 59),(R Z2169 u122 122),Z2805⟩,⟨⟨(R u1 Z795 1),Z3935,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1523 96),Z2366,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3425,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4031,Z1034,Z1034⟩,(R u100 Z1774 100),(R u121 Z2523 121)⟩,⟨⟨Z459,Z3665,Z459,Z459⟩,⟨(R u96 Z1194 96),Z4140,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u7 Z1978 7),Z2729⟩,⟨⟨(R u6 Z647 6),Z3861,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1425 u91 91),(R (R Z2222 u105 105) u123 123),Z2834⟩,⟨⟨Z847,Z3958,Z847,Z847⟩,(R u96 Z1569 96),Z2392,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3303 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3978,Z894,Z894⟩,(R u96 Z1636 96),Z2429⟩,⟨⟨(R u71 Z312 71),Z3515,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4057,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1874 u5 5) u45 45),(R u116 Z2583 116)⟩,⟨⟨Z513,Z3721,Z513,Z513⟩,⟨(R u121 Z1261 121),Z4160,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z2049 100),Z2762⟩,⟨⟨(R u7 Z697 7),Z3900,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),Z2272,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z945 u91 91),Z4000,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1679 65),Z2463⟩,⟨⟨(R u1 Z377 1),Z3570,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1915 6),(R u116 (R u100 Z2676 100) 116)⟩,⟨⟨Z566,Z3782,Z566,Z566⟩,(R Z1319 u122 122),(R (R Z2140 u44 44) u58 58),Z2787⟩,⟨⟨Z735,(R Z3922 u45 45),Z735,Z735⟩,(R u96 Z1509 96),Z2346,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3382,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u116 Z992 116),Z4016,(R u116 Z992 116),(R u116 Z992 116)⟩,Z1727,(R u57 Z2493 57)⟩,⟨⟨Z433,Z3613,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4128,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1951 70),(R u116 (R u100 Z2692 100) 116)⟩,⟨⟨Z613,Z3827,Z613,Z613⟩,(R u27 Z1383 27),Z2185,Z2810⟩,⟨⟨(R u1 Z811 1),Z3940,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,Z2371,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3437,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z4038,Z1041,Z1041⟩,(R u100 Z1780 100),(R u121 Z2531 121)⟩,⟨⟨Z468,Z3689,Z468,Z468⟩,⟨(R u96 Z1207 96),(R Z4144 u60 60),(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u71 Z1997 71),Z2739⟩,⟨⟨(R u70 Z661 70),Z3874,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1439,(R u100 Z2254 100),Z2840⟩,⟨⟨Z858,(R Z3962 u45 45),Z858,Z858⟩,(R Z1586 u91 91),Z2409,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3308 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3982,Z898,Z898⟩,Z1640,Z2433⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3522,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4061,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1883,Z2606⟩,⟨⟨(R Z526 u91 91),Z3754,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1277,Z4164,Z1277,Z1277⟩,(R u57 Z2067 57),Z2767⟩,⟨⟨(R u7 Z704 7),Z3904,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),Z2317,(R u116 Z2886 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z4004,Z951,Z951⟩,Z1693,Z2470⟩,⟨⟨(R u65 Z396 65),Z3577,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),Z4116,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1923 6),(R u116 Z2680 116)⟩,⟨⟨Z576,Z3787,Z576,Z576⟩,(R u27 Z1328 27),Z2154,Z2794⟩,⟨⟨(R Z760 u32 32),Z3926,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1513,Z2357,(R u116 Z3098 116)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3388,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1013,(R Z4023 u45 45),Z1013,Z1013⟩,Z1736,(R u57 Z2502 57)⟩,⟨⟨Z442,Z3635,Z442,Z442⟩,⟨Z1170,(R Z4132 u45 45),Z1170,Z1170⟩,(R u7 Z1965 7),Z2704⟩,⟨⟨Z622,Z3831,Z622,Z622⟩,(R u96 Z1413 96),(R (R Z2194 u44 44) u59 59),Z2814⟩,⟨⟨(R u65 Z828 65),Z3944,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1549,Z2379,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3445,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1051 u69 69),Z4042,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1798,Z2547⟩,⟨⟨Z473,Z3701,Z473,Z473⟩,⟨(R u57 Z1223 57),Z4148,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z2003 71),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3878,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1453 u61 61),(R u100 Z2258 100),Z2845⟩,⟨⟨Z868,Z3966,Z868,Z868⟩,(R u96 Z1618 96),Z2413,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3296,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z878,Z3971,Z878,Z878⟩,(R u96 Z1623 96),Z2419⟩,⟨⟨(R u71 Z301 71),Z3479,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4047,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u116 (R u100 Z1839 100) 116),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u27 Z484 27),Z3710,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4153,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z2025,Z2754⟩,⟨⟨(R u70 Z679 70),Z3883,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,(R u100 Z2263 100),Z2853⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z907 27),Z3993,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1653 1),Z2444⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3547,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4082,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1892,(R Z2620 u59 59)⟩,⟨⟨(R Z552 u44 44),Z3762,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1295 u58 58),(R Z2086 u45 45),Z2780⟩,⟨⟨(R u71 Z721 71),Z3911,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R (R Z2328 u105 105) u125 125),(R u116 Z2902 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3353,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,(R Z4009 u60 60),Z963,Z963⟩,(R Z1715 u36 36),Z2483⟩,⟨⟨(R u65 Z411 65),Z3591,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z4121,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1940 70),(R u116 (R u100 Z2685 100) 116)⟩,⟨⟨Z586,Z3803,Z586,Z586⟩,(R (R u27 Z1345 27) u59 59),(R (R Z2166 u105 105) u122 122),Z2802⟩,⟨⟨(R u96 Z784 96),Z3932,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1519 96),Z2362,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3415,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1027 u5 5),Z4028,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1768 u36 36),(R u121 Z2516 121)⟩,⟨⟨Z453,Z3651,Z453,Z453⟩,⟨Z1190,(R (R Z4137 u45 45) u60 60),Z1190,Z1190⟩,(R u7 Z1974 7),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3840,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1418 96),(R Z2218 u105 105),Z2823⟩,⟨⟨(R u65 Z837 65),Z3951,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1562 96),Z2388,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u96 Z3300 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z3975,Z886,Z886⟩,(R u96 Z1629 96),Z2424⟩,⟨⟨(R u71 Z309 71),Z3501,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),(R Z4054 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1847 100),(R u116 Z2568 116)⟩,⟨⟨Z496,Z3716,Z496,Z496⟩,⟨(R u121 Z1251 121),Z4157,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z2043 100),Z2759⟩,⟨⟨(R u7 Z691 7),Z3896,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,(R u100 Z2267 100),Z2857⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3323,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,(R Z3997 u45 45),Z925,Z925⟩,(R u65 Z1670 65),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3566,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4086,Z1110,Z1110⟩,(R u6 Z1909 6),(R Z2646 u123 123)⟩,⟨⟨Z561,Z3776,Z561,Z561⟩,Z1312,Z2126,Z2784⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1502 u32 32),Z2342,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3376,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u116 Z981 116),Z4013,(R u116 Z981 116),(R u116 Z981 116)⟩,(R u100 Z1722 100),Z2487⟩,⟨⟨Z425,Z3602,Z425,Z425⟩,⟨(R u71 Z1150 71),Z4125,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1947 70),(R u116 (R u100 Z2689 100) 116)⟩,⟨⟨Z609,Z3817,Z609,Z609⟩,Z1375,Z2170,Z2806⟩,⟨⟨(R u1 Z798 1),Z3936,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,Z2367,Z3198⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3427,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4032,Z1035,Z1035⟩,(R u100 Z1775 100),(R u121 Z2525 121)⟩,⟨⟨Z460,Z3666,Z460,Z460⟩,⟨(R u96 Z1198 96),Z4141,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u71 Z1988 71),Z2730⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,(R u100 Z2251 100),Z2835⟩,⟨⟨Z849,Z3959,Z849,Z849⟩,(R u96 Z1570 96),Z2399,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z3305 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z3979,Z895,Z895⟩,(R u96 Z1637 96),Z2430⟩,⟨⟨(R u71 Z313 71),Z3517,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4058,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1879,Z2586⟩,⟨⟨(R Z521 u91 91),Z3722,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1263 u91 91),Z4161,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z2051,Z2764⟩,⟨⟨(R u7 Z700 7),Z3901,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1477 u125 125),Z2304,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3331,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z948 u91 91),Z4001,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u65 Z1682 65),Z2464⟩,⟨⟨(R u1 Z379 1),Z3572,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4113,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1918 6),(R u116 Z2677 116)⟩,⟨⟨Z569,Z3783,Z569,Z569⟩,(R Z1320 u122 122),(R (R Z2141 u44 44) u58 58),Z2788⟩,⟨⟨Z739,Z3923,Z739,Z739⟩,(R u96 Z1510 96),Z2348,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3384,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4018,Z998,Z998⟩,(R u100 Z1730 100),(R u57 Z2496 57)⟩,⟨⟨Z434,Z3620,Z434,Z434⟩,⟨(R u71 Z1156 71),(R Z4129 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1952,(R u116 (R u100 Z2693 100) 116)⟩,⟨⟨Z616,Z3828,Z616,Z616⟩,Z1389,(R (R Z2191 u44 44) u59 59),Z2811⟩,⟨⟨Z814,Z3941,Z814,Z814⟩,(R u27 Z1545 27),Z2372,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3439,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1043,(R Z4039 u45 45),Z1043,Z1043⟩,Z1783,(R u121 Z2532 121)⟩,⟨⟨Z469,Z3690,Z469,Z469⟩,⟨Z1212,Z4145,Z1212,Z1212⟩,(R u71 Z1999 71),Z2742⟩,⟨⟨(R u70 Z664 70),Z3875,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u61 61),Z2255,Z2841⟩,⟨⟨Z860,Z3963,Z860,Z860⟩,(R u96 Z1614 96),Z2410,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u96 Z3309 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z900 27),Z3983,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1644 1),Z2434⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3524,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4062,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1884,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z527,Z3756,Z527,Z527⟩,⟨(R Z1291 u58 58),(R Z4165 u60 60),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u57 Z2072 57),Z2768⟩,⟨⟨(R u7 Z706 7),Z3905,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R (R Z2323 u105 105) u125 125),(R u116 Z2890 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z4005,Z952,Z952⟩,Z1698,Z2471⟩,⟨⟨(R u65 Z399 65),Z3578,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z4117,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1924 6),(R u116 (R u100 Z2681 100) 116)⟩,⟨⟨Z577,Z3789,Z577,Z577⟩,(R u27 Z1333 27),Z2156,Z2796⟩,⟨⟨(R u96 Z771 96),Z3927,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1514,Z2358,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3390,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1017,Z4024,Z1017,Z1017⟩,Z1744,(R u57 Z2503 57)⟩,⟨⟨Z443,Z3641,Z443,Z443⟩,⟨Z1176,(R Z4133 u45 45),Z1176,Z1176⟩,(R u7 Z1967 7),Z2707⟩,⟨⟨Z625,Z3833,Z625,Z625⟩,(R u96 Z1414 96),(R (R Z2195 u44 44) u59 59),Z2815⟩,⟨⟨(R u65 Z830 65),Z3945,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2380,Z3211⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3446,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z4043,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u116 (R u100 Z1828 100) 116),Z2548⟩,⟨⟨Z474,Z3703,Z474,Z474⟩,⟨(R u57 Z1225 57),Z4149,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z2004 71),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3879,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1454 u61 61),Z2259,Z2846⟩,⟨⟨Z872,Z3967,Z872,Z872⟩,(R u96 Z1619 96),Z2414,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u96 Z3297 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z880,Z3972,Z880,Z880⟩,(R u96 Z1625 96),Z2420⟩,⟨⟨(R u71 Z302 71),Z3483,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4049,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u116 (R u100 Z1841 100) 116),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z487,Z3712,Z487,Z487⟩,⟨(R u57 Z1234 57),Z4154,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z2033 u36 36),Z2755⟩,⟨⟨Z682,Z3884,Z682,Z682⟩,Z1460,(R u100 Z2264 100),Z2854⟩⟩,⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨(R u27 Z913 27),Z3994,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1655 1),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4083,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1895,(R u116 Z2621 116)⟩,⟨⟨(R Z553 u44 44),Z3763,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1296,Z2117,Z2781⟩,⟨⟨(R u71 Z723 71),Z3912,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,Z2329,(R u116 Z2903 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z973 u52 52),(R Z4010 u60 60),(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1716 u36 36),Z2484⟩,⟨⟨(R Z417 u105 105),Z3593,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1144 71),Z4122,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1941 70),(R u116 Z2686 116)⟩,⟨⟨Z592,Z3805,Z592,Z592⟩,(R (R u27 Z1346 27) u59 59),(R (R Z2167 u105 105) u122 122),Z2803⟩,⟨⟨Z787,(R Z3933 u60 60),Z787,Z787⟩,(R u96 Z1520 96),Z2363,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3417,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1028 u5 5),(R Z4029 u60 60),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1769 u36 36),(R u121 Z2519 121)⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,⟨(R u96 Z1191 96),(R Z4138 u45 45),(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u7 Z1976 7),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3841,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1419 96),(R (R Z2219 u105 105) u123 123),Z2824⟩,⟨⟨Z840,Z3952,Z840,Z840⟩,(R u96 Z1563 96),Z2389,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3301,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z3976,Z889,Z889⟩,(R u96 Z1634 96),Z2425⟩,⟨⟨(R u71 Z310 71),Z3509,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4055,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,(R u116 Z2570 116)⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,⟨(R u121 Z1252 121),Z4158,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2045,Z2760⟩,⟨⟨(R u7 Z694 7),Z3897,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,Z2268,Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3324,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,(R Z3998 u45 45),Z931,Z931⟩,(R u65 Z1673 65),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3568,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),(R Z4087 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1912 6),(R u116 Z2674 116)⟩,⟨⟨Z563,Z3778,Z563,Z563⟩,(R Z1317 u122 122),Z2135,Z2785⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u32 32),Z2343,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3378,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u116 Z986 116),Z4014,(R u116 Z986 116),(R u116 Z986 116)⟩,Z1724,Z2488⟩,⟨⟨Z428,Z3603,Z428,Z428⟩,⟨(R u71 Z1152 71),Z4126,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1949 70),(R u116 (R u100 Z2690 100) 116)⟩,⟨⟨Z610,Z3823,Z610,Z610⟩,(R u27 Z1377 27),Z2181,Z2807⟩,⟨⟨(R u1 Z802 1),Z3937,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1526,Z2368,Z3204⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4034,Z1037,Z1037⟩,(R u100 Z1777 100),(R u121 Z2528 121)⟩,⟨⟨Z463,Z3668,Z463,Z463⟩,⟨(R u96 Z1200 96),Z4142,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u71 Z1993 71),Z2736⟩,⟨⟨(R u6 Z651 6),Z3868,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1430,Z2252,Z2836⟩,⟨⟨Z854,Z3960,Z854,Z854⟩,Z1575,Z2401,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z3306 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3980,Z896,Z896⟩,(R u96 Z1638 96),Z2431⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3519,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4059,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1880,(R Z2592 u122 122)⟩,⟨⟨(R Z524 u91 91),Z3724,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1269,(R Z4162 u60 60),Z1269,Z1269⟩,(R u100 Z2054 100),Z2765⟩,⟨⟨(R u7 Z701 7),Z3902,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2306,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3333,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z949 u91 91),Z4002,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u65 Z1685 65),Z2465⟩,⟨⟨(R u1 Z386 1),Z3574,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),(R Z4114 u45 45),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1920 6),(R u116 Z2678 116)⟩,⟨⟨Z574,Z3784,Z574,Z574⟩,(R Z1321 u122 122),(R Z2142 u58 58),Z2790⟩,⟨⟨Z746,Z3924,Z746,Z746⟩,(R u96 Z1511 96),(R Z2351 u45 45),(R u116 Z3095 116)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3385,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4021,Z1004,Z1004⟩,(R u100 Z1731 100),(R u57 Z2497 57)⟩,⟨⟨Z437,Z3632,Z437,Z437⟩,⟨Z1158,Z4130,Z1158,Z1158⟩,Z1958,(R u116 Z2695 116)⟩,⟨⟨Z618,Z3829,Z618,Z618⟩,(R (R Z1401 u32 32) u60 60),(R Z2192 u44 44),Z2812⟩,⟨⟨(R u65 Z824 65),Z3942,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1546 27),Z2374,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1045,Z4040,Z1045,Z1045⟩,Z1784,Z2537⟩,⟨⟨Z471,Z3696,Z471,Z471⟩,⟨Z1216,Z4146,Z1216,Z1216⟩,(R u71 Z2000 71),Z2745⟩,⟨⟨(R u70 Z667 70),Z3876,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u61 61),Z2256,Z2843⟩,⟨⟨Z863,Z3964,Z863,Z863⟩,(R u96 Z1616 96),Z2411,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z3310 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3984,Z902,Z902⟩,(R u1 Z1647 1),Z2435⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3525,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4079,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1886,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z528,Z3758,Z528,Z528⟩,⟨(R Z1292 u58 58),(R Z4166 u60 60),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u57 Z2074 57),Z2770⟩,⟨⟨(R u71 Z714 71),Z3906,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,(R (R Z2325 u105 105) u125 125),(R u116 Z2892 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,Z4006,Z953,Z953⟩,Z1699,Z2473⟩,⟨⟨(R u65 Z402 65),Z3579,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1129 7),Z4118,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1925 6),(R u116 Z2682 116)⟩,⟨⟨Z578,Z3791,Z578,Z578⟩,(R u27 Z1334 27),Z2161,Z2797⟩,⟨⟨(R u96 Z775 96),Z3928,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1516,Z2359,Z3158⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3403,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,Z4025,Z1019,Z1019⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨Z448,Z3642,Z448,Z448⟩,⟨(R Z1184 u32 32),(R Z4134 u45 45),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u7 Z1968 7),Z2713⟩,⟨⟨(R Z627 u69 69),Z3835,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,(R Z2196 u59 59),Z2817⟩,⟨⟨(R u65 Z832 65),Z3946,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1552 27),Z2381,Z3231⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3469,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),Z4044,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u116 (R u100 Z1831 100) 116),Z2551⟩,⟨⟨(R u27 Z477 27),Z3706,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u57 Z1226 57),(R Z4150 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2005,(R Z2751 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3880,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1455,(R u100 Z2260 100),Z2847⟩,⟨⟨Z873,Z3968,Z873,Z873⟩,(R u96 Z1620 96),Z2415,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3298,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R Z3973 u60 60),Z882,Z882⟩,(R u96 Z1626 96),Z2421⟩,⟨⟨(R u71 Z303 71),Z3491,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z4052,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u116 (R u100 Z1842 100) 116),(R Z2566 u58 58)⟩,⟨⟨(R u27 Z490 27),Z3713,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u57 Z1235 57),(R Z4155 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z2034 u36 36),Z2757⟩,⟨⟨Z686,Z3885,Z686,Z686⟩,Z1462,Z2265,Z2855⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3320,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z916 27),Z3995,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1656 1),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3563,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4084,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1900 u69 69),(R u116 Z2623 116)⟩,⟨⟨Z555,Z3767,Z555,Z555⟩,Z1298,Z2122,Z2782⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,Z2340,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z975 u52 52),Z4011,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u100 Z1720 100),Z2485⟩,⟨⟨Z421,Z3596,Z421,Z421⟩,⟨(R u71 Z1146 71),(R Z4123 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1944 70),(R u116 (R u100 Z2687 100) 116)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3806,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2168 u105 105) u122 122),Z2804⟩,⟨⟨Z792,(R Z3934 u60 60),Z792,Z792⟩,(R u96 Z1522 96),Z2365,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3424,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,Z4030,Z1032,Z1032⟩,(R u100 Z1773 100),(R u121 Z2522 121)⟩,⟨⟨Z457,Z3663,Z457,Z457⟩,⟨Z1193,(R Z4139 u45 45),Z1193,Z1193⟩,(R u7 Z1977 7),Z2727⟩,⟨⟨(R u6 Z644 6),Z3854,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1420 96),(R (R Z2220 u105 105) u123 123),Z2833⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,(R u96 Z1564 96),Z2390,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3302,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3977,Z892,Z892⟩,(R u96 Z1635 96),Z2427⟩,⟨⟨(R u71 Z311 71),Z3512,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4056,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1864,(R u116 Z2579 116)⟩,⟨⟨Z507,Z3719,Z507,Z507⟩,⟨(R u121 Z1260 121),(R Z4159 u60 60),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z2048 100),Z2761⟩,⟨⟨(R u7 Z695 7),Z3898,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,(R u100 Z2269 100),Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3327,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z3999,Z937,Z937⟩,(R u65 Z1676 65),Z2462⟩,⟨⟨(R u1 Z376 1),Z3569,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1914 6),(R u116 Z2675 116)⟩,⟨⟨Z565,Z3780,Z565,Z565⟩,(R Z1318 u122 122),(R (R Z2138 u44 44) u58 58),Z2786⟩,⟨⟨(R u71 Z732 71),(R Z3921 u45 45),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1508 96),Z2345,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z188,Z3380,Z188,Z188⟩,⟨(R u116 Z990 116),Z4015,(R u116 Z990 116),(R u116 Z990 116)⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨Z431,Z3610,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4127,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1950 70),(R u116 Z2691 116)⟩,⟨⟨Z612,Z3826,Z612,Z612⟩,(R u27 Z1378 27),Z2183,Z2808⟩,⟨⟨(R u1 Z804 1),Z3938,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1532,Z2369,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3434,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,Z4037,Z1039,Z1039⟩,(R u100 Z1778 100),(R u121 Z2529 121)⟩,⟨⟨Z466,Z3670,Z466,Z466⟩,⟨(R u96 Z1204 96),Z4143,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u71 Z1994 71),Z2738⟩,⟨⟨(R u6 Z653 6),Z3873,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1433,Z2253,Z2837⟩,⟨⟨Z856,(R Z3961 u45 45),Z856,Z856⟩,Z1576,(R Z2404 u45 45),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3307,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z3981,Z897,Z897⟩,(R u96 Z1639 96),Z2432⟩,⟨⟨Z315,Z3521,Z315,Z315⟩,⟨(R u70 Z1089 70),(R Z4060 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1881,Z2594⟩,⟨⟨(R Z525 u91 91),Z3746,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1274,Z4163,Z1274,Z1274⟩,Z2061,Z2766⟩,⟨⟨(R u7 Z703 7),Z3903,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),Z2311,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z88,Z3335,Z88,Z88⟩,⟨(R Z950 u91 91),Z4003,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1687 u105 105),Z2468⟩,⟨⟨Z391,Z3575,Z391,Z391⟩,⟨(R u7 Z1124 7),Z4115,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1921 6),(R u116 (R u100 Z2679 100) 116)⟩,⟨⟨Z575,Z3786,Z575,Z575⟩,(R u27 Z1325 27),(R (R Z2143 u44 44) u58 58),Z2793⟩,⟨⟨Z752,Z3925,Z752,Z752⟩,Z1512,Z2356,(R u116 Z3096 116)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1009,Z4022,Z1009,Z1009⟩,(R u100 Z1733 100),(R u57 Z2499 57)⟩,⟨⟨Z440,Z3633,Z440,Z440⟩,⟨Z1163,Z4131,Z1163,Z1163⟩,(R u7 Z1962 7),Z2700⟩,⟨⟨Z619,Z3830,Z619,Z619⟩,(R u96 Z1412 96),(R (R Z2193 u44 44) u59 59),Z2813⟩,⟨⟨(R u65 Z826 65),Z3943,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1547 27),Z2377,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3443,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1048,Z4041,Z1048,Z1048⟩,Z1786,Z2541⟩,⟨⟨Z472,Z3699,Z472,Z472⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4147,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u71 Z2002 71),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3877,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1452 u61 61),(R u100 Z2257 100),Z2844⟩,⟨⟨Z866,Z3965,Z866,Z866⟩,(R u96 Z1617 96),Z2412,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3311,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z903 27),Z3987,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1649 1),Z2437⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3545,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4080,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1889,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3759,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1293 u58 58),Z4167,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u57 Z2078 57),Z2771⟩,⟨⟨(R u71 Z717 71),Z3907,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,(R Z2326 u125 125),(R u116 Z2896 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,Z4007,Z956,Z956⟩,Z1701,Z2476⟩,⟨⟨(R u65 Z405 65),Z3586,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4119,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1935 70),(R u116 (R u100 Z2683 100) 116)⟩,⟨⟨Z579,Z3792,Z579,Z579⟩,(R u27 Z1339 27),(R (R Z2164 u105 105) u122 122),Z2800⟩,⟨⟨(R u96 Z777 96),Z3930,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1517,Z2360,Z3178⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3410,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z4026,Z1022,Z1022⟩,Z1760,(R u57 Z2506 57)⟩,⟨⟨Z450,Z3644,Z450,Z450⟩,⟨(R Z1187 u32 32),(R Z4135 u45 45),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u7 Z1971 7),(R Z2721 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3837,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1416,Z2214,Z2820⟩,⟨⟨(R u65 Z834 65),Z3947,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1553 27),Z2382,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3470,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1056 u69 69),(R Z4045 u60 60),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u116 (R u100 Z1833 100) 116),Z2560⟩,⟨⟨Z478,Z3707,Z478,Z478⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4151,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z2011,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3881,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,Z2261,Z2849⟩,⟨⟨Z875,Z3969,Z875,Z875⟩,(R u96 Z1621 96),Z2416,(R u96 Z3294 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
