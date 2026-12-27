import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457321) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 116560715481146) (lf 125905692565667) (lf 125905692565667)) (lf 14161633475) (lf 123710025179345)) (node (node (lf 1433735) (lf 3359063) (lf 1433735) (lf 1433735)) (lf 3288703013) (lf 58829979639883) (lf 16711983273)) (node (node (lf 188435) (lf 3383707) (lf 188435) (lf 188435)) (lf 837768498751226002) (lf 15101206733) (lf 9372022478413690945710)) (node (node (lf 4228128799) (lf 16643981319) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 122610379350219) (lf 141304358969569))) (node (node (node (lf 303109) (lf 3522869) (lf 303109) (lf 303109)) (node (lf 6912598055) (lf 119860995244116) (lf 6912598055) (lf 6912598055)) (lf 117111747289283) (lf 6913040483)) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 1679437) (lf 13355938164155175485482)) (node (node (lf 119309428007061) (lf 11275378728) (lf 119309428007061) (lf 119309428007061)) (lf 828761849185206420) (lf 14698569923) (lf 203416228479026)) (node (node (lf 12819095703) (lf 14630469649) (lf 12819095703) (lf 12819095703)) (lf 103916332548252) (lf 123709890977949) (lf 3514795))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416524455) (lf 136354475212896) (lf 12416524455) (lf 12416524455)) (lf 6912811079) (lf 13134568224772871192612)) (node (node (lf 14161240211) (lf 3457387) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 15906611405) (lf 15906726093)) (node (node (lf 102815008792731) (lf 15436128358) (lf 102815008792731) (lf 102815008792731)) (lf 101716906541208) (lf 8117540287063797563540) (lf 16712130777)) (node (node (lf 725166411895472272) (lf 102264782405656) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216705567) (lf 69825498701903) (lf 3260687))) (node (node (node (lf 1417349) (lf 3490121) (lf 1417349) (lf 1417349)) (lf 129204227498147) (lf 1477220814650114056) (lf 15503777959)) (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (lf 797232803100295312) (lf 16040730831) (lf 13503584176538449985582)) (node (node (lf 4093911069) (lf 12482723847) (lf 4093911069) (lf 4093911069)) (lf 103916399648939) (lf 136903762026697) (lf 210015244501054)) (node (node (lf 12013887651) (lf 125355600674856) (lf 12013887651) (lf 12013887651)) (lf 175926021685280) (lf 140202699612319) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 126456320278586) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715075) (lf 123709890961617)) (node (node (lf 1695919) (lf 3490135) (lf 1695919) (lf 1695919)) (lf 7315234853) (lf 12175328519692063703115) (lf 1646761)) (node (node (lf 86871620378758) (lf 3506559) (lf 86871620378758) (lf 86871620378758)) (lf 29140480991253) (lf 696403) (lf 1958065)) (node (node (lf 6375596059) (lf 10200743953) (lf 6375596059) (lf 6375596059)) (lf 4094124061) (lf 121510733373595) (lf 3162371))) (node (node (node (lf 1351813) (lf 3473719) (lf 1351813) (lf 1351813)) (node (lf 783718705347707014) (lf 128657088397396) (lf 783718705347707014) (lf 783718705347707014)) (lf 125908377215173) (lf 7181492323)) (node (node (lf 3422740499) (lf 3424613) (lf 3422740499) (lf 3422740499)) (lf 3288719399) (lf 5436448837) (lf 130857723322538)) (node (node (lf 7969822186296669536392) (lf 12483338298) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228276247) (lf 46734814781461) (lf 16510501042)) (node (node (lf 1318945) (lf 15301640209) (lf 1318945) (lf 1318945)) (lf 516155) (lf 123709890928797) (lf 3211529))) (node (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416589993) (lf 136354743648356) (lf 12416589993) (lf 12416589993)) (lf 98531217785703672605851654) (lf 15369543845)) (node (node (lf 46730922074131) (lf 3244399) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 5436465223) (lf 15906676941)) (node (node (lf 120409073885339) (lf 16644087928) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 990910679573102740) (lf 141303956054201)) (node (node (lf 1335331) (lf 123155503644696) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 6376087583) (lf 3522835))) (node (node (node (lf 1679533) (lf 3260747) (lf 1679533) (lf 1679533)) (lf 129205167055019) (lf 110514274869385) (lf 15504023753)) (node (node (lf 117108525703317) (lf 3506553) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 14966972615) (lf 16040943791)) (node (node (lf 12684861595) (lf 14227767303) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 123709622395033) (lf 141304358887647)) (node (node (lf 55528088969251) (lf 139649252048936) (lf 55528088969251) (lf 55528088969251)) (lf 4765294659) (lf 1144037465621381278) (lf 3178785)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 116561655005256) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55530505183301) (lf 123709622460577)) (node (node (lf 270353) (lf 3440987) (lf 270353) (lf 270353)) (lf 11611234469) (lf 129206375243971) (lf 61030211084387)) (node (node (lf 18143619751945) (lf 1089543) (lf 18143619751945) (lf 18143619751945)) (lf 1387137825643986964) (lf 745555) (lf 17248919761)) (node (node (lf 86441664369572614550798358) (lf 12080021521) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 499757) (lf 120410684874907) (lf 3227907))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 125358956118106) (lf 1384489) (lf 1384489)) (lf 8412670170696942895236) (lf 7181459491)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 13758980293) (lf 1941613)) (node (node (lf 32437673631771) (lf 14228168788) (lf 32437673631771) (lf 32437673631771)) (lf 170428463464470) (lf 1531270608053633044) (lf 139654621749478)) (node (node (lf 2214830105) (lf 15704342545) (lf 2214830105) (lf 2214830105)) (lf 516127) (lf 995415378645057692) (lf 3195149))) (node (node (node (lf 630801) (lf 3162439) (lf 630801) (lf 630801)) (node (lf 58827026571307) (lf 139653412798566) (lf 58827026571307) (lf 58827026571307)) (lf 1035941177416278150) (lf 61029808365607)) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (lf 3288719405) (lf 6375989323) (lf 69826438324327)) (node (node (lf 120409073868947) (lf 1105937) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051498) (lf 188022797254726) (lf 25502253116)) (node (node (lf 6644080675) (lf 136349643374616) (lf 6644080675) (lf 6644080675)) (lf 139650795946142) (lf 8523603999) (lf 3277077))) (node (node (node (lf 647185) (lf 3244369) (lf 647185) (lf 647185)) (lf 1053944579064430763) (lf 14027399365) (lf 1892521)) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 417811) (lf 1712209) (lf 17114718383)) (node (node (lf 14832378013) (lf 15033171975) (lf 14832378013) (lf 14832378013)) (lf 855787295844221082) (lf 1117012018828214424) (lf 140204310257855)) (node (node (lf 55528357437477) (lf 119858847760436) (lf 55528357437477) (lf 55528357437477)) (lf 6644359235) (lf 193520556818512) (lf 3178789)))) (node (node (node (node (lf 873787397950718084) (lf 3391797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 126457259802696) (lf 3154452519) (lf 3154452519)) (lf 97926681079912863791333380) (lf 9445746397716005191840)) (node (node (lf 1319057) (lf 3342687) (lf 1319057) (lf 1319057)) (lf 12685025453) (lf 129207314800843) (lf 59930565173291)) (node (node (lf 1261025489527668744) (lf 1187973) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916265447573) (lf 6107586579) (lf 1153052362329948336)) (node (node (lf 14966595743) (lf 13422362641) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 990912328639266970) (lf 3350935))) (node (node (node (lf 1237127) (lf 3375425) (lf 1237127) (lf 1237127)) (node (lf 1333088032240467976) (lf 139652607492186) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 4899528771) (lf 59930162274341)) (node (node (lf 10403111059) (lf 3506535) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 14832771277) (lf 7315693645)) (node (node (lf 10404224882845128286226) (lf 15033475168) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973658265) (lf 121510599237781) (lf 3080313)) (node (node (lf 88521357631641) (lf 17046683665) (lf 88521357631641) (lf 88521357631641)) (lf 4228341807) (lf 69825498701915) (lf 3326221))) (node (node (node (lf 1286289) (lf 3375433) (lf 1286289) (lf 1286289)) (lf 10994736874783114616866) (lf 40136939708425) (lf 1612349146651181094)) (node (node (lf 83418980732527781374738436) (lf 3506547) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318524526761) (lf 7449862223) (lf 69826438324271)) (node (node (lf 2214830107) (lf 11274616839) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 1540282755110715414) (lf 2089087)) (node (node (lf 6644129827) (lf 109962437656616) (lf 6644129827) (lf 6644129827)) (lf 4228259873) (lf 123710025195679) (lf 3473689))) (node (node (node (lf 1302673) (lf 3424597) (lf 1302673) (lf 1302673)) (lf 3288703019) (lf 7969930299079227113608) (lf 2040037)) (node (node (lf 1677910035) (lf 3473789) (lf 1677910035) (lf 1677910035)) (lf 12148170915) (lf 12396644407632502292496) (lf 140203773485263)) (node (node (lf 8117414157133615939732) (lf 15435874311) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 1558297154224275482) (lf 1153061708849987774)) (node (node (lf 88255274378863047984037892) (lf 128654940913716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624713411) (lf 193520556703776) (lf 3211559))))) (node (node (node (node (node (lf 548883) (lf 3162411) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 119859250413626) (lf 125906229436579) (lf 125906229436579)) (lf 945866985711370435) (lf 141302345490649)) (node (node (lf 1695879) (lf 3408215) (lf 1695879) (lf 1695879)) (lf 4094042157) (lf 58829979607107) (lf 15369576617)) (node (node (lf 253975) (lf 3408255) (lf 253975) (lf 253975)) (lf 1482805) (lf 15101206729) (lf 1958125)) (node (node (lf 6375612447) (lf 16644104312) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 122610379350171) (lf 17249067233))) (node (node (node (lf 565253) (lf 3359031) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 123159530176596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486564) (lf 5436448843) (lf 130307900137643)) (node (node (lf 6789122479188201341064) (lf 12080021509) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 14698569875) (lf 2023635)) (node (node (lf 14966579351) (lf 14630920282) (lf 14966579351) (lf 14966579351)) (lf 103916332482716) (lf 121510733455565) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3391811) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879653541) (lf 139653010145376) (lf 11879653541) (lf 11879653541)) (lf 5302181955) (lf 1603340847750348836)) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 8707854109071898132676) (lf 15906726061)) (node (node (lf 120407194837147) (lf 15704342533) (lf 120407194837147) (lf 120407194837147)) (lf 136351858458792) (lf 990910679573217428) (lf 16712130745)) (node (node (lf 1008894837821505680) (lf 109961363914776) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8523341871) (lf 69825498701855) (lf 3293455))) (node (node (node (lf 1679493) (lf 3162443) (lf 1679493) (lf 1679493)) (lf 129205167038635) (lf 1477224663142154248) (lf 1108016365720617126)) (node (node (lf 117108525670547) (lf 3424633) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 13893198023) (lf 16040943847)) (node (node (lf 4093878293) (lf 12483354682) (lf 4093878293) (lf 4093878293)) (lf 103916399648923) (lf 119311307448473) (lf 1720444884026638398)) (node (node (lf 801734203301724323) (lf 126455112319016) (lf 801734203301724323) (lf 801734203301724323)) (lf 175926021586976) (lf 1144037465621479630) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 128655343566906) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734412128323) (lf 141302345474265)) (node (node (lf 927837191354318982) (lf 3539287) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315365933) (lf 120410416455883) (lf 16711753897)) (node (node (lf 86871553228934) (lf 3539327) (lf 86871553228934) (lf 86871553228934)) (lf 33538661720085) (lf 6107603027) (lf 2105581)) (node (node (lf 4228112407) (lf 10201735192) (lf 4228112407) (lf 4228112407)) (lf 4094074925) (lf 122610245066955) (lf 3187075))) (node (node (node (lf 1613957) (lf 3506487) (lf 1613957) (lf 1613957)) (node (lf 1035920284480454790) (lf 136353669906516) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125908377247941) (lf 6913024067)) (node (node (lf 5570224147) (lf 3457381) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 7969822190145161576584) (lf 13422362629) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3422871575) (lf 186922681647172) (lf 17114800375)) (node (node (lf 2214846489) (lf 15302008932) (lf 2214846489) (lf 2214846489)) (lf 4228341807) (lf 1008927827197329612) (lf 3227913))) (node (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416524425) (lf 139653278580836) (lf 12416524425) (lf 12416524425)) (lf 113812943986883) (lf 129757741613220)) (node (node (lf 46731190509587) (lf 3285391) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 6376005711) (lf 15906676909)) (node (node (lf 102815008776339) (lf 17046683653) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399003) (lf 6376022039) (lf 16711884985)) (node (node (lf 2617548835) (lf 125354526933016) (lf 2617548835) (lf 2617548835)) (lf 105015844126878) (lf 69825364451407) (lf 3178773))) (node (node (node (lf 918828892453732484) (lf 3342667) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167022243) (lf 114912455614601) (lf 15504023721)) (node (node (lf 117110136316053) (lf 3539321) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 16040714439) (lf 17114718439)) (node (node (lf 14832345243) (lf 14228185172) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 136904298930329) (lf 141304358756543)) (node (node (lf 29140078338083) (lf 102266661453876) (lf 29140078338083) (lf 29140078338083)) (lf 5033730115) (lf 1144036915530023070) (lf 3211553)))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 119860189937736) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 141302345441441)) (node (node (lf 401425) (lf 3490139) (lf 401425) (lf 401425)) (lf 12684992683) (lf 129207314784459) (lf 61030211084363)) (node (node (lf 1261025489527685140) (lf 1106053) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136010772) (lf 680003) (lf 2105553)) (node (node (lf 10805829787) (lf 12080783412) (lf 10805829787) (lf 10805829787)) (lf 499741) (lf 999920078253867210) (lf 3260675))) (node (node (node (lf 319495) (lf 3440955) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 126458467762266) (lf 26940786663461) (lf 26940786663461)) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 14832738507) (lf 7315742821)) (node (node (lf 50031738724379) (lf 14630469637) (lf 50031738724379) (lf 50031738724379)) (lf 170427658059798) (lf 186922681532436) (lf 2039929)) (node (node (lf 6509830173) (lf 15704662122) (lf 6509830173) (lf 6509830173)) (lf 1040447) (lf 1008927826794610844) (lf 3244301))) (node (node (node (lf 368669) (lf 3211591) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 136355146301546) (lf 58827831894059) (lf 58827831894059)) (lf 1035941177349128326) (lf 56631493189671)) (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (lf 3288719401) (lf 7449731147) (lf 61030076833871)) (node (node (lf 837756402579759250) (lf 1187975) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051482) (lf 188022797254678) (lf 3113020)) (node (node (lf 2886000675) (lf 139648178307096) (lf 2886000675) (lf 2886000675)) (lf 1144019321196232862) (lf 105785658228184424664121374) (lf 3375385))) (node (node (node (lf 385055) (lf 3342673) (lf 385055) (lf 385055)) (lf 1053944578930204834) (lf 14564270277) (lf 16711999689)) (node (node (lf 7822230220957683957892) (lf 3391869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 53331750412361) (lf 140203773485287)) (node (node (lf 12684861589) (lf 15033491552) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 1117015867454455960) (lf 140203773386943)) (node (node (lf 55528894308389) (lf 123157382692916) (lf 55528894308389) (lf 55528894308389)) (lf 6644392003) (lf 193520556818464) (lf 3227941)))) (node (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 128656283091016) (lf 56628003282983) (lf 56628003282983)) (lf 112713432342723) (lf 9445746397716005126304)) (node (node (lf 1450129) (lf 3375457) (lf 1450129) (lf 1450129)) (lf 15906250925) (lf 129207314768067) (lf 13355938164705535475786)) (node (node (lf 119307817394327) (lf 10200743941) (lf 119307817394327) (lf 119307817394327)) (lf 103915996881045) (lf 14698586323) (lf 811091)) (node (node (lf 10671579287) (lf 13422960712) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 999919527894007962) (lf 3416479))) (node (node (node (lf 1368199) (lf 3408193) (lf 1368199) (lf 1368199)) (node (lf 1333091880732508168) (lf 125359358771296) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 56629748359235) (lf 1603340847750594628)) (node (node (lf 12013723795) (lf 3539303) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 15906513101) (lf 7315693613)) (node (node (lf 10404368998033204142098) (lf 15301640197) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 119311307415701) (lf 3080313)) (node (node (lf 123705863954589) (lf 17046839422) (lf 123705863954589) (lf 123705863954589)) (lf 4228341791) (lf 6510338127) (lf 3162383))) (node (node (node (lf 1417361) (lf 3408201) (lf 1417361) (lf 1417361)) (lf 102816082665643) (lf 44535120453641) (lf 1612345298024710182)) (node (node (lf 83418980840616371454885892) (lf 3539315) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702701) (lf 14027448523) (lf 69826438291535)) (node (node (lf 1946378261) (lf 11275395112) (lf 1946378261) (lf 1946378261)) (lf 105016045559987) (lf 123709622493385) (lf 69826438225983)) (node (node (lf 11476967587) (lf 116559507521576) (lf 11476967587) (lf 11476967587)) (lf 4094042145) (lf 140202833862863) (lf 3490073))) (node (node (node (lf 1433745) (lf 3473749) (lf 1433745) (lf 1433745)) (lf 3020251173) (lf 1663051) (lf 1876169)) (node (node (lf 2080579607) (lf 3506557) (lf 2080579607) (lf 2080579607)) (lf 12148170899) (lf 14027448525) (lf 140203773485231)) (node (node (lf 1302559) (lf 15436144742) (lf 1302559) (lf 1302559)) (lf 4094124085) (lf 1558295504352788506) (lf 1153061708313116862)) (node (node (lf 95119098552483) (lf 136351522422836) (lf 95119098552483) (lf 95119098552483)) (lf 14161584323) (lf 123710025212121) (lf 3227943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 123157785346106) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 123710025179297)) (node (node (lf 1433759) (lf 3424599) (lf 1433759) (lf 1433759)) (lf 7315267629) (lf 12175256455500821782594) (lf 2040009)) (node (node (lf 87421443301523) (lf 3441023) (lf 87421443301523) (lf 87421443301523)) (lf 33538661834789) (lf 8265082710607389065360) (lf 2105583)) (node (node (lf 2080595991) (lf 17046683655) (lf 2080595991) (lf 2080595991)) (lf 4094124085) (lf 121510733439179) (lf 17249018081))) (node (node (node (lf 1122437) (lf 3408183) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 125358553464916) (lf 96218610196643) (lf 96218610196643)) (lf 125908377182403) (lf 6778806339)) (node (node (lf 3422724115) (lf 3375461) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 5167996997) (lf 131407411765419)) (node (node (lf 7969714099905612644488) (lf 12080685108) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 981901281160872082) (lf 2023603)) (node (node (lf 14966841503) (lf 15033171985) (lf 14966841503) (lf 14966841503)) (lf 103915929829532) (lf 121510733455517) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 3457347) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416524453) (lf 126459138850916) (lf 12416524453) (lf 12416524453)) (lf 6912794691) (lf 15906676933)) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1695823) (lf 130307900350669)) (node (node (lf 102814874558611) (lf 15704563818) (lf 102814874558611) (lf 102814874558611)) (lf 136351858458776) (lf 972894631594852500) (lf 17249018073)) (node (node (lf 1008894837821472912) (lf 116558433779736) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8523341855) (lf 6376087631) (lf 3326223))) (node (node (node (lf 1417373) (lf 3195211) (lf 1417373) (lf 1417373)) (lf 102816082649251) (lf 1477224663142137864) (lf 1892581)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (lf 434227) (lf 14966972619) (lf 17114718443)) (node (node (lf 10805813403) (lf 13422362631) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 136903762026649) (lf 141304358953183)) (node (node (lf 1351717) (lf 128654135607336) (lf 1351717) (lf 1351717)) (lf 175925887369248) (lf 1008928926708908190) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 136351925076026) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042021443) (lf 123709890961569)) (node (node (lf 1187857) (lf 3359067) (lf 1187857) (lf 1187857)) (lf 90673421238059478307651620) (lf 129206509478091) (lf 1117019166727536808)) (node (node (lf 1253401) (lf 57349) (lf 1253401) (lf 1253401)) (lf 1387141674136125476) (lf 5704933443) (lf 1941713)) (node (node (lf 6375596055) (lf 11274616849) (lf 6375596055) (lf 6375596055)) (lf 4094074909) (lf 122610245066907) (lf 3195139))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 1035923583082487942) (lf 139652204838996) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7822338331541218279556) (lf 6913024035)) (node (node (lf 3422773267) (lf 3506533) (lf 3422773267) (lf 3422773267)) (lf 7449485359) (lf 7315497029) (lf 129758144315562)) (node (node (lf 7969822190145161560200) (lf 13422862408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228177943) (lf 186922681647124) (lf 16712130791)) (node (node (lf 53328528793625) (lf 15435874321) (lf 53328528793625) (lf 53328528793625)) (lf 8523341883) (lf 1008927827197329564) (lf 3260681))) (node (node (node (lf 237585) (lf 3227973) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 128658296356966) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 927851487757353094) (lf 1892455)) (node (node (lf 46732801122323) (lf 3309935) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 7449747535) (lf 1067481769849749676)) (node (node (lf 120407194820755) (lf 17046741118) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487963) (lf 5570617367) (lf 1153058410315055288)) (node (node (lf 2885984291) (lf 126454038577176) (lf 2885984291) (lf 2885984291)) (lf 139650796044462) (lf 69825364451359) (lf 3195157))) (node (node (node (lf 253969) (lf 3178833) (lf 253969) (lf 253969)) (lf 837765199746654370) (lf 14564270279) (lf 2040039)) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (lf 483379) (lf 16040845519) (lf 16040911023)) (node (node (lf 10805813397) (lf 14630469639) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 136903761928345) (lf 140204310388959)) (node (node (lf 55528894275619) (lf 109963242962996) (lf 55528894275619) (lf 55528894275619)) (lf 6644342851) (lf 1843297) (lf 3244321)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 123158724870216) (lf 2751782947) (lf 2751782947)) (lf 55531042086981) (lf 9445746397716005191888)) (node (node (lf 663569) (lf 3244383) (lf 663569) (lf 663569)) (lf 15906218155) (lf 120410416439491) (lf 61030211084331)) (node (node (lf 1261021641035644936) (lf 1187845) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101716973740181) (lf 679955) (lf 2105521)) (node (node (lf 10805829783) (lf 12482723857) (lf 10805829783) (lf 10805829783)) (lf 4094074925) (lf 999920078253867162) (lf 3293443))) (node (node (node (lf 581639) (lf 3522875) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 128657491050586) (lf 26940786647049) (lf 26940786647049)) (lf 8412670172896167501956) (lf 59930162520133)) (node (node (lf 12013707411) (lf 3424615) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 15906480331) (lf 7315742797)) (node (node (lf 50031738740763) (lf 14630821978) (lf 50031738740763) (lf 50031738740763)) (lf 170428463366166) (lf 117112149942421) (lf 3080313)) (node (node (lf 6509830169) (lf 16643981329) (lf 6509830169) (lf 6509830169)) (lf 8523341871) (lf 1826911) (lf 3260685))) (node (node (node (lf 630829) (lf 3227975) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 139653681234026) (lf 58827831861283) (lf 58827831861283)) (lf 1646665) (lf 61029808136231)) (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (lf 3288703017) (lf 6375989319) (lf 61030076833839)) (node (node (lf 981871590655615122) (lf 10200743943) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455803985946) (lf 188021991850006) (lf 25502253116)) (node (node (lf 3422871587) (lf 98967321215016) (lf 3422871587) (lf 3422871587)) (lf 4228358193) (lf 123710025195727) (lf 3408153))) (node (node (node (lf 647199) (lf 3375445) (lf 647199) (lf 647199)) (lf 1053944579064422562) (lf 13490495625) (lf 16711999657)) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840787) (lf 53331750395977) (lf 131407411994831)) (node (node (lf 14832345237) (lf 15301640199) (lf 14832345237) (lf 14832345237)) (lf 846779546229620890) (lf 1794139) (lf 1153061708850118878)) (node (node (lf 55528894341157) (lf 125356405981236) (lf 55528894341157) (lf 55528894341157)) (lf 97322144410151951708749891) (lf 1585320401457250336) (lf 3309861)))) (node (node (node (node (lf 73733) (lf 3473717) (lf 73733) (lf 73733)) (node (lf 6912548903) (lf 136352864600136) (lf 6912548903) (lf 6912548903)) (lf 117111478853827) (lf 9445746397715736690848)) (node (node (lf 1712273) (lf 3408225) (lf 1712273) (lf 1712273)) (lf 12684992677) (lf 981897982156300482) (lf 13355938164705535475754)) (node (node (lf 88520954912905) (lf 10201636888) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163571364) (lf 14295916739) (lf 811059)) (node (node (lf 12819095707) (lf 14227767313) (lf 12819095707) (lf 12819095707)) (lf 851282596235411612) (lf 123709890978005) (lf 3449251))) (node (node (node (lf 1630343) (lf 3440961) (lf 1630343) (lf 1630343)) (node (lf 1333091880732491784) (lf 126458870415456) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 5302198343) (lf 1603340847750594596)) (node (node (lf 14161207443) (lf 3359083) (lf 14161207443) (lf 14161207443)) (lf 11879702695) (lf 14832738501) (lf 13429720636300764741676)) (node (node (lf 10404369013426501156891) (lf 15301910628) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614280857) (lf 121510330671253) (lf 3080313)) (node (node (lf 123705863954585) (lf 92369177608216) (lf 123705863954585) (lf 123705863954585)) (lf 8523341883) (lf 8523620447) (lf 3211535))) (node (node (node (lf 1679505) (lf 3424585) (lf 1679505) (lf 1679505)) (lf 129204361732267) (lf 44535120437257) (lf 1612349146650951718)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 11879702697) (lf 14027448519) (lf 69826438291503)) (node (node (lf 4093878299) (lf 12080021511) (lf 4093878299) (lf 4093878299)) (lf 105016045559979) (lf 136904298930389) (lf 210015244632158)) (node (node (lf 11476983971) (lf 119858042454056) (lf 11476983971) (lf 11476983971)) (lf 1441185969645944864) (lf 140202833862815) (lf 3522841))) (node (node (node (lf 1695889) (lf 3490133) (lf 1695889) (lf 1695889)) (lf 4094009387) (lf 58829979623499) (lf 1876137)) (node (node (lf 2080579607) (lf 3539325) (lf 2080579607) (lf 2080579607)) (lf 12550824099) (lf 15101206735) (lf 140203773452495)) (node (node (lf 2214846491) (lf 15704342535) (lf 2214846491) (lf 2214846491)) (lf 4094124077) (lf 12765570287405265141786) (lf 1148553160883421374)) (node (node (lf 99517145063587) (lf 139650057355316) (lf 99517145063587) (lf 99517145063587)) (lf 13624729795) (lf 123710025212113) (lf 3408169))))) (node (node (node (node (node (lf 1204357) (lf 3244331) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 125356808634426) (lf 125906229469349) (lf 125906229469349)) (lf 46734143692867) (lf 123710025113761)) (node (node (lf 1695903) (lf 3473751) (lf 1695903) (lf 1695903)) (lf 4094009381) (lf 12175328513094859710530) (lf 2039977)) (node (node (lf 83573018345606) (lf 3473791) (lf 83573018345606) (lf 83573018345606)) (lf 33538661834773) (lf 1728595) (lf 1958097)) (node (node (lf 4228112411) (lf 17046757502) (lf 4228112411) (lf 4228112411)) (lf 4094124077) (lf 121510733439131) (lf 141304291852512))) (node (node (node (lf 1220741) (lf 3424567) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 126458065109076) (lf 127005338427555) (lf 127005338427555)) (lf 117111747322053) (lf 6778806307)) (node (node (lf 1812127763) (lf 3391845) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 7315497035) (lf 130857723322570)) (node (node (lf 7969822190145161576596) (lf 12482723845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228276263) (lf 1744981) (lf 1728691)) (node (node (lf 8191210140627843104918) (lf 15033573472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 123709890928845) (lf 3178761))) (node (node (node (lf 110512261243017) (lf 3490115) (lf 110512261243017) (lf 110512261243017)) (node (lf 11342749833) (lf 128658162139236) (lf 11342749833) (lf 11342749833)) (lf 6912860231) (lf 15906676901)) (node (node (lf 29138736029715) (lf 3162479) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 5436465227) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 16643981317) (lf 120407060603027) (lf 120407060603027)) (lf 136351858360472) (lf 990909030104334484) (lf 17249018041)) (node (node (lf 1008894837687255184) (lf 119856968712216) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 140200551866543) (lf 8523604059) (lf 3490067))) (node (node (node (lf 1679517) (lf 3244363) (lf 1679517) (lf 1679517)) (lf 129204361715875) (lf 13490512069) (lf 16711999717)) (node (node (lf 99516339658901) (lf 3473785) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 16040714443) (lf 16040943823)) (node (node (lf 10537361557) (lf 13422878792) (lf 10537361557) (lf 10537361557)) (lf 105015911276715) (lf 136904298930377) (lf 141304358953151)) (node (node (lf 29139809902627) (lf 136350717116456) (lf 29139809902627) (lf 29139809902627)) (lf 1597507) (lf 1144037465621479582) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 139650460008506) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734412161093) (lf 141302345474209)) (node (node (lf 139273) (lf 3391835) (lf 139273) (lf 139273)) (lf 11879686315) (lf 120410282221763) (lf 1925227)) (node (node (lf 18143619768329) (lf 1105925) (lf 18143619768329) (lf 18143619768329)) (lf 1387141674136125460) (lf 5704933395) (lf 1941681)) (node (node (lf 6375858207) (lf 11275477032) (lf 6375858207) (lf 6375858207)) (lf 499765) (lf 122610245001371) (lf 3219847))) (node (node (node (lf 73735) (lf 3359035) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 123159932829786) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8412634141899923931268) (lf 7181459523)) (node (node (lf 82814444134824463330082835) (lf 3539301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3154468903) (lf 14027432139) (lf 130857655943338)) (node (node (lf 1269787) (lf 14227767301) (lf 1269787) (lf 1269787)) (lf 170428463464486) (lf 1531270608053633044) (lf 17114783975)) (node (node (lf 6509830175) (lf 15436226662) (lf 6509830175) (lf 6509830175)) (lf 516143) (lf 1008927827197264028) (lf 3178765))) (node (node (node (lf 368657) (lf 3342661) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (lf 1035937878814244998) (lf 61029808365639)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 5302214727) (lf 1957999)) (node (node (lf 120409073901723) (lf 1187847) (lf 120409073901723) (lf 120409073901723)) (lf 94902964506261946789871642) (lf 6375923735) (lf 3113068)) (node (node (lf 3422855203) (lf 128653061865496) (lf 3422855203) (lf 3422855203)) (lf 139650796044446) (lf 8523604047) (lf 3227925))) (node (node (node (lf 385041) (lf 3211601) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 119311039013061) (lf 1892553)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 417827) (lf 8781650092566125297862) (lf 17114718415)) (node (node (lf 12684894365) (lf 14630838362) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 1117015867454554312) (lf 140204310388927)) (node (node (lf 29140078370853) (lf 116560312827956) (lf 29140078370853) (lf 29140078370853)) (lf 5033746499) (lf 53332689952801) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3375413) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 125357748158536) (lf 56627600613411) (lf 56627600613411)) (lf 97926090784102505085681668) (lf 8302034753247350751392)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (lf 11879686309) (lf 129206509461699) (lf 59930565173323)) (node (node (lf 1261025489527685128) (lf 1089553) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103916265447589) (lf 6107586627) (lf 1712305)) (node (node (lf 12819112095) (lf 12483436602) (lf 12819112095) (lf 12819112095)) (lf 4094074909) (lf 999920078253801626) (lf 3326211))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508196) (lf 136354072559706) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1630279) (lf 55531981545509)) (node (node (lf 14161191059) (lf 3457383) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 14027432133) (lf 7315742765)) (node (node (lf 50031738707987) (lf 15033171973) (lf 50031738707987) (lf 50031738707987)) (lf 1396149972701069334) (lf 121510599237829) (lf 3080313)) (node (node (lf 87046200935750735069642768) (lf 16644186232) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8523341855) (lf 6510338139) (lf 3293453))) (node (node (node (lf 9887797121271134814212) (lf 3342663) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 139654620758136) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 44535120453701) (lf 1612349146651181126)) (node (node (lf 83417800140907063963435012) (lf 3473779) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11215841098488869093392) (lf 7449731143) (lf 69826438324303)) (node (node (lf 1286173) (lf 10201653272) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 188022797156374) (lf 25502253116)) (node (node (lf 6644097059) (lf 102265856147496) (lf 6644097059) (lf 6644097059)) (lf 4228358177) (lf 140202833862875) (lf 3424537))) (node (node (node (lf 9961593105864873607174) (lf 3391829) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 14564335817) (lf 15503794345)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 12396576851988690042896) (lf 131407411994799)) (node (node (lf 14832607389) (lf 15301927012) (lf 14832607389) (lf 14832607389)) (lf 855786745484361882) (lf 1558297154224275530) (lf 1153061708850118846)) (node (node (lf 88253503491431971867082756) (lf 126455917625396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13356277955) (lf 1585320401457250336) (lf 3162407)))) (node (node (node (node (lf 172037) (lf 3506485) (lf 172037) (lf 172037)) (node (lf 6912532515) (lf 139651399532616) (lf 6912532515) (lf 6912532515)) (lf 125907571876035) (lf 9445746396616225063072)) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 1053955576194228418) (lf 13355929156955920744490)) (node (node (lf 119307817394325) (lf 11274616837) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163571348) (lf 14295916691) (lf 679987)) (node (node (lf 14966579355) (lf 14228267092) (lf 14966579355) (lf 14966579355)) (lf 103916332548268) (lf 123709890977997) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766245) (lf 128657893703776) (lf 11342766245) (lf 11342766245)) (lf 56630151028807) (lf 1603336999258325028)) (node (node (lf 12013756563) (lf 3391851) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 15906480325) (lf 15906726117)) (node (node (lf 10404369013426366930962) (lf 15435874309) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614182553) (lf 990910679573217476) (lf 17249018103)) (node (node (lf 123705863938201) (lf 98966247473176) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705583) (lf 6510338079) (lf 3244303))) (node (node (node (lf 1286277) (lf 3457353) (lf 1286277) (lf 1286277)) (lf 102815948431523) (lf 1477224663142154308) (lf 16577847527)) (node (node (lf 117108257235091) (lf 3375481) (lf 117108257235091) (lf 117108257235091)) (lf 11879686313) (lf 14966989007) (lf 13503516619794991923246)) (node (node (lf 2214830101) (lf 12080701492) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 123709622493337) (lf 210015244632126)) (node (node (lf 12013854883) (lf 123156577386536) (lf 12013854883) (lf 12013854883)) (lf 175926021685296) (lf 140202699612367) (lf 3162395))) (node (node (node (lf 1302663) (lf 3539285) (lf 1302663) (lf 1302663)) (lf 7315234859) (lf 58829174300739) (lf 16711983305)) (node (node (lf 204823) (lf 3359103) (lf 204823) (lf 204823)) (lf 12550824083) (lf 14027432137) (lf 140203773452463)) (node (node (lf 2214846487) (lf 15704580202) (lf 2214846487) (lf 2214846487)) (lf 499771) (lf 122610379350227) (lf 17249067257)) (node (node (lf 99517413499043) (lf 109963645616186) (lf 99517413499043) (lf 99517413499043)) (lf 14161600707) (lf 141302345490653) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cec5f8c8df0f4a22c45cc4bef819e0c3a59ec0d316792fb6220865a97d70dec1f04be98f5e015a5f3c38f17cb2f5c3a94be394c6238a5f0c50917bf034c2964bdd882618ea53cc78313751e2e3c58a7897b711042a84bd991d22c5c2964bd7978e23da5eac38f0ea52f4e209863b17a32c4c2954bcf80ee1b7c3e1889711992f36585863c90c723b443143a187f212c4219439f874201941cf4bc18a3616525d9c8f10f4a23fc5354b47897a10b256fc4bd0865217e2b4861c90032b7c5d98819123e24ac010801d0e76239c3cf88010046217c230843715ca24fc11c821311be1e9447f8b470cc52ece40c8adf123e008400e873b11ce1e7c4008239043a19bc49f4adf976624ac40c8adf17812f2e1d483e0979316d45d54bb39766248c58e8818976703fc48d8bc90ac624bc5d988189793206407f891b01ee011c19c812901d62f0a5e3cb5b0e692f16467885e95bf2b7c5724bc3925e2ece5d98b44978319c449f4bbf8b6e17ca5dec4370cc52eee1de8b709773250c359893a95cb008c00e8ae4976f0ab41f14bb5961a23825d9c87d17531cdc3d088e8969f0de43a94b478d9e1bac4a58acf87661d7a542c33d0e9922ae3a7881d960a23c240cc947168e2a144918021003e2b3c396893f05ca0c4440c881d0f361e7c3fe88ab16fa24ec3408ba9123d2b3e07f891b150a248c5678021003e0cfc48f82e5062220643cd87fd169d2e063728aba969f008400e8b4e968f251c5c08b46976323dc3a74baf8f4a23fc5b84b81950a248c010801f05ca0c4440b87a511fe2e045d6c5bd17570ecc3b04ba98042007410e8238974f16f45b88ba595d615425d1c8e511092e865478550972724044404a8581fe246c19e8ba1150a252c3958acf8e9a15945c94a8581fe246c19e83b3150a24dc2b5874d159e2e4e4978b4510f61e7c4558b9c950b0cf45b88a8511fe1d343d28acf17252e865c083b30f0a24dc5b888ff0f4a22945ce4a858aca15ac4978937168a2a145b84b4f969e08e2567c725122a006c0758acf063e0a741904b9f95a222925cec66d0cf22e6e49f8b7d12752e662208656972f146c3944b1d8042007c1728b1c96c7132c5b147c58c9614f4191479980ee1e643e24b95870a0d4a5c9c87516e52e4628885b70af12e3e0a8859a971b21dc47a889c97171b6c3ae4b8985ca0c425c3c6c900d51ffe47287fe970b2c144524b8396f61d4a5c0c77f12952dfe58a8acc96fb008c0108af696f7298440d4b7994c221e25bbc6210cad2dd6310865a96e72d144974b718b7a1d825b7c8a70ff92db637e877496d70b1c0454b698f3a227a5b3c87d0ea61e8447d4a85950a23fa5b2c531125d2d8e266875c96c323d440c48a791ea229a5afc8e90fb7228c3ed4ae995d21d7a5accb590e6d2d762d384270a7d20e6411890110712d6e3ce88e28fbf23b43ef4b5991c6239441e4b57834a0f425aac76109b21d7a5a9c2f706e12d4603b813b0f7a1f8647787e0969f0874336893e969b1ce458387609697154426b875c96931e9447f8760968f1e1449b4b458046007c59e4b438dde2d0627e8718967f10ac0354b3d8a1214ba59dc37f0ea52ce640e8239166f1e7c4004b358e42205c48088d096671bac3bb4b318ea62cbe4708b2d91ea23ca595c79b11e61d4a570c023003e2b82594ca6f102d2c9e56e823895eb2bd44004b2595b2208a591c51b0b3a1652590c7bd0dba01da58fc31110431e8c4104b1d95620c4258dc79b1633238439c4b178f4221f258ac52f162722ac467887a962321f4587c8a3103d2c3647a887696172a6440e4b098ebe2c1e46f8b05920223fa57fc62115fd2c0e32b8b0195a2237a57fc02300422bf631f8afb95661cea57cc43f0cad2bde310863e95eb233c4734af38ebe2bc656c88fe8ff723743fd482f8f4a20ba577c021003e0c4256ecadd100121863d0886095db111c2a884d90cad2bae4428ae991ca241242ac8dd10a92b9e314872095cb11042304ae38a221714223855095c3142c2974adf90be2b763cf8adb91ce1cea56cc7a511be1cea558c73b1562206256bc4470c521b4c32b48098fca232c4044ad585ce0e141864ad385ca0874188865b102e2b4648088b0959f1c9439185430a8a0c7c0bb84bd00d52b36209863e9597188431e4ac982ee16bc25984c10d592b1e39587810ad61d3255ec4eb15792b1613586ae95871b8c3574ac18e5a1ca255fc6230d661a6a45ec8f1120222f255ec2cb01152aee395877f0ee92ae625a829500d52ade1328376956b1c9c1b185949567229c558c8f511c12abe0818101154d2ab61978659155720a4554c8cf116d2a9e10f822114cf299c0024aa5818a14b2551c1e50c952a8605d8728953f05dc1b84a9d86e206942ca4a9b82a2165254cc79f11552a5e07f8330952b104c2954a93843a0cba548c5530a5a2a3e5428880951b0dc4392877695171e6c40c830e95131cbc3944a878f1a0012542c7a510e92a0e325868104152a0617e82ff003129fe35486af054212d40354a7d8f7a29ee02b878f0f6129e63c4800494ef126c3564a7581aa29ce00280570f1223b43d74a71865e237c537c901104529b624c85df0b2529ae1de875e94d30e3c3a84a6780ee1e3447787bc94cb1ef403b4a638e9e29863ce88f694bf234448088de94bb0fe43534a5b83fa0c8252cc0eb0a89) (q (ReplayFast.packedGroup 6 0x33542e389bb19a6182c2ad88b099af1b3c3758c53995e314a458c99b013a026c66b88b099b703fc66cc4410aa9335e36786eb195e2fcc4d74b0396061cd266accd31346144402c805d0e76237c48088810b62157c62d4cd380b201742d74cd18e5e1dd2667c5110b6e3162666c67d131d1f1636787188f3b228c450479b80ba01643cd87830b5d1e6e3c187c50ece0e9c2fd895300ba016448c89a70b66146c39482e315020bdc1b489930b360e3c1fc875311e623dc3cd879d1076238440d83e1061e06d4062898b0a8a1594665c739136d332600a81511891330e23c899a8f8b1dfc66185fb00ba01644db87830b5e16cc3e286e50efa1c941b88589198f1c2c35347c58f8a0dbc17b8be713251f164d9807b00b609bc0f081db0e7223843cd88f30e9e2f5435886b313261f144d54cc58e4e126c53b836d0b35330e3bf837919832f944db4cbd8132025c19e8565194132de2888c58996706d462c8cbd0be5328e1c287528f4b1db435345fb8bf601f403c87a50bfe1dac3bf85e5136e160c39c88e10f3623cc65147a58bf6027404d8cb7136e1e94458ccbb0e311e9636786eb0dca32bc4d789b30e6a237c47087a50f3622c447986570e9e11046594cbb8d62314265bccbb0d9e1bac3728caf135e26cc65b8cbf8d0e263a65ecb93113532de10e86790cb226ac45886b3196d32ee04e809b0e3219b433c86870d0a1ac44d789ab131e266c10e86210882196c65cc8b1196f1e94478874e996b26cc372871899671acc4cd8cb18cf626aa657c6eb0dca26bc31489b28bf717ec03e80790bd216742f54cad8c423072655c38f193d32a63a981f3194f23f4410830c994b26ec03d807907a22eac47f87a511e2328e3a98379071e0dfc4c98b53132d3286075812c993f20743a94c9d8e9e326e40e875c993317cc3a98c97965a227264ac6290cad324e172830c991703146454c9181ca0c8a647c3d70be532361a180eb068d322e2028544991307cc5654c8795e20ecc3b14c858d6218ea641c52b15a221d2640c1b50be531fe069831098fb2414413c8e5104d31ee4828c4f91ca22d23cfc1f3061a2c2c56645fb8b6a01f403c8c7b137617a42fd879f189d31ee02e80590b66175c2d84c799112228c4154c7798160cbc46988f5104931ce17288d18f4a23443904c71910623d44694a8f8a1211042098551151e14aa62dcc5913152da662d88de9523031445bc739176a311a3d0c1b50e7217cc5b488e28f3f017402c879f0bfe16ca3cfc99f012e2a4404c879f0256262c3a685090b6a1c9462c88810f4a21d44788c47169e31a23cfca91133e16d404c80970f3e264c45b898b024a0cfc062898f05ca267c63889ab03e60c4440f87a110fa311a638c5090cfe199c4cd89af08822e865d08c46916f1e7c63289928f3f142419e833b1316263c07f85531102221c3d2879f10ea22dc638899b0cf22a544d54c71813a025c33f8673135626bc310821d0a56196c202843708f1319628480d318c92a4602e80590b6603dc4cf85090b6a2a4463989b69523267c2da85ff18e2264c07b850918ee262c0698a9098ef264c07b899f0a12026404b807912a6042c1728013016202e405d812d067e263c63b882b0f4222242a94c7780f6016c1998331043a0e9c1d983a9135e26ec4cb872d0eee0ddc379826e98e3026404b807912a631c463b89b702120cf40964c7781ee31d62848c739752154a638c0f7018a14245484c6f9726237a636cc5918d7222407f83a905da1e84415833098cb31946234c69818a034c18f899298cf142462c4ba997522222632cc5b10e9318e2098bd115993186284852a98bf1b3c3ae4c5b8f4a316a442c8850f3a31764828bac98b7220462cc0ff0aa5315e57d8acc9897312c4d98623163618f4531ca63115131560d685f698a72e644d74c5197c61ce2608c79b1821297e3908a5f0e75313e4db8c4d8e72237c3d288ff1755312e35989b29893127c2cd4c478a1214b261fcafb0c7920fe48583e10f471e8c41f4c3d843a263a612c6d10cad2fe62de875c963726cc0f28bf90f361f544128b1b136e30fc343898f03e6264c61282f706420c7406283790d66311c61e898a988f15942b6899f13361424209852f18872de43aa4c258c461a1c4c781f31326265c61280c51886262c2b2856d133e266c28484130a5e21d4622c7a511a2302a621c98f132e30940628c3d81fe30f2612c1e50132025c19082e307520cc407b8123184a262a620c3a905da2a5a61fcb1b0e9626da61ec115022600fc0da899b0ace269a61dc2e5180130e61768330986f087432c4a6194c222a258dcb1b17f130d6368865898672fdc4d94c31882218ea617c40908721182616c5130f1530ae2da8592985306d44d34c2781fe0452612c2e301fe308e1d48330984310142a34c1f8d661d4260ec21d0cb5306e286850f14e5306617c82fb0031208e41189010fa5305e3118c158d6618ea609c94f122a023406480d114e53046479874e981f1cac3944c0d86f21d42605c2ed0e4130261978ae9104d2a1e2aa845902291fe600287f90f1b23bc3c6478f8f1e10345434c07836629f653e8076980b03fc2aa4c03850e0a041f24c0181fe0cca5ffc2e506612ff6350869d094e12125fccbf913652fee3688ace97f323cc5fbc6b30e9d2fd60d783b107c52b6656c88b097e7) (ReplayFast.packedGroup 6 0x23743c847f391ba1fca3e7c8dd0f9d1eae46e87aa90cb23bc432480591de20123e6c8ef0f99200e47688028fef23b43fb47c991ca1f22423c8f51a4d1f0e47a87c2908b23d4447483191ea20c2420c901111906464208190815f21040574835908220d23eec8410fb91f0645187c08f73228c3dc48439146224a406c8a311110fd646783f48e43236c39047e791b21c823e4c8d50e411f1e46b872087eb21141fa47c390860fd23e0c84707e90a36406828c83231f9c0c840af8f9202ba3dcc7c7015d01de3e180768f6b1f0403b40578f72015a3d9c7b300ad1e5e3da8056800b1e5c00247958f2a00123c9c79300091e463c880049a2f188468b4aaf80622aba553c033154d030605f80c09993148c664478980421e22580c62116012cce3978b3285af024c16b41b7812206da06cc01f01b1036e00f80da83ef00840fb41f9804207e2111c0330445112601a84488833008c20c44178046105a021c01d0085010600e804089f3025427c44f7812a13da022c01d0089035e00f80d6968f00ac5a34adf80562b7a229c03d08a5113601e844c889f00f42274451807a1142218c02b0861012e01b804a8a0b027428240ef804e03ba078c02701e103ce01380f285c3026c17041c1813207020e2c0990389071e04c81c6809300dc0244abd807a2af2084c0390211041e01c8106845b00ec1164229807608a2085c039021510b6015842c81eb009c07a4211805208420e1c099038508ae01d822a845f00ec1174433805610ca217c02b085d10d60158434841b00a4106420f8052083a105c029041534662588d18874300ac1d047898c4218ac316800503f21e2447687f09b1706d41f04d8982ee16cc6c3c0690749361624c859295cf126435648d391ea234c5734d8389321bd43534d8195e22dc26bfc49909dd230646788c091e723cc39c4d7d97ae307a6bdc6a30b31206e472881a9af314445d248bf91ea22fa3dec72b0eed1ec66b786d700ee1ef447787b10e9e1adc35a80569aef096c16648f391e623826bac19f06e135ce36086c300d51eee3dd80769ae30a541374d458882351264ac441192935be1cb87529adb0ae415b832e9ad70f146b4c5c30ec1359e0678397061d1ede02b88970f6d35962e38d638a2215426b0c72706e1357e3a98b2d110535763108a248f1b1e34002484d91ba21326adc2ab05520cba425c86f11de212a6acc1df03ba0dba6abc26f06dd355607f89c491e723d447987509aa70a441b74d518b7a321a6a7c21f0c5a19626a6c6d10eb9352e135836e9a930bdc1b74d459a8a195a6a3c5111441351638d85549a8724143ae4d4186ee0dbc0b48a7e970f1b2c5c340c181821ca269fc0770f76203a428c8ed10a122d647288b50cb10f3e2db89f0879b0f3c04283cc9a7b110469dc73518de155a69cc8f7113e33f43a94d37878a17443b04d358cba2ba657488b49a670b141374d318b7617dc264855096031cdc580865a9a5f0c8418e817301e134b61bf8a0a97a718845e94d2b85da34a61d4832e9a4f234c3904d2588ae17c2691c21d155b18a45564b6b80762daa690c6f1078e1dda68fc0270056151254ac50b15292c2e0f98b0b191134764c1808a9a3716542cb8401093d31c631086231499302e6058c7118b11eee47687ba96172c2c1864d1987f2127a68bc657173e18ea68ac72118e21542678c0270056151a3d7c9af0f5e26ec3978877136e17ec37587750e6a238447a88f319e11ebe4d78877136e26ac30587af134e16744cf850919a6104c471c66f13351ebe43b89b71356023448a85bd0e6a238447188f511ca23cc44f89050ea61d3c2f885f317f22dc40b0828b0d661ae45b182b900ae1b7c3d788c791da231a689c1ef07160ba41864d1185ce0c32619c52b162618fa540c2e5152d21de30588770b3a269c33685fb0cf226ac4d786210d0a266c2208a810cae22cc45a88f511ca23cc4828bf913762aec3728c329a1f1ac43a74a81935e1b3c55d89bb0da226cc28d809d013601ec02d891912a62a043588d0d8e9e342e47888ff920223fc5d64a818e321cfc5404cc3813a025c21b8441198521de33685fb013a026402c805d133e16cc3c2861d0ad6159c4c5899b135e14242208877197f19e44d54877882614ac43b88f510b6118401f8cbe910324044408554983324644a98c189a132de4295487991ca21e2683c6f30ee922862de81b50be622844518909175522a647288a89a0b23c448088ff159d340e44488a312121d723ebc8e50fad33ce67989069a030ecc67bc2e519ee2f5242ec8e510b933fe04e809b0d621c64371866513661acc4d54cfd82c217ca67dc6290da230da67cc323132533de47b8827066120b6420882c99eb0ecc5794a818e521a9c354849b03c22a02679caa90cad33c659d879b132d33be05f815299db1b3c3544ceb9232254c60c872899a31bac6684ce98882339e2a8865719cb2aa44434c3d8d0e30f2671cc7b0eb933861bc8b30994b0bdc394460b8bf60274305809900b201742d7861d14f2268c2e387590a222eac48188f5111e15e40978ca499bf1e144db4c3d987a1962540ca8104d9334e39a8bb50a552c3e17d872890fb21f4587830e8c17334c02c805d0c1626dc2ae85b099bb004c00b85248c17016402e860b0b613356196865c91630cc4557832e8f7f1efc03b460b9346))) (q (ReplayFast.packedGroup 6 0x59c05980ee9d5f059c2a34ead85ce0dec6c583531d5720c441d4bef886e118a1c1c2e707062fba754c04108c53a9e12786a89d4b3a7c4814ea3870e1d4413f83509d4313cc21e84629d3f2cb459d4e9d8d7623b26f9c2ed1be538e61d68e98877f1d841df83c10ea61d3c2f88e39070e12ac53e4a71843a29c439b4e9b895e141274cc37f1b153a5e20784649d2b264c0068011001e2352749ce3f08261ae40f48c1b0a553a460b8812c9d1f128c2f84e8d904223f46514e8b830a029c09d4e8988823a1e10e865c9cbf063c2dd8a6496a326944b882e7070a3a145208ca311ee23c440d882f160a0c3c1a9875f0ec22d540ad80a31cbe06245a84e8597ae328a741cab1061d2ebe1de8bae9d03003c44b4e7f801e237273ec83106a539ee05085150aa539e600080d89cef1b445274c2789e617da00ec01f003a309a73ac4930a0939ce214853e9ce334441c08e6f83ce29ca736c515014e154a735c4250a7d39a61738381061e1e5c0518e678fca04ea732c1810be5398e2078a1e9cc3396c3b04e5f8dba39763368a3c9cb7240c72ccb2d1945395e3ef8be8975f328c5d788f09cab143c066852c9ca72aa43e34e518c421e7a5a5c5cf1695393e26b8550974b173c5d28b8a9c73170471c4e4d8e5a198a725c7bb14ca39145ec852b082a10345f480cb0f19392631386250f19391e2de8e309c8b1434287878c88171eec3df879108162fa2721cb05177539060478093047938fe209852b0e362b3271ec2ad056e08da71dc73911c22c343dd87bf17d2102c3c8850f019a2f62205c50d081614aa71ccb630be1202609d880904b138de20985329c6b143431787c89c6709843544e318a12154a717c0ff137938b628487c89c570b9c1c18e2981aa0c3a713c011001a00ea712c6c70c95388e01f84649c2307cc3108c890dba3842710c1f31562344270fc1f30c8538762728d189c3721b427b4bd997b21ce21c0c2e7070114a638d85290c7d38665e287d89c2f1434287878a9c2b14643c84e13875a2d32708c63f14ca12b453d4e0f935a25e453e4c8b914e2d8431f8c8b062138363688a6a9c17145c4234e098436085c5334e0789e217c2702c6d1190d380e27a85f087030e04700c1ef061937fe1de8dbc9bfb1e8c4854df7995a0ef410e8df69bf7209c6de4df989e629f26fbcc7d1b7937d610e8dbc9be70ef41984df18c521b4442389030eb937be28e8425080537b61e083bf14f937ae55889569bd303646f3c7930fa1379648282ed0f91378e09b8a729bc303641874ddf919a1b7a6eec095012217da4d1ca3b0b6e28c2424c9a300220034007888e800b1064002884e87e30fc4264852d0a56033422b84a91091376e17688469bb30b9c4234dd78e7228da6eac72b0ef1374e0bf80a702b204e26e8c40d0891373e31086271b9521462698a649093106442488510f1618b42244dcd908e240a42bc6270c4a188401a852b188e104c06688569b9700d426788578892001442b4dc9882a14aa6e3c4870f22219a6e2c621108d370e51185b71441370628885529b7f36fc2de85c7145d36fe52185b7147136f6176832e9b7709743554db987520dfc1ef4db784d635026dac8dd114635f446c4db381fe155a6d8c19f02a936be5c3806b0856192a6d6c2c50592078a6d5c2270cc536a61358d730d51369e6b986a69b4b02242728da38d5e23d41364da18346042261ac6291869366e6cd8d9f94aa1acc5254d9d833e054a6cdca551b2a292a6ccc07d00f217a2625cc4b135530566388c149b2f23644518d958c4618ea656c3bd0ec1179e52589e9195a29422f1c5e7010e178a6c9c08300fe17a2663c705198d364628e87289b1f068c0854d8d85f21ca2693c31f064a0be4106404b812e012a180c00700120c024c3c0ff138d260e4bf85af0a7d25fe2a281750a7d25ee17d851f0e5125de03e80790bc9254e2fd85a312a525ce14786a892a3004c17d895092df019c0a9496b8052009c1924967807a00ec33149638c4208744afc8470cb615362a6833292b7192c477c1db11dd255e0f98ad492a716042d288f500d52546072894586420c7c14e820c926b05fc3dd49198a36126c2498581085e14fa489c1f30619243e1d483de9203126c20148f58d4e0a5435748ef8522082a41cc2ed07520874197883907bd23b60f88aca803324c400c48e59272239246ec94911b9236e4a688da91b3251446c48d7925a235a46ac92511a9233e48e88ce9197250446548a3927a228a44bc921112d224e4948892911f24d4447408b9232022a446c9191119222648b8888806f009401b402d922200b241bc01b106d012e012804a809300940244043811e010a020c08f008101160478044808700bc0214041805e0102022c02f0089022e489808a80230044045400f801e022a006c00d011500664b5801891cb25cc00c48dd9306006246dc987003123664bf801891af259c00c48d592be0062467c9570031232e4bd8018914725dc00c489792b60062449c9630031223e4b78018911b254c00c488992a20062040c081003101fe03f8018807b00f400c403b8076006201bc037003100b60168018906f243c00c40838106006201cc0390031015e41b8056800b20dc0024077912e01da3cac8970f291ed646587b48f2f232c3cb479391961e4a434c8cb10d11eb646587ac8f23) (q (ReplayFast.packedGroup 6 0x164a7d4c6570cba18ac5574fa7969e0c8a7d2c8d111bd35a62da877c87830f046b44fa387c605841ef4fa1895231827cfcf9d07c2057c6234f9d82c6311a7cdc36104d93e661e28a649f2f175c3bc4f958dfe022a7c9c3c31f2335b43af4f5b84d21aa20d6c1ad11c22cb47ad4f8f824a3e3607f88ce9f170ecc1974f89965a1d3c7c3cb0d108e18d42954f858a1223420d6c00b0012001c0d68f838e7223727c0c5110aed3dfe5f388dc9efb23847bdcb2d17a93de6558830c9eef15bc0944f7583e630fa7b9c1a5033e0dca7b8c007004e00940968f6f825206540854f6d81ee06a40914f6b836a3da65ac83e09ebf385c3f881f68f8b188410e8dbd104a20a44538b37178a2aa431d823b08ca196435882cf09e21f127aec6250c4e1e2a588c413159a0c4438d8b109a3f0cfc3a649298c361d1430b41ad8012001c005892911aa06b468f8f5f12613d4e33c8f5d127924a64948f53123924a60d68d1f12621e144944d1f8e4e157468f492985c603fc17b89291ed60ea4198882d00160024003833b112e14243908f69127a19fc333892d07b2232a7b4c00b0012001c7b4862111ae19cc4a04f6b835a1c94171874d0aba159c498892d1ec23da62848cf10c4211047b3c7e7101a30127b2c7850e993d8e19e891c8fbb04b4094819503850c0604483ca835b24e43ee805f00c616bc39385b31a3e158400580070012159446786790e961d143368687127a002c003800911961884496844105c6225c180894d0b7a345428985150b7a188422089171222006c6798f63113e23dc4828d390be6380c3a7875d0ec206b435d82b914f93d8e48b891100362e8c627855712d7196c07e8e0886031c94030805f1ec6177c2f0808b1a420e8c4b583009ec71c94393800b00c62aec5c087790de21bbc24f808b033a166a678c66d12811f763938cf11262001c004800b12721f7448e8f5311aa3d7e1c78f5f1ec319e449e4f5f85c63d760058009000e19b434386851196225c728892c9ea7018402f82f7067a0e8c4b54bdf81aa21fe20a840d14e51f76284800b0012001c07f81b50fba21fc47e8bdf16763d4a7adc00b0012001c59d889305ee3d665ea88d49eaf23444784f5589ca16623eec2e30016002400387dd105a044c19880d307523d4e49282f7112518160e381c10c0a065c3bc4f518332070a7a7c6bb1e9b0e443ab4f4b8d8e1b140354f49843a18ac1998f4782021e427a2c33d1e8703ac18f4f4180ce01943664f3f86f20c8a672c5551117339432d43d9843a03fc220803f180a221c4458b370fba20b411d811707b20cd279ec445088e299a79dc3a91e5e0cc279cc555108e220a79bcc6114593cd63e488f70ea13cce28480d310fa14ba798c5bb1b653cbe42388249e5b0b5c1f24f2b81fe274a545ca8b10493ca61d48a0e9e4f1c941b8837705260e92792c2e51e470e3c18742af86e20a4c1bb4257855e074c12b4f2196a60dd41618d709e3b0e3c0f98f1c83630e4c0d883e49e3f0cc478483b10f753c76454881b0c7a3c6e38e830c9233146c711859d1d62165448c85989e3306640e04edd9dba18ea78bc9a7001e00344724f158c4e0ba43e44f13872a1aec3a84f118c4e0ba44234f0f806a29ec786c4d51e17063c5324f0986620ad41994f078a2610e42aa40c7818e0bac1874b3f8a8615140bb8b3e9e0b191c32484c29e07003c00880389e03172c5c54eff8a261e3277ec0270056152277dc095011e11944cc4ef98a1615e277bc0d31d053bd60e6827b04b13bce419890506a21a543af4ef191e221042bb4eef906a23f2776cb170fcd3bae28489da9dd3119c1fb842e9dcf3b9c5324e238a3616742a14e199c32388a773ce4911a13b961fe84e308993b8e6278ba31cd12c46588852e9dc311045084edf818a14ba76eca990f8d3b6e0f982389db339040f989a89daf103c22f45fb9dae026404e85fb0c3d3b5e04c809d0c393b5601a80310aa93ab63d380429d4b015c4394e858ab6167428d8e72846b08d44fe89f30b7a39c61d68ea50ec139a62208e638cae1c6c2a84e2b87121d4a6b3c89f1a72380c5f44c9785121d425e5c3870ea12d460da83e28bdf18b410b865889eb0fe41d5c4b1085d0e0e7588546846b2d444f4823514960e067468956846b3a347428a57046a28b465188f7070a27a4284887905ce0c3c0668e2b137226144a5852b0f920fb4738867f1cc508d61c089e91d0a295c1c282e70cfe287c4dc89851296290c11a856513a616dc2df85bb1ace06d41c184f51946325c2fc4383870639a453283ab1d5908d67658ad5070a0b9c18780c50cfe287c4f48a430a8a328c20288f711fa21743d1890f046a11942f78bca870327a47428a570cfe287c1c0838513d226e44c2894b1486328c76288fb11fa13d4279879d0f463ad42f9890f14f606bc1698a649da7142c2954ed188723b1a75ac1b30be52ebe155823a96a32ebc5a84e619d6a06da5a8c3ad1cc22d442ba8dbe9d9f2cb44124ecd8c9619fc2164b7b96f60c3a765c51b1b7d39861de8e6099e71b6c21f8cf317153b2621485449d8f144c2a84ec59946325c2f84ec38a121542760c84111350e0e1c1838114f53ade75b85929d7f0a4c3544ebd94a6188c5244d8b86f6362a75dc1330af12ef61098bbc9d7300fc2304eb7833e166275ac7b50fdd3ace23d86a69d63) (ReplayFast.packedGroup 6 0x2e4c015891d05ca245c4888563125a0e741d787ad01b2000428a81010666154c2aa85bb08821fec3df40d98e7223ac3d188e90f3a23845b089171222036472f8a6509e617c206cc527122e24443e6838d184e34fc06c438d83660f5c6f040d98f9a149c1c680d91e450e36029838d1e591eb6003800b00120e741d7808b1272237439c88df14de07bc474879d172600ac48e8303122e2444013802504620d0c3d68e5f14ca10f46138f6d0aad1eb618182310686001c005800900c6224c1ce83a7011600ac48e81ad00c2017c01380250f5a03dc0918f7183863bf60c98db08f5b001c0058009073a0e9c46e873911be2e4c53782e51222006c1998f07043a08544a0878d0e5e14542a985b50dd61df21cec08b1272002c004800711ba1ce447587a311be29bc015891d05ca0c0c02f8027004a0cc407b87ad073a08c41a181231d4306a40e181971a23064c7bf47ad871a06cc7b4439d8a4e0e3c172808b12721ce446f8a6f066204040f788eb0f46239c5e288e116c200ac48b8911061e1eb41ef4063811624e4015891d05ca245c488800b0012001c1d4837b00c600641ce85650ac6237449687391ed2238447388df11d606cc0d78b61178a29bc3d18d11061e36f419883df014208cc3d6cd5b01b21f2c3e887bb0f5a0104750439d800e002c00480630032022c77e4063875200ac48e82e5004e00940058009000e149c7ee8f71073a252419f889719ee018c07b8fdf0f110e76181806100be0d241ce837b075200ac48e8027004a1ce47b488df035229bc7ed81249fbb3f7472c88249fbb00ac48e8f910e7225242b6892d07520b946de8331020214241bd89171222006c65188f711e223f443c881b0f9220bc3d18f9f18c234440eb8351081e101c7cac27b14e53e4672c88e0903f06b40308009103e0dda7bfc1ad0016002400383e10f120de47bf4f6189aa195a37ec6fd1f293d4e7bd883a8ff71fec1114e9785960f42543c1ad00be002c0048007074e0ea43bc87771126176c2ee85d7150d39be13483c706ed022e1c7808b1ec23d4c4984063871e002c0318029107a20ec40d8b2d061a29a40f986b11d9a24f2595c38f165620923f6c38f07660b94482890b03d7206c41387a3061a0cbc11981e7871e0f7a045cf61126217b4015891d05ca002c004800711ba022c2b4892d0e76238446f88eb16c229bc3d1852503de07ac1d78d5b07c606dc3f587ed0f56079a0f7c2e50762040c19841eb85ca3d84498800b0012001c46e802b123a022c2b4873b11c22d8429288df1726239c5e2892d0a12245c48881eb0f52299421e85510aaa132c080845f08c6103c203804103de38a61c7830c83df245c488801b03de39ba0f5c2e51ec224c40058009000e2374015891d011615a439d88e116c2149446f8b9311ce2f144968509122e244400d81e70f4e1eac3dd843d0aa21554265810108be103c20387b30f1a0e2c0f5830c8a4b0e3471441e78e762384586838f0e7623844738b61178a0c3c18680cd122e244400d8e970f1a079c0f580410a493a5e2038c6097d7173c21e85508c1f0ecc1728f908a4b29ec7d08e9681173d840058009000e2374015891d05ca009c012860f0e461494045894d07662faa045c303035a018402f800b0012001c2eb8fdd074e0ea43be8893074a0dc41b7814f01153f7e0d481249fbb00ac48e82e5004e00945f5c73911be23ac53787a3066203dc09281a9071e0f82307c303005624747b883430016002400388dd0462183a3c4c3a917d5022e162808b0df209ba307cf6112621ce447587a311be2e4c53788e7155223845b08509005624741728303122e2444030805f004e00940058009000e0e941c7830f061a03347ed812503520f841f28c0307660ebc1d8894d0c1e1cbc465878915da1eec40782d69fb70b940d6800b0012001c07b810b03360cc40d083a91eff0dc4449460f805624740d6806100be002c0048007035206f41f083a707520ecc449894d06e20dbc0aa85d70efa1de4162860f04de36140454f61805624742af802b123a3dc41c782e5001600240038be712922e0c186833f112e07cc7b04f33881a1e42015c007001600240158f7e9b630e941b8487d81fe33da015c2e50016002400380c700560062063c38f10f900ae6d883b1075e0e3c01589391dfa158449680c71fa9309e2dd8c26818f03fc17289171222006c40d88271746031c18683331e0e072c3c68e5f14ca10f46d94db1871e00ac49c81b505ca0f8441e8827152d2a1e6d8808b058a0dda40fc6e504dd00ae07f82e5071e00ac2ae8567126224b406985091e660c3c40b881f17261f6c543402b800e0024005838f00c2017c18183a501fe0b940d6802b004e21f400c85451c461c8c67b83a707520ecc449894d06e21e046d887789fb31a1c1a0487d81a621f45f04fd7861e206c7eac8f717a93d4e1728f529dfb017c015802700c6151477e851b0b5d3f4e08a882306652c460f98b1096f72dec3a84fd18452198a7e7c6d70f753f361e28331031a1d827e5c6b90e9d3f2605181389f8f1ce463785549f8b0c2c2944fc38a36151a7e0c5b90ec215e41d3812f06e13efe21c8a669f7b188468a4fbb94de2a5a7dcc3eb09093ede5a783709f6b20b41994fb39e7a18b44234fb18e461dd27d7cbdb119539962df8e649f5b040c2a94fab8bc2)))) (q (q (ReplayFast.packedGroup 6 0x1df20c0c18103061d820d6c77d0e0a1de2045cb2d107500a615a8028805707540e5830c80530aa41ef402785e2143c423401b836a1e84005c5f9099613da003c02b124a06b401380291e7e001a004c6b111e5001e0058009000e006c5f288dc80bf14241ec401b805624940d6802700520c843a5801a804b2c34630401b805624940d680270052022c4a683b3003624e4190832306f21d4c47b88fd16b61e8c39c83e1129206d47b1401b805624940d6802700520c8c1bc808b129a0ecc00380090016009417782f10e3a245c488801b0ea623dc47888fd189e2d6c58287a30e722d543af876107c20f7c4a482ad0b6a060c0d487850cda017c532861d11961e34281865b087624b2045c02b124a06b4013802907da3e9c49c802b124a002c004800711ee209c5ad873912921cac3c0808b150a017c467844381fe0cd21f6c007001600240158925035a009c014844311ee23ec47e8b5b0f3a1e8c39c89490e560c84191833d06f2233c0da83e10be60e9c1f64443805624940d6802700523e9a1cec40d0a5500960158925035a009c014832306f21d4c1ce802b124a001c0058009004a06b4013802912720c841d9894d074e23dc47d8b5b0f3a1ce44a4872b067a233c0da85f307db16d43bf8778873b002c0048007004a022c46e802b124a06b4013802901b30c8c057c37917c9022e1d9894d0e561e045434025801600240038025105220b455488eb0e72252402f866d119619e449e86210cb6002c00380090cda232c22080638d0a235a012c00b0012001c012883d16b63e0c198802b124a06b4013800b0012001c0148321067a3e32012c33101ee00ac49281ad004e00940058009000e00a4191837907c206a47c740618a1614b202fc02b124a06b4013800b0012001c01483210676225c10e8cf0805701844a683b30056017c031890b0f460362031c061129a022c5d6893880bf022c49c8061073a2532015c08b127201844a685bd076600ac48e82e5122e244401380250036018c1f68739129215942b68931125a142402f88251056209c5868b61101a1e7441e89051f3e38c45f58e03071a1d8c07b810314f6048c53281a9176d017e172808b005624740318061129a02bc1d9805f004e009419880f7024606a40e181930886242c3d18f7e8887022c02f8063004e00ac48e802505ca01844a683b3066203dc09181c3032606a4080832f03de24e41f687391292159449885090ada24b405785bd035a245c488800b0012006c0038bbb0ec6224c6b683711efe0de441e881b17460c345f5855103963efa1f6c0af00c225341d9808b00562474172805f004e009446f88eb14de1e8c19880f7024606a468881c2873b209c62e438b8e7204f647f88de815f04f40cb802b123a009401381a1015d04f6045802b123a017c0138025000e070c08580af824a048c031c0af00c624b2057c08b127201844a685bd076600ac48e82e50606002c00480070ada158c46e834312621ce428488df0cee2c145378b9311961d8c19786550aa1018e030894d0766022c015891d08aa018c490833f073a15ba031c30304621d2c1a14061811600ac48e8303004e00940058009000e018c44980af071601841e4810b07d9018609e83030116001c005800900c6224c057838b005624740138025088604940308122888704f404280af0e56001c005800900c6224c6c7819b103e1df2030c72b035a018402f87490ef2067c6d8413d827a20ac40683030116001c005800900c6224c057838b0e5600ac48e8027004a042c09281230aca15b43a48931125a1ef43bc85090dfa16d47d7413d8606022c003800b0012018c44980af071600ac48e8027004a04f41f6c1250e96048a1c5c1ad00c2017c0e181971df902be003800b0012018c449808b0056247418181ad00c2017c013802511ba1ce446f88eb14de1e8c05780d9074e0e2c7b881248717001c005800911ba1ce446f8a6f027b0c0c030805f074a3f6a06cc08b00562474172805f004e009419880f71d420492057c08b1272002c004800711ba1ce4474879d11be2e4c537802b123a0b9418180d9126202bc1188343071604f41d78219065d04f6172808b12721ce44708b6103ce149446f8a6f03de23a43ce8b0d000e002c00480631126245c488801b14ca38ec53d8001042a3e841978333027a17c21c5c509004e00942dd8d311eda38c20f3c38b1c0102be0058009000e237439c88eb0f46237c53782e5015e0ebc6ad81e6815f2484172808b1272002c004800711ba1ce44708b6101b224c429288df14de07bc47587a3015e0cc41978101071a0fb40e58e2887db142439c88df1726245c488801b1c7616ec2a88f3d08861fe4111438d87160c34140c28107bd02be04580d90ade115417289390016002400388dd0e722384498850911be29bc0f78b9300c6224c48b8911003602bc080832d027a154433b8fb3119504f61d3873911ce2aa44708b0d035a245c48880610016002400385b50b6e153c72f888f18c204f44a0872f0efa1bf437f86f3029e09bc1bb413d9222006c32d862d07da1e32057c2e5011624e439c88e116c2149428488df14de07bc4758b93161a245c488801b066638c42aa85b71cbe16ec3f087bf027a21540578c6107d22a9c22440af819a02ba06cc08b1272002c004800711ba1ce446f8a6f03de) (q (ReplayFast.packedGroup 6 0x2f4c4d586bf0cfa191c4d9898f1606304e4598c1c96072c3459688d30a5a1d5417180c5060e0de467c4667827e17ec2b4899b088215ac4db86cf195e2c0a09fcc5b199604fc2fd85091316027404c88770ace186c4cd85b51fea14245868b2d0a5a14ac3a9874f0826103c2038379051626ac60986670e9626bc63484410c5a0b8c68a4c5b827e027404c8c5b0b6a186c43b813f11c22cb42848b0d131614ac46f8b9301fe15541f4852d01a217ec293808d122a15c422a87530e9e12b414580571826213c17790399f12106262dc8df1726142462d5037888225ac42c50358a421ca2545c0d3071e0b94545902a91331e6444c85d29f3303f42e885529c9f13647274b4b97262c145a54a9b8a462a6a2f5c94f011a0ed47cc419184060c8a09fc5eb0a12262c293808d122a1e143c189b713760c9c39c857117b2238446f88eb019203445868b2d160a14ac3a9874f167612b4145879714f61f9409f8191206a19bc4d75035929e023442a8a651c930ed436e875e832303f42e88181076e06422f5ca790b8e14242f589ab19be253c04689151c921ce22f5c0990aea182c04e807d00f21d642f586170a4e1e1433d8570a0672de40304e4997b2238446f8b0d160a14ac3ae840d1c91409e24d9026a0630dfc3a8502f87220f7a816c2f7064540ae1d98a96a053126c2c94b6996d21cea813c1c91119409614283dea0471cd4810ce9f11c1407e0a88374a03b1acc31e501b8826266a80cc7cf01ad405e1728e94a02b085c3c85013965a35ba808c327136d403e47388df15522e4c734500d81be15ca805c6b318a13a9675284f6a01321bc27b50079822220a802cc4f0cad400e2848ce88117022c1f0500182a2166261ecae918793ffe2208d16996b027404d86b10d6632d27fec41314c618ea7fdc8a711053fe61768e529fef211c4128a969feb220c62c4aa18a22373437e40bd817a2a827f8c32713761e0c2fd47af871e23ca193c327135e199419387af1fe231327f9ca65072229ea735c51d1cd53fc604e80990b6a16f430b89a6816304ac09680b102153fbe474873899871424669432799861cd447388df15520c9c666867b133533365c98b05129e023448a844117b6155c731871b0a2a144c36d87610cb6062c7048ccc864f26ac1938fef134d330e39a88df15a22c142de89a700f201ec03e85c7109202642da809d0c2e16744cf85090b9e17444a7808d122a1cd466988e1080a2c345968cc30a5a1d3c3a98163095a0a2c53d8a650dba197415a875e9fdf16f44a7808d122a1cd447088df11d22d6c5968b050f3a34e43a78bf910aa2dc435d86b90dba399453e4bc981d6150a193c735013a026446f8b05064e2f2430b432791c22cb4586864d013a025c046891500fa182c3a7859d0d621acc4cf89b30a1214b42958327080a104c367899b08f2114c1fe86a6979b07cc5e68956925b1cbc496454d8e3e15321d5ca5d07553fb65078cfb14153fae0ba8b471d570054078490f87520bb44878eab06a13fa613586ac9fcf0bdc18e8fe587320e6c0354fe384d21bec3544fe184d20dbc16586a89fbf1c941b8837702ee0a4c035496b95a22e4c73185510aae1b6c38d85130a2a25aa731cad11726398a7eec84312113f6e260817700d5385628b8e149f7f0bdc7a14fbd82ca0552724c8450aee3be43b084d3030e028c0ad82b90f6a1efc53287e50f22392409c82f3108d3ece454881b1e3618fa7d7c5030ab61852618c6b918613e9e70185f10be613cc0b08a7c9f371d7c5aa8181055a29927c7c6710451190e01180210c853e3601382ef0f213e0e02b88c50d793dfe07280ed02a93d5628d8f5517812e3606a8eb5171a311a434c48710d21f927b8c98b001e004400688ce9edb0b947de4f6385ca0cba7a5c32f0662087407f89cc9e5b11cc5a34f23864202dc6974f0b880a151c0da873911d21f6c06289409d8f0fa47634f0380f601e403e85070a3615442db8848800f001c7814efd800e3d2a59fc007167d389e0038e269b5f001c6d74da9800e36a26dbc0071b6d020600380809b27001c6c94da7800e369a4a9c00712a501fe003807e8073001c01c4083800e020a01dc007007500f6003803c92cf001c4b34b87800e2e1a6a0c0071a8135ce0038d729a5f001c6974ab9800e2ae2541c007150501ae003806a94ff001c53f4ea182ee05ac1b94e8d897e10ba72fc5c70eb938ee2b181249c5312c424e4e0185263e6a6f0c16902a536c6148826c9ab70b947bc4d3f89963c2a698c41311ad3446397866299e30c7c191833b04192fae2de85f0864f238447388df161a2cb45548b050e9e1d4c3af8163051614ac25687b711861af47c4871d064e196258ac621129a25245888b14976b155426a855292932b2c4768948962b38245328237050a29ea588c21b1c7a1962543c183022525360f8894983d229ca4a0c0ff022524f65da852e903f1424069881e92733a3456a49318dee3d6a496c6f30eed207e2098b15103d249622089218a2216dc2a8491d81fa1724718491785aa07c411b491187261d4a47fc6e50eed21562e78b8a8f9b14443e6481f83e62c4438e8acc8ff71b443af47f98812189431f47cd8b8e154a3d6cb6309f11d261db8a7c8dfb171c3b046778a2216dc2a9452588263182224c5090aa90fb62c982a989da1a9a0eac6f90bbe) (ReplayFast.packedGroup 6 0x262c4a7808d00f601e448a807d018a03ac06e899f122214b40308be91c2e409c4244ceb965a2c34453801b131632d43388689067226bc4cd86210ea62cec1bc89971f7e267c566841303ca14cc660c0c5064932d603d807900fa3a541c78cc0989729a474a4c3984d61aa2614c9b70e7a114c5f14c0381d60c8a4c9c7af1d29025e1d48c388037025c2298a630035114e04c8cb5137503e61768f4a812f006c54c88e7013226ec39a877f136d006e07c89af0c4202644dd813f134e025c229877f136e1cd447587a30036265c4bbc3a91d31006e00d80991376025c07c89af0c42114c3bf89b7027e269c61f86b3136625dc57e879b1e15114e04c89bb196a18f204bc1e501f226bc0868099137604fc4d3894f011a06d404b87250e5626dc07f873511be23a44758b930fb61e8c0898c03018a114c4c9832106460d1c1bc82311ed20f9448b82ab0762203c3dd84471e61114e04b809913761cac4db873511c22cb42298a68812f02644dd801b012e25dc09f89a7036a1b9403d807900fa30a43948c4b1d2a0e3c09f89a714d223ec47e879d0f460f841d38d690be525de09f89a700f601e403e851b12ee21242db8b810f4226da625c13f134e06d417b899706fe0ea40458750985302644dd80970dca006c03d805b00fa017435886a90d4e114c4c98c29093a005c6c882f704d930a628d849b19d5114e04c89bb196a1dfc4db813f134e1cd447587a311c22cb435c86bb036a023448a81f3071e35bc2294b1b836a0e3c48bc3e107ca0aac16b445387c20f9453d82ab10220b5a04bc9b31636025c359887719bd025e4d986b3003603e44d786210c66027404b807d122e266c61484530c75245e4d986b30c66006c07c89af0c4218ec202891708823c0c44188e3965a2fda229c40508a611e200dc99f01f226bc31080991376006c3bf8cb50d0a406c31d401b933e04fc4d3808d122a26dc39a88e111d22c34596879d18a21aec35c891114f621bc292801a81f303e44714c298a3a107448b4b6985ca0cca48bcc4b0a7d016602c8bc081f303e4338898e81f302644dd866d136e1cf447487db11ce2cdc4708b2d161a229c09f89a7036a1bac07c803f122e046411c81f3132630a44cf8b3b17ee265c4d982f716d22a22614c94f011a24540688e930e9d03e604c89bb027e269c337899b04261cbc7f88663086e19c4336898f136e085410c803f0e76239c4748bc50fb6118c23084f3081203e4614811681f3253c046891501f603e45334c29827e30a2781c13f1e06269a808c627039618f27f8c0990dd626ea6ccc6dd1a931d7c15a874699f315242a1851d085d30f600a80ee9833327c3af4285850a0a2c1f24a79895617e245ac28305ad1d1e31086588d3b1acc3118c1f0c7a0de40f2831c8c170ecc310821d15d2196204cc60b131e0ecc09f89a70eb2027404d8a790d3a1acc4d988b50e321e1c3a2866d0e8e1a144d7899b0c42087460c86db0dba31741d9894f0132025c0468915104e313c7c583350cb60bbc17880f7087604ac3c8898b01f61efa60cc66d187a26ba34eca790c16263c1d9807b0eb201e41e88ccb132630644d9862319f21d7c4818b2d117e1d4434e837906fe093c6a4899699f31d6409f809d01361b3c3688719135e19b43c34c1980f201ec03e813f134e2234424860b131e332c4c98a7907661d6404e809b116a1c643538787093619b4342873f183226bc4cd87290c423ff428d899e94f318cc02d805d0d621b3453c8cdf98a226da53cc60b131e1ac46658993027e269c03c807b00fa223442487590c66017443b866d0d0a26bc4cd86211ffa267c28d8a79183210bc39487410a7d332e0f982e5071e329c53448b58d9e1b8c3af89af120a188410e88b494f321dc09f849b1b32164a305c60b0d0e26da446c8ab0bf5182e09f838b134d016603c80590c16004c13581528c1701ec02d888d02a209b22fdc5b917550c9e2de8a9718f236ca09fc5fb19be04fc4cf83271336156c7f843278bf629e42fd8cdf19ea17ec3c189bb0f0a26dc09f899f129e0234193855f13161ce446f8b0514de2e4c1d98d3701fe2d543058335056e2992657c5110b8e2f6a634c15117812da603e805d0a36147c28e849d158a2232305c94f122a03fc783833105de0bc43c645fb813a0264305861b16d2175c4dd813f133e17ec2ae89b7176f16d46264b69827e267c2fd807900f601f44248511013a0264305861b0aba26dc2af898b0b6a2da2305c13f133e167430546478ec2062c2a945eb8d62401a09fc13f19f215a44cd8509195e23845968911161a3aa465788eb0f4604fc28486471376237c5a58b0518d204342f6894f011a2454808903b0f2e29ec3dd87ef0bd606dc5db875e995f32bc665503b8722253c04688e111be2cb45828b4b0ea21eec35d83b513561d7c33286dd135d404609f8caf136e31a408685ed011a24543f48be91feb06dc1c8873911e623ac14287a307c93aa6207852a99f3191c4dd8caf202131a632389bb076e32bc4db8c69169932be09f856b0f0a17ea634c6470ba226ea323c7830c8d1e9e3d38ea898b715dc3a7847b16071ac43534647827e17ec2b589b70ad2266c32389af0cca26ac333c4131985191e09f85fb0ad2266c284809d0136199c38c86b117a6191c4d586290d7e26ca323c09b013a1c6435884410a12))) (q (ReplayFast.packedGroup 6 0x48c309856ea0cf176483350c585f60be446d50c38a1234527e7c6d91f9d3b5e7d08ed699d31b443148ce8a18314247e350bf81ce0c7a647cc8f16e142f603590bb8e2a1c2c15147f18fe2165285cc51b17821fc62c981490467124c0354223871e00a41ef830d071a08cc11187f103f142de1d98651216142d641387c90c5622c2859c5210a46232a78cc61f1e321852858ccab0ebd0d561ac835505e60bd41c4838714e542be3688ce318692cd64ab8621166942b6101864aa1570ea41a8426784ce003a854c6630cd21132853c6ff0eed42963898618a1471fbc0db50a188fa29f284fc31d191a0c8a5e7c75f16aa2f3a812c28b20490a061438280a13b0bbc10a8f8aa137097c1b7509986d641ba7edc6e70dd2003200dc01b1fb53f7e00d8fde9fcf006c7f34efd80363bf259fc01b167d36be00d8dae9b53006c6d44db7803636da6d3c01b1b4d003e00d800e801b006c0064011803600425c3c01b170d350600d8d409ae7006c6b94ab980362ae2024c01b00912af600d8abc80d7006c0354a7f803629fa84bc50914bd2b2e0fa8acb05160c3284ac6210c75424e00d85a50b4601aa848c7270a3a147c19081fd0071423e075816f02e23d0c393854282631ecc09887bea03b188c80e508d853e0c8a73fc01b002239fa68ec01b0bbe178468e4d138f1a344c53d508b8d66114a844cad114de307438e8332a10f087451e4fe580363f92842c29d02ee0e8a841c2a1053e0c92752c5f11d6a3a92740c01b00223a026bac1a51ae9420621f84f308c541fe2a185470ab610ba83ec01b0b4e16a4035507b93761eca83cc5a30b3141de35686a7058a09b283ac01b001e00340088892a0e71dbc3535071875222c2837c2c304d941b60ba831ea0d7138c1fe849ca0d3005c24b826ea0cf006c249806b0b42050c2ca506585fe0bf446a50638dfe1df2688c19b1a21418630c87110c2d417e0b681c0a0bb058c53d505b82920dd282cc2630d51379e36889f88fef379c06b47f18fee1fc282bc21d043e07da0ebc9bb065e0cc442380a103ae1e2a7e4c57b0aee06247e450558bb6414e3778774a0a3084c3a3504f8a120bb47d2504d8342030a825c5bd151e14244828903121221e45d18b2d0f3a318462385510e9e1d4c5f5841502c6111c35d8ea4a093136c74d50478e9e411640e8baaa0870a3c1705041815a04e281fca6b103a40c281ec4131a2d326e64d8bf6a0770a741b750278ba21d840c58558a03711043688d169ffb40c440e8cac9f1b1b443054f3d88821acc68b4f0d88263ffa713c2ed1b95383e17689ea9c1312cc24f4e018b6e17c26e7c5091b973d5c3a74db1940e07cc4eb4da583420f2a6b4c59b0b2605ac0a94d3f80ca16ca688c0b902a52f864df897713d5001e00d800d000d11ae51389f717c22732234c46908d6130a67fc50d03da29d266bc26506dd32c61d0859b0b2605ac25e85b298a705cc1d24c258a1234543908447088a20b44584c158592016600d805887e31c6c1f848578a12215a5b5c68f182916b600d816700d516ae2d580670b5926ee38e8f8c929b00844a649b7806a3cf24d9c0331c1126be49f8e0e87df0fbc6e549ab87e6373a4d3c4ed1b49266e3148c24932f025469f498f806a3c3248ac6f31a211e6e0f08e008a4b076c6d8413f8036003c00680111195027600d800d0022003c4b3409b80362daa02cc00f1c4d006e02c899b003632c203ecb831925016e47b875280b3016402d89b680f70e3c64940798d9e2b3a02cc733027e269c6b4809d013601644dd87870e3201763678d5080b3006c4d5873511ce237c5548b9319ae19944d7844100ba149402c865a80bb006c4d5867d131e199410e89ae80b3006c4d58d690cca26bc48a8455027e269c03d807900fa017438d862917b626cc2da85b714ba1aa44248059085914962928d69013a026c39a88e111ce2cb45548b3b132e1e6c38c8cff0d9e314a7f8c6cf19e93ed617e8728980f06bc6034f3183023e9a785cd190b25333635b86b514f9245600d89ab122a19e44db4915803626ac3328914929f100424e4915935e110400d89ab0cfa35a44c78ccd0c96079439e821d129e245447388df166e2aa45378b930cb6197438d871d0c5218b47278e3d0dc23d244644ccd827e269c00d89ab0b7a1cf447388df15523332781c55715d62dc2749c01301dd35a63588524967300fc59c8c7e99d721e45d8464f8c9e2fe266fccdd0e5132fe7bd8882997b17045c54cb581d6329e19c8320985306d44a04b89871e329a4cfc3850ea1262e1bf88f290ef0ecc7b14283850e0a0c11b452580b6337a0efc1df0e5102667da88ba80b732fc00dc0991376016c3bf801a88a718847fe401b88a6016c00d898b00f601e403e8c291d2a19b43438685135e263c4cd8c89115a2c5c43b85650a4a267a43bc05b0cda26bc31086851336114c43b8ffd133d21de229807d00f601e46148e9500b61a1c4c7866d135e3224457882103e61a1443b863300ba33e40628b889853114c04c89bb00b61cac00d898b197a2a144cf856d133614245e98cb488a730a42294cb58cda26ba614c05b01321dfc4dd408d83b6083202dc9b7196a1cf44708ceb1852337c35d86b90d6626cc66389b70e7a23840468b2d0e0a1c2c354863300b61d4c59d8379132e09ac17b820d064502365968b0d0036) (q (ReplayFast.packedGroup 6 0xafc16591830e321dac1e651998a42148c040518b949628b450f8a511b3e114a8c4c431086a00544b7518388e212dc21a517f896e1c62899c06700d20e8a85ec46707ee10c2560d0bd22664614007918322fe45d4560517f8c9245fa560d183217a44cc8c2800f078e146c68c85930b6a0bf415f82cb074e10148c48ac123161a1c8ca5197871e27d28cad1930ec245b448288a9229d464e52589fd13d229446cf919185ca0e3c585518b802e462c8c6518f83fe0a8a8c6c6850e3212dc217518b8e7e36328b7c73b22de237c5a48d9aa313460c85e9133230a003c8bf83c70a3634642c9840503ca16d41d39143a286461e5248a5714a61d845c2901ca30742f48999185001e0b0c165851b230610a421586a91a32164c00783cd057e0b2c3b585d70a0a1c628c2c1a5033a2f026fecdfd1c71460e8ba80852266146c00b801321da054c8b2918180ce459e8b0842ea26742f400b9167226619248bf800f029e06942cb8d19092645728bfc2fd058e45f613281e2a2f70f1c1e4800ea267459c85e8017080a0e842188467226619bc34281a5001e0f1c1d38fe922e216d48a1cb4d228544ce7f482fd074e165c2c9814f06d61c8c007809b05960f1c0f18dab03ca1a14899516d93c2291452387fb18f633ea8b3d0bd22ce19ec8b651798e7a28328bbca71137945d616582c30d5145ce4f48a5114e2295a8b6d0bd22ce11c400b8433074245a4033916d079944ce88e917115fa44ca8b8d14914ad44ce8998a4aa2df229454c8b0511ce1d8439b8a56a2db004c0a98597001e45ae15f82cb0ed61c628b3c017086210b432480670962459c8b4c1a5033a165a8b3c013001e026c0a982c30b321c9c0f1516582ce054a5f6ca5117da287a85ed0bd22c7022404383caa2c311cc2a1515f85ce2e520efc72f03be198a8aec67b085924f649e8734a2b718a432c4d8b947a28244fb8d8b139945665148629144d421e84389dea2af142450051358e6a294a886c5df0b2d42f604482fd221a3d541b590bd0c9219f4332911ea17b005c85e8685085e12c489a51539e8a45548a9911d1152313c31f914ca2ab287c4f48a55149629444e9844116d6087407f90891149454e4828760a2a322a4627914d229f447489b514d948e291450b91478882266a89bc63f16d627e40f989e4a17b44341d38405226e42f42da84e51fd245148a38671169a45228a3d10d217a13947f491370baa137c276851b0112005c202912d00d210bc239866f228d42f68868f5506be44dc0a4836b0a36005c1d384050b26122c24c84e709b610bc03584730cde1a248a68615217a07940ff911d226644a28a6c405228f0e9c2a187870e320b3c8a29149228e452439e88e111be2d6c4538b050ebe45045b5914b9faa27e28a3c0eb228e1cf28a4ca531492293c3fd8b8516d5451e46f88eb160a1e8c8a387fb22461d828a3ca3f16a2273a8a2ca5722871cd45598d9aa2674474899914115fa39de73b8a52a283291c3688a44a26f3d540a4851b010e005c2ef91090916136c217847308ea1a2489b913f8f06185289bc06b0386150c64680b11d6207fc7f3510d8112021c89b910d07a144f652b8cd3145944ee39a8a4ea273295c4fe838f1ed1443633d85df0dde443289bc017074244d68849126a2671d7c48288a916b618fc898c735149144be044911ea213177c3779108a25b0b84895c7870e3144a652b89e91496367c7ba89fca24f022404383d0a15f0874857512586760c72891c5bd1479448632e84411435447e11681e2a23b31c452386291489446e17e9114a23316f452051178b7a28ea88ac7310e51444e18e8323067203c2888c62315f9443e1728a70a21b192417e8017085a12c425b859709de0dac227866103c5442e41288e10e6a2a044e84b6d8e5e2db2884c5930a3610cc21884b708ce13ba237c46f096e10b2883c14902e60dd2882c59d0ab6140c711905f0c2d075e006801103ae440e811889283af004400681770e7223845968b0d02d601940ab8067005a222441b87251fbe0dd41d3826f2206435488285a50032318439c88e1161a311c28488df172629bc59687530e9e2f541c884ad0f662fa43e781d700060fa460280d6a20b12746879072a2070194392817702d60dd413780671fbe0e9c46f8b0511c22cb4008874f0ebe1d8435886cf0b6a1a9c24e875900ce1c8c0a4859507a23f7a880caa7065d43fe86a813f001a3c5c73f88a3106e2224016873511c2239c46f8b2d15522c143a7875316aa35ac6cc86b9051629f287ec06b0926369a87dc2f70d521b046b9905b9fca416a0cdc1a103360dda87cc2c707a102e60cd80b9021543de220850908be21843f34ad995b21d1a87ac2ff06ed40a62909028a1e70ee41dd8a64a1e322fc45950ef84361b5432c50d5801e435267fcacd1caa14cc67f852aa1db146c7aa8d190b3143ae2a380c51d0543a638c82bb051e19f417050e79b4e35cc1d550e587121d5242fc50310bd438e379877ca1c3081419250df8f5201026f1c1331bc53bbe7778352a1bb1f7c09c50db8a8a25fc07750d989361a9a86bc2bf0e314356006801111b5434e27681a50596003a868c7f30f65433e24d9076a19b01ac215853ea197285c60f8a1a96bf00fc39e8b5f02292c9e01f8b26a193157c83e8542a18f080c1904f7780963dda309c04b0252) (ReplayFast.packedGroup 6 0xe8456f8015044614842cd4683802a088c290859b034a1dac3b985df21ae0042111c16b033a054a01dc3a71582088c8b591690c9245d401d8425230a1a0c8fd91df010647c28fdd0b91782098c1af86a91d9b1c2415146838a363b343b987710d061aa2766c51b21722f0413183690d521dbc394403b844645a48ba916b15820e9c01d8ecd034a477c8fd867f083e47928fdcecd034a088c8b4917500762b041d391d50d4e13b400891f18cf247ca766c22322d245ac8e891f4807745ac111803b0ee61dc435386a90b161a0e1b38728807745ac1e4822322d245d43248ac1074e10148148a9b23ea0064041803b007a124c8ea89151d9a1a0c09f8e7f112e1424538893d05c60b940628e9523db3f941915169a3da45a48c2916b23f647fc8ef822315820e9c8f8841d0d0a47928f8c51b09ea47c42cc5201920a47be6278b98a3db45a48c2916b23f647fc8ef851b04462b04202876b0ee6177c2eb8a5d0d4e119c04d8d9709ea2454239813f114618848f788a3074e47b28ffd175044547f63f68baaa3f745a48c2851b22d6088c5609029153642e42c9826309ea47ec35488db0102020c1d386cf0d0a2bcc73f51fb844645ac85c91f984c647de37286a8a2d345ac1118ac1074e0e848b4900123ea47dc353877309da00442da84310d0a478a8fbc2cb14ba02028fac59723e30dac356516ba2d64614111917523e20f4a8f9c00d23c947c68b59185044645d456091f1134e1dac3b985d70d52365c136828f0e3147c68ba8bc11b0a054c032906f0d521b941e9516b844645ac8ba8ac123e606944d3801123e147ce111916b158240a48f8c67b228536162918d850019479e0ce807f0a4616528a1d1d5228610b28b5d16b1582088c8f3918507a62b0411191e7230a45ac28d8a6d00220034451809b007a245409f8621074e10148f587730ed6175c6cb83ab08e647b48f7c68511b947b60088f17001a2bf439a88eb0f461c6434482cf112e07cc74a8bc916a2233a1d5c3ab0d4d47ae28d85930b2a13d48ce9160a2d72b0411191e7230a146c165896f075611cc2388543233a2f048b583cca3d329244fd863f114e442a8f3c3a122d225bc8f391a5134e164a8f3c3a1002210cc8a1c06920ed25be16586a684472b044b79143074e088c212851b21da46e40a883690e521dc433c91e591b616d45a688dc844725bc33c8222a3c331ec3fd4223958225bc324914323c2088a8f1c8dd169a236a8dcca9b2362164a111c6330c92088c8dc83d0a3c3022416182bf23323464800859901020d7c0a484232395477e00684e52003148c80051dd91b6006446c88d719d2232a111d1b9080a0f1c11185df23b73474008800d23b3330c00c4223878e46e41d38405153646c48d385930b2e004473f85070e4e0d7c00c88d90e6a238446f88eb127a2d8453787a3018a0c8c74a82e5071e3d8c469802b0445324617d8c90a393286c4f28a4d2392273a8ebc7fb14120b9c1c28ef3133d1a5634a835099d314246744fed94123fb44eb51d589620fe421651d38b26474625883f922b9473e7768c60a287450c1e651cd941a27ec1738352a3970a8c03551c988823ae28e3ca5714a6287452791c58ff6110463d899a803b007448d5143a2861dcc8dc85df0bae365c3b590d70795470e8ab8c591381470628385210a4646fe00c8cd311b946e60438d1922d146de8db91b90e6e237c5ad8b05237b1d7c7ea8de6a37328ac5068a53149e27ec17385091b9b18a46e687faa36f28b45078a5514a227f452b82e70c52425a8a9c235141d3bde1bd8ef6a2872b048a185210a46466403f83caa28716542c9819d06023462726c7290b2a164c05f91b097a316d48db496f92de146c5e88ac121da05448d885930b6a0d7c1b4814906d646141d3840523720f4474b90f9057e02041fb841d084201ac15191431c9a07943439153041d450e2da81e5228546e628d85930ee21ca28dbc405234146c668c83f9010536c66d889ea9bcf379c4fb4bd192de46145e883d3059646c48dc82bf236d46ee5248a53143a293c80dc6b320353ffe5258a1f1b3e3ffc52851b997a225bc8c283d3011217a48d851af89ea164a233c467235d46de8da90ed233a388a8dac6010c061c628d9ca07149628ec4e58dfd9bfa32b28d8c96f0a36022478551af87ee11328d6c8f9206146066cb87190e8a1e1a5e8c96f0a3643b40ce919d17a2177c3b9876b0bae365c86b8011001a46040a9516786720c7a6cbc471096e14125e8c96f21da06748ce851b0b2612c41fc91668ceb19d43968fd092df2b044b78bd11b2e0e848b491830d0a1a1c21884350a42004403485990b2613b41b4873f23570b8438c4d979b2e0e9c20291a30742101454d85930a4210c446e88d9114619bc8d4c73523372acc5b54d97874245a420291a70022003421888d911461acc6cb8a9911ce1cd43428e7e97a325bc1d08ac1074e0b2c1e382bf233216642c9836917a142f64138bfe97a3460c20285b50e32468439fc73f0e5125be560919b074245a485e83d30742469c202896f17a1469e2ef8593234b1484291808297a344342cc85970022003404d85070e461dcc00c88d91146198c5e88b6a92df0044006896f0865468e2da91a1a28a1d84482890316b62cb439a8a49233f2fdc529519b87422b048cc919b0b2546760599164a337))))) (q (q (q (ReplayFast.packedGroup 6 0x17849045233801a054a902c59d15bd25be4b784052263138447b88a916b6481489852318b2647ac917c0871a31487e4548b5b240b2dac89a5179a2ee2f848c2517794a644466968be497c31acc5b58a9911ce46b48bc496f8cde1cbc37584f5085e10c43be806720f2178467787288d0707cc88844e1a4161d4c5fb8d2c86b7209c5ad873d1b7a2832093cbe113e500ee3418679024e1a0c90f8521007648bc849859d12de45dc1fb83f909c20f4434382bf240a1cfc90b835a89c30f1c90e91e915761384008522f8d0600ec25e922d8d0a10d2913c5d509dd487e341803b097a483290bc2f7243d483633c920ca3470b0c15f82a28d07468c32481270d0614844b7917707ee0fe401d84bd245a168403592170a42166c1b5835f05461c5c913522da346199401d84bd024e1a0c1fc83f70a4225bc8bb8425245a19f420f8649074e16cc0a481750b3647b42da8ae70ec224145ad873d238d48b629083c7243a004426f84fd0b3605ac2d9496f87f21484356917514ba0dac2cd81a512dd47a61e385df0021468e34183f9024e00ec8d19093244600ec8d18405024e1a0c1fc83f70b3a169429e853721261074290917723d21e1c90283d0a3d3148400a83a7078e487400881c302161c5c38984df16da166c346911d06d60d7c15181e5048e081409291e924572f1c57e88f724532f544fa522384c61ab28d1c03b097a10d433781270d060fe41fb9183243a14848d192230b352e7e5cf8cfaa44f42ec15190d70e1248962778010a4470da488a51a3824e1a0c1fc83f72306487420281a5234645d452e86e70021468e1d391a2a43b0f1c1e480110bbe1bbc2774683807612f434191ff8cfa1a2421751fb8b7a28fa8bbc1a523fd45ce526910f13c92b9e4fe82e522e51a0e01d9177024e2b9c32486650b3a1a0c849851b0f0e48141e88731010e053c0d2921d23f548160449204a443228c57e88dc95cf00ec25e842f0cde11c43419177212614f42ce851b024e10143c390d715ce1cc41e881a523fe1ca490e921f85fa083a90ec2630e521aa4384835aa4371ab435484990d9e1d7c86a4ae7a1260bdc7f291ed03ca0a440ff837502a2228c46e88cb10fb188457e468395ce19f4093803b0d0645dc1e48ae70852012c2ce85a5038614f425e864923da0d0c09690930a360e9c43e81270e7a237c53788e1165a0f1c332822d0c922f941bc921f0e5248743b88d970e2e136c90d82a2a43f2f54832521d874e1ca43b3876f21d2078c1ba815111aa0b9454b88ce95cf00ec8bb859d024e16941e481c3078e424c29e8683097a0e9c202842f08ea487414e82910d122b9c17b831f06ea0d1c05c8e3aa43b0f241e383a723da2b9a6bfc5df0df235fa573c66f0d120d0c096921d04c62b9c37286ab0932003474a813f1d02443c46e521da43a21f64fd887d13a1487639a88e1114e453c52289e1221e27d28f6c2f723d9486e1b5859aa2ef00ec5a3cb4715bd0d6e1b3835b05453cb63b387288d0714dc7964127824e0f32180c7312431049e180868300763dac33c81269ed716043b986a6824f0c04341803b0446049c6d2c59d168d092e5068ca313f5049e01d830104461a0c8ba9177085214f429b921b243a0e9c1e58da51ed6065c092824b024d48761809175074e012c7b583431b4a04a290dc03b0602088c8bb90930a7a146c341830122ea192437286a905260c8c39292190795088e2908222a4331ca46c682fb00fd088e00a849b04450c0618083cca42f17542ff85fd21ae00421e9c5a100d50c061e98301034a175c3b585df002248166cb90d687a7481401d91770b3a0f4c1805205807645dc2ce83010bbe365c3b581a521ae0f2a8edc08123b50c0601d8301002a14849025215945248545164ac190f22d6c5604eed945628345298a4f13f61424630862905ce3bb290ac7fb144d484e0ba817706450c0618083cca42303fc4e051f185961dd2180c03b0d0645dc28d91ff0b3a19248f883011b2d47c684985a50a3647fc1e5808905960b0c15f8d190e320a8c2cd8767073e25ec0a951778d0600ec5a3c67b168d442e500915719a53eee3a98df511ed25be27680108d071a0c01d8fbb0b0225bc0d283ca9f773eec1e64ae784c22b9c0074f6ba21628144e08a0d13d60e3c7b5510b86fe1d4c5f28b2d221627ea7ddc03b0d0647c423a8473097a1b9452e84330a36167429e90931c661b9455d866f0d120e9c8ba83cb1b4a065c0ce8125068e01fc061895105c6362e6fa883d11ee362c907873722ee3eec46f520f96762832905cb3b140d37d64138b5b0e6e28344f38df5149d47c625e91f108690f4e0d283d2a1af0b2c86b51f18a3613d4217801504451a0e1e6803b0d06167425e840523e206943b587730bbe365c90590d700224836342842ea417177c3b9876b034a435c904cd1d240f0044007800d11b2228c3598afb1b2947c6341851b007647c400a920587f2088a8f8c6830a3647fc01d84bd085e47c41e541df83be3f42901cbe51492283452986b3235a2a645b542238446166a8ffc087033a47ee68c859aa3e300ec34184710b4a146c044808505960afc68c859b02a603043b3871887a717a404483d2a30b28946618a48a2d722b454c8b1722d3239c560c73518c228aa341c03b097a10d456f918307420e9c202868315821a148d14ac18076) (q (ReplayFast.packedGroup 6 0x20e428d80b50bae164c2eb878310fa1b943bd40bf95de248a05ac8390a3602fc5368d9701de192437286a9016a048c5e0876521d1048e37286a9075649949338dae816b02fc07786e50d52093c41c851b14da0eac214867d00961994324803b080a1ca40d682e30b6a493c04f80b505f602ec006854306860a949028573024636bc0d48157172a28344f38a4f13f608741d4878906b620f25cac73d11c2239c46f88e916c220c45e28a6f17261e7477d8b95124e25844ff89d7140a27ac7688e03184e07bc6898a64972b0dfc85540bf81de20e4214867d0096146c876919d0a86192401d8b950bbe15cc6cb80bf0e4a1d943b680b90e3249cc93a527991ce49de5548c1ca4eb36bc16d9232a4e705a40b2832324e30d0c09140bf8cfa012c332919d0e5233bc05f81650172048c8c0c2e306860be49274b95885219f4332851b21da04bc32485932302346443e8725011208b45ca8daf02a6004c13a90bb06f22f94934ca0d14a628744f38a4f05da18a422083a9183a0d4c41a88baa3a7110460e4839807620e42eb926923a549b60a9806702ca10b423984710c2d474e41c85d723a603ba41cc0ef0076101441c85070e46148c93681d524de1bec1d59198a4df39fc0078cd3003149b62839269080a19ec33285b524da28345298a1d149e110431482ed1a2949b639a88df1726334c935ca2717b62842934c7230359499e9029232a4cb01940a3808104d9498e6ee89a48f4b1e942c951db8bbe476a5cacd19011201940a3827103c646c243ecd1910fa177c3bd483981de192433d86650cfa4754216856f0096164c2cc8d7f00ce12dc2da85df025e48cc6778d110de21ca43b28719059e44cc0e18323024a049c50689e7149e0dfc41c41279c1e1cd447088df11d620c45c987a32386049c1d48b94a1a343440fb5261813a259e6d58966a4bf04044db5259868e2512071d24709260eac354825d01c5491e35382c50d59490e6568a08a4630c3c4fa521983f6078a902c6fb04ba1aa2871c72f21c546063be887d0b25447e18f824506452b7e2848edc92df48c487692470a8521f62738d1881df25bc20280ef0a0e1c9c28d8adf086610c41d080690cde1a2435386ad198e41dc37286e703b6099c43e85d9248521f6367887d227a37d68998323018a37d4506893d140137d653583bd1bea2412709c3bd14e10eae13386a881df0eac4b7840501de12f456f853d2126481421791ff08e219bc709808523021b3c92c85890d4a21f490c911f0e4a01fc0618945020a0d1a88fc2f903fe447a92cd25700fe05342cd85b50346495417d80c2a4af098435651818f0e25ca709c78712e61ba47ed86e7001e224c81188dc92e725cc38c40ef875625bc07791ff0d12019c03484b1086248e42cc8d7f1d6e36740098fdb0d5609b42a1808905ba46d48c04d8b9d6e124c04283011782068c2ec80c324ae44b2180c143029a495c03540ef875625bc5cf866f08ea11cc7098d8b0d9e3adc1d08543191a03bc2da85d906024952077c59502ce02cc688819302561cc490c80ee9b17384c4b78b9f0cde11c423983ab24b2109c6c58542a4b3021421983a100d2164c2ec912c9c2725bc5cf866f1c261b3c3748fdb0dce003c740813f1cfe228c10e8ad89c2725bc5cf83ab08e64964213854323d635fc2da84991c2549661d086a6a4ab08d45068c87141d362e20292590b6a17646c5887d846a28345038db110fa2822559cab315ed384e3548d8b04ce038c12e925c81c701ac13680e30101362e07680e500d638cc46d88931c2623726bfc593248e16625cfc4f50d1a1b8c35343ab92de0eac3728adf12a625bc25e8ee9085e11c46bf803b173e1b9456f90931c6647fc902853d080a06b43bd8725198e1aa42c4825d05220a4c1918e0f24ba01fc06180f7020a49546c583a9141949760068e8120ea39fc74a925b9bd6228a92ace0f0e7a238446f88a714de308c5038db115ee28221d5c3ab0d1211c4239896f0dca495435386a909260e842a192590eca1c6415d9042a4b316548f585ad0166495e719807ea4ab0eac2398689007625bc5cf86e50eee1ca41718cc70d520e840f08543016a493a929c1b506fe0ea47b45251a33a0c8a927c8cb112e224c46e83a914e10eae4b786e5075548ee3c58d669c1f0b947074b9f8cde24b427a8cc692df10144b7923b0a36148c56f84330862460c1d084730cde1a245cf524d947e45e45b84b9f80d2019c92685b5173d49362cb8153010e02140c987010c2e44b2923c19f23392e7e92692471492294c4f38a4f173e2daa923d247249b44745258a0f1b36367c52889e905da229410e8edd15a229bc925c54d0cb548ee4b7923b170b10142da9145249628345248a530d6632b45c28d94a497468439b88e1114e4902924c5091279491e39a88e111be229c582876124830ef49204f6f825a25447b75245949629546cd8a6117ed490e23984710c2949065038c17141548ee91d92050b2648c41d0523f941a292452989e713f6188c3598bcca47b281c5058db10c4618fa917c3ad140d44165e48593245e441291dc96f080a48e43378689228a48dc8b8523989ea10bc25e8592a46f1cec47388df15522c147f68bab077a48d68918b710ff628fa8bcc3ad141545c650683bd22e125be202896f0a3610c4337917892df00ec4b752098bbe) (ReplayFast.packedGroup 6 0x188439a926f11c22bf4286850f161a2cb44a6853302c61d4a8a4cc2b016a460c218803b018240042028689227e4a8c924914522924a9a89ad11d20020bdc0f2820d03b60dbc1bc92490c7e2a6447388f9183e44d28a4c50922914aae2839149a292334c95352a99b3229f2953ca2713b63e34514514987664522924d11d127626a45248a45144a278452588a3148e49248a081c90e6a239c64390971552174405290ef136e266a951cfe923b22372950c14f0bb2165a924ca4924922892615c6790cca30aa8bed17d001d477635392470d9e39fc64390d4985702d401d80c105ee101433d842d00ce01a43b691dd18564a2e8f992831fb6448c39a88e111be2c345828bfb24a130ae80090fd1fd21b3c46e88db190e470461551dd816a0bdc01d80c12002192433d842d00ce1db425b80690cfa1014950928b0b6a17542ec91dd001e09941bb858d22294a2e2c986170a0e06a495180c5251646dc9528735127a239c51389db155233ea951c2f706460de48db92a3254b0ecc8e352a387663da2950d00121fa331c9238fe90d9e1b9c30a924f1cfe236c94fc5b5190d1db6091867b085a12dc32480b5200200ec2028ab70e52164c3b685df0eca476c38c90e9001e0af40f14ab78a0e1c8c8e081ad0bbe163455b926ea27f175c89f529d8dca43f2945ca53127a28a2060c2f709620e847f2864906de2d4c8f681510b5a098c12f91b0816b02d4945851b24f21a1490684f500ce12f494a87410b2616640608d9c9217242c933924d17561b4489152958a3635fc2a14e398e4a1d0c94a829d063d242e482890b1152313c3d18fed1c722dac94c529b89ea35fa94cc3bd22d94a5e3f68acea52b1c943a18320a527146c6bf90ed1a32021c8ce5291948a278c4ab89f6a51f298431d4ecf9d9e2cea946ca6f04954a2e05a927925131a1421852798cf202d2936c323063a0cf407852378e4e166475b8cee9f2f1cac3c08f9681df092c4ed40b581de199405a51d7986a294a7ddcb3b11ee209c1254e6591c22cb48c04df59cca3e9a5d9cbb3167509c650a8a3d17e628fa05ac0ef016a283433e837f07523eea125c21d1a5502d605a80ef04e2092c29e86490cfa1cd44708b2d169e37d48c0c75306fe2f544f54df586460c946d2c2fb230126ce1bf838f13d5092e25e8649080a16cc4d98a2b18c221e447b824b24260be417d88dc9367442c39a88e1161a2cb4651835b24260be417d91d884e302d46d280ee81c726cc32d40b5816a03bc20280e30cf6199433e82710a3646dc8eb92371be9475e8db8df5236e49e4942873d11c2239c46f8b5b165a2aa45828fed24da29344fb83bd23ad49b69368d50a4f346dc39a88e711be2f145548a6f23923fb493689cd01fe37ca936c73511be2c1470651b794ae295452889e9143e2ede3148441176d39365068a5313ce293c3688cfb18f629aa6a8ca0b1c2627925dbd2790e7509c6077867b016a199433e80e3080a49f45db82710e6a238447388df161a2aa45828d5124a109c607180ef0cca19f405a867b24fa2edc138927d176e1cf44738aa91fda0ef48db4bb7941a294c4f38a4f14560bb467d86290a12394a138c0b501c603bc33d86650cfa49f4138842d23aa19248998bb71c9a165c291926ca4fb283c52a8a5113d2344c176821d0c5249f43e34e39941628fc71c89cea50f37d452b4bf38c522fca5f8c6d117e14a162af8bc8a5074a0489d873514a628746748a2aa503238446f8b0d160a1d7492886d118c2289a928cc61145145e63b091790da2472a726c73711be2c145d585b50b2e494439282f91c9946d6062832284e3038c05a80ef0c92021c68c867b0cca19f48da82709aa3354489192429aa330d43688d51210d49fe52b8a5514a21cd431488e724fb2aa45f64271810e34640428405085a01a4138822d24fa01fc0a685970b6a47cc6fa873511ce237c5548b05195a3fb293ec1e30e4e3ada93ac7231d6d47ce689913ca3970eb450451b58a363ada7edd11914ad37d650683bd238d344e2848a2c81c7344c0778df50a360fb405a864901c6365c7ed4d1381de37d428d83ed085602d432492551b2e19f43328085045a495428d8eb70cf61e1c93986cf0e121a948da8bc10b6a344a8dac14d239601fc1cf82f903c53f6e7ed878724e5038e28d83ed1fb61aa41d591b524ea2f0493d854301c641d41d691f2a4f7180c3009272a4eb49946d7825d246546d628d83ed07561aa486a88db01c60aec12e8543236a36bc0a38bc09fb71b3c3748fdb20ea435473f8af114d549ce87486a89a27344c93389051746313c5ad8735143a39a45274d1394ae1cd468988dea4cf29ac5fc8a04a4ab17645e083010326450e38287070c3537d6077867d0cca19ec05a8649080a475421691430d4e1ab466384b70d9e1b9c13381e11d6e493c283913d1bea08d47319254a3970c040a186a52395493e2ec85970326186a855c0e921910fb624c83ec9f571b3c6434e1385da384a154c4990551398e2de8a049a27321c5288a1f0882398a613d0c9068d2e5624c85d50b25061e2ca85990bbe346209dc35706a2061c09d4aef947a2e6450a434580920d14126487d98b2273241cc2ed069d02d609180b485630d5c1a982b104b11e260a1806a86b731844f741238bc2021c01d81ad0e463eac2ca84b11a321b9418040b58076))) (q (ReplayFast.packedGroup 6 0x2d6c68a8daf15521e7469c85150a2609dc32d8e03202a1eca196c32d0cca259e3378671173d1a0e17f872888cf16d48ef8e9521aa47f4740432d860a199405a866f247213d475b80c10ce24004233832d085e01a410882fd0d0613140e485b5094210148a291a112ce27e44d8897d128611bc1e283c3072e0e5453e496792ce251c4c089b513f6292417283c507861acc3118edd14ca145477f49678e6a23844738c87114e2cb45e28efb182e0f1436c893b12ea1ec44fa446f94a6291c4fc846f13c90cb6202832c88cf19bc27a9001080a1cbc88486eb08ce259c904476d89d213b43314683a2fa089c007460384be078a182c51b060a4a2433c83048b1b29444f48a1f07b2274a196c8dd11aa228c44b868311b108fe11f82cc860b163428d832d086210cc25083a10a4602d42028689060a3fa49244305865a163428d80c108621a242838405223a461431f914f114a22b44688b1724a20d6c18292ac8b1b146c196866f086111be0f98d5a865b199428d832d08e6475429185070182101423788dd11aa235c41b88892166110439d88e111ce237c1728bc515522e4c469845f17b6336446c84cb0d4e1b3c7d4446f816a0304324832d08e6146c23791d5089e10b4034806700763fa433e851b0ade47749508727074a35648be92270d9e46dc67a92a4865b199432485230a36141c06084050cf610b48ea806701e6180c2c688dd006e006446a88d7007242cc220873b05ca238447388df161a234c5548b93167a236466c88cf0d4e049436781a90cba0e3c1968f688b1b02d428d91d5085a12dc0348067089e030401d83a525421c9c1b88d590b1a45f430a8705244d180e291851b0a0e10148df851b0cf6475405a84051fd2180c94542718da22fe413846038a3619ec8ea87270ed90c660da89cc824309ac1bb40c1816a00ec17b80c1024212f429e90931fca354c8f64121824202d4060851b0632180c342923909ea2d1c21780691d6e17a404484ed16bd360e4d8897d143629344a189cf13ca40dc8e44c0f876645b25afc68705ee1cfc170918c968f146c17b8c0e8c070304090855d1c4603b428d9285016a0c64342842f096e1e1478c431985ee192421587290e863f9a090c0b50182146c17b803b080a0484239853b063213d42179239200201a425b8603168e2d7c6c1808104de0dbc1bc8db49b07146c75b82f70e522a242b9865f0bd202248968c2b83fa329a5afceb71b062a242f44b4785ee1a345af911d168e07940fe9220968f2d1c3464b5f85ee3fa446e88a31196188457e81e5168f329c2b94ab7990e236a301c0c10a36048423980b50a760c6491c842f096e13d475b82f7080a4a1455b85d70ce22e7c8a292590bae16d430181e5168e0ecc8c34b47876645ba55bc03b0182146c05a812108e614ec18c82f709ea477488a49358b6a2d1a18cc649085647b2090c0b50182146c01d854301da039409083190cca24d427a842f24723adc03484b70ce20bdc3948a890cbe4aac2f4493585ee10142138fe500d60dbc5a9825f04c6096c0a788dd0106481a18cc1210182146c2a180e501da03145e480b50076101449a8ab70962109c2c985b5168e02d4060851b080a00ec5e4854301da039409080c5126a2adc25885930b6a109c024868d1d6e0c647f49109228a31349524ab785ee3f94035836f04be098c46e88a32352236249ac51b05ee1924214842b0cfa36bc7f2827706de097c13188dd11ae00b441b888911ca46e446788cb112e23642da873d0c5200fc5af88e711d22d6c5e28aa90fb6359c84090ef126a0462090c0c10a36150c07280ed018a2f2405a803b02422adc337867109ea10bc91c8eb7096e30ac46e88d7119e225c89ac0ff16bd30ae2ea91350e2a3c6255bc51b0a8604840728bc9156e13d4346804924723adc2da85d506322d1e46e88d7119e232c07f8d3c86330bdc0fe800f04ca089416e836f0632093255bc51b0a86039407682f708e2109c89f8fe500d60dbc131825f11ba23648dc88cb11b616d4702412181ca03b428d82f708563f94035836f04c6097c46e88d9237216d42eb88db190e1b4433288ca81832d1c55b84730862199455b84730862030433c856e81832adc23984310c9202d401d80c120020bdc090874b0ad634ba090c03b016a03048008ab708e610c421680670c9201a42378405185647740908bf191ba235c46588d917e2236a090c2f70ae20484950860324fd0486191812106392fc639a862917e1180e2ea8603057949fe1bc82f70b2e0d940f1821324fe2f9495251dd8bae06b4391859298574a8480082f71fd24a7435688dd0032020c8ee85090b6a24f42cb80c506ca0c8a55bcc2b08621a1461584310cde2ada8a4c8e1161a494289ac2f7001e089c13282cd06ee197c2c68728956f30ac05a9183086200ec06091490d122adc89a52ad96d6298460f52a3949245046435135880a400421984a124923fa4034913525454aae044912ca5473fa49518787080a46148a282f7057a022489684ed255632c215ec00f22fa36b415e8718a547021c042870122592ade615803b016a0304202900108661284218868924923fa488e918305ee44240918ab70b2618fc0f292a28c7f46148b5863ea547003c37882f722fa0af4937c7190eca1ca2924c8dd0032225c4658081114600b4444808300fe) (q (ReplayFast.packedGroup 6 0x52409182bd0bae3adc2ef80111b2e362c1fb8015007610143788f5105b219bc338872f0cc6084c16080b906c62a242b7918500960b8c17b80f3024a18fc5298a1d1456279c4fd8623071e1e7a31fc735187645221b1c67116660fe4290859902921084035863f06c62a2261dc73511c2237c4538a6f182e272c61d89f48c7f317c85d42d99b1616d4202911d05b218fc0f28d19083646146a58a53149e28748458a2a9a971cd48cd8ab69a331bc4035825b1a950b666c586f1083a1084346806b05b21c6468c823e9b17108c035825b0c921bc46a5c2db0e320a8c68cc76506c61ca266bcfe506dd317e90b836e96bf004458fc22b05992b4e1c78de6956f286c5d48ab59452293449ac50917b508fe12d823f054523fe2ea912a857b02ac1fc81230b6a101415e914507664682457c01105c213ca233c2bb08cd13ce26f84ed0e31119e12d82c522fe01aa15ec405083e109433282bc87db321c3ae8a53143a293c182c9050c5247ba091c5211d6e0fb49238010815702ac182812308cd11c661b89e088631cac3bf8d208247048c05a80c1060a02ac2188e1d0b3205246c3920c8863048c0558305016a030401d843123722d7c17e909a8863101470e90011d6e10c42ef847105fa335c007447191b219e4342866d0efe228c46b88cb0f7a1acc22086cf1a2d10c670e85b5080a19e434286870cda10c423882fd0e521d042a180c509e6278c4fb8a451a3207cc45782e5163d13ce27989f513fa27b44fc8de71e7913ce922915109e624146a689e48f371b5453e44f3a23a4544482875d22821b440f98a1b08822b4a238c66d0d0e400446c88db119642bc44b412381560c1409184678b2612c49064123807602d4559846701560c1405a86790d0a13d42cc83650d561b940914467807602d45a380ab02461cac196c77f11fd048e0558679016a1a1427a90010d0e03040418081060a48e475b8466815700ec05a80ab02462acc2da830509e60cb48ff84b12002166446e83650d561b3c3728ab6865b13cc01d80b50156048c559879b065a0c14060868d08e224d2559cfe90b1e048249ac405156612c41d08ab51566163c2da8b3d06ee098c13486a500d605cc1328d8b23bd13ce3cd81230b6a02ac19680b5007610145a3893523fe1a24258900111ba20dc44488cb11ae228c39b88e711be2f145828b931756236c2eb88e5088234f47688b0108be13cc5574c15a53a43f462f90d4968f0bf46a54935865a1e6c09180ab016a030401d8405126a2ad616e8264926b16d42028b470b1e0dc417f82648f3719f4324812301560cb418280b500761e6c33d893505fa09ac6ac81e2926b0fb455a85b5168e12c42c791d506e20dcc17f826300d6364c8558934968f400435388dd1f56236a55ac5b50dca178416e83ab11ba232c44b88d708821cd447388df15522e4c60e871b17b51e6e09180ab060a02d401d867b0f362acc258858f23aa0484559858f0b6a2cf41bb8ab504c6068c03f806b02e6030a59ec2ff06c2237446d8fab0d512ad6559858f06ee098c13486a500d6477c0b98d9324f6150a559c59906ca1ab23cdc30507da02d437285e10bae0b7435483ab1b2e02043cd87290eca49ca090c2fd02410b762f082ff02a239bc8ef4123860a164c25891ff0246030405580b5060a1fc41318595029e164c24c832d0076101416e836f0d52485c76642dd95362ad414e82651b6e36b4007426591ba235445188cb112e1cf40f98ab2824702d405583050fe2098c35486491d9a02ac05a83050b2612642ca814f0fe2098c3548c150c922a6c55a860311ba1cf446f8b0501021aa437288db0766486a055c305016a0b7470e8eb70b6a0cb40918b4705fa072459e803b080a36d43448edd06de099400785d5228a46848dd8735015637d688e873511c2239c46f88e9114e2f145548b050f3a3bec8a6875d0c762bf45b582b90d7600844be8a1b1bea28fa76ecdb523fe01a406080b5060a0b7470e859902920e92055c8e111ce237c5ad8b2d178a2aa45c987511df6453435986bb12fa29344a18a1b147e34f47688bdb1ace02ac3c54df194964ab452a4db582462cf406080b5060a0b7470e8599029216d41968b4705fa447401d84050d1a44a46da836f04be01ac21391852502487c39a88f7233d36d688e91290b6a10141bc92a31aa64ab452942dd865a048c05a8b4705fa2cf488e8305018200ec202923916be1a2412f836f06f20b748944d538e7a2384453911d226e4a8a68cd14f14890b7660792ad08dd08962848df082472d1c59e8305016a00ec0c3814f02461a2427a9109001e1bc4132822505ba0b32091c0b5060a2d1c59e832d018200ec34684710246061c0a482fd080a4824378826506de0e9416d926e824702d417e830500762d7c12f903b02452e7e52992ad14912d1e1968305016a46e42da8e1d2002237446588d9168e02d41828b3d237238748008081080a482259ec32d0c922cf433e8123016a0c1488d42bd8b6a4a0c8f94123816a0c1417e872902462e7c2ef85d70eca365c15e4b9f85fa164c5af8d1904be44ba5afc5930b2a12c40a4806a967b19241968305016a030420291b90b6a387480085991d6e237446a88cb11b2052433e867b112e235c59e8b479c0a236a59ec8dd0c52222441b802d0b6a175c17288e50e7211048ed88e711d2) (ReplayFast.packedGroup 6 0x1d4c47b87c5989e2d6c39e8a4f14ae28748a38a528f3f167484986ad0b123bfc157837305fe2cf447285bd11b51bb6212867d0b3a424c28d84bd04be098c2338fdf02a2237446588d911ca236c2de8e0488cf1a0c76e435b8cf248b218cc2930d590aa61ad80ab097a00ec90682a90efe119a154c0ab06b619e425e8685086a1674849853d0b4a14dc90680150d0e012c33685830076101415483191b1e3d442bfc1250f3d0c662da82af05ee36b492242a981560d6c33c84bd0d0a10d42ce90930a7a14dc343804b241a19b42c085b5080a297453b82a9198e1b3c13185e90346066409283191496287c52889e9141e3ca44e9803f0f890c6693389051212209c5d18c4f0f3a17fc18c857e8bff27fc4ec824b14310c6673483190be515fe7388a0487db4a3446f435b815612f447f83ed0b6605dc0b88175158215fc2c1803b080a0d6c21a866f0d1246148b58be116a6453a1adc015080a192420f867d0cca15bc025835b0bfe0c946c78125068d17fe77685fd97ae46021adc04b0ade16d48f68d8f068604a41ad89fb145631944e8435b8e6a23845868b2d17aa0d6a1f6c0ab097a168403585fd0bfe15fc6ce8ac1080a0b6c38c86cf07da1bb42eb85b5248a1d7458f89028ddb23fc05584bd07da10d4344857f1b3a17fc2fe85a100d60b6c38c86ed058a2b042eb8583007610141578373073236d21f6c0ab097a1684035857f1b3a0b6c2ff85fd0e3219f420f86ed0d9e2b042eb85b507da46da47fcac1015623fc2bf84250b3a424c1fb803b080a2e142ef92091b2e1bc416d87190eca3cf414982cd0426346450684e1075237ec47b4f3d85b644c433182c1054634640f28a5314921384530901c97a327ec5068385173d2e162128b8491ff00ec055858321260abc17b857f084a167429e85a50a6e10745608015080a363c47f92090de20b6c12d8f51059a0dcc109837917a219c46facbe5173d2f46025846f024a30ec4fd8a4913ce1acc60f8f1d11ed23fe2bf803b0156160c25e8fdf0b3a10742128ac107ee005c2da8405228a2f4447f80851bea19c479e4df5a28a46ec6fa8be49e7b1a3411486630d9e321c5298c9b149123fe055859d212617a447f82990f0e13ca47fc4ed09be02ac01d858321260dcc14788fe958315fc0558581080a297415492470d9e004479e85e10b6a47cc3ae8ac112093cf62bf80ab0b02491c15480110bc229dc8498263083a297436785b50dc62ace5598a571b27408c5074ab39756321c4828a1d1dc6293a2bfc0ab007602d455984bd0afe4574219457f897a160c7ef857f2126167477f82af05fe47fc2028edd1b253bfe17e825f06ed364e04092091b253b7621487290cca0bf446588d911ba225c5dbcbb711ad2ace055803b016a16042028ab31dba0bfc35688dd04c6424c8ec4edd897a160c7ef81278afe1ca2055c0ab0a420fe409385929c3f1e149274e1d8aca2f226f8c55d05b137860788944921744744854d9d8baa1764008490b9152313c31d914c915f22bc6ca89f8915f365470f89e48e8b286c4f289f91452207c4e744678e56242a093c0ab07f2048c4578467024e1a14343866d0cf216d42908017002a10143a2843500ce01a489992371b3a08340c3918b24da18fc11a8905115248f23a2c03b01560fe4093812308ce22bc33686870cf210146f085650e8a1d043cf890b8bbe17843bb86f100211e7e485879e9bc3049c055852107f2048c457867912dd22be09386790d0a37c421a8069015614841fc8eb71d9a16640a4812308ce00ec202866d0d0e19e400b85e9011209bc4578de105ee1cfa6f8c0ab024e14841fc8eb71d9a16640a4812308ce19b434386850cf200ec202842100d638742b28df122a9387605583f90a4216640a4842100d6049c75b8ecd0246119c33686870d0a19e401d84051be23872766c5df0862004270ed1551792464a6f8c7590cda1a1c34286790b6a17a46d682f71fca1cfc1b7828f09e536b68a88d8b920a2eaa233c0ab024e119c1fc85210bb21a1433c8d8b231216626c5c55d2529119e05585d90baa0044093878507f214842cc814908ce00ec7cb92470cda19e488e86870d0a16d400b84051b16181c6d6843500d207046f082f7067a0dbc4a28379018a37c460792a70a1214bc43a8b05172623443b083291c6137861d2836f1b6b464c88e82e3181e44dc9538f85114936b63c28405084201ac16d87190d9e07049428fff22a2350a6c5c3f90a4216640a48f970cda17642ea80110f0a1a1c34286790b6a10146c591830c3e1d042b5872905ee45541d991949b171e143368687002e1574210861f00d608ac38b87071aed049e05583f90a42049c2c94d4b9a9628345298a4922321acc7fe4d4b8e6a238446f88a7160a49346a591a1182e445a6a5cc17245d2c9e50d89e5164e273a16cd0a50c2d0af615190bb0e2e186a139c72f214d049e15e85d70bbe02ac29083f91d6e004400b812305b200542cc8d9d00ca09cc0b28de11afe16d401d81271a952f865f091769a97101468c8a0d14a6292435991ad1532365268cc73518bf238458fcb2d09c12ad61d48a06824f1bc400b8649083e1094332867d024e1ddc38a8b1e824f012c2b7812f0e4a0c8c05c83430256049c5069269070a27ea3cfca0f06fe37c231fd1790eb90d8e55a8a1a85b302ac29083f90b32)))) (q (q (ReplayFast.packedGroup 6 0x2d243ae87b18db20edc3d842718e6a237c5c98b0511ce2aa413889b11286286c4f28a3f16e216f422088551a7a2f6c76880e383161c6c28a80e2999b1b743dd4cb1841247b2632c2af212530ee5e08373053a424a60bc0ab0a3600ec2ce8b230a7e151c2af8eb105ee44525f8c6d119cd09c639a88df160a09c25f0c495010509d60348d3e815719ec33e91b7015619ec13a8a4f145628745298fdb19d12e162de88e4967b34cc8744ad395a6293c4f38a5313f61b4494b4b398b3612cc7f28b2796a60dd4161826e92cf293c51589e7143a27ec4e882e5043a2ce23e2c9e5043a2c9a055c0ab153619ec33e803b12ce1f1417b91b7007609d4394864b0a42080c46e42758cfa19ec1d98bd704ea28645268a272276142448888e111be23ac6268b0d160a2d2c3d185d11d521d7c36c89af07224094479427584ea286c4f284410e7629c4473871d24ed1f168db8ad3128e26044da8a4f1456287452989fb238e14241db83b50f8a110447b8ba5122233345344ad38e7a237c5828b5b076646f24b3ca9b0e461c9432585930b2a05244b38209040601ac2478bf092cf0794477847306de0e9c8e3873717ae238447388df16b62c3459b8bc515522c145c99215237a26e44a5898514a229544f48a1f13fa344c89c862915da404c5888bdb14d2110476b81830d6e29f2239c29d074910ce46a88cb11ba443c44b40ab807619f433d859f0b4201ac05583a18412192a055c7c511ee1d4c48291b7076602aa154c29d06e502ae569875e807702d433680b5055200ec055835b8e5e06b2060c5210022053c2cd40ab816a02ac06083a112ce12f4202835b0b3a352c8a243a1874202d405584bd0182167401d90930a7a0d5c20289670ce2451421989e7148227ec3f68bac88671cd447088df114e2cb45828433182e1e7a219d11717550e8606080ab097a02d41adc66f0869030633280b5816a02ac25e835b016a030405584bd0866148400a843508e6460c1d082a91962166c2d08b85167a054c0c987830c392e1605584bd016a03042198521055232c42d083a10b36005421a84732306101459e8153032618746639245166245c259ec0ab097a02d406083a1086614841548cb10b4201ac911840522d646145b586ec8c930e3c4fd40c1815612f405a835b0181107e025927084eb1cd43688b088183030493c83f905522cf4290859b002a02ac0b58153010a02d425e85b300d604bc20f80170c9200ec202867d04be1e0c13a877b0e120a8c1bc8b8497a308748ad4b85966249a259ec0c124f202d420f8405167a29743678b3114ae2ecc5064b3d880a4a1c598d02322151636689858c885b3f9417b926c847f39fc00791d8818302d415480ab097a00ec33c867d0cf608fc8ea842d035a005c1fb8fdf018208ac0b5814f002201ac37882db1aed2c7e10e89da8f3f2f544fc423f816a19ec8ea80ab097a0aa421685210b3605ac03592230c92101411f86cf0f3e293c560ccc3144d1e7e3cf88b315522c348b4479f8dda325450e8cc314211bb65298cc3145115fe8ad9120847f02d405584bd055214842cd816b0b6601ac0a783f7007608fc132801104b60b34151821306f21d4c47b8c4f16b61cf452791d714ad099627e9226847f1c5c16d9224816b0aa401d80b5047e1cac0d6423f816a0aa405584bd0cf2483400a86850d0e012c27a859d212614f42d285370a3600ec202859b047e09946888153032615fa132c04b029e02e40e1812506ae09948aa4357a3da0bdc1488cd684cb303c8a88dad11ee16f45fb8a3e847f02d433c868509ea146c154859b025e02ac25e8687009648342ce90930a7a169429b8a5d14ee491c91186cf0dce093c1498291002234440c98125047e0c8c171826506ae24144818827189e17fc3768b2d08ce482a376c9e314a20ecc7a544678c422e621abd2670f3d09963a988f1160a20bc9338357141d08fe8a99181103a499a05ac46701561bb4849853d0b4a146c154803b080a06b439280b5002a005c1fc841d0b361a3411f8153010a097c13a8265040a0c8c1bc920284cb447434682df080a0e7c5e882a303ca48aa12fc6e514b908fe01d82a908ce02ac25e86ed1dd202d41fc80c12126107434682df0a36166c2029223029e0044378823f06f237d2060c6ef0ef61c4c27740b588ce00ec15481ad0e4a02ac29b84bd0dda1674849853d0b4a101405a80c1085e47fc7ef847502a216240a780b92446070c092826504be0dbc1bc829d173e11bc0f1821318751bb605584250852167401d84670a6e02d432490930a7a169415484bd035a19f43928fdf009602e40a8814f03860494376825f03c60dbc109837916621cf45278a1d13ce2744220875301fe42244784ab38c52196a376c89711ae237446588cf043a1ce422080ff2112237a233c0ab08ce1674849853d097a1014376841d1566447492291bb0e6a238447388df165a2aa458284e10e9e45343598afd147e07945fc8bd523da379a559c3f914ba488c3678ab31fb61cec47088df165a2c1493388ff8ea61e7e1bf8a0e8ddb02ac233859d2126146c15484bd0076101405a80c123fe1bb4922879f02a2099417e825f06de0de45cf8d530e7a445c47088a7229d1e7e2cd8eff055e0bfc8d846eda126098c3cf44678156146c01d84290cfa109405a86ed0f3e119c392836f06f2) (q (ReplayFast.packedGroup 6 0xd968ef8a9a8417125410542018076192c05c820304120bdc01c867b015608047f284730e26130c1b2837704de466439487650b290d967f2848b040605440a7836508d511ce055847306ee09bc59e9199095e1662239c151029e0d9424a846b8cf619f4115820b0de20204166848f0e2e3c12105c011027e39fc7408bb711b1080617b8b2706de05440a4826f092a01ac8cc8081091e34fa05cc03b0c96079401c867b0cfa02ac47780b90416004c17e820109ba11cc0a4910706ee1d9c3b583c90e522f041a185070216184c4b385870e6a23844738b0d155211ac31488d309f70b944f691d313a91376105801311de13741e3835f08660b8488686ef09b61c6226ec2fd06ee0524239420185fa00ec27d836f06ea1c4c3b381490e5201ac2c884c2817319f447781e50cf602ac14b829d0402354c115849508660aa46ce80b9033e1da41668b5f1d2a34741c78c1488670e9c1e383c9086512565f091a6886704fc73f8dad1d0102e64778d5305520dbc6ce819f0e4a16d42798d210eee04fc73f80110d9e1cec80788d680bf177c82940398cf619f4055803b0c96137421982f70412080c849849506f20c6c18b857f00be1d9c1e383c90e52141c29085232166469446b8039112e184c1ec8f7080bf0bdc1bb80b90c262f9452789e7143a28ac02f89d08b0f1f14526457f85ee0d9413791990e521d9459c449585ee2c9c0a885870b121ca43b3836f04de022469f808088671e0c33e88ef0866082c84982fd1b120dd41b785871e5910ce33e88ef0f060a7410082751bea354c28d83a70ece1dac1e383c908661ca40088369092a166a26ec03b0c9619f40558abd09ba08241018e0506f23f9425c8b3d0ea623dc627857f078e0f2417087ad0dde1c622bfc57f0155137633e80ab11de1374105909307a637ea26ec67d11de02ac14b829d040213745a18df51aa60f1c1e48e7e957b00ec325867d015636d410482031c0a3f9425c84b3167a1cd44738aa90afe0f1c1e482e10e321b3c55e86ef243a04fc00688d917a2225a2bfc2f70cf619f41bb81510b06053c3bd86cf0de21bbc740813f043a15fa702c2f7164e05242c1858700d61ca425c8e05078e1dbc8d54e0586de1dec378826e9b6b19f405588ef1b6a137410590931bf7362427dc2fd06ea0dbc0a483c722f601ac17086ef09f61c6226ec67d11de02ac14b829d040209d46a98df5074e0f1c1e4843300221bbc24a871909ba37ba6fac8ef0552160c6ce4db58cfa23bc2eb83d3052e0a746a98d9d074e0f1c1e48b431d0204fc6d6d10f1d2936761b787250359365e33e870511de1aa26bbc52322292d2658292351691354e17f901e9a7f11442014b5f84160a5c47782a9029e2d7a688d175034a1eb2674c8ab0ebd30ee8498546982b356c46a4ae782a22a6c15783710b36424c1e9817708ef12cc2d9412787a6038e30d84770c3102ae01d867d0156038c13887b121aa30ec13887b121aa053c093812119d1049e1d38ae681c702ac3d882710cfa00ec0718c150f5a053c0d281211a220bdc5a982af024d34460d28ce98c960aa647782a90415305607180ab0cfa00ec67482f70c9608241018c151aea049e1cd8fe521fa124c38384c30e62049a60ac5b50f6209c4008800d23ca0e9c39a88df160a30540a4839b16a533a64ad86a903371b3c94f40e381561ec4138867b0cfa00ec07187ad033630ee17b864b040630ea0cdc2710f621eb4325814f03ca23bc53b86ad19d2124c105806b1a220bf409091072172066c0cb841f12cd34464778ce9041601ac17e817706e933a614e820106ea0bfc46e47ad801a39fa071c0ab0cf619f401d80e30c96082410182f70f5a30ee88a85210a4601fa3d6c7b105ee09c409f8011001a222444b88d7005a110439a88e111ce237c5868bc5160a2e4c42a8ce90a0e146c5ed9027187600642de86cf0dba3b5c78b86a721fa1e641e98591073621cc3d68463007e3dc40df80e702f133a600887290fe20f4c0eb8f170b7a3052671c50919b1038e05587b104e219ec33e803b01c52c261d386cf1611038e39a80e30c9530ee4738aa91d0d038e4738aa911de29dc35486ad0d9e2c241d38ce301c6053c393837681c7124c4778ce3029e038c2ca8c3b1d4216ca671c13f001e003444b8e8911ad1ec63748f5a87a7167c1e9427189321b9c35340e3829e0aa483340ab815619ec33e91b6815702ac2da867b0cfa00ec3d88ce30b6a344428d80e3135a25e449f89e314321cd447088df11d22cb4582879d19d228f4138830499d3146c2ce928519d2151a688c3030b6a038c4d68979149a289c89d88e111be2c345968b0517261d743b08e3103163f3c3e58d11021a34fa6a5c6b71e9934fe623875302c634ce05080d69a23142443e47b1815616d433d867d0f62338e5278a1d14a61b446718c948f6316d439a80e311c2237c4d68979127e29344fb8b2d160a1d743d8876099d3031489a89cc99cf167429f40e38e6a239c46f8aa9160a2e4c3ae876117161b444d889431436279476884411a7a038c5ed4c17872a1d4a138c7610eba0ae484987530be609dc79840ab8cf619f48db8c170156146c33d867d007609c466bc3050742424a182c53f0a8e03ac2b9427184e2293c50e8a5314821b441828bf884e31cd447088df165a2c1413889ad12f224fc52689f72246) (ReplayFast.packedGroup 6 0xc048b24c6991ce2aa410d86210ca223844538b7d165a1fbc59d8c851409306e5ad83b301561a341cb80530b6a04743af86cf183636d48148c69217238cc7ea88d49b6b41648494c1b8b6a3f9417b8541205231a485c8e3317091506849826318361aaa08ec51b0ab616745918faf05b22e54814870b0e0a05940c9803b023a07041d5854101be00f2029c053189936b60068e809877132432b4c1b8b120dd2560c49309fe130a4acce2b1bd9247e059832290a744b438c82bb0d55203e7f282f705570dc41b781491aa1060e2de89de82c31d7c36e8a650f7629ec40782d71f45043e474879d11c2229c0da8a790bf212a484a405380a602ac3468455030626b44bc893f13c6289c39a88e111ce237c474810f161a2cb459b8b050f3a28f43a785c10b861d4c35c86bb02c2214c71e875f05560ad411b485383d218e42998cd302c6306a0b0c979135a1eec0b089ae82231b0401d8d3e821f17b422a88e1165a3d3c513891111d61e8c46f8b0511ce2cdc586893f12f226b42e785d10a12247c53d8ced0fd6214c16983b507c61d7c0db82b704760444087893d1ba2430248fca27082a2b020c1c0531876276c4c68959123e1cdc46f8b0511ce2aa46cc88eb0f4623843f78b2d12223d3c02a87b714f62d5440a8a6505ae060c1f1416190da05846cec4f70bf132162e085c314ca244453d4c3b8e6a014c4738b371aee30ea10dc21b0dba1d1a476c8eb0f46238445388ec987730ec6424d778126023c10e823a987723844538e9d00aa18844738aa911be29bc61d4d5184c601aa69fc6c10926167c2614c8591c21fbc46f8b0511ce2aa46cc88a71d3a2df43108c8511be2c145aa899d11ce2aa432885d114ca29ec673c8e1165a2442642c62111ce2aa469f47ef965a3f2a328c0350066196a02ac62111c2229c64388df160a239c5548d9916fa2cb4586875b0e8e195c01984d519d9014e055868d148a278439a88df160a28944ba89a91276238447388df161a2cb45548a6f19ce1c6c7248053147617042e1874f0ea614ac2968a65051612b482e40539c9218b4315871b00aa014c26c8c8480ab1c740c7818d0ebe194419b40538bda28944ba89a9127611543df87b51aa221343c887ef00a6015420c893d01923fd2673c93b135225d45128ce70ebe1b745aa88eb0f4623846a882d585aa40ba6a8cb2d161a28944ba89a9127633b48c28d45895a1d3a673c8e715522384586875b031e17bc32c86570436263c72289b7108e02946234c8589aa3a1a1cbc3971899308e28d855b19cd2f462028c8501691d26148808c88f324443a4439788f229340558a47072e44745e8868c91db40944764bd18e6a238446f8b0513ca308c2da91fb0a362f4269fc75b186d308e4538a29190e239c5548d991d3a2cb4586894312fa26c46118b5519db17445328cd514f530ee10e8c3a984728a44538e9d165a2c346118cd59f3a1d4a643c4150d7218ea61dc65b0a9e0cd2611ca29128626c43ad86571e1e10543764479815611e48058a44982b238c4704be1914e2cb434e4bd18ab61674882853e976f064c0b281c088f31cf446f8b0517f50e5e0558479072d0f162ce8fae872f27944fc873711ce2aa447088a7148e44747ba86bb149a250c4be89b108de45cc1cb8c37078a1b6c70844798e7a2384453847913c627dc5228baf83e6407223cc73d11ce2aa4470911d0da2238c238411d8a362c8c281855b0b3a3ebc16c870b0326059401d81c108f204742a04b5f94121b445054b4381ca3f0a587ca6b1401029e176915f184606140538aa695a7021c2ec8d1a957b158c52c4aa38c56195a52cc51b14b1267e0b5859a8c2723845968b5b070a267c3588aa2817f110466a8d44815702ac38986130d7e02fc55e864b0412080c83b849b218a35dc46d4abd941e1afc38989fd05ce0e143258a5713fa07947bc40bf8c261afc0558713017e192c104820320ee126c5698abd11b92b4e38980bf0c261afc32582090156080c33e907709362b4c3988b431c26225c2918b0e968742cc58788ca967b146c0768c3a9673051c2ca4ad391262af629182fb222902fe05586130d7e19ec33e80bf157a2872230c79910e6118255eca0d13f60b9c1c289e7149e08741de8dbd104a20a44188aa906a2093c35486cf08821972551c833120a0d443af824f19d902fe05586130d7e19f438980be92cf0e1417383508f8b1efc3b4c62d1e910f0e10d8bae817f1cf446f8b05078602fc50443c38f8a29aa05fce0f0e7a23845b080bf11be29bc4738aa912c226544eb89eb043a29c419983c30ed21f16367895b0d511da664386590bde19744c7862b0f1a0284551831088c3118423184a909f1184e33d867d0c2646da38bc51b0b3a4a12309c0ab0cfa393439a88e111ce237c5ad8b2d15522c147f686130e2e293417683bd06fe3bcc3a8471799f63542389c6450169184e4f18e0d13c9161e09791cc8aff0dd435190010b321c9c290837506e209ac1d391e289f71fc42cb872708d71a8c1ba40ab81561afc33e867b0d9211ac5c344dd8766295a235c1490d6211ac7f28b53074e31448e34473a1262f02235c6b115a6295c3d789fc841711045ed865b0a122c7a100c3c9078e003421940b98e762f9c47389f713aa2aa427d8a70807300e433d867d015600ec32580b9040608041e383c90416))) (q (ReplayFast.packedGroup 6 0x194446f8b051b3223844538b7d178a2c343a786b908263bec48fcced00aa2d522d9cb3b13fd15fe17d891e89f72cec449430b99760c2a1a2c14907a613ec0b7861a861702ac18580530e6a0d147be89f48973124c7f443458b6a060c88b430b8b6a014c344830b097237ec08e834517ce27da1a2c5b51bf6098c56c85b51bf6047416f826300d209dc28d8e130afe054417f8ae71aa6166c14e84990f0e141486b8e3d01be08bc1a2457f91ca23540168837111217042e1873511c2239c46f8b2d0fde2aa458285299ade4aa225cc51b0b6a384c2ce8b23172a2a6c3f8814f023a37dc5f388d48617014c344873511c2229c5868b2d0972286451384130ea614ac2998379018a14a40f2830b205a27da25cc0530d1202ac2da857f0e6a23844538b0d165a239c5548b0911be2c1470984b90b661fc45c2826b1d0d2e1639386a90d5a1b3c2c8875f074e0dda2d9c73511ce2aa4310865111c2229c5be88df160a2cb458685b51c262e1413582691d0e39fc2d984930b36054446a801911ca235c44485c10b86315c6cc8f1303da392a743c5231eb139fe0ba81490b3612647ac8e3d85fe2b9c826800c970b16d47098b851c7a16ca5c2c157029205dc75083751aa60e9c17e82710f6201fc87f44b980a61a242da857f0e6a23844538b0d165a239c5548b091c2612e454d8e4504d62e12709c49b04e21ec406044b980a61a242bf873511ce2aa447088a70b6a2c345968b0909721c2412182491c26393603390fc9c2701ac7f28175064934c6836806a8973014c344857f0e6a239c55488e1114e16d45868b2d1612391413584b90a4634c400c44b984d209ac2bf878700a61a2439a88e71552188432888e1114e2df42da8b0d165a2c2472684930972166c38c86e71c2539360358e4d0292166a698c5231a624702726c4990d4a14148954e459a7e38f624986ac9c2705440a78f171112306a69fc2f720b601aa584c275023a40a454d8b091432289c4fb84130a561d4c7e285329613098c7ac82fd1c66486436790508aff00ec2da80530d1213fc69f87350afe0f4c03590291536052458488ca8aff289c50c841305be098c53b873511c22c34295871b0afd34fe01d84ff0b6a014c3448621030634fc1e9806b20522a6c3f881490a0e1cd447088e711be229c5868b2d15522c145be86511612235444480191e261fbc6cc8b4b19d92c26135812116121aa269fc62105be34fa56cc1fb05fa38cc0f186cf04262b626fbc7b1001d34fe1318a771a7d16162c292229a7f15fc2facbe713dd15fe05782a31aa607940fd8c5711ad060e01d818309ff140469f41838306090c1248fe6823b0e6416f811c83070bdc4078fe5023a01ac1e9814920520dd413582c323ce0f4208ec263040a0a8a029c053023a293c0c189e6823b014c6fb8053023a1c2c35889e701562924527868d0d8635cc36084ff18d246444fd44ff81561a345278a4913ce384c0ab86b10c4226d44c0894708aa28ac27f8a410e9e298c1cb88f711e223ec53d8c4f160a1e74437821b171617d227fc0ab0d1a293c52489e71c2605241e9857f13f607cc1cb864909fd15fe17b8fe50afd384e0a481570d6218844da8981128e16d42398a2b1c2629042e085c30e9e298c1cb88f714f6313c10d8a649c2705241e9812702de13ea708c86f1a210476029811d1bed38363688c9a9bef02ac52489e7149e3e345294db785ca1f2253ac85321b22372429c2fd1b6d17d653284f7030217d208ec11d0156014c03e44ff945618844da8981128e142427f86211faa206c7d98f150f920c4c20682eb14e9162617f8ae680fb279c52489fb03e6192403e44ff990e29843a94479876a11e208ec053015600ec5248a4f0c42279c4da8981128e1a3422a811d157a308c4e88a410b12283427f8cad120a240c48488a9189e2cb43ce8e9d043638ac62a8fcb00ae29ec439885298ab1b6c223865690a7299427b8c548b1323b440783a709fe1d84484879d1846290455e8c8113a113fe6118fda823b014c0558a49149e1a3451589e70b1204746fb8a0c823b279c1cb862108aa0bdc08e8a4114c638344078069092613fc42986cf0dce1ba43ae87ad1206053c5968fb690a71e1c4294e0d936a26044a383a70ec224144818909189e2cb43ce821b1222015c53d88731a221b6c3054d1194ca13dc0d785f4823b140c088880f023a175468845898b1213fc0888fda9c0b3fa40a888dc8b1316247ed4a638d72298c64345898b6a04740c143979d3a29847a741839f76283208ecfe5101e0bdc08e8a9b205247d446e849904d61ec41ba814f1cfd04761e9826314ee354c1ba88dd0b123fa2029c0ab0d1a0e5c029811d03061ac43618d7318d21ebc4fa4dfba12642e20c1c0ab023a060c6facbe713e9060e08e80ab072e014c0c1868d11da1cd446f8b05222e1d841d3880f195a281a634d0930a362cf40769160823b04746264afb967a01aa0c1c03b0156308c346411d81561a341cb805311da16d408e8183224523b6360849309fe109c2d184c283070e5c02985b503061b0c84984730b5a2bec3108bd11f85060e055868d072e014c2da811d11da060a60dc8e111ce237c59687ef15522c147a78d99190923b6578873501561a341cb80530b6a047460d83b311d61e8c4768c691bdb024404983e29ba32f048148b431f86) (q (ReplayFast.packedGroup 6 0x24145d18934861330c438d8ea884fb35bc0f68be91c2e2344119c3090a5d060e30989588223140408840558156014c34480551492060c5298a4f0da2287447188b31929060e02a80ab1492293c310818313f60b9426e8fd5217a152c3e441838306146c2da80530d1202ac11990932052164c91c849315f508ce02a80530b6a060c11980ab0d862e547ed4233823a37ea0c1c05501562924527862100a61a2450e8a2b0826060c11989fb04fa3c4c35d928e84fb251c4c089b5141a0b9c310827d11ee22a443c87c918622b34287850d03da1e443d980d51c6d09f66518a0c846701540c18a0d1456014c3448a1d0156292452789b51302251c2da82310aea0c0c1198a410a5201542ba8053046202ac4a38981136a293c5248689143a28ac0c18a0d060608cc52085b506aa306c13e42338826188453184530d7613fc18588f711e222a443c8c4f105e08ca27fc4130c42241448188a910f2313c418823284fb00ec1e9827c86ab01540c18277060628340298689143a02ac5248a2b0826293c31089b51302251c1188575241e23dc47888a910f2313c4178c3104672b342958f5f0a1a072c0e687470eb613641aa81890465060e02a8a2b00a61a2450e80ab1492293c4da8981128e16d40c189fb0e2e290427f85298e161c3436181fb1ae513fe29484fe8e2f104c31085c10b86298c22987170d7623dc454887919fd1c5e3108f131ade2fa43dd86dd0e2e22cc4818d488e2f104c4538b0d19fd13fe709803b09fe0f4c0358a9b02922374090826b1c96065c8a186a88a5327ec0298689143a02ac5248413149e18844da8981128e09dc5ea88f7115221e46188cfe8307015451580530d1228740558a49149e060c35884528307014c02a8182823b1b0c08e430b8b82170c715895917d233343af427d89fe01ac2948b3911b9060e2da81831fb50586702859a80ab02ac02986890aea015488e8161135229148a08a17148e1cd447088e711be22fc5548b05186a266c3fd82b509aa263c21d880510ca2ff41de82570d6e09f4479416186160154055805302c21cd21c4c399040a0bdc18e4161a23a23844538bd10712058460a8a8682c3238447188e1165a282c0b086138d762f2a0b0c8df160a239c55488e1165a26c44be8943149a282c3f78d9902c2184c2e085c31c5629f20b0c2310e2e16747e180c502c10e2647088e30712424c54388e1165a08c47e180c501d63d3c0b0438991c2238c1c48a8791c2247e596879e871301a413b88e1165a08c410291ed018a03ac5fb816191d61e8c47487db11be2c1447089b112fa250c52683b3139e1fbc5aa8161031a2a1a185c0550156014c344830b148a450450b8bf3148d0c2e02a80ab223a014c344873507120c2a309cc15147d0e2660a88e1114e321c46f8b0511ce2aa45968b0d136225f44a18a4d1436366462b8bdd0512247a185cc151451015665d805483f70f4c7444055861616d405581fb183601541c4851b212633b42394389861602ac02a8a070e6a184c1c489f48c27015418581fb183616d402980ab0c26445a676c593092601ac0a181471c96228a309c03b09fe0f4c03585291672228a294c6891d0d01560fd803b0b6a072402a42338e3e143c7af81cb039a1d1c3ad86dd06b20d443da815d1ccd072628d909308e6164c24985ad1f85015639a830b03f6014c34488e111ce237c5968aa9160a072402a87530e9e0a2c2944055983600ec2da84ff07a601ac59c815711be2c144738aa911c20154119838985ce0ef43094233965a2c3445389f713da27bc4c8892312ba33b202ac8df160a239c55488e1165a28044f5892712c2265450488931e261fbc6cc8e4b17d201540bd8b550f7507260fd830b0b6a014c73f83890392148c2ca8593028e08ca0e4c6890606238460d82310b7a0722725c2711c96003a0e4c8a7147a285449b8a2312e22394310841303922f7456686bb1ebe334a1c4c053061607ec4708b2d183616d41c4875305f60de476e849300d63b5e0ba8ed724253b7617d85230b3602cc88f4ed7848a0c7a660c1e51981306e00b90ce87130c2c4708b2d0ea6014c34481fb1cfe1d3c60d83890d720a2c1bc8ed70b82170c76e81fd05f2484c17c81fd22253b7646f8b0511ce2aa4465802d111220dc9544ed7942a24dc51189a512e223942098be90392385c6694c1b940a249c4b089951836282273fc03b0b6a13fc1e9806b1cfe2ce62918b389cff16d41e99029007613fc03586891cfe3a1e74387050e0e3a2630a861b037e15c2743c27105f207f434483ab03760b642b880e7194d39fe46f8b0511ce2aa44708b2d161a229c00c88cb005a235c444883719db104c31087ef1b32173c57e9095051233b2725c6e9075507ee18580ab03f6324639a88e1165a482a56cc51b060907ee05585b506162b645ca827700a607ec39a88e111ce237c5968aa9160a14a63a9874f0d7232442e085c30a52328c1c489f71322248c4ae92a88a53249c2944c91940a328c4f9452993d625844ca8529141107ee102873511c22cb45a78c910a360b7c01d868903f6126c201827108a12e5628d80690b3a2c8c8149255233a41fa0fdcb4f09f607ec13082a2970b14244f74ad997ae2b62584c49b11e92b660298689061609dc5738ad90e692b9e59d8a0895b32b6459d8a0095b316cc4738aa90c42) (ReplayFast.packedGroup 6 0x3841364ac180ca306c073826d05f230aa136c06504da499427d919905f6165406185b501ee38c42ab8ee1144d023602986e50d5208fc2bf8065183602346bd873511c22cb4560801305f20d1c6974ac189f60bec5604d7b8d1a11542bf806500a61b94354823f1836019c23b812701ce36ec72585e103720c040bc859506f21c8c0d68737074e237c5378da50e6e238459688eb0f4623a43ce88df1726239c5548b37161a229c5988ae724161d5c31c86210d7635ea6ddc0e700ca09b493291990102165417d85b5018603dc39a88df14de2e4c7188da5944e03be0778a009583038492c457f847e11dc0298ac10e6a2384596929d0dca38cc10282710d521a9c90282930afd2b0602986e5007611dc3468ac100d638cc11f873511c22cb413886a90d4e481414982910aff126c27d85230afe00342f0859499ff1c8c3b88cff0b2935ee2848ed5168a2b9c9058d9d15da321c6f68b3b1f3e0fb458889d6847f11dc02986e505ee35ec033815700ca05244078d3f1cde0e9c1e486a704d60d9424c849b0032232c01688371112228c39a862111c2239c46f823f165a2aa45378b930a1210542068f4f15da1ecc4dd88b09af7014c94e811d08ee00ec3468ac100d6014c372826321f52bfe1e4917b0022003400c4477824e09d402986e508ee1a346bd8c1b15fe05dc3548da505f23b5a6d2c17704da020417d8ed69af70bdc57f81771dad11de344812700a611dc6bd4d9d967628126bdc27518361b9457f817502ee349c354808d1b4a0c8a6a4c20d24252bfe13a929c88ef1a24093827508ee0bdc029921325392a466ee8aff1d3a2bb475241fb8ed642642cd412780a61b942eb878302223ec4548870d1ae61b0c2d081fb024e05942ca4a918f061b942eb87750e4a3ec43bd907322ea1aa424d8cff0b2a0f4c54882631a23408c5004cff86020dac1e54a9187a60a4c1488a91064533b66bf8fc2907f20fc3fd4c3b84c6354a5fec0e91c452fb60a48d7b1a7d2c6e7e38445154e0cca47fc8f51bf520468419092827709ac0f140ab82da05bc18f405b843e1e2a029c05314ae1cd44708b2d11fe014c0558a4b027616d402d8689143e204452b8a430e6a23845288621114e2f4446f8b9311ce2aa45b08b2d16b626144a589b9163627f41c78f1317da2f6c768802b0a2a48ea5c7c7191d361aaa58dca4b0b6a1a2450f8a570e6a2384474879d0c42229c6188b1b0a360c14849811d171d2c6e5968b0d14ae290c4a589b9145a3ad42098f7b0f423d3c3d9913d0a661f3c287c50f01ad263e3698aae9023016c029813b0d12287c5288a570b6a02ac5258621102234f439a88e111be229c5c98bd117b6141c38f8d13131e27f41c790ea931f4a14795405b80a6263c5078bfd06fe016a4c7c0ab0d1a115402989e9027616d45258a510c42295c5fe873b113e23dc47088e7114e2aa45e88e9d131e290c58d87a113a62af45cacbd513f92c6e2da8621129626e45168c871d6a17c453d886f09ee133461d498f94ae1cec46f8b9311c2308c2ea85d921aa27a42da8a2d1a2638c42a88445163604445ca8fe5131d2e567bd89fc9637292c31088a7190e26144a589b91b3e244442380a91291263e17b811104d20dd469f858f0292263a408c5d50bb243542c085a107a6263c5c747098ac62f2225cc6c1097111de10681db1c890fb65f48a7b0f7621bc0d78d9c856329ec58a886f0b7e344209dcbfd11ee2d3c09d427d85fa180a0e4c6b10ead04ee5fe88f7107a20cc02980ab149629443108a57129626e423b8ced141e0dfc8188c1f0d62367c35c86bb0276149c5e0812f0392290c7158be90f6629ec40187cf102209f44fe8e2105ce3a0c58d8e79056109f628d859309262f04814803b1ba21c243528fc3168616b48c788da839300ec5ca81c8827702ac0298a4b17fa23dc50790310d761ae41bf883314a2188452b8985129626e42ba8a2d12222fa43d987df0fe60fb43468a1f0462104c62b873511c2237c586813b04fa07da09dc00105e6073409d43ed8d1227a41f6873a99db02ac0298a4b14a218845fe88f708ee33b40558053171d33b654d902911b609ac17e8b4706ea06740a48d731c9511de5258a57171e2cec23b8a0e97fb014c5e38a56971f295c6cf8c5088ef11dc3588d7302ea1cd44708f7b187e27f40f2902c88ef2ff470984771c9633b446d8499234a2e3a23bc14f08ee11cc1318d5306ea0bf446d4477829e1cd44708f7b13fa0bdc5a98375034209ac46d85230186166c0ba847699db392c86a88db04d2354a5fec5a107a635cc5fe82631c261b9c3748d5321aa236c0a78ccd85fa0dd25fec2631c2638cc6a988da85770aec38c4bf585860dc25f9c2e711a12f7650e859d0a36292452786210b2611ec34d90f119292f2e0628c469673096c1b74afb8a06038c30a81930ad20702543c0111e2d263e6b986e91b750b5e53d881114ca0b5c5fa4959836a035a46ec5bd1429201604a80910bf11d6e7068a1a8e8f0a1c3a844ff8882424c13b8cad120a240c4848ba3189e2cb43ce8e690aae1d4c2f986dd02fe3e9a02ac8a7165a30c40c1405380a61a2427f8a1d149e02ac22080551492188467989b5128e14a448287179746313c5ba8ed1155e155a294c4dd0ec11436557865a89ff2bc402a8baa88c70254047844108c50d562208db28617)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dac50b45838b063192286ca17173211047688d3d0da614323d2c015093d103e029878303ae012488e840f08aa1a2446787a50e6a238447388df11d22cb459b8aa917261e744728c15127626a44ba8a4513c2289451d847121de087428487530e9e393c141891111db1ad41f648e591d21e7446f8b9314de239c55488e1165a229c88e8a47149a26c44a18a3f1452279464385091d3a0874548865b0a9e0cd448883af1e1d1e9617b86890e1600ec3c18735157a23844748347114e2cb43ed88e5018a0aac34e87a491cb3f0c4a2832103fe424a467c40f0d120124467873d11c22cb44719228919f27e41c7846e881f014c385803b0f06012488e840f0ee22b6439a88e111ce237c5868b2d1552233c5fb88cb9726291450b8a2508821424671879b8cb60cac468477180921dc439a440f80a61e0c024911d11961cd447088e711be2c345968aa91726233c5fb893b135225d45228a17144a28ec8c2876b0ea624442078b990b7e16ec3a7828b0f35235610f832e919f291c5148a1b08264942465c68d00a61e0c0eb80492126168c39a88e111d22cb43ed8771040a0e248f68339018a0aac5fb87a5947630a44e5477191c22cb43cf8c1524511dae522893514491d9650889ed0c0b14245f9457f941227fc8ab8bda8a83021c04486ef07961dea27dd23300223122071c5030bae038c89f856909f61c8c2ca816515f513ee02f860500ce059468d447785da0d4a235c9e10496281a18aca3f0f42273a16fc50918890b7612589e0855728fc61489ce83af012468c408d8b4a0aaa024c08d0d8635cc386870b00a6075c02485d706890126029808d0e16075c6b9814906021b9436186b100920b7439a88e1165a0b7c2ef85e118950c0673787251a410b7e7d887750fe2166c3928d8908d50b760468d7303ae052402986e50d861ac4024851b0b4a37ec53685990bc20b7424d8993078e214c04042ab8a3616540a191eb024d09d600690751d2a496c74041278a3616548ce8546811b049c02480530dca09d40eb808d0d120aac091822f0b6a17842eb82dd1c961cd446b888911aa2394465802d114620dc47088df11d20e3c1728621114e2d845c9879d061a3a0c5658c311da207b475a8e7b14e50aae372859d2126168c10082df0e3109d602485fd00a61e0c09380490dca023434482750b6a1784725873511c2239c46f88e916b62cb45b08aa917261e749318db505ba048c46b88d511ca232c01688a3106e11045ed838f05ca3c4c3108ed10cb6145418681cb247509d6372822fa0b237ea046c1270a360124029873d011a238484987f116c20b7409185e11c9623544518897071e0c02100c2010bbe1412107c067045d080637287750ef641cc1388e74824f049c0ebc0490bf9048e24d8122824f049c344804900a61b94107873511c2237c5c981d70ef6177c2f087b10401075e37283c70792392c8fc84770e461dc4138929d03ae1fc2107c73511c209d437288530d5209a415585df0bc20044006820e85571b944298e13035a083c391858884eb0f243b3876b1c96384c10785230d05083e7bd88d484033dec74a412780921cf44708b2d2302012439e88e1165a049c474879d00a6080494e8149041e014c155827486030b9448942ab9c960f24090427580a61b9413a85df0bc21aa41348bd51d29083e37287230f4a09c43d8859509360b842da85e10bae1d9438c8e071e2d080602986e507a6362410782ab00be08043bb42ab80a60aac033929c8557014c107806b02920aac0d682750792392a155c581198d09d602981ad040212648d2859a841f1b9439282710d4e080425982aa824f014c3468315011a1b94719820f073e09d4180812700be1dd43bb85e12346004469741278dca38cc03487230f4a09c43549205093633fc093925c8603014c346831504ea02341cf86e51c66083c03490bb04ba0c0427d85df0bc2004492e44fba05206b427d91e71b090c0637287230eca09c481485950602497218ac6e50f06140c4b9408da3f2014a024c0530dca023428d80490e1635cc36186c10b4a03b41268c6917da150c27a842f0d1a1abc2cc8593002e41bc0b485d70eee15fc2b94049811a00ec2a08735009209360328b3c80931a240298049045f01a494e404980d60b7c08e86e511c22cb467082051c660a8c12e822f119e012419182fb1202368a024c0eb01ca012427d824d062a3642467c7250d4e0c8c24d80e509f51506046868d11da1504634806a8a83014c046868d00761cd44708b2d11da1b9471985411856233c4a887771ed61dd2467cabd184623b428d86e50a8e2d0c6e88d7f0b6a126c46787a111c930ae75f8c2a92a3014c3728e33007625444a981ac9a5f003427d49518d1a2af4029876b044613ec1a3895098571c943548291213d15067198abd05ee203c7f28263187615041d383c7079229dc24a8e810e76232c46780ff043a306e46f8a6f066908fe0068011047d2b06392831e9203126c27d457f8e4a039c8b3447787921dd402f85b523d2003411fc13f003224d446b408d99760232093c5e10ef503662908900811b11dc09380530dca08fc2bf806700ca306c354808d0d121cd447088df11d62cb45c987a3158209b417c81fd1c96178418085950e4606b41d380d91446280474c89c481b31cd44708b0d188e031406c426d89f6) (q (ReplayFast.packedGroup 6 0x45d435485250c950126024805300b6023468e824114a60f1c15285d70b6a293c52482b105ee238c3ea83010a36058405a84bf0d9a3f9459c4301913a220c3598a410c4226d44a38a2b0a122fdc5478e310aa217cc6e588f7143a02a40bf88a90d1226dc80e81e913cd0ac65248a530d66293c4fd864914d22e7c47b8ba3189e3c741cf89e684831ec43858d7302920c02098c2ff0b050236024805300b6293c5248621136a26044a38131035a1c8c3928589011a1c2c3c18705007629d452986b311c61f5444188b302c228ac2848bf715da372c47b82ef05e2487c207840d075e0ec453341618092294c520805b1492058417289fb05620c1455e8fc313a2031461441618092294c5248a4f0c4205845fb84470da6401447b41618d66293c31089b5128e05845fb8dcb076223dc2898515154e209c627924a82630124029805b149e292431083a7078e0f243d686ef0262017c7d88725048228ac284827b14a60f14178840f8d66293c31089b513022fdc22988f711fa287445488790f461a24643901d16d6279c2068f9f12990f1652982df8d66372a13dc499024e267c536424180a60f1c1e487ad149207c4529827b05ca27ec1588a9b1782164c24a814906be122c03581ff063a427c1208602856316748498bf714820e6447b88a90fae40740f28323018a03ac61489d084f7294c02983c707921eb426283a71492058452741f1893223fa098c0530092016c1e383c90f5a13141d38a4f149218844da8981128e1c2c3c18a41026228ac1388a530d662fdc22988f711f623f450e88a910f21ffc4138c4f0f3a1e8c3448c87203a2dac4f381f1081a08748778335065e02a47cf82b08263014c3b3804900b62924527851b02620b8c3944131878e0f243d6870b0a3604c452984c5074e05863598621136a26044a38bf71b9623dc2898827116104c624c8e1302c10236310808c824f35cc138405b809228345278a490c42016c13d8a2a811b1dec20786e51166238c529405b80a6016c3c185d70092292428d859d16460f14046859314a613d43598bdd0d9e1dec0ce812680b70124506837f149e2924310805b026228aa15eca0d04f70dfc098c75305be23c202dc049141a0dfc5278a490c42014c02d92ad183e23dc47888271746313c417827b02620af4207c77b0d9e2e6432c8a1d043a1a244f34131989e2e8c4138a0d0496279c09885b5073d04c66278827115204c213dc05b00922924506837f183e23dc454901d11e220bc6278ba3104e4ab4527862104f60af62da82bd073f26d44a38689143a110464a840916ea263c2ab427b83ca209c506837f1302251c1d482ed04961f241a983510a261454097824f04f609543ca847321761fd41cf830303ed04c61d3901d080a146c506837f0d1228742208c95082210245ba86d50da604c45e083050b0d04c61d38a0d06fe26d44c08947212609dc17680a706a6415c3f9813080b701245208a0d1492293c4da8981128e014c52986e500b602342da83a905da075c412885b110622cc12589e70d1228742208bdb1da22dd42ab8db30a2a087c557878d21be42020ebc37f165a20c481883510d623a9a046c6e5141a0dfc3bd808d074e35cc354824f05da0d4441a88fd0ea5016e02980491492294c0eb88b3104a1c2c506837f149e18844da8981128e47dc127824b07520bb44f383510d1220cc41a8a1d11521f2447e84411862144c28a90311c562dd435d805b17d10af612589e683af3a7c50641b194521cd48278a0a81c7237c53788e71552238410e82ed12bd0126024911d00a6103c0d881d7057a11c449d89a912ea29145128735212e238447388df165a2aa448888cb0d12038c4f083d3043a1d3c13b865b0d6a111483d4471a0160af216bc9ad08c6266215ec1b1009244745238a4d136225f44a18a290e6a23844538b2d190e199c50d868913ca3a74376840d122241ec84b42ab8826334a0ebc2ab03ae1a2422a873511d21e744738aa911c22cb4024911d201624ec4d48975148a278451d847121de1b4c3a9874f12220a2c47642ab83ae1a2422a81b10e6a012447241d783621cd446f88e71552012488e88cb009206c439a8c15122506c63b8840f03ae014c28d81b10bae167459183c5250a164c0a781490d1a070430d870d0e0e12bc3bd8fe500d60dac10282bc8363075c3b882f7009244740d882ab0b6a1434344873511c2239c46f88e9155229bc5c9879d24c60b5c49d8a4513c20874877865b0a9a234c2a982ef05e20c52286c73511c2239c46f88e9165a2aa45c9879d17ee498c49d850d14890aae0d88053081e075c3b882f70092447415586890e6a0b5c47088e711be24ec4d48a4513c22aa453790ef043a30dc32d86cf0a9a1dec46983a705de0bc419a8315820626da16bc73511c2229c5968bd1157a0d1c34e42ab8d1a08c439a88e111ce23ac5968aa90f462fdc49d89a912ea291450b8a3b192a1b543698ce70ea61d3c14586b505ad06c63b881d7009244745238a4d136225f44a18a3f0e6a238447488a70fb62f4415584550d122af44f28315139e16fc2dd81b08713153c32d41b1836a23844538e9d11d61e8c474879d021e17e427b886d10de1eec53d82d303610aae28d868d060a424c2d18205071247b419c80c50555254600780111145244e5238a291203286c20986ec919f) (ReplayFast.packedGroup 6 0x33cc27f82351c3a16f422089e5136225f44a189cf1b0625ac20888a511e23a740c18e2b16e22fa44828ba3189e155c10d80fd0f751e5601c8685091619e434384fb0d9644743ad86d12402499a3adc8dd0eb5015601c86790d0a01545228a4d144e28643b8c6b308261c4e5fb8a611b291b2e5259299140d015601c867909f6122c34280550d96286c50f8a170b16237464d46cba23a1b2c5258589222e400a365c4130d96406c51f86ed8b7a2a3a365cf371626366a02ad11d14462804497899d12d228445128a2d0b0e16f45fc8cf3120601542f546c9941602e44f246678d662dac68b88a50da22b442f346038826453a245c4fb00721a1c33c868501de180c24540ef8a361674591855d1be203bc2a14603a23a1b2c93e86030d922e644598aa9114e490436685090826199c3e346cd877a2802365d11d24fa180c34e86c993b2286c50889ff0a123fe467d469d95d22e62333c2ed140d18165008b1f05da0cdc2a587c68c07161c2c58b5f0da21424220847713c917ae88e8b9911662aa445389070ebe48542098d9a8b67379c4fe458b94361b4450f4589a282292a2c3ca290da228b227dc0390d0e19e4342877f0e56375402f87750d9e1bc4381803b0b0e146c0b085a30b4a13ec0ce859b08f616245048a45149a1acc55f88bd2061162688e854d11ee13822a6c827189e15322c3c0390efe1cac3ba86870cf21a14367848b223a161c38f82ed141628044ff8a070d662f4a245d11d1412122c52645878b0e142428691568b0f1f1c3908aa9105a15365cc85fe8a1b284410589da892b1104359903c891729145138a190d66104c1768ade88ef0bb47298c1c88670bb41bf903107523bba1e2c9e313ca18a44ed860513a90e8e526824b13c90ac65028c29138109b61ef83e1054e05f4404422f93ea18844fb420f8b4a424c77e8e2505221aa205ac49911e90236176907080a729fc14983a28093065c0d0812a8073014c024867b011a293c50e82b1041e16d468e80b5048228ac49a85eb0071083e02980490562023433e826d078a08bc37286bf041d0f16024867b011a28745278053056209b4220867d13ce1bbc7d8827b14a600e431486b119723072136c0530e161c141e2826d041f3f8c70986a90f5a09ac10743c58e1609c4136439f9d3e220a180c62904150ac60468a0d009219ec50e867d13ce293c029844105da293c05c823f075218a44128a530dca075a11fc24b149d082e22080b984962aac60e408d809219f433d8053011a02e42da85df0bc202d439a88e711be2aa45c9823f04da0d8c01c8b870e06052410583c7015e2a32105c00f0022003409f820b11ad08fe33d86bf048237dc11f40b580a6175c33d867d0e26146c05a80390d962e1c849897f1f8603a42b9422f80721b245c38703199205243bd8775086645ec3928fe51e4102e602980490cfa19ec04680b9045e32ec01c426d8e1600e2117c6e50d7e3f8c70986a904e209ac107800d027e1cd4444802d11ae225c41b80190882087447388df0a1243045548a6f17262f6c0c68c1d0cba1c743168f491ada13643df420f879201fc0d8c5230b1102e602981b1017200e20d8c6cb170e052423940b98dca1afc117408d80a602342eb80490cf616d433e8713036202e415882018dca1afc107820124e502e62eb851b0bfa093405c8b870c9502d628d85d70dca1afc3548953016906c6029808d009219ec2da867d0e261c2c38281b104da0ac639a8ab711c2239c46f8b2d15522e4c2d98ae7041718a4105426d8092146c02987130cf6023438585d70e6a335c73241b18bae17842ef86a90d4e0eac24d858b0b0202d439a910311c2237c0068b2d1726097494e826d12b502d6182895a811b012433d867d00a6023405a877b0dca103a077c193233902d6024867b0cfa02d420740b98412424c18240b580921c4c029808d035a1c2c32587050e4a1c8c33d867d0d521a9c6cb85250522076c24d929d0102499459e80e101861cd407b88e111be2cb45378b930b662b9c67180ee811b014c02480b5011a0ac405c85ed0e26016c1d3867b0cfa1d642ba873511c2239c46f8831178a2aa45378b930bfe0b5c1e2839f1f621654097819d07960a940d88a0906fe11da0d8c1b10c520c0464a86510416338c3698471831a2262207c73511be29bc2ff88e715522384596875315ce34b431484412046196c10e89d6878b0f4c36583a0817319f4389867b0e6a23841d3805b01710e7e38386f10c36065c1e540b9965a2b9c05c8629123d0ac6046805305620122180ca01163e36f20d8c1b113ca1c7453842b18e26016c33d873511ce2f1416b88e1165a19f42d9873511be2e4c4738aa911c22cb43a7875316623674573828b1a5a008c2568c950c521b5436986510416339c2df8a7c80b71b9435f805a811b012438981610b4a424c0248713170e1cd44708b2d011902d605a805300921c4c33e870b0f061c1433d805b0e6a238459685b311be2e4c4738aa9178a2c346ce8ae70ea61d3c1458d2d0d6a18a43288301054a0b5c2208b9915ca082c32d86d30b7e0ac458f4301809219ec05a873511ce2aa4314865111c22cb42d98bc5161a19f416b844117322b9432d86d50da60f2c58f817b05633e7453e40b580921c4c0b08bd7016905865e08fc3033a467205ac70b212602361d0918080b7))) (q (ReplayFast.packedGroup 6 0x22ee2eb85b5117639c452848bb8b6a175c5fe86210f871a143e18679245e285c18587608f8719e45254765a16e3e2a244c0550042175c2da8489144e282445d8a508913015401085d70baa17642da876522ae41d45078a010aea0a944ca892712c21a144ff8441126a430c5cf888317460ba41758b0d120a3aa43b08d4d076e1e64532886b0f1a122420387c2814f14243f38847101a240c49a80a68ecb015401085d70b6a1d9242bc0ff13851d965fe850905ce1f9c423880d120624d434280a7995a287a010c055014e008451385b5147a282449f871b17aa23dc762869d10f22e8c2a884c910ad0086010830312b60084181868704691a7638d83032302254476288f7004621e45d183f10aa100865f685e10bbe1c6c2da895f0e5618a43108765189219e451d830306fe0e9c316862b0c421c7438d911d12ea24ec4d491750d3a1ac45c6895116f624e425480208ecb1dfc0068011001e23643b288a297db17842ef862122b22894622872b185a3122053c0a714122fb45134c4b8882235a622c00d00223112624c77f0de21dda46bc00d0022003c46b4c45801e0062187cc93061e07b46f440a7814e0152616c6bf22e930ae14c8718814f0c0c05391571402256c4afc5b50efe0b944af8c230eca281a611ca8f182b1a144ff40a7814e2fb42da8bfd9ce228b2053c0a717da1dfc3ad87658cfe08023adc6870d0a1d6a053c679014d0f1628984451a29029e17384e111ee23c440d8827189e1f24284882f060626744978a29144a255c28983c50d161d94220846716ea1b4c0534bf38fca3a2a5f6c509156d23fe06a852c8043008447f4bbb803e2eea4b7c51b12dd2f76285857a97a30cc40818101220123fe17688fe9777377475249498c8625224b7c96f0a7d2e9e0a88e3c974b024c7cd43f1806a0fc21a2c06506892e7e2238ba4964f0bdc5934b87843a422213dc5df04f50d5e034835696ff14f49494b7985fa45f25b5c62921dd2d0e2af8bfc8447088c8144b3d834a47a2598c51b20f12c8e397906296270be48634afb811241a2572c4a51f712b6629e8fea95970bdc8324abf83263ef255ec3f91c51006e150801a956f0b9c7ab8ca287cb024404983e4954b16fc0d785f2952320343e085510b7612223b1c3b50dba1d8a53ac6d50442456a536c5bd1a99267e35f827093274474423498f8496277a4b9c51518590cde32983368603273c4e183011379257e5058bd50c523d5a292d2470a4a1ab234ec2e723023b1467b88f70b761a7246ec8dd1675256e5028a0f1a1646024a8cd092301247e0bc81970389244e20992ac91ff40c4478882f06fe0ea4219835101463e5240fc9f713c6273440f8a1891db2714472c3a905da3b3c54b48dd91fa1e8c4bb48cb85da3cbc12548bd85da211c412902a917714246568dd9120522665ea86211ead21c614e806a906b3794656480990e213da078c0b302ce03c23fac2e30e3e2a9418f46ed8c421bb23caca3b1486277c7c68a3e8ed7412c5d6475b94022894310850c8ddb104c8e746cd93ee27bc4fa845313d91b2e7298b988d3b152c85a40a78752029a333c00d1145181628d859d0aba14fa208c413143d0a5e14b829906450c9e1768dce81df00344a8405580721a1433c8687009601545c083271412278c528841101de448c11a84fb24860ef41768905104e3d2a208c0390cf20c9c52286851432289c20983bf98c22de45734327807219e402a8b81064e283c3428a1f0d0e11045258621017227a2193c05500722e043428687009619e41df80ef064e281c88b823509f646ca193c6870cf21a14310832713ae27fc50284410b7a10445d54327809608d427d8327142a23746fe89c2864f0ef42208605137a277c17683268c3316f46fe44fb81d60cf42b28f6e88ef322c45943bf8072015433c83bf140e19e43428a1708821a1c4f083bd05da08741258d35104a1b3c0eb43bf80721a1433c86870c420efc23b8a0122ae27fc6d88c6288ef1a1c23b86210a12383c3e488f7230111de4ed838113dd0efe01c83bf0c421a14343804b08ee275c500915713fe08741ec84410826339432d89c101ee22cc19e856b02522c3476f447780721a1c02a83bf0d0a188423b8a110bfe14246ed882488ef0ef43108785088213ec34e86cf08ee18144de82ed1ecd18162208621017111de19e856b08ee014c2d081bf0c3111de310844108ee3bac28486cd183a22ec554882d120e181465644778c42199c23b89da8ccf104c27f82e311a2229443a8acd198214ba27fc413063e0c7406281e516fd13ee284850c891711045d343bf80721a141df848b140227fc3768a0489171a14245892b1332285450888dd209632b2245c6210d0e122c4ef8a230882142423b448b8916240c5dd448b8c421a1c6ed8eeb08822eec208cc7b18390efe01c86790d0a24ec4ba8a171352281c51d91170ed6220c5d18b2d113e241469c83be80ab13ec01c8679223a1a1c342848b00aa28244f18a4512f226b45288a4d1432448c92182ed120a240c3e488a9165a144c28a901d186238ac4a6405589f600e433c911d0d0e1a143658055143e283c52a8d9f088226e44c2894b13d2179c33382ed11662aa420884090f8e229c596851521ca252202ac0390d0a19e434384fb09160154365851b223a1d6c3ca8a0b128625f44d88a3f0b7a) (q (ReplayFast.packedGroup 6 0x1d34308860d1c3e1c6425a8ad285b3018c5f6814f0ad606f416c81a707a603dc15782e30766335c8cb8cc10661335e1d98c1906624504660c825114e180a65cc5b50baa176407788d7188a2a3c09f4ca385c20a3c14c836e991736b4077860b027d31a60438bed0e0131966aa8d008f631afc3d84c258c362edc0e0859502de35821b1cba306c52fe640b8c9297eb0b947eb4bed9046053c0d8812100fd208e0428087104525f64a1897d136229f25ddc93b12ea26a453e4ba198fa2eaa4c7c98f14092d9e5fa83748b17285c50c858b0c16276246dc6b313f1031e4e580c713e91e7e5ea879f0d6627d23dec9c3139e422c4e540c785ca031a3b5c7fb0f3d13fe1d9833089732ffc4f743a58b3638242ca43a3a3c2266a1b2c2a107490b7e25f8434853b1d241b742718c4213fa0ebcdb71209049e43c87c90a560bc41778f3280c71ccc002867900c61a1c0938a250bd64a9c51641278d0e19e4031911d0e6600140eb872b08621dfc02f88cf001a003c09f801101de36b454388d9111220dc359821d024e2fda0ebc6870cf2075c0318733000a0bdc14e8509223a1e54138833d05be0d946e7874f11ee23c4454887917462c146308dc9188e3b5420680a5175a26e44f489d301a225221b2c6b31b3e250c4d8876a85bf292c88b8bfd13950a765228a51149a448c359904684e34474138829d0e9e23dc4548879188e031419081e50c790a76284911d17da367a138c509223a28ec525858917762fe2093c8f711f6373c627879d05e20bbc5b583a30cb50306178879080c719e4399800503ae0bdc08280c10e5609042f5877f17021b9481a805f0f7a16d42f08667001a04fc5478062820b0bdc1358c6321f61b9c007814f06ea12e47f240c183ae19e4399800505ee0b7c0608523053a1ca43a182f718c609c4043852302a2041409380e1018a3f9c18e806906f243f43678365144e2894516860b13b50efe2848ba085bf1ccc00281d718c60bdc19d811d0182148c0a88271010e041416f8127224a03141bc8365144628b464f8bac86cb2d9c623427182a20f44006836506e2006c13842df82a2148c17b8087020a049c18d8d531aea3092093c1510a46030c6d08ba6820b037408280c281831ccc00281d718c60bdc33c82df077e1c8c24d812711b6021c2848d130182288c6ba8bad06f2327a631c6e904d243ea46dc49b03ae1ccc00282f7024e021c75b80c10b6a35d41bc8fe5097a036421b8d5f0aa1049e00883d1024e019c40743bf91b6020404183be85bf40d416f88db01020efe03f83be853b1d24106829d1aa530960a8852305ee1fc40d8859b06ba124c6984c2385ee080c09d4bfd8a1232ca5f6cbad177714344814b8d8076192a0fdc6af234a07ea57fc2af04dd2a8e2228aa292bf1e745f5495b8e5610c43bf805f119e3dc249cc72b127125461d789b68ecb0b943b2878e927310c43bf805f1d2a233e2f088bb87921de20ebc67903ad21de58f88768bd71cac218877f00be17ac62285e11ba9199e1e3917b079200443334823893603023e1c49b0d5d17ae1e38afe85bf12643739035158a020a0ebc1d705be264449189f713de27cc4fa876b13f90b7e16f81d70f8617ac88b8bd511ee2e8c34288ce8bd714244118a3d17aa23dc47888791e2a2c145a58c611caa2dc420983b50bd5208e28487f58c421e3a3e5c7610eba0e9c367885285bf075c16f47c394a2292c3108d130f1f2f546db88f683af1ccc002872b08621dfc02f81d70b6a1784766800d027e311400788a3151e1d6e34288d683af1dfc2188dd50792075c74a45eb8b7a14245ea88f711f621e45d1879d1b9231845a28ed51bba1e3c7084489944e28942c38a11076617aa1dfc00d027e3114008800f150e228c41b88890ed50c9e24d826b00fd0b7e5118a2d19562eb20ebc77f086237545c0917b079244740068c4500220b9445188d90a120b7a053c10324bd0086010867900aa28042da8a091846281a010c679004201542eb8a510b6a39c2010c0550bae16d40108621064d00863ad80550bae029a002c02103ae293c5208a0d145600142da8054857b06d462088231281075e01082bd14550086010871b03ae289c51e8a0900aa16d459d83bf11ee23ec47e868710f22e8c3ce87a313c60ea462385510be20b546928fa109922eea0ebc48903ae0082002c62d0c56188438d837f0ea623dc47d887917461e746308b45188e24d476a8e310be202847d0800483af01542da81d70c4219e4193ce711495075e34386790c421c7488e89e1156a1b9412581d71049008601083271412289c51e80550b6a0bd2193c3270913280402a85b50d0a19e44ff8a8f140d0c9e19384888d3b31b44e5450d961a2cb44238b4f0fe90bd62848b3b11ee23ec43c8ba30f921e745a28c61188e3b5476382f505e63ad42f9878b036a1f2c06b43a3954a26da193c055064e029e2da868505da029a193c0550bc2177c34383270d0a1a1c33c89e10416285a193c77f0e561a141d186e50eee0f2c15f82c3064e2e3a1d1c63309c223dc41383a3211617fa193c6b1064d122634386850a19008601080550912175c50685b51ce2295a244c021149e12243108a2b00aa16d4520869d141912260108a2b141a015452782e7130226d44a385b507523092010c0550b6a00842eb84891176282431087c31401) (ReplayFast.packedGroup 6 0x153634281870e561534467895b027e0044006800f11ae2364314858d0d0e36b22c6c0990e3e0f622a6c6870cf2061c18086cf0d0a163488e854d09c10c063958abb0eee17841e541878b1a1cac15286851a421bc46248abb0b6a19e4343911d030e1594542896f0b46141486b86b10602278c5048a45179a27da180d11d230223dc47d88a9104e21745d18c4f0b661e742ff8110830f1634342872b1a421bc462482bf0d0e19e488e8abb0b6a0e9c042851b0e5217ac30186b11e8233bc0c380c506021822306ca3b13960af45034609939a28f415e8a088603182418089c08c130b8c158903113ae02644ff42b191ee23f43eb88270f460ac474c898e8c07146c38c803b0a0a151c2578d7e8bd70a942d1850521ae1ac488e84e111ee23ec47e88a9104e21745d18c4f0f3a1e8c088854d0bfe27342f58a3c8bff17fc31d84090c8611044c786510d922dd45ed86d32022145416b85570be61e440bf87be8a9b23dc47e8c4f0a9a1e8c57789cd0bd725dc50445b3a23a206c2a68597a52228222c6c51b0b3a18142eb8f0a830f146c0c38fc28133110410e80ff013230722c2c6f70d5d125600b800f089a1bfc6d54489878e2c8a227c08500fe0bfc2164435993e1d72216caff06ed0d8e4fe8a8113a50d7e13186c30d510d1633680208683019c6c342c589321bd4562406385ca27d2010c68500c600842eb80550e561e043ba86cf1f2e0f241e386790bd6017c5c088d722f60044077800d027e125446c429b867a2b1a132c0690b3e1fc2010c685004108460cb861c81e72d9c6a982fd0101008603180f3004106c612782cc8223285c52291d313c103d63a28a4681e7018c3c286790d0e03cc042811105ee03d437482c505960dbc1bc8fe50a02167c1a285b5042103d603186790d0e044417b80f3054a03d41d382c318c606c4280870d1fca34fc13b91a303ca0a6c88e8c0f0b16122456688a5115a2a645828b93162e218447c876116aa14242e889111daa2d1416b8ea914f906c603180f3022219e4343878501ea318c17b90d70d623d040d885b5042209941bc829b94a228b46898a1f1496163419e827084cb303c2c58489082606ee4858d8a83630b0c17b81b11aa62d9c936829f07a6185430d856b176d06c67f2835f003612d42cb40f58112114403181b106f23f9428081bb0b6a03d4108c211145a287c525891314a90846607858b0912104c5d592ad06c624120d8c2f716a60dbc0a481510e9249b2088c0f30d0e19e408886cf0dd2113c2c5848905362414567411181e61a1c0318679036216d413283a7058e0b0c2278761120a240c4548827165a04441a082110536162a108c08501120eac53b80811aa60de41084341944e21dc4f74211993e1d82088c44f01121144358875106f2465c6a981110b16180c2444111822210d410842d98ec220743a842998e4a09a46a04265836216d4079808908a21a1c33c80f5089e162c2448bab0536241207ac2690d521b046b98435029243d407a41b181e61a1c03186790f0a06c41d382c3089e099438686a90b161224607829b05321acc8a5429d965621da132c44f074e435c35882d90b160a6424441b181e60224228868700c619e40d881bb230603d4132844e853722a46278603229906ee0428785068a0f4c12d82db0e320b3400d81ba85334474306841322a2241447b8a690b661d7a108c08501120364361808104222de20ddcd59045503d642980d9010103ce343867900c61e1465c80f305ee03d438381bb07a206c41a2859f0b423f9414e842c83771c0c01d8707010e31a42288701032e041408880d912523f9403f8c3b07a503d603186790d0e03cc65c80f50a0213f438681bb07a20034008800f11ae04fc86a880f0766471446c41bb9fca0bdc0a7834106ea16841e9874904c6332493640f585ee1e1407a81bb07a206c465183450e32167c2d083d3053e10b20ddc2f70f0a021c0dd8197125218742cf85a107a615ac3a58cc9085a07fc6f041bb829e0bdc6518b53055e0ddc38c839b07a62ae495040f5820a044416c8fe5101e1c6470983d105c230ec03f40f380c619e465c8785037603cc383870307a2021c0cb87011252187441185a107a615ac3a080f50b0a3ed45d3807e81e706ec03186790d0e32e43c283d1089e065c07989290c3a0a641e9856b05360a3c354858b0912303c3a2908b103d03ce343867900c632e422781bb07a2065c0d08087074e012c280870d068216841e9860920b233242c58489181e03cc209812522a2207c47b89050ed518364fa85090f1d0d060a78a9b25422b4c19386a88533113c03187850c3a1c642b586b105b2162c2448c0f08a6207a0ddc0630cf21a1c65c81bb0d9e31a42278c8b0dce09962c58489181e104c30188ad162e31820ddc6790d0e113c0dd826505c20a6c651828f05c61aa42c584890682303c20986b322a2452a0ddc687029e06ec1708299051e0dca227ca51145a287c52589fd13d20e3c1728e5084cb018c13284f109fa03bc46b8c45027e3a54310841305ca43da132c06319721e1438c86b105b2162c2448f4106ca09941b782e306810d16612856b0c290d0688e86cd076642c48a0841315bd09966b88ab9002e003c227826485b30d146b941bb8d0e19e40318cb903621e140a78bed2326162c24482d90682041c0d381bb1e4e)))) (q (q (ReplayFast.packedGroup 6 0x1cd446f8b931daa23845868b4514de239c5548a3d134a281451d808d0c4215448608aed08e1077e1be83df04f20d3a0e1c0150cc614841fe8d688163017c1a2803901621bac0ef40a78a12238446f8847172618b476180a71c6102c602f84950b6a02c412080050aea070a0e9c7911191070e34781c303a509b65eb8ae683a728041bf83a90e720bb467388e111be23ac596883114de2e4c3d18ea306a20d4c6de81d31cda09b2046c035147a111c222808c892b02c42f085df04b719bc12d40b180be0d1405841c38e72238447481c3165a1e745739263088e2c345a28035165a0a946ce8c610ea60f5c75a8aa51fe502c601c86650c2202c20e1c8df17263b0a07acba91d8502c602f80b101ea346452440f58386346407a41c3945628a45008a2506fe35f207aca1d08ba104c3898a52818f28ac5148d7d144902c61e386710162017c2da80c701ea292451d8a170a121cec66988df11d22e4c3ce8d251d8503d602f85b5016219c41e380c71202017c2da80b10bbe19c41e3872f018e34842f084950de21c2c01d80f5143a1174209916b1b2903d628482f7233216d439a88e111be2cb45c98e311d8603dc21b80f502a2030c5a980c506f224f420990ca81eb4664040866308060b042c78376818f28ac497899d12d2288c5148a251422276c39c86230d66238446f88e916b623cc61f88a7172634e41bc828703d230c47688b531ace253409789731cf6040417887b88163184405840bb941a455c5d485508163017c39785e10bbe12548cc86710176017c06385f70b6a383c1a180b101ea070c52489f51dee272a0e1c6230a12425c60589d08163012c02f856f0bc2177c05881c302ca05b403381711eee16643d28d8e8bef28345058a0713fe36c43118c56818f28ac5008a2513de37ac4ed40bb878e18341a180bb01ea031c3598c510bed02ee025856f0162070c0b2816d02de3ddc05d83708c1b28ac5148a250c1a27ba28ac82717460cbc5de8ec284eb145438f827517a102ee05d8d8e83630b3c0d84131947a288c49a8a1480bf04c402f86118cde00e2306c6b30f5d17fe4c88ed9131916063c484728a97006c846415380ce123c03f815288df0f1c59c43d7895217c21e5c35f1bf50f161048e2484ef18ac1e2427587622a9a098c13100be00e20b0ca4d1436474c4f2414d829a0e92098c1610de604c4397851b04ea438c3ba822304f6113448a809b058e19c4385819d0d5211cc130822884eb058437985df0bc2077c12dc6f304b6126c226891501360b04496870b0d51096e2c28cc7058624b20f8c7830ef105863328160835b191401d416183e204c4397805f0a361bac0d686710eea1c2c01d8161212609dc12d83cb0e5e021c0ce83a50b36005c1fe8fd084b71cbc37587750f0606b41d3825b1a32294c524845d141a188c5fb82ed11ee372c413854b066107c6332805f0bae1cbc2ef85e1092a16d409881f1212609dc12d8d1d0bfe11ba12dc2a518be1cd44a38981136a28745298a411492188c27088f711f622a43ce8c310be617c455281b31bf107c6338872f0bbe178424a85d70262017c28d81f11a3a17fc00683d7060a09d20f8c25b03e23a3401d41f18e5e177c2f0849504b6020402f85d7026207c44b7425b80be175c33885e10262146c00a83d7060a096c91f43d7807643b47a0815284b71cd44708b2d026213820f8d00d1f8504c639781310de609040ef81f121c60f2404e41df8e5e177c2f0809c82631bac3978131035a0f2424486710a36027412d84e303bd096e3978131035a146c2cd8369151104c6332872f00be146c2ef85e1092a0f5c849858104b604c468e846f801a03bc80588d882630f1c098808084b71bac59e85ff1666096c16d870b059a00ec330840287af1cbc2f085df092a175c37583d7013a017c28d8d2101021c2c17f8151200200ec5b3849f060a0d021ebc5d70ce21994375872f00be2cf42ff8b330e2a1c2c01d851b060a16d43948fc305c60314306858f07fa198c10982c107ae0dcc22e83790e6a11bc87588e113ea2cb460f460d88061664330836d059917de5298a4913ce11743118bf70c1a23da22eca530d6629221ebc6110e72238447388df114e2cb45b08b3714de17dc1eb88af0c8627b44fc89d508ba0cbc60f83d5047517de8cb923087af1cf4474879d0c8627cc1eb85f68c870e3c74143d791be29bc4708b2d13f20cbc1eb8c1e8c2327ec3248b7a8c1b22a45ad863d0e7a07cc4fd405f8cda017a304c2f723da0e6414883748c071bac55d45ff8bbe178400845eb871e2fd223bc62106030b9460e81f308ed0afe310858c80bf1dfc02f42b1875241d2100c0df0a89061e2b2851b179203ac19e88110aca00ec52c405f8d0e1cac0c386e50eee0e9c5c085e10d0a017c28d82010862235c09f8dad088208746528e951ec620a4554867916ea199a100c1871702175c34282010e561b943bb83a700be146c18082c3057e2e3c35886c31ae6424c2d9824d0a7e151c06285650c12183431082b12062275c4ff858d13810ac647b82b1115226f464489be8b6713d435741878e56017c0c3454d8aca347a0c3c1870e56146c2a685651a3e2a1433c85b3119e24e4341813f0022003c6d680ef05ca0e3c46c86b3161516ce2a685650cf21cac5428d1f0d0a061c18080550d9e17842d98fd51d29) (q (ReplayFast.packedGroup 6 0x110438987230d0e36b427d84771d291c4e21f85650cda04fc22086ff21aa0ecc2a68a851b5a3a5410e8c1d15563d8a37fc6ff0e0319e407746ff8cda04fc006800f002218cc31086ff0d0e225a37fc66d027e00340078011087e110400288490a2200dc118858d183a3dc445984fb202e211a21fc011001e003441b802d003219e445184130cda1a1c09f80211b5a1884424850b0dfe2f4c619852b0dda1acc35c81cf10ea0bc40ea8ad110822e0460e85b5087e10ec6e385768dff003c008800d003219b401088490cf2228c09f86871b5a4354285862108260044007800d111220dc016860b17a614ac37686db0d7221d443d887905e22c145688a99166e23dc5d58c1d1222173421d8b148d8f1b1c82c462f8a2618bc42346c98c2a18740b881c089131204369869a8633006c0bb84bd07f20c6403544718a3a10942a3801b0c950c1e4d080051371000e5968b0d0a161d4c3a7852b0516058c2568be90f2e015c3e8884f118a1b2400180d7060e11c424488468007000c05290388d932c34285852b095a211420984070d7a11c406b80a50146211c34b8bdc88e32c3429584ad1caa11c43c546998006028c5ee8ef90d2313442434683835a1812330c4bd0b5d19162ae8e228c8701942d74603904e180a316c5b91ce1094e12983508c1b274c6208a0e8c0727246208a048bef16f45b88aeb1d8517a668980050b7517961ba836f033a3a5a2f0c3b31e51175e6de9211066916fe51886b3146916ee2848d468a9f0abc62983708a2b27cc1d98bfe8403159428f82008a0b10ec21f8a6689133d7431786bc88e33c4417486bd089318c44234411871e3f5a1f7cc4714550e963938402871b188461f435b8bca00142f442c5802a042a153c0a502c629ca120ca390a220902096c0ed067a1594847812c84f7142c51c425585ee0c7c7f380ed053e01aa120c5ed1b7e32ca0f5c38f07662f547ea81eb11f908a617783ee80bf28b42088a4a800b017c1a2800482fb1cbc68340cb82fa056473040058196001401c422381ae311a0efc6b50d6e1eca0eac011001a003c46c41c38d320d420a9c1b707c5001600285d719a1032e3c18004816319ec282400580be001401080b10c05027600683a51ad200340a9849e811b053c1d24029931e28f2002c0b100be00a404e808d000a1cbc3798775019600a404e80b100be023400290e304461bcc3978775038608a2065c499198d02360468029013a458c0ea872304f5023604e80b100aa199402f809d00521a3c0e187590aea09541368d11011a344406585090e72238446f88eb161a20c45378b930f462d14224849504b60bb41d48d291bda3e7c1988221043e299408087e103be102a065ca05124e25844ca9075140e1ce40bd88e111be23a46618b2d17261e7420a8f4f092a3dec12083af14ca29ec0658eb484ab027401481c301621cbc87186f30eea088c11442418a12249c4b08995140e1ce447088df11d62f645868a6f0f4611c463042298de619bc338870b089a1aa448a81fb83ba08a2046c73511be29bc51e8a05048202341768221065d027605881c30052027401c40b58dca1df204ec72f21c61bcc1e48775013a126416280b503f500ae3d98be90f22153c0808f08805300e405881c300be0a9c244882514a628ac1ad83a700520c0c0158a0d06fe2cec47b88f110f220bc6238981128e3104176835306a238d40ad80a304aa1fda015c0b106b60e9c02f82a7148228ac0e18489113a2a9441d857507921eb4262866514a614244da8981128e292422e8bf70c4623dc47c812710f2230443387bf18c23e7c6e48ae50f66094434f402980be0a9c5158a4113f62f5447b88791caa142447f881b0c921cbc05881c309122274552883b104a26d44c089470dd61df41d382e51ec614541c6802b005216ec205448980be28ac5868b2d188e2f543a9874f167603144fd837908ba283417b83230912080c3d691a5151200e2153c2a7007112260a783c906e111c67cf8470854f0a9c39c866518bd0a9e02f85e10e5e02c4375877d074e1cd424488e111be23ac5868a6f0f462d1415389b124a2311c7bd8f9f08e219945234471965a2c342848dc91e9e10343cb87b30fa226ec1988a971a650a9e2f086650e6a23845868b4511d61e8c474879d11be29bc596872f01621bac3be83a70aea11c4630891117ee1d4c6238aa50e9e2f9c33389a907221ad426280570f2e1ecc5dd886b0fa22b942df82a70e3a18bc3188f471e110a9e47587a311c222fc01386a101ae0a9c5a845bf8b7e0ab4178895907c5178639c88e1165a199402f8a2917ee28922efc29104dd0d3e1a78554892b111c24a45bf8d22425a2c7c2e5212d112601a80310891153e3dd878b02022ed224ac5bb1d85122601a80312181070e02f81c300421bfc0588aba84830ea450241df9d16077a065c5090e6a2384596848924161cd44708b0d18c2103420a8413188e142446f8b931daa16fc2dd8b4511d21e7453788e715522cb459d8f4f132a0fb43cc87bf019621ac4dd8241163512265028a3b0c42376a238c8e31475070e0e18038869f0cac32d425b8b7e3eb20e1c05f010a0224058872f1646122437f82c7038642a412d8c5f0e7228ac5068a531492117428486231c4d096e042808904b509062df86210a12153c080865b154e1034548408d8a12) (ReplayFast.packedGroup 6 0x144fe47c581ce3a423dccfdd0aed1ec617c82fb00fd0386070807e83c3176c0f044ed89da0d6a3d6c33d217d07862ee800c81e703cc5b381e105ff0bfc03f40db822e046405080da8f4b1b9c374800c8f1303fc158476b85ee0dd23adc2ed18ed1d2e35486af096a12720ebc1d717551d163ba87771a420694006471581d205dc2a146f78aca0cf40758128846722a443c87c904662b3235ec37506de06741e8469d954a17c409c84c710d11a5e72b8dd28cbb0f241e3800c8cb30b9463f462b974621e42dd8c4724d5188e819874e8b5309ac6664327933e1afc3d8835f0d4e1aa400690fd064e148c54d8175174d1486778874e89ab18ac70542cd8f061c8c82a4227801a089c13386f70599134683e90cc897f03b42d4854288d70b644e943ed853e08321f4c7271e450f562dc8a228787310c03043bd8e4a0c72041c8df160a2e4c3b083bd23850206291852100ff01fc041808100190eee0a1859887732f9c4fe427f94ca1fbc53d41d99066224447b835306a215dc3aa81d907e6129c13f8de28713282462089cc869703b403542b98ab639ca158c6fd15d61f32141c84111e1099634b85768473171c6bc41f7a12633b20eac03100662da20e9c75d05721d8209fc5c717e104f6391928501d638e483e40ef93ba255c51840cb904e1f24310846a813b1a745034059a2c61ddc2768778807b104c4e1402d939e28d4008c5111965003e29f8543097e16b2006c2bf0f5a016401690d5001e0044006803d01de04fc33288a30e762384596891517ee0752016c75901de04fc15f87ad001e0044006803d0e72237c5ad8b0507662b3c7ea8761013a1b3c09e8e950b6a2a1c2e3888f005a075493083d10e460992016c2bf0f5a1ce446f8b05001a003c00880ef027e0ecc3b08acf0ba2032c6d68ce711d61e8c16a88e1114e222441b802d1f9e2fa4332866f1146235c3118c3083171ad43a7409d802200340078893057e1eb439c88df14de2c14077813f007a2224016875f0ec21b3c2da85c70ba2223c9308723013a1a3c1768d6d179d058e01f846081df0afc3d680cb1b5a001c86a873d11be29bc58288e7155208741d983351f161c741c48baa806f08746ff401997161b6c26a865c800f0afc3d6800510921cec4708511057e1eb456d8011001e003400388a30c42211c4538759019636b441b802d166e2aa400c901d15ee188410e8c3705e20bbc5888b7509ae0fa40e986e080330044007800d057e001c4518621000a212442382e51d2a0b8c45380cb1b5a3a745968b0d111220dc01681e503d200dc00c8b4f213d00de0308c870a56103431c82a70ea9001e15f87ad019636b40078011001a001c00c873511be29bc4708845165a2c3400288490a16222441b802d00c21d4c3a78cd302c60a2c2568a7b006e224c10e8dbd069643cc5ee84d10af100de0078011001a001c00c800510920afc3d6873511c22cb43a98b0d00c2058c3a7828b106e22242858cd3095a1edc4618be90fbe1ecc4228633005a0d247e483eb1376234c35e4007806e001c01b80cb057e004438a837901de0e3c0f28e951596427a077c393019636b410e82bf0f5a1ce44738b37050623a43ce8aa911c22cb4008800f001a222441b802d046e08e416983d507b629c43c1871d150e30dc32d874f0bf2135c53c845b07d900de008800d001e224c15f87ad0e72001442480cb1b5a222441b802d11be29bc10e8dbd07720eec1768b9315c61f140714007806e001a05fc8df14de08744738aa90cb21c74199832f031618ac32e85ef17262cdc05f80ff020226dc3c58ead078500de00280110d7e1b9435486a7093a12bc8744007819636b410e82bf0f5a1ce44738aa9000a0754314865b0e2a0de406582bf0022003c0068037000e0e3c74a8acb213e08245938abf1efe0c7c1a38e3b1895032e065867d01dd032e15f87ad0e722384596874f05620afc3d6873901964354002884919ce0034007801117ce23ac3d188df14de239c55488e1046200f44448837005a016435c90250d661ecc5f481d5122a04fc0fb82ef11a907de31088c70fe621140fb8e1515fa211c178878b07d20fac32d86570aee088426c86e085630ac415f87ad0e72238459680cb21aa00141d383af07621d145ea8011001e003474a8acb085a0554032839b1aad1d1615f87ad0196435439c88df172623844228b2d000a2124288800f0022003401e8889106e00b402c8915027e2b8c3dd8bd51d2a1c541bc839107262d4c5f4812f0af6129c3a74715857e2f943d640cb8766032a132c265101d032e3ac83d10e2a19c409f86dd0e96237c5828b5511d61e8c53788e110621d14008800f001a222441b802d0eb6224c176837f1f9a0f841a9876b01951d6e3a58b5b0022003c0068fd51d2a1c5446f8b050d9e1d6c0ea811d0dfa223c726880e8ed72e4c5378a9701fe1c7c17882ef136e15523adc74b11be2c141d987fb0ce204fa3a5c2bf0e721eb23a2c2bf07161eb238ac2bf15e61eb2389c73b0c523e92380cba919b11bfe1738b348b1b0ccc19a82f105de254223bc7cd0b8e340a15fc75b057e1c0221fc58d0e360f6215fc43f1ee21a1c6d682bf0cda04fa21fc6330dfe435423b8785150e2eb4343800d001e004421f86ff21aa00dc6d684fb0fda3a5223bc00d001e004421f85650c6600dc336813f0c42))) (q (ReplayFast.packedGroup 6 0x1a5c88e86b117ca13841bc82f70646079461b821d0d9e08dc1678718900b01cc39b8907100a367a53cc4630d1225ea4cfc3391111241e399846312f61a5c039911d0e72238447388df165a2aa458280390d1225842df87d10a3a24444cf446388c601cc483845d0d2e4474523c7350882239c46f8aa917261e6c66c4a018cb60adc32b446380e6241c22e8697223a2ee439a851111c2239c46f85bf165a2f145548b05000a118c3288b991b3e16242bf8d370d762444494408b81161d4a01dc03b0c09241e22a869700e6447422089070b7e00146cf83b3148e24146278a00948f00146cf80730042146c5d68761134216d4302859d235d241e34b844100e644742888a4713421e1434387d1183a10fc4598aa912ee241c5398d9f108e1cac172884b11b529ce1d986fc948f1a5c2208073223a24844438aa91403307434387d0900b44745dc8a59000a16fc0bfc5b711c2237c4748b2d17261e743a9828b108a14442a98cfd0be62014423857902fe02a45f4834d21b9266e35b8d4d0ff63c3c4cd499f80e6447434b8651177229644d8899f16d6291a375d07d1f5d1a5e500807380e619b422e40738d2e01cc6cf86eb0e5e268468c8a5b8f06200669081e10ee901ce03982ad99ce1ce2039caf1076629645aa807300da01bc4d8407387661ce403988eb0f464092039ca590d2e2ee453d87eb07661d7c39c88df11d629bc3d1880100e60adc156833507c603fc0db480187662d5452c8d3713611a5e39c88df160a1a5c5d68d9e8d2f34641a4873911d21e7446f8b9311c221145968a59000a1cbc2df8753100a0a2c1c985b70a2219dc2f9857910021a5a52cc6b90d6a291a505c739160e397a2a8c511197e1542500ca450d662932457c3b3115d26ee11a84f088930bbc22449a1934228ea4d8c9b1148e1aec4be49b18d6e1acc5dd49a18d6628fa4cfc6b30d7626c44948a4c8c8f1744323498f94521acc512497b94361acc50b48db91b627d24bbc9cf0d66272a4b7c1e10ef512ae2f885f30956301a4b0cb8b0db63d82335c66b0071256e39a8b2f1add17361728fcc8aff1b6c57c451d8b9a0edc3b044f18cda15fa25bc40509e214742178067096e3c62278c03f097e150c78c80c509e2386408a49598aca30f2425c56b15091c5e549871d186d15fe33c86870afe27044eb8a090d0a10fc4ff457f8afe1c5c5028a0713ae0a6c44789ea8e2f28242bf8a0713ae1a144ff8005140614442db821d11b115fe3438717140a275c3428a09140e15fc2ae8a0f0c4227fc2208c1d117220346578a030a36388c302859d25351c5e60a8a0f0b7a28245038621124e26542208cf30e2e3174507457f94120084501857f141e281c500850b0c42249c4ca896112b21d3c4888f4f0d721ecc53d8127120a3c045d58acf0b9a2c822bfc685140e00845018a0113fe104c2858a0917a614ac359887514162e4c5c085b50afd194e38e86530665136626c82ad0f751a6620c884b09ed01d628585790aee1a6409c8075090d2566500850b11ee21e429584131829255e06280c292a31ce44708b2d1a8a330a49cc91103162fa423c8fcf0ebd24a63f792a880072c340018060922f0bac0668310922707843bc425385da1e443c687bf21e6094a485c55f0a8639ac06f490181ca1ca246cc621102109d628982748b171d642c542a7803e0a9a46bc5bd1e0507de28d81f68483228412044898c521222227c14b089d235604091b891870be446141958a36065243dc2f910f5233e3718da68a3f331417f41558de61a9a072c51d02a901fe072807e828b051403f414b829601fa06fc0df00fd037606e807e82a3054403f40b7816e01fa0aac51f00fd02ce059807e813f027c03f4015802a0552009c01302a905be17f872882cb05bc0b285a8820f031403040bd817a041a43ec0e90aca049242bc87d0aa62f6c42b48c9940a31b44e448c5818a18ac5d848c38406078a37dc7810e5637543bb86fb03c121c64bd8d9100fd051e0a3807e8ed314245a542ff85fa0bfa37bc73b017f239c46f80bf155229bc5c98b87183a040c38d871d0ed2393c6b687be869f1c74220850b110622cc1a746ed85ca1bb2185c5c706161bf217dc4410a22080631488d31825065607485a50a8504fe22085110c5204fa085c0eb067a1594025812d19421bdc0ca8201021613ec17d842b1e8621c419042018dee0cf42b28ca1032a080408548139026245a457cb2b1ec522b604286bc862b188437e8aa1120a0bbc1788827189e0cd418a8b7486272f7c18948a398fa2a4a44bc2e503e623445fc48938aca1d32447c38f05ca32a2186cb830619222e5c48bd4911303ac3ee4523876627f20a6c51b029a166c8d890da829b148c00a8087029921ee19d8a5a90ef0f24006486986ea2d9c13742c7858e08b2433c2e503d521768198bd490931e1441bcfd90e9920be37c86fb001920a624090a0903f24b40be81a500b20d6a40ec5b517012046220888b17b51fde4ee85c713d10f561ea8a2081331c7c38d8511142627744e38099146511664148aa9166e20944538621043a30740f98edb08b22bda37fca1713da27fc4ec86ff14311fc64f2914713b1030e061807e8fdb00341ad86f115751f860d2877684f709ec51645978b8e28c2065ce0f1036032c2cb47d193ca1acc4f0403d807a27121e7c3cf0b7a) (q (ReplayFast.packedGroup 6 0x3ac7a18bc9030e134e2a287150cc109ee343827a88e31e9435444639302251c533445987ee13ba217c06900ca16c220cc15106e90fd675b835b0b250bce31382f311a10eee2a18545063210ba1c4c08102ee05cc1dd849b01850dee2ce814f0bb22f02193c01704fd0c4e35a899a85d7165c63389ca8437086c36e83b515d10ba60f9838f17aa332c18688f70d760bac174881b06263eca16ec42502dd079e07581e684f727a43428a1f04f619b452882dd021610fc4e942dd8d0a287c4f4866d14a227f433c8a4b03e611042f388b316c201ea13dc66d145a008413d8685143e2944220867900be320c2f340df81be150a165cc1d0a1a22ca14dc2f710e209ac53f85a884ff1aa435684e7093909ce3ac89f713e2148c4ea88a30df900462db801084b334dc5758f98825b0cf42b2812d1111095e37186a881c30384061425384a62d9c2ca859909ca0032129c14f153908061ca8c971e3507c6758854e83cf07341048b3f0a8a0c7c21287b0839b0c840e6832483b3079457b41cd88e21ec200cc9d503b227ec0f389f7043a26fc4c8892312ba1cec47088e711be23ac5548b0514de1e8c12589eb03e227c400289fd0a46073400c8e491bce339c16a83350d9e2eac07d85b504fe0c9c4fa41f191be2e4c53789fb043a264449180ff0a223f1c07e858c83cf07644fd89bf13aa079c100873911be2e4c07f85111f8e32dc66780fd176a1f3421b85b513e627f43978253074e07c2129cc4101fe23ac3d188e1117e2644491895d152e0cd467382d50e3a084c10c891500ee29944fc880b14f620a412b86b50d3d08460f088bb001908060ec8b2513f5079e0ec89fb13aa27c459289bf01fe27ec00289fd039a148c4c8892312ba40ac84e83350e3e0bc415b873911be2c145c98b4b1a6e29943c68f070c2227b20ecc66d0d0a27544fb89bf087e27b20e6c7590a462bca0e1c21d04360c520c6c17306e504de14a8372804b19e401240ef887e273a012c0ef004a1e0409b8dd505961bbc3838211001904de07780f98de20782077c68501de1e0439580250e9a0cec14d880101f2001409b866d09e20bb40028a33139a1444620882518da20744c9413789e20bb431083a9026e277409a89bc826f18843268099119504d62888ff681df1a1c002866d01de28cc288872b0f02200427889f706f60ea407c89ad127e25e409a89e30196225c88e8b810b6a0762077c0f90c421a143c0872b100213c407789ed0d0e082c4ea40ef8d0e03e434287810e5604d43368801000a03bc002872b0f02200427885111426277422c824a81df188427887c90f8e211c46886ff10662a6459b8aa9104a205c22086cb173a30c42ff865101de2b5450081ed03ea0ea40f7915f0266378c53d840910a20fd209ac72b0f02200470740f98e5603e420c8a5b0dde199a07ccab509e203e48cb89f500c60014518893b12ea26a401287810e5617b441b866d0d0e043452289e105ba20944138b2d16c220c426a883d00f6079c4b3915f039a378c0998135026e1e343c887550fd6201c35a81b704b20b4c1ee40f98f021cac012874d0676278414d89cb0cda1a145228041887e285a012c66d0712070c1d3855d0ace15ac0128041104a220c34087590bd203e44ec89bd19b6278a07cc0f909e101064188025071213c40e183a70eb215742f485670ad60bb40c68a19144e27344238041149a18bc31882010d02278a100c0ff000a28cc4d6893f12f20bb401f8a9710561f6c4068115123a2ed4064837f04a506361c484f10eb215742f485670ad6010417688470c5209cc63589ce808300940e186bf22ea07845c04025871213c43ac855d0bd2159c2b58025142e29144e5844118d63012012c5ed0aba15ac2b3838909e2009402086210eb217a4176846309a6264a020c7590bd2209442d88831166215c2da8b8104e6010462089c280833b5442b86210882155450082d715da06343df84610f5611041768201180a0102012c4f10eb217a450c8a2708260bb48e78025223a220c269cb810b6a215a012c025144d118e441838909e21d642ae85e91bb50e260e183c9078e00343c0872b03c2414a0e1c419038509ce50d8cdb139d070e37d85670ad609cc0e18a4d1436273c343843f13c9070e278846305da09cc2ae856b09e21d642f4837f07120ea44128b2d1062211c0e1875488c715742b3856b0f0218a43ac85e908c6134c17684f089a719343f3880d10ae16d43bd86cf0d0e1b2c4ec446389e21d642f48629119510663c08431083109ce3c08273083307846ea42cf8dde21dc6ea4237942e276466589ec839f073c22e84630d0a25ea0e7c4630d2e01cc88e8bb914b2241c6cf80050b7e0ab453c87d10e6e23844738b2d108a2cdc5548651059e08dc4c7850b0ea62cec6698bd9108e0a2c5f480570fbe231c4278fc907d60a9c20c81cf0bde1acc58884d30dc108de11b89071b3e01cc53c873711be2e4c4738aa9166e238459687d1055a00142df87330d2e447452c8be517aa13841bc88db05ee2b8c07e89b11622079484f40fd8a22172407e8552846f0ab41678073223a1a5c39b88e71552194447089071b3e00142df8bb912ee000c11b898e859f2964036806f00e226c211bc73711c22cb43cf80eb120e367c40289a10f06118c4bd850300e629e439b88e715522cdc4708b2d0fa2) (ReplayFast.packedGroup 6 0xbc02684788cc301340178c8488c3013401784608ca301340178bce8c8b00bc7ae4631809a412a317c02f1c29187e026802f12d518460178ba48bff00bc026894c8bdf01340178b148b2f00bc4cb4581809a00bc4a4456b809a00bc78f454f809a26da292c04d1e1d13ee0178e16881700bc026840a89a300bc3c94465805e1e321fac02f0f210f2e017878a86ab00bc0268a64853f00bc02687be852b013401787ba852700bc026879884fb00bc02687b480ef00bc0268076849b01343cb4235809a1eda02bc04d00ad078e02687b28377013453d4195809a2fa2095c04d155d02560268aa6801f1cb4010872b0e4a1c8c04a84650c8a18142ae812b21da2dfc0a781950d62003c150829f052a0dbc0dd8e6b016643e40f141bb8c0a101413d8687058e09f40a888d5083a16d40dd41958e5a008401d80948257025439680210d061a1c39680210aba181411a81950d0a04ac87342358e5a008430284650e461574342891909ea12fc93a87a51b4d07de45089be812b1a1404a40d9839e1d3c4788b051756448c2de8794812b19e439680210e561c94391856b03ee1b9c22880950d8609341fa92230d5a495c278852505261a1c025823509f60c8c56c80d900fd09362b581f70f4a1b3c395827b0e4a1a94126814f06ee0dd41d383791831094e63d8466849b15ac0fb86a509ea126c04a86e90d9e1cb4010872b04f61c8c2788a6b12062cb43a0854523021cb4010872500fe07fc0f18687045902562b581f70f4a1b3c39680210e5609ec392909324ea124c27a86a50a9e01ac2c0824d01d2441c2da84f1012a32b44f689f706aa24120fbc56b0e5a008439182530796424c2cb83f50b261a9c0fb84d1134d165e2b583cb21fa1cb4010872309ea1d044bf43cb8e4a1c8c36188f50d524124147873f0e31094e39680210e4a1c8c1e5835f12a643f40a4859904a605cc2a7456b8e5a1cac13d856b147a285451f844107660e8a2c6c8a113850d566278ba306aa119c4e5456b8e56073c686827a8aa71ab438186ae8a9f1c8c7e185430ac213d2268c0171d1904ae09587a4877f11041df412b80961d0c09544658b3a00820f5c9ed10ce2762031c9f500c607ac4f041bd93ee223c4f1412b837a1e142b5812b0e0e068c30e43cf8406314435883cf039d0f964548af6879f076c2a9832686973fa4259832685c31c6486b82e0860f0c1c5274333a0fa0d2c83f4329809a00bc22086f6860f283446589e683ab0bb4506403594ae28345278a490c4220d2019c6af09ca1d2a018c7b10e4e158c075854e805f00bc0198031066a0ecc4c2800503aa25b2017c82d11d600bc01a41d583aa00be017866d12f107562888ed5101a23a401ac739130100be017896d0a2200cc018890d006a07544c083070ab2220c4438b2d108a2aa45ba865b0c5201343a787530aee15e414584a702ba3e0a183c5c70b6e09ec012897083ab00bc4b68511060d00be017898103aa25c40028985006a00c42de8d3a83ab00bc4c08031006a0ca44b281d5218225a2194c033006200d439a88e711be2aa45c9865b0e3633620eac02f130200cc01a8e85160225d2017c64d0652008432280c50b3a146c017928512ba07545948f24805f008432280c5006600bc018803512aa3f4c08a871f11021f4a194c005130a25c44428005130a25c42de8031006a155a183c73b18de3b52060c2ef01810b5e391855b20fa13842a1861f00d603a482f423b809a2e4c7188101160a1da43b081d306523b9a108c6e50d4d08161e789f2823309ac131814b02821244035409589e2396c535409181fe0ccc19a871f031e3162037c0ff07660ac2026c06f136a0134343898c80e31cbc049406f8e7201bc0488095060e23a43ce8070812b0ecc04a409196b20242049c78314b6348437782108123024c04883e31b720e9c1d9899513721e0c690891280df01bc04acb591bd901be0378fee811f0514035406f90c20ecc4dc872f00de0b5a038c9a50b6e498a037c04d0d122632036c7230abe432407484d0809f013c028ccb503fa0392027c0eb196a0814864404d823226d4036806f009e01c40268051012a26bc049808f043a2b7411d41198232264423283e51bda0de41bf83a7132a0bdc1d989b90e5600943bf87790eee35d42764465907a1ffc036806f009e01c40268051012a35dc4d74119871e3d4c1f240958cca04644c8804f00e20144037804d00da02544be858d17750466232811905ee2654049809107522d641f14567883a14fa08cc66d136a04640f285668233013c038805100de0134036809512fa04644c8858d0cca26a22c6c1f3175e2dbc720411988ca165c39d88e111d223ac58687db0f4603140478091023226246f680eb133a01842c645978e7223ac3d18f3f07c916361d983068acf1cdc57a8e408aa712cc3564095812a119633689b4812b1194049808f0e6a239c59b8bc50476084c04780950dc619bc3318bef1331153e20e854488cb199439187250e5a197c4da84650cde2662232c04f00a201b40378071009a2eec118808f012a1cec47388e9166e2f143ed85ff1c8211940f28405082626742a783230a8e006c90986a70d5212cc149806a8a9f024406280eb12822622005c00b0be51436131837487a7126c091922307a5139e3a9874f07261ae43db44e18ab61c8c5ae433f867e))))) (q (q (q (ReplayFast.packedGroup 6 0xce42b180470e12424409442578e4e01420e6c0eb0672081c0e6420f939a004451941ad81da0e84035414da15a039209bc0e902f101ce2b1854880733f945b3400f8a3600141bd8039001e01cc17b8729005a073c0468a570522411a06ccb2d009101ce0078073000a0dec01c827b0d0e19b406c407380e6003e007851b1046126c75b909304c6488c1508f7280e700141bd803900e602365eb804880e7295c148845d09ba192416c4049839e1d3a007c049029e01cc23982631782001417f88ad00360234007800504ae1cc2046c2ff172d003e0a7807308e6001417f82af0092098c456839906f20dec0d0851b001e09ec7da80c3018a1d4c4788b050bd62eb44f9407380920bfc28d81a50346160c09b8eb680930bfc28d8049001e1ca2024c51b05fe021c0468d750b6a1ca4002837900721cc4039875111ee23c45ad8b050e7214a452b4039829e021c28d86790072012417f82af06ee424c2398eb7034604dc24f844f096a076c5c64137829e0dc4157849302420e24035404980921afc53b812304c6424a024c425002e19e401c814f010a10b417b8049026e11ca024c66b009104de00b80850a36424c137854718a63dca024c2a90c960a8409b40398072146c0d2814f08e601240d6866b0a8a2f0426981a1032e0dec334841f0cd215ca024c14f034a2f0423984d30a7200e4334814d0cd6012c1a18048829b146c0a78bc10a7a14e42d28e93187a05340b7865f041d134e2d1860904123f9c3358c8c88d302040a88598820b04147f2826302a21daa20dc1d511a10cde35b86b503290a465208fdb0b6e001451b4131801a026c16188c280df237c5c988e7155201063cd8554805b0104007872b04f61cb40378a2f147a1444016833704e227ca016c72b001e01046df827b00de2eac4818845165a24145d18827145e14443968a3d005a1c9439185ab0262411c3b28d9d0ea615e42bb856d0d6227cc1bc812f08f60cf43d6837116ce0dd4560831d07a20a440ed80dd009201ac20d8469080501be395827b0e5a2eb4482890317462cb4037833709a62f544fb89250b1b1a144f644d3866e003c5ea89f0866f00b42b28041001e1c9439184d280df1cac13d8bad12062cb44828879005a01040078dbf1ce2411c3a98bd506f20e441c9806f13e2288419e8bcb158101be020872b001e240c596875306f213c42dd8845120a21e4016810d1b7e1c942bc8577025e129c1b88b6707a205ec03781390fc61f943e7824d01ae008c5b2406f801e16ec4828ba312061cac13d872d05e204044238e47066e289a016c06f00821cac0078dbf04f61cb44e389cd1392246c28883b3175a122c481858d165a211433f85790aee272c23d86211e9e2fdc4468aa11ce21d4c01686b10d720bc41c986a7032a1e943ef817b027101be020872b001e09ec0378241145d134e7a280eb09a6387219bc5110e56003c0208dbf04f60cdc44189030c9e156219bc5110e56003c0208dbf04f61c9459688450ea615e41bc812f1f820dc448283a7104e2e8c19b46ff8006220a37bca3317b6284a19bc3370ab10fce1f984d10fc91a7e28889f086773574513428995a229bc38b42719faa209c3b240418d0a0102088c3cb03290106007872b04f61cb408886f70222003c02085bb0e5609ec3968271067608741448a1313860ecc2e3844318f2215a19dc00f0e5609ec1d987068513010400785bb022209c4144872b04f60f644e383b306150a264ed89c507b22842138c111001e0104395827b0d020ecc1388a211aaa0ac2138c72b04f60ecc0078271138e0c2c4e142718e5609ec0208a8b01fe08c400785bb0e5609ec392806f126628c450989f10c42110419d8271117a301467284f11106087c7f288a7161a2cb42508cd508262b3431d82890d3d0446343810d0082003c395827b0e5a1bfc19e8111127e28cc51382cb87661bf4001890282231cac13d83b30e5609ec00787070cf216ec39681111462284c510862108820b2a0e1c2950329044633c86fd120a22a44138c4f173a2a4c0e1871d02211c1e4ee89d90616276a37fc00f008216ec395827b0e5a19e40eb83b300c6188437d878f13d91bee37d89f1061627ba37dc5bb0fe9075e0de8a44808319e4020413d93e232bc4f64041801e1cac13d872d03ae04f402086f7946601bc4e640418d0e075c09e800f0e5609ec02089dd00de26f2020c68503ae04f437b804113951bde10e872d0d0a075c09e872b001e09ec18a8a1312560c0218ac621043a02642208c1d116622e4453880d16fa30144e383018766086c18a41d78e56003c2ae827b0e5a1a1c342806303d606f40eb89f11246148c4ea821b043a0c520ebc4410c42003c395827b060227743fb851103ad0c0631087230601139e7f086bc81831884550402f805e030211dc02f0475013602684e688c7013423146f1809a3e0a189c04d062512ae017804d0955070e02681c285d3013401782e889b3013401784d88dd301340178928817f00bc02680be800700bc0268002862b013418a46e7805e013449c4505805e013428242a7805e013415346cb805e013443f4163805e01340b140a7809a029a34fc04d21a109d60268274805700bc026802a83bf01340ef4697805e25ca187c02f061d049e01781268307013401781828d0700bc02688b08ccf00bc0268e1088f3) (q (ReplayFast.packedGroup 6 0x35ca163c687058e009413d8679039e29a447b8c4f11521a148a68c890fe10b1e33c81cf14d223dc52286871e3a278a14ec02504f600f45138687053907ae0508330807b19e401e41af8b8e39c201ec685005a06bc0f587851096149c3368021004a059c343827b058e06bc01281eb0cda1e1401685270042059c425827b007a2414539403d82ce142c3428527035e009413d88a910f22e8c5ce852d0a560bac01e86350d76032406887c905de1b2a163c50b0a4e1d3c31188f7115221e45d1852b05d600f420684150826032406889d90b022862119c6a920861c620f5c1af058e19e43428527004a09ec33686870042075c03181670c42142c1c7875303d623dc2098232858f06bc012827b0a461a144f6867913ea149c33680210df627da116c02d109107ce0f98658845708ac11682c70592214a13bc47b1fd106be34281ae80b32e04372877f005a01643f087ec835f19e433680d50b061a1c0028167088e127c88e8277035e13c213bc1cf0a160bb468a827711a21f9c22088a510ea20344218a1713b2321c6238e7b1d7616020d7c49f0b061dfc0d780050a4e00b417b83431a420b843bb84ed033e337c21642e18b0606bc17b80050a4e00b466f85830efe0d0c01687730e8a137c0d782f7093e0354343866d000a0b84034844f018a47b414b83ed0e31113e293862b11ee0122170c5830efe0d0c01687730e8a137c0d281af05ee127c0e7844701aa1a1c33682e11e82113c26a8728889f08340d782f7039e03542278cf106420de419e875511f61e7464087bc89ab001429380c5016e18ac00a88f7181a21a224fc0d50b0606bc3bf866d000a149c0168b810dca1ddc0d287ed09ca135435886c30d8214e44d388c5093d13565c084df09ca00b43bf86e50eee1a1c35584f3051e0b82223c66d0b06035400281670a16291450c8a950ee221d452688410dca15dc23d8b03148a28641f8cceb152906be223810d0cda160c0028167089e163422780d50b0600140b3850b17aa0e3c26a855111ee23c447d8c9910f22e8c420879d035e31842bb85791c0234941eb84cf07e213dc55b886d0fbe16f22c6c9f71246163437f8924888f03542278bfd0cda160c00281670a1627344df82e5088e22644e544478d0226fc48d866d139a03542c1800502ce142c22789bd088e19e44e5444785ca09dc3108f6d03e6211c3e3872111a2473c22387fd110622cc54c882110ea105412d891711fe17ba1f8cec3168a380473689ab07e1160e33c85828b7b028c0ad81388b07113c29385bd0b7e0d142c145fb81aa1d822dfc5bf0bf609ea2dfc6430b7e059a321c527068916fe13d8903165a012434787530e9e0a2c422850b0b7215dc2bc84a702ba190c33685be8c8724ec37845bf84f6241443c8a95125618c450c429f824e0a7a2dec44f0ce609ec293802102ce16e42b6cbab120a240c48488790f3a2b8428fc5f3036a000a227c685089d135642e8166889f19e43368a3d142a28ec06a8a8e838f05b40e34419882a3182105cb63089d07ee16081fa83231dfc599410585f2064206ac1051b7e1dfc10540cd819a035408841058d0e0414278800504f613543368fbb22450416002827b020a19b48914105800a09ec1d9802d068a041420c87fb1206238c33c9116820b146c00785b51bf61e947da80690d862c2428f810502a208141578bd5074e23dc4138bff0bd603dc4ab4343805a0d0a1f4c3e9147913561f489de883328fc1f4c5bd0b6e09ec002816684170fa413d85bd04150fa610580050b6e059a105c02d0b6a082c33686850d0e19e41f483438ef21dd41e486ef06850fa651e802d0b6a36fc1a28795001e146c6fd8fb50f4a1b0c1318b090a3e1aac20c90491855082e2da820b1b7e19b402a420b89e219b451e820b147a16d43148b81147d082e3428687142a082c4ef438194ea153a196c8e111be13545378682808f011c19c87c5133d0c5611a8814850b0e4414288f2859f0a644b741678d0e277433c8a3102ce27c416785bf19950b3e34389dd02ce27c433c8a3103e60b9403d866d102e28cc537832c82cf059c2788685142619e4518866d14661884343820b13b9059e3428a130cf228c43368a330c42059c3bf868713ba00b41a482cf0b6a10fc2b68a85138d059e0b384f10d0e277433c8a31062a0e044f843158c8628bc3c2802d10960c520b3c64f02ce0cf418ac27b0d0e277433c8a310cda1a1451983151425059e3218a2f005a059c2ae8f6482cf19e434382f7005a059c29c894482cf19e43438167073600b418d866b1d560fa40b7466b8c8628bc01686698f0a212a0b3c2f7063e0c743a4876b115a03c40b38013002a037232fccfb1465190e321864f93e219e45188687111e2772321c6850b06288434386430216271a321c8a104f5160e2f68dbf04f619e451889330cda28cc3188baa88632dac18942cf805a13c421882cf0ee915b610e843f1022271c2b285ba8a7b0e9417f453999ba3632294c9e713a20f6450e40418e3e2b445c980408a2b211444144d39386237450a449f85ee2b147f28cf0865b08740168a931f160e9c196827a88e700b417b826b1201079e2b2833d03cd11760728546889f0a5470d441f80d2190a1d0c33921c10e2603f854283cf03ac0f38b1301c90dee4e480ff0a290d0e016835b001a47c46ea412981d6) (ReplayFast.packedGroup 6 0x1cdc46f8a6f0cfa00dc4ee4113968e04840cf8169002503ee07d80070dca178a07dc0f91466005c429803303b603ec08986a709ca12742598167000e28dc3918a030e72044c47088e711be1a9c72c8aa914de139417689f1157a192c1828a310d12258c4ee40fb90a603ec27286a702271ac45018167131628da07dc8531406005c01982ed03b603ec3538abd140603e45198167146e1ce44708e5913e2363432585071b8a28c207dc167197628da07cc017022e1bcc07c90e3125a00cc0ee80fb122903e608b86f30e5e005c08983a7022e05f407c80fb998e045c00b84e320d6113455e84b301f611b42a440f9822e059c51b891504261cf446f8a6f1b7a03e4501411782ce28dc0038a2f1472045c1d38d80822f28e40b38117140628dc39c88df000e390c51741178dc6214a089c033034a07743b6826681f703e450180c5000e28bc21689f101d60af44e340f98de6005c429826b22f600cc354870b16d9025e0d580fb022501160e79030800f08544f880450766059c51b80070e72237c5378b0511c22cb42f6893312221d7c5d58b550ea60e4469b895101f2054c15b8442808b01145098a3902ce28dc003873911ce2aa44708b2d11be24cc59d8a0300e214245198701088202fc3cd89dd0c4219f4518404594721e0c0b38a37000e1ce44708b2d161a149c28185091676280c17b8071012628cc022842f188e1d4c062837915820c8c1e782450cf60832022c45502ce28dc003873911d21f6c46f8b9314de025c2f689330c2a186c2b481a9138e261c4a08c6701923f1c5da8117088a194c84b82ef005e119444a87a90ba6011410e8090842b059c5f38a36800f059c51b873904fe28e40038a31042a284c4999021140601c45198441017e127a003c167146e1cdc4708b2d000e01be59d8a02800f059c51b821514261cdc46f8a6f11ce2aa413f8a390f06025c49980711466188423384410d9e2c04037877b04ea0f241e384c5000d0c9e7f2842b0c96080c18d845c85af00fc06d427f9442085450982d704fe0d8c4708b2d0766339c45388e711be29bc582893316b63f544f8875f0d9e0bdc14c874f0d620e441bc8b5515520c9c518819b0d7206540f183890646079469b87f9052a00bc6b64389a0fa03b40358da90a0201fc2488a5d09850c9e0b389330c660c9c076806b0cfa128433289dd0cbe1bc2193c323063e041410380e5184d0b5e0b38759144209fc14c8379071e27c417b82d703360d7c13185e485af0bdc104867d213d0a660b38be5146d09fe0b38a372046280a10aca210cde28cc10a8a3907660d8c47088df11d62d6c5968b050f463f545fd875f13e228d4367827f20fa2cec1af8a0284ff025c281855b014e185c0d483e106fe280c0b28da8842b025c0b385030ab628dc3c18faf0dd60854372867b0119085604b87830c3a06a43bd83a7032e022c364837f071e280c4f882f701d60a5c2a58718836316b40b980ed0b5209fa0cdc167011a28da095c35f20f903e60b38a37126614244888340814f03942b38326812f025c51c85b502ce313451b409782ce28dc04b8be713e1025e0b38a3703c2025c07c80a701eb02e439c40a7814e28840b38a370bba078404b80f90b6a24cc501807101260a645198a3501ea284c69e873b088218a447388df15522e4c7688c950cb61b4c09540f585ee024c3c1850309c20b5c7f2846e814f059c51b81e1054a025c07c85b512661ce407a8c75020602e450180711466029c177844e817323ac3d188df14de238441883a905da0dfc6958db906a2084c0d8409783360e9c0b38a3707120f1c50182ed012e284c344866f13ba29c4519409782ce28dc0cd8389017228c41e38a0305da0e9c2da893308aa1cec47388df178a2aa45378b931a563104768809713ba19c451986f708ce1104341821f0d2e13343d3409782ce28dc50188df14de025c0808103188234ac2f68933042a0f2c3f4837f19ce06dc7b440b9878e280c3328c2d146628d4314867b1426110405c849f8cfa27721c4c167146e28e42da83a71699066e0d281e107a103e60cd80f884ff0e244f8419b82ce066c51b41199aa209fa07cc0f91471023e1348263023200342468afb011d11e635c81ba825318844b086e8808f158c0238128889f04042a7444787620d52216c3490713059c51b87391f22280a1b1c1671bad0d0e0b38a370e7223845968fcb0a4e16ec0b38a3712660a1c1c981e30e72237c4708b0d071e27c41bf8a0305ee0de40f283430a5e46d44f84343881a18dc01788d0831f040c198818f18e90d0639c88df16960a544a8819485fb0b9439c88df14de2c147c988e116c22cb442382011ade0cc44a88fc70a4a31d209dc2fd02750cbe47b88f1104e2c143b08362864f03941c44123801e048c17f815106ee3d54134800c84cb23844228b2d0e9e09940bf42eb8e362cb44228c5a85c31d3c3a98911051612b437842c984420ebc197415391d61e8c46f8b0511c22cb423c819503761d7c26c87eb02a50b1e10e8c1b0e6d06f6522803d144e00b4449854d067a06f20ccc1991ea20714033816d02e2159467c429d836632620f8c1f10a86151425e85af02d62a7a0ebc26b168e03061a0832680c70c0c33c80630d0e075a031c29d058e0c0c2ae822d0592059c3438679004a09ec17283b30182018a164c03b1686))) (q (ReplayFast.packedGroup 6 0xcc42980e505ee0bfc35783f90a7e159461e8eb10319037e0198ea101e601ac35482a106de16bc17b80250d5e09ec0fb85230445030606f80c101e7130425986aa818300cc06f8ea10181037e019885301ca00b42a185470ac20b742d940c186be01aa019c0c106d600b41b48d91006603940a880b3028a06740798d730d56037c24e8abd0966151a06fd12709ca2aea019c0c106d600b47da851b06d236440ce80f30e9600cc5c091268183037c0cb815904d616a406081590b521ac41bc826b002e037c1d3823d048a45ec37c80331701091606a82d904f508f60ac80df04d6005c01291270e061d2a0f5c26b00360d2a0acc02d03d636441b38553005a07ac6c8836701ca065c06f8001074e12441fc8497042a09ec0ac8983044711ec00081f70d3e171c3dc86fc83ef19b4031415984f60d242ae856501aa1d8419789050e9e209c358837b0d5207dc3678c1702b108561e483c7057d07ae072802d02dd075e08480c2832f037c000802d074e075c28380e508e616a41bc8fe507360a6c36790d301e6065c1e4827b0ebe240c596884503920d2c7f4847b095e07ac06a857683d7157430b41d7805a3292079c82f1d2d037e002800f07a2037c161876b1fca124c59840df805a146c7da800f000a0e9c89383d11d2e03cc5e085990936037c0eb855d0459075e007835a81e7001413d859d21262c2407983790ea623c458285fa83770d940eb40df81ca159406f41598b72144472f8909108615dc2bc879d120a1f5c23b801d0be617c40ac8dd309461f7c0ca41b19fca09520b1cbc502c5067e11c86fc833714fc4ac8546830713c4506416784f6295a08bc48308fa0442050c85305ee350435f83270d4e023c5a940798376402201bd01903c5001e35f86a90cf61a9c82490e88003059c51b8001000e0e2c517400b814a07aa000c21513e2045c50182f7006e08544f88007145e0d8c47487db00f208544f88001146200dc05a8a3914062a24519836311c22cb46528b4f016a059c51b893315820c8c10389dd00160d1a01bc167146e08544f88001146224cc510873911c2237c5868b2d14de2e4c4888b3b0ea61d3c501837907220bdc01b80c5063e0c8c1038347021a16ec29584ad032a078c3e780d7014a02845da856a806f059c45b8a3680170ca450985631d91000601b8a2102ce28dc0038a2f0002271c39c88eb0f4623a43ce88e1165a2c3445381b51266244414287530e9e1ae402b887300160d0c71f40fb8e3618dc49e400181f600040b388f3146d03ee0b38a37006e288439a88e101f61c6c38e8f8681f700dc2dd803702ce28dc0038a2f14421cd447587a311d21e7447080011266211c01382ef01f60ebc35d806f03663ad466985f9081a11942cb40fb87c240940d9806f8d96334a000c215006e04340b38a37144224cc39c8391072623845868b2d0e9e1ae40f187cf000214ac2878532800304340b38a370e722384596874f072224cc1c986b903c61f3c0ca8b0d081a01bc000822280df2cb43a786b909f63e241538bd8808738fc005804307b608f201bc167146e18cc10a89f1000e02d401b806f0e762384453818301d60a641bc837f14060bdc07d8323146607941068af7083e30820c1c167146e271c5f28167146e001c517806f13ba0854293893306fe0e4c50180fb14661cec47587a3036a0a14474879d0fb61e8408785f903c6015c26587cf10e60b5c27b406f8a4e059c51b821513e2001c517893300de28cc310836311c2239c4748b2d15521f6c3ce811714060bdc5fb874f0ea63d3c35c83790726078c0ca80570f9e231c4398153138e06d43d080db0bf2002c265845b14021b845bb415381d6459a08bd02106c501be0b38a370e6e2384596806f01f728e439780b5042a32944f840378c6600dc0cd40b5816a039207cc6530aa9038e35b838711e502d60b38a370e722384596803700921d3c3a98bd50d620de44f88105040614d43254079818a03ac61489c6806f059c51b873911c22cb403c8037016a28c40718a0304d645ec37c8ac50d8e1aa425a806b0d6206c43a88a6906f204144f840e391be29bc4708167146e00dc1d380f91466396417689f114e20cc417c820313ba32d44c340b591be29bc4708037074e03e45198621016a280c72c89f105f20bb4071833113ba261c0fe8cb4816b23845968079006e09ac8bd86f91a1e1aa203cc037074e03e45198007145e059c51b8933147201e4135836311c2239c46f8b2d15522c143af87cb16aa1b3c2e18da90d52055c35886bf0ea228c43748287071901e61e6803781f228cc0038a2f02ce28dc499803714621cdc47088e711be2cb45548b05016a28e465e80791406184c1e08e2b0dd101e651c807910a502d608b80b502ce28dc3928037146203e4519873711be29bc3108a03085a038c4f889dd03fa32d462089c6816b03ec05a8167146e00dc51880f914661cdc46f8b0511c22cb40038a2f126628e43f78cbd02a627c46c68ecb16e21f2c0c18a0282a7059c51b873711be2c140038a2f197a239c55488e1165a24cc7898e591ade280c37485c30f9500de07c8a3302ce28dc01b8a030e72237c33e8a6f0496277201bc037022f1b944294037802e059c51b8037140609ac5a3812106f205a477e8119069601a41938daf13e207946ad40379472059c51b80f91466) (q (ReplayFast.packedGroup 6 0x76c2ef400f8d0e02f4007803d0d0a2842007c0bd002619b400780b504f600f495340b5817a009405a803d144502d605e83450002004c319800f016a24940e79006817b1a1c06080d5001e004c31981cf017a065c06a800f0c66073c336800500021a1428882371822042c4418856817b03040078013017a19b422080e9000a00040778883116624948438b7481df18cc06c40e9817a110400984550182003c3368c710c6609ec3ca83b3175a0e8c4828c4f02c1030605e80130c6619b4007802d004a157403187850d0e1a1413d858b076611041d189f913ca2a14077405180a20cfa05ec66d002618cc007802d017a00942ae80630f0a1a1c13d89f70d0a278c1d98a850b16273407f82b10002167425b8604817b003c3368a4d00261acc1f48a3d016a09ec1d9888d05b22284000838f139a061c4fb40b58cda004c31980050efe06f410740138cda004c33c8a4480271ccc0098167004a0014000800f0d0a19e40e78a3b142e3044441892481470e6c6d740138026003c33c81ce80cb2e8c4924013876622ac3ac866d001e1d7c33c8588801f19e4343803d001e004c3368a268027004c01e800f13b62894497802504f60d140008b1f0601004e01e800f125e0d1400083490b76035400989ef05ca2f541c785eb11ee23c418688270f9221040f781d10af215dc05183f30b79004e00783450b76000406a801306f21d4c47888410aee11ec1cd80651ae60842009c00f007a0d142dd8a2301aa32cc4e2833d005a14e417b806500021eb418f831d018a037465283ff080202d447b88f1108215e4097837506e22d9c131801300d61a9c33a86c507da1a2c31540b580ca1d3c358821080cb00f40078a23125e0d14000868f069200b413d83d5111a2eac482890317462cb4422875317aa0de41c8839313de0bdc2dd85390af215dc120812f094e27141b88b67032a0cf41e887df10c60c7c0bd80dd02720f9c0808487099e1562019c3eb094a1a72009c6f90429003e00980d5001e146c05a803301ca04845a3812f06f2044c28380c10d9e00b4032877904f61d744818b2d108a072413b857c80cb1c1406040138066003c07281210a362d1c0b48013032607ac089855d0c2e01947f284bb095e3fa2032c121168e05a40dd400f818200b47da8065001e052c3d2400f80ca00cc0168d9106da03a435683f9001e3a84757400f80ca00b46c8836d01d21ab41fc84911f6a003c17b80bd0b5e066a05ec065005a36441b680e90d5a0fe42ae8545018a02f2074cd73018201940a087a480cb0304381802d02de36447da806501d2048c2a285470aba0442091c421026e01aa088c561005a003c00080d51b22030436785370b5e124429e843709d61144379827b04721d72079c5430a8a10842d740e9805a3ed401980c102de003c00080651b220bdc17183e7018a30f42b280bd01aa03a413186a500d61284210853d15061b9421b86cf04f61444399875d120a240c64e843517461f24422828b232e15642bc8627103204040ae811081d30dcc3568ac907f214fa007c00f14ed02f60168d9101821b3c1e98001004a09ec2e380bd102e2c143ae40bd804a09ec17b82e31e4a19b4343827280cb00b401980c102de364417b8fb500ca05cc0ba80e902da0dcc09180bd04d21a94079853b045a0642079c02d006603040b78d910a7a25fc275855d0ac2114400686f301e501960168033018205bc03283f90d4a3a842a3406581821b940168033018205bc0328565017a15747da86ad001e36441b0924705ee1b3c13d85e31b7e05640bc81a90eba24140c6890882b314dc0b8853d034e13ac15f4065805a3ed401980c10d5a003c032854320fa05c40ac81918dca178c0d387a482b3000406080f70dca1b3c23b827a826f0bfc1fc922281bf1a9c52e849112fe01aa060c0c101be0db41b082ff005a00cc429800f04d2098c07281370d4e2974248849700d60afc4bf855d0aca02f40ce85e3034e05c40b68546826f037c17f813707ee03041348159057e0db4016803310a6003c07281990a8e14fc2ae85610aca114405e81c70321066606f82ff026e0fdc060826902b20afc1b6802d0066214c007826301ca41f4260814500d615842b2817108a202f40c8c1a70322178a09bc0c104d2056415f86a30d62037c1b6836105fe0bdc016803310a6003c13180e51bde0e9420e842100d604dc83e853702e203540cc80bd106e069c3bf85e2833300b4343804b10fa068c3be8197a08e09ea09bc197037204da0cbc02d017a065c41b822d0a861dfc0b680f2832f00b42ae853b01aa05e40d481990efa09ec3a788f711f60636413879d0be60dea0acc1590d62037c17f80c104c600cc42980e5005a06341fb84e90a8e1df483e827b01aa411a0c6c15901821a8c06f836d06c20bdc016803310a6003c13180e5032e06340cec77f1519065e016855d0f0a432441b418d8bc61c34277415981821a8c06f82ff05ee00b40198853001e1ac40008da701d2056401683a50a7620dc116877f0e22178c2774159805a10dc274877d04f6401c6b241458a7e260c26084b30d4d03ce2f181a681bf00b401988531201003e1348263001e37ec849800d09ca3d54234836d206903060198853005a030406f87c305fd037e6c8815106ed03060198853005a030406f8d9101660dda06fc0df0182) (ReplayFast.packedGroup 6 0x2c0426b86e1009a2332028c00f0f0625bc52780f514110026028800900e202245f1800f227502260078005000201443728783001201c4288809306be197427e8a4f0076291449f83c70d621aec35c8c390d521a9c38c823306ba125c24682490486027c03583bd0e76055c4fb88e1032a0b9432288468013003c002800100a21b943c191630112144450482ed149e00ec522893f06fe0024006817b0e7223cc47088df19ce1aec35c8a6f1726211c015c6250c4e00aa004c0510dca1e0c8b1808914120dfc0078051149e00248ba4089800a05f40d281e101360b0c48a858507fa1d2a028c00f074e00ec00280010c9a014432e805b011229242888621011f1a24183408980760e9c028865d00b600140009023124e281c28886210e76339c47088e711be2cb44238aa905de0bc43a78f4f0d7206541e58689088a275c3cd82c680b71a3c00780050002016c08685ed0112251c0ea8a1d141a2924288837f0c421d6c010884711a21f24110821f0206040441d88a5106630c41a883530266023c3f48195036e09e41ee408f90060f2c77a87f881130224288808681131c74310893b0e6a237c1968b9315c5021e52389ff1bb62c6202dc511001e016c524893b013a281c39d85c505da0cb202dc00f0c42016c46f873503aa3fdc4e8405b94de2e4c46885d705da0cac66c89fe80a3003c37287830076021c2ed82cd09fa15043ba872500a2185430d805b011207042b8905f00ce151c83f84f508b1022637287830bb61dd43928541059a06fc08d811f1b5235cc6d38031092e030a02dc0870ad204240e08bb720be05940618497089613ba028c6e50f06176c2a0877506be1c9427e82cd098a021c01d8005000241f4028817502e205ac0bb861d0b52016c35384ef0d62022442f844b03ad0226007817702ea15c404491671a910226025864d0d9a1cec47088a717360b94196405b801e13f42ed87830a821b943ba835f20fa01440b5872502ee0dd42d481750eb217a41668089010e193401d80050002125c35180c30e3208cc07b81090d12090c653810d00b628745158a490dda27ea02dc73b11c2237c4538a6f1736000c25c40518dca00142d884b31b4d012e0078a1d1456114c524403b80a21e0c37286bf0d4e00ec00290e909fa2af40258c2d001a0f2402d404b801e01443c186e50d7e00ec87484fd0d4e0014280894f093a19ec332847b0eb21dec4b785b50c0e18042ee825d01be0b1433e85e90096023c50e8a4f14560efc29480c50249023e3ac85e9000a02f40004051813202dc086803b04d21b9435f8c3900a21a9c23d80050002023c1e4800d092e136c874876702de141c072873911c22c3442285771b862b84001408f801e026405b803b0dca1afc61c86a7011e0304325867b0cfa012c1548b53062e3f941cd831b09661f74050856e8183026401d86e50d7e30e4353808f00a2097c17f80af06e102de02886e50d7e1a9c23d8633000a00043ac868f016e17a439c88e111d22c3459688450fb615dc00e8dc305c214aa05bc00f016e1c94391803b0dca1afc04c8c390d4e023c002867b000e15cc3b3814506e207c42588fe4816f003c37286bf013230e41af80b70cf603942b980df02dd02de37286bf0d4e026401d8c39011e09a400285ab01821df41e4835d06ce00340e28729092e123405b81790231030600287590bd2014437286bf0d4e11ec00085b5017b15dc5e3889081331b9435f86a700a211ec04c8005000202d639a88e1108a3e0204cc00500021cd44708b2d00b316dc6ce40518dca1afc353867b00a101561708c6080a3003c50e847b000a000414885110cca293c5ed8515007b003c00280010a220a442bb403b8d7e47da018c6a9011e1a9a016c783059e024a014c52b0a5a034436540258e72059a010c2ed1e75003e3368687004a00a4010800f137500a600280010042003c4d986790d0e01640e7875511ee144406540218052003c278866d0d0a00b401e8021144e284459d803b000100b6016833d004a04b42b280eb030e012c123887b00a20c9407287b10e2a03ca016c00f09e200a43368055005a00c43428681039e009426980d5223a110417683a906fe237468a846b00cb1444031c0050001015646e89cc806300943368685001e13c4018800501aa02641cf8856806319b401280d5006100b602c8687004a0354336802d006309ec00785e11742018a016c025001e0cf4016812d0aca03ac0f380310096091c43d832501ca44cc1dd403181d6159419e8025025a003c01884751e860c848428548805b1a14016800f09e20014000866d005200f45138a11167600ee03288f6805b003c278827b004a03547384029804a00b400280010a2200a4086800f01aa2322016c0250052043400784f104f603546568603120900a601286871cba0094326800f005a2094014402d804a272401e8a23001e13c472c89f3025a1a140254025807a009401681f713dd00b6012803d001e13c4016866911d90096007802504f600b42ae866d0f0a1a1c3a6803b067a17840318827120a2eac2da80550b8e0002031c00f09e20bb47a58e2f1be500ee342866d00c6009413d800f09e226cc4fb83ad007640c416c88f70b6a2e8c02a813c8077003c278802504f619b403183ad13ee1a144f686b100760004220819e80b3009400780588027)))) (q (q (ReplayFast.packedGroup 6 0x144452389ec82d327cc491820502cb144447082650d6a30420b0c1bf027a185a015c71b0055016638f805880831c7402040bf888202fa018cc39006100562ba801482bb15d424e40018b3200020acc595000105460a88000828f051c00041578b4600020aac5a50001050e0a1800082930524000414f829e00020a9c5910001052e2478000828b176400041418baa000209ec5a1000104de2cf800082671674000412d89320002092c49b0001048e24980008103020400041218a360002015c71d0055047e568879a8237040c22740cd89521a6200fc01f01990466034860882272f0c0564111963a02b2085c593000104262cd800081fb087c27d400f801e39da07bc00f052103d6007841a81e7003c92c40ef801e14a2074c00f03a9037e0078462806b003c01a40bb801e02ea06bc00f1d79031e00780c681ab003c11f40d1801e1372065c00f0c91030e007909e8183003c1a340bd801e279a05ac00f148102b600789468153003c529409d801e1e1a04dc00f1439023e00785708113003c5154087801e27ea03ec00f13a1016e007873080ab003c5274051801e2922016c00f0d1900260078a41145600140b389470d1e0a4428480b91ce2060c004800100660e4401680670942124c0ca88cf149e2e7c01d8905120618c443c8b2d00a900ee6b581d3052900ce8228752805b003c4a386490722203c1d387610bee241448488790f3a31841eb85f108ae132403c4009800a15b40b340058d1e1b9401d800900660224016805100b61d642f4800500022f0c03e8dc314460cec0548a2480fb01f451d8a3d0e6a18845f28cc314be238447388df06fe0e4c1c8840d082a21145548b93032a2bb43ef8863090e016203ec5b70f4201ee0018b1880b7003c5248a4f052228ac54786891439014600787590bd20014000868f00b6251c5208a49149e0a440288a2b13ce02dc31080b9151e0ba41cb819503c60bd43ef88630f9e060c61c809f00f621d45868ad117262274576808680f7003c515829114820fbc63080d7081a3204760807480b7001400087590e6a23844538b9b11d21e745968b0d0d1e01ec02d8a3d144e16dc28f407b80aa289202dcbe507220e4c39a88e1114e2e6c5968b3b0e9e21142f486b90c42065452f87df1d6601662bb857b03124102016c0890066002401d86e5005a0f9c353847b00a20014000805b00b228f42db80b480b7001400089a30169016600280010eb21a3c310873517ca23841c98391114e2cb45cd874f009a1ae446681e3005e026a028c00f0d4e125c23d8017000a00045248a4f007a023c31085111122210c018865d0f9223ec1718fb6805b003c0448009007600b4028807d000a000439c88e1114e2e6c4708b2d0e9e1d4c5ea919713e608bc02d4051801e08c40168005000200ec004808900a2290452486490ea623f43d1807a80a31ce446f8b93005a0014000803b00120224056868917ce27cc49289ec805b0014000803b0012022405680330dca1ec40288059013a001400086e5001200ec0198089015a014402c875900590256222854f012a0ebc19a402d8d1e02f449b8a3b1392188439a851117ca238447388df204631441c98391108a2aa45c98a050d72065457680fd18721f7c43188c7013e04e401684870af502f628885b70f42246c4e5862101531cd405b88e102fe304202cc00f0f62290402c801113a101660078a41008e054c50e83791abe2492028c00f000a0004056852700b22904524829113ce003c2888621128e02a404f80991872220c0288a0c8153144405b8397017206543ef80a9088a24844418ba3165a211444f8b3b0af22a9409c40a983c6213428885ff07ea085c46c841701522bdc7fd8ae281730e4c14e40b78d723044290889d1d1d02a62ff81e300f221342f8841707ca227a04ccdc10a2202a473687e7108615e2016c445005a2a8a02cc00f0f6200140008be506f202dc02c8c3900fe496202cc73511c22cb46ce8059013102de3d88c030e921aa2056c00f147a293c49f8a450a2216dc39d8c5117ca238446f86bb0d720e4c4228b93032a05fc2bc8e6d0c890276057815281371cdc46f8a6f11ce2aa442382c90c5e087c6a78b0109ae1b8203dc00f0c921d4c47b881b13f6293c310894705ca324c3e481ed03ea01ec31781b3102502663d090231381022601986e50d52022416081dd1f1d023e0078a0d007a0a0c59d4089806605543378ee5122900ce0048033011e1c2c044408f80661ac401d8005000231440078a49149e075431080658a22372a019ccbb001e0d246b981570d62002401d800500021a3c5208a490e9e23dc47888fb174621043ce8065006618843128a4f052200f42bc866f143a39b4701869c80f7003c28b85190a161c7c4a3864913f6223c03d830f03da07d40da862f102500ce007803b0d6200240028dcb00021d3c4788841052215e4056803d11f61e7447b88a914920d246b981570d1e003c5208291006618ea044c72f103d021e03c85f080b71ae40bf4051908a15e459682eb0ea60d34423402d94021b82004c087001e1b9401d8783001200b45998051000a00045068a490a220ea4310808f00b5021e372803b0f0600240168b3300a21a3c3c1896f054a001400087590e6e238447380b9114e2cb45548927140e144431080870d12275c10e8c371d3a) (q (ReplayFast.packedGroup 6 0xb942088fd50f1e222c43c8f150c4a07d46e4801e803305742fa80190056292c4a8858f02061ce447088df161a2cb45b08b0514de1da466a82010c1e2eea015c01902221ce447088df161a2cb45378b931e2635bc0ee85e91b920b942c7818f0055034e39c88df17262c143238340803327d406980190e72238446f8b9314de2c14491810d13fa000c5c28647037616d40b082ab13d905864fe86e30d1e19342b4850302c2148c6b9815f0ebe19447078d6c83b7000c47040d381a6075e0e787ae81a727f439c8b8513f227d449188e111be2cb45828b930ed2191c7a786e6803300640318169000a01c40eb808900fa01640c180d3070a0f0a0ebc01902bb2f9c0b440c7871e031a00cc019010e022403e8a8b02cd006600c81db0032057449d81d71495057600c81df13a619c40ae89e883bf006408881dd8e72238446f8b2d14de2e4c6b78f1312a2040c015858e803319c400c41db98ca28b20ebc9cb0a1203fc17e41d581fe1f320aecab103e5053e2128382827305740ac814f001903ee00f80fb062104065148a230e7223ac3d188e90f3a237c5c988e1108a2d6c49785e9089216dc12d89210cee06dc5c885f10aee04042648483022e11942688355031a409414082510fca0b44146837d0271072e31481ca805f1c7c1ce802e83a30e2c51141cb91c2211c4738aa911be010401384490701044608889228393051423841c78ce208ca0e2c14f028a05620e1c5cb099e15da0e0c3e3116a0f820dec82701d21f2427f86270c4a052a0ddc5090475040e2e8810318e906e6203848308721f0207ec08101f903be09780ee836f06cc5df407780ee377a0d4c73911be2c142f086fc834f048c000817d82fa053c3d241a58e72237c5828a7283470ecc5a4419d8a8e13d4000419b8a461bf20ccc3c90029065e2dc8c4c80e703ac0394193816a228403e4191990201f2039c42700e5056e2e7815a831b0ebc223415d825a042a033c0171b522b14033815c830f048c356417d829205ec6d4815082f70494353416b9f96298461841418dea05020afc6a706be048c035415b887a155a0a5c1030202037a0a0c12d0d4d04fe0968141021504c60998121057103f60a88158819f171c49a40a3826e04f4035406d827e026a02cc15f00b2018c06880a902ce028c0368089019e02b417b81cf026204dc09e8fe500d60824332832300aa003c0628c1902b60e4c38f833701fa3022098c06d0112142435880cf014601640e782f702d604c40628323020a08240a5801282d701640e7806301a2059c1bc8665001e3062098c6b1019e028c02c81cf05ee018c0ad816b06de22b41ba91270262052e0a4815100d6052c2808423098505ae0e7824f0cca016403180d10152059c0368089015a05aa0adc6b10146016403181cf05ee0344054816700da0224056815b04120a8c332824f02d7015400786291b9a1fec60c82ef05e22414481839310f222fc19b85310d42218c1e5847f15c9056e14782db0d7901660ad816700da022405481cf01460d2402c8665001d016628580590cca015202cc1670d6e02b40688c190ebe0e4c48183370fbe01620adc0a90d6e073c051806d0112033c056807100aa05ac36986d50d2619ec04d8175088218a4285821d05f60bbc1788ce500820d3c0818875108a102c030815b17b905ae05180cf00e2015403681cf015219f431480bd011202b433d8c37013622cc21f800281df16d40ac40a3839e060c0368089015219940ba83a900aa035431488cb104e142c48280630ff6059a036c1cf0cca057c0e7816b0136033c02a806d05c603a433e80bd01460824101907d01ca4a1421f807c814719f40618399014501b6054815f019e073c0b5806d03060dfc33e83a900aa02f406a821d104a2ab4418869480db015433e80bd043a05ec03180930e461444077928501d601b42d38cb082f70154054816701a2003c556415f8152033c0e7816b0136021c065815f02ce05ec0c18e59104a199406a817482f7018c172807100aa0bec0ba415f85ca1adc31980ad076622bc2f5888b1faa072c413866500aa20fc549815f03f21fcc0ef41718c52110479c416b8cf6073a067c0a902f6015431480cf02ce018c0b8816b00a202d428887e7101a24940be417f863e0c8c10380c082f705ac3328050819f05ac028866502e2033c0548055011203dc11240db843a3002067c16b00a205c4067807d01b6021c433817481b71d6405481cd0cca02f402a800f01a2348a067c0a90d6a1adc0b580510a4e05c405a80ad036a033c181866500aa05ec1c9817d01b605d20bec67b0135036e35b86b503c61f3c01f80db0fb21f4c5548b05086105ee3328055016a06d41d9883e819f06d40568087019632640458fd70b8617041da80cf038505de05a807d0022018a0b8c16b00a202a417782f10d6e1ad433d809b02e2059c05a80ad01ee2eb405c890503c62e8c76883f482e3026c05a80ad00c603dc05c81e3022e0fd40b8803c82eb19f405e403b960a2d2c01d417385ca021a0b8c5151da1004e3b58b67002505b60548055001e094c536416b8c66073a0b4c16b0cca05ac397816913e6024c4f58005010e073c4c541698bda05b400289f902d2018a0b6c739010d05ae0028087011a05ac4fb4059908a112446982f1022e01620b5c00513f218a403180870cf6) (ReplayFast.packedGroup 6 0x3040478083015616d4830406f80321c9c09e81bf01ce05e419181530e922b0a00bc01900c6044c08f873711c204140718b2d0272014c3588d730ea20f342f08379027a1b0c46f8a6f1062005c30680c10106349c2da8168802f00646b9813d027e0b7c0df80e702f204bc0378017024a0fb4561840302160c8c12784370b6a0b8c1ac80ba80df35cc0a181470e1e089a029c01901c6047c089873711c22cb409c86e302821a9c354817b1dca1d243d881fb0cc61c8c0a6806f02b2484c051805304c20ef419180dd018101be03185e101c61b8c0bd8141023e1cdc4708b0d020a2dcc596813911d61e8c46f8b050b6a05145d583ab141e292c51685e9013e339c818902505e601ba0a6c01902f61ec435381230d520534035805304c202cc191414d82f6050c1d581468273018c098c09d01f61d3a082c019023e1cdc46f8a6f160a038c3718063024204140998165250a16d45d5860c823f19c4071408381061cea089c66f01c5041639c88df160a04144708b2d013a038c07d9030820b04e450740f98e76238446f884714de2e4c07c401b803210a407585631d921524072814d00360412071c11301c6001408f867d081d047e33d81138222038e0ae811304da408c49385e101c6057433e867b0e76275c4ff88df14e20b1c1448b050e3a1c7c17782f1023e1b7428e850481c70574071811394a2283c2f082ed14e219f44f440e38262044c5048a27038a293467a873912a2040c36b86d919ce038c4d74113838a04c4089816e838b016c098815d1fe2069e00c86bf02f61a9c3d8872901024744856418b84fa428c142416f8e6e237c58288e71552238445f8b2d161a04c4888863f10aa1b443148c350ff617445878aa3056a0a4c0c58cd510d60c4c242869a82630064090816f02664a1439c88df14de183400c816f024204cc942815d026219f439c88e1165a2b9c39c88df160a239c5e290230bda275c4e089ff1a6e392401f844110aa11820b7c01902ba05bc5288a0f14861784176925314e2274c0e689e882df178404e815d0e6e237c582875f0d9e001c8118b5e82d303c40ac41658032048409981a7024a048c199907f0d8638cc03f415d9b2632440ae893f1412472c1bf87391ed223cc46f88eb19ce06ec58287a30c220f7a0aec73711be2c1431088e7155223844538b2d02fa2e6c69b819a814f00642ad80a681970c0c00c40879dc6350a03ac69100e900360e2813f0019006600c866502ba032c043800500b202a40b482e500c6015431485111e6905760ae8086829f29344a18a1b0652279207ec5b702c9021e00c866501fa053c02a808702ce1444138414f81fa05bc5f389fd029e27da0b7c67b0031053e4f68ba9195d03f600c866501fa053c043816700aa02242848270829f0ee407e8be7124627bc4fb8b850e72238446f88eb161a2cb45828b930f4633543238e4906820e444798523204903f60e9801901fa059c065814f02de01640078d050ea1053e00c867b0136015404381330242060c1738e590822216c48180c514d6150c007855f088219f40e440fd8772074c00c85fd0e72237c58281330242016c5d58fb50b6a242c0ac814f01f905be0998121038a1afc3d2805b02f605ba0e4c6bf017a19ec04d8133024201f475c84050a8e192c75888ef039205620e9c1df03a507b619b874e83d7059c00481e780b2003c0688ce883bf0ee41c58be713e507760aa806a803f05540ab806a8033006406581dd000a016404380630a22007c478875683bb0064043805103ba223c33880bc83bb00640b3808700a202b402a862101a20b941388fd50a26209c6278c550d05075e657809a83a7021c6558167016a03445b841c78dc624c43539049038d06ee35d8478834f0484099810a803300646fa418f8d7231420b9c1570d82069a00cc01902d200140eb401982e600640c7873711c2229c5968b9b172a08c40c0c73711be2c144738aa91b3223843f78621114e2cb40be88eb0f46066c0c083b719ce0c540e0419b855a04a20c7cb1900323dec4fb417d8d761d44143863c82e72f9c00c822f13ee27f439b88e71552237c582896113aa23844538e9d124634dc67386e882c30bc4177854e80330064088cbd7022100665f380188273398c5d540fb8d62073c37186a90d4e19bc82482bb046500ce5c98b050a22171c72f8b4b0c8e074c03b401993ea1cec46f8b0511c22cb44fe89230066148c7a78bab0ebe2d5467385b518a21b3c00c812114de2c1432686b1039e1acc35c8195118e1b7c1528f931c1e057c0aa813880671cec46f8b05033627f200fc0d718e5006600c801e8057059c07b8032803317d400c802b01f624ec39c88e1165a404c3a980490e9e0e5434789510de10446002804881f70064015873911c22c345968b6102223c4c84b871b0c4e18946e480fa82230064172802b82d227cc1c589fc80330444015801900a2022404380550c4238b47ea4111805605ca063c057032a21cc1e584f9081210ec22f402b8056289400c8a27067627bc0888a2d000a031a088c92f0e6a238447388df165a2aa45828a6f1e2625844ad8110805705745f3802a829305246b9817c82231734374402b803227d44fe89f712462e1439a8b9f11c2239c46f8b0d165a2aa45828b9319aa191c37486bb0e8e0e3200cc019003f0224284808700a2))) (q (q (ReplayFast.packedGroup 6 0x2f9466988e107260e440118b0d165a2114030874f095a015c126886b0fca3f241f58074801b0014046868f004e08c4006873b11c2229c5868b2d173600bc28587530e9e0a2c00180611da6244406484ad0de200a41778f88805f28b45128181144d003600b8027046200640588149001a032c39a88e111be23ac4538b0d165a29bc3d18b9b015628b45258a5113a6290c7a78621190e24445f281b503c608d41bc802f102a0dc416483a70381009e62881cf000a009c0e7868f00321cdc47088df114e2c145378b93173601ac53989d3196e03fc28885c50b9203e47e382ef05e20252035c03314a1009e0e78121002e0064058800d020605cc0a480eb00d60dc40698155123d007e084801f02420672012c0b102421ca200cc0250eb2005c00c802d0bd201c400280270cfa018c086873711c2239c46f8b0d15522e4c5b9800313b645645148a27043a2dac38984490cb60bc42a7811b0b92370200cc025000a018c3ac810d0e722384586801916e6000c0804019804e1994013801b004a001433e873900c6053c00c893f01fa28f200cc027003619f400c893713be0ca450a4019804a018c00b800501621ce44708845165a1d4c1bc812d002604bc5c840138026006209bc17f003104b660180188143028400c412987420062079c0f30031011e0238018809f013c00c412584ae006203fc07f0031047e3d88018823b12fc00c41198ed60062089c1b10031042e65a80188213046400c410597c20062081c11d003103b694280188187030c00c40eb9fca0062073cfbf003103867f3801881bb363400c40d996a60062069c0ed003102fe075801881630bdc00c409f87320062040c209003101ee101801880bf07f400c404386720062016c01901261c8c3c182f701d64a14864854b06ae0a5c32e876f1681009e0888025804a1994013802d143e009433e873713d2252c021402d834a00b2026c01905ee08ac6118870805b00943328027002e009433e810d009a17b4039873511c2237c5868b2d160a2dcc02d8039029e00b43fd92150206017a01cc039003101be02f85090c8d00b639a88e1161a2dcc59688df076e00b402fcb05144e29342848b4b1a961b9a016c3b7076a1cd44708b0d16e623ac3d188e715522cb446f805f122200b202fca110b0e45645cc404d8032005c39a88df00b6068c01cc0cb0102329201bc6bf013d00c60518000805b1da40c5806e804f19ec012c037021a005c012804d0e6e23844538b0d165a02fc016894b149627a450f805f145a366c488807b06120004013813d14a235cc371815e805b006405f873711be2c144738aa911c22cb40128017005a2f94628804906f21ac414580390dc600c40588b528073043401c88a71736034a01cc0391449034e0868039144e147406e402d805a006205fc019009a1cdc46f8b0511c22cb44538025002e03ac2af80d3250a152405f80e5080a13d41fd8e8d1fd2366a069c01905ee41f402483990a96098c27340bf94e601ce00c813302424a12026c10d017e0134070866f01a5013600c8037017e00942b4801701d619bc39b81a511c2239c4a58a4b13d229444538b2d166e2aa43108e9d186e179c02684d7119a01cc2d38bf723da1b840f28b1080e7006407580730a9247b420281d8817f0064012802d802e1ce447080d90292000409b80a31fca098c3b5400180320bdc0a480cb00010096012809d002e1cd44708b2d005a1d3c02486b1038d010e05f8a50805b00dc0168025806e043400b845501ce252c52589e9004a290c47088e711d2063c4538b0d165a211459b879d008602ec2db8f4f1c0214440db8577098e01e2021ca43031e252c516874f1e9e2f9448881bb032a1ea443780430c7207a427d8cd281cf069407140dd872604a205dc01901d604842b187090a8a05540ab841d00d647b40ff8151023100de00c801705ee02ec0278037021a0374070c94b00f628b206ec019002e0bdc027867101a7043439a88e111ce237c4538b2d15522c145cd8003144a289c28e8f4f033502ee00c80370672043400b82f701762f9401c83791e8628b205dc0bb006e034c04e810d002e314404680390d62071c06e40d380320ce400b82f7015e3d0a05dc019006e043402380bb129628b40ed8024817704340698197126e0b2a01cc50b0175003600c82f7023a052406580a300030204000800d024600e201bc10d0d120384071802511c22f943388393006d038e04680170156032e00c8149019502ae00c873511be2c1400b814905ee0204057876b16ce2d4c1d38b5707a21d7c08481a10d9e02aa070c0190672005c17b82571e860de47f28173039e23ca06ec73511c2229c5cd88df160a239c5548b2d144a2844511833b144e3d3c7e5857f1ad636643748661017102ae09286a30156057a069c019008e0742065c26b0b523f943608186804f104c453821d0c422bdc5808027087617fa05dccd3004601ea058c3a70df902ae0708018813f1a9c3548123025a02c4874408f90ea2c341a788d0806f032c4538b9b165a2c345288a4b00be28b4310817d004e14cc6438036810709345f9401781c6199400b406f8a12034a029c01902420f140d681dd0a8d005e04680051b2600140d4801900c6044c071811f0e6e238446f8b2d14de041409c80530d6235cc3a8813d06f2005c393806f0c1a) (ReplayFast.packedGroup 6 0x360008007000a0164054806300aa02d4006863301ee14446088883113a249404d800f003602243a785211c02125447b848310f20334630400f800203dc0c880b4801b0004009800700c602d402a8005015218a402c80510e9e23dc47c88fb10f223043ce8489001a02242858453083238040938808801b004c0008007000a01640318055015202d43a788f91182122447d879d11e2210447b8c4f174618a407b803d00ca0044492847d09060bbc178807d01361194023866716d602f2003c00100aa059c006800f000e022400a8001002617b4285867d017a19ec04d80cf08820c2c5cf8883110e0edc1da81630005005600081eb000f0004007800d02ce015400a8001002e0034007816700aa19ec04d85c70882001c00c86cf010d00661af907d01420e9c0cf40078002059c2e3867b013602d400389250d9e340a00ac0150151005e000800d03062cec33e88f7003a02f200ac67b00d9003e0008167001e005401881e6802b00a4007c001001a059c0c1867d017a003c367802514d5003e0008183001e005400c400f8002059c0c18bb30002004c090816703060eb41bf800d00aa1b3c00786bf0cfa1aa4353867b017a093c091809b00a61104202800700e604cc03e8eb910b62164418861f01de20e2003c09d000d0056006805b034d0036000801302ce01540288621001a14442e3801701120054347801f017a0e5c10d8a63005e29cc482890317462cb4422874f12223be42bb81bb00ae0d544358185090e11142ac401f8002005c0288167001a171c0448055151e00ca00bc00102ce00342e3801700aa014400a800102ce014401a80bd0c1600040288035003e059c3678039025600da01cc12b01da0394429912700cd007e000805102ce02f410d80b50b8e02e400f4035800202c40b38103006a013c83e807d006e397c4828827189e119c04d80a700be04ec0688213088500de01c85110db61b743a78753072600da01cc0010b8e23dc4788ba3160a1f2c05381d6806f0004009807d037609641aa40358002004c2e38511016a02dc5cf80b9003e0ed436e87631832122c484839100f2257a00fc511173e171c05b801f1822220c44e8903124a2a941058bea803f004c35d84ab032a00ec44d400d8002005c02a805102ce007c018800f006a02f410d80150ba2173c1aa8001011214245cf8059015201443108865009223dc47c88791182003463040358002015400b801f00620164028808902ce003c78680338d12026a018c0010046002200fc001002e059c00f802303cd007e0008167002e064c000805100e602fc05d80b5003e026c0a4816c805f3c0436d89051206313c42281c30cad005e0008013002e02240b38183075a0dfc02a80510c42142407480f5006a38b447885d10b9e20cc482903112220d4456781bb05660d5200bc00102ce005c28885c70069005e00081830032005c0b38055024204cc01780a700b60372017c00100a2026c73885b502ca1b3c1298a6a804f02fc092804f0abe03b4864811f0a8a0c6409440178002060c00c80550012005c00080bd0306059c05a83ad16e20096482801d904e035200cc00102ce0164007903e802f00040b380b5002e000403e86190305005e00080130306059c05a862d075a0dfc0288621008e026c0b580f716e211042458ffd0172240c46b871f0d76020c73e40158002059c054800f1935004e0568001804e006400b8025005e004c031800101621cec47088e711d223ac5868b2d15521f6c3d1801d015e04dc06280f100c2036451389c51452197453a82ad0066131414a81ec802700bc000867d015e005c0008025003203040188063016204dc06180d300f6005400981990165005603180b106de0dc413780b3010a0052017c0050049009e3328000804b0004332873711d61e8c47487db11c22c340008019004a149c5a28027005e29444e98a550bd200cc0e5402f8e6e23845868b450a4e237c5c98b05165a00bc037873711be29bc58283b3205603fc3af80410caa0cd2013c02500321cdc4708b2d161a000400b80b100b6009c01c40338032005c05881ab0762025c1f08379018a04da017c019139a2fec4e740278ea60de40838136804b1cdc46f8b05004e00bc013873711be2e4c53788e71552000400c867d004a252c52889d313d229545b5821d01b62acc0488160804b016c39b88df160a005c5d585c7004900c6034808101c100be51683b32429009e39b88e1108a000400b867d004e1afc00b8a2d005e008c04e8a2300ba00da017ca0b0a22171c3678eb30aed00a602d8024804f016c02640238062027c05881490a1a00c2000c11100010036572869a80030234000864d0d1e009c39a88df001a008c000873511c22cb400b86e306be00c40984027802e0004371835f0032008c06080290032030400b80b10d4e30e4079820d00fe124407040238ce20002006c023006628b2000c111011a1a3c013800100321cd401188df138a28b45c981d48003005c0a4800d000200bc051400d801a006439b88e1114e2e6c474879d11be2e4c4738aa9166e2cb4586802701c628b44f48a4b14a2274c5218f37116e24443108495154a043c84b840d014a17ba017c09f04c60462014c6c10225009e0068017016231445f286b106f23f8435e874901850036006808c8047142c00b83490e6a)) (q (ReplayFast.packedGroup 5 0x2c0448007001a142c0048003000a01c400740038002004c006800b0112059c0688a730562240c07f800280130004009800b0112003402880070c9a02d4004805901ae1d3c008888d11ee23c40b38ba3108203dc032803d013208a4761401180020fc4044400d80020034031816700a2002c04480070c9a142406880110d1e1b8c0118015030602f400b824f0d521ac42198ffd207e06242e782b300ed005e000818306fe03a4487835105a620cc41881bd12062d52008c00101a2059c02c80010026035c05480890a1201440248ce9208e23dc36c86d70ba20a7a007c0d7030603a47ab8044801b0004031800b0012012447888fb160a1e7400080b502ce03dc647802a8017001c33280010016001406b800700c6003403e800f00e2060c07483a90269003e000800d02ee002e000800d00fa059c00580d10f11002e0008011001e02c40b3800d00fa014400380230152034407f866f0136005405e80c1007e04143ea882510b6220c4818115066a4274617815b1a6e002c10c80de802b19c400340118002059c0068192801f0004006807d11ca060a006c0010026003403180050152016406b800f016200b405a874f11e223f442087a3002202f4032803d05e20bbc240848308ca063416a8117072606cc0454011800202d43a788fb0f3a23dc5d188a900a2011c085809b03ca03dc3208d251ac5003e000800d00c6001406b805901d20192006c00102ce00340398a7312062cb4024800f001a01cc00386e30071003e000800d00e6059c0d78182801b000404e800d02ce001c07d80f7208d0036000800d00e6009c027805901ae0b8c032400d8002010c0b38007008e027400680e701a20de407b82d90d62071c02c400d8002060c1bf8c9f0002059c0c183ad16e202d2003c001001e0224006800700c6144402a8005015218a402c8011017a19ec04d8441183a0bec020808f11720bbc47880611d5206e43a88391054d004633e800c801f0004006867b0136001c031851100aa003c03e83d902e90036000800700aa001402c8051001a012c34480010026018c044851100aa02a43148059017a08743a788f71152209c62787c91b2a29d456b865b05e20bbc206814b0a9e0ec419a400d8002004c028800700c6144400685ed00aa0014054862900b2003c03e80ff0042060c008809b088205c460282f100820bbc44188a511e2216445f8c310eaa12241c88393018d0046006800701261c8c05887830a06156c00884e120fa03ac23781e10d9218741e48bb7055d0046003800d0f06140c2ad811d1e31003e000800700c614440068055000a02a43148059005a03d40c188f12061) (ReplayFast.packedGroup 0 0x386650002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h43 h44 h46 h56 h58 h59 h61 h62 h64 h91 h107 h113 h116 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z4079,Z878,Z878⟩,(R u65 Z1684 65),Z2466⟩,⟨⟨(R u71 Z309 71),Z3716,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1069 6),Z1866,(R u116 Z2688 116)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3881,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R Z1263 u91 91),(R u120 Z2051 120),Z2858⟩,⟨⟨(R u7 Z694 7),Z3973,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,Z2304,Z3296⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3570,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z916 27),Z4114,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1724,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z370 1),Z3762,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1103 70),Z1905,(R Z2726 u61 61)⟩,⟨⟨Z569,Z3906,Z569,Z569⟩,(R Z1319 u122 122),(R u121 Z2107 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z729 71),Z3997,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1530 u96 96) u126 126),Z2359,Z3337⟩⟩,⟨⟨⟨Z162,Z3620,Z162,Z162⟩,⟨(R u116 Z986 116),Z4144,(R u116 Z986 116),(R u116 Z986 116)⟩,(R u43 Z1754 43),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z412 65),Z3806,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1148 71),(R u70 Z1951 70),(R u120 Z2782 120)⟩,⟨⟨Z609,Z3928,Z609,Z609⟩,(R (R Z1422 u91 91) u96 96),Z2165,(R u116 Z3086 116)⟩,⟨⟨(R Z786 u96 96),Z4018,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1550,Z2390,Z3386⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3658,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1037,(R (R Z1823 u44 44) u52 52),(R u116 Z2630 116)⟩,⟨⟨Z453,Z3859,Z453,Z453⟩,(R Z1210 u96 96),(R u71 Z1994 71),(R Z2830 u56 56)⟩,⟨⟨(R u6 Z647 6),Z3951,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1459,Z2263,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4041,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2424,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z4084,Z889,Z889⟩,Z1696,Z2472⟩,⟨⟨(R u71 Z313 71),Z3722,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1076 6),(R Z1876 u5 5),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3885,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1277,(R u57 (R u43 Z2067 43) 57),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u7 Z701 7),Z3979,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u62 Z1491 62),Z2311,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3577,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z945 u91 91),Z4118,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1733,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z382 1),Z3778,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1116 7),(R u6 Z1918 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z577,Z3912,Z577,Z577⟩,(R u27 Z1334 27),Z2126,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,⟨⟨Z739,Z4001,Z739,Z739⟩,(R u32 (R u27 Z1535 27) 32),Z2368,Z3352⟩⟩,⟨⟨⟨Z189,Z3632,Z189,Z189⟩,⟨(R u116 Z995 116),Z4150,(R u116 Z995 116),(R u116 Z995 116)⟩,Z1769,(R u116 Z2583 116)⟩,⟨⟨Z425,Z3821,Z425,Z425⟩,(R u71 Z1155 71),(R u7 Z1965 7),(R u120 Z2791 120)⟩,⟨⟨Z616,Z3934,Z616,Z616⟩,Z1428,(R Z2169 u122 122),Z3097⟩,⟨⟨Z792,Z4024,Z792,Z792⟩,Z1576,(R u43 Z2395 43),Z3410⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3666,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1045,Z1829,(R u116 Z2676 116)⟩,⟨⟨Z460,Z3863,Z460,Z460⟩,(R u57 Z1225 57),(R u71 Z2002 71),(R u120 Z2836 120)⟩,⟨⟨(R u70 Z667 70),Z3957,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,Z2267,Z3245⟩,⟨⟨Z849,Z4047,Z849,Z849⟩,(R u1 Z1644 1),(R Z2433 u107 107),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z4102,Z897,Z897⟩,Z1705,Z2479⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3737,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1089 70),Z1884,Z2701⟩,⟨⟨Z538,Z3897,Z538,Z538⟩,(R (R Z1293 u28 28) u58 58),(R u57 (R u43 Z2076 43) 57),(R u120 Z2899 120)⟩,⟨⟨Z709,Z3983,Z709,Z709⟩,(R u62 (R u32 Z1496 32) 62),Z2320,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z4133,Z951,Z951⟩,Z1743,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z396 65),Z3784,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),(R u70 Z1938 70),Z2753⟩,⟨⟨Z583,Z3918,Z583,Z583⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2142 u46 46) u58 58),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨(R u32 Z751 32),Z4005,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 (R u27 Z1540 27) 32),(R Z2380 u126 126),Z3373⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3642,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1008,Z4157,Z1008,Z1008⟩,(R Z1797 u107 107),Z2607⟩,⟨⟨Z434,Z3833,Z434,Z434⟩,(R u32 Z1165 32),(R u7 Z1973 7),Z2817⟩,⟨⟨Z625,Z3941,Z625,Z625⟩,(R Z1450 u61 61),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4029,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1585 u91 91) u96 96),(R u43 Z2401 43),Z3417⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3691,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1054 u69 69),(R u116 Z1837 116),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,(R u57 (R u27 Z1232 27) 57),Z2011,(R u120 Z2841 120)⟩,⟨⟨(R u70 Z674 70),Z3963,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1477 u125 125),(R Z2273 u107 107),Z3256⟩,⟨⟨Z858,Z4054,Z858,Z858⟩,(R u1 Z1656 1),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3564,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z903 27),Z4107,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1716,Z2484⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3757,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1097 70),Z1892,Z2707⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3902,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1307,(R u57 Z2083 57),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z721 71),Z3991,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,(R Z2327 u125 125),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z975 u28 28) u52 52),Z4139,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u43 Z1748 43),Z2560⟩,⟨⟨(R u65 Z405 65),Z3791,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),(R u70 Z1946 70),(R u62 Z2770 62)⟩,⟨⟨(R Z601 u5 5),Z3924,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1415,Z2156,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z766,Z4013,Z766,Z766⟩,(R u27 Z1545 27),Z2385,Z3380⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3652,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1027 u5 5),Z1803,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z443,Z3840,Z443,Z443⟩,Z1190,(R u7 Z1978 7),Z2821⟩,⟨⟨(R u6 Z635 6),Z3945,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),(R (R u43 Z2196 43) u59 59),Z3211⟩,⟨⟨(R u1 Z811 1),Z4036,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1595 32),Z2412,Z3436⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3710,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1060 6),Z1847,(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨(R u27 Z477 27),Z3877,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u121 Z1251 121),(R Z2035 u56 56),Z2846⟩,⟨⟨Z682,Z3967,Z682,Z682⟩,Z1481,(R (R Z2299 u46 46) u61 61),(R Z3260 u125 125)⟩,⟨⟨Z868,Z4058,Z868,Z868⟩,(R u65 Z1673 65),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z880,Z4081,Z880,Z880⟩,(R Z1687 u113 113),Z2467⟩,⟨⟨(R u71 Z310 71),Z3718,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1071 6),Z1869,(R u116 Z2689 116)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3882,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1269,(R u120 Z2054 120),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R u7 Z695 7),Z3974,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,Z2306,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3572,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z4115,Z921,Z921⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z373 1),Z3763,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1105,(R u6 Z1909 6),Z2736⟩,⟨⟨Z574,Z3907,Z574,Z574⟩,(R Z1320 u122 122),(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z730 71),Z3998,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1531 u96 96) u126 126),Z2360,Z3339⟩⟩,⟨⟨⟨Z163,Z3623,Z163,Z163⟩,⟨(R u116 Z990 116),Z4146,(R u116 Z990 116),(R u116 Z990 116)⟩,(R u43 Z1757 43),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z417,Z3816,Z417,Z417⟩,(R u71 Z1150 71),Z1952,(R u120 Z2783 120)⟩,⟨⟨Z610,Z3929,Z610,Z610⟩,(R (R Z1423 u91 91) u96 96),(R Z2166 u122 122),(R u116 Z3087 116)⟩,⟨⟨(R Z789 u96 96),Z4020,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u27 Z1552 27),Z2392,Z3388⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3661,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1039,(R (R Z1824 u44 44) u52 52),(R Z2646 u113 113)⟩,⟨⟨Z454,Z3860,Z454,Z454⟩,Z1216,(R u71 Z1997 71),(R u120 Z2833 120)⟩,⟨⟨(R u6 Z650 6),Z3952,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1460,Z2264,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z840 u113 113),Z4042,(R Z840 u113 113),(R Z840 u113 113)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2429 u107 107),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z4085,Z892,Z892⟩,Z1698,Z2473⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3724,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1077 6),Z1880,(R u116 Z2693 116)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3886,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1286,(R u57 Z2070 57),(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨(R u7 Z703 7),Z3980,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1492 32),Z2313,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3578,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z948 u91 91),Z4120,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1736,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z383 1),Z3780,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1118 7),(R u6 Z1921 6),(R Z2750 u125 125)⟩,⟨⟨Z578,Z3915,Z578,Z578⟩,(R u27 Z1336 27),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u121 Z3026 121)⟩,⟨⟨(R u32 Z745 32),Z4002,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1536 32),(R Z2376 u126 126),Z3353⟩⟩,⟨⟨⟨Z190,Z3633,Z190,Z190⟩,⟨(R u116 Z997 116),Z4152,(R u116 Z997 116),(R u116 Z997 116)⟩,Z1773,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z428,Z3823,Z428,Z428⟩,(R u71 Z1156 71),(R u7 Z1967 7),(R u120 Z2792 120)⟩,⟨⟨Z618,Z3937,Z618,Z618⟩,Z1431,(R u43 Z2183 43),(R u116 Z3098 116)⟩,⟨⟨(R u1 Z795 1),Z4025,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1581 u91 91) u96 96),Z2396,Z3412⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3670,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1048,Z1832,(R u116 Z2677 116)⟩,⟨⟨Z463,Z3864,Z463,Z463⟩,(R u57 Z1226 57),(R u71 Z2003 71),(R u120 Z2837 120)⟩,⟨⟨(R u70 Z668 70),Z3958,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,Z2268,Z3247⟩,⟨⟨Z850,Z4049,Z850,Z850⟩,(R u1 Z1647 1),(R Z2434 u107 107),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z4104,Z898,Z898⟩,Z1707,Z2480⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3739,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1091 70),Z1886,Z2703⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3898,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1295 u28 28) u58 58),(R u57 (R u43 Z2078 43) 57),(R u120 (R u116 Z2902 116) 120)⟩,⟨⟨(R u71 Z714 71),Z3984,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u62 (R u32 Z1497 32) 62),(R Z2323 u125 125),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z4134,Z952,Z952⟩,Z1744,Z2541⟩,⟨⟨(R u65 Z399 65),Z3786,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),(R u70 Z1940 70),(R u62 Z2758 62)⟩,⟨⟨Z590,Z3921,Z590,Z590⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3052⟩,⟨⟨(R u32 Z755 32),Z4006,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2381 u126 126),Z3375⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3644,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,Z4159,Z1019,Z1019⟩,(R Z1798 u107 107),Z2610⟩,⟨⟨Z437,Z3835,Z437,Z437⟩,(R u32 Z1168 32),(R u7 Z1974 7),Z2818⟩,⟨⟨(R Z627 u69 69),Z3942,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1451 u61 61),(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4031,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1586 u91 91),Z2406,Z3432⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3696,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1055 u69 69),(R u116 Z1839 116),(R u116 Z2681 116)⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,(R u57 Z1234 57),Z2016,Z2843⟩,⟨⟨(R u70 Z676 70),Z3964,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),(R Z2274 u107 107),Z3257⟩,⟨⟨Z860,Z4055,Z860,Z860⟩,(R u1 Z1659 1),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3491⟩⟩⟩,⟨⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨Z905,Z4108,Z905,Z905⟩,Z1720,Z2485⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3758,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1099 70),Z1895,(R Z2721 u61 61)⟩,⟨⟨Z560,Z3903,Z560,Z560⟩,Z1312,(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z723 71),Z3992,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,(R Z2328 u125 125),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3615,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z976 u28 28) u52 52),Z4140,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1749,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z408 65),Z3792,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1139 71),(R u70 Z1947 70),(R u62 Z2771 62)⟩,⟨⟨(R Z602 u5 5),Z3925,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,Z2158,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z769,Z4014,Z769,Z769⟩,(R u27 Z1546 27),(R u43 Z2387 43),Z3382⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3653,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1032,Z1806,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z446,Z3841,Z446,Z446⟩,(R u120 Z1193 120),(R u71 Z1988 71),Z2823⟩,⟨⟨(R u6 Z638 6),Z3946,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1455,Z2260,Z3231⟩,⟨⟨(R u65 Z824 65),Z4037,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1601 32),Z2416,Z3437⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3712,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1063 6),Z1852,(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨(R u27 Z480 27),Z3878,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 Z1252 121),(R u120 Z2040 120),Z2847⟩,⟨⟨Z686,Z3968,Z686,Z686⟩,(R u32 Z1482 32),(R (R Z2301 u46 46) u61 61),(R Z3261 u125 125)⟩,⟨⟨Z872,Z4060,Z872,Z872⟩,(R u65 Z1675 65),Z2462,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4082,Z882,Z882⟩,Z1693,Z2468⟩,⟨⟨(R u71 Z311 71),Z3719,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1073 6),(R Z1874 u5 5),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨Z501,Z3883,Z501,Z501⟩,Z1274,Z2059,(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨(R u7 Z697 7),Z3977,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u62 Z1488 62),Z2307,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3574,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z4116,Z925,Z925⟩,Z1727,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z376 1),Z3775,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1110,(R u6 Z1912 6),Z2742⟩,⟨⟨Z575,Z3908,Z575,Z575⟩,(R Z1321 u122 122),(R Z2112 u107 107),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z732 71),Z3999,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1533 u96 96) u126 126),Z2362,Z3341⟩⟩,⟨⟨⟨Z164,Z3627,Z164,Z164⟩,⟨(R u116 Z992 116),Z4147,(R u116 Z992 116),(R u116 Z992 116)⟩,(R u43 Z1760 43),(R u116 Z2579 116)⟩,⟨⟨Z421,Z3817,Z421,Z421⟩,(R u71 Z1152 71),Z1958,Z2785⟩,⟨⟨Z612,Z3930,Z612,Z612⟩,(R (R Z1424 u91 91) u96 96),(R Z2167 u122 122),(R u116 Z3095 116)⟩,⟨⟨(R Z790 u96 96),Z4021,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u27 Z1553 27),(R u43 Z2393 43),Z3390⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3663,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1041,(R (R Z1825 u44 44) u52 52),(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨Z457,Z3861,Z457,Z457⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1999 71),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z661 70),Z3955,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,Z2265,Z3243⟩,⟨⟨Z845,Z4043,Z845,Z845⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2430 u107 107),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z4087,Z894,Z894⟩,Z1701,Z2474⟩,⟨⟨Z315,Z3733,Z315,Z315⟩,Z1079,Z1881,(R u116 Z2697 116)⟩,⟨⟨Z527,Z3895,Z527,Z527⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2072 57),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R u7 Z704 7),Z3981,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1493 32),Z2315,Z3319⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨(R Z949 u91 91),Z4122,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1741,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z385 1),Z3782,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1120 7),(R u6 Z1924 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z579,Z3916,Z579,Z579⟩,(R u27 Z1339 27),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u121 Z3027 121)⟩,⟨⟨Z746,Z4003,Z746,Z746⟩,(R u32 Z1538 32),(R Z2378 u126 126),Z3355⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3635,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z4153,Z998,Z998⟩,(R Z1794 u107 107),Z2594⟩,⟨⟨Z431,Z3824,Z431,Z431⟩,Z1158,(R u7 Z1968 7),(R Z2804 u126 126)⟩,⟨⟨Z619,Z3938,Z619,Z619⟩,Z1434,(R u43 Z2185 43),(R Z3101 u122 122)⟩,⟨⟨(R u1 Z798 1),Z4026,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1582 u91 91) u96 96),Z2398,Z3413⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3689,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1051 u69 69),(R u116 Z1833 116),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨Z466,Z3866,Z466,Z466⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2004 71),(R u120 Z2839 120)⟩,⟨⟨(R u70 Z670 70),Z3961,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,Z2269,Z3254⟩,⟨⟨Z854,Z4051,Z854,Z854⟩,(R u1 Z1650 1),Z2435,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z900 27),Z4105,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1710,Z2482⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3753,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1093 70),Z1889,Z2704⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3900,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1298,(R u57 (R u43 Z2080 43) 57),(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨(R u71 Z717 71),Z3987,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u62 Z1499 62),(R Z2325 u125 125),Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3596,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z963,Z4135,Z963,Z963⟩,Z1745,Z2547⟩,⟨⟨(R u65 Z402 65),Z3787,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1127 7),(R u70 Z1941 70),(R u62 Z2761 62)⟩,⟨⟨Z596,Z3922,Z596,Z596⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2152,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u32 Z758 32),Z4009,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1543 32),Z2382,Z3376⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3645,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4161,Z1022,Z1022⟩,Z1799,Z2613⟩,⟨⟨Z440,Z3837,Z440,Z440⟩,(R u32 Z1174 32),(R u7 Z1976 7),Z2819⟩,⟨⟨(R Z628 u69 69),Z3943,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1452 u61 61),(R (R (R u43 Z2194 43) u44 44) u59 59),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨(R u1 Z806 1),Z4032,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1589 32),Z2410,Z3433⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3707,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1056 u69 69),(R u116 Z1841 116),(R u116 Z2682 116)⟩,⟨⟨Z473,Z3875,Z473,Z473⟩,(R u57 Z1235 57),Z2022,Z2844⟩,⟨⟨(R u70 Z677 70),Z3965,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1479 u125 125),Z2276,(R Z3258 u125 125)⟩,⟨⟨Z863,Z4056,Z863,Z863⟩,Z1661,(R (R Z2459 u46 46) u64 64),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3568,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z907 27),Z4110,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1721,Z2486⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3759,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1100 70),(R Z1900 u69 69),(R Z2722 u61 61)⟩,⟨⟨Z564,Z3904,Z564,Z564⟩,(R Z1317 u122 122),(R u121 Z2098 121),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z726 71),Z3993,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1528 u96 96),Z2356,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3616,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z977 u28 28) u52 52),Z4141,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u43 Z1751 43),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u65 Z409 65),Z3801,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1142 71),(R u70 Z1949 70),(R Z2776 u56 56)⟩,⟨⟨(R Z604 u5 5),Z3926,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1417,Z2161,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z772,Z4015,Z772,Z772⟩,(R u27 Z1547 27),(R u43 Z2388 43),Z3384⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3654,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1034,Z1812,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,(R u120 Z1196 120),(R u71 Z1991 71),Z2824⟩,⟨⟨(R u6 Z641 6),Z3947,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1456,Z2261,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4039,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 (R Z1608 u28 28) 32),Z2418,Z3439⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3713,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1065 6),Z1860,(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨(R u43 Z481 43),Z3879,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1260 121),(R u120 Z2045 120),Z2849⟩,⟨⟨(R u7 Z688 7),Z3969,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1483 32),(R Z2302 u61 61),(R Z3263 u125 125)⟩,⟨⟨Z873,Z4062,Z873,Z873⟩,(R u65 Z1679 65),Z2463,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z886,Z4083,Z886,Z886⟩,Z1695,Z2470⟩,⟨⟨(R u71 Z312 71),Z3721,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1074 6),(R Z1875 u5 5),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3884,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1275,Z2064,(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R u7 Z700 7),Z3978,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u62 Z1490 62),Z2309,(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3575,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z4117,Z937,Z937⟩,Z1730,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z379 1),Z3776,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1113 7),(R u6 Z1915 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z576,Z3911,Z576,Z576⟩,(R u27 Z1333 27),Z2117,(R u121 Z2944 121)⟩,⟨⟨Z735,Z4000,Z735,Z735⟩,Z1534,Z2366,Z3351⟩⟩,⟨⟨⟨Z187,Z3629,Z187,Z187⟩,⟨(R u116 Z993 116),Z4148,(R u116 Z993 116),(R u116 Z993 116)⟩,(R u43 Z1763 43),(R u116 Z2580 116)⟩,⟨⟨Z424,Z3818,Z424,Z424⟩,(R u71 Z1153 71),(R u7 Z1962 7),Z2786⟩,⟨⟨Z613,Z3933,Z613,Z613⟩,(R (R Z1426 u91 91) u96 96),(R Z2168 u122 122),(R u116 Z3096 116)⟩,⟨⟨(R Z791 u96 96),Z4023,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1575,(R u43 Z2394 43),Z3408⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3665,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1043,(R u116 Z1828 116),(R u116 Z2675 116)⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,(R u57 Z1223 57),(R u71 Z2000 71),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z664 70),Z3956,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1465,Z2266,Z3244⟩,⟨⟨Z847,Z4045,Z847,Z847⟩,Z1640,(R Z2431 u107 107),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z4089,Z895,Z895⟩,Z1704,Z2477⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3735,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1086 70),Z1883,Z2700⟩,⟨⟨Z532,Z3896,Z532,Z532⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2074 57),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R u7 Z706 7),Z3982,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u62 (R u32 Z1494 32) 62),Z2317,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z950 u91 91),Z4132,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1742,(R u57 Z2505 57)⟩,⟨⟨Z391,Z3783,Z391,Z391⟩,(R u7 Z1122 7),(R u70 Z1935 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z580,Z3917,Z580,Z580⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2141 u44 44) u58 58),(R u121 Z3036 121)⟩,⟨⟨(R u32 Z749 32),Z4004,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 (R u27 Z1539 27) 32),(R Z2379 u126 126),Z3372⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3641,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4155,Z1004,Z1004⟩,(R Z1796 u107 107),Z2606⟩,⟨⟨Z433,Z3830,Z433,Z433⟩,Z1163,(R u7 Z1971 7),Z2806⟩,⟨⟨Z622,Z3940,Z622,Z622⟩,Z1449,(R u43 Z2188 43),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4027,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1583 u91 91) u96 96),(R u43 Z2399 43),Z3415⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3690,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1053 u69 69),Z1836,(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨Z468,Z3868,Z468,Z468⟩,(R u57 (R u27 Z1231 27) 57),Z2005,(R u120 Z2840 120)⟩,⟨⟨(R u70 Z673 70),Z3962,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),(R Z2270 u107 107),Z3255⟩,⟨⟨Z856,Z4052,Z856,Z856⟩,(R u1 Z1653 1),Z2444,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3563,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z4106,Z902,Z902⟩,Z1715,Z2483⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1095 70),Z1890,Z2706⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3901,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1306,(R u57 Z2081 57),(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨(R u71 Z720 71),Z3988,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u62 Z1500 62),(R Z2326 u125 125),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z973 u28 28) u52 52),Z4137,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1746,Z2551⟩,⟨⟨(R u65 Z403 65),Z3789,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1129 7),(R u70 Z1944 70),(R u62 Z2762 62)⟩,⟨⟨Z599,Z3923,Z599,Z599⟩,(R (R u27 Z1348 27) u59 59),Z2154,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z761,Z4010,Z761,Z761⟩,(R u32 Z1544 32),(R u43 Z2383 43),Z3378⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3651,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4166,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1800,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z442,Z3839,Z442,Z442⟩,(R Z1186 u56 56),(R u7 Z1977 7),Z2820⟩,⟨⟨Z633,Z3944,Z633,Z633⟩,(R Z1453 u61 61),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4034,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1590 32),Z2411,Z3434⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3708,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1057,(R u116 Z1842 116),(R u116 Z2683 116)⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,(R u121 Z1249 121),(R Z2034 u56 56),Z2845⟩,⟨⟨(R u70 Z679 70),Z3966,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1480 u125 125),(R (R Z2297 u46 46) u61 61),(R Z3259 u125 125)⟩,⟨⟨Z866,Z4057,Z866,Z866⟩,(R u65 Z1670 65),(R (R Z2460 u44 44) u64 64),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3569,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z913 27),Z4112,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1722,Z2487⟩,⟨⟨Z368,Z3760,Z368,Z368⟩,(R u70 Z1102 70),(R Z1901 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z566,Z3905,Z566,Z566⟩,(R Z1318 u122 122),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z727 71),Z3994,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1529 u96 96) u126 126),Z2357,Z3335⟩⟩,⟨⟨⟨Z161,Z3619,Z161,Z161⟩,⟨(R u116 Z981 116),Z4142,(R u116 Z981 116),(R u116 Z981 116)⟩,Z1752,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z411 65),Z3803,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1144 71),(R u70 Z1950 70),(R u120 Z2780 120)⟩,⟨⟨(R Z605 u5 5),Z3927,(R Z605 u5 5),(R Z605 u5 5)⟩,Z1421,(R Z2164 u122 122),(R u116 Z3083 116)⟩,⟨⟨Z778,Z4016,Z778,Z778⟩,Z1549,(R u43 Z2389 43),Z3385⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3656,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1035,(R (R Z1820 u44 44) u52 52),(R u116 Z2625 116)⟩,⟨⟨Z451,Z3858,Z451,Z451⟩,(R u120 Z1202 120),(R u71 Z1993 71),(R Z2829 u56 56)⟩,⟨⟨(R u6 Z644 6),Z3948,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,Z2262,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4040,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2422,Z3441⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3715,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1067 6),Z1864,(R u116 Z2687 116)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3880,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u121 Z1261 121),(R u120 Z2049 120),Z2850⟩,⟨⟨(R u7 Z691 7),Z3970,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u62 (R u32 Z1485 32) 62),Z2303,(R u120 Z3295 120)⟩,⟨⟨Z876,Z4078,Z876,Z876⟩,(R u65 Z1681 65),Z2464,Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
