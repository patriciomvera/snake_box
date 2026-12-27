import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2461108 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445854497302006923448) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 1106053) (lf 11476967587) (lf 11476967587)) (lf 12416622745) (lf 696403)) (node (node (lf 9961593105864873607174) (lf 3260687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289445) (lf 12215001142) (lf 128104984289445) (lf 128104984289445)) (lf 11732412989545260630046) (lf 990912328639266970)) (node (node (lf 7822230220957885309060) (lf 3359031) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 128656283091016) (lf 4228243495) (lf 4228243495)) (lf 46734412161093) (lf 1630363545496281162)) (node (node (lf 102815008776339) (lf 3375457) (lf 102815008776339) (lf 102815008776339)) (lf 11363446580124630417428) (lf 129207314784459) (lf 1080995317913600174))) (node (node (node (lf 873787397950718084) (lf 141304358953183) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3557138469) (lf 13422862408) (lf 3557138469) (lf 3557138469)) (lf 33539064422427) (lf 51132995625029)) (node (node (lf 1187977) (lf 3490073) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 17046839422) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866527) (lf 6241820701)) (node (node (lf 819742003801809030) (lf 3309885) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 62125695672361) (lf 136355548954736) (lf 62125695672361) (lf 62125695672361)) (lf 4899528771) (lf 1071985919098699946)) (node (node (lf 6241361941) (lf 3506535) (lf 6241361941) (lf 6241361941)) (lf 31339772796951) (lf 7315628109) (lf 132507192074417))) (node (node (node (lf 1237127) (lf 17249018097) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 1187975) (lf 30239724199971) (lf 30239724199971)) (lf 102816351084699) (lf 990910679573102740)) (node (node (lf 12013707411) (lf 3178789) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 116559507521576) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 17248526513) (lf 23623073824)) (node (node (lf 88520954929301) (lf 3408201) (lf 88520954929301) (lf 88520954929301)) (lf 3959857203) (lf 1477220814650114056) (lf 892973)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (lf 7010591510958326464662) (lf 5302214727) (lf 24830951474))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 26940786663433) (lf 14630838362) (lf 26940786663433) (lf 26940786663433)) (lf 12685107381) (lf 1558296054712647754)) (node (node (lf 46732801187861) (lf 3244331) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 109963377180726) (lf 12684992683) (lf 12684992683)) (lf 5570617411) (lf 196819963920422)) (node (node (lf 7969822186296669536392) (lf 3391829) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824099) (lf 8560226109437932765320) (lf 7449960527)) (node (node (lf 1318945) (lf 3391869) (lf 1318945) (lf 1318945)) (lf 66524279021593) (lf 5436465225) (lf 25233924152)))) (node (node (node (node (lf 286739) (lf 25502253116) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 1187973) (lf 15235080355) (lf 15235080355)) (lf 136901614280857) (lf 745555)) (node (node (lf 1302663) (lf 3195157) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 13422960712) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819325103) (lf 761947)) (node (node (lf 30238650343447) (lf 3506487) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 97926090784102505085681668) (lf 131407546245323)) (node (node (lf 837756402579759250) (lf 3490145) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996995749) (lf 129207314768067) (lf 62129856946257))) (node (node (node (lf 303109) (lf 140204310388959) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 14630821978) (lf 99517413499043) (lf 99517413499043)) (lf 11584834534455804051482) (lf 1531274456545771540)) (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 102264782405656) (lf 102816082665643) (lf 102816082665643)) (lf 12819341497) (lf 121510666338460)) (node (node (lf 13745439023113) (lf 3309887) (lf 13745439023113) (lf 13745439023113)) (lf 11879702701) (lf 581699) (lf 62129722712109)) (node (node (lf 12684861595) (lf 3441003) (lf 12684861595) (lf 12684861595)) (lf 30239992635415) (lf 15906480331) (lf 132507057856689))) (node (node (node (lf 40134926082057) (lf 3195139) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 11275395112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 855787295844155546) (lf 188021991850006)) (node (node (lf 14161207443) (lf 3162407) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 136350717116456) (lf 3020251173) (lf 3020251173)) (lf 17248428193) (lf 15772442819)) (node (node (lf 101715631349911) (lf 3539273) (lf 101715631349911) (lf 101715631349911)) (lf 3691405347) (lf 119311039013063) (lf 131957302050988)) (node (node (lf 10551816850933027127318) (lf 3539315) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 9076653869361651826838) (lf 14027448523) (lf 1859795))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 10920688686960707141640) (lf 16107233392) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 103916399665309) (lf 1558295504352788506)) (node (node (lf 99516071190675) (lf 3178801) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 131953610063926) (lf 15906250925) (lf 15906250925)) (lf 14161584323) (lf 136905372803273)) (node (node (lf 32437673631771) (lf 3539285) (lf 32437673631771) (lf 32437673631771)) (lf 33538930286643) (lf 1663051) (lf 8523735119)) (node (node (lf 10805829789) (lf 3506557) (lf 10805829789) (lf 10805829789)) (lf 11511308765289616048152) (lf 7583965261) (lf 141303956299961)))) (node (node (node (node (lf 1335429) (lf 208914457788476) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 11275378728) (lf 1351717) (lf 1351717)) (lf 136901614182553) (lf 6107586579)) (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 14630920282) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12819292319) (lf 6241869901)) (node (node (lf 3691241495) (lf 3277113) (lf 3691241495) (lf 3691241495)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (lf 117111747322053) (lf 131407411962059)) (node (node (lf 2214830107) (lf 3424613) (lf 2214830107) (lf 2214830107)) (lf 103915996881045) (lf 5436448843) (lf 1657386792662171696))) (node (node (node (lf 1351813) (lf 1153061708850118878) (lf 1351813) (lf 1351813)) (node (lf 810742502000967812) (lf 16107217008) (lf 810742502000967812) (lf 810742502000967812)) (lf 105016045559979) (lf 121510599237829)) (node (node (lf 5570207763) (lf 3178785) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 128653061865496) (lf 129205167038635) (lf 129205167038635)) (lf 12819308721) (lf 140202699612319)) (node (node (lf 31337759301641) (lf 3457347) (lf 31337759301641) (lf 31337759301641)) (lf 16174686383) (lf 113263121064070) (lf 7315742797)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (lf 11437260579666835849238) (lf 14832738501) (lf 132506789224625))) (node (node (node (lf 110512261243017) (lf 3260675) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 12214919222) (lf 100617059360931) (lf 100617059360931)) (lf 33539064504365) (lf 136903762026649)) (node (node (lf 1220629) (lf 3375401) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 109963242962996) (lf 4094042157) (lf 4094042157)) (lf 1153025970829394080) (lf 23891640388)) (node (node (lf 101715631349909) (lf 3260747) (lf 101715631349909) (lf 101715631349909)) (lf 92484965266054652776169490) (lf 128107132035269) (lf 7584211051)) (node (node (lf 14966595743) (lf 3424633) (lf 14966595743) (lf 14966595743)) (lf 31339772813337) (lf 13893198023) (lf 17114800375))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 17046757502) (lf 97318121824421) (lf 97318121824421)) (lf 1564735) (lf 121510733439131)) (node (node (lf 117110136283283) (lf 3326257) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 116560715481146) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235342531) (lf 136355549880520)) (node (node (lf 50031738707987) (lf 3473751) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834773) (lf 12175256455500821782594) (lf 132507192090831)) (node (node (lf 1335331) (lf 3408255) (lf 1335331) (lf 1335331)) (lf 136901614297269) (lf 132505178595533) (lf 141303956185305)))) (node (node (node (node (lf 1597575) (lf 25636626494) (lf 1597575) (lf 1597575)) (node (lf 3557072931) (lf 12214902838) (lf 3557072931) (lf 3557072931)) (lf 34638710399019) (lf 14698569923)) (node (node (lf 139273) (lf 3375385) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 16107315312) (lf 58827831877675) (lf 58827831877675)) (lf 105015911309487) (lf 6241820701)) (node (node (lf 100615985504407) (lf 3440955) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 139652607492186) (lf 16040583343) (lf 16040583343)) (lf 954875284410613892) (lf 1071986469458690250)) (node (node (lf 2214830101) (lf 3359079) (lf 2214830101) (lf 2214830101)) (lf 828761849185206420) (lf 6241787981) (lf 132507192107241))) (node (node (node (lf 188423) (lf 1148553160883421374) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 17046741118) (lf 2751782947) (lf 2751782947)) (lf 103916399583387) (lf 990910679573217476)) (node (node (lf 3422773267) (lf 3359011) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 98967321215016) (lf 129205167022243) (lf 129205167022243)) (lf 17248542881) (lf 1144036915530023070)) (node (node (lf 10330428900450345598996) (lf 3227973) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16174686377) (lf 44535120453641) (lf 7584194605)) (node (node (lf 8117414157133615939732) (lf 3441009) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 135802505339063) (lf 1695823) (lf 9445818464107209818288))) (node (node (node (lf 368657) (lf 3326211) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 13422878792) (lf 1384489) (lf 1384489)) (lf 4094124061) (lf 136354006204568)) (node (node (lf 46732801122323) (lf 3506473) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 131953475846196) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 195720318058532)) (node (node (lf 119309428072601) (lf 3178833) (lf 119309428072601) (lf 119309428072601)) (lf 12148170899) (lf 128107668971721) (lf 7584210991)) (node (node (lf 12819095703) (lf 3539321) (lf 12819095703) (lf 12819095703)) (lf 66524279136281) (lf 16040714439) (lf 2039929))) (node (node (node (lf 647185) (lf 3326221) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 11275477032) (lf 128104984289447) (lf 128104984289447)) (lf 69823216705583) (lf 999920078253867210)) (node (node (lf 117110136348821) (lf 3424565) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 136351925076026) (lf 4228259887) (lf 4228259887)) (lf 4899512387) (lf 1117024664621220008)) (node (node (lf 120407194837147) (lf 3391835) (lf 120407194837147) (lf 120407194837147)) (lf 33538661720085) (lf 120410416455883) (lf 140203773485263)) (node (node (lf 2886000675) (lf 3539327) (lf 2886000675) (lf 2886000675)) (lf 101717107875993) (lf 1080978823360118928) (lf 1153058410315186392))))) (node (node (node (node (node (lf 286725) (lf 1153058409375531192) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 139269) (lf 15235063971) (lf 15235063971)) (lf 16711622837) (lf 6107603027)) (node (node (lf 1302673) (lf 3293455) (lf 1302673) (lf 1302673)) (node (lf 128105521160357) (lf 12482723857) (lf 128105521160357) (lf 128105521160357)) (lf 11732696719070832476190) (lf 999919527894007962)) (node (node (lf 1237015) (lf 3408183) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 131954818023496) (lf 7449468967) (lf 7449468967)) (lf 5167980613) (lf 1630363545496281130)) (node (node (lf 120407194820755) (lf 3408225) (lf 120407194820755) (lf 120407194820755)) (lf 11363464594523139899412) (lf 120410416439491) (lf 1144046262788145326))) (node (node (node (lf 1089541) (lf 141304358887647) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 14227767301) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576115739) (lf 51132995624981)) (node (node (lf 1319057) (lf 3522841) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 92369177608216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551833775) (lf 121510733455565)) (node (node (lf 819742003734659206) (lf 3162431) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11215841098488869093392) (lf 139654083887216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5302198343) (lf 1941613)) (node (node (lf 6241624093) (lf 3539303) (lf 6241624093) (lf 6241624093)) (lf 34638441930775) (lf 14027432139) (lf 132507191877809))) (node (node (node (lf 1368199) (lf 141304291852528) (lf 1368199) (lf 1368199)) (node (lf 3154436131) (lf 10200743943) (lf 3154436131) (lf 3154436131)) (lf 7010609527555859234970) (lf 5570617367)) (node (node (lf 14161191059) (lf 3195173) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064422562) (lf 119858042454056) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 17248526497) (lf 193520221159456)) (node (node (lf 84122774184073) (lf 3424585) (lf 84122774184073) (lf 84122774184073)) (lf 3557187619) (lf 1477224663142154248) (lf 132507057873101)) (node (node (lf 2080595991) (lf 3424627) (lf 2080595991) (lf 2080595991)) (lf 9076653869361651925158) (lf 7449731147) (lf 2023651))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 15704342535) (lf 26940786647049) (lf 26940786647049)) (lf 12685107373) (lf 1558296054712647706)) (node (node (lf 83417800140907063963435012) (lf 3260715) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 116560447045686) (lf 15906218155) (lf 15906218155)) (lf 11880072519325024026691) (lf 24025546790)) (node (node (lf 7969822190145161576584) (lf 3424597) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824083) (lf 8560262138234951729288) (lf 7449960495)) (node (node (lf 2214846489) (lf 3416479) (lf 2214846489) (lf 2214846489)) (lf 11511025036863824265240) (lf 7583965263) (lf 25233924152)))) (node (node (node (node (lf 548899) (lf 25502122044) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 10200743941) (lf 12013887651) (lf 12013887651)) (lf 12416524441) (lf 680003)) (node (node (lf 1433735) (lf 3227925) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 14227767313) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819325087) (lf 6241869853)) (node (node (lf 2080579607) (lf 3522871) (lf 2080579607) (lf 2080579607)) (node (lf 12819243183) (lf 128657088397396) (lf 12819243183) (lf 12819243183)) (lf 112713432342723) (lf 131407546245291)) (node (node (lf 981871590655615122) (lf 3514795) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996995733) (lf 981897982156300482) (lf 62129856946225))) (node (node (node (lf 565253) (lf 140204310388927) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 15704342533) (lf 99517413531813) (lf 99517413531813)) (lf 11584825526706189451290) (lf 1531270608053633044)) (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 109961363914776) (lf 129204361732267) (lf 129204361732267)) (lf 12819341489) (lf 121510666272924)) (node (node (lf 31337759301653) (lf 3350935) (lf 31337759301653) (lf 31337759301653)) (lf 132503030849709) (lf 647239) (lf 893035)) (node (node (lf 14832345243) (lf 3457387) (lf 14832345243) (lf 14832345243)) (lf 11437260579666835947558) (lf 14027432133) (lf 141303419347121))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 12080021511) (lf 96218610196643) (lf 96218610196643)) (lf 846779546229620890) (lf 22951804950)) (node (node (lf 12013756563) (lf 3211559) (lf 12013756563) (lf 12013756563)) (node (lf 4094009387) (lf 139649252048936) (lf 4094009387) (lf 4094009387)) (lf 855787295642878112) (lf 15772442787)) (node (node (lf 119307817394327) (lf 3162443) (lf 119307817394327) (lf 119307817394327)) (lf 3691405331) (lf 128107132035271) (lf 130307833036972)) (node (node (lf 10805829787) (lf 3252619) (lf 10805829787) (lf 10805829787)) (lf 9076653868811560468630) (lf 14027448519) (lf 1859763))) (node (node (node (lf 1286277) (lf 3211529) (lf 1286277) (lf 1286277)) (node (lf 10920724715757726105608) (lf 16643981319) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12685058221) (lf 122610379350227)) (node (node (lf 117108257235091) (lf 3211569) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 136351656640566) (lf 12684992677) (lf 12684992677)) (lf 15235326147) (lf 136905372803241)) (node (node (lf 50029859676187) (lf 3359063) (lf 50029859676187) (lf 50029859676187)) (lf 31339638579237) (lf 58829979623499) (lf 8523735087)) (node (node (lf 10805829785) (lf 3539325) (lf 10805829785) (lf 10805829785)) (lf 12416639157) (lf 7583965257) (lf 136905775456473)))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 12080021509) (lf 29139809902627) (lf 29139809902627)) (lf 9150418326558640242840) (lf 14698586323)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 15704342545) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17114325175) (lf 6241869853)) (node (node (lf 84022336846697872777953286) (lf 3309881) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 7822338331541218279556) (lf 131407411962027)) (node (node (lf 1946378261) (lf 3457381) (lf 1946378261) (lf 1946378261)) (lf 6936804533563976614036) (lf 5167996997) (lf 13577312605488510795824))) (node (node (node (lf 1613957) (lf 1153061708850118846) (lf 1613957) (lf 1613957)) (node (lf 810742502202318980) (lf 16643981317) (lf 810742502202318980) (lf 810742502202318980)) (lf 105016045559963) (lf 121510599237781)) (node (node (lf 1812127763) (lf 3211553) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 131951596797976) (lf 102816082649251) (lf 102816082649251)) (lf 17248542905) (lf 139652943790286)) (node (node (lf 18143619751945) (lf 3490115) (lf 18143619751945) (lf 18143619751945)) (lf 11879686313) (lf 113263053914246) (lf 7315742765)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (lf 11437260579116744491030) (lf 15906480325) (lf 9445818464107210014928))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 783718705347707014) (lf 12482723847) (lf 783718705347707014) (lf 783718705347707014)) (lf 33539064504349) (lf 136903761928345)) (node (node (lf 29138736029715) (lf 3408169) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 116560312827956) (lf 7315267629) (lf 7315267629)) (lf 1153025970560958624) (lf 23891640356)) (node (node (lf 119307817394325) (lf 3293515) (lf 119307817394325) (lf 119307817394325)) (lf 12282405043) (lf 128107668906181) (lf 69826572574827)) (node (node (lf 10671579287) (lf 3449251) (lf 10671579287) (lf 10671579287)) (lf 66524279136309) (lf 14966972619) (lf 16712130743))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 10200743953) (lf 101716168335525) (lf 101716168335525)) (lf 34638576148527) (lf 121510733373595)) (node (node (lf 99516339658901) (lf 3277107) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 15235375299) (lf 136355549880488)) (node (node (lf 10404224882845128286226) (lf 3490135) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 29140480991253) (lf 12175328513094859710530) (lf 132507192090799)) (node (node (lf 2617548835) (lf 3441023) (lf 2617548835) (lf 2617548835)) (lf 12416639145) (lf 132505178595529) (lf 141303956185273)))) (node (node (node (node (lf 1335443) (lf 210015244632126) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 12482723845) (lf 29140078370853) (lf 29140078370853)) (lf 34638710399003) (lf 14698569875)) (node (node (lf 270353) (lf 3408153) (lf 270353) (lf 270353)) (node (lf 58827026554915) (lf 16643981329) (lf 58827026554915) (lf 58827026554915)) (lf 105015911309471) (lf 761933)) (node (node (lf 100615985488019) (lf 3522875) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 131957099724906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 954875284611965060) (lf 1071986469458690218)) (node (node (lf 4093911069) (lf 3408231) (lf 4093911069) (lf 4093911069)) (lf 846776247694688404) (lf 7315529805) (lf 141303419363565))) (node (node (node (lf 319495) (lf 141304358969585) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 139271) (lf 30239724216359) (lf 30239724216359)) (lf 105015911276715) (lf 990910679573217428)) (node (node (lf 5570256915) (lf 3391779) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 100066832859176) (lf 837765199746654370) (lf 837765199746654370)) (lf 12685090977) (lf 139652943691934)) (node (node (lf 10330428896601853558792) (lf 3293509) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8855234388183685070992) (lf 44535120437257) (lf 7584194637)) (node (node (lf 1302559) (lf 3457393) (lf 1302559) (lf 1302559)) (lf 101717107859607) (lf 5436465227) (lf 9445818464106941382832))) (node (node (node (lf 237573) (lf 3350935) (lf 237573) (lf 237573)) (node (lf 26940786663461) (lf 14227767303) (lf 26940786663461) (lf 26940786663461)) (lf 4094074925) (lf 136354006106264)) (node (node (lf 29139004497941) (lf 3522857) (lf 29139004497941) (lf 29139004497941)) (node (lf 90673421238059478307651620) (lf 136351522422836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033730115) (lf 7449665575)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550856883) (lf 128107668906121) (lf 69826572574799)) (node (node (lf 14966579351) (lf 3187075) (lf 14966579351) (lf 14966579351)) (lf 31339638497305) (lf 16040845519) (lf 3080313))) (node (node (node (lf 385055) (lf 3162383) (lf 385055) (lf 385055)) (node (lf 101716168335497) (lf 12080021521) (lf 101716168335497) (lf 101716168335497)) (lf 69823216705567) (lf 8191345281055680184474)) (node (node (lf 6641530511650192507012) (lf 3473717) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 139650460008506) (lf 7449485359) (lf 7449485359)) (lf 46734412128323) (lf 1925227)) (node (node (lf 102814874558611) (lf 3440987) (lf 102814874558611) (lf 102814874558611)) (lf 93089501971846011145191444) (lf 129206509478091) (lf 140203773485231)) (node (node (lf 3422871587) (lf 57349) (lf 3422871587) (lf 3422871587)) (lf 136901614297257) (lf 1080978823360086160) (lf 1153058410315186360))))) (node (node (node (node (node (lf 548869) (lf 7315628093) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1187845) (lf 11476983971) (lf 11476983971)) (lf 101716973658265) (lf 5704933443)) (node (node (lf 1433745) (lf 3326223) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 12483436602) (lf 128105521225897) (lf 128105521225897)) (lf 11732696719070564040734) (lf 1810525)) (node (node (lf 30238247673875) (lf 3424567) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 136352864600136) (lf 7449600047) (lf 7449600047)) (lf 5704851525) (lf 1630362445917274154)) (node (node (lf 120409073901723) (lf 3440993) (lf 120409073901723) (lf 120409073901723)) (lf 11363464596172608667668) (lf 129206509461699) (lf 1144045712696787118))) (node (node (node (lf 73733) (lf 141304358887615) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 14228168788) (lf 95119098552483) (lf 95119098552483)) (lf 32439015923739) (lf 46734814781461)) (node (node (lf 1450129) (lf 3162395) (lf 1450129) (lf 1450129)) (node (lf 10994736881380318609451) (lf 98966247473176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551833759) (lf 121510733455517)) (node (node (lf 1253401) (lf 3211583) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126800) (lf 139654620758136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5302198343) (lf 7584194667)) (node (node (lf 10805813403) (lf 3359083) (lf 10805813403) (lf 10805813403)) (lf 31339772698647) (lf 13758980293) (lf 141303419347177))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 3691307043) (lf 10201653272) (lf 3691307043) (lf 3691307043)) (lf 855787295844221098) (lf 22951903302)) (node (node (lf 10403111059) (lf 3227941) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 128654135607336) (lf 1417261) (lf 1417261)) (lf 12416589985) (lf 23622975520)) (node (node (lf 101715094462613) (lf 3457353) (lf 101715094462613) (lf 101715094462613)) (lf 3557187603) (lf 1477224663142137864) (lf 132507057873069)) (node (node (lf 4228112411) (lf 3473779) (lf 4228112411) (lf 4228112411)) (lf 9076653869361651925142) (lf 7449731143) (lf 2023635))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 89462576903014139050622984) (lf 15704580202) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12685107357) (lf 1558296054712582170)) (node (node (lf 83418980732527781374738436) (lf 3309867) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 119858981978166) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 196819963920422)) (node (node (lf 7969822190145161560200) (lf 3473749) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 6863008549520194945170) (lf 8560262142083443769480) (lf 69826438324303)) (node (node (lf 2214830105) (lf 3441021) (lf 2214830105) (lf 2214830105)) (lf 11511308765289750364184) (lf 5436448841) (lf 141303956300009)))) (node (node (node (node (lf 9518817198302440767492) (lf 208914457788476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 10201636888) (lf 15235113123) (lf 15235113123)) (lf 16711622825) (lf 679955)) (node (node (lf 1695879) (lf 3277077) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 14228267092) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17114325179) (lf 6241869909)) (node (node (lf 3691192343) (lf 3178809) (lf 3691192343) (lf 3691192343)) (node (lf 16040468655) (lf 131955623329876) (lf 16040468655) (lf 16040468655)) (lf 117111478853827) (lf 130307900334283)) (node (node (lf 981886983952629915) (lf 3375461) (lf 981886983952629915) (lf 981886983952629915)) (lf 99517816152213) (lf 1053955576194228418) (lf 62129856716849))) (node (node (node (lf 1122437) (lf 140204310257855) (lf 1122437) (lf 1122437)) (node (lf 774711505958748292) (lf 15704563818) (lf 774711505958748292) (lf 774711505958748292)) (lf 11584834533905444192282) (lf 1531274456545656852)) (node (node (lf 1812111379) (lf 3359007) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 116558433779736) (lf 102815948431523) (lf 102815948431523)) (lf 12819341473) (lf 121510263619740)) (node (node (lf 18143619768329) (lf 3547567) (lf 18143619768329) (lf 18143619768329)) (lf 11879702697) (lf 113812943986883) (lf 7315742797)) (node (node (lf 10805813397) (lf 3211631) (lf 10805813397) (lf 10805813397)) (lf 11437260579666835947542) (lf 14832771277) (lf 141303419314385))) (node (node (node (lf 79791760533807327459983364) (lf 3227907) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 12080701492) (lf 100616656707747) (lf 100616656707747)) (lf 855786745484361882) (lf 136903762026697)) (node (node (lf 14161240211) (lf 3227943) (lf 14161240211) (lf 14161240211)) (node (lf 7315234859) (lf 100067638165556) (lf 7315234859) (lf 7315234859)) (lf 1153025970829459632) (lf 128658095751330)) (node (node (lf 119309428007063) (lf 3195211) (lf 119309428007063) (lf 119309428007063)) (lf 3959840803) (lf 128107668906183) (lf 131957301805228)) (node (node (lf 10805829783) (lf 3375481) (lf 10805829783) (lf 10805829783)) (lf 1515577) (lf 14966989007) (lf 1728691))) (node (node (node (lf 1417349) (lf 3227913) (lf 1417349) (lf 1417349)) (node (lf 10920724719606218145800) (lf 16644104312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12685058205) (lf 122610379350219)) (node (node (lf 99516339626131) (lf 3244337) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 139650191573046) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 132506789159081)) (node (node (lf 50031738724379) (lf 3408215) (lf 50031738724379) (lf 50031738724379)) (lf 31339638579221) (lf 58829174300739) (lf 110621361578709332567638062)) (node (node (lf 10805813401) (lf 3359103) (lf 10805813401) (lf 10805813401)) (lf 101717107974313) (lf 101553901283135817486237712) (lf 136905775456441)))) (node (node (node (node (lf 1204359) (lf 25636626542) (lf 1204359) (lf 1204359)) (node (lf 2751766563) (lf 12080685108) (lf 2751766563) (lf 2751766563)) (lf 1531963) (lf 14295916739)) (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 15704662122) (lf 1400875) (lf 1400875)) (lf 17114325167) (lf 6241820749)) (node (node (lf 87421443301523) (lf 3359035) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 918844288368394372) (lf 131407411765419)) (node (node (lf 4093878299) (lf 3506533) (lf 4093878299) (lf 4093878299)) (lf 846777897163571364) (lf 7315497035) (lf 1657386792661942320))) (node (node (node (lf 1105927) (lf 1153061708849987774) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 103916399648939) (lf 119311307415701)) (node (node (lf 3422740499) (lf 3277089) (lf 3422740499) (lf 3422740499)) (node (lf 129204361715875) (lf 136349643374616) (lf 129204361715875) (lf 129204361715875)) (lf 12819243169) (lf 122610177917086)) (node (node (lf 31338296188949) (lf 3178821) (lf 31338296188949) (lf 31338296188949)) (lf 132503030833321) (lf 1646665) (lf 925805)) (node (node (lf 14832345237) (lf 3375473) (lf 14832345237) (lf 14832345237)) (lf 105015777091763) (lf 15906611405) (lf 9445818464107210014896))) (node (node (node (lf 7379382255801213173892) (lf 3293443) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819750800968704134) (lf 12483354682) (lf 819750800968704134) (lf 819750800968704134)) (lf 4094124085) (lf 136354006204616)) (node (node (lf 46730922074131) (lf 3424553) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 119858847760436) (lf 4094009381) (lf 4094009381)) (lf 1153024871049330848) (lf 23891312676)) (node (node (lf 101715094446217) (lf 3342667) (lf 101715094446217) (lf 101715094446217)) (lf 12550840499) (lf 119310502109321) (lf 8523751535)) (node (node (lf 12819095707) (lf 3473785) (lf 12819095707) (lf 12819095707)) (lf 31339772715033) (lf 16040714443) (lf 17114783927))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 10201735192) (lf 128104447402149) (lf 128104447402149)) (lf 34638576148511) (lf 122610245066907)) (node (node (lf 117108525703317) (lf 3375413) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 128655343566906) (lf 3288719403) (lf 3288719403)) (lf 8338874188302428700867) (lf 131957033337000)) (node (node (lf 10404368998033204142098) (lf 3539287) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538930286629) (lf 12175328519692063703115) (lf 140203907735759)) (node (node (lf 2885984291) (lf 3473791) (lf 2885984291) (lf 2885984291)) (lf 12416639129) (lf 132505178579145) (lf 141303956054201)))) (node (node (node (node (lf 1597587) (lf 210015244632126) (lf 1597587) (lf 1597587)) (node (lf 3020234789) (lf 12483338298) (lf 3020234789) (lf 3020234789)) (lf 33539064487979) (lf 981901281160872082)) (node (node (lf 401425) (lf 3424537) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 16644186232) (lf 58827831894059) (lf 58827831894059)) (lf 140200551866551) (lf 761885)) (node (node (lf 711652314142883974) (lf 3178813) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (lf 1630279) (lf 1071986469458493610)) (node (node (lf 6241394717) (lf 3424615) (lf 6241394717) (lf 6241394717)) (lf 846777897163456660) (lf 6241755205) (lf 132507192107185))) (node (node (node (lf 581639) (lf 17249067257) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 1187847) (lf 3154452519) (lf 3154452519)) (lf 105015911276699) (lf 972894631594852500)) (node (node (lf 10134659219) (lf 3424547) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 102265856147496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 17248526521) (lf 6241787937)) (node (node (lf 10330428900450345598984) (lf 3342661) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1466419) (lf 1477224663142154308) (lf 7584194605)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (lf 105015642742935) (lf 5436465223) (lf 9445818463007429755056))) (node (node (node (lf 368645) (lf 3416479) (lf 368645) (lf 368645)) (node (lf 31338833174565) (lf 14228185172) (lf 31338833174565) (lf 31338833174565)) (lf 4094074909) (lf 1794139)) (node (node (lf 46731190542357) (lf 3162411) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 139650057355316) (lf 11879686315) (lf 11879686315)) (lf 5570601027) (lf 24025874502)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282388643) (lf 8560262142083443769540) (lf 69826572574767)) (node (node (lf 14966841503) (lf 3219847) (lf 14966841503) (lf 14966841503)) (lf 66524279119913) (lf 8781650092566125297862) (lf 25233924152))) (node (node (node (lf 647199) (lf 3211535) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 12080783412) (lf 128105521160359) (lf 128105521160359)) (lf 69823216672815) (lf 999920078253867162)) (node (node (lf 7822122132367603810436) (lf 3506485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (lf 5167947843) (lf 61030211084331)) (node (node (lf 120407060603027) (lf 3490139) (lf 120407060603027) (lf 120407060603027)) (lf 11363464596172608782372) (lf 120410282221763) (lf 1144046262788374734)) (node (node (lf 10699336765825203077155) (lf 1105925) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 136901614297241) (lf 1080978823225868432) (lf 1153058410315055288))))) (node (node (node (node (node (lf 286727) (lf 25502253148) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 1089553) (lf 12013854883) (lf 12013854883)) (lf 136901614280873) (lf 5704933395)) (node (node (lf 1695889) (lf 3178773) (lf 1695889) (lf 1695889)) (node (lf 128104984289417) (lf 13422362641) (lf 128104984289417) (lf 128104984289417)) (lf 12819325111) (lf 6241869909)) (node (node (lf 1677910035) (lf 3473719) (lf 1677910035) (lf 1677910035)) (node (lf 11879702699) (lf 139651399532616) (lf 11879702699) (lf 11879702699)) (lf 5704884293) (lf 131407546245347)) (node (node (lf 120409073868947) (lf 3473761) (lf 120409073868947) (lf 120409073868947)) (lf 101716973740181) (lf 129207314800843) (lf 1974385))) (node (node (node (lf 172037) (lf 141304358756543) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 14630469637) (lf 99517145063587) (lf 99517145063587)) (lf 11584834534455804051498) (lf 1531274456545771588)) (node (node (lf 1712273) (lf 3195163) (lf 1712273) (lf 1712273)) (node (lf 96218878664867) (lf 100065759117336) (lf 96218878664867) (lf 96218878664867)) (lf 9371806279240076607646) (lf 121510666338508)) (node (node (lf 18143619768341) (lf 3277119) (lf 18143619768341) (lf 18143619768341)) (lf 97318524526761) (lf 598087) (lf 7584194667)) (node (node (lf 10537361557) (lf 3391851) (lf 10537361557) (lf 10537361557)) (lf 34638307680279) (lf 14832738507) (lf 132507057856721))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 3691372583) (lf 11274616839) (lf 3691372583) (lf 3691372583)) (lf 855787295844221082) (lf 22951903254)) (node (node (lf 12013723795) (lf 3309861) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 131952670539816) (lf 3288703019) (lf 3288703019)) (lf 17248493729) (lf 193520221159456)) (node (node (lf 119307280507029) (lf 3490121) (lf 119307280507029) (lf 119307280507029)) (lf 3959873587) (lf 128106595147973) (lf 131957302051020)) (node (node (lf 4228112407) (lf 3506547) (lf 4228112407) (lf 4228112407)) (lf 9076626847213796245654) (lf 12322920481182758551622) (lf 2023603))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 10920724719606218145828) (lf 16107044871) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 103916399665325) (lf 12765561280206010400794)) (node (node (lf 83418980840616371454885892) (lf 3457325) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685025453) (lf 128655075131446) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 196819963920422)) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 8560262142083443753096) (lf 69826438324271)) (node (node (lf 10625473221738958618640) (lf 3473789) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11511308765289750265880) (lf 62127843418185) (lf 141303956299993)))) (node (node (node (node (lf 1204357) (lf 208914457788476) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 11274616837) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16711622809) (lf 6107586627)) (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 14630469649) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12819292335) (lf 51133398294557)) (node (node (lf 3691175955) (lf 3211577) (lf 3691175955) (lf 3691175955)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (lf 117111747289283) (lf 130307900137643)) (node (node (lf 1286173) (lf 3391845) (lf 1286173) (lf 1286173)) (lf 103916265447573) (lf 1679437) (lf 1657386792662171728))) (node (node (node (lf 1220741) (lf 140203773386943) (lf 1220741) (lf 1220741)) (node (lf 810740302977712260) (lf 16107044869) (lf 810740302977712260) (lf 810740302977712260)) (lf 105016045559987) (lf 117112149942421)) (node (node (lf 3422724115) (lf 3522847) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 119856968712216) (lf 129204227498147) (lf 129204227498147)) (lf 17248542909) (lf 140202699612367)) (node (node (lf 31338296188951) (lf 3391811) (lf 31338296188951) (lf 31338296188951)) (lf 132503030849705) (lf 109964519030918) (lf 7315742765)) (node (node (lf 12684894365) (lf 3244399) (lf 12684894365) (lf 12684894365)) (lf 11437233557518980268054) (lf 15906513101) (lf 141303419314353))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 12214255623) (lf 100617059377319) (lf 100617059377319)) (lf 1548349) (lf 119311307448473)) (node (node (lf 7748434236364146507923) (lf 3309863) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (lf 1153025970829459616) (lf 7315431461)) (node (node (lf 88520954912905) (lf 3244363) (lf 88520954912905) (lf 88520954912905)) (lf 3959840787) (lf 119311039013061) (lf 1957999)) (node (node (lf 12819112095) (lf 3408249) (lf 12819112095) (lf 12819112095)) (lf 31339772813353) (lf 16040730831) (lf 135255098540210))) (node (node (node (lf 1679493) (lf 3178765) (lf 1679493) (lf 1679493)) (node (lf 10920724719606218129416) (lf 17046683655) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 851282596235411612) (lf 122610379350171)) (node (node (lf 117108525670547) (lf 3309873) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 109963645616186) (lf 15906349229) (lf 15906349229)) (lf 14161600707) (lf 136904835670185)) (node (node (lf 50031738740763) (lf 3424599) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834789) (lf 58829979607107) (lf 140203907735787)) (node (node (lf 725166411895472272) (lf 3383707) (lf 725166411895472272) (lf 725166411895472272)) (lf 101717107974297) (lf 114912858317001) (lf 136905775325369)))) (node (node (node (node (lf 1335431) (lf 210015244632126) (lf 1335431) (lf 1335431)) (node (lf 3020202019) (lf 12214255621) (lf 3020202019) (lf 3020202019)) (lf 34638710399027) (lf 14295916691)) (node (node (lf 1187857) (lf 3293463) (lf 1187857) (lf 1187857)) (node (lf 32438613270563) (lf 16107044881) (lf 32438613270563) (lf 32438613270563)) (lf 17114325151) (lf 761941)) (node (node (lf 100615582834835) (lf 3391803) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (lf 954873085387358340) (lf 129207851638955)) (node (node (lf 6241361947) (lf 3539301) (lf 6241361947) (lf 6241361947)) (lf 846777897163571348) (lf 5436448837) (lf 1657386792527724592))) (node (node (node (lf 73735) (lf 1153061708313116862) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 17046683653) (lf 30239321546787) (lf 30239321546787)) (lf 103916399648923) (lf 121510330671253)) (node (node (lf 5570224147) (lf 3293473) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 139648178307096) (lf 129205167055019) (lf 129205167055019)) (lf 17248542897) (lf 139652943790238)) (node (node (lf 10330320810210796666888) (lf 3195205) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16174686381) (lf 44535120453701) (lf 7584194637)) (node (node (lf 14832607389) (lf 3408241) (lf 14832607389) (lf 14832607389)) (lf 105015777091735) (lf 8707854109071898132676) (lf 8892402629997261095088))) (node (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 819750800901554310) (lf 13422362631) (lf 819750800901554310) (lf 819750800901554310)) (lf 4094124077) (lf 119311240331416)) (node (node (lf 46731190509587) (lf 3457321) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234853) (lf 128654940913716) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 195720318058532)) (node (node (lf 119309428007061) (lf 3359055) (lf 119309428007061) (lf 119309428007061)) (lf 12148170915) (lf 128106595131529) (lf 7584211023)) (node (node (lf 14966579355) (lf 3506553) (lf 14966579355) (lf 14966579355)) (lf 66524279136297) (lf 14966972615) (lf 139654621749430))) (node (node (node (lf 918828892453732484) (lf 3293453) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 11274616849) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705591) (lf 122610245001371)) (node (node (lf 117110136316053) (lf 3391797) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 131953878499386) (lf 3288719399) (lf 3288719399)) (lf 1613893) (lf 136355079848104)) (node (node (lf 102815008792731) (lf 3359067) (lf 102815008792731) (lf 102815008792731)) (lf 33538930286613) (lf 12175328519691929477186) (lf 140203907735727)) (node (node (lf 3422855203) (lf 3506559) (lf 3422855203) (lf 3422855203)) (lf 16711622839) (lf 941365585509941392) (lf 136904835801273)))) (node (node (node (node (lf 1597603) (lf 141304358953199) (lf 1597603) (lf 1597603)) (node (lf 3557105701) (lf 13422362629) (lf 3557105701) (lf 3557105701)) (lf 33539064487963) (lf 1744981)) (node (node (lf 663569) (lf 3473689) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 17046683665) (lf 58827831861283) (lf 58827831861283)) (lf 140200551866543) (lf 6241820749)) (node (node (lf 819738705199775878) (lf 3277117) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 62125695688745) (lf 139653681234026) (lf 62125695688745) (lf 62125695688745)) (lf 4899528771) (lf 1062978719843958954)) (node (node (lf 4093878293) (lf 3457383) (lf 4093878293) (lf 4093878293)) (lf 1499191) (lf 7315497029) (lf 141303419363561))) (node (node (node (lf 1122439) (lf 17249067249) (lf 1122439) (lf 1122439)) (node (lf 3691323431) (lf 1105937) (lf 3691323431) (lf 3691323431)) (lf 105015911211163) (lf 990909030104334484)) (node (node (lf 10403094675) (lf 3522851) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 109962437656616) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12685025441) (lf 23623073872)) (node (node (lf 10330428900450345582600) (lf 3375433) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3691421747) (lf 12101424440460528091144) (lf 893005)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (lf 135801968320663) (lf 7449747535) (lf 679987))) (node (node (node (lf 630789) (lf 3449251) (lf 630789) (lf 630789)) (node (lf 22542605918217) (lf 14630469639) (lf 22542605918217) (lf 22542605918217)) (lf 11658617006051033448476) (lf 51133398278171)) (node (node (lf 46732801155093) (lf 3195179) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 102266795671606) (lf 11611234469) (lf 11611234469)) (lf 5033746499) (lf 24025874470)) (node (node (lf 7969822190145161576596) (lf 3375445) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12282388627) (lf 7969930299079227113608) (lf 8523735147)) (node (node (lf 8191210140627843104918) (lf 3375485) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279119897) (lf 1712209) (lf 25233924152))) (node (node (node (lf 647215) (lf 3244303) (lf 647215) (lf 647215)) (node (lf 128104447402121) (lf 12214255633) (lf 128104447402121) (lf 128104447402121)) (lf 69823216672799) (lf 999920078253801626)) (node (node (lf 7822230220957683957892) (lf 3522869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 119860189937736) (lf 4228243499) (lf 4228243499)) (lf 5704818755) (lf 59930564976683)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (lf 11363464596172608782356) (lf 129206375243971) (lf 1144046262788374702)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 12416622761) (lf 1728595) (lf 1121531562716496056))))))
set_option maxRecDepth 524288 in
private def p2461108 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x229e1aa8446800b277445340018386040c0978005021a285c0f0800108e2124c51b8c4314661f4c1fb881913da219c49f895f131a3034625c02b004a30cc3fe8a23182f19345e24c0d908228bc01489258e6a1b4a132c6eb145d000650b81670052009c012800114661f4c1fb8c2d078a0f24509833d0f9a0d6c2bb8a1b08aa0e0447b88f910ba217c46989e500b6134c3fd831d04f2099202dc8411012202c51786850d121c9c5138a2b0b121a02000ca170052009c01287df139e275442e886111ee235c000805b14260e1422784cf09a20fcc18e826480b71f7c4e6886713da303c1f587d509a628dc6068a0f102a0ce460b4001942e1f7c4e6886713da059c02d80011896286c0b988a7109624946278a37103220541828480989f0d6c3ea83c5189b12f42234c4b8fbe273c42e88f7139a219c4f687d9140a00a401184151766284c607835307d61f0c3ea83c1146e210c6068a0f102a093c19c824d0e9e1d7c2658a2b08d611b415d8b6898932734623c86713da31163aa881498871f7c620cbe3103130fe32285c5102930f643389ed103130ee19c84d284cb09945074c3986b60f1261bc26b141d30d64f68867136a1e42619c02b004e3092618c9d5185f2e0c36f4c2d8fa60d4c1f883c49857218446b4c298b0e1a0a613c50f0c71309634b862c98471f84610c80b183f273c60ec9e313c1306e3448c1990ba27844054bb98056009c5dc4c178eaa28ba60ac4030ff5304e2468b40982321744cd4c0f86a60fac1e24c0d805200945e7cbcf04d5213e19c84d4800b04bc0e18103000a043442749fb97160df2466c86713da205a427ca17141e08d45e98a3307f61f4c5dd83c70792284c19e835b08e2286c22a805b140600a40138003000227ec1c288f510ce24544b5842705fa092446588cd1096213c453887f02ea2f0404048ff90ca23fa605c40d06720a42604c96110ba301e4e787de980b2f8c3ef4c038052009c600c7e1139e278c47b838097ff218c4b34bfd90ba263c36a4bfb8c562fe64c989bd12c92fde1c08bf592ce2fce4c588fc97e325045f7c9e312c12fb620387fe97d72ddc47d4be98ed2205a5f3c75517cb1f8c40b8be3939a2f864f789ec97bf1bb439a8a2e97bb1b745edcbad13992f4e01580290daa2f465c687e0976f27444e989b890a71a2440545c78a4a1b722bbc9fd00460d7c1ae80208843272c466437b87ee1fea002c421046a04bc0e1810300b6280c0148025000227ec0868a17000a28cc3e9837b04de2344469886710ba27b447b85c7143605cc1ad8577114e0f2c2dc884b08e2127443e8a3701020c0c40b45c797762f64509437b846a285c42982f71776284c02d8a03000227ec2e3808110fa212c4538173068211541bd8957884e2546433891490a71f4c5e9457786b615dc1e545c78b721f4c50289fd07ee0f24248848f012900160978029004a00145e84577940a27f424d84990129001617b810d142e04bc0e1810300b6280c00089fb000a020443e884b114e1f8c0ba89cd10ce25ac4df89ed0c1208d432286db102a28dc3ea84930796017e19e87c0800b0014433805d939a1f82002c2f70386017c02e805b14060014000895712d626645e08175114a22ac423885311d225441928bb70eae15dc2e34bd986822f5e014802707012f561fb87fc97a711c41fb83c897a309bc5e7c8d710c22f364ea87e09797218c4a34bc992de2ed64e989f291c7100c212c8410ff510860e182fd176a10842128235025e040c02d800111c605d411f8a170c120dec5e3c867137e1f025e2ca1f1787149c2a04bc18c122ef6295864486f700a401388f5139a0dec5de8a12977f147436e4bb98c0618aa5c5c7e1171623da471c2fd046a04bc081805d1406000c4fd88a71156212c429887d11c602041518bb9142608fc50b8bb71332219c4e68bbd97761f8c5194bbb86a61f4c1f883c6977304bc014802706f623d44338999176f14ac3b086dc976b017402d8003000205cc15088ab1362238a5d9c34108aa0df25d8c33f079e08fc1c086e3175f23d45d6c9ef13312eae3e387c50c7618f41cb81b70b6201da5d4c5050da92e9e0db86ab0b4e16d438f4ba588d601da5d1c2f505412e864a589db12692e5e2ec8b96973f0ae43904b9d8e4a1c0a5cdc72b0e012e664ef89a593de26925cbc31901292e563e8883b10612e4e2d482e300ed2e462d48680971f1f3421b867c971b263c5c5c9e3139d2e26088810f16712e1e1d586df170b241c5c1c9bd133d2e0643d808096ff03443144b7d888e077433e4b7b830e19f25bcc48b088d2dde430899296eb04341d64b73847e0eaa5b8cb6b12d52dbe22387c710652db635886af01292dae433895e968f219c5a34b55801a08845aa4b698e361c8417785a900ed2d9e43e8b6580c62d8e425887096c31d4436f4b5f908a00325aec6c90b121c7a5adc6c90d9600825acc0e116af00345aac063108a276c4374b538fc20eac5a8c9cd169f27bc4804b4d92d62d2e4338b49939a1f6a5a3c9990db92d1642d895c9687161c357867896830d542308446967f11dc40b4b3d8a5a2cee2c184f4967309141238b37801a020442489dd10f92cd643e80809667201c598c85f13c92cbe3e087dd137e27bc4e64b2d89d6139c38c4b2b87f2058a594c0f70c79171e29585e30b8d2c9e0c4800f00ed) (ReplayFast.packedGroup 6 0x344e4f48d1197fe18a2687cd031539343624984d29a17037c1bf4d098a0a341e3688b33132134163938d03900e340666a89e099ff141467ec6d119f72fe4313429985320a7c331866102da05c42b7856b16ad252e4ed894a99f3139c2d28518877707fc1dd839899ef184c33e4cf59016277c43389ed167d33ce1f983c299e320c441a8497172d144e2d8851299df16c428c4ced80ce01a4053874b0f7933ae0e681d909a133a62ea85c90f75339e3ba85f30f7533962498834997332e447b4ce3971a1f6a600c3d31801338618b829099bb33745114cdf90ba260c3604cdd99ae30ca66dc5ff19b318ac66bc96119ab2174669c9cf0fb5334662b87da999f26f44a24ccb93aa1f6a659c477103132c63958a2a978700ac0128bc2994b2fbc4e74c1788121ff25d5c4090ff509965198265182e0f346598ccb0fa6285c1d283a11756284c1e78a0f0dde32c25d5c001141632945d58a230c0200ac013862b199b2f1c4af4ccb8002282c6528cc9879a1ff2659c3cd000232cc5054cc792be18042938cc590ce25ac3224cc3861e095a660c807197f2f844ef4cb1943e149c2bb8c370dc509965198c1704c9264e43389990dc509961328a130052009c65887d3142e0cfc1c0899311f532c60008a0b04ca284c6588ca50ff932f63b78b94996300a401383fd0822285c507833f070223dc42e88d31961305e60b8a32997727944034cb993c6234a658c029004a32c265bc819196b2f24322489b93a625ba132c0011416102444d826518ce2eac5118c3312ca264e43089930aed09960008a0b081232cc08186510ca6288c50f8265186532ce4018ca58ca2194c5118a1f0a4e18046198c7596e2191246bc9ef12d5226e0008a0b0812040c50289fd004620f44208a37145e235c65a87ff194a285c6598a0f1136287c02b816302c2078407b8c75144532d62048bab14461d546198b6b1029235e32886531446287c61986970bd6258c63986be84cb25844b2885d10c2099446b8a16913708fc44d4cb3981a287c2bb8c6104c932c611f826a97571f1c502802301ee2eac1cb8c8385d60e6261bcbad1319226e6418c368003000444d4caf81021204656c8811362249a655c5270db930060148027067e300264ac88f13b622c2646c3ff1875213e1ff884e99130d542308394978b0ffc19c84ca90b7020442d888491af235c4a28c888003043450b87d300020f3460b8c8d14260f6c507802b00521fec5e28bfd12813236081810d142e000460b8c8d10ce27b46168493146e322e238881898df11542144c4b8bd61b1260bc83d108228dc51787550aee251e64f8814922b26644f7893e8003040c0868a17000224544a38a1307ee1f4c61c8a1b068200a4013838111ee23f442e88631282259c6254947821a285c0818001122a322c1fb87d3004a04940148c0f17760d4c6378493091e08d44338a3713323254507826b11b2218c4a38c16995318243314c8b97aa285a48aca170fa632a43fa883d108230e451b8a2f143624545098c0f08e2322a654ca170fa620f442083f7146e28bc61c8a1b122a284c65287fe922b00a41a08455176623d447c886710be24544f689e5085210ac40a880908e20a543a787530e460f145158ca78f961c6a652c83d146e0fdc3e98029004a303c5dd835308e212bc11a8819072a27b413a886718f2283a651c1870d0531d60158027108228bc34b8c7498a731cc4a142659282234c0158029004a314c1358545141e17ac1324ca1867e0e02641cc830aed236e0c3844c90cb219446d48d593a6235264fcbe1131932763b488149937325c4054c9197f62ea263cc8d104d50006000889b94661f6c4e7885d131e15de01580290da9106e62087da80b71f542498c0e800300040868a1702ce040c3e9889b08e230b450983f718720f141e48a1b067a1f342bb805b08361fec63c83db191a283c43389991921016e014802708aa0e0c02d8c97966223e244dc10d142e1f4c000810311360f3464b8a37107a124c6468c2d0792219c509899907b61fec6488a0e99332cc44b14c97820600040868a171136322c61e8c8c992b1fec37786eb143e28bc2938c938eaa1b72648c2350dde287c647c5270dc532361e687d3024a24fc6378a1307b6283c5e287fa98df24fc3e98353177630b4637848f0ff62f1460bc9fd005600940118253003607fc1ca839908da305c07e4bc5805600943778bc4991700ac0148841145e20644f68867131a1cd436c4c859866288a44fc7550dbd226e0128027027e227c43088d7128a226443389ed190a32245098c791136217447b87d300520fdc61c8a1b083e0e0261cc487187132263e9802b004a2eec1f882350ff630dc5e24c8786b612742234c85907a206451b4bd58fa62f52641cc6111a5320640b8c7f969627b263ec81518f72f844c04c798052009c012813f070a319444d4c77862a025263ac62d0bd6258c3638c7390be2612638c9671016218c4f44b6b96d627b2637c3f10ff931b643189d70fbd31ae3628c698b7e205261bc029004a1bbc61b4c6788061ff2632c9e311ed318e602881498a700ac0128c530a8a17ac5174c6193c6263a62fc9d718bb262c4504bb5976a205a62dc6e90ff13166288863898af217c4e848a593b6229262ac755102d314e375823f141d314642f8c4f93a21f72606c6ef17d9)) (q (ReplayFast.packedGroup 6 0x29c05286d3131a263c4c8886710ba217c4cc89ed136e27944038697151a19345448db70fe236f454c87b710761d3c6ca4dbd8bd61e3c3a98dbb907a2a826dbca951b6e2a642f587510f1d36e60f186c49b6f01a4033874b014e02943dc8db58e9e32aa6d9c0630ae2252c4374db199c61b4a6d7c7e3171a1b4a6d6c601165d36863a98da1102936ae3ef89cd1b53219c4f68d609b4f1cac54a4da58b1a1a0a6d1c6cd0f9d36864f688671b3f26343694d9d8a3214cc2b04d9b8ebe1b726ccc9e51b2f217c4c886d29b2b20545504d939932203a6c4c34716e535fe5988d6881af335454e80d7081a100c53c821f14f9035e54a821101ae21744cd8cd5153a35fc53c821f14fa32244f88d891b1e20f45508d9110822a626c8c7531029363e05280a3010a020c3fd84d30fa61f442534d89952a084406b885d1336335454e8d7f014a028c03480670fe2134c3a58d889b1b043453a4d8b868e0eb26c4ccd5153a1fc453c80d710ba26dc4cd8a95014e029404380851b122a643dc874f0f0a1b7c249823f150136263958a790ea21b7c6c3c25b0f2135fe05280a105120a4c11a86eb16c22a62598cb31132135f62278d7b87e20d4c1ca4d778bd61e3a6b9c5eb0f2d352e05280a107f60a4a66accd501ad218e3af86de908b0fac26a40d7952a263c4e089e101ae29e410f8a7d1af635f4422844f071e0fac2308a81150a1cac6b286d1101e17fc6bb484b8e9e1b7a422c0d714f235f410f8a7d108a100453a48459a962a7406b8a791afa0f343f089d710c622844e6886712d624046bd861f043e29f410a89c1042228f45028d7307360cf41a9805f1502182c306810d075e00346bf825f108a04f44238199109535ce6a58a9d01ae29e46be83cd0fc2275c43188a1139a219c4b58901043e29f40688d7f021a35ca6c2c5030da1360e27c851f0a8136063058b5e9aff0f3409d825f07d62a041d787bf0c8d35f66bd8d4b153a035c53c821f14fa08446bf8a7507c21f844e689d710ce218c48088a11afa0e541ce833d06a60344540810d075e097c09d4d7d889e27846be4d7f814602840418a4101ee0e640ad835906a6048a6becd69152935ee4b089e101ae29e410f8a7d13822a34300805f04221a5c31386290d9e03441cd844f101935e634b88069aef1a1427b863e9aeb08fc3714d7387d62a026b8c6050c0e2d5a5a8c7e116a20eb26b6c35706b20082396c72d0a0e1b426a5c98f1a9635b26b7c13d120227bc44c4d6d952a35ae39586d09ad31cac4044d4b81ae29e410f8a7d042a08744e08961042228f4502809700ca28246a58a890c9a194c5468a750a0e13fc3008d690c521a64031886f108e211400680a901fa017c1cc83f115020d2c3e04d69947a281404b80d501ba2d5a6a5c6cf01ae29e410f8a7d042a08744f089c10422140c27c84031a95359e11f83ae9a97352c51e8a05012e18340068845108e21bc031869d100d35961a387c09a971f04404833d1a8f113c1ca4b678e4a1b42465c00d119621264ee88488f1b1e3436248c396ce020242bc10d0c91212e44380e68dc304341d740d7952a1b8454c87250ea209644c78211147a281405280a1012e1b446a38a9d0fb627344e889d710ce217c43189991372228436f86dd0f1e1e4411a81f309b2165c29b85bd059e0a2406b83cd14fa088c20283ed1182230c4638a751502211c42588571a962114435893b001a013c28480d50275351e27b8d471512358e2938d5b8bd61e3c5a389b49a8f029c05280a1010e021452086ef051a0a4c6a3856081af09644b088f7147a281405280a1012e1f6c4e689d110ce217c4cc89b90dbe1b743c78791046a13642cb853705120f346ad884b109221c449b800d00c614241a280d70c0e0dfc0d186289ab70bdc04b88eb06451b861088a950dc2356c3fa8a9d0fb6273443389ed107e2a846b0c75f1029356e05280a105120a4c11a87f1153a1f6c4e6886713321b7c3af883f15411b8610880a7014a028437087230f721ef43a786eb0dda2a746ad82891abf08d46ac4d5d814a028c1e98d0c9ab72a7454483cd0fc2355e4e68867133232aa6a7c0db06fd352606f8c248dc3263c10880a501421b4427b8d491512141454686e1153a353c1e68289046a355c6acc6df16972d2c4cc4d57814e029403480670e9e1d2c3dc4d55892620ca6a7c21109ee35245448505151a1b8454e80a501421f844e688671332353c6a9c2891aa308d46474d4f952a084427b8d491512141454686e1153a1f844e68867133225ac27c8cab191e0fcc54086db0ec228f450280971712192a6a6c6330735352e51e8a05012e04140848b388dc3029c05280a10ca21bac53a87bb051a0a4c293874f046a0f341fd84070dc22a0453e899f067e04344308907075d352605380a50142021c0428a410dda1eec146856105261d3c11a851d079a1b844cc8867139a1f8454e8d4787f6095c00f85329a8b0a343a78d43846a1b7a6a0c341150934fe2228a849a7b21bc0314d3b843e2ea269cc44f1a6f34044054d35983e1f7a699cb3313a134c624684d09a5f1f6c54e4d2d9a4e2a22695c6011a53037c3144d278a0a1b42692c5051a47338c3684d2187be1f7a68fcbfb0da1347627b856096bf211c5af4d1b8a4e191268cc72b100d34366868a809a2f2ccc4b14d158fb6037c688cd1113ad) (ReplayFast.packedGroup 6 0xd4c1cb4ed59cb22a026e1c0df1b853b4e3a7875515423b463e888309d9f0d6c1e54d6d941229046b64ecd8e6a33fa4b1c9d312c53b2e1488a789b3336644034ec993a6264244ec9d311393a2674489f49d8f20f441a4ec5907a1ff2761c84118cd3b064e989429d27029c05280a3139e27444f189d313c227cc403880b0e46113c3dc874f1d2539362388e4c9d7f066c3604ebd8ebe3842485c92d12153aee5ee87da9d7327cc40b4eb78e2e113275ac08300ca3ace06581889d631cd46934eaf86b61f3a756c7231d571d3c38d4ea9941229046b687ce9d4f102c2654ea5818a111a751cb8312e13a8605380a11482021c2b285670a1a14ca74fcbe310293a7620686f49d371cd46814e99895e0e5274bc9bd13753a5629385eb0a7932963ed8ca50c4d2fce3048df692cf259c5f9837e9d27205c23884d09d2324241d6461d8036007c30e4cd599aa2a52747c3ad17120eaa43fc87f01013a363fb84d29d17149c4304e89937a267c36e4e87810222044d888b503cd3a161a987ce9d0731ec3604e818ebe387a73fc477068e206470483ac9313262c4c44e7d8e4e201a73dc01d030e369266accd51cf31c943694e7797321c0a73acc1f102139be28686f09c9b040c1d64dcd8e6a1b426c6c0a3014210243288e4c9acf1cd4403485f8c1236da42ec9df1015203672d885f153a3964540883d0fa2203454c8dff0d0a359c238848d150a0d1c42e8e71101629f42278867880639ca42ec9df13c2219c42e8901130636346e687fc9b1b0f342078d8d0759359e72d885f153a3964540883d014a028c26984d1079a100c206840f14fa29e453a833f021a39bc4ef88671202359a737c44f0d0a202a72cc83d014a028c24983f709a5217e72d86851cde1f6c4e8885f13ca396473a8a809cb3203454c8e5914ea1a141ec8e549ceb0294051849307d639b2739c0a50146132c41384d49cb339bc4068a991bfe1a1405180a101ee10040b2864f1cb139be3428e6f101a395454c4e7188aa202a737ca7d0fb6273c42e89e11cb61a1405280a3079a35744138e6d9bc6132a735c8290e31203672d883f101939a638c87cb088d203672d86851019397e3ed87231a6538de46b89809b17266443389df100d203605380a50146397c5408e371b16134c26a882f089e1eec3dc8723101a277c4f0886710ba26644e787db153a1bac3748a791512399e11f8c8e9cc31bb453c4d8b814a028c1e6840308022a7453a8e61021a202c3ef844f139a13444338471091a24046c58a849c6f029c05280a300ce019453e8e67105e12343dc8a8508de1c8c22a84d5101e2794730885f153a26442068e3714f1399e72f8a8114fa0cfc05280a309a613441e6844f1016277c7308867153a2404206840f14f229d4732c10d1acd398e54a876f0f7139861e68d349cbf0294051849309a613441e683f7089e308c54e4e5d90ba27844034e5b810e020c35d4e5997022a22722c0a7014a391272ac7dd0e6a34ca4f6c9ed1caa37724f6c9ed13e6219c42f89df133a201c39a8a990dd635d453c4e57975a277a72ac33f079a0294051881908e21344206844f14f2202c10f89eb11fe0df2729c8150f1e27b4728c9ef1369393e22784ca9c9b03dc0b24e4b814a028c26984d508e2113c724c8191c8f32fc4054e458f7a1eec391874f1c87201c720ccbf102938fe69987dc988f311c4ef4e3d8eaa387a71dc487150938e633784469c6f029c05287b90e46388a71ac6c1101638ce60e89829c630fdc3ff4e2f8ea21b725c0ce151b95211e423824717012e7e3658b9e9c5b0d6c2224e2b88e220ca6e3c51d1b8d389e0688e269c5303c41cd4e2789ee18f2712cdf10f9d388e10f86d29c431c4c2264e1f98fe205270ec74f1029386e4ce885f13e6205270ccdcb188e260270bc7230da1385663987da9c27037c1c04e11847e1b7a707c40d14f1383611f87c10dbe304660889c09c170eac704c9f31c0f274c4824e0593e6380e4e9899c9c030f4c3ee4d119a221f826ffc06900ca1ab26fec7df1bf727344dfc867137e35926fcc2450dbd37de29385eb0c8a25ac43389810d7d24264b9898b121137d64e68df3867e2f1a6f8c01b003a1b326f7c96d13c6270266fc23f14f1258666f89609bdb180429385050c8a2dc43134deb89e213ac2b04d9d814e02840438a4100d228246ce4de98abe379e2938a889a1b029405183cd07b234326e9c0d11ba537963608c7398e627426f1c44f101531d663a8dbe9bc313dc6efc21f0da937762018a7c9bb725ac43389810d8137662828a889baf0f843f04dd591ae27326e9cc091b7d36de086864698db191c636897280bf2a5406b8db70e561b4c4c68867137e26646d087d1014e02940508069141220ec3dd874f0dba14742938a890c9a1584546851909d21804275805f0f9d374628286269b432a8454a8db701ae368454c872b0da6263443389ed014e02940348067102a1d2c3a787b69b6f035c54a872b0da6264442f89e51b6e2a243268d79151936de3f88a9501ae1cac369898d10ce26644c7885d136e36da6e7c6010c4d37363268a891b9717ac35f4dc984061f3a6e3c74f0db936863928da090c31b744cf886112e219126e2cce31751370e4f28dbd90be258c6df4da781ae369c6d88dbd1539370620387fa9b7f18043144dbd952a035c03480670e96))) (q (q (ReplayFast.packedGroup 6 0x2c3439a87db139e27344f189ef131e240436982110516322411a8ad3067e0f4c1d74f399e4a09e452e8f6d161a21045878f530fb61d3c4e789e313c23ce40e684c31d4a048a7b6c27915c614d412c8f558eaa2a2c5118735102a27cc4f889f51eaa274c4f189bd127226444ce89e11376272c369889f10121e44476824705aa0c8a792c27914ba1bbc3768b0d1e4a13041438f6916223dac75287c70246074c2234f6b961e09e452e8ea502461cd43ed81db1eb21d3c41c4f258dde2c3c3768b0d020609e4571841504b229745458a5b1ed61cd43ed89cf13aa27344f189bd13de263c4dd89010da608446448ad3067e0f4c1d783ad046a091c1448051024206ec7b38f249ed71bbc3768b0d1ed31d547a94f678eae1d64656c081195a120a7b2c2b908893d8e2238f3d09953d7622784c11eb93d863aa87350f22202418e844f09993d7e23084ce9ebb0df4108828a9d4b0d8c7524f5b840a095a7acc9cf13aa278c4de898f1376267c36987910dbe084418e8f57846a0a225adc51d16b53d563aa89f313ea274c4de8991133a26ec3688c930f1e165c26c85089e7b072c0d281ee9e5b0784362427987e63cf41e0823504f21f4c5878f2d15fa149c5a5cb4b0dc53cb613c83f31e7a0f0411a87d3161e1f5458887c306b62a3451287db139e27544e889e3137a274c4f0899f130a227c36f8b0d0e9e1d7c19c86ed16163cac1588f2d03c21b142ef87bb0f6e130c3a18447034a01da79ecf5704f20efc08183f30fa62c3c52e8a251eaa2c3419c84d3099a073423084631e7a1bb4148828b00a208c400d811c9eaf09e41df810307e61f4c58787d516220d6c5468f55161a0ce43ed8e1f1e3e273c3a78afd13c61bb44f082911e7201440e684c303de06942234f5584f21f5458887550fa63d4e70f8b0e9e8332245694f2189ee2d6e2ef855e84f30d6c1f98c3916b62c3c5468a5d0786093c7a08b11046a3c8413c8b0d1ea31bac3fd427986b60fcc61c83c3046a2d6c5878a8d14ba093c7a08b111e42227c4cd89e313c209e43fd4f4f889e202213cc3f306b60f0c13c84cd1e9b113c7a5c73510113c864208f21161a27cc3aa89d3133a1b7a7a4c78f1ca339444cc4f4784f2134a7a0c83d1e813d1637787fe9e87161427a4f41906620d42ed81db01293cf678f8afc96b72d6c58883f306b60f0c12782351872040c3ed89cf13aa27344f189bd13de27844cf896b1e7a074c0ed8c87106a113c41f88091e7f1cd45864f3d94ba2a3404a8f3d109620e279ec6af1e77191c79bc60916112d6e1f9835b078608d43ed89d5137a267c5ad8c8f15f92d6e5128a8d14ba0d6c1f98c390786093c1268e1f0e9e1d54586875f16160ce479b8ad30fb2040c3768b5b155a19641ef89d7131622844e689ef12d627444e98985139e278c4f0864b0a3a3ce40f0813d0d8a011c2ef85649e732a3451284cb089e1194231880900ee1c8c2fa87b696b71bb41ad83f318720f0c127824d06723cdc08b805116b60a4c79582b104613cde2308b410996111406281d3034a0ac45ad80951e6e01dc3a187189e6f15ec2c28077004211940bd84469e6b1e44799c8091e6330744db4f2f846a040c1e04f2d951a2894265844f08ca01dc3a1880b0e321a242c08b089e57113422281a916d13ca61e683d315a6354623084ca8e931f8c4ea89bd133e35423a3c74700ea1d22712c0cd1c493c9e1e9848715c53c9639a878f0f221b4c2f182cf0646020477888e89e47395c36f4f21908220f45868c4516210f261a3847708510f061e487c707813c7e2938f199e321f6a78ec875136222d443789db10f627cc40c8815060a261423f808118d617140f383d9021a3c6e3ef8f199baa192a78bc9e5130a1a7475f880a9e2b11fc40c4bb5976a26725cbc49b172d3c4e36285bd0c893c4625e84af07853c3e2f587510e4e1e3a5edc7dd17b61b8a786c399072a06cc07e4f0b892204641e24f098b5e17da783c6eb1b813c16282860319f93c0e4e087c09e0314dc35f4eff8a0a2bfa5c3c23f170d31de0218c769dfb1ddc24f88329df71ddc24a88329df300bc019863c9def180c6e84ef5843e141476f4ef386820cfc56f4beb843e2fac7114def94da02526b2cd651bde36da608c3410a4e1f0460886dc9de3276c43d4beb97d60df2777c4e70b193bb658b864d15fd3bae36e8c370da13ba63e08def0c893b9e01780330c7d3b962468838998b33144e64ee38102044c44089b111293b861a0837c9dbf189c725cbf90da9391624e83ca9bff08443694b338e721b4a4f6c1271b7d250e4f2880e80bf250c54c8dff101a1a144f6864d15122ccc3fb87f100be32f47258aa096672ccc55088411c892cce05380a510762e543de8723166626746da49ed92862a646ff880d0d0a27b276dc7d110761fe24f6cedd1512149c4f68edb0db93b763748ea09db7266c4ce89e313a627844f9881515422e543b78ed99a322a52769c723100d27b605380a50e9e2e5455088410f76392c37483f715122a0429389ec928720344a187551b763b4a6c5c2350dc5250e34289430e6a362c6f484f71a0d362e39a86851b161b726f4c0a7014214746f449439bfe203434286510c9a29d454485eb0a4e250c7698ecb8dba266c4f189e11acd250e05280a10fea1fc46b389e513a6250c4ce85430dc6012411a8eca9daf) (ReplayFast.packedGroup 6 0x2bf27c7c99d0db9394e39a85eb1ca53e364dd89bd130d3e2e4cc89c1081a1f443fd4f6183a2134a4ccc40d13821e3457e86eb161a149c6ad8b111926266c4cc89e313de27844da8f609ab7149c39a87d110661d3c6ad49c18f1a2bf441e884116222c342f589c1102a27d44de89bb1f131cd43c74f5b867e04341e883af1212192a799cf330f1d3d4e34d8806938320f44208b1111431d54586478d84f22b8c12c85350f1a0f34206840b07fe2c3c5568ad311422c443f089c11d3d24ee26c893a9383096413c8ae30a6a1e341e6840d161e102c55683ff15a63d4c4508b11067e1d3c29a8a8b14461d5458683390dda1ed439187db139e278c4c789e113823d6c3e048a1867e10545458a2314b6204c7ba810d0fc227544e689d7137a27bc4c5899f120222841d783ad060237e436e852b0a523e240e08cac9f1304f409c804f01a621ac424c849001924ee3c8878f0646165c477850912fe24ea7bac10d0fc227344f7890112d63dd41d74f838d1239f27a9c78d079a1034587827915c60ffc56987dd139a27bc4b5890113aa26f44dd89cf13c6278419f840b155a096408683af075a0c047b58f831ea62c427c1ca8b144620fc58687350f221e3c40485e908ba116c7bdc32316c7018c5b188ea9ed704347ba4ca7994e11127adc809100e1b4422e845b0d3613747acc0630a1221cc49cc9cb12713c9617c82f707551e363c68f2504f22b8c7ac8aad021a3d6c58783d90fc2273c4f188f7139a27bc48089d7131622847b58339161a1cd4196831d12d627544de89bb082a1e443eb8f891eef1efc6db493793ba24da7b5c27915c61334269844f08c207845698f6b067e0df47c183ae9eb73d6479287c70f1a09e452e8a8d144a1f443778b111eb60c7419c8b0d0e6a1d547bd4f5b899a134c230846508c63cf40f7844d011e3e047ad828a9eb33c943e387c30f1a09e40288f87161e3ddc19c832d161a1cd47c58a5d151a28943ed8f59139e1d3c3a889e31616263c79586d30572084412b828e9f171e347928f871eee0ce45868735065a0c74587827915c6105414087d719122b4c19f83d30fc227544e689bd13de26ec480896b0f223e264098a5d1516296c546874f106e2db458486090c8e191408886db1ece0eaa7bbc78d1f0e2c3c028827915c610545458a5b099a113c2308ad3067e3dda7c3c6ef1edb194c4014f258f1a3c9418e8339065a2c347c382791eda2b8a7c3c78d1efd3e16304896f93a625bc3234f2584f22b8c7928aad021a1e3426684d3089e11840f08ad3067e0f447bf8b0f0fc2273c4e689d713c627bc4c588f7120222841be83af1ed63e0e1088f569eff1bbc3fd4f258f1a09e45718f25063a0ce41968b0d10023db658787db139a27bc4b589d5137a267c4dd8f6d14ba2a2c5118a5b151a20cc41a874f16da1e5436f86dd1612178c29486091712191a400c6ef0ca62002792c0510f1a09e457184151516296c266844f08c22b4c19f8f25161e3dde1e987db139e27544e689e3137a27bc47b899f12020df4108829305121bb411a8b0d1ec70ebc44f83ab02223d9c36f4f258dde3dc2661c0bf034e03fa3c6c78d0f8e330c2608339161a132418e827915c63ddc5878f250fb627344f7896b120227544de89bb1ec60e5c569833f07a63df4556810d1efe0eba7c0c20104613dfe39a8f750f213df6028815a9ec71e343e38cc30982111c19c8b0d1eee2c3c3ed89cf13c6263c51280bf034e03fc6448f4d84222492661c2791eee1e343eb8cc31eee2c3c3ed89cf13c627843c687c7151a20fc5868f4d1ec5330e13c8f77161e1f6c3c680510fae273c4f1898f0f8e1f0c13c8a5d151a289441f881f161a1cd43698f5904221d441448b0b1e560ae46614f778f1a09e4571853504b21f447bb4f758db6192a7aac207040a11123c6c27915c61e347aa8339161a0cb418e8b0f1eea1f6a7aac339161a14d412c883d1eaa2c427bdcc3510293de6028865302c53dd67b689d5137a26ec4e789e313c2297454687350f221d3c41c8b6d16123d763448806920b1a14360478d84f22b8c7ba878d089e11842618ad3067e24145878f290fb6273c4e689e313de23dc480837d1eba084411a8293075e01445a2c10d1559241613c8ae3067e21047b88b0d155a1cd408683d1101227944e988f9120a0df4442c3af042208d4145478d9eea09e457185351516296c26581e11ef22c3c3ed89d113ae274c4c5898513e622847b582910f1a2c447bd881518d63c5440c83050d8a1b04040869b110a2d142f64f7b846a1f6c4ea89bd133e227a3c6c83f0f1a2c327bcc27915c614d412c883d1eef21045888f5516193dd637786ed161e2c343ed89cf13c627847a6827915c61bbc58787db13ae262c45086ed161a14d426581e11ed63db43c6c4cb03c21e327b5c04700a22ab408683d902791e364e789e3131e1cd436982110da227444e9898513aa26f44cf89bb14ba2a2c5118a8d05123d6411a874f0f1a1b8c41c87970a5217a436085090d3a1a2449c8b0913962db4439830f00c61114110835515a53ce665f88089e4b09e452e8f3909823a9409181d31e4a1f1c2234f259e72130452e82791d4a047c0288339161a3c947b88f6b1edb3da45884f399eda3ce45884f7393c627844044f718ca61ffa7b7c2df08893db6792810304f22b8c41e883f161e)) (q (ReplayFast.packedGroup 6 0x18a439c87300c5216643a8062801b2164006485590aa0032428c85100192136426800c9ecf1d547b34d998e6a36625c4c03917112ce601d8b389c4b032c7124e7b8c3639ea678c04519e13b763268edc87770d741dd4ced814a33b279ec75119553ca62088f86900310444004b97808a2e5a785c4111ef13c261fa8f0a9abb0f346ae4325813a0c920f3c09b03cd039601380e481cf009c0734323813a0c8a111c0290445044e01c8112849300ec124450980561422026c0250099012e012804a8bdb027c2f6404f804a013a071c02701c53c0e16f8f809ddf100c6444cef814e3c22289c0330a252e8e0198cee8bf7029c2fd4533808a14ca297c0450a5d14c602285308a2f00cc28b4057807e015a2fec0a70bf917de05385f68bf3029c2fc40fb805e03ea07ec02f01f903fe01780fe8677029419d4053807e014a02ac03f00a90b1e1638ba283df028c0f7411d80820472090c0410241047e020811e84ab010c12a41238082048a080c02f020108ce018823284af010c12b42538086094a28cc0330a31145601985148a3700cc28d4231806208c2116c031045908be018822e99f3028c79e4cc3805e330a5f3c5a51ddd27860198cf893a3089c11582bc93770d2411186d2927701440b1413382661234588893b13a2322a4cec5870cf126462c3871e92772f9c3e28133091a2c4452e8a8d0912122c04a847112760ce442086eb19d23ae43918f27103227c44f189e1100e1a143448f2892772c34099848715c6123458884710eaa206c4fa89bd137627c44f189e113e6274c4ce899104b22a2c511893a9de3278c7814be797ce10347784f418b0e1c625f3cbe71de127464f989d313a23d027bac1ed09a93d063ed8b0e9de32c3c7ba813297cf2f9c7788f509e4f176c2e687ba9d731ed42e787bc97cf2c347bf8b0f0266123458884711d720f345f34eb9961a3dfc5878133091a2c443aa84710e6a3ae44e9899113a21b4c3ee82111e4e3d027bfcef1081a3e7c7bf8afc9f3f1cd4099848d16221d54238881713e627d44e989bd132226744dd86d1192614dc3c74f9b9b6e2ab2778c1331de22c3c7bac48d16223dce238841a9e5b27cc40c4f1d8b0e1772778c133090e2b8c2468b1108e209645458a2310822c343aa881713e627c44fa89d313c626f44c8899d13c226ec49d4db587a22dd249dc755113e1cd43698c93048e1e3c368880905aa17ac49d49ab937a26aa4d3c9450fbd267e028816493331c3c34048f993a623e24c7c9e3134d25ae0d284ce90fb1f4441948719f3a1d94040887d13ba21c47cd87330e62018a4a2cf73139d24060eb844691ef1d0c3a2807690df0ac4222478d8342202a13ccef1010104ce4cc8b0f0f1a2bf4099840b155a0ffc569827915c634844ea89bd133e0f3419f8f75195504ce4cc8b0f04f22b8c4378ad307a61f744e889d3130a27544de899f02661e3457e88f70e462404586833909a607846da8fa10f71240639a88f78f1a2bf44cc8b0f04f22b8c4378ad307a61f744e889d3130a27544de89bb139e278c4f0813311ee2c3419c8f4f099923de2f58d73063a3cb4269486f93322c3c099878d15fa118426684cf0672078458685eb0fb627444e989850d8904ce13c8ae313322c3c3c68afd12d62c3441f8b11131e0f3420583ff155a2b4c43787db13a2274c4f98815067e1f6c4e889d313e63c544e689ef120226144ea89bd128a273c4f188f713c23e8c78e85bf0b8a1afc2a1880502660dfa78ec33f1ed23e745458a2314b6020443e8e6d93ba21c47cf487b8bbe1afa437c7db13a2274c4f9881514462a2c3ed89cf13c627847cd886f13b621ec19f89d113a627cc78a89cd13de240452d8f690ed202024c7c27915c62664587896b161a1f6c4e889d313e6273c4f188f713c220fc58883391516288c52d88151e2e3c744c78ad3067e0f4c7d18f9b03c23e94736498f92d62c3441f8b1104f22b8c4cc8b0f0f1a2bf43ed89d113a62a2c52d8f171e3a26144e789e313c2263c5118461178a07843628f9f0bca20240318fa985aa1b4a7d3c1e10d8d3e9634d880500c60b5c1be4fa38fb6273c4f189e11f3a27344f78901067e0f4c7b489d113a627cc78a89851516288c52d8c6b010221f44ee88711f3e3e6a7d0c5df0d893e7e39f874100c53e7634e845d10153e6e404880708ba116c34d80629ed30c1418183aa92d726647b4896a995b036c22e837e96db11f4461496b93322c3c3c68afd16da102c556827915c60ffc5698d21139a27bc4b5890113a2274c4c2833f079a10545458a5b0bd604341d683af06021b1432581e30a4632b25b6c99916da1e1c4214f9583420dfa794c67916112db67948999161e09e43c68afd14ba2a3451285eb0fb627544de89bb128a267c6da8b6d0f861f1c2938f0f0a862c2c0238f2b056e0ae412b8291063a1cd46b9487780c625fc43b4f918c121912627c9d307a6313a794c9990f0e1e343784b6d84f22b8c4cc8b0f0f1a2bf43ed89d113a626144e789e313c217ac52e8a8d10722e04362868903c22c245b6832d09963ca4227874906360adc5858f8b8e4e20224e0c689161126663c68a8d144a10344e089991f162c447c88b0d06721334232846300ee0ce47c9874f15fa3e547ccc9f31f2f149c7c7c9d31f1d3e5670e8f938f6a16bc3dd4f919f162c443aa878d1ca6) (q (ReplayFast.packedGroup 6 0x367a84bd09711e9428617d830304cd427e3ef89cf17de3444316906d0a0e34f284ec60701b2344227dc60509f6189a84dc75f0545426663486bea12f18045e350958a6e1b12849c1032115424620783f7154d423e80f86c0863f1e443c7831f1fe5423636582af0e35422e3008646a113180445e50878682114c070837ea10b0744268508380320054021508186fe064c214507f993a2cd283ec0ad02e941ee39b85e90f1d419610f8e230ed6419283cc21f17163b8283bc21f0db141d62e98be6a0e72064214891b13f11a5634c869516c9415e1a09056a0e3189436a506f92c6189a5fbc0df17ee34a2836c6050c0e2d7a835c75f102d41a6308884ca0cf11dc6c450658daa2cd42cf8b6497c71f745f18cb2a0c7087c713cc6118ca1b547138380a0c3183c778505f83ce1b1a82ec23d04722cda82dc5e50d7d41660f084d0a0af114410d837ca0ab2c6c2f58b00a0a7252c69e5051923225ec14c8426a09f32cc1bd8acca09b38dc6e5504b97922052824c0df208f1a1c3145045881e200a1bdc7d306f5410e23b83aca08336dc574503f88f611e4461503d824e1b0281dc0e510a222325b1cb63064940e63e9865107fa1ff281bc17116ad40d68078818a05b19448165033911621ca818c09f01361b12548ca910032005400b8972a05f242c1d5502d881e1ff2815c7d1106940a649689a505321c0a002c00502e5409e3aa85eca04b0d741295023a01e32ca810c663117a25ea64ac1bf02da05c40f38c950225407e0f3901d90b222d280dc3411de1406634a85070c4d405e1a38a50a02b21344a75013a022334a617c9d5047e30ba808c6011de1403e45e89f2a01b22c40f3500b8cc618a44b1897a800b001459a50098fb6401e77889cea00b182477850038c12191a800c7dd1fff3ffc1eb83dd15993ffe55c83d315753ff61a383aa9ff70aac38e4ff98d122c5a7fbc5cd0bae15927fac2b91e553fce2f485e311853fc660f8d689fdf03e423683969fdb04343254feb9fd62aec1f08aa69fd70f641eb8aa29fd31f1431b84e70d013f9e3958ae69fcb075c0c54fe387c201241374fe18d122c627efc1d103dd3f761898317041d3f6e15c88f70e353f6647b87189faf024c2e98fd58e42276c15d4fd38bae174c27a4fd183b604827e7caa919662a9a7e6c5cd0bf53f2e2eb85329f931a245894fc78da23f163958b1e9f8732cc5748d9115cd3f0658f8b231f7f1d443804fbd83ae06227ddc7350e562c6a7dccacb1aea2bb235cc5db0d723ede04787829f6b176c3c18fb3811e1aea7d8c031005e0e6235bc6cb06ae1f3a359c6b701221aca7d7c08d01121aea7d6c79f0f4a1c627d5c6150d921f3a7d2c1db0239242648483ae9f47076c0914fa186ae1f3c10183949f3f0e5c1ce83570459015605080549f1b003c00883649e071cd47814f87948a2b327c0caaf021a2b92538c6c90d9600824e9c9d314e2201a7bfcf790d5618e27bcc63d036a18e2520c3590c2e1f3a406c80d0d462902781cd6714e3202422a868915a929b607b815e94d31a244b94a6589ce143c5244a2980360d645144a6188aa1cd45228a5d992e202252cc07303112956018802f0739294611f8ef10dc6293632183ae94931c644ed874c948b087c5d94a418cda1a944ed8076947f380c44d85270c96040c3718235047e0f045744a2981e228061cc839705d608b24fec1bf04f127be30985890b0219b44f1c5150c71274e4e9880693bb162427a49db8e320b8c39049d38d122bca4e5c21d0da527263618f8d0f2d26ee19f89ba804328c401049c7944a271a4e2ca191389270e51a89c2937b28e44de49b1945a26c24c5ca21131525fe50a897e92fb28344be4979942225e24bbca1d12ed25ce5148972812b282404a49539412254a4a6ca07129900fe016803e806b27fc01a492b804624aa02bc0311e050156016805680a700b4029404f805a015201bc099006d012e04c804a809b02640274037806e0132025c0370095013e01b804e812b280404a40198032025200bc0170129005600a8094804329a401049c794ba00824e2ca510041270e5368020937b29c401049b194ca00824c5ca59004125fe526802092fb29140104979949200824bbca55004125ce530802092a72904010494d947e0082045c08b004102260448020808b011401040438086008201fc03f004100d601a8020925727f4010408d811a0082020c0410041018e4958062801b24ac00648f1925623c2040c97f010121564bf8854926725fc4a948b792fe22da44bc97f112d21d64d8887490b326c442c485193622142426c9cb109923164e588c49127272c449488b9396222a436c9cb10d924c64ee894c91bf277446f488993ba2222491c9db124523764ed88dc9193276c464488f93b6223a45ec9d3117922b64e988ac9173278c45c41fd93c607f2497c9e312f1245e4f18916910327bc440487993de21e2496c9ef12ed220e4968882839324b40e4491b925a246a451c92d114522be4c588ae91e7262c4be48e7931625ca271c9bd09c50b6e4de82da8f8327243e048bf938e1f0245ec9c30f8122ee4e287c089c724c427148b9925e138a457c93309c50d46479835085b7239c16d41fd917607f2456c8bd03f9220e45f81fc910322e40fe41c9915e072243cc8ad03910206441808090eb2204040406390f2) (ReplayFast.packedGroup 6 0x223486b80e502ea0e0c0e182130c96191c270884ca1033e744f289df11f225448405033903243144f949578682255a095d03301c902ae867865d08f611dc23c80ab15822aec8688ac90fa60fdc3fe902d0c9a2a8c55f90e302561a747ce81e5026327a44c486c08257291c53b8131166a283c1a0845521d227944f488f91136262482d8b65025608841c1412b825643be293864aa0b71a6c82d41318a4617843b4881513e63b0444d85430262192a871ca4714ee0d0422a90e310ea020459a88ab11ca43bc881ccad11f23c5a877ca0f14ee0d0422a90e913ca277c76488f912a23b841bf80d302ea10ac0fa82c905462d942818d6aa1d3283c53b845521d1438e29185e10ed220544f988f91d82226c1bf85430252192a868c65d0dca0f7c23b847908f63c4e6808a47141e29dc1a084551ce23e74404869b21a220544f989f711f2226c4c48f1311122d9416b90e29e2722444598b3503ce3c4a868cf9d148e283c53b90d31e5f22448688b3511361714447c64b0c8a02dc08946e5948e283c53b847908f60d0422a86e50fbe273c4e68c1d18ca245c5f08e711f3a2024770837f0d360b5c06988591a7a205445588dd10e205d4215821905451b965238a0f14ee11543ef89cf139a275c60e8c6517c226247388f9d10123b8434d82d721f902ae8678f2f21de223c309847707b6436c1e6847908f611c41a08455082a02ac50b8a7f154e194481688030f861b944f289df13d223e45f08989193a42cc59a86850d361a745b2863b043603441c146e588ee0f6c553865114fe285c309847908f60d0422a8e711f3a2024342869b0e4618e431d80d1220620544f988f91c060e0c10d825d16ca1b942958b34a20729fc50b874f10e21d545738ae90e322cb437485810a2902ae23b90db08f211ec238834108aa10545ea86510c9a29cc5058aab015627944ef89e911f2226c5f0898921661a6c34e90fd21e6086c44490e3a1c60e0a055ca0b14e611e423d834108aa39c47ce88090d361d045b290d111f2226c0558c7d21e5223e79783db079a223a880c73521ff1b4c87dcb311011223e5458a2308ee436c23c847b08e20d0422a841521f627944ef89e911f2226c5f08989102a42cc34d869d21fa086c1c190e101ca221c44782790226171432550fd96ca439c59a50fb88ee2a2c51190db08f211ec22a8e711f3a202434d874116ca224445990d1166a079c44d8c9d13ee2624789c6c51e2616f430681130c9543e63af8b1ca1df10548678f2f07ba0f6c54d8a6b079a11e423d8471068211548758ec911f2226c87689df13d22f844c490b30d361a748778e22a1db0f741ed90eb113623e423c847b068211547388f9d10121a6c877898117c243b440a50f791122d9487190f584360e0a879c8b3166a079c878c5e10d8943be1ee83db153629ac519821f0e820e0c5b2885911662cd444681e701ca183478950ed88aa2024738869b1f3a43ac44d88f9153629ac519847908f60d04055c21f0e820e0c5b28859166a22342e280e50156192a875ca9b14d628cc23c847b08aa279478b90d121d339c4404869b21a71d045b24f2f800e11dc23890d30136026404e8a8b14fe0fdc3e9902d14e640c44c2889d11aa04f4797826ca1a7431486950e7a13231a486cc69b203e1b12869c65d123227944f986fd11ea23f446b8c5d21a6436401e80390c95436686c8001804e0094000813aa1b3197464e90d8a1cb16042fb50d988f211ec43a8b3511564362869c47721a6436e52d8a4f2072290a869c65d0dfa23d44f28e710d3611544048f9d123211e423b847b21a6434486d90d9141640e450b50d99ce21a6c22a88091f3a11ec1a08b65059a436286dc65d1446436a37ec9e51ce21a6c22a88091f3a27cc48c847908f60d045eb8ee120ae435410986fc800f431c60190c5000d438e07290e1816202ac3234c0388aa41e454d45458a8a2a1a003c3411806001c013802500022f5c86fc8fd18ba04ea003c9f3123239c434d845510123e7423c847b0cba0d0486f800714d61f7c4e78c6520ae435437ec8770856239440a86fd0545437e22a88091ce21a6c7ce874113e611e423d907f96ca41fa78dc9f3123239c434d8f9d08f211ec1a084551dc2415c86a821310ee10ac47282a310e22052601c3411e36437c6018a329e3700f401c8f1b14d5437e738869b08aa20247ce865d21b54376770905704262d5a86dc91908f211ec1a090d321a22d9482b82cd11ea436621588d702ea435e30680b30c8d43561a0905706fe216405688ab02e943464f989851166434459a50d393e6261445588a510ea22c4868cc6903ce1b12867c3410d2e39c4866d08913c9432e0e086c0a19339c4863c9e5218b23e45224957a0ae0b344ab88f4a1871a5c860ce71217f30f44ef50bd842642a285dc60701b218a285ccb83117532d665a8c9ca16f1cfc5ab50b58d2e340473850b38d82205435f81e10b7e133c269827905ce22c4237818f03cd42c634b8e7113d226244ef8be113ca315c47c896308f211ec1a084551dc2421c82b8bd706fe084c06c87df14d62a6c857d09909f709e427d8b34a15b3fcc35f469584f22cd434a90ad21523442856c0dd01aa13ee69e84fb109142ae34a8d29215318143038848a14f081415d50a581c2036469e887316be21b411c803704d5428e10f8d9f978e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b341a383ad1ffa049c11b906d0c51297e5098a7b0d2e1afc2cd8b6512b61b040f08a4b07ee133c2478491218a16e46b38a5f0bd9431653e80150032005c4bf50278d2e202c22c8457100e018453d8a130c0220644f989f712c6226c4c48dcf0c8e1b042cf8859116a06fc0f340618d2e29ec5258ab9082a11c423d847708f22b3478d89e513be27a47648be11312417c84c827912b2205435f904f00c208745d49026a09f1a5c36081e50d7e292c53d9099166a284c7f98b6515b2416c56886e9209d42ce10e87410da5417e1fb8a7b149642ca78dc477159a0fdc23c847b08e21a5c53d8a4b1426202c403844f08ae116426781e10e7e2d9459a86c113022f8464e49198d2e1f7c4e789cd13ae30745f089891016201c84c845708b2246440c4cb9a13209e487e88b10b36417a52fcba90a0a1cfc10a8d710c4d246634b8a7b1496284c23d8479166a2d942cd86be815702ac52f8acb19722c4448c8acb1fc2432265ccfe11ce2279465c8b1894bf02ac20a86fd14be29dc5238ac30d1242bc738847108f611dc23c89e513be27a455d896311362f844c48f1b15824314564903915461b040979002a18b291c53b83cd07be42ca78dc3cd0c0634a48594a5f8dfa02ac1e783dd07b6297c78d5087983a39c278dd0af162e421c8854a5f8dfa0f6c1e783cd0156297c30f8f1b21b6421c3448e7113d226244ef8be108f211ec2388415206242ca843cae520722aba78dc6fd079a0f741ed80ab08f211ec23884151ff229ac54d8e7113be27a45f089892165297e23c847b08e210544e08e7113ca277c4f48be11312297c65c8a8b14b642ca65cc3412211297e52f8a8f2165270634b89c08dfb02ac1a084550dfa2b0c34490af1ce211dc4f289e9157623e444d8c5713120dfc3ef8ac922122b0481c8aa30d82049c80146fd81561bf484390bf215e187c4ab46fda10e105423d847708f23c6c3ec86fd11f623fc66789eb13a639c47ce85a10d12289c52f8a8f15ca1f4c81c83f7155e1ff4776804919722d9488346fda10e3c6c23c847708f60d0422a8bd71dc2415c1bf82130dfa1a2473889e513be27a444d892d17c22624862910301a640c4360910d024e00f432550c59ce227a44c489df17c2187c86d900da062426436082790332403237eca8f218a1bf278dc47908ee11ec238834108aa10545c586891ce227944ef89e911f2315c4968be113122f5c770905706fe084c3ee8a6b15363c6c887d10301a6443684c86bf166a2d9442485910c1e198278dcaeb153629ac55a8c5187ea42ca5c5cb171a6a2a3c52f8a271716314478d5087a10e442e85790c3161142be34490c0a10f421c58486892191421e1a084550d2e39c44f288f917ae3b84843905706fe084c85791098c0622f2858c5910d7d42be06c86971ce227a44c489df17c227944b1847908f6297c54790aea0fb42c45848b0f0dff1a2486340aba19e02ac5658b110dfe24661e783dd07b62bb45929039156d1bfe86780ab1622184c5658a9f146e19741a084550dfe42048198b25148a23ec47a88fd11fe2ddc5a7895118ba27ac21484271ce22024166869b10b222ac05983ad15da40e455b89190c9a2c1c024813d0276078c83e40b3838602cc0ba50c79a6a39c237fd0cf01562b2c86386fe9bc3149c2a146ff96222b2c3099033164a197422a8e711f3a202434d86ff11f623f45bb8c2b199e31743a0868516222a7c5378a3716ca378455b89190c9a2c1c0249079220e0c0417c826ca20f2cd4868c5e10a46150a83cc1c7038204f229fc5e10a4614fa48cc6851231378632889199bc218e237fc685153e29bc51b83411dc2415c1bf821310ee0344472863b0c7e194432684f7156e2c1c06990dd0c16147c37f88af0856246444d8644915f071486a46ff85fe0a8c37f88af117d40ce22a90789973086c82b82d3197209ba7f4cb8b06fd02ae867865d068211540559033158229dc50790d1079a20644f989f111f2226c62b8c1d122e39c47ce88090852109c342869b02ce0a54166885911561f6c5648fe915460f4455d87d30ffa193455f90d702ea070c8774fe98c2619443fe863b0c721f0c3e387d31fd203440758cf70d0225e48838382a1c7005c4bc50d1941e29dc1a08455210220644f989f111f2307448b8ee106fe39c42148427059207d4056869b10ee216447288ab02ea35a403d82a2a0670d0422a903321c60f341e783dd07b620644f989f113ee23e444d8917131210a42138c1d052a059c309865d068211547388f9d10121a1434d82cd220a436c86887fd17aa18ec31c87c30f8e3fa455380d101d633dc3408383138a441e2e982110d76083c0478254a1a319448188a0b21a1441632e8a3314d62a6c86850e9802e270a871c65d217e255e840834108aa39c4404869b12ae20644f989f113ee227447c891713122f5c770837f0852109c10980ad20622d94439887721c542061a084552101438e86a895b111623948714c019802285a601d0bf0cba0d0422a8e7110121a6c4ab8c03103227cc4f889f7113a23e448b898917ae3b841bf8429084e2d9469e8859042602b486a895b11ba2234871c07b00fa070c0de80e505461c9c362813d009217b2819c65d068211545118a8b14b640cc1ed881913e627c447c889b183a245c7388f9d101210a434d874121a334f442c8873114a) (ReplayFast.packedGroup 6 0x1c9c533860b21b939b600380611082205440c834107b6440c3aa8a6708aa0d045178a97193a2fac73691109e270d048084c058c021912601c0490bd637825c5c60911791bfe0f188c28dcb3ef434044518682114487a421b9f2a19e2003c6e51592001c1ed821b161e1a5c73889e91312277c5f089e511f2258c22a8819153629ac519834108f611e48069099070618a485e911084371b94564800707b6115437f8ff91ce227944ef89e911f225445f0821a8dff1b94564800707b6187c22a83410dfe27cc4f888f91136307448b8e711f3a1a6c5c582cd220a10a25c5c6e51592001c37f89f1183a187c87646ff8dca2b2400383db08aa1bfc73889e513be27a447c89510437262440c847908f6205454d8a6b0682403484c86c10706444413c82130436237c45881e70322426c21546ff8dca2b2400383cf07b61a7434d881908f211ec40a861f153629ac5198455068243ac79788f9113643da003cac90dfe001c8618b0e8dff2a6c5358a33159211541a08c03162e3fe48578e7108f611e44f289df13d223e44968be113122ecc1bf90570426443c80646e58dca0f7437f90b515811bfe3728c7f07ba0f7c1e9881908f211ec30f8f128dcb30145c586e50dfe2b0a372c65d0dca206283ec697218d001e003907c9807001c840861f000e300a5c5c819000e1bfc5c551178d3203846df51158c360d7c3e7507f8d1641fa80ec6c10d7e06fc0f385e92039444e2f58dcb033a1b12885c35d22131b2c3e7507f82da198a82fc0490a813e560eb86809a9f01248844c5184a20f0a52fc1a7017e03ea4fcc1a70c7d09b611f826c88a70d0422949d3988a2c3248ccc45158d114e2298f948adb079c7f986c4885b1d5453342978fba27340e4cb4f1b1102ae109838080ff0d042298d4e80c302ac56e8ab900c22b4c03f8ad50d12072414b89f313e227dc7038e031312442a14bcad50d12105440c847b08f2182414b89d310161cfc22c907e83932ae456d8c7f15b62b54344841519662064566847b08f207244f289e918ae26246eb881908e229ec5258c511549072656a881908f211ec56d868914f6292c509841513a6202c16c845903920f843ee8c73209d072656d8a7b1496284c48c407f81562b740308ad314f6292c5098ab90cba297c82f89f313e227d44fb89f9113a381c760889b1c06307448b898f1d2e2624885869b0d3a0724566834708ee0b345b28d3d114a237403f83d5075a3ff40848105016608dc11d8429085a2d7c59a880505461d942b6870080ff0d1c23b807f059b115c40482cd084d01fe23b8347047e0ecc088869b142629ec34e8d3d11ba22945b2895b116611dc1a38a4b047e0ecc43180b303ce10a421686c5100a445c03f9115222617b288bcb3505461da46fc41c995a629ec5258a130fa640e455283f70ffa1934568804921a232e45b288731116444488a8b350216078c0e4813721ae039a88ac5270ed61b72889c75d063d444623d84791669442e60e8a7b1426202c403844f08ae116488586c10d7e07840f1859b16ca44448898acd068e0f545ba511394f6292c3e983f70ffa193456885e1166a149c11e86e2a22311c423b84cf07ee2b32885ca7b14262a9481c8acd068e11dc11f83b30222441e36086bf03ce166c80e505f81562b740308ad314be29ec5258a131572417c342869b0d3a32cc40c8815159a11c423d84790fa640e455283f70ffa19345688049220e41fc40489e51d923b048848b3513962d92884cc690b8a150a83fca7b1496284c3a0907ea20f113c22b84cf16ca33e459a8cf70b72074435d505f80c22b4c53d8a4b14262ae482f8aa5220e27944f48ec9131232cc40c8acd08f611e43e983f70ffa193484c86c10d7e2b4459a81e50bca42cc5b25043868e410a883ca7b1496284c405880708ae116440c847b08f21cfc83f505f80c22b4c81c905e94bf02ac52f90db93e6315c78dc7db15b5297e0558adb15ba29ec5258a131572297c1f087df139e275c62b8c1d1312206478b847b08f2413c34d90db1e362cd286dcc9d15b9413e40c847908f6202c40386bf2132115c2cd88c294bf2b6c6808a7b1496284c52f869b0d3a32cc40c881508f611e47978f1b96ca32e622b8b538e82202252fcadb14f6292c509880b100e115c22c881908f611e448cce1519710f9623b82db847e2d4a14bc9e513be24b433184231179018634b8ab900c2246456d83e507aa2b3414b89f313e227dc7648963183a26244058807089e115c22c8a5e852f246456d8ab900c20f9478d89e513ce27a44c488190d2e42644b183cd14f6292c509847108f611e459a904f0d82115c0f08135043a1d042698629063a42a414b82da9e37246456d8f1b10310f9648c80610d2e29ec50983e5159a436c4f989f113ee258c44d8c1d1312202c403845708b218046e786470d82167c088901ea1b7018448c83e520bf32cc56643e595b61a5c53d8a13073e417c40c89f1183a202c403845708b20f9439f8b65121d417e34b841508e211ec23c8f1b13be27a45f0898920bd24660308ab907c2246420d50278b4617da48ccd0108f211ec34b8a7b1496284c405880708ae1164668898513e632e2030c91915b6018485f8ab912322b6c030869714f6292c509880b100e113c22b8459204e20644f989f71d92258c70389890d821afc2cd8d3d14be)) (q (ReplayFast.packedGroup 6 0xbc0168023081e1ff40ad865303c228843608985130626044b1889b183a2f8431386451016201c7ce88191e2a140429182d916d9462e0f086c0a313174c3405187861a134a8c2c2210da5460e204918181ee0e5a8bfc07300e21d2a8bec64922f73a8c3714915922a150a8bcc5290a562cda8bbc99b0dc545d632491739de225b2824c603209145ae0bf8680a2c7458c27b87d3079a10348b5517189ca14ca8b7c9e522db3b24368516b95da0cfc54f8a6f159608fc10f86d5131a265c5d68b4f10ca3ee436f83af04d6149c2958f690222043488c5163881e458a8b4c10d156d459e4cd86dea2c71f143f78ab722c61f4c576810d067e0f348b388f5169e0ebc11f840d1595459e3e98aed067e0f341c0840d043e2b2a8b2c44705c211328b1c0d101be18f45884f63867e388c11f898d175a2d3c7b151618f1e2edc3ee515f85fa07e4150515d8f924504368515b98c226da8acc5930a11448e89186d0a2af0d0c45e4b5584322d525a9c45b16a545561a18ef0a2a70fc41e14d878eaa20543aa873513e627c44fa8ec91c06307474b86d30da215dc44f8d87100e20244ab879105aa167417b81a31ef545464758322a29f39443c84bf588aa1a341bf8bf50c5145362008c88a2970eb418083ae8a3f182c28f8648a293034c1a2837e974b3fbc5d24fd58f963f528a3c017003201028a2c6091a35450e01780330c81450627b86388a8b027c04c8544a27f0cdc268513d8c06198a89dc74f18c544e60688fe8a26f0cdc3dc513583ea0b241515121a242279a636c60118d944ce46689dea1bf1a348994025804e00941328bd721be282a899c0b3211544c64ef892d0cc133163008cc4a25f246c4f5512d8c022b02895c54709ca1452894c21f1cf1449e71e8ac6a24b2d9c64f8d90a2472ddc45d51219d2e1e3a88fc21f04d5255e04f8956a23b1d7440b511b807a00e4324511984f221a401b510f84de09ac17b8324a15b018c4ae4f1b889e133a030c0611e362104856510da1da441469e869b0e76201a882c69d220711644054c5186ba314237fc5eb1b96416c362869d0dfd42b67818add157242b456c50f7927221ca87ac9851e2e416c69e50ed88ae43ae39e8808a15b42b440c89f30eaa27d474b8e031d92361a873c6970d8227b644d896313da422a6c3c89f0e6a361c36950ad94f6292c509847b08f21d5440a89f113ea27dc60e8e9713123cbc856869d0e6a0c7a856c80b08b242b286ec9f313ee40f64b1889b131236fc81e908aa1b738cc4034f1b9e062b7478d90db10313c6e55c8f1b139a2f8440a847908f62b6c53d8a4b142643741f087db139e275c62b8c1d13123c5c827869b197243f286ecadb0fba275c4c489cf183a315c53d8a4b14263c5c827869b0ed2434e65c903ea18f38f456c50bd84721b7a84dcc490fbd40ee27390338b4a145279fc67d14be18fa781c061000e2b2c22a8c55164a21045918735101227947648e229d1304c47384c9793121b0a62ac3dd2065311e293853c93a7180468d491986822f1a45ac5e90b3e1e3a457c51f21852286870903a8eb7034431f42138c122f1a003c213000e01843ad88a110822b1a450cc5508aa27c460e8f4a8eb7084c003806110822b1c22a875b188e39c23adcac708f211ec5238a0f14ee1a6c34e891913e227d460e8e9710121cf481f8ff310ee1d6c477842d86461e52109c00700c2084c216884108aa20644f88c1d1ce2202434b8f3e8adb325c738442d908210b2228cc9706fd10b6457856d13be2f8440a842d0ada27a44c489df17c220544f288f908f211ec45a8451201a1a5c45048b58ada27a44c48e8913be2f8440a834108aa279447c8f03116a274c84d80e12179426e1a0845511f23c0c23c847b21ce3a1c36048b58d3a22d2744ca8b0d2e28fa45ac69b0d2e40fc3ad8b0c8adb11e423d84551ce23e74404869b0d2e288c5458a5b161a1cf481f88590eb622d440a89f7131215b2457c45506820f6c45789e513be23e45f0837f102a037c45048af86820f6c881847908aa39c4404869b0d2e1a245118a8b14b62c34393873d207e21dc3ad88e5102a27cc4f888f9122e2ecc457909a8a4b1da42928e891939430e30586449e5f0c8439e87909e07009c014838292af02743ca421392ae084c79789f1183a3c0a797cc45042528fe04f809b0d85084e030800712ae084c4208a6715662c542078689215e39c423889e513be2f847978a3f1605084e420821307b6298282bce711c661afa7cac6891ce1084e1a083db220611545338a2f152e2c5434490af1ce211ec23c89e513be27a447c892d17c226241bf8bb320ae034c109910c92af001c030884108aa184c4ab8f9513e627c447c8c1d1ce22024342873521853fce04f8ff2a1870d0455986510c76034485ec21f07053e564208815085a32cc848881510821d547ca509b8856084c1515081a0623a1c3624f95903211e423d84711e5e2c0c51f8a97145e11544c289e51e2e43cc82d90d310113cbe54b8a2f103211e423d861f068214d464e821f222209e449b8e6d13ca3b2445e8e230daa182c39f85089cdb11547388f9d10121a6c3a08d3c92af197400380611082187c22a834107b6440c73689f313e227dc47c8c1d122e26245d98bd706fe415c73889571012084c069869b08f611e481890d51a7a10ac46e82a31de2) (ReplayFast.packedGroup 6 0x4c008800f00ba46825a8c10f0c8d01760098011001e14044e187db0c4a017451c89cf139a275c62b8c1d17c22624405880705b21cfc5a84f8d96ca3aae59a8cad88fa3da440b4b51a132205440c8a55940e27fc01183051e2e08ee11d86c08dfb0adc38d46258f9a0ed60098011001e1a1434b8ee7138d017641f805d079a004c008800f0a02270c3e3833d0c4a28e41da87770eea025424b88350d6225cc3048b2e876b1f1c0098011001e20cc23883b51f1a28642008b5112f9189602e83cd00260044007850113860cf43e68a0713fe008c37e8ee7144a1f7c4e789cd183a31943128a1107fe102c4bf897d16a6037c656838114aa086434f909e8c4b004c008800f0a02270c1e687df139a0cf45e380130022003c28089c30fbe27345a789cf18ca30745f78c61067a281c4ff8023216e201c40587410e7e3aac3678625070228541aa8353143a286422c8477213e08dc7fe4eab940e27fc011862d0daa067c75550b7940e27fc011869f0d42188436886d50e823aae10a8d7094ab0f3450389ff00260044011800f07fe102c4bf897d16a6037c69e8381043241b45e346fd80ba0f3452a86fd139929560098011001e14043ef89c28dfb2f8434280130022003c28089c300ba0f343ef89cf13ae315c60e8989100e202c16c873f103220545f08685140e27fc01183050d82426478b823b8382230a02ec0130022003c28089c30f9a1f2c5038033005e008c52a897f0dfa271c31f868500ba28e43ed89cf13aa27344eb8c1d18562f844c48807101639c439182d9089e11744bb835b14321cac39f83d313622d9411d847108763aac40b423b8d0a281c4ff80130022003c266831d067225e410f90991e2a099c11d8b3480bb29547c6802f001e004c0088501138629544bf87c7067a00b441988350eee1dd404a81d10d62076c4b9815b0c1225f45e383df00b93e3624684931f191bf68d986fd14720044007801314aa25fc28089c300da01ac85b83dd07a628444e2833906b6124c23784cca16f004c008800f0a02270c19e8a0713fe00b401180310fc2273c4ea8c6118ca2e0c1be837f043e086411080d901c2284419c90df0dda0a2451082350a0a1b8c3688521216d46ce37e8a390022003c0098a5512fe1f1c227845512ee123477e8833106a133c3ba81d101293ab61ee8dae8dfb004c008800f0a02270c52a897f0f9601b401680312366273c4ea8c6117061bf41ee83d31422271419c90df0dda0d6c1448a21046a093c28288630dbe0aec3688ead13611bf6008800f002646cc4ea8b83139e31843e5806d005a00c437e91b506721bb41448a21046a141443186df0da226c43a787230e360c3c15d835b04ad46d6008800f002629544bf91b3139e25e46328c61067a087c8d7c38120e23bc237ec011001e004c52a897f236627345a789d51856273c632833d21be25e410f837d089e46d418e8267002600440078979102625fc37e897706b646ba8dac0130022003c86f8979102629544bf833d099a11c437e897706b62dcc50c50df805a00c486f51b38026004400785010fb6270a6d7c21f1b5d46c60ee81d7089129568d891b314aa28e286fc339052529561aa8a1d06a6286452a844f067a1f345038023196627cc4f8889b183a245c166880b10120f2434281970b423b9c69e8a25114a437a8d9c7c7236620d441887770eea125c04a51b3a3620d4c50c8a550f8e00bc016800f1f4646cc5a88a0d02b612b441987770eea02525a8c0130022003c28089c3067a04341ec8b50a367004c008800f0a02270c19e802f005a1ac40e8897302b618244be8db7021a0f6474851b186a628641aa8a1d0026004400787c7005e00b42388477147220cc41a87770eea025435881d103b625cc0ad86091aca25f28d7c23f143146b620887fc94bb29741bf51ab999a34aa6fbc6011bed46a630491a7a2e6346a8cdc74f107a20c277dc7c71d8f123476345018a021a14035806f0d561f343568ef90c9a004c00780110ca225f477d8a210a4e00b4018919b14323fb44b88b830dc608d411f8a11081a0a3a77dc7f11442004c008800f1df61bac01091a58e6a468e86d8dca9df7004c00780111442149c19e89790dea3bec51c8ee90c1618342938a0713fe008c29291a3130a27944f98f170d82416c40388151032078c3a083051185468e50389ff0046226c701864b233f1b8c085905c9df71f1c8cf86af0d623bec04a519f8f8e1f34009806f172a32f441a87770eea163404a81d50d0514063e68ee7144a1404008800f00260d4c4bf835b143a115434b8601233d468639a8020a33f0cf48c8519d8d2e004c008800f0dd61bbc0108ecd1441466e1fb8011001e004c3e387fb107a210451c91999b0e00828cbc507201b13fc5ab450194321f347738a25001e0044009869713fe140441e8841147200846b386970c0227944ef89e912c6226c5f089891b7e36dc78a88150eba4032280c7cd1dce289434b8601067a14042279190a32b1a5c40551938c02226c68d51919016463e5e389de8a03286434b87c7005e00b40098011001e463c4bf83650a0228e4246883510663e8c2ed918d141a103c0ad84cd03d60c3404a518f88062952280ca190d2e0044007836706ca4634506840f0a02048c0e6848b099d46363008b6d9b6e2dc469445018d2e18043e38a0713fe))) (q (q (ReplayFast.packedGroup 6 0xed617e805d005e00c41da8a1508c20e6a8e4c76504f141de39f90771f1b167440343b58026004400783b51f1943ae22d90eaa38b11fc08483aca3871f7c8dacdd50c9146760098011001e0ed61da8a689f1b120c51c8f8d1431435618b82569f1b0f4c19f8a0713fe008c3ef89cf139a275c60e8be1169e262440588071f3a3c5484c845b0e7e3e32860c6130c7d414640c866308e2059c2234b278d0e37b2504c16103d6048a4a1c73f0d3e201a3c9c7c50ff90bf62418a39143a286423b80130022003c17e897f215e25cc86083b5802600440078697076a184c4e342fd890628e450e8a1908ee0d1c02e8a0713fe00bc00980110046003c0188b2707320e6c4e183cd089e1f7c4e789cd183a245c5f08b4f1016441416684271e2a2fa41d5869b1a7a0bf413c448394320174036802f002200c43c98483141211c42468495092e0aec04a8943142a3f961cc84a90735250e007801300221abc4b9860914d2174c50e834708aa3f944d8871d0e4622f44a14fe5868e281c4ff8023117a414272ac3d320f938e62e18df589b615c2504c00f0022004c2418793143201740358ef91386472450491c512fe1f744e78c1d21aa25dc6fa8fe514d2378c2234df58906003c008801314321e4c77c89c32392282441f8021238a25fc3ee89cf183a43544bb8df50bfe273446b805d005e00b433a8fa3088e36dc26184bd236937d61da8e549413003c008801314321e4c2418ef91386472402e8033005e20cc3e287e1139e30741da91d312fe0cfc86a8977141237d4300880b138e113c71c863e9beb0044007801323921f848e98df512fd2826007801100262822802c90b075d3be63e88ed1907a20ca748c1e11d1134d60868e911b6d2fd619f8ef0941340144b944838f26120c50c49278c062fd2241c4830022003c0098a0912fe34d44934e0d8f8a20c269ac3cd07a60f441e78a35141a28443e887fb205a2894300919c924f120c41b848d143a00440078013141225fc4938ed11469249e69a90d4890700440078013141225fc19f881300ba20f441f89c3004247243ee89cf13aa27344eb8bef183a319448b8b83169e235c4c48e0d21aa25dc41c87c30f8a0ed473e89b123860adc4938ef909060434506864f17022882241ca0713fe0eb486584831ece3c9629586dc924f01ac0378a250d5a18046948f25012a2d0c49391d58222191a8e1c4450e36113c3918810a1ab004c008800f20fa39c44e3868514d2184c7734e0d80260044007833f140e00b4011803108e2123425984b707560eb450e823508aa39c4882828908521a6c344897903864352504c05d005e00c41cc839b238a12a441b479394321e4c50491c3142a004c008800f1c1a270c8e9c05d005e004c008800f006247241cc839b07fe1004230897912fa28743ef91d1847e04341a389cd169e0eba8e7c6971d35247e42c891f08bd471602e802f00620e6425e839aa38728643c98a090022004c0078e0d13860f4c8e0c33f165d441e35886789e4b06ec0098011001e1a5c83e8d1512ee249c35881850cf9249e00780130022281c0118a690fbe273c4eb8c57183a262478b880b100e0b648834483940e27fc011914b075a21d413c8927221a120a706c4970026004400787d1107a20d40ed81d11c1a25f46db897112ea2e0c485810d0e9e00b40098011001e00c4593897f067e0f441d78235047e2844206828f0dde1b742938a209c1b00bc016840f02b52fd606f8bf4964f017401780312389282650c874f0f2606ec7068b27092e023c0098011001e20d441f802104ae2822706ca0700260044011800f0fa2270c8e4860d0c161f7c4ea8b830dba1b7c2958b38964f004c008800f0d62470a504c7bf13fe004c0088023001e20f44e18735239a2844504897f07a61f7472a9161139e27544e6869d183a3a5c5a78b530f223c947f94a0980ba00bc016803107fe0e4c26082888f27286450487770626125418b80130ef601bc049858d145a00443668b271c1a1d3c009800f0022008450c91c10f2628d2593c013001e0044010805d0bfe2c9c3e751cd847e0f5c8e5cc310fb92c9e0098011001e1f444148b271385472602e83cd07a63ec450a51c588060e62706c0130022003c1a391c9091a25da504c0950ef228b400882570026003c3ba80210baa176c3a78a1900d6282451a87d1107a383441a91c5091a0622706c83d0fa220d42468a1d068e1e4e392802d0062383445e8ef1224628444dc899b081a1b7414786ef0512288418e85370f25282604a8779145a004c008800f0eea00840368a19057a095c2ea85db0e9e28245938a192382472602e80130022003c1a3833f12ee28548e3c46108892c9e2ff805d00d600cc01780130022003c3008609138e25cc31f86830d0a062472a844507a6118450a4a09812a1de43ba806f00da004c0088a2d04ae003c01085d50bb61d3c50c8a0900d6123450e8b27068e47048e2c5ff002600440078683238718244b951c18e4a00b401888bd178e38344dc89cd14221e443ee831d079a0a22706c7511c1946fe186833aa37b11ec40c45998b2e16646e751bb8346067c6df51b988163f7a8dbc74f103546d60ad8a0c920b07844824625821a04e2280c32d0635017602e80130022003c28089c30c4a340a8d9c455134d42de127848f0781427e680880880bb) (ReplayFast.packedGroup 6 0xc622e80db070900be4098060805b0bf40098011001e00bc3ea87d31472270c3ed89cd17c2322c009800f00220bf401787d313861f6c4ea8b83139e318402e8fb112fe1f5451c87c3120a361c518802d12f2388c0358723020600cc1e0402d805a00c404a833914421d24144406b85fa00bc3ea8a390026003c00887d313861f6c4e68be1139e30744ea805d1f6225fc482806b1b0e2dc2035c011001e004c01782fd0fa6270c3ed87d5147201ac36d8e9e80d7004c007801105fa1f4c78c89c28067004411a839310c628b2017c2fd00ba004c008800f00d600bc51c8493078601b440089c3142a487411a8905006600b4008806f107e094c5ed80930a3a17e42b04a15805e28e40368801142a20fc3794a1585fa00bc51c8493002201b402e91f491f70c5c419480180220bf402e849323ed01b602e82fd005e28e424983c500d6003c0368a35107a20048a1406d8026003c008805d05fa00bc51c849300d6025401083c3046a0f1448287db17b627544e6851d1706235c03686de812b1bb486f406d8e9e0bf4127806d006600b4009801100de003c3c390930ea21d344e389b11072076c04a92130abe193c7d2402f80d624140098011001e00bc47d89c30fbe27545c191fb0dda466247dc0130022003c8ee402f80260044007919900260044007802f12f10e4e50c8252805f241401788fb13aa0e4c50a8a1c872701ac17e80130022003c61c87db020628d48ec8a2512f900be3c3806b120a0bf402e80130022003c1c991d9138648343ef8977139e2734243802f183a2f841e1897f046a2dc21c9c78700d6241417e805d00260044007897d241e25dc2438c390786040c11a8a2513861f6c4e789cd183a2f840178b7112fd00be02e802f006211841c94b7198562ddc5038023043e41dc5a98f9d04ce21dc477832505f60be440b4a2580260044007921523ae25fc3268a250d2e422c5b88d2aa41f01ac48280130022003c9068a35242a475c4bf864d0682115451286970905483648287df139e319450aca45142947ee01680130022003c018828f21be08d444f802094330c5c50c51d3899e132c3d7884280d724140098011001e01ac4e187e3139a2f8417e805d23f6040c8e951fb80d6004c008800f13863c7c51051d3a41a0f12035ca2105fa01740098011001e48544bf91d3138e483c035922323f630e41e28a1d09263c0a8fdc011001e47ea911c2fd00ba003c910c3c3078e4866248811c80d7004c008800f00d5474e008800f002648544bf850523a625e43008d3b132a2ffc34b8626a3a70044007801323a60084758c5eb1d6214144ca8bcb188d285690a8a14a42f13e436a521385fa01b400880930b9a172441c871d093a0aea905c5330ac1467612983c2809721a402551439f4a20d2508c10308e20f12506c49d106524160098011001e482c4e3919d13860f3490a897f07be28341ee8a11005a00c43ed89d513ae2e0c4c489050c9e484c51083391aa5241600780130022482c4e3919d13860f3490a897f07be2834017802d02ca24148a14ce58faa3392909c02d0062193c51086f10a4e362c147519d879a004c008800f242a25fc907897d07b62844035d1d3004201ac3268a21233a4692907c65100d5482e90589e513be226c62b8be10fb628d49079218a417485c51c920b13e225b49098a351916486290bd20b12da0f349098a3505fa1f4c02e8493242d487e2ec8836a43b20cc8f9c01123e5486e41e87faa4330f3402e82fd0fa6485e84983c4a42b01747d852138fb6273c905d20b079a0044007801300620174017839312fe2fbc80887bf06da484634b8628a41f0bf4906c4710926206451c520b889e4652904c679240f176c38c52058ef21abc41c520383822062900c8390f3e20d28ffc3cb23fb0fd408e51fb84a6023c08e51f9862a094a8fbc83d23eb0f0c41991f3862e094a8f8c103187147be41f8d54a3db33444dc51eb8696181c77851e9821a422a8efc68d1015425e30190469dcf127c2224b6d8d2e39c252ac2b708992866187871a92cf0adc24f844c8a3f13fc426448381be259c69543b58c062db217ec011001e004c17e83b5146a28642418a3900ba425c4e3806b0ca225f4086851f1dce17fc309864712e629a44b6889b183a24bc4f9889d9016113c828451f8022003c00980311dde25fc035865112fa0f44086864d14420cfc34291e923be25e428f898513ca27cc82d90991016206440a845b14a9147e024810d140e27fc011889d1c0e3b0444d813b238a0ebc8a590d10c8e147c0588237166d477e01680130022003c018840d23a60a3c010823523be372a8f4c0130022003c3fb91e523ba2842035c06b006600bc037863d2286184c35551e78dd246628b3c23f22cd479611f85271eb5477e1d78b4f1301425e008800f002600c417e83b5146a3bbc4bf84831472286419f9097132a265c5ff88ff23be25e41e7821f0702037c50691d91442478e28291e18d2e373a8efc0130022003c20691dda3a6466284bc011001e004c01882fd076a28d4777897f090628e484b8a0d081e476451085051a7628448e991db9b9a00828ecc40f0026004400786532332475e42086e91005425e50c8011001e004c01882fd076a28d4777897f090628e46c38a31212e284420691d38dd6437a84bc0df07a20cfc10f90970701)) (q (ReplayFast.packedGroup 6 0x17ac3718543046a012487b8a78984b01941b3810115120344546850518490406329864d0201251e4a38dbb24ba21044a352878d2e39f26a3c7cb18c230743698e23102208446a35285970627d4622528389d61462707c1870d01351e6a38a7c9bbb17ac282878f22b61b424a3ce0f154249747078aa10f861fe43fe805f0f92029c05280690dd61ba453c8a8924fe18e4546850524fa1c8c3dc874f128e1b5410f8ddca503149c7754e0f8f861fe402f87c900d2383c54c86e9151249fc31c8a8d1cc649f634b8d089cc7029c05287230e56398a93bc9891b95383e3e187fd1bba49dc3e187fd079a49f4707527f89d6145293eca6124f72a1493cc0a5014634c293bc7c30ffa28f404b80850106019c03280870e6a100c862846f1cb2103420a8a811ec629e293ac3cf17d549ce630896ca4e313ac74f526f868e42e2936c4d3091a11ba935c0a5014208d411f8a79081a1bac148526592da36da71dc33f068238ec54050358c1240d288ec0c9018e1f3a7abc67d152102ae1a180aa9c3f11f488e435190a20d426f4c40b02c518be0b28163017a048a274c4e90d0a08ea274c7db139a235c4ea8b83139e2fbc6308813010e020c35d8e1f14ea13a47ab80a3014217fc5d28d1b0c8e37a454481030c5e28b27abd1410daa499410880a50142086410f8a7924d6149c5448ea10dda2a6444f840b1ead49ae46b8be1147a025c50286450c961b8c5a3860d0c160c0c3b48819109a49a60e3887e9c3f1f6c4e688d7139e2fbc4098083010e1aec2748e1f22821f6c4eb8989139a2f844e78c6118ae28f404b8a050da21b5416b88151b0e3c5c39f8c9d10321dac0318b6512ba2cd40e3920324cf3c7c2f686c489d30214041808700d22a3430086451bd213dc28c89e10c4e13a434386791521387e3ed89cd11ae2f8451e8097140a17fc30b8615174a191c4a9810b020e07c440c8e1f060a45e211dca3d012e28143ed89cf139a275c62b8c1d17c2262478b8807102a327440c87410e7e1dac11d526594fa498e07b863aa4c315948b88566a4bf13dc6f4525d9b0e2a6292dc7dd17b627542938b831512227c3768a989aa302940518d50a4b3121c92b81a71681495e1f58396a4ab0ce43da52538fa61bac928c3fb0ff5493e3928700949b1efc5265033965a40ca926cadf15f63af457a406b80d60f1a289c1b50a26007407e524b85721c7a922c399072a06cc922524986aa0e54923c46708d201da922c2ef00ed490e3448664a4830d841b189c4a47f1f0c38d523d856e111418c871aa4771f1c223844d036e0b8403b519f975a235c5a386450c961da4305860d233d48e61b98ef0a46f195c0298560a46b100c8488d2b159948ce47989f6a46316d40db8076a0d3183c834522f86aa4602916c1a5031548ae4978661227a20642e181c5015a064c182887510fe22ac4268173069a3bc2914c73f1b09489e4209227099e07a403b522790820cdc266522588aa116c24089231a79488e82d86bf0d8217840cd88c2a44343b47bd521d9502005c00a80191389485601580290db1484e8f583491099483e07880f903154626309918919ed48360648fa4a3f729d400b8019002a25f28fbc33f1dd147d63e687c5244147ce0d980faa3bb1d4456b51d98aa6144a8a3c6eb00ce01a43a651438732030c78650f7814a028414687f70511437e11a828914f1430e26c90c2974b17fc322400f801e2e92849c00f228d420e00790829fb7003c7ed4ff5801e3fd2045c00f01153ebe0078fae9fb3003c7ec480d801e2032044c00f011101060078040811b003c0464043801e010a022c00f00893cae0078f2a91ef003c47b4f0d801e3c325c9c00f172501de007807696d3003c5b44fb1836e06ac2244fa78f8e1f3431f902d01f53d8e1e78f629e33307477888071f3a137434d86971eb13a7e2d985149b5f26c469dc7db13aa2e0c79e4bfb81ea196a5b8c33d20112d5632780fa9473273c51acc610da128c627b86d0945b193c0ae4a258b4a162a510c1a90311287616f82ba943332cc4bb4a15835a1342503c1b103dd27ee1e9833f13f527fe1cb839b080e08b24e5c50709fe2d52482c7490ada2004482456d8da6272c2b64905a0ba2cd413382d316c9200611e90a10dbd1e2e085864684c7098c09d4749843a15b610a8b5685fb003c0218041067a0cfc1a089c512ee1f54722409584320d0c1c0406f892601b61f983c080d747e41e2402381be008a02ec6eb100500ce2b68bb2805b074c08e40238a0a2fec69d40138bbe3e9a008c76f1065003e0098011001e00b417e83f713860fac4bf890507e625e46d7821f0fb6273c4e688d713aa2e0c61583f512fa00cc51c805d004625ca02ec2fd09261f540098011001e01743588835107e468202ec2fd09261f540098011001e25e402e811d079608d48f986df04ce20cc3c5883f1461008e17e84930faa18248aa8ef1068a191c08582fd00ba281c4ff80110046191c322810322f20f2c17982528067004c008800f005a0bf41fb89c30fb627345f083eb12fe0fd44be83f312f2087c4828daf139e327463086d50b3e275c62e88d713aa2e0c6328c1d140e008c0198b530216480c78f864b211604e4294850901b643da019c0130022003c4bf897905fa0e7c50389ff005e2d4c01986df102e08f46574033940e27fc10f802320ca) (q (ReplayFast.packedGroup 6 0x1f2c3e4863b151a1a5c0ae8a7511060f341ef8a7d072e0e64227821110164a544f28a951d92250e39586d29107057453a86910f9218ec546869702022a7430087df1a22273c06f8bef183a29f431389430d222a3444192950d99220e27b80a7014213c42af8dd882bb028c34887c90c762a3434b80a102ca05741e681031105250e3658ed89107040454e87df139e2fbc30091c324be373a348c101153a02140418067010e4a2436586c912a61f6c05489cf183a220c1e68d95218a08c46a28691151a250c0808a9d0fb6273c60e8b5318ca2fbc80680df1ead429639f88069eaf040454e87db139e2fbc6328c1d16a64034070860113aa30ac51e8097140a48e428284ff13963d5c8528a78a473318491c86d4a01b180451e8097140a02546df862b0d421a7c8064691810e02140418d95218a019c94486cb046235140808a9d0fb6273c60e8883079a2d4c4e688d718ca1b244a980a919aa1f2431f80d1017e025467b8a9125221cfc3488806a52330743048645147a025c502852916be3e7469e4d4582022a743ed89d51706273c63080a7014a028403484f724fe1b4436a85530e461cd410f8a9914f235143db4d9582022a7494487db139a2f844e78bef18c21b2436589530f92029c052806925224a5431f84f724fe1b442a987230e6a2a643db874f0ede365294ac6c90d96254c0808a9d0fb6273c5f792911106307466a87cb0f92029c05280850106019c0438a8d07fe08b41cd844f23be2a4433c870d0e2212f440487b925271cd454c4f5782022a743ed89d51706273c63080a7014a02844928db117522a6439192929107040454e87db13aa2e0c4e78bef18c21b2436589530f961f2405380a50142220c7ab9291073208444928db10daa2a6439184f70c7e2a345d4929395121bb42b08dc70f6d4a4666a87c9010a020c04380d1017e03c433e8a8d212e2a427abccd50f961f240428083010e28a45008a8d01a202fc84b8f569107040454e87db13aa2e0c61589cf18ca31844ec86c90d96254c05486fb0f961f243e180850106019c04390c504624a4439a873f0e822a649498a7904a60f74522821f0daa200427b83850f1a136427f86e3151a08fc31f8a81017a0f1a3c6ca05012e21cc51e8883047221321c2cc65183a11743c68384910728f404b8a0510e634f442688dd06860a944415293814a028414982890dda08d46478a88a523040454e87db13aa2e0c4e78c1d18c21b243658953015233543e48a3d014a028404b80850106281404388071b621b447118221043213dc2ce8a79051208d437184d916be34f43508693151a2a44947c63f017e19f2944c101153a2a5406b872b1b61335666a8e5a9caf1f6c34b8d3289d313a454e4cd599aa01a40338e5715121d2c36486cb12a6040454e87230fb6273c4e68c61183a235c368880709ee430c944528d9aae1f6a72bc1010a6a335439187c900ce01a43a5927f24fa1b2c3648a8d12a618e431f8d4b81d6196a66acd4b1cae335454c8101153a1f6c4ea8b83014e0294655874f251d352e72b8cd515321f2405380a51a961a5c9484d4b9cae335454c8d4b15121bb453c87c9014e02949469291951a18e46d3876f251f20fc3dc528d82022a7404b8a050fb6273c4e689d718c22fbc46b898921661afc36086011b7e16645de928b833242b685685ec9cf3256c2f64cd582022a743e48cd50c72473c5464cd599aa0404544928b13721f2432a865b0c7e03ac7878e7915294a2e0808cd1153933560808a9d0e6a1f6c4e789cd18c2307446b8cd50da21b2c36490c312a6201c944c59d0a6a1f2404b80850106281404386970d3a2a34284863f01e224f48628b5300c53b5639a8d069caf13ac27b8101153a1f2403492830a2a395c54c8d4b0dda154c53c863b0fb6273c63086d10daa1cac10f8a9514fa1b2c07889529caf040454e84f71b3b1cd46914d4b814e02943db88230f7933f634b872719f9309678789b91c063cf24a3c68d100d04064a3805f0f961f0c0428083010e01a40808a991b3a19346128a8901a2369c29386cb0d92254c07880bd218a352c72b87f70dd629e4035821f17622a026a5c087010a020c6ce806900be251c6128da70d961b244a980f1218a02fc3268a890a4e1f243868d4b0d02263454888d71f21395e05380a50f6e1d3c3b786dd1c362a826cec1011532029c0508069151a4a0c72b8a890dd2367272bc6971bd9351e3008e8a8203251c02f87c900d2040453e87351b0e2a846a3927f1cae2a3431f8da701e239e636586c912a5395e39a8d871542351c6ddd27d1511351e4a380a7014201a432692831a8e36766ce84f10ac1351e4a3864d151a1a5c300865314ea1fdc3778a791a8e25b46db8ed48203251c0808dbb152a035c73c4dbb82020d9c4a38a3d012e019c50286cb0d9208c44a980a91b762a242938735245224943688e230442086427c8a79109a43dc43982350d3a11743718e571021451e3aa8e1b1925352e365806706ce08c44a380850e46388c53c90f704ae451c6a54dbb928e19346ce86ef14f21cd47114101928e017c034899517fe04046128a8d1b762a243298a750d2e34aa6ddc06900be251c0808c25151a26545e585051d2930963e4864d24fe18fa080c99517962ffc4c68bad06ce251c03380651b4e1b2c1188101151230943288a750a4e) (ReplayFast.packedGroup 6 0x2d9427484d1150238ec8e28e1f166913a605280a307e6121c2654237846e2a345d789cd11ae2f84043808501062fa486286012116206440a8c3f09d20e9c0e3830506824aa2274c601200e2eba11bcbaf139a27545c18087010a020c5f490c50cf62a7405280a100ce13a43278a89046e0f341ee8a7919be22840f882311aa5337e46b860d1a3522862748baf139a235c3278a89115e28f45028b5f175e273c60e8c57010e02140418be9218a025c5028b5321e908de043808501062fa48628baf139a13a446b864f151222bc69f861f024a08dc66f88a1150134fe46b8be1147a025c50287bf068a0d0c40c8815187e191c426830524d122865d789cd11ae273c6328087010a020c5f490c51026029405188a11a7e29e4781821f150a0df42438e4e9143021c0428083218a28f40338a05042208c41be838103e2067c4504d3f8cf62a7405280a105260a2411a925a99bf08dc5d789cd169e273c6328087010a020c5f490c50cf62a7405280a301420cfc66f8211043e29e4144823507560ebc23881030996056c22792aa99bf0cfc05280a3014227ec1c0844f01a2132c726815a846f13a433d8a9d175e273446b864f151222bc30f812513ae26245a789cf18ca021c042808317d2431451e8097140a102c1fa8a791502087c19f89fb0702067c87080e5110e22245af8237075611f423f90f289d319ec2744be98cf62a74669867b153a28f404b8a05183a350434d869d17d22a041f592a3150a1f6c4e68be1193a434c40c4be997d22a543958cdf151a020c04280871a821a2454886130d0a318433d8a9d1b621b4406b914097d319ec54e87db13aa27345c18be117d21d3c6c78817167e29e42388a8507fe35425f4c67b153a337c54687db139a2f840418085010e35043448a910c261a1449788131b162fa472d867897d3307433d8a9d0e46202422787db139a2f8478a8083010a021c6a0868915221a7434d8c610b121c3c6b68be908e211dc69f4be9947a025c502881717d21b4c3b582d51185362e08087190e36362c40c8cb308e22d045424d41925e307408088071016346439187350e7e1d042278a9515322ebc4ea89cd13ae3a4c5c18be1169e262484c8d41079a12cc1ff83eb14f22a046d08a851682363c1aa84451b161c626d0cf15147a025c5029105167e0d1c69e8f6904f1350605280a31916132a66fc67b153a31fc33d8a9d0d2e3a6c54c8101014a028c66f846106aa35045408c8b09962f141e68a790fbe273c4ea8c1d125e2e0c4038d190e462a542228b411b161c646c7c74f1c21362e0b380850106021c2b49243255e2a426a0c3eb2545337e34b8a85147a025c5028baf139e275c60e8989220a413a5d7c67b1a5d25d61088db092a7190431d86150a2919ee7098a89175e2a3402f8813020201a476e8527258a19446d08a7512ea19ec00e86170a2a4ab431f467b9512149c32880850106021c034811d19be431433d85ff0c2618545d2886112a6162c473874f117e2e7c6a04cdf9026029405180850106100c26984d508e2118440c84a713e62eec7018d8a8cf71944041811d1512149c53a89751026021c35d805f014a028c042806700ca01a486280fb0c7e145400f84e70462337c1fb8c3909a6062471d867b1dd218245484cdf810a2a0412b8f5b21ee337a4bac0a50146021404180870fa61fac3f78a8109a613546c78fed08e211844ba90c5121636d619f8db4a58b384c5448baf151a3b742938813010e020c35d805f014a028c042806500d22f5454089e3258a145430a84e70cf22a4430491f71dd229f41a38403150a118426a52c58c8218e43e2926ba05a319c07d49e3803a185c4f1525d803a03ea76ec84124b9384e5d78a8d1dba49725d7d2c5010a020c0438d870d2e2a6442092c9079a100c1fb840d081e43145408a7914ea0cfc10f926b1c262ebc36f52c9814a028c26984d508e2113c963ce47102d4b1605380a50e9e1d5454c88410f721eec39186e91b754b0e86d86c0a58316842cd86c6a57f08b41ca52af8b124aba95ec61315214aee1a99152a5731cac6b486d3256f113c1088394a56b07fc1164bb5976a1b7a959c9f31136422a958c293052207fc11852af81060194957801b05720622957c08500ce254c0c382baa55b03043e752ab81a20dfc07b8a7ca55328f404b8caea54f006c0c452a59032071c32352a3890e3542950ce5d12d94a7e350880aa53b028c050806502ca058c05e80fea04b0f1481283c0a537180465252998cc2201c2b487230e314a5e02d8a80a52b149c8cf893ea523081422652898c321f3a61fc8d717c230fa5bdc61b16f5497e3b58816a473326484b4eb5820219f43e783551d69470e2c48678a01b013409f4f578f061c6a76cc2950e053a861cc80bd1e1939860f186c09bb313c42994d9587fe0a226a2c3cb04fa0f12441c7231a4508ee3ed8b8d0da9057625e82888203040454e815d0d0a08ec3ed8aa1139e3074441880699ab061c22548838e6a2a64348c83f1cc505760808a9d19c601a43e4869111062a3431c927f09d613dc0ae80850106021c36a86d10e6a1cac54c8a950d96254c07890c51d42087c73048838d2e05740688101153a220c66b86289107040454e815d19aa1a5c30f8cd113ca1f240428083010e180c4038a910e5619f454a9295198505763488101153a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a22464c0a5046e2a8403287d1014229d46c68c17151a194c6dd46918ca61bd2080c493078502963488065046e2a8441d92928147040c8014097840208b2032c0a114ea28f404b80850106021c46487350202431403283cd08160fd453c8a8114c23d8a032c8c90e6a08dc55080a50146019424684cb089e251469740678c9e157a032c087010a020c08090c511921cd454e823715420294051806700ca2a1423784550996202424989e5189e2a02080c8c90e6a2a740508a75046e2a840428083010e10043ed89cf183a3a6c4048a7d0d0a1a24080844f0f8e2a447398eb49193232411b8aa1107e2a625d7c64f0c752e9628282110c5a03441ce4a9585721c6a464ca9d014229d405280a30d22232420084d5089e427a53ec0a114ea2024403844f0d2e460454648c9846e2a840438085010643146ae80a114ea29f42058a791192301a53ec0a50146019c032926d09a923266328c1d0d2208dc5508a4511922022502c24d0785219e4e686db91ae422a35ec7db1baa400a09cc4050c9e03dc4cf40a182721a440508b7713aa1f6c54e89e7046e2a840428083010e1af422788070d12040454886db218a115493d46db8fa2017c4338eb48d7b04e434890fb01411a4611b8aa10e6a398c54c425d8e6a3d8a09cc0a116ee275411b8aa10fb620f454e4101810a020c04386970d124af454640a1846e2a8409c8a99014220fc11b8aa11cc61b4a050c139153208dc55080850106021c41f8e630d2a0284862821f14f21bac35e8a9c814304e454c8237154220fc0508691140a040454e8d0d04b904063b7810101060194043805f0fa22e5452086b51f7a184c36d868084bb08dc5508139153220fc5028a851cc60294051825d153a1f6c4e789cd183a2d3c404844f09aa134442783eb08e229e46c48a80940b118493c49e384f2232e2958fec8db7040430985891d51035e3b7883f014f123441940a1952a035c05380a08d7b0f7c8d989a7150a113c41f9278814f1cac342805f1a1d028654a872b0d22029c05080870db62a245d786bd0da11b6e54a872b0d22021404180870da213dc46586131522149c3448ba512da307468c46bd89ee14cc2af4691951a04e454c823715421a4441d8e630d2a1ba46964695846e2a8405380a50f761dbc6764691951a04e454c823715422a743488e5682731af411b8aa1107a2a7474d86bd046e2a8441e8a9d0e6a1b4427b8125010a020c04386850d2e1a6c3448a8d1522184c31c863f01a2196c29a869514fa03c409c811d07b24a5a35ec7350da213dc11b8aa1010a020c04389e3153a28146868e9b0d0a1a5c3448a8d1522184c31f80d101e204e63ed89d718ba273446b8b4f024a020c08e805b1502043409c86bd1b6e192c8b086db149928160438085010643143ed89cf183a0f7c7ce87351c462d4c4ea8e970da2354c34a859d1acd2326542844f24f11a563ed89cf183a0f7c7ce8b5313aa2e0c39a86d1012e2814031893d0d2a354436e886b89b2142234ac7351c461f6c4e78c1d07be3e74502809716a62d94435804d00c624f469e88c9124a08644eb8c5d13aa2e0c3688a3d0eb21d5c13c869503c6142409e84d9021209243714d538e6a025c50292290bd635cc5b2916111d61d6419149e38e6a1b4427b89250422049411b8aa1020202140418065010e017c3e88d6d218a388c53c89e3046a354c3fd87fd0dde2a2432b85270dc626844738ba50f9e18fc0608fa69adb1cd4492825d846e2a8410880a50146028472c84031dde134c54084d5150a11c41a3844f101204344f28e07075a0ecc12e90de9aa70fec6a949e3814a02840328069051a43dc3778a890a0a2a344a989e301f5354e54084f7046e2a843e88101014e02840428087046a095c13e801f040e1f3c2ff8533021a15846f3917c97d3006c5f448f1927a23c41914d518fb627545c186df1d2e349c3c787910bc60bdc34a4d418cb2157a34ac7db139e319406f809513ae31745f78a3d012e281471186d3044242ac34a886b03c6403266fc01b040e2fa60ff8f0c975f185428688ca93b30cfc1d748cf867e279470383ae9197369c31c48a18d2e3b523c6c1f30da519ee46582488a73124c67944e98e4a36c211bc539175e273c6308087010a020c5f490c509d229e4711821f0daa167c11b8a7513ae26244ea8b83183a28f404b8a051f3a2d4c6c391551de234f4031834516be257426c92170dba1da4832853b8bda36e229ccbaf139e3184043808501062fa486284e914f2388c10f867b153a1b542cf89d518562e0c11b8a7507be20044098f0318ca27643df84dd06fa0e0416c80db01a61cac3c644e9975e27345f089d51706273c60e8087010a020c5f490c5147a025c50284e9237a32747368d3f04f113a65d789cd17c22a1464e867b153a021c042808317d2431411b8a7507be2ebc4e78c1d16a63e7412c89d7131231744e68b4f17c227545c18a3d012e281445084e90e7e018c43b8b6512ba233c66f8d3f166a078c36288190bda41e429d853904761b8c10c82489a7f1dac40b83010dbd337e1ef8a3d012e337a274cf9d07be28f404b8a05134e201c227869b09d22d945408cdf867e471475548a18cf62a74043808501062fa486283df175e273c60e8b531f3a27345a78be1102628f405280a3012e28143c387351d36210c4d3869b089e) (ReplayFast.packedGroup 6 0x4d0e172833aa683127441c4c7d98fa1b0a99fc35906ae26f299ec6011dd14cee38e8719041a0aea8e4c76723914ce61fa8c38a66f125c41953358ebe3a2a8dac601236a1f6a999cefd10661dd4841533181e60e5a333c68d0ccd4cbe3d787a505e14cb6236846b00ed4cae30186871a214c9e993867ca653184c67b93278cf205fc2c0807697571f2439089db1b1d1a465d58691182d4c96377864d07f61ffa991d1f5049a010a990c64d0dd23b6a15fc2e1057d4c7e3af8e1b10c54c761138394a6370ad400b5319892a005a98bc489002d4c563449050a6271194988c46300ed4c3e0488fb6a61b1234222530ba41e0e6a984cd690e5639da983c48707854c1648b83c8a6070ab422253018ee21dcc00a52ffa5fe1b243658978a5ff1c6438f83130ee2438a97ec0eb175d489e3438b1680bf017c913523180be48c291dc05f2475491602f9244a493017c924523780be48da007c05f001d424e02f90929fb7017c7ed4ff580be3fd27ecc05f1fb1005e02f8016802b017c00a401980be00625cbc05f172d3cae02f8f2a91ef017c47b4cf180be33c25c9c05f1725014e02f8052809f017c027407780be01da5b4c05f16d14bee16c891ea5f3088436992f785b20df297ac05f0d4a1a8c03b52f38f9a185430b8399044e0102978c3ef25c94bbe1758230a5db0bb41cd50e980be00648744def80be1abc3588deea5d720cc72b83caa5d31f242d985b50c7d4b9e5d68d74a48f017c92352e580be003c8c052e385de0bb41ce48b381e610047cf48898c0218a436090e10332049c0f380e3111222ca68ac7db13ae26244e68be1139e30743008697102a3e743608d152132206490183051bcd4b8634b8d18a1c7017c00c90e2a5bf06ac853490183ba240296ec6a30d014b6e38f871906260aea96cc05f002e005400c8976a5a71c64969871ca5af1f0c4158718a5ab017c3b78fd90e3a20cc969c6cb25a30c4415d459993e6261440a86971e2a32743b586bf1e2e202c4038b350b320b645b252cf881a017476292cd95b2361c56e4ec58fa23b1202ec40d10820172965c5271e7a3a8c32552c9803e161415e52c586c60d844bf52bd803a0472853c1d3214d4abe0bf844a9cb31bb472c52ad87b22b3280ac29f2029231e11f82450445179e2f385030a79215642a88c68cb3014432c5213a4263bc2955c77510614aa624b849521894a8e2a986f69bf718046fd529d83b2033a94bc6971bda18044f989f113ee258c44d8c1d1312373c6df8645100e202c35f8507033e14ac3a090aca1b71eec3da85df0e46436c35f52938822267a813c5c9204d49ee4f88b3ea4f311dc1a383b2a15307741e24cf3849e33ca2c8c5910bd91cb67208d1885eb1a5c68c89e713562e745cd89df125a3a5c4f28ec90e563b5439686d30f1e1e4427f81f50592178c17a8ff3166a237c49890a9058e41fc2b8527785d61112936cd3d11ba0a82934d24315b9496e293924b8ebe3baa921c75f15ad48961fb83c2a3db18041fb840f081a2b345528ab9047e36dc75186dea3c7149c3958eeaa3bb14149405179868e43da8b1cacf068e2b328b0c5a70b19456634b87352283180487bd18f100d43ce57b8abd15062b7c529825ca1bf087c55e4f879f0e2aea869c6830cf206ac0c450bf89da14ca85bc0710d5942ae39a8af6a14f03140c4508380be0054849505da3ba2b625acc60504322d62822c2b3088940767eb86830cf206ac806c5ad0d593f5e2e485a30bf13d8e4f086830cf206ac2d886ac9e07093c1e14edd87f6113410282529d9b180477487c10a5614a44858e8e9d6b076c72b4eab89463a4a754c77910613a4e3bd88329d0f0c643c04e738a6639b62b185650b561462731c4f70ac5396e02882929cb301441484e57862e357602f8d5c9c772704403477f86ce38ea017c259005d001e1b380068e5f1cbc8c2477d80be069c03b46a98efa024c3bf46a78d4e01cc3544e4fa0624072726c45d244938ee12c80608e9300a43a449cb8052272a70fc03d22f1001e40980069c2700ec82e49278682249a6f3c09b1d0d29962758a649bab176c7eb4dbb8d96492a6dcc3f3216d369e26d91589b431f448b14d8f861e429a50ec201143936362b185cb0acd362e7668ae0805b03140164d6d81d6033a63bc05f18ed357600b90829aa71a5c6114d518faa1f3a697c5290db904061f581009a5b0d1c7784d0f88ee3ff2686c44f19db03441cb4ca1a20a40fa627c6890d7d2a868f6878e953b17ac3a88f491e792a663ea835b093a0f0a546c64b17922062544c01b01f52a161a98f0d1d42006c0354a8193ca40f44f44a7da4ee27a253cc61d0f9d29d634b8e3e947b115452e494581ee10141cc48c98d0a340a34ac477217d08de22a8808814b0ffc1ca40a1949a36da043c33f010b40144d1408397923fb2034c841208901963e8883d2059017e11b8aa100ca20f40528065014229d40428083010e232486289450d2a1bac3748a791512388c4ca8bff00be19448f18a8c80bf01944a286950dd22a24052805f24fa2a3202fc0a5010e021404188c9218a251434a80650dd629e411b8aa11c46265c47f821f0dd21f4402f80a114ea01a481c89530ffa2a0406883cd1941251611b8aa100ca1f440508a75205a2a6403289451192028453a840f2539251603280a114ea19443298a8d1d62)) (q (ReplayFast.packedGroup 6 0x244309801b2312503431d5417800e2af49f68af4a82b0184a09cafb2823361c57b540f86ba4f2407c822900ed50360d38188a50b2b7456c92852805502e2ea87b8a81302442188dc9003e006c28a807303124622647cc8f160d4fbe0308acf15f6437c9f754078aa618eaa02c34118dd39467288f0ea8072b5c79e8ad0a8031f3c10787d504a94ffe0b08163035a03fa9fec60116194f7e98f8b0aa7934cb49dfc3eb07294ece3008af0a75b1f6c58e4dc98862024400f801b08e213dc28c89e10a2e01cc03a818925ce3724374867f0bb64b4c7dd93ac9b9310c404889e10036007c28c807303124b9c03a847109ee372433f86810bb617fc96993bea5cf1abc33f4dc98a3201d403989e108e213dc9f5867f0d02176c3e485ff273e4f7c73244318862184c9d98361003e11c427b8dc90dd21bac28a85a51b764fac9e4821104061f3c3e992e727df4fbc79652e7960e2b2c58f8aed0a4e35ac973898ca793184c6dd86eb0dd2024c23893c90f86121c7778841205a45a68b48f2d27f73b249fc5169a7ee45a457653f98daa35ac56b821f15894fde58385271f8e49cc3254dc988e213dc2468dc90ba636ec9fad3df27c14fce25984b10f714fc620091809b934ecc2189189086612340bf843f0c2619e42bc8dc8a7db1cac7564dc980ee0d8424383370fae372417853e3963a41ac64f8d6aa7c32c943ed8b8d1f8d10c69d9801f08621ba428b4e65964a4ef45884431a7660d8400f84f70a32278428b807300ea36ec37693e30f924fac7328675086208cc1008461089510c61b08093003611c421893bb27c110c61b08431041e121c12a53e7a7ce2b72732c01f276627849f584f70a3201cc28b86ed27c61f246dd84710cfe399421f84330e9e4fb410893e9102e27cc9f7cec90da94fb61b0801b08e24eec1078235176a4f3a9f5c6af0eea39929f1cdbb0d0219e421986af27c54fa611d8b24a7cf2c9456593e5843e08ea9f1c361003611c424393e10fae37249dd53e1a79e4f7e40c89f327bb3b2462b87db27a735ac58e53cf964a2b2c7e28ead15b94eee1cd914d01f94ece1b093bb2766184c8c4843302fe10fc2468415003611c427b93d30ba636ec9eb85530aae1bbc288863b279e01da9edc23f263d4f66203931ca7af3eec92593d5278a31129eacb07163e3f1c8ad8f0ea4973eec5918b1b2796492a9e9c36127764ecc3099189086605fc21f848d082a007c00d847109ee19e42bc85870a2a01dc2a985570dde18ec9e7d3cf0422080c11487cf0fa64f4c7dd93d1188a27cc76486d8a7a72c8c58d8ac715d21d7c11f8bb4a7a32a7c5378acb15ba097457653cf81220bc425884b5090e3bbc31780faa79b2c8c98f8b1aa797149c58153c986c21a043e7843f0fa64f1e12a820ea75b4eb49e08819278b45b44f953c3988a4f0267eccfd16414efe9df8cfd0fb6273c4e68bef17c220649e0d1e1162133f658e8cfd161d4efe5868b21277b1a5c65246a99b761aa42ee53bba7664624219817f087e1bc428880770de6089419982f0a7731f6c4e789cd18c24ede5f08c451f8d4ece24684f713c236ec9d953b58f9e121c3eb53b3a24a11c49d691e0a7630e541cd840501f94ebe94b8818a24b2c44585912516194eb64af896517c22ddc40c8fc6a7572b845748f0f15cd341634b8d04a7530cfc16d53a78a5e17729d2c903139e1f6c5758db51569399633c86130a32145c2d585470bb931060bf81b308950ee60398019002a00fc0d881ab036a06dc73289cf183a0ee4620923b12ed399684187c70fbe0f341cb815b274931066208685002a00646ae9083077239c41e083eb12fd31060da81b70d0a005400c87c7243a31049d389770fbe0d1c4e789cd183a2d3c738897f072e10041ff91fb1cca25e21dcc1b7036a1a1400a80190f8e4ea41dc8397218a39c42438976a75306d40db86851882006400a921d274e11c43e38977068e39c44bf839705b60ffc8714c418032005490e81b5036e4e9c3ef81ab00e648ec620848d26ad31060d58073247611c462043ab96720eaa9d3c7c7079a0f4c1cb897ea74b47ec69090c4a7471cfc16c88c2a74316d438c539f80ee16047ec539d86aa1c6c3a188f7255f491c957539b83b2074c226539983a60314091539780e601d423751c38c32470a9cac3ff07394d5e00b9356a7271cd46d85391891e134a5accba9217618b45ac8626a71f25b448180a0a71b184c8c48be70d0144e689c863ea7171dc43b99082a713142c2b085a309e94cc603b932d26614e1e04780910f014e162d8932ca7070d3c5e353818f960e629bfc22b07394df62a1804705111216040892909094dee0cc8de6a06f05b481b537993c215829bbc1d706b6113448082e1057944be22a8237225e10a29bac35d01114dce69e9371914a05ca9b7c3f507814db622a8f8aa6d7093c1e553698946129400c53678c7a3de407d53658c7e051c31c5363865a0a229acc5890e314d569aa9358a6c3121c223535f866e4d767ef84d0a6b70c2c3dc535983ba176c18c9357802a00644de53558bb6077418c8016a6a7124463b835307d6123c84183c6a6a32314439534f8b124b6a434c46d03dd0136434804ca69b1ddc3ba9092a6971de441c534986a60fb478153479e1a03f4038822c98bf30747ae47e387c201243f18c5f02754d161f08049179d) (ReplayFast.packedGroup 6 0x11c49aa850d137a479c4de808d29414d56a1a948d08e240eca4f874f0bb64d5400c898b293b3e6440e549b89122962917d3d116453206a4b94350c26296467d843109ee470c5bd932919ee19e4045808d00ea0ac4219903b0aa61544a5289bd19021c6c31d8d8700421ba437690e912f2526ca4e932f16ee08bc4ea922f1bae25f2640c9bd01160234238874f2946320487454a5891a2962a4ed15d0daa1cd4108932f0041525e52c8cfb086211c44f08dc91c1e525ca4e949f105e176c00c8517011a523ca51c6e90f05527e38c871d0f9210fc340549d86322cb404554978cf219fc3e4843f0e3d267630d899d002940ce0ea80890c3619f252cd497086233ec52c94350c265264a4e801d002a46242ed944b280e40caa4ec43119f62964a1a949d0c26527c2868faea943106c874549fa0761a040c4807300e249fc96d549d886233ec52c9435292e184c5a18019002a4b6427b9499105e20b4413942f2066154c288863b2936270c37486ef0ffa00844bc83cd14c2100c862549b8032005411d87db139e3184368873500421bb44bc821f218a03e4a4ad13700ed40ce81994950a29526630986790cfa40eca259406a92f10c467d8a59286a184c0498319292640cc2a9863b289633dc24a86baa87750ec5924a5993c23724a498a5925ce19e46ea85db2506525603a92d294b3278452c80190d0214643e4807525b5524e18c8ffb25a552464e289bd136200844bc94431c0a41aaa47c9c3083626f29f7cb7b27de19e2a46c0150ba6383e30d8e0ea6db2be458e8b2126da2b6aa45cb2528ca1f72a44d32d1c530d64714547796022b14a3b8ab0a90f202c34b8b0b1f162c32a42c341225d5076a0e80611de62b3aa41c601266949369268abca9032be4592802f159151fe3008cd8a8fb4f241f585a528da51eea25867ea8f34cb41cd4ccd999a373aa3bc52720bd51d67028d9a80030004505547395ea1c9c57b5471963e1c9c5914f9f80c22bea5eccbd9143533ee218847119f6184ca1a8f9f271a061c0bf843d27de19e4246944f285b13dc35d8faf0bb61734286850f09d601dca19913727ad4fbe5f384e701193e7e67d942d1f3e4fbaa37c0930d754f569ea8b22a7df13dc9f7855327ad51b61a98398a8d7437c5675469963a2c1492dc72b24b5519657683d315b9517e1a0895118dd4a065838fc5250150261f58a009f3f50b467d94351f3e129c04986bb28bd4fbea1a861328c93e7ea168cfb286a11c427b940928d218d435d85db0b9a4fcc9fa86eb10821ee419b84ab1f3e4fbaa34d3f528cf21045ea54658c76512c9c6545f99f6184c0498be70cf151562a986f0a863031408e53ed80c22bd457c8abd27da2b3aa16ccfb0c264e340ea944b285a1abc24a8019002a50c40c45447880a0e5aa17c5510b5617daa16ccfb28134e340ea944b0c2619e42d284e7285d45a611782f099f7502467d843108e213dca2a945f22d2511ca16942aa8c700540105447a8aa517c1ad87d328c61864a2354638d9a3abc30d94609d5f1f4c7575461a33226f28b4c43119f65024a2f945513c2372498c847109ee1ba437585170a36015430c801909d601d434086790bb608b421e94330f7212d42438eef27e64e64661815b22d1517ea2a945d88e2513aa2dc9c328b326c43ed9457971a35aaa2ac9e11b9213dc24e9453243a006400a851713621cac368898d16ee2eb44ea87db21d21ba4377802121c6510e11f8b60a813122467d53d3a8123f1c40c89f318ae1f749e954338fca1f3a67dc431288627846e4847109ee33ec25394552866512c9fa83f70dd21bbca0a8353140151564f086810cfe186430d8fae99f72784a2984f714b233eaa29c6af0cf24b9e30c861b011933ee9738681003200542ff89c713621a5c67d8d6a94b3006400a8a590a3151465888b071d622c8aa27c4f727e9512658e8b6716414ee69dc8b24a887023c4f0843128821a04a19867908e213dca218495091e5124a16c6ef2859512623884f7289151361088288a89702fca065449a7c6106c9dcd3b91645511e27587cea88b33f4a13c7db139e3184a134cfd961e180467e5443811e0c2c18c809326321ee441386baa883186430d808aa85750aca1e543f9f762022a1ecb11160e3f1493e543b9b0e2c82a19c5170a36007452c53198aa216ac28d53178a8e139428b4431a86610c498c9435262d50e611482f0a5471ba43dc85ab0a2948be9179263080a4a8aa19c431263250d4a198016a86f2b1c5818ae923ca2aca965c10d259550d60ee81d519ed50cea1986cb283d50ce04793190c26007c00d938d03125034a18c073285f501c28a54258566083aa0cc49f0942005a98cd3190862007c27b89e10a2e5094a0c542da84650ae40c942993e63b24a13cfbb0da150960ee9316a83336ec1b084710cfe19e40c2843f0f92005c63b849f0932083c10894190dde1ba4a1186d5131a2f846c3906b1635508e5658b1f16462bb47e3823f131a2eb45b0542180c2400457c541f86320c4438d541da83a20644f98c5720022b240178af8a83b2b2c5928add07ba2b2c59282db15d94c66218801f0a3227846e480730036062433f93190d75506e36a898d16ee2f844f38c4516224b8458f541984764f8e9f18b24a81326345bb8be113aa20643ee8b249b9307740ea867e886310c46e494090aa6))) (q (q (ReplayFast.packedGroup 6 0x4cbaa70d4e5085d476624f91d929ba2e542e78018a9470edc7248827132210c42d884f70a361ba434291e69c9353ac21885b11322507c1db84150d0a11c428c85150c264bd437782b1091a53843e586cb2946161c339844b089e491c724849b09324d5c00a91989c93392491754a38e3a0c64a5185db19460232a75c4310b622644a0f868509ee479aa72c35529c9507e3748514a6b70c4418582f0a65f1864341843f08660bc43d8932e93230edc4c8882726b639bca75482789d6139c30c871f283e2cb421f868303ba209aa75c43126b61a1427b9449a93651245868b6716155126a4d929b2891537624f86af00314d6e4c884eb09ce0edc218935b25ea4ed41db8471091a513a9dac2b10e3d4d6e1db899109ce139498c91d909d61864a6e93b50d054cbe99782f126b61e84a71c5dd00314ed621e93b4a9bb0edc4c884e709ca4c648ec84eb09ee0774a6e941f165a1dc400c54dd88e24fd28ecc49f0942006435787750bb9264621894e329ba16c44c894e910864bd431b91d9076e11c427b85150aae122c243846306664fd415894e105e21f2c141844b09aa4e640b08a069b9b373459154e98dda1452a52c1dd29492646379843129c6537497a8637076e16c423884f70912122c2438463066e26441aa8a5904220b7c114844b030e539e11d89c29323539c158899122d1539e9f19001139e31849fc54e586c208baa5cc7cb0d9652e278ec6af0ef23c7252cc35514b1538e5d18430a9c3507c158871b0e3e161c3c154df83b2420aa6ec48d076d10be21d842f05e1536e0308adf157a2b3c57791e51551536633687190bb61e0a8ecc63123b1535e3eb94cca9ab1f4441e8c66a9a72be47388adaa9a30d947598c290029529e30c94a6a99f30244e34e559caa271a16dc3d705b553363e786b706b20222742c7d51d09529e00e8589294d52f63ed89cf183a51cea5e9473100d531e3ed8b24a97f2c2c8358b10a97b39c456c8e7d15ad525e4b18c57292d52d60da81b7073552ae04894aaa9530fb4a365493963a2c14590936d1e623c3aa48c10d1551500ea018ad8a83b06d435653c986a64f229aac20f011547e65788b11000e2b4a76bd2d9218a001c9ab4cfb87de0e52604cc091b9d30c61f7946c876f10c467d8c3103ba19b4a4983b7165a209e2ed8018876f33ec2188c310cda524c0ee8ed725ea264431b866f0cd616c427b85150aae154441391f90d76129c7d785db29621c740678a1d05ba0edc1de9489051250528fcc1dd0d0a1abca54482783ba264437486ed104e1aec25394b12812532a413c827105e44da76bc5b117464a0c00f8dd5003130c667d84310b6244ac27b8d070aa6155c2a893550c261a9431b92f50a1a524476b8c3123f21bbca0e8091011e07640ea94a3211a022406783592829507697a8613094e0c64a0f908d0f8652fc207902d097218ba8fcc68508e252f44e68be1139e307440c8d67164530c6a0e8c310dde1f4ca5a8319294626442c394b107ee47e434190a7078d52d63e98f1d26a65052a0ec091011e52d43c1908c9863210c342941d0e9e0c644c894c3002a161c379868306660fcc853816119f213541758289046a30c4a5ec7db2941264615780170d962642a0ec68508e23c7484694c718ee0c2ca0f949301161f2c33986f3019e0edc144821127d2106ca504ed7a5ea184c23886e90dda3b5c3eb94cd0ee6129c0ea86830e2252f4a0e54cda5ea184c846913727e612e40b294bf011228a4a65c06115f251ac11d54bfa97e129a76bced70ee61dc424892d9002e0184a64c35328113b5e78e908d296a123c89b93f325b212bc76b8060a96b07640ea808906be033aa48c43119f6341c9aa850d25ea15442d8912b0d0a13dca488497092a52d43bc801729515316a638779002e5312a63cf1d211a531600a94c39386530674d8020a97f507ca49808b02421f2c33980cea97b290435b8088a973033c04454b59e3a4234a54c015296952462188cfb1a0e15442d8876f165a146497a945d907e44da6c4ce0718ae1f7457c8ac91b122baa683c5b12972146a67dc4310d0a13dc67d86370c624bd4a54949103ba517435d80930b9a176c25394b707ee2f5425794bd0a1a1bbca5883971a0d52f627b93d6a9774cb41cb535b86324d6aa48d4a9086233ec97a86370b621a1423884f728ba52ec28686e90dde341c201932d14520e741cb822906a65242683c06115ea1cac683545da9525172a5dc4310b6233eca5cc6132076145400e94a6a96f210489b54ab8126129aa54c4310b621a1427b94a903ba1abca1794ab092a006400a80170a2a1ba4a5aced5004152ae357882f104e0774a5594b39bde516600c8017002a5162a55c30b0f7252baa54ccfb0c2610c4a54801d09ce529aa54ccfb0c26529421892f50d4a16c427b85150aa21254a5494ab0fa220f441885d50d0638940c454b186ba0d7c04654ab8d0a52aca57d4a1295b334c7dd8e5ca95720fc3ba9136a95352945f38015294f320434154a5812207545f38682a9433b54590549b932a2ddc5ff89d5292f1f6c6e78b0e99f710c42d8851b17462784342847109ee33ec9fa86e923cd4d564f08ba3003a320430c8682a3cf3eec6834cfb803a320430c868303ba1abc24a8018990306ac0ea818894b3491c1cd4431a94a525ca1a8a591902526ca468cfb0862) (ReplayFast.packedGroup 6 0xedc27b8de90d0a1a9431b92f502ba1f1ca8194a129fb53f43ed5503845651e2a7ec9cf183a53f2a80c2191c3e3fb2a7ece9b298b2bdc7388ad8898f1dec155871a82bb3c7441c877b02ba1b2c38886832946060c044415d906a0ccc41c877b29423c743e794c502ba53f40449375018e032c12b81df098e0a24103c21104750576199820b044a081c0ae82f0a6eb0d7c9ba54fda106395c00b806d29a15316a6694c49e8f1cd411b4de9a24a19f433c8ceb07ca1bc42a98f630a22155c1db863b29324fb43be80bf03961c543888089044a37a43e3881f041e09f47a34de983a6072ca668de914bd44961f284f7224a50c63099444945b50c451654d7966208daa2acaf5046e2b5aa18c24f07860f2c1fc9430a71720e47668678a24b0f9427b938b224a5154853547f84560e52a04cd8715d14cbe19684cca24b4cbc27b91250d2e52ba9e9cd8716194cbe27b932f27171a14a57532f99fa51544134cfd9f7613dc6918cfca14f4cbc9c694f10c753b362ea8be69b130b841cd4ceb87ca1bca413d32f271a18ec358944a87cb209c1db84f707ca1f242ff87cd0c26186c28c851713c201d437687190e3e3eb496d876f0f421dc4100931b2996399467584d303d63c32675c74f079a0fac6758af9157a51fc56f4ceb8e9e318c5198a6b15362bac58783471d99327e6c489f287cb209c1db84f7214e4e2c2d88ba30c6e4bd4a74833729964cb41f28c9f0f3e134467584cd039652e41f594d6993f532c846808906b25224a048211193d0f962d8932d17464bd419b94e9104e0edc1f2879f09a213342008a0687cb16c49968ba325ea18dc27b908d27a6161c33983e50e360bc43e5821128124fc409080cf29cd0f9699682ab05be00549ab92d928f20e749e489c312f20cf41e683e513894f4e7fd871d1faa2874a3c538ba14e209c27b938b043616044f0903b29d2154c9e987a10e2a532c31d80f901e24cb403b943901114f4e413938b043640ec2a9858129d2278485384f70c76532c07c80f127a54e2e8538827271653a4376807300ea16949f186811f7a006c98094fba9f61c729f4c4550855327e9f4823b15f22bac36a8c9f19654e2e8538827076e53f43a7877326021dc472b938b002e4d5c4bc89c318c60f341eb83c1243953f641386f70aa6429ca7e94990c76505c2c386baa9ff1b2c98d871aa9fb14644f080750cf21c6438e86cb29f751bc15d54f98d960abc38f54f782f2060c9e9d3d300ed53be0e9818307960814044547f847e472aa2ec077057603bc04554178cf253c434050a7904e1dbc85385b117464bd428a855128b9429e413876f076e2d0c8538551107e20dc41991370f721ac43e183310e36005c15d53ed8cfa52643be80bf27a742340445163a8960e6a853c8270ede40ec28a871900e601d43e1883f25a9347e1228b5f21e926467799162904f0edc27b8827132217fc3e287cd0c26186c5d185190a2e27843768073214e4f4c68f93e0a7bf0f141e1804104a2420a68fcfaf27da505c1e283c3046a0eec9ef80d128fe2c743958d1ea14f19fc85393e127da303ca7754f588ee2b8a766c4771d9953c60eb944aa84314a432253d3a9de2bec5928fc71f8a2b2c5768347131a08fc1eb9123175a2d3c978ca4d0dc54b9657c8b1d15d61cac9e28cb2a1274f4c3ee89cf18c253b2516c015212635741e54991a9e2209c1db84f729ea154c2ab86ed13222f34978851127c228b4a7b94210fba03dc1e692e5145205841ab8040a5e313dc5e68ba30a3227849f080730d0228b4a7b8fbd214e1f7405f83cd02c1264627b94f90a2253eca0b94ff13224bc49f65417a82e2be41f58060a82f505ca7e54ff89ee26449f68a291f5e3e941e081ff073218dc07c8fbd271953f61e687dd139a2f8440a83eb248553ee27b93e0a9f32e8c28c89e10d0201cc7de90a703ae006c35d809304a60f041f593eca9eb13dc28a93e10b1e53d25e6cbcd145a53dc7f587dca9ef273c4e68c6117c253b440c54f5a8d21f6c4e789d5139a315c6308ccf17c2151440c823b0da200a416b8d6b14c62bd464e8f17207d53b6a75847729d953c641393e30dda13dc7b194f1265e1a14a7794f2941305945148a08a9df53bc51654f3963e3f1c5988d18a9e34f8c7b1851109ee26449f6932d07d64cbc31b8396979b2c945768fc7156e2ddc1ec8bcca9df1f6c4e789d5139a31845c18be1249a32cca7554ed9ad62bd2a75cfe70da14f8e81d85150b6219e2724d0a71a8928b657c8aeb08ee4f8a413c3b709ee209c3e29201285a1ddc41f8832904f209c2a88e49076e13dc41f8a2d285a1ddca58c3310f7150b635786b1296528b641f86ed0aae3d8c90088370a221f1c3bb87750f424cbc5f386a50c6e1a0c9cc942d2946072c2698a2d0825528e00a8188a85b4cb49f88cf909a14cbe33c949901222f9a724c3b70faa480435886af1c921ebe366820d002e08243bb88330f5e0c6a724c7d509ee1f3c4c8d4b106ba0d7c4e1808b01125162413d03b0a2a145c37b80730b5616c496e93eb220e19e40c480150eee0cbc3dc843190423892217c7550ebe2c6a1dbc3b71c92209c218868509ee479c1db89911c9210c4a5192f50c6e007c3758463085e539411791d988060e5a217c43129464bd41db89911c92186441394a509ce13948ec83370d4a007c00e842f285a)) (q (ReplayFast.packedGroup 6 0x58e853815d0a2e1ba4377941502ba145c37786e90aae154c28c807313c22e8c85383b702c61f0c3e486790d0253ec7128fbc82c713dc03a807313c24edc201947d2ad6058c1cb8395282e084411682010bfe1c7ca088fbb2246506c1a38ae882c7113c0b18fbb085e20244f289df1d92380c5f094eb167e49320b1c4032a7233ac38f87c50c3628740b18f0ca8fb2c8c4508b10a76f100c4f084f7185a1f4c1a991532a8e08d495a947d072a3ed42278719279a50fc4f289df1d924edaabdc7c70fda0e62abbcab91c222b32ab8c613282e4e345f390c98122512a0b1c403182e130c317954702c5429e1db815d0fa213dcab8957b2afa154c3778ec5107a0f3420183f7106a20cc35886af214e1a1497a866d219243ce8798acea19355dc56390c915b155de6b389e51d9223e49fc877b29f200548628a4512f1429e41a86af0d6220cc30990a70c7655dca0b87110f9d55f630987d1207614549f180730b624b7435886af282e3ef4a51863b1c4a1dec3f88832aaf7184c3e886e9283e20ec900903b00e64b7441986b10d5e1ddca51557986a60fc4a3687cf04062802ab9caef2ae62bdaa1bd43715b155de309863b282e0304a7783650ef6005aabac35d06be0082ab9caa915be4b2c57a5571876e05743e885190a2e01cc03a85530dd21bbc41e8c67106a20cc9cb86b1237e1334268840f03dd55be3008ede97e32bbc5788bf115ed55b61cd8395081203f2ab5c7cd0d02086c75955698eb209e2ab3d0cb244555961ee8c62aac73f7c672556186ae0d644e15043821a410a85cc6012171553657d8acb15da55141a3823f2a9a22eaaafc3c3028a0f2aa41d4831cc9555e33f95570311520eaae87db163a2c14a418b0eaabb273c4e68bef17c22054aadc75f2ab3478458555578c3619e2aaacd5d21060f027e1cc7f1f85554e3938790aa874cb40524fc39f86550c57a555195ee001c56c554f818a0102aa6cb83191d552e3e2821aaa931a5c5784e65aa8a3992aa3c1db03a619faaa2c60116215456a8a8814aa87364457b477f8efe4312142d1d3050a1342904c5872411550619482f0a6ab4c6c9aa553f8082010c03652078b0e481aa9ec35307da0e52a9dc2e708dd54e638c95219f6a19e29aac71b1cae4d543c151fd8f9a1f149ef91fd2a4154de72b83c0aa6b19f434086af17cd54ce0e28174aa431f343e283cb1aba548402142ff885610a417f82a2aa6305e403b4bf18bd6149c8f08bf10a7954be8f08ad2aa5b1ac404883b724021f14883867d0b4a2f9c3b794f6aa5700540be84c700ed54a65708ae91a762b9aa93c76f106d2f5e5eb8a12988f2b842f58c4692d706a44b5552590461342a91cd1b15c1311e6238ae0a77b43a400b93bd138d54863e687c504a20f2aa8fc3471dd1547668d8afcaa371f347ee9440942b06cc50a486790ce1f6aa8cc0ed28f1545e038817d01160aea735ce6b0cf1541626684d1081633e2a77cbe71d9a1abc41b4223a6a2088aa61ccd903423292a5cc34715d544965888aed23d22ada1f2c0bd008105761f283b709ee44940ae87c90c26186c5d185190a2e278403980750aa6155c38c871f19d64b6ca5c8091143a0a5430d86130f9a1f14379878329861ac433f81670396074ca77950501fe03f41ff8162aa0b5414a87c3ff073152e60c4931b0bb619fa675c71906261c7a103c3d307be2a9a0aed12507ca0edc27b8ceb0de20574103943b29f61444a8b8091011e076c0e881d70f0654647d794b92a361f0c3e587db1a8a543aa8dc8430e360b8416e84d0a973023c03b82bb01de52e438d55198d96423438d8d8f04161f3c03687d6aa2f0f9489286f10aa6057410394fb1f6a1aec04985870e321c743e586cb143a0aec17095170c6e505aa8bd43b0c760e6ca89550f939e2734a878c6117c23734a8ac75515d232cc57b550f939e27346308be1102a37328ccc015002e46649ab55038556543c04554fb974614644f0807300ea1a0410d8fbd00363ed4a7d51db8e3a024c15d4207a24a33ac1f286f10aa6151c0ae86b10aa23c741db84f7040e5454a8187cb23b64bd4263950999c628b28edc4f707ca449467586f10aa605742a385511e3a0edc10395150a221ac431d91db2a1154563588af91bde2c84a50877b0e6a1a14a7f86d10c76270c5bb80f113ce542e11b8adaaa070f948928ceb0de20edc2a9815d0a8e154478e82070a221ac4a81950b2a271a14a7e55118ef63feaa85c3e5224a33ac37885530a8e154478e815d0d620edc10385112a0613dc31d950981a2542403b950b19a5543e125820eaa170edc27b8c6118ca28b43bd83270556131c18d8275049e0bc44c8844f2a16543639a915caa172ba456c83d306fd28b600a8a2caa1303bc3ed89cf18c228b43bd9507a9fe022aa81c4f723b618dca8192f4a3b718ec07880f900ee1f6c4e78c61145a1dec846808a945b005c8ed42078d6213dc5d1851913c201cc03a8681282e059c7de8eb32946006c3bd92db0e3a1f0c14a8a2d2986081ca82c9910fb6273c48b8c6129fa1b4485588050855081e1ff82070731530e5878697294105761f2912519d605743788f630a22154c6f486850c6e4bd4a82950306ae0d64a615505a9fa50ea9f6c225041d3ede20581609bd319e42c3863b29323edc9f6415d87ca449467586f11ec614442a885470aae) (q (ReplayFast.packedGroup 6 0x11141b092c51386022c5e8c8a117a228b298cc30902ba03fc99382b1076e1bcc2318445194e53943d082f09ebf092c18d4309a6320c24a7581f109ee3d7c37693e127ea51a43ed94b12acf1f6c4e789d5139a275c6308ccf17c226242a288150da208ec6b583050e8220140148a632ace2c02abdc7db2963273c4ea89cd18ae307466788d710121514395874114c628ac5808f1f115e346c87a80b716bd4e2e6bf8b1e9ebf0c243a4815d01fe3d7c83a868102fe53ac1b083b709ee1bdc9e7938b088a0ab403b851127d755749ee87db13ca2c749708b0ea71741d434093cf02fe13dc23180770a22113caae87db2a5d3d7e0ae94eb06c203fc1db8f5ea6331bc4184815d29d603fc1db931920ea1a040bf836109ee4c44a1f844f088a0ab403b851128894c464f289df1d922f847e38551885e2052184d4eb01fe05741db9535030a4c4418486ed20764fac00b87770566092c197831a86134c44a7586f70aa20c2427b942d24ef1ddc41f94b0861305741b080ff076e4e2c98b87c3055a49dc184531182ba03fca7583b70de20d84a9a818526321abc00b82b3088a05fc67e8511262154be6bf8b1caa5b45bca1f54eb81fe05743a483b727de41d470789c312fe26c4450958702ba03fc9f790751c1e022c27b942ca6330d847afcf5f262d0c260ae80ff06c21f3ca9693190d5e2084a178308a6330d8433c931717ce0ab40499400a62f19e433e85a51fbb05fc03b4c3588c61112450c04100860f341e983c113891d4e0c2844c8d532c7456b8ac515ce087c4fd46059b221d4c61a40ff82ba10543a483b70f921f143e686130c36181428b89e10dd21bbc07f8dbb19d625fc0218041006a25340468089004225e41e5825d243903fe30986051142146403a87490a2e1bbc11986e90aa64c5c4f093190c361f342ff815d076e13dc7dd946101fe3f7422381850d513f76227880917aa279476489631fba22f207fc4f70c26181428b86e91142186ca308fbb0e92146403a86ef046601cc07f85570aa64c5c4f093190f9a1f140ae83b70fe653ac0c29547088e0f142279423101254362178e40a9d7186c30987cd0f8a17fc354844f098620240b289e5023a3b244b188bd078a3f76a75833f2a5d228630286130a2e1bbc374851900ea1d241db84f70466184c30d87cd0f8a1f247ee88a08d531f343e484471eaa19d435494249fbb20f47ee4e778e4e39dc7c54fdd906a21f43578fdd0f0153ee4e1897f27ca25e2a18c2750635181630985170a32163c4f0861b02ba13dca1886ed29f636ec30254fba862184c3a485170dda17fc27b860727f226344ca8bc717fe5564a97836f1afd50c6309931713c24c6430d87c902ba13dca1894fb288950c630989e10c361f2427b94311b7633ac78e9581138550c627b9430a9cf1a5c5865477931e1c0aa2dc447089a0b8494ac46500ed3dbe03b8f5f88c64c0a3d7c2b908991d260ae83b706aa1d243d785b10c6e4bd49238f6f14b11ebe3a4861302ba0d541db84f728b61ebc2a986350fe21fdc3f5903b0a2a4f8c1cc87cf1c1e01d4101822d13163ebc375887d0042149c3a787351dd51ebe3a486130c7603c40ae945b076e539c81d93e30f5e3ebca2d815d0e92184c93183b70c76539c9f180f91fbe3d7c1018eeea2bb2a4c5318b0114562ac4562929528ed3d7e1aa87cf28661fb47af47af8c26086c31d80f124c60d543e886af0f9e55ec3d7898b12fa1b344e285271fda25b44b88c61170654346ba80210dd64bfa3d7c7d106aa36ec10687af088a3eec227915d16ee279ca1f54e781e203e41aa851129ce491c03b87d1088a1f3c15682b10d99539e1aa85110dd2491c03b930328c1516e0ae874909ee516c2a986352076383ca73558b86aa11849f854e786aa1bdcac58211044e539aac5d50f0ded562663189bca8b705743a4861309ee0edc931863b01f203c4a2d85a525ba33e428886f72b1211845e2545b86aa491c03b8445055a0ac4a2d558986aa13dc37885112b0a491c9818076ab0f36ac4de474997461d226d7cdaf00411d260ae83b713c2383c27b85190a2e01cc3a486e9114211841aa8445040255b2abfc697161522864e388a100414ef660e943e8e93057428b83b713c2561c37687489aff35fc6b547499c1e146403a80732afe4eea184c017284a3f7418487b88c0f1b5411d949b0d2e2c3a302c9c3138e25e40458035129a023404487db0d2e4ef44e7823b0c0a181c5f78c1d0e9218b40cf880aab0f1464039815d13c2383c27b86f32b0e5612280c24b0a01561e1138e0f277556164e1958381160234ac0c0892a1155fe1aa822d0402471aabecd3f118555ee61683f12a8e4f7aa12d425002d4eee1aa8461277554a63b7939ea9f736ec04691db8e3233ac3c14de9aa522baa0b1d547023905760ae81630c26429c6f486e9283e40ec03980750b62506c3f586790d02086c7de86bb00363894049877128f93ece0498fb29bd305740b190a71bd240ec28a807300ea16c4309941b0fd619e4340821b1f6a3ef435d801b23b63892a3ec2bb0e39506e30994170c7537a6853815d0dde50540b1851102ba1bbc8538403265a28a46f4863725ea0e741149460a76f1f1c3f6957b05d60e5a6f4c55302c6184c31d957102c614442a986130c7603e403b80f1214e37a47d78fb5211949365ba8e271205) (ReplayFast.packedGroup 6 0x2104989833724d61fb426646f9942a49aa142c01109ce186414286788c0f0ce41f984ca858328848b142858c0e004427584e7076e08cc1428e6f0c32139c10d86af0032007c00e86811f7a01c416081a514423be467e850d0df13be6729832d2a491b8657186e1155939be14286af285e004430c84e704362f3693b8018850b004427386190d02181c10d83b7179a00747de81a514421bcc4218284979b13dc1db80110c0e1864273821b09d608cc340801d14423ef40d291d31cde1bb4a6583eb08022f32737c6f70672132c1e683f327c2424c9724e53865a132c13e831a9c3b2b4c10f8ac097633bec58046078022139c27582330c0e39bc67e460780221864273868102fe13ac1198bb104361abc00c942f076e13ac27b8e530c0e084470e850b208a2c745828ef9161d41163ed9457208938763bb807705520cac3dc8e1d05e1394e3bb84eb0a1a143c37b8077064e1ee47298e1d904210dc3e74bd1855255025d8cbb10022139c275823309ee50ec66889f30aa24ee25d8c01109ce13ac11986190d0205fc5d884612626142c70e4bb1876e13dc5e893e106aa111414a84f717622c746b5872b0ebe26344d2870297630d5422284f72136142c5d8509b86aa13dc03b82df21361434aae87daa137550c37b4bd197a21bb470e504596022d3477dc9d316153be6395927c9ca70aa4a1882f09c3b13dc9f09469289e1f6c4e789cd2ace31845f0957b102a1b5410c924297a313dc37b93cf0a1a4faa5d8c50f290527ee2e685db0f710c2698982f08467186410d920919d6006207fcad9161a539c574918d1565004618480ff09ee00444fd844f046619e42d2941f1f7654b22f0cb1f16022c6c2178e52846705744fd80ff002241d410d8309076e178411986af002e2e3c7dd844f09ee54b25c7c7d110763bf2119c9fb0022113c27b82330a2f4e2c2178815277a27c2119c011076e05743a480ff061227ec22785e120ea1a0421c8437043613dc37486eb283e145c9c580750466210435d8093171e1f0c81693fb13ca2024395915c971f3abc9e345e1a0ea383c27b89b1011a2ec483a85e1171d27ee008830901fe05743a483b713f64fbc98b8361260527ee27b90751c1e086c4fd86af17a20d84822801697a326c45d8cbb101161e0477c4bb18dd220ec4c5887d0e56149c3a78eea93f741d4340817f09ee27ec5c78361088a0ab403b8fbb27ae1bbc2889311100e539c9fc898d132a2f845ff93c2971f41d470e49fba0ea086c27b86e90dd6507c28b858f0bc20d8422282b3041a005c75787cf0b721fac31d80d113f62b745688ad72486478a4fdcb8f27f627ec4f98d6115892e3e54f8a3714de2c7ca79938b27ee4a04576869d08b604443b188c293f74fec4f988150ebe087c5808ae70a4e2ec22f0c6eb1c1e1b344d889bd12f23abc9ed89c480230c2407f815d076e00442f08b7b0cf219f49938b8f030a0bac4fd87d1106a20e4388943293f71694a0f858713f61b2c9aa49fb8b4a507ca3045e1876e057489d85e10022113c27b89fb27ea008439a90fb0da127ee1db815d227638740ae85a526251786008830901fe0574374903b0d0210e438e876f0bc1004618480ff02ba0edc7b2801113f62dec993808b011a0ac42228ca71df61e0a4fdc011076e05747b2830901fe1d244fd87d127ea00844bf909b0d022f443e584450e263be284dc94d006a105433b903b088e321c377924104ba25e24fdc011076e05747b289fb1c3b383ca304bd18e3e11043e749fb8cee111c1b1946080230edc0ae8f65061217843e8883b00211786184815d0dd240ec70786eb12f213dc3a4897f043e1b544cb8865131a2f84046808b0082010c07f821b283e01d403983b7137a387440a87c30f961d3c1e589c5047e0f3c4208267063a4a8a184c30901fe05743a483b709ee4c6489d85e113f6426c75b8e0f0436270c4bf808b011a2f4284dc4f72b02169489d909b27ea56124fdc5e1076e05741849319227613dc4fd8e0f2b0927ee18485e1076e057498c913b09ee19dc22383632b0917861db815d06124c6489d80ff0e9217844fd94e90b4a383c34089c312fe10e4450871d0e9e1dbcac449fb8bc20edc0ae8309263244ec07f874913f544ee6dd86770f5d27ee227913b0f861f2c75b8e0f138625fc021804112f20f2c10f89fb13893ade3e586771d6d44eeac085a522761dbc94a871a8bc30c2407f815d0e920edc27b8f6525fe53a4376807300ea1694707821b138625fc021804112562534045898b011a22843ee89d5139a333c5f088d71c3a1f0c3e583cb138a149c78f88af17b614f42f08b889c3b54a49cf8e1d26ad3d961b08f64a5ff4c64184815d0e920edc27b94b10f96111422389010e2e061c97f89c327ca25faa58d319061203fc0ae8749076e53ac3b787190cee20fc5b7509bab0219dc3d792091eae113415882b700ee06cc84d94b12919426e4e1909b12fd3d5e1b1843501163d5a84dc021137a228484d54eba9d619dc223956586c63ebaa75ce0f04361c6497f89c312fe26f43a79564a27753ac1b1835b086a270c4de8fff22761c6aa75d5810cee53aaac0c68108721c7a3d7c3610f5d53ae226929585624a52a58c1db019d4fd63588363030e259ca465319861203fc0ae8749076e13dc5bd86790cfa4c9c2d28587030a0ac498c94e908c6))))) (q (q (q (ReplayFast.packedGroup 6 0x43a600a90e8a40f0d6c92046fd8ee61bf28f3c5870ee21c628f1c48726dd2f3634292f510161b041628bcca37f116c40551b9890e0f0289fc6390c7e03dc32d512ba2ca4bd285bc27911d20c92853c2eb25e922061a18239110141162c180189f5b01d485b4f57914e112c18882bc9df3061c5a04e6f92fe27144e1897907ae4ea2732cd9b1639377e2018a008a33186400c81850d050a1610886d482bb2b246ef8ada8023057400885b10a3218641428f628fef06ac3414749a27e01da28dc5eb15f90ede560823f15c5057614283b70a36057441e902a8cd708ac1cc415d850a004433586a50c261a1427b874902ba007427384eb0a1a1a0c0c4809123b63be23a4c0110cd61a141db84f723ce4bd43fb82b116b919ae28d8285002216c4a0f801d0dd240ec97a86a50c260edc341866b0e920624048808f285e1e14a5b474990820cdc98984d1099a103c67c466b8a361ba481d8613050a1a0c00885b124fe507c97a83b7165a2d7467587710f420b8400c81cb0fe5146e00885b10d0a0edc27b851b0de214340ae94af25ea39943e586cb22ca061cac2451b8cd6004497a86370d4a184c1428685076e48043e3851b003a139c28686830dee1d240c481cb1cde3d5c115950e9eaf1bdc19a84f7107e13442278d37237d39be3b78b2c8e930edc142866b002216c4895851b09ce4bd428686f72402184c34187c70e91399697a82b1276a19cc87d466b80221a141db84f70cd61bc4286815d0fee52ba67ec24b27d91fde97a87f70f961b2c8b2818728c11fde9da82b10ce6161c41391651eae11223a4c185066a4c4ca8284450f5a1e7c15494e28cd7004497a8613050a1a141db84f70a36139c275850d0d061bdc33594f328d21f6c4e68be11cde2062335c33716ba3eb417095048a37004497a86a50b620edc27b815d0e9253a4989822f0a36111c2228187055a53ea28dd4e506c20d8c5e8808d011251644e1422fa6260ac47b2822f06130cdc18442c3958e2ba411f93cc80672b1c57b8ad91566087c1ed8032850b33f41db8285058600442d8866b0d5a01c40d881b70fee146a335c2c319fa004497a8631050a1ac435783b70fa219bc33585b11cca429c00e801f09d614343e786f5208a101c762504586ca0fec7624e65882a45941aa835b104e0d8c732850d0dde4b144e28035129a25e412e80209ccb145489d801899fb0b0c14280110b620edc7d98cfd0a324a0c28d86ad003e1bbc03894d9057a3ec48f147f389a21fcc2654cfd80224bd467e850d05861a1427b8fb51cca3be69ea85e1085e1cb267ec0110cde0edc67e4e65802219b4596871d0562057267ec15d104e55948b242c3850a00442d883b7283e0b0c41d8cfc8587004414285b10dd2146c97a86370d4a18c4a0f801f0dd619bc1db84f71f66399477c82c3208a4edc7615045845e018419b82f1089e411277cd23b10824c4c816935e9ccb004414285b10dd2146c97a927f283e19b41db8b2d16ba481c7d687a105c2421435d46e589a246e426642859df21b94008868509ee0a14a244bcd8382488a142c0111df21b9414286851cca1abc358942f1799399627b8e65293635acaae93aca37f2b6c57c84552a5d3be6142850d1df21bc289dc2a921f74c4c2244ef98dca13dc77c86af285a50bc93b4ef9850a004428686e50d0a13dca278e6fa7c251a4ab38d368dcb0a1427580110cda13dc596920719d61d3c00c86e50d621a147328815292e27ca372c285002219b42758ceb240e006435891db050a004433684eb19d6481c00c8b5d25ea0b7417081d1076e3eb4268428580220edc0ae82850b62146433792f5104e45941b184f70dc9209e1b082ad08991b96045942d1f5d0a1600883b702ba1d24336868509ee44ec14287cb06c60d6c96292410e3e270c1e982b125ea533a142c66f089a0ac497a8ba28023004430c84e7050a19e228bc527068e4cf220cc65124c50a16372801109ce13ac11982850c3200741db8ef9083254d43588fbd144201c40d285170fef1bbc3e8883d09a246fc4194517aa6a3ef4039851b104e1fc43fb8e6e88333be4372801109ce13ac1198285076e3ecc27b90fb23c61bbca28842f0aa2492c28b8bf10bc250ac4f88419131e2e728f1c01f23c61f4c12992bb2829490e3e992baa33b08acaa1509b86aa1f3a77cc01109ce1864340817f04361b942758233050a0edc27b919d0d5e20f443e801921261d3c1868ef921361bbc0999505089e180443085271afe2c0284dc01f21353be641e887d0626143428780650dea4c4c67c8ef8a33b0044273861904361b942758233050a0edca37919ca4131a5c571519d89ee467437793d6a33b007c8f1835b0fa60fdc8ce51e389ee508c27b94290aa143ee27b850d27ad426e1178bd10a161bd2849c35508c2100c77dc445060e13325e8d31317a201da67ec7d11df51b9600884e719fa0a1430c801d076e1b9277dc6af0d6220cc3bb80188dcb1ba44208efb0a3601cc37250459afe2bd277dd41b0fee1a04737c96b1f7933f614286e90022139c275823319fa186410d8e6f0dd6007c28d8075045a13dc777943d27f627cc40a93f9132a2ffcaad4cfd80220a1430c84e7043639bc340817f0a1e01dc67e87f10d760cdc4fd4cfd8022139c30c868102fe143c142801d076e33f431d4e6f8d5e2e3c00c4cfd80ee) (ReplayFast.packedGroup 6 0x6148b2935ea6b33fd44e186c926b1455e03c91d315b62b2454d8a6b14661bdc29a8787161e1a5cac894e12b32258c44d8e0329f6180494b908b0c8a42ec8ab8819038e387a7fac6cb06c23fd2accc98513ca27cc7ce8c9d102a018c5b2876b12ba565e59a85ed2acf480c36153af86c649aa8e9c07900222b2454d8a6b14661bdc29a8787275e5624a0f8ab52ace2be48e989f313e227dc7648e03183a262485994fb220a3c94852853b80c62d944ae853a9e4b1da4792453b8a762cd28e9d32d103232cc2388aeb06a60fac7f791d3072e07bc0e6940f011e094c1e05567ab120d5492394e32b2a161c3b89567293d564e8618508a75f01e456486f7161e4ebc57c94e1153628cc29a8787252e3274ac88697153629ac519881510321dac65089e513d23b244c49564a9c342cc3a094e0a75f0d5423093af29c62d0422285812b26061415b86c923ce00629d7cb0f153628cc3c38471275d5656244848b21d1564e6dd81871385564639f948f29c32cc46bc5329a5ea4ca2a57c2af287101e637b8079295e5624a70874511ee1bdca03806125ea1c8c9d48acf1d5a2af29d4c17f08ca4d849d45407a5ea184c94a80f9280d53863c386f700f252bcac4801129c256440308abd262608bc4f98c572002121c1ad90a0845f205440c874f08e208baac8ca77148e283c29a87db139e27544e689d718ae3c5c7c68b8317c2262469f8c9d29b20b14ac7d29500ed53863c3958f0ded08beac49313214253841178f650f960d8c99487190b123ebaac7c5350fb6273c4ea8c61170615dca5b94fb13ae262481889cf18c242cc7c689cd17c232744eb898918ae3c5ca6c558d8d0a4bd440582b1089e329aac4c7430b0217d428886a30b6d561e1a78e1ea9c34c4c97a9567045e0cdca70540d99ee470ca1890c129ee5032ab3d2f50562559c38e5581802a438aabdc5bd0db9559e339844aaacb1b0435f920304f225642f685070b361b42aaec5812ab717d42db54af8dee14d43c394af141e291c53b8ac10fb6273c4ea89cd13ae315c78b8c1d1f1a2e0c5f089891af234fc64e874129b152bea578e159c2a40c2a57c6f70a6a1e1ca578a5b14461f6c4e789d5139a275c62b8c611f1a2e0c5f089891e2e42cca7d8c9d29b152c664e903f103152be3ed94af07ba52c2aa0c6c52a6b25642f654b1939a2f844ea8b83296e273c6308577296152be3ee8c63139e27544e687690ed631845c18be111ae15dca5b94aeaa5b02fc1cd5525a07e440e3509102a92b23dca4a54afa95e2062a71d24706aa4286223844502fe538a180d0a1102e0be418082669ae30854367862d194a067c6b8550f83361b1a4eec6c913b953ee11e94f38ed61b7aa75c5a10da153a69968353090e496422294e3856201da7c6cc1d18c21cfc7c686d0a96f00f401d86e2a5cb16042db529f88ba4a7a03cc6f70f0e01e47408ac5296e4b944e68be129c54b9656287dd079a0f5c1f08ae715620d4ca0f92e52301538e40a876b193a28ac5318a930a6a273c4eb8c5718c230744c490b31e2e5364852c69b214953660318b6512ba2cd42f692030d89533e27b8e170021532e16f8096a96f1f6c4e68be1161628ac5318a9306ce273ca58c9d718ae318460e8989291e526aa57d08b1b5a18040e380b50c8a0e9c0408e1f12520d34240549b9af21a5c78b904f25f6202aa4bc6a12376202aa47c5070e7e1b42829c81513e2263c60e89f31d921cb44a18d6b1ad22e6c2ce82d5034617048298df4a90751bc3e69280a8df318460e92b8a5cb4cb42d980109b570d1448240798dee14d46d5861f00f22a4c5158ad7158a3ab41ee87410e7e1f744e789cd18c2307446b93f91f3a427603190c3127a142203cc61f0a6a19743af8cd318c230744c793f9128615dc68c8d691736167416a81a31b4e24d449e894b00c601e46fa4dab9b562a4c5318a2b15ae2b1458583dd1d5a087c3ee87410e7e273c63093f909fe36b41a18345070a2d5a440c3dd0d2e3e7484e887710e6239442682a5110141963b490649b571d7c6d58cd30e56318460e898f27f2250c68c8d691c3a113c3818621052a3bc419e836f083a4b945675469843e250a6d5cfff1b554a064c78c1d1a324a045cd5457846e500aa28d3530789513e3af8af4a87b340411b543181e2430282acb1b20aa1e3a9fbc3cd27ee3faaa17c5690e0150ae4d589f4a85333444d45423820e387aa0fc64f16514fee08b8040a7ef03cc1ce4b298c262ca29fac7db139a2f84a8a53eb95a20f4c57053e595a60f4c57153db95de2bdc69d8af4a7af022404583eb2aa94a5630980f925294f5622a8341084d4f1e1ee83e115494f0e2c78076a7732af41eb8adea75b4c4c9b052bb88961c3c95d53a9a6264aec387858921f6112c66a847106c239ba95dce0f0d021f3430c844b088e0ae495d538b88c60b8c222536186b64d829b7c4cd09a207b4209535fa5ea33da9aac5271a361b8c30083b6a67b380c6ba53198d2e2bf2988d48d16f54c0e3bb833106354aae35792aaa5ff17c43dc52e5890e111266ac36319a94a8e30c92a2a57711c4a4752a38b1213d438c85d923b533066608816a52b4bd431f52838c3219f433c817f0afa01da940c68524ff15a433c526b830e2dec8b284470d064bd40db85a70d59492e30992f50c7e2d5431c4b3d967a0232920c4012661)) (q (ReplayFast.packedGroup 6 0x46be4d1890b0761464e1548444a2d72694a17505391ee1dcc7fd4de1a62612242684d9b98c231948d74cd9803603f25d4c3ff04560a22117cdf106c61f3a052c37319b101e632e80a5045e197403c86ed014a225429285271e3e1f6c08189cf13aa27346308ccf17062f8446b85771942366c3718819115e2e2411a847100da2b9a44aca1f150e2c043af881520a651d2290c7411b620b5440440a580f21bb405286130a4228cc5358a9b160a14945d48af90a4e21d444a89f313e23b2444d8e03183a245c5e694cf245232ac3258cb9220a44fc3b58b6515b62cd40e19404912b149c2928a9b14d628cc40c8cb308e22f34575896d1336464c32548758a4e1a1497a82c510ea27cc4f889f71136380c60e89891956192c40586c10ed606fc91148758a4e149440a8819196646f43b58bcd10ea25b44c1889520b61b0444781e5207d28161ae8a04979b318460e92292b652ea629080790dda2c142928a9b14d628cc0528613175227cc4f88ec91136380c60e94cf24523be45e6913f1956346c4578adb0ed618347ce8b5310e634f4426827903e206ec4e193111f662dea5e6c68525ea202c3a28335089e569a5d4c521014a184c03c86ed102a20643a78471179a061c1b193af22ca3ecc97a93111752076c6b6865b2b492f367fa861326b2270c3a288f70b124bd48b5452198fe378429080a500f21bb43ed89cf13aa275c5c18989179a275c4c49031139e318430994cf227e32744ea8b83296e273c6308577183a20647c695b3159e2d4c78f81c725752f36630881510320c142bb94b71799464e3718103046a01b25e6d031183a2f326f0cc7f1bc13be630985891b8e05fc35286809bc3029430980790dda205440c874f08e21f6c4e78c1d1bc22ea4732c6130dda0ce473295a50cb6102c98984cb02a64302732c7430b024b742db871d08721eb4a824de1a5ea1d14ac64ca1813e02646f04c738a4e3fb25d4c011207645ac47b452180f214843768aef150e295c50f8cd1130a27944f98cb9193a20648828ca10d36413a290c0790dda02943c3852115a21f6c4e789cd183a3e345f08b531f3a287c5438a57193a20543b587db18e6536245cc35b090e151698990a08a43184c376815d25ea14843a18011227d148697a94e3193e01dc21f92951cca0042052c6fb00f21bb432e80a5146629ac54d8b05161e14942a28adb0a4225b458789d3160914862828c61183a2ea4a478b53253e086469e8873129641b42ba8ef1068a213429088b88a8b2c3c3768b050a8a464c5878af90dda2c142928c61183a523c65c8ef9153629ac5198ca1103115163768b050a8a464e4b689d28a8b1bb4582850518c21b4439185451df3464c4f94545902a20643a784711df24d62052c0790dda0294a4d86fb296214942a28a5b1516288c5788ad30fb60d0422a89cf139a307463289171f1a2f847388cb91032444481f88df0342065c1c1952584320bfa2a2c5250a0a37143ed8029139e27544e68c6117de30747c68ccf17062f846938545296e20643a095b12a4a2b3aa58ca1f14ae2a1c5778afd15a21f6c4e789cd183a3e345f08cb9253e52c2a4dc6ed0f0e1f6c4e789d5139a275c62b8c6117062f844c485771a7e52dc64e90312b5a04cc5f08f8d183a2fbc63085051b8a349c16b95b1293556b6ad68afcab634a7c10c8d3d20da2f1cad7c3730c55029605283672b5e14943ed89cf13aa27344eb8c5718c230747c68b8317c226242bb94b7103240c4ad88af12b6732e465055b19f1a3074a4d55af86ce01e43768afd150e295c50f87db139e27344eb8c572b2230745f089892935029603c95af02660d546e2821108c20292ad7c0790dda1f6c57e8a8714ae1e1c4e789d5139a275c6308b8317c2262469f8c9d2b5b4c64ab255ab8e5e2cc45a955a980ea46728eec72b23b92d662828c6117de2d620aec74502b9569e1588cd52b2e270aad2c6130c71568e03a822b06aa550aad0c08d0b19567e30992f526be19e42c0877d2181567636591e72b3a005a141c1b5296a0a0c1cb534f803e1b249a753b186ae089c9d8559d8ee653fa6e3c6c90b1213d46e38fd8ab3733dc8e1833500e201d400881892b3653dc0ea81cb2b2e1e7c269840b23e6430295dca1b159e294c54192baab3725fc0448977068206245e385ff0cf9565e11282af05e154b6364858913b552061ac952c9b2b00fc0218d94a75316046dd52bb9f3a55f294ec697138d49ae1b1926b253a0052957c6c90b12479c37e8518a3a705fc3414c9f86aa4abc03b415d88ce0cd4158822b05e101e603c865d045e01e48e98af902ba1ea43d2872315922a6c51986f70a6a1e1c3a288f7031e018464f81e12576501c58752bb9af21a5cac894e113be27a45b28be11312256c3618c9d0bd9327e57c846d108a13542688aeb079a11c464f8cb2a3a701e432e822f00f2057437b87870e8a23dc3a191d325ea501c9d451d38dee2b240c78723153629ac5198535161e35e434b959129c227944ef89e916ca380c5f0898912b653ec64e9596a2af07043614e6586aa491c95d415d80f219740ae822f963a1d7c54d8a3320a620547028e6482bb01e48e994810dee01e48e98ac915b6455cac4861f153628cc29a9313045e27cc4f88ec9183a05748598f9d20ee018c49e850909ba22f419e833f2142121c5755599a1d2) (q (ReplayFast.packedGroup 6 0xac466a8b5d1379272e06c89caa4ff505c86049339bea24cc47751b98da6272c368501194be18ea7d7cfd70bf2173c38c4f59959e0f7c5544cd58562335278cc30f040a095a77cc1870119373632786389b8f1efc3144baf8c262eba64fc2eb05ce0a2236cc4f70db126660bf8999193d371693f924e994715e42be85328a4317e42af407980f250ec3ed852100f22c8c37986f119462b7439a8a37153e14d44e78c611b9a24941108d529ae3276c9944d53983a20241b78f1899472c8c39a8a37153e50ec29a83ff239e1f6c9c989cf0422318460e8c891b9a2bec88290ed1d36202434d844f10e60e5449c933f09ae1422624d2e325e9148603c943b0fb601e437885352876312454b8a2f14ce1f6c4e789d5139a275c62b8c1d1f1a2e0c5f089891e2e14847928d3f29b1308697a8638974b092c9b148818c32186c991441d8d96083a184c1ad035e0e5a03cc079164a29bc51b8a9f0cba0c243768b070fb6273c4ea89cd18ae31845f78c1d122e2e0c46b94cf11022c4420e8afb1e2e4f8456e834116a63bc487a88a5191e3c7c457860d01662d7c0fc93e891130d0422a8bb306fe086489a80b105fe54cc9ea441d964a2c1c3ed89cf17de30744408b11139a235c4ea8b8318c2315c5378a37153e107456e8c8f1a363c7c457860d046a040c5a990f516be091457683f32371107630983ff279e0d5464492b928623fbc113841d163d220634b85051b8a202c3168211089e03441bc939515b919d605880e4883b371c4de430980f20c2459286f7159614d433a8afb00c2220430f8613202249b455b87db07c2273c4ea89cd18c22e0c5a794cf216635c4860841d01f2562447b8dc7265a01dc7d78337295d220657d8b2516221a5c3ed8ca3184119d637b853500f22b2c1848b25146e2a7c33a861f11022b7410f83dd1d5a1f7439f8741139e273463088d70daa430c1c28f589103105451b8a9f06ce0d54230958b12022adc3ed83e11aa6273c4ea8c5718c230745c194cf216650c435d85d30bb622047e28f17134e201c34d891e91033be45cf89bc8ceb10541848079164a2c4434b87db139e275c6308c1d1312533c68c86c1163e19d456e83dd110119d63ed89d71312273446b8b4f13aa2e0c4e78bef06aa118448088890cea05fc0c388f71b8e56744de488988c20d9c9b088a715da11c41eb823f076206fc444430980f22c941848afb174a184c95787db139e27346308c1d299e4f9c56e82371ce21c8c7e286852b3e4a3cacd53e780f22c9495786ed0fb6273c63094cf13aa2e0c60e8ba527c3184c89f93cf87fe184c34286a525ea3464235947f163e371c99f52af80f22e94309861f06122bec59286f71596018429a901124da2adc3ed83e1139e3184a6790b3218203e420e9589265a4aba20ecc1d220a263c5928a37153e3f1458f93e1134e201c34d88731272369c284870509ba107477852af91ee5032936c64f24c5404603c806115961bdc3098b250d0a1a9497a833708d61f6c4e789d5139a318460e8b83169e533c68c8807283e2c7c3918ab71b8e0f846b894af137935c65658a2907d6405c5764ba580f20c2457d8b2516221a5c3ed89cf17de3074738880b174a2b7269cc6711a793496588954519992e962278ca30dda0ffc5d24ca396222c943ed89cf183a4414630948f146e2a7c22b8d3d100e2fbc4e68a6f159635c411d84ff0ce20d348084671a0da4e0c5af430980f2328c56e83091a4a4f3c33886ed1622184c33c8569160e2c7cad58fc5082a2c9451b8a9f27c2140c3ed8db1139e086460e898f25023e74382876324d934965bd959523864c4c4de8b598e864ea2338cb251f8a34949e7430980f22c94342867116224bd4351958d08c61d1415892af19aa0c24a1c89bd044a539422546718d0a01e45928d390d0a01e46518add082a2c943ed89cf13aa318460e8b83299e346458f888128ca121c9b08f650ce206ac0c38dc71141220659287db139e307468c8c61291e27545c18c2b139a2b745378a37153e2d4c5ac8b070dda2b2c9f3821f09fe20044404ca3882a01e45928a37153e0d9c1aa84611946562c55b8d532b2a3f1458f94e90dda2b2c1f087db134e273c6d88c61183a0b547e38d190b3a1a7448f54e9964a1bdc1ff89750729354e34286a525ea1f6c4e789d518c230745c194cf1a322c7c77c88f7056250e42254ca388c20d9c20a8079164a28dc54f8b11194656547e28b1f19a6318460e948f0da634646b482d50d42247a651c0791622118459286851f5a1f6c4e78bef183a346458f94e915da328c1e683d715961bb45d2cb07174a3712651c0790d0a2c943ed89cf183a346458f8c61291e0d9cad286ed160e49f43a08ca31aa5569603c95a5164953a6230848729d24d847b285b5030e4abc4de55a58fb6273c6308acb21661a1460e8d19163e523c1b3880b1947105451b8a9f123e063c47b92af0d0a063c0cf80771a22169c9d485ff194550e6339818729f226f2651cca31379503630986790b0233dc8e18011281a1e8438a90c128621df4a1c89bc9a4b1bb46928b06ab2b2dec8e189bd05720d847b2844b03aa05fc47b959cab1b3f1468154b1ab3a4d5c4de82b719a9526e1b0844aa8eb05fc34085d3285d42160ee9084a85f565422353598622111a988c7a106620cdc87480770af2177295dc0d11b7d) (ReplayFast.packedGroup 6 0x1ea43d087b1066e20dc9e787ad135b19dc2db43858fb6273c6308ac52166273446b89d5170630ac5158a9315ae4fe41ee821f1d5a0e14400873f16ca018c4d6893d0a12137426c8bbd0eda1b7268fcac518ca20fc57a888915ae507c55883e1202e2b9c3ea8ce500b60fac8f786b114524d32444c3dd1489053e03c883f03921f6c4e78c61299e273446b89d517061e1c3768b010a4e32ac91486e30e9e08d40a78ad71112123441987d51a3d222660e8a2b14c62a4c57a8f9d1111053e19c861307fe44fc97a846b04562ea4427839d029e013a444c3030a4e245c6328c1d102619741a08b531de22d9442c88771a7a182c3068891135a22ac4728b5f0eda2224122807d07be223a9a0cca1150d4bae24e87d526664baa71ccd191ad635a439589430056167422781a305aa111469e829512961c0c71c8704a25719bc89550e596721b8a68fc9d7131240c44e688d713aa2e0c4e78c1d18ae2b5c5318a2b16022b9c2938b53115e346c371860d1a3d231668c93191ad635a44a19209245200ac28281a305aa2a2c4398527118a231c37143a98dc60ea45e34f4f8faa4d02706caef2766346a6d2c74f0eee005c00a80191956262a4ccd4a3003236920e4c0790ede07244cc87a50f5223dc3a18e0d091a035c98987c72141383603c93370e46383435790e5247e125441987c50faa1f6c4e78c1d1e9e1334268936f034a09f4340870f06354cfe3098a15218218ec2a9865b0dee07b494ac40b09a548fe96c943d218943960d881b709aa13441e68495255246cc96c4e0da66e38344188837092a1f6c4e78c1d21ca2d0c96c8237255143960d586830b0e0ee600b83b89cab1a9472a4e6b92ce1f1c77e4e65893e3fd40454e558c2619f40bc8c55a9324b924ccc1c900f21dbc0088e55107e266494a923f091a39ac732499980f21dbc41f93371caa184c00881c9267e26645a190e50dda31542acd2770ab218e262ac01525b2431462a90e2a1cb01e441f876f0dee439419c87b8a5cb184c33e944b0c7d266603c883f267e1dbc99b959d0d0a1a9497a94950bbe439437685f3133219b4a8892d920ae43124ccd33719ca20dc2388495294e266291fd32910620ac491f4e6ba5ea19bc15892e49cab01e43b78e550dda39ac41f83390f724cfc872d0e50d5e17da99fc07300ea4b52872c76f106220dc3e192d723ce4392119c6c90b1208ca735ce550dda01e43b7883f0672123406b87b9106e1f0c35790e50e3139560e480790dee4a543b7883f266e567472a934f1cd647bc955883308e212544cc4e6b907e4b549a7876f266e56743e187c50f8e1f5438d900125a20aeca8b89cd13ae49dc198808b169e235c4c485df142a033c08189911ffe1afc904908b076e0eba72ac76f107e4cdcace91370be639548f7883308e2125400c89989cab01d403886ad0f861f143ea8e6b098e48742c492d9218a005472a529580f21dbc24680d7252a1f0c3e387192a52160423290a0a5cb1c6c3e5844ca52b01e43b7908d05622d7438d871d0b0e0a5c238849f093a12844ccc0151cdd0a5e3e18eb72401072603c876f052e184c0e487a511ee1d143a186a501f23504a0389990c7649c481d85150dee1c84340801f25a206a4419933f0cb5072603c82970ede00440e48d41107e4cdc94a92f525ca4b5294ac3ff1a8208ac235884f073a03dc0f74d4180e24a520e4c011052e184c03c876f0dee5624a0f87ad00e220fc99b932d27c20cdc89b81ef0be6156426a84d1108a18f43ed83cd08e2125490e80f1139a438c0e492d88f5b501c03b429780f21dbc3d687230f4a1ea447b87450e861f6c4e789cd183a235c99b846d052e1bb41ff884f099a06b424a839d044e4c0c955801500323502981c7c7072d0a5e9f0876f266e4f9c14b92b5045a080c04b87210b0e005c24a9302852f11b499b940d23de20cc95593f708e2125400a90e325b20a5c90e540d8f8a1f1ca3c81a7142a20b433e53e78d0a201a9f0c48d29c54cfe3e380f3288d35064e389d313151eb603c876f267e20fc99b959d0f5a1bb419c87b91a8201cc2fb92e7168535063b7883f266e350496a846b27ce07bc42752d5aa524b5403b5337892e1ac441b47ad80f2004499f86f72aba4cb49f0940d0fb6275c4c480531a8201c49a7876f045a4cdc38d92d105761eb404587c72a314cde41f87c30f960e5441992ab27e6177c99b540d80e2100407981ed28194f86008933f0dee55749968079107e1dbca4a80770bbe1ec42f9854b211a1f6c4eb898928724f8499b89dd8c3227729f0c077265a1dbc3e187c70e36131c16f93e101fa51e299bc83f266e20cc24a8015253a1afaa1cc40109aa13340f081eb092a006400a929d0d8d350624680d729c61f0c3e285811cd51eb603c920110663f2c3d68d40a7cf1dbc846822b066a4f9c8f3871b0e32131c170858927c236529f3c4050d924e040748d94a7c3186ca4080150d6219f2972c0110ede54a403b87c30b024b94a4f87ad10654cfe03c876f1f5a20fc9e793e1036e06c4427933f0e361c64336883727ce4b42a06c83f109e0e74267822d27cf125cace53e19f5a54a496a86aca79f123441b866f16814d8e2509419003200544e352d58f86160496a533f8f961b2c11694b4a64703d45d752af97063a5c3ac86df05ee1e42947ce4f211533563c486be937b)))) (q (q (ReplayFast.packedGroup 6 0x17e497a83330d0a202c2278d950e460b8c1769543247e394c18d8a0704fe019a6cac9db0b1253fc38d84c7143a00546ca867a9c93125424b84b70966006400a8d5d002e00fc010944d272537ee72a814f1bf63eec3798079288a1f6c01589cf13aa30745c191631c920724403880929ce5524904859d08ae068c22a84e916c21a5c4638a8b26a1392604887d507e620e450285d525ce1a0ca2981ab1d6639228b1c7db139e30747dd849309660724403880929ce552422a86970ea2520c56949bf8c0226fa72ac14f1bf61d1c008809125ca38e67dd88c89bf702440a780790ef2161c6fd8e551cd629243a687c91c7139ae03985b52aad39560a78dfb0b0e01e43bc80930e321c743e486cb057638e67d68b429bf7161c03c87790126024437886f30c262d0c34186a525ea3acca25818913b6006c19987c31072124c25984af04ae0e5c6fd82ed0512156c2ab863c9bf7184c008871d0c7a015c2ad82889ae308fc77891769a731ddc24a883697f73de45fd90c09a0f12840448bb18c364eba5c9d277057506960e581a52945274e2d386828dfb0edc370467ba18a115496c4559a2c619f21c2c69715a50a5e67b90c103aa512a0a7c385029e2a6c03c865d0cf637bc179849f0eee0a5c58e883f06621ec477e8aeb0f8e246c37e912b267e1e8456d833f0ab11e86230958b26b915660a780790cf637bc198883f05e60e1414b8b1d0cba2a6c24f8efd0f8e246c37e912b267e1f1456d855927161d2c2d985a9218218e470780fb02a6055c269455980f20e1433d814f1bde127c41f8efd0f8e0bcc14b8b1d0cba2a6c48d86fd2256266c4b687c50eee1ec4575872b0022156486087a1160a0344227852714ba0e9632583a50dc51bf64c1896d0e562a6c5198b0f0c021a5c9708ded2116191436090f713ca2c1405a81bf1d921bb470f8943042a2b2214bc2970f4a23dc0bf8e6a852f0adc3bb849f0dfa0a5c38e467b829e0e1403c883f091a19ea48dcc61183a263c71c47f78b0e347c3fb8b428def161c6b84385829e2be403c883f070a2c3c30086f70cf637bc17987770f622bac1a38b0f0c023bc44b688bd130a29ac34b8ee91e2e14ac360908b1b6e06fc6f3467ba4021f1433d46f795f2124c24b849515d643a46f783470eea22f44f28b0f0d2e4b8487b8b1d0e46274a1c2c14f15f201e441f8613070a19ec6f787770f622bac1a388330f8e0cc437b8b1d0e562e4c481899b12361bb4564823f0ec61b8c56d8bb1089e13349f883cd271e2ad25d8c23f163a54bc6b484f713ca507c45e8ab507aa293248dc91b16092e4e0a7872b00f237bc6308c1d299e35a4403844f0d0a1e8248dc3470a4e3ba4306860b163a2a6c5358a3319561b8c3b082451a722e245af84570c96226c87a46f780f220fc3bb88330f860cc4406933f11ee131c96a467b906e246c3b78bb113350e1633d814f00f2125c24a90e9107e37bc72a92ab0f86347c58e872b09262bac57c86f7159208fc3b18adb172614742a386e3070a266a5c9d0e90dee17cc03c883f25561f0c68f87c70eea37bc30985dd262241142bc87b90e962e4c1769401291202323b1c34708aa49d233dc14f00f2125c24a90e9107e37bc72a92ab0f86347c58e872b0dda2c1468392e5070a1a144b6899b1a3232ac4f287631d9219ec9ee4d079a0e526269cc527163a2a6c519952f1ad213e44f28b891136192a68fc8f723cd2ec668f8b1c93d7075497249d3ab3a161c97392d31f5a19e248dc83724021d3c3ea8cab0dbe2bac582823f0dda2b2233dca9b14d628cc12c86ed160a149c65584f91a361b8c32587610c1a1e345c4867a918b246c4f5880a83932c2c3ed8af51bf62b9a0a7c079118a12340a787db13ae26244e688d7139e263c60e8c61039219745d889d3206238e44a18d6b1a320cf41aa8e1d0c422f1a4e9c6ed026634644e9931897631f6c4eb8989139a235c4e78bef18c21e1c5498a2b161655fcaac8bb1291e180431485050dda2ef456290b30d824a2c35f48c5829e01e43ed89cf139a072469c87db139e30744e688d713aa2e0c630872b128635ac68c8d69242a55242ce844f05aa116422a869715162b4c031893d118a1bdc29a9592918b20fc376833907fe231424984cc9a7330745f78c611526298c5158b0b2afe556457a948f0c02201c27f91051de21d041a68d38a3a30d6c9755017939a2d3c4ea8b83139e0f5c80b47b18faa47ba372c3471de2182c5c48f1e829f334c3d886e5029e3184a678c1d18c201e424684150c2620fc39589431ad634646b492150d0a16740d1844f05aa347c35786b10f42523400c801721c6253410f891e9a3f4a043a788368f63334c03c883f18c2533c60e86e50dee053c3958d191ad20e14342844f0d5e1ac43d092d92106005491f8019002e016c871941f138a1f6c4be8feb23a11e8603c883f092a0cc499f84cd09a23f7c0a890c08dcb053c03c883f0c261bb419c87db139e318460e94cf0f421b942468d191ad21a1422784cd0c72102c32d47a18c2644fc3428d188dcb01e441f87db139e3184a678c1d0672053c3958d191ad21a1422783850d5e1ac491f8495267e1b921c2cc1d1a321a1430992810e9e4cdc972414f839201e441f861f0f0e204c3ed89cf13aa27346308b83169e533c0a786f70a6a347c246838508c2562c5a08cf909a2) (ReplayFast.packedGroup 6 0x1eb43bc877b21d2125c0dd874f029e1bcc57c8b21153628cc39a9177238619f433c818302f2074c2c087091386351403b81f115d60ccc1a39597089e20244f289e71c0644bc45e517780ce053c590873515f21eb403c87790ef643a40dd874f0de62a6c5198685100e27944f38e0323fa2b6c8bb8b0f21124abc36e834d2b0d45de0a78b210e6a1a1440389e51d9224941088e0303761a8c9e4954315d60cf46fc9176a3fb053c5908735100e2794764892503760d0410c91778e6a201c4f28e0313ce2a6c51990f7225f4abc36e860d1c3d35163ea93751a891eb6033814f0de601e43d68b21163a1c9457c912f22832c8458e87250ea22be412c865d250226dc3c8831d053a1a1433e86790ad22e6c4d489ab1d92279c492936d1f1608441ff844f073a512c24b81cb09950a765908b1d0ea21c943c8878f294239f42cb89e513ce3b244d589251f7e2e74167829c939703844e547ad80ce053c57c8b2100f21cd43d6912f8f8a184c41c8b0f09262bac6afc3471d3123b624a849721d11eb6033814f16421cd457c86f10de601e4476867d0cf2059c2c0828315d60d1c6af8adb0f5a3a6458747ada65a0ffc62a87ad092e072c2ad4e998d2e45026afc067029e2c8439a8af90de21bcc03c8237225e27942388ec92112533c6af8b0e91db019c0a78b210e6a2be437980790d0a201ca5089e51d92249410888ed07fe3a6472a8a49265a1624ab083949d331f0c3e588311d3220e2476c14f16421cd4342880713ca3b244928adb043208841a089e71d2e1bc429a86f304b229ac51992af117a1374300860d109a0034476893d064614242f487969e8317542c6493380e6163214ec5bb053a24cc1914f1da7fa246456c4e8f94b62a2c7478ae29d671f5425188389d0f024400e858303121a0a440c7c507da09fc4404e4995c62b346948aa69bf71674a754dc5845654f2696c3ef02393406a218ab897bf517c4ef49bf8ef23d02415c82b28e523262b48fbe908f387c322482ba9ce4c6479e957e903f53fca95808a8bfb17f42978f1c870b161c4ed42838faa124c41c427d8632125c0e4d2d90032005c00a921d137e271a033c14f0de21bcc03c881f0f861f143e387d504fa1f6c0e489cf13aa318460e8b8300ce1d3c3bc877b1da634b40dd82830d0a539c8e1867d0cf2249436f81830e2a084411a820f01110a0e405880708ae11645ef884680cf053c13e807900ce1f6c4e78c1d103e1f140e487d50f8e1f0c3798837050619f433c81d5289616041c2427d80f2207c3e1814f1bf6371446487db00f2053c40f87c31bf637143bd8d0110561f1c3e280670de6273c60e8e490d0a470c67b8679030605e40e585810e2a022403b833327da09f42694e499016113c6ca83ff1d661332423c74f0dbe1cd439f94b70dba2a5c5748d3d0a56211a6e2c079029e207c3e18dfb00ce20dc24a8dc49bf7024462a86850d4652b43bc8bbf8b0e292240fc067029e01e441a88310e9e0c645df87db139e307440f8779092e34b600c928a903f30747dd880719ca207caa492090bfe34b25dfc079029e019c41a883106322efc6e2c4971a012efe30987790baa1a0c33c8e25190109feaaa811906a63512033c14f04fe019c6fd86f300f207247248e870f02023c3a7881f0f9217fc30c861b23fa5104a8d87db044e273c4c88ef0903f3eec66889a913ca201c34294e71b8a55fa0e4cfbb0f8a1f543ed81c9139e307440394e70ea24a0213fc14f1bf6019c03c91770ef6207c3ed89d517063a5c4e78c1d18c220943a786f324ea470c94581bb04fe2efca7390ed0aee1cd4a5b8809255e1e3c0d18ff2977f30745df880684ff552413f528b802a005c8d0929d100d49d67d686850ef61d3c4e789d5183a2e0c76988070e464d3c5df91a0a47f136436e4bbf8e6a1b7c8838235177d468600a8017234148061ff8227073947be1ff94baa2ef053c0338dfb0de601e472487c30f8a1f1c3ea87db139e3074141867d0cf216041c28cc322c756a43be43859da6441c60e93931d361cd4108823728f20e12883d3fd1a5a2ba2769ced315ed0a0e342880b089e395435682831b293b4e8e78af09cab16049d04e498de601e4724883880cf053c0338dfb1caa23263c0808f119139560a780670e8e00447dd86130de21bcc03c8e55092e20e43e387db139e3074a1f8807089e1a1467b90c10c72072c3278a5f07fe132c759c281072939560a7806711933eec4648c549abf184c33c858119ee470c41c87c718aa430431c94f70efa193c176954314bd2efe1f993750785019e03c814f0de61bc46fd8e4900cd156e19984ca80cf184c033874f0ef6207c6808bbf238633dc883818302f216043848715011201dc008822506660bc425e8d5f193e156c31c4bbf80ce1dec68086850fb6273c60e8ed30d0a273c60e880b089e318497a83330c260044acb8bbf0b121c54388808905e22904108892529892efe4ea8b830e9e1a0c0c180890d922efc27a4d018032005400b80211d361a1462a406790721f0c3e380671a02470c67b954b0396060c0bc8581011201dca7b82af27da0ccc177827d0995340634292f50d46276c2c48d011da6202c2278333011e565c38d8089143a52246cacd67298909fe855880680cf20e43e387c318aa1a1497a89db0b1214cc0338d011da60042033cd010d46)) (q (ReplayFast.packedGroup 6 0x4b4e8d78066a3fb0c242674915922a1b728bcccbf1af144861f28a009a4b14145834cf1894a395c8418bba97e344844034169801e2fc47dd816914362a0c57b8af515e24ecc52995490ea20bd440389e513d2226c4c48647037e1b020b4c06702d21bbc203800f1a4a45745f88fbb0fa220f48d788310e9e33c48b3d27d23fa3a62678cb0b24ea2bf20b4c00f00ce34948ae8bf10fa23eec41e8403235e40ac348883108e21d3c0b44879958e2ba4883916682d333c430091790d2e3a6476a8807068e0d3c01584ff0a0e27944ef8ae714fe293c55d8aa71d920bd4085856d03c605a443c5179a9ce45e45744cf196162b04571948322cd2fc6692800f00ce33c437792d315e22bbc2828bf0a5a742e48ae51fd868e2b8285cc7d1107a40ac4188495092e1de400a80170032468494e898b1a12271a678cd2500ce33c457d87d1107a40ac4188495092e1de496c4cf1801e1bd4692806722ba47f43e8883d080633c4762902b1062154c24a84970e9e1de44ee8015243a005c87183471c2242e44e351fd80ce003c692915d235f20f4672515d96462c44aa287350d2e3a64403834713ca2bb4764896307e22494314900584220344a364d25801e019c7dc86ef28221e9c6924fb9a7a63a8e6c386971bda2c0a692cbab17f30fc46c391fd16351e9e3d38baba7a6361c5178a9722ba2ba23d3c40310261f4c975861b0c3251843d38a8503fe47d23d3c6190c360d4c3e984031e1249bc2c383530fa64f4c6c38a2f152e4a5c40c881508e21d3c5d59152801f2fe40338cbd0dd21bac02a800f160e2bec3d386130a4e3e7c56592eb15da23447dc8347047e2adc4d183d5021a40123d3c06717f232f400786e9160e2c4428286eb15961a5c3d38add1413087cab747a780ce2fe465e800f16221a5c3748b070a0a2bec42087a715da0d1c69248d181ee10243288a08801f019c42086e917f24b4c3098cbd0dd6003c55f8aef00c24bac9888ae1155611dc11f810d07aa32cc70483b0801f019c4208bf925a6184c3758787001e286c5418abd14a6386c293876b1d462b3ca3588d11552194481c899115be0f3c6ba8e279c4e266a468c52700920f6c8cf898d13be234491490b31f3a2d8c1374ea38a4e2af430992eb26222b7c5548e059aea3a8c7f6400f80ce21045fc92d30c2632f4375806108064bac9888a290a4e003c55d8aa30107020c659400f8a4e38140078477047e35d408683d5235d003e3098a1714fe293c43a91c319ee315433c89c519f207542c08357001e133a702c5271c0a2a9a988c613205a03dc3289263276e4bd2975c7d3228132462828397072a03441088c90a5ab07fc02152d380ce21040338bf9197a1bac374921925a6018265bc527196d4b4e03386e924322fe43d38dd0a4332bc457795491bd9374637487871ba2287c5438afd15c2457694b8cb29ba31bac9698dd122ba4b544f2515d8dd645744b69354a2bb1bac8828cb918c215dc91492189ba31bac374899b13422e0c6308c1d1ba22f2c473898913ea15dc8969341009245746399208a2bb44148ae803d209d4b4e37592d313ca226c7019354a5a71bac969896d13364d52969c6e90dd631846e88577245244b4969920925bf149c702ccb31c0a35d2969d10519724b4c90cd21913e64b5644d9354a43346f490c8cb315754866a7d852724314b4e88289a117062f2c4c489f5268246f48474dd197de3bc41a38ae3241237423d3c4030dd61ba43e98bd506a6450432b87c90c361864784852f24de161c3b891e70f4e1772937c35326a64f7a8a0c3f122814866a5b8d750dba29fc3b488c2a2bb44142a18541013e141452d904ea2831adc1a995790f9e01ac36483e497f3019c4208bf92282019c37586e922ba2c7c7e28afb160e3e7c93783f114524862937c527153e29bc51b8acb15da3ee4937834713362e0c28184f91176318460e860d220a15b290cc4030fa640e41a9946f1336323c11a8bbb2432454a93accab2906266a8aec0670dd21bac8a08bf90c26197444a927515ea28ac5318a930a4a21d403084190a4e2b145498a6314562ac48ae919f0a0626344ef90b32b66441440c8d3d13e6226c701864b29f6042c13c52758cba019c374889524b71d7c70dce1b195547f63e9875f06a6520c4cd89f110c641ac11a847122a52fe603391410dd21cb65e68bf916022c1c98c91dd0e592fe62828bf924b655fc6f64bf9a7822fe47e34bcd95e2288c5458a5b15fa2c448bb88150a4a27c45e691fca4df1cac6b58eeb131a1d7c5d68fb8910349d4aa6888124de32ac4cd8c6129da1414945d4f515e149d6aa68881293a49be55f8b0115fa2bbc570860124de3af2440d17723ba513c3af86010a4e2b144408ae6a3fb32ac4cd8b8318c227d440b94bf0a0a3f1a8eecb010ebe2c1a8bbcb0b0ebe2c428a0c06710761f4481592ab10621ddc3cc80112282184c14b86a30d4a125c4cc514180ce20ec3e888310eee1d3c955902b0dd2125c00b80150032262c4d891dd138d44be5c486e29e634e1c99b4d45879e2b6a440c3471ae11eb633c92df0d050a7655a810d07aa0eba033c06715f2053c03c865d0de609643d691410c262c3c34b8b1d164239f4798829c8f5b1eb4033814f0de62be459080790ef21dec87484971a8a1cd43098b0f1d320d1c1a08aeb11022b6a6a2c07900ce) (q (ReplayFast.packedGroup 6 0x23346088653067233e467484d509a606a40ea846f18ee0bac14548cd932223345c28c6f193e486423b8bdf1ce123365788ad31d222332212c06708493aaeaa483410d2e115458891f90672134c23890729ca31a5c8fc8bcd067216042c385f70f7a1c243dd48cd95e22c448fc84550672202c86d84d313be1d3c23888cc9a87210403388e308061f14401867d0cf2394467a932d0b0216a42d18d429ca3195c07e9303265a16042d485f51a8715e43d987bd061a1e1207ec0bf034e03f267ad30302a6512c0ea84ce812f210404b4cc388221ffa2f2c5e511852dfe19e87bf16fe0e5a64fcded15a131beaa288c5160d2e166f68ae0812f1a14033837b012e0f34201840d18dd025e0338097067220ae4158cc30d5920ae2da8b84812f019c04b837b0d0a20ac60888809057019c3fd87c70f8a025c41586ad0b6a169c2d686830f661ef418687850122512c0c4801b1bbd025e03380970672103464f8cc3836e06c426a4c9f91ee1ab45c2c5ad0f79025e033837b012e1a145c28c11079a31be2078c55932247e403093b3159e51ac5fb8aa898230dec4018653132247e403093b3157a2b3ca358aa902d22fda5c2c09700ce0dec02a8b85081e536a5c2c37b1f5a200c3fd86570f861f145c286ad1a3e4e7c2d387730d061eb40d28cc302b52e160f681b7036a133c26a815b29560cc4a6f409780ce0dec7d688e308061f0c3e288031ec6025c3298053105623dc3568d1f269e17d4905482b88da06d4981409780ce238c3e387c50f86100c7d6868500aa195c99880730e86169c72a8d1f25b633ac38f86830f5a1d3c00d81a5012e55b40ad844f01a22e146df895f17c22eb440a882a970b2bc45888cf515c5245655e8aef1552149c2f58049122923162828ccc90f3007430d8f410d051f9622a88c518dd129656c8ad12806394456b4169879e0f6c5534067801e05a403387e50dde1294a0a864d10f21cd460890f31322019c3e8883d00ca3b148158831079a11c462a874f0d0a2e1422a8beb101e2aec55189e51c0e36d25c2c99115722b34abb8b8516e53046033800f02d21f9437791af282921e63098af7158e2b6410f8341107a46bc0328ec520562ba455983cd08e249323f2c87900ce12943f2800f18221bd262ad43518a930463e8883d00ca10348158831009e125c3a78c55140e1a1497a8d670666279426a8e031a86327a43cc4a50fca05a40078b0325a62b6457480670fa220f4032902b10622acc238874f1b6a2e1465548758a4e451a415ccab160d1f960b487e5001e504c252899110561cd46c38a37153e2b745838aed046e149c4f2889b1c0622f46558c8f0c161d5c5c4864a90572c8c5748ad9105611546598cf713e2059c98247e580ce129400786f507f609640b494130fca1a1497a82c510561cd46c38ed51ace28dc5378add160e13e44f289e7068236642f588bd1d2e4abc10c87970c1a21248a8482b964628bc5338a9710ea2c0a3f2c7d30c2633dc62a821b092205e40c181d320760f1431c87f11f4d12960b48c11094a003c3f280670dde2644415873522b22bc45698ac10ec62b8a415c7d115ee466c43c47e5801e05a42528067182226443e8883d10621d3c3f290b9269a180445e8ef113ca266c4154c11a5a612923f2caf727fa2c0c6088ad8894b003c03384a50dde1f9498c94e71f723ac45884cf1862a095a44ac5b50e991f967dc866b96462c446fb8b068bc31cd43b144a582d2003ca0a416982d2184c033800f094a1bbc20385e10fa219ac3f28639052e1fc441a47e582d212942f08067080e1a8c97a822b1d8a4cb4319839c8cd7184c3f245e180ce129420386ef02d2003c335865d0bc233c42179275112933c65918b0717f249d2335c067080e1bbc309800f0cd61f9681d93e3002219e4287874d0c6e4b8a335c0670dde101c309800f1a821f94335946106ae1adc9ec87eb0fdb18e4351932c8cd750c41ac80f10cd64bd23f2c9dd1d0e14c2252c16900ce003c37a864d29aa1292290c045011a1482252c16900ce003c37a864d0c261fb43a380111a82507c31c86a325ea100c99684a50f8e1f941ca82e5099a13540e781ee894b05a40338613001e1bd432687ed0e8e004431e80f10c721a8ca0f80531a823eec252932d1f42518474385f90abe1474276868319f232043f9831d05862fe48a786dc97f310bc3a88b1e8fdb003c37a861300ce2fe400885110a1a1d3417782ed1c5251841ab86b70fda49125fcc00f00ce1bd43268613283e18e431e80530d464bd40788bf90f861f1c3f68cf1072a49141708faf25461c7c2af85870a6533c61768229254651825fcc6130c7a03c431c92f50d6e51843648fab294e1624951838707161a0c1748a2999f2132a252c35300ce0fc43e981690c26003c51487cf17f21d1c6f880111a8233c4366820904062eec8a9946d094a03dc08e4cf186a61f4c3e78e8709e64da43d68c2c97f30d4c3e986130d6e4bac7d586ef27c62fe43f8863d01e20f940218bba97f31f4c81588311d561de46784a2986a60fc43e9861326a21d1c0088bf90c9a4c94a0f86390c7a28a4351940f00d604749a9c3530fa6023c248825322a52fe69a883f10bc22fe45918b070ea249d29a8c35307e21f4c30986b725d63eac37793e328c250c407892f5045651b29a6cb0b184a2bf299fc01728c5) (ReplayFast.packedGroup 6 0xedc1d98d178c861b8a47dc841080607740ed81d1185a134c9458ae3067220641a383b713e6381c44d8e0307662d149d7935515f9145e20180970fa21abc358883d1d56145c47d8d1725b22bdc37d8495258620cc0f0918691f723eca6a903d2449459e4cd8d7491f720f43e884030926490c47d9554a07b1a5c91586970e6a3a648b38807068e194c4f289e9207a2a9a915c60115d237b46b28b030ca62aca912c83d29aa1f442019325161a1254419877b061a4d3426984cd0ca621a228bc0970d621abc9b4922b26a24d74374921d0a2e4cc2873c347234d3c3604b8acf279e2b649128add0eaa20544f989f113ee30744c4889b12c62b4c8738f0ca44b025c56793cf15b22b4c30087d10d5e1ac441e92a9218a20cc72b877b15ae48945698bc70d2e277c73e5225867a48944c853cfa79e01843758eb0a79f1abc358935d21894ede4b68de397de30746f18ef0910f221c0715351a5fa420c6ae8bbaa5fb1f4425193509423284497e5305881a1bbc40152518ff236844014eb19082103419c8f270d7607747b04d1795ea39dc96c4cef8f7633bc3da4a11a60a345c5088eb12825433e3e992509d63433c68b8a111c134f4c5884d178d621abc5088e09276e2bdc96c8d17081e3b143298eb0a5872bd4aa487272585345e41e87d1092a20cc3bd8aa915ea55243938d171a554ede50886af0d62433c7044e77892a3a4a704c83d0fa22bc4992849510661d3c3bd8b0b0682296c5118b0d08aa39dc3938c25290e0a7c4f289e71d9222f44d58d811f7e24d46d386d0942338249d98af12a9248ac57d8a1115524ebc90c4a119a5246344af8adf17c2235c5e387d307ee2064845833d142148ae35786b126ba4b62704c3671c12433c91553af881e194c8eb522b881e21049b4806106721bac79386bb03ba48aa9b4c6af0d624d749924e0986ce4da48678e08a7431ba41bd53779a562ada9bacab71b6e2bb2704c8411c124dbe9298060a6d31abc358935d23f64c949b4921d07ee124caaa53698c0235929aec7d1092a4d42992c01500324c929a8c83b269f1ddc4194f0b8ca601443778ff70d76076c0e88f0aa663005400c801713154c9600b89c6a4a31bbc9284edb8dd2194c76d51b9a17646e2991c60b0a523ba2982c09725fb2c3c8678af881c3038434c8628a45707ac26951858e7246126a9c603245521c60148d528ecf1d9c4384fb780a23eda13fd34904fd4b4e0c192d2a5931f4cabc51f583ba4b22459c46d1165199e301866697f31e1c5fc446988d247d21d5c3ad0222043c1d5504fa062413a915c027245514ee818853aa44740c49114599986616622b6d2150ad90c7e4ab831e9d1f288c74752e388ca51d296ec7cd29a128b600c8a2ca3db100c8f6526b830e49aa7dbc64f1f6d33d62008cf48a4300fc290427f880a09fa969c9bf2a5532d62958cb4937748544dd526f87d649ba85bc09d216d3bee2448efa9eaf0d547ab519980324662964c08f26ed22ce03888b2a46b0fdc91a402f86ce00ba8d0c01923411fde35787f6a12712248494b3da5ce2cf2962c08d27ad4a4e31b9570a0670774819528f86c2509293ac6870d7d28f61a08a3ca4b31a94991505380e2414a732c77b1cc92ea61998ba8a49b0d049f45245a94e470a918c1dd29b948b61ab93d8a437185c97e45398faa14e26b6c6171ad947e630992dc81570f7405551f586a649627edc6cb1fb534e641f8d38a2a71f4c992515181264b226fac5931be9144e31b8512a29f0d549625147839648b2512c4e71449438e1779230a0e72d9469e8b3520e62d7a85cc3410d2e463c7384e5b8816396a839c75904861b7a820c2470dbd407605682fe9d633ac45774faf954a47a45664fa7a7fa41045594fa1828e01aa6eec7251bb93dc63de8eb90bed3d8e149828f065a095a6f1cde316fd3156a738c55156536063068d809e1b43b434b8c33220a4a3a755c7d12435370e6e18e709d23194c9494e0996222b4c571928b155a32cc7048db49ca3240c6da4d4384220e72685c0e9072d33ae6758a1d0e3d31be0d881de84fb1f4c1f887fa818b240c4838e071de22e0c4f9860b0c1a3c943718f151671025e04b883d205611c48d780c504fa0f34201840d081e43cc608869721e626446378d6713ca23e47038f871ffa08fc55c8aa308aa342a608cad3161a2984560427d812e1f4441e80670ff5031604b87d100ce20ec5ca902b25561ddc3fd83cd235e100c2068497255209f400a92d911ea29148714097812e0314201840d2829031604b80c5282a019c6084c6f93222b645748ab3298a11541e880df08a13046a098c1116222c8c56e873506823a62608cfb91822194c5efc0511ee21f145ef4c11a7a61a5ca098d8715b22acca628e8913da27925efcf63203a159a062c097282645749e98bdf1b0e2eac6088a2f152e1f4c2128353252e20642a8847123861adc1e2867d018a518262ad0dd102930461a98bdf084a1f4c04b8fad112a504c8ae93d31b0e28bc54b92971032154423887a70d6e4d3c1e283e50f5a169c8f74bdf812e504c8ae8fb900ce194c3ff87d3175510961a9861b0c3247d496a8f0c812f025c6a18425079a10341fb840f23f21a5c62a48cd8e461eca212c0671082200c04b8d43084a1f143e9867d0cf2059c4668e510ca633e434b8eab15a523360b388411006))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x31d45d68bc716ee30ac4c18f172b22432c2948daa94af29ec5258add159a3ebc4b6889b17de30742cc48ed8f8e1f0c34b86010f0e129c415874f21b60cdc9cf80730a8a11c45b58819004e037c5399296894f40f4253482b902a27cc4b188bd067e392240dc697170a295c5688b07150e287c476429d90821e1c19c86eb081a3ac43fd882b16f6470c3e187c50f8e0a74993867d00ea1d142318185214256743da94b108e22534495874f252e206a212c7d9012e0d6c24385450e864ea43e983f7078a4574420925306f62f5444082530dd2022c08b865686e71f6404b83731dde11842018425107a12347559093099a0a049a1442586e6382420187d9012e0d54230839701a20d9c20a86971b7e257c5f7896311ae260c4f288070e7e279434b880b100e422c81882651e2e4bea1b9c7d9012e10941b987d1107a123441a8f3110661abc72b878125120c345ef84151516296c0998ad3161a2b0412e8ae297bf20f43e8848d10661d3c5ef840f01fe103c20691ed0d2e3154680918d1561315634b8ae7246a32649704bdf9f7620f43e8848d10661d3c76284cd09a611940f78d470ca62b4457086db867e3a621b9c4251f76382474c92b30d2e201c4f289df1d922f842a8837315b919ae0998b0b25862c42212c7d9012e19ac3e8883d091a20d462a89671e1a10945c88019264a420c7228697002a37b48c6803f266247ec207865327fd19ae70486970fb2025c20a86db1b262b74917866b15da10345ef918d156d364e34b94091b0e2b6454b8a67145e23b694b88ec97bf1bbc3298bde8db71a5c20a839f0fa6121c1ad83f7187222042a281030b1e393456e8b230e6a364c5658e230db626326c9cc39090e2814a9f81171d4a2adc2278d931a55393634b908b12da226c5f78c1d130a27cc78b8c331af2202c81886c1102a206497d9203060a39325efcf0b17bd4b0e1db931ea5671a5c6df895f12c62f844f288070aa251c25b5c69710322dac6df528b8b0e4b9c3404d018d2e1c9c73e8e9913ca0cfc7018d00a5130fdc54c523795624634573522ba566358228fc963117a189c1a583490a3d48963e8883b1e0d486624e8a04a4272dec94189b09dbb0d2c4264b5986aa1b2c15c8edd273a1dc400b818508962d6492351fd8a4e31d63008c74a3a703a408a80ce9dbb1dcc15b939c9723259c00b94191db922563a688951721461e3588d069eaf491c03b817f1ead39166ae8019210648749038e44a2f3459415e515d8fa60d6c1e1503d867e2bb2811c7d115662e3c41d92ab1e1a47ea7dcc7d115b22e3c41d92ab218a3c3635884a110692f363e88b8f10764aac5e693250d6240aa17cc2f91e1a3dea7cdc6991e4f07943604f0d84424614168899711fe0e0a6e8c4a11db9259e6e88363030e259a76ec1850f5e3a4e04786b11cca341a661c6530dde330a732c5890a3137463bd82b71cca1b24689c5890e41315635792050b0e1de45cf92e728a61a0c7d68895087e1c725e6c49f26c521ae65586dd20f621aa5d5c471187928463e9835b078a3b741e548fb90322054238874f1fe923b640c8ded0c0232d419f88bd178e11f44c2898d2ac92206364928886e70dcc369429d8b0e474c68f4097812e0a745928af9161e180465a8a6b153628cc34b8d871bda4a5c40a91bd10321dac13c89591102260c35f95910bd922065f78c1d203256ca14ec09714220a7456d4517847e18041ea810d1de2240c1d7429d95f22c3c14e8aeb0faa016c3d381031642180434b8735100e25bc4f2429d868e2c3c30086971de22f1c6668903133626344af85050c522c1406888810f4e145c564823f0dbe1d3c14e87c70f861004459839926060844a65894316d22c7228bcb0f0d2e0ffc37685168f4f20fc3d392ab1bde23b49a74881a2b22c823d3c83f106a4aac47645178c020d1c5e3895f0c52034466684f71de2260c4b68ee91aca422c28e8ab5020601447be80130ac1025e5088096894f2bb45658ab726ea08fc1ea810d121110963e886af0d6220f49548e932189025e7868517094e504c28b84a71102382404b915d1f72109478587a70aa23eec8bc44259c1245741a987d3012e3ed47d98403084a361c5178a9718aa4a5c21788190f4e1adc23887cf185a1b240ed908307ca00b475085d323de1a0450e85b50e39220628b84a717564572396c3472045129e28b80971082129c90c872d0dd20dec56f472d95f62bc49d98cb51506286c529878724324a5c37493af102a3c547588aa90ed621fc55e810d1b6e08fc8be896d0a52484a253c8410a2e025c68986bb094e0dec5ea92530dd2195c4598f9b0e59129e47d86010a2e129c3748697170a0d1c45f8bc71dd222f45ff8bcb13be00f429393410b322c1a253c8fb1a26025c28b8fb3094e1aec2ed85cd0bae210420188e31d62200c79387b30f861f1c19b8bcd275e22cc68f8880979b48dc5e685b3089e47f403b4d1391f6210428b8403012e07740ed81d1185a133c269844f067218045e693af00aa1a5c0ad880b01a2344a5e6c6010d2e202c4f289df13d2258c44d8be1131236fc84593750d82049c7e748fb9082145c04b8b1111f61aec6e8837b17aa494c3748657179a22cc7cdd2eb0f92347a6e8cb1125162b8c40c89f311363744a8e93af1f35374604b8b11251620644f98e031c0e2b8c1a38dd11d62) (ReplayFast.packedGroup 6 0x1f2c36480cf0115245681d871d207649c4390481b8ca246b23f2c6130c7e505c07d84f312651c1e93880108df347cc22444a58c9a206a065ce0500ca20f43e886130df2006c06586af1d8e3394815883100ce11c43a787790baa305475587f928a61a0c206864d0d0a059c4c884a50e0e2b1c5598b03010a2ba2383c7e51229032e37c80cb26b220f43e880151cee37c237cd359107a1f4430986f90d5e3b1c52046f98e0e032c702935900ca20f43e892cb26d212547a8883300a61d3c1868dd926ee19345c286f91d191c1e0658e0526b2019441e87d10d961b245388e77125600d44a6808d12fa1cd496589c50e0e20cc24689770f02262c3268ec529aa0f34982958114c24aa23c0c5271ac63fb43ac875712da226c60e898521da1bfa383ce0514e21b243658735011a1d3c3838045007e38143098d63131619345c2801100ca40ba065d359107a1f4430987cf0196006c1b08781002e1abc520c8310baa434a3c0c7d1107a4d6406587810c261f3c1ab835d00363814032849510663d443a7830d22b621e650a80fa8f0339dc00b86af1d51032e3e886130f9e4d6441e878101963d2452086af231220c435188789483184c3e8883d26b21e043e780cb1e92030488a8a411c0a019400a849510663d443a7830d22b73a343fc864d22b53a363098e8d0e8e0042746c63f0c7a281c7464f499cee0054614c6af18511e069ac87d10c261e04357808d0b063b1c86947818fa2184c3e78e0526b2019441e92cb0f0239dc00c802126ba357401f8979081a3b148d0864d266217ac7a4874f106612341b28fd51752160481d958e9e933d24655535da43a01948fd810d067a0f5411f83af120631849ae808526614d7632691a129aa388c86252cba6b220f43e891af09260fdc4198fa52a6d1e06702935900ca1e042068ec50c9a3d4400c91fb243a4cc401092cb13613d46206883d0fa212547a8832d106a134c0d78fde8f031f4430987cf067a38149ac8065107a1e0424a808b10661d3c9ae93778dea30548add4371f76456c5628a9d157d456e25293771c46456c9d553779c2212944cd8c611c454d9e2f5912922b61e3a9aec0650a1a1934817d4d526cd1e06ac0801923f61e0490e80211362510c419823f07aa268c238902e9c0b4d64032883d0fa2184c955932126ba351c00b95812106006400a933123f638143e7833d26ea02144e253758fa2124c1fb9024810b149c11f83d5021a02146ba4e05a6ba38149b4c01926c7005c3664e05a6ba005400c80170ede1ec42938e0513894d6641e86b1092e40aa9a3d34714013a1e30c858921a506ae341867903563a1a9aad57f18e94d462d685f8a69f21041bd534d811e02241b191789c8f391c40a4023aa8a008a8bcd17908994cf656e8aed1b6a2ada997c2b10e8a1c6a4e9c18713a62dea73dc2ad0895274e4e98e7aa5871c04a15881680472c445838add1596008c55b52b38a4e47da944c74f258d48ee1fd89bca46f17442ae5235860e11128f6c57d0b6d45861b0808aa2130cfc8074f8f9f1e279252bc7d314ad236e1b188daa127113c848cf39103140f63e387c3056e3caa811c2ed04613ee63e2923b0cf936866d08adc9f5f2dec15982a92506022a6f0c3291bc13d46206932e9e63013c1494f0d97c23c52785cd8715653c0ea048aec9ccb39940c28bb10f5e0222732c08f01223992758c48d10693a3e39a8b2288a30cc424784509cdb01cc038874c9c9b54344034e0b9456298c54988c29b57014472d829100ae07fc97784449a8f10344208f509a03095c148432f865e3246127829098ab4d642254bdf8e562b5a5e6c80b10121cacabf4bab86c244225c2c5650ac616ac2fc4a5787f63d12521c68322c219f24e8c56309d639b24dec35b09323c0a476c6c5105731ec6b0481b8dde1fe237ec04100860f1a228c4d3099a06bc0f743739c16205a14ec451101503163ec809706e603141aa8eef08c20a74246922529961112335d18b099d0a7606284030fb2025c1aa8461072e3bbc1b9829d02662b0458894cb0896111407e8471090e4ebc40c8ae315fa27cc293933c853b180406284030fb2025c1aa8461072e03441b9884121263bbc14e84250896111407e8471275e32445b58b06884b2744a65429d88060d54230839701a23bbc5ac8697053a36fca65822d12be11143a28bab137903161b988410f0e1f6404b80c50fa22f349ae92ab1f723c3472286971bda463499893af2045031606283730fb2025c212866b0c021a5c37e8add15da3f1419f8cff178e2c1c4af93af26ed1bf634b86010f0e37b440d93af14ae20ac3af9236884b03143ec8097090e0fdc8ae8235084a2c2c98f8b10894f21049d044258fb2025c1ad87d3090e0fdc1e2810322ba08d41b980c510820dec30086e922fa149c580922b160d03161b984250fb2025c2538a231516296c0998ad315822c4457183cf067e03149d786fd1206241c7038c61170627cc78b90b31c223c5483240c595c60cfc1e78a5b1516288c57e93230a4e14940628d751d1e266c5c18e0308fe31844fa8f172166419440a44a786e610943ec80970d2e37b414e860110821e1c40d93af0dd2295c25388ed0ff62e1419f918d178e22f45398a4312be277c2cc4b85879a180465a869714fe293c50b9091246a2aec94b80df12be25945f789631032)) (q (ReplayFast.packedGroup 6 0x10aa130c3291ee20bcc3ed89cf183a12543bd826119ea1a146ca426189ee29943ed89d5199e4d0484089d7131227345c18e97139e30745e185271e3e2d1c466853d0206169437187d5046a09841e587892ae933d619486af0a6227740658f710fb62754667934105e642044eb898917063a5c4e78c1d0ef61ac45e185270dc6098439194ff19e9098611b880920b6441456c84570bd635cc2a182611ef542063ed89d71312273446b89d51706273c60e8a1b14a62bdc567905b0a4e3c7c5a38d1b115e444c82ac5eb0eae183436290eb037e41ca096c6c5037e04b46f34f718d621abc4b3848d1df200549988017218a391401a88a10042149c78f87e1021a17ac08889cd13ae2d1c4c487570eb2444c8404c47a076145438e85ab188d391672287d52439352e16e87b699eb2fec0454c47860e1eda5fdc6131a9643024d6c3ef078923363ed89cd11ae27545c18ccf0a4e3c7c4578d1b0a7a2d1c05b81110b7e43922d2cc4715d113ae1228d808653032c1948b0509d648c40a787a7107e1f1c3ea8aeb1b4a2be446683470b4a4bd4351833708d63dc49f882ed156a550c0428ac88b4b184c33c867d227e4a4c2d2863b19ea196a466c4eb0652032c9188da50f4e1f545758b050a4e2c7454d8a3315b60cfc466868529a6279444d8e03117a182c30689ad0222192a466c0cb065213ac9188da515f220fc69c814f0c2619e433e8bfb02ce53bc7668be708e2172446694849b4b032c3d387c7107e34e424688370eea56624d6c52719561b8c3b08b388653369419486a3265a26b4275806725ea1a943428613295a34e441f83371ee21c8c176948920aa1dd44cc8497099a0f3471f5055907e1eec67793370b92434a7b7c33504560a4a6d2c329135a13ac03386a325ea1a146d2883f066e397c7b84da5865226b434294bc935b032c275832925ea1a8c71c84b1891a053c41f8337106e20d43ba87c70bee4e2c3de4329819626b40a783290c2613ac33e86791b4a20fc672939917f64a4c5f394ef19d218ec2588339096a196c02a815a97f7184c275867d019644fc4f5c9eb107e184c33e88370eea069497290c10c7205e452f815717f536964d683290c2613ac33e867916f60614822883f091a20dc3a787751b4a005c4cd9281136126b630984eb0cf240ec27586130cf219f419489ad0ad2032c89f93db1f761f6c82a89cf20ba307411b49ad891a2dec0bf8185208a26b41b080170af23dba194c4eb0c2619e40498be7011e4b942758d390c2619e40498be7019644fc3ed89cf183a19f44e98495011e430431c8a5f02ae054c1949283135a36bc227943ea5530cac9544efd81ee0e72275c4eb0d621abc065814f26b213ac065814f1dfa1ac4357928d1df20054998801725b2149c4d8892b129a1f6c4e789d5139a2e0c5a386e30e9e1d8437287b124393bf627586b10d5e032c0a78efd26b343a4946c777107e0cc46774efd89d6032c0a786b10d5e197477e87c7104220b44148cef06623be400a8017129a26c48b0c7db1236273a77ec4eb0d621abc41f848d1dfa20cc9988f1b8e9e4a32733c6af02fe06cc3408c551df216326f4cb011cce2b126d7c361002e0acca0c844499eb4cb467a4bfb899e54ec26949ad93620084612898a89d7032c4d680cb273a13ac0658613227e3eeca4987db27b6273c4ea8c1d1706515a275c0cb09d626b6342935889d7032c6d784eb10421f549ce8613227e430431c865b02a6055c9188de90fb627545c19403067e0f4c78d913889d7032c6d78bfb0f964d8c4d684f709d61b341598445089e54bc3ed8bd1a77a273a4d6cbfb26c61f2c0658daf1f9a184c89f90c10c72034432d936502ae03d41e28fbb0e8e45846f487db139e27546328b8328060cfc1e98381227208442278bd1135a111a9b1c6b10d5e3be49b15231963a2c84392916097f7032c5fd8daf8d621abc918849f283237bc00a8daf26612fee0658bfb273b13dc7dd8d2322c32c1458e8a9d16412fee06586b10d5e2fec6f78ef9002a4cc400b8dae97f7032c30986af0a622fec3e7822f22c12fee30984f50cee15f487d82a917f601da9bbc18314854da66cc8b2084e70ccc265827305e141567dd90550fb62c145908af915b617ac22a8f32a0ab273c4ea898f1d2e1c0482a535d9d3e00422f0cac915f22bac2f08adaa6b33eec6818b0523462c82550c7251541461e07891868653118c19484ca9a97352c31c513ba5ea1a8c337913aa35b2c7456492711a3246b44f252cba1d250a45cd4ea783d63a9a954c5f70f6d49c63958b1ca3e72c8456c8ead158d46b67648c570da6400410f8adaa30f0d5452c846705be112a683c613003a0d8c0c38d0702422dec8b8c633019d456e8b88b84a05f184c31c863d0d46203407586c90a413d4601683ca9df31abc35880188def184c37b4e279d92249237bc6af0ef2161c37b86830d923be24bfce2712ce184c4bf90c50d921abc3bc86f69d27005400c803e9c4f02447494c29867e35d410f8e2692ff259c8c3897f218a061c6144f498ea23cca763c2191b013aa6a37899a9d1b0aac193831a9c0b03ac31e4c498ca2184c93180f7081231243288409165200443ff4df19aca18341a39323021a08fc1ea8a41075e201c88289030d3631842b64a4193ca307444d938f1fd925f63268c0c9267184c337880d0c66) (ReplayFast.packedGroup 6 0x275c0158c1d1de2262426e90310a1224e4a39943f0d3a21cc22b845b159d08be117826389ee509a117c6af009608bc2fc812d0196184c31c90c10c9e505c3f28fa50b1a13b400f825f04c61f3c410882d065a21e2131cdb906c9097e37980530ac108be0398511032104b635886af0096184c0968ef9002a005c722802113621c9427487db0422273c4e689d718c22d3c46b8c5d0da213dc117926d218247ec06883d9021a3fb46db813b149a097c64483ff2b0108be63086b10d5e005c00a8ef9136225340258535218a1cbc438412d8d621abc24f812d06aa08bc9238daf088a0aa47ab422f8c26012c93683551f761d1c24f86b10cba01cc28881ef286243047d280d10fb6273c4ea89d71d2e31744c490311682016c2308677088a16dc18385df09960f341ff891b16362ac45738ac527261e5c0868262825b127c0968821045e4c4c215818716dd08be025807300ea1444925818716de1f6c2278bd0825b184c096822f0857012c35786b1262636bc045850d1f76127c29a86132182064406881ad02fe399c3ed868121f60cf44e789d70ad20a541838c61131e26242659031079a1c143688ad718ca44e41c082d510e104b6025851100ea01cc309812c865312f4261862e8323184c31c8b55218104b6117924a80970ca409681910ede261c0338613009602442fe86e48097032c0258329025a06443b7898700ce184c21586a525ea1a8c47b85a50fee1f0c3d345a5a55243a2215c329025a261c2d24191931606ec065804b160a2c842f5898715f22a6c5358a33025a0ca437d8bc30d0a4bd416287351daa4da44038bf10a06277c4f4874f0eae1d644a8898905062cd457588df16ca1b1c1a3913508b206442154bc38196012c4c58b05164204b4194861323864f8c5e1874f0e6a358a5e1c329009604b48e180cb0c2619f40c189c30d9619e42c0817900ee0abc048913f011e261c0d281d529ee20e45b482e905da1f1c265881f0816500250ec7352909262e065804b160a2c844c3812d0652169434291a4930f012c19480cb12ce1bdc258cdd121d1098699793288357423430980930b0e06ac046871d1faa03c450e8d8880970ca4025876f0196053c096861304c2024425888390f861b9435292f50d4623dc2fb8d4b0e351b968e186790cfa16040bc88f729ed12c624b82618652012c30984b100960984065814f065204b43b785a50bfb1a9435188f70bee20fc3d945a58c26470c9f192e489631fdc3e1883f255509860658329025a4ca403a84b080971694065812d130e09842fe898b0dca184c3ed89cf18c2012c5e18b0293c704341ec914b13c52f0e39a89fd8da23dc474d404b8c26012a372c12d0652184c3ea828306a6442c7d594cd01121c4429ec1830d05012e3ed89d5199e4d044e688d71706273c29e8a67145e2bdc9e58ae90dc60d1c372823f048a3bc48688fed1b02012a29ec7db13ae26244ea8ccf0bd6149c29e84f7227e1a146e5498ba662005400b80190a4e00842f587db139e275460e8ccf0a7a13dc97286852342201a4c3c5a5065204b4994846700ea0d5424690a08def1de42c38b9f0ded207e3098f3e8b4b169440f87db139e307478d8cf4903f16942fe80cb025a0984194861305061f6c4e78c1d103e125c41c87c3130e2b444c58aee930f1f6c4ea8ccf2682273c60e89910a62184c4c3898b15b2284c2f5910d0a4e14f427b89fd0d0a359a4fec9dd1426292c5fd808903e23604778498b846e39c439186850e32470c33e858129ed261e3ed89d5199e4d0474b89cf183a26442988a1b15ee2b3c56f85270bd60f4c29e84f713ba261c34292f5058a202c87990ab08ba09646b992af0a063dea4c3c6130cf219f489c90c10c722fec2c081a502f2113c3be80fb02ae53dc17484ca903f4b6486291a1046d17f609683290c262d0c2c381ab0d4617f22d2c261025a0ca49948075091a118c7328f6521421bdc4bf87c71c8a4cc41e98ee50fbe1d3c6ab4261825a0ca43bd849510721f0c130868525ea397c2634261825a0ca43bd849510721f0c4b3808f0126184c8e186790cfa4b942c08e9f103d04b635780cb04c237bc0968b21029e4a32096c0cb04c22c142f583291bde259c57c852705e62a6c5358a330c26169429e812d09ee2b6c89f868525ea19b45e191a28b4b250449f8ccf183a235c5a38987221a192c3ab89fd0d8904b62f590570d3a149c2a18f4713ca277c4f4889b168e262432587570259098619480cb0d621abc130876f029e20fc3d8928d19de487499883390a4e1f6cac089d5047e2e0c37142618d621abc3ed89d5139a333c5c188d704c24d042d28ef9002a4cc400b9083195624ac010805b0a4e3c7c68d88af0eae4874306811121c916963ed8261139e307463083290b4a262c34292f50cda201c5e1c7232a21262e194877b01961ac43578613227e13dc5328e9f29fe262c1ac80f10c76196c20082850731169606583290ef609843ed89cf183a184c2d2913f0d0a4bd4336880705561c8c38e45a589ee1f6c4ea8ccf26822f0c78f88cd0206016c2d24f718d0a13dc89f42618fb6275c4c489cd11ae27545c189cf183a1ac435783291ee2098477c92d9002a4cc400b90c520b644144a6892b006a008478f8d1b115e4154655426186523dc43ed89cf183a098467acb0315a23d1c5774789aa66))) (q (q (ReplayFast.packedGroup 6 0x98c1ec91fa870f04b44b387db13ae31744e688d7169e391413bc04b07a6098e30986392182193c06891fb1b6e3fb4312860d09c2293429581e3167104b60658613025a098c58e8b2104ee13dc39287511daa35ac342898d22d619e213bc0cb04ee098c58e8b21025a012c29a861f0cba1d441c387d509e21a1439285a50bc62fc21c3c0cb04c62c8458e875104ee04b4033804b0df2507c29a86130c3e19745758fbb2502266c4db8e2f16c2510c3c787910b7a08d4564831d0b4a0ffc342828b0cfa0a5c86083911451098e131838689e3184c33e84f125c90e1e71c80cb04ee012c37c941f025a184c33c867d28624b948608fd7012213c43e387db139e3074a1f844f070e42fc12f438787fe458c1ca8227070d1be613b80cb0df213dc3d08b1d16421c948b7936c8f43098c37cc277009614d4065861f0cba1be43428fbb0f422c745908adb15f24db422a89e713561d447df8f490b7616923d0ce390df117462e884ed14851be609685cf861a012a278d38703aa20e2233c40b12750e1e039857d01120622186c6131b9a207a13bc0cb04ee2c745908725153628cc309830d06ce1054096804b0a6a187c32e8751250226dc3c8878f20f6178c2d286850d3a19e42b4838705a2247a13bc30d025a012c13b85111f76119c31b897514b1119e0258511248e0d5430993ef0b9e4c5a13bc30d04ee4bd4351846709e2061c8c3446786aa119c2e7c2ad261913c6186835504ee4bd423386f90b3a1a8c34280cb025a012ca0f8705167a02343e184f11dca173c8ce825e8e0b0064a6046f9893e464a13bc747019604b4186804b283e0d5430986790cfa50c47eb81850fb6273c4c786f900ea119c38290452b423d042c682ad04523b942e8924905e21f0c12f827727d91c167d78ee68df3184c33e81850cf215a486094311f761df42bc86f908c236ba37cd28324263efc0104521803214822fec04b0c9e006c683430d825a012c29a80cb0c26187c32e830d163a2c843928751250226dc3c785e30b4a1a1433c867d16f615a40bf8b9b13523b2451881908b4b39f476a89e7135613745cd459d894206148b244bd9dca1f1c61a430d9c720c321c3c701173250fa186c613025a19f40bf8b7b0096098c0c842b38d621abc77c80170a410aa61ef9138845f2b6422a8af6825b032c0968b21055213dc1c382a90096144428684f7045e032c0968b1d164237bc35886af0c2649b49c68cf91ad616746bf875118c22084416844f136e134418e9552855308bc065812d1bde0bcc5908b1d14d628cc025941f156a0aa434292f5058a34644f489890d7e1b040f281e31fe50aa6117804b283e04b40658b1d16421c946f782f3153628cc30990c10ea20aa457c94170ad23f5c2158fbf04be26ac4c7825913ce26dc83d8791220a4882154c0cb163a2c843a894311a821c946f78a9b0cba127c1aa8747123626dc3c785df0552113422286770b6e491a154c2a9056601dc8f689c2845f032c0968b21045e13dc18683878d0a3b52186c22f20ea012c28684f7019604b456d8b1d16421c945358a330cba0c3457c83410da2448c3a88eeb131a3184306860b0a5626944db8fbf0e0641ec80a8570861b1ac43578e0f138636bc17cc44f1afd08be065812d15b62c7402585350c3e0be43428d1913ca279c4ef8ec91c063a5c117830d15f108be065822f1bdd0be6065812d15b62c7402585350c3e0be457c936d13ca279c4ef8ec91c063a5c186c45516421c945358a331afe1b4c3a888b5247e14241c3893485f3032c0968b1d01962c8406587251bde127c186804b0c260be4971819085f31d44392830d082a2b6c54d8a6b1466184c19e835b0c7243040c884bd15d6193c068818f052a0974381898f136e4e943c8907b05f10c3646d8e0f06c6061c14a8569088e1c1422789ab13ce35a2096c6b10d5e012c29a80cb0c3e1974096874f061a3be400a8017004226c455092cb285a178c26ecda7174237d2186c04b025a20a435886af0c261374186850d0a2241d42ce8e390d011676712808b06ae1f3c10182c109e7491c6d7430d9f761f6c4e78c1d27ce1374065804b025a208c3588d41283e07bc186882f0c2643043d094171fae10ac12f83ff09a513760968313009620bc3a784dd0a6a187c32e84f30cde1a8c87d44dd825a0c4c025882f0e9e14d430f865d09ba236c27944dd825a012c3a786b10d5e14d430f865d09ba1434288808b09e64c4c6d744dd825a012c3a785350c3e197426e84f3a95a1f6ca1389cf13aa16745c186dd09b2142449a894b09e617046fa44f3931e30747dd870128a913760968313009620bc25ec6130c7243043278a5f0df10e2e3ea84a326925322096ce39025908be24f913a825b1ac43578613025a08bc77c8015002e00844d887250fb6273c630898f0da213dc86088c9282d0e1e7638918845f08bc1c3826328610e1e0968fbb009608bc35883870a1a4a4c9c6808b14420d5c4ba839a870f1d1c0658613009608bc936812d0d6243046a0941703de3f5c24a842b04be0ffc19683871042134a1c3c4950c260e1c196808b1ebe0d5c10687ce870f184c279857d0f9e01dc1c5838d070e0c9c9ad84ca885713b47e543658b3a165c35f422f825a08bc131804b003a006c35785350c264304a0b80c10b1a163c3668d510c3e26443ed9427139e) (ReplayFast.packedGroup 6 0x1dc02885212002273c4ea8c61183a2e0c13d874f082603445d786852aee1b5410f8d67158d104e80089d51706273c6308fff132255dc36a8fe908aa51aa13dce17211906260c480cb009601fc05085110a1a13dc09686132b0a1b2c00b882f26361dec3d082730e362da43e3807703de0ba4176820f2a0631dc20984ca8313012c03f851124b201dc32780cb0142143427b812d0c260624033827a8313259c5c8958321d10286065804b00fe04b428684f701420624ac282ab8d621abc36580170ef62032050c0cb025a01fc27b804b0a1a028435886af0df21dec04594ff0e46348c12f4189819604b403f84f70096143405086b10d5e1444309864f24b2506c03b818904f7456c01f80510d96005c4178521098e40043918a388313012c03f851124b201dc065812d09ee143405086b10d5e004437987230e120ba4171818904bf2b6c57c94d70da106263ed89cf18c228b42d2808a81431abc4b38b912b0637ba03fc12d0096032c050818925ea1a8c03f941f04f600741ac80f105560acc25e825f0ef206aa12fc5f90a66097a25ec0f108570d648f742b3a1c64bb2155c61312ce1bdc935427b809601fca0f812d0142062435192f50d0a032c30982ab00ce05542fc82b3097a10ac3a784e10aba18cc13d44e18a3a3aec157cecb164109ee4ee856104be022411586cb06ae0abc1cc827b041d10ae97a86a52a5a022429986cb06ae08a4157855d16d23532159c08f1d0e14cc270825e85571a8c09680cb12ce1bdc5c88dd108560064874863300424e4c1088a5880ff012c09680a1031201fc00e861302860aac216806705661f9438242b38c2618cc52f86830b0e3f5c15947e5819604b405081890c26012c03f8143055610b405486850e9e1de43fb80150376060c341871110f253f45198a9b15b62ad4a698aeb0a5214ac4f283d1021a2ce43f248798faa4452382c0cb025a02840c48613009601fc0a182ab085a02a497a86a50d0a0a0c2cb81bb29fa28cc54d8b2115b62ad4a698aeb0e6a27944f392af113654046cb4597825a10b400d80cb0c26005409092dd070a033c3e18167107211c4a7e8b2115b6287457c442d8dee374400a41438c9e381203fc1890d46184c09680a10286012c21681550bf2032c15592f5058a1a1425e87050e9e1fdc28e89dd04be022412c882f29fa28cc54d8b2115b62be455a94d315d6115439a89e513ce0f4476a8bf11e6a4abc47c807f0b2e3dea417c7d522151fde5ee87db1f1e534a382c0cb03121a1405082ab085a184c0968155097a1a8c2fc92f500960a0ca9685330112097c36582af044a1c1411a94fd15b62bac55a94d307a2043446747e59c0e2762382c20f0bc31f1c24b8838897b43a400b8704885b032c09680a103120aac97a82c50d0a1bdc5c88dd1056247ec4bf90e90032391469083df067e24ac01a8021129a04344e789d5139a275c60e8e97169e235c4c48f9d16ea27648a58471219608fc25e89e31fe61d3c474842c828702840c482ab025a1a8c97a804b0196184c327863d0856050c0aac0910b0e434a0a1c0670bf249842ae814300a2055428e85331bb2007c2c4924504a6276c1e0874f1d7614862f08b20885704b402586f71722374429042ab825a1a8c97a804b0c26024c04789670ef617e4033828308560aac00e87a10f861f1c4ed81210a6619cc8b8855c8f43125441c42ab825a024c047896708560aac3bd804b01963a1c04594ff0a660ba412f85a5892a3d7a215c0670096184c327863d0aba03ac7438532831302840968613238619e433e858108563504a1880770312169497280890b9f1b2c1ab8229055e550ca0045a5a7c204b20c4c08f12ce0622215c0a10b9d0e1e4f1910c856714cc2ae40a180961abc35880a125ea1a8c2fc82b3283e0e1c77c8017002a01142d243878096507c096866d25ea1abc3bd9511101a438c17686c91bb238a42d242b381420acc06586af01421a8c2fc866d25ea0e1c358812d0096281c37c877b0556544440690e30f96376412f83271fa210ac2ae84951ca51be635886af1bde4b6486291fb23420f7c8d9442b8ef624cc365880c85671a8c096804b0c26193c31e80eb05661dec40686cb205d02861c3812d0096184c050926d1a8250c486094170b1216047eb842b00ee169635886af025a012c065825f09c2357400b8e931751138604582ab0d960d5c67e4327849e14e2154c99115b2292c5528acf159a44345ba847513c509ce039807114921d342c4950681430e1c35886af0096032c30986390c9e02846f792d9218a47ec33d834105510286050882d10421f0c096877b070e184c860941708563f5c2c08589009618e432786b10d5e032c12f84e101de0cb47ef807709a20bbc26340c188ea2dd2050c12d0ef60e1c30990c1282e10ac7eb85810b12034402586390c9e032c35886af04be138407780c1017a3f7c03b87cf05561c3413980a116422b6c57c8aeb156a0f4439a8a3c81431f6c4ea89cd17062d3c46b80a084e7128c9b540a1864e264424a831b046a09cc371844f014213c610392ad1549028689c8aa501422b32270c6130c72193c8608a5f0322022c038889529fd0e1e35886af025a032c4b38b911bde3be400a8021129a24ac1c386851d350e1e09689670fb6275c62e89cd11ae2d3c5c88e450096184c1c3897f24da)) (q (ReplayFast.packedGroup 6 0x1d3c1e687c30f8e0afc1759401041e102c11a8013163a2b6c55a8aeb2502043448189d8829320fc7668be70be6339c3d983370e95050e03f883f1a7213dc3098da5091a20dca7787750d060614a2c40fb8142032c025807f029e184c0a18149107e33940c4874f0eea064434286a525ea1a8c19b8999092e06ec4c8814f0c2603ec0098a3315362c7456d8af924e22ad4575928108aa43dc08683d1120625b4984860d22963fb414f8e1e80271f6c4e789d7183a2624403880b0e46113c3de801309a103ee4c8864f03d618f426984d101a20f34205844f01f606ac39586a8832301fc30989eb0cf9062603f883f0096184c99b92e50d4a4bd4351833719ce26620acd377133105260a180a10196012c03f814f107e33942468149106e20d43ba87c7061a1a9497a833708c616742688daf099a006474981ef008a05642b1414980fe012c30985fd13a6061c34185f3246d050e03f8d390143050c03f86af0d62028400a87770196053c30981890d4a4bd43378637065620fc24a87b51066438c3e384d1099a033c0a48fde831301fc35786b10142005402581430a224e340be80770656062483a87772836153c2a984310f75050e03f86af0d62028400a87770096032c30981910d4a4bd4195883f092a053c3da90e309a2050c7ef419180fe1abc35880a1002a1ddc00e80cb0c26062441f8331029e3e4c2c6927e8313007403f804b1c1e16342fa85a924ed028635886af0196062427b94b300960624288850d01421ac4357808b06ae13cc949819125ea08a4a3c41918d5e1ac402585110a1a022c279907500fe4e347de941b22fe153c93b418981421ac435781891df2005c4d8892b129a1abc358804b283e47ec0658def0c264d8c74287db243a273c4e689d707b230745a788d718ba34643428262831302846a086b10096507c0f7807f03124bd4195883f092a11ac268418981423504358804b283e07bc03f90c1107e0cc424a84d3071e13420c1c30f0889028635886af0196028427b94b30096028428680cb00fe1ddc04581830d0a4bd4337832b054e06240c8883f092a14040a787b50e4606ac56d8af915d61d8c56441ab9a6640020c8c49f104d062625182510635060e03f8777014241d40258511019620fc1988495029e1eec41987b50a9e1f1c3a5938b283505463ea84a304a20d741e540a18d621abc03f804b019602846f78ef9002e26c400b8e93008a43143958ead12f21bb42b185610c9e177c8fd8d2107be275c4d38989089e19ec36281e1107e0ce469840a180fe1ddc065861301421a9497a832b029e20fc24a87b521c613342688fdf02b2054431e412d87f2014419740fb95b649c452e40a180fe012c0c890c1107e0cc424a8a1480ff04b4025861300fe144405080fb03120d64103806704be09cc0d58091030619f48e9863122b612f402941ab802a26743bc81ab25e909ce025807f0a2202840c4812d01f6097c3bd827b0f861e8212fc2730e990626025807f01f60284288850d025a184c12f81890112173c270418980fe028407d825f019604b40c484f721d2338c516425f825a012c28685110312184c04789670ef6022ca7f83570e9a0bbc17682c1073618dc33e40fb8142012c03f8511025a184c35786b101f6006c1ac80f1002a1dec1c5825f24363f44067867702fa01dc7fd827385de0bb4714425fa5ea19b41598ffa81f71ac4357804b00fe143427b80cb01f654246f740fb825a012c03f850d0a22028435886af0c261dec04594ff0d961adc155874d05d20bbc1398821105a49b40f784d0814303ec050812d0c260aa412f828310f21de4388853d0029097e15480cb00fe03ec27b812d0142081c12f8613070e1de42098014870f0aa403f80fb014204b41c3842d133a1a1435292f50c6e165a216c0cb00fe13dc07d812d0142081c12f86130827060ca89867c870f04b4103804b0a22184c3279259243603ac03b83870f8620e44188497096612e400a815f0b0e1eb21c3c04b0a2204b41c28a49002a19cc08a85e11ad90aa6065807f09ee012c07d812d0142081c12f85110ef61e843e1888304f74b4c263935e840f259c21640fb825a1abc05086b1002a259c03f84f70196097c07d835f064e348c11d8387043e0aa207dc07f09ee012c09686af01421ac400a8967019603ec12f877b0036125469182070e464bd43369510840f13dc3ed89cf18c2184c69194cf04f6081c154c73515b109ee27b8d2304760b5c10887db13aa2e0ca5b89cf18c215dc13d89d7131240c44e688d7169e319460e82f30a6a0aa410f8387065a104c11a94fd0dbe1b8c2d084530e6a171429d8ab2882714442868e8d06360a34a2e8554870f1cd4563427b9b3a2bda07dc0cb009601fc09686af01421ac400a89670a2213dc92c921b00ee19b4a8887231a46097a050c12d014203ec0c4c6130dee055207dc0cb009601fc05085110a1a13dc096861303123744044882f09c201c412f838701f609ea1c3c613025a012c03f850d031202244178dd10142032c209425f96421cd412f427b8a22138403381bb09ee184c3ed89cf13aa27346308c1d18ca2e0c5a788d704f61d3c36f82351b2a0e1c34285210aab155431d4387807626447f590f31f0e2f5c11f8a7715460e1c5634521844a0ccc14644e1aa624d7a209c0670a2213dc327925922b6) (q (ReplayFast.packedGroup 6 0x2fbc60e81592afe521ca398dbf089e0fac1a98cec82b3056434b8f1d07d6378a160c1a50166339441f84930faa20e49c38bb1058208d43a78d5885830d6c24987d523fe2a620d2c2c10026197416d81a50c020bba18dce5b061b07fc12b42ef8fb6273c77882ef15ce0d1c57a42ef983a4b820d2c0b300ce004c5858ae300262bc41a3883f04a202cc39587db139e405c60e8ef11582201c40482370bfe0ce4342844f15a619e433e884f19d2069216dc25b05b60522160c65d002602cc160848d17620944131848d107e20dc3a788350f8e1f1400982ef08c22d04222817f084a4eea177c6970c021f6c4e78bef1b7e3074778928110160dc456b42db8d2e1e1c3008fbb0fb651244e789d5139a31845f78c1d11ae36fc943881105522b9c0cf91d5255e249428382d51c150b460c28fb9148615f434142c1891a2b8c099825b158220fc1eb88370fbe1d3c61742bf95d20f4c56c42b3852e34f20a4c14919a50aae16f82bc855314ac60242a786a604644d6429f8e520c843c8429796a22d7a13dc03d007246d2128c013018a094213bcaf115ea341457b427393c23f5c0a786590ab90946059801304a2025c4b3849f1a7201fa12fcb1d0c022a6c519927125c23a644f2834b0692226c8ea884684a3094412f42638fb6273c60e8fbb1af1097e0598d3900261f6c4e78c1d18c2097c578808f01661974586825b0e6a249474d877b101208dc10886850f42113c56987c50f8e156212fc2510166259c009865d1a72096e5858a8b14462c343ed87270ea2273c4ea8c1d131e3a5c5c18e7d290e3efc3c8878f1a5e1a6c34e82d10b7636ca101c353078634b41e54199840608c20a7cfd726f102ce00980c50d621abc05980171df2005400993251bde4a740a7921d1c8a1f5496c926f09264314450907c829f004c9928017002a01144a6892b006a00fc0508021029e18043ed8ded194a275c99884f7131221ec2b040a18fb6273c4e689d717de235c4c48dbf211630143608199021e14ac294811116721f6c4ea8b83139e2fbc300901901421d6436f40b380260314059412780723b8a059c1270166259c009809704a30bcc3ed80fb8d2e18044e789cd13ae315c5f788d713123c5c6df8c052116446c35f86c10b7a03ea0c4c601200d02ce09389670026025c24a82f30cba288c5458a5b15e2062458687db042e273c4ea89cd18ae2b8c60e89171706235c78b87d5221a2294128852b04f202cc3238d8104b62b4c9a48ac1042a4e4a12dc013161a259c7a38af08167040c05981c700b65014569425194b6288c322864b1b02040c3718db904722b020c4c013024e259c04b84950ef6062210bc3470fb6273c4e689d718ae30745a788d713123c5c876910d042e14ac13c811108ea191c27583b2842f192c7f681111c9e3fcc86c4207909a26ba0d5c1bf1dc5049e00980c5092a1abc0098127012e01fc3bb883f0662053c3d38f930f6a1f1c989938b1fba50ba03fcb1d161e2c849438c1d00fd049e24a81270eee062641f8331029e1ed43dd87230bbe06220c8c4cd09a64c4c99682ef035e11ba0c4c7db139e275c60e898910121b140a1c44f20b1049e00982f30286062453394e7024d06266828a632afe049e3ed89cf139a275c5f788d7131236fc8458c050d82049c29581bf26f5056660e92868293441c57b414380262c2c58687510fb61c9427489cf13aa318474b8b8316ce1e445b0886b059e096c47840fb837e049c6f340cb9aca2ad2050c5290222043c8398e1f0e72085c6d8407f8ea2180443085290a562a6c519896d1336422c5b08103046a2e2457587d51d9d012e28d8b0c802701fc009876f0196053c02586a525ea23dc41f8142809703ec05080cb009601fc00995890ede184c5a1867d0dca43a40a4926d19f220fc3d8932d109e20dc90e958108e2123416d834725b1052630980131686032c07d80a100fe1dbc37280170cfa059c0a7899d2386431441f87b1106e11c42468e6f25b24954391948481f7028469c807e8143032c03f814f00261dbc35786b1107e02846f78ef9002a005c495894d01f61a9497a88f702870cdc3da40fb80fe032c025814f01421dbc3d8921d2b12184c07d90c524da47ec1ec87df139a2d3c46b8db71fda1efc305860d0a5629345ba8b3908e211d4a7192d881f701fc3d8921d0196053c41f83d30fbe273c4e689d718c22d3c46b8c5d04ee13dc36886d50e46087c92a9580814301fc41f804b2b121dbc3098331092a02843dd86a5142a43042a7863a814323dc03b832b0f69004e03f804b0196184c0a780a1002634e441f80fb0a1a14440a1932d029219e434186a525ea0cdc6738159034a320426840fb814201fc41f8d390026032c025814f0c263504a0f80fb0d0a4bd4351833708d6339c0c8818913321d3c24b84d1099a07840e583cd07fe1a0c02985d10ac2177c0d58b1d0d8e4a044c141ab8fbe325c4eb419188d60d54246859d140e134207dc0a100fe20fc0258013283e3504065814f0c2619e433e8cf901f60a5c0c8932d0e9106462fa85a919461ef42b0833900a503ee025941f00fe20fc69c848d08c206145e2883709a2411402987750f46482a009c0a10196012c03f814f0c2603ec28685111a7220fc6728143029219e434186850d4a4bd419b8ce7294606940ac94a5266e0224269883509a2) (ReplayFast.packedGroup 6 0x5264e082d113ca226c0a48e9b20062c5a0a4d003162903260a58147081603240a4839d2606057c24688a709963a949cc81d304e2080a0afc0c90816194c0a3864f029601440a48389073a08449818013020613cc2658281065a270428d87db1da614044e7908302be0b0228dcb21162e249493990028a031f6c04b94ad139e4d2c5f785cd0bae34746e744f3892e124c0918359072d0e2641f884e82930324009840b0296193c329844f08c20524108838909e6140419c883f19ce3964646849718ed140627587db16422c3c58b89251662477a279c01304ea1bb429c84eb0fb62c845878af915d6138639a8d5e82930324028840b028e13842a986ed0a9a52a40a48359073113ae4e784e9983a0b464e0880a82934e0499681231f46052424b808f04ae010414484c1106e4e1c2bf82d109e913860a384a38816014472d828f065a52a412b814986ae0e62064c1030ca6193c263814b028e102c02883390dda396472d81ff077a4cb423680c90bea37ac02086cd094623dc98087b68193089c32781470ca6040c06480410a16131c02886ed0bea05242b040c98c9e051c32981030816014408b84c70dda17d40a480c8898f3824433943a8193089c2b084f713c2142c2d985b10082032426383390f6e435414844c79c1250eca22929b2a7227021dec4bf0522132c1de8256897f024c047832d052231dc26544bd881601444cf85650ac607b42d5832fa65a4dfc03b414984c6102c02881490522396c0ff832f09663c2408b824f210614b41df44b384ae024c04784bc865f0d641a98257011e048a0a4c51d0206102c19c832d097e1304264839d24023a4409c821109660d641a98355008a13b429687831faa0cbc0a48b2524562c3a0a4c4e9029112fe0818263081601446e084b306b20d4c1ab8f6302460e240ec81eb099d12ce19c943b236a38249f884bf02710efe02082af824609ce113824d051d098e20580510f861f143e39303073247bc113826305220ce419684ab098212fc794813902b60abc84182730fae045c020852d271109ce028840b2606098c14884bf02b60cb43e387c323de0e641138339095613047948139055e420c3e28e85024600741398fcb243d0abe08187c50f86046408a81db0fae0104009883727121d3c28e89c1055e46d404b426384c60144205815b077e1f1c1cc82270966023c12b426388161f1c1cc8271044e4c0c236846b08c247bc02881eb095a130c79484c71f6e098c049824f062e1f5c00986b5106d098e6c787c304ae35743ea85ef09c215842ec8b691f2650ec1318e0889c313dc4f085b325b61ef4a2244c780a2052c1df825701260c5c7c98b85097b14cc25cc01d024512ce205930308d611846c7846d0f860144748813902b60efc3eb82570026024c17983170d6a2da469c825f138252b212fcb0f04be2baa139c40b09464c0c23584610f86014419c832d098212fc00a8f290272056c2f781170ac209cc3eb84f70b66004c96d89c1289112c68808b22894704540f58f7c893f02bc0cf8b5688eb100c7f744738c062c62237c7bf06960d2432491d51c3d114e30f80c488632bcc11b8ad4885b2be451e8ada884b208c41281de8827169c03b43b9aa8a47521c5c1c1037e0eb21c3c85513750cbe58f8fc316390cae6928b1086430d2c5af431f80324cfa177c77b1d650a8647282a085a31f1441a4297888a26ac76c42518faa127441a42438032005400b89b0834b18041e98e01139e27346308bef18ca235c97c911720320aa48ea88c280ff07ac94a40138026031403f415998222bc20aac3d1053902ce0c28a42812f3a6c586407f8026056404b815900fe094405981a50ef205549028493002601fc0ac81a5016609443bc8155106220fc3ed89cf05a2004c5788ae3161a0d1c74d8ef10d0a17fc5a141558b0e1f0c3e283850e42055400d82ba82bf0fd408c81eb02be40947be86548447288c5458a5b15e22b8c99281bb092e096c58687db139e27544e68c1d1706235c88681c90eae55a20e4cdf91a5e360414b41a582b201fc0098251016606943ea849304b620e43a787db139e318460e89d51d2e2e0c0e4827b13ae26244e688d717de34bc619821705521a5c8f09105147e202c40384572342167c5b28d3d03762cd436f82430ce107265118a8b14b62bc49928b0d220a06ec36f907b21da1cd4492878d046e0c7c11141a58026056412881a5092e07245a441a5802602cc03f815904b61f6c4e781a505a3085c34b82c19d36441a13bc7592081096e41f9526842f473c57b41a584a2004c5118a8b14b62bc45719325068e06ec3ed89cf13aa27344eb8c1d1de22e0c5a788d7131244140d286e30dbe190c3a783b3266e11cc41f821716190696306860b048e091459c8d811c3e3fb445886dd03ce16fc362415980fe0944059801302b212c43bc8587173e4b9ca2986831f5a05fc0c3807713861b2472a4159891a01fc0d287c30f8a1f1c0ac8779137e2d0c8718e55214105660d280b3176201fc732801304a2006400b81591cca1f1c3e287c31e560ac499383b91caa1ab20d2c0b3176201fc7328251240a20e400c801702b31dbc0108013239e4c9203fc01302b2025c0ac82510166004c246807f0f4e20fc3e288370eea0b448744159834a0b043ed80130166339441f82770cba096c30089cf139a))))) (q (q (q (ReplayFast.packedGroup 6 0xa045908b0f162e1cd491381311eb9010e064840b029e03447be81eb08860cbc02881230ca6128c108822700860a4419c832d02be270c04691a11b61057e285815f0031010e064840b029e03447be81eb08860cbc02880430a16097c63b815f8a5a057a12fc0430246194c064840b029e03447be81eb04c6128c1388217055e110c197864f181e1334111884305e60c5c7d9827f0bea1edc27784ed0e461d0c2da867904be270468142af8192016c1118093062e0c5409c8838842f053c06884a304e2084413180c908163df40f58443065e048c3278653089e118425684c3181e088c049831702723e4c41b8e0928763c0c3ed89cd17c2085c65984b0829f0324028840b029e07840ad80e90246193c32982af0a3a0b0418d844308160ce43768e5904fe396c00f92d48583053c0f081230c9e194c064801300b60b0419c86ed05b50b064e083290fb6273c5f783bf02660b04578432996422c3c58b8735077e32647ae42af8246193c32982af00260ca4587922718e90ca63ed89cf139a2fbc46b83bf1f222c2216dc42b04450abe327865308160ca411a82db067239620a7c1230c9e194c205814f0a3a0abc19c8e59046a0ca65a58b0f0d2e31d2157c2af00260b6e704943b198a1f6a0a7c1230966054c0748443077a053c049864f0ca60324205805105b60ca414882231cb607fc02d839104fe210c42244b388860ef40a780930246193c32980c908163df416d832904c6088c6078353095a0e5a221c0c9081603cc0f68f7c877b0324028840b03d6056c04781230c9e194c16d83291cb6088c1c884911d4d0ca619c82af00260c6e704943b0fb618044e78bef2421088e205805106360a420a7c1230c9e194c064840b00a2088c0748015065e0cb46dc814f05b70524157414f802a04e41488c771cae0c3c0a785f50f6e16cc2b0414f855e053c32e8013176250ec16d8e6b0e39088e028840b0446048c3298329077a004c0a4827f233210ae06480510816056c19684bf0722396a1dec1230c9e194c157427f881601447b7827f00ed0ca6028840b0446048c327865302a60cbc15781390c9e194c0288013029209fc8cc814f28c2510428586790b5a158213fc40b00a20ce42fa8e590ac2142c02141238192102c02881610246119c06880f703c20ca413f842b018a05241de442b88860ef69308563170a16ac7b7807684ff0324028840b02c203a413f846703d60ca411181e101ee0344091804509de13b41de842b08871bbc157442b8192119c028840b02c203a409180f704fe0ca40f58223008a13bc27683bd228e00646dc832d0a3a078406892611ec60a442ef822b07220e3463b8e57061e01dc22185af0bea1c741578eab1e063824300935511da547c57d43bd818a052433c900d24c10ca613f8051081603240b080e901ee03440918329002603140a483bd08560ccc03b85ef0af2159c27b85b10cf250ec66d8e0888570324028840b02c203dc062814901d2048c1488e5b03fe010c11592e70a5a27449c480768653024c064846703d6102c028842b0dde295c7948329099248b4680442b8192119c0f080510816058407b80d1055d0ef62058051067217cc1488e5b0aca07fc2968042855f0abc140c2810fb50abe587922712c20efa13fc0c908ce0784028840b02c203dc13f8ff70bae173437686ef0292157c27b82810fb62c8458792271da90a064eb898913821b0213fc0c908ce07ac09c4223844e2e9400b42038a5a04e635a80130d75048e20580f3022b07b44cf40c98272050407980d1022a0d4c091811705021bbc0a486ed0192040c2058051098e0ef43ea84930bbe2814a9f827f0406142c296855e827304541a9812305021bbc0a480c90206102c0288223133d048e064840b01ee4bcc31e91ef0b6249b208ac0c90816045409c80f725e607ac31e926d024616c4215411585021bbc0a480c90206102c02881150c5e088e0f08223161e1af4584422384462c5c9138ddb2005088e3ed89d71312273c5f791b50a3a27048f08f210d8d05260098078822b0a0437786ed0192102c0288091011e04540f581db133e034407981490a3a151c2a58dd90a6613b400f8223055e146435342af80ce1a9a111c1d9040601d40ed808f01224e64aa385b7055e1d1c5a082bb0e421d3c25983bf044512ce5a3895e8293076410180d10dde040c0a483e50a16157c2ef85ad0b4612ca0a4c1d904061bbc37681030292157c2ef8fd70b5a12ceaa383bd877a1f6c4e789cd17de235c79d83bf8c02270431443bd961e2c5c8018e3724e9052600f810313c22e8caa393b1089e0522111c223161d0abe421943b099e1f6c22784ea8503032402882af012207ac09c8281003e39ca140c0c908160abc0f5899f01e6034409c811900a2024493081d303b2040c1f282811ec6158c108838d04560e4428e8dd909da01dc5e285ad0b5e551c2238ceb077a3aac7818e090c0231d4a8f9548877b2704a56851a855f0324081840b00a20abc4cf8263097a07b460683bd21063fdc29685d90b960efc2b3801b022e3d8c12b822b052201dc19c84c9096a144441b84c6877b032425e840b00a20cb472d8291044e093c25942af8192102c02880e901e6050415783e50502158c296908302460cb4648428187ca142c996807706660ef2101d32d0ab601da0afc5ef0ac1) (ReplayFast.packedGroup 6 0x7bc2678bc510850de61da90e900de4d5c3ed89cd17c2165c659921c851b0ed4874806f26ae005400c80170fb627345f08597243a28640d2804326620ed4874958b06f106961da90e90032005c00a90c5034a1f6c1e989cd138a2f842cb41a5a18a15e40d2806f26ae0ed463190e8834b0ed4874806f26ae1f7c4e68b4f17c2165c90e833f1ed2006400a8017034a273c60e8973238a31944a6803f125600d46ae859d063e0ce403c8769051a3e7413c821106fa116c7c68d3c8b3b01bc3aa93568b2f01bc9ab8019002e0054645953e8af3005c00c801523f6102c86281a512e60ed401f8d5d0292057a0d2c3b521d201bc9ab87df139a2f8400c8017002a00d440c881508e20c14a9f921d1e2a06944eb8989139a2f844e78c1d0d123e74264d099096b379c36041a5876a43a40adc7df139a235c42f406f876a43a403787da8143006400b801505fa0d1c8628c1312ed01be05085792662273446b90831aba01bc90e80131522165c8418d5d00de48740098a91076a43a400c8017002a00fc02184670816056c862864f01a20f4c99589c6814315e499889cd11ae27545c189cf18ca420c6ae806f243a004c54883b521d2006400b8015129a00fc495859d23f6010c20590c505fa0f4c05080d10702084409c82891f22400c5e084b5099214a45c4884b106d028600c8017002a15e49988043218a0bf44ea8b8321063574037921d076a43a44a6892b006a3edc05089c70dda069413b80208b3b273446b921d0026217c548459790be47ea050d0831aba01bc90e801315220ed48748019002e00544a6892b006a088c7db8339138e008434380a08af3273446b8013228a2a422b2d04b20050ed62bc801315221f442b29331076a005c00c8015008a00fc8418d5d0b2e2e14329864d23f6271c343883d182a43148c689c500de4dd22cbc57900262a4430487d10aca4cc409c90830032005c00a86ef0b2e194c3f891fb1d6225dc9ba8d652439165e2b293310b2e15e400983b50032005c00a8021008a00fc53491a117e23c8476a45978af21f4409c919a8af30ed48cc4565802e005400c83b50042159443a93568acb005c00a8019076a00842f580131522451444d898514d21afa2b0c4930781156677882fd21890ed66ae8019002e005401f855f2b0221042ac921d076a43142b086e9266208fc00c8017002a149c37189a111ce45144b980c5262247ec04287bf10ad15862b28561266115966ae8019002e005401f855f076a431447187c70806210440193af0c9a4d1a2b0cd5d0032005c00a803f0abe0ed486284031082200cac08559243a149c6ba89a111ce45144b980c50ca23fb48fd455f8dd6302a1dac55f018a2a441da9331002e006400a8b27138d0ed62af80c51522005c00c8015138e156490e93af23f61a1c1da455f8ab24874ac083cf002e006400a8045007e157c3e2823f0ac24cc437493af0c9a158c8fd84f7043e04a436a45618ab248741e7852723ca47ec3288c288abf15749988841205a47ecac0855923ca48722aec64d050115663e98d47210635741fb83c109261f4c61c8bbb1dad15563058ef08aa7006400b801519164b121bcc7db139e30745f78c61002a005c00c89c7253a14144058ca50c5a113c068907104220de49ca90c48a9f005400b8019129a24ac01a89c7253a31fc40c8f1508fa1f6c4e789d718ae30744c48f171af2202c84c93a2861b0c34149454b8d2e2c422a3c0dd0c5114f66a988148a734e1431e45218bb2159228dce750fb514663f08b8d1285140632893af00ba2c1c5658527185113ce0098ae5162a2c4c3b787b089df2a3c0098a9e815f30745f7860323be201c31382d9033e167c42c888d015e038c1b88ef0815f02bc77842db85b6300a276c0770b4e18e2263c44f1c8d12f64bd89e513e61984331904f088512ce0b18dc9185902f650080bd268d12c6aa28013094512b63958b128947180479b4443900e202c2ca819525f510ae1b08e7a877b51fc03b43518d120cb653e8f5c8653194430b8e0486372e2c58c4315a28a2c6216dc93f0583235c8a242af99862ada094c33f131a265c5a7886511fe2764135812907010a064208c5a84ff1a2c79342638d0e37b4581826319861f4459180431b2509d628e8e6284c71a1c6f68b030ca6295a0e1c7d30d12070c6618b0304be37b4586425f86a60ff43e99183207219444a287ff04ea3c420e1c25f16360d4c1fe87d30386006c00f8263230640e407b839925aa3c42131c6cb06a61f4c32e8a7883871a2412f835307fa1f4c1cf81250c12280406880f701d22c3437e8dbf09ae257c49686610cc636fc4b28b7712be235c63a908b21ae17040e18113112224c4a47857284bf097c60e835307fa318495c425f8d121bec7dd896d06ce0e7c3048a2f14ce2a5c12f8ac71eba43dc4f289df1d9224b436986d12166198433182150b26136c81b80b906a1097e3e98cc3228a2c0a118d0050c55085e0ed813882bf0a4414783330461053e3e587cd09e9032624883c08087048c329864f0192102c0a780d11efa0784021835904be057c19c8e59042e0e5a0afc40b029e0344091865301923df40f0864f02be004c704943b0fb61a5c6f2415f8816053c06881230ca603243278f7d03c2057a021c0c90816053c0688f7d03c2048c32786530086097e376814902bf)) (q (ReplayFast.packedGroup 6 0x1bce1ab86f28dfb08fc484435986ae0d6404440ed81da022237cd02b10664e1c37bc5db02711bce1aa835925b6139c04446e586c60222363c3df07a22c9457686b59082494a196cb191fc20cb2358c7710ee6005227ec7572af61e3a17ec84909fa2d920e7c355089504a63b788f70e121dcc3b880150e860bf424881cf0f3a1e6c3a7872308e204a457684d5079a1ad457d83470d62213c5c38aca8d632bec576847115ba1d8c565840d0d6208da35ac7730ee21582094c76f11ee1c243b98771002a1d0c17e8491039e1e743cd874f0e4611c424584d50d6a26440949133079a1d3c3918be50d8e1034a8546c78e9e1c8c3638723046e2ae2363c6c72aee11545f546c79336268c632890b16e63e1a094c3cd15be2b3c5f28af9081a103c86f8abd1552388c11f81288d6b1d3c39184711982073c0ea86850372372407c89c085fb1e743cd87990e9e1c8c8718dc90922113c23886b508da4c4c254880305fa1944326830d29b50bf64e082fc8d6b113c238932d10121ac64f289df18ae2f8440b948a85fb4b1c56e8aed16322c4419f82fc8d5f1f24356c71b0baa1c7a2d4c71b0e4216a42c546a987e630e2353c5b10c791a2e24c8a548cf7066c6f34677962203146fb866f8d0e2c6232cc64d09623592299c5331709181627f85070056380c301889f0eaa324c45e94b7102a07ec4f889f5125e263c74b913d0cc2255c05c85c1109a23844a785730e4a18145ce8299058d19564c2898312c6307484b8d0d23bd190e6c38b028c5f4d44930461b98c22fbc8dc40ef81de02222fec6390c76144452f945a8bf3470c5bd80888bc3226c4b184a3077e5472025cb090096313a2e8d239128d173e18481ee8b9b0ae4a4d44798ed611e440b45cb8d1216f68988f5c8b4b125c24a80148b4715ec00a459d85da08b22cbc7cd228515e63e383948ac7122c2224311a5a20c442b0c48b0029156655b83d915d9154e30d861901110ef657483d91565022e07886170c7d0226044808a811b0ffc7f7932d0779022e046808b0029153e2d1871889b30cac9e0417982f21a0224fd31309161342186c6eb0ca2494c027830d052110c67dd94730d1210c21bcc83d06f50c7e16e833a85fb180c87b428d90322f24801412ba5ea49b204ac219001202541be819f0255090e97a927e840f00e401d89d9149d06963e387fc8313205418288188213102c61d40ab8bd61a245f840a188062b32037cb0315663ca456340458b6618e201fc3f1072d00d65918b1f153a2c1a017c6390c7616cc3be401997c224b482840178e6a3d7200ac0a126ae01bcac083b521d2006400b80150fb627345f08b4f006a25dc017803f0aa6271201fc3d720cd00d61da90e901424d5c3ed89cd17c2206400b8019002a00d44e383b521d201bcac080a126ae1f6c4e688d717c2273c632894d1256420c6ae8471102a1dac01f89c5258a478c86291fb278e037c0558c6d0c021e2ca118c04807f0ed4874806f2b021f6c00b8019002a00d44e383d718da0e9c0c4402fa18a01bcac08019002e00540174035876a43a4037958101424d5c3ed89cd169e2f844ea8b830032005c00a894d125600d40d283d7047e327401f833f068e0d2c1a48e11218a25dc3b5958b23f60114426887f08fe04241d8403f876a43a43ed803f200d069601f83b521d201bcac080a126ae1f6c4e688d717c227545c189cf0032005c00a894d125600d48418d5d138a011464e81a5090e478c96291fb218a1e2c7788343068a213470994f310fd069600c8015002e27141da90e901424d5c3ed89cd17c2154c00c8015002e25dc037958101421dfa017c02f12ed01e624392070795011601f83b521d21f6c4e688d7284100fe306860b007e0ed487480a126ae1f6c4e68be11c7a327440c831f0fae11c41da90e900de56043ed89d5170627345f081a5048602849ab8019002e00544a6892b258a43143048207005e25cc99889772b1222e201fc0a1076a005400b80190c1225cc305860d21d24d5c03795810fb627345f08c9d13aa2e0c0d28243129a24ac71e8819063e081c9989589007e46f478a89771172271201fc019002e005405083b50c1225cc03c90e926ae24ac4a6806f2b021f6c4ea8b83139a2f8464e860d0c162064103933108e220543b58b4f139e318401a9083010221fc7098929109a00fc32791fb07c24bc44e28481181e018201fc045007e158c27b82150da9081e2938f1f0dc6071c70941a5814235849ab40a1876a43a40098a91034a1f844e78609014106960379581076a43a48418019002e357400a81a481430ed48748ccb0032005c00a83b521d23bc417e90c518c2204c0379581125600d48418c2b170602844a186d5124a081c02d89c4840f0f5c11f8e1106960d2440086e30b8a1364103876c8143006400b801500262a447788c6100de56048598c1d17de25344958035042208541bc89c7051a006400a8017068e25dc17e90c5067a004c050846126150a36722828c86f31a3484b948f0c4e13fc367849f101d0a360098a910032005c00a828d138a182400c8015002e0ed487487db139e420c02d8558851b006400a801712ee0ed487487db00de405cac041a5879a0f5c2b089c480df006400b8015034a0de44bb8367229e118414683b521d201bc9ab87db139a2f842cb921d07fe20642a784711fde) (ReplayFast.packedGroup 6 0x213419993c310e5098e19f83cf20c5048e0378b15018a070c0918ad88387184c207812b189203dc2359302824727c41cf840f00de2c540098b230a6a049454b8a6706ce048c56380510dde330c0128819102a5454238874f11f640f412b815e824727c44cd88d304c653ec64e8f15223101be20786530a6a049453381c315d2048c19f8ec51646130403783cf043e18243e08ef110ce23fc97b826689831a24091840f0ca604940e18ae91d8a2c8c19f8a9714ce28bc2608ac7079e087c427845b08ba099c6308c1d18ca3bc46cd9077012a1d5a133c23f11a6266c4f882671e2a53ec64e90b689831a24207865303862ba40918ec516460cfc1b386ef19861f1c30490351de222f4396847113e225eca098dab09824142131c23f079e447a091c40f0ca63b1459181c315d22b64091889528260d5423088b30cba098ca658d0b110522561a384772069220e23081cf0ac6062a131d14d07322bdc07b872d0c062c320e1c6530d76098c0e18ad88d77103c762426384c60d9c20787d30cba04945918609282a1a24243835b18720f0c43c8103046a4f344418fab0112081447d86bb13e1220e586908b10aa25b2131d15304c62c3243dc6630cc2064c26d8b5690f3006c08b806a90d7257c5f7896317c230fc4c18f171e2a062425a4867867e428a430c48d099d215e32887fc90ab2c3458a8689152e28bc5f780af077d213e64d837c90971a1c78246ff926a24f446e8b5f00c60b1c308907e8cff009437a45fb8c264bd431c863b271a14443be44b38dd6103402e884106721934186809319dd089620386131892194407b92630f8e511c8538398840f1cac40a8e1b13e627c45438ad11d9245b460e8b5310e2250a045c98f183a1caca378d190e020d5434285692ad5009601286ef002600d67dd8034804b10340628fbb002600943ff864d006b00d42a8864313e6380c2178caa804b03140458013259a3eec30f865d0fa6009429a864d040e1a1440389e513ce277c7648e031d2e26ac5f085511646212c7e042078c2618e431d8511271a14343be80bf14be0224199805102c70894149402580263eec30987d9006a15443218e4d13e627c44fb86851c0e226c60e8989287e116c01286510c7213dc8b640259e060cfc41383d1021a0094103914b1fda40c49e585230dfd022e062884f245a058c401827d0ca219340454163909e48b4062874710aa2fb44be8c49011635ec1a9822b072e023497a863501e202242be91ed02c612cc7e68c3928f5022e02787470c263d8c11592f510ae022c31f8d41011201dc2be91ed1f9a17ec94190c90cfd215e0098f03104e13dc31a839706aa55cc7dd8857278a154242bc0130cba13bc51b8a6f16461e045834855a45a184c3e387e72606023407886a3184e0222427c44f0026031430f865d1f7620244f289e713be3b247018e9713562f842a88b1f16463f0479e884b8da213f426e484795522b3caa493b3235512862508014905f1b1471b8db6905b11dc857482b866e0b8484248279e162ada3bdc7790ef60052412c177089919be3378b109047174c38c4801868222fa3fbc52722f6346a388c3c507861c447d247f1802a046424890248fcb46bc3d893750eea085a3d6cac30c062b023d3caad0c062aba3d1c10b1c251e863df860915fe2b0c557808515c91e763048ae48f37182458c47998c124aca3c6c96d10bd1d5e83488728e931a1c46247298122023c3c240cf819e022208dc01502721ddc5ca404182360102239c473162111462238c550ac1029e3e8883d014d0cee047845083572ae41ef83d303562b0c19d8abd0b8b18243448e891ce227944ef889b125a400c64a8662867706ac5618ab907be0f4c7ff83cd14ee291c20a835b090e182419d86890d7625b44c189f120061b0408185c5078a1f5456546bb983a24bc4058663089e059c224433b879a3ffc55c83df1546121c35d81ab15861d5c19d82b9040a1d2219dcfff090e06ac19d8ab907be2a8c1e6872911411d5e18782b70e930f0454c8ac502062b2c3af85648e532b0c12983c11532040c08c8acb0d663c7c00a8abf0be614b42b2874f0ebe17742c28ac48d77006c08b86ba83572ae41ef8aa31ffe0f340098061157a121c0d5801b022e236c35dc749078106ae0098fff1572018455e84870cba0cec3ab81ab26c205fc35d8729158a004c7408aca8d77121c1ad8a7711ee458456241ab8eae004c5658ab900c22af41ef83d3089e4c4c0d5909f0d7616043bf46bb8e46184c00986790d02086c35d85db08721c743bfc72b1589171640a88190312480c2408929112e22dc04081e70b8a3c5c44d888e835729dc5238ac1225a1a5c40589e513be06ac4f4475780262b2c55c8061157a0f7c1e98a77148e1a143ab844f2626202c35189e513be27a4560912d0357258c44d8be1187e262485d908b031206ac36047579572004c5658a470eae1a8c68a8ac08eaf3ffc0098061157a121c1ad936102fe0cec3428acb079a01dc2a28337158a132c0f0882b0d811ca67b2823311410cee1e68fff0676004c8938aca86772b0c55c872919a20cea3a5c6f710650cee4f289850d121b044058e7103c2113c19d8abc8e930c3c129433b86b6132c19d82dd08890cee1ad923506751ca624984871596001c55e47118036094a382c331272107ee77881fb0dc5))) (q (q (ReplayFast.packedGroup 6 0x8fc3a787b115bd19163e2826281cf039ca0984bd0c8a2bbc3d18abd108e12f457d941301ce191457787a3157a193456f878714a627942ae91d70f8a0f342018acf28d6098c5a98266908f2b7c57d8e071136380ca7d93af047e286c5418aa929220f543fdc46f075d1e8e326805c8c8b2bec0738adf14362a0c29385250c8a226c701864b115e44ba322cafb2826386c3b5874f0a4a149c0738adf097a286c5418a53130a27cc78b905b1e2a12cc59a8abd16ca35d461b90b281cf504c57d84bd0c3e286c5418a530fa621046a3902d0aba0fdc55e8aa906762bbc02485271c3614948cf876b131a226449f92292166360c05b89f31e2e43d440c887304f211c40e0888b0376042c83c9025026e0f6c95e811d0152039a05bc89b1c06191432586e3016e1e8a302c16b10b512f60628af3108e2bec5788687097a2b7c3e988ed0c060fdc3028aef0a0a386476f8af7042221049298a8528d5181657d860515ee210437487fa8c0b1a1c3018c4513e6258c3028626897b0314579884715f623b45788aa9073e1a1c3018a1b1506294c4548f15193a062443f851f130a279478b8929097a26448d548a98d0e180c4f989f113ee147c49791eb131222a489e8f9b1cc205ca476c0c5108e23b457848479256031457982810ca62aa43e88af112762bdc374837911c62644423493b8d1a2a0400b4281907a1f446338879260a0a048794933a006040c812492b818a2bcc578868d15de1414301862712be235c70648ed95e623b45938aee91db4ebca0948a58ca21ffa43dc21911da45520deca1b0c061a1c314880b033e189c403859f15060b6469e88a514a6198c056887b02e606f4360898322aa4bea494c68d0c060d9c50d8a831016201c39f92fb033e06548054869867220fc249805b123632340e688689237124c1f984cc92331a8406e8d1092173e34abe4909802e2bda478d2030d8102be5f780af212d03661a280d9070123b63df8d9a85fb1b4c368821905f9237e0098b15112a18246b248db83161f3a467d4b720e521ee013887a877f187c1df48c99b0e4a5a461c773188d22d600992a29163004ca9c42438c26090a28dc6970a35229e1ac91208cff19fc0a44079873e01e2345c181269918662a993ee84bf184c12f412b8c2604aa30bc61916750d7e1ad868a831718541af40f186ba062a044c0f1011105ee0bd80888303060404440eb81d60222074c0e90111061e0c38088819b033404440c7818e0222061c0c301110d7e30b8088817f02fc044418b86be0222054c0a90111007600e818a823f007408f401b8036062a08ec01b023922866f189ce85df024c047813905dd227e0288b2a912f2c5458c887515fd02ae3aa80aa912b00845594883907a1f4473b8831106a1de424b83b490f320f45ea47579a362bfa387d11d023d1c1ea9186471a36043455544d581a2178465d430b89aa0c2c26746e58d2e34a20bec17d0111188639185890e1e0d84226844b08e2424a2e2c601187d0d861b086e48857201c31086d082bf1f0c3e583c7041201aa037c06f0c9e2c340108b21024a17140098b1510aa25b44e7908b0fbe040c1e6842b15d21f5402d8c3902be2b622e2c06f0c9e2c340108b211646130607d87da86170c2c9a1442b80422c841eb83d3158e010c56c40fb939a03ec5f0818886c7066c0d186c080df2c0c9e580211642049454b8a67145e1f6c4e688d7228a2c540098b231a3622bc325860d0a4a1f6c4ea89cd17062f84371881903122e240e38ee2804301bc5818021161a03145938b1486531d3c43e42878a4e18246b8425f81ea1a9431d418d80aa234208bc0f718610086328806f1606103c0328b2300421bd408b807301ea07b44a981650d4a06dc1438b150fe611c440c89f311364512010c0651646103c0378b030ca21ffc3e187c50fa6386c2928ae90a4e00d43a7876b02460ca431c863d004203dc8fb8ad880431a1454b8a67145e1824305860d162a4bd4a96802103e24234426872310fe201c65f8f14824740ec0c6411780de1bd40328b23081e194408b80f72b160cbc57b825f15d21cb42ff86a724c5045e56c811702461f0c3e28065164601bc581865106c6386c959874f0c122c5426085c50c721a8c97a880d149254b4033867301124c4c21545c58022299474f44c1803a4d74194412395b2045c0328b2300de0d8c09184c1162a184c3e78a710e0e0ca2260cad900de1e6458143638cfe3eec2178b1504e31a24721412380de19440328ad90246045a0c6ca651d3e1c62091c7cd16462c0c01a8e1b25661d3c3048b1502462eac1b1818d0111048e3e5806713de2034ab5411780de1bd40328b23081e2c0c328812515d21f4c091811706ba0d6c1af802115ee00d470d85c50e9e2c540c6ca652a5a308208bcae90fa6045c3e7415f8b8a2bda091c5ff0c2e18540448cb708e2281208bc06500de045c5388034822f1f4c784840f0652045c6b6870718720632037c40f00de2c5400980c50c26070c0918ae90fa6454ca0a848706b60f0c7578879046a29c49e6412380de2c540629259081e070c56c86130c3e194c54b8a67145e0e7c19f8123183a31947788263158e1bbc66187c71f3a182c3068b530982057c852887282bf014456c812514ce28bc445884d01ca07c41c1815f1ec633c411782711b55130610882191cb6) (ReplayFast.packedGroup 6 0x51ba4ccc14715ce266455d86eb00ba1034259864d1d561d3c5708e1b15d926664d78ae1133225b44df897f15d926fe009914515c926664d7899915c126be990864d23ae2bb42018acd12fe3184a344999949e29fc6308c1d0da248a44038f5d09f21a74572856d0026183499a8aec89431dd4250902a8eff4ebc3bf497f93e235823bfc64515c22b9c032925b15d9191632894668b8f18243c545c58d3a308a181c6e306061b72255c3ef2301120e3a78e46828f3eec2e39271108212ac0a38bdf0b8a266432286510a4e120c073877f1fce0fdc3e99253090e0cec812915d020608d44bad17b0c951dfe2e289990b8e49c425586450a4e19440278975028e2f7c7dd91e51eb61dfc11a855e8c8b171c93884ab1f7621045ea8fe700ba1dfc2e28999028e2f7c29391e51aea25d44cd8645205917160a38bdf0b8e49c42558fbb0dd24ebc2ae864d269e25d43e2805d1fce1dfc007810d047e27641318902828f12ac2e392711f76100c0a3899904fb19348eb41479f76171c938840310821cfc2e2897111362e0c4f9897f04fa3aac7f38fc51e2a32740c48f17028d25fe7dd85c724e212ac29a899d0a4e100c39186eb0dc61dfc11a823f1fce25fc921499d908240e403486eb031917167dd85c724e212ac3918d1b0b8a18244ba84ad00d219440088b288b8b149c09285c51fda3f9a2e2c5c724e2100c7dd88410e461f4c929897f06a60f1408190ee895712ac2e289988957171c93884ab0806267406284ad0c061a347dd88410dd24ebc13e89751fce268e6f192648b8b171c938899d018a2c9c25644ab8b8e49c42558fc50fa22f7c4ce80c5095a180c3468fbb1082171407380a7171e123475887750236085c0eb8a111fce463419f89751dd24ebc293899889572f7c4ce85c724e2031425686030d1a3eec39184ab0efe268c3748ef51331268e2e39271018a12b44ce8fbb108232c439189a30e9e1d7c3d98a930bbe1a3462789851306258c82480ae9347180c34688151c8e27cc4b188bd06e2425a255c81310821bac2068339095649543de81e10e9e177c63e499f867e087c1338ef10bfe098a2e3c99f135e26643ed89d517063f142e387db18ae3c5c7e289d5170652dc4e68be1139e32c44d189af133226ee3ed89cd17c220644d8c1c71e3d05860758160935f1f6c4e789d5139a275c62b8b8317c22624a5b899f1f8a327460e853519621cfc7dd87870e561d0454989ad2406242c34e819b101526b664e8f17215a1b12255c33924aa12ac18c84d2933f32c439f8013095a1f6c1b1c689139e27344eb8c1d11ae262440582d9125e182432383630d8228fc7788663037e02d469e841f26e125de0c380ce914306145a047b5811a50748f74785896603122e2c483216a49c2255c7b51d721e12241c4ab001e1dfc1b385c500261f4424184ac8b8b0d9c03084ab8b8a12ac7e245c59f761f446a344ab9f761bac2558697133a17147f38477196627cc7038db500d225d22e2c6b51f7512ae7dd86eb08aa1c8c723874f10824952241c68917be11541a08fbb095626649d7855d12ea120c4ce44ab948a0b0447a427b8d1a02ba0a3c72b0e82382a0a0d32d09564bfa007c00f0efe051c93883d71fce267c1a983cd135e3eec13d8013107e124c02d84ad078618240a0846b256a045c4e088a11339050626784cd02820cdc4bb427b828e49c47e287db139e27544e68bef17062f8446b89b1133a337413d86010b8a4a944d691bb134526c60a392710fb6273446b83cd001e267c3bf83d71fce26bc1a9811723020844227846b13624ad430983c7014612b24d7c3530f8a26bc08b91810422113c4d8c0f70fb6273c60e880b0d0a18fc27b823a935f267430087db1142273c40289ad983a2f324d1c72b0e822a4c48548a191421f6a0a3c99f001e0f347dd93af1332051c7f3818d133a0314256868d018a268c1a380e708c2331c5bf49a3894623120a3c8410fa6519c81c80c5134618744d68147259126b61a9815f0f9d268e3e983531f42377a4cfc00f1f761dfc5ef83dd24e221041e683cf1fce1f4c42b899d275e266406284ad09461a3477a499d8e562c2a4ccc72b1601262e24784910029261e1a9945092ef4ad41ce4973938237b2007c9771fce25d43bf83db17be0d4c1f092710fa60f347dd872310820dec374897f248630b411a8103130e25cc19d84610e56003c580498780ea11ac02f884492ff123c24880151082519c3e98353108a25e46bd8fe527922a1425585f10c6618d4a0585b692f308b495a811d17752116420835308d60cdc2e78844801f1c44293800f22fa182425649778efe0f544ba49738efe25d41ea83e11fce25cc93849758e562ac24b9d243256a35ea4b3c34707ae2cba4b0c96103a6006a4b0d54f03a600724abc7db183e4a7a4a9c2190da9171e3b485c6929b318460e8ef1124a0dbc4044947838e20620ecc3f106a60f0c5dd81d9257924ae0ec811c91db1adc04444bd8ca24972034c65100d10a06344884681cf12f4073828111da20f48a98aef00262bcc3e886091d161d3c6aa49299076494a476cadf0502039c0098af30fa212f40328d4715522bdc454c85f12da307400b48479bb64512140c0e7097a211c577864d0501211e25e80e7108e2bdc0328aa9157a004c16d8af2908f2af49908aef00262bcc30487f71d16)) (q (ReplayFast.packedGroup 6 0x40c09e8b19200625b460e8141017b2fa405e41419632157400b8b22827b1f4c01180c50c261574975800a810b100c2488085257a0502042c3530fa6100c1e3806b17d207fc3268d7b095e319a011cacb160e063455b802315ba100c04287d3027a24fc5d68c8f046a2eec92181d90922050608e88a6827b008c56e8acb160e063455b808506a6100c09e8475073e149c0248c030a86150459185df09ee210424c934f067626bc103898b092223dc3b88141108a00fc03b86330af616da09ecb07162212c41958315046225b2011c18d06ce008c565818d156e0f6c58380490a02002c58f821f28d226344ca8997169e317443288ff04de0c744208207021a0cfc5ba813d06fa11c40a145019596063455b83db160e012454f8a37043e15c43c38501132a236447e826f04d600c471185d585ee1cfc3a08b628a0314041b388e7160e149c583818d156e3fb457687d3228a346c7cf864b163217fc5d58eaf06b6288408186c90c6625da2b8cb230ae22f2c60145718e6a087c4ca86d28a032b2c583818d156e0f6c1b38499164629849e886f50fa638c224cd46701090636565849915da15c40c68add079e1754328840f0a0221043c945d5893215c40c68f9f082a48ba18ac0c50629126624c8571824a2c1c24dcb11153e28dc0628b19228a09ec4b64499a07221043e986f5103d0e1e068803e869739c456e431b9be62bb2164c0eb0c75021657682c90f7e0212164caed058f0434293823f22f907560ea801a855f1c6c38f85d50b15022e222849b09320052005cb1f1646002c4f38e9701163c3c583408b81162b7400589df058e2b2c157915315da009419f879b178d0abe1638acb01162b7400589e512c62c4416480251632412415742c996222c7c591872701162b743e986db15d90b1e0458add163e2c8c00589e51d9244a2045c00b13be24b44f389ab1d2e27947648a9f146e29bc58f8b2306f2022c5658725173a493c4a18fc70422085410e84db0b263bbc07382c72aa61e3c2f182c90c3e137437f8da685931c9454f8a3714de152c0628b1908e640a2163cd771645022e0128b19163e002c591808b13ca380c79e8b0712fa330c588893b156d022e00589e7135627947018ec9146e29bc58f8b2306f21f4c576944315963eec0128b9b0e06249458c831b0ade0b240fa834b070d002e58f8b2311be1c9c5888a9f146e0de400b8d1916321a1434e869b0c260094565808b160e193431c84f70da2263463089a5136e2e6c5ce8f2f2aa61e3c2b4887700c6178c47289550ae2002c16384152835022e3938d77137226dc76491290da22b7427b84031a82022a515c10b020e2cda46fcb1f250e2c8a40fc3fd1149145e0448396885f103c4524379885e2fe428b8379081e3aaa1bcc42f0ea22ac42178bf900262c4c40f85170e9e029c3b1837901ce41745738e7113ca226c42f481f8ea23f223b1c4031d551c3634693b7200508c66308bef04621b5232cc60907a20cfc69a45e581a20d546ef45bf931a26545bb8be11312279c40c905b2b65145e28b842f0b7e3eec37a867f04b21d445158a9316263f2400b8ed51b32140c4f545bf8ea22c02217c42f0b7e2ba42178b230e9e029c46f80e68a2f1d3c377842f1f76145c44a8b23158e179457480a701ce1d8c56c865929a9179628b842f0b7f2c8c3a787d109263b4228bcfbb085e1bbc3a78751163e2b140098b13002e279476486d31c46084456b851706a60fc443c805b0c9a194c75045178dde2b140098b13002e27947648e2315ae2b9ca6a80a70c9a194c0738b0b15620d1c28b4033806608be51086a3117100ce00986130fa61c3434292f50d460b1440f80f1006646748a0403395ee2c8c44a8021152e28bc5338ad9006608bc82b8e8922a6391c2df81e303ca2c0c3b585e4903f004c59187d31f5654b41a9874f045e391a386c6130fa6442c38686c9238616246ea821b02711c3630987d301e21f3c40f870d2836505c32690c125d2145240fc61300262c8c3e9881f1452454c8a09550903f03c430987d32216004c59180210c7e505c04483e50b0e554440f813907f642a2514c6130fa6442c009903b0a2a4f8c03a8fb51f6651f2510c7d306b6220430987d31d5e442c2fc818706be1a048c4801520663ada50ec0d1089e00fa50cca1918aa19f434085d3002928660c28b7c86170c2c1ca4a07880229b24f7c78f0f2e0b3c17d8f7a93d717ac4f389e91d2e26243c78797059e0bec8898f7a93c70394004901c93c31a5c5fb403f86a600fa4e9c689237d274658a889520922b624e3c1b3089127162278455088a039a066c0cd1b45270e5668ad1154a021455c49bf82d22a941ea8acc8ecf27944f98f150ecd081e4cc87d30efe15746a387e5040e2b1455f925b1595081e3bf89990fa6351c3f2855d028e081c5318a9314562c0458f8ab10a4e467c4c689df0da6388c40482111afa2b5a3f2c84107ee0cec3f249798bb6085a103c99907ee1dfc3e9855d040e2adc583852712f22b74a3483db131a265c5d688ff0dc6291411a80e7090e45724bcc999269e1dfc3e9855d1a8e21041fb833b040e2c1c2938353135e1244422897928da26fc11a8bbb03b2047404449bf8a4e3aa437149af86a60fdc3e99243185a1c4411a825303fe040c777917d00ce1e6a103c3f70ebe205410389f106a6) (q (ReplayFast.packedGroup 6 0x1bec22a880b0b423e74429837f00b2001c5a982a3144e21dc42c884111ca223415d8211043e179456142bb8c3e245c632845506823b841c189e307a20f6c572925315850a8e60e8237028e115440586850e460dfc02c8c6506821054309823305460e0c068863f0c76004432685152076230c9f1807300ea0d2c8fc821b0bb64a9c15d89148547307411b872308aa202c342823300b2184c5a986fb0b423e744298007122e0d041088029043e086443b885911ca22ac17f82d10bd21f4c88580a902ea01ec23d82a327a90b4623b872d27aa02ec16845e98bca2aea1e4c3d11cfd0dfe02c8007122e319460e8455046e202c2d08f4716a635a4a1f8895145e214c34e8b1510ee216401988e511562ba41e4847707a24f545d9914905a344d403d817480b3031460e845505a1001e7898a8b00b22a6c632837f000e2ecc10885e5043e29da2f2c05d0dd6103419c86510c9a3cc21bfca97183a3d1a003c84106fe2a7c003925300ba29fc32883d114e50dfe3e880651a8e29cc1ed8a7680b3319422a83410bca03441bf83df14e60f4c53f80590706086410883cd111229dc3ec8f13151628ec5018917183a08dc4058d690e46051c39a8685152e3bc419c85e9151e197c83488e105fd17a6119814901d6093414545e58bca150c54745e59e262a2c60e845510161a142f287df13ae262481845e58136027c1ef8a73175e2a1c3628c531941150e3449086815f2c443468a9f146e02ba05ec7db139e2fbc85d8ca501c2465a043c0130046150c0438b23018a4bd405e8651082217947648ec11c06249410883330812323c58382350bd6149c9be45e58026021c01180c5017a194497a8543130a0ccc59180230d0a10246e58b0688131bbc0288223012618ba05ec013010e2c8c062873525ea0b143518023004a150c57682590d0a28dc32e84ef156e1034199810d23462c1c32686ef0ffe1f0c3e387b515ba0cfc1e885e5130a26e44f28811017a102422782b10a8a1afc22584710bd219cc99e8b651492241c475874f255e0c8c3c845e59d92381c4428924810f031400980230f46021a2f1c50d24ba18f22dbcd6f13b1021e009854300464bd419a86eb15da16dc2f1822515ba01a455b804f07a204341488235010e323a112c6eb044a013c7b745e38046101c6d045b78026351c01145438026008c35a801300460fec3e980250a86031497a8613221616dc56e8b230dde2c1c2f586a30d0a22e482b8afa8b6f08ac1a983990ae33eac0444543818a004c0118b230fa60fec34292f5103e454c0278333052608446cc454195da0f5c56545018aa6186483a868086e30dc46e344e9830a2de224cc5e30d7d124636488b48907473411f83af07620d1c7b344738c9e281a082c105075d11be1a993be87432c8c39a94c7139e30741d0854b100d0e8659194c713aa3a5c4e78c1d18c21cd45928a9f146e0e8458385eb08de2b7420493931d5a48a44f7446f96461cd4a638b250742273c60e8f5d1632184c63089fc87432c8ca6389cf183a273446b8c61164a14d439a861f153e28dc9c986d11d36202434e82d50741102622e869d10210e8634d909c8697086c09c867886571f6c5db8796862b0d345e3423190e6213426d866083373f8440541798aa606dc0d981790b12033a09fc19b033e04fa05ec34b15f5021600f86cb055d00fe06284a30806008c7048231007e0494042403f862a008c0628827112a194c60b80bd01a20cac1a98c31299200fc0ff8f108657031401184a30656476419e8355201e5452195c44f08c2545427489f0862b382406289c1004608c425184030f861f1c3e9832b104e225445980bd01a247641cc844f2996120c5b440bd862a3112042c32b06a6021492180bd18590cae0118f031b6e25b444d8bef13e60efca8a88fb0bc90c564e084a313e230744f989630c52005c58442319f762704726413d80c2039a011c023027a2b74118864d04ee002c5918acb043e1cd4492814116ee2c644f3823701ce08bc9e842778dd221049284231959604f456e8023018a2c6410f814104622c8a0a0c141002d08c65378a37153e2c44062866f08e62c6410f93af156e0f6c4f080df20923b7c1a28c7512be25944b1850709fe3c5c2958bad11ae2ddc615878b120907661b087ce831b24ec58c41438812031409580f7190646020a0ce2713c904f60118acb02824ebc591814311ae063411a823f15da04f45dd80a3163106360118141275e002c5918735028607643df892d175a1bec5658a9f14de1b8c36f852b0a521d640c68aed027a2c647f080170b96198c76a89e50b2602e476485730ada18144aa418da75e2c8c39a81d911ae2a7c51b818d074211ba0ecce99178e2c440e1879a831b2a7c51b8b4f149a235c11891d5021e387c1a48bc682871cd44c689df0da23d7427b8b19283e03120a0c4031596008c54f8a37156e050457683d5021a08fc0a1864d03b2475c3e287c71646063439a8231131a2494368821109ee1fb41ca4231975a2d3c46b82770ff507660118acb156e050457683d5047e050c54f8a6f0aba2c8c0058735031a184c35b823f07aa29046f88809100e039c227868521360d548ec8a190d9202fa0c6cb191482005a0a1c10d08062c4425880c50cde45f49c78bef1de235945bf846101cd050620180230fa60d4c0429243185a) (ReplayFast.packedGroup 6 0x2b940f086850262214a1dfc32107ae113c9048d36807b0c841eb846b089e11cc095810315ca00f4801438786420f5c0b5c16b070e2b8a0b5c3590f9a193c0b54387867a404a190c04306420e1c327912d16e10e1e0218321157604941bd83bf1596004c3ed8387139d0efe0218c7f06aa32cc55e437b86b21f340b5c0f702d50c861bd804315760c840218ac1024a1f6c4e789d5139a2e0c5f0838700262b2c64e8697007202640098acb1b0e2b1c60e8a0f1016201c16c8723028e56745ac81bb157a1164485438781322b04507827b15850dee1bd8401072e03a4068804306f62aec1908401072a0844a65859d0fb6273c6d88bef070e2d74007438795822b0c3d6904686f7010c55d83210086113c560832d8fb6273c60e91948643010c200864f01ee562c9f88399157a113c175932d068e04ac2888ac30c8218243429190807b306c4b6403b8ee23fd201cc03b007200f44ba431b86923b7218bc4db12621cac2b9417d8aa605f406742d7925e44f2167c2b9056206040bb857f00ed0a16376925484eb27042518bf51c9109b6073881500b301644f8426992aa15ca04fc10d01373ddc1d740999c2a2a6c04d8a8f018a13bc04c8a77206226045f088150e9e1d542598a96813709a470a8a9b013229dc04d809f0cba182441786890d8629fc4c28983108e258c60e8a8722a62a2c4059049077e113c1c38a7a84d3385454d8a7304d203145478a8b0d1a026453b809b013e49d44238985150e258c44d86ef0ca601448f08275180909a670a8a9b013229dc04d826d04d22a7c3e88cc305022a1a136c4ef04d3385454d8651013229dc02e8d87152d097e18b8222846f0ce42058e5883f3111c0bac17b00ed05a64a282270315026604c8e15153504061ad9306813b1f541a981008133026454b809d1b0e13ba04ec09d0136027c3448735139102660fc8a7b02d24d040fc8a7b1282252400388651506026453f83f7090e457411a81748133027404c83cf04d905a604c809b0dd24ebc9a78a7302d229fc086823f0b6d07e611b8a7f03f2100c04d809f275e475c539864d018a128c41741f9846e29fc11f81f9150d08de420837b0dd22a1c65081f90a4e24fc11a88d71776040c32541f99942149c4c9893e83ef0d546bd924303fe094c049830f011507d6286863883433fc43ed418d92d625820bac21f013a0264134416b8a1a18f20b1cf911629039631f84f7050902ee0f481b880f70d4c92b4023800e334a005c3ff191100260058b2300f6187c0118a3714de1cd40048b191fc21e6c19681410b7a43dc76a8b0709b6369c0fb9153126a0c84576400980162c8c39a807b0012008c04386130c7218ec27b86d1131a26545bb8b4f1796279c74a8b070a1a1444072825f01760ccc03b40e5804601ec8a980090c721444377840d0ffe1f1c0468add267a08dc23885fd15f502ee377841104be0144075816300ed02c616789ef064623a44a582790ae605ac332407b804601ec062866f16322c440058b2314de2a7c33b8b0700862b7400b81411daa27944e58dbc80f72adc03d800b80460174004c0090c9a19440278023081a002c42083390abe12cc18b830c801700243268b070ca22adc0118259146e2a7c59185eb00162bb439a8c73234625b44b8869b0d3a318474b89ef1249002e004800b1646008c3268b070fa602c456e8353011a01d439a832d010e184c51088810b021adc3e7808904864ba451440b18012002c3268b071646149c0118259146e2a7c39a832d010e288457d8059046e25044f285e71d9227ac49240098012194c55b84b1162202c456e86e512be2ffc46b8023081a12c4062880116320c6c57d90030fa647c2058c023081a152c55b84b10dde2c44058934f018a2bb458c885f1aca25b457d8bef1de211845bf40b1956e01ee5918b11018a0632013c8d718e500265838657024a126a003c0bb004e00a40038917183a11541a08853046e202c16b85a110b222ac77880b100f600240fa87888177307488240b1983a11544058027122e4f54a0281f50cbe01ee0138c1d046e0b5c22a880b0b42001c014887711ca21644558917068235a417f80bb02ea01ec0e284268083010400a402798ca0d0422a8383183a202c0d082370b42009c770819b00b2001c48b81470df6406c31180b108f603941ef8a6b164a2d4c43b88e50a8610a492682ff207e07e43b48c9d0a5627cc70186e68a8721644558b0f0bfe1a140b3865f02ea2c5c0dd867d231204e223dcc1d08aa202c11b85a1000e22345a98858884f44d49ea42d194d628cc59b419b8026066c41f80130336307402c8543162e08dc0a3876f08aa202c4e086850e46245c1a082bb05a211c49ea82950e361f0c23d42d1802620cc41b87c50faa174c5728a2507a644e215dc71d0e320a543e18e2b084d066e60e8455046e1cd4168405980b2307411b814704ee245c391819b0e6a0aea23dc47b1061066e3e8883b197a1dbc419847103ba4f5414a871d0ba6046a02cc27700b2307422a819a88f720cc23881dd27aa04e414a85d30e3909de02c8013010e307420a80c50c2611ec31c823728361cd481d8277164511ee02c8c65183a11ec7a38b2288f7194455b80230d8e2ecc10885e486ff20cc9ba8779042d0b464298b1485773e5458a42a386ce26fc55d83d11545016660e8237028e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x545df85872a41048e3e88009018a00143e386850d46028465980e719161512050c9f313ee226c4c48dcb18e62252017c0c50fa21f143e18639024640eca9040058fa61f4400487c50f8609fc1e38ae9133200140178ae50f3a1a240508569144a19844bd892f11e6226c45e89f113d2451440c881510162b8420b874f0c9a039c9978f7909d9028604c87d3005e2b94344879d000a09fc1e38ae913321f440048a170f860284073818f05620adc00a81bb06223f6403b874f0b1e205472389f313e222f460e892f1eba198c3a080b9032a4dca188c0050fa609fc1e38ae913320284073818f056e005415c82b1005e2b9434487c702ee109c405844f0622111a213c7d3005e2b94344879d0fa2002413f87c70f8a27944ef889b17c224b48a2905115c206dc0d9864d0c75063e3e387c30e3e1c8447b8129104a1ac2050c7d3005e2b94344827f078e2ba44cc87d10f8e1f0c0be8061014211d447b871e82fb2104259805d081a0ce43b9864d061902863e880090f8e1f0c03094cb08ea100c7ec83950e9e131a017c0050fa609fc1e38ae913321f4400487c50f86063c017874f102a27cc7018cab15c21934050834b0e3e4bd415880e710824c148eb840300c1028613f87d3005e0f1c57489990d621f1c38a80a1286a05f43a980e682fb09fc05081f90fa60f1c5748999005e1c542c4874f0fa2002440a89f31c0632ac570958913e21dcc3e387c3000e2b3404480f900ee08a4107842704a902863e9827f078e2ba44cc802f0e2a1d3c3e88009102a27cc7018cab15c219344f88c1d0f8e1a14339880b089e112c07380070142475a017c18f0fa609fc1e38ae913321f443e387c30e361c642c08589005e01dc84682df05c20ac40738429073605f2214c0e7011205f62598060805f1f4c13f83c715d226643e1818f0e32162438d800502fa00bc073442784b217a20fcc7c5218218ec326903a82fb1f1c3e182610572085c077817c831f00143e9827f078e2ba44cc87d100121f1447b86a506961c2401780e702fe1882017c7d30fa20f1c574827f0f8e12cc23a8060800b1f4c13f83c715d226643e287c30ee200148f38d1f070a161c3a186a50d0219e43be817f005e43046ea864d0077007c74f4005813200e43e9827f078e2ba44cc87710b721f4400487c315ca1e74344803b1fb21c640c78723100e43dc4ef8be1125a20640c48663084602e40e28004807700e404c87d315ca1a243ce827f078e2ba44cc87710b721f440048a170f8e1f0c2b485850af619842de892f11e61cfc4f889e91032202c23895b3089e039c997803b03f10f1e3e987d100121e1ca04427f8fa200243e99409013200e43e987d1001203145728ae30d1a128c50b827f159a32d446490b91032062465783bfa54a38dc865427f813200e43e983bf15c21f4400480c515ca2b8c34684a3142e4ebc2018aa7196a23246f1870d103206244c1810b04fe1b0465789ed13ca413a1dfc7d3018a2b945938ae2877311842b143a7878e24ac1e1437b83ae1bda190cae510962b8218fd4b915f1080e32686f4837b2c9457c872d15d505ae39085d30b5102be2308efa807b00f40b580af0642004c0218401024a27043ef89cf17de30744978203025613ac18f8471092a125c00a81bd0b721f7c4eb8989139a235c5a784a31ffa47541238ebf00721f7c4eb898909690c7e00984eb089e20fc4eb8989138219aa095c83f00261004230835518261234095896b03d6007400d80e9072d080e3ef89d71312273c4978c1d17de004c4e08855040606f42308355091a1114183918b09950c1e183831e840713ac4eb8989139a235c4e78c1d1382128c876845917de191c6428e4e8257118443040af815e080c327812b08d60c2a101c099007202bc0b5803d024a14d41bd87df139a275c5f08b4f1312080c1df957f1e2a0e9c6568d9118c61a7434d87652392379caa043a791ae2f843df8819074e191a101c7df13ae262462b89cd040611841dc8be32a91080e3ef89d7131227345f08c57084e0ee465988192a9211c41aa84e911f6428422385f9030e080c28589dc884f1f7c4eb898918ae273434283b997c23c341c3437b824a02645888a370a961f7c60489cf139a275c5f78c1d11ae26244058807292e0ee416c859f211d02be0b5803d024a0dec2138b19015e301a213c12513820efe3ef89cd13ae315c5f08989103211fc1c3c03903123c5c26441bd95e606f4578437b807a0c8632780f70616113c99685110c821a14611430b86f64fc20b5c16b0d0a1a24904926d0c262b920b5c03d1846113c0b5840100862aec01e93f115c648243ef89cf13ae2fbc4c48321084e2b948c5830a8643026457187df139e285c092827b15ca004c57689cd17c2275c4c49099183a202c53a89d517062fbc62b847a807b0c841eb803d0c9e2b8c1df847315ca004c2608aec807b0c841eb83870086100401e93f1085211cc57287db139e27544e689d718ae2e0c5f0898906160f5c0098aed183a2fbc5718125241235e4405909908f70e5c068862d0b3e026401c82d90f0e285c29a94fb135a480c33d430b802610043ec8843061511ce19083d7070e4fc457184010fb6273c5f784268853078419083d7070e00f49f892091bca1f6a213cced212d00f619083d7089e4cb423583bf01ee1444095803d0c82) (ReplayFast.packedGroup 6 0x1f0c60e892f253102be42084030c121f4400280090f8e1f0c68d8cb712da11c423b892f01ce2d040578c8908c2059c4b584450cd2080416f82bd0ad23f62112c6090fa2001400487c70f861a2430c822515a2346c65b896d113611dc49789f301ce19846b0881520a215a456b874f08ca3f62112c7870d12182429a93af154a043442f896d113615941468cb5125e26143b5847f044a1984627895d0b2118663e892cc85330a6445546178c122b52302cad1058e2a92221c97b13ca27cc33186611966110a2fec26d02450ec6121812286371e842938d710a4e2a8c086917484c71f141319166816304341ea83b0807300e418d40998072026405842d181320b4205ec039013202f2241c0390132120a2f4c099203d08c601c8099046109ee04c827a8bcf00e404c8a2a8bcb02644f745bf813200e42df45d5813217522dec039133d16de01c80990ecd16ce01c80990dfd0bf604c803905f9099e01c8266816f026405b45a1807202646574599813200e4485456d807221aa2afc0390132186a04ac099012914f601c80990a79151601c8099232d110e04c8442839300e40e442b3807202641594543813200e43c0453b81322332290c039013237c21d5c0990755049e04c81268a3f00e46c045138132233a285c0991ef513ee01c851e89df00e433844ed813200e4ad944eb813200e44e544e98132247a264c09910e1131e01c853a890b026401c8484896f00e404c91c8896b026446442f5813200e417a449b81324bea24ac03901321662248c039013240a223dc03920d111d604c8039233d11ce01c92228853026401c8904884f026401c856c8813026487a43c9813244321e3c0991c3d097601c809904b90d2e01c906c866b026401c9064866700e404c91108623026401c903e861b00e404c90fc85e300e46f342e78072026427d42e180723fca156c039209d003601c800c853300e4428427f8072212213cc039109909b601c8b5e84c300e404c8b3484ab00e404c887e8487026401c8278844b00e404c885a810300e404c8080841f026442c418f813221da031c09900c505f604c8872828702645b24123813234f2034c0991c25016601c80990531015604c8b888077026459c402f818a00bc326812300761f443e387c500aa016403080e72626050c31d818f1432297c3748068828700ec062802f0c9a048c02a87d100b2018407393130f8e13a48508489002a161c23880090f861a1497a8385276a1d3c3918cc080b30154062802f0c9a048c01d80050fa200243e987c70f8605f4967805925ea0ccc2048827021a0f24073931309d2428423884891b6a0054703838513e646da02cc7d100120314017803b02fa193402a92cf0fa6063c07380592a290156062802f0c9a048c3e3808d00a9048e3e286a318b101563e880c5005e193420191d70f8e050c413803b0246039c00287d1001201544f98e07208607e61ea81ef9b0e2b1a091c0c50c9a100c8eb87c708c23bbc0c791d929964bd431b844b05da08a4248818680ab1f4400487d30f8e1f0c40c9515102a11c4777874f29963caa01dc0c5005e193401d8055005e00ec9d7802f00761ba4062864d0bf601c403a87d10f8e0cdc420805d00a60184073931309d207bc6f080150be614843dd40558806475a01dc7d100120314017855113e230744f98ec90e8e3eec01283790c9a17ec03a87c70f8a00ec96694151c86202498986850c7218ec50c84f70022143452f80bf081e0ab440189c5096e0bc410886d680771f4400480c51f7619342fd80750f8e1f14201932d1c864c0c1ca8685045218e42868088805f03143e887d30f8e1f143e1802f024600ec3b8853103f201d43a285f7041e0d2c9da871f29f2039c6758f1905c20b74112805500c223441cd851313ba0222112c6eb0f7a1fa4145420f805e048c01d86b10e9e1f4400487c70f8a1c541078185089a112c23881dd089e19f434292c6841f048c01d871520761624017877103f201d42fb87450ee603143e887c501ce090c31e830d018a1f4c3e387c3011208a41078255080e0892121c7d10f8e1f9c3f587ef0f7a0cd417282e7072a01820fcc02f024600ec358874f018a00143e880090f8e4bd4aa5858120761c540fc80771a823104073826d19663e64568403b824600bc06287c50f86098413f92f506220d2c33c8719048600ec6ea43118f86048c017827f273e03143e8826101ce40ec6a0830d82fa018213fc7c70f8a1f0c3a289db0e36409c16e87b928661eda130c0c50f8e1f143e18261265e20349cf817f0d0228640d981f8824700bc06281230dd6210402e8785081a0ce4034830d009e3382091c7d1028e001409180e704fe1a1440389e513be2f841e3427f828e1f4400480050f8e09fc40c881508e20f1c4f28809089e1114a658eef24d2109c4c68bad0621109e04c8039028e1b4c90a821f0ece2b121e3c0091c060c466b08de884ff051c06287c70f8a27cc4f88ec922da307436984f7101208448608639089e3bbc3288a5f1431048e3e88009000a1f1c659806113e627c47648e03183a100c95c8de8805f1f4401a87d10012190c0628005024600bc3288827021a063ca0984770a4e2a320c7c0c50fa21f143e1818f00ea16048fc932711620d2c7da85d70b662e7c8608617017d063e3e887c70f8a1f0c2a284890916)) (q (ReplayFast.packedGroup 6 0xe04572851315aa4634557856d275e3bfc8f045138c3e128c1c08ae504c62b0c002823f0fee2bfc37488e28823187c4e08263162a00fc6fb8afe880f2874405438187022bfc30f8972870300246c384a71629098e1c089c104c50e061c08aaf0b7a1bac58a84110b46101c252c8750011101e1c08aaf000a20f440d4381800a144c2528aff07023c1c58a840700121cd42e88329144e124c2468ae50a86039a2e8cd6316290e060028513094a2bfc1c09253162a101c00484931ab50e0656a80050a26129457f82630d0a09645138ae50ba22c542f58027131a26d447a8899127e46146fd8e9509ee13e41c080d101a6036c31f8123031607c4136438187a20cfc312838103ca1b3c2f2428d80120a3444b45918a3e048a289c841162a144c203c875081a168a131c263161200142c884a515fe101c2e8c0051a8d164642085908b7b001420888a48b23164458a45a3800a1f6457f8eed1e8916466c38513907a0022203d1a51629098e2038aaf0a263ca413145138a26210458a4513880e2abc002873524fa330c57f410b9c06226c4b18ec9144e18046e78dbf23d2422c80c8bbd09fe034406a80dd15ca042ca36851304222cca203c59115aa101c2de8aff0dde3aac00280091b0e168a2dec0051bee168e6a38b148b2334ac002896313ca351c6b38b14894300140738b8f094220c22c6c49d10fa176c97e91d103b6075c508437f800a39dc249837e8a9b2c4c58a83790e4e35da2a4c72526cd14e60a783608a030d548e344b38126023c09c44218c3a1ada124c2550842092213ec7bf175a235c13e44ab8cc624bc4b6449f88ae050a1d3c1ff06bb0d741d344958bb214c2233c08926a64af220ec69d0d8110661aa8b9f248e27fa202c0050df105e60bc857287df089ca54438f86a612aa175c40526fd0b8e24e8f51190d086e044863a83a31f340b44179926209820a4c0f5037104c6113800a805f06140bc814919ee1a14098802e829b2c7456b83d315cd051632680348263078409880b2805f122c0c2814919ee1a8c87d935f05ba05e404886130d062f9c231802f003e023c8bc835b0f8e1f2c0ef84cb0e1e05340a2863c829305e424588a1005e007c0c2861303a2052410d85010afa18fc31c82eb262643ec03882dd24ba055c2654149802600bc00f817923ea07442458185011e45e43e588a10c261a1497a86a50d4619b4162846321f60b8c16e849f0996052434286310fea13d4421838f0a9a152439487b6871f0f3432d840b235a1f7c4e78c1d016505260e884cb03b60f34048861300261ca40a4840f1082178c01a41498026184c42181490f0e1edc2fb85e308ce051c71f8b2515d62b6c2de8ac882f3122c01781850c26162410d91f925ea0ac487d40b3828e201a017c185005e4d7c1b0848b22c900be01783610c2607740ed912b02f2086a017c361030a024430980b303ba1134345820d071e00bc3e7438f8c260d8404880b303ba44ac10d858d00e60614226868b041a081448087cf0026184c0c2938d0c7e076c0ee8419071e0fba20cc0130c2606149c686390c7e076c0ee8a8902ae0fbe1e087d682f3061422391650b021ebc0bc807685d7007c047861325ea0af410d91b10afa4c4a054c235007602a415c841c8457154c0c3868081e303c4175822904560fbc07493fb260601aa1d4c83f092620da1c3cfff1592351457543738c26286213ec3a90c9102be3e387c31e560ac481e8447099e25ac0f58fd90b4601da02ec3d1067e27cc4f889f71c0e30744c491c513a6202c239847d1ed2091c1b94005815e017413e8609000a0cfc3e880090f8e20b40738ef1117e22f44f888f313ca227213ec68900b9089619f8689044909a64c2838684cb0cfc112c609206a3bc445e847f12da260c4f8885f070d017600280af0fa200bc004805d13822c248c68aaf04c64ebc11242639bda2bfa02ec02f00ba2bfc29387d1112e02bc00280090fa647dc70d874f09661e84561865104c50176057802f0fa2002400287d30c9a361c58a93af00ba0a8c5578ac30b7a08fc5208b52815f1f440178005001202bc56a840304ca09a413e828d95fe26742938aaf1fda386c4b8874f170612cc6ba8ac284d300bc05787d1000a00242518b0904d21d5c4b6889b17de307424a4269805e02bc58489c109462b541328403000a4ebc4d18aae84cb00bc3e88009044b361c58a40af800a1f440048609044a02bc132828d10be09a2146c7d100121f4c3e3896d113624bc4f9951508c24c52134c755112909963e8802f001202bc40a89f3113627c430480050fb21f1c3e285651b6e3e441328895051a09a48c180f70ca214e420c4269925e30744e08e7d100e202c33186610e7a1cec0ca84df0b82018c134428d800a1f446db8f0b001102be20187d1000a00243ec80af275e475c326828d102a15944f88265021a09ec5a2428d805e02bc20191d70c9a27043e8800500120a34227846110161a54073428d8e9e02bc20191d70c9a21043e887c70f8647641ca80d10b220a342e88723050a532c38d428d815e100c8eb864d275e18240028aad051a1e322c8c1470ba245da057c6090fa2001400480af102a27cc4f8889b1a36217c50f8aab133a09ec57e40af9082100c30487d1000a00243a780af23ba1a24146898313e232cc40c80e708e21184335428d8d12) (ReplayFast.packedGroup 6 0x198433181c50b861682080c05f026a065430f80c500121a5c9668ea3018e05cc40a810113ca258c62289d082031d3c34b8005100e202c5b68723089e039c653835b1eca0fdc61c8101056e111c1298cc3005905ce30f80c502e600220cac0090c3e031409a8471103205ce4f989631b0e274209ac05f07e2002430f8697000a03140858173007e065440c8c4508e22c0c5178021112a2b1c9e59243108e47f4542804908ea08d409a821118f1065630f80c500be1a5c4f989f10bc23074203417380121a5c0028ea31986209c86e861f018a128c085805f00121a5c40c8471185a040c29e908a815b02b40c9817280bf017c004869708a6042c3018195142e2b841328d0912be258c78b85250e7e1d045f0892d028620640c48663038a09820cac0090c061a5c13a89f313e2258c60e892f100e202c33086630b2a065416c8ef7143e063c49088bd0e5a0cfc22f42758012180c34b8819102a32cc238874f01ce09d44af8963125a27943308663100e15240594275801232cc07388150e9e206423886030d2e09d4262897b13ca198433188070a93202c2b481670e46113c73444c58d2e002478a81890c063bdc50f8c9d0ba909d677b91dc84cb3bdc57040c786f23904059405f8c3e0314359826504ea1ba4004810b0d2e00144718841275e01840738549102a20643a7847121b60cdc19885e3100e477c391844f0f66031c2fa85f3098a017c00a45e38312187c30189e513d2258c4c48e491772426478a85d589f60952063c80701661c8c7b287b30bea17cc03b801502ee077c223811f018d1526301869713e627c42a48963183a2ee4314880723be429424d80df04f509d6004861f018a042c01f92cd04ea17466c3802084eb3c0c19f86030d2e46ac41342658012187c062810b0ba21a5c13a82651e0509d6004861f018a17441b386ef0d2e0ce442093af21b61d3c40a89f313e2258c13a45d18c3e03140028cc30012187c0858d470ba2206423885e30baa03fc49d8aa48bc700240738fcf196624ec57445d5968211841aa80fd23b1174630f89f313e2226c60e80171f4d16fe39a895f12ca258c5e38b7713ca24941b7880e8b7b029c41e800507ee09440808c390bb63ad22c6c58d04a116ce32b94d48b471164188456d9d0632ca2b3caab155a1e9c3a4453d92da226c5f789f31b9e18a427f853c8a9b0604223454993e224bc4f989630d1e18a40c986628a8731a412195348a2700143268f448307040424384630412060c129437f8a260dfc4414513892620f420244a183fe094a24bcab315d22b6442f819b12d910c60d4896087f3031430992ea876320d441887750b4901fe24b807e87031dbc12d92d710610dee2008efc864b071c2d042c18582273208ac0f502290bd63e4863a822b102c08a425784ae3c643b9871a858f1b247e94291864a063c477428f91260952006c00d12790a363a88fbf0e0641ec3c885b31b4d093e02883f902c20054127828d00ee14442b385ad0c71098e08c889e82c301441fc826300ee3634286828d049a4fec0b0428d851e0b9414842638a2217bc2b3420382161f6c58b41f782162c5c4e08e9a82170a3458a81f70e6a080c58489c104c62b5420194d5100e37dc4f28aff0ca6042c557426383ee080c4e08b09051a2c5413180e71b8637dc5578aff0ca61aea131c2c703ee220c41e828d162a098c561841505e9080e16381f7110620f41468b1504c62b0c002902d155e080c56a83db14c20bd61bf825d15c9080e3b1820329a90a9e1538ae4858f0b1c56a828d06f22c4c58a873503ee289ca6a837b1612270471d8ddd05ea27a457f89890ca63984557437b83ee0b1c56a833501ce535441e8b13051a0de458a873504c62b0c00287d9144e40b47768aaf0bd615340248f3317e226e44db845908ae1a6c7648ec1131e048c36890d10e02252c6fa4335907a00146098eb106f6029a163c28d06f22c4c58a873503ee098c561800506ce44a42a4898d16ee20f457f89a513ce2e742188f8b1c7602cc14a848d089e2714326902d0d0a11243e69010851b0a3456a81f710761e1c00282c7155e0cd458984f301ae1dbc0738833033611c47284335851a2b541318ac3058e2abc1ed821f03ee20eca34898d132e2eb447f8bb301ce1284053858d0e9e384457242c7a75e2bfc0fb8065161214144e0826315860a345048ad4851b07dc3b186e915fe0a34557806512e62c22146c1f70ec61ba457f8263158604943f287a1058e2b92135c21f067e0f3c1be8beb18ca1d04133408580ea0cdc158808522d1063600283f71872121c0c6936083ef098c0fb80e700c2104458a8381161200141358aaf0ca23b0a137c69d076109ae0048411162a098c56181f701ce0e045848005144e157457f80490a4e149423a85bf13be24fc8599229220a360c18880b71e5907de2088b1507022c2413180050aba09ac56a8461051a2b9424381f684d700141c08b0908222c542ae8aff04c62b0c420902d155e0124513821f07b60cd476488d511f209ac13780310baa388a19ac00907022c242088005162a21048168aaf04c62b0c1ed821f0aba2bfc0248a2713ca27cc5a98f9d214a050c475910f11a623646308c5d1032205483c83348823361c004438187022b9430f82631586128c2898b1508221cd44338ad48a27187c25189c10012))) (q (q (ReplayFast.packedGroup 6 0x38ec2378ae507b20d2457983c9068e03041214349955e042c58b846f15ca0f641aa800b18260e6c561920f03763e042414331833e13a2154c211089e0aa41bd8b088643042c58b8db102162c5c22d845d144e0dd43ee89cf13aa3a5c95783211ae61322190cc611d5a142c91484c8862f10c422242dd8f6206fc41f8250837f12743ea835b0eea1bdc10b81d7037d0aa60858b170fb6273c1548aff007a113c108835319f50b6e0858b170fba273c39a8c61183a10ac16d894d15a90b6e16a810b162e1f744e782a915fe1cd46308c1d08562fbc1cf8a2706ce00f45578919203237f427442a98e6a318469340e38c56530c07142a3831618e431d851101de01da10dc18b04350a664eb8989026a42642d04233805e08cc1b08187089a462415b8014851b315c09a826884fb273c60e813786c63d72070c6e30606092205bca17051a2a9c14c8abb04fa02dc576801315ca1a2409b864d0f3a2b8429391450fee01241518ee912da25c411c899918c224bc66786fb245219843318d8321a215cc05c80e0826f02dc576801315ca09f414c8abb000a5354566821f02822ba4990899915c2035c3ce8991234d02de13e9409000a02dc2ae8ae0816f09f4a04899905322aec1468aa7142e01242938e1b08ea14943a7876b131a260444c893f216648a46c1905f016e13dc4f98f1708122064188824308e2039c7309203038e3fd4342813703161d6a151c2991576004c572828d154e0b6c574429984fa0014151840d1a8e144c5748ae10d1221d414c810a85470a8c13e828d000a10346a3851315d22b848268706854709f4002840d1a8e144c5748ae10f3a386414cc01315d90a3613e828d10820194781428d84fa0014816427d80be2b8a13acfbf0ade0a32132c98513ca27cc78b86bf100e202c156859b093508c63ea874b19c906fe8fa92910795063665c87dd18c627343b48be106222062096c161025a00520bcc40b1ee904d64eb8989139a2f84478411b89961eac26741138efe0312080c1890b4103fe5e48f9081c309e44a740df975a235c496847529f63c943c586610a5205e206cc9bf05462ae2037c00507ee121c0c683c5078611944b087af06be094a034c5bb0b862fc202fc05f0026042c037806901b2037c07080e70c061a5ca6a80ff0ca613846c540ff80be004c085806f01b2037c07080e709c224ec55340e181ce004c085860315d200846b28ab281b301a402f80d90dd21d8a06cc06f00be01a49128013021603640a3832101c2037c07340e1828e180c34b83471dd24c8c5e388bf0a4e26344af88e711e62afca478dbf21c241fc21340df80be0cd403440d980be01a4912883b00261a5c30f8005197a1dbc41981dd0236174c06c87230e8a23dc3a180df0842375426a841881bf1f2c36586c90b3a03b47f240d9997a174c002883b0ede20cc38c871d13f61b2c16e833525a102b64598fd880d301bc02f80130216180c34b8069015a2b3450980170e6a45644f289e713be172c44d84fb255e09f42e091d504a902b63018697002e27944ef89e912c6226c4968989186618a48f090bb2006198c36090c3037e22f485c80ad06860a62034c069004201bc02f869701be37b49d780130216180c0028ae1143e03646a38abe81b30f3c06c40df9db6327a034c05f0026042c34b860301c201bc0348acd23d225b449786610c3e2fbc31385930c52037406a8c1d18c2284c0028ef1002e0d2407f82311a8e42cc55c406981c201bc02f80130216180c34b800501be41244af8969175a235c49688a30cc620f408082a3124e000407380a71d621d3c37b81bb23d231d415490d7157614a403486de8203017c009810b01c2412430f806f0d2e103441e8603000a16fc8d580ff1de60ce41d880a7091a3d8437b40e180de017c009810b0c06187c0028aa7154a0cfc07085670dde22f44f2801701fe20ec19c840d19ce0ec42d28f61027103865528a0b00de2a9c02f80130216180c34b8aa30546036619f932323ee087c77888bb0f822f1c666852b11a625b44cd8b7711fe257c28391d501b20384214406f80be187c09a806f032a195a037c13500be0ff4080844f092620f4266811300de133c19c833102964dd2089c05f0026042c00b8101089e04d43298265143e04941cf805f0026042c30186970c3e27944ef89e912c6226c2f0892d1312189c8dd908b21c2198433186c10b2606fc0b38113190e224424f80e6820304d43298125073e017c009810b0c061a5c30f810123be38d44f289e713be258c44d85e1125a189c84582a921c219842c981bf0226049c4488317255d040609a865304ca287c092805f0026042c30186970c3e008408080e7183225b46028529101627944ef85e1117a24b418a90e1068241fc277888684cb017c009810b0c061a5c77b895f12c624b44f28663002e008408080e71016107c462419587ee20f475590cf0dd20dfa09ac87900bd040641d858c80bf040402f80090d2e00146a3819500c204d20cac0090c3e040402f80c50216180c0028d4710820fdc34b83530caa1b040f08705032a128492184711032378c4f841958c3e040402f934f018a042c37483f71af651b422780d123be17844f2417397c224b440c8189193a198c0e285a0826b187c07380c50216180c1cf8841031a113c8ef8e4713be2f8449688190312) (ReplayFast.packedGroup 6 0x289c58c8f8d193a206447d84ed15e50a9e0858b17022a1f744e68be1139e001c47d8af284b7096c58a42a3983a082e65c8598820f041c0e4cf650f5e075c0b5c1a90035041e0b5874f03e22bcc10582a3162a1ae43bd810b162e289c08a87df139e27544e68c1d000e2e0c46b83c915aa34bc28f826d0392191c08382a685471dbc359420b90521aca0b5c6cb03e2007c7fa816b0402082c15186b3056a208438c85d30b16169c15d810b022a2c5c3e28af30d661f7c15a87d5139e27544e6871915ca001c5c18b4f0ba6162c1a38ad5144a093c89f87b30dda294456142bb8216045458b87c515e6289c58a87dd139e273460e800711ae0f2456a86b30a3e1f543ab864724da3e02151c6cb003e05ac10582011fea0a8c2e98719056b1c8c579810b162e04544d391b3089e2b541ca840107d60ffc5578ae50a422b0a151cff515e61b2c00f816b040a082c15a801503b60f2c572834715e6042c58b81150fbe273c0038ad50d6e17fc778423183b608c20fac18b03ea0a8a02ac52713aa27345c188d7115e32ac371876100a9022e1ad808b08621132148c10b18862c5a0eec31903ba176c00a4175856e0ac416780150af645440ba424f8b5e153a10dc4890ac1026e5728aaf1f02026a0c6c33907fe133209fc73f028504ee0858b17022a1f7c62b8a271382099203dc24f07d60d4c7f78ac3031a2bfc10d8211027e4cb403b807b29960bb411480d10276022209fc10b162e0454561818d15fe012410d8211179e04fc3ef89d518563f8c2c782f70422042c58b81150fbe273c6308a270da60b4c39a8290827f1f7c4eb8c5d027e171210dc10b162e04543ef89cd17c2275466789cf183a0fac5138c8928da4f2457980d10b1e1f8c081805b1632206440a8d4f09d906360858b17022a1f7c4e78c1d07d60d4c10d839528da4f2422785111012202c342818d01121c8c0a387350afe556c58a418d82162c5c08a87df139e30741f58c8915e644149e4858f139a289c15d809d031a2c6215dc1f1022a042c58b8a27046a1d045ed812302fa14a428f938304f1086e0858b17022a1f7c4e78c1d024a0fac10d807b089e4cb440585110d0a18fc3e283a70315086e108810b162e04543ef89cd17c2273c60e83910436503c0ff858f013a2c6428c8b1319162c640858115162e289c7b28af3220a063210dc391011214340c5821102162c5c0928115045a14641728b130d9207342968f42839b0fac1a9898b0996173c0e6808f09420f0209dc10b162e0fac08a8049268a375c28c823513ae2c4c62e86c90276040c1e0898b0b0a1c7a107d46d025a18ec0ff87c506b904b60c58c270435045608a810b162e04b456183e107ae2abc572824f161207dc3ed8b15041e04ac07d8b18841f0454096810b162e2b0c1f083d715ca093c58483cd13821f6c4e78c6117de0aec1078d0309fe307439f8741139a289c5799105024613bc25183148577113c196424f82162c5c1a98aaf144e562c07b93f1022e5324579932d03fe163c04e8b190fb6273c4e689d718ae30745f089891e2e32e48de8189061904b6085812d162e1f6c4e78c1d1382201c39a8b150e7e1d04085812d16122c5c3ed89cf183a275c4c489cd17c227545c18bef18c2270408a83cd144e202c227820f0a0a2bfc0218aaf07b22b944348b191a7e327409a85432a1e1662107c6270c5a03446a19070825b09640858115079a2c5c513824f15fe04b457283d9155e562c07b8af30fb6273c4e68c61183a245c5f0820f162a0ce417d8723028e0aec405844f288e0bac90087cb0f9a0d6437992db0c7e15fc1978cb303620e2458c42bb8e46562c5798347100a32cc58c883f0ede0aec81387b885f703dc40388090d0a113ca23837b0f9a084436c863e841f1f6c4e78c1d220a275474b85eb0e6a3a6c8768f891ae61a6c17d850a825b093c57f811504b2042c58b8a2706a6083c58a87db139e275460e8e97025a2bcc046910521da163c0c788ef0bd61cd47c48d7305f60c8a107c327022a093c57f810b162e1f6c4e78c61079a0d4c9148c1d073e09641b38a27024a562c8c083e315e6113c488910510121d041074327879a04541a9886916320c9c5798461090e181c5a081cb0b9d093e08a810b162e010c55783d915ca0d4c1278b1510d22c641938af308c2121c2238cf90c0d0c9e0858b17144e1f6c192c9cf13aa273460e8b8317c20b1e8828cb9055346f4131cc9d0b31093e0858b17022a010c55783d915ca1f6c39a89cf18c23074404844f1bfe54f2096c115079a042c58b8c8904224e4a08ac3cd02162c5c56a83dd07a60f7c5618aaf0552042c5728ad5162e0b1c29a864f022a098c0968b150e6a1f6c6919393139e088426441618c9e0454131812d00a2093c0b086150a6504b632786ed0259098e0f58262858f042c58b8aff15ca1f6c4e789cd000e2f8457982c7162a0c9c58c8819193a3c7c0c48324864f0d6c24387d5107e30e47849332858f0d6c243810b162e2bfc3ed89d5199e1e1c74a8d3b112e13dc58987d5064e486461c8f09002a062c9fd82c726950d26369837510110c865798007139e080a154cb091382042c58b8cd102162c5c4f2880b06ee335c6df42a7854e2aba060cd871632042c58b844f144e0c8456a87db2726273c4ea89cd0422307474b8b83255e2d3c27e82a9155e)) (q (ReplayFast.packedGroup 6 0x2be0be85451116038a03cc079031502a61b28508813f086413c407b868a09e201dc2e10bd21b1201cc03915aa0c840858b1700722b54513807b00762c6410189cf13aa27344eb8c1d17062f844c48f9d193a42945a9809b8b3201560a1920312b620640e39266809b062414c403b80f6042c08a8b1700722b5451387df139e27344eb8c1d169e31744c480c1067e04147ce803b009a0494342880710161b0435f845b0716166c2f4404d820a01ec060810b162e04543ef89d718ba273401c8ad5144e00ec04f8b13009a015478f404d9626042c58b81150fbe273c60e8c61095a250c6918b53099100ee306860b073e235c5a78a27155e026c6da88cb004e08fc122803b0a3e013483c409f80f62c543b780d70f864cbc04f8b09015204142ff803915aa030419f848d107e042c08a8b17144e03e457f853b09ee44e431c863f089e055c057410580722b5403d80c1067e042c58b8115165d03e632781f481832c5441f8ae509e61ec412886fb037d027e0858b1700722b5408a87df139e2fbc34b8c1d013e187c127407b82162c5c01c8ad5022a1f744e78bef183a01ec58489c1049e027e1b8880a80f7042c58b81150fba273c60e807b1e96042c58b81150fba275c4c4809f100a335204fc11502162c5c3ee89cf18c2030203dc07b04b2042c58b803915aa04543ee89d517063a5c4e78c1d013e41ec8758f9d144e142c17b86de813f1cd43c8407b82162c5c01c8ad5022a1f744ea8e97139e263c60e8415144e2b0c0828239047a01ec589875103e21c9c14f87031f3a063c150407b820a08d420a8ac300f62b9405480f906b6121c08a810b162e318c58c87d5013e0f2c1188ce4820b1054561807b02162c5c08a87dd13aa2e0c5b08b130152472c07ccae5090e1d3c3aa8b190faa20cc04fc7d506b60bbc1298a991e220fd4171407b8072097456a403982162c5c08a807b0fbe27340c680f92b1600e45618ae5047e2abc46b8b4f013d00e601c8b15031a042c58b81150fbe273c6308f4d001503e601c8b1502162c5c08a807b0fbe273c6308ae502762c2201cc18d02162c5c08a807b0fbe273446b8ae503362c4c01c876f01f2128c09582b280730634230841502162c5c08a807b0fbe27345a78be113aa2e0c572819b16260d9c5138b191e2a327412d824304c2095414880a92b162abc07c874f0ee21ac46fc821b168233e40c08bc509ae2b0c13f8039047e041207cc19b162602a40c681070f8607cc99782a311ee03e40fb42a388c21f0c38c871b0b9216140ba808916824fcc981429182162c5c08a87df13ae26244e78c1d1612270453a81bb1015096e23e925e83770b6448e8ebf08bd06360858b17022a01ec3ef89cd17c22b94579818d16323c5464e81ba831b01ec5728af3068e042c58b81150fbe273c0c6824f89463bc20c6c25b162a20fc03d8ae515e60d1c08387c70f86042c58b81150fbe27345a7819b162602a412793f1155e3e045ba83af08e208fc0c68ac2849f1dbc236932d08d62da447b824f1725096e0858b17022a1f7c4e78c1d18c20aea083c10b162e04543ef89cf183a318408382ce81830304368413b822a042c58b8735124a0b6c28d4107820e04ea0fbc46106aa0e6c1cb83ff045907ce230819b1626086c7b2850116820adc0ba8a91030205dc3648fd88377042c58b81150fbe27345f089d51706273c60e8a27220a0a8a09dcb1902162c5c08a807b0fbe273446b8b4f17c22b941b38c63196604ec579958b155e3dac04d410782162c5c08a807b0fbe27345a78ae503362c4c51380d70ede20fc5798833068e11c42d293230b720eaa03dc35307d60e7c0858b1706ce289c10189cf139a315c60e8be103e62c640838c9d027638f4132818908e201ec58a869b09da2bcc2d08461054e06ec2e78bc483e7080c4e78c6106a60e7c0cd8b1309e61f540fb80a900f63eac0448f4d2951066e0858b170df60d9c51387db139e27346308c1d169e235c08a80b31ad2250c12d81f113821a74227821106f613a42378f8115ca0d1c2aa83af03e644140cd81230a3e0a42159cdb7155d0a9e2308355022a042c58b84012b160e5c58489c11ba50a46882819b0565096e39982d5134d07c634d87311c7d066e3998457134d05a61f58353078501e60f8810b162e04543ef89cd11ae27545c189cf01521f142ff8b13003e191c081816915aa066c57991c115ca01e416e823516c22c520b4c10303e2042c58b87cd0bfe016c5728f8102d2562c561896715e507c60858b17022a1f7c4e680a9162636a458c40a982162c5c08a87df02162c5c15a80a904b617fc0f8900915e60d1c2498ae484b727345a789cf022a042c58b82b5015211c436581f115e6066c56a83571d0a2b941a39017075a2b0c7c08227128907c615a848d0151041e08a82908153042c58b8a27022a1f744e789d5139a30745c18be101522c6464e82a715aa041c5798cb9237a44142cc410785721402054c2d30f8e042c58b81150fba27545c189cf18c2007c51387d515ca041c7fa874f0ef61dbc36f86dd1a5e06ec58a852b1e9a02a2083c2d30faa2b940858b17022a1f744e78c1d020e07c45138af3068e402428f83c904b50b4e0858b17022a1f744e78c1d18c2041c15a88390ede0b3e58a82bb8e6a1b440608808856b042c58b81150fba27345f089cf183a) (q (ReplayFast.packedGroup 6 0x18f4061863e81a3143c068807681871934002802f1f56029c31886ab0afe125429c40bb800a2eac04280a701d600bc0508fab06aa497432880bb05620adc38a80770a1e14e403285d9000a10bc071902c81771b24224871f174e139c31c402f805e2d72050c005010a029c0758fab0d922eac03780a1036606d407a81ad089208cc38787150176143431a81130e9e002435981df0d6220547cc86428177001404280a701d63eac29c8f790bb2030a050c005010a029c07580a109ce1c547d8863e8143001404280a701d63eac364871f086a0284326811f0ef61de4298814f0c6202ea08fc00500de021405380eb0d9202845d5871f005e00e47d58355016e0024328874f01df04842b240a1800a2eac04280a701d61b2438f802f1f561d3c03780b71ef218ec2868685036203bc08980090d66077c35888150142190a089c0050ef61dbc21281a51d3a1fe2077c6c9014e01bc25c811f0122076c4418005081e1ff43ff879f23b503ae1b08e2103b103463e5836109ce4ed2022c5b50089030e3268530814f030c0688441086a0d841aa833d0f9600140428ff5005e00e415b82b1031601bc05386b301d6194438780ef0c6a49740d681df002a161429c851d0c123ba2077c00500de03443e580851fea062c06182b1005e0d8421a80eb0ca21c3c05386b308820adc077863f02261c642bf858500ee31bc1da4113810a3fd40c580ef0c7e1a14002806f01a21f2c06182b1005e0d8421a80eb0ca2193401c87230c124a8438340ef810a3fd40c580c30562001401780d10f960d8421a80eb0ca2193405386b300de110401c82b70a1e18c427384e500ee06e40f480150bba177c30487071136261462740eb800a03bc2878a65165a03ac03b88410c7606c43fc87a90fe503be31c8f7f0b6a169c38c40eb800a143c5328b2d00ee210450a87a90ff1034600280851fea030c017803900de3eac06881f301de062c05b8113019e23b4053800901d604860868225154903ae0758038822700140428ff5018600bc01c806f1f5603440f980ef020604840ed883901d71a2408940d1810a03bc0028ff503163eac061802f0d0a034407580cf0206085c41c8113801201bc01c8085016e2d040898a130c2e25bc2214113867e18248b9864681d7030c15b80d1076a00140428ff5005e03bc2238fab07ca18cc05380eb0d66077a075c0050976130c3fe40d1800a02147fa80c3005e0ac40778447036e01dc342844f11b61c5c0c58fab00de02dc048811301a223b407580a70d66057c9668827067e0552089c18b0336033a077c0c3000a02147fa88db0e2e062c7d5802f056e0ac40bd80bf030201dc00a81130b6216b431e864d01dd044e00280851fea236c0c58fab017e030c158817b00ee0adc0c080150e2e00bc17a863f0c9a16ac077c52f0bba029c359402f856e0ac4017932925ea00542e991890456110444040c3810a3fd400280c301de1f2c689836081df3eac0c3844c818702147fa8005018603bc7d580bf089903be07780c3010a3fd40c587cb06aa0d8439084e70c72194492e8a5f138d03be0428fb102261aaa061c0c301de044e2da85a70e3903be04280c31f621aaa061c0851fea062c31d863f0c9a2452042c005018610f40778fab030e00e40c5817b017e10fc219847100de02dc10d848d23b2044c094855d1a8e23dc48a80850e3a104c31f4129801204ec9664113801200e4238874f0ee24b3440e8609221103be00280c3087a3eac21f8bab0d96184c0ea8073055e03bc0948e6c81df00145d5848d0c26002406180790bfe059c5cf85690cd224bc4f888fa818700140618bab057203bc357821a81df044c06185cd05721b2c01c8723091a11940048b690e9e09c2061c0c3022600e4238806f016e001410d848d00120594077844f095e4c4c25488570af61acc0c186892511059624680090436044c01c80051f561b242c2843b0e421c7c3a7872304e103be03780b7091a044c245821b0316030c002836103b2112c15887170e2603bc067819b00ee0484002840f0ca222940f68f7f02ca155c28a419b8316048432886a703e503be01c847101de03ac03b86b30307057c9668659104d057e002855d0be24e9a061c00506aa3eac23091d90b9a030c4764113800a184c5d5861304364a2c2c386a325ea1a0c98982b103ba112c3e5838480df066c037822f07ee044c037835b0336001430987cf02be19340c185fa82bf044c037835b0336001430987cf005e057c101847122ba082436692bd103e191433f420380de004c0a3835b0336184c0048c3d212226344ef844f0da61b44059821109ee1a146bd863f26ca297c1b94113890e044a0fac4dd0dad044e002923b07f601bc1ad839f140a0f148bc8025022600b2037c5bd00dd07ce0c58651059107c647d8550818f08147aa844d2736119400d406f83360d6c1cf8005018e351c103884100dd031e01c8689000a0fdc61c84870012066c1ad839f082a031c3048fab02e6277c405844f1eca553c9b0419b818a066c2de805f031a0d6c03788411c11066e2de8415018a066a0dfc1c10b41066e00484a3007227041cf817313be02ca07fc0ff1031063602f813282af18e425e863e82770cfc81a411581ce2be2085c0091649041e2b7856b0bf904160a18e7881f31b2c54a40e38f3e1e0a060d2c11ea5) (ReplayFast.packedGroup 6 0x16cc0854065803e2c3406280390e6a02aa01fc03f000a01946a380130141019601f801300ca002400f806710ea2b62033c0130012031400f801101ce09dc4f8806b2a29019601f80130012007c29a801101ce1544942827713e100fe02f803f15a600440738341003e128c8d3403f80721a2400f87d900ce042c0328069010a2fcc01f408592521f92034c0b700721a243ec80670216019400f85350022039c00286090e0e25b444d8007130a372c30284971a8e2ae2033c039003e00440738067016e11dc4168617196d019e409801101ce019c420936e80cf00e400f8875007f007c00880e715b2001c043401f803e00fc02f8afc807f00fc0338195016d019e01f883d003e001403386ef0dd20214348805f00d1021600f803f00ce1ba4377883d010a0e7c06c80050ca63322042c0110121019e41e808500cd024602f8158810b103c7b64067902612c43b1801101ce017c5568ad3017e36da01fc01f010a019c0508067094e00fa033c0051a8e019a042c01f018a128c0048011010a039a034c0c5094600440738d651559019e02f8e08803f001406180690aba193443c80090ba2019c01c864d07ee001400880e70a2621e45ea806106a600242ae8053003e0d740ff8209040a35ec25783c5020604742b28091261e16a41bc40678c9a0fdc002801101ce144c43c8bd500c20d4c3ff81c300ce014c259871106ba07fc2578d7a80d300140348065205a0024420864280d3038c55f8a1f01860fdc1cf801101ce001455580690fca081c00486fb00c2014c1fc835d03fe00e49e48d7b0c121a242c7844f01be2172071c0c3000a351c0718aab00d32c0c50f801101ce1f6432187350216004c01c883d092618243448c5f002e172c19490f71d9625b44f3806909be0d3480192af0bcd038e0028d4700ca190c00440c38022039c00280b7018601948168009108211dc40c89f1183a190c002902d108210bc328806500221bbca0a830b1892113c4298038818702dc07180c30c9a00142ae80b70022039c1a380eb002600e4a6a86090d12463c6ca40eb8022039c0048827021a07e473f40c3816e038c00880e7068e2afc555810d07aa030c01c86fd2005030e00880c301cd038e00880e7000a351c206851315562c0c50f810d01c600e4009800908ee20644f989f11c0e226c60e92790c8e0f24122851e81c7400c4b68c1d000a351c206851301a3005c58140c3802639fc00440bf800e25b2050c0110279021639680b680df004c01c406b90ea00ca02ec38d0ae1014e1a980051402119c03540359cc211ca017c6c925b5004602988410022017c01a806f016e0cfc017800500ba2b145608a0f0aba40b455f8aa3063631cc0098009113601e64f985b710290176008806f016e0f3c029805f067e08fc02e80c5094600e4778828712062bf49d786e080bb014c4208011006a01bc05b833f005e00142ae902d00ba2ac4555831b0026496c004405d80a62104002902d0aba01bc05b823f00220f3c01a833f005e04347ad91e5075e4e3c7038ef113e61e84009800923ba2052029c053005e028401a806f0585014e0508410806b06340088367005e001401a86511a8e0284004802500b900d60178005081a351c762851300690046008805f00de02dc0028d471082014c5698ab90aba40b430287bf1385014e42080051a8e00bc1aa83351dde11842018ec3001208448ec814729961b4c4c68c3d08e2133c22481cb014d0046050802f259a004404280250071004601780a1001215444f88c1d00a6100c00280bf00221ffa029c05f005e0314585807916110046037802f01420b0c1bc80090aa227cc05f89f51d2e226c05b958b00a61bd40a380850e8e209c3c7803900222d6c7f640bf80be028401781451c1102ee10082aa814f054c2e740a1805e20f42468404810f25b48a24085805e0de40a38271001101e67c18b0c80bb00bc1bc803900de03bc05b402f805e031401c86fb00de02dc20a80051382017c511813315820edc03c8ad31c3a0cfc1e7825d161a035c004826b08ba116c1338c61183a31948308ef10daa4294308812300c62374136893d03fa025428482a500ba062203cc05f005e04cc062835508c23bbc8ec94cb039e11141dc80fd034e00740ea80e8805f0214017818b0f5e184c7b28167089e072403c85ff014e220c00480a1010e36ea050c7231e7223ea043c0090e9e15a405d8668805f029c3a78085000a2eac050802f06c207640c087130ef611140438685089e391c0044087800a2eac050802f03b202fc31f82f50c9a145403a81f7000a2eac01781f30142061c05381810ef600e4037874f016e03bc004402f814202140028fab0d921104043871f09ce00bc7d889f8805f02840028fab08821b24043871f09ce15fc5d5802f06aa1aac0ab40bba4662052043c085014200147d5844101763ec42da8723014e1d3c34286ab1c86021a05dc0051f560d5405080bb0c7e18e40d384bc817702840028fab086e0d545d580a7010a143c05d807705d2030c31d925d085e1fcc0e580d10039030e0028fab014210dc042865119f2030c26840d18dee17e2061c7f5099502ee05380a100e205dc358874c81430014053808501d63eac1aa80a10e16112487180bb0a1e43ea05dc63f0c7206cc25e40a1800a021405380eb1f562eac05080bb01a2))))) (q (q (q (ReplayFast.packedGroup 6 0x75615f86891d3505161b383dd0289074e1ef8ab71c7a2aca0e7c31509dd072e1e880a081d346a405f40bb867e045401280c4810f1efc0438646803b059c255885e8037007400d80e8811f023c05d8562839312dc40b41c38536086412088ac837b1a642a341b9827653c401c41b7818e00147cc8d60836b03540b641b399b20fba0d8c0ab0fb601bc0d88ad900262b5c50981ac8363284c03786090362273c4e689d718ae307449788d713121a243308f911e2e3d747c1880b0932137c2ca849b0ae6252c1e441b18fb602aa0d6c9cf04fa1cc462f415786ce001c0ab402980521e5a001c343000506ae3df86608037197400d401d8cba007201cc681007106a633e8038830f061c01c41a78b0600e20d2c6a30071066e352803882ff05fc01c4185830a00e20cac57d007106362c380388307162401c41818b0200e204cc553007102563098038805300a404c406b8d3601aa001c003012905ee90a82fc82ef429427640ed86b203b20bac4570b4505c61fa87f0812f025c05a40838106032a0b6c02b0a8905ae2478cf282cb20fc672416386aa0ee20afc3eb130d05661f6827282af3d6408a4155a7d602fa0a9d3e5016905469dc8114829f5194085414d97a6032a0a2c1ab019904f60098024827719e401c41298d0600e2090c7db0a4e273446b8b47111e1da43b5828e81db01dc076947923de08b208fc3c307d60fcc0304005800a43e208ec0050299044e002838681df00141d040eb800a0c7a073c00505a1038e00281bc81bf001421640dd800a49c206cc005227d035e002943a819b001456440cb800a28ca063c005163903160028aea8187001459040bf800a2c1205bc0050cb502d60028b0e8157001456d40a1800a2ad2048c0050fad022e00286f0810f0624093408380564a6c511406b8e7e317c2e58983216100ce8018609016a435c81040218a5201ac6974013800a1dbc009803900e21ec4575860901061c8c47b80870066008456d88671591021e0028ff9063e43da041c00500e2004c01c86090ede1ec441f8087063e020c77888bf226e25b44798d1b00962c142b485f320a60e0438e882b0029021e0028071002600e4304876f0f622bac7fc80d700661f0c56d8719067e15a445f88f30cc1020e0028071002600e4304876f0f6220fc18f88bf11e6012c2b4838109664cea038c071082a1dbc00980390f6200cc0438a130d121f6c4e78c57183a317c78b80831015021e0098039180202163ed89cf183a3d7439f836280671dbc06b87c3265e12347fa8c1303ee00cc0d388f680e31dbc3d88013007201c450d8adf0c121f6c4e78c572012307462f8f17067e214c041c73f093501c600980390c12004c01c8689002600e43ed89cf125e198c60e8853083e3bc2035c3030ed901a60028aeb01962be2033c005160a34245874053800a2c143cc8ada8097001400980390c123fe43304025893a0d6c3ea8013004a023c02583cb02a20c3c222844d019a06a400e404b804a004c049849d00d6022a012c053009600944bc825080970d6c009849d00a601a40638a99189a0d6c009849d00a601a40638a99079a1f54033820d0f9e012c14a820103a625849478073034e29640388f4f07ea4832038c005002600e43a787751f7647cc04187dd139e263c3818ac51d5a2b5a034d17900d20c5a029c07100a5020e0028b1d15922b6c7c18b3128d1014e00287d506b612741e283cd079608d40098253040a3d54029844d089e075c7a7874f23962c747918d6880e31f54354406b862612cc7a74069a2f20af4038896080cf4e6c02940658fbe273446b81030026400c01c405f9f0a2792029c44502d61132025c35b0026127406383f3153100fe1b0854c80671c6c0ba8718804b1f545064021907e123423283392a0a2dba00fc77700290046313862901ba1512004c00514662be458e817102da041a002c005003e14d401082590dea007c293803f0ec60024010802500920964002801101ce21d4517847513be24fc868803313e615448de95150312090c1fc84090072115c4294033803e149c01f802500420964002889b1f2e31cc0b1837907f202da010c021004b0094004800500962252012c01f000a225400980390d122fca010c05300be007c0108005094a2b1a010c0530042017c0048005003e004407386090a4e00e401288750066020c05b405f8026182401c4053807e0044073805f0012014c2388477016e490c11a87f7003d017e00f85271a3625c45c1896d002600e449786890cc207ec00880e70cc605bc745951f0fee0c0c2e1824880a732dc00f400580a6004c010801f0a6a002400880e700be11dc002803f133a210478380651546149c0868a8c80cb014c009801f0012004407392df00bf014c01f8841000a3c1c01080b707f2081a029c0390c12017c01c8005007e0084201801f0a6a26744208f07228a226c4f98065016e014c1ae82350fed019600480111966039a02fc0390c12008400f8535007e267400288411e0e1f9405b801121ce039a010c03f003e14d400880e7000a00844208f07018a017c01c89c10946288ca8e87f712da226c11a83b7183a24bc4c289f3013a41fc1568008809721d400f4021818a007c29a80650042017c39a8e3b1c66012a032c05f00ca007c29a8005007e195c7614065807e007c29a87d900ca) (ReplayFast.packedGroup 6 0x4554952833f068a0f1c2cc864901c2049c10f83dd006100ee0bf88f7007502963ed89cf18c215dc052860122a9080e3f089cf10f602963ed89cf183a2d4c6308957291e048c1a59009068a05b4052823a84031f6c13d89ce83ff051c7568ac1236604cc57841fd85be0b9435681cc83f706e431f40198c061a1c00c41f995d2217c55941a98b8e16820a4c1490352061400a40cf9fa2033a0f9c34502da56bc36a41ed8b82198201fc2b9007d01ee1a1807a83d3086411d41e18e6e36120edd03b03710746364857f0e31072e0c08039007700ec0c286b083872064591419d9f5623b41cd4199830200e20bcc7c5031607440a9c24d06b9053e3df84230cc505260c6813a81eb1b2c95f407985120a2c376804e80af0d6498e808880a71f2c36586c90a2d01463e6931d0315011e0c0871e807705fc0bc8fdb030d007e07a801f00de053c089819d067202ac02381cb00760f3402980510dda076c11b82231cb61edc78c824b19e2177c2fa8057000a095c0cc92ef0ab6329c0f081150d8a001c4c14057902a046c4fb811513124c4c36281e1097d014e00f806f01ea02fc0a780ab0196072c092803b0a4e054c029898513ca27cc78b8b5300ae2062029c89b1c060e9200fc0f5015600ec19f8609117a27cc4f281c30226072c023819d003e053c19c80cb079a014c02886ed04460a4c95882f304220b1403c8f9d214a32740a441c381ea044c0e58047007602ac19f819d003e20b40a7401f867220fc03f801f0dda03a20bcc1830d921c620aac47d0ed6091c5da4153a14a2cc49144149831e05f40a188e504c20a9478a89f313e222f423d811d848a07f208dc00724f504460c091da821f1f2c3648187089504260c6821a81eb00ec1e981b115ba03d40e58a13024a1f6c4e789d5139a275c62b8c1d1f1a2e0c5f089891a7e3c5408488071b621a7416a830c82130494402826881eb00ec1e98a1303622b7407a876b0ed21f6c4e789cd183a3e345f0880910163c543a0826e81eb00ec1e987db139a2f840d8881515b9027e0ed8284808f011c01d83d303622b740e5819d14261c8c09287db139e27340ee8c61183a2f844038809214a35e4342869d02a6025436884f7013e23dc08e894305aa32cc274409f81ea18fa02bc47d08fe0c32023c09f0226072c0ce83cd0672077c05f803b01560cfc065872300ae20fc3d2814f0212047403c88bd1d923b04305860d0dae08441ba82190526424413f804708fa11fc29f826082131c8c1e6874311ee07b40aa81490212206202bc1130396067419c872300760f3402b80130e8623dc0a781ed02f205548494057813e044c0ce83cd0672047402b82f90999015e08e809f0156032c391803b08e2015c344806f029e01e48488ec906ea1b5a02bc03b01560cfc391880703b2277c0378be100ad027e01d80ab067e1c8c04f806f0d120762084cc5f13e1027e0a783cd0226072c0ce803b01560ce40ef80bf0a06032c04f89851306260444d8c1d17c23c345a98f9d103206240a183a304c2148c325409f829e0f3408981cb033a00ec055833f0672077c05f84f90a06032c391810903c207b420e88f7023a01e4ad588bd1d9205f4306809f0da504260e5819d022602ac1e6833903be02fc01d833f029e04240f484f90a06032c3918125023611c4848881901fe2a3422d845d13e60524088810f02fa048c47b85e904f2047487881c3048507a639183cd0a6e1b140f0811b08e207a440c41098212053c1e681130396067401d80ab0672077c05f850301961c8c092844f09862024848815513ca277c4f483a308fa11fc3a18ec911362f844c4864b023a3c04397869d061904260a783cd0226072c0ce803b0672077c05f872303e6113c40489e513be27a444d8be11312206423883a30212192c0f0909483e70f3408981cb033a02ac19c8723099a05e423888f7023a41ac0f4c1c113e1077e02886ed25620bb414941cb807613c40e580aa83af02fc1a880c2833b06740eb806f007602ac19f80c3002e277c109806e83b3182487b41d7833a035a0eace9918c230747788b53101242947ce860b00c60dd449e85090dad07066308c1d0691067601d83d303624b320aac47108ee132c98981148293206484889f1089e0ddc22a8c1d16d6045440380b502fe1a140a4401f907e0ce492a8eb9003d015e40c814e807703140ec82bf03aa053c0eb805702aa2b341ef8a17079a0674238803a833b07540a7841b018900ee3ed89d71312275474b85eb1702312c0f0819d0382132c18e832b0f2a1ce439b875d0075075603780c503aa07660eb80c5159a044c1e6833903b22bb4009883f023a13342468adf08aa06820eec9cd17c21a2414641d9818a015c0aa87db139e2b3400389cd17c230747ce90a5142e2d4c0918923083606244d8848083af113c06281d903ae0afa0ecc44f018a2b343ed81a1139e047460e80071016202456f868524121a243919313012a060401c818508721ac438e41d78e6a427a02bc0c500ae0afc0eb8e3d029d015e08980c509e2076c1e686ed046e014419c829303fe2b349778057204607620edc2370dda0ce412f41d9846e014419c86ed052607fc1088cf1018a36c43ed8147139e329c0038ade83af0314278811300a20f340eb83390dda08dc41f807f19ce0a4c72b81ff204649520ebc0c500de)) (q (ReplayFast.packedGroup 6 0xaa205cc9cf18ca001c5ec81ad15e9016601d8129030606341b08450809b03ec5784049939a2f8440c8689009900a62438e2c801b000c05580bb01860164011873500de005c4f2804913be24b44f389ab1d2e3b24065861f124a1b4410c800d018e309413a400d80de005c4f28ec9124a086470189e71d2e1cd427e8e230da24abc4ef892d0d12032c30f86fb0052012c3048ca91b4e136c45e80b9001900a62f581e109f200a205dc00300b2004c06e80ab00de1a2405d81d881032d4c8528f9d02850166001805901ad01ee5328fd280b3000c08580230156032c30f807b082a020401880c7000a35844f88c1d01c100c620a805913be2f8440c88fb08e2062c01886890c1243dc19f817280b3201c7ae868500b1020620a80cb01ba02044ef8be1103223ec238818b00c600c434e86091be605ca040c73f0e821cac06e841501963e7409188dd0102031419f8155054a037c4f989f1117a147c10c811c81bf327478a824281033e7405e873f0e821e1c30f848700c627cc44d80270d124514040880a804f025401340638e7e1d04091872b082a1e1c64e818911f6090c0c5920300620a04031407b8156045403d872b0ebe037a03ec07d03c604143614063817a1a2439f8741193a0624082806304c22604ab340d3930a27cc64e818901a50386ad590a51f3a063c4728d61263e27c48af947681bf0d04003845502362fac4cd89f121fe32744318d3f237a0864124406397c22064496873f0e821a2403180bd12aa098478a81c5026a05ca040c17d0102260c4cd89f1193a34fc069c819020a455c13040819272318404090611de214244a9847a810324bc63081ab06de369c36a407b8156032c08a8341000e11544cd89f1193a34fc8de82550102098444588e500f6034c40480df21fe27944ef9135117a254492681930ce9034e22a83410e8202f47ce869d13be0a7442789510326549203dc0ab022a1154065807b017a202406f90ff13ca034c1108ec902f502f63a0813e80f711541a0869d01b60a7202cc095007600c408480388063049c01d931321f6111c158836100ee060c0cd8038804f049c01d93ac80071f744e78c610aee000c03787dd139e307409e8136804301bc00987dd139e30740a38f5c8007000c011861f259a03bc3ee89cd17c227545c189cf18c215dc60e8f8d16a63e741318031137605fa001c0230fba273c6308c1d0aee025c05e800701c22bec7ce813d0246000c7e286d31012086402c4003831e26cc091817d0fba273446b89d51706273c63287870c3e1bec01085ff0c1205fc28f803b024e000c9d6802715d900867788bbd004201ea09ec73f0d3638fa070c7dd139e318460e80970aee27345f089d517063e3464e8f9d04c6480c40c81c701c104d630786890ae61992093c1a50e86072a073c68902e503864eb89890f0e1b1478f8104817b1f744e78c610aee275c4c489cd17c227545c18c570f0e2b7404dcc9d1f1a318460e80971e2e026a052ca4d17b5027e4e68be1073e0a6434281992759025e3a08fa91011020e0d4881880b30dbc28f8ef0806f2cfc38182cb09d1008e011803701ae030c05a806f0d1a1cd40558ed5100e27947648963124a13ac0379097016901261108d96806f008c01b8e0900de1a2404b4037804600dc024806f0c061a346698c61183a45542bb8b530179012626080ee806f473c56c4023806e007c1cf8023016a1a5c05580cb0092204c0378013027a180c06e80c7022a115440789df12a224b402580590922198c2e193d502de0c1424240498046042c01b801f073e02d405586970196180425a8cb5217220640c483bf0b4100de01180b5006e02fc102802301cd00de01180b50d2e02ac070806f002620fc30180dd017600dc8d58bc70142263471180cd024e027a01bc0130176037409e81de804700dc56987db139e001c57881e9006e2b4c0118afd0f0e07fc0098b1115a61f6c4e78c1d16a63e7451190a5028623ac0be800715e2275c4c489cd17c227546158c6518c204cc5608e1d221e0c0490b8049061a01ec09a837d100a388a01bc023014a06c45098add15a21a5c28287db139e27544e689d7026a2fbc60e8a3517062f844c4862d10161d0484c819f0b31008e01b808315a60514099802315e106860d08ab0810700dc0dd808303e612c4804408383761a5c04187db12ae273c4ea89cd026a157c5c18be10e82098a0f9c69706da0da46388dc683771a5c3ed89cf0376397201bc1f315a614d43c381ff00262c4456987df139e30747ce90a514462d4c0a188eb02fa21b40038af113ae26244e68be113aa30ac0998ac11c3a0c048878037193a131a0f9c2070fbe273c63281f317ae080a0f9c7df139e1efc0f9420794ea1f7c0ddc69703622b744eb8989139a2f8484c89cf183a202c4ea8b830e8204d45098d3f0b32090c88281ba840b01bc00986030d1a037467f41df822a1154866880e81770d0405d41278672102c0ef40e7816a038605586010216032c65a81f312da266c4f892a51a7e090c0709089178e27944c68b53253e523c09140e18c02032c19f8343068a0f1c073864901c213fc093821f1c9635220f9cc6117de307443d8ef116a64a7c0f941e9826605120bfc60b0c1a018c091893d04da14240f440318fb627545c189cd17c234fc64e89cf183a2d4c46b8c652012) (q (ReplayFast.packedGroup 6 0x6e4981802c807300343428264805b000c6458039005a303a072c04d0fb5037e001835302f202340d28079016e03640ed820e80f3000c1a9808d034a05e419c85110c7e03941c88079049a037c04440e5800605e41a9808d034a144431f805701bf06540dc40db801a09641cf8001079a04941f1890d12261f6c45b89cf139a275c60e8be11312036c02691bd220a079c63584790485036e001804306a605e41c78117011a113c2358227034a202406c8723028e40ec28792db19164fec3e18c0e81ab1f6c2ac89cf13aa27345c18be1183a44148de80db07b2285c06a40dba37a30748828a0b01ab327410540d3828e441405988090a961a5cabf869b08ae46f451181230622072205cc1dd01dd02662388819224901fe349807e80cb0c541a7816c8043000c04c82270b2d004604a8048800f001c57640018fba273c0088065002201bc05c8021183a3d743ef89cd13ae235c62e800103f21cec1b1406580ca000a068c06f0146016a05dca2f04022c3205cc011004202ec3ee89cf183a01bc06980b8813b0274068805a81a7000c037803d06a61f5404e8f091eba1c8c0a382ef0ef605c412982830d96208a068c00301ee0eeca6440bb804202ac008806f01731f74057c9cf183a0b0406840ab8086000a031c003107e0fac04e833b04a612840318cde80cb019402d40a59772080204dc00328de2bd2040cc5f139d01fe22c880e80c7000c41f835307d61f54249809d022e08d419d86df0e9e1c441d4402180420042022c09709d100c6001805b09260fac1a9883f10d23234018808d02f2052c0224055801a018a008c00d0022015451b8afb15da0d1c3ee8dad139e273480b8b1118c2307448b8ef1169e2b2c04b85ff0c1a182430580a5048a147c13c88c111c2231c3698943124a1c8c0a3873f164601fc091844f1016065c17f4055802202043ef89cd17c2273c60e8cb913aa2e0c0a680ba8023003402a87dd139e27544e68c6117de307446b8577012e026c05584b116220c545e3948f22060d3c091816d177a02bc4a581cf1ad600442ba852909c502ae04d87dd139e31842bb800306a61f744e783eb28de2c7c7f78c6101de23dc09e827d01564cb404693c900ee0e3c02981fc8157000c04a81a5030206e4072839881371f744e78c610aee026c02ac39f28262bec3c387dd139e27544e689d718ae318460e8f8d17062f844c480971a7e3c9450d88191e2e01542d040a9801a477c19890968023180c3469097062a0354008409f983a0b1a04dc3250fb9020650d8adf15f61f744e789d5139a315c6308c1d17062f8404b8c9d1e2a3c5c2cc407f80060ffc029807f0f8e15e4046818119d501fe00183ff00a60ce43e786b706b2095c0c18ceb06f601e203dc23508e2047a031c68904c90186030800318c215dc1a983eb004e0126001835300910186001835315f6358457a8049a2163eac04494c8804f000c60e8c6128de2c7c04b80ba801b0d9c001c003009201bc013800d018602ac00b814113be0dac10940498006009c06b402388c621ba00fc8d717c22acc0e186090b8e217c61f8100800f03ec5714003803e06c40378007004e000c1ef8ab314161a243ed89cf139a275c62b8f1718be235c4c4873d0045007e01380ef218e009c00381d30005001e003801f0226000a00fc007003e012424987d507ea00941ad8a9905de3c24129877b1fe90126003801f0362051424987d500de0fd43ef89cd0172235c1778932803f001c01380ef000605148634007800e007c00140239c9e400a003c40b004e012403781b10faa124c5028007004a0d6c4de93391e124fec3bd80151072008c364818b00f5001e01387db139e307400389088093009c07790c7004e03bc1cf812500461f6c4e789cd17c2001c0249413012a206440a855103e20624146874f013e1a140c281870d92060c53284f50276175c09c4027801a007c0138013004a06c403783cd107e124c03080dd022a1a2422a880f13ca3b2471180cd0672246c2699397035e0644018956280c3009c006801f092620fc009802503620f341ef81450672246c227939703220684018c339107e059403f89fb0271009e031810b00c20284055800d07b60334065801f004600c429381b71c3614943b5806d183a001c040811504c2009c0f1828080db25b44cd89f10c961b8c40c8103046a11c403640318c3e032c04d81150062031c06e8d6113e230740ea83691ad1026e1a0800708aa4c8c4c189f1103232741998177126e27940548ec911f222f4306827f04321b5c1c180db017901860928063021602ac0658023013602fc29381b70a4a386c3b580d30a4e042c006801f073e0f9c12c8061022a009c14081bf01fd034e486890f048602044f289df11362f844a3864a813714d4011810b0156032c006801f01be018408a8031001e031c0e0897e80630e7c3c3802700621a2430480e70e7e1d044ef8f9d0102202c06983691179018e3c3806315ba284c3ed89cf13aa27344eb8c5717062f844c4809a80c700340a283df003e008c08280df156e282c3ed841b139e273462b81c108e2055c5f08f1700c6051a082c7db139e273446b8105160e001c8a281c115f6009c7e241058fb6273c1ef8105028e0702082c7db139e001c3ed839f01c2012401340e195de26ec09040df8dda058205dcc1d220a) (ReplayFast.packedGroup 6 0x51c001806f002628bc39f827d0fb5000e0078001082a03240018e8f0fb6007c4e64003828e000405b8723001e013c023804301da023400580f30006014c02b805d0a1e15fc0e884f501222e5c9b080ff99f2022a064c1470e46000407f8095009e011c02180ed011a03240798053034a015c088923d0292143c7e940ff812a000402781270119014602780950f9d00de365810e801b003401b400380a2000a07dc19d0005014e029800280af015c001405d80ba000a053c0a7000503de096800281eb23b400140f383ee000a078c00d04c903be0e6800281db04c400140e78a02000a005c00b00050396237800281c3058c00140db8256000a06cc38f0005035660980028113022400140d3822e000a068c8690005023604680028193568c00140c1a4da000a05dc00d09d102e6a378002816f057400140af81b2000a056d58b000502969e48002813f4cb4001409da7e2000a04dcfef0005024e500800281172f14001405b80b6000a042c3eb000502065a0800280ff0d4c0014073801a0fa2030c3970005013e1aa8002808f1184001404588d6000a021c3ff0005009e001803b0572173436592470e86011a007c001001e010c013801b80061004230806f1826123428094cb060e0e7426580f303d6006a021c0030002562c099800f024a009c037868d00c100f65f78c1d0151009e00180012b1600bc007c003000204acac58125009e000c0068001008604ac013958b08c2049420a803d0fb6273c62b8c61183a15dc03f93610076003c0598045213d010e001800100ca562c0218125009f013c3ed402780060004095958b024a009c3f0804f939e315c60e8bef18c2000420a8073009e01fc5dc8a2280ff080402a8b1080e700340a380b3179a485498c81a3012e48a4274402780060004013840108c20d5401e848708d201c40118f6511ee08b407a83970af20e4caaf4071801a1f744e78c610aee30740008415028e02cc4d380459bf6068c022402780060004ac581250086009c032c00306721184609848d107e5412013c00102661f7c4e78bef004e0294027c003000200ec5a08f7309b1009e0a38a7480431a34301807f101e113c22b8027069e0d34010816d20de25ea013c0031b3e2f1c108895f25760e72010c457069e0d3420f81070ccd00065a680030002009c027802101a23faa027c065024a013c03940658006009c0108075007a01bc34487db139e3074059807100c901d604e800280e70084037868900c33a6c05d4027804e00040278073077a1cd4000802100de0f343048b7100c101ce001804f004201bc0218065815e1f6a030c003213e4adc6d8404f80420136009814700de02043ed40278006008402d81030d7a01ba010c027004200be3ed802d81de03ec7044027804e0004016802f00423c2c1f081ee805b049401080270fb602e44e68be113aa2e0c4e780ef282600b46598f02804f008407793f5001a000c013804d0042013c1a980ef01161f6c0ac89cf18ae31842bb80b704ca03ec3428e09025a0232026c00d00060d4c01080ef00020f343ed89cf139a315c6308be10aee01542a8826501f61a147048179011a14440c081fa804f09640268021004e03ba026c021024a03bc3ed81dd01b500be56583e1156d0086010802f000215043ed89cd17c227545c189cf18c205442bb809e805f000c0108259005e00f43ed89cf13aa318460e8b83004e2c1c2bb8afb15da149c88283470dc6402404b9229048a1642013c0270fb500be00080d515520f6456f4027800600344e68be1193a275c4c489cf122e30746308001024a00f42bb8027220a11e48de824305e2243406083e3061a0d1c23b82cc804f00040708aef08360e8c78f40218042009c51b8084804f00843ed89cf18ae31842bb8054804300840138afb15961f6c4e78c1d220a27345f089d517062fbc630800107c22adc01690b309622c449e080652011009e3ed89cf13aa27346308c1d17062f842bb8027058e0392013c0030002008401787db139e31842bb89cd17c227545c18c1d06a60f3404a80611fde1f0c01c81a50082009c04d4041800623dc0c08ceb037251b201cc0030f860d4c7f78095265a4f2403b930329960cdc1768229039a022435681a701661a140dc402f80421f6c4e789d5170627345f0802d18c215dc62b8001079a0134069802f00e601d43a1818100721f0c7ec80470d62363c08c80c88073000c3a1807506a63c2435881d12676024c01c402f80060d4c996802f0306063401c857901e2490201cc003131605c40af8c5127f500be001932d005e1f149818039037100be00183531e121ac401787c9015900be001932d007206e4645813b073a05a425984a0805b000c60e8001012a01841c781170f86113c99694cb10121c8c023800e80430e7c00083cd00422bec3ed89cf139a31845f78c1d220a025c01680df156e12c42a58b1127820c540da8dbe805b000c0068a3704b2049402183e3160e243c91481428043000c19c8001079a036c06f80e50fb6034c010807300ea1d0c0c0802d0f8606cc96d402d80060d4c0b5802f0ee24cea010c00300420d4c996802d03060634020898b2606132c6e2830919b203b2017c153005e0106001835302d6054c020815e81a727345f089cf183a3274069402d80064cb44e78bef190a27345f08c570072)))) (q (q (ReplayFast.packedGroup 5 0x26a406380dd000a02cc6b4869d0019002e000800f012a187c023804f0216010c076800b011a018410881a5024e03dc06380dd000a023c053808b08e2086c40c92c30b7227cc7648f9703e900460568047090e4d8407f8028801f000400780c5022a042c00880cd047e32cc07189f31c0e380c68b92788023001c000800f01d6031408a810b04b232cc99180e313e627c43068e07183a429465c91050246063c1368913048a343c93c810d00e5003e0038001022a042c1cf800f016a1a5c00880cd29c2180425a80f1117a32d48de818912c6226c1a7834d05ce06f404340118002003c05a8697022a00446f680be8023000400380b50d2e042c05580a10c0212d407888bd103227b420b8e34801f0004003808500fe0454085809b001e033400f80bf0046028400887c3036e149c015847513be00e2008c001010a01fc0858011018e001405c899b13e21b7c03d906a8047000403f808501360274069809f008a08b40db86cb0055007e000809500fe021404d801f0046031c02488f70f8600ac04f80a500ee532c19b86ad01dd00ae04a81a50081008e05c897e803f025404e80c1034a027a007c095010a01fc04681a5001e037c00080bf01a602bc108852709ee2ff4036400f810a02ac03c40078002032a001c21508f62f1a000c01f0006003c3ed89cf18c215dc4e688d7183a00ac000800700de013c20a804701aa12340148f6500463fac079877d0b1e07e439a8e3f101236c434982d5017500ae0268006803f000c007801f0001001e00080070006003c00fc0291fd601c2003c01f001e001c4138001000600a47f5815b1e05007e003802f0006000400ac095009e011c014809100a203eca658036800f005400f8006804f02f4130401f801e000420a87db003e27544e68aad16222e0c5f088d71e4a34fc42f8082800f000401d800f002a000c023936101023fac23887dd083627340038acb156e2d3c11f80b0802b003c001800100523fac0158047009e02447d5802d0d6200540138e3f0e4603e40c5808901f6024c07994cb00461c742e493f2804f000401480910d12009a016c04701c2122c01f40278002013c7d58047001e025401d802700b203d40674029808e00a4a6580e48007000c0168001001e013c023804301aa03f4030402d80060004099802d028e000420a87db213e273c6308c1d0aee02cc350869f007900b6000800302661f6c4e68be111ae007c029802c803f1f6c4e78c1d0d1a007c40340538002003c023803b26c20264040403d812e02ea015c489056e039a00fc6030d1a000420a87db1a6e32944e782d90056167c01e40038002002c1088db10e6a) (ReplayFast.packedGroup 4 0x35e485287410151002e0008007015a004405080c510be226c02a40038002001408a8003000202d4301878700d6002a001c001000a1e1c00680030c12038a001c001019a045408586890006028406c844f0c12214c4f289df117a2f84496814f1031000e0008007022a1a240018271102a391c3a0873f13e627c44fb844f08b23b24701892f131203940be94fb217a1b74108847b03da1b54780800e8007000400381150d121da43b580030e821cfc0078015103227c44fb8c1d131200d44294015800e0c440ba81e51c69000e003876b0ed21a247ae8c5f13ca277c4f88ec9125a46f440c86d3029e000c12a400f800e1d0439f800f13e227dc60e8989220a01f4013400f800e1cfc3a091bd1032150c0bb831113d2079464b400d800e000408a80050d12042c12c800d018a03ac07184771966184430789f313e2381c60e8c5f214a441465c80bd0246243c13682451ffa0ecc039812f0ad9003600081150f0e01fc046858f00170004003810b0d12182402a8cb5113622f47c880331a360d34294826d04fe256419985ed103231ec35f4005800e0004085800f001602d434b84b5008e001401d8c8b01010016000804f018e037400280b320d6279c238829680170004007810b0022031400580cd002a031c75e8e0313e6000400389e5214a)) (q (ReplayFast.packedGroup 3 0x279444d80a300b5001e001800101ad001600180010185000e0008003002601bc344800b016a00340668007004a036c06a80c50142059c00291e8800f000400380dd018e01bc08a8009010a016c010810300bd0036000800300de1a2400980dd0016019c304806501560344034400b8002000c03786890c12004c00580cd001a031400480db01aa00740504009800201bc344860901ba03ac45e8d9f12f6087410a8ca90012012a006c00b000601bc02d807500c6040c4d088e72005002e000800300de1824032803101d601a405580e8800b0b5c4b64003800e0004002810b000610540278047001602d400c895f13be) (q (ReplayFast.packedGroup 1 0xc39a80c500de1a2400581d90142006c075400d8006001400087350012001c03781d70002031403780ab0142002e454800480130014003806f002e) (ReplayFast.packedGroup 0 0x12003400380050002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461108 : (runProg 6 (evenMask 217) (s2461108,get4 s2461108 0) p2461108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h43 h44 h47 h48 h50 h51 h52 h58 h59 h61 h62 h64 h96 h107 h112 h114 h115 h122 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2461108 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3103,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3898,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1413 96),(R u57 (R u43 Z2067 43) 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3386,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z990,Z3986,Z990,Z990⟩,(R Z1555 u32 32),(R Z2327 u125 125)⟩,⟨⟨Z473,Z3572,Z473,Z473⟩,⟨(R u7 Z1127 7),Z4108,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1704,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,(R Z1293 u58 58),Z1886,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3243,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z863 50),Z3916,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1436,Z2122⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3437,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z4014,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1576,(R u62 Z2348 62)⟩,⟨⟨(R Z525 u107 107),Z3603,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1176,Z4162,Z1176,Z1176⟩,(R u51 Z1749 51),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3791,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1325,(R u6 Z1925 6),Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z3308 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z3942,Z909,Z909⟩,Z1471,(R Z2169 u122 122)⟩,⟨⟨(R u65 Z402 65),Z3488,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z4037,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u96 Z1628 96),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z554,Z3653,Z554,Z554⟩,(R u57 Z1223 57),(R (R Z1823 u44 44) u52 52),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1369,(R u7 Z1971 7),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z957,Z3962,Z957,Z957⟩,(R u96 Z1508 96),(R (R Z2297 u47 47) u61 61)⟩,⟨⟨Z440,Z3521,Z440,Z440⟩,⟨(R u70 Z1091 70),Z4065,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1655 1),(R (R u51 (R Z2617 u49 49) 51) u52 52)⟩,⟨⟨Z577,Z3708,Z577,Z577⟩,(R u121 Z1260 121),Z1848,(R u51 Z2818 51)⟩,⟨⟨Z739,Z3874,Z739,Z739⟩,Z1395,(R u48 Z2016 48),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z834 65),Z3902,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1417,(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨(R u71 Z308 71),Z3413,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3992,Z998,Z998⟩,(R u96 Z1562 96),(R u62 (R u48 Z2332 48) 62)⟩,⟨⟨Z480,Z3578,Z480,Z480⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1715,Z2729⟩,⟨⟨(R Z627 u69 69),Z3762,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1300,Z1895,Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3254,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3922,Z876,Z876⟩,(R Z1451 u61 61),(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z368,Z3445,Z368,Z368⟩,⟨Z1032,Z4018,Z1032,Z1032⟩,(R u96 Z1614 96),(R (R Z2378 u112 112) u126 126)⟩,⟨⟨Z529,Z3611,Z529,Z529⟩,(R u96 Z1191 96),(R u51 (R u43 Z1760 43) 51),Z2757⟩,⟨⟨(R u70 Z667 70),Z3805,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1336,(R u70 Z1941 70),Z2898⟩⟩,⟨⟨⟨Z161,Z3319,Z161,Z161⟩,⟨Z919,Z3946,Z919,Z919⟩,(R Z1478 u125 125),(R (R (R u43 Z2194 43) u44 44) u59 59)⟩,⟨⟨(R u65 Z409 65),Z3498,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1063 6),Z4045,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u96 Z1633 96),(R u121 Z2531 121)⟩,⟨⟨Z559,Z3660,Z559,Z559⟩,(R u57 Z1231 57),Z1830,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R Z709 u47 47),Z3841,(R Z709 u47 47),(R Z709 u47 47)⟩,Z1373,(R u71 Z1988 71),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z974 u52 52),Z3972,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1513,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨Z450,Z3545,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4073,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1675 65),Z2690⟩,⟨⟨Z583,Z3715,Z583,Z583⟩,Z1270,Z1852,(R u51 Z2823 51)⟩,⟨⟨(R u96 Z768 96),Z3878,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1401 u32 32),(R u48 Z2025 48),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3906,Z845,Z845⟩,Z1421,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z3998,Z1002,Z1002⟩,(R u96 Z1566 96),(R u62 Z2337 62)⟩,⟨⟨(R u43 Z493 43),Z3585,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u71 Z1150 71),Z4122,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1730,Z2738⟩,⟨⟨(R u6 Z635 6),Z3778,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1312,(R u6 Z1909 6),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3258 u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z896 u114 114),Z3932,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1456,Z2154⟩,⟨⟨(R u1 Z377 1),Z3469,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z4027,Z1039,Z1039⟩,(R u96 Z1618 96),Z2424⟩,⟨⟨Z535,Z3627,Z535,Z535⟩,(R u96 Z1198 96),(R (R Z1797 u107 107) u115 115),(R u62 Z2761 62)⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1347 u59 59),(R u70 Z1949 70),Z2904⟩⟩,⟨⟨⟨Z187,Z3323,Z187,Z187⟩,⟨Z935,Z3950,Z935,Z935⟩,Z1486,Z2265⟩,⟨⟨Z421,Z3508,Z421,Z421⟩,⟨(R u6 Z1071 6),Z4051,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u96 Z1637 96),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩,⟨⟨Z565,Z3666,Z565,Z565⟩,Z1237,Z1837,(R u51 Z2807 51)⟩,⟨⟨(R u71 Z721 71),Z3860,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1378,(R u71 Z1997 71),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3978,Z978,Z978⟩,Z1534,Z2309⟩,⟨⟨Z457,Z3551,Z457,Z457⟩,⟨Z1105,Z4079,Z1105,Z1105⟩,(R u65 Z1682 65),(R (R Z2694 u114 114) u115 115)⟩,⟨⟨Z599,Z3721,Z599,Z599⟩,Z1275,(R Z1874 u5 5),Z2835⟩,⟨⟨Z792,Z3882,Z792,Z792⟩,Z1405,Z2040,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z854 50),Z3910,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1430,(R u121 Z2107 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3432,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z4008,Z1013,Z1013⟩,Z1571,(R u48 Z2342 48)⟩,⟨⟨Z506,Z3593,Z506,Z506⟩,⟨(R u71 Z1156 71),Z4139,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1744 u114 114),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3784,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1319 u122 122),(R u6 Z1920 6),Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3263 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z902 51),Z3938,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1462,(R Z2164 u122 122)⟩,⟨⟨(R u1 Z385 1),Z3477,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z4032,Z1048,Z1048⟩,(R u96 Z1623 96),(R Z2432 u112 112)⟩,⟨⟨(R Z550 u44 44),Z3635,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 Z1207 96),Z1806,(R u50 Z2766 50)⟩,⟨⟨Z682,Z3828,Z682,Z682⟩,Z1355,Z1958,Z2909⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3327,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z3956,Z951,Z951⟩,(R u62 Z1491 62),(R (R Z2272 u107 107) u112 112)⟩,⟨⟨Z431,Z3514,Z431,Z431⟩,⟨(R u6 Z1077 6),Z4059,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z572,Z3689,Z572,Z572⟩,(R u121 Z1252 121),Z1842,(R u51 Z2813 51)⟩,⟨⟨(R u71 Z729 71),Z3864,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1385,(R u71 Z2003 71),Z3052⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3380,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3982,Z984,Z984⟩,Z1549,(R Z2323 u125 125)⟩,⟨⟨Z466,Z3566,Z466,Z466⟩,⟨(R u7 Z1118 7),Z4087,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u50 Z1696 50),(R Z2699 u114 114)⟩,⟨⟨Z610,Z3735,Z610,Z610⟩,Z1286,Z1880,Z2846⟩,⟨⟨(R u1 Z804 1),Z3886,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1409,(R Z2061 u112 112),(R Z3099 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3104 u122 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z828 65),Z3899,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1414 96),(R u57 Z2070 57)⟩,⟨⟨(R u71 Z301 71),Z3388,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z992,Z3987,Z992,Z992⟩,(R Z1558 u32 32),(R Z2328 u125 125)⟩,⟨⟨Z474,Z3574,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4109,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u50 Z1705 50),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z619,Z3759,Z619,Z619⟩,(R Z1294 u58 58),Z1889,(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z35,Z3245,Z35,Z35⟩,⟨Z866,Z3917,Z866,Z866⟩,Z1440,Z2124⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3439,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z4015,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1578,Z2360⟩,⟨⟨(R Z526 u107 107),Z3606,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R Z1184 u32 32),Z4164,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u43 Z1751 43),Z2753⟩,⟨⟨(R u6 Z653 6),Z3792,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1328,(R u70 Z1935 70),Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3311 u112 112) u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z911 51),Z3943,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1475,(R u43 Z2185 43)⟩,⟨⟨(R u65 Z403 65),Z3489,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1056 u69 69),Z4039,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u96 Z1629 96),(R (R u48 (R Z2459 u47 47) 48) u64 64)⟩,⟨⟨Z555,Z3654,Z555,Z555⟩,(R u57 Z1225 57),(R (R Z1824 u44 44) u52 52),Z2782⟩,⟨⟨(R u7 Z697 7),Z3837,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1370,(R u7 Z1974 7),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z3969,Z963,Z963⟩,(R u96 Z1509 96),(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z442,Z3522,Z442,Z442⟩,⟨(R u70 Z1093 70),Z4066,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1661 u49 49),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z578,Z3710,Z578,Z578⟩,(R u121 Z1261 121),Z1849,(R u51 Z2819 51)⟩,⟨⟨(R u48 Z746 48),Z3875,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1396 u32 32),(R u48 Z2019 48),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3903,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1418 96),(R u57 (R u43 Z2078 43) 57)⟩,⟨⟨(R u71 Z309 71),Z3415,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z3993,Z999,Z999⟩,(R u96 Z1563 96),(R u48 Z2333 48)⟩,⟨⟨(R u43 Z481 43),Z3579,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1144 71),Z4118,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1720,Z2730⟩,⟨⟨(R Z628 u69 69),Z3763,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1301,(R Z1900 u69 69),Z2863⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3255,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3929,Z882,Z882⟩,(R Z1453 u61 61),(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z4020,Z1034,Z1034⟩,(R u96 Z1615 96),(R (R Z2379 u112 112) u126 126)⟩,⟨⟨Z530,Z3613,Z530,Z530⟩,Z1193,(R u51 (R u43 Z1763 43) 51),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R u70 Z668 70),Z3806,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1344 u59 59),(R u70 Z1944 70),Z2900⟩⟩,⟨⟨⟨Z162,Z3320,Z162,Z162⟩,⟨Z925,Z3947,Z925,Z925⟩,(R Z1479 u125 125),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59)⟩,⟨⟨(R u65 Z411 65),Z3500,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1065 6),Z4047,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u96 Z1634 96),(R u121 Z2532 121)⟩,⟨⟨Z560,Z3661,Z560,Z560⟩,(R u57 Z1232 57),Z1831,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u71 Z714 71),Z3854,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1374,(R u71 Z1991 71),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3352,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z975 u52 52),Z3973,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1518 96),Z2303⟩,⟨⟨Z451,Z3546,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4074,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1676 65),Z2691⟩,⟨⟨Z584,Z3716,Z584,Z584⟩,Z1271,Z1860,(R u51 Z2824 51)⟩,⟨⟨(R u96 Z771 96),Z3879,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1402 96),(R u48 Z2028 48),Z3086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3907,Z847,Z847⟩,Z1425,(R u121 Z2096 121)⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4005,Z1003,Z1003⟩,(R u96 Z1567 96),(R u62 Z2339 62)⟩,⟨⟨Z495,Z3586,Z495,Z495⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1741,Z2739⟩,⟨⟨(R u6 Z638 6),Z3780,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1316,(R u6 Z1912 6),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3259 u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z897 u114 114),Z3933,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1457,Z2156⟩,⟨⟨(R u1 Z379 1),Z3470,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4028,Z1041,Z1041⟩,(R u96 Z1620 96),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z538,Z3629,Z538,Z538⟩,(R u96 Z1200 96),(R (R Z1798 u107 107) u115 115),(R u62 Z2762 62)⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1348 u59 59),(R u70 Z1950 70),Z2906⟩⟩,⟨⟨⟨Z188,Z3324,Z188,Z188⟩,⟨(R Z947 u115 115),Z3951,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1487,Z2269⟩,⟨⟨Z424,Z3509,Z424,Z424⟩,⟨(R u6 Z1073 6),Z4052,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u96 Z1638 96),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩,⟨⟨Z566,Z3668,Z566,Z566⟩,(R u121 Z1246 121),Z1839,Z2808⟩,⟨⟨(R u71 Z723 71),Z3861,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1379,(R u71 Z1999 71),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z3979,Z979,Z979⟩,Z1545,Z2311⟩,⟨⟨Z459,Z3559,Z459,Z459⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,(R u65 Z1685 65),(R (R Z2695 u114 114) u115 115)⟩,⟨⟨(R Z601 u5 5),Z3722,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1277,(R Z1875 u5 5),Z2836⟩,⟨⟨(R u1 Z795 1),Z3883,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1406 96),Z2043,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3236 u47 47) u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3911,Z856,Z856⟩,Z1431,(R u121 Z2109 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3433,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1017,Z4009,Z1017,Z1017⟩,Z1572,(R u62 (R u48 Z2343 48) 62)⟩,⟨⟨Z512,Z3596,Z512,Z512⟩,⟨Z1158,Z4158,Z1158,Z1158⟩,(R Z1745 u114 114),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3786,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1320 u122 122),(R u6 Z1921 6),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3295,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3939,Z903,Z903⟩,Z1465,(R Z2166 u122 122)⟩,⟨⟨(R u1 Z386 1),Z3479,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z4033,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1625 96),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R Z551 u44 44),Z3639,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1212,Z1812,(R u62 Z2767 62)⟩,⟨⟨Z686,Z3829,Z686,Z686⟩,Z1356,(R u7 Z1962 7),Z2910⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3328,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z952,Z3957,Z952,Z952⟩,(R u62 Z1499 62),(R (R Z2274 u107 107) u112 112)⟩,⟨⟨Z433,Z3515,Z433,Z433⟩,⟨Z1079,Z4060,Z1079,Z1079⟩,(R u1 Z1647 1),(R u51 Z2613 51)⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,(R u121 Z1255 121),Z1845,Z2814⟩,⟨⟨(R u71 Z730 71),Z3866,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1389,(R u71 Z2004 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3382,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z985,Z3983,Z985,Z985⟩,Z1550,Z2324⟩,⟨⟨Z468,Z3568,Z468,Z468⟩,⟨(R u7 Z1120 7),Z4089,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1698,Z2700⟩,⟨⟨Z612,Z3737,Z612,Z612⟩,Z1290,Z1881,Z2847⟩,⟨⟨(R u1 Z806 1),Z3895,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1410,(R Z2062 u112 112),(R Z3100 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u62 Z3178 62),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),Z3900,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1415,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z302 71),Z3390,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,Z3988,Z995,Z995⟩,(R Z1559 u32 32),Z2329⟩,⟨⟨Z477,Z3575,Z477,Z477⟩,⟨(R u7 Z1130 7),Z4110,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u50 Z1707 50),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z622,Z3760,Z622,Z622⟩,(R Z1295 u58 58),Z1890,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3246,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3918,Z872,Z872⟩,Z1445,Z2126⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3441,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1028 u5 5),Z4016,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1579,Z2362⟩,⟨⟨Z527,Z3608,Z527,Z527⟩,⟨(R Z1187 u32 32),Z4166,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u51 Z1752 51),(R u50 Z2754 50)⟩,⟨⟨(R u70 Z661 70),Z3801,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1330,(R u70 Z1938 70),Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z913 51),Z3944,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1476 u125 125),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3491,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4043,Z1057,Z1057⟩,(R u96 Z1630 96),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z556,Z3656,Z556,Z556⟩,(R u57 Z1226 57),(R (R Z1825 u44 44) u52 52),Z2783⟩,⟨⟨(R u7 Z700 7),Z3839,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1371,(R u7 Z1977 7),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z972,Z3970,Z972,Z972⟩,(R u96 Z1510 96),(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z443,Z3524,Z443,Z443⟩,⟨(R u70 Z1095 70),Z4068,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z579,Z3712,Z579,Z579⟩,Z1263,Z1850,Z2820⟩,⟨⟨(R u48 Z752 48),Z3876,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1398 u32 32),(R u48 Z2022 48),Z3083⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3904,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1419 96),(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨(R u71 Z310 71),Z3417,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z3994,Z1000,Z1000⟩,(R u96 Z1564 96),(R u62 Z2335 62)⟩,⟨⟨(R u43 Z484 43),Z3581,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u71 Z1146 71),Z4119,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1721,Z2732⟩,⟨⟨(R Z630 u69 69),Z3775,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1303,(R Z1901 u69 69),Z2869⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3256,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z894 u114 114),Z3930,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1454 u61 61),(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3460,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4021,Z1035,Z1035⟩,(R u96 Z1616 96),(R (R Z2381 u112 112) u126 126)⟩,⟨⟨Z532,Z3620,Z532,Z532⟩,(R u96 Z1194 96),Z1773,(R u50 Z2759 50)⟩,⟨⟨(R u70 Z670 70),Z3820,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1345 u59 59),(R u70 Z1946 70),Z2902⟩⟩,⟨⟨⟨Z163,Z3321,Z163,Z163⟩,⟨Z926,Z3948,Z926,Z926⟩,(R Z1480 u125 125),Z2263⟩,⟨⟨(R u65 Z412 65),Z3501,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1067 6),Z4048,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u96 Z1635 96),(R (R Z2537 u114 114) u115 115)⟩,⟨⟨Z563,Z3663,Z563,Z563⟩,(R u57 Z1234 57),Z1833,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u71 Z717 71),Z3858,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1375,(R u71 Z1993 71),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3353,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z976 u52 52),Z3974,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1519 96),Z2304⟩,⟨⟨Z453,Z3547,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4076,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),Z2692⟩,⟨⟨Z590,Z3718,Z590,Z590⟩,Z1272,Z1864,Z2830⟩,⟨⟨(R u96 Z777 96),Z3880,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1403,Z2034,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z849 50),Z3908,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1428,(R u121 Z2098 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4006,Z1004,Z1004⟩,(R u96 Z1569 96),(R u48 Z2340 48)⟩,⟨⟨Z501,Z3589,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1742 u114 114),Z2742⟩,⟨⟨(R u6 Z641 6),Z3782,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1317 u122 122),(R u6 Z1915 6),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z88,(R Z3260 u125 125),Z88,Z88⟩,⟨Z898,Z3934,Z898,Z898⟩,Z1459,Z2158⟩,⟨⟨(R u1 Z382 1),Z3472,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1043,Z4029,Z1043,Z1043⟩,(R u96 Z1621 96),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z539,Z3632,Z539,Z539⟩,Z1202,Z1799,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u70 Z677 70),Z3826,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1349,(R u70 Z1951 70),Z2907⟩⟩,⟨⟨⟨Z189,Z3325,Z189,Z189⟩,⟨(R Z949 u115 115),Z3952,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u62 Z1488 62),(R (R Z2270 u107 107) u112 112)⟩,⟨⟨Z425,Z3510,Z425,Z425⟩,⟨(R u6 Z1074 6),Z4054,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u96 Z1639 96),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨Z567,Z3670,Z567,Z567⟩,(R u121 Z1249 121),Z1840,(R u51 Z2811 51)⟩,⟨⟨(R u71 Z726 71),Z3862,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1383,(R u71 Z2000 71),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z3980,Z981,Z981⟩,Z1546,Z2315⟩,⟨⟨Z460,Z3563,Z460,Z460⟩,⟨(R u7 Z1113 7),Z4085,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1687,(R (R Z2696 u114 114) u115 115)⟩,⟨⟨(R Z602 u5 5),Z3724,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1280,(R Z1876 u5 5),Z2840⟩,⟨⟨(R u1 Z798 1),Z3884,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1407 96),Z2049,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3237 u47 47) u59 59) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z858 50),Z3912,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1433,(R Z2112 u107 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3434,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z4010,Z1019,Z1019⟩,Z1573,(R u62 (R u48 Z2345 48) 62)⟩,⟨⟨(R Z522 u107 107),Z3598,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1163,Z4159,Z1163,Z1163⟩,Z1746,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3787,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1321 u122 122),(R u6 Z1923 6),Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z3297 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z905 51),Z3940,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1466,(R Z2167 u122 122)⟩,⟨⟨(R u65 Z396 65),Z3481,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4034,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u96 Z1626 96),(R u48 Z2450 48)⟩,⟨⟨(R Z552 u44 44),Z3641,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1216,(R (R Z1820 u44 44) u52 52),(R u62 Z2768 62)⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1365,(R u7 Z1965 7),Z2911⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3331,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z953,Z3958,Z953,Z953⟩,(R u62 Z1500 62),Z2276⟩,⟨⟨Z434,Z3517,Z434,Z434⟩,⟨(R u70 Z1086 70),Z4062,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1649 1),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,(R u121 Z1257 121),Z1846,Z2815⟩,⟨⟨(R u71 Z732 71),Z3868,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1390,Z2005,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3384,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3984,Z986,Z986⟩,Z1552,(R Z2325 u125 125)⟩,⟨⟨Z469,Z3569,Z469,Z469⟩,⟨(R u7 Z1122 7),Z4102,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u50 Z1699 50),Z2704⟩,⟨⟨Z613,Z3739,Z613,Z613⟩,(R Z1291 u58 58),Z1883,(R Z2853 u115 115)⟩,⟨⟨(R Z814 u49 49),Z3896,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1411,(R Z2063 u112 112),(R Z3101 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z832 65),Z3901,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1416,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z303 71),Z3412,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z996,Z3991,Z996,Z996⟩,(R u96 Z1561 96),(R u48 Z2330 48)⟩,⟨⟨(R u43 Z478 43),Z3577,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u71 Z1139 71),Z4112,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u50 Z1710 50),Z2727⟩,⟨⟨Z625,Z3761,Z625,Z625⟩,Z1298,Z1892,Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3247,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3921,Z873,Z873⟩,(R Z1450 u61 61),(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3443,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1031,Z4017,Z1031,Z1031⟩,Z1586,(R (R Z2376 u112 112) u126 126)⟩,⟨⟨Z528,Z3610,Z528,Z528⟩,Z1190,(R u51 (R u43 Z1754 43) 51),(R u62 Z2755 62)⟩,⟨⟨(R u70 Z664 70),Z3803,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1334,(R u70 Z1940 70),Z2897⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨(R u51 Z916 51),Z3945,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1477 u125 125),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59)⟩,⟨⟨(R u65 Z408 65),Z3495,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z4044,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u96 Z1632 96),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z557,Z3658,Z557,Z557⟩,(R u57 Z1229 57),Z1828,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u7 Z703 7),Z3840,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1372,(R Z1979 u47 47),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u52 52),Z3971,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1512,(R Z2301 u61 61)⟩,⟨⟨Z446,Z3531,Z446,Z446⟩,⟨(R u70 Z1097 70),Z4072,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),(R (R u51 (R Z2620 u49 49) 51) u59 59)⟩,⟨⟨Z580,Z3713,Z580,Z580⟩,Z1269,Z1851,Z2821⟩,⟨⟨(R Z760 u32 32),Z3877,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1400 u32 32),Z2023,Z3084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3905,Z840,Z840⟩,(R u96 Z1420 96),(R u57 Z2081 57)⟩,⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z3997,Z1001,Z1001⟩,(R u96 Z1565 96),Z2336⟩,⟨⟨(R u43 Z490 43),Z3582,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u71 Z1148 71),Z4120,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1724,Z2736⟩,⟨⟨Z633,Z3776,Z633,Z633⟩,Z1307,Z1905,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3257,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z895 u114 114),Z3931,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1455,Z2152⟩,⟨⟨(R u1 Z376 1),Z3467,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z4023,Z1037,Z1037⟩,(R u96 Z1617 96),Z2422⟩,⟨⟨Z533,Z3623,Z533,Z533⟩,Z1196,(R (R Z1796 u107 107) u115 115),(R u50 Z2760 50)⟩,⟨⟨(R u70 Z673 70),Z3821,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1346 u59 59),(R u70 Z1947 70),Z2903⟩⟩,⟨⟨⟨Z164,Z3322,Z164,Z164⟩,⟨Z929,Z3949,Z929,Z929⟩,Z1481,Z2264⟩,⟨⟨Z417,Z3505,Z417,Z417⟩,⟨(R u6 Z1069 6),Z4049,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u96 Z1636 96),(R u50 Z2560 50)⟩,⟨⟨Z564,Z3665,Z564,Z564⟩,(R u57 Z1235 57),Z1836,Z2806⟩,⟨⟨(R u71 Z720 71),Z3859,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1377,(R u71 Z1994 71),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3372,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z977 u52 52),Z3977,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1532 u126 126),Z2306⟩,⟨⟨Z454,Z3550,Z454,Z454⟩,⟨(R u70 Z1103 70),Z4078,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1681 65),Z2693⟩,⟨⟨Z596,Z3719,Z596,Z596⟩,Z1274,Z1869,Z2834⟩,⟨⟨(R Z787 u112 112),Z3881,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1404,Z2038,Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u50 Z852 50),Z3909,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1429,(R u121 Z2100 121)⟩,⟨⟨Z315,Z3428,Z315,Z315⟩,⟨Z1009,Z4007,Z1009,Z1009⟩,(R u96 Z1570 96),(R u62 (R u48 Z2341 48) 62)⟩,⟨⟨Z503,Z3591,Z503,Z503⟩,⟨(R u71 Z1155 71),Z4137,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1743 u114 114),Z2745⟩,⟨⟨(R u6 Z642 6),Z3783,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1318 u122 122),(R u6 Z1918 6),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3261 u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3937,Z900,Z900⟩,Z1460,Z2161⟩,⟨⟨(R u1 Z383 1),Z3473,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z4031,Z1045,Z1045⟩,(R u96 Z1622 96),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R Z549 u44 44),Z3633,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u96 Z1204 96),Z1800,(R u50 Z2765 50)⟩,⟨⟨(R u70 Z679 70),Z3827,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1354,Z1952,Z2908⟩⟩,⟨⟨⟨Z190,Z3326,Z190,Z190⟩,⟨(R Z950 u115 115),Z3955,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u62 Z1490 62),(R (R Z2271 u107 107) u112 112)⟩,⟨⟨Z428,Z3512,Z428,Z428⟩,⟨(R u6 Z1076 6),Z4058,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨Z569,Z3680,Z569,Z569⟩,(R u121 Z1251 121),Z1841,(R u51 Z2812 51)⟩,⟨⟨(R u71 Z727 71),Z3863,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1384,(R u71 Z2002 71),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3378,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z3981,Z982,Z982⟩,Z1547,Z2317⟩,⟨⟨Z463,Z3564,Z463,Z463⟩,⟨(R u7 Z1116 7),Z4086,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1693,(R (R Z2697 u114 114) u115 115)⟩,⟨⟨Z609,Z3733,Z609,Z609⟩,Z1281,(R Z1877 u5 5),Z2841⟩,⟨⟨(R u1 Z800 1),Z3885,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1408 96),(R Z2059 u112 112),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3242,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 Z860 50),Z3915,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1434,Z2117⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3436,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z4013,Z1022,Z1022⟩,Z1575,(R u62 Z2346 62)⟩,⟨⟨(R Z524 u107 107),Z3602,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1170,Z4161,Z1170,Z1170⟩,(R u43 Z1748 43),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3789,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1322,(R u6 Z1924 6),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z3299 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z907 51),Z3941,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1468,(R Z2168 u122 122)⟩,⟨⟨(R u65 Z399 65),Z3486,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z4036,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u96 Z1627 96),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3652,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1220 57),(R Z1821 u44 44),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1368,(R u7 Z1968 7),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3333,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z954,Z3961,Z954,Z954⟩,(R Z1502 u32 32),Z2283⟩,⟨⟨Z437,Z3519,Z437,Z437⟩,⟨(R u70 Z1089 70),Z4063,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1653 1),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z576,Z3707,Z576,Z576⟩,(R u121 Z1258 121),Z1847,(R u51 Z2817 51)⟩,⟨⟨Z735,Z3873,Z735,Z735⟩,Z1391,Z2011,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3385,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z987,Z3985,Z987,Z987⟩,Z1553,(R Z2326 u125 125)⟩,⟨⟨Z472,Z3570,Z472,Z472⟩,⟨(R u7 Z1124 7),Z4104,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u50 Z1701 50),Z2710⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,(R Z1292 u58 58),Z1884,(R Z2854 u115 115)⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1412 96),Z2064,(R Z3102 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461108 ok2461108)
