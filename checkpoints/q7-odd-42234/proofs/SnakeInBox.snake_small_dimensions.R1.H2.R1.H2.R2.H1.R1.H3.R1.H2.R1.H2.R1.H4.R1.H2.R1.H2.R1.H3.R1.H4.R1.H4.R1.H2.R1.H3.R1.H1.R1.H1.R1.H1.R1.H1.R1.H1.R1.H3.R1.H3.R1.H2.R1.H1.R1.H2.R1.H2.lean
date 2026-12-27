import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3244301) (lf 548869) (lf 548869)) (node (lf 810740302977712260) (lf 17046839422) (lf 810740302977712260) (lf 810740302977712260)) (lf 6644342851) (lf 14966988961)) (node (node (lf 1695879) (lf 3359035) (lf 1695879) (lf 1695879)) (node (lf 4094009387) (lf 15436824678) (lf 4094009387) (lf 4094009387)) (lf 128107668906183) (lf 136904835915945)) (node (node (lf 118207768879251) (lf 3506535) (lf 118207768879251) (lf 118207768879251)) (lf 483379) (lf 14966972619) (lf 61030076833871)) (node (node (lf 2214846491) (lf 15435874309) (lf 2214846491) (lf 2214846491)) (lf 102816351084699) (lf 136903762043081) (lf 2039929))) (node (node (node (lf 303109) (lf 3424537) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 116559507521576) (lf 783718705347707014) (lf 783718705347707014)) (lf 5704818755) (lf 843875)) (node (node (lf 3422724115) (lf 3342661) (lf 3422724115) (lf 3422724115)) (lf 15906218149) (lf 1486246156383649867) (lf 13355938164705535475754)) (node (node (lf 88520954929301) (lf 3359091) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136125460) (lf 16174948557) (lf 140203907735759)) (node (node (lf 12819095707) (lf 11275395112) (lf 12819095707) (lf 12819095707)) (lf 4094124061) (lf 121510733373595) (lf 884828))) (node (node (node (lf 79790579942186610048679940) (lf 3309861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222823) (lf 136351522422836) (lf 101716705222823) (lf 101716705222823)) (lf 47834058006599) (lf 6644342821)) (node (node (lf 46732801122323) (lf 3211601) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 5436448837) (lf 1941613)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (lf 4228276247) (lf 1531274456545656852) (lf 62129856946257)) (node (node (lf 2885984291) (lf 15704580202) (lf 2885984291) (lf 2885984291)) (lf 4228341791) (lf 14832804045) (lf 140754603065566))) (node (node (node (lf 1679493) (lf 3522863) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 131954818023496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 128108608643271)) (node (node (lf 117110136348821) (lf 3211615) (lf 117110136348821) (lf 117110136348821)) (lf 7583703085) (lf 8707854109071898132676) (lf 132507057873069)) (node (node (lf 6241394717) (lf 10200743941) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 1540282755446259734) (lf 132507057660081)) (node (node (lf 29139809902627) (lf 13422960712) (lf 29139809902627) (lf 29139809902627)) (lf 105015844126878) (lf 17114587295) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 2751782947) (lf 109961363914776) (lf 2751782947) (lf 2751782947)) (lf 97322144410151951708749891) (lf 14832836769)) (node (node (lf 927837191354318982) (lf 3375425) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315267629) (lf 17047437438) (lf 7315267629) (lf 7315267629)) (lf 128107668906181) (lf 132506789159081)) (node (node (lf 963853893275631750) (lf 3457387) (lf 963853893275631750) (lf 963853893275631750)) (lf 3959840787) (lf 16040845519) (lf 69826438291535)) (node (node (lf 2080595991) (lf 16107044869) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 16711885013) (lf 3080313))) (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 128654135607336) (lf 1384489) (lf 1384489)) (lf 5704884293) (lf 7181492323)) (node (node (lf 5570256915) (lf 3375433) (lf 5570256915) (lf 5570256915)) (lf 3288719403) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 119307817394325) (lf 3506547) (lf 119307817394325) (lf 119307817394325)) (lf 101716973740197) (lf 5704933443) (lf 131407411994799)) (node (node (lf 14966841503) (lf 12483354682) (lf 14966841503) (lf 14966841503)) (lf 499757) (lf 999920078253801626) (lf 7248511036))) (node (node (node (lf 6198790635083801870468) (lf 3309863) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 117660227125306) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 195719646969892)) (node (node (lf 46732801187861) (lf 3424597) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 7315497029) (lf 7315742797)) (node (node (lf 120409073885339) (lf 3441023) (lf 120409073885339) (lf 120409073885339)) (lf 170428463464470) (lf 990910679573102740) (lf 1657386792527724592)) (node (node (lf 3422904355) (lf 16644104312) (lf 3422904355) (lf 3422904355)) (lf 1040447) (lf 69825364418639) (lf 140203706269886))) (node (node (node (lf 918828892453732484) (lf 3375413) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 14631469140) (lf 129204227498147) (lf 129204227498147)) (lf 8486466157489772093574) (lf 131407143526599)) (node (node (lf 7822230220957885309060) (lf 3342687) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030849709) (lf 6376005711) (lf 131957301805228)) (node (node (lf 10805813403) (lf 12080021509) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051482) (lf 122060287959238) (lf 9445818464107210014928)) (node (node (lf 3557072931) (lf 14362484822) (lf 3557072931) (lf 3557072931)) (lf 4228358193) (lf 140202699612367) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 126454038577176) (lf 6912548903) (lf 6912548903)) (lf 13624729795) (lf 17248690337)) (node (node (lf 401425) (lf 3522881) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 139653412798566) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769540) (lf 1080992019110232232)) (node (node (lf 18143619768341) (lf 3309935) (lf 18143619768341) (lf 18143619768341)) (lf 12550824099) (lf 62127843418185) (lf 110621361574202983892762670)) (node (node (lf 6375596055) (lf 17046683653) (lf 6375596055) (lf 6375596055)) (lf 4094124085) (lf 136903762026649) (lf 141303956054201))) (node (node (node (lf 188423) (lf 3178785) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 102266661453876) (lf 26940786647049) (lf 26940786647049)) (lf 117111747322053) (lf 7181459491)) (node (node (lf 10403111059) (lf 3490121) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 129207314800843) (lf 131407411962027)) (node (node (lf 6789122479188201341064) (lf 3408249) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 1744981) (lf 140203773452463)) (node (node (lf 2214830105) (lf 14228185172) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 6241820749) (lf 210015244632126))) (node (node (node (lf 368657) (lf 3424553) (lf 368657) (lf 368657)) (node (lf 128105521225897) (lf 131953878499386) (lf 128105521225897) (lf 128105521225897)) (lf 113812943986883) (lf 61029808365607)) (node (node (lf 99516071190675) (lf 3359063) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 14832738507) (lf 925805)) (node (node (lf 120409073868947) (lf 57349) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 990910679573102740) (lf 132507192107185)) (node (node (lf 15235063971) (lf 10201735192) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 14967070935) (lf 17249018097))) (node (node (node (lf 385055) (lf 3506485) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 136353669906516) (lf 129205167055019) (lf 129205167055019)) (lf 40136939708425) (lf 8781695141208057757862)) (node (node (lf 2080579607) (lf 3424613) (lf 2080579607) (lf 2080579607)) (lf 1080961229026328720) (lf 6375989319) (lf 62129856929871)) (node (node (lf 10805813397) (lf 13422362629) (lf 10805813397) (lf 10805813397)) (lf 105016045559987) (lf 122060220711062) (lf 9445818464106941382832)) (node (node (lf 3557138469) (lf 15436226662) (lf 3557138469) (lf 3557138469)) (lf 175926021685280) (lf 9371950412022486253726) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3277077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 139648178307096) (lf 96218610196643) (lf 96218610196643)) (lf 1613893) (lf 1153043565163184288)) (node (node (lf 1450129) (lf 3490115) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 136355548954736) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769480) (lf 61030211084331)) (node (node (lf 1261025489527685140) (lf 3441009) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661834789) (lf 132505178595529) (lf 132507192090799)) (node (node (lf 10805829783) (lf 1187975) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 136903761928345) (lf 140754200232120))) (node (node (node (lf 1237127) (lf 3326241) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508168) (lf 14631206964) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 954875284611965060) (lf 15772442819)) (node (node (lf 1220629) (lf 3244363) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 1679437) (lf 1071986469458690218)) (node (node (lf 7969822190145161560200) (lf 3506553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828761849185206420) (lf 51132995510293) (lf 9372026984762365821102)) (node (node (lf 10805813401) (lf 1785991) (lf 10805813401) (lf 10805813401)) (lf 103916332482716) (lf 14832853197) (lf 141304358887647))) (node (node (node (lf 1417361) (lf 3162411) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 117661166649416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 13208364209366475784230)) (node (node (lf 117110136283283) (lf 3490135) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688745) (lf 15906513101) (lf 7584194605)) (node (node (lf 2214830107) (lf 139269) (lf 2214830107) (lf 2214830107)) (lf 101716906541208) (lf 52232641372183) (lf 141303419347177)) (node (node (lf 12013887651) (lf 12080783412) (lf 12013887651) (lf 12013887651)) (lf 8523341871) (lf 14967038159) (lf 3195139))) (node (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 128657222615126) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477224663142154248) (lf 136905372803303)) (node (node (lf 5838659603) (lf 3359079) (lf 5838659603) (lf 5838659603)) (lf 434227) (lf 14027448519) (lf 62129856897071)) (node (node (lf 14832345237) (lf 14362001413) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 119311441764505) (lf 679987)) (node (node (lf 99517413499043) (lf 16107315312) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 14967054545) (lf 3211529))))) (node (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 92369177608216) (lf 810742502000967812) (lf 810742502000967812)) (lf 5033746499) (lf 17248805025)) (node (node (lf 1433759) (lf 3391803) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 15705260138) (lf 7315234859) (lf 7315234859)) (lf 119310502125705) (lf 128108608430249)) (node (node (lf 118208171548823) (lf 3539303) (lf 118208171548823) (lf 118208171548823)) (lf 417827) (lf 16040714443) (lf 61030076833839)) (node (node (lf 2214846487) (lf 15436128358) (lf 2214846487) (lf 2214846487)) (lf 7010609527555859234970) (lf 119311441666201) (lf 3080313))) (node (node (node (lf 565253) (lf 3473689) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 117659019165736) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 46734412161093) (lf 876643)) (node (node (lf 1812127763) (lf 3162439) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 120410416455883) (lf 13355929156955920744490)) (node (node (lf 101715094462613) (lf 3391859) (lf 101715094462613) (lf 101715094462613)) (lf 1387137825643986964) (lf 16174948553) (lf 140203907735727)) (node (node (lf 14966579355) (lf 12080021511) (lf 14966579355) (lf 14966579355)) (lf 4094074925) (lf 122610245001371) (lf 884796))) (node (node (node (lf 79791760533807327459983364) (lf 3162407) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824393) (lf 139650057355316) (lf 97318121824393) (lf 97318121824393)) (lf 56630151028807) (lf 7315431461)) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 6241787981) (lf 7584194667)) (node (node (lf 120407194837147) (lf 3359103) (lf 120407194837147) (lf 120407194837147)) (lf 3422871575) (lf 119311307415701) (lf 1657386792662171728)) (node (node (lf 3422855203) (lf 16107044871) (lf 3422855203) (lf 3422855203)) (lf 8523341883) (lf 14832803997) (lf 140754603065534))) (node (node (node (lf 1417373) (lf 3178801) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 136352864600136) (lf 102816082665643) (lf 102816082665643)) (lf 127008023109831) (lf 128108608643239)) (node (node (lf 6641530511650192507012) (lf 3244383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7583703081) (lf 1695823) (lf 131957302051020)) (node (node (lf 4093878293) (lf 10201636888) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 12617996332616565440534) (lf 141303419314385)) (node (node (lf 2751766563) (lf 14227767313) (lf 2751766563) (lf 2751766563)) (lf 139650796044462) (lf 122610245099727) (lf 3293443)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 116558433779736) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 17248788689)) (node (node (lf 1187857) (lf 3408193) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 128658296356966) (lf 4094009381) (lf 4094009381)) (lf 119310502109321) (lf 136904835670185)) (node (node (lf 963857191877664902) (lf 3162479) (lf 963857191877664902) (lf 963857191877664902)) (lf 12550840499) (lf 8781650092566125297862) (lf 69826438291503)) (node (node (lf 4228112411) (lf 16107217008) (lf 4228112411) (lf 4228112411)) (lf 846779546229620890) (lf 14564368537) (lf 3080313))) (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 131952670539816) (lf 26940786663461) (lf 26940786663461)) (lf 97926090784102505085681668) (lf 6913024067)) (node (node (lf 10134659219) (lf 3408201) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 119309428007061) (lf 3539315) (lf 119309428007061) (lf 119309428007061)) (lf 101716973740181) (lf 5704933395) (lf 140203773485263)) (node (node (lf 8191210140627843104918) (lf 13422362631) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 499741) (lf 120960977551514) (lf 2089087))) (node (node (node (lf 7379382255801213173892) (lf 3326247) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 14631256122) (lf 128105521160357) (lf 128105521160357)) (lf 98530627489893313900199942) (lf 1603340847549022244)) (node (node (lf 83417800140907063963435012) (lf 3473749) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452267) (lf 7315628109) (lf 7315742765)) (node (node (lf 102815008776339) (lf 3473791) (lf 102815008776339) (lf 102815008776339)) (lf 170427658059798) (lf 120960776315028) (lf 132507192107241)) (node (node (lf 6644129827) (lf 17046683655) (lf 6644129827) (lf 6644129827)) (lf 8523341871) (lf 69825364418591) (lf 141304358969585))) (node (node (node (lf 253969) (lf 3391797) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 126458065109076) (lf 129205167038635) (lf 129205167038635)) (lf 8486466157489704943750) (lf 127008828350631)) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 7449747535) (lf 1957999)) (node (node (lf 10537361557) (lf 12080685108) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 999917878962077846) (lf 9445818464107210014896)) (node (node (lf 29140078370853) (lf 1785873) (lf 29140078370853) (lf 29140078370853)) (lf 4228259873) (lf 140202699612319) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 6912532515) (lf 128653061865496) (lf 6912532515) (lf 6912532515)) (lf 15235342531) (lf 1153043565163249872)) (node (node (lf 663569) (lf 3547567) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 131957099724906) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 1117020816129196200)) (node (node (lf 18143619768329) (lf 3342703) (lf 18143619768329) (lf 18143619768329)) (lf 12550824083) (lf 12396576851988690042896) (lf 132507192090855)) (node (node (lf 6375858207) (lf 17046741118) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 16711885001) (lf 136904835801273))) (node (node (node (lf 319495) (lf 3211553) (lf 319495) (lf 319495)) (node (lf 1333091880732508196) (lf 109963242962996) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 918844288368394372) (lf 15772475619)) (node (node (lf 12013723795) (lf 3539273) (lf 12013723795) (lf 12013723795)) (lf 4228243499) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 7969714099905612644488) (lf 3424633) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 51132995625029) (lf 9372026984762366017742)) (node (node (lf 10625473221738958618640) (lf 14362001415) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665309) (lf 6241820701) (lf 210015244501054))) (node (node (node (lf 630801) (lf 3457321) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 136351925076026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118210990497987) (lf 61029808136231)) (node (node (lf 117108257235091) (lf 3408215) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 15906480331) (lf 7584194637)) (node (node (lf 837756402579759250) (lf 1105925) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 1761367) (lf 141303419363561)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 14967070927) (lf 141304291852528))) (node (node (node (lf 647199) (lf 3522869) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 139652204838996) (lf 129205167022243) (lf 129205167022243)) (lf 1477224663142154308) (lf 1044962122311188646)) (node (node (lf 47830836387863) (lf 3457381) (lf 47830836387863) (lf 47830836387863)) (lf 1080961229026295952) (lf 7449731143) (lf 62129856929839)) (node (node (lf 12684894365) (lf 13422862408) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 14564384981) (lf 9445818463007429755056)) (node (node (lf 88253503491431971867082756) (lf 15704342545) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969645944864) (lf 14967087321) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3227927) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 98967321215016) (lf 127004935774371) (lf 127004935774371)) (lf 46734143692867) (lf 1153043564894748832)) (node (node (lf 1712273) (lf 3195205) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 139654083887216) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443753096) (lf 59930565173291)) (node (node (lf 1261021641035644936) (lf 3457393) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 29140480991253) (lf 16174948559) (lf 140203907735783)) (node (node (lf 12819112095) (lf 10200743943) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 9150562459341049888920) (lf 136904768684216))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (node (lf 1333091880732491784) (lf 126455917625396) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1630279) (lf 15772442787)) (node (node (lf 29138736029715) (lf 3293515) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 1531274456545771588) (lf 9372026984762097385646)) (node (node (lf 725166411895472272) (lf 15435874311) (lf 725166411895472272) (lf 725166411895472272)) (lf 103915929829532) (lf 14832853149) (lf 141304358887615))) (node (node (node (lf 1679505) (lf 3244331) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 14631370824) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 1612345298024710182)) (node (node (lf 99516339658901) (lf 3539287) (lf 99516339658901) (lf 99516339658901)) (lf 7583703087) (lf 14832738501) (lf 893005)) (node (node (lf 6241361947) (lf 1187845) (lf 6241361947) (lf 6241361947)) (lf 136351858458792) (lf 1540282755446358086) (lf 132507057856721)) (node (node (lf 15235113123) (lf 12482723857) (lf 15235113123) (lf 15235113123)) (lf 8523341855) (lf 17114587351) (lf 3219847))) (node (node (node (lf 1695889) (lf 3473719) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (lf 1477224663142137864) (lf 132506789404873)) (node (node (lf 5838725143) (lf 3408231) (lf 5838725143) (lf 5838725143)) (lf 3959857203) (lf 14966989007) (lf 69826572574799)) (node (node (lf 14832607389) (lf 14362386518) (lf 14832607389) (lf 14832607389)) (lf 105015911276715) (lf 14564384969) (lf 203416228479026)) (node (node (lf 99517413531813) (lf 16643981329) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 17248805081) (lf 3227913))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 810742502202318980) (lf 98966247473176) (lf 810742502202318980) (lf 810742502202318980)) (lf 5570617411) (lf 14832836817)) (node (node (lf 1695903) (lf 3440955) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 16107913328) (lf 3288703013) (lf 3288703013)) (lf 128107132035269) (lf 136905372803273)) (node (node (lf 118208171532435) (lf 3391851) (lf 118208171532435) (lf 118208171532435)) (lf 417811) (lf 14966972615) (lf 69826438324303)) (node (node (lf 4228128799) (lf 15704342533) (lf 4228128799) (lf 4228128799)) (lf 855787295844221098) (lf 136903762043033) (lf 3080313))) (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 1035923583082487942) (lf 14631108648) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5167980613) (lf 811075)) (node (node (lf 3422740499) (lf 3211591) (lf 3422740499) (lf 3422740499)) (lf 8707709976289488486564) (lf 129206509478091) (lf 13355938164155175485482)) (node (node (lf 101715631349911) (lf 3424627) (lf 101715631349911) (lf 101715631349911)) (lf 11363464594523139899412) (lf 8855378520966094717072) (lf 140203773485287)) (node (node (lf 12819095703) (lf 12080701492) (lf 12819095703) (lf 12819095703)) (lf 4094074909) (lf 122060556427466) (lf 753724))) (node (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 109963645616186) (lf 101716168335497) (lf 101716168335497)) (lf 56630687899719) (lf 195720318304324)) (node (node (lf 46731190542357) (lf 3375445) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 7315529805) (lf 7584194667)) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (lf 4228177943) (lf 121510330671253) (lf 1657386792662171696)) (node (node (lf 2886000675) (lf 16107233392) (lf 2886000675) (lf 2886000675)) (lf 516143) (lf 995415378645057692) (lf 140754602934462))) (node (node (node (lf 1679517) (lf 3211569) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 139651399532616) (lf 129204361732267) (lf 129204361732267)) (lf 7896134315035445444742) (lf 131407277777095)) (node (node (lf 7822122132367603810436) (lf 3277151) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494582086001678942224) (lf 5436465227) (lf 131957302050988)) (node (node (lf 6241361941) (lf 11274616837) (lf 6241361941) (lf 6241361941)) (lf 33539064487979) (lf 122610110881991) (lf 141303419314353)) (node (node (lf 29140078338083) (lf 14228267092) (lf 29140078338083) (lf 29140078338083)) (lf 139650796044446) (lf 140202699612375) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 117657945423896) (lf 3154452519) (lf 3154452519)) (lf 13624713411) (lf 14832771233)) (node (node (lf 139273) (lf 3440961) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 131956831289446) (lf 7315234853) (lf 7315234853)) (lf 128106595131529) (lf 1117024664621465800)) (node (node (lf 963857191810515078) (lf 3211631) (lf 963857191810515078) (lf 963857191810515078)) (lf 12148170915) (lf 1712209) (lf 110620845065368920025317422)) (node (node (lf 6375596059) (lf 16643981317) (lf 6375596059) (lf 6375596059)) (lf 855786745484361882) (lf 136903762026697) (lf 141303956185305))) (node (node (node (lf 1105927) (lf 3277083) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 136350717116456) (lf 22542605918217) (lf 22542605918217)) (lf 117111478853827) (lf 6913024035)) (node (node (lf 10403094675) (lf 3424585) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 120410416439491) (lf 130307900137643)) (node (node (lf 101715631349897) (lf 3252619) (lf 101715631349897) (lf 101715631349897)) (lf 103916265447589) (lf 5839151171) (lf 140203773485231)) (node (node (lf 1318945) (lf 13422878792) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 122060489179290) (lf 69826438225983))) (node (node (node (lf 7379454313395251101828) (lf 3375401) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 126456320278586) (lf 128104447385737) (lf 128104447385737)) (lf 98531217785703672605851654) (lf 195720318058532)) (node (node (lf 83418980732527781374738436) (lf 3490133) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 14027432139) (lf 7315742797)) (node (node (lf 120407194820755) (lf 3506559) (lf 120407194820755) (lf 120407194820755)) (lf 170428463366166) (lf 118761551593620) (lf 141303419363565)) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (lf 8523341855) (lf 1576312102153994270) (lf 17249067257))) (node (node (node (lf 385041) (lf 3424565) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 128657088397396) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 1071984270166999238)) (node (node (lf 1677910035) (lf 3375461) (lf 1677910035) (lf 1677910035)) (lf 132503030833321) (lf 5302214727) (lf 62129856929895)) (node (node (lf 12684861595) (lf 12482723845) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 122060287959190) (lf 8892402629997261095088)) (node (node (lf 3020234789) (lf 1786001) (lf 3020234789) (lf 3020234789)) (lf 4094042145) (lf 140202699579599) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 131951596797976) (lf 6912598055) (lf 6912598055)) (lf 15235375299) (lf 999920078052524192)) (node (node (lf 1187977) (lf 3359043) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 136355146301546) (lf 12684992683) (lf 12684992683)) (lf 8560226109437932765320) (lf 1117024664621220008)) (node (node (lf 18143619751945) (lf 3375473) (lf 18143619751945) (lf 18143619751945)) (lf 837768498751226002) (lf 12396716465226540220432) (lf 140203907735787)) (node (node (lf 86441664369572614550798358) (lf 1187847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124061) (lf 14564270233) (lf 140754200363224))) (node (node (node (lf 581639) (lf 3244321) (lf 581639) (lf 581639)) (node (lf 10920688686960707141640) (lf 116560312827956) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 954873085387358340) (lf 15504007363)) (node (node (lf 12013756563) (lf 3162443) (lf 12013756563) (lf 12013756563)) (lf 7449468971) (lf 981897982156300482) (lf 129207851638955)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571364) (lf 51132995624981) (lf 9372026984762366017710)) (node (node (lf 10805829789) (lf 14362402902) (lf 10805829789) (lf 10805829789)) (lf 103916332548268) (lf 1567303803253391388) (lf 1720444884026638398))) (node (node (node (lf 9887797121271134814212) (lf 3506473) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 139650460008506) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 1612349146651181126)) (node (node (lf 99516339626131) (lf 3424599) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 14027432133) (lf 7584194605)) (node (node (lf 981871590655615122) (lf 1089543) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 52232641470535) (lf 132507192074449)) (node (node (lf 12013854883) (lf 11275477032) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 17114587355) (lf 3162371))) (node (node (node (lf 9961593105864873607174) (lf 3359031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 14631485526) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101424440460528091144) (lf 1071984270166769830)) (node (node (lf 5838675991) (lf 3506533) (lf 5838675991) (lf 5838675991)) (lf 1080961228892078224) (lf 7449862223) (lf 69826572574823)) (node (node (lf 14832378013) (lf 14227767301) (lf 14832378013) (lf 14832378013)) (lf 103916399648939) (lf 119311441764553) (lf 811091)) (node (node (lf 95119098552483) (lf 15704662122) (lf 95119098552483) (lf 95119098552483)) (lf 175926021586976) (lf 14967087313) (lf 3383707)))) (node (node (node (node (lf 73733) (lf 3375385) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (lf 4899512387) (lf 1153042465383121056)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 139654620758136) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 61030076801067)) (node (node (lf 1261025489527685128) (lf 3482023) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33538661720085) (lf 14027432137) (lf 132507192058063)) (node (node (lf 14966595743) (lf 10201653272) (lf 14966595743) (lf 14966595743)) (lf 4094124085) (lf 122610379350219) (lf 1153058409375531192))) (node (node (node (lf 1630343) (lf 3195173) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 128654940913716) (lf 97318121824421) (lf 97318121824421)) (lf 47833655337027) (lf 1053968771877191842)) (node (node (lf 46730922074131) (lf 3342667) (lf 46730922074131) (lf 46730922074131)) (lf 91277957943850287122169894) (lf 6241755211) (lf 1062978719843958954)) (node (node (lf 1270031589472165906) (lf 3187075) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 846777897163456660) (lf 1531274456545771540) (lf 9372022478413690945710)) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 121510733455565) (lf 141304358756543))) (node (node (node (lf 1286277) (lf 3260715) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (lf 118211393151171) (lf 1612349146650951718)) (node (node (lf 117108525703317) (lf 3277149) (lf 117108525703317) (lf 117108525703317)) (lf 3288703017) (lf 15906480325) (lf 892973)) (node (node (lf 2214830101) (lf 1089553) (lf 2214830101) (lf 2214830101)) (lf 136351858458776) (lf 1540282755446358038) (lf 132507057856689)) (node (node (lf 8338730055520019054755) (lf 12483436602) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 14967038111) (lf 3227907))) (node (node (node (lf 1302663) (lf 3506487) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 136353804124246) (lf 3288703019) (lf 3288703019)) (lf 128106595147973) (lf 132506789404841)) (node (node (lf 84023517438318590189256710) (lf 3424615) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 16040730831) (lf 69826572574767)) (node (node (lf 8117414157133615939732) (lf 1785861) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276699) (lf 16711885015) (lf 1859763)) (node (node (lf 6641602578041397330052) (lf 16644186232) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033730115) (lf 14967054497) (lf 3178765))))) (node (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 5570650179) (lf 17248788697)) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 16644784248) (lf 4094042157) (lf 4094042157)) (lf 114912455598217) (lf 136905372803241)) (node (node (lf 711652314142883974) (lf 3441003) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959840803) (lf 16040714439) (lf 69826438324271)) (node (node (lf 6375612447) (lf 15704563818) (lf 6375612447) (lf 6375612447)) (lf 855787295844221082) (lf 14564368585) (lf 3080313))) (node (node (node (lf 1220741) (lf 3522841) (lf 1220741) (lf 1220741)) (node (lf 1035923583015338118) (lf 126455112319016) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5704851525) (lf 811043)) (node (node (lf 5570224147) (lf 3227975) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 120410282221763) (lf 131407546245347)) (node (node (lf 88520954912905) (lf 3473779) (lf 88520954912905) (lf 88520954912905)) (lf 1387141674136010772) (lf 5839167571) (lf 131407411994831)) (node (node (lf 14966579351) (lf 12482723847) (lf 14966579351) (lf 14966579351)) (lf 499765) (lf 122060556427418) (lf 7248511036))) (node (node (node (lf 110512261243017) (lf 3227943) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 116560715481146) (lf 128105521160359) (lf 128105521160359)) (lf 56630687883331) (lf 195720318304292)) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 6241755205) (lf 893035)) (node (node (lf 120407060603027) (lf 3408255) (lf 120407060603027) (lf 120407060603027)) (lf 170428463464486) (lf 120960776315076) (lf 1657386792661942320)) (node (node (lf 3422871587) (lf 16643981319) (lf 3422871587) (lf 3422871587)) (lf 516127) (lf 1826911) (lf 1153061708313116862))) (node (node (node (lf 1679533) (lf 3309873) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 117661971955796) (lf 102815948431523) (lf 102815948431523)) (lf 8486430125394151096454) (lf 128108608413863)) (node (node (lf 7822230220957683957892) (lf 3318163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318524526761) (lf 5436465223) (lf 130307833036972)) (node (node (lf 6241624093) (lf 11275378728) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051498) (lf 122609976533143) (lf 132506789224625)) (node (node (lf 3020202019) (lf 14362001425) (lf 3020202019) (lf 3020202019)) (lf 139650795946142) (lf 122610245099679) (lf 3326211)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 14630977560) (lf 56628003282983) (lf 56628003282983)) (lf 15235326147) (lf 17248788641)) (node (node (lf 270353) (lf 3473729) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 136354877866086) (lf 7315365933) (lf 7315365933)) (lf 128107668971721) (lf 1117024664621465768)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 62127843434569) (lf 110621361578709332567638062)) (node (node (lf 4228112407) (lf 16644087928) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 119311307448473) (lf 141303956185273))) (node (node (node (lf 73735) (lf 3522847) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 139649252048936) (lf 26940786663433) (lf 26940786663433)) (lf 117111747289283) (lf 7181459523)) (node (node (lf 12013707411) (lf 3457353) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 129206509461699) (lf 131407411962059)) (node (node (lf 119309428072601) (lf 3375481) (lf 119309428072601) (lf 119309428072601)) (lf 103916265447573) (lf 5839151123) (lf 140203773452495)) (node (node (lf 2214846489) (lf 14227767303) (lf 2214846489) (lf 2214846489)) (lf 4094074909) (lf 1810525) (lf 210015244632158))) (node (node (node (lf 237585) (lf 3408169) (lf 237585) (lf 237585)) (node (lf 101716705222793) (lf 128655343566906) (lf 101716705222793) (lf 101716705222793)) (lf 98531217821735768159698950) (lf 1892455)) (node (node (lf 83418980840616371454885892) (lf 3539285) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452263) (lf 13758980293) (lf 7315742765)) (node (node (lf 120409073901723) (lf 3539327) (lf 120409073901723) (lf 120409073901723)) (lf 1396149972701069334) (lf 120960574849172) (lf 132507192107217)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 4228341807) (lf 1576329145188204574) (lf 17249067249))) (node (node (node (lf 647185) (lf 3473717) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 131955623329876) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453701) (lf 1071984270166999206)) (node (node (lf 47830433718291) (lf 3391845) (lf 47830433718291) (lf 47830433718291)) (lf 797232803100295312) (lf 6375989323) (lf 69826572574827)) (node (node (lf 14832345243) (lf 12483338298) (lf 14832345243) (lf 14832345243)) (lf 11584834533905444192282) (lf 118761685827734) (lf 9445818464107209818288)) (node (node (lf 3557105701) (lf 15435874321) (lf 3557105701) (lf 3557105701)) (lf 175926021685296) (lf 140202699579551) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3227925) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 136349643374616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1017924579749298371) (lf 1153043565163249824)) (node (node (lf 1319057) (lf 3391811) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 139653681234026) (lf 15906218155) (lf 15906218155)) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 10330320810210796666888) (lf 3408241) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1482805) (lf 14027448521) (lf 132507192090831)) (node (node (lf 10805829787) (lf 1105937) (lf 10805829787) (lf 10805829787)) (lf 499771) (lf 16711884953) (lf 140754200363192))) (node (node (node (lf 1122439) (lf 3277089) (lf 1122439) (lf 1122439)) (node (lf 1333088032240467976) (lf 117659824472116) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 954875284410613892) (lf 15504007331)) (node (node (lf 801725406134829203) (lf 3195211) (lf 801725406134829203) (lf 801725406134829203)) (lf 4228243495) (lf 1053955576194228418) (lf 1071986469458690250)) (node (node (lf 7969822190145161576584) (lf 3473785) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571348) (lf 46734814781461) (lf 8855513644349823500462)) (node (node (lf 10805829785) (lf 1785863) (lf 10805829785) (lf 10805829785)) (lf 103916332548252) (lf 14832853205) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3522857) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 116561655005256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 1612349146651181094)) (node (node (lf 117108525670547) (lf 3473751) (lf 117108525670547) (lf 117108525670547)) (lf 3288719401) (lf 14832771277) (lf 7584194637)) (node (node (lf 1286173) (lf 1106053) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 52232641470487) (lf 132507192074417)) (node (node (lf 15235080355) (lf 12080021521) (lf 15235080355) (lf 15235080355)) (lf 69823216705567) (lf 14967070879) (lf 3187075))) (node (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 126458199326806) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477220814650114056) (lf 1071983720075411622)) (node (node (lf 47830836371475) (lf 3539301) (lf 47830836371475) (lf 47830836371475)) (lf 1466419) (lf 14027448523) (lf 62129856897103)) (node (node (lf 12684861589) (lf 14228168788) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 136903762043093) (lf 811059)) (node (node (lf 99517145063587) (lf 16107044881) (lf 99517145063587) (lf 99517145063587)) (lf 175925887369248) (lf 17248805085) (lf 3178761)))) (node (node (node (node (lf 172037) (lf 3408153) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 109962437656616) (lf 127005338427555) (lf 127005338427555)) (lf 46734412128323) (lf 1859683)) (node (node (lf 1543675923) (lf 3293509) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 1486230763086635074) (lf 13355938164705535475786)) (node (node (lf 1261025489527668744) (lf 3506545) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125476) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 10671579287) (lf 11274616839) (lf 10671579287) (lf 10671579287)) (lf 4094124077) (lf 122610379350171) (lf 7315628093))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 131953475846196) (lf 128104447402149) (lf 128104447402149)) (lf 56629748359235) (lf 7315677221)) (node (node (lf 46731190509587) (lf 3178833) (lf 46731190509587) (lf 46731190509587)) (lf 11879702699) (lf 7315497035) (lf 1071985919098699946)) (node (node (lf 1270046982634954770) (lf 3219847) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 4228276263) (lf 1531270608053633044) (lf 1974385)) (node (node (lf 2617548835) (lf 15704342535) (lf 2617548835) (lf 2617548835)) (lf 516155) (lf 121510733455517) (lf 140203773386943))) (node (node (node (lf 1417349) (lf 3309867) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 128656283091016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 13208364209366475784230)) (node (node (lf 117110136316053) (lf 3162463) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 15906611405) (lf 132507057873101)) (node (node (lf 4093911069) (lf 1187973) (lf 4093911069) (lf 4093911069)) (lf 136351858360472) (lf 1540278906820018198) (lf 141303419347121)) (node (node (lf 1351717) (lf 13422362641) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 17114587343) (lf 3260675))) (node (node (node (lf 1433735) (lf 3522871) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 139652339056726) (lf 3020251173) (lf 3020251173)) (lf 128107132035271) (lf 136904835915977)) (node (node (lf 87421443301523) (lf 3457383) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 13893198023) (lf 69826438324327)) (node (node (lf 1302559) (lf 1785989) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 14564384921) (lf 1851570)) (node (node (lf 774711505958748292) (lf 17046683665) (lf 774711505958748292) (lf 774711505958748292)) (lf 5570601027) (lf 17248805073) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81c21d865911f21fd4497878913fa160463fc227002e11aa63ec2550dd6081c32b4c7b8bca27b263cc7fd00a931de2e3861898eb280437789f898d7171c6354c738a4e031c29e4c71884e1912637c42718db2d5c3224c6b8b4a27b2634c2b504bd319e5bb864498cb1864631c5d513d92b563eb8ad498c317444f64c5f888a156a62ec93916f614f262dc3a70f493166063832098af1b143d04c55884e19145ba853a98a701d4386881111ce2442564cac9000922d649e88b4876f10342678436876b0edc03183b498a302cc0834c4f8e3e087c3374c4d802e118433686730e3e0882625c5930afa2962624c4db086d311e38f8770988b00fc08f4c438b2a186a620c4590cd930fe4ad89530e621cbc0444c3d8ee60b143b44c2f985e25d261dcb830a7d22be48e88ae98731bac5ed4c37840e19da61ac43b0ced30ce363898498630abc1fa4c2f8f0e2eb4616cb6f126130ae1c787a498530f243d84c278c3e081c3374c2586aa1e62611c3550f2d30863fa88d10ab5307e2c2879a983b1c545864c1b8fd621ac5974c19874e0fba60bcb69064d30565fe864a98270f243d94c11967a156a46ac93511a9301e4a288d098071b443d04bdf85c608ea5ebcb2911d92e4e33c8c0a971b23cc3d887ef1295204e07a881296fb18a45b3c4450ca92566010801f05f22df2472c4e917bd204e0758c03131a03c4472881291bf24f446f481392f2008c00f801d0f0e24c449b89390fd61fbc3f888c7115e209408f81ad102626442ed8b9316ce25d42bd854112e216bc2b886190876143423a48138f0e24bc3fa894310ea25e41e48b8d0ef2204a472cc0301d626344bc8023003a1e1c49b87ef115e301c2bd85fb12e22f5c2b8481392b225441e487b10f660d1c27a85cd057223a43f4c0750fd2204a3f0c80f0fc223942e64c0381ea300a607c39d06d130363be86b898172fd44c04c098ef214fa603cb6712f130162058466980725e42be897901d62d9a600c1510719215e3f9885697ff1c243d74851926a21425fecb5f11d92fee4a187f511da19225fccb77164d2fde36087a297eb008c0108b4e97e71bd45f8c6210ca92fbe310865a97db188437a865697d72f544274be98e5e1f025f3c45b0cd92f96166808897c719e43ca4be197ba222a5efc4eb0f5d2f764a0886a97b72d2c3d74bd98ba215b25ebc43b08ed2f564a088ee97a724e45e8c8eb10492cee59d87b0979f176c3e24bcd8d0a1e525e5c4310a8d2f2643a894511112f1e3f68932905324f44144bc5926624d44464bc3911a2f063f689330f092efe3458b6c977b06a41f34bbb8f6613d43d84bb986160e1a415c93f10552ede3688b24976b1e1c5b087b29767156c27987ae97631bec3d74baf8fea250c3d94bad8046007c5d5c5270a7d2ea61cb87a490a71fbc4294ba78ef621a44a28920974b178c5d1c4b10b592e862178546973f1c6c3e14b9d96be21a25cdc5770f312e662e387b2972321d43fa8b90972f2b044344b958b8e15b25c9c5730bb615b25a2cb45046d2e464268236971f179c2b84b8d8046007c49789310fea1fac4a188c70a7e25d42b9856d0b8e176c3d9899097172aec43a4b89966a0c7a5c3c5b70b4d21ce3f98872970b15f45994b83918e2e063f58b7f92621e1a5bec78912622504435832296f71fc44664b7988ee10ec2b74b778a7e2dd6479891d11952dce4668b7191d621c25b7c941118d2db61a9879a96d719245b4caed10dd2d9e2b685d112f92d9637a8b638f161ec45b0c92f16bf25144a14b5d8f1619545adcb29125d2d663248b5795fa1e225aac933126a24625a9c5e50ae12d462218654969f18843244b4d915e247449b4b4b9576250a423c92d108d2d261b388818fea22025a2cb4510a52d1e22d8b3691631fc44584b458fde2d0e49b878a96831f5c414813c967f11242ad84f50ca92cf646a8b3b926a252259cc45b0ce5229e49688a6966f15d42b74b358f122bee57d886a96671f443ca4b31905a2176487885c965f0bec1ce831e965b0be410883231657196c4348b29928a23e2593c4270c912c96310864696471f342cb8798964315dc2b64b1f85f2250c4a487f50fda21a4444887906420fc40888348963b0aa412f4b0f8a0e2c3a58dc7310a0e022258cc2730d7d2c5e31186c30d412c5638986be9627188c363869e96231b1c5574b0f85a20222586c7cb0f812c2e31b80189613134c14b8068960f134c2d54b058cae08cc47c894510992c0e1bb85a69603098c1c44aff8c6e1dfa57ec8ef15f725044984af981f603e45794af790f62bd648e88fe95e7084c10a8aa995520012578c3df0bde1f22577c1510b4d2bb63f788f295d703d41a44ae9884e14ea573c55d0a7a2b8657088d095cb1fac435832095c718cc3bf4ae18fea2312565c00503e22b2a56fc6b90d7e0a8c269806895bb0b340ee4adb90162b6602a87db0ffd2b5e376865695ab1f540024ad38c7212cc35e4ad18c7218ec00c4acf81922b360028acb80aa2b263ea8ac7927a1ff2562c789068e2b0e4978ac1928a21d255ccab910112afe2ad8abd91a22aee3fa892f0f052ae649e88be956f12c455ac5e90b492ace1e987b095631b44557c3a70f452ab622d8568955712b420b4aa980ea1f6449f880a954f202c03a4aa5924225144974aa3881e103435b4aa1808e095a54fc0df0a99) (q (ReplayFast.packedGroup 6 0x27540f789d917020c2c19c80b90afa27a42cb8c9313a12e0631181df10d627540f789d913ba2e0405c857d13d2328c4e885910b3227944f08527084e14fc46287f512422b6a651c9d513ba2e0405c857d13d2324e07a8ca29703077c04b809506720bdc1df834901d604c44e88c9319392b2641289fd017e1fac43b8ac913b20d544e88b8113ba0efc180834901ea32762be89e8970320944fe80bf0fd621dc56489d906aa27441a989d5103e077c1858b8113d203d465180b9193a0cea651c11b007e325264ecca113e92e06412857d13f92b263c9879103be026404a81ef13aa0d5c12a89d1040e0be41a5834701ea0ef41e489e9140231ec3e248ef8422195a43ac22b0e8921ae04c809504a6096c10386870d0227e456b89f0904b2e0405f47d7888a196a3eac6ff0cad033e3758656817f27d46508c9d017e27543eb81ef13b2078c0f6892311de077c4fa8623132a256c04580cf13a2037c2c7833b13c21f6c2978ac8819f21ac4fe8c9d017e27543c489390fe2209449787f510ea1f5c29881ef13b2078c49181df13ea188c4ca895b19560cec17b87db0a5a14bc07a834b000a328c11680cf0fa932ae43589fd193a02fc4ea878912721fc441287d7017203d46514ca9884a1912652c41d087a11da564c6230d8e191464b841d15923292653c52d15a9329631186c7075619143d084c700a9328e08d803f0b0e2782649c2f7118f03d43fec3bf06911f5e4fa88c7124602fc4ea81ed03c607bc4ec8c9d11de279431185270fb6077c4f286c90a4e188c4ca895b0116015c4af86c70c8a31c421089e10b2a2744649853d0b6601543fe87d70faa001404e80e5067632861c78c968f4f0e3c3d34c9d993a27a264fc2110cb5327647789f50c461b1c2b989e518e215ec4f04ac38f122b0c1a446c98c461b24214864490d723bc4fa862310d6326240ec875128a207264dc62319331b1c3224c978d8e1e8a435c86b192b164c4f04c93932a256c04580bd018a2b32648c38f0f452b6e180877a8fb70bdc3bd40bf9246077c4fa8623132a256c04c8095011602fc4f887db13fa1a0412a825b040e1e441a9835713b227440f481f105f232444fc86c3192632544f480f50ef60d2c1ff85270a5e21d44f280050fea16343ea881d13c21f5c56d842518f132562c0857713c2109c4f24c9391de1912648c09b0132227c3b88a010dd60f24642c347167621e23edc0bf13e21f6c4fa88ef190a322c4fc889f1402026c04c805b00b21e1c49787f512860f243d886eb1075323e1e4834c9917188c3618644990b188c33e86450d8627e23edc0bf13ea32143ed89f8990f157c238811a95b706c406181188fb324fc3ec4ac795b601d240ac28b050b0a141f747e58876157a3edc78312721fc441289330fda246449787f511a221d432189f1045224144778623132a256c3ed868313c231c4212841d13ca162c2b989d113d203d43f2834b0ef20be42af881508de0a143a447e581ea26544ad808b037e1f942af846f08e21d243a1811b023a0a14157815d042e015456388428fcb26544ad87790a5e0d2400282b70fc6085c3f288488fb710640ef809b0132025412a82070fb532160ef80bf13e2106404d8099012a19f412a82070f1624bc49c87f50fe221d446888250fb71f6c21389e10b2a15ec24a89d113d210ec2938c7f81ea157a44fc09b0132016c02c871b10771b9c3b6481583860c0418281f310761f5c3ea8859000a0ff434f8c690d451ffe145828507ed1f6e4f2899512b6161c2c5857313c227444f4841d01ea0d2c3bc81c3060a0be42af800508e21f5408d80cf823a1f5c0d88815019d196607a834a817f27d4311865913f21b0c376822911de077c4ca895b0132025404586450ffe27f43c1892f126624e43fa87ed0fe223e448c88250cae19543a18745040e06fc1fd84c108de139c1428253017e27640f98351107620f442089d10fae1f6c3f28c850faa1fe444f8005008a10ac05e811a8fff106432787ff13c221ae213880b8b1227923ffc09b0132025403d807913321604345825518fe125205fc8c710d626544ad808b0f0624bc49987f50fda21d447c89190cae19543a1874507f6130423784e710161f6c3ec87ff1136001402a842b05fe02fc295832102ce14f2405c2ab132a022c40588a500ea112c640c3c701f61a9617c83488cb3077c32c8c80897f1a9435084bf093d19664fa8c8b0f2227f43c1892f0fea23e447786230136026404a805b00b21b9c3638c870c8a278420c8689092a09543b6843b040e1bac32c4c8d8dfe30a2643c79113fa1e0c49787f511f223bc31186c718e2279464386ff0f9e2802645c62301320254129825b040e1e34344875313fa27843c1892f0fea23e432b865b0dfe111450089e90d8e1e843d185af13da0e3c1d383970bca169c4ec89dd0f920df419a4c8193ea1b1c6404c838a4e27a25d5c0c71755320647789f50c4632043224abb957623e2640c9f50c46077c20c8c8113c2109c4f28c8313fa1e2449787f511f2026c04c805b00b2321c37586e70edd32261c883f0990f1954222857313d132164ca895b011603b40788af29907026c04c80950aee164434389e913a21dc412a825b088a1bac10383530cb2276447f82f901ea1fbc43d834a9903193c04d8099012a01ec03c89990d121dc412a84950dd6) (ReplayFast.packedGroup 6 0x1f226cecd9d0ca933ce36887a291f333cc47c4d9d8eea157a6cdc9490f5d36661c6838502da2b7a372c6c10d711b8e37180670dc9228e49e88a291fb24d447e86569b2f0c041e9836887cb06940d48b2087c70f9404183e29b2b11143c18cbf0ac1364e1ed85cb0f6533d667a8ab296772cec47e4d9189ce156a6c7c78516b6196a6c6c339066a05dc0724d8b872e293a62ac62118a936261808d87877e0d1a6c2c6871969248e491877a9ad708446b5865497cb00ec5f24d838e460f743e14d8185d61c8c3b84d7f804e00ac2a64bcd8b022f326bec9b9011135ee2bb854a9af307bc6b88cdc9aef27240444d75834a15c26b9c6210c462a2a404c93d101135c65b4831e9adf103425b4bd78caa2f5c32248f38ef623cc2ad490b927a242a6b6c53b16ea19226b5caf7068d35a63e587949acf0b8c3a44d658b5e2ea26b1c6211a0935861718746919324d44644d5f87021dfa6aec7250f81356e2d78c5691e324d44784d5986521dfa6abc2f70efd355629d87790691208649a88209a8f351c4a54b2d83de2cb26a9c5af18b535461f88bc90691353e35a85ac915b24d445645758aea2ab26a6c6eb1851352e31486ff11dd35265c5834c90ff224c43f4d4795ea1952568c5af17522b426a2c6b50719350e37a86ef13e218cc4fa4d4180ee015c69fc0b502a534f61c88b0a9a77005423081070ae134e61d383209a6f18843688c709a6b1bac35c4d33884e1502568cad113b934c63c18933926624d4697c949185134b638d87c09a57156c32a8d2995ea235a5b0cb610f5d349e48d888e9a4b31743d74d238136026436086c70eda1c4c4fa4d21843619ba68fc6eb0f61246e48e891a96e30c3c3bf48cd919a2dc41904d1d884e2e0e5c1853a97e311145f84d1b8e361c944fc89f5017e34663618cae9a2f30443d74345868a197268ac34915f20d1a406c80d00e9344e07a8cfb888a157a67cc6eb0edd2b464f685af15a233e43bf4ad18b5e33ec3be80b30b5e26644af8ad102a216b435a8d1198560e2a655c01502a232aa687c3a70f51343636186469a171b04684c5af0f4133e61858cf89a0f12cc56983810b59341636886449a070e3c67f4d01812e02541aa859119dd33fe2d787a499fb0e743d240b3816627e42d78c0299a70c2c3bf40b38bee16bc0598cd30e2a33ee4fa8ce98d8e1e82669c09b01321dbc3f6c6c10f4102ce3f680b300f601dc2db85f098f7171c57047ed8bee31ec50080b30b8e16bc66985770f2a33a42b7843b182625243f688fd0f421b444fc86870cf227544f88cf78c42327a674c5770f2a33dc6748c2519f3316c4ec4cf78d0a300c4fc4cf58e86250e4a18cf3928a2452678c73b0d6d33be06f813899db1bd45ed4ceb8dda18a432a4ce980ee266402d895f020e005405584330a99339e17c831e998310ec6604cdf8172337a672c0d90675338e1af833899c30d6c06f835e99bf10642a64cdd83de2c9266dc6b1071933662c28c2499af0f243da4cd58d821912669cae113f9334622d867f0b021262667c78513f9332e0638322998f0f2460983471973252443cc93510f131764a48c2d926a23f2585c1ef063e2da45934ae998ba1e222e2c6330d6d02ce059805b00ae17442e24ae18f0e1fd649787f51286304a56dc8d911d621f255ecadb068e248c4a0887692431fd4490877a91ff004c00a863c91e7234c4a0892291a3149c22284270ab62b8429d47f18136025403d899900b6257c235843709291fbe4cc895f0c6a2c2a059c5f313ca27a43f789fd0166149c2e385af0fe227443c38cb9125d1fc604b8095026602e43c38c2d19651fbe2fb8799016627a44f285c70b5e025c04a85f70fde276446889d102660d5c05c89d505f227944f481ef064621c43f888cd196523463f788f313b11fbe293835506a627444ea80f50aba234446b87f50fde231447f8795157a2ba44f04ae785c608e255ec09b012a19fc4f88621042214ec32d84190876124a479c527018e23cc65940b381d627944f485270b8e02cc55e89fc816727942d785c70bee331c4ec80eb13d2149c05989d1018e2b9a059c9d901d627944f48527012e025403b8999021a0be400980ab016202cc09c835713aa332c43e8ccd8fe223642ae4ccb80f201641a5834904220ef41e483bf13e228044ee87c3071a1c9413b4cc7812e025403b8999198e332c4fe810b06aa04e2665c0eb13d233262938abd957a1572663c0eb13d202e42938ae6997f301c49748f399722312465ccbf06411fae17187448fb71fac56480bf13ea188c04d80970b2e164c2c489d113c227940638527084e2c9c4ec88ed11e61fd43f788d11242232c3ed853b0b5e32dc2e386190f22328419b4c658b5e3192662c5d50c31330e293853a8fd727d436387ea99831bac32a4cbf980e21a265ec6ef0f5d32ee363864699731fd44688cb781ea1572651cb57164d2b2605c80bf1592328c3f589fc996b0d4c3cb4cb38a4e14f23f5c9f50c4602fc3f54cb18a4e2a963bd8aa50f111fae2be87eb13d132be3118646995b12dc2d24cab896e16b2651c9f50c46324e5ab8646970331c42138b7695931b1c4fa48918026005431e877e8fe71fcc448486b92861fd44768646904b1bfc32a47eb8b2616244f089e50a4e109c5bb864a817f27d431181df017e1fac40f887711f620944fe8ac910d6))) (q (ReplayFast.packedGroup 6 0x39463f9894e9c9f380c1e98211197238c2726c4451a55392e17183ee9c930f4c1a44e478a0e1192722c787125e2d7c7014e4385b21d1a720c3d707aa2b1a71fcb3513811f7e3ef88189c7b19e43cb4e37860238da71dc4cb18f135f633f879493db27b46be499785c6265a71cc2fb11251136210844c9037206c4064e379126251a71ac9471c0538ce214853a9c630c041a34e2f84ca1aea27dc4fb0a0a1262716c3bf072e0fba715c2731b3138a61df83689c4f325c4944e2583460552711c03f0475388616582cf03b9387e10f86769c3b09cc6e886b89c37021c2808e198d7e266413a4e17807a00e42b7410b834e042a3eac6290fa938560428505020e15ba706ce0d1c271b1c54b4e118dda1a7a707c1a302a538367038a96993335cc64c4e0b872e325a704c9291c0f188c3224e058da21b1c5494e0387a61eca700ca2f19ee2a426ffc63b061a1dfa6fec7530eb21ada6fdc6390efd37e60d3810c9bef18d43364df5861a1dfc0e883349be70cdc19e830d03fd013604a804c9be3054c2d54def81ea283a6f6c01703b212d435f4de98a9a05e42a349bd816616f44de4de785221ae26ddc40d085e27124dcc013061e26e2626c39d19e52be60328152939b00a4013833c939300f401d8676938b1adc4cc86e883fb073c0fe49c183de2cba4dec59d0b7e266403449b981b226d619c8337053e07fa4d8c4b3095616742198546935b16344d4c67f0f3526960f7831e93430efc1f7499d8966105a4ccc6b7052e1afa0fec29303f9265e18083bf04220d1c4bfcbc907dd255e0f68b2492a70be46f449458c6a2be200cc98b003124f64bd893c926b25dc49a492d931e24b2495c993125524a64c38928924f25cc493492592d62492491c9631245243e4c1890e91d7259c47548e792de239a46cc97f11b102264af80889177257c45d48b792ba22da01bc025006d00b64aa802c910f006c4434941805236ea49fc2bf1bcd0136012804c80930094024404b804a012a021c08d008501060468040808b02340224043805e010a020c02f0081011601780448113255c044401180220222007c00f0111003600680888033271400c493d936a006249ac9b1003124b64e480189257273400c492993820062493c9ad003124964d280189247267400c490f937a0062475c9a10031239e4d4801891b326e400c48bb9332006245bc997003101fe03f801880fb01f400c403d807a006201dc03b003100de01b8018805b00b400c488792a60062040c081003100e601c801880ab221c02a4005910e001241cc8871071212e443884a80eb239c03a47e391ce1f8a44cc8e71175200e48788028fcf243c3f347df921e1f7a3eec92d0fb920fe496883e903724b440d4817925a205a3fdc92d0ff5225e49f88b6907b24fc41e4859927a2162421c93d108520be49a882e91272504491440992821022441c9411105201e4a28806857b224c15e419591260652413c893104d203e475880e912b23ac46c477b92561dea430c9290ef520be492877a9023249c3bd4409912e1022407c8990811201e44a8408857b218415e4195905e065203ac81100e9200e407807480ab201c02a4801900201523f3c80300a900163f380048fc71f8c00247df8fbe00123eec7dd00092c6631d8b1897af18845eb4af980223132579c03115f122460198af2816b02d44484d3b802234ea6c7c6211b1d37ae3768b7c9b6b0d5c6da4c4f8c6e313a58dc03d163503f601880fc962b18cc58a42e581220b920d9c08f0365033600f80cc83e700840f942178066085a225c0350895113e01a844e889b00d4226442b804610aa289c0930a25010e00e804280830074020451581261452022c01d0089032e00f80ca9b770a4c6dd4de78132379a602c03d180931260158c4898a300e4628446b807a11aa232c03d08c911a601e846888cf00f42334435805610d2026c0370099149604d852481c7009c07140e5804e0392073c02701cd0bbe04c82ee85e7026417942f581320bd20ddc0970375012601b8048809700dc0254b1d84fa2c72587c03d161d041e01c8106821700e4085410980720422112c03b0449088601d8220821b00e408640e9804e03a2178c09905e108160148204844700ec11142278076089a21bc02b086d10ce0158432887300ac21c42038052080a0ffc02903fd0806014820083fb00a40fe4d6f899e35ba1dbc02b076d1f961a68349040e1de43f286749bd31ddc18181f30c8d379e14882f09bcb019c1dd4de3896216924a1c9430f6137863b584fd0ee5377e2378742923b12c431987270d6d242648e89089bbb0f643d84ddb808e04e26ecc6ad0b55375e18f886d926a21b2482c9411209375613182d29ba7068c1c34dd18dbe1b840344dcf82ca1e92404c80900e936762228d9c9b9b0aec15c83469b97059419047e18fc201d2402c05511ce20126e4c7750c89371e3a28dc5978224626e1c6c50f4513663b584d90ee1370617c80f506962b6c2b047d98fb20012606cc0d07092276496889c9b7f0ab415583469b7b02e4190489b927e226a6ddc1cf040536e60ea81d3070936de4a187449b6b011c2cc81369b6703d45054db1967a32da6d7c047093536b614983849b571c943e44da98ce6081c1a54da7842618b432b4da58dfe1eba55ccab900e9368e13983849b43114c2b44d9f8bca) (q (ReplayFast.packedGroup 6 0x3cda7a5c8f110da191c737c777063d26c67ac85b71dd2169c4d885aa833b184c30e819d03752fb67a586449597189c17e882e922b07a4565489b8c6639ba43ac3ad0aab1b743d1444b8c4e0bf444944258da2188437a88750f62109432a8c2d12321e8c1f48744884b1bd443a87b10f5e18843688035084a13c448a891911e230b4592864517ea2fb43d083fb1136229422585551f11226e26381bf11361f64215852b1f130cfc4174ddf806a3e2a48ac6f510ea1ebc2788425006a1ec47c481930da23c243a18809117e1e84261851290eb1bd431086d11292252c4788c2d12362c943228bf517da21d43d087a31e120a2c0df84c702ce20144208aaf03e5109637a86210da210943d78949129623c448d8ddf0c891096222843b0dea171c2128f0913ce24644788bc71a6e278c3c189fb08df15dc2b444258dea1b44212874508de2fd44768b5f0f620fa43d14425806a1bd431086d1123224544788b5f164a19145fa87a10f461ec4145842502ce3e247c5cad91efd11be01a86f50c421b443a187450a2211bc32288ed16be1ec43d087a31f123dfc0b3828715b13e2637a86d1056e0ab45f68f8791f21d127c2cac112420d241a3862b01da03c44484f83833e041a7c0c6350c6e24a27bfc4f11efb064c5534f7b86920adc1a54f798a5a10f42af4f7781760bfc1904ad78c522b5a70cc77d1c313dd6007801100713dce389866e9ee314b43ec4f6f804e00ac2a84f6d8ade14146024f6b8832151a75ec093011a3af27b4c0ab01c53d9e05c8b3487330e646268a2a9d6f031c59a427f838209fc1304d178df6110468b4399989a0e625a4cb49154d237646a855e87333adc1e989f71312270c46e839d05f633f43d185b10b660e6456c89c110d222045af836706d21ec45dd8f65831a0ad45534699910a252434c48dd93ee262446e4f638da21d2275bc3d31d6d3d8636887428d330d9c34c87b098431e142938c209ebf35ec2a685c11ebb11f47adc40b08653d5e7ab8aa69eb316dc2a54e6b9cd639da7abcea312413d5620884ff08c93d4e2938cb69a3307bc68c4b7396e614fa7a8c5dd0bb239ea7a7cc8b17fa32f27a6c0b90a7d3d2e57688109e13024c7844f49812e026c568861887ab0f547a3c6fd0f613d162138c8a9e8307bc74b40b39e82025c04d80b30c393d0e31189209e83025c04d861a9e7f00d4018855e9e7b1bbc3d84f3b8fee010a79cc62911253cde2898f3580aa230a556c57b15593cce32a87750ab50e7e1cf8f318db21e8a43acbed0da221d45924f2f855e0ae411c4f2d873e1e8a795c2111c613ca6316820b0cad3c9e2a38f25881a3c8e26784329e43169c78fcee90a9d3c762d7854a9e3711142394f1985c6268278bc7fb10013c5678384729e1b10f47864f138172153a75fc6211521200e40181b28397072c75f4f1190da0c82787c15b0b692d260f78b491d45351e38484431a8e2ffa786c52d0ab53c2e16f86d90e893c2604887469e0f301c4544f058a4e156a781c03f1e0526a62cc89a89e0739dc23c841b089d3c062c08aac9c970f0c1c88e4a9dff3ba46bd4efd9af63bee77485a69dd73bac2d24ef983060d2277bc85904c13bd63118a949de703ac5614ef18c761dfa61ac20718693bbe01f84769ddb068c05b4eeb834616aa401c803106d3ba60b580ad01c53b9e441888a87370bec1cd8dca9dcb132c56c4ee3887611e44ef4ee1808211e276fc25d0d713b761cf87a305060d9a721c6fd1c853b6e36e89569c930c047244ed986ce0dac184813c958b08445624ed7884611ea76ac9d9001a004400789249da71f9c41683491da30624051813c9d9f0ab411c4ecd831e061408e48dd85f60e7467e87a309960e642da815b02ca0da4190886d110916d62da87e711b93b2e0b28b35966a0c82764c00f11d53b1e007892c87330bec1cc4ec58dfe2a3a761c0b90a953b0605c8d7a9d7f1a6c1304813803e0074409811a9d7b11ec4ef4ebb83c22b3275ccdbd0a953ade3d9894910da27025a4c0c106490e661cc8283169221a234ec69d04c13ad657a88109d6718845854bb38b922eca758c4f30ab530462e48c1117fd3a964048ea5154d3abe3118a3c9d5b28fc37a8a3a9d5728f43778a3e9d5319ec5f34ea7813e0d22752cc79083e1f62751c6270c4a1f62750c5290a561f6274fc1d304e92e5643b894706921ecc0758b949d3b03240608c7910022b543fd820b008608da74dc52714fd3a662c1845b0add3a5e046809104753a56213853b0eea2c9a40dc2af057208ca200c4011125107e294841f0a7503f61a48dcd103603f2749c0c10a7d3a4674189e89d1f04ec2d34e8d884e1932745c5811af92cc609e8b3104c13a263118a788c5f14a4317882e9d0f2f841904e858c7609a435c4e838a4e1572740c0f5140539fe293882e9cfb03241904e7b8022003401d4e79807e08e273bc03f08f539960f7862119ba1c2c7324e7597aa39ce0f7864c9ce314046b74e6f8e2619b2736c6ef15650e6617d83988a6f0c8c3ba85370c9139ae4578822972f2e5c4e04e698a5214ac56a4e678b8e03ac5904e658c922a9c2648ad89cc715dc3ca4e6193de26ec5634e5f83de337e5ea8bdd0c92337c1914e5d841e082c5544e5b87220c8272cc6ff17b5395e4a48bc71cab1e0c5434399873207ac18f4e53916a31e2610cc21125d) (ReplayFast.packedGroup 6 0x2c0048007134a24b417b8027004a0f243c3892f12762b043f9834907e203ac0d68130939b009c0128d5080c30c2c4e6896f071e314403089931da22b0a6a8c139026a06b40758d509da3002c0048007134a24b417b895d12aa1e1c498892f1276220c5af8ac10fe6365c1b387b117760d241f8818d056a0564553882b1da12b0e0058009000e2694570892c80c301842ed8ac29ad72f0c1f84ac380c231440058009000e0bdc01280290f8a1f04375871b0e461c8438a890f044e02244c381a50c5215b42b8843b08ce120412b8d6b11d501860058009000e018456187c50f821c8c3908715011212dc0d085ad11b12b0e4bd8c51004e00940038df91586258c09a85fd02612b0e0058009000e269449682f701ea2b0a7a5c00b0012001c7eb4c51861625bc0058009000e0ef41e989930f861f1439187211fae02224d2c9a512d631444e6830b00be01741dc4c519e9615f46284fc98cda19cc38f822099f318841088e3110ee21ec5ea8853115e2bd4322823908f6195c36082d50a1a33e2628cfe10f1e26944b5830b12de002c004800706aa3f247a5800b179a19e46284fe1934a25ac185896f0016002400387950fa23f2600c8fc3872e33ca7ccc6250c4e2b525b9c1ef16e53e1e17182111f0e195a5b9c427164e0c8c3ba8b72965b0d5c3cc423385c608ca4d2c2f70016002400389a5165a249c345867f0d0a23ac48780190da23e62596cb2d001600240038f7f8fa22ac400c4b2d965a1e641d38f4b1f8625dc21389a505ee002c00480071fa200643688f7f0d0223ac0f78d719ae239ca7bfc00b0012001c00c8f4b1f8625dc213846d134a243c3488d3706ae23d44918b7b018e3f9a70ac6c1155d314670a856d0ad2314404284669c2b002c0038e150bba119c628856e965b15f47a54b2b9a6e243a4d2cf4b1f8625dc17b802b004a002c0048007134a160424b879b0876116c4878621165a031c4b1835711d607bc1d3821116560c7a596c621001600240038f7f165a23aa7bfcf4b0016002400383571f9216bc46c85d10b4e3e0c5ec49a59e963f0c4bb8973084e2694437887115da2dec7bf8fe112ce3f9c2be879a9fcf3d2c7e189770016002400383570a8216bc46c85d10b4e15f47c1856c9fc33d2c7e1897712e6109c0f786491fbb1dd429f4f7f92e626944378aed1e963f0c4bb842705ee25744aa800b0012006c00380c7018203244b185850f360d5c47583a71f9239cc58585b10dba34e63128627159926967a58fc312ee0bdc0058009000e34e406389630b0a1e6c1ab88eb074e269269cc2f71a713d2e17b800b0012001c4bd8fdd12ee3dfc4928f4b12463f844c587d11fce1e542c98973084e3fa61d38fac9fcf031c0058009000e19e43428687121e25cc47581ef0646111401f80c70a4e21bc4348871115e301c5bd8bd108f2317c29e8c450a1a171c2d781ad1fcb18643c686149fc31b443d18007001600247bf8fd9874e24927a5c009000e002c7bf89251fba25dc17b8027004a01842cb83a71e961e547e880191fc206b40998df9021a186c04281a50a4a1f1433f8fd913253f867f08009000e002c7bf8925074e0d5c47582f705c60fdc7f1c88d10da26927a5c009000e002c7bf89251fc20e9c1ab88eb0f9a1f444c9801907921b447a54fe18b2e3f7e0038027004a04e47e7c135036e04327bfcf7f1f9e258a7bfc97b061625bc7ee8977000e002400582f700be017407a8f7f0f9a1f444c983b900320f4c1cb89cd06920d4c43c88eb111a3c627eec5891afd3dfe17b897b01ea0c2c4b78fdd077e0d2443e889510ee2dbc43f83530a4e1dec2af843b1fbe1e540058009000e3dfc31089270cfe260a7efc00b0012001c475897b0efa1e4c2c9897307d6188c4c189290cda19cc39482209fbb25ec17b87970f3216242c9897712e6149c7ef88c51eff149c4ae89550016002400d8007084e3f744c186810cf223ac00c86d117da18943138f7f0c9a07b429f8cc3018a02f42d88acc9fbf03d4185896f05ee2b046038349196e0ef41e985c70f8a264a7bfc52701ea25744aa801b11da23d45608c0716f60d247bd8cb718fe14fc7bf80bd0fb13f7631084451fb7218444a8c7e9fb3109448748cb8a4e031c4658cb69e9707bc1718f4b111a0fba7ebc5eb11b13f5670287a09cbb196c0798e5c9fa71b4400c4fd18016002400386790d0e1a1448788eb1d6625ca7e7c05f00ba0c2c1aa83b913993f362148fcb88422b327e4c00b0012001c5d488e70616316c4924fc78a0216aa7e2c1a107c13f0e2bb8d7e9f83066c3e24fbf8ae6152a657c1f1195d3ef6108862b069603e43ee4fbb80ca018c3734fb9871e0cea7dbc55f1a52196a1f5c21101ea111401f8c7f11ae236c429882710fe08e408e83eb06993ed6342849a9f67111c2248aa89f6321fc3bd4faf829216aa7d6c527018e233429f4fab8a4612627d4c40b08d53e9e27784a096d70be45b5831e9f4b03d450c4fa391f6195a572cae510ed3e861df8a549f3f0be469c4f9d870e0a541c64f9b85f23e661d38d789f2f28bc1cb89969b8b37143a14f95832e1852158c2b1038a097a7c9c61f1ed619127c5c6d105c6252c48d8f8b0e913e4631186ef0c8a1fac7c7cbd5122d3e361a48f7b078e20227c5c6d10f460ea41d587a11f13130c2da4f378f461e841d583a90986)))) (q (q (ReplayFast.packedGroup 6 0x25dc29382f9062e017c02e83c907760e945dd8d930c5e10f41a3462f92ba25541d3801b10ee2f745a48892887b002c00480070056258c2a98fdf06ae23ac108820912ba25541e483a51776364c03a8911154e1ec41d382f9004e009400d83491efe03e409987d9035a0fc4446862f15621c321d2c3a707920be44a4894f10da21e43f9831f068e08ac60c41eb80160024003802b12c607942a985971fbe0d5c47582f9078a0b5c106834710f2223460c41e59da225dc015896305f2002c0048007125a378c2ca89730f1224c4497893b17ba2b043f983a5190207941e28dbf07ea06cc41988350ff610f20f2c2f91da225dc0058009000e24b401589631bc616543c4893117ba0e944978c07126e22bc4b9852712ba25540f287f9154e11042ad855f09d203e423984790846106c02081eb074e0c7a0f5c95d12aa006c0f58eba83cb0be4768897700160024003892d0056258c6f185950f1224c45ee83a5125e301c49b88af12e6149c4ae8955003610f43fb87fb101211042ad855f09d203e42398423083620043ec83a303ca0c7a1d2c3a51cf910f63c4893116de0e9c3c48931126e2f744578321063e03044ae8955003610f43ec81e103ca010476b443d92ba006c20d843d198611cc23b84c3200e010276bcad91eca3b5a6f1c00b0012001c6f1892c99130efc64440898596022439582769bc71e1c49d87f3125e2b040158963062e017c02e8027004a0eec1d38f7f1bc604ca7bfc55305f201840058009000e03ac086819f069206941df838711cd378e015896300c2017c02e800b0012001c0d681b707e20ef41df83c911ce264c1c3838502aa17543e487c50596183c13b8de3011117f6340879a8057001c004800b05f200ac49685fd12ee321e1d38eb69657389404482cb071900ae595897b01ea0be41d3802b0b12164c4bb8973018e149c7d6832110d221c46038bd1190d00ae003800900160e9c595897b05f2009c01585af119a402c49a4c738d0e0d62466c0c7119a31ca015c3a7165625ec07a82f90056009c2a88977018e232c19085c710d221c45608bd1069204641e481ad13261f3430b4b2b8afa35fc4bb80c705f20e9c190857d1afe25dc087800b0012001c4378aed1efe0e9c17c83170016002400387990f2a0d647e8868b0d0200645958972a0173d6446c481d823620741a54fa384223e8a804c2210ced401e0f58ad8a00b1c14404500389fe19da800c3db06923ffe0c887b29ffb1b6c7398ffb898e1e827fcc3db01e20d2265fc787197e157a7fbc5b10f413fd61fe849e9fe721fc1a54ff195820d2a7f7c5eb0b493fae615833a9fb31bec2e487b49f0b0fd40af83ee9ecb13042618cc282bb3d2c1f8816102ba32ca7a5c16702c632ca6a8c2db1b9a1d12030c007001600246a888e7061624940308aae9e870f6c5534d178b92345a713c5d50f89354603089a5872e1e8a4b7c39d0f45259e5ec88d88bfb002c00480070056009c2fe854e8dcb03041904061801600240038fd300c200ac013800b0012001c37289351afe181c2a746e592ce354449d87f3125e2b045af893111062f7437289930016002400382f712ba255400d896f11ce0c2c49283a718b62abc1e48349068e0c7c1f881610b621ec45dd818305720a34563496f92ba255400d83c3072e2acc5d48edd17760da41b383f102c216c456c8f6492cf35444978b5f0dca304c4c9493387b237343d846e58f9e0182329c2710d7101860308993000e002400589330f861f040d4877d0ca617a40448d83059225bc1cb87a30dca389a329c0070012002c46c406180c2002c00480071aa224bc5608b5f126e22bc4988bd505ee25744aa802b004e259c1e48349068e194c185896f18262acc5dd81911b9a2a9c3f48913134a24d46b2854e934b2b046e683470e7e255400580090036001c4d288eb042208243868ea11e8526964ae89550016002400d80070cfa0d44487892304263a847c24653926601840058009000e2694492835b1da20944344867d12ee25cc48784270c421914360876f0a1a11cc3298f4a92cf002c003800912661df40308d51125e2b047f5866f121e24ec3f98b5f05ee009401483c906920d1c108821512ce095416a83f507de3fbc1a88fd89fdf060c1e4800b0012001c4ae8955124603d47f6cc1317761f827f5c2f7040e261e1e483469267002c0048007134a24b43c2898713261bac4994f4b88762b045af800b0012001c17b83c906921ed407585c70ab215c449e49878dd6002c0048007134a24b417b895d12aa006c38d87230e421c544878089130e18a40bf8785126e24bc57a8ac10cae195421d8f4b0f8a0ef40d285711b4e08541a4897b01f23eca7f3c53311253f8629c83229faf1c4c75445fd8b6e2362030c00b0012001c03089250bfa24d4768c02b004e354c2a74d518016002400389a518a31e0c49645fd801600240038061124a0e9c2fe4ac383de324a4e6c1a903460e222fec009000e002c0308925134a24b417b85fd1d6e248a2fec009000e002c03089251586264c4e685fd0afe24f22fec9cd0016002400389a5125a0bdc01380250f0e24bc49d8ac1180e1fcc2fe813101d63a0c2e387c5077a0d222fec1ad07e20ef42fe87c4939b001c0138025027204d40cc810d05ee2f3c1de89cc9587002c0048007134a24b417b8eb712c6) (q (ReplayFast.packedGroup 6 0x6e0e381bf063d002e15583ee80132b6c2af4007801600240038973125a2cac4c5843d005625ac01280290f0e24bc49d8ac10fe639f41f782d512be249c7b7897b00361a2475d825b040e0d44628401b887a002c004800712e624b402e878712761fcc73e83f112be249c7b7897b125e2b0478383ef13060a24603893116de23ac01382d712ee338c00d859512c5006e293843d12ba255400d80f5035e32dc1a6855f09e208244048e3b1d493dbe2bd805c9e0f10f40058009000e0174182834901da03e44b185831279338e0058009000e25cc496805d0f0e24ec3f9893116de10f40ae857b12790186182852b1125009e4b9805d005625ac03080270052163c6714ebb804a00a4344825492bf39f43d1800b0012001c4b9892d087a1e1c49d87f31cfa0fc41f7892f158224dc457893117aa00ac4ae895500360a244af81610996200463c883f1d760d341a381830eee0c1418187dd083a19240f9823105ae11ec23b84e710113aee4ae895f0996006c21e800b0012001c4b9892d0f0e24ec3f98e7d07de0a241f8816115b223044328937115e2cac1558ebb05ca25dc11784271daf11ec768c47709ce145275dc95d00363aec56c886500c2009c014802b12d60ce4595897300ba0aac17282290b160d7a75dc05d0362162c4b14e7d805625ac030802700523ee2712c09f159937e62ea85a69aff109c7ee8c709327081c1a6443d805625ac030802700523ee4679898b0792264c3e7843c92e7002c0048007005625ac0308027005225cc00c833b071e33ca4b9cd7f1326002c003800900ba37e471283c90016001c004802b12d60184013802906720d54491835311d601743c8895d12aa006c07a85c90b9616242c9897712e600fc2138c77069a0d24104820d060a20343ee8ca51e0e3de2712c00b000e0024015896b00c2009c014833906aa248c02e8c13129223542be858912f63d4c4bb4d7f8016001c004805d1afe37e62be893c9aff002c00380091afe243c015896b00c2009c014833906aa248c1a988eb00ba16242c9897712e636fe29383ea9aff002c0038009005625ac030802700520ce41aa892306a623ac02e87930f221c6c6bf897b01ea36fc2c4859312ee25cc2138c77069a081c33a84650bbe1f0263bc03f10ee21ec43e8b6f115e2f4444a8cc31cee047474185af0a1a06b463b47e590f223543f24dbf877a2e7a6bfc57d00b9263e3e58be280bb001c004800b005625ac030802700520cec1c7805d03cb33cc00c405d805625ac030802700520cec1c787a5005625ac030802700520cec1c783391afe264c1e480070012002c0f285af11b236fc4c7835306aa1f445f188eb1246243c108805d0b8e1744609897b129203d443c834c80bb002c00380090602239c02e86170376378e0a785a69b7f16bc7b789770b6216cc6bf8993079225744aa801b0f0a24bc49d8b5f0fe61e8c3d88bbb0f660fc41f782af030e0a245634d7f800e0024005802b12d6079418088e70eee01744af85af11b217546df838f1bc624b43c2893712762bd43f98d7f077a0cfc595898b0f9e2e7c3e380cf121d378e3e68c250f8a185c1ef81ba9aff17546bf4dbf805625ac030802700520cea6bfc7a307e21b440d6898b0f9e185a628c923169303d41a6495f805625ac030802700523faa0f2c1e50792264c003800b0012257c3e7801916571b444c1c02b12d60184013802912cf324419d495f83ca0f2421e8992908f16bc30941e5805625ac030802700160024003802912be21dc43d887910fe2f545b78af5111a24ec3c2898f06720cec1a98355071e23ac49183f107de0b5c17182dd035e06c44c588470fa22f8c487862103ca25744aa801b0cb6195c2798aa715b210a45a7864503c6132c750853a92bf002c004800712ce22345e38c51069203ac015896b00c2009c0058009000e00a419c8355124603d44af4967869203ac015896b00c2009c012800b0012001c014833b071e0fc40d68133124603d4003800b0012257e4b3893c908f00ac4b58061004e002c004800700520ce419d8353071e23ac1f7821105c6260c4c585798fa22f8a1d1c3dd07090a161d18285063d07966bf8934811315e42a6405f89e21952015c05f00ba0c5c1dd88471326001c005800903ca24f42ed802b12c62cac4af806100be002c0048007077a0efc473838501121f22595c57f004e00940db81030265257e003800b0012079449e88471326176c01589630afe0be44af88d917b215a40758103069221fc49d8b2b0f822c3c5e74b2b8016002400389118f9a3142423c0070012002c1d3802b12c6079449e857f05f225744aa8027004a0f24423834901d604cc0d683f1111a22244368b5f06421ec45dd9001013e03f2423c3a712ba255400d887710f22f744468949155e316c18f8c1907e21ecc3d88bbb051a132c0b082af030e2b1a41ac847042d18be16883e6887b018402e800b0012001c1de83bf0f8a1f0c47385df0bc2175459541eb84e20f741c641e583ca07ac4c987cd062e017c02e83bb087a018402e800b0012001c1de83bf11ce1f141c385d51c4910f61d381e503d6264c3e6800b0012001c01589630aa6165c7ef835711d60be40138025087a0fc40d681331bf2316c2d78616887b0e9c7f141eb83d6002c00480070056258c0f285530b2e3f7c1ab88eb1da2) (ReplayFast.packedGroup 6 0x16402b807b00b627948418bf303fe2b225f9c83b0fde1df403c807700b2015c03d889f03be2b2619d90810771227e33589fd0f0624dc57a893117aa187c04d8099012a2edc6498b2713f21b044f08689092a33043b6483b8fde01e403b807b015a4192405cbdd075e373c19347f193da153c05685a6817f19ac4fe861f13ea02fc3638c928fdf318c50085c70fea19ac66747db8ba227b2353c0d90a9d19ae335858910761fbc4fc866b0136025402d89e521061a9c4f085810d0a1fc2353c7ef13f21a9c34389d50cd61e34213883b13e2187c04d80990fb61dbc360864511ea22c42be859713d231444e847db8d4e19ac3c6883b13e2187c3758ad10136025c2be861913d2171c2938e4c8d4f1fbc4fc866b0136026440589e90fb6227c35387d10ee5227e04d80990fa21dc241dc7ef13f219ac568861f00f6016c31986350cf227d405f889f107612dc3638a010dd6191c4768b5f18d61eba41dc09b0132016402d883a8fdf1fbc4f8842514022b4403c807700f641ac66247f18fe2104c24a47ef8fde2764335877d00b218cc31b89f51592328480b480b8afa19aa3f7c66b0c3e1fbc5f98633101627c42c0857713c234dc4f24bf393ea02fc686480b93e21fbc335863917e6278469b880a97e727c4335858d0fe21a2c4ea86d119b91fbe3358c950cd61fbc2cb89d08fdf016c568866b0fde2fcc4f2842711ea2dec063853f0a4e32725f9c58d20fa153a3f7c8f516f619ac2c48057062e1fbc4f080b913ca03a42138585190614fa3f7c5990b1a03a2335cad10136026404a807900ee016403d805b17e627942a3854b081e02e46a189f90866421431986370fde19fc4fa80d909323b54101866b20e609544ea8d1903de305a842cad117e627942a3840f1a8627e42a5807900ee01ec842863b117603645588ed4a10b350c4fc89f100b62b445f989e50a8e103c219841913ea1b0c3768c9917aa245c55887eb13b22efc4ea4d438fa202ca5f9c0b317e61f444fc4bf381661b445f989e10c3e109c32288ed16be2b4404d80970c2a1f342e38d43140141ae3e6842514012fce02d8531210602cc5688bf30f9a28025f9d06b17e62bd44a58d42a107103c21b4bf38136025424d84930cc210ec5f989f09a87350c3d7508195de27b283fc1510b5541f62078432a0f72f544695023881e408a83ccad1198941de1808eb49e9327a42ed8f48a0eb224c43b8aeaa0e7016431b863300f209dc3f7877d071e01e403b807b073a27741c5815113d941c637587250e8a1b144fa506fa0da280404d809700f201dc03d8ad10c2a17544f642d9860608244c342bd87b21bf416c820d057941b65688ae120d7026c04b85c70c2941a609b813901560432833c2b70f6141962d389eca0c7037c2a550618c921ddc191505f89323ea424d505d8d861a7a791caa31e45416e00a80e49dcf0efc18089a11dce0d9a82cc2730d79414e19c833502ee414a82bc30b066a41561d883b300d1414e1518068a0a31fa44894add8c761aa41508add1b31413e1ee872d0f914136138838505a21ae2825c2ad1e8d41263408b6c9e671e843d286d7074231e272ecb29180e3ccc2ad85610e121dd4296852f1cb93cce5948c071e65411e1a983550091411618d863f11252b3620d8539064e0c8414681c305fe2b326e3c2e31b8d410e2bb8546a083137c0bd8068a07f05a40a9503d91e221b47378648a077148c2c38612a07319f481bc21d0cdd32a636d8ca8a06b1ec45dd802b055e2a9a70cc30f0c660c344e4830b1c32134c208866d0cee088433e86e8a067008c010864ca063018418187dc986f0f4c55983470dd630da7e3cfc70b4d40be4e8800f00220034491502d85f20d1a815ca33147e28dc2228d2b0dda28f2814cf2b068e0d2410880f51421409e50d8a3b147e265c5184f2b94ee3cac5244f5185c22b1a003c0071ea13dd60038f749cf7001c73d4e1d800e3872715c0071c5501fe003807e937b001c4de407d800e01f201cc0070071020600380808077001c01d4e17800e385a01ec0070079272600389c89b33001c6cc4dd1800e37426c6c0071b192c260038b0880d3001c0344adf800e2b7a662c9ed0136025c6625025957637aa811c4dd086540865ab8c8aa03f001c2bb8e16a03b05b40a95019800e40625c4c2f917113df62748f7ca0372d2c64650198dd61bd44e4890ea02f0cdc19d835303fd40563198676922b10a42108914a02706ec30c46718c661c4c3385011967e111c250880ea01f157c278855c9fc72c944ab8fe2a01b03cc2ae900b830e0462803c1ad0c313fae0f68fe383c62b327efc5270a7e07bc7ee842106460c9c3bb82ff1e96191c3ee828f10013f760f482fd06453f4607a81189f731a1471d4f7f8b2635f27b7c5271e0f031c5bb4ed18c02124a75dc6330e52194a752c7250f8539f601f8ed11ced1d3e3a7861896ef109c5bb897a9c77164c3ca4d7988ce15c2671c11d045e0fd2628c44516e7109c7774b2b87220bec6bc4adb8e2a1f0a061c3af01860c9a4c5c5c917fd260e212801892f707bc5b98777164d25de37f87b092e70b543b6496b883a1894324496391ca14524afc5890f9a1e624aec3cd158d2556293855e887b169428486b680bb1cac2f487c8805706140c387b280530b0c17840278f921d4c3e24025883614fa005c2b70015))) (q (ReplayFast.packedGroup 6 0x162430a8c7b0be23d642a3877f015e36ec64e4c7b812e2b4404d861500b2174402dc77f15a200144f2805900f6016c6f683130a8e36ec45d4c63954e305e4ca895b01ea3de41a48303060a1f62566c73b0d7102ce04d809715a2186460b85d5140200144f280b30b1231ec4fe413f8b6a059404fc1611fa102563d9818f0ab9001609f809f0afe16544f489e10a4e0254498859b16de108c002459b875602662d987a4800b025449d87f3027e027c2bf89e90a4e0014500892f17662d7c04c810f132a022c4ad8acd0aaa1f9c56c8809106e166c618c1b318621ec204ac095199d15561d48554959b04fc04a89fd0132043c045895b106231e40d983a90f0e1e8c49d82890fe60fda211c5b1084614ea04fc0051402025483689fc812b001450083c9012902660028a01079a02544fe80991769025604b813f0b2e0254298800514022b4404d86150b8e2b341aa813701d61ecc4a488d5013e3a42566c07900ee01ec76a8acd06ae2754630c3a518252b3604b809500ae04e409b80ab01cd027e04b8ad1013604fc2cb8c610c2902660028a01027e172c4f4857f20d9001609f810f00b2026c04b8acd0f9e1f344fc89fd1d3a149c04c85af0b6616c463186150f0624c449b892f12762f5448d8ac1180e1fcc00289f1013e3a0c2af900f0876348c0c989931a3619da691c7ab1a46173c83888df0f920ef472e409f959a04fc74e87cd13fa1f3c4fc809918c61e0c49d87f3125e301c2d885b30a4e043c045895b013e1bac65987c9077a03ec6918cdd0fce3ade41b8eb183660fd272ec08b12b620c463c81b307520fca691c9950116256c16dc2db1ea1027e00289f1159a04fc74e87cd13fa1f3c4fc8097013216bc04d8c630c2a16544f0878312761fcc4978c07126e22bc48d85b10b66149c3d5810f0116256c6608c7910021f9c46f87fb106e027c2ad844101f6265404581b310120b6c83887450f921e7c686c3bd07e5027e0c885590b9e143c23c8d6100810016566813f1d3a1f344fe87cf13f2025c04c85af0136318c30a859513c21e0c4978c07126e2bd4457893116de149c3d5899512b6111462f855f0322348c32a8e5d0c5a18ac29f8473013e13a40028d0c9cbb11143c1893715ea24bc60385270abe16c42d989950116256c20d80f91b4e2b5466e8c789a4726540458cb30df2348a04ccacd0f9a27f4837813f1d3a39742ca80989d3b27a42bf8e4c9cbb2b343e689fd1cb7149c5c14e4d8136025c4f48ad10bb61852632c7f71dc12b365668f49027e02cc2cb89fd0b2a27842938d1c959b026c04b8c64827f2b34500813f00f201dc03d90789b63111472e88a8959b2b3409f809b012e2b4430c89d10a4e01ec03b80791b6237766718ed49b63171c4e88d4113ba0f0c6d887b29a830164669413f959a274402c813f13fa1f343e88a0113f2338c4ec8cf3072e334c4ee4ce3818e0e9c17c8ae518f904fe09f85b10b662b3429389d1132a022c4ad8787126224bc49c893b16be2b046038bd10fe603d465b855f201e35041d4805518f220044748f8d0eee40c42238ce300e20f142e7834d05721ec2671c08b132a256c63c8f8d060620144248ad91bbe2a9c1a681af19c6085a6e7c5130e91350e37e8ddc9a831e1c4978c0701ea403c65b87a30f0e24ec3f9892f16be022c4ad8d410512015456c88e91a86173c0d783c71ad5350e4ca808b079240d41f84d41932a022c1f783c507920f1c691c7e91a1b23a42e74cdd87523cc2662c0f30b961572660c6d90f460a1c3a24cb389ea3ac25d9cc0716be2eca2cdc99501160f2c7a14195877a2baa09fcacd0a4e27442a985310116256c60189f90fa21f3c4fe8a0120da1e242cd8ae9126224bc49d80bd018a2dbc5af853b0f4a1e845d484c9051e1f9c56c882d027e065465989f10cf6348a659c9950116262c5538ca187961c2c3d8419581e6172c01583cd03292f7e01f8bde959b026c04b807900ee01ec4f48ad1159a27f42be87da959b2b444f4809b012e01e403b807b194227844e8807700f201ec4f48c6113da2b4402c85a7159a27643bf830b1a812b363c3893117ba2dbc4ca808b12b60e9c44f8c5b155e108c2d98acc994315ec3ed4c9d862222ea64ac3a907dd320e27484f50e8531f61e48aea98d712cc2d24c1780f201dc03d89ec8fb71f6c30a4c098d86324a564c3010ff9227e75b80c7181120ee20984668fe3104c23547ef85120fba335c1af07e102fe0a8838a80b32b4402c4099884e278202cc7ef012e026c30a87ef0cd627f403c807700b201ec05f86330c7618e44f888bb0f0602744988bdd10763b5410180990fe227945f9889f13d22b244e880c713da2bbc4ee82fb1cb52b262c181011af1227e33589fd0f0624c443a8bdd16de2b24063889e97e716c436d87a0913f19ac4fe878312622dbc5ee887515920324293893710a62654045895b17e6109c2108915113e3a744ea4bf397aa187c32290450c912b2629389950116256c7ee8cb30a7e16cc2d88fca8fe301ec03c807710763b5402c80bf0c76080c04c863911761fbc3f840998cd627f405f863313e21e0c49b8af512622f5430f809b0132025402d841920fa191432484890d821b440f789f913aa31f43b6483b817e18e431d88bb00b620ec564854f0b0e41f2564c6390c7622ec31989f110761fbc3be807900ee) (q (ReplayFast.packedGroup 6 0x4346002800f001a004447350cf8d6e1aec31d90cd859209d2694c4451bd634a42b04eed8efa069c77650cb89fe104425a44af802e12bc13b50c9800a12ac03485bb218f050c2d350c58d0219ba59cc6831671430e18983111249430639887c8a0df067c837417182e206ea85fc6c5147942f60d490b2a177109c23950b98c46325c3638ce90c8e32a40b3828b0b6942de0a4838aa16b1bfc51e50b38342169a3efc7df019542c60238252a15f1be47d950ad81f632fa170c3a905c20fba3d4c93b0fe60eac02c87a8a15731e44008809107e254c6a84ef792761fcc4978ac11262220c1cb8301175226941cf8e3106d20d9c265815b0d8a31e400581c51ded42a639087c0a14f041403e50a5834a02da851c6c10a1a1da23edc7db049f00141278048869f0f4c180834e81ff03fc03e503f833e02c481f50a18a4a184a84fc425147d42763b5909b85220bba84cc4251475425e10d8256a12b15f42b45093884e2f5a0e4c1c904c1424663c885904bd158e2e587b3031e158a847c6ff17ad423637f8078a117109c844c44517ad31562938c54a10f0c04518508589a212da840ca51143a2804526507983de2872813ca31072e409a839c5ad0b4a05bc0a950718da22942837c0b102a540e600287c520721f02836ca3f146a28ec69b8a329eeb00140068f74a0d71884322506584da0e1282ec177077541662f690518e561f02822c2d10e6d2b965728aea974f2e9c4e05039834a2c3a818c7cd0f81405e1678e7b800a39ea80ac6c70da229e438a8a7a986f0c0461b4f918d863e42465c2f91195326634b8c98995f1b2c6574735800a05ac03447338e66021c39a4ff38eee40c27f5c0211fd5245601089149f6700d47d94dbb881e36ea730c9811cc13f46311905c9c37142470d48258c5220927e5c71f20713df60498f7c9c3f18dc70f4fa98c764162141c7252029072e14181ca9d3f0b1c74f405789fe015a7c1c0b11f053e063198f809ea30014007800d0022243a620cc411e9300140068011001e27225f2c00517c939ee0078e7a9e87209c4674f3186023ce278cc3d31c613c4e188877e9dc302ec1914e9d9ade1692748c1cd0ce5397600980e29c9b0e5c78c4dc981be0d4419c4d418b22348e1ab879a9a370c4c3bf4d01879240b20eac1d5044132764fc822098f73fcc4814c759236359a631c1d5044d305e0e781fe981309cc35c4b9181be0cea5bcc58f0a95250e5b78bd512852b461a8858f01be376a500c6d11f350ab61f883f7055a0b924fec6c71a1127e60ea877e93eb0be41a549f186162b8a4f4c627037e191a4f2d0510e212786361874493bb188c60449d98e161ec415b80b293ab24c43108bd50c8927465c8834a932b0be4575495b802a038a4a1cdc90a7522ee29389208fb73ed47d48498832b0a1c17240b38c42195a04dc6c70c46325c3238097871e077c19a408b839a07fa03dc6d518f101e61e4862104222cec32b40778dde016e4a187ea80af104423340058136025c045895b000a279456880b300ae27842c386150b8e016c4fe87cd0fa228044fc8c131f1627545588bbf13b1016e00289e500ae27842c3906e80b305841f8405780b227f402b89dd00b62f0c716405b80ae277418083bf00b227f41cb808b12b6016c4f487a30f0e0a24498892f11062b045d4836915d6132c0ad87e7106e35ac0c081b280b72b4400289e50136025c03c807700f615cc3ed405980ae27741cb80b315a200144f2809b012e16243e686151402171c1e1805913d2410c20c8e03060225244a7886d10f222b43f98c6306920fc4075811316f1016602b89dd01661f3450083c3012e2b4404d800513ca162430a85c70f66252443c886d00f601dc2a985f11eb202e41cb8079060201641908ed480b3340463e89d080af00144f280570b16274405985fb132a28043e689fd1a461e0c4978c07158224dc57a893117aa22ec02c877f05ee06543e480f51b3a346c4f84057932a280405987cd13fa1f3c56880590136025c30a80570f72175402d89f4932b025c568809b000a27944ca89fd0b1218542e388bb00b231d460b89e90f5e252443c8c7b0efd305e04b8ad1013600144f2899513fa162430a85c7117601e403b807b1af602e43d7894910da350460b4c7580f601e403b800513ca27446808ed501661f4455889f898c701ec03c8077000a27944e88d011daa2b444f48d7b05f236f260bcf9f1da9265669888bb816622ec4fa899513fa1f343e88c74932b22ec4fa899500af025c568809b0c2a02cc02c807700ae41b450087cf0f7a17544fc86c5155e1e8c4ec838f06162dc464e4995917627d40598059132a28043e789f90d8a2abc66989d8932b00144f2858b13a215cc4f48787125e301c5608b5f117627d43838705132a022c1e48d9318c522ee45d80b30fa227f43e78a01000a279460b89e90ae641b26f6c90b18f132760aa8386982f02cc45d87cf14021f444fe800513ca2654045906d0b1627443c3892f16be2b0460383c91b2603d45dd8c17069a0ae45534c7b85ee31f245dc6eb016631ec50087cd13fa1e0c64e893117ba22ea691c00513ca27a42b98e4c999f05942da4c9d80b21dfa45dcad1000a279402c807900ee01ec17b830b06220c4c76a88bb074e36ec789832098f71bac0598ad1000a279402c809b012e01dc03d87ab0fa6) (ReplayFast.packedGroup 6 0x159423251dda3ba477e31d91c8a3bb020c6f88017002645540a991b500ca476e8d98432a3b30c4416691d384da07728e8c3dd07be003a6f8cdf11dca005c1de8419076e10d47d485a50352003c5f283dd23a2474c345868523af171c8eacd73239a1ecc4a488f11c0a19128e9c1a9001e0f741de8fa92386171c8cfcbb5233d474613685c7062219ec33f86370d0607740ef91d10f6625245e38783153228b47c88a94a3a32a5c8bf8a9ca39f31746a55185a30a2a328e6ca2f15222a5c54d8e0d042223b45948ad6a3971e1452951c985a20b2435c4df1802e10dc1db80651be1471e52a91c59f862a6a8e1d1a3153947064768aed16be24dc3d991bf8f0a2a728dec30117d937c66f891bb835206842d44df1802637c28dcca55149a46de2128a50a36b05ac0a947d794fe2a443eb8a64a36712242a54c0f85f6303a8d8ca3b146e28f46f58a3293f327e433b4ee59dca46be043808507c146b63148656a35729bc2938a7aa35329242938a46a307122423e8568a2e717a42d44ee5a2e6005c77286850866133c8c151a794ca28bc54b8a7f152228642228c99042203d487b88eca34b23c48cecd732333192464c8a3d03de28a2772c5d31dc9464e3c18c9b15293b968b98fc706e646740a4837f002e004c1de84190b4a128c25884f7086601a4244867b0d12184c77281df03f235cc8cc9192a3472a54547897717fa32628d0ca9d233f1e0c57e8e0ca33335cc8cc8b591d8b3b1454a519d802e17a455a84a309ee10cc244919b8f9e184a8c1cab52305465e8cb8a42a3332fec3d85197953a28bc8cac1ef16b1464e54e8a2f1c262b0c521519184223492886c3532219463e4a4918d91e219128c5c3530669423e7028a9b151a2a4c53d9187211d46265178a911402290a8c3ca8d088a29828c2cf91151545ce8b99183810e02141f35181866a0cec1a880e4a2ff188c5ac517d94f6322c53c51738bd245cc18880131f8e0dfc1b981490b4a1dfc251850303a241f43e0868b1dc945ee1db85a4a2f30be456251779c0a2aba8bac87712621e0c50b899514f945ce2f485a50bd20c440428017094612c427b83b70866161c7ac877f0c2a05c406f91731c0a2d0c5768f92a2e729045588a98a033406437a86ef1f02243a8b8c07f00fa020476387ab0e7e1ce423686eb0b6e1e0c4978b5f0f5e171c2d284ab0a4a1f4c309516f8e8a1d0c3d187a10a22059c14385b4a2db16dc2c385231eb205c430a516b91220d1a8b4c30b0d721b7c6e890b7a0aa42da8b3c1a5033e0e328b2c2cd07cd458e0cf80b1021945863118beca2bf111429384731162218211bc1ef046d2aee55d80b287a30c4c1c643cf879e0f44553515d920a23ea8adc20f0e06195a899c00f2265456626a84db0c39455e3688c92a2ab3f1c8a9cd6f0b553d9e7b3854ea2a3330c53a509783ee425a621c5231885453e1848920a29b1df419c514b83f60cf28a4c0df0111451e3628aaea28b0e746e1514390ce0ab28a0c54d1bd2038a89fc5fb0bee151a89ec4b30d6d44ee230803ca26b0e9c1f85131a26244d289cc4610ced44de161876ea26b06a428482d122670034008892aa26314240d482d1001d44be40a82dd047544b639487271ee944ae38e871f1ee944a63b88769053a0bba893c83f1001449625990d2a2470e5c6e1512188c2118c006803ca23f05cc0dd511d80220034007893ca23744047a486610ae13a3e5d483690b5e3a3a12bc25904ae0a6417851198c6e18d401c4bd3807e1e2c5e9811a968b00fc5a2511789f2119288ac58b21b6152a864c5d72191444e175876ca2230c3c186892a91e7149c47950058e0e4012887c527197d3b96043808500d205542588c1905e61b8c1524c198eca1d6415246518b4e16940a484ab00d1006e1e486510c56006a144c3a7111a252460c83f1155e316c144903502c23b92712c3ef17c20c7a00dc3a705f21ec44a4894f10da21e43f983470692316c55782850642006c0b284cb1c49346668c8b691381349637f8d250fa944360fb83349c8f19bc723867286cb25244a38905105e0d94350426f84de003a885c7310f8544263b18616a20f0cd4670833a98a71ec45dd8c528fdf0a3c3f7510584ce0e12866c37f2199440e38b871900192de65bc86390c7623aa5bcc6b70d7a0b2c38b8ec895bb034c5bc4005800a2b72820c0052081411e0029046a0a700148295057800a415a003c005000d38760028e1c9c570014715400f800a003a006c0050019004600280109b3300146cc4dd1800a374258dc00516352c260028b0880930014024404b800a012a587c005161d01a6002806895bf001456f5101800a39ec0068011001e00f433a50ff800a16fc2de80689977188c65d50fd8c6e18d449650fb85420cea763c00500223b1a6bbc0050bd217ac6bb50f987922a6a085c567021543de5948ac1193e1ddc1a550f587920d2226bc6170c36135c2924bcd8fa22f3282ac00520a943ce15182a1067943c631a863711d543be3c38ef7877e3bda3a7c74d0e9d3b2600280111d9143b628190eb8b5a2d4c2d290e982de41ba873c56d21cb02ac08350e387ba0e1416587c89ba706a46e950e18efa19cc6fb90df859e088278acf150abd43762a5854f0b0e10ca86dc0050b82170c03450d99fe6200286bcc5d016543562de85aaa1a71af435b82cb04e9))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2421951bb835246ea92fc77f06260c4470b5179951645e4514525d8622080292dc5e524ae2c3c3e05255922216dc92a52598f0624c45ea919ca4af17942b44add86162b7292acc491221494e8e4826b0d721af4258873aa49b316c926437ba28e29021b8c37b06e20a92912d22514fd2be600a84b315f149462dd8068a4872ea4921524f861a0c3c70b524b94da492c539524d947e315c51e524b92ee29aa924ca4901ea281a923d1b1147d491616887c0a487291c8d48b82a483077403f5235948e29cc1cc8a349f2714240084f239e4624447c9859d246a06a41f04f93922216dc7c9523f96e248f66ff807ca47716dc21b52399752294a89bc2d1226d48de2b5906f0b593c8e48885b71e4535de6bb91f58022003c006892923db1b1c5ab8e06a37702140d08d6f0b5946166018a98a26323d45768b7b126e1e0c5388cc314f93c8e48884db0872420c62491dd1dca0edc20c8f23226216bc8ba86851fa945ee8c28a26a2eb171c1de9192a26324447c9c3b71892005457ccaf90b593c8e00a8af90b5a06a43de87bf0bca17a45f280110cee0b0c6b9876f1c0a47d26f8c52723792be60b781a102a52b7682a833a92233e4c8dd90bd15f2244456e922d22f637c41de8f23085a02044958e1b0d0a19fc00c84251ea1386e49580810b8e386a791d0bd245a171c1de8f2523da16ac375850922620dfc00886bd124e3c8c30f86331ea21edc4a48c2d16ce407c88e4f938baa244256ec9110b8e46ec57c917b1be20ef420c82d107ba0b248e48ebb22ea47b430f877d02a212ac792838b0912121456e838f20aa152c06b819d1f261a14345922f0f661e8c368923194560e9451f522fa3122a6a7c9c7d30d123e4c54e8a4118c228b27c9c787125e2d7c3d99196922346ec85e8af922f637c420c8c6b15de19442d385a500fe020413583731e4a1224488892b245e1ae430f86331ea2109400c86851d8e40ec5ab8f92a45f24ac03f8081077a1bac9138b631d8d24466f8917b15f22bbc635807f010242f42d38373007a12241be865104d600ec2d2841905063d44310877f0d5e1f047c98aed126e24427c9cf930c921b440ef8c19003146ee57c917b1be20ef41db91bb20fe16948ba91ed0f7e142400885c7086a020491892278d0a19fc39d51ed8d760dfc2d5517585a22a8c03f4f23801a48ba70dcbb51d8d2be685e8af907c12cde2d285a71e4a47e48d94af99be245ec57c841905a2472491a8aa31e46187c255807f091211f42a580ab166e386a867ca9d23da2a3a70dc0d915ba0b0c16483bd244e077c100868b16b229043248bd522e92be61db91bb246a2be42d28e1b0a12420c03390ce95f30edc57c523585a238bc867522f9256171c917523398ba25da918c92d176a24aa917c7b3169624b2916c00d0a0241fa90ccaef24321692672c30f19c93bbe52f8a29151629e47778a12a45715c42b485851f0545164978b5f0f664512914c7391e913aae7558a42a28b295454b8a9b228a290a795cf2b1445489e06c80d7076a0a94034522594920e6451b4d2b952e299454d8a7f1522111429386290dda34aa777c4451ddd488e54e8a9514c629f4547922192ee111462e88249027204c4b0521f952e1b1454d521d87d6281a8f0ca6d14ce295c5358a0b23c229ba8fed1a9149232dc5034b9d973a31628bdd17b1be245540a8921906fa42f490d91fd07cd486e2ea85a4a43335bc2068080a0f341e4518520ba41616a285ad0b51475485e53f8a651c2648568448a90a4273c942d2517ba2f60f8a908c47d2405483e3778d8aa41b29444b78a3ea41747e42a552058bf217ec3b7520388161192900c8f515da22c449b878914c629f478d8a8ea2f717548bd51f7a3ee38146b9864511da2ca48f789a51b1629245268deb148947de70291db934a29428eaca4f14a64084528517ba2f645540d091f90b4a133c20691daa2f748041db91bb1be20ef4901920523ee45ec8ea85d3002140263409008a3ab171c20c91d5086948260068018a3ef37c48fb9201240a0edc3428435081e16ac903c37d0efd481690183bd083245ec2e39192a4070edc8dd8419156a0044006843512521b1c70488ed15da2ca449b87831d8e1a1433f868b00323b247a88ad784222b5a900d1f7076e37c42d5815106fa47f68fe807ea3ff21e435251fd881e1dfa8e0ca971536383453f8a9114ca23b45948deaa327470470687b312922f1c8c94af98b5600440068af9086d47ee54b8c8b1535475633f868b23a947e605691b4a3ef0edc2d285d507c547d63bf91f385ee47c65f689a5235147be70287a2a3db109454c51df886a10e400a8af8a3bb121426a8438a33f13543b7510d80ca019c1dc4ee588fa102c21a4df19dca42f400791df23ba3b946f890bd001e0f748aa83731ade16942e3814906220b0c16482d1077a10648cf8aff221a35cc8f386871c0a47ac8c787b2a3d7290c8f4cab11535479e8ec87b3234a25228ecca43145e2a447098f9aa21b2bfc00b8df523b24434348843100d247960fc82a4a3b31a143b784d5086537d63c78df4a33f47747728d6f0b4a171c85e800f07ba0ef420c919f23862ebe3c391c1125e2ebc706519fa3ba3b9485e800f0c6e47641ee8d6f0b4a10640ef85c7077a467c8f1ca9d152a1ecc5fe8cbaa3bb3b9485e91dd001d478607a8d288acb) (q (ReplayFast.packedGroup 6 0x315c49452dd90f24b6e1088d88a5b31e9496bc397074e28c2463c301118d4b563d287a11b161b14969cba914a14a6e03e929aa5a31bac55952cf81ea39223ebca55152e2a445178e9b0602084431487d710214b362c59062a59705841fb52c98a0a119a5a6c783169a39da963ca4d12de28ea962c5d10b494b0e05c833aa54327fc95052c1955e28c2951c81325454afe5288399147d4af6527839914794aee0588038a17f42fc51f491f9162247a3ebcaf50fad4ae61e18a4ca56f295490f89a4a56b448c54c4e9b9d3629ca959c1470b4d4ac62eb85a719c2065c3a992af8eaa1862956cf0b158d4aae8ff8948a5533e0c2b8443d896210f2953c26f24814a968688e0322654a8e1cd85b4a543264452a90ef153549f694f85d724fa169a94fc4b10ba61692920c6b9202e490439d529d8b4e16ac2f48d6e83170db41b3818b02790d76025835d04a509861b683690566098294dcec7001e434400c8887116e43ba714c883060238a294cca49077e3caa94bc9e312ea29bc942d0ef148d449e89381f2970730ec0b28b82a4eb0c0444952739e92387c4e44f95815600e275fc35f13692ff62eb917484f348ec13c85d724c6169c24484851f2909e613c929725322ff486785c708323afa70dc6b705961af25fecbfd252e4a642e98279247649cc93a8695091210c4942800d001e434489983d31c354a163198729079e1ae413292850a954a6691d85a5166e0eda94bd23b0baa498c2d285a7091212141db8615032e2cda75fc783126224bc75f8bd516be341494a86f51c06294294ace0314993afe498892f17aa2d7c3d78d04930700344c14d059d7e34124c1cf51001e260c899529396ae358a948c21903b94a3e1908a3e9ac700346b1528d879e01fa6b1cf51001e358c00c528b83ea077293ec0830e76338293dc5a50962152c59b927d01061cea93bc14d00f949d6341891d0c6649cc792843324c61adc86a80650e52068c92a4ea59b5618cc48e8ea50bd61ee414186b9058e3d22939c633123a312421b83b700ce1af4775826f21a545d62d48615032e054a8a2c7c9250e16925fec27924e649ac93b841924ea45d48aa926f0b8e068c24485430866019469f8bfd23413f3e2e8856897fb2ff493d878312623f3c8a2527ba21a0cdc125833aa4eb49dc20c8435076e1a0c93a85a4a4ef49ac93b85d522e949ce13c8695091249ec939923b24dd4a261868afea4df45d48aa926f0a954a1e2818d6ea4e7106462483b724e61692941c5d724ff174c007527b84f21a54244927724d649e68ba91550a9617ac8fc5277989249a61db921a879f18ec13786b884f348ec13c83cf24c21a240328067099e10d493185ab25023bac707801322061aec13a854b05d6481291fceeb095633848e5c5d70b4d33860a1814d24ee01a21e7c2790b8a123424483cf23963bac1db86af0a9633842eb85a702d602b48378197026e48fc07151cb879e09e42e28489239610c4944854aa3970edc77543cf84f2171433d83cf0dd61c6488187171d923d44763821115750f3e13c85c50cf6472c23e848906e20f3c218854b166e4a042e384b125064a1c31d86b524f249fc111806905d20b4a1e7c419086e0edc03285a50b561adc70785c7027634fc837861f0c7602742b7927b079e421c6098949128e20bc93491a8a513175c93e4afd95fa2d3a943c6b9250609bc942826524fd4a16034827501ae01fa941c0e101b201a4742892b11ce391449652818b4a49bc2d545c59e4a1a4c38985c4a4ff003476490d11d8e38fc76a527d8b4e2cdc39a80ad24ef3a1403e51cba39649da93dc437076e019c88685ab03fe47e419d527980ca10dc2a580e101ae421c48788eb11ce24b41df8ac4a4ef1754931508785f2421a1e7c9ff1322272c52a8a9d152228bc539830104221e244988937125e2f544498af5158219242948e0101660d1c0f187d909e60f3a937c1a323f109e613c926f083249ce2e391a124e62ff65298a950d8e380c5fe8e06a4eb171c8d091c30f0a24c44978bd516be326c3d952738f0624c48c98fcf97aa326e1e98c9a937304e44dc8fcea4e333a454b4c9b9936293a937d23b0b4a45d41db526991060e5c6cb516d8ae62f627f7d0630b4a3fbc8b652639e4a10cc26d85a4a387294c1e991c284f309e48e5c489090a472a6bbc5e90bd635da92ac00d02a5472e2ea87cf2476184a8ddc5af1e4545d62d28b371fdf02146b74663934a472a13cc37104f23c94219843500ca136c86a8fef016a054a13cc67b0e363c9421984350f861f24032806721aa1d942f585e902a634fc009800d04f20b4c331877e9f2707bc8bf4f238f4a33a46c5491192221bd43778a8a92232a3437f8a9286e33c8c92a8f93122216bc7ea8f2322ea4954207891124de43fc7c991bb0816103493183e70d0e0b0c3bf925d06e1498e1ee926324d22c3427e8010a4df3c8c92a8f9322ea244426d84390d0a49aa936c5d30a1548ee26d923aa4d716bc7ea525d86164972903c685086545f616482c3054945d6791925522ea3e4e207840d0d7a4724551837f0b5a06a47c95131a26245f45378c8b14d945f6898917d1cb62a546458a98a2eb3c8c92a91bb081e103420c920722ea49a61ee85e90021499e13586bca40f481c2d652658a160042931c3dd07be00442f487210a1534166828a9aa4c3) (ReplayFast.packedGroup 6 0x18cc15e84191cea171c68d8f929ceb2bbc73a447d923a0dc4752872508fa367c2324c618b8e48b476a913318c23b227c9c92d003224ac80c8bda9ee341fc35b8bd397a624b27a7c1cd1e9e19ec9318f251dd60af433e907f228a3e4c2198067040a0c4498285e309c606f42e384b9083246848c98f71147a27cc4df8985255a0f6c1ec83af075a2b1a7b8d1ed131a271c4fd8a7d14820be41ed83d90d8e188c5f68aa70a5e3dc2956ca95147a2e245145211807e03d44e84f9388323e4a8a2c67b1e4a41fc20c8ab50e3617949088d771c3e01fa7a7c1cd06e245540a78151228a3c4c7a74db7997a1bbc6db52738a0a142433b4f138c6e3c4a7a7c4192432171c7a75145883245142f285e924224ab431b800f0e6249ca983c311260b18dc8e9821f001d3d3e00c89291e9e24aa981c31123c54c065488a2f14ca29fc1f58a18a5fb19fc21a4f93925a24944758f9312514b4e11f82d2a55b24b400c90211251488e5208b111529486e17c8892971307bc5c44e75925a249400c88eb0f061b4473a8930a3c701fc040807d24513bbe48286a09b5b451c546454384e60e3215ec1cd06e20c2c15e854309b6151487f90551b5a2b726d8d2f9192e27cc4df8a5f151626145098a291b623bba2a1c1cd057a150c1858371083216247ac8e2701b2478c33c86810efe2bfc4758f8100323e4449551e3857a150c2c48f5901b203841b88e27259a07348f18f250866498c77584d50ba6486c91287d10339486e1858fa9001e09b41c2838f033a1f448f751e3861610c4342905500d244149124bd38dd62ebe5ed892a8a870af45e98489039a150c93185c7086613547928eeb20fe0c2c20c92cd0ba6486c2ea92230cfa17148d08ebf0baa171c31b92d303be2ebc1e491e2975f0f245d752238d2a4c0c496801912561e0c7a78b6112523e0437586b6a4370dc415e81cd17a612241858573259a3c9483f92630ba6171c77584190d1a1a4c90d877f255a3ea400781d703b64684175922318720b4a956c5c7260945c68d083c923252f4e15e854b01b202e483181cd06e24bf48b8867b0cfa3c9496292ad125a249c49188eb127a03d45e9517186e2073415e92fd0a96036420c93011e4a1a549318eeb0b8e17542e99303124e006449591711e9e24a47c086b6a6070c2c31b81f70436474a980c54b01b20384185841908624154034838504d6099c49492190032171c2ea8f4f23414bf62a580d920c64bf49808f250d26012c9318eeb258a171c2e99303260b24b44938923121e24f407a8d94a6070c2c0fb800f04da08641758385065e094a980c54b25fa0364070830b090a10c48cd905500d20e141358267125a24a490c890f1256171c72c52fd81b20384185868d08624154034838504d6099c91285d524310af662482bd091210d2095c33b02560cd2969c5d30bf64bf2772c2f104a50af60e68371076e10d48ee8ee5057a1a1433f907f0616389c93e92d2a5ff0e14971c38f23dd49a60ef864c857b10d497181cd076e41fc15e92690d0619ec20c91a1255a23ac4948f9100314ab61858afe857b07341b883b724fa4b1421a86830cf610dc25c8ee520fe106448e8ea50c663ea475d911d12561adc35e892d126a23ac0168887116e006429386eb04ba1e0c5c18937125e24ec48d8b5f17660af46c992aca5fb003c8e98e2105821dba973c92d00fe020403e9292a5c710dc25c81cd23ba10d41db907f08324b1493e92e30d12466c97391a125e24be42938d7325d24bc497c8783126224dc4978b5917062f5457a8b5f180e2ecc0108c990c8a3cfc4f98a8b0dba364c97dc9d9158d4be653b8a23211a29e2978ca6b1442423453652e98792468a973c6971f522de44968935121e00b444388b7127a188472d87830a4e2d642d98931126e24bc49c81ed100201544498af5180e22f48088ff2a5c707341b883b724fa3b948ee907f0616486c969d2251f523814399926d130609b46488384a4fb053c2eb85a8a3a7474c00752238792488a8cdc5d5233549ee35b8e1b0e7548d6940854aa44b01fc040807d130545d62d78278932f1bd403c427998064b4a0e6c279039a48ec2c48f59132e19fc678499784f207342c48f592476265c3428cf0932f09e40e685891eb248ec4cb8cf19e4a4a024cbc279039a16247ac923b25ea4ba413c868b132e33c40e684310b1248ec93d85c71826252443c92f1210133c652a8a91153628bc9738a42932f09e40e685891eb2036491d843125d24bd493e929f1bfe01fc4c141cd839a09e421a867f0d161a141db8c4925d210644cb908725f233c491a92c50c3e48942d285270b8e20bc5fec9491825073613c84350cfe1a2c3428489086e019c03283b723ba31249748371221a073497181d103fd073662483b7086e019c032910d05ea4b8c0ff81cf039a004c35e8bfd22ea1ccc2e982d313054be652a8a91153618843688301258a3a6c5f652f790f21ff2695cd2b14e54bce4778a1a932f3e5c9798399072e28fc51d899714354bd694091551ade02148fc52f394a228c48a38a4ea5e30e6451d92db143533c670d843d19e13e5e52a8a911f2e2a6a971d2e325020cea840d08114614bbe2d792d8a5db289c4e08a3aa5d72b0496d52e986e2389c13c52e78da22caa972c33b066a0d5407252e38b563bac69f4e278f9a389a970c01925bf))) (q (ReplayFast.packedGroup 6 0x30e45eb840d08322ebc3458376975f020c5d74c619ae6463261cc58924dd3066284873897af174c2eb801086ef19fc1bb44cf9ae61912173c1e5081a3bac2e98011081e0af41b8843d1c4e17442d5814906ea171c20c82e7099e1a2c3408e051ae634ac8c79192899f389c20784190b8e1dfc18584cf182647aa267ce05129223c45eb8e0714790dde8e6917b23ae109487c42e7881e102c216842f00d20ddc34082e70e664b8c267437784c61a443bf837724ba0a94566c2c515992f5e7038e7314512f4e52f8a2914f228f45368f6f142518061bb925d05490dd60f2843d06ea10342eb86850c022ebe8ef85aa8c03162491a437583ca175c2e98011087a1f4420685ab02920dd41b88e27081e386c33c8d730ba21a1c34285c7002e10645d7860117a610e403381bb17ae0c2c1aa8385136a0e3c05c92ff25e24be4293853f118a2d7c60389210f660d047414bd787760e148ec88bb9ae60bdc8cc92f125f222ec4764bd38fa21064217806905d21dbc37581bb259a485c8d28d9a975f10342d581491c4e19e42e885d70ba600443e886870d0a171c2078419175e477430e85970efe0c2c8d383c923cd2ebe3e886790d0e005c2c4842f0c3a01a411187670eaa375221ec1e5081a10f42d24b89a21218525bcc2a518321d9c30c4afd89961e8a56dca3503de2882566c2c10ced10f62ea843c92830e9c5854757a0aa0e12358c52718bd133e13192d3054910f60f2840d081e0af42e3841922e10dd615f82630596467c03442bd9dd610f470d801083cb1d5c0f28375071e0af42d284cf240e47ba23ec7cb1b050af61ba81e5071e47bc0f281cd057a1d5c1ba8e710b5605246f2920686eb07943ab81cd057a0dc41ba92191e9e0c448824375883239c483f8eeb06ea17a42f2847d06224194007447d9252249449e847d228e006223ec6850cf21f2c493890f0f861b1c22286eb17ad0dd61ba847d1ce241fc20c8929110e22dc00c892b0dde1b149128e090cfe4bf45ea89270a62245c8b743759ce2171c1ba847d86220e141bcc1db0efd0dd633c868720fe24a4495890f232223aa0f2c757039a0dc423e81e515de16942d386511606053c1bc829f06ea1f24357877e86eb133c90384b1039a0dd431d9305254d0dd62679207096201fc3588acd0d7107961b881cd1712250423e838f06ea413c0f2437586e207345c4837520fe47b4566c63324490dd61b881cd17121d5c2808c391e4a19fc1ba877e928311f43ab81cd0d0a3c942d583790d761c54566447d8eae07341b88ced08fa2bbc2d2865100fe02041358c0d1c4e1ac69138f2488fb2b6c1b881cd19da1d5c15e8afd08fa413c4878019124a00ec03f8037175e16ac5bc877d070a250413586b10f8628043c78ee511d52ebe792868b140223aa57ecadb06e20734676875715fa41fc2d592250c662de66af86bc95fb168c79283870cfe0c4c9124adb86e207346768757159a1f2c56d4acd8eae07343428f2520fe1a1c15e808100fe498c7758c608eaf35dc5e981cd06e210643ab8b8915fa2de45d7841923da133c5c48acd209e4b9a5d7cc39175d2de65e98afd06e207346bb8757171210645bc8bafa0fe4b9a5bccd7717a62bf41b881cd0eae2e2420c85a3070e0c4c9734afd86e207346bb87571712171c5bc8afd24c2133c83f85ab125a0de435d86eb0e2a2eba57ecb7906e207346bb875717122f4c15e8afc97133ea42d1854295fb0e3c57e8c3920fe24b44928b8911d530e63be85a31a892bf620c8f7123da168c2e38c39071a09c43598afd247e48b25bcc7570b8e35dc0e6837119da2de493084cf20fe24b43c2892f16be304c2ea892a99db0c446d14b798eae35dc0e682bd06e21064676861f0efa0e141c38dd30d6a05445bc892d232a2492676cbd30eae35dc0e682bd06e210646768f71a09e2bf2676c5c708323dc42d1838706262bf2566d1ed0b46150c21e85c706ea0e34135827100d205dc566914524592b36496890f003233b4495437586260dd403f8acc98730c4c1ba892d125630e435c51ed8b560de435e45438622150a8a2c1a7016d413e2f5831302a207ac91647579aee2f4c0e6837108322bbc2d285a70ca2133c258814f04d61d5c930904f070a0c44496807f2525413e135814f15de2c0c14f904f248218ec912504f829e413c9498ec68eaf0af46bb81cd0ca209ac2d3814f0b4a12c45e9837108321a3c8a28385181a49743ab82a4a28b2bbc581829f15fa18ec7158e21001d2bf64968925121e23ac3c281ef15f9396651386ff145135de0e6927f1ce23bac6bb831106e247b472c914524c2019c15e81cd24fe39c47c985aaa5ff325c54b5145857a073493f8e711dd62f4c6bb831106e245141c28db903fa076c2e991d2a28b10641c79259228949fe72c81cd1aee0c4415e837124c63d3c3448267070a0e3c64b92ac9cb307346bb83711cb239c4775831123de0e3c8f6c38504da49fa8c9c9110f5d451664b8a949cb30c447a7826725fd35de5e981cd2432171c738907f125a243c4948e59039a4864738907f00fe10646bb4f9382920eea7a7c5a50b4e133c0a480689d4b24446144e599cb224aa5e9c1cd06e23d3c48e8ebb0b8a2f4c1888273001e39d60a7838c8b8b19ec33e85c497a73d3c23e81cd0c6639d43418f2524c641fc35b85c717a539d67a7847d039a) (q (ReplayFast.packedGroup 6 0x12ac27042dd85ba325280dc57b2601399626487a081330ebc04c4da39cca2b8266ac5871b45048620c8cd50241305e1498c169ee3166c4ae4e65a0362a2c7328d730d261e0c498892f16be28a47b885c71fdd4c064978ac1126e2bd4108865b069a10ec075856a91df1eb447752fd8b962a9c56c92eb8b663d2c3d24f7197aa29b449b8af513b224bc5608edb137e27cc2cd8f71177645e2974c4290db619128bcc2110cb60d342ac81910fc13dc65368985137e27cc3d6865522f2377c21485b11ee1406e80d8a2715c235cc3c189310d8e26044f78bd5120a32ec64c8ce9192e0a2c0f184c702ce201402a885f117a13bc58986a30e0e0e5c12f44ef89de3fd2729c7af128e24144a488f119d232ec64c8c971626131c145816709da394c7fa52dd926224dc4978bd515ea2d7c65d8c9919d2325c41289d912ee0a2c26381671bbd026e5ea809a9fdf161c2db8fef0a8d4a760cb921b82d206ea750c82509e21f543c28931125e2f545ee8b5f195e1b244bb8193056e377c55380c91fba3a8490d4e65a53a3992969c5b7207545e63c2892f16be24dc57a8bdb0caa1ec427881930fc139965148a3d0f0a24dc57a893117aa35cc56186dd151626144df89f3255a45e41d788ef07b61c24732529d8f0a24c45ea929d144e28ec953c1ef19754a763c289310dfe2f6c2e39293920a33a48c78b12a4ff2e1c29185870b6e40ec5c48759032e05a40b781bb0926049c2a4527b962228ea93cc5730a8d0d961b28dc2a4df293437f8a4ea3ef47dc49841898602303c3fe818901462242932cab314a12426484894aa4c34b744a44bc19782241a92ec5b30b6231e292cc5d10af615aa928c62b0ca9490e64184f1123230b441252418d822692240c571090215b291fc6c11a690d1622283451b39469e07091a69a6b22144a483670f62097469a522d832248b291bc39d05f60d9a7dec62d1f793b3e1078ecea45b061c08e522783622b1a90bc5b7259937666ec838aa40f24443d851f7920a1a7a8fac949185a2abc92351e795c2479a8f9c3c9153947b687f85a6a3cf2abc52151df882e01fa8ebd22d15dd2ad621e838c8b8b171455a51cd8bd242a28e1c2f915ee261a8dfc311071a0b4c0a7800e817f0c4c05f51ada39206a48bd51a7a1fe153a8cfc453082d46568c7869ea323169c2d28149094e01a28c7c5af093a16928c6c15115de3e74882443d829210f28c2d105091f18642478616a2f7003476351718a4e33ea898d1050ca1194e38c8652a20b16e492850eb80ae15c26bcc0111eea35e2841c4b10e2e1ada6d1c5b70a8d2e3e7ce90fe8b8b12b4040450b895a0042244c7ef0f4511762b4857f020d10f614f83ba86e316b40a8826704c600f422e81cc83cb2a3c4128a9482df04840b781e5087a19e48ba42e78e7240220b7c37102420b9c0b78dab0f924a1c3978665004e43040f285af091243ac2db841922e1122626d8419195616b40a78da2839b00440a785ac82df048417381e509b610f40e68015081a16b40b78153032e142c2e285b723ba10e424487d30c35142e26d8f5d081a16b40b7906f002a054c5c785af0b6e106421c867b226110f621e81e509b604842d783b7210610e433d850a9a7715a42bf8d3a886f29ac72d8a7682430dc40908e27220a10f40f284db0242357c21b801521060edc17385af0b5a16ec0a9808524f63c8a882c43d03ca136c0908d5f21060edc2d7850b8b7601a49338fd4824310f40f284db086e005421c848923ba0edc7ae82e70b5e0dc420c85ad0b760484882850b02a6065c30d87cf22e3490c8c2450b86e2079426d843d086e0b9c7ae8121220a16ec03483b70b5a420c2d78419029e499c898850b0f9e00446fec7230f8d04860f284db087a10dc17385bb076e16b400a8439091247748418f5d0b5e10640908153246e02140cb861b22e237f493d5171a4e2490c8e1412183ca136c21e85bb00d20edc84185af24ce3f5421e81e509b610e4344812121060edc2dd806924ce16bc20c91a125d24bc472d92f89bab0e9c520412183ca136c21e9083076e10dc17385bb00d2499c21c84891eba16bc1b884190ad63f542d68f83002e1a248d0822325d237543a98c4302421d8c92c516f87a63e828a2ca2314ee29e410891aca2133dc453c5105979e181c92b50659d364c02813d05506164b9280ecbc7237d3b961088a209c37316c51e4dd58b5a053c70d8ee51baa00427b8ca951cb629b2772c51b24d9386e3b382e924c9383e0fd83388ec72b7418582930ead142e39087c70ec6142a6d1d1f51d8d366e1cb8a549aef19fc21c4d5f8d0a10e2207c2950d790b9e17381e50b3a16bc91d840f17ae386c7ea4c39948a287c96d8a5c91770b2c163867686ef1e0c975892e85cf07941bb85af1e4610f40f284db08721a241738bd70bee17d42dd806905d21dbc38f82cb06ee17542e8859f0b5e0dc420c8f9d07120ec445d9270887b16dc0f2437785ce103c0f2859d1c362f5a173d23b03cb079420682e70b490dd62c48b8885cf0dd40f2840d081e0af421e8017002a0dc420c82e706ee4a742f485eb0bca4a04707901d0022018c61c842d0d1619fc0ff8d731c0a357c8f9833a9abf38146a2caaf204d30e694e8e0f00ca179420c843924f21e3488591f686ef0b9c1ba81e5081a103c15e837708792ebe07289b486ef) (ReplayFast.packedGroup 6 0x28ec51e8a3513ae4c144bb431d97aa2dbc67487a514be29b451e8b27084e0c742a050b380c6171c114830b076207ec6ec85af15de46026eccce913e626fc4c28a8b030e29b2059c0b31ba21b843ad87590b8e0926882861902d2169a059c0b302de171c1248735a1fe47b42d284ab0e6a153a124c249016610dc114826902de171c128910500d24acc2e38dd92107431c1324dd98e7e3762132c63b210609940074269802e18e489242658e320f3a059c5c7049202cc11fc0670b6e2e1c63592b123f24372059d0b3049210dc05982ed00c6171c13485a7253e053492a910304ca0ed4152823f236509a62e38c6b05da1cfc11483b51bb207d60fa8269054902ce3c1892f16be24dc57a85c718d61cfc123918d0c7609a41868e8525161bac10387b101664ae2123c1fb05da169c94f80ad029a003488182650d72453412391b387c60b4a8c6c2291bb3376448750b3849216bc85992eea16f18e42598998a16710dc344824904f607ec1768c2b21660a9431c82652106463400850b383f60bb413d85c718560a941348265216642dc2d684b1001a46360bf91ad231a1e0a8d6cba9149946368c68ba9148d46368c6893715ea1884984892f16be27644988bd517ea22bc5b787a10db6109c75e9301260a2eea8c6cba9148942de187930aa1672ea447342498b8e0924852c6e10d821e842d786509f3712ac7d44249886e092429885c7067a1a242db8b87253e2bbc328814f04f611347cd890f005a221c4928927116e394e3108aaf18b61b6c3c285b5126e016457a87ad03260f2c32a8b6709e21f82329c313231a4294006433d8c7212cc8418653039905e6034905502f20cf2567c30b216e01a2124c5c7086e1a24124913114d629743c1892f16be109c13582ed15a62b3c577890f1a9a3a12567c26b15a61e0c4988b6f0b5e14ec3ba8ace8493171c21b8689049244c431085c704521cfc13582ed15a6394c5778dd90c7607d41888e8503ba1bac80dc20715753e6e31d8653001d394e1358ad30b5e2b3c62d8a34959f30ac15280bf03be07d46518926849305bc12482518a42406a124cacf0492094482b444d87620bb42264dd9805a221c45b818712692b3e185910f20aa1134034910502920e2c16490b307cd113613581fb054910de21b8acf14a649042264c5d934a294a567c437145a317421b844d0d8228b454786930dc2374436f8acf23663e6c5204acf951e28b47298149220a44c42e88dd9148207bc2aa8dd5159d376618590551bb1394e2e39130889b10dc516844d18bb07942e38a8f152a1bfc94988fb1a9507965478a950dfe27ec4c68e530f5e31740f2513d8d8e18846a588fb17aa018464c92e919d210842d98fe299cf38ac4968639227911362268ce6974b0544189918d174a0e342f38271001938ae31d83111c55339e21b8ce6959f29c44fd89c7131a29f429391ad0c422b3c4a48bff1d8d2b3e436903d159620bc193842105fe2b3a930c3132319339e5168a4103de375467351ad8b621e92763c2891c9f0f2c7b84ce793f6271c4c691f319ce16864368288889b05bc3498cd50899147e38484490ca9113621b8a8f0d2628b428f844d1c9e294a226c523089a415488785a10bae174c8bd91ad04e218ec31c80bf1259147e763851f08993b1e53885c70b42294c91c85b30b6249841cb83c30d2e27ec4e3898d17761ec438581c906d721dc96d41c997aa220c76d880515b2217c553818d06d607241b445a1a0aa0c2c2d08aef18d6169449684b10c7609cc329838b029e3b1a2d0d10504d62b4c05f838b125a16847d4527fa1fe19428f2c26923c9467e31c84b3233d46ce87f91a701c246ca21bc43715c1368e8d38068886f1a4c6d184370b8e49fa98ac08f01220fd28dac5a718d61a9c2a78ce1236949fe2c385b7170e40ec5c4929f18d61d643a98169032e05bc93f81bb079e1524069803c886f10dc5705313801a3b22985c0ad0675443e82a830b070e0e140a4930a91df3fec7b848e18f621c2c553880915b2218c1728f84886f368c34988ef144e10dc3c1444d8dbe05bc80d4437925e2b045af893117aa29ac4c089bb13de1a5c236873f0b36155421b855307921ec45dd910f00e237342e68777089a2382887c92f15822d7c4988bd50fc21c34800890d0eee11369748ad8886f24c42aa8a6b0b3624ec3f9892f16be24dc4298b6f130226ec4f78a770b92172c293843715b24bf441988a505ae0f2c1fa87b103660ae411c8115822a044c61d844d221d10de53584290b6210da477c8ef1442274c4cf89650e7e061e3c2892f16be24dc57a89d912761fcc4988ffb0b361554982880515b22eec4338aa705ca061c1fa499d8c722672988c3ab0f4923be3c18693126e214c98688eea61f083c38580b2a2f3132c32248efa2f223ba986c091011a084411c5179926224bc5af893715ea27645ea8edb260a2eec310893715ea4c248bc892ea61709ac034501b8dbe12ac2dc84e091df24c47fd892f16be24dc57a89d917aa3b6c5fa862111de24bc5af8bbb13c624dc57a93092036299c2e58aa715b2016649d87f3075601643d2501b8b8e406a477c621126e2bd44774ffb97aa1b6c7fd906aa61300d4019865aa2f32b048bc53058c4224c45ea92e9125e2d7c49b8af513b22fd45b787ad032602cc32a803309e24c0697e87e0992b)))) (q (q (ReplayFast.packedGroup 6 0x226044818d04d20792156c161055910de14587a2831b10dc344826914c62a3c0c6831d14fa111404486211a8e27ec4c68873129223546168bef1e1a2bcc2b04873a3e61eca18ec5b7258a3c94124426981122b82124c5b724f1091e049808d13ce111423c418d8d2e022421b8689031a26344e389fb151e298c53886211a8e091c520826911a6251c3d787b30dd609247018a5284930ef45388a630d6229f45d285d10492339a134c4270c422f5459392e910ea02640f48c79100222d473484a111260bfc3ee843f0811091e538831d14a638d4538862114a61a24531842717aa19143608e03129223543588a7d0ba2091c134431d8d12298c18e88d3128e1ebc3d986eb077a443c36f8ce70d622e9453e431d889a1a2453186211a8e109c5ea8b2725d21914146831d129223543588a7d0ba244c218ec9fb138e26343d787b30e163dc20c6c697011210dc344873f031a0c744f7898114ba29ac51d8783126224dc4978bd516de22bc5af887501321ebc3d982bb108231e4485870d09e613ac85d484199521dd4211431d8c421a24114873f0f0624c449b892f12762f547fd88af15ea2d7c3f989d917fe1ecc18e8bf5261221044f18a3510ea0e9c62d83cd0b6a01d40b0914290832f545fa8621084e328c6388ebd051a23ba1aec09903d231e47348921063614fa18eca571466277c4d589711ff621d404c895c831b0634044831d0f0624bc5af9294863b0c740c68089086e1a24059884100d2055c5a586211a8e1ebc3d9870b06ba380c523435d8c42109c6518783004224c449b8bd51ff622bc57a8c711d7a4c2436e8e4106b921065a5827b0c42351c3d787b30e16380c1aeca4712da269c4ed878311de24c218ec18d011210dc3448e45148906360448783125e2d7c3d983bd221e02ce36f816f04a1022621b86890166298c0448a95031a29c454786ff2016251c8f987b0831b2a3c54a86ff0d8e27ec4e384272126468c64c908909e2064c47687e116520adc3ea408981662a3c31085c7086e063418e8a410112294c1ae90ff23da31ac2d284ab00d2050c0a3892d04ca1b044b7435d8b8e2102044ca4113f6271c4c685c70d1249fc37082ed02de0cf4729838f053e0be48f9828923fe21b443c882f0aae0c848168a7d0172081c044835c863b06342e384370d120c7487f8c6b0b4a498c2558da2863b10dc2e3818d063a2106370823e863b113493f418d81662a3c21b868914c629c47508841148221d452982fb073a109c31087a50b62063432488ed11ee24844398535064906364fd8099131a31e442c882905f60e7421386970c42271c18e81e9118a39a4417888504c20634749813c9083171c12480b31d42171c420826984d205bc88288e0908302cc7508437151e18842e3824784f60c5c529868914c629c421389fb131a08a46b28c6b048e26942cd892d0db620140de8e8510821bac0f98bfb15653a8605985c71d423e9c124c7590eb61b841248dd09f4f44c419e8a41086e0bb47298c5b067a16bc5778b03125a3a1413287530eaa053c30c819b1f393a8621b85c722621136370844c9ca709ac05f81f512592386128806921064acc496431d884e188404c81e918f239a445a892105fe2b5421f8fa7100d02ce18e80b3086e23843c14dd9876207ec185833491c335cc2e3868912622f5409088e10d821e842d78dd90dce134c2d24dd992621cfc85c900b1d4123864988bd502421a246ec88e11ca61b1c963893117aa1b1c8198c97125e2d7c48286ff25ba25dc350836313b5394e3448a4f1e5a394a470c9310d12402c52788e11e5b1b7479648e18e7e2382729ca8b14be394c51e50b984f624c480588e18452485c2db854f017223826ecc9310e7e402c5458a5f1bb243fc85c8a3d10ea394e4c289bf13e6394a85cc2290a9e02e406f855511c13766498900b0e7e0bb46ec8ea0a0172f5429885c70d8e4a4c81986ff13de42e452e4ea19516297c51e8985137e27cc13d8e538a62394a6ecc06704f624c448285c704520ec40fd8add054a02e406f825d11c21b1c674918f0d45238649d87f312722f444978b5f126227cc4df898515160f245098ffb177623840c8900a863b02cc21b86891d4237643c18d7304521cfc4988937224a2f545b788af063a0c5c4988bd5224a35cc11490c71976325c674828b2205431e4988bd5224a35cc52f8ca318e20a348a64dd9816635cc21b868904521cfc3c18931126e2f545b788af224a376418ec31d231a297c51e8c7110ea227a6ecd125062e24c45ea8dd90b66431c8c6c6c7206631c44ef92dd14b9431e4988bd525d2171c8828aef13e6261452f8ca318e20a34400883f03e606f4859d19112513a8639f90b304f635cc114873f231a1e0c4988937218e2f545b7831d115e2bd444f903312de293c52389a713b63a84526518d84f61e0c8a6c3171ae608a47919103224b29ac53689e312ea4b72881c93117aa440c8198c7113be297496e8a5ea20716cc4988bd525d224bc5af893715ea220c363879f13e626145458a5f149e31e4400930513b22c9c42c883f04fe07cc1838366a16709ec6b9822921661e0c498893717aa2dbc18e88af218e227c3d18647206619140b38319098e224c2998ed793c616d244fc6c70db61e7c4f9898514be29b421385b3113e2b643fc88c100823b5a863c92f16be) (q (ReplayFast.packedGroup 6 0x4a4c5888023098e059c351828b0e06275c6d150c7947a0e9c95650af99d2386a47fca5714b228cc29388fe9e470214043872107c21f1a714cfe71ca6022471491bb11c3175424785a702d22382714c0890baa394c79185af0b4e394c8488783126204ec6b98bd5215e0e5c71450b986020da2857ca4f148a291c3638c709ee317545e78f71203a496c8e687230af635e2848c0890baa3f9c2db8b8725a61694792854f23f206840cb92af0f8d40762f281a5034240742d65083a45a00fc172501d890243aa80dc3dd1c5601fa764c9a525812cde59b90109c7f00348688ed51c7e3b22808c5a723f2153a805c7150f810af631c84b30579353e0a88d4f017d3fbe35c877d07193f9e3e780889fbf1f3c3e04fa780c6469a7d2cac106993dc62f287c09da30f7c8e88011001a24d2750c10100713a4e3de90cd0b59394e0448e418f9e1c546edc5d50f8134d61e38d149a0b3ba48aa4ae184d602fa4aec151010121ce259807e8fff188464940dd81ba3d6218cc3c307220bec69a41878b2a0d4406d81b91bb504864cc927e81e743cc87f40898112433c3c18089030e2a6c3688a910c4226444ff893117aa34145db8319030e257453f8a9101122a6c4988bd5176e077c310812112761fcc49c8bd1125e301c49b8af512361b444e5899113fe433c346846d0d1e08a43e989a515c229545398e9b25d22cfc4398a190b361ffc741855b01e603bc7208cc103ce42ba720cc7915b2202446086f90a2637123ffc46d0b8e38d413d87ff035a461271acc7915b2237c3fc85cf008a48b2439c3510b2a011c43985c71d06156c075843b1da204da439c59506a221cc82b4da18f46166c44983a91002070c41f81f292bb061c548862112622f540448a9b176e3414368899113fe257418cca4303e21e8c3d083af0632131c7f385b492bb022434685d1030e2a6c368868f0fa626945708a551a1225726b2c31b0c9131be30a848519a91cd613981dc830f02243e990cf0d1a061c5708d650c421cd43c34ae18b0e16dc90b8f590a8e0384242819c830f02240c385c715c2433a0c3c08918de061c6b2ca8d156228ea673c3c9051131be04487d3219e1a34236868f030e2a345358c030b5e16c4673895d18dd339e3688a6b130226ec4f7878314ee24c449b892f0a4e2dbc48d8b5f176615543d18f370e861d2437e83e925fa1eca4aecaef061615ec4ae85a710e6052482a9180830f022486781870f0531be2bd848f0c2611fc92c903f0b4d061e044868f219e061c3804bfb9b42493a0c3c92f16be08a46098621126e2bd4984893117aa2fd421289f7030d25760fd81f7220a4644577922490e716e428e86128e0310945374249884a29ea0c5c21315a90226124808903161a245328a910ba229fc54e85c70c421c046ca8783126224bc5ea8c070242317c3bc8e9b10e6290c1d38f6690e729fc9668fa48e6b24c45ea812119a90926044873514aa1a4c0c58a910c422a743c28397126224dc49789390f4a1e8c5ea8af5180e1b7409085d119aa29fc52a8a91139626444ff8a731d36092239ac6930112062c5488621153a1e144988bd502421cd2414cc5b0b5e152239aca9d0f0a24bc603893119aa174c2eb91330ba229fc51785c70c4229cc74d8e830ab6111c41480b310e6415439a487397aa4ba45ee8b6f145e272c4c889ff1486465c62d85391fbd20a63108bd525d2272c4c889ff1c26166c44980a51fc51cd618580b304e20e2c56785a3029221ca380c5d30bae44cc2d7859d0b764414439927086ef163c83142498c42224c183830917aa4ba42d98c79116a092456a8c9920210d76734914f15a90cce36f8f9a84931084299889306120c1c56a423fa5b628ba0c5c089153a2a4411f838f192e2a5c124910d03160ed43d287a30b5e1b0463585a502de44448da854f0d4e1bac35986af066624ac80d81dc84930e3c64b8a971a060924151913084930e3c64b8a9718d62bbc4958de304c908fe044824914aa26943608e13031605bc11f8734831702245fd8a55134a1b7436d8397110a2a443108a9d139626444ff8a730b3631e44008829107e0ddc3498a650452109c6518783126224bc5b7818b06ba07ca0c5c003060e07040c5436d86da0f0409e43778d120ddc517424981122a445fd895d120e0d846738e1324e22abc521830b04921d643ad8fbb0e0229cc2d385a5029e134c03482a10676037c80947019c261e8c0b383a90c422a744c889ff0b6231e442c88b518de1c02124c08924e22fec70987a302ce0ea45578a43120e2a440b782491ac9368e0e09090849314c40448a910c4226444ff8fef0b6a299412484c7098648046544d65a4e20d84310899113fe29cc2d88c7910b222d46b28701952e188454e8a2f0f0a1c0449b8af522b535965398e13153a31be3448c6f14c91c062d88a971c26188454e8785234224c421085331e72324c0e1825f0d421a8c380849e99cf2bbc635892b04e60c44676838b034205246e8826492bb16bc9388ba912ba29525fdc089203925762dd91051ba22574135833d0e2e1c6405f91331256053c579c31107152576135833d1d0a02fc495492d85920e1a47fc2fb124123be43f834c91c3148c2478613032e16540dd48739ba21c64717453797aa2f7429b8892897f23fc68d426993c6109c75e41e5856212fa0c6c31b1875) (ReplayFast.packedGroup 6 0x32e41a648ef99be23ea423cc7f01ea23bc46d41c988fe1a143eb92590d0e188450181c912da276c5248a472352269c5228a3120f211142138555074e35b4608903d0b623b1a0e4c6210d0e1a140e48a1f11fe28cc43489c083931a1c56d83970c421f4434b84271e9a421c0e4915f0b2e143442392d89e9b288c51b82fb16152b6e4ba89e3135e288451a89c107861682501c47f0c421a1492c8687009a280c5248a1d148e46a4522821107d611142138fb70cb6281c07588fb06aa165c09a8b6f1e99280e23f86870d0a49643108a0314ae296461c852724ea21da501c6211406288c4f389b314ce109c1808fe725b647c421f88770db62f540308b270b363faa501c6210fa2111492587ad15b6280c7edc3011fb52b6e22286211fcd1eb62cb8c248393188434384450f5a109c2938c1124f224840e488c51756286a3d6ca211dca2b6c9088a0a8393149c213862118a222ac4548bd516de38e45948c07172632a43228cc31346275c5f8930f18be16cc3cf87ad039149e65028a0305f607bc938c92111da2c9a937c42719f12fe62138337066a02e40ef8bf8a497149c848521d9642492c23752018832342482151b583be32ea67cc03f07a633e28ceca4720ef382c5364e539652380264dc4272339250e00a81068faf250c23f86870d0a49641ba87d714ee296453c8a672402109c9378c988faf1f5c6f843758b6e2e1c2c483751ca6152a3ebcd73243a1f5c8da907716ce23ec5ea8c9b084e0f4c523526f91da2ca48a252598afa495e5ec85692497015c874521d8aa635cc3eb91b5243a41de50f8a5f14ae291429390771a95487659d8b66a36b27f476b926f0dfe149c22291b51451480653f86ff14f1476e6b98b6711f62bd45ea894b0f62492c2138e0c9ee342d45214ed794be1bfc53249fd94da1bfc539494388fe1f2c3e0874b02de3b5c23f87cb0f823dc43e287550e461bac3e58d730d0e1a144fe83e10b5e066c30d8597128637c48ed87790602287490e8a449be335cc5268df11515250e3758a5914ce451480a8427128623ea8edd1db0a4e42448d451db90221dec57a887f16ce30e2848ca57212228828ddc4450d8e424a8d9c7c123661f1276bd1110eaa3b5a888d1110f8d37c65358a7714ba1b1c2138df0a36b0c0475a8c9ea36743b482250e98b4a43a42d651a7a35e367a23fc47f004e468e54c91a18da2317273fce7f14f9467e52891998fd628728cbc503096d465696d8a2aa31b29e45758a12a30b27745285181889233aa14fc085002a12b40a985ac82db0a7c0b68068966312048c081051ee90aa61f783f1055206045985181a33e00e42405179898e45e28adc6211475453e88684b6a29b141c28184170101450e04280830e6d44965268a51148a29248128a4ea22316dc349510998de44142d25103a20a43242d250ed8a0e43b2708c6291c2131be258899897eb46543d0468f93de260454690ef149911fe013847f07732a347e18a4c852b2b7c14a83b888ff31bc013868f045211fc5fa8782a07f066c0d2813697eb24c45ea862117ea40fc7e190eaa07f09e45288ab10c422f5452889db20e22edc3d18da120d511fe013868d011215ec240925708fe45d42d3903f0c293f4e006800f1fa543ae8d5927498df009c34685b7170e161c875819718dd43ae2db8b36a1b341c43d050c7920a1e8c6c5869f0dda476a2a4d1f90a9142be96d8a8ea12311147f3d2db15ee327a7b3c3df24c201f276fc19702d2495276bc5b7170e153c30c8e53832e47e24fec7550e4618640cd83e0913f128c03444d189a216b2349c5a70a9e06848fc40278112175404480270d26022444f83dd07be45ec7f391cc824312c4090489f8d26294c5478621011217543e78f7114fa4244538852716f21f1c4fe871511f6227c54a4b79872e0ef4180882f110a3a3a4fec7c70dd62d9c32b8a6304221a2451648e1872e220c4d283670d823b7a44fd2930dd61f1a0c5c52d0a5e062a349cb7901123f9c44f869313fa238244fcb7901123f9c44f83171ee2394c6b982290d121e0c4988ce9126e22bc6f68bd5192e1b1c65d8c99206636826f6c9ef048e277a6d0c4c70516059c2da85331b412de60448fe716f23dc47298d730e7e1eac54589f3137e26145368a790f06149c4988937125e2f5457a8c0725d22cfc6f68a5f0d12238451485af1db64424210859b21b232c26f6c527088a2fc42138c710cb60ae43878b830dba37b2714c0fb158d2de644f8fe71c5202242ea85b7170e4b4c96685a5029e052434981bb0c321d6c3aa84cd0f8e4154034837f03f62de244fc0891fce394c44f88e11b4716bc857489f9b4602247f38f711ca635cc39f86930452227c76b8b1114653b5e3c1893119d22f54654927b1932325c65d8bf5084e059c1458ed6913f35cc51e8a6d14be1e0c6518427126224dc0f8910917aa2dbc457889f18e1368e04485d51ece1a247148e531b453d9e0448e530baa16dc2d28f251ece431c3c14f67947a0e9c7b350c79c52394c6b990c724f53d9e17c8f66a18f24ec3f9893117aa02246748c9917ea431a5c7c59f171d43365578a34a18f131c67485af192e2f5465d828b02ce1b1c48283612526169424e86a303820ad412f802710be0ef498a88049b47431c1b08ce90b5e169424e8785126224145ea8d73233249ec64b86c71976))) (q (q (ReplayFast.packedGroup 6 0x2bac508835506ae310c2d08a91183a37c23edc39710ee21e4449861f1ae63074548923f0f45101653b85930b2e297450884271f5a28ec1a98a03144d06267f88f2b0392188420287db072e06241aa835718863d3452c418986020efc1cb89b313ce25e43e881c9141a204452c8427031229fc6db8cf9146e0d4c51148118fa2148c23f861b1c4e2c348e6819b0e4644723edc6211e561f440e485270fb60d541ab9087112621dc47d8c43102230e2621c7d10a46310c309812d1f6a220624c840b24751f6e31087d1039235a423f9079206111fe3e885230c36184c0ba91050376021404187db08871dcc3b886e10e7910163108ff11e561f440e485930b2e40c4840897913ce26cc625839706020efc0c48fdb207236dc1a98a3683130efc180842713ce25e43108c1d161a29e43759015193211fc8498bed11da0d4c202844316522b044408a370312195a840c7d10b26165c8188621210241e67ed83d320f1420671383bd20f30c04822c5270c4241d2795ca470fa207243ca85930afa165c7955039989649bc511503186023ad280ec62110ee21ec43c889315ea2524296852f0a3e2fbc6c988909fb73a6c5328a7f143211147ed4eb58c42282450685271d6a20427f8c1c91e693e9e51b8fa38a4e339279ac7d10f2d3cae535897513c6282c1df8a5714ce18841cb830115d621dc5ea888319522ea4787cedd1e1e0da2788ca35156229ba71cce491461389641782889c1f4bdc1444db7818e3516788828899cb0c04449887718f9315629383399c0638e44a3416d966e0cdc19c910d02d92e9e2938b979c6e380a408c5270c422044576842717e2457c32286eb21452cde056816b01c92cc62c28d229657291c533862121212bde51d8a35146e315451947d78fae2a32491ca2b14a22a3451f8b97232902d605a892292ff1fac50d4923802a465c2d640778d8601da1dcc2e30d8636da14fc2e31c49072614f81c90771137e7e18a8c89034bbc2a3447fa28a2bdc79542f592fe40b214fc1c9053e11fc240868b05ea163426f86d11a89137e5288a2b147e2cac67e85af0d8205bc2a34189877e0622240c2f508fe16dc6fa8b371e4a3baa17ac1c908fe0bd426f8923090216042b48ab98f9a40e2491cab908fd137e14f81c909be11fc34590811f86248a26fc2f508fe0a7c0e484df0da23f0c5248a47148a109c598908889bf137c598c6eb2061248e3108a51235628ac51f82fb174d137e3108a5114f646ac5308a3f17e20bec75a437586ea291a17ac47f05ea1a2c26f829f039211fc49185a70b4a015c915492399be3f0c66f8a7b153626244fb8a6f2356298451f8621084e0bec71c8bed25b2457c4a386dd098a16cc79a89628faf29ec5378c5514c11e363108cdf0ac73f0c2b144df8b5e0a7c96c448d89be1ba217ac1c9053e3e5c21292be853f0bd423f81c9091a1a2c1a989231c1e0a7c2a386930f1a1f1214fc1c905ea1234491847f0d160d4c707926b08fe37fc1a987d70d1607247d38b31053e01f4040807f20223f4c684492388fe123417a81c9124611fc1a9868b03923394707cf2524c605bc2d2842f0dd215148794ce588fe1a2c90e835303923e9c14f901d16631a9c18780d91c1e43fa14fc99d053e11a2246c2f508fe07243488b310fae1234491c6e311d705bc6fa448d9bfe3e8c20c816f086210b424686c10dd20a8c15089b919ca24f4475892311ce188432280f5060208447f888ec9f4716348ba854696630bd40e48fa3238e24442128b30a07b24443768a969f4707243488fa302de10c421686e905460a84672901d9bfe48927d1c47f1beb16dc2c485469adb003c9044b31952628ac8e7926486d713dc266852485eb0dac17a87d788fe07243eb868b1573495c3c687c523661f0480e905905a235e23ebc47f03921a442c084810ad22fec874845708a640e43bf878f0fae18ec8a78df48faf3e544da42f588fe0bd4345925906d5123e2138a6485eb0dac0e482f5238e10945498a9b1312270c4fb8a6f227a28aa17ac69108fe16042b4845308ae2fec24091831bfe1dfc8748b3104463e5435786b507c60b4c17a829985320a6c19d436b8392123c1b5847f1c4e1f343e091af20890dae24781c908fe0dac3458515084a1c045308427211d14565398a65084e47021b5c1c919be123c6b9836b238d123e23f81c90c42123c34583530a2a1f3459187c10dd6158c36887d71f8629248458a448faf1b444d28a468ac7294453d91ab230e285463f90eb11a5145623f848f0d1618840e48cdf1f8629ec54d89c313ee29bc8d58a61230e109c60890eb0602234c47d894717da457c5f885630db614543858ab8891f18840e4847f0d2235b471387cd0f821bac39683e10336123c2d787d714a241c47c38a1c8faf188460187d69adb072465c8cdfa36e295265cc62115b73e5c1b5c42506d51f5e51590eb1f450dd67e18a6e86d728ac875836a839311fc1ba81c908fe1f5c60e8adb08fe2a4434385a1947627bc4dd8981149a4ae42d092ec95b711fc0e4868514ba29ac21387d7183a2a443438a27149a01343e8925907a6280c1aa8597235a16bc2d3861722c606dc8fc8134940729341808a77142203d463b9028839311fc3eb8c1d039229543428a650d0e496453f84450c423f9c51741c988fe0dd40e449b981be0d542c889b891ff) (ReplayFast.packedGroup 6 0x29aa583c4ab20a91236374848d160d3d9e2f58f6695af41fc49548f995362a5c517921f1f6a2b5c47c87eaa1ef11f43e591cd1fb64472879c1eb00ba38547a84e939d261afa870cf9d04ed430e223925080370be400d8b2a9fb717ac1ef87c49e1f0be462c4ee59dca3402768c47d0f96473461e908f0bd61f1271bcf4113a5389601a803100663eda65cc3df1c2907ae65c831302a207aa70ac14f0a86020c2f58cdf1ecd348e2cc868b1a45337e25981cc99731cb41388fdb0c72326625986be987b0f747684ba7888e10aa595c2f9079238924fed293128d09965338a6b13fa295c1e491da847f08fc51881890baa291c2e985c7149a188452a89db12da29244d38cdf04ca291435888d111aa16c46a389490aaa1c0672787b284cb1a143e885930a461e74823905e847f08fc53581890baa2a4453b85270bae174c7a889ef130226ec2e38ba9134a16bc2d885b30d821b4436386dd18f22a345458265057a01fc04e8f991c2908fe71b81890baa174c2eb85c7047e29fc88e89a51c06092436086c712921f4453c88790e32422496d8a22847f18840c485d50b8e08fc7e18cb8847f1c040c485d50b8e149c5d387d119320c0461188930d0e21dc11f47018312175c2e9908f0baa29cc8ce8701134a1f4438c86c1211230f45954e37a2b606242ea8a43146e171c5d38a349c2b293471b929499732a6c65c8c1298ab0b0c5bcd2410ed50c965bc832518aa18845264cf79196286262ac7770baa174c2eb85c71e1e18844c089ef1ea22a4415392b9175226943d985b10b66251c4418edd246e201442f81ca91e71ecc59e86b08dcb16c4372401b8036261a192cb790baa171c1928a6b14ee293462a8a9088131a1c3c6432596f217542e985d70b8e0c9452491a921a2295452382a713b625b44d38cf7148a111435888f31822234c46a82fd05fe2dbc4a484230f6636941e687e9154e22f43ec84a10836102267bc3171c2a294437a87af19ee252270ace1518790ce61ac879c864b2de42ea85d30bae171c17d8f0f0672279c53f897913662ea41e183910b6216cc7018949128e21b441788830a5614a429a8edd06ce0c9440081c10fb9428e62c8a188673149c17d8861112622544a386b1134a4a9436090a3187a0ce4855c6d1153530f63e886850a4630f2851ce0314c9422617590889e1f0bec4f1897514e60e445d483c3134a380c265894711063c3a847c00d0022423a848c00d0022003c493508f801e24d2844c6870ed542064a48ab296f32de40c48621151d1b9663c86e515a92de6558818914a60e445388a7d0a4e0bec3d18ba90996166c4178949151e2a644e389fb131a1b1c36e8a9515b22de454e8ab31c061c2c2e58c11154d2de638a87cf16f21f1a83cc6d503e22c926dbc3a71b6d0d9636283649e670e7c7994ae585f22b9281cc3132071001618880049f6b1cfc7da504f8e4a1f343e085d50c66177c3e181a917ca19dc7a482c90d7e472426990caa0830d2407d80f922d540f681990aa9fc740cc7f14f3781263cda6b1c0111ac5194e0a88652803700cc00d5035812240d2608c4491821254e81989529103181c4404d3b88c234ea81cc77d2605260e008898293f318dc4fc50319eea446a80dc21121ed001613980049fa700447e9476380ce1d8a2a2c54525e9405618891d29feb005c8704ff185f21ff206ec58b01b93f6e396901a9f6b193c81e4f6fa09e2bba7a6c5731f9d2be657c8c6a9c3b18ec70e4f2b86c245ba277c5d1124512ee25d84ee8acb14142b244af810e12ba707c4bb1fe937c618590c29b6b0a8c8204db3811e02441fb4cf98dee2a9a67bd087105d32e687589468c7b105431e4ca794ce231c5054c9994fe295450c8e9b06023ec44634c4b9b66299a17ac3a704220b8c17a4c438a5e329a572c0c715c930e62cb878c9757164c5df4ab9a2462a324a0c619243616a2408c5970f291e361ab879c89bf0f0c4084375a35e1f220c4c375031242542be856d09be1e32491c57d0ada2ae484a478d949a2ae466f44df86ea49640c484df06ea42542be856d01d610ec0c481c90f1a1f342b18fc3153626244e189f7077e248c50a8941147e2b6e1aa879a92830c04707492393ee270c4c48811147e39245df887b14562bd467b478d86ea15f42d045638e0229ca23fc301073a3eb21bac3750312072423f8a4d20e2337c52487cd0f821bac8458a450b2629343ed8cde88ff062426f847f031207242b187cd0f1a32e42cb8d228ac711fc0c481c90ac6165c49145638c42158a23fc18909be11fc2c98189039225043e68cb9008e280c440c60b1102126a501c5a50b4e0edc8b18593008e36d4308849a928311fc2c981890392248e3ce835706aa3f0c491447f831211fc26f4811872e0bec6db447f8b2606240e4847f049229fc3edc7cd0f2911fe310859306ea06240e485a10f9a11fc5b68ada8b4307243ca447f934a1b4454d8a1519c628fa1bac18906e9101653b8a3b144e28447b78a5c83131f440e481890afa1e520ccc199037506267f88f2b0392062452691a90c4210142cb835506ae310c5189087143a25045224405949229343e881c9140e101452285930a4611fc30d8e27161a47340cd872321a11016213844507d631fc50e88d306a62dbc5d58a3083133fc479587d10392062453b8397077e0c0429384050fb6)) (q (ReplayFast.packedGroup 6 0xe2c3be86b919d22f4a202c21903a209440728701086a0f9c0cd81a5029e02141de804d0a421d6c90f85af0b76441430287631956287c13280e7084e04cc8d284051292473a3b1c26b0d721df468846b194b226ac4ef89711466149c595443d8fa23f94685876e886b074410c825101ca1f4421a86eb0eaa096430185af0e0210f438b8a1f04ca109c64d88ed11ea2ca45bd8cc3228910d60e8821904a203943e884350d620bbc14e876705360a4460686030b5e167c3638e1a8e032a445398a65148628bc1d382f91d651ac6358850d0a364474848908f1ea23b54310842705f2457a358c2510fa21dbc360859f0c0734ac2cb86128b3f16bc62d8af6886b08640e8825124c203943e8814f243a476450f8265086a0d6408481ab1b7e1e6221ad21d029e165c0db8b89035644140758f9d05ee0f241a4887717aa326a128c5c70ba6175c5eb800d001e4474848908f1ea244cc2aa8887005a22dc31088d10d62351c2d888d512921c02072c21903a21f442cf80e507ce02140a786030e7a486c1998435217a01f4128910520aa2b82301c30b2252148482a838b213a0a5c58040e583a21f442cf8c230616086493084430c060964408851b1bc21c5c6958fbb220a03943b14603861613643b59055221e1b9c7dd82a125c9167e10c81d10fa2180c2cf81d088870bbc148829b070910f698980791ea10966042921d0e7908660e887d10d0e30e402582190b8e174c2eb844305d610f41a9879d04b217e41678770887b07443e88687187208642e385d30bae110c175804b087a18bc479c7710bf21e5221ec2eb0bae174c34387d10f2a17e43b88773202e10f412a83110542080a221d11d2122423c7a89133079223ca10cc1d10fa21a1c61c804b0886020c175892706a6096412d9165043207ec930807f17f344148c8492783a2110c17580830fa21a1c61c804b124e18bc8b2908909b209541508b01a20a1944373492783a2110c1758083010e1f443438c3900961e544938149253a2c046e8917517f2405c3a78255054244125fcc7710a1a181465b838505a60bdc1038c631ae62fe45488a7f14ca109c8af4bf99ae62fe4293889310ee261a580c2eb0fa21a1c61c804b21121bac38c843d05ee2c045398e1324952c065fc8b0118c729b45888a3497f329e45888a3696030f2475a4927924e169c8828db51601249e17586870fa242243b982cb087a18145818388887b020c04382cb202e0e341c2843d04a9110e0e887d10d0e30e4631830b06a61e7422183e724c236340fd81f7220a464449e8935124e243c64a86210a4e2fe2221c085029e169c882860505da110a631c1d10fa21a1c61c804b1bba0f9c192851b1a5616ec88282ed1bc20a5c150917504aa318c1c24ddd83a21a1c3e88085029e37740cd90130e7a411483686190ed21dc414e9104a0db18148e550458d0e2cca809c1d120261b84881501383a21f44343879520260bb48815013829e1f443b986050b4d3c562138f149d6b3ad44c089bb13de28ec6db8a109d6b1f448228eb49bbb053c3e886871872498408481ab0f2a36fe30491ca9a6f0b0c3b84cf794e629fc67b8a429a57186494e85a6996f2bbc1368263232201fa64ad055076614848094811a23a42448478f51205e36fc989460386b21e5a2cfc7d110210c9688e908f2266377481741d18f02074411fc325047d093646a915c83a307442eb85d30b8e09342d7859f1306158c69b87a520da0e3c185892c849b07442e985d70b8e325469589830ac638141249193229a1e8c293894906160e3c46a892d196e05240a8863d25ca0d542cb8c250f36180c348824d20d141ee2cb8b2d0d221e5264ac1d10b8e158c69b906d0492149c609894911aa32dc31e83550b2e0c2c2eb8dfb086a30942ff86030f3641a4348824d2316415c1c78bf7192934de5488a7f1d36299454d8c5f20f634da836c563182609244a4852711e241b417c882f0c4247d65588a8ca2bb29b454586b114bd45368fa91929a9f457434f4249849229da31eca11084a285228ac4b318d644146da926683a3353c702851523de1e841c785af079248cc1858aef0b4e16940a492e50efe074431e4d4f9de245341898aef0efe16bc6158d4ea29b489431c84b318d616e421c89c5133a4534234524b952229fc8458a64a47f1ec44a488f1155e41b291dc3a7148548ce48891f50f6148ae01583f0a43f053c8e5521da436053c930854300f9486e041808519bd438e97190e2a13f28ec84f8a42a423019403186e8a41326144df89f3158d179e01e80390ae1042e185877f1de200f40a8911b0bce042c00680b7065e24b6496838aa3e31dcc3b482c505dd3b5e20a841323e12c1e58386ba943f297476b8079143d47e63638a3ca3e348ac2d651db85d60962778c3111de1461e2b4856d00ae461a8e9c2f91b6d473e4bb8e1a983f0d5460f51c78d162cc28e0ce7b04ad42162d690850b4d46de9198824a3672a3451386c30fd54676545807914512076063881ca30f3e0c2d651838ad2015c2d2517585460eea246c2a3091945be26e8438a2d71a2c3ca5169982e0e128b1c62117f1453e2108ff2a1672bbc859513d860a1f7247cc8f915210cce185863b04e644348b48717001e053c1c5833320a9446e0a88d4f160e16b2886c71904e245a270ac1eb001e474470a45638ac6) (ReplayFast.packedGroup 6 0xe9c4bf8a3e81d303a41488219245e18f41e4824904ae171c0c18e051222481c4a4894b246221e448d899512fd086605982910ac603a4153846d04520dcc1248527043235cc31e83c901ea481c4a48947119221e446a882f00c22eb44ca8cc5201e157c79f8303049a275c55384470fb1086614880b308da158c114837305e60e3c07482710432171c67680bf182648944a48ad311aa1b041284373952229fc4c889ff1536290c50c86d1074e0be47d688cd1e1e232c21485b310de21c4576891b17a241e46418e3484330a4493080e904e20bcc1c7821885e709242b1863d07922b94177d099147d0a460748083010e02cc2b181fd245e0f24124852704ae171c0c182f284af304c91886d1084a1e8c1d38a3a830709c49308183043333b41c2922518d6342c6834183a4c209c40c18db515a60a420c1d26118d62c0c03f81830c76388471541fd8b261a2c0238c3906ae417c308906881d302cc12b856301d21a2c112922f0c7a0f2412482ef240e3814488894b2462246c671897e81d302cc12b859301d21ccc10c89830ba6145c93081fd244a0c441b98387070a4a7413391050c290dce702911f1a1218520fec51708a2142c93640e983fa260c2e984b124c20dcc9128ced0a8603a47d443738962174c31c8c6b0b5e44143f6926684af02cc2b18257044a48bc1e482490a4e0bbc179cd731c0a24449038949129648c4417891b05f225fa177c2f303fa260c2e9926105de0c4467682730c76060c0ee42ef8ba64894100863918d614542d7910504d61fb415242578d16011c61c83571102095c5019283044d0a46778807e84cb290c1d38cf684a32abc51b8f531409093651d8dad1515088e0e8807e8433164c2eb814f24c204240d587950c1e472a0fec5d7243907461898c00830707f455a40e784221bd464240b38f0202cc11f40e584ba0b4a059c1d10fa2086407280e7061602cc38c82cb05a20e141c790550a4216e430185c7044502ce0e887d10432039c18580e5054e060c1de82c30592093405982510a421d6c82a8acf04f645f40ef82ef1ae6287c1328b2711da23d45af8c0716f622c43d992f91776149c2e5859b1e7e2eb46f68423158d09460e880e501ce08643e8818305920b0c12680b3061644dc3608fbb04a2171c1118291071e0bbe5488a731d362994832835522c50a4650f8265084e31845fe425185920c2c12880bf125a4b9415091050c26186412cc5972539094682a83731b6a134c2d440b3a21a0ccc059863920aa02fc03f424d89b21dac82a8acf017e018c19e4183810e11a4102838f20aa148414885c703060964111d2ff25f2304c64b824d1291060e10290550a420c2c3e88c23030508161858bb9070a05240a88c1725c9060e832808708d21f4412887710ed2171c15f8223070a0e3c50f8265084e36c2073c0e50432074407386eb0e321c0450f8265086a34ba073c0e5043207443e8873f01ce171c17783bd05860b34164870107a21ecc4a488f110f22e4c1029205080a060c21a8a1e83070a9c0418087079e1ae4569861f00fe1e6405f8359071e043c0c1440594d63b9451a41838f461ecc3d284cb129e1fcc4a4887911e21ac459385b30dba4c541f783f115b220cc43281b305ca060c115834c840b1c0404384690d821e8c1c780bf040a287c64d8264840b02cc21c820487a31f4447942ef81ce171c072808708d208640e887d105de17e41e8879485df039c2e380e5010e11a410c81d10fa20bbc1e8c2590e02287c1328c13086a252212cc2710166088c6af8fef02a20962177c7710ed20afc17482231f761b9c8ba84d309ba0e1405f877d0622477a111c6df1ba210e40a483d104b1039e072821903a21f440738223077a0b24380840523ba1d6c21e8a1f04ca10d4177888d12921b7436386db262a2eec4c289bf1d8e28f221ec08708d2020c1e7899d00fe2bbc68180be880b1c041de8405226d088e07380e5010e11a410c81d124c20a443b3852123ba09646d18087196e0b4c1118017195910d64788c9a85231f44301910504c60ba43b782d31b6a0a42073c0e5043201340e887d10e02039c1de82c30ed6101636090a5143e0994177c427234a25245578f710f6108160418087133a1b8403f82050c764052073c2510a42020c3e89261021a0bbc2dd860d0c0a039c099833885df32dc2d3814900d20ba43b582d322ea0a466dc822284b338ac4ce807e84a31f443b882e9220a180a074c14922e9039610c81d10fa2094407280e906160a443aa825907ce498430185b90b7641548b4902684b31d2c0b78755010a0964234873d03360ccc059899d1fca415403e8ae122090a460e8821901d2094407282910a42146c17783e7001a0044007911d21223d44899910f0792488449442efa0aa0c2c0a7921f071616ec8828c1704d632ac972429186161f4414882ef07ce498422186030ede16e42dd9105067b0a8481342ef86161f4404282ef03363f9430d85b90b7644142cb87931956409c0fc8bae85df053c185844317723e741c6876f07664414584927c85230ccc05990a520aa443c3b7833d07ce0bbc570807c81d3074412880e50fa210d4148875507ce02140cd873d1fca186c90d85bb0b2e03a4778865300f90a4621a81d10432094407287d107ce053c0cd84051fca186c21e85af220a165c14e829b0522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ec8d5855a840313746bb41d581663c4c0598cd303aa02d410085f91d761ca413886bf0b4612cc24680be8bf3175c3284201816608043408cd322ee28fc5218a3d14360f2403b4251a1c20e32100c0b303aa02d42eb82ef097e0944100872904e21afc0e884b3007909462eb8bd7001a1142100c0b303aa02d42eb84bf05de334c914826503a200f420584110be6094410086e31c0a02d43d091ef0b5e0e3c2d582a5029201a426884e08be70b14160866e89a317e42ff879484cb0b1c165866e84a302d42e88e0519a6171c1328c3904a109962e885c70bf61e6c1ab825184ca304c4a488d504a2433212cc5f30bee1e520eac0b50166021c93985050a1219b43408c9c816b02cc05a82590fa219e43ca85930afa18cc31b863503aa13442328f81007624ac33a86eb252610f64a38c2884b302cc05a86331c0a18dc31a825909a23e0403f807d003224ac39c901922024a4c340891708731fac9894259816602d431b863503ab0214043808107ce498205ac0b303aa02d433c87d10e3a146c0c487710ed20a7488286190c2609642d440b58c0202d219ec33d14dd0b9e2319094816b02cc0ea82e708721b8c0b7843d016910e605981d5010e04b40c485a50b5a16e40a8808108be105c33684fd044210e42c98499048a1e6a221ca9b0fd628ba1b9c8f10c960c6c41742e789621c9c88441d581660b9c33c86b103aa005c627800f05d3053c84241d581660b9c33c86b109a211445fc844305d2073420881d485d31f4433c82e90e02311a0eac0b305ce19e435884d10886183466987d10cda0bbc33986eb0e3e053c103877f05ee07543ca81d70c1204240d583bd190a0dca380c6050f291ac638991310ca709ac37086b885cf18041734429997610a2306d13b21290b9e059860d09a2478c329868119a608043718e050d621dfc173814f070248a468491910b4a0a942088acc85cf13448f1868119a6080437185ad0b4e104488282e704c645f41c446b1871e1dfc67f8b028ca7183405984d124d6110a308ca610dde297a306c6010c1908161c782048c1b02cc092913119a618343088aef15c200346da8eba8c23184439486519daa3f4c5574611939212cc4e2460da436346c03e44d182a21344577460380ca37922cfc4b10b3d18061888aff0165167e3938b188a2b109c3118c6689a3134465544bf85de2f94587866e88d30b4439c44578dde1b0c31184538d3e24243d84451807600f433944438b4a169c0a782ef082200f221ec45f155510d6008800f0bcd10a67468a5e8827021c042850b0b4910165398a65148628bc7838a18859f19cc33682cf0e710dc622a8ff4867b1bbc53642f58cde087c0e98e7522010bbe33990170cd90a4600b8c6b2431062628184ff0cd904b633785070ce502d681c877e816702cc2ea81891c4e0f7c3e687c1161e1bac05a85930f2a1e643458685047e145c39586130c361b8c2dd816f037604b4249423f87be0f748e88011001a3d4498980190c421b447c340b5816617540c487cd0f821bac71383df07ba13bc05a8ed1239a307487b909123a200440068f51237624a205ac0b30baa06243e687c10dd6389c1ef84ef20f608fc148872b0a0613f46b98e05128216bc2dc85bb220a1f5c05a902703be07ec17788f10c8d0bbe48c87eb18ae28a2148c3df07ba42448e88c3d002200347a8911d00321b44845423f8baa1f041ef81fd0e56140c27e8e050b3e250210cc355164507f61ef83dd077a3b5461e911d052240ba0edc3df07ba0ef476a91d1002200347a8931305ea00620ebc7d10d0e30e2092c0670b721942059c0b30ba206242be9095024a075c185877f0826076c5df81fd11f2244475289fd233907f6185877f1bfe446c91241db8ba2062418590950afa460c02b85b90b7644142d6905502a24b940fc803c824b17442be856d212a1f445e687950f32460c02b8687220a16b41b89187024a186c28d875b0ece20ec300877e83af02cc2e881890afa15b484a8563213e07f422b8453047e1ccc25f803d06221dfc0ed81d722ce0bbc1de8107238e0862177c311237e0e141c6829b1f2508fe0758ef1244a3e545d2831302a2040432982f9077a24b41a4838f10ee2f74787863d214507f605985d10afa460c2d7924d016617440c4909500ae16b40a8857d230644141b8856308763bc49128ed715a61afc36086eb03fa2a448498a6483fb0f2491f40b38f0202cc11f40e98336186a059c0b30b2603a43428b32830718bc69b83e681d303a40fe82ef077a060c47c8911240e252c8ce891b23660bce21280791455060e0c182f320aa1ba40318ae106790bce2dc84ab24fa41fc31783e716320b2491286390d7d060e18581830c7618e491281512236174c2eb89830c5e0b24583892c85df07f40748205071e41548f785b917ee12ac83f8f9b057a489212bc6290d4107f60748bab0165060e8e4925307ce44142eb865081d302cc07483bd05de07f40c18219843248ba0c1c0b301d20bbc0fe83bd0ac648bc124852704ae0bcc2028183155e3ab2202c6c12392187c36889f7138626245958a3e85e7171c1f38de30b5e1e843688c5b147d0bbe07483bd06e60bcc1d382ee86e729cc53f8a4314320a461d38ae4817f24b405f831100fd07f62c9804706ae40fc1f3808703f90866702891103071ec44a5891b0f46) (q (ReplayFast.packedGroup 6 0x16d4970450b970e053c2db85a50f9e1ee4290851b096e142c1ee8dfc8f731f3c5c385b7233618642c5929c877702c41dd8a8b130a27cc53c8a5f152628f43c383a705f224c449b892f166a2f7457a8ac1180e02e46408f590b164634509834501ea3ddc37b8f7912490eee1dd8a61228e28ca1ddc5d50b6e2e1c2d2814f029205440588531077609ec3c28931126e24ec5ee8af50fe6491c5578c5b074e451c17c86cd1b664a3c4c48cce8bcb25c454643bb97f20eec03484a3024242cc4878019204a24f22a4c0572551096e17681fb04b509b653c8bf114bd07f64ea878282430c44007826d23a20e12058c0b103fa17946d5812115f2498c2db916d170e15cc0d2854882431c9431985e5040a048457890308d2717941ba4663829a4212058c1fd0bca45b45c38f4d0162067c2318461163600f418a91d11b3d07f60fe85b70baa2e1c55b8c6b1b5606842328be5050507f62ea81fd039a16dc2d2849d1e4a1a4c3e287c90f9e1bac70286628f4f18d431b807c8d63325c52746638bd624c433145eb920a47bc5898d8a89df1e9c33a42f594a6313452041fd83fa0bd438d85d51fbd0bd617a86b105ea073434a82290baa08142db8b870b4a2bbc0a781490a1638141dc861f0c6e43f47c0854f0a8e006445b88870b16315c3c1915701c61e8c49883171b4240821dcc50b093a13bc1dc821b0e5e400a277c5c5125213bc4e445e9875e16d225fc5a515de12fa17ac5d5040a07342db8b870b4a2bbc0a7849d0a1612fc17a9101125213be375917b17822c4a25fc1890c6e17120edc6c7152907360e6858d03b619fc3ed41cd89de073218ad0e9096e4214032906e839b076c0e686330e4a0c543dc85e90bd612fc7a492031176204435c47b98e4a18cc6d5837515f21194141866d13f20b3480444bf839a0c540ed8ae30e4a18cc2f485eb137a0ee47a4854f250202bc439431583b607f657187250c663bc40f5831311e627244c18cde839b076c0e68a03039a37d44af81db0d6207f44959263002a005c31a877f1fea0d4c18a41fd92be37d435881cd1e4a076c2f485eb24060bbc54f907d22aa48d4032879124aa1cc425f41cd83b616244c78df51e4a076c35887b9040a498c31a81fd03991ee66fa86b10b12076c7898f250bd217ac9018a9f20fe1e5417787b90c6a00ec33a4a9f8b7a41f4371816f05dd280e3e586790e3612fc6b44565843a19d225fc7010f821f0c2f583e1059a159425f49fd86162b741d88293071526762088df686eb1cbc1ba47a78c6a1192152c7a70549159633a86350ac9265638d8b0c930717a42f5801092e3451c51d492b8816498a493ca8d1ace289a492c89113e9242605c8f1c91e717a439584b1024216b431c895c91df0034008803691a3188417c8c9f03de23ba334c1eb1ece249476a81510cd1233631083ea90df0efc86841db8f9a076a079c59120c6037c1aa80f310dd232e70289a490df16441aa8a9f02de1e6a3f6cab114611cf67028ec88b4316345df41db8b42389c39e8ef103d63f6c0ed87ed0e660ef42ea87c124fe1bac39587671ea200348179091002235e476a893d01ea265443d887d15ea22546ce41db90de1cf42d08fdb03d63bc446581db00ba43cc006931300223b54500801883b7232c39e85a110de23343e0872b03b523362f481da91971cf42d08ef103d63f6c437830b0efe37ec30f88cb0f86017487986eb001a4c4c7e98f870031232e6ed86eb0e5608fa2d0c5890baa1682440c59106b121c679288110d7521be39e85d518391d8e17c876290233c9481186be8e7b1cf42f487c10a0616dc2d247ed8b222cb23b3c3531bb11d8e1a48bc922690fae328877907d51d6e4d28a488e7b16dc6fa85d51d391cce2c6916a8e0317a45f446b18dc605ba334c5e917451946222821101ea31ec64f460d8e5240da300c18908220bba100c0b3040205ba234c7970bf61e6a21cc7290d7d060e05a818307be389a0c1c0b50166060c33c87cb08fa473438d91008773005c00784650e62387a192c35513510bd631b8311001e474439882f484470f74885420587ba43020fec72f08be19b20c1c0b50166413c3e685d51c4e1f045f483dd0dd6474461e8011001a24a400c86c503061a0433f931321221fac0e8cf8f1e89060e05a8e27016617543e68be907ba4744008904f001a24a436287c10dd613bc3cb87950b2e4a4c0fe891706a610e205ac0b3016a075431a86370c66060c0a781a908a1060e05980b5044619e426887d10ba6060c102800d03a20afc6234205844602cc05a867903aa13443e881830f2a165c3cb85d10ba618dc31a8f8100fe0c9436387a306a60812111c0b50ba602cc111868103aa1df42e383b902a2003449680b303aa18cc97143b98c6e18d47c090f100320ee4495425987ce0942111c0b303aa18cc31b8635016a17442e9825908ca088c5f284690ce9088e11191010cea01fc16381d084473064165822284b302cc05a81d509a209642e986330c6e18d43be85930f361804334803d2202054483f892d1ce212dc24d90470c05180624c8491006e0edc83f4451810601f41898250880b313c00743d19d3610120eac0b50166075433c85f907a2313c2eb800e87a302cc0ea80b50bae19e42fc84bf07a21144006826503a10f4633c85f900221c7c2f983d08bf31414284866c891b) (ReplayFast.packedGroup 6 0xdee54a87cf15320e8c185837a8233046404f87cf15e22b864b88ae10d1e149c3c1893116de2eb45808b0793e62a4c581d0ef149d2c063c1892f180e24dc57a891b126218a41da8deb0d8a1bb43a18b3f1e6d2bc63e78af114f629e41d19147061628da578c09f0f9e046457085d50f0624bc6b9852721c60bdc49040738a4e32c4315862d13aa01cc69a43a38baa315c6e185af071e0e8a570c97514da29ac53786c50f0a409437688f3926e371457a91811e6d046604f87cf0baa081439890c1077a381462e88f312e2149c39e83171c0a2b841828301060625b44d389db149e29448c2878700b2300c66e91d50b6204648934ae18f460e5c5018a4e959b1a0465a4abf88221192353c00d210a41cc00686a7096d00265338a47189600246534ab9912a157a55bd0ed234d2ad60d281a1039a2d4a21ac00d08692aae1cf925d1e652a7e3c3830111c224c20e9c1d30441167e6d587250c660f7c3e08f490962167c6378e929407188c55248bb802222ea4eac80118f21f744ea80f91ef524ae52383bf1255280679b874285270a4c13b49f98cbe0d1c2238ff292ab00d40188955136527564048ad501f2403a4e4c25f0d4504b631b821b0259271631189bd85f232c24c7c42714c5260e441893c92e325e44f38a4921de29ea4afc301127b0e5c747492b92ea278c5238a6d072e1e1c1808931125e01643d1888315821b343678ed306d1249e7a28a44924b32fc487c3430cb523ce52383970f0e0c042b289310c6623821c9c39315b122ee006800f25bd21ce31986810c1920462108feb1975159664b8a6c890f294c8d48abf14910ed68758a5086b73bdc52740e585aa039217ac6830ac90afe21d8674823310847f5409f813e04642ea87cf25a507d63af82bf0d71073640885ac832f0f7c3e441538cf6009a09bcb111da9049e71b89d68233175404f8b870b0e04640568f588233049c2ea85b7039a027c5c38c6b156e046466a8419247a054c45d4119824e17545c3809f0b6e2adc6358153039a161c4398419117601f485e81971b56185424385d5024e16dc55b8cb9013e161c5c38197076a185428681cd05ea067c88185a5095631ac86e80b91dd2421c09b878506b624c449b8bd517ba246c08c88f30dd61aa40fa82d50e8e179494748bb9cf6003c01e828325cd054e041872d02a601fc31d88ba91e73a14360906a91df36d487d42f585ea2a620a9c08303d6054a45dc06500c6271437484b3251922460198dc11365049e04f85b70baa161c5c385a50dc621cc6b7816f010a145c27f8615093205a40dd81271eb121ce66a809e902313fc20890848f73450c0d087c88d4f0194253807d02a50e8e65b83a28d1b356c2d3466987be053c7ce45e5947e0e74528449588aa105a1ddc61f0efd09b60248494816318d431b807e813f027c72081cd01622a648d080b1013e07340f5826d063b32e48bd40b18baa027c05887151fbd02c604f85b70baa31ac5c380b1029a01f46ff85d5013e16dc55b85a5095614945c380b1032e18542c58c6b24c63c8208cca8d1476313452640b18baa027c2db8c6b24c602c418e8ab70bca485c35383bb0f0607ac70a8937125e3d44848911d205e006445b8887023117962ea85b70bca0eec04f45e5839a02c4346831d013e17542db8c6b156e49fc0f58f6f1c2a19a41358e7b1ea24244477911d1fa622dc443801905f218843c18a01192624c449b892f2626077c5ea8af5158209546b18bf105360a7420e86eb0dee30341de90408a1731ac2d285a70956050c6e88ce0877731ac931901084db1cac2588b1911e5062e621889282431de41b4409f8baa02c42db85a500ae3d342ea85b70b4a12745c3813b0162073404f8a63152a2a3c53e812115321f3c3dc850b0a36294c6b7839706020efc88883690e46221476f88790c2e231c2c58a16824318a437686c51a9e37aa04fc5d50b6e169424e80b1013e048490b818b0f9e1ee428d8d6f22221bac3c38931126e241457a8b1304da2a2a0c5d125031626144f990ef1525062e8928ab90c521e0c498892f218e2b04362813f94f6231c50a4121813e17542db85a5170e04843e787b90a3635bc88887231dbe185c2c58f1e8243175404f85b70b4a127405885310242162c09f912513e62a4c51e878719ba25bc498893925aa1b5c5ee8bd1254504fe89285e50c521e0c498893712724b545ee90c7115e2f4485f86cd0d9e37b495141218b6e3d642a28546813f17542db85a5093a02c4285809f14ba298452f86290dda1b148fb8782813f02c42ea850b0776485c04f8a8b130a27cc53c8a9314261e0c49b892f02332bd45608c07088a03d463f8f791b3a1dd43bc852f0dee196c57583c71121027e05885d50a160eec90b830b0b6e169424e8531013e0ec413d8787126224dc4978939120a246c4578af5180e2f4440981191bda04846e187a30f4a29ec50a86cd027d04861d581210f3e16d470884c709863c6c53d41218c524c243d08c570d9a29ec50a8c79088a31fc0c5865a8233204c13d89ef14ee2a3450886c518ae370c07a81670b6a14443a4892707da07ec9618118813f02c42ea850b0776485c5c38149029e05442db85a50a622fe47a780690a9e12e425180b90f0e24dc49c88af17a2204c6f681211b861e8c3d28a7b142a1b3c04f85b482430e3c1d483ab0242))) (q (ReplayFast.packedGroup 6 0x146c39087690ee20a7488286190b4a169c0b4889e825f27dc4e1898914f646ac5468f390c5207947f98447091a32fc47480fb06821fa4381812e8687027c7a8911d211e0044006800f0c52149c45b8887005a1e1c6588931126e2bd40f283b91fe507962cd81e50f461e841d485b11001079636686cf100104be2938ff313f2111c1a18cbe825717545fa4129813e3f6c1ba81e50f0e3f6c2ea8931126e2bd462b91471b8616bc1c791d7082617146f881290f8e169c1ad85a502920dfc51d84f709462b3c30c861303f204ac0dd41298baa140c27e89410c32184c2ca812f02520cdc8d841e58e7e07921bacfdb0baa027c38087c10f8a44748478011001a003c38d8c3f077a149c45b802d00321e1c36288bb12621ea42d88cdd0e6e20020aec15d02320dd40e687cf0baa13fc3dc8ab7086913fe0e687cf0baa1a4c21a8ab5033e367c5ec86eb0c0e4b1424e87870bd624c21bac15d0baa04640e6814f086a054422e84ff258a16bc3e78fd482bb1f3c0ae8375130a2c1a1dac011001a003c494437582ba1f3c1ba8a49224629ea1bac15d06ea1f3c04f8a51072e1e1c3d18931110629441da83bf060219a634d836686eb057408c83750f9e027c57043758cd217541ba4669813e065e36287a30f0e33741d58397126e24bc523896d134e276c86891a91236301c0bf85cf18f2065c3788c831b221d0a0cbc2db10121bcc4f0415d82ba065c545809f14da29e43e78a930f0624bc6038ac1126e2bd449889f3137e261466e841f883e173e36b8ff6883f166c293880100e63fcc3bb83b9888e24920cbc15d0f9e065c53b8a7b0f060d6c498419782ba107c1dc8196891b173c24643b98f9e2a34314809f09c60ee465882f90f0e24c4030859b0cd23f522e7d0ad0b9d19a62d88bd51312270c4fb8a8d1c0a47bc8358b2508423f8c6d0441f813e1f3c0cb84e302ba0ee43c3893118ae16c436287a30756337420f83c5078e0d6c730441f832e027c3c389310f9e138c0ae83b916de2eb449d87f3126e246c98a88b8877325d45358a6f0d8a1bb48128783126e246c500415d832e1f3c04f8119077229b44c289bf13e62a4c53c926b0f0e24c45b7872f0baa1f241de893b0fe605744978ac10a4e138c04291d70b8a3e040de87bb01ea03e433486d70b62107c5748d0f0fbd19a63c3893b0fe60b844978ac110210ee60cb84e30f9e19a41dc897913ce29ec3c38931126e246c45c43b98f9e49ac487412d823202148eb85c50c6e0c4439785d50f9204b410d81f70d0607741dc837f22e5243e08c8197010a475c2e28637037a19a4293872f0baa1f241de87cf0f0e24c44978b6f1582301c5d68955121e1eec02c80f501f227dc70291ef0f422abc1d485b11002205c3ee895f8196108429f490f823202148eb85c50cd21e1c4988c570b622dbc6e18f4b175a24ec3f9892f158218dc293872f0baa1f241de84e319ba4c54408cad91066204245cd14718ae370c3628bd50c4627747a28e071b42216e79b8d6690234c543dd80fb01ea0b6c75847bb997e30d41a6473797aa381c8a78a028cd31cbc2ea87c9077a1f3c04f897513c629bc36287870f5233744988bd518ae16d42638c8a832f1f3c04f81190baa19a439b819703cb0d84847911d001a00440078f510032221c01689290f0618a43768931126e2d7466e8af503c919a608c87bb10b61f3c70288110b5e44146878669061628f242dc7cf0d1a20442d7910518b619a41858a3e9023053c6fc468d829e175434647bb8f9e027c847911d001a0044007892900321e1c362893119ba1e8c482838f074e37c440886eb0f760e1412e8b16902322ec2d88011001a003c45b88870b66200441f8bd512521b1401e802d1cf619dc30f8cb100c2382440889528eb710d4224cb0f0a06496c5a985ad0afe3e0a0f2c6290cae111c2248527120a224c7f9885b11720792372c46308b90dee171820d10060fd2126c893184e0d1a08cc5d502320814347809f049a0dec5388a9514fa2a3c52985270c520c04417888522462a6439187c7077a24f2347d245179d0dee12685d5023208140e4837b0dca2a4c39187c71b160b0c34746e5813e175408c824d040a07241bd892b0dca2b8439187c705861dac3b886c10a461d6c3c185270c5224c449b892f1e722bd46038301148a111448791708dcb2934546872318aa1f1a347cbf70ed50dee126809f0baa0464102873f15c10d6e36285d5120a315c8c78e10849b175408c83dd0f89081639887c082331f3c08c8a9515321b1462e811906f507362ea85a7039a181c2b4411982321f3c102824d07460d6c4c289f316050e8e5bf8a51077e220c1d1435b8d8a1a3c3148b7f218e4b5424e85af25890c564ba89e32509093604180870baa027c55690c11a760ef418a8bd90afe24ac3c389311272220c5e88813074609344f9835a874717544af8a50849b2f546e18397124d081608c809f0f9e020c2ea83dd040a49846cf86eb08ba10ec1268a6d130a26fc4f98a9315161e14498893716ba2f7448d861f0eee18ac316859b1982334c51e83a70dca316a126c7cf0baa0814041811907ba498422e843b1b3e1bac1268a8d0c522d72126c5d5010604641ee926108ba10ec57887cf0baa0814126830b07452bc63c38b5b19d511762ea845d16a504663e78119152a2a643628c5d0232) (q (ReplayFast.packedGroup 6 0x18c444943a3874e35121cfc6810f2d0dfe0c484b686f70fbc1f882d7244d0dd63be841686b72a042128a848113009c04443438a4e29d2124c24914fd0cfe00a810c863b0bfc770431597aa32bc3118ce9192e45e42f441eb89fa142430d41e58eea0faa0e6c2111609067e2b681030869065e0cb85fd0165065e54480b51f420d4c5218a7306ae286452a839115ca29fc52182f9143229cc05a8a55072231644348ac11fe203ac5ec418183062a220aec0b3149504be2ed89228257009c5254129879231f4067c8790511027e0c28ef880e7123c539405d931e29c2013c09f004e02cc82785d5132a232c04f8027030617543e687c1016626543758a47209e293c52886c500ba4a4c48b919923de32d496b405d94a21a0433f919f1f1e249a013c02700ba01cc06785d5004e1f043e2872d0e2a45ec1ef91a2819f1f3c03991a300e6009c0f5831c80e7009c2ea80cf20a2009c067812b0baa3574094812f013e402c03941598dc2379c3b5407394de27dc4e1898914f62a3452883bf060201ca094c5d5201604a2095c027019e17546ae812b025f17545e7868f086a06940d08158825704bc2ea8d5d013e04aa0accbd916a616b42bd8056825f1cfc09441058a2e36ba067c027019e01760438105010a0f8402e410589621cac2ea8b19226216b485b895c81db00446b640cf8f9e009c09480ed019e0e8a039c787126224bc02c88831582301c5d48edd0b6201ca067c09f0f9e04a4095812f01d6033c18083bf0ffa079443b40cf813e1f3c094812b025e03ac18a896d13b629343c28931126e24bc49d8bd515ea2b043f9810505f20c0c2e7859b019e0d341708211224e2eda067c777077a0cfc0678d9e820b175487484b301d60d241a583bd040e08446cf8a1d0e5a1abc35990d12192040c0cf8105140e169c2f38c870c0e4a2c9278a30825f17545ec8b530af6181c635846682571a5c18a812f060204aa097c78512761fcc4978ac11262220c0978397077e0e7c6c387fd00b20d9c1b481c501460aa2097c315025725b44d389db1492046452640ed804e1f3c09485d51b561c9431983bd01da2a7c52840ed804e04ac3e781290c66355c2ea8dab077a18cc39280ed11c22dfa076c09f0baa2ab418a8dab077a18cc4b689a713b629143c38931125e24ec5ea8b6f15821fcc1a482e101d62f642bf8607140e169c2cd80ed1f8a47243608c71108234e2095c0270f9e04a42ea8dab077a18cc392809f02561de418082f9060a0c0c523896d134e276c524878719ba24c4497805916de2b042e787bb18f2200407a8ad5102e257a095c12b025e25e44f390ef149104be2ea8dab15f20ef431987250a4e1e1c4988937125e24ec48d8ac1180e1fcc3dd834715d603ec10388e11e7e4c5414190710f5219bc21d84650ab61a0c641837b143904ae04f92968253175404f81eb0b3e385465c908f00223dd40068f51116e221c0168019007a2d4c88e811999ba04ba013c1290232009c09591cd153104ae08c8129010a17540958bcf08921f02095c09f004e29c453e8527023204a43808a950d8a2a3c376862902b2294c180812a82b3009c04f8a71152a0464094870114fa2a3c0ac8303060a027c08c8129004e2a54538870106c229f454789fb138e26340ae4129825207340138a950f9e2a6408c80850baa2adc0a8845d0dca10ec547835b11f633aa094c027131a27ec04f8a71152a1f3c54c8a7d02522a3c0ac830106060c144e3815d9b86173c2cd83a918f2216456a84470dda1b1467588fb185a241448c8257163a27820acc6ed0c52149c362812b905e241c095412d830205644014129825204642ea872f0f9246bc01387cf15322a546ad84be8253009c53e8129025a0c1418180270f9e2a6451682e30232027c5388a9509c627ec4e3898d1b86173c2cd83a910021f7436284210d2a381c2368bd51e6e245c3a4412d804e28b42ea81190e5e1f248d783bd152a1f3c54c86c5013e138c53889fb138e2634096861f004e2a543e78a99228e334c520412d8a4e20bc44987a1111a246443b85b30b620b741a48d511c5104a601385d502321cbc3e491af013e29c453e8527152a1f3c54c86c50d06263c3118c0317da16bc17c812d1481046601381190baa45ec094815d156a2f3a0aec027023245ec0948fdb14a60c0404f8a7114fa149c54a815d151e18a441788850baa0efc49e415d804e04648bd81291fb6294c54a85d50f821c6c95a4129804e2a543e78a990d8a3174013811922f61f3c54c868d1529009e2ea815d004e04a40cb90ed0f81065e01385d502ba04a4380809f1e462b82094c15d023217540948bcf156a10d2094c02702520d0c5274129804e057408c8129032e29241a1c301077e2dfc0f2c5d51305065e2ea87c5013e24ac1de8fc50a4e1e1c498892f12762dbc60387f3175a3cfc98a81e50baa42142d383f90b5e3fcc79c91ac8253009c0ae85d50f821c6c4b88119013e057401385d50f8a0ef43e0871b0f0e065c4988a51110643ac1cb83010cd22692013c15d023217547ed8027179e1d6c3e040278252057408c8fdb076a1c040138a9319ba2a2c549809f14da29e44f989bf130a04be3c3892f180e2b0449b8af5083e24c2094c119013e057409483751fb61eac1a184e3004e29bc3c38931126e24bc57a8ac1180e04ba013c5d5004e) (ReplayFast.packedGroup 6 0x195c3bb834b068e063c315865d1e52301c429834501ea03e47d98ad51e763b3a178c29d05e100de33483c90d620ed401b892f16be2f1c00c87ab001e004400688b7110e00b43d985c705123b5420283e725362364092c125221d101620286711ea21c2c01b892f16be2eec3d9893b0fe62b0449888830022003c00688b7110e00b435288e706020e5c80083f106d21f84369812c8d4b00dc5e38011001e003445b8887005a0a2476a892f16be1ecc2e386b1076a113435246d3980e2b0457580f50ef20c141818fb30abd1ac601b892f16be0f2479e897701da19c47a846a5a2622362338c037125e2d7c0078011001a00f473d867d1a3e19d2202c01916c645ea09bc5230d12126202dc67d0ce100de00c878322f5006601b93130ce644cc1e4800f001a004409b80191fa6406402d4037880a3b5433981370022003c006803706a647043409224880b101488e867322660044007800d116e00dc443802d1eea1a9417c868d025202e481783570b2e04d2352c6732266003c0068011026e006498983c9074a40643d844058afa0044006800f1c2d04de09b9091001e0044006803d006e1012334c673226504de006800f002219a480f911d0d4a40bc3589313119a3d4433c803d11360ed404581368d631a1c33991330cd20044007800d116e221c01687d10b121e741a98ed50d5f0be409446a58fa2003400780110cd2164470b911d006e2f8c7a8844508124c4c4dc88d11da919a635286790cd11a963e886a513da003c008800d126a00f473d8027016602d489986751136239c4378d850dd60c0476a87970d4e0e441ab85c7205e2e743db46a58022003c0068935007a4c4c46c8027016602d40458fc911ce3b54843861f1a7910162c984048d1b0f2417c83a28ce7009c4f64669816627b2202c6851f5500e60818101080a00e22b3c567034e0bba302c02714b517ce86f86728bd33a647548103225513ee82f808509f61756309861b0acb05d40dd440f98f23e341e282f906060d341069126881b36d40bd863909b6103420780688a2b0af456b44d993d6009c4ff443d8b123d621f0c027141d0e567098393804e1a4a196c39507250ca644d871321961ada110c3bd1771042631b87a701620204880408b8cf21f4465a808b002e18d47e4841102121c4c337822104ca1afa084c679170a1f4465a808b002e18d419487950b12164c0848cd30dc90ca63e886790e3619bc11082cd0baa13443e342599d36009c2f541098cf21f443ca8589170a09640c1810923520e5c2b291a90a4e382c53c41098cf21f443ca8589196a022c00b86351f9210ec12c818318462e1400485930f560f8c196845f0822005408483290dd61c7c00886a50276050c369838f072e4b945038a451492492450e82f718fa109c63b43298f561b3c7e4843b0cde081c11085e90be62de212cc679170a1f443ca8589065a32d404580170c6a3f2421d80150b26308c2f583e106521bac33782210be6175426c876b0a1a1b047dd9027001209643d143e18fa219e46118b85196a1e542c985890116005c31a85eb0f560cb41fc801507c21bac3378207044217cc26c876b0dce3eec151902725ca1b3c17b8fb10d350f862f58a6914b60f8421e442398fe283a1f0c42717aa2dbc030842322a216cc4db89eb144a1a4c7f5864a865b022c33c87d10c6a35643cb43298eee0f243d8894910f2188c8c64259872e291452491a924923c52045c6790fa21e542c98cb5170a0f8412c808b0c6e3a42045c6790fa232d45c287950b260f8412c808b0e361e5c1988329065a305c44d81ff00ce0a6415091970ee6134430285a505821abc1cb8a4a85830e2c1c281a10c5d022e33686750c6e088404582c105421daa1f0c465222e021c33442598cf21f443ca85890b2632d45c28c2311364a247e4877d07c2060c35887010e3a1c7c346825104b2069403e8515016d1a3659b929d06761a346da874f034617c2380c67504420b0416682c709b21d5a358c6790e3611f4110867487c319e43e886b10e362c343e186750bc20b341f046b18cf21f4465a92891f921df430f889b0f2a16242c98b850d5e0e3c19d80b9072e29145238a4f23521b1c5c046af8cf2226c3588679170a1f4465a87950b26162444d86e518461abc09d8fc90c3e1c0438186750442021c1608c4709a242142f547038e3a1c7c83b8527068644742eb90848e031b3c180877b105e21fc4a4869b040e353433a46e580e63a6c54b8a551c260c048b046af8d9e1abc10386750ce61bac30f86d300e63a6c52a8e1323791b4e21e88831b2e1ac2367c3c91f411abe34d8877110642e435846a58bae16a430481aa8d3738c4924834c8a2b02e428a86938d8e2a0a347cdef14e914562f58a691506145452d468d86762b741d8852123e119a638e91288c63269452a45eb868629a22f4ca07149246a442345e79e5638c22eac5f3188d17162ee857d0ad9167e3438b6c89ff107c602808521c9117617c845c89c73e7482e8386897f304c1e492aa896f081c663448f9f3e290a246c88916be223443c8c131cce43d2071c06500ce038c00982028827104c872445d87223a1c6444449a10e43d221ad0f90d4a28fa20fc5771eda2c82209c085034e301423740ab8a9a4504055801516424b242b7407b8da601ea0cbc19715110fae0598a888773)))) (q (q (ReplayFast.packedGroup 6 0x8163e28be9040a15961ef800c844b0b3411244fd8fa221ba0f5c1eb09fa15920bac17509af066c26b41bb8c7a28620bac4d702ea06ea437c79518e61e62434c5ed21511eee3dd8a3e90c302cc534484784362ce22f9c30f227617ca19cc6790fa215f4045833890230efc04046518ef21dd452d8a25141e1944540480390f62bd4429887717aa18841088c9f03de08dc2388b4e8ffb2a2452d8a25141e292c534926f15011f7e31a86008f930f0c52540b7816e00ea3d3ceed0f4d1c56757862314263164536450994d228e45078a5b0e2a2892177c5810cfe116c780850905dd1eee5198f4514691ee612f885f113212ea0bac4d700ca05d485047b7804e2892316c6c71451071e3168893038e196a2f9c5f30cd91ed652187a9804e28e23c8c57d0fb51d86186830f0075073617181cc81ab035401d41d98bbe07623adca73004e29a23abc681166107662f0800c817f02fc49681d906270c4c01d474f8a8e35bc2d447439572218238bc5891665178e38b8719001915663108627042d134e39f8443145e13ac6b3448b911a0b842cd855889071b444a488f110f22354575900f198a166c2e785550eee0c0c1828ad91f9a2a9c207864a83ff33cc54241a186160e2a076c35704aa012c241848b06e902061808abc805b0c2c0168ae3010100b6185808704e224b41c282d11f0600b419d83371de21dfc07681ff047a18e42bb80671c5e060c25a410b8d721afc26984b481db021c1858ef10efe15bc0ff823d0c72042c03384b51c5d00b6185892d04e20e147c183dd010602b40b58b37005a174459040818616020419a8337182e0e141c581a10bc60032040c30b0e9e305c139833b0efe18e401d8f95015a0e1c3a1800d035203b40404743810a1d0c1f3474f870a0e2c38f81a11f0600343a1c5ed20b21e442b645e3815a05ac59b81550aee178c8734233976e2fac11944dba0aa0cbc2a584db0a991cde6dd90b721fe410a395ca61084a297238fc38b070a06841f345ef8bde003206bc0d70075179e17c8cca8a3731ac577803a8a172a4451792db14a9124e1398af2891f115421684908707003410f826f0e520b4a194c63508c215a42ec82ee84cf019c133905507050bbe2b785670ad10a8607085c30a9509d650c86ef1425090e62485f5092508f615081fe844317e417741798e4e1ca40064131925e2d7c60387b307a647f2040c1a91ae901f63778a98807701f401d407f980e108a01dc08100fe0032003c67d0e26001c01d81310dbe14843b64131800e00ec33e86331f9605e43608d090cfa00ec3198fcb02f21b846e887130cda0884098800c84431c7c54481b5828616aa0bcc7130eda182c2ff851b001a142c319832882634a7c544403b8ebe0bb4389863304420bac006891d1511001e33e8713153a00ec16a82ed05d604c40348007001a0f9c28d87690d82269452a8d090f0e24ec3f981790c32141402d8aaf048208f482b8a4282f306b40dc911f253a0fdc5dc923a800f1c4c33e8633000e19ba098c6df0a421da2003c03b05d60bb410d8241047a090c54e82d5040e1c4c13a8a550f0e24c44978bdd1582179c36086df1ba21d840da8179148604c46878a7f0b5e001c30c4179836a0ecc70c81791ba61862098ca43091e27d405c80eb01ea04c450c45e78e2618cc110c2210d6d09d67168bc90bcd00ee33e8713153a1dac3b8851b0e56003401d86e10e2618cc35f8221a1922a2201dc67d0e261dc428d876b0d823744291872b001a2994370863304ea19bc0da820704363a7c01d81410f0e24c44978bd5158208846388a7321b6035c648817c84eb1c4c33e876b0d5a37443b8851b0d821434291872b001a2994370801704ea05043c38931126e24bc5ea8bdd115e2b0439b8207044231c453990db24fa2a22110c777155e1e8c1a38a43071e088239bc05b0876102c85d8a7321b6153c05c80e1091d1cae3198fca8e3f43248654715818e07bc17c8ccb16d225ea381c5970af11c0638f871d00191b9650d82111b1d1b4e55387e915b2244c36d8ffb0e1a1e84366c4c31acd1ac63198f728d4f009c53a46a58c461884509904f142119c60138a848cd30c04524465d81c201a209bc595008e04da32bc015228115962b2861289e31ebc15d87b2880b19e43408398876b00342ef9050824b270451240ed8ada160441d403d8f6a1bd45424037810e12d2016c30b02aa24b41f38bb880232a44007c0271501003633487ab003245ec0078011001a22dc443802d0f0624bc5e38b5f07920a243d984f11daa171c46c8037076a0f9c0924037803245ec3c1892f16be003473d800f002210147a883c90f66171c61486eb206244742e5803d0cea00dc989805912761fcc16e893117aa22dc443802d1e7a40140768c790cf642443118ca88c5716c436687a08ab3173c56c44f18022003400788e7003245ec3c1892f15822d7c2028f51116e221c01687b117761ecc37585c7206244742e588d909e23b54353869706023734575880918a640bc5559217126913c600c917b006e0c5c71f4405803245ec01b93130ce644cc3c5892f15822d7c49b8af5001e0044006803d116e221c0168f7504220f2416c834d130e1ddc1828c1306961ec432d85c70ab20644385911d154e15ac3ec843f0af642421a5cbff0e1213c432e4345925e2b04108893715ea) (q (ReplayFast.packedGroup 6 0x235c1428bdf109e2f5436a8d390c910a1652489db134e3de47f540ef807e214c4578bdf194a39dc2888fea817b03bc05e81bf8a7e3d0c08d415d8256057433c87ed14a10576518896d13b6269c0ae8a490afa1e4452a8a4b17b203ac36791ff051105761d285270aa628c4095896d13b6269c2d985b11496009c52a86cf210e057459582890bf2081c0df861f10da21e446a866f1c8e320437583f913aa1ec472882848f4f17245d8445f88b63f3a1d2ca4b004e2954518812b12da276c4d386cf210e1a3406782890bf236dc29a8207105e077c503861f0cde1bac3d883a5143a0d5c550415d94aa25b44ed89a70d9e033a095c12b08be29248dc8a5502ba25b44ed89a70b121f443d3868703ae1e7450383530d5e28c23d3d1b90fa205742c4845f149a295450e8211118a1a143d3879d0d9e25241d2887914620d5434d48c582ba162452588bb9eb237d42db8cf08f4f46e43e8815d14aa1e9c609445f949605748dc8a55149a117c50e82110aee1b3c45d8bef087611bc2b785c701d623fc60948bb92062bd443f894b11730d347338c1288bf1a1c22f48b78f9a41ea29bc0f30165112e0f485370895227e3448d80913313d415788088dab1b540f68e8c8b0316045df80491d16334422d85ff2129221e2d980c515d121262d88e651cb520ee2cd862b18f2393c80287b08f4f292c2e392d28eaf3fec97d474f9a86364c56345378eea1de429b473d9092085a39cc6350c6e3e52332c661107513e629284f90bb215a228ac7ab143d1146013851484cf18847c341f5858a07d20aac14b08a1036618882668077036401d4145828a00ea0a5c14b0075034e069803a81a3034401d415182a200ea057c0af007502b6056803a813b027401d4015802a0552009c01302a9041e009810682e72abc51c416982e605a42494663816a2852073ca2501ce2a0232bc989138627dc54d80b5147e285487c91d314dd0ed63e6860f07be0f741da460f8f9a1f143e1872d03b1181e5b88dfb007517f62c98517093514ce3f58a2486e718341b94147828e00ea277c52717650c4e188831286e700343938c40868b1dd43d085330c8904e649b892f068a2bd45608c072036327c07d87750eee3ef46598dcd101902d605a813909dd0c6630b861d0bbe1492026c04d1372183c66c430f85f2188472f4237842208da067c0cf205904a617c8606821b19c454d40b5821a23244628671153604a453d810f0b2e04e453791ab176602d48248a2b0cae15542cd88cf0fe623145af89f713862624528827907860e5c70185b10b9631e456c880910660b5c0d983f2816b19c454d8a3f155e1b0454280b514a238143198318827319943318a3e821b0dcc51f866506e628fc19283550b2e17f40268a61025229bc8d584270a7e02e409c8135036e0434009830f136919960798a8486e70dcc5378663950a164425fc671153627dc4e189891eb202e434643738a620c5c3388a9b150a165c05a8373257d07565ba8e72825304a433881d4825319fc74c81290203040488c41d58b0a12fc6129049009a0754307c3550b0a418c3078cee83ab12fc60f858502122a6c87c8a850ba207542b48a510cca0c041cb8b9511c247ba32bc0b5150912fe32b858515361d5c3cd92bf1e26042468d913b0ad215bc2e380eb097d04260848661020215ba32bc989138627dc54d8a3f05f243e41ab8a2b0c0f07bc2fcc289074e375a2a2cc5b0d1a16bc76044ef81662a12253c4e30d0e02c42c487d10f3a02c41ab8353094d05362718687029a02c437f898113de26ec2c4843d0fa202e43ce83530d1a42d2271c0b10dc623ac0a6802709c60d4c8bb909e89c702c42c4879a89030be45f6445f8b6e16242e88b3116da3bf20a6c0b10b120532122c7010ce905b61e48a42829b0534058904908fe10f46fa85b71dd24a1c2d5414d816217f4340845f09020914006816d0cde19b410d8455007605342db85d70e9d091622c8675048a145c24c416d82da0032240c0b1209211fc043843d1bea16dc774915288bf1a04058848108be021c10e84ef21891206824847f0ba216dc77e445f81621a04824847f004e117c3be8635021205b41f384811e4a10cc2de907f246912062a3854d0b5e3ba427192d882db042431b877d209205340b681a90f4e09442a2848088bf19bc336821b08be021423292030cad117e013800d22ca17e40c4845f00764984977920a894f10f46fa85b71a0911fe2c8837386ae17f2177c35705dd02c6058835701660bbe2cb85fc82530bbc5f340b1816602c42538681170902c60588027016a181c843837312ea278c4d78a7314ce282c0948a3486e70dcc5218a31140a3abc7d343738d9e0dcc52a8a1900e611fc53f4373a10e0dcc4ba89e3135e299c0948a0a86e7421c331899b139e25845098a09141a0a241d186230d8e109c29383728cc70e9c62c8ce3155e21b453c86991491181e25380b30be7164c2bc42418cde09043b844a78162009c05a873c82db00540428662816305b41a980b320921a0465a808b0bf6164c303804b212e00ec2d28027094e02c20b6c353016641243408cb5004e02d418785fb0c0e05b42d3430d861a17ca25fca9b097e28fa300ca9b06ff294453d8a1523563392084c6350c6e00ea058c0b1133a04241bf450388c237da058c5030e72465c04180b10c01) (ReplayFast.packedGroup 6 0x46323a7cdeb1501183e5408a7516fa2a0a2f7c57d0b26165c3e6860f044617bc102847d0a131f142e38027001e2a143478a831a52296a1cfc39f0a1117be2f7874e8c0b164c30245ef8bde04ac111860f0f5615f42c482590b26165c013877b0f3a3cc447d8deb14b51e7652f8d1314251dee4698f3115051dce51e862920551d3e2cc800e8e871dec3a1887f087636a22ccc7cd0b3117be0138a850c1e009c541874f004e17bc540474f8f9a2e7a2f7c2230afa16242cb85ee8d4f283c0638a688bdf18a43d58259004e17bc3bd887f025618b64638a0e8bdf0c0409545658422204223ec7cd08fa15922ccd10b0acb07643e242238afa1a9a102c7cd040a088c0ec453b8b261a2c3ed44fb8e7e13ec3d4909e89f728c433f87db09f637d451c44fb94861064216831315c628f47c88a1b094e28e2250c38f0e3d11ee7e18a3e872b15943e2439397aa4804322424f8fa216243ce41db872a02960ed83931c26093c46886c713e626fc05288e718660f2423d91f90252348c316447b872a076c12788d1014a239c2cc8e050d0a2b6a127c39503b6381423d88ff0fa20e540ed8e05014a239c087868507721b0473186850a46164c3b9879d049e13ea23dc39503b60ee446c4395872a02263c083b9011202944738e050a461e0c49d87f3125e2d7c49b8af5126211ec1dc8d730d82128402f890f079a00ac3d883f50dd625ca250c3b9014a239c70285230f0624ec3f9893715ea11ec6b986c10756166c3d288ff0b5e05842c3869307ee0b543b686eb17b619542e3843b0b4a4a1c24842478056210a052c3931c2624d41dc85ef03b611ec6b98c330f0624c449b892f12762f1c5b78af516be1fcc98480a500d60f34015828923f21a4c12388d1242e23fc1f884270f3e14ea123c3931c2624bc5af80a5079a1b7423d897700b21d3a052c47b0726384c4978b5f19420ee46b9893715ea1fb498480a50aa61b6c48e804f0fc2304a052c3931c2624d41dc85ef03b611ec6b98c330db6241c3c184451c4a24c449b892f154a30444578af516be301c12381c70cb620946c98cfb154e029444b87d9094210744034935926a0e5232dc65b0572195249ec3cd245524d62f781db07721e1c49d87f3125e2b045af893715ea1de423d8d730db60f243f68c8d200224cc02c87ef24111d3e23d83b90bde076c6b9878b126e2bd43f6930912761fcc49c8bd1125e2d7c4988c330db6381439f89f315b21d5c3a78865079a06bc3d9908307e917be34986c11c0a17bc48383b9016623ac5c245ef88da11ec1dc8d73088a1a4c0138e13079217bc4a48c2d193e129c31645ef804e384c1dc80b30f66171c6fa85b7242517b62f685ee921f0ee46b9847b261230cc4874927a1b640ea23dc927077311ec0ed89350256381436a83b8926b381423d81db0726384c1e989350e06234249ac47b03b6381404591f9073a1b5447f867915ca2e14483447b88f60e52495c7cf1b0607643e0447b879211ec02c878688f72d2c23d484385ca0fd223dc3c90db62eec23d806b00da247223dc3c90f0e11ec49d87f30fdd11ee36d8c3315b220cc63c88df18260f245dd87b10f0e24bc49d8ac10fe611ec03882b9055e0d341fa81b301ea173223dc78712761fcc4978ac1126e22bc60985c707922eec3278c330db6381439f891d1b2600ac0c89001120e0fd41a68305060611ec55688e688f700cc63c8ad910862b54460821712c608bc23c83fb08f524a62ec85dd0019249e3638a8a924b17046bd43b983061a4a110c303077104062b7856902060404110403988c2118c01c49238e021db248ec6c70dba4822487c6c70dba27cc3ab8a8a812b172c04a49078d8e29e247fc6c714d9239e3638a5e8113022434948d98a6202cc34948d18d8e284a467c1d90f8d231663c807b03e2193202fcbff0e12017a411c2f920011fb63848b508f230be41d78dcb0f491d3e385906715750b9e3208fe082570b9c077c0ef0256022c96c46d58b1215e22fdc3c7035e0fd2173d0d901df03bc523896d13b6269c17387cd14aa17ec518868d017210f452545fb825603bc52385892092287417387cd14aa1b3c2bc8a510b5e25b44ed80771f16293c60985c7149631ac7ac84f99bfe00ea173c12b01de291c2c4857914a216bc7bf8795148a1a0450e82e7009a281c01f83a524920fe42a880b901c2046c0ce88230a1a41c463a43f9883200fc150854b033a02e42868e6b02350e962c490430542067426a84f885cf28c409580ef148e16242bc8ab114a105762c8895a81df14c4095896d13b6269c0ae808b14a203bc33f83250b261f6c50386cf14aa292c22f8a4923524924241812b12da276c4d38d931a8630a47ec8aa70dd61f9424540ef82560574077857d148a109c1d28a4b0ba20b9c2b484610cca0a121d2c12b02ba15f48248a1d011629443c8832914aa1d847c88ae3149d03be095815d011616bc0779049159a17ec52584e30c6631ac142c7610efd03be0778a4481ef122c55340ef943a292429891a9025605740458a5112da276c4d3842701de1f3452a85b30b6241c468b81bf15da246c36a8645233e2b6463c86fd154e3e642e58d9301ee33344a641bf929615543a740ef82ba287452487ad140e03d40ae85b1149214c48d4842702561eb4503803f017a022c528896d13b6269c0df816501de))) (q (ReplayFast.packedGroup 6 0x2ac3cd87990d221d640b78a38815f1eac0b68b6280cb1eac0b68065067228fc3d8894b12361b444bf4065943601e451d4029821215f409780af005217dc2e085c3164211bc7b48f5b0a9900a609781090096410c7df8ee9040a102c219806500ce038c3018e5d1f2a107c2e29121039a1a04439821d1c0a0954014893f0712090e4d2812a839b410c102840b1f7e0424097843300ca39747ca841f001247ac590904308160d642348661039a15f492f41cd839a04aa102c1091f7e15f484a856f0bba4392057c1090afa02bc84a856f0bba07ac8728924815f398c05781998afa3d7a057ce63025e04240cc840b1eba13fc0328661015d06662be8e63025e04240558de90cc21184057ce5d015e1dfa097c1090afa04bc7318799074a0d4c2e0869103d619840cc41eb8afa42542b785dd21ca250c219854c825f15f4084812f212a15bc2ee85f721ca3efa097c57d021204bc5b681eb040a16bc2e08219048641540164243801215f45b68e051ae623e411fcea504470e4c4a34219975204aa102d04309fe3efa0f5c57d025e0ca43b0820503d63efa102c57d06521d842e084330a9a07ae57f803a825f15f4084812f227e15342a38df50b82432c2be90db00121e3c02590e7010a020c33281990d22119c3b381fb002e04ac113825311961cec178893f0d7506662308284825f04247ae840b0b8213543b0812f0bb219943bf412f8afa0a8459081991fc904262be8109184a307c0979063229217dc2e08f5d08dd04be004812f03062a240f58109183e1a0409780b5030628941e4807713e22a0a0f5c12f030600245448183016a05c62128a80821305c408486810012427c55880b4821302d408480e8839b0e6423d41098212002405a8ab1148504262be81710d22042405a81cd1c0a0f245578175143507362be925f0efe118417b85690ade171c2ee912d096e19da0b8c0090afa02d4598812f039a290c8c483a702e24bfa0e6c425156228ec50d816d02e205d603b8a3c82e30ca4319925e825f02d4074cfc3025502064668a12801f1be467c400980121f3404081cd01d20864007808b0e621cbc0ec81750f89003e07487cd00121e641a987db043207340978081004e1a4439187210eaa0764006861b033611f41f0800e81d3073404080090f9a03a438d87310e5e16640ec800d010a135a074c08100121f343ed81710f8a0b440f587210eaa03a400641eb8f9a00240e68081116e05d404281ea82e31f3400481cd025e02042e385e103b21efc3968723116e08140b882230ee628ea111c7cd039a22dc6b9812f0446478411f8e05090108fe213850914b1088e0048d731c0a3dac2404171804e17ac2a5854702e2456418c4205839a02040ec8723025e1f3400487990fb61a44125872d05960b142d78e050dc6081415290da840b1f5c5588af6839b088c3e680090f32020410281d905961cc43df85df0bc204bc013839f039a0864823830b070a0e3482a83b3223e005428e861d08d6090a0e6c081040a076439881cd0a761cb439186eb004e286c85f823e873f0d840e68081040a076416587230f7e00241cf84fb147d0e7e3e680090fb60864185838507620ecc86d839f033908fe54082671509073611f81ef010208140ec872d0e6235cc39186eb004e2a040e68a84847f14ec3db4205801214ec3e68d7d1f72081404086eb044608fc1ef85170c2617542d78c030169088e3e68222840b1f343e240818f9a02042ed87c081031f34004820501020ed410c879906a6009c1f0800f209e04ac1dc89a487c304ac51286210c9e15943288a74876b1f3410282239f72088a1cfc5f5090a151a111c02702563f0c5424081804e02045408027147200243ed802704461a1c1c8cab11509088e11187cd040a04ac0138a5b144a200c96d42238a7600243ed86850f9a1e64102812b06b23f0c05a42058f861f041ee81d88103020400487db0d021eda040c02714720814095904f0012009c2bc8a851a322a0a004c7cd0afa16242cb85ef077a0ed40958605209e002456680810f5609642c983e1004e29d418080f520ea188c52f8a29084e31dc57540818f5609645368a671416188c180907480130ed42f783bd0f5615f42c48259004e002430f83e1210e41d453a40098c0a0ed409585ef077a1eac2be858904b2165c1cf871b0cf219bc10380090d4a0202004c5ef0c0a0e7c33c871b0cda10ec1da9087209e04ac1de87ab0afa162412c85970012183c1c88ae50445183e51b8eaf01ea1d0a1cfc6050b12164c2cb87cd004e0e7c1da90870c0a413c2f787ab0afa162412c85930b2e1e4c30783e10c5a29645338a79146e3a2406386c3170118b63c9862d02550f862cb83e08c5b421c1de87ab04b203d4575874310ee3abc5ee83910e29183e53d8a15152603d431187428c0b15f40138a75004e2a042c9802714b611142be87ab0b1209642cb80270c0a236c43f83b50256165c013862c876b08143d5857d0b1209642c98597004e0ed4480889514ea2a0452d84450c0b1a3c2af43b58bde0f7c1ee800d0f9a07643e087210dd608142c9857d076a29ec5468bf114c10ed62c982050afa17bc1ee87cd03b21f041da86eb004e18143078a588c0b164c102857d0bde0f743e681d90f820ed401385890b2e1eac12c83bd0dd618143a78a8b0f3a236c5b3887f0eee) (q (ReplayFast.packedGroup 6 0x1a3c3f2897d13d603da0e6c04d039a30a44a5891b0da214ca0f2c0b303ca2a12112d30f0e160f2c59d41e5809a02cc0b8419986e21d82091c4db005904360ed8aae81df048c20f404d945e0894532810d15361f4413a86d50b122a4411b804d1432079473187990542188411981eb087606647008fe7065e23ec077802d03b60e4a119c521046508de5218275021a2a6c36a8a910c4228bc0f7822514ca16241d3830f16d6213c47d823708e2380213ac10d15361f4413a8be307d509d61f582250b2e15f40868a9b01160f42069c0d30a95079653f81e514fe03d4222821118fe3edc46d877710fe09d2086c0e9021a06046fa8a88821b060420c873f044a2994368802914fe0434548906b088a394c476410d821a18cc66991ea84cf1064532827110e21bac3949214844b08943e88a9b0da228bc236899104ce2f5448b84d310b5099e1628a91044a1f448f48a4315360434074830b0da218842c98bb70c8a077c20c87a3071e0cd43c78355208e17f424b802d0fe21dfa112ce3b0d0a0b2c52182c50b260892119c5c1033908965178a9104222a6c11981df0da2099c3758f97021a1e641f5830b1bf60bc430382731c5608940ee42f1861618ec26d803b06750b2e71d868523d10b1616285f323d10b162f98a9b021a18cc5218fc319a604aa152c7d11f7104be2c98196821b0a9454d8a971b860ea436187a102ce188c08689ff1322038c221891911e245e42da410d8a620b12071c07b00120b1403d810d01c6002454b9147148604bc180832a825f01ec00486eb0596038c086812f152e451c521858916da28bc178888d1c9a0cae095830b00120ccc54442f1801216243cd8355143221e413a82070cde18dc31a803b087a2a22162c181256d0a962718a8885231edc51742758cb229fa102c3130efd04be004810d05961bac0978e6300522f9c5a385750e7217dc7df412f80f60a44544410d81c601ec16280271502038c03d82c5004e0a92071c10d00f7038c19e807b0f5604bc7558a930672198c17c812b0bca483410283d310da1a62097c07b025e038c19c814d9526188c05a837e825f01ec549812f029a0b42097c0e3067a01ec05a89110b02184421386631526188c7028a2b007e191447688f516be22c423b843b1826171c84a40e385a21eac48882cb0b121e6c0718eab087a0cac084c32d0efd038e03d80e3025e0b4203dc07b02120cf42c88ab105e10426377853104ea01ec08482f1062e0ce495e42f18f560b2c56d8eaa84eb1bbc2718a828213165c03dc6ef00f628a427182d081e3364c59e8cc480f71bbc3d5827500f60cf44f98985137e1bec37e83c905e221e42cd85cf01e2337490440f181e22a0c72481088673060c16842f185c6223424585fb154d01ee7ea82cb12221bbc2c4879b0a620bc41a983c914520b8c19c888916be304c2e3807b06ea33741a54375875647ba1a5c9f3130a16d203dc6d70f462a0c03d8d8a86730fbc6c5830b15060cce3bf843d065b18d431b803a85e316bc17882d086330f340d7913485e337d4682843c85a32a143778a8285970b2c70286e311d6060c12142cb950a002454186ef15110b167da8a90854b1bb45414291804e060c8e2812a84a702b419983bd1732146a125c9bb13de26041e48128840b0e747874201884e381a0e6c18301d105d6319877f0ec20c34259846104020dd20a9c7130d71035606a80b6825f060c2c484be81c719c409582fb062e27dc4c489c30cc62a6c1e184df05120e8c5378879086a4b3c0888a7b091a3222056d10f066612ac36f85bd0b560af40a8407b8616060c21e85b71bea2e1c57f82910159019650d8065148201ec51d8211140a275c4b489a30f0e24c449b892f1276246c57a8b5f15821fcc51c8027148605b40578d4b0696328402c82dd069a03c436940ab83b20e5203dc0651482286c51c80ab1716281407a8a41004e290c05786eb02da275c4b489a318fa0b641a687770ef20c1410382b90f0e24c4497893b17aa2d7c6038bb30fe6364c2af8aa7101210ec3ec867507f63de45198153147e0b8c3228f8500f502ae51b80651482286c51c8027148602bc0b68a050156038c319877f025e15ec519412f85ee1bac4eb8969134600fc3c58937125e24ec42988af15821fcc4c38dcd1ff244bc10386770876118423c8477062613ac2608a31154e0cb41bd40e3946e290451c80271486286c4eb89a3147a1c1c382857b146600fc3c5892f12722d7c5e8812e815728e451b80651482286c0138a43015e05b450280ab08be28ca055ca39146e02ac39f80271486275c4d1803f0f1624bc49c8b5f17a2038c51e87070e0a04be3d9922d0fc1038e5608b5f004e290c32789d713461a5c319877f05ee37347fc8c528157009c75586330efe2f6417b8ef280cb0d6450d80ab01c628dc3d48a4302da01943758a3906723aac319877f025e04ac0c18737062504be3bf82f7148615f44708b948213060c09540e3940a042451a87a901c6290c0b685890daa28e451f89b102e904260718a3301ea00fc29885270f52290c0b68a39030604ac5648ce510f621f443c861f10a622544a4855f0f6210ec37586770cda081c33c8ae7147d038e33f85930f3502ae05580b3147102ae50d8a3b06b202ac2c6879b0d0a28fc4cb87b48157286c1ac8a3b140a28cc4668a370aee) (ReplayFast.packedGroup 6 0x52c0a084a900d101ae041871e80a717ac53a8a0f01e203da028c5b11c650116027801d1e2e0112027c051009e014c035806d00de02a44e981b513f6024473089eb09b202cc2c4808d13be1a2c11a8126811b27ac0da89fb012202cc6fa8419087a02e40e581d113ce01ac036805100de013c0298e61011a023c049844508ea22cc41380f5022d08d60da89fb0152274c12783530469072e04881b513f6273c13381ca846b08d44eb4267812206d44fd89eb0a6e275c2c88235874e08d448487a4846b0e9c6d98be11f3d074605489d3036a27ec0e8835313ae0be41ab89cf074e08d4446886d0642316405c89e31aa635ea0e8c1d1036a27ec035806d00a201bc02780530122398400487d1024e27fa0e8c1b513f602445cd81ca824f10944fb4091836a27ec05489d303a2275c04589f70d022db404880930b261b44093891f0e91074626c826713ce06d44fd80a913a6023c1e491350ec6222c07a8125139e276c23f81d084cf136405489d3036a27ec340857d16da275c17c826713c6123411a426789b206d44fd80a913a615f43408b6d13ae1eac047853113d62f640c180eb0d9e1d8a055c7cf1256360c39080aa828b0514034426581be37240fd9114815302a40da89fa846b0e9c6d941cb816627aa054c0a9262a0f2400489fe81532234428806b00da0144037804f00a602a49868e608153072c4eb805100de014c036804f00d602a411a92088397072c054830b13b609944fd808b13ee038c048808f077e3c2469383f484cb072c18589db0122023c1df8bc307e908e62168546839702a40e581df00a201bc029806d009e01ac9048e97109e2f5465d41cb80a201bc029806d009e01ac05492090396275c11ac1ef254e2fac74b41d1830627aa0e5c0a9036a27ec0e5833b071e36cc447891b03a1072e0da89fb0152072c0e8c1d1011627da0e8c73f01c63c220e5c1cb139e02e4046808f1232208408f41cb815206d44fd805100de014c036804f00d64824048809306aa26a406f808b13be278c4fb80e303a21d1a0dac78712761fcc98a83c909b106060ed87a0815306044fd809101261e1449b891b01523d8c4fb40a9812206044fd808d01521e1449b885304c208e20c0c1810c66022c4fb8fc319a6276a0c0c091012606044fb86d10e92275c48c88511e8106060c080a90c6608a4358826503a5060638989d7015218cc11a8181039606d4130c2070d61072e1c78091011e213c42981cb111e276c6868d98846b02a444d86b1162a10441038313036a276c001884e83031c4c4eb86330302081c0da884f0396276c1c586b91ba205244f541b583de02440468234830302a4358412793be162413440a9830227ec33c89f7045202a40938851036902a60c089fb0cf227dc048808d012602a4103823910a224647b140a9830227ec33f89df0cf227dc319808d012602a442a88511162246423c843b0cee1bac78440a9830227ec74b8ae30cfe19e44fb80a9115a06d648c809101263d8a054c30b13b6277c319808d01263af423c84270c8610ec4f18677050602a43758cf483031e1449b88530f0208a4048808d024e08e474b820703be06043c48937125e22bc5af8ac104c21a54133833b071e06d2133c63306161d844ed8455050630dc4ff42618c66023404987130cf63b8c33b41b58f0a2f146d94197885a15320c0ce970452049c5718761017202340478789126224e45ea8b6f17a2047c4e780df13c6060436086430a8216bc15e89ea830302440498d7f13be19ec0da89f6825f18cc7eb404d80d2436c5e540198032013409780a981520e9c0cb8cf3153502a602680190b262efc5214019809a00640398a7303022a6c3e881d71b0a02a450c8a430afa0be47f48a7e8303006436881810c61065e2c490450099006600c8a88827b23b432387a303be0e3c8c540199bea16dc2c4804d094e3c9494f92351dd64b1400c8a7f04ce1b047d484508153065c026400384c2306c01081cb11060e7417d896f0f4a0a3426587e70c7e20b4449813d0152000c0e0836c84c32f741ce839b0f4904f660d8883246e0704054cc1b12de0a341ce87a50996072c010880510be1f9c416888305f6325c13080a9027a01c41e0827f246d062e3688a6e82a7271c4c68aa8824b220c55783c30d8248dc12e818b03b604940a9886105f6316c2d78bdd073a162475c42c58d0e1c5a092cbdd073a0bec2988c59024a02cc0a9c63302a504965ee812503ae283a0c5c2fb17ba0e740c58ab114de3164331418b955e316c26588830786303c0ad82fb1dba072c1ce8bdd246e0c8400f8c79017216bc6bd8b2f038218fc36889c3031629ea0e5c1cb13c60b144fd808f059602e422e42cb887a27aa162cbdd073a0bec6de81cb13c60e743d285af0a96153c20c8787126e22bc2c38ebc839733f426c896f00da01ac027888317ba0e7417d83d3064248dc60780c10a6a04f4449882d10ba072a13ac027136d08de1ff840083cb3aec00641cda43239c42d541078aea2d1c0d38106836b1e0c5aa874882f7189c183892082c7188c402880110be1f741fe8fd10d461bcc12f40b782f605dc0da84b3016d057e0af8163023d053602681e5064a16040e68a8521f2060c0958601029a04fc180861f10ee21e4119c8e112924b420e6c1e50cfe066402681cd15c601ea07bc9b70792))))) (q (q (q (ReplayFast.packedGroup 6 0x283c23f8d4115021a1c5428009084a00620b9d043050235ea014c0090b12006401487d1150a1b442128a81209205ca014c009003216244be87330f321e5452d83530d0e1a0451c802915020be453a8c7d088a0e7a0b8c1d7150a002400c8597209205c2186cc5b1472300c54287d11b090ba686b87b081cf081c067c3c9019d023e54086f5144a0f2410880e7011e1ec20dbca0f12fa0ee41e88a751cc61a9a099c30d0efd03fe0db80ff02650ace221819685573aa42ba8b470cf61c742b342818826107a13bc3512295095e01d854a84a318d424a412d825a0fc2000c0010c521bd492187af1292251c61689050caa13b47084001969632f45e0825116ca064c12788bd04d21bd470882570f461e840b38281097a06d4000849e84a318a437a825112963cf482582b309062782128c6f512362bd43a282ab0fa907360a881cc80fb038c03e4155a0aa24b205bc4c70107059c15e40638106053c05b801706f2018c1858251035216b420a877e80c70de405b8017029e018c0d381cd0a8d018e1bc82e902aa164403181a71dd5018e1bc80b7010a16746b7854f04ee018c4ad42e9829e0de4174415582aa0de605b921b096618e477590ff04d6499c15189cc82ab009c0a781550b8e0ba62d381a78b5e06020aac1db23ce488a05bc14f016e169c8f68027062605541358d0300d502de0aa83130352069c5c780b71dd50556189808505d206a40a7838d06f2055203ec07d152902de0a783871f3a12ac2a180b700d109de00b808321fe09dc2a7905d139912160a885aa89073bbc48b44819d4215b223eca8118be296a23bc62114d5006e1448879003511d6136819688e3109c5938645051a0ed2235c5b108d3094c0cb442394b618843288445193e240444a842282a725e41e88a36811f25243bb88fc805f00bc047406f805e01ba027c04f02a5058e027802f02c5119e017804f19cd117e0278f8888bb013c4624451805e013c7f6400f805e013c00741bf805e013c0df4443809e00bc44c443d809e00bc3ab4129809e00bc09440cf805e013c0674435809e00bc2fc4139805e013c09c4433805e013c41d440f805e013c2a24401809e00bc24143fd809e122a1fdc02f009e1b4a1f5c04f005e27921f0c02f009e103a1efc02f009e3f321e8c02f009e1a321d1c02f009e0e8a1bdc02f009e0dea18ac04f06290ee6027802f0d5d04b6017804f02590ed60279126874b00bc02789d48233013c0178118873f013c80e439b805e310a1bfc04f005e2caa00dc02f009e006a16dc02f009e0b6a1bac02f009e137a1aec02f06b90dce017804f1a290dc6017804f1d8d0db6027802f0fc10d5e017804f1c9d0d3e027802f18a50a26027802f05110d2e0178f98868300bc0279004867f013c877433d809e00bc81e4339805e3fca199c02f20690cbe017804f1fd50cae017804f12290c960178f7c8643013c0178f8c85e3013c6ef42d3805e39a2165c02f1d450af602785b4850700bc3f1427f805e1f6213ac02f0fb909b60178ad484d300bc0278aa684cf00bc027880c84a7013c0178808849f00bc02787e880eb00bc0278074846b013c3f341d1809e201202ac04f00a9072e0278800836b013c56c4197809e31e20a0caaf213d04d651d824b144d049e2ca826c81fb1d7416940f7a1b6197486e40f38602294a056ca9d14a62a3c3108b9681531a0c3198372814f160c2f4845b128a15bc31b8ea08127013c017888306022acc70183d31c9224cc80084f501fa01d405380a310be224c6cb836f05021a7201ac669200100ce3b0858f01be065a017c0f7005e02b44e340318d06116c2c18100805f00bc56080330062002464789ca805f213405489bb006a26ac0938033005e00242c989cb0126268c0458bbf0282270a049c04f07922224019803112a2340462d8aaf0ec621f40b087ef099622544aa85b4806b04d401a899b01262ac44d180f3136d00d6049802f006a043c0da85c7136e37d42db843d083211dc459885703963bea0dac127136600c401a856111ae214c0da89a3039704d404980a9137600cc0178589209205020dac035024e22420a0cae7133d04d604980a913761b544e14093824e26cc0178035135e109c23b88a9180e024a093c0a9137600cc0178035024e3a2c4d58135133e05044d7842708ee22cc42b8ae71386052e2be8578828302a44dd81271d1615dc5f18028826b04d44cd80a91376049c019802f00622b3434089a31cc626bc17c881c826b02a44dd8127006600bc018858519b2268c17c8141026a267a0a0c6810f1904d60f789d0824f00243e8857d1396270c3688135024e267a09ac0a91376412455789a2824f00cc017803115ce0f247d2884c815b00cc0188b8b191d02a605480ad04ea272c019803523862fba056c275139600cc01a89a3024e270c05686ff137e2fbc4e580330062240c57a887f129604d41a789a6826b0c2c3278ef10efe18e44db80b304a6054401d85bd13fa43fa056c6210c9e00cc01a865f11f62bd44a58ab30f621ebc09583bd0b8e26dc0599293015a26fa093c275084a272a08bcadf04e60a5207bc275139502a64e38033006a363a049c55312a9024606f8ad104ca011c1a881b70ec20cfc09a408f860644f2046c67b188e0b0c5cf406f809e301c74180f916be13bc3d984f106823d5a036c27304d6) (q (ReplayFast.packedGroup 6 0x1a20c4c7610c0d06163438d40830725f453485b10369027e49d87f3125e2b041e3809f07e1033649d87f3125e2d7c1ab8197036a1ec422188331d6100961088d48803b0094171878512761fcc0ba893712360374429801d125e301c2d780cd1e1635843f58197036a14343cf883311820fdc0d681850366074c5ed818315120624273850f1e0a296c53a85db0af618520c4c18904a5074e460832509d2062615b8e790a25060e171878512761fcc49b891b02ea03343f5879f07ee061406e8853003a3c2c0da8833036606b44f08a83032e35844978c0717b62a240c185eb14ce156c2ae84e70226094c15b8ae6830714341de85af0bb618546d5857b1502295c287803f1d9e094a0bac3ab259503363c28937123603741718853003a0f1c06640dd8dae1b3200ec01d004208ea066c2bb077a03341298cdd032d033653484f50dee1bec27986f115022a246108a831b56176c53a402594d21e1449b891b12761fcc17183ef0f3e1fac6b384eb09860e9c1fa8f8505c224bc560893116de25f442d81b5039620cc40b80cd035e027c3bc83050672032c01240cd8f0a24dc42982e30366030c15c8e7881871d0427587a30173094c1d48196816b02d405c8a8e816b2abc265878512622f745ea81ef13020e9c36e831f1cde0c9c17e82ff0c9205941ef81cb14d6205c13a80cd083a02d452e40b9802a009c1258a90816b07bc236853113021e144988bd517ba21d47fe80c3063a01540cb834b1142192421582f9046d024e4978ac116be24c478c82090125004e00985890012006405a898107a202e47ac8a80816b02d40098589021a0c5c27e80150b121f443ca88eb01ba374205ac0b500120064009858902ea16dc00a40b5801200641d380130b12411405a8d230c7a0f2458f87b10dea26241dc840f049102d60098589208a043400480190b120c5c00a89b1084a02d20bac3a705f20f240a6802113120a7c4b2414d9d860f42059ca3d018e284a058c189157d01ee03d81d7002a14c40c1812b0c6605aa03dc14d016214c4004801903a615f400a80b303062f64824812b02ea01ec84080eb0012006443c8e4883a70054298818302563f0c004814d0a62006405a8a1521f22a1453d818301ea04ac3008e490602188c43b887904662a4a0a6c0b10a62022e04580128163053429880b103d61f440e9886f0afa005405986330cf238f4389889b06b20564120910509a231ac88b41d3850607aa058c009003202c42cb82c702da074c3e88703081228ec7b880791435074e0a68009003214c403d81d2858f14c400482c71562195a163c0b1050714c43818012816314c40048019002a02cc0c180b1025601941ac8399080a3cd20a6c2a50a6200242c9814d03d707ac095847b03d604ac7e180090032262405a83751429090e0f785e6829b2efc0a6422b8f9607fe6c188690bda0e520f5c531037d075e298801283a728f45c687ba837f060c00a41b78aea334433f84d08323144c02a88c280270024059801282e30b1c0e940c98182032423a416b83b626920b1c2830e79048e0e88866823b116428c8498822f0e9c1938e6f0172192420c8828811f023c5448015150e1e1c49d87f3125e2b045af83cd0056045c3d983f507e21e7c0c8834d069208ac3bb8c92822f0054543878712761fcc1e682dd12fa166c5e38289125e2d7c3d981910056045c11a8819032e1e1c49d87f307ea24e45e8892f15820b641a6834905a608bc1828ae9023a032a08bc015150e1e1c4978ac112622dbc2d887a109923552047c015150e1e1c2cd8a8912761fcc4978b5f126e22bc53a897d011e171c2e6836d11d2238c16b8ca1079620e44538a8105ba0fd402a81b30b622ab43d08a5b098a3c0a047c015150e1e1c3fa8a8880d719ec38d808d225100b600a8e54805318ec08b40158012004e009812b003200a4512897d0f92005451c81ef05f610d200ac029002a2a1415287d1002604ac51287ad01162a04310802d14d201ac7f38173087617040f5402d802a2a1404587d10f5a00a415280130a621ff200ac6d10486004e00c81b702c60064014897d00260d5450783c9002a29a4047802d14ea17ac347806b150a03c4679840107520eac5dd8d4308d6300a047c01306aa0e3c1d9905519e62a143e8806b0a4215f467f819c802b004c1aa802902c61624091801500d729d40148a2501160a942118a80802b00a40b18019150a27c4047401382c6006400985890f321f44542842513e22a02009c02902c60c2c0098dff1369004e014816300260ecc1c78019144a0054507905b040a18cc5408425150a1f44152879914b615f44668a74802b1eb43e881fe80270c2c19b8335182e06840358b3702d6004c00a80d082c706fc51c8a830c461a4c1b08019005228944be81711502022c54280e31f221fac6798919122e0ea41d588f1120a32ec3d081e322f2020c0308162836f06dc51c41bf8d262aba0dbc029144a25f41e4812882e300a48468a2480a71bec1344029836e2a143688029061a00241a98a810d02006453485b30b6225f40eb8a3902e24124507857d0b2629d42f58a5b01e2345c16d81bf12361d1437586fd00a5075e1c881b786a62a040458a3903ae1f443408009036e00621a9c02900120064534897d084a2a1434387d103ae32d45078a390503031c1e840298052) (ReplayFast.packedGroup 6 0x7454480ab12fa0e5c5d483bf010d00760078a69003a296c542803721b601fc0168931079201645ea892f15822d7c4be8bc7051228e43d886eb0616022404887a10d820ea41c78bbb00d61b6c0cb81cb00763efc19d8a7503be364c4b58253005e373201dd0db01c201a470e8521007612a455184e081230ea41c78a6912fa1e7c04184b9098e01a40709269067502261e4897d0f4a021e49d80890fe6122203fc015150e0f244be8a4b00fe0c041cb8785126202244418edc806f00dc1cb8087149500de01b827b002a2a1c1e4897d0f0a022602c8afd0579021e01b827b002a2a1c3d5801d14b625f41c783a7010628e4185878500d624c4370826b17aa0b0435c861f195100de3d5807f0f4a0e3c1d38a39061601ac01b826b058101fe5d48a4a806f1b84033826b0ca61aec3be8639096a021c25087a4803b29a44be801d1502003c542807f15120f24016892f12762f1c5af87f3051232343d88a3915061bac04485af0b82436c3d28ba90dc20e3c525830b04d6194c38f86bb0c7200da044c03d0a46161c0468615035a0fc41cb8a4b02d2387203fc03d0a46161c3e7903b124e186c03f87230e423f04339407f807a1f3c30d85af0f8e066c3d285d5072e0e9c5258a390616037c14c88ef0edd01ae00a8a870f0a24c45ea8555002a2a1c4be8a830112060464b80b71c0d0076327806b0cf60072035c64f003a02445348587007a148c247806b00fe2a243e7871b0ed2249c14e877080d7005453483bd150e01ac3c28a8907c624bc1898b5f028a1ec436081db0dd6035c319865321b5024600a8a8714d200f42ba8a750c9e161c4be8091144a003c3c28a85126e24bc49d8bc70a46214c5af8ac10fe6123c0358a890792119c6c987b10aaa01645dd8a390dd61d840a286c10db61b1c3b68235069e0b5441b881b1e5e0fd40d9811307c1051600a8a870f0a2f1c4be8a8908ce28e4498855517aa29a43d087a301060e3c2639269220d01ae29187cf00d5024632780910a46007600e8a848123003c542807f15121f3c38d8d81119d01fe01e857514ea161c4be83c9005a24bc5e38b5f1582119c3d88a390dd60244507868f18fa0d343bc8207057e01fa072c015150e29d44be83430b3608ca046c23904ad00f6046801503522a1c0ec803d028a1e1c07280ab8156292a072c93b0fe624bc560893111060efc07241a9801e2a12085c76b0bfe1db2072c301072e36247168367040e0392046ca890b8e0f240eb403d828a171c00a8a87077a06a410b8087059a0b240468209151217c45a58cd7007a0b4454086332272042a104c08d150a085c1ee823b1495023610b83bd002a2a1c15d87bd07ba292c180820914b6148c44f808d144a2b145404209802a2a1c0a2821705761ef42ed8a7507ba292c18082c3054e0ef42e3897d08da1e244988937125e2f544578af51582301c6c488c715923c3407d80f9045a0824512867d150211f45f8844506e6084c1cd84eb18c9082600a8a87149624bc5608ac901f203ec4638d8912fa08241368831072e01640d98d6a845b3c343b587710d821434172826d04ea1fdc13384410ab611e43ba8041045a191a15dc5c715120ef40ebc01503ad085e0d481d907cd05163758015150e25f40a28a890bb6076453a87230e621cb45428a8115061b1481288f30f09051637585c716c200b2036c27104d601b400684a5095e05120ffc6db0369079e5d08256837b188402f843c81bb2a243e781fe801f0054543897d0da2037400e82170f0a2bb448d8af504260c0c497906b164a369c56081e7068e0f1c0078cf307560fa40da84c10e91037600a8b43150d007600a8a870da225f419f8a4b15021e1c49b891b01ba1d140de8f611806130c00e41bd802a2a1c3c3892f158224c45ea862713d20c0c1728647130e0ef41f481e91512325c51c8a83061618cc39282bb1b5503765408015150e1e1c4988bd512fa0cfc52586d101ba1bc45418633042e06f4313864703d228e418586068577366413881d8842f25f400a8a87067e1e1c4988bd514961b445578c0314720c2c00e83bb22f100764be8015150e0cfc525878712621b445578a3906161e8c1d4838f1806059c49b891b125e2b0415d8d5117aa06d4422801d164a0b8410b834707d20f1c3a280c30e910b8600a8a870f0e24dc48d86d10fd6359c27580dc85770054543878712622f54368877718061e8c32381670575037600a8a870f0e24bc5608b5f126e246c498890517aa25f419f8a4b0da233cc1d383ab075228e418582e101ba350c1e482e5061a1ddc15d8646861b0d1c80083fb106a099a172c9e906060d1a170c6d118ae32ec70386230de6131c0cb8859116a383c35181c104bd0376601878719e60ea41d583a7071e24bc5608937123624c45ea86d101ba1ddc181864722f200761da81df0452441c00e40dd8da2354438883eb121a244c1e381b510960d1c06e82c793d2085a15dc015150e1e144988bd505161b444be877703860c14601864507be0a7e8bc80828507218c172424b884219040178920848324bc6038937123632cc6418d911b8908ee0138015150e25f419f419381f60d240c98cc8846f14fc5c180ca84671e1c4978bb3109211a20f5c3110e69075e72b87b283a71c4c3b640d78a4619ec38986330b0e123c32986b904e6151c2a5843101ae))) (q (ReplayFast.packedGroup 6 0x2fa08ec67b023905de31a913882e718cc306416f8c6610e20b4c637108d001e013800682bb30bc06c415192b203620a5c5a5001d05162d4800e828316b4007413d838a0aa209cc6330cd900260048ec4826b002475f40f3801203ca027c009009d02b600480ac82570024243412580123bd2090c0092471001e004800680bb002402e4113801242ba088c0091cfd03be00491f281db00246ea40e98012433a072c009220d038e004835e81c300243e940dd801228b206cc0091319035e0048a9481a7002454c40cd8012298a05fc00914f902ee0048a70816f002452040b18012285a054c009151d028e00486948143363c526409f83ee4a42044c4470112430a045c0b10cd9022632d870e8103189431383a480f71a24023859520bd01b66b98785126224143508a29158628f2031c6b900da1ada01dc24f1225006679386ba80271e8c7018ba90db61b744a48947057a2354441815b0242317a004c07b00c604ac01d8009010228d2004c08900f600ec4ba801300120bbc505400980c604ac0048019024a222c43b839707860fc4724811107a10226031812b0012006403d803b1442022451a8013024a222c7258a6f01161c0c505408b80f600ec031812b1442022451a8009003204944458e4b14de0a9452b83c3072e0fbc16b83f1128e234c17d801312ea0c640a58a67177610d41d1826703c202ec0888f7904e9022601d807b00c604ac040c397010200ec045408199e629ba01dc0630256002400c858900761b543e882c50f2a1e6404483550d9e020404f88791292380c2e381c9001d027e031812b060240a47248e812531022603192d70f4600ec3e885890f2a1b04051403b8076162403180890b42027a044c03b0112003c23f85891eb216dc2538ee91362472c054409f9176003a01dc00f00c600ec2c488ba80771624031812b0012006401d89ad0f360f0c04f87b30b8e07241ad409f807626b4031812b1f862a344a48879232900ee05080630256027c18080090d9e411c1aa80190cc626245158397007606dc2468a8d07e20b7405b81af134a09e438484cb06f500ee031812b072e262400480190d9e29ec09f887710f2220c4468949134a09e44d083f11b26132c0b0803a8143018c074409f8012006403192d719e64afa044c0090026427a040c7d117362f3436a80810b5e018c10c40818aee152c82180ef02e501de0e7829280c706fc04f80770142022403180090b12004c3e89045054a006428a83c925f211148db8a3d14523094040409f80c6027c03180e300ee02de00482f3003101de0318089151602dc54686c31ae6002400980191d4a427c1e48b5f061601dc09e8a26816f02840448a7700c600242c480130fa2411400c8a3b1f72289c6128515142203d400785b707f237d2055c02f039502860508063015608ac00c8089016e04d40df857703b635cc1c989471826171c590846f0f4216bc6bd904320c6038427f90e71f0610c404683e501b201a205bc0a100c602ac1158019011202dc72c81bf03b635cc10883c9072621dc4a388b8816f02ac0df806303b6022411580191ae60f2411187b08157009c03181db037e02246b9823f0031028e475800e8143018c04f80a1011206fc03181db0aee35cc0c2859f045628f47b8801902da1e84229800f0b5e127477f85aa81430224009409f89c6003a048c5bf001d022600781bf0daa002403185b71bea3c4c90c81cd0dc6174c31a840b02de0b3a031c1bf1de2018c047808880c7018c778809e80c71b0468486c11bf602846e8830b012200240078063253e00343948140804f009c00740a181221aa47d7800e81133bc40488089014237ec18580a30d561aa41c482a31b6a02ac21780690dd2080c0bb8b150e321d343a8874b0a96089c3cb80ed110102ae2a7854702ee0572051cef101120244050809f801e027c56940a18626336c1024091811238ac048800f013f09c4135806324fe43fc00685011f8e12141c08dfa81230224715800f01221df464c8312812337ec0a8838c811302241be8ef11bf6023e0a8800e8113003c013806307ce022416481a120aa12ac86a40899de2018c01383e70c5e023c2d584b3040a02243198589002613f484f408f8b5e43fc85b8c2b017d02262c880d2810f18ec0f5407f8256294a038c019153901ae826871e808318ec604403d81423a9a01dc3c306660fb441581b504fa3b6201bc7750c8230ea016c1cb07be205c11b401d80560fd200ac64718e220540c8400f801e2a1401683c9002a2a1c00e878712761fcc4978ac116be14c44be859b0f62304c5dd8037075200ec2a98d931092039406682b9169100ee00a8a87003a14c45428787125e2d7c49d87f3005a0f242cd803707522eec60987ab12fa023c5f98197036a237c43285cd00e2091a01bc3f10f460fbc3d287ef03060cca016c015150e00743c3892f158224c4441897d1512166c01b8a5b005a143401d8a7501ba2fcc5258397077e0c045648edd06d2027c0cb80a3168100ee3e78015150e00743c3803d12fa00ec6968a808077149c4978c07126e2bd44578931088a45c409c81c718fe11cc23c80f90836010413f87f8805b2a243e78015150e1e1c49d87f3007a00b201bca890f9e0054543878712761fcc01e8523005b02ac1cb8ba9077e0fc42d79006803b06a400a8a870f0a) (q (ReplayFast.packedGroup 6 0x4360f786dd075a35c2075c07101b203bc094406f804e01bc5398a3512ea081a037c06f004207b4018810d02e61e24498892f15822f745b78bd501d601cc5328a2f03de39cc5938e950f3e39ba075c57f039e08e411380eb089105ce389867d02e60b9c14941ed80de05443c38931125e2dbc5608c0710ea02641038a7f04b201440f642058f0e24bc6038b5f012a08ca0f6cc81073101be521810d00421e0c498892f158201bc2bf81cf0472089c0758e3880df301c5608b5f12d2043c5218b6f17aa28dc0b192eb012a01440f6822900de171c1028a33084e08dc36e82c10f4507b650d8b6f00a2290c5af8c07146e02549758ac112d2043c5ea806f0b8e08145198427046e1b740f6864c846f2dbc0e58081102e018411b420594861c4c31986970c9e1cfc2ca8523044605b46e882c90f620d3c8438dcc820319f40808039047104360868a430f0624c45ea8243146e058c51e8969125e2d7c60384ef012a15542194021804e008405880bb016e01c406c8280804308140108975040e29ca059c14b036e095a010c021040a02cc50c8961040f1e1c0a9cbc708cd031e0db824e816718cc06381510f0e24c45b78bdd10ea02647ee877f05ee332c01b8aa50a560b4c19581970b621502010c20502a6076c0a887870f4624c41d78bd516de073c5568021016508160a9873f148628d43c38931126e24bc5ea8b6f115e2b0412186330e2604bc519884105fa19f428186b1040e081478c8a3085fb28cc2138a0512d2154c3278a1b06fa2d3473e843b09ce22fc46086771146081c2278b450a5207b45c181b48487090c1ac8a328487076c7578c7082a7054c05b80bb016201c467180be82a70e441ca839105fa054c50c8007145e090c3c54153872205443c38931125e2f745608c07013221d41cd80c705f2179c0a9803719610e6e506884901f60e6604089bc84872bec121439185fa281451b816301ea32fc3c3843b125e2b04032816d1326016a17ec39105fa0e564ba8a7314160ee453342fd83b61e8c0a883ad075e06042d8819705fa284c4e28a0c85fb1e1c4988bdd16de031c7ee82d30a7e085c17e43938b6606a21c8c78712722f44409892f16be28f45218a35140a28dc0b1855501e20e36277843285fb2a9444382fd05fe06a21c5c70517b50e26494814e838b16bc109413182621e1a0a7c1c50426053c00640b394be02cc6bf4387948e31c452242b7856e39e2060c0c10a7d0df65028a1b16e628ca060c45d01820d2a0b1ca350a4e28da07cc787125e2d7c1ea8ac120020f4c7228ab31c92114402980f90aae058a18dc2f9154901de18580e300ed00561e28dcd0eee0052010cbd5004232bc5b7862308960b4c44982ff035214fc18d917e8047188c36581ed0c8d0086364837c803f008c00f802120c225a20a8c15112d10b2e5d68978849b2dbc5ea846d1afe31c401e87750eee0b2c422824c870303bc3d8437d995e065a1bdc4271cf90de6499834e86eb188c536435f8c320d6e94e821286b315ec22d835483233d940c84355839e15a20cac3f5032a0fc2154c87901e620bc87a86270c4a0aa21a9c4c90996330a17ac45b05ea24a4556434992161c42037c52700dd0d0e0ec800c806b00d407dc5cb01f63322126c347112609342ac8229014500ee0c98dcd00750cfe3bb82f9060645e4238403b80761c320b1c2cb1549002e0058162867307a45ac4251836e0942113c5690ada11841138ea08667029c00782ef85de053c2f143298cfa086c33a43258a9e3c9400740af9d5602ba18ec1cf06273c9c0a5431198260bea186c1c303350b6e54d83c314a106be1f783f1035e0b6a17dca1914aa231c53f42ab96ae193214cc32d0555080e1018298827f04fc52841e783ce01a215dc5c905750b6e0d882da84a310b412841c5838a052a179c0a70d79068e007814b034634fa177c14905d2387404742e9836e18e435b421587b21c2c10a82e885cf18dc69042e18efa18e4047838a82df09f405390d3001e052c0d1816e833f15fc0cf42938afe24a4149848080a71bf4029427d8c661c9c13e42d19eaa14140a542cf8c16084a166ce1d059218e424042c98d6e194c0538068833f24a40cf42c596be13bc6c982688583191432686270516066a15fc101007215b215dc4410ac105be006826f02dd0aa607d80f9009d0a960a18212854701a40a482128117022c4cc824702950a760e2829983ae052a149c57f065109fe053814a84fb071435b427b888e09b212bc08f0425093e31a8461082d091e0e481cd00d108fe0ec81d7001908ee0a781d9042508e60e7856c80ef0cdc19a8b3700ed08b617c80b6845712740a54077834224b403b42278c6e497a018c67b0061088e0dc81cd0c2908660e3814a81031dd404042178eee0b9a031c04100c500063628000801f16ac00742138b4e003a104d277001d051e0a3800e840712b400741eb8b7a003a0f0c5a3001d050e0a1800e82930524007414f829e003a0ecc5d7001d075e2e9800e839f174400741cd8b76003a0e4c5b9001d071e2db800e838b12c400741bf8946003a0dbc4b3001d029e255800e81031ddc040401b8792006a050c0a100fd00c601880a6817b14ac05e41b38dca02da026c5870099032600f80c8824f049c24841a980460f7a0cdc021076904162ca8104830b019c4fe41838f0a) (ReplayFast.packedGroup 6 0x1e144988bd5181647d403a802b153501d63108785126221d45ea86d118060a7c3d140658006010400f853100ca18843c2893117aa2f74605806300ea290c5578c5b0db61e4415e40758e7e08a4015c785125e2d7c49b8af513b224c47fd862117aa018c49d87f300da00ac1e6805902460652036c62100be27640de80750756219c15687a480cb010454880411476260400f853110ea2abc62d86db057a05941e840638dba1e8c145864680070194020801f0a621e144988bd517ba302c43a8003145e07bc7fe80ae800701940208785126221d45ea8c0b17ba018c00f8531000601b42128ffb145607bc057c0af18b501b643a8a8d144e300c0f78ffd015d000e0208785126221d45ea8c0b12761fcc4978b5f126e2bd4001801f00da02d40628a1d02e60e9c49e81bc818b15cc5ee8bd503de045a05acffb0c42017c4ec873f10ea14c405a81ef061e162c40581bd018a0c6450640c58c4203140b1831a816b21d45118d9318b610f4129828302e901b651380b518b501960318041003e427c8ad8a3b00da28dc2b9816914861e1449b8af5125e2d7c4ec8ac102520192036ca430f0a24dc57a892f16be017c50d893117aa3b6c4b48d93087a05b402c40638082007c298806303b635cc3c28ac31262259418a8a2880c7076c0208a43147628f450d90b50f0a2aec5ed806d126224bc107820b17aa24145af906b12ae1e8c58987b106c61ee2020c02700c62ac40a889911536018c00f8531038e1e144988bd500060c5443a8a55152e010400386c1145e1e8c0a787a082a709f40f2415180c61e1c0a8815282d3073c0b4418d85d6042a049c1c7012505a60e38312829f3ff404140218c661c4c35c867b0a4600843b681f521350106389827d05d23aec020834304ad02be05782bc829319f42c38523091e05a40e282f4815f05940b3832680c7290c0c6873f0da2300c3c285af125e2d7c3d183c9182602bc96b87b10b8e18cc375814b0426053c05381b70292023c031800500d107165a390a70e0106ce3d181670aaa117c6b3418d8f0a24bc5af893117aa290c4b4801f0a6228fc0b6855518261ec45dd80590b8e1bac0c687a10f4616bc96b82130292026430f8eaf1ba2018a0c6c6eb003e2b045af864f0d82076c36386db0c66065c485870d054e24cc84382c90122053a060c3d320020de204cc1670c8e45e414582bc8043148c33d8768803f009c00f80bb0042034c0608877122e251c03880b701b20be48008d430132063443a85cf03690636134805311ca3d82060c01f0042034c05d80b701b2173c36887a101322f541a28bdd16de063410b80c0803f007c0108f10803f008400f8027213e1e144988937125e2f1c5ea8af516be302c558887515362a347fd862100be0dc200fc027003e008451f86d1148625a460187850b6216cc498892f16be2b042aa8d43036a05b416287b1146e1bac1ac824d1465063e6a1820481931e1c49b891b12622dbc497852709de0644721820480df1e144978b5f1a861e8c49b891b01f613bc1028253050e22fc6e7401f8f0e24c45b78bdd10ea03245ea801f00dd03263bb87750c4e189402880c9006e0c8a010c0270041011647888c90c960e4c29e4021808a008405d8071015208b405b88750c422fcc05b809901b203b40c7852b0a52072c13a844b03d223ec4a3831f00be21b41b8418f8c42224c490882f11f6251c476828900be4ba41ab418d97aa2dbc225889310ea026417f81a91aca14fa0b9c157075e37440e787a505de0712062c783126e2bd44978b5f00be24c443a831b0ef203140b9843c818b172c5da818f1b2901160228a35004211dc535875b12ea1e0c4988937125e2bd45af8ac110ea017c18d877902e603120b1c52d0a5e058a0b9c3af1d961e920b1c055032e2284136842b067101160138044821b05246e882ee8203073c2bd852301270d6c30a40458042011404980210f0a24c45e38bd51816119a062c8230879024e4c88a910c4201be3c4893108961e0c498887517aa0264974819705a62a9417f81a9031a2d62022c0211486456c51d806f0aa6011451984270f0604040fe8931126e24bc36086db17aa2bd45af8ac113b203142bf81cf012608a40b6859b08a204348004093821e24dc57a8553143606cc979809308761bac518856b00820ba475040c5947628cc8ad8783126e2bd43f6892f15822d7c4988b6f084e07f4651828d12d22814032822902c61de47fc843d0b66031469941638f0624c45ea8d1d1126221c19f40459486008451d806f0f0a08544978b5f1582011408081298af6148c2a98a43039e088c0b68dd10f6211443759001059a421a022c02122b61e1449b8af5147624bc5af805f12722f444988ffb08da25a450280650452304c2aa859b008a48b421e410d96b241ac146830c820328ec3c1892f16be24dc57a89d912623fec8ad896903b642d40c087ff0f461ec43d78b5d0b660a2c178406f92d228dc0b18783182224c449b892f16de2bd45af8c0725d6025421e86dd086e1ffa010c02700de02ec05b802102e600c402e82f90afe043408080dc821b00c4066857f016e04343ba8b0b039e0e74113807e821b04340f78b7724e2189c312812882e701bc05d80bf0a4e01c405b80d905f203bc1d1828906fe10d44648acb0c4a07c402880c88253032436d81d500a1)))) (q (q (ReplayFast.packedGroup 6 0xe3c0e686e1125e2b04441801705f6038c0988df30b8e03b200bc0031ba2073414e916f0c6606e406d817d0276031c00b81b7047a2c5420b814b0676097421d85c705ee0dbc09540c79ba2050c006871308ca051c10f83830eba19d2045c07b004a001c01987130c661adc35c8f5502e219da03dc003004a00cc01a87130c6601ec8b780c7050901ee001807b004900d60018785125e2b045af8025004e00d40e3805f259a171c1884007804a1c4c0138633006619f400383e301821e1c4978b5f1826171c045405b8e2619f4319827d0d6e1ae41748f550652016c10e8e9f001a0bb40ac8209059e074a060c67d0e2618cc09c85031f960b9c8908929214e08242b681ab0c12084a03dc633027901be18080c0806b000c38986331bfe06240bb8503036e19f40b88b148067009c01a806f03b603fc01992b723de053c6c54033800600d403780ff00f600cc3c291ef12620e3c6c58bd5236a2e4203dc787125e2d7c56092b723de30a4907813e80df039407f878512622dbc08f806f0da201ea037c0e501fe1e144988b6f023e269403740ff86b20092072c003004a18cc128828480f700d4528803515360b6c03d406f806a1e1c4988b6f08da29545288a4720e229248d4884925d601ba033c63300ce07ac0b74035804e057c36080350f4603fc01280350f0e24bc56086cf0cf604bc130869a806b000c29180e5006a009433d819902be00c42ca811d0006374406d81b90d820f8c0128223039a07640eb861d0ebe0e0c11e896682bf0094072803500420d6408ec1db0f46362c0a78d9a806b009433d815f0d8200d408e81618006148c2ca8351008e096c24d84dd0dcd00d6001815f01ca1b3c39f80250c9e1a5c09780071ba2061c5a58787185224bc560869b05720d3c6c9803514cd057e012815f03b6034408ec7a301ff362c01280e50f0e24bc5608359029e0bea068c0030a4619ec2ca8351008e04dc84b811d08aa04a406880fe82bf148c012867b000e074c1768787125e2d7c60985c702a3091c0e982ed0e2618cc13e86b70252029c152806881cb00940a880938006148c33d8587091e1d840e382a1011a4b342a3804d03f2038c049843101ca414c0ec829b12450546085802482531c04889800c8217000c291867b0b0e123c3b08265038e024c2a582a1011a07641968129009a086c38081dd05da0a5c085414f8f0e24c45b7811f125e26945af8a471492364c2aa838c804b009c012414d878219aa09ec2e90509048e1208190823f0b2c4ba40ed966e084a044cd430465017e00181c7043206dc05384f921b90096012805f1522264453f8a550c420e5c3c28ba9126224dc4978bd515ea301c8bc8fc3134a325c03180ed04b229cc0bd85b3167e01040cb890d01120d72076c05f0f0a29545d48025000624bc56085af259a0bea050c003259a02342918587009a18ec8f2819d20be1d4c14a405f80be260452692b900f71e145d480f701da3cb44d286db0579017e01286210f0a24c449b892f12762f5457a8b5f0fe6302c03189d900be01ec52491a9148e166c6c9823280bf1e144978b5f0c4224dc57a89d912622f540318c0b12761fcc02f807b814201ec0de80ed87860162050c397078624f4228405f800614c43c2892f16be188449b8af500be27644988bd500c6302c49d87f312722f447fd8025149203b46c98267037a22741d587a50b5e05940ba8161259a281c08f8c45046208bc3248ba7014102360018587011900a604187a2804b1b3c0148025152229cc52a8621072e0c043c28931125e24ec02c8bd51106018456087f300c6325c1b38369027a38c2012c0250aa61e14091892e804b1b3c526896d01da1e142aa8025126224dc497805915ea2d7c7ff81bc82470f4c1808b5f1582380c4998bbb0299045e0e68dd081ef0e5c3c28ba9125e24ec02c85b116be1fcc7968e03156624f415983ee8053048c3c2892f1582142c091878512622f544978b5f000630a43758c130b8e15cc15081c70a8e106408b821904fe3c940db80f7011a2fec01481f901c90536800836c8253000c0fd81f721b6079a091c22901da000c2b981c70a8e106496681cf0f0a24c4497893b17aa2d7c3f98123152241ac36882191536040479241238aa60e5c701893d15660f0c1f784f5055e0db208bc1db099d03b68dc8a4d12da295439f802a81d70c5c00140e98b36063a073c02701d1033e49680ae818b073c123827f054502de3c5893917a224dc42980cf007e02dc0af87a502c2059462240b7925e2d7c3d3803f018a02dc0da892f16be24dc429805304d21ec482582b6816f1e1c49c8bd10b9602da067c6d905be1e8c1458e22818b1b5c28887a1098e2d3205bcecd176902d61358246815f08ec14e800c80f7172c1eb87b2803f08748ed401b920a1e8434f85af0455002e291807a8007009c00180b7016a000c0768071016e036400f85310036193c07780eb05f2033c1e8828901ba10d447888790cfa07a401e80af014a035c0928645062a0dfc44583ff001502be06c80ae8037000c03880b701b202a431080c5017e03bc17c801b051214b443c8c2d0a3e0dca062c003016e007c03880d90ae6071c0a640b59562034a057c0e70d6101d637e8053058e0f6c1a340659b4a34944a382b11ddd010636e81fe8007009c020801f0a62000c1148065213e) (q (ReplayFast.packedGroup 6 0x1a4044803b00a601d453f899104b21e0c3d08931126e24bc2d885b30f4633741208bd512362b0407581cb067a1084017819280eb01d4041c15d0f06149c3d18931125e2dbc5af8c0709de3d2c2e780b880eb0044327806912f20f243c387a100b224c44978bc70b622f545af8ac107fa1e8c2aa87b1108a03ac0e580a300e9014e01d808904520244013806912ea299c53983c90f0e1e84498892f17aa2d7c56082e50f4615543d88d930106014c263883d01fe193201dc089002208a404880270c9e01a40108a9b14de262487c8a7b0f0603ec5da805910921e8c498892f0b920ea45ea8b5f1582072c07584330f6200ec051c421005d02263688007004200440a9817f004e42ac048818b00d2043c4c490f914f646ac3c180590dba0104497893b046620cc5af87f3186100460448010800329ac539800114d902262c580df0112001c07b87a10b5e154420c87a3071e051c0ef82aa802301a40108027014609242b1815d02aa046400841558f0624c42e780890f462dbc7a5892f180e2d7c29384ef017302546a180b8825f070c09a40a3811201a40108a9b13122a3453d87830f4624c449b892f07520eac57a8b5f1b2606f2044c0690042009c04882490ac642ac0ae87830a4e24c449b892f15ea2d7c277859b1b26021c36c8088810f2a3436e843c80d315fc00381cf044e001c01081490f42008401380910ac603840e780070afe03dc2d785b301aa08ec30b861303720dac26684f7025e01a40068263070a45941618787126224bc5af80a3010e3a9405ac0230521021e05980b5010d028e02180a32161052601380f70d823814062826b01da0522099c13321b60c920a9c6c102a638120a7c0f70efd052603581098c760b82001c109000501de03b800281d703ac160409f813e000a0a3cb91000500b6075802c828b27c40014143a512000a0a0c277000504fe1328002827b1d84001413b8542000a09cc1a1000504d6075819a82670614001409b8136000a098d2cd000504be82a8002825737fc001411d9772000a06fc0df0005041e19a800281ff03ac0f940f9866e000a07bc30b0005032e07580ca81db0ec400140c78662000a05ac1f90005028e0fd800280e707dc001404386a2000a010c0270146001c010878512622f545b78091008628bc532807314e638342cd8841001e031c0e68a911ba218cc38982c88087024405180210006001c05a80eb0f0a24c45ea80070b5e003c0ed87a301b603b42d88167206624bc5608b6f021e0d1401b84290aaa077c0f1802d01ee010c6bf83c9007903de0e7857f01aa0d54109823b0ada104423193072575024600181c72599008600180a3000e02443c38931004228bc539859b0046043400781c9048e415413581a080472f540ed8a971c1a0d143118023044201840d44021800e024423680ed0062010c3d081810d820082021c78712622dbc08f80ed0c9e24bc49b8853120a2f5439f80070b5e003c0ed87a302ce076c06d85b115822d7c0878555039601543fd891300860f2407287b1177628a4797870c81db000c00380ed016b1e940c0838f021a02d400740ed8f0e24c45ea8c0b125e001c2d7800f03b635cc978834522f2324c32280630b66092c0e5400f80060c2c00740e98d8200840ed400f821a003a05ac0b50341039631187a102ce001c1b090331c0e45e4031805503a222f442f83c9182634c425d82e50e0e2722048c00301be163c1bb854d012207ac216806915ba07e404781848147028c0018007014e076c185826504521e8c3c1893117aa40cc0c080ab81b600de07585b10f46059c16083450852108429c8037051602ac55240dba0660dd404c40d18cfa073c2bf82be80af035402b8354814f000c185844d021a091c007c00f015e029c0aa40a3800e028c0ed80d081ab073c0a540d1811635cc34480470b2a148c24d841918d9028e001868906a2011c12d818700d2022c062810d0146002a03dc003000e043406a8003000e043418580d1034224b45dc8bbd07ce05040d286b30d6a06dc356807b0591035613984930c76415436f82f281a3000c003838f20aa001c36f8cff0665005e00b8988818f109c5ea82110c422d3c6c78061087e0cba04bc0030f46025c64940a38392075c0df814481271cac532408b800619f40c380d11ba2058203dc0d5000501be01f922d1e5e1142033c0030b0e19ec291848f0ec20a640a48031020e04d201ac10b012500ce2938204800f001c019803516fe076c5ea87a31b160e5c3118386806b14c400381db0f0a1e844988bd520661e8c6c58623013100960398e0c802f1b448194007800e005c0128279242216bc001863325121dfc0c481b70345005e003802700661e1449882790b5e24bc5608b5f16de00943198017006a019c08f806f14aa29445238a4923521554074406fa38a1e144988b6f023e26943688a6f05b603da01ac003014604ca00bc007004e00cc3c2893104f216bc4978ac116be2dbc5ea8697004a193c114806f00ce047c01a8017254100d6838803480cf000c13e802701c2019c29292cd05f6304c2e3835e80df16bc01380e1039e084c0a5836b0c32184c2bf929c806b03ac3d087a302ce29445228a470b9e109c160401795822d7c037830101f1001e00180270066001c3c28931006a009403d808b0d8237443d183e30d9e) (ReplayFast.packedGroup 6 0x21e43848883111a04b46cb4011800201fc054862100e2005c05d801d016200447d180be8023000400e80250022073c06a85490425009600080110201008e0008007017e02a431080711c0626945d489490dba1b6c2d988d50222065c7828309060e09ea00ec001000e005c05d807100fe0f0c1cb80a90c42007405f852701e602b408885cb0b9222144a489a50b360d9c6148041056a09a200ec001002e15fc0e7801d002215fc02b401d8a461a2409b80470936102c1db8c490295005e000807f02d6005c03880a9038e004c095808c8027000400a80bf0a62033400985c700bd004e00383c3072e004a00ac1c70ae6005200bc0df027e162c0989115027a15342068140802316bc090400780020362002cd930681000e07b892d023a2ef41094001804e0044012801d000647bc1c7800100ee001a000c011004a1e0c4988003000247bc0c08167002e24bc0ed822912722f446038ac1126e246c5ea80db0b620d140758539000a286453f8a9b201a09041d4833c8003001c00080230c6603dc01587a30f420e3c2d780b31ba605e40578271125a078435f402b800e0004011800301ee1b040a98ebb00561e941c7871f1ba609ac12380b2805716bc05740238c6603dc039821b0e69005e1148023000200943c189310302000c8f781db17aa005c1ac80aa8047000c0114025803a000c0ed853101c21e1c3d091ef1262059c5ea8017004a47ec1d484c7057900960088787125e2d7c0ed87a10b5e304c2e3814b04264a7430c86170b0e0daa00ec001028a001a001c07b03b6000c3d18783126206040b38bd5206624dc45789050e7e007406d85b1075206d40cb88c110b222d40198025002200ac0168e071c1e12ec1c54033806e01ec0ed80030f0624c45ea81810f46036c0b3801d016a076c3d18783126206042d8816717aa40cc49d87f3125e24dc4298905000211b43d183a9036a22945608b5f0c9e0d140728b5f0022284c5148a79006613bc1e582d70f620fd408a8f2e806f01ec0ed800100061e0c4988bd5206606043d180db0b62059c00e83a9032e21640da88c10b5e24dc45789050e7e0d6406a849d005b00440038361085200ac31186a316260704634402b942628a41bd8a5e803b01ec0ed80030f461e0c498818117aa40cc11480db003a00da010c67d039e035411d87df0e020b9c12b401d80f600040018783126206040ed87a317aa08a406d85b102ce0d641d48005152e188c015400583b61e8c3c189310302059c5ea90330b620ea40e5883f125e2b045af89050792004407289532319000e00380f7000201ec0ed8011000a1e8c1c780e3000603e2002c001000e042c07b814f0006050c31a808f026500060138007000a35cc0ed8001002203dc0718096802b040418e4005802200540dd8001000a09243c18931126e2f545b7891b115e302c00e85630a4e4bac0108a2f152242ac54d8edb18a2048c6b34021802206ec000878312622dbc9758bd5181600845468a2719ba02dc06440218f0624c45b792eb125e2d7c65085550065007600a878312622f546058531003a2a4485586210f4602643d0401d802a00040028011037609243c1893117aa302c4978b5f126e246c00e8a8d144e1b443d380b710b5007600a800504921e0c4978b5f000e364c4988bd51816071c0578271054e262c1298ffb0aaa00749888196803b14c449d87f312722f444978b5f126e2bd449880110376001c07b8ffb0aaa109415e806d02ae06c402c8165077a31141c2809301da0132002c015000e03dc06281cf029203b413587a1021216bc035838901aa00140594015800e003e086800f048e03b413581388003009c00e8229002a076c6b980210e7e00043c291ef0f42324c1d583a9126224bc2d8813517aa070c1a28920805709640154021802a35cc0ed801d04521e1c3d0893117aa2dbc60587a30042059c1a2805100c600ae649812f1549005600e8229002200ac3c18931126e24bc49d8bd516de2bd45af8ac1180e1fcc6058015037609242b1852725d600b42d880f5201e00ec3d183a90396065c41f8953064100ee00881bb21561e7c6c983c9035e021a016c5630f0624c45b792eb0a4e2f54605892f16be24dc57a87a10f4a42ac1a9828f1b262ecc1ab80331e8e021a015c0150047001c07b80230f461e841c785af071209c40e78109013e02ca011c149000d0086539802b14d5007600e80211ae614c43c387a112622f5460580990f45008600e87a10f4616bc1c7800701ee37ec778808f019d0076368802703b608a400a8a8d215626240154015814e001a008c069012200ec3c3893116de047c49d87f3125e301c560893712362f5401380110c9e00843688075003a1e843d185cf052229fc12c85b30752371c6b38023032e32cc00a8697069100860348091004200ec3c3893116de047c49d87f3125e301c5608b5f004e043c54d8a6f145643e453d91ab00a6212404a87ef0b360b6404080610059007603a805300760244041806912f2060c5118c0305c624dc497893b0b6216cc48d8b5f0fe615543f58d671a861bec0618357003901d6029803b012225d451087850f4224dc48d81b280a700ec048802700d200840878a9b14de28ac4c48a7b0f061e8442487a3125e24ec2d983a916be13bc3f98033046a0d5c6c982d71d6d00ee1148091004e))) (q (q (ReplayFast.packedGroup 5 0x16c0c6823e802b00040098009011603a400a80d7024a005c0c0800101ba148c004867b000602ec05f8527004e16bc2d885b3003614e411d84190842049c22c8455003a007c4a4894700c208842aa8044803f001c0028555032d00760ef832f260e027200dc001017600643224005800201c400283808033000407780bf00e223b447b8b5f0fe60e045dd8d9305ba1c1c0118268802f00040b5807e802b000400789a500fd004e0008007004e01c400180bb001200c4068857f00ba03bc06e8355047210ec2318461020600e4750819f0cce004c06b80a5024a381c5f988f511ee2f543f98b9505ba166c0c08779039616bc01780d5093a203a009c0090e02009c00783cf04de0f8c07e40118002001c00180bb007e02f4293873f00fe03cc1e992cf20ea21dc43d834b17aa2dbc45788bf108239f2006c0090e2618cc0e785710cee3e0c0b88213022e1ae2005c13d0efd000e0138001001603dc038809101620024007801501ae03bc05f80f5006a0334025800301ba038c01f809b103e21dc45588d3128e046c1a682d9194a0aec6c9803d041a013a001c001001200d40e3823b0e02003c052800d000601cc19482d1260d000e648808f00050036004867d038e080c00682eb043a007c12a8245018e102c2a7400b8002001c0388091016214c403f839701e6002c05f88c710ee220c4d285551752365c36d815b0579002e1e18397001215cc0338b95110626940b58ba906ce1b0438985af04ba0062004c0270002005c05f801106c202a43108071003602ec00780d7014a002400580dd0aaa08945f98181000e16cc01181d110be0074032400b800202a403880170036004400780d7014a002405f80bb0a4e188400580b101e23044012801304d1009600080bb0aaa0604011c0070b6216cc0da4013854e0f2c11f80128017000405480110036003c0528017017e02ec038800921160334344852301ee010c0058137008e1654082816101de0e0404281d70a0e102c624876d129e41a412b82d50fe606b403983f3071e041a00dc001000e14c400880a90c4201c400780d7014a002407787a108a612f42aa8028802f000400880a90c4201c407780010152073c00780d7014a0024009c9770036251a008c001004a004400b804901ba01fc0b580710152008c05d81c700260a74291858720be04ec6e8819d0eca0282012c0010022037400b80b100e202a4112807f07860e5c2a9811310f222344a4814d08a1005e000801100fe01c408780168047000403f81210002001c054807117e602fc11285550b6606d4011801d8b9617241344017800202a406e822507860e5c089807910ee) (ReplayFast.packedGroup 4 0xd943d08457080e12f48f78f2d0742015445e849f09ca33d2006c0090002035a005c1db001300240a2800500023f0c03f40098006000407340058006000406940038002000c05d8027002602c400580bf0a4e03bc00280cd00ba002406b80a5024a060483a85b10b660c14181800d01ba0064100400d800608a400a40098002033405f802700e2003c00b801101b900160008007001602fc00980b101ea009c0778071000602ec29380f10012269403f800f01ae049483a830506060034002834104da2524229840311b9005600080bb0aaa003409a81a9182a0012004c0010a46002433d86c1014a03a413e812903a607641768150801b001c2aa859b0c56065a005c0010006002400980b1004e01c405d855306b20334077801501ba002c06b80a5040223b447a88f716be2f4442b838100de304a005c0090c660034230800a802b00040048015014a269403f81a7004100560138009001e0f8c06040138002009c0388003017600240878013017e149c00a805d01de006c3198713001e005c03f80dd003a097492086b8803b000403f839701e63b9c1b382d7110a220c15489471775006e00080bb01ae04940c085b10b66155400080070176149c0e58197102e00144a4894711920184065853e802f0004007807f2482003c00487130cfa)) (q (ReplayFast.packedGroup 1 0xe043d08457128e12f4482855523de2c5c1c783ab04ba074438f885f054e097c0e0886a801f0024003800b000a00040068003024a01c403e8e6d07a6) (ReplayFast.packedGroup 0 0x1380010012000c003800d00160014038807d024a003c03f80f701de)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h50 h52 h58 h59 h61 h62 h64 h91 h105 h112 h114 h122 h123 h125 h190
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z895 u114 114),Z4014,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u1 Z1650 1),(R u112 Z2470 112)⟩,⟨⟨(R u71 Z310 71),Z3589,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1065 6),(R Z4134 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1833,Z2682⟩,⟨⟨Z504,Z3791,Z504,Z504⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1999 71),Z2818⟩,⟨⟨(R u7 Z688 7),Z3927,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1471,Z2257,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3434,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z945 u91 91),Z4037,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u50 Z1701 50),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u1 Z376 1),Z3641,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1102 70),(R (R Z1876 u5 5) u45 45),(R Z2722 u61 61)⟩,⟨⟨Z554,Z3833,Z554,Z554⟩,(R (R Z1292 u28 28) u58 58),(R u112 Z2051 112),Z2840⟩,⟨⟨(R u71 Z726 71),Z3946,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u62 Z1491 62),Z2311,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z162,Z3495,Z162,Z162⟩,⟨Z982,Z4060,Z982,Z982⟩,Z1751,(R u50 Z2551 50)⟩,⟨⟨Z431,Z3690,Z431,Z431⟩,(R u71 Z1142 71),(R u6 Z1918 6),Z2753⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,(R u27 Z1334 27),(R (R Z2143 u44 44) u58 58),Z2862⟩,⟨⟨(R u1 Z798 1),Z3970,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1537 32),(R u112 Z2366 112),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3543,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z4109,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,Z2623⟩,⟨⟨Z466,Z3752,Z466,Z466⟩,(R u32 Z1178 32),Z1952,Z2783⟩,⟨⟨(R u6 Z648 6),Z3903,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R (R Z2195 u44 44) u59 59),Z2901⟩,⟨⟨Z847,Z3992,Z847,Z847⟩,(R (R Z1581 u91 91) u96 96),(R u112 Z2418 112),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z900 27),Z4020,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1661,(R u112 Z2474 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3614,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1073 6),(R Z4139 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1839,Z2692⟩,⟨⟨(R Z524 u91 91),Z3806,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 Z1235 57),(R u71 Z2004 71),Z2823⟩,⟨⟨(R u7 Z697 7),Z3931,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),(R u112 Z2261 112),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3441,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z4043,Z951,Z951⟩,(R u50 Z1710 50),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z386 1),Z3652,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1113 7),Z1884,Z2729⟩,⟨⟨Z566,Z3840,Z566,Z566⟩,Z1297,(R u57 Z2072 57),Z2845⟩,⟨⟨(R u71 Z732 71),Z3952,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u62 (R u32 Z1496 32) 62),(R Z2326 u125 125),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z188,Z3505,Z188,Z188⟩,⟨Z990,Z4080,Z990,Z990⟩,Z1763,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z440,Z3710,Z440,Z440⟩,(R u71 Z1150 71),(R u6 Z1924 6),(R u50 Z2759 50)⟩,⟨⟨Z616,Z3883,Z616,Z616⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2165 u105 105),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z809 1),Z3974,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 (R u27 Z1541 27) 32),Z2399,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3563,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,(R Z4114 u45 45),Z1037,Z1037⟩,Z1797,Z2632⟩,⟨⟨Z473,Z3757,Z473,Z473⟩,Z1193,(R u7 Z1967 7),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u70 Z661 70),Z3907,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1451 u61 61),(R (R Z2217 u105 105) u123 123),Z2906⟩,⟨⟨(R u50 Z854 50),Z3996,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u32 Z1589 32),Z2422,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z907 27),Z4026,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1679 65),(R u112 Z2481 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3619,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z4157,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1846,(R Z2696 u114 114)⟩,⟨⟨Z528,Z3824,Z528,Z528⟩,(R u121 Z1260 121),Z2023,Z2832⟩,⟨⟨(R u7 Z704 7),Z3937,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1482 32),Z2265,Z3097⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3469,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z963,Z4049,Z963,Z963⟩,Z1730,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z405 65),Z3658,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),Z1892,Z2739⟩,⟨⟨Z574,Z3859,Z574,Z574⟩,Z1309,Z2117,Z2850⟩,⟨⟨(R u32 Z751 32),Z3958,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1512,(R u62 Z2346 62),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3510,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z995,Z4086,Z995,Z995⟩,Z1773,Z2607⟩,⟨⟨Z450,Z3716,Z450,Z450⟩,(R u71 Z1156 71),(R u70 Z1940 70),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z625,Z3895,Z625,Z625⟩,Z1415,(R Z2169 u122 122),Z2889⟩,⟨⟨(R u65 Z828 65),Z3980,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1546 27),(R u112 Z2409 112),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3569,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1045,Z4120,Z1045,Z1045⟩,Z1803,Z2643⟩,⟨⟨(R u27 Z480 27),Z3778,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1213 u96 96),(R u7 Z1976 7),Z2809⟩,⟨⟨(R u70 Z670 70),Z3915,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1455,(R (R Z2222 u105 105) u123 123),Z2910⟩,⟨⟨(R u50 Z863 50),Z4004,(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2434,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3417,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z4031,Z925,Z925⟩,Z1693,(R u112 Z2485 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3629,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z4162,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1850,Z2704⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3828,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1274,Z2043,Z2836⟩,⟨⟨(R u71 Z717 71),Z3942,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,Z2269,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3475,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z976 u28 28) u52 52),(R Z4054 u45 45),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1745 u114 114),(R u121 Z2531 121)⟩,⟨⟨Z421,Z3665,Z421,Z421⟩,(R u7 Z1129 7),Z1905,(R Z2748 u125 125)⟩,⟨⟨Z579,Z3863,Z579,Z579⟩,(R Z1319 u122 122),Z2135,Z2856⟩,⟨⟨(R u112 Z778 112),(R Z3962 u45 45),(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1531 u96 96) u126 126),(R u112 Z2357 112),Z3245⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3517,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z4103,Z1002,Z1002⟩,Z1778,(R Z2617 u52 52)⟩,⟨⟨Z457,Z3722,Z457,Z457⟩,Z1170,(R u70 Z1947 70),(R u62 Z2768 62)⟩,⟨⟨(R u6 Z635 6),Z3899,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1422 u91 91) u96 96),Z2188,Z2896⟩,⟨⟨(R u65 Z835 65),Z3984,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1552 27),(R u112 Z2413 112),Z3319⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3575,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z4127,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1824 u44 44) u52 52),Z2678⟩,⟨⟨(R u27 Z490 27),Z3784,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1991 71),Z2813⟩,⟨⟨(R u70 Z677 70),Z3919,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,Z2253,(R u57 Z2928 57)⟩,⟨⟨Z876,Z4008,Z876,Z876⟩,Z1640,(R u112 Z2466 112),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z896 u114 114),Z4015,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u1 Z1653 1),(R u112 Z2471 112)⟩,⟨⟨(R u71 Z311 71),Z3591,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),(R Z4135 u45 45),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1834,Z2683⟩,⟨⟨Z507,Z3792,Z507,Z507⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2000 71),Z2819⟩,⟨⟨(R u7 Z691 7),Z3928,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1475,Z2258,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3436,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z948 u91 91),Z4038,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1704,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u1 Z379 1),Z3642,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1103 70),Z1880,(R Z2725 u61 61)⟩,⟨⟨Z556,Z3835,Z556,Z556⟩,(R (R Z1293 u28 28) u58 58),(R u112 Z2054 112),Z2841⟩,⟨⟨(R u71 Z727 71),Z3947,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1492 32),Z2317,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z163,Z3498,Z163,Z163⟩,⟨Z983,Z4062,Z983,Z983⟩,Z1752,(R u50 Z2560 50)⟩,⟨⟨Z433,Z3696,Z433,Z433⟩,(R u71 Z1144 71),(R u6 Z1920 6),(R u50 Z2754 50)⟩,⟨⟨Z610,Z3880,Z610,Z610⟩,(R u27 Z1336 27),Z2158,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3971,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1538 32),(R u112 Z2368 112),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3545,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z4110,Z1032,Z1032⟩,Z1789,Z2624⟩,⟨⟨Z468,Z3753,Z468,Z468⟩,(R u32 Z1181 32),Z1958,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u6 Z650 6),Z3904,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,(R Z2196 u59 59),Z2902⟩,⟨⟨(R u50 Z849 50),Z3993,(R u50 Z849 50),(R u50 Z849 50)⟩,(R (R Z1582 u91 91) u96 96),Z2419,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z4021,Z902,Z902⟩,(R u65 Z1670 65),(R u112 Z2475 112)⟩,⟨⟨Z315,Z3615,Z315,Z315⟩,⟨(R u6 Z1074 6),Z4153,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1840,Z2693⟩,⟨⟨(R Z525 u91 91),Z3818,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u121 Z1249 121),Z2005,Z2824⟩,⟨⟨(R u7 Z700 7),Z3932,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1479 u125 125),(R u112 Z2262 112),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3443,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z4044,Z952,Z952⟩,Z1715,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z396 65),Z3653,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),Z1886,Z2730⟩,⟨⟨Z569,Z3841,Z569,Z569⟩,Z1298,(R u57 Z2074 57),Z2846⟩,⟨⟨Z735,Z3955,Z735,Z735⟩,(R u62 (R u32 Z1497 32) 62),(R (R Z2327 u105 105) u125 125),Z3211⟩⟩,⟨⟨⟨Z189,Z3506,Z189,Z189⟩,⟨Z992,(R Z4081 u45 45),Z992,Z992⟩,Z1768,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z442,Z3712,Z442,Z442⟩,(R u71 Z1152 71),(R u6 Z1925 6),(R u50 Z2760 50)⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2166 u105 105) u122 122),Z2886⟩,⟨⟨(R u1 Z811 1),Z3977,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1543 32),Z2401,Z3295⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3564,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z4117,Z1039,Z1039⟩,Z1798,Z2636⟩,⟨⟨Z474,Z3763,Z474,Z474⟩,Z1196,(R u7 Z1968 7),Z2806⟩,⟨⟨(R u70 Z664 70),Z3908,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1452 u61 61),(R Z2218 u105 105),Z2907⟩,⟨⟨Z856,(R Z3997 u45 45),Z856,Z856⟩,(R u32 Z1595 32),Z2424,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z913 27),Z4027,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1682 65),(R u112 Z2482 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3620,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z4158,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,(R Z2697 u114 114)⟩,⟨⟨Z532,Z3825,Z532,Z532⟩,(R u121 Z1261 121),(R Z2033 u48 48),Z2833⟩,⟨⟨(R u7 Z706 7),Z3938,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1483 32),(R u112 Z2266 112),Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3470,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z4051,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R Z1742 u114 114),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z408 65),Z3660,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1124 7),Z1895,Z2742⟩,⟨⟨Z575,Z3860,Z575,Z575⟩,Z1312,Z2122,Z2853⟩,⟨⟨(R Z761 u48 48),Z3959,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1513,(R u62 Z2348 62),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3512,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z4087,Z998,Z998⟩,Z1774,Z2613⟩,⟨⟨Z451,Z3718,Z451,Z451⟩,Z1158,(R u70 Z1941 70),(R u50 Z2765 50)⟩,⟨⟨(R Z627 u69 69),Z3896,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,Z2170,Z2890⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1547 27),(R u112 Z2410 112),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3570,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1048,Z4122,Z1048,Z1048⟩,(R (R Z1820 u44 44) u52 52),(R Z2644 u123 123)⟩,⟨⟨Z481,Z3780,Z481,Z481⟩,(R Z1214 u96 96),(R u7 Z1977 7),Z2810⟩,⟨⟨(R u70 Z673 70),Z3916,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R u112 Z2250 112),Z2911⟩,⟨⟨Z866,Z4005,Z866,Z866⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2462 112),Z3339⟩⟩⟩,⟨⟨⟨⟨Z35,Z3425,Z35,Z35⟩,⟨Z928,Z4032,Z928,Z928⟩,Z1695,(R u112 Z2486 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3633,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z4164,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1851,Z2707⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3829,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1277,(R u112 Z2045 112),Z2837⟩,⟨⟨(R u71 Z720 71),Z3943,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2273,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z977 u28 28) u52 52),Z4057,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1746,(R u121 Z2532 121)⟩,⟨⟨Z424,Z3668,Z424,Z424⟩,(R u7 Z1130 7),(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨Z580,Z3864,Z580,Z580⟩,(R Z1320 u122 122),(R (R Z2138 u44 44) u58 58),Z2857⟩,⟨⟨(R Z786 u96 96),Z3967,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1533 u96 96) u126 126),(R u112 Z2359 112),Z3246⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3521,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,(R Z4104 u45 45),Z1003,Z1003⟩,Z1780,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z459,Z3724,Z459,Z459⟩,(R u32 Z1172 32),(R u70 Z1949 70),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u6 Z642 6),Z3900,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2191 u44 44) u59 59),Z2897⟩,⟨⟨(R u65 Z837 65),Z3987,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1553 27),(R u112 Z2414 112),Z3320⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3577,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z4128,Z1057,Z1057⟩,(R (R Z1825 u44 44) u52 52),Z2679⟩,⟨⟨(R u27 Z493 27),Z3786,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1223 57),(R u71 Z1993 71),Z2814⟩,⟨⟨(R u70 Z679 70),Z3920,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1465,(R u112 Z2254 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z882,Z4009,Z882,Z882⟩,(R u1 Z1644 1),(R u112 Z2467 112),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z897 u114 114),Z4016,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1655 1),(R u112 Z2472 112)⟩,⟨⟨(R u71 Z312 71),Z3593,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),(R Z4136 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1837,Z2690⟩,⟨⟨Z513,Z3803,Z513,Z513⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2002 71),Z2820⟩,⟨⟨(R u7 Z694 7),Z3929,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1476 u125 125),Z2259,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z949 u91 91),(R Z4039 u45 45),(R Z949 u91 91),(R Z949 u91 91)⟩,(R u50 Z1705 50),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u1 Z382 1),Z3644,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1105,Z1881,(R Z2726 u61 61)⟩,⟨⟨Z559,Z3837,Z559,Z559⟩,(R Z1294 u58 58),Z2060,Z2843⟩,⟨⟨(R u71 Z729 71),Z3948,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1493 32),(R (R Z2323 u105 105) u125 125),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z164,Z3500,Z164,Z164⟩,⟨Z985,Z4078,Z985,Z985⟩,Z1754,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z434,Z3707,Z434,Z434⟩,(R u71 Z1146 71),(R u6 Z1921 6),(R u62 Z2755 62)⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,(R u27 Z1339 27),Z2161,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3972,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R u27 Z1539 27) 32),(R Z2380 u126 126),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3546,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4112,Z1034,Z1034⟩,Z1794,Z2626⟩,⟨⟨Z469,Z3754,Z469,Z469⟩,Z1186,(R u7 Z1962 7),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u6 Z651 6),Z3905,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1433,Z2201,Z2903⟩,⟨⟨Z850,Z3994,Z850,Z850⟩,(R (R Z1583 u91 91) u96 96),Z2420,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z903 27),Z4022,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1673 65),(R u112 Z2476 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3616,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),Z4154,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1841,(R Z2694 u114 114)⟩,⟨⟨(R Z526 u91 91),Z3820,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u121 Z1251 121),Z2011,Z2829⟩,⟨⟨(R u7 Z701 7),Z3933,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1480 u125 125),Z2263,Z3095⟩⟩,⟨⟨⟨Z88,Z3446,Z88,Z88⟩,⟨Z954,Z4045,Z954,Z954⟩,Z1721,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z399 65),Z3654,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),Z1889,Z2736⟩,⟨⟨Z570,Z3854,Z570,Z570⟩,Z1306,(R u57 Z2078 57),Z2847⟩,⟨⟨Z739,Z3956,Z739,Z739⟩,(R u62 Z1499 62),(R (R Z2328 u105 105) u125 125),Z3231⟩⟩,⟨⟨⟨Z190,Z3508,Z190,Z190⟩,⟨Z993,Z4084,Z993,Z993⟩,Z1769,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z443,Z3713,Z443,Z443⟩,(R u71 Z1153 71),(R u70 Z1935 70),(R u62 Z2761 62)⟩,⟨⟨Z619,Z3885,Z619,Z619⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2167 u105 105) u122 122),Z2887⟩,⟨⟨(R u65 Z821 65),Z3978,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1544 32),(R (R Z2404 u45 45) u48 48),(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3566,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4118,Z1041,Z1041⟩,Z1799,(R Z2641 u123 123)⟩,⟨⟨(R u27 Z477 27),Z3775,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1202,(R u7 Z1971 7),Z2807⟩,⟨⟨(R u70 Z667 70),Z3911,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),(R (R Z2219 u105 105) u123 123),Z2908⟩,⟨⟨(R u50 Z858 50),(R Z3998 u45 45),(R u50 Z858 50),(R u50 Z858 50)⟩,(R u32 Z1601 32),Z2425,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z916 27),Z4028,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1685 65),(R u112 Z2483 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3621,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z4159,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1848,(R Z2699 u114 114)⟩,⟨⟨Z538,Z3826,Z538,Z538⟩,(R Z1263 u91 91),(R Z2035 u48 48),Z2834⟩,⟨⟨Z709,Z3940,Z709,Z709⟩,(R u32 Z1484 32),(R u112 Z2267 112),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3471,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u52 52),Z4052,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1743 u114 114),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z411 65),Z3661,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1126 7),(R Z1900 u69 69),Z2745⟩,⟨⟨Z577,Z3861,Z577,Z577⟩,(R Z1317 u122 122),Z2124,Z2854⟩,⟨⟨(R u112 Z769 112),Z3960,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1529 u96 96) u126 126),(R (R Z2351 u45 45) u48 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3514,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z4089,Z1000,Z1000⟩,Z1775,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z453,Z3719,Z453,Z453⟩,Z1163,(R u70 Z1944 70),(R u50 Z2766 50)⟩,⟨⟨(R Z628 u69 69),Z3897,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,Z2181,Z2891⟩,⟨⟨(R u65 Z832 65),Z3982,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,(R u112 Z2411 112),Z3317⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3572,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),(R Z4123 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1821 u44 44),(R Z2645 u123 123)⟩,⟨⟨(R u27 Z484 27),Z3782,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1215 u96 96),(R u7 Z1978 7),Z2811⟩,⟨⟨(R u70 Z674 70),Z3917,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1459,Z2251,(R u57 Z2926 57)⟩,⟨⟨Z872,Z4006,Z872,Z872⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u112 Z2463 112),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3432,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z4034,Z931,Z931⟩,(R u50 Z1696 50),(R u112 Z2487 112)⟩,⟨⟨Z368,Z3635,Z368,Z368⟩,⟨(R u70 Z1099 70),Z4166,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,Z2713⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3830,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1286,(R u112 Z2048 112),Z2838⟩,⟨⟨(R u71 Z721 71),Z3944,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u62 Z1488 62),Z2304,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3489,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4058,Z978,Z978⟩,Z1748,(R Z2537 u114 114)⟩,⟨⟨Z425,Z3670,Z425,Z425⟩,Z1132,(R u6 Z1914 6),(R Z2751 u125 125)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3866,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1321 u122 122),(R (R Z2140 u44 44) u58 58),Z2858⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,Z1534,Z2360,Z3247⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3522,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z4107,Z1004,Z1004⟩,Z1783,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z460,Z3746,Z460,Z460⟩,(R u32 Z1174 32),(R u70 Z1950 70),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u6 Z644 6),Z3901,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2193 u44 44) u59 59),Z2898⟩,⟨⟨Z840,Z3988,Z840,Z840⟩,Z1575,(R u112 Z2415 112),Z3321⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3578,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1060 6),Z4129,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1828,Z2680⟩,⟨⟨Z496,Z3787,Z496,Z496⟩,(R u57 Z1225 57),(R u71 Z1994 71),Z2815⟩,⟨⟨Z682,(R Z3921 u45 45),Z682,Z682⟩,Z1466,(R u112 Z2255 112),(R u121 Z2943 121)⟩,⟨⟨Z892,Z4010,Z892,Z892⟩,(R u1 Z1647 1),(R u112 Z2468 112),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z4018,Z898,Z898⟩,(R u1 Z1658 1),(R u112 Z2473 112)⟩,⟨⟨(R u71 Z313 71),Z3613,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),(R Z4137 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1838,Z2691⟩,⟨⟨(R Z521 u91 91),Z3805,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 Z1234 57),(R u71 Z2003 71),Z2821⟩,⟨⟨(R u7 Z695 7),Z3930,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1477 u125 125),(R u112 Z2260 112),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z950 u91 91),Z4042,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u50 Z1707 50),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u1 Z383 1),Z3645,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1110,Z1883,Z2727⟩,⟨⟨Z564,Z3839,Z564,Z564⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2067 57),Z2844⟩,⟨⟨(R u71 Z730 71),Z3951,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u62 (R u32 Z1494 32) 62),(R (R Z2325 u105 105) u125 125),(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z187,Z3501,Z187,Z187⟩,⟨Z986,Z4079,Z986,Z986⟩,Z1760,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z437,Z3708,Z437,Z437⟩,(R u71 Z1148 71),(R u6 Z1923 6),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z613,Z3882,Z613,Z613⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2164 u105 105) u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3973,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R u27 Z1540 27) 32),Z2382,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3550,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4113,Z1035,Z1035⟩,Z1795,Z2630⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,Z1190,(R u7 Z1965 7),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u6 Z653 6),Z3906,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1450 u61 61),Z2214,Z2904⟩,⟨⟨(R u50 Z852 50),Z3995,(R u50 Z852 50),(R u50 Z852 50)⟩,(R (R Z1585 u91 91) u96 96),Z2421,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,(R Z4023 u45 45),Z905,Z905⟩,(R u65 Z1676 65),(R u112 Z2477 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3617,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z4155,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1842,(R Z2695 u114 114)⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,(R u121 Z1252 121),Z2017,Z2830⟩,⟨⟨(R u7 Z703 7),Z3934,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,Z2264,Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3467,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z957,Z4047,Z957,Z957⟩,Z1724,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z402 65),Z3656,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1120 7),Z1890,Z2738⟩,⟨⟨Z572,Z3858,Z572,Z572⟩,Z1307,(R u57 Z2080 57),Z2849⟩,⟨⟨(R u32 Z745 32),Z3957,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u62 Z1500 62),Z2329,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3509,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z994,Z4085,Z994,Z994⟩,Z1772,Z2594⟩,⟨⟨Z446,Z3715,Z446,Z446⟩,(R u71 Z1155 71),(R u70 Z1938 70),(R u62 Z2762 62)⟩,⟨⟨Z622,Z3886,Z622,Z622⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2168 u105 105) u122 122),Z2888⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1545 27),(R (R Z2406 u45 45) u48 48),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3568,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z4119,Z1043,Z1043⟩,Z1800,(R Z2642 u123 123)⟩,⟨⟨Z478,Z3776,Z478,Z478⟩,(R Z1210 u96 96),(R u7 Z1973 7),Z2808⟩,⟨⟨(R u70 Z668 70),Z3912,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1454 u61 61),(R (R Z2220 u105 105) u123 123),Z2909⟩,⟨⟨(R u50 Z860 50),Z4003,(R u50 Z860 50),(R u50 Z860 50)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2427,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3415,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z4029,Z921,Z921⟩,(R Z1687 u105 105),(R u112 Z2484 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3623,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z4161,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1849,Z2700⟩,⟨⟨(R Z549 u44 44),Z3827,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1269,(R u112 Z2042 112),Z2835⟩,⟨⟨(R u71 Z714 71),Z3941,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u62 (R u32 Z1485 32) 62),(R u112 Z2268 112),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3472,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z975 u28 28) u52 52),Z4053,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1744 u114 114),(R u121 Z2529 121)⟩,⟨⟨(R Z417 u105 105),Z3663,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1127 7),(R Z1901 u69 69),(R Z2747 u125 125)⟩,⟨⟨Z578,Z3862,Z578,Z578⟩,(R Z1318 u122 122),Z2126,Z2855⟩,⟨⟨(R u112 Z772 112),(R Z3961 u45 45),(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1530 u96 96) u126 126),(R u112 Z2356 112),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3515,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z4102,Z1001,Z1001⟩,Z1777,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z454,Z3721,Z454,Z454⟩,(R u32 Z1168 32),(R u70 Z1946 70),(R u62 Z2767 62)⟩,⟨⟨Z633,Z3898,Z633,Z633⟩,Z1421,Z2183,Z2892⟩,⟨⟨(R u65 Z834 65),Z3983,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1550,(R u112 Z2412 112),Z3318⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3574,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z4126,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1823 u44 44) u52 52),(R Z2646 u123 123)⟩,⟨⟨Z487,Z3783,Z487,Z487⟩,Z1216,(R u71 Z1988 71),Z2812⟩,⟨⟨(R u70 Z676 70),Z3918,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,Z2252,(R u57 Z2927 57)⟩,⟨⟨Z873,Z4007,Z873,Z873⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u112 Z2464 112),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3433,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z4036,Z937,Z937⟩,Z1698,Z2488⟩,⟨⟨(R u1 Z370 1),Z3639,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),(R (R Z1874 u5 5) u45 45),(R Z2721 u61 61)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3831,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),Z2049,Z2839⟩,⟨⟨(R u71 Z723 71),Z3945,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u62 Z1490 62),Z2306,(R u62 Z3178 62)⟩⟩,⟨⟨⟨Z161,Z3491,Z161,Z161⟩,⟨Z981,Z4059,Z981,Z981⟩,Z1749,(R u50 Z2548 50)⟩,⟨⟨Z428,Z3689,Z428,Z428⟩,(R u71 Z1139 71),(R u6 Z1915 6),(R Z2752 u125 125)⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z3868,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,(R u27 Z1333 27),(R (R Z2141 u44 44) u58 58),Z2859⟩,⟨⟨(R u1 Z795 1),Z3969,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2362,Z3257⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3524,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),Z4108,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,(R Z2620 u59 59)⟩,⟨⟨Z463,Z3750,Z463,Z463⟩,Z1176,(R u70 Z1951 70),Z2782⟩,⟨⟨(R u6 Z647 6),Z3902,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2194 u44 44) u59 59),Z2900⟩,⟨⟨Z845,Z3991,Z845,Z845⟩,Z1576,(R u112 Z2416 112),Z3323⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3579,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),Z4131,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1831,Z2681⟩,⟨⟨Z501,Z3789,Z501,Z501⟩,(R u57 Z1226 57),(R u71 Z1997 71),Z2817⟩,⟨⟨Z686,(R Z3922 u45 45),Z686,Z686⟩,Z1468,(R u112 Z2256 112),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z894 u114 114),Z4013,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u1 Z1649 1),(R u112 Z2469 112),Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
