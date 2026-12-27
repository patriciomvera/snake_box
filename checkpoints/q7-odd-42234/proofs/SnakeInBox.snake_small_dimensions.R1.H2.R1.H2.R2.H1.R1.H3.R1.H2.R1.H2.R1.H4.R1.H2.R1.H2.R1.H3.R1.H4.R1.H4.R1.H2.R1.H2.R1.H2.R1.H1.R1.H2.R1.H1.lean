import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s1095566 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 132507057856689) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707362447494) (lf 688133) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691389089) (lf 105181121517887267174711324)) (node (node (lf 401425) (lf 70927023808625) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 14630920282) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 141302345490641)) (node (node (lf 101715094462601) (lf 3375385) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 119859250413626) (lf 105015642742935) (lf 105015642742935)) (lf 8707854109071898132676) (lf 62129454243913)) (node (node (lf 1318945) (lf 3490139) (lf 1318945) (lf 1318945)) (node (lf 12953559227) (lf 138553498501216) (lf 12953559227) (lf 12953559227)) (lf 1777753) (lf 139104127639757))) (node (node (node (lf 1122437) (lf 991317) (lf 1122437) (lf 1122437)) (node (lf 128104984289445) (lf 16643981317) (lf 128104984289445) (lf 128104984289445)) (lf 5033730115) (lf 53332690001999)) (node (node (lf 14161240211) (lf 141304359002361) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 100065759117336) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485861384) (lf 15369789603)) (node (node (lf 10404224882845128286226) (lf 3506473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279021593) (lf 15705047104) (lf 66524279021593) (lf 66524279021593)) (lf 16040845519) (lf 132506789404873)) (node (node (lf 7084274890716363292816) (lf 3457383) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9298023808194401632412) (lf 17047568510) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426865689) (lf 62129856897103))) (node (node (node (lf 79791760533807327459983364) (lf 8389500989) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 13422878792) (lf 129205167038635) (lf 129205167038635)) (lf 46734412161093) (lf 140202833862863)) (node (node (lf 47832447000599) (lf 141303956119745) (lf 47832447000599) (lf 47832447000599)) (node (lf 1532083) (lf 102265856147496) (lf 1532083) (lf 1532083)) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 2214830107) (lf 3375425) (lf 2214830107) (lf 2214830107)) (node (lf 16711622809) (lf 14362001492) (lf 16711622809) (lf 16711622809)) (lf 132506252353737) (lf 9150666052579048063144)) (node (node (lf 1351717) (lf 3473785) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 1008925627905540248) (lf 131407411994799))) (node (node (node (lf 918828892453732484) (lf 14093889002892771967038) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992683) (lf 16912539772) (lf 12684992683) (lf 12684992683)) (lf 56630151028807) (lf 53332689952801)) (node (node (lf 7896026205551489900678) (lf 3547567) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12684927125) (lf 109963377180726) (lf 12684927125) (lf 12684927125)) (lf 129207314768067) (lf 128108608643239)) (node (node (lf 2214846487) (lf 3490121) (lf 2214846487) (lf 2214846487)) (node (lf 103916399648923) (lf 136353804124246) (lf 103916399648923) (lf 103916399648923)) (lf 52232775720983) (lf 1062978719843958954)) (node (node (lf 56628540153895) (lf 1106053) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 120410684874907) (lf 70926084202577)))) (node (node (node (node (lf 1204359) (lf 9445818464107210014928) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 14630469637) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557171377) (lf 139103053766861)) (node (node (lf 1450129) (lf 70927023743041) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 15302008932) (lf 12819226795) (lf 12819226795)) (lf 8486466157489772093574) (lf 123709890961569)) (node (node (lf 119307280490633) (lf 3490073) (lf 119307280490633) (lf 119307280490633)) (node (lf 855785096552431766) (lf 15704997946) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731147) (lf 62129454227529)) (node (node (lf 53328528777241) (lf 3408225) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685107373) (lf 131956697071716) (lf 12685107373) (lf 12685107373)) (lf 48934106603545) (lf 132507057823917))) (node (node (node (lf 1105927) (lf 2039929) (lf 1105927) (lf 1105927)) (node (lf 6789194545579406164104) (lf 17046683653) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 69825498701855)) (node (node (lf 46731190542357) (lf 141304358969585) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783081) (lf 10201235480) (lf 106114751783081) (lf 106114751783081)) (lf 119311039013063) (lf 15772442819)) (node (node (lf 120407194837147) (lf 3408183) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 139650862661696) (lf 16711622839) (lf 16711622839)) (lf 62128917192783) (lf 128108608430249)) (node (node (lf 8265006124671490523280) (lf 3342701) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738356244511) (lf 138555109113976) (lf 35738356244511) (lf 35738356244511)) (lf 66526426767385) (lf 69826438291535))) (node (node (node (lf 7379382255801213173892) (lf 141304224522429) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167022243) (lf 14362402902) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 100615582834835) (lf 9482770504547611443392) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 117659019165736) (lf 12282388643) (lf 12282388643)) (lf 8560262142083443769480) (lf 1062977070778040484)) (node (node (lf 10537361557) (lf 3506497) (lf 10537361557) (lf 10537361557)) (node (lf 136901614182553) (lf 15435874388) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609906933904) (lf 131407546245347)) (node (node (lf 125905692565667) (lf 3219847) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117039) (lf 1558297154291458122) (lf 140203773452463))) (node (node (node (lf 1433745) (lf 141304358756543) (lf 1433745) (lf 1433745)) (node (lf 15906250925) (lf 10201735192) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 53332287299617)) (node (node (lf 13745439023113) (lf 3227913) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366039732372) (lf 123157516910646) (lf 103366039732372) (lf 103366039732372)) (lf 7315529805) (lf 131407143526599)) (node (node (lf 86441664369572614550798358) (lf 3391829) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015911211163) (lf 125358956118106) (lf 105015911211163) (lf 105015911211163)) (lf 12617996333166656798742) (lf 62129722662989)) (node (node (lf 100616656707747) (lf 10200743941) (lf 100616656707747) (lf 100616656707747)) (lf 35738356162593) (lf 999920078253801626) (lf 111225898279995991999184976)))) (node (node (node (node (lf 1597587) (lf 9445818464106941382832) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 15301640197) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7121298999747529801888) (lf 1135030266232520908)) (node (node (lf 10134659219) (lf 70926889590849) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 16107315312) (lf 16040583343) (lf 16040583343)) (lf 48933166964805) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576596) (lf 3277083) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953558553) (lf 139650460008506) (lf 35737953558553) (lf 35737953558553)) (lf 14027448519) (lf 66528037642281)) (node (node (lf 88521357631641) (lf 3514795) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021021) (lf 15705358438) (lf 139100906021021) (lf 139100906021021)) (lf 66526426882121) (lf 139104127590573))) (node (node (node (lf 581639) (lf 141303956054201) (lf 581639) (lf 581639)) (node (lf 8560118009301034123400) (lf 1187975) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161600707) (lf 69825364418591)) (node (node (lf 10537312403) (lf 141304224751857) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607917) (lf 125354526933016) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147913) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3522871) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107875993) (lf 123158724870216) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192777) (lf 136904835899593)) (node (node (lf 12013838499) (lf 3457393) (lf 12013838499) (lf 12013838499)) (lf 69823350956087) (lf 136903762043081) (lf 132507192090799))) (node (node (node (lf 1417361) (lf 140754468700348) (lf 1417361) (lf 1417361)) (node (lf 1053944578930204834) (lf 15301927012) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412634141899923931268) (lf 140202699579551)) (node (node (lf 118209782161559) (lf 3195139) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685090995) (lf 126455112319016) (lf 12685090995) (lf 12685090995)) (lf 113813212455107) (lf 1892455)) (node (node (lf 12684894365) (lf 3342661) (lf 12684894365) (lf 12684894365)) (node (lf 11584834534455803985946) (lf 16912449620) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14430134419) (lf 130307900137643)) (node (node (lf 15369314469) (lf 3383707) (lf 15369314469) (lf 15369314469)) (lf 140200551866551) (lf 122610379350219) (lf 9372026984762365821102))) (node (node (node (lf 1695879) (lf 140754602934462) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 12483436602) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118210990497987) (lf 106390194929471084095471648)) (node (node (lf 84628054252200188107210772) (lf 3260685) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1396149973103861798) (lf 131953610063926) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14832738507) (lf 1044962122311188646)) (node (node (lf 14966595743) (lf 3408215) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844221082) (lf 136354072559706) (lf 855787295844221082) (lf 855787295844221082)) (lf 119311441649815) (lf 13429788191944442740780)) (node (node (lf 127005875314855) (lf 12214255621) (lf 127005875314855) (lf 127005875314855)) (lf 96718788228421268288241712) (lf 53332555817045) (lf 111225898279994892218925104)))) (node (node (node (node (lf 73733) (lf 1728691) (lf 73733) (lf 73733)) (node (lf 128104984289447) (lf 1916933) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933327044768) (lf 1135030266232406172)) (node (node (lf 10403111059) (lf 70926621089889) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 16912621692) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527527676485877828) (lf 9445746396616225063072)) (node (node (lf 1269787) (lf 3375401) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 119859653066816) (lf 66524279136281) (lf 66524279136281)) (lf 14966972619) (lf 136904835916005)) (node (node (lf 106113677893785) (lf 3424613) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472877) (lf 139653412798566) (lf 139101174472877) (lf 139101174472877)) (lf 66526963769429) (lf 9298240007368015970476))) (node (node (node (lf 1630343) (lf 140754200232120) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 12214919222) (lf 102816082665643) (lf 102816082665643)) (lf 8338874188302428700867) (lf 123710025195679)) (node (node (lf 30238247673875) (lf 141304224686273) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855301943827497320592) (lf 136349643374616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502109321) (lf 128108474425509)) (node (node (lf 981871590655615122) (lf 3506491) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526425) (lf 131954818023496) (lf 12953526425) (lf 12953526425)) (lf 132506252353743) (lf 136905372803241)) (node (node (lf 15235080355) (lf 3375481) (lf 15235080355) (lf 15235080355)) (lf 96114251527134608856825886) (lf 123709622395033) (lf 140203907735759))) (node (node (node (lf 1679493) (lf 1720445434923434078) (lf 1679493) (lf 1679493)) (node (lf 7315267629) (lf 16107233392) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 9371954918371161129118)) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (node (lf 12013838485) (lf 138549740404776) (lf 12013838485) (lf 12013838485)) (lf 129206375243971) (lf 1612345848116068390)) (node (node (lf 14832607389) (lf 3375433) (lf 14832607389) (lf 14832607389)) (node (lf 105016045559987) (lf 125358687682646) (lf 105016045559987) (lf 105016045559987)) (lf 51132995510293) (lf 129207851638955)) (node (node (lf 30239321546787) (lf 3506559) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833759) (lf 121510733373595) (lf 70926084202605))) (node (node (node (lf 927837191354318982) (lf 70927023841401) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 688145) (lf 7449485359) (lf 7449485359)) (lf 127008023060679) (lf 141302345490653)) (node (node (lf 88520954929301) (lf 3211535) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091751) (lf 105565599039546) (lf 105015777091751) (lf 105015777091751)) (lf 15906513101) (lf 62129454243941)) (node (node (lf 12819095703) (lf 3539287) (lf 12819095703) (lf 12819095703)) (node (lf 1548349) (lf 126458870415456) (lf 1548349) (lf 1548349)) (lf 999917878962176150) (lf 132507057873069)) (node (node (lf 127005875364007) (lf 12885426181) (lf 127005875364007) (lf 127005875364007)) (lf 96718788228420168508112928) (lf 68725718605909) (lf 141303419363561))))) (node (node (node (node (node (lf 1204357) (lf 141303419314385) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1089620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744825) (lf 123709890977997)) (node (node (lf 663569) (lf 70927023808609) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 15033171985) (lf 12819243183) (lf 12819243183)) (lf 7896134315035445444742) (lf 141302345490593)) (node (node (lf 119307280507017) (lf 3408153) (lf 119307280507017) (lf 119307280507017)) (node (lf 855785096552530086) (lf 123157785346106) (lf 855785096552530086) (lf 855785096552530086)) (lf 1695823) (lf 62129454243881)) (node (node (lf 35736342749209) (lf 3277149) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187757) (lf 139653010145376) (lf 106115557187757) (lf 106115557187757)) (lf 53332287348821) (lf 139104127639725))) (node (node (node (lf 1220741) (lf 1024101) (lf 1220741) (lf 1220741)) (node (lf 128104447385737) (lf 16644087928) (lf 128104447385737) (lf 128104447385737)) (lf 5033746499) (lf 69825498701911)) (node (node (lf 7748434236364146507923) (lf 141304359002353) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 102264782405656) (lf 62126769446953) (lf 62126769446953)) (lf 114912455614661) (lf 15772475619)) (node (node (lf 10404368998033204142098) (lf 3522857) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526455) (lf 131954281152576) (lf 12953526455) (lf 12953526455)) (lf 8781650092566125297862) (lf 132506789404841)) (node (node (lf 8264866511433774596240) (lf 3506535) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (lf 66526963769417) (lf 62129856897071))) (node (node (node (lf 79791760605864921497911300) (lf 14020102025498287898684) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082649251) (lf 688135) (lf 102816082649251) (lf 102816082649251)) (lf 55530505183301) (lf 140202833862815)) (node (node (lf 30238650327059) (lf 9482770506747171700960) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466531) (lf 105564391079976) (lf 1466531) (lf 1466531)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 6241394717) (lf 3408193) (lf 6241394717) (lf 6241394717)) (node (lf 106115288604825) (lf 14630469716) (lf 106115288604825) (lf 106115288604825)) (lf 8265082710607389065360) (lf 8855486620552901755048)) (node (node (lf 11342749859) (lf 3506553) (lf 11342749859) (lf 11342749859)) (lf 106115691372719) (lf 1117015867454570648) (lf 140203773485263))) (node (node (node (lf 647199) (lf 1720444884026638398) (lf 647199) (lf 647199)) (node (lf 15906218155) (lf 17046683655) (lf 15906218155) (lf 15906218155)) (lf 56630687899719) (lf 70925010329633)) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103366442500260) (lf 12214501430) (lf 103366442500260) (lf 103366442500260)) (lf 981897982156300482) (lf 131407277777095)) (node (node (lf 4228128799) (lf 3539273) (lf 4228128799) (lf 4228128799)) (node (lf 103916399583387) (lf 138552827412566) (lf 103916399583387) (lf 103916399583387)) (lf 1540282755513507910) (lf 1071985919098699946)) (node (node (lf 56628003266595) (lf 1187845) (lf 56628003266595) (lf 56628003266595)) (lf 9371810785588483047582) (lf 999920078253867210) (lf 62129856716849)))) (node (node (node (node (lf 1335431) (lf 9445818464107210014896) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 14630821978) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171361) (lf 139103053766813)) (node (node (lf 1712273) (lf 70927023611969) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 15435874321) (lf 16040452267) (lf 16040452267)) (lf 8486466157489704943750) (lf 123709622460577)) (node (node (lf 101715631349897) (lf 3522841) (lf 101715631349897) (lf 101715631349897)) (node (lf 855784546461073558) (lf 131953878499386) (lf 855784546461073558) (lf 855784546461073558)) (lf 6375989319) (lf 62129454227497)) (node (node (lf 53330676293661) (lf 3440993) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685107357) (lf 136354743648356) (lf 12685107357) (lf 12685107357)) (lf 53332287348809) (lf 139104396091597))) (node (node (node (lf 73735) (lf 13872528070709319761976) (lf 73735) (lf 73735)) (node (lf 8560118009301034123428) (lf 17046741118) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161584323) (lf 69825364451415)) (node (node (lf 10182728842672787832836) (lf 141304358969569) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132503030849705) (lf 117657945423896) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035271) (lf 15772442787)) (node (node (lf 102814874558611) (lf 3424567) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719529) (lf 13422461000) (lf 106115288719529) (lf 106115288719529)) (lf 53331750395977) (lf 136905372803301)) (node (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (node (lf 69823350956091) (lf 139654620758136) (lf 69823350956091) (lf 69823350956091)) (lf 123709622509769) (lf 132507192090855))) (node (node (node (lf 7379454313395251101828) (lf 139104127525053) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 837765199746654370) (lf 14630838362) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 118207768879251) (lf 9482761497348356702400) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 119858042454056) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443753096) (lf 1044961022799544484)) (node (node (lf 12684861595) (lf 3522881) (lf 12684861595) (lf 12684861595)) (node (lf 9150449853405433495704) (lf 1917012) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8855446076609772716176) (lf 131407546245323)) (node (node (lf 15369281699) (lf 3391869) (lf 15369281699) (lf 15369281699)) (lf 140200686117023) (lf 1558297154291458074) (lf 9372026984762366017742))) (node (node (node (lf 1695889) (lf 140203773386943) (lf 1695889) (lf 1695889)) (node (lf 12684992677) (lf 11275477032) (lf 12684992677) (lf 12684992677)) (lf 98531217785703672605851654) (lf 70925010214945)) (node (node (lf 31338296188951) (lf 3178765) (lf 31338296188951) (lf 31338296188951)) (node (lf 103366442385556) (lf 125356540198966) (lf 103366442385556) (lf 103366442385556)) (lf 7315628109) (lf 131407143297191)) (node (node (lf 10805829787) (lf 3424597) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 126458467762266) (lf 102816351084699) (lf 102816351084699)) (lf 119311441748119) (lf 62129722662957)) (node (node (lf 127004935774371) (lf 10201636888) (lf 127004935774371) (lf 127004935774371)) (lf 35738222010401) (lf 990912328639266970) (lf 111225898279995991999184944)))) (node (node (node (node (lf 1597603) (lf 9445818463007429755056) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 15301910628) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933595545776) (lf 1008927827197264028)) (node (node (lf 10403094675) (lf 70926889525345) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 16643981329) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 40136939708425) (lf 9445746397716005191840)) (node (node (lf 7969822186296669536392) (lf 3522847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023607) (lf 109964048269376) (lf 66524816023607) (lf 66524816023607)) (lf 14966989007) (lf 62129453998121)) (node (node (lf 123705863954589) (lf 3539297) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953559213) (lf 131956831289446) (lf 12953559213) (lf 12953559213)) (lf 48934106505241) (lf 9298240007368016167116))) (node (node (node (lf 1122439) (lf 136904835801273) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034107016) (lf 10200743943) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235342531) (lf 123710025195735)) (node (node (lf 10537345173) (lf 141304224751841) (lf 10537345173) (lf 10537345173)) (node (lf 132504104607913) (lf 126454038577176) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013061) (lf 13134568226422339960868)) (node (node (lf 120409073901723) (lf 3359035) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297257) (lf 125357748158536) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573325) (lf 136904835899561)) (node (node (lf 15235063971) (lf 3482023) (lf 15235063971) (lf 15235063971)) (lf 69823350956063) (lf 119311441666201) (lf 140203907735783))) (node (node (node (lf 1679505) (lf 139104060407996) (lf 1679505) (lf 1679505)) (node (lf 1053944579064422562) (lf 15435874311) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026930679425286276) (lf 9371954918371161194702)) (node (node (lf 100615985488019) (lf 3219847) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416606373) (lf 15704850472) (lf 12416606373) (lf 12416606373)) (lf 120410416455883) (lf 61029808136231)) (node (node (lf 14832378013) (lf 3211591) (lf 14832378013) (lf 14832378013)) (node (lf 1414164371881812010) (lf 17046683732) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14698569923) (lf 131407411962059)) (node (node (lf 15369347237) (lf 3408255) (lf 15369347237) (lf 15369347237)) (lf 140200551866543) (lf 122610379350171) (lf 9372026984762097385646))) (node (node (node (lf 1433759) (lf 1153061708313116862) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 12886089792) (lf 1433647) (lf 1433647)) (lf 127007083520195) (lf 106390194929471083827036192)) (node (node (lf 84628054252196339615170568) (lf 3293453) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1396149973103861782) (lf 136351656640566) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 10671579287) (lf 3424599) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844155546) (lf 138553095848026) (lf 855787295844155546) (lf 855787295844155546)) (lf 122609976631447) (lf 132507057873125)) (node (node (lf 100617059360931) (lf 12214902838) (lf 100617059360931) (lf 100617059360931)) (lf 96718788228421268288241696) (lf 53332555817037) (lf 132507192107241)))) (node (node (node (node (lf 172037) (lf 15168323762) (lf 172037) (lf 172037)) (node (lf 128105521160359) (lf 1917061) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 1826911)) (node (node (lf 12013723795) (lf 70926621089857) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688745) (lf 17046683665) (lf 62125695688745) (lf 62125695688745)) (lf 99135164195684672269221896) (lf 15504023779)) (node (node (lf 50031738724379) (lf 3408169) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953443865) (lf 123158187999296) (lf 35737953443865) (lf 35737953443865)) (lf 16040714443) (lf 128108608659657)) (node (node (lf 123705863938201) (lf 3359079) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472861) (lf 16108044400) (lf 139101174472861) (lf 139101174472861)) (lf 53332287332377) (lf 9298240007367613317292))) (node (node (node (lf 1122313) (lf 136904768684216) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 12482723847) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 123710025162959)) (node (node (lf 47830433718291) (lf 141304224555201) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855301943827497287824) (lf 138548666662936) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595131529) (lf 130307497681061)) (node (node (lf 981886983952629915) (lf 3522875) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711688377) (lf 136352864600136) (lf 16711688377) (lf 16711688377)) (lf 123709085556937) (lf 132506789159081)) (node (node (lf 12013887651) (lf 3408249) (lf 12013887651) (lf 12013887651)) (lf 106115691405495) (lf 136904298930329) (lf 140203907735727))) (node (node (node (lf 1417373) (lf 1720445434923434046) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 16643981319) (lf 7315365933) (lf 7315365933)) (lf 47833655337027) (lf 9371954918370892693662)) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685090981) (lf 139649252048936) (lf 12685090981) (lf 12685090981)) (lf 129207314784459) (lf 13208364209916567142438)) (node (node (lf 8117414157133615939732) (lf 3408201) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105016045559979) (lf 126458199326806) (lf 105016045559979) (lf 105016045559979)) (lf 5704818709) (lf 1071986469458690250)) (node (node (lf 56627600613411) (lf 3539327) (lf 56627600613411) (lf 56627600613411)) (lf 7084410014100092207262) (lf 122610245066955) (lf 62129856946257))) (node (node (node (lf 1187857) (lf 70927023841393) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 1187924) (lf 3154468903) (lf 3154468903)) (lf 118211393151171) (lf 123710025212065)) (node (node (lf 84122774184073) (lf 3244303) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091735) (lf 109963645616186) (lf 105015777091735) (lf 105015777091735)) (lf 14832738501) (lf 57731273498697)) (node (node (lf 14966579351) (lf 3359067) (lf 14966579351) (lf 14966579351)) (node (lf 35738222026797) (lf 15705309280) (lf 35738222026797) (lf 35738222026797)) (lf 972895731106496662) (lf 139104127639781)) (node (node (lf 6715398561535624495238) (lf 12885991488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421881) (lf 53332555767885) (lf 141303419363537))))) (node (node (node (node (node (lf 1335429) (lf 141303419314353) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 14362001413) (lf 1384489) (lf 1384489)) (lf 141300197744817) (lf 139103322218715)) (node (node (lf 1187977) (lf 70927023808577) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 15033573472) (lf 16040468655) (lf 16040468655)) (lf 8486430125394151096454) (lf 123709890961617)) (node (node (lf 119309428007063) (lf 3424537) (lf 119309428007063) (lf 119309428007063)) (node (lf 855785096552530070) (lf 125356808634426) (lf 855785096552530070) (lf 855785096552530070)) (lf 5436465223) (lf 66527500754985)) (node (node (lf 53328528793625) (lf 3318163) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187741) (lf 126459138850916) (lf 106115557187741) (lf 106115557187741)) (lf 48934106603593) (lf 139104396091621))) (node (node (node (lf 1351813) (lf 1024085) (lf 1351813) (lf 1351813)) (node (lf 128105521225897) (lf 16912449541) (lf 128105521225897) (lf 128105521225897)) (lf 1450199766641705027) (lf 53332690001951)) (node (node (lf 1220629) (lf 141304359002337) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 105563317338136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119310502125765) (lf 15504007363)) (node (node (lf 87421711769747) (lf 3211569) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639145) (lf 136352327729216) (lf 12416639145) (lf 12416639145)) (lf 1712209) (lf 136904835915977)) (node (node (lf 8265006124671624773776) (lf 3539303) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356244535) (lf 138554572243056) (lf 35738356244535) (lf 35738356244535)) (lf 53332287234073) (lf 69826572574799))) (node (node (node (lf 110512261243017) (lf 141304224653533) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361715875) (lf 1106004) (lf 129204361715875) (lf 129204361715875)) (lf 55531042054213) (lf 122610245099727)) (node (node (lf 47832446984211) (lf 9482770506747171569856) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466515) (lf 109962437656616) (lf 1466515) (lf 1466515)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 4093878293) (lf 3440961) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184553) (lf 15033172052) (lf 136902151184553) (lf 136902151184553)) (lf 8855378520966094717072) (lf 9150634525732254580904)) (node (node (lf 125905424130211) (lf 3539321) (lf 125905424130211) (lf 125905424130211)) (lf 106115691372703) (lf 1117015867454455960) (lf 140203773485231))) (node (node (node (lf 9961593105864873607174) (lf 141304358887647) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686309) (lf 17046757502) (lf 11879686309) (lf 11879686309)) (lf 47834057990211) (lf 70925010313297)) (node (node (lf 1253401) (lf 3178761) (lf 1253401) (lf 1253401)) (node (lf 103366442500244) (lf 117659958689846) (lf 103366442500244) (lf 103366442500244)) (lf 1053955576194228418) (lf 131407277777063)) (node (node (lf 2080595991) (lf 3195211) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 139652339056726) (lf 105015911276715) (lf 105015911276715)) (lf 1540282755513507862) (lf 1941613)) (node (node (lf 56628540137507) (lf 1089553) (lf 56628540137507) (lf 56628540137507)) (lf 9371806279240076607646) (lf 8191345281055680184474) (lf 62129722499121)))) (node (node (node (node (lf 1597575) (lf 8892402629997261095088) (lf 1597575) (lf 1597575)) (node (lf 89464347790445215167578120) (lf 15033171973) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197728441) (lf 139103322218701)) (node (node (lf 1204243) (lf 70926889590897) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 15436226662) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 141302345441441)) (node (node (lf 6789122479188201341064) (lf 3195163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 57731139051561)) (node (node (lf 53330676293657) (lf 3473761) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980091067) (lf 138553766936676) (lf 16980091067) (lf 16980091067)) (lf 66526963769431) (lf 139104396091565))) (node (node (node (lf 188423) (lf 141303956185305) (lf 188423) (lf 188423)) (node (lf 8560081976655523119240) (lf 1187847) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235326147) (lf 52232909938719)) (node (node (lf 86321931657363) (lf 141304358969537) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607919) (lf 119856968712216) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906183) (lf 8634112179769926238370)) (node (node (lf 120407060603027) (lf 3473719) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719513) (lf 117661166649416) (lf 106115288719513) (lf 106115288719513)) (lf 62127843418185) (lf 132506789388489)) (node (node (lf 11208532131) (lf 3375473) (lf 11208532131) (lf 11208532131)) (node (lf 35738356211759) (lf 139654889193596) (lf 35738356211759) (lf 35738356211759)) (lf 136904298930391) (lf 140203907735787))) (node (node (node (lf 9887797121271134814212) (lf 140754468831452) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 15033491552) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 100615985504407) (lf 3162371) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 123156577386536) (lf 12550824099) (lf 12550824099)) (lf 1663051) (lf 1062975421309026468)) (node (node (lf 14832345243) (lf 3547567) (lf 14832345243) (lf 14832345243)) (node (lf 1531963) (lf 16107044948) (lf 1531963) (lf 1531963)) (lf 14698602707) (lf 131407546245291)) (node (node (lf 11611218085) (lf 3416479) (lf 11611218085) (lf 11611218085)) (lf 105015911309487) (lf 1558297154224209946) (lf 9372026984762366017710))) (node (node (node (lf 1302663) (lf 140754603065566) (lf 1302663) (lf 1302663)) (node (lf 15906218149) (lf 12215001142) (lf 15906218149) (lf 15906218149)) (lf 98531217821735768159698950) (lf 106390194929471084095537232)) (node (node (lf 48930482233367) (lf 3195149) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 126456051843126) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 1071984270166999238)) (node (node (lf 10805829783) (lf 3473749) (lf 10805829783) (lf 10805829783)) (node (lf 7010609527555859234970) (lf 15705260122) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 122610110881991) (lf 68727060930637)) (node (node (lf 100617059377319) (lf 11274616837) (lf 100617059377319) (lf 100617059377319)) (lf 35737953509409) (lf 999919527894007962) (lf 111225898279995991998988336)))) (node (node (node (node (lf 873787397950718084) (lf 1859795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824421) (lf 15435874309) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545760) (lf 1135030266232520860)) (node (node (lf 12013707411) (lf 70926889525313) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 16644186232) (lf 1450033) (lf 1450033)) (lf 48933703852103) (lf 9445746397716005126304)) (node (node (lf 7969822190145161576584) (lf 3211553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772715033) (lf 12885590080) (lf 31339772715033) (lf 31339772715033)) (lf 16040730831) (lf 66527500509225)) (node (node (lf 123705863954585) (lf 3375461) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953559197) (lf 136354877866086) (lf 12953559197) (lf 12953559197)) (lf 66526426882073) (lf 9298240007368016167084))) (node (node (node (lf 1237127) (lf 140754200363224) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 10201653272) (lf 1400875) (lf 1400875)) (lf 14161633475) (lf 123710025195727)) (node (node (lf 702645114753925252) (lf 141304224751809) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7084346957107568115856) (lf 15704719384) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035269) (lf 130307766132963)) (node (node (lf 120409073868947) (lf 3391803) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297241) (lf 126457259802696) (lf 136901614297241) (lf 136901614297241)) (lf 123709085573321) (lf 128108474212521)) (node (node (lf 11476983971) (lf 3506545) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 136903762043033) (lf 132507192058063))) (node (node (node (lf 1286277) (lf 1153060608667254972) (lf 1286277) (lf 1286277)) (node (lf 1417261) (lf 15436144742) (lf 1417261) (lf 1417261)) (lf 1026932878448541828) (lf 8265145767599913156766)) (node (node (lf 118208171532435) (lf 3227907) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685041829) (lf 131952670539816) (lf 12685041829) (lf 12685041829)) (lf 129206509478091) (lf 1612349146718330950)) (node (node (lf 12684861589) (lf 3227975) (lf 12684861589) (lf 12684861589)) (node (lf 1414164371881811994) (lf 119861129461846) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14698569875) (lf 131407411962027)) (node (node (lf 8412490009117514285188) (lf 3441023) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866527) (lf 121510733439179) (lf 9372022478413690945710))) (node (node (node (lf 1695903) (lf 140203706269886) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 13422362641) (lf 3288719399) (lf 3288719399)) (lf 118211393167559) (lf 106390194929469984315408416)) (node (node (lf 84628054252200188107210760) (lf 3326221) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1396146674501730326) (lf 138550679928886) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14027432133) (lf 1071983720075411622)) (node (node (lf 12819095707) (lf 3473751) (lf 12819095707) (lf 12819095707)) (node (lf 846779546229620890) (lf 139652607492186) (lf 846779546229620890) (lf 846779546229620890)) (lf 122609976533143) (lf 139104396091627)) (node (node (lf 127005338427555) (lf 12482723845) (lf 127005338427555) (lf 127005338427555)) (lf 96718788228421268288176160) (lf 68725987057755) (lf 141303419363565)))) (node (node (node (node (lf 303109) (lf 1024121) (lf 303109) (lf 303109)) (node (lf 128104447402121) (lf 16107044869) (lf 128104447402121) (lf 128104447402121)) (lf 1597507) (lf 53332690034775)) (node (node (lf 14161207443) (lf 70926620958785) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 17046839422) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527523827993837576) (lf 15772459235)) (node (node (lf 50031738740763) (lf 3424553) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023593) (lf 125357211287616) (lf 66524816023593) (lf 66524816023593)) (lf 14966972615) (lf 128108608659625)) (node (node (lf 123708011454621) (lf 3408231) (lf 123708011454621) (lf 123708011454621)) (node (lf 16980091053) (lf 16644915320) (lf 16980091053) (lf 16980091053)) (lf 66526426865737) (lf 1957999))) (node (node (node (lf 40134926082057) (lf 1153058409375531192) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431523) (lf 12483354682) (lf 102815948431523) (lf 102815948431523)) (lf 46734143692867) (lf 140202833862871)) (node (node (lf 30238650343447) (lf 141303956250849) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855301943827363070096) (lf 139648178307096) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107668971721) (lf 125909316706469)) (node (node (lf 981886983952621714) (lf 3277119) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 138551887888456) (lf 12416524441) (lf 12416524441)) (lf 132505178579145) (lf 136904835670185)) (node (node (lf 15235113123) (lf 3424633) (lf 15235113123) (lf 15235113123)) (lf 106115691405487) (lf 136903761928345) (lf 140203773485287))) (node (node (node (lf 1679517) (lf 1720445434923302974) (lf 1679517) (lf 1679517)) (node (lf 11879686315) (lf 16644104312) (lf 11879686315) (lf 11879686315)) (lf 56629748359235) (lf 9371950412022486253726)) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685090965) (lf 102266795671606) (lf 12685090965) (lf 12685090965)) (lf 120410416439491) (lf 1612349146650951718)) (node (node (lf 1302559) (lf 3424585) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 15705227350) (lf 105016045559963) (lf 105016045559963)) (lf 12544200349672429617172) (lf 1071986469458690218)) (node (node (lf 30239724216359) (lf 1105925) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 122610245066907) (lf 62129856946225))) (node (node (node (lf 139273) (lf 70927023841377) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 14362001425) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 141302345490649)) (node (node (lf 119307280507029) (lf 3260687) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107859607) (lf 12482936890) (lf 101717107859607) (lf 101717107859607)) (lf 15906480325) (lf 57731273498665)) (node (node (lf 14966841503) (lf 3391835) (lf 14966841503) (lf 14966841503)) (node (lf 35738222026781) (lf 131956428636256) (lf 35738222026781) (lf 35738222026781)) (lf 999917878962077846) (lf 130307900350669)) (node (node (lf 8486285992611741450374) (lf 13422362629) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744829) (lf 68725987057749) (lf 141303419347177))))) (node (node (node (node (node (lf 1597573) (lf 141303419117745) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 14362386518) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744801) (lf 123709890977949)) (node (node (lf 1319057) (lf 70927023743073) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 15301640209) (lf 11745452199) (lf 11745452199)) (lf 8486466154191170060422) (lf 141302345474265)) (node (node (lf 119307817394325) (lf 3473689) (lf 119307817394325) (lf 119307817394325)) (node (lf 828762948696850582) (lf 126456320278586) (lf 828762948696850582) (lf 828762948696850582)) (lf 5302214727) (lf 57731273269289)) (node (node (lf 53330676293663) (lf 3375457) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472891) (lf 15705342052) (lf 139101174472891) (lf 139101174472891)) (lf 66526426882133) (lf 132507057823949))) (node (node (node (lf 1613957) (lf 827477) (lf 1613957) (lf 1613957)) (node (lf 128104984289417) (lf 16912523388) (lf 128104984289417) (lf 128104984289417)) (lf 13356277955) (lf 69825498701903)) (node (node (lf 46730922074131) (lf 141304359002305) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783085) (lf 109961363914776) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147973) (lf 15504007331)) (node (node (lf 102815008792731) (lf 3359031) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639129) (lf 138551351017536) (lf 12416639129) (lf 12416639129)) (lf 53331750412361) (lf 136904835915945)) (node (node (lf 8265006124671624741008) (lf 3309933) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356244527) (lf 139654083887216) (lf 35738356244527) (lf 35738356244527)) (lf 66526963769369) (lf 69826572574767))) (node (node (node (lf 6198790635083801870468) (lf 141304224653501) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167055019) (lf 14362001415) (lf 129205167055019) (lf 129205167055019)) (lf 97926681115943859833552900) (lf 140202699612375)) (node (node (lf 47832447049751) (lf 9482770506746634698944) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550856883) (lf 11274977320) (lf 12550856883) (lf 12550856883)) (lf 8560262138234951729288) (lf 1062977070778040516)) (node (node (lf 10805813403) (lf 3473729) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184537) (lf 15301640276) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609906966672) (lf 9150666052579047833768)) (node (node (lf 11611185315) (lf 3187075) (lf 11611185315) (lf 11611185315)) (lf 140200686117047) (lf 1794139) (lf 140203773452495))) (node (node (node (lf 1302673) (lf 141304358887615) (lf 1302673) (lf 1302673)) (node (lf 12685025453) (lf 10200743953) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 18143619768341) (lf 3211529) (lf 18143619768341) (lf 18143619768341)) (node (lf 101167016476820) (lf 119858981978166) (lf 101167016476820) (lf 101167016476820)) (lf 1679437) (lf 128108608413863)) (node (node (lf 6375596055) (lf 3375445) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 123159932829786) (lf 105015911276699) (lf 105015911276699)) (lf 1540279456911376406) (lf 68727060930661)) (node (node (lf 56628540203047) (lf 1187973) (lf 56628540203047) (lf 56628540203047)) (lf 1581121) (lf 999920078253867162) (lf 62129454063665)))) (node (node (node (node (lf 1335443) (lf 9445818464107209818288) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 15033475168) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115288670369) (lf 139103322218653)) (node (node (lf 1812127763) (lf 70926889590881) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 1917073) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 9445746397716005191888)) (node (node (lf 7969714099905612644488) (lf 3244315) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558569) (lf 138550948364346) (lf 35737953558569) (lf 35737953558569)) (lf 14027448523) (lf 66528037642313)) (node (node (lf 87045020344130017658339344) (lf 3490145) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 139100906021037) (lf 139653278580836) (lf 139100906021037) (lf 139100906021037)) (lf 53332287348761) (lf 139104127590605))) (node (node (node (lf 319495) (lf 141303956185273) (lf 319495) (lf 319495)) (node (lf 8560118005452542083208) (lf 1105937) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 10268876947) (lf 141304358772929) (lf 10268876947) (lf 10268876947)) (node (lf 106114751766697) (lf 123155503644696) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125705) (lf 1876069)) (node (node (lf 120409073885339) (lf 3506487) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184567) (lf 119860189937736) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192781) (lf 132506789388457)) (node (node (lf 11476967587) (lf 3441009) (lf 11476967587) (lf 11476967587)) (lf 35738356211743) (lf 123709622509721) (lf 132507192090831))) (node (node (node (lf 1286289) (lf 140754468831420) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 15301640199) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 918844288368394372) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 125355600674856) (lf 12550824083) (lf 12550824083)) (lf 1486230763086635074) (lf 1062977070777794724)) (node (node (lf 10805813397) (lf 3391811) (lf 10805813397) (lf 10805813397)) (node (lf 34638710399003) (lf 16643981396) (lf 34638710399003) (lf 34638710399003)) (lf 14430134467) (lf 130307900334251)) (node (node (lf 125905692598437) (lf 3359103) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309471) (lf 122610379350227) (lf 8855513644349823500462))) (node (node (node (lf 1433735) (lf 140754603065534) (lf 1433735) (lf 1433735)) (node (lf 15906349229) (lf 12482723857) (lf 15906349229) (lf 15906349229)) (lf 113812943986883) (lf 106390194929471084095537184)) (node (node (lf 48932092846103) (lf 3244301) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772698647) (lf 15704965174) (lf 31339772698647) (lf 31339772698647)) (lf 13758980293) (lf 1071984270166999206)) (node (node (lf 12819112095) (lf 3359063) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844221098) (lf 131956025983066) (lf 855787295844221098) (lf 855787295844221098)) (lf 122610110881943) (lf 68727060930605)) (node (node (lf 127005338443943) (lf 11275378728) (lf 127005338443943) (lf 127005338443943)) (lf 96716463925156082222497824) (lf 1810525) (lf 111225898279995991730552880)))) (node (node (node (node (lf 1089541) (lf 1859763) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 15436128358) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 1135028616763637916)) (node (node (lf 14161191059) (lf 70926889394241) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688749) (lf 16912449553) (lf 62125695688749) (lf 62125695688749)) (lf 57729259986953) (lf 9445746397715736690848)) (node (node (lf 7969822190145161560200) (lf 3277089) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279136297) (lf 117660629778496) (lf 66524279136297) (lf 66524279136297)) (lf 13893198023) (lf 132506789404901)) (node (node (lf 123708011454623) (lf 3391845) (lf 123708011454623) (lf 123708011454623)) (node (lf 16980123837) (lf 138553901154406) (lf 16980123837) (lf 16980123837)) (lf 53332287332425) (lf 8855504637150434525356))) (node (node (node (lf 1368199) (lf 140754200363192) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 11275395112) (lf 32438613270563) (lf 32438613270563)) (lf 15235375299) (lf 140202833862875)) (node (node (lf 1237015) (lf 141304224686305) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 131951596797976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906181) (lf 128108474425541)) (node (node (lf 837756402579759250) (lf 3440955) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526441) (lf 15705112648) (lf 12953526441) (lf 12953526441)) (lf 132505178595529) (lf 136905372803273)) (node (node (lf 12013854883) (lf 3252619) (lf 12013854883) (lf 12013854883)) (lf 69823216672799) (lf 136904298930377) (lf 132507192058031))) (node (node (node (lf 1417349) (lf 2089087) (lf 1417349) (lf 1417349)) (node (lf 7315234859) (lf 1917063) (lf 7315234859) (lf 7315234859)) (lf 1026932878649892996) (lf 9371954918371161194654)) (node (node (lf 118209782145171) (lf 3326211) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685041813) (lf 136350717116456) (lf 12685041813) (lf 12685041813)) (lf 120410282221763) (lf 1612349146718330918)) (node (node (lf 14832345237) (lf 3342663) (lf 14832345237) (lf 14832345237)) (node (lf 1414164371814563866) (lf 123159664394326) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 981902380672499858) (lf 131407411765419)) (node (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 121510733439131) (lf 1974385))) (node (node (node (lf 1695919) (lf 2105473) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 13422960712) (lf 4228259887) (lf 4228259887)) (lf 127007486189767) (lf 123710025212121)) (node (node (lf 84628054252200188107194376) (lf 3162383) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11437260579666835849238) (lf 139650191573046) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832771277) (lf 1908841)) (node (node (lf 14966579355) (lf 3490135) (lf 14966579355) (lf 14966579355)) (node (lf 855786745484361882) (lf 125359358771296) (lf 855786745484361882) (lf 855786745484361882)) (lf 999917878962176198) (lf 132507057873101)) (node (node (lf 127005875298467) (lf 12483338298) (lf 127005875298467) (lf 127005875298467)) (lf 96718788228421268019740704) (lf 53332555816989) (lf 132507192107217)))) (node (node (node (node (lf 565253) (lf 991333) (lf 565253) (lf 565253)) (node (lf 97318121808009) (lf 16107217008) (lf 97318121808009) (lf 97318121808009)) (lf 4765294659) (lf 69825498701915)) (node (node (lf 12013756563) (lf 70926084087873) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 92369177608216) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527527676485877768) (lf 15369789635)) (node (node (lf 50031738707987) (lf 3457321) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023577) (lf 126456722931776) (lf 66524816023577) (lf 66524816023577)) (lf 16040714439) (lf 136905372803303)) (node (node (lf 123708011454617) (lf 3424615) (lf 123708011454617) (lf 123708011454617)) (node (lf 16980091037) (lf 16913350780) (lf 16980091037) (lf 16980091037)) (lf 48933972287513) (lf 69826572574823))) (node (node (node (lf 79790579942186610048679940) (lf 2072701) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204227498147) (lf 12886007872) (lf 129204227498147) (lf 129204227498147)) (lf 55530236715075) (lf 123710025162911)) (node (node (lf 47830836387863) (lf 141303956250817) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499315) (lf 100066832859176) (lf 1499315) (lf 1499315)) (lf 119311039013001) (lf 130307766132933)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 139651399532616) (lf 16711622825) (lf 16711622825)) (lf 132506252353741) (lf 9150666052579048063176)) (node (node (lf 8338730055520019054755) (lf 3449251) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405471) (lf 1117015867454570696) (lf 131407411994831))) (node (node (node (lf 1679533) (lf 14093889002892771967038) (lf 1679533) (lf 1679533)) (node (lf 11611234469) (lf 16912449543) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 1843297)) (node (node (lf 7896026202252887867526) (lf 3514795) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416491669) (lf 105565330604086) (lf 12416491669) (lf 12416491669)) (lf 129207314800843) (lf 128108608643271)) (node (node (lf 2214846491) (lf 3457353) (lf 2214846491) (lf 2214846491)) (node (lf 103916399648939) (lf 131955757547606) (lf 103916399648939) (lf 103916399648939)) (lf 1761367) (lf 1071986469458493610)) (node (node (lf 56628003282983) (lf 1089543) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548574) (lf 122610245001371) (lf 62129856913489))) (node (node (node (lf 270353) (lf 70927023841345) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 14362484822) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 123710025179297)) (node (node (lf 101715631349911) (lf 3178773) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642841239) (lf 117660227125306) (lf 105015642841239) (lf 105015642841239)) (lf 15906611405) (lf 66528037642343)) (node (node (lf 8191210140627843104918) (lf 3440987) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311931) (lf 136354475212896) (lf 68723839311931) (lf 68723839311931)) (lf 999917328870719638) (lf 130307900350637)) (node (node (lf 8486322021408760414342) (lf 13422862408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691389105) (lf 53332555767837) (lf 132507057856721))))))
set_option maxRecDepth 524288 in
private def p1095566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x344614680789a1f25ac686c6751a17236c4c54d098e3e20d265fc01d00321bdc39e8cbe99bf007c00c86f719be12842988a1c9a0f18cc2bc4d05867620e267dc58119f5265e4e689969a071e340304d0197c22462484c9911211324e00d801901ee324c4804cff940216842cd8a0d1182288267ecc33130d33ee500859b0b3e28344fe863d19e933e641a87370e4a33cc50e8a150f3e216a65dc20f0546247c65d83f699b333645104cf78e6e20d2653c877194e217450a861b19eb11e42be4cf393aa236c49582f099e3249c677c9d1128133862c0883519c233b64fe859f140133860eb8c3519c133ae46d89bc99d30a8c66e4ce799b228844558a0d19cb166c5004ce3937a26fc4a24cdf8e3e1ce466f8a1499c3285439e8cdf83c227b266ec9ed19b71cf463a4cd98b42280266bc2f113e1143642e850d10b533562f785e699a70ec4178490d85820dc247cc61f00ca048c47c89c91219286643788710ca22862668c2c7070e0dc2667c7391439333619788b5106e278c00b8397057e30f4171841b035a085c13282b70e560752665c4e10bd5332647189cf10b9331e1c68370998b0b1c1824cc3865220e2660c9dd002e0afc61e8329051a20dc500882714221c6439981fd001e06b417182e7073e02d2624c8b3189132fe10789ec997b247c1f88cbb91ba251a65cc49d13da118c0f88a14996f270460186d6996b1e3c4264cb3857e0ca41824beb91ba247a50ccbeb143132c632284df0bd932be3c88060995b1c9c1a28836939727344e54c9d8d361c643764c898b5a31fe460883498ef22d4624ca250fb720945004663803a0064178892711c6246433189ed1892083a331c2f1125a23744d0892711c626544ac801f003a006464486d718ee27e41a286630e7a1ccc39c89fd1422287425087db0d6531de0c68c77141a1ccc63f8a1097b70ccc5ed4c63993a318a439c32f115a0f1c1828309103207e44394cab865e277400b82bf187a32541468ca983fa003c0d682e305ce0e5405a4c15982a273a631c18113ba12ac506818d13f20cbc45683c7060a0c2420c82c9050207f2255c5ad115618f434b85790afa153c2888835095612125edc1f10e4e0c1c631847f17b5329e43b88bd10b61e7c50e4c9d866606044ee8c9d141a06344fc88ad078e0c2420c8219106d329638c883a994722b462d4c498dee1c0c3838a1d13fa16c441a88bd117e3122650c6f70e061c1c50e89fd1152327e2d88834993b16b4455863d0d2e15e42be85110a9e20d439e848499370afc40d4c999106325e30f885c992b0afc19183049927238c49382f0992319242bf4c8f8566106a439c9e313ba21cc327865100f121ce4f189dd0afe12043758079079621ca646c1d7016e3202645c4e10bd930e62d68c3899131bdc63b89f9068a20dc41d88bf0b62287438089fc990f191c4384c858ca21eec03c4c8387320182640c2bf064a0c1a63fc5ad1046289419f8c7d916620e263dc9cd12d1198e00f8019107620dc2d685b1115a22fc50689fd14522874298879f0942198c63ccc7112b131de0c68a0d0b5a31d619f883a98e722043cf882b10b626e4638c9d1139d31be4ee801703a20b8c40b82c505861b2c224801498db26f44df89ae98d7205c1714c698c8e15fa633c9c1105531960eb8c3c98c7277400b8c6185960b2400a4c5f987a27c262ec32f106d316e19d88369267238c4994c59914e213262bc8b518ab0cbc41c4c5391be2482628c7191069313e24e88df91be2582626c77b109d312e23485630a1a1b52624c9f9031a2832623c973137e2752622c33b117e20da331c85b10c621dc33188350b5a28324aac9b712a9310e4fe8463093931065108821140130fe1cb841a987b0afc194830698771c7c61cc8bd106930de4538397109d30d623c87250b621bc440a857a986727444cd4c3189f60182617c8ab0b7620e2609c4f1182530b636586c909fa1e240304c2b8d961b2427e844e9847147c6114c298f92147c03c4c2784921d8a612c1eb0e4e1bc2611c29100f13086454886c983f1a9c00a4c1d89e617aa60dc6d71833082c60bc99b182b274448c4c1389e62132608c81906c2179a607c23906e53036350881a98171ee4451886c9813031c0628bd2980f0bc436b8c05925a300e4d989a098030f54328887497ff04d42f34bfd81820bca5fdc1e105e12fe6351881a97ef15542a9801497eb18240304bf387222f7a5f8c2cd059e00525f7c75d0ec609bc279806097db22844384beb8f8a1f0c03c4be991f223b602688d391a623b2466c8cd00012f9e35484e10ec12f9635486ab00292f8e000804d119a271c4754be193a2249a5efc7830f0201825eec2c107020dc25edc817178d2f661da885a97af11e42bb446f88de2f5626e843897a707940f38bd18002019446889c911f12f3e47c8064979b27444dc4bcb885a10a43ad4bc98a9e154400a4bc783e21bc25e2c82116892f065e08bc390422c525e0cbc115e20c4c415882117792f065e0831310422b8a5e0c82b0dfe2eee4108b48976f2edc5dd81d115be2efe18e8abe977b2d2437f8b4c97772edc18b831303a22b0a5dccbb916ae168c5964bb98b1a16445984bb7861a0b8a5d9cbb3176b2ed45a0858d16892ed62cc858716ad2ece5a78b610b062dfa5d8c81f10422d1a5d7c0230126052409b806700c1) (q (ReplayFast.packedGroup 6 0x313c50a4bc99336256e4e889588cc7158406089f1016e03b433180e514023304670491f923e257c65c46638cc6246e6248a0c8cc727c4331818d18ed198e43b801b003203dc48088e3139e198c4fc88ad1452345c67446638032006c07b890511b6251448088e3139e32cc43b83a307e633a451488a107a228941bf89f48cc315346834561940a03b405b856101d6198418688370dee2f244fc891b0b6227f450085ad141a039400f801b003233e42ae896911b2256c2508531143a1ce438f866297932804186831b13da20dc3998c9292370c3441c46618cc216b42d88a0d140227f45e489f90622246c68b89f0979321dc00f801b116a22fc5e4491b8cc216b45068a010b6227f460b8a2906220c6c4f889ed17b6246c50a4c1790ee007c00d88a111522f265128a1d0bfa14c4504cd0f0ab9246e43b8903143a22c46704903803e006429887010f3e31e4250466190ee007c00d866113f2230445a88ad141a28945148a010bfa15744b488d9131219bc30d861f182d198e4f68315195627c2330c9e313ba005c188831b13e227b46598c3d03da07a45e4857b0af214740be80788ac3281407680b7003e006c00c85610cc616b42d88a0d140227f433083a3120627e40c6866501ee321c514490390e625a446c891b19fd21ce00f801b1a6919961d18d308cc316c44fe8a010b5a28343308a290cca27e400f801b120633e42ae896911b2246c4f8887318c5246e62d866b92b6246c00f801d00321bdc66f820f094227b42988cce8cc316b45068a010b6227f433289f9003e006c00c8661120633e4335855d12d223644ad84a10dee316a330c5ad141a28042d889fd0cca27e400f801b0032240c67c855d12ce25a447188d9139e256c42e861b0cc2187c24d8a0908b215342bf4903803e006c00c80f7120623644b48d358aba33e62f785fd194e2892332c01f003600640c68d3501ee222c48189071452236446e896912be15742f886651412126c2a6864719f1198e2b086631a0a27e2331c561140a03b405b801f003600645008663074634e45148d37141a063407b8c87920623644b4855d0be2321c5044d3981da28142b086630762330c4f84d3793c6277431e857d106a21c44368c230dc605bc2554c93904e2842331ca01107220d44138a1106520cfc38c89f113da28540f08663192534d600f801b0032063407b8903120a236446d8969128a15741f985ef0bfa0de44288a249a67109c242456198ee03b400f801b0032158451488ab11422834512818d01ee240c46c8969140217f42ae45618ac20e8c05b8d31876233fe65989f099f71ea442c45618ac231de63b89f88ac321dc50280ed016e007c00d80190ac216b42d88a0d140227f40c680f71206241448388d911b623744b4898b12be15742fe85f1144a2824458854d143a14c4339849b0c3633e622c857e8ac321dc076801f003600642b08a29115622a45068a1d031a03dc482890711b623744a2895f07ee0a8c4f68c7519b61bdc676c9fd19cf14c42504561940a03b405b8a0110ee1584672ca0d116633864128a2499bb0ca441d4561803e006c00c818d01ee240448188e311b2273c4b4855d0be228242a685790c362172077ccc9120103b6076856101dd336609a837699771e1c0304ca7872e214250cca19138903be0778cd89433083c106c8e1124503be2c080ef13f233fc68240ef841a27c40778a18923b26fc48e4a198b02330a077c20d13e2281407780ed016e345c50c4c179a6215e250cca19182d32860be828d07c1286615f8c3d0652160441d86f703ae21dc4ee801d0032005c69989ed041e246448e88e311b6273c4a2885d07e6186c1bc857905c606b45e4420d940a278c4ee8ca1041a0e8c1d88a19145108362c080b7194e28a46708cfb142a28042cd859f141a27f441a863d0e6e1cf42be8a1d13da11641064ca78b0220d46538889143a1cdc6764ca781de02dc670858119f233b2650ca0501de03b405b8ca70762305e6738a28841b007400c8ca10546083460b86d8994f21dc2c08ca7145233ec45588a9142a283450e85a513fa337400e80191942078465d4ca790ee160400e80191a6627b46728a0d117a287415183f71282251447188db139e247465382130e2627f2699c58118ea336c39989fd1422169450688b310462892698c54d141134be1cb82e29a5b1e1c4094d038f16340a695c3c7192932a6186801f00320c6c4f68c3d03e220dc50a86f70e7a27f4627cca908c6313c4d14d29906e32b437b873d0e7228544fe8a1d08c6349e3cf86d49a4b09b40ea4ca98dee075c0f8873d142a27f4621c4630db1265618680e5132a256448c801f003a006415f8c3d1966075c1e188370dee310c4f6820d1952285439287190e3e27f45088a1d09421f943594ca993ba005c3688ca898871bdc00f8019195a1cf46218a1498f331e442d4d238c4621744e788e3130e19bc2fe8a009a431e7c37c86d6998b118c2b14cbf8776331265cc01f003a006461e832903ae20dc37b8cbf041e32e44fe4d1f858e0f441b84cc1998232ca674c62310b9158606089f1016e16042ca858f0b2615840778a21141a27f46618d1710ee230445e88ab13f22874514885d139e238c4a08ce907ed34763278d1b8f8e21b268cc4790dd9345e1d18cb29a2b2164689cc71130d32164378c8510e1) (ReplayFast.packedGroup 6 0x19bc01e8a77113e1cdc5484d8380d2014417a82f303c20e8c1d883a5151a2a74538886f06ee1ef41264d7980d6019c029804f0b9e185c32e8613114a19dc6bc8d83109d361e46c89b89b07206453d804f13ce20844138a95151220d448f86c105d2025c05a4d798b9e014c02786130c2e019c035865d114a35e440c88151096360a6c2c6c71511360e0358d3900d201441c6824b1b031d845474d7f80ce013c05081389afb03042b24d7b90422a526bcc013001e173c029804f0c2618f42ab4d7780d601a4028886f10da213c4268d7706b6092c0dd81bd1a721d6a6bbc06b00a61d7c3ae85d1086e138a6bac83907f601a4033838d19860f6a6b9c08b01121eb43ba880e9ae30a8c3f54d6f8aaa04da3edc88b0fb535b619983069ad70de44294d69867e20da6b3c1f70de935960fb86f09ac718144284c17831a305a6b0c4e50bd9325e1d58c969abf228c427494b91462132470c8e11295357631188589ab7063401e831b01ed356644f85310fe1355e20b838714e13556190882a9aa70afc5368d518182353e1d282f29a9b0b0c6a5c2c50029352638f88b1106d249e49389d11201351e51689e300f6029c0548be29a8b22844264d438b6229dc2228a7a91a327244684be997d201926a0c0c105e934fe5e48498875f061c1d783f69a7b0cfc11948eb91d60132467c3c1082d233646788cc9a77131453b4cb18a9a32c269cc81b086a343c2ea884c9a6f22241d5885e9a6b10a427784549a6306b417e82e69a5b14fc6964d298136036a641c39b1905349627c84f50d8d348e3db81f50ddd345e68b8cb58c1a32d268bccaf109a213c3078c829a1f304c2714d0790da21c41e58c2293d312044f44cff89f6113a67cc54f08fe33e4376857f0f6e1ed406c807899f3004c23f86ed0de21edc0fd4ced96ee16b45ac4ce589f61152649cc9319ca2b143858b3299cb1c4c3848ace99c31edc4084cdf810e022c53f8a850b5a1a5a649cc93171132e6654878f0f2232e266bca91110e2a72667c6f7004a009c4ff87070e1a285c5098ccd8d361b2a660cca90f1a1e2c65ccbf500c232ae1cd885099532134427839917e9324e59c870d15a9323e6478b350e1a2b42647c6fb0dfa2b12643c54d0bda178c2bf80990c1604da5fac60b17e931e61e3887098ef0e5c1724c6f88ee1bb262fc7210ddd287622486ca941b0a1440449fd83d20c1a4fcc819060927b64d9895e93d31ed437649638c3a19ba491c4590de9240e1d281d705e1126e1da8ce885df09ac03040eb868220da00fc6a30dd90076510801d09360c3407589e9016e007c00c883710721bdc2c085bd0b7616d450089fd141a28144138a110e561c6450e8a150a62118c250895911c6266c36c81d705de317a332c1d7060d126e00e8a21093621dc05b8a01104a209c5128a111162228445988b50e621c6450e8a29141a27e44fe8a150cca165c481449b90ee0c3407589e9016e007c00c883b0b0216f42dd85b5140227f45068a05104a209c5128a111162228445a8a1d145227e429886651206188c6748a15139e1a6c4718959130e26b4250849b0ce61c4c22c83ed13da1bb40e8879d10e61b2200ec01d1441246e3d68c2090e71d943f647db8c4619ae1d8885c803b03ac4f4801f00320d043ed88731236247c2de85bb0cd628044fe8a0d13f2209c50888370e661cac38c89ed143a285400e853108c6248c24d88e112c5313e3118ce913e3311c2b14969937e25ca48fc3411071246e1a08581107121ce3ed80eb13d202dc00f801910ee21cc48d85bd0b7620b450089fd141a20944138a25142222c445088b5143a28a44fc85310c46199442e8903139e275450a88e311b61a6c4ac892b0942126c389845913da1bc40eb81f119ad246e48d87db10e621dc07589e9016e23745008825104e289450888b1114222d43988719143a28a463789f891bb0d0441d48739402160c672466b81d627a41a08837016e16f42dd8a0113fa2834335887291b327444b7466b92d225b446c88dd0cd6247c4f8401d803a00643818c628fb703ac4f48341016e28142da8839107621dc62787db144a22c445088b3116a28745148a0d13f228044138a110e621c64637c9fd142a19944814c638546084a627ca0501d627a41a085b5107620e43ed8a25116628345008597104e27f43988a10927b23f44d5893c9893074439786c898831e341ce884e8cc70e7c1ce866297b7118c36a49958d3a206a3f1c337191d198e3c580608ac30b041c082e281d703ac62040ed90c20fdc3f1867281d702dc2b080c113e2198c18680ed01d62f6c65489f9132a238c41c89cf1336039400b8cb3187a0afc41b83c3078e28a46948c49141a1f6c5128397199a0b8c34481ad10aa1b046924c4999660f1c51483c507860e8c15f89e30cbe33a443e8a25072e3334172814f0345305e298867297b72f6c43b8cb3187a0e8c60b89f9118222d44568a0d144a348c5144c1783ae0c3418d89ed03e2285448d83a3105a21dc3ed8a251162228450e8a290f3e188c6748903139e27544fe88e311b625044c3899f140219cc36b88270fce28441fa837918dd2f6e186883b0dee21dc4ee801f003232cc61e82bf07460a345ed89ed063627e446088ad117e0ff45068a29143a0b8c67481ad139e07f4471872512b233b25edc6f7003e006466d872713fa))) (q (ReplayFast.packedGroup 6 0x1d7427081bb1bf11ba630b854d0cba01a402889e7146201ac029847f0dd2206c5f88e2f0bda13943ba87ab0eba06ec12546e98dbe1ba46ab4e3b802202646b04e3983a21b3271bce3310b538d63ac83769c671e7c5468e318d462a3a60fc65d183e21c2717c067009e38b604f813698c3279c5188c609c57019c02782c7059604da714ca8f0a9a15fc06b82c70592321c27080149c4f1a6c64d4e25802211fc06d857e9c471ef44364e2193ce28c46a6881a9c3f02641b84d939b26206a30bc6171c3b2a2470dc82714f5386645187b310d9385e60189749c2b0e341ed4d53811602246a94e13987e29ca708c30d07e60fc40c682a314d20d245354e0f8df2349c6cf885c9b43162c6d04d838f3a360a66fcceb1055185e66f804f00a6185a706c2c11329382e38c86ee9c1316a44154e078f3e2a42702c6b91035361e6c3882a9bf707443644cdf99be37ec5474e0393ae38063f78dff936626c26fec531093137ee034805100d6014c3bd869d0eba1d6c2718013086a092c6f8c2c11035337e66f865d00d2013c03580531be2362454a8df71aea1f4c38c88351166184a6fccbf1049535d6450884f1aea21c26fbc06900d621143bd8c510f9d37d66e385629be70b1440d4df199be19740458087009e014c30988b70d2d37663c2808b011222c469cc72b1025337e32e8dd90cbe1a1c69c8cdf1bdf362454a4ded8d36074438e86ca9bd30eac42d4d3994f6362c6c48a9500a6013c6ec86170b6e29dc2dd8a690d0e1604540865d00d2019c61f8a731bd22a7443688711a720f6c1c6884f1bd71dec5474d3987461e74034806b06520afc1e8883714e21bdc3958719151a1f3c231877b0d3a1b544278d39133a0de43b089cd046a24d41a94de98c56378c5368329106e1cac38c8a91151a22246f3c79f08c637964f888589bc703041888d7d076237866cd82f2987f0224043833b187d377e00780130aad37761798c0905e123ee47d80649bb702dc0864dc59b8a2a426ecc04f00a6184a6a9c79d1aa52f364e78bcd1055354e6a9880e9baf118c6eac56312ea374e4d989a10da9374638a882a9b9f344c3374d0d831a34324dec18d113a19bc4de882a9b9b26444c74dcb802204d46b04c1f80a6013c60f88a1115618626ddc2c106dd35fe51889e70eaa1d3440d8db917e1307e54a8c1f114636ea60fcc1f0cba01a40338051009e21d4160836f06e22f9409c8d7f001e372c40d4be58bae04d45f2881a9b7320642708be706d617b260fc8491532307c4558db8983f2124029804f0c312f9603580691462279c60f8be50f9d372e3aa824c9b9306346be866f1b8f23644c34dc58f5a2a3a6e1c7e91b83273c6dfc9d1135936f63e9875a9b77207454c4db9903a2a526dbc087010a03446cbc335022935de44c85310b4619b2685c8a10fe21fbc3b2879d1aee2a3a46dcd9510351976029804f0cba236c31e86470c25236e6858a7b11b62a445478d9710422a543958d8a9b6b16d448f4d978eea022c0448813116235ea6abc08b01122044422880c91b719746858d97150a014c02786130a9a17442f788db14da355c53d4db38f3e21626abc82715122a3c03480510ef61a743b0881b058e0b2412548db953a29ec30d88da91c71c643e948db9af6236c54688870112021c6d78a771b4e261c47189cf0cd6217453983a3076a22d46ab4daf811602146d5c4790e4a16c426448db910e1e7c42c89cf13aa238c46d8987133e369c53b8daf10422a546d58db18b6220ea6d7c8870f3e21644e788e3130e35ec1a0833b14d229cc2cd8dad831a19ba6d5c6f70e7a29ac6d4c1e10dad369e2cb8da18a6219b26cbca9d14f6186c33b86791b122a5441c88351b2e36845464da591120ec4679866a9b472754495c9bf125536861868cc3123e341419f8a6d14d229cc53583b1104e2a24398872b14ee2a4401e879f1b2230544314d9f93aa36764df899e9b2f20d438c8d8a9b13208453d4d838f3e2a345478d798d461d6a6a9c775151d352e02789e701a2035c05a4d0b8cba014c02786190c66185a32eca7b00d6019c32e8053009e342c30c86370c2d342e033806b1a1619542e88a7b1b1235e430d8d831af629ec54288a11aa60b0c450883714fe160c6c586f7102e29fc0358a3113ce1c64398872b151a122453b8a9108c614c42b1896f11c6256424c843b0872352a6a9c83301d60c3453d8a7f150a160c53482bf05820cec5368a7114e635f46cd8d529b07019c0358d0b0caa174c53d8a7f150a160c6c48d790c3628c44f3881b1042209c54a8a8911421a7c35080151b2e0c3419d8341067e0ca45398a6914d629b40608d7d1b06366e4bb8d99932224ba6cbc8370e621ae42e080af05cd365600780110d5935ce6b98a8e9b272f945474c1f9462279c3528c1e9a1729ec33b8d0a9b1329ec685cd891af526f668589bc9b1301ac0338053009e362433c865b114218626c4cd891071197632d865d0c0a36364128a989b1329fc53d861b1b1219e41868cc306820cfc19d8a6d14d229ac53980c10b1215944b788e3123220d46c68a77007a362c6c8c6f70e321cac5468a9103c2363e15182109b1b1cc46c5c827151136261868a7b14fe186c2f7806b00ce014c0278a850cb618642c188a1106a330c1a0833f067629b45348a6b14e603040c6856512de238c480898701ea) (q (ReplayFast.packedGroup 6 0x1e741ec83cb0746323c4138b1516922b8c5548ac7063607846034d119abe204c1ce82b485a322a4328886d0f3a05e448d83d907962fdc1d18cd717ca15e42bf85b508b234cc2428433103634446af82d505a22ebc41b86f70e722e1c69d8ad31a9a209c58a8ae3063625aa6a6caa1154a0c3c4b54d118f3a1e143f98837061a0cfc5c38c8f15a634444b58d3b904e2d22688c82715c525ae0f0896b0da9342e3c28b8699af2fdc4c788a90f663864684871f10de19442b686f3187f00dc6884c058f760f4c4374bf78c9e302a5f2c5b119ed2ebe39586ce938f0f6443847f78fee271a4e7c80b10221e2c2a147ff8ffe271e2a184f71099263e4548d7292e70f64328887092bf297403c495d8bce17a421a84e491ef271c47b493188521392331ca130cc50fee1e8830a81cf29ec6c580e71a760fec30b8e3f14f61814542858312622a342af808b010a28c403585ef17ca29dc231895d153a257c3118df492bb039c69d8e3f0cba350c6fb8d7481cf38fc07388a112ba384a4b5cc0505e1257671f80e71142185c32e8871074634ec5488605150a29ec547895d133e26fc4e7495d9a762a4430b8e3f0c0a2a1444f80e71142197443883a312622a342f783fb14f62a3c2c189cf137e25cc4ae856308c629dc2de8a69031a19bc4c78991129225ac1bc884f0ef6362a4e7cd8b135e251444f88a10ef6213c1bc8e11106e1bdc398873314ee29ac29882a31a15257630b8e3f0c0a2a141fd86210cba24c45468d3b1522039c4508bf714f62a3c4ae8a77104e2a243bd869d0e62213c36482db106d25764b9895d0b0628b403d89e30a62118c38084990ace1b6c21e80b703ae302461e8a6c92d7063470883f3106e0c6c39e8a6a81cf17bc1fd89311c7e185c3028a8514f634ec5478a910b0601a44f3806b00a62a7466b87d30c4630fc422882d1a9a27544e78baf137e274421d8bcb089e25ac4b989870aba16f42b2866f01ce29a26a6c931151a34ec548879f0c2e38fc3028a851aba0fea61fc931151a34ec5488a9d0f3e185c71f8605150a0fec311806b00d21f4c66b8a7b151e209c42c8a8913a61dec34e8c3f139a213c3ae8a73126a0de41c6823514e20eac1a94d43914221b269dce3f14f637646c54d0d915220d2630c765183f0a8c3f84bf78f3a1e7c4368a9c97e31dcc5474be58e62132c264844909152ebe045808513aa273c4df89d112e6261c2b18da108b234ea498c9311c3925864f38a311a9924c65d78961151e013c0298be50c321a8c30b865d00d201444f38a3100a61dec36386c9089e24c4009855317ce35fc1254be5975e258454786a30c2e013c4f38a3100a618643bd86c70d92072c2248bf71c4124c635186ef1262355a5d7c6170c0a38fa4ccc9bf12d5258638c8e1c92bf2a4454e8cd70c46369a4adc2c7103524c60d68bf68e9326fc4cc46df88b227c21fdc6171c7e29fc6c48a9507f616d42a686e9103628c432e86df0afe019c69489e71c511ba65478a7b0d3a362a36fca7f1b122a541fd85b1146201ac36f84331c62121236fce3f0c2e29fc2a6865d00d2279c518806b10361b7c2f68e2f06ce0dac5f88c1f08fe2a3c3b18be70eea1f4a36fc65d0c2e29fc2a68e3f1b122a5440d874914da11641fd85b114ee16d453485810c0a2a14044808700d2019c02889e7146201ac02985ef085e13942428bf1089e1ba45388a910a621b7c6ab884b108a1dec7118a8919ae0f946a18709082e12645398d0d12b91b7e2d88a77152214c4518806b085e121402984e508b216043ce86e30f7a1d2c54e8cd70d8e2a245ec8d430e12273c4ad849887f7362454a8e3f0c2e29fc2a6865d00d2019c4f38a3100d6014c2bc85770dbe2284438886d10720fec17d83db1262206c1b3895f17e124c60348e3f1b122a5436f88a10c2e29fc32e88710a9a15e441c82fb00ce014c0358a3110da0fec1ed8577106a1b8c40b8433090a1cdc5f287cf0ea617b236fc61714fe153432e85770af2279c51886df01ae1d246c94905937e24123a4ce2b12be318236fca9d0cba185c53f8d89152a38fc3028a850e9215342bb84590af2021c042806700a2279c518805314da371453983b112c221144588a91126220ec37b8baf10361b7c71b8e33151a354e6e989d6975f026c694811705820b0c5d7801512bf10bc2f6493195222a7453680b70a9a01a402889e7146201ac186882f05e624c44a689db1c6e257c3e98d57151d257e498894d13b638dc22c8a7b13ce014c6d7847f14ee113c2cb853112be1c246c2495f925a24c44d9894d12be276c24c8e37088a36124b0ca6d0cba185c53f854d1b122a5471f8a7b0af215dc22c8dc514e60ec405b8605150a20e441a830d0dee354c3748daf0e322a4453b8a890a62165c222849905e636644b04d538dee0c345368459016e019c5188a8d1c8e036c1a48a6b03c20bcc49689b313421b6c6a98e069c8f2a3437b8459016e28c40358011090a1cdc54882f3180a349a6e2c8b5187d1d262a685770af2019c518806b10ee20e441a8749153a335c4458d090e6e29cc242832f068e004406d474990ee20e42a6857900ce28c4035805310e221b41fd8a73113e37121fdc2fb068e0fec06d8d29109e38ec3a4881a9c8b22b441c4e438eb217b2720c82514f538fe6c68a7a9c7b26fc4ae4df9929a24c26abc81b0eb6) (ReplayFast.packedGroup 6 0x29061d2830f03c20bc467883f0947f0c3c0f082110056163c6be4a3d8d4a33e251cc8bb1a2d28de37f8c72946b153c7124a3190fa3572517c6f91a4d005650f8014944f281c51c4a0b940628da4f7c9fb146927ae4f98a3093c3289c51749dd941e27724e8ca2313a1273651589cc9393286c4e449b793fe26da4d5c9eb1355264650b89909303284c4c0497d93de25f24bdc9f712f525de505897692cb0eec668407993ce01e24a7c9e712c924fe4f2894e80670084019402993be00a2025c017127d0126010804a808f0084023404380420122015c07d005500fe03e803e808301f4021402b8056010201fc02b007d010e015804280f3278403c400d801a01e2005c00b00f100260048078802b296400a4a399492005251bca45002928d651f8014946328e400a4a2f94c200524eeca4d0029274652e8014939b299400a49c994ae00524dbca41002926ae51a80149323295400a498194a200524beca37002925ee51e801492ef292c00a4965946200524a7ca2f002901be037801480db01b400a40398072005201bc037002900ce0198014805300a400a493f93ba0052038c071002900d601a8014809b24fc0264001927e0002032c9ab00c9235e4d588d691ab26dc46a48e9936e23a24a6c9c912c910964e68424927727344be4935939a24d2489c9d112f505a64a681689217253449d48fd929a242a47ac991130123c64c88976884b253c2124169922605a2032c8fd00c9013647a804c91df23bc02648d791e20132000c8d70001235646a8000984f1aac61343b98f3e0ee26c8c30f1b2133e60068cf8981300b46044bd3805e2f4a5e2cbc516fd344601c8d1091b7027c46d4e3b8aaa38ea712c00d1c49372e2aa8dca9a0f00e46834cc191723302727c69d1ce1198e3c286629a630b246984d758692396a691c2c91ae92fde1a48e4e865b0cb45fb4cc78582331a614c6a71a45309601c8c28831f01fc0c7446d806211b2235c03108d502ae3538c2480830064020403f803200fa021c0190085006e00d80aa9b631cc46d84e5d916a3972747c33b0ac1384619b8e108fff022c3ff4db78b6a36da67fc02719fd33960138ce49a5300d4694454981161522245c0390915120e01c8482890f00e4243448980721222242c0390909114e0138452809700cc025454b8116152a2a1c08b0a85151e04585468a8b022c2a240b5804602d215bc089056d0ad604482b48577022415d42bd81120af20d0c0870341069e04381a6808f00cc02341a9810e06a2024c0330091068e04381a2984700e461140db806a036a06ec03501b9038601a80e081bf00d406f4201806e08020fdc03703f5038e01a80e2889f009c22742b981120ae20d2c087034907fe01b81fe840700dc10141fd806e07f222ac02708a91146013845088af009c22b41d5804a0752711c0871c4524c627789309a6b009c69a4e8d8e6620ea745c69d0efa1b22744c4df0bc53a1e26f875a9d0b202c28a88129d07137c35187bf0eb53a066be8aa89cff137c2914e7d9a2619ca73dc77b169539e60eb84590de139de1a28e1c9ceb1d442f54e73889a1b3a738c77d0eb613bc3634e6f82ee0dc2736c7770ef20182735cbdf109d39a6120836e91ef23dc0324e6784c60932732c4fb0d99398e27786cc9cc320745a84447893e128420f8446930b06bc1b748f3809a261447949b38c56158a4d8c81906e124962fa8b4291a726c44d9898c91a3234400042a5854a013446989249cbf091c1b74e5d870e213a72dc73d1cb316f441e4e578e7a20da72ac52508b21322729c1b7036a0dba728c69d1695393e02285bd022939360608aa89c97311c6be4e498f3e2d22723c5bd107524f60f286d687731e843d18065127a0ee271bc24906dd38ce238857a9c3f0b3c70f4e3188e215da715c64710e938a62a6881a9c4705ac0a381a2832f065c099817e9c431ce441b4e1d8e6620da6dfc7e9133736fc4cd4e158e7a36c2709c73d107526864d9879d13421b6a708c1d10ac1381e22686c69bef0ddc1b7814b17dd37d61c084109977019447b88e48f2b1e2465d47938f26017c3ca48db8142236a6f0c82316a1374e0f883029b331c2c6b84d93876a0d526c2cbd910b635fe1d58ade9aeb07dc1854d7380ba016c3cb4cef8bc609bc0a58c1300c10f7e0608de11a990f761ef807307b925be188818d1afa0fcc677896e9acb370c5ec4d578d4e35926a6c0c10b26159a4dfcd5310b5267e36d899f137e275442d4d3381e603c40c68acd007a2cc2688c4830a22147c4064d0b8c1a183c0304cd78c4219cc282856293f30cd406889f9022a12c466b883893f3053c0d2817102de27e42bc4cd78af615f440c8305060e21a46504c8582fa0f82615c2e705c6055405a4bf7878a033418249cf9856009c36547ff89f2150a168c2d1006a00dc036806f187a1ffc4c78d5f0eea295a4c7c3971c291ffe16888a910de1eb452b47f7861e12ae1d282f085a32fdc4c788a9190a22a44c78be517ee0b443dd828310da18f44e784ab0ffe203c3ba8827169512ae39587ff101e1dd45c342d1931e2fdc66b88a917ca01e432883cb02de05e4436891b09561fdc1688d0b0e562e1a685c8a9191e2fdc4c780790ca2246c6858d1085a322a41688c8f8e7235a2168cbf7131e01e43288cd702f222a45f282d10a9e12142be85b510da)))) (q (q (ReplayFast.packedGroup 6 0x3ff63df8eb69ff705d41ed4ff981820bcc7fbc92f11e235f27facf9907e53fce0c6831101820bcc495894507e6227c50f8a1b9236286a7f8c7bd14353fbe0d481a10cfe05bc4384fed904e284a7f5c88b0c463aa27f4c89f1b413f9e3bf877d00c13f961bc82e89c2f159c70b86d89fc7118c383803d0db22f265e4849e87d3078406084630e0e00f46a6897512f22fac47e8df9042203d41f482f69fc31cdc2654fdf88c6164c01e8d4d1f22127a7eec4310a22122a7edc46708d22f427ecc39d073e0182618c84f109a0e741cf8c3085df213c42686c902b20bba7ebc12f0bd53f562a084c89fa7109c2454fd186e209841bb4fcf86fe3b627e6c90d06ea0a247334fcb85461c443f74d37911234dc6e08d989f9305c40d04fc7865230f41818091079e03727e2c1d10efe1df417182e702aa01827e1ca85001600244ee4f218d463c827e0c32906053efe19c85609f7b22b478e4fbb82e6036a7dcc6a50d4e272222dc45b0acd3d6645f8f589d6f205c75b4fb78016003401a4de58f4a117c6f24fb5918231527d9c60f10a13ec642c879f17213ce646085b71e710e6676b860f07313ebe29286969f5b020c04087ee995f1e3c657439b87363eae34e877b004a009c36643999dae39ac1cc8d0a873731341cd8a389ee31a6c7b84fa98e3e20ea7b4c31b1ed13c4e2d28f129eeb0b247ba4fa7863606341fb4fa5876a28da7d1c76b0fd53e860ed86d688a310a427784509f3f0eac7b24f9d88c612627cdc8e911dd3e6647089929f2f3e4424c4e658d3a39947cb4f4183823d027cbc69d0d9a1b243fc872d1796113a7cac45b0ac53e4e2de8a4a9aa71b243668731089d33ee3d484611aa633ea763c0831d8d3e4646c89589f1f044c08a814f034934663928d1894ab16f452a4d9781a216d46cb4f8d8eb621142f14bd78b622f5a7c5c3ab10b906160c28be89f133aac2f54917922e178a7c3c7730d8d3e162aa8f838596206a7bec5f71ef9050e2c585311b42050c3394f818ef62e727bfc6ab10353df608d85ca9ef71c4c795492383ae248a7bcc1770145245e0bb85ea80cb063c03289169eef07e437a4f7583e60c0a00fcb5d003e2d6a7b9c93512853c4e01e849f1e2612827b8c71b1a313dbe3bd88529e333c645e74f6d8ef61b32103c2070db53dae60186da8a4f149c22f849e9ed30eac7b3c37f1ecb06341f949258bfa24927b1c153022d3d86005897c9ebf27b424c4f5d801627427adcdcd0cdd3d663958c5c9eaf149c3394f55811e15927a9c54d0b6a3c427a8c8390e6217027a7c62f13e233ea7a6c851109e1e445fa4f4b8c4615927a4c69d0d913d1e34d8c9d08fe273a679ccf310b53d160da824a9e8732ac5ef8ca884fb2ca41d28af684f309e413e820a9e8310ec3664f3f94da29a46db8a7e9e7b16c476f4f3b8f3e2c7a79cc731106932ae3058caa9e3b0d1c78e4f3794261dec50d4f358b7a3b7a799c5b109953cc6355823f0eb93cbe0068009006d3cb634e877f0d993cae01e84a09e531a6c38b86c89e4f1da429787e89e4b030455d4cef90a2213467785e69e4707846d24f218f561bb278fc90b13b53c762da88389e3731345d04f198bfe17ec476452b8bf614aa78bcb1d0e322c7a78ac5310b4a19b2789c41f08d912465458a5317d1123e248848f0cd93c4606885789e1f077c0ed8bd08be717cc295c52b0cd93c360bd86589e170a8c1f84f0981a20c12783c2a314893c165cd8531166d3c0e38c872b1dda14c45c94f019b9a19b277fc79f1a2a369a77ec1590c253bee2b18dc71b413be677c8b450b0a2cc277cc5830b162caa77bcc4710b13bd647089da9de70c3c1784ef18e561b22777c3b517f53bb638c873116693bae1a3883c9dd30ed41794ee78a3e120a772cd7d15e13b8e3c286c69dc30cd441c4be3823e2f8a76fc72510693b76041807f0ce53b6e5bb8b590c3a2da2540ca81001a002400589769db30a8c5204ed7909a21441cd8bde9dab063c46b891692af00c4283846b000300044ab494d8c3a2d02267c94d099d3b467688ed316ce18ac5ab4ed38c3e188c5aa4ed197062d9430e8b749d9f08ec3af45138a2614742644ecd9d6610cc2bd4ecb874a3b261bf83f09bef09246fb4ec78a5e14a45f44ec59d8a2afc1908aa09d8b0c6418b8a9e9d8705dc09c4ec182e2068a75fc28b051e06fa75ec1f50de93aee736875a9d7301dc28c8eb78ec6292412547218e421bb275ac51d0a3210e2759c039006a15ea070c17b01c13ac628985489d5f14742454ea99afe3aa2756c3ab076a2b7a6bfc85d1d4e35fa755c177026d3aa657c866b15b93a9e1da885c9d4b14c401e849e9d4714843e98ea180e6196a74fc02500460b9a74ec6ab0caf0b0c40d46538cae01d43294e9b80e201b432d4e998ff21ff43ad4e9782f6037274acd9b05e93a4e7498e950b4616a45574e959662169c5534e9396fe2ae42d28b3a9d2305ec0714e718d4a1bb272dc70b0e222e2a712c2c3103606cc1714d2785ca0bac16181d4809302140244d179a2e2afc1888a9e9a2f0c6c1878aa099f32ab40608ae699a3035c1824c73856e09a412e875c94cb25dc2fa89dc94c3017409b4a5d807200dc37a4a598eb629243cd4a5785ce0b9413581d494ab1c9441d4a51874a0c3c1f84a4d89c210e2525c731107529263ad82630ec529160c6831b07f1) (q (ReplayFast.packedGroup 6 0x22d441b405980b23a7a07bc5e3015314843ad40a78f86192c43a405785060ae2013c8750ff221c2012c28d03f9008e0138a23002e0164011802506520b9a02ac9cb1285009e0038005000627247d5903a80431a747b64017800e001400190410042160482b905513f627cc02c8023000e0014001802505ce0ba419f834110620de44be89ab004e0054151801707460e941d8805512f628ac5078663031a227c4f0887107f23b0c30d8f5b1291005e00380050006009c00a805900460094173834113560cfc4be82e906f200842c0905720aa27ec00b8a270b5a16c45018a0f13fe333c0c6889f007a14c41f989451292241471e8dcd01ee41ec2504017a0aa27ec003800500060164011802505ce0cfc4be8027002a0a8c1a089ab05d20de4010858120ae27cc4f289df002e0304179892d125e24ac5f5890911e225141f7818d0306283c2db90611ff227fc667803d08b6353410880f30a1607640ee80a717a1009e0038003000a0164011802505ce0d044d5802110620ba42c0905720aa27ec4f9802714560ec480789e1071a015c50390631ff2283c31589770c0a4064426405780b2008c01282e900060014003900f13c20e344fb89f320aa27ec1d882e7068226ac19f897d06f200842c0905713ca277c2d685b11406283c4ff888b031a00f47cf894512862504482892b126a31c407a80f705e2059c1aa850d10ba02e405481dd11f1009e010805900460094173883120aa27ec4f98057000e0014001802707460e944bd886f180a21c481587ad049a05dc1bb4027800e000c0028027143e289a013c00700060014013899100b2008c01282e7068226ac19f897d0042160482b905513f627cc50d8a0f0b6e0fa44ff4a1b800e000c00289f300b2008c01282e720ae0d044d5905d0c36286a013c0590046009417380211066009c6668a13104e280a50fc2d12029279e4ea80c112560bda331c0590046009403cc38d05d1008682a89fb13e601640118007000a000c0128021074a25ec174838d202901564f9905513f60ec451588ab00f1008682b905513f627cc02c805700aa008c003800500060094331887705ce0ba481f8a23067e25f44f389e10742225c44a887f141e287c5158d09004230144c88c070f3a3084320903093cf001c001800500b2008c01290570cc60b9c81f8a23068226ac174837920aa27ec4f989e7141e222c44f8a2b143e0b445038ff30c3641724f3c0590046009482b8663000e000c00282e7207e288c1a089ab20aa27ec4f9906113ce00544448a2b1876350c30d863d140e16247fc4c3ba0ae198c81f8a2310ee41544fd8007000a000c00a8889145620d437b805900460094173833f12fa0a8c1a089ab13e630ec4ff803d1fda284c628899103c20bc468082109fdb1abc7f8874298771e7441a86f7000e00140018edf180e26424f3d03f1446418482b866310ee279c7f64a178b1235f2331d05513f601640118007000a000c0128a171256251481f8a2305ce0ba419f837912fa0fc41518663143d279e39588348cc7001c001800500b2008c01282e913ce009c5018825104e27845098663175d285e00380050006410461d89f305e2075c17980b720aa27ec02c8023000e0014001802505ce0cfc1a0897d135607840608a17144e30d44ff8ccf140641f480088b3203941f601e859f129237344a28e3d120a001c0028003141e063407b882513c241e400a85311e5641ee2ac8674a0f322c46844c3b93e60bc482a89fb00b2008c00380050006009481f8a2318760b9c1748a0f06820de47b289aa987741544fd89f300b2008c00380050006009417382e9067e0de44be83f103c20a8c50b8c3b143d3f967f283f28fb727543ed507788c607843cf899ea0eb0a8c839c5310fdd3e6e7cd803ea0e30a1c3ae506f85220f8a03cd05513f627cc02c8055000e001400183a3074a21c4437897b0c82190c31b8078a0db091c1e98376a0d709341ba462f8c5e117c2b150378e4e20ea761d037141d01e6761807905160dda834cbe1130d419e45f873710790ede0fd86f482cf0edc179816710b941961db80bd05e540d630f885d0b960e8c08c83708043009c01086f7206a333a831c9f7076a188c82e5061800e00140018a0aa0bf37e417a505d8b1e3fe282cc347185d41560038005000641544e88007000a000c82c903aa0b7118c6a6505580b2008c0129054980f078482b8c06a0b301640118025072e0ba282bc059061a3a7a82ac33b05cd414e14282b6a0a318746d0504f914a21b26b5c7651ad541363ce8860a0970d7c1255049a07627426f2c62f1bc9411e31b8870a08b18747f45043903e2742820c9d1207f2084501503d93aa217281dc81d13c140e6123875ca06f001c00280030bfa282a81ac541099540ce0bc810ca063190c03c4059800e00140018059205f2744816c821141540ae3dd87b900f140a62d6902791823412812c5ad18f9408e46f8948a0431bb480fc6f10f6e07ea80ecc511fd9406e117823305020ae280cc7751391405e0f0820a80b3001c002800300b2405680789e0a0271a544168690a0230a8c528500f904a280a806c5891bc53cde6628dc71b4d016650188171fda001c02c80250d5e3cdc6a9500b8dde1bd4804c7250905401e38c86caa00b0f044568870a00705d42f65001904a27827ffc7670029) (ReplayFast.packedGroup 6 0x352c1d182e506f20a7c539889f1e1501ee30b8a8514f6165c298808714d2448418a8617150a28b403d89e3113e0a8c0c68c1f0fde0ebc33a825b0f421e8c78c40879c362a243748087010a0d042da891f022e21dc6a38a73183e1d9436681cb05b244726a3c5b5123e21dc1a08fbd153a1e7c42d8bd9074637d453841db9b122a5453d8e1b15121ccc53581db1b220c3c6a34d9194f629ac2af8f3f0636351e539829f9b8a36320edc6f71b122a5470d8a890e661c642af8e3d125624744828617150a29ec2cb8a8d14d614c46c88a6d1e7e0afc1948db7007a3cac220843d223e07040e58213041e009414f81db016e351c079511f857e30ac865800f0049364670d8a890e6629ac88f8a69007a3644890ca731b8a38fa88fce1b15121ccc5358719151a07840438085068216d408a80b705e944764a7881aa2371cac622511983821b2a88bc37f2021445621785e2a227386c54487330112021469e5111867a0b9a69ec1d11a7906de0db81faa21f0ca441b510d835e0752885c38d10a5442630b8a850b3229ea634c54d18d1441e0f48302a20b0c7441551038e7a132a880c8a7194d42f622c8617150a01a4033806b14fe122c2b18431085e42f24a7c5510a9e253a87fc92f05e943f68648a7aa1f7185c54288771126213454c4c5f8f66317a386cd9f10c11ac6386803d0636063415185310ce6262c4c6891d1c7a37fc1098f2b0d62356287cc73719b9096e12c825b07f113ae27584e90ce93d5e3138f56a1ef239c01550f5857e3f02879c54d12b53d2e2c18f4aa1e306b40ea50ef861e1bf40f086d7134a37e466950ed903643ae2aa8553129d43a6445861f0cd5439e2178484a1cb154440d50e38eea2132076c3b1111625e44b488e11316275407647db92d21f6a30bc61714f543863158cc4a1bf1f4c3ae50dd866a20ea618c29d18612fc65f88a88a1b702dc65950d987c606d41bb50d7987a0f8a86ac553103518c605f86310ac9434e1958dd297ff15545ff4c63807a0c6c63146178c2e3632717c6e90bce38bc40d50d190321544867c0b505d1185e30b88b31bdd37ae27085e2978f1c745e34d8b8856206a30bca7b0c2e37ac6c546178c2e2132866c3b117f9185e3028616a1970b9c0488c2aa19317c454050c7886612123eec7650fba214c1bc83f0a18b0c2c10d8304a18704d41ba50bd8c36187485e50c1831a373a85fc42d08a942f62f18a80a17704d42f548cf8112021c46750b99ca607ea317c8d90c5d42de08b81150122038a85ac3a310b942ce2648fd3099537d604480871be942c63be844b0eb6147c21c50af8e7242b61998836a1570e346dd50a991022162012c307004a0c12853c15719fe004405a4f73874a29447b98352a14b09243b0509d85ce0b8c0aa909ca1470b0417190a187120e2c030509f85861a8417382e30d921b2c0aa84fd213b09bc030509b859a0b3c4f5509987a61f1443a5097867e0d0402350958b82011c262509391ea2762848c29107ca01d43e8508f8d421b32846c5550aa627aa845c4ff02b20182844d0870c1e342c681838f109d421e428884d0722340a842cbdf073e2142841c1ef0ddd4206328907f879621c283ec8a720f71f241e4886ea0e322b4656506394da002c004800d13d5418634f86a113d541764488b27110a2eb2448c87911222ca282bc2c50d460b0c52e82bf05823adc2798429085e1bb437a81fb1bda1c8c3cd50558dde1bb423981f70071412e04e8e96a08729a4005800d001226aa820c52f0bf6283a81fc18b0bfe19ba81dc81906060c1c0bc80dc9fbb132c7ee84c6a06321c474b830aa05712dc67f501d85ce025c6154c3185422fa2001c00318613f660018fd89f6f000c7db4caf800632ba7f3c0031fcd39ae0018e6a9f8b000c7e242ef80060bba677c00319dd3d360018f4c9e87000c7a14ca9800632a2797c0031e5d3b5e0018ed69bef000c6fb406f800601ba74dc0031d353aee0018eba80db000c0364035800600d2038c00300e100de00180369d67000c7594039800600e252ec00314b93b360018ecc8f2b000c3ca4d0b8006342a736c0031cd930ae0018c2a9a07000c6814cb9800632e251cc0031471320e0018c829983000c6604bf580062fd2616c00318590186001806097df000c5f74bdf80062f7a5f9c00317e5197640c85eb0cba17b2717c2c11c5d40660ac814d06e540563158858a01f13bc2714ff984c2412a7f9c26705713fc60a581369fdb094c1384fab916e21327b6c25f0495301e0018c06999f333c45a902e9eb7055c05a4ec3872e054c4284ccf872e333c4274e9f82a6068a680c14d0271333e50f89c898771a8c3de86f4980f1e743cf8a5d132128ae17282e9067e0752511c6230b06378a50fc77b14372604509c82714150e660018398941f188c3364a07914a2132501c1a10d2909e60ef82790dad0e6645d839893ff0cac18440f1818203c24fdc5b7106927de39c883c93e71a8c3e090388c5b1ef44374169914621ba02cc17301b9008e30e8562802f12142bf4005817e0012003c11d075205a2002c62d0ac9000e0018007000a01640118a13002e0ca482149e581b20c2a47cc8f903f9277e140841892ef092c3ae48f9851e41c2332c0b70cc9198e31585648a1b02dc1d183048a1718ac42e445b914621c21f7c61d0ac9060e2318e1682cf))) (q (q (ReplayFast.packedGroup 6 0x22241d88860a23b013c004800d143d445e3b0875b0516092a889c0df02fd4426027800b001200344bd50fd8eb61d7c35590fb8512092a876c04f0c12182c7ec8e6aa10b013c842884ca1d7055c172505da0ba2ea2873c04f116a3d0a868c9a311e2162c3118cc4a19b078438386d893ef0d1445f89f69ef3205c40a817b1ef142f628b842f09c542c606b830aa14b071475f4ff98f9221d2766c1731d993f860be8fe09fd71c5c3774fe38e361bba7f0c1750bcd3f6e09783748a5b14b422184989f97067c34b4fc7808a170a7ddc7b910d93ee60bc80a29f3f1d5c2f64f6d8b62253a7b4c5ad0aed3d9e27084829e8f013c39b85410b6e419c3478347068a011c7f084c9084e33927a2c4f109c93cfe2c1861d0cd93cbe0bc83da9e3317b42f1814d026d3c3e02d86189d9b026409b4ebd809e21c4668886c9d730c441d28a7e9bfb1c2422285971bf91bee37d86f91671399602780091f6d39063ce875b169538fe36a86fd0df22b52717c925168a17e45b34e1b9bea17b42f1814d09ee18626fac50f09da151a6f7cd350bda178c0a684fb0c3137660f683029b8b0ccc1bb81b503f936de1eb8d8c9b5f193c6c8c7c310d936363e2886e9b13160c37c8463088a14c47cb8cc49b070a443e74d81809e002c006800913c135ee26384c909ea1152668c179184531be0228230987f0a3c035c04f00d50fa62c983e897e30f9c7f544d18d52134253dc311219926f638c8a7a8fbb169c4de47cd859633423e5c04f0292018230ac7cb00ee1f32308c61100ba18523ecc7d90fb925be2c7896e87d30c3c1f44a9d80623f6a54cc7731cc900be0178f0e89a313448584a95858e3f1a548c5931fc52a264458f68950b222c7cf4a7f912e3d9a032c07f00c929ee7b88f468923285424849bd863e26f253bc895222d00162c4800494e3226c7e5452b8b2e14aa293c58b0a4d255e211895694db148475c4a6b902a3b32534c6a71d7928b635590a492c30a1c7a2494f8a2e439a374c1af1ed9185e04c8fba8a1b1a8c7dc40ed809e002c004800d1321039e027800b001200344f7408b98de021202cc09900b1021e3ad8b9c810b013c004800d0016297203dc04f187d01ae0058f2e80d32d445d68f4b16c5019e19a8f9280a70e1c428404f9bde44848898a6b009e2fc4286830f14d9013e6f7804f2241014605282e4809f2fc403489d519d601ac4b48e1b151201ec53b86e900a2013c0298d89152a03b430b844912c2019c6d885b110360d0441a894f03961b2404390d080cf362454a80ed17e2143403d8a7701ce01a44ea8ceb00d625a4045808514fe42f472084c9153216f4033461780f629dc073808b010a132c26285b1217903b65f8850d1c362a2403d8a771b5e29fc0768e411f262a64033c06714d101ae03d8a771c362a2430b8a850dee1cc454a889d105501a653d8d7b145a386c544807b14ee29ec0358a7f01da3e4c0348a6881db29fc1a08a6914f601a66c680679c362a2453d80e714da2fc430b8a8500d2019c6ec8a91113e03b454e88a110a20de41c6898f14e221c41d2861b12dd03b6060818d0c4603b47a5406b9c362a2403d8a770e6228b45368617150a1ba4045808500d2019c03585b1106a132c22489611c7e38a44508a8121d22a725f8c07b14ee386c5448617150a442454a8a7b0b06166c53f8a69068236c2516c07b14ee386c5448a2d0b02442454a8329149528b66f7850d857e386c544807b14ee185c54280e70e62444c1948a7b106e29ac6d88f9310ee29fc534818d1a8e2fc44c5899312d223844128a991bb222845488a9d05463d2c2868fa6810f021c51688470f31351e00781cb18552fc630b8a850dd201a4033806b1a8e19bc2f890ed15012a3e30f866e8ccb241448e80f50cca083a03dc07b1c7d29ce0fd86f080f7386c544807b1bb237ba32ec42b089d0fb61f6867281130b3440d407b951e019c034806b0c2e2a1403d8a910a620224539889f1b022a7453d859717e2014c246844f0852360c6c88a810856004c37480510ec2092c40d836b0cb9364630f85f11a2a19b26c0cbf11b122a5471f80e71a89022603d8053091a02242274d39916a2132467cd13141d02265f88a7b1bde022445a8d8c8113233c70d8a891bde01ec034806b01122a3c5e587d30e32316a044ce1b1512022c0448d38919f37bc03d86e91b22004c2158429103622b4073805100a6233c6c08087145a44043cc4d818dd23602467c06900a2092c7fc88ce9b2301ec2468053089d352e30f85f50cd931b63f48a8d98da20aa109c03d0636084a103c0eb0b8101ee03d8e1b15121ba45f886c680f7386c5448617150a1ba437b807b14fe162c6c48a9501ce1cac3998719152229ac546846317e21b340e58d470ac6039c70d8a891a8e43ec30b8a8500d2019c028806b12ea25a446c8c031316081c6d08a8f04960b044ca90eb21f9351e30b8a8500d2019c035861b0c3a2a048758e2e840f185c542858b08c614c44ac849f135a1ba4547875d0f3a081c3f74bf1951e28b670d8a890ef638fa4f1c58b198915a62b4829f988e33a203dc07b1522386c544872b1bdd076e15f80d1064e0c1a043ce1b17e101ee37b8e1b1512362454a87330e32076c4a2898b135e275453d8a8d14d6386c5448617150a01a403d8a6d1b220afc1948db7223e072c0fe80250606) (ReplayFast.packedGroup 6 0x1840a782e8a4632ea44108b508dcf1b0c35082cd0026113c27784f50bd2148c1b484870dce06fa917c64b245e0d7469a85e8a45f192c9178d1b0e821cfc25a84b70d1e48c2919c51b10d922364468ba5175222645c0523183860b3469a8def0bd220541b4821b85c6086c0df522f8c96004c4338d3508aa114c27a84a70a4548b61c88060a45718e40b78690896712cc914c4f5089d301e603879f0a1a2642913cbd305e1489640e8d80a447208c4c0522189fe1d6a75dc06109b63aea90fc2c10eba1ddc7368fdba1423f6a90ec17902e60dda90dc1730132038a90cc1171d1a01226f5c5531bd53ece0e8833705d528e645d8fb3147118fe40a869b0af615e428e90c68c7718fc31d91eb801647aa03cc2c100f122464488b2510fe2eaa90bc061235646ba2c6c61d0b1a158a90ac7bd10e9484e40d82c3058a00e2908c81705cd47b634d81eb23d9483e34d86ed0dea1c740fd520d8aa203542bf4a8d8d361c740e289ce8e1f1c3c18e82a31519482e0e682ea9f37062c0c68f9a951b226c2d18a8d1ab1482634d871d0ddd2f8e08d8be29e17226c18e8f0aa40f34d4262517b8d3645ea4d4c04d13521dc2902cad915762e947528b80a40700dc1855201859201b20b4c7bb02d147fe0f6830aa3fb0f5c1ec800ca3f706f473351f3a3ce19448f951f9859207a44f251f788fe00e28fac00d139147ce8f3864f001147c62d0859d154d27961ec89e4a3df30fc3784bc78d362f1a8f6c71d0de1475e24083c50786475a869cdcd0ce50cae0f8832b0e46334486951eb801200344e651e98a4205f4148800aa3cf035c2a8857ea3cb0f1403d82bf06460f0c7328306a3af002c8eb51e38aa2153c4e651e19652226c5d351df9022202413482b4a3bb138488b51db857e0c946e951d98f7a27228ebc47f0902002401c51d5801a00240058a26a35b0afc19291aca3a7227407351d1913200528e7c5a70e2246dc8cb51cd846208bc13282b8a3970afc1928dd8a3931a9c3528034a38f30ac8e2c0b500b6075250cc321007a286441551c384ca0ada8e0c511090546fe0e582e6a37b07e41eb8302a37701242df8112a373012408a51b799c620aa346c0490226043434685bea36b2e6456d8ded171d34561e888748ce3345433851b3858a0b0c4e64e2389fe22d48d984170826054c1a3806104c60dcc1b78e2302d60b3c3028138a36713fc1348061029a40641b8827f059a0adc3ba824ca3631d7c3ad81bd049546be05982e4a35b07c41834805900a1ff413851ab872a0e4c03051a98bce178c09784db00c1469e40a8763149225828d2c5530aaa26428d1c0eb123e16f43a14e69871e39a28d0c325057e427218cc319154a0c4c5504319863e0c6456f4fc996c22ae45b88ba3164a2c345798b7f074a187444f896e8d331a647e4868ea33f40ec0f48036a33b06fc1718261049d466e3928166a32f227c8cb5199838a1b2a8cbc2a31f4d46560e182e2a3272144426878b8f163f628c8ca851dea43a2773c6ef1dce1bc28c7c7c516b9463602384c2848b0914005518b8caa21d2818c3a3074a2b941818325064e2b245559031054622945228b56a3130e741745187836a093c03b8ebf230b1bd4377871b0905460e3e4886ea30307dc0f48746a2ff0dd40ba8138a2fb0e141c18060a2f71c6c045517990a645de1c8838f00c145d640a8c270eba2fcc13784f30f35422645b9088a2e70c3c0ec8cd2a2e30da487d516f861a0b9a845cb7f0be22dc2027c04f2115425e0279096a13b013c84e50a3809e428a84ac04f212942260279088a10f013c843509f809e427a1ccc04f0731000e02780029fb3013c7ec4fb7809e3eda657c04f195d3f9e0278fe69cd7013c735439b809e0e6a7e2c04f1f890bbe02782ee99df013c6774f4d809e3d327a1c04f1e8532a60278ca89daf013c76b4df7809e37da75dc04f1d75002e027800a8013013c004400d809e00324fcc04f13f11e5602787949a17013c6854e6d809e39b251ec04f1479340e0278d029973013c65c4a39809e28e2683c04f1a0d320e0278c829983013c6604bf5809e2fd2612c04f184930b60278c2c808f013c0234043809e010a611c04f18450186027806097df013c5f74bdf809e2f7a5f9c04f17e545b61ba836f22d705d4680516996e6142c5d65167809e01ac004800d001600e437951658eea1d7a8b1c61d1989458602e80b4a2bf1a7c35089d0a2bb013c7ec884f22b709b41744f5d809e00347ae495f809e192c326895ea2b3013c0e88dfb0d9613f484e5157974e0ec45915155986643328a9cae903c22de28a8c2a3042224744a28a76a29f0ec417949bf8f3e1c044df514d8d261a5c27b8544a297154406d5149917a2f92850c04f2141451e0ac83a0a28b09bc13682eaa28702cc19c8d26a283013c39284c5098216f4023513f809e2f7c3ae513d8aee15fc2d980daa277013c2a9806117ea135c2f15139809e0e441c7835d00c22fd426d85e89ec3013c0068f60a26f013c7ec87851c0d334602783070de2334437751358a3644ce2a685ed18d2178c898c14d1d992236898888d111e2df2898cb7f11262e8a737c17d1cdd44be1d883b5164e3a3c587512d902e1bc4738912b851e07ea7cbcf970acd44a64138b50a24f0b2c0078c3d0652024452b512590c2448e6cf86d68e1b1e7c3868d20a243)) (q (ReplayFast.packedGroup 6 0x4a5c2f5912900e64a4c938872511b63fc4429529d904e20845c5529b90d22132939c09324e54a665d28b27113e2e0294bc5530aaa01ba92ad255175a2e944438b80a52b15ec32d522b80e601dc915856f0cb54a4e229845700222982948c4b509ea115a947c05d00be0e82946c4a7084e114a945cbad174a222459352898ada120a943c2a3163948ae1e182fb118e20e2465cef51511086e10d8013119648ac35086c324ca4a0c005813302fa17a449884db0492113c3ae871b0e5a1f4a941c2cd051a49fe12181bea4cb0f4c1ea800aa4573e2446551e990f648fa7c4d10b22513b26429835d0bd5232e009800f1196205435b84551a6a01747c485e29197086c93f84b5094e12dc37b92830d861c6c39a844d0e621cb48f4893124f6002c915817d24f6002c0ba8179074615f42f38bb31032232c3e9875d036a3b241ee9265111a498c93b89d519d646ac171830d10562d3c4128ba89d932ecc0bc83a3078a0c1c464830d109a2234931927713aa276c67588e110562e8c56b8b0d164a2ea41518ec8a4ef217442d86e70f3e3bb2465c81924f6002c93b83cb040206fc3ab886d11964a167ec8852a4f70a44144875ca3d349ec942817d23d2002c03d875b051206fc40c85eb0296214c92652858bd204a4005807b051206fc40c85e2a507086c93f84a7096e004c22a8d3524fa017493d800f001604dc14885e9250617ac2a68a690cb64a1481383dd198622cc8945285a252213445b81c30e814a0e00781370bd221a44269129a47244a45c6528191c2465a93fc01308a6113c35086c300ba13bc93dd27b24fb05f40ba85e8a4f7003c005807b026e0a242f58819037d49de1ec83d7001549ce0a48136a4d3016c1274bb997722cec5b0858b16fd21e643c8bab24e62eb2621cb651732310c59f421b802649a435086c30436134c26f92759aa649c2936c825173d454e8a98acc8bcb15342bb421ba4d21b0c350821b00ee01d4009800f24da0f842f28d5300ba04dc2f485210eb634e475dcb9f118720945a545e5843649a403a807724da0f941f086c30d420e8c75d85e50a421d6c461844d249a49966418852977746ac19182e291870b24009844f230249d22f2d27700ee01d4009800f0bca17a409b805d00b6052c0a3844f096e12d439a8691056e214c5d988c324c6106c5dd830d24ca2ea451b8ba4a4cb2ecc9258a3724c91796009800f0a9a179409b805d089e49e625b84a70aed49de16486c30d4201dc0098e830e3607dc2279275837e017c1274ebb80ea086c03b926d07c249a43508013001e0e8c39687171982113c02e805f026e17a430d86450c6a14845d98ebb24c621e442e89d512d22eec59b8cc516b949ce4478b82a4e32e74937c821169549b693486c3043601d4007864b24ae178c09b8819029249ae0a582e8a4d3086c03b80750026003c22a8d3508a6017402f84b7026e495c1f283e124d217a429090fd18aa22d491e5269843601dc03a8d35001e004c22a805d026e495c1f0805f0bd2148487e924d24bf214c1fe884ca4af192c2f443df88c60c541ef505d90462e1a1ffc40307fe203a43cc87924ae2ea243cc87911062e02448c89120b9086e10d801324be1cdc3958452a4bf086c009925f0e5a113c2778a2d22164932933c81d24cb20945a75263975649864108b52a4bf34d4516925d97622e7292cd2391752207c5c6525790fa2dfa5ddcbbb1729494603b807505c60ba405a8fbf064e0f8a8cac33f2329492619f82e2a4832eb45b18623170145e69208b589ddb2de43118b5a8dcf2e9c5af862316f9086e8bc821b059a004c1d186f724ae1a8439886c30e32113c373805d09de186c3228635145a3bb4429884d06b621dc0df81d717362e445d0879f10c227546ce86db166e3fa62318b5c9ddb186c39987190d4201dc92c92510b0220cc5cf8b9b24921a84166807716ba3bb40df835b05c53bb639987190e620e8c10083bb1736497442e89d513b225a46e685631dda118c59b4eed8e322c7c5bc8b491dda17f47f4525d97062cfc5a98b990bfa3cda92cc2cd001e02d492c82e8a4b72e4c2318b38a4b30b341ad81bf04020be488f52579a6a28b491c910b173d49569248ba710fa2df2924c87b2491494603b807524a2494e74783e2a4a30eec4638ee0a49f2e0c5a9858316c949264498b82a47f2e9c43f8b22a2f3086c8bc85190c6a28b4921924ca2f348fc10d91790dce129c25a871b2492137c926cb9f103a2e72925cb4d10422e8a924ca2d0c2a148a373d2490d861a8410d82cd0026113c37384ef145a17a430a83690dca06fa924c6a1059a38a2923cb610c462dfa922c6a7103548fe10d8d35145a48fc31a923d2487214c4268387119149063118b7684370b3403b801307a2192c8bc821b24821a8439886c30e321ccc10081bf089e0da427785e8a483192c91fd1791a6a28b491ed239173d48ee44a8893163548e64118825168d48de91b92391552163c5a252398b061624557523796ae2d042cd8aaaa46b2e24919c827169945e691784d322f148be2f4835d10a5086e91786c30d42192c1e882cd00ee48d468d821b0e6a08040df8369246617a210dc6c30d420b34009844f0e8e13bc2f4836906ba086a91ac6c30d42192c1e083d1059a01dc43388cb1036153437384b7096a1c6c39a844d0d2208040df835b047a) (ReplayFast.packedGroup 6 0x101630c815702b2326c175833b07b90ffe98588e324ea004c945817d04361b0c27d83ff249a2fd4302865b00ee0f841298cb91906101413843ff91c649d4945817d04361b0c27d8645001a0a2414183ff17ea48be7ec8270903b22144408b2287ff086c471927509f64a2c319861902b2055c0be8645001a0a0c148922f00f64c4498584490b9e1b0c175881d066e0ffc3a35311a616238c93a842704364a2c36186b709f64c340be85cf1c4e0f7497083e52356196c144828304e24c3e3038060a61b05f4322807b001a0a4437a530ba51621a40018ebaa6130f741f28cb9190610141448270a60f0b0c1628eb2a517086c93a80110aa610a42ed51e9a3d24a2a982cb2b169a2d045a98b4908c626fa981c2e905c60c9c05a530182ae056417452e180ea4b8297fc32525894bf68d58fb2a4eb238c36186b724ea086a97dc82115f9100620084030d2d2eee15f8bba8b0f16842c38aaaa4eb13ec93a52f9914e32e297bd2f310424bd65bf8ba3113e2c92979cb4d168a227c58a51cf863e473a7e5c8af1f9548c69339230a5e30c9c96252ef8a420032471c8e304364bbc2e88ec902fa13ec67290bf002629b400652ef843634d467280110aa6176a976d1ab05c94bae4638cc2a5d34ba45c0888b164d4ba643f887d16354b9e5bd862316b94b8603b83e4a5bf00340048d8121fb002c9115049801a3a26005929e9cc30b2416580708bb7176c2f64c5780ea05d449885ec91c7086c27d8d35251a339485f84570022154c25b85db225218142f6817d11c649c4730865b00ee0f8462b83e49cc315ec40d82ff1a520f7445a8f1c91c721a47ec884e8bb705340ba81368437398474492df0d6e086c7b7838f07220d6c03084ef0ec1086e73092df0d6e49ec744821b21fa05f496c85db0e62112481745dba1fa05f47448e6125be1adc93d85db043648fc9708521001a238c82450fd9cc24b7c35b927b0d863a2410d8deb17fe43f49688a0b00e2136c6a988211eb9176e96f86b71d123984973886b25c21d742ed836513294b9e7448e61043637ac5ff925ea5cb428417452df9d12398410d8d3524fa42ec87e92df25c221ac290800d08a601c481792e38e6e1c943e952e18eb61d7c40a83690bd54b7e1488bcb00dd43f62f185e9102a0da43b0504980124122471c72b11c53a2673090fd0d6e49ec10d8e8902fa29b400690230e6205f496f52c38a9a4b0a744ce6121fa1adc93d821b1bd6408c22692d11d12497c7ec8f6e99c7338c7854e898aaa3a2400452d182ea01b42aa85e6a4bf40045055023a47e408c22750fd9cc2086c87e525198e23a9a87ecd3524fa3b2453092a30bc629b429090bf00be43f2530cd3514c200342f58455102a408e02f91169d930a4476790fc9cc3086c7648e610d6e408c398923f217627242a985eb06ce206a811c21b1d921b0c730902325a2497c97092d9258e40bc2a9800d0bd60d74097836724a14b865ff92b125b54b7e00692dd801240ba96dcbff258e178a811c07705120a0c94b8931217617ac037835d025e112c81152d98012146485d52c9858e435285dc5552175497e96883d324be192c4af800d001240b292fc3d325a22ffc96392c89cc3398492f8ebaa5af2e443cf8b9aa5ab17f45a552cb8afe15dc2da8616a5831f4404245918b22161c595523f89de10a4227522b8af24b042f24f83a3560ba2730d2d11d921adc10d92cb07ba0f8403b92971262398442985eb02963e0c09b502384e20182730d2d50c364b4496583e1051a0f7476486c30746493439587311cc2408a8f4d23f23d222545945023987a0ca405b92c51d2603f466188771696408c59b858516b9408e5d0885d13aa25a42b28b5c9cc30a341ee8633245630f2462c8211cc1224605880a2903b22441ee83a30c66076c91788c5101e3a4c1868325103a2c9c5c08ba915b22aec8e78ba49d270afc8658306903b0f741d1843b0dee0bec192881d096e129c2bd481d8b8a3a4c2bd8459103a408a96ad2d125960f8403b893104364a5c2f15205a40a2cf2811cb2516762dfc56b8ba3157200f48cb902309394b2e9658869109a3aea969c5530aaa2722968c075126249f2967c82516a54b2e10d92cb259e154c2aa929700da0f6a967c5e70bc605d449892cd80ee0f6a965cec90d861adc10d83d9259620642aa92c70bd249ae939926b026d4b2e40d85e70bc6027c9634a9183c22a42964d2a723e94b1e498842900e14b1615f82e6a587191400680091d654b0606b847b00714afe25392bc9197232c7c552bd884e120a957c09901b948ee91d8b23112e2df2949c33d05c948be25a84f50a853b2610d8d35252644a4917884d10d24abc4598ec8a55f4a4c69a9129255e086c95e92bf070e214a95fd22f109a21a493e88c90c6a4a8295ed2931a6a44a4917884d10d2086c45b8ec9a57a154c76452bd9a6a114c25b92bd0a9a155474d52bd8bd604d495dceb31d350ede39383b6a573002400a52b78b2e2d5a95ac03500494ace91189e0a563154c4e452afa52634d410d92970bd60d74429923ca5372c541898ae2a52734d493e821b252644a494d83e11a7249c2956c88316f94aae15f8c76a5532e9c5c1889917554a6e69a927d254e298494d85e8a54f192c952c5e32547154c2aa807094c300340048a6108a94a86006929f80122722949cd350436))))) (q (q (q (ReplayFast.packedGroup 6 0x2b1c7838b148b0f161c5b08b4f0b122ae22c3c587168216545544bb997722cec5bf8b9516c22e8c29884631a7e1b6a8c3c64d00e601d436186b71262178c40c854d0aaa21d403687cf0e361b9422781bf00be461a096c009025a08ec0304f9d95c22ba457285311f394a3660190cc9217242c4d2525995c233145764f9d95c23e745764c59903207cc185488f911e3602541cb4916822d144f18b2a926f206475f929689773b745414451a47e408c9b4800a821f114492c8ce5021e1554426885308aa114c9488d3500ba12dc998936d269a4cc40399259021e205469a925d0ec21ba42aa806d036a08d467284530976214c1bc928d0a9a2064228821b0c9a4d7462c85e90e823fcc08c813104520c3419e8bb1161a2d845928ab915e60e941a88bfd125624da9b9cb23074a2bc29b8d37315c54d361cb88c8a50f4a1c5675331821e115402f805d1a6a155440a8ce524ba1d6c3b0936b222d4abe19293429d5735f455a496f810a29a452e410fa4b23394087891700ea24c426d92848663136c7ec410fa4ba25bc998925919ca114410d845508a634d4957805d096e12ec2f185eb267e1d047168ecd0c3618d4319884d07320cc4341810f26ee2eac5b08b4f15e62c948068ab892df497492c845104364dc439f84b70976129c4b74a61812200d24b7cce508aa34d402e85e30bd64cfc71681371d9a186c755800f0c96191c53087c5269a21344298c5910ee0de40d2810f26ee2c345bf8b6115e62c9455c83a512dd4dde94e9375903e2d1a9b9c3a516294dc6957925ca6df22645bd536d8c723eda9b5c137048a14842f453698eb60a2c3b05367960a2f64575533199ca18dc9985365a6c61e7c5788ea716154d8e5838ea715d93aae67284551a6a017402f85eb122e3b34755800f0af63a8c32d875f00ee092a767c7c51d9d4d869aa806ea6bf01cc3e9423b8f8a08ec3ae5201859648029aed2150d463a0c316864d10ca30ec3ae828701094abe3518e8319ca115469a805f0ec2245c12291169f6f17a4348816b026d0cc67db81ed06060c2c19892aea6b71f240f786f4a52b146c4984451a4ba4964672929508a21cec2295295902a438c69a8e9888a3497422884a7096e4964672894b21c61fe445b9294a6b32be41d88adca52b339422a8d3500ba017c2f185eb122e46c4755809900ee4a5278fcf1f06a54d5e2bd80911d654d5635582450eb908fe355823f0ec104c60b98131061606d4036535396522c5c6ae8b1aa6a315ec40d80d70d5600d299fc5e3267e17aa228c4510e8a1eac6bc534fa4e60ba29a6cd3514c21d7c2f582871d9a0c2a9a5cb63172e331459e5349874a2bd29a3c81906160c0c193904aa68b2d745bd932519d14d0e1828303006a07cc7325341876a2b8a99fc17724e54cf623385629f6f00247db806b06154cee992885ca6732dfc55c859b169d4cce999885ca66f2c3c1da8af4a66b3ba4577533395de0ed458453319a6a178a128c1ff04a20a4a997cb0507562c72993cb0f07562c9a992cb0907562c82964c009026d0ffe1d28b1c84370ffc10d842d080b154c6f843598c6a148a10dc21b09f60d6420286b70d86354a202cce504350d661ff821b09f60d642a98429084e4bbc62b93250d8611249978bf50c0a0e3c7a6932d001a4b242a58405264e219c29152c986b20ffc2a992ef18ae4c94361821b265e2fd41c7932d085a33046af92c907c54cbe1ac83ff25de4932996c289050609c2995c15711c541ae1e682c720d54ca62f6814d0c314bbe21684290aa61d8493d8bcb06d217b40be92eea64f0f4c325800ca64b0d64216842907fe086c92c8bf524ba4c8e1208760a643148c006531f87c6315e0be8c569cff192c3e18e7ea5cb191c2f248e385824b921acc21b07fe339467f86c30e5a0d644718404a61708f44e452e1a4f60904945c75d0ec2137c3e948e38c0a48c2435c1791cc9101627d82c12602428c30c8003080623221acc21b19ca33fc39687350d861adc1ff84fb07a60f0415d92712616181c030824106b21d842ea899486b30d941ac82708803191c20243ff843613ec47186b70d860ffc93d886b1aa61002435c0130bb629b40be800c880310041ff88e30d6e49ec361821b09f64a2c2ea8cff0eb61d8438d872d0fa64a8c970823f00c2181c435531d8ba21d6c29087d2a51710041ff88e30d6e49ec64d928a946328c457f528ba4ea0f9243cc87710f232e4988486b857e2eec98088c9251510061ff88e30d6e1b0c10d84fb10d6176c6a98400a62f33c48cb502fa4ea0f6c7e5c8ad1a0921ae2e8886b0eb510061ff88e30d861adc10d84fb0bb64c5c303806119fe40ac25a84010aaa17543b0823f205d100693d8c9b24ea0f6c7e591ab08024c6e17182eb26330b1405a531784360ffc98b85db8aa6176a98bc3ff11c61adc361821b09f64c2a98ac00b205a3d72985d30b10321754980875b0ec21864030886704c23132985c81b1d3a0b14817528ba1da186293ac81b1d3a0b1403645db802213842ed440599fe40ac25385e487ff238c36186b7043613ec94585cf02fa49d498583ff080a4c5431a86070cf219dc006806105120a0c1388cc323560f7298ac17d0cb6326c9705309916a32e2202c17d0b9e18cc2028bf519364c22988d31126262df44448b1aa627221c4458b22a6232e0c5d3889f1651) (q (ReplayFast.packedGroup 6 0x4ade9678baca4ff0d4424381310c2a0d6474790bb05824eac31c85dd256e0ddc9d381d724fe4eb694b824ca7573a3c0988351090e18541ac90bb058217a4347813306c620bc9a193a9a74e075c0df89c8a74f1bdc5d092d723d24e465908b3717222d74577846327214e96087910b246149fe93f800aa19f19340054fbf85820e047df90cea6d728b4038930b8eb64da43e952958d860b0422690a111c60dbc48687cb04824c2a818c2c109de34d485086c306de243447181350f96090411e92c6821f4dac69c8ce5021e214c1cf8fd909de10041ce884d105e2f0c229873d2062206c99f9295242140c640a903127472d2c9d0c827170d4e7e5c7939d904e2d4a750c0771d414e6e5cb8b8d174a2b645938af527331e7c8775393a71a2eb29c4ca6100494dae69c9128a0631c9439b93691b7a1d6c88b87610aaa4b8c03a936a9a734e2408787310e661c6439586c30d6e2f0c10d843b0dee354c67f923f00ba34e4818884d10a6100443b88b306f238a477c9393272a2c2496b8d85272f27547f4ce3d1fd14e565888b99174e2b6c5948ed915ed4e4e6598fc1016e3b340eb85e90c362e8496b885913aa25a46ce85650dae2d6a9c8c3b1133d4cd66c289d512564cd29c7cb2115de2e4476c8ad29b7b4da407b8dbca71b2c445cc8ba715b62ca47e78af6a7171adc40d5389821e1cc438c872b0d6e2f0c67f90311d754e1e2dd9026a56f4d0c62c833520952f0e5e1810f1142213442784fb19ca2fd413586b71aa54a6615f8329258a206c94ac1b314ad1d5e2e88875252a1f143ab82bb04e1411e8238b08a2472c7c1d28aeca08f2bbc1d28b2097872f0c894502b960a3e964138afc9787086c087872b0e621adc67f923f0d86354c02e840110361ccc2aa8bc29f0748ec94c4ef99df22cb495b8b409a7f2e942fe8b7c9787017c02e8bc1251e22b419d8d0510de0b9c615810720a610625e0c2e905c60d0405a4401903217ac48b8e2c826322ac823410f8dee043c35b86c3026240ac918860519fe129c38d87350e5a100443c8bc117462eac5ca879f15ae2c3430284fb000623245dd8af303c2448c5ec4bc18c0a182c5fa84fb00060e744648bc10a9a4c1c7c182e3067202d4048857d0c8a19242e8800926d249ba5e0cbbb17664bec4108b5316922d345638fa515c510060878131246233fc39687350e361234302860b17ea1b0c35b843b0dee4be42008bb325ee2f0c52d8a93161a2e545d18ad716fe2c945b08d3f15e60e745e04d3f8546078418783a50fee24b4497892b17d6300c478894504220ebc7d3802b18961b5c472c8e50f4623da5e1d2f90c162fd42f78bc325f611441ce8bc11a7e02949c34451a20a11429c3c9bb137231ec5f0855d16922b1c3fb8ae29a7f34fc1744f83a60e3e0a9c2c819260d4d363cf8de8a51b1fdc946892c8fef07843fb529ba5ca38ac28f8484a0470b144e84d3f85860b148164bc1857e326c2aa930288a32084563413182622e74098926e86a3153431985e28263043c91888531a7e1adc10d8bc10e2e1c741a88ad717460e5c4298379109a21dc59282a3161a48fc098876115e608d47b943519782043c38e871706a248c442688531a7e1adc10d86f7269a214c1bc884d10ee22ec2284fb787563c2a228ce83247e113c811813108a21d6c02e84f5001e18e43ce8fb70b0249849c28821253620aa9c2c9b9138a31c44708d8515822c2c57c8add07623c2a5e0c10f06a248c44298d3f0d6e2f043979030a7073e2c79d8858978321344298d3f0d6e1d1c5e08e98a7032c245cf8b7b16422b4c5448ab4a6ff3c2488f537d80d63994184537b8af2147424253799b0a216c9988aeea6ef2f645774fe99fd22dea9b6c55518b1237e46f89b484fb09f45884c918a9a32429aecb0f160617f457e5353960e0eac58f52bf82f64afa998c3b115f1491e9238baaa57f05cc2f452af8c724abc2f44a31a6a637a45878a3116054abe0b58694a523051c71640f789be03da8c3c2a704e13e9618b8fa493ff00d401b89fe82633a0c91f902308a21d841648d23026205ec2f440a989be02a279dcf3b1645416e15f832505c540c691f844f20461d6c3b0936900ba003c9b580750fa53e760a58e2c99cf137c31a85e286a3043c35b821b2462214c4a5835119ce461c7ce814b1c5a206a7f4cb91166e3c147f484989f3b179c2f5864b1261339e087923110a6213435b8ce710ca2f043ad4ce786a248c442985e3178313bc7ec4351821e48c44268877140e252c42992f90d6e086c40c854d0aaa2ecc1a88ce71fe23c1c30d864b10ca4afc4b78d3f0e8e4abc5ce8bc1137223644108a829ecb2d6c6be8ab29d573aac5ae4c5990320c2c0358c59006d3c1e43a92950bd1339e08786b70436029c69f845086a3043c9188a070a9a2ecc2aa881910a60de4426887712964be436186b7043610ec37b80730c9a461c0368ff3242a3c1c3a3923f0ec217a411a81b5023204c46738b0d16762dfc5ca8b6117462c94579853108c60e9424c835112662562673cbc1137627044dc89c5126a27b446c88e125223d9419e8229104200ec5958ce716993d9618c8f9d15fe2d7c58b8aab20623d927cecf9d16722adc578925b1a993e767ce882116562d2482d8aa8a5232c0c58d8ae9074a0d42783c8531a7f11347ec42598fde09643f445959552) (ReplayFast.packedGroup 6 0x1b23fcc72b0d86060c9f184fb0e5a48fc2278553084e17b40a6813300c248c41c78f4d10061fe49908804a8032b1c0f08ae2a787238c160825f27854ffe3d68bca86bf4c8c12085d909be4f9c7e8835f06e54c8611c9320a72300e401a857c8b9f17b49f38fd1059e4b1a0c1d3e309f6060c2e786778e321c9422b45cfa7c613ec0c193f50b9e21dc10d867702624ffc22b873d00064e429ffc6770c96193410d93e30b9e21dc0c1886f026213ec9fa86b70d861ccc6a9800d0f8a4e449fc93f797364f5e5bd889f16414e4630c8f8300b6054c0ac90528cef4f8c27d818327ea173c10d939127ae42fc22b84550e7a19da9ebc1830b9e4f8c27d93f52722086c35b86c30e6619dc6a95391a4aa4fe49884677802621dc2e886050cee181c31a867b27ba47a4030930b0c2a4f5a5e1c2610ec1173e0c193e30ba2186c27d86f727ee2f0c32386450b9e1cc439e8725217e4c2c89493f91c520afc5d092d7172212dc4ea8d9d0dae2b4c0f08aee8b9f2f0c32486450c8e18cc0c193f727c6174c2e885cf0c3613ec2f7821b08ae113c35b87190e6600349858ebb17ea4fe46078c9b17422e6c25b89d513b224ac6e693f316f6369c5a54fe9970214c459e4e01a2fa0dca5e1d3f703064f8c30d85ef04363fa4098939117ea4fe4450884f10de0e3c130879d17862f9c9f68e0127454ff64138b889c031cc477c86f70e6638049fd8b9a9c032d7c5a08b57165a2b2458b8da70a620a8c700898ca7f72cdc5bd8b911e6e2d2a9cbcafb16062bf479b8b06a72344a49f184fb03063fa4326864b0ba21adc3618d53001a4da475d4fe9a7ee060c9f184fb1fd22fd430293911d4210b49cb84570e4a4c749d153f9916a32a29cbd3e31fd24fdc0c187190c361cc437b860517ea4e442168ea1263a2e8477c843b272d4e469f185d304364fe27f4d12927ee060c9f185d10c3613ec10d86b70e321cc49c88ea31d421d6c7f4844ea7f3043c9f38fd1059e3a6a9c8c1830e621ccc38c86b727ee4f8c2e885cf09f6086c33b86070c6a18e433c867b089e0184985800d002618545cf939127ae330c9d3882526e22c229ebc2a718aa105c0ff826105254e4639993d727214fde0c193e309f64fd6395873708ad4fce57d8ac5166a2b843fb8b12a7e30a2c14386f4a7df20845a653ed8c9619348c1800ca55b220495652f599724bd45bd889d27d722645914183830649c2607c38f181d4fa615f93028307060c216801327c6174430d84fb0bde086c5e58be701524da43ce93dd27c20034326817127d2445c02d826104ba18649f58bc5253b4a749bad375169d2f165d986f70892313443c88c908220c34931885913aa27646758dcd10562f143368ba30a622cea9f5ce99109d4fa61208bf524614f9e166823d06ed4f8e0c180110aa610a421693e327cb214c2f5891710360d847f85053915a105c829886ea7c7060c214842d01ee3aea7f4cfe922514f86322864900193fa600987330e3207f492a90f51fd14f7e29087d0a7bb18d431c800ca7b72ba42fe8ae2a5ab4b545bd4fe9885a109c00983b717424eac4ea91290dee10ec2248ef91fd14f66160838106764f629c8c42d0dee112438c895b17424b5c5c88ad315de07849c853d986de09fc20953d78d86112c8c3d17d230e01829ead2e9175a2e0c44b8b28a7a71cac89453d18b0a162455353cf96662d1c2cf8ab0a79b053c76053cb9656168c5a24d4195c6350455443ff87fe2c128f0cba311122c9240ec81d23c14f269e48bab164a222c5bf53c9a79222144418b1aa7932e0c44e8b28a78f118c2c28dd4a78b0d8440d53c3a1420dba8c3c239230d4f0658e866b15d54efe2ce8b30a77b262c33740f78aa6245c07b936900194eee4498014a7732e845778f0517362c8496b87ef1b824482701ce0310b14ede5c88ba1166e2d745bd92d7276b43445ed53b3915230129cbd2d7272e21629d8d0bb25654ebe3b0836b103538d640b85df1c6938de1668e3686bf0b3c1af90df80de437a1b1c3630ec13c1e1668f06a7574b5c42c53a982660dda9d2c2cf10354a6e28e85210de94a561669156a4ff2e6456d8b3f16ca2bdc59483e91579455e037807100da4b02867d15715e140c658f83b115d934fe69f8b4c9f7f49645724f0784920dda75fcaef07622c8225bcaef0cd62c820c1c10f0436060c27d8ce519fe428448681352529060e087910b030612dc2298ebf0e3248c275fc10f0582086c8188183096e114c35b8e292176113c02e86c31f7e442c94d85bf0b821cac399883317823e0c93f82e7103603f49698cb3219e3c1c75f81bea537060c25b84530d86043c10d903121760b049d288330b7630aa0c1c10f2216060c89452578bba0dda1a8c1330c7217a20c1c10f043640c485d910b05821bdc35b86c3274a1cac38c87330e62354c747805d00be13d45e0835103064dac4638cc31036433e5d08f830a9a2e7c9d392cf104a0ec458a41839d1e442c7c182c12536206c77c927f25a63c1c0df81d71d7e32cc05b90cf172e2d8c0c18b3ca19f3be44128b5d1692060c5954f0786c6090c7839257219d3afe10081b51d7e0ddc2ee8874a4ff3be485d8a2d0ec2282c4db8991002a27844ee8a2706c617f42f4861b1e6d0d4674790bb22160b04098835126d649fc4ad85eb06c64ea29d3d26d26094b3e571882515e9))) (q (ReplayFast.packedGroup 6 0xb0403c90a3198e3f34059830d08064a0c46493ff07c64bec8d08587173a4b5c9fa882aa7ff01d431c895ca7eb27046ff8b21173635c456953e7a46209843c28cc924e21a74198c6cd03a6072c5fa911706623dba7d5c7850c0a3eaa9f1c69d09c2491c6f593cb8bda05347f353bf83a21a747e286cca7130afc36682e70d3e1a849c453778d821df484e53298d821df47f391ab264302cc175530fa5ae4dda945c8f9219e07cc94553038afe12b62568578a5f7153464d51a5a34a37cc4c8508da11a37cc4f550cf836a23e2130c6bf04c140c642e8859219e1e7c81852d9a5ae216a926cb3d165617f4598524ba5b22ffa7ddc64b1f753fb61b384dd0bd933260878fed19921a749255243871e2fd2664d24d0d721a8434f881719923fb497d924317ea0e3c7a688c9199e158409a84031fa14bee302910aa5cf0f3c1e6800aa16b2c845cd8f0b15a533265d08b9d249a1ae440b8fed211233049e4872d0e5e1bdc885838d00f20b8c46f830d105626e46388cc90c36174c85a8cc699931a8434f881527924b9c0388135015e331c2f6834b0746253c8f38cc8a5cf18246e58878a49b043c7f6924ba05a1b32861c2cd06ee0a4c099800aa0730b3c861502da216074c5fa4cc9a5ce33227f6c10f2072493434e924b205a3fb2931c553248d3fb67f680a92616136c2ef84e113a20b3c93190a106e1498e93d817d1eb9492e34e82cd145a092491784db09be1d740e480610fa604bc93d8f069fdb3fb42a9855513a13fb69238fed13a140b6926869d021e0b0436681cb205a26527f6c2cf026a426c5ff85ed25c249ec26d84df00c23fb4004524789c210e43ad851f261548be5168249037e137c3ae828f0fa540b62a9855520591d5e16081350eae2ffa912c4710871485e2a985e70bc604bc26b8060a13704d45ff8fd106e217b464881590d2713c430c446f88de01c225ec695097a1a4a84cc339242d40e6926869d1cbe2f1408790391eba0b0436681cb21313fb60bc8fec9ebb00247ae5039a49a1a7408786cd03960b0481c9099932a154c2aa806ca0731a7472f8bc524493fb60ab80a29f2f406430c4f0f858e426a72fc7b1207134e693d8e5e9923180c9874bed929e15fa00bc00d1cca005a5e2c4df0f5e1d6a5dcd1e710092a6626e800c9217017c78748dfa79616649df48798d3e1a844e4480586be15fa3abc5ed09e2428420ec90d06ea0a24126435f8d3e1a8401a421b8676295a087d3e309f6098433b810e8307237c795410f84c2060c10d810f242a49c21abc553001a04cc2f6410fa53a4f8c918860504c20d5c08784270c16154c0c184290bda3b34008813719222ecc0b5807300ea004c5fa84fb0bde086c37b871710f2389c0018fd91192483c3ce87d117ce09742088bc5061a491c415926325f626e4638882117b22b8a1abd3e324622fd427d83571a6a42fc9904357a7c648c45fa82610d6e1c6c91f932084c3060c10d835706be2fb41ab835f03064f8c27d826108aa154c9fa8d350bda182c00890bf083a04dc03a930b274510769f184fb04c20d5c69a8bf5217e4c8c9d1435f84c24a721abd12904c3060c10d826106ae2fb49f1835706be34e40c1855304c2182c21485ed09f64fd49fc8733002204dc03982bb002601d45fa86c30d6e4c2c129922e86af09841af8d390852154c0c193e309f6086c1ab813126510d5e9f184fb03061b0c1af8d390aa610a4213844904c24fd41ab87330026004435b821b0bda0534766813700c2186403a807302d64c2c0fe8253083a23048a68833082a099c20c441da3d20aec1388379187a4e545cf93a7104a3ab457e43579ed215dc30c883302ae0564175426186be34e422484270852154c20e80110d6e060c9f185ef043610ec37b92310c1618142f68119026e01d4039826122664be45d9875710e221d443b879d0f9e492c5f3823519360d5c5108a93172a2d3c59d8b6115e62dfc5dc84630a623cdc7cb862118110d5e97d882116922d04595937117b6242c1ab4757a7fe49c2130c35f1a7200449f192310c1610a42a981830bda04dc03980750c0a2fd422480130d861adc27d875704c223240014261a7c648c41af8d390d86004c2148bf50022182c2a981830bda04dc039880515322f9c130884e900b1b0c12984fb1fb2201400147f99fb24c0a3abccc119061d1c98582af1fd9129e756827c86bf1b0c35b818327c613ec10d835f094e1cc46a9813110e248fc2a988a12651129e1af87f90d861adc9f1821b094e2fd497c838f28061cd484c87572645426610d93e3094e2fd498a81830b9e176484c53159032175c7e8509986be500c22487f90306086c2f6813527160b3443a80711f3f01bc3e744b5968a14c459544a786be1adc0c193e309f6086ca0184a7096a11249388e7f21321864097815920320dc443a88191f3d426684c860700c24c8c2ec93e71fa20b3c98a54038d6e060c9f184fb247e113c2a985ed029a0184990d32324e10d7e36186b703064f8c27d835f0e62354c91f80110aa617b40a68802a30f4b5c5d04803a1420b045e0435f8ff21b0c35b818327c613ec10d923117ea182c302838f1e9a23248c39403094e12d4224835f0c2a4c842248dcb1005500e91f844f0a964c8c2a984270c2a17b4291813300194c560369314a643148c2ea85d90b9d200e98a813327ce) (q (ReplayFast.packedGroup 6 0x1d043bd869d04c20cc271cc26b0296018225ed231253a09843bd869d1c71051e30284bd209e1f0c3e281470bd21d2c50340d5a606489406a8e64a44b489401a9302a94b229c7a154a3a50a136c3ad54a1902a2fd42ea8a48a93f039c1d29062a93b4cb41ed549b97ea21240e6905aa4d7155440c851b254617a40e5926aa9330de485a54978a3e146c21c8070a92b01d403987ce915f22bc83f54939fce1d2c30394929d0f1f0c7435493825217a289ac51f2269524604c8e3b0bda13c42f351338d3e431c2729132a31b170c8c6548f9bd6242c9e5c4e11bd64f2c8ee548d902e1ae417154738d3a51ca096d355025a01ba73fc69d00ee137c13887630eb6092c0dd877d0026152c73f8e29090d522e0e5806c84e3137c52442539e5a1b341298270a8bf21c4148945ea913119c60450c5a6fa033415f90c4a90f05bc0bc81149fff00240058fff1301521619b81c305d54bb619b92eca443136c9104d61a6064b9476684711ac1520e1e483cb1b0152061578410a8ff017427f8d6e94eb29d45ca547d88c64a329f3c3d500da4b262aa93e6978b1a745e25003a53a059491887851296357c1ce8bf482d751942729002828f05ac0a392c8a8f713c42f65479a8020bc457151f5801647d2a3bcb49280235029a7c8150d724d3c2f342538d42094aa3ac69d24f651ce3ae86e90d99459614491650ba2438aa38c8a328a529d63fb8af280fb2a2c03e8a74a8c7002c0068980804f191c0139462a8df2ffca36c90b0ead4b5696a8b9ea8b72c745bb8b5915d6516c558486b964e2e0457a8b6328b62aea3f9c6050fe5009e2a6944b26063eec01387bb10d551ae5c28cc516b151a65838aff198a2beaa33cb4916822f6c5955465a59200346b047f390da1fcc4a554638a9a191ca258fbb004e1eeca2e8016a8c30f5c437545f87b23602a2ec64702f205d4a2c85eca8b706340785459a6062fb2a2bc3d31bee01baa2ac24128a1514e3d6886c81ef1aa427080f69c87205409a8e43207151463ae881706ed513619e944d0225513e19e8117289b088c175544b8c8e21b2a24d09d288f0ba4059834a949b154c526544587aa499400680091415510e68f834aa88321a48b885ec97e727544958a7a8b4f2f7c3058bf310a116862d385a1168950fe2a685e7260602647f8543d848240e2a0dcbf5108a0abc2094bbb866e0e5c3048bf5039a0abca0d8bbb05c60b0c101828d050e104c42282709ceb04bc73a8fdaa8770cdc1cb8bf50c164c6e0e6931aa873134c26b848aa86b50d4429543785820e348859435a52602cc5ef54338a9a0afc78881db1e121914324807aa1db43b484254319c520c942f28d9508661ab40d98c2aa33f154c2aa919ea85f09240df534d974a2c9c9a68b0ea60f053c0a882e49c6338c4983542d8c0614ec347542b90462d8a3bbc777281950a60ea81b3035e502a3fec8510ffa214a349c5ed02ae1a4aa13c2cd06e9509614483709adf178c6b785e8a84737e417b5421a7ba3a22a0fc00d1f8550768be83bd082d506e19b81cd045150666ca93a482cb059494e5417a3c24a1253ecbf50ba2174c53e5107a176282a53ec38f04824c8c40b837481070b24883407d810601f453e8463093d50568be92faa82707b4035541180e213928eec0130d524772a07c6a909c22922a06c4db1459426e0ab80609f730b3c84d8fb90011502e7ed84db0ec1502635484e1178a397c1ab4fdb85823f6c0305407902a1754991540586362a12a01c54d026a0b3c84d8cb106ee192412380089bef1aac1668df6a7df28b471b84db22f94f9e167909a8f531ea423486d4a7930f3c1e68f5ca44b1aa42709224a6f30b0485092fa810301fc04083f6a64b00247b0530f8a0a1b52916d2fb1cd248b297dc37106de04bc97d4a4d8d52293297dc24100c112b606b84ad23cd47c65fa91a8a3c3136c280510d84be44327d5c16b1993051c0d04cb9816e03d240ed1f1155216a45954165a46209840b2869d0ef63324198416582ca2e8224ac49526490596918816510ee32e49e48fab103a47820b2c261246205943bd869d0d9a4f9c97d930f072e4c960e98bf51edd4c3e3bd9403092b09ac3bd869d03963f6426d911682cb2e740b292fb2462098415f930f092a0c940e882e720b60e7c7ec8caf0c121b3440a869f0d424cfc53084d3218a32047f0807aa61f0afc191839705c61b047dbc1d317ea214a24ac165057e48c437b849513aa276c67588e11f6e1ad43c786c11c52427418683270b0e20aa7dbd3e725f648c4a01837910422b1c5a68afd1f6e2c526c9c9c11a5f37fc5cd8b7b1e0a1fa224ad2fb27ce4c9496c4165973a4f9c96b92fb2462098437b930f0e6a07440b28765195e1e3c305839f1e9a125497e88bb066e052484e88190bce186c99993ef13ae37fc41084b50fd1125696b937913aa36744108b49169a2bf45958ae3162a4dc436a8d650626125451b416583a21b3440b8165066e34ba0b2c1d10d9a1a8434f92d726f227544e9892b1b3a24d4a01837910422d2436a86d710422bf45958ae3162a29e45008a0b1b2611742308313229e02340b28bd2a807214c7a6860511914c3e9f392d725f61bdc4108afd15c62b1c5a4930f1b3e36a2762c30d26423b129facb0b17b22bc297dd3e724621bdc66487650ef61ad4657878f0d8204bc30583911e9a) (ReplayFast.packedGroup 6 0x484c694857e9fbf040c0b5912905261ccc39882610eb21dfc7f38fdf192237ac0cd926324fe46cc19d9376a4c7040c39882610eb23f9c0cd82930e6649ac43d9262a5172b7c8469279867649ce1618d46a4d72c2c5af8ad51672496c5788ab703c20ed4762419b868216ec059819b24313f7e894816b020609843ac86c11fce1df414987330e621bdc92a9263174e2d9459f8adb17062bdc9c68531067646ac7ef82eb01662af2931c10305261cc43f9c8250e8a4c123acc69d0d9a498c0e981cb222e137c3ac92971be601ba3acc7d328e51d4e6ce8bdb16810a4e34e873304c20ca415f8c9b26ee15542a986cd2516072c132c0351879086e19487f283ff298452b40d58e86153408185b10aee11c423a8e31260649e449b8e9d103608fc06a81ff14c21d4c3ac821b07ba0a4c15e826504ce0ba28e8c5b7198546761ec8c3f1cca30f27e0c2bf251630f47e0817924f60f828c4c8ad10e221b43e19482a2672d144498b4ca2630024a3150b5969a2b1c5718fcf162931e64568c78a0bf269418a80c120bd411e67887f6a007188c4654f9f9b460bda762cd4d01820c54a1189789c0b16ec77045938b0a164c5544d93833e16ec08a90b702f210526b0c1ad006d313e2318c4e8e8315343a08578926f0ca474e82bf2532206c01286a914c11fce7a9911e8e8b4d0457e46618b5a153433087418aee253c11f473f961e2cf456c8b2728fa2bd20b5d3d30205051e58a8b2b15c651f4563410382ca040c43b816b246251c439d8605028e1cfc3bd884c8e7751c439d8ba316fe227ca528b248e7751c46b094a5126d0c661e5800b001200348e889dc82d7040c43b816524620c640b594ab25ea1d020b5c16b0e5a4a720b5c165020621dc91887f306321d141308f4d0f0a0cc44a58c0b0c162fd42a1826704d6203c36687bb102a1a7c0b5845a863348c4081816506321cec5ce94ab0b7d358644d889d16f924de9f58b1a8b7f4dbc5cd4319a462040c43b8165063252ac97a873e857721b415d887086631e3c304884c86331cbc94e410382060cc45ce42bba26a360a11fc5e3226217b2114cbf50baa1e0c11f421987920f2c7ae4103a00648c4198929d04c2040c40a8219292a3e7c1148bf524d6072c49b87ce84531e440e486cc8433040c2a68819102a48c40b29003066252ac94e92f904c221b443a810504321d1c1148caf0d821e3c4238fe105d217a44ae80b31bea145c8c642298aaa154c40c881510a61b340e582db25a24a5c01a802507b5086640a886d020a21d42aa855310324be48ce81d11c761b343c788471fc22572082cbf5108a074c3664103a4620594801833129564a7497c86f7043252540818747020a33bc2f385e310ce146c61f822917660aec4298fe1195e1b0415f8ec4857749cc1bc8f9d02963b341858b09216a4e3c9b942298bc6179ca1f94a9057e3f82112cb0b158235c457c4105a00648c4198929d04c20864a4a8bf50c121e440e98224820705949189003066252ac94e8261043252543ce92f90dee1cd446f82bb19de179c2f1886724e6146c3e78c3f050a040c2df91cb03a2041440b8f9d25221b34a2787650632364c415410591be411c6b041038e6a05942f1894f0bce51649728ecd0b8a0414081814b04522ed636088528577400c9188331253a098410c949517ea18243c881cf044b1b3440b869f044a17b49399188844b146c2724219a46205948018331253a086411282bb1c0a2ed27f0c853195e1b048994bb58bce52ac5da92f90dee21d41d18fe124e642d47ce8e2d10a61b04762cec5105626e45f09225a2de2c2290dcb9316462bc43fb8ad4a2df2e445908aef0fee2b4a85ac6f710361ae49a7916f06f220ac4e288e12169094600982511531381615d9231044a179c0b29003066252ac94e8219176a178c97c86f7244a529c43a8a990746486c606881b0d6a214c7f88099004a0c3441589c511c2381290dce2d1cc201742724e058d6a526442942bb82ca089491885e720060cc4a55929d04320aec7028874a26705241744e058e6a1bdc0b292f9176a16fc0e8921b07463f849398d611f3a513418c882b13722f845778b5d17fa2ad26b0d11105d20c641bc882b138a238459083f305ff2dec0c68ab485774894939825383a24bfa112d00324620cc40b2929d25f209845fa8791044a094c1ce81d30d9a205c34f86a1291a21d4174834b293a02bc036425397ea1e44305860925f24894a53886d28ca0aec42484bd04a63984702422597ea1e4413081cf0d9a21b443a8849265a094c112948c8433059497c8e2b28ba08642f385e324e6516417f8ecd1c76185c0a594a910a6253c36092e5020a0baa10cc16528ba38ac97c86090c1608643a393031d9a17b417f8e3b1ac10bfe71594a701ae0bfc54c8c0d006908664368849108a18245fa8e2b25f2098439a81cf0d9a4b3499688170d4244cc5dc82532456089410c8571060d52ae4528605209e5254a5685551ac621c47f894ab1b0552b630288a519dd52ae28d85e89f3f15542a992a31f3d4676a53919d006a00dc640519d864a206440a81c303d24672a54d3031d9a026402e913d08e21392966cbf510da38aca2e8845293938ee03a92cc9ac34c0c6b085b31c76036aa53c3d710e95176a2e8e2aa44b0f6443a44bd80ea004426e81370bd90cc69189003097a)))) (q (q (ReplayFast.packedGroup 6 0x804a328815103215542a9806d039630b493481bea8cb05d462b85e70bda13c4272869f10360b4c3655463968a2d0458a8ae3155229fca2eccf10d153bae2a685ad0af23da44558ebc9aa323042dd8eea8d170c446a84419856608c411981ad04060a3c14688110d161062a2cd341169143ae2f6890b09e2451c875861884372c549b8821b15c5513e3808b3297db15342d8801702ea05e45f685eca89b37845a3528f8b62185c2bc4a8995122bf271cd43f05ca0b9c9478e38a68b4f549a2503b857e15542a9903b1ac230aaa1fc093029202d2242c329107616c42425003925645ba242c2bf05ca055c05a801123ce035c3e68485187a0a3403a83e095132d445a99371158e2aa458a947919e22a2210dc31114fd05ae5a88b53158e2d0455490031629040e4138aea81ab040c10d80d502d650b645083c4a8472de444f8b1ea837209c4c0421b81aa05ac08188a110e2350c97f90ed1b06146c10d860927f23f64a0d8bbb20b61b6aa0dc16b0206035445092ff21da350c4388d830a36086c9fc91a3271a1b6c194911e84372284438884d1ae6086a9fcc60917ea3f64136884e81ab040c0b580d527f222cc3028d63066221343bd8caf029605444ae85e90a1e1a529fcc16b0206035439893890e8220b41e253eb81ae00929c4c7310e56098437b93b724671dec3ac4ead878a0414424948c878b3d341988fd8855f1ccc1308329057e4bd42aa8553256a0afc0e58d47237e4e240598cae83472fd4305860906664fe464182af2836106c1e281a28ff32d4c5a2888b162903560b581030dee4abc3fc8ead01aa1cf491993e3269f4bfc98d8bbb269d035606a93e28ff31fe49f1cb49273b209c5c252af916618146b1884d1fb213cc27c92af28fd4d3e5c39311269d2eee19f93f9116a329ca1d8bbb17ea247c0849144a6374c6c87690e710ee22cc77c934f16662e3c8bc8de716b14d3e9ce879f26062bfc57d93b516054c0e3cf93031b094c6e97f9234a467040c19f873d02d64a2c3a086090c162fd42da8fd92635467e45990ec8ff3040c06a833f0e7a05ac97f86f70ff248cc9db88b30c0a38148cf8ceea4673ab406a87f9020605ac9a7873d21da21dc4598ef924662ccc5c7932f16ee313c5ac523382d6040c87688b30e7a1bdc9ce923315fe2bf457d8b032733188c6c45233a1da22cc43b934f0f3e48cc6f4930393aa36744139466a4671e7c5898b17276a2c6a756c10302d64bfc7568b888ff30afc081873d02d615343a08e29105a43b46778d950c12182c5fa81cd0ff13ab6081816b25fe48ca10dd27d1add0356081816b25fe1d0c06a821b17364e349cc93111d5a153498185b1047e15dc217851709ca01743048ecd0bcd4e6645985b71ac650b47ec538da5fe4fe445a833b19560e5c6538bf523464c66136914526320b8a10dc0d5020605ac97f8743269e474410d931126e5086e15f8103065205ac97f87430a9a38a410d9303047e06cc21b81fea3a322cc8e85373a5fe461c9a78b0916422e8437b8de913aa25a46ce86d703ae30f405b936f96962d747a58b7aa6bf465c55a534f857e0ca49fc88b5194e13fc84e826d17e90356081816b25fe035487690e710ee20bc45992351f823ab67568b11160a2b0456e939915f13ab689286f71d5a4d3c5638827159d4d3e79d882716a64e64571512596ee2e0c5668ae927322c6a79dcb8f22f22bac0f0830f1b493ab65948b1715be2b0c79d8ead0c4607848924fc1a1ce43b497f82bf126e20542aa85531f82287c3c08bdf108e427417281ad016640ea97fc8b118822fd48c9478b8f16214297ac7330652066c64d416b82d64b365cb9291904a2d2286dc3a321b542d658a88952169453646085bb033e0d1c8a68075216d4a2e2a685e70bc6253c965523b9bd615342f1881b129e1aac2bf91e7006946265d2879f175940be5c4879f171d027e2f68a49013e04dc03a935e9f8713fc3cd46578d42195a36dc87110da38ec6c14489925648920cdc6b90d6a4e220b5c10302d644a436d8489161e2e940cd8b9e9ec30534716419b8e662b643988b3d04c21bdc8c4869d164e0a8c73f8af503c21fdc187892d1bfe2fac1058211038200f43668abb0eca3f9c6ac819a9cff1ccc19492908913230c96686db020644a4399873104c21a7473f8661026222ac43687c50f8612245268f6107b6524c93a86cd0aaa522a7b0c13107460f9c82c88af2516002c00491d51ec2410c1ef89b69cff44a434e92cd0db6040c3988e7f0a9a1d04a47881b0b6a484c93a8d2918d139fe96686db020644a4398826102d64bd473f87c50f861224526902f10ee48ec449887107963f0a817c6db02d644a4966810304c21ccc97f8825268139fe081886d105e39fa7e7cacd15d23f3c58d4e7f8d3a040c398826110da21d473f882d28ea12249bb8a4d10320b14161806f205d4d0685a8afca5ff22b4683887110da29341e583c90f86002c004882514154bd64128b4ca573002c95c52cd820644a4399832911864a4615f82610d3a4ddc64d93890aaa154c935c1cb25692f265e486d48db71b6c5cf86db1185434605b80249fbf351c01246db820644a4399873104c205ac37b829324c63f7c3ac8ba516c62cf456c8bad15ea3f9c3cf846303c24cdc36d8ec521a22aec0cdc19b1701498e34e854d0e824f8c93a881b0b6a) (q (ReplayFast.packedGroup 6 0xb946ca80b49d0b2d746c289d91b9a27546ce896912563a1458d8f3ba8fe2ba2742c6231e96283c76e866f0ac600742948e4d031a35f456f4e4d95662a8455886f929121b5a718cb7d16462adc37390c11bd1386e2da883a9913400c4ea4c5781360f149d14bed904e2e3a330c827163a2b3c79d8b88896722c47a687850cc2213434f8bf504d6099c5d784b31025150e304860b17ea340c427826710263a142a146db8136035445088370f7243b419d83290db5267e4138b1c8f734bfc04d466186621e1417742bb9c9a2d0204dc0d522521ee42a6809b1ed216b47758c8908b220d441d857910ee22f418680b706520cfc15d869d0cc238c440d42bba7264b5c99a8b0715f22c2c56e8ac107620784381899e8137315c19d8c570f72153489480d50652425c15d88310af215dc04d88c71c361d0411f8f331c6211d44ca89308137315c15d88310f7244a406a809b173e315c15d88a9067e0d04194830d15124a4204dc54d291e026a544c82515122d1215dc7b901aa20d42d8904705762fb45cf90471f06315c19f8329104a51625f6cc5706521ee42a6926322510aee43682bb10e236bc3e28beca08f1ee489480d5106a16c4a5a8b9f01aa44a462b83290f7220d42d894b503622c2419f8341061a4a4466a8a7f96522e0c55e827d15ee2b6c8238a7e836321b44388fbb0f762fb204dc54d0af21a743b9881b0d92026c0d8939098af315c5cf88c318af1ee489480d5106e437445f8c571b621534a549263a91e4a2c67f926295ab519c383870115a9519e59c87031589437662b87b92252035441b8db1118e52d486e8b9ea7032bd43fb8ad8a1bb035489487b91b6220dc62b90dd118d3356021900d22de33c49c04c578f7244a406a883b0b6a20dc2a688ad1152315c34e94a928ce523c40d8d29242631a23dcc0d50f723354a5cc8c118b54d1627986c699ab035489487b90676427c3f98cd524aa52e45cb8b5117022d8c5d28bad248246242c188591bce275459e896900d202dca5d8af518ba0afc9a28cb2a9772d445c085831afa3e4c55d54b981aa44a43dc8cd5104a3a0619d87f324aa427c5a48b4516822d4c5a686230f3e21644ea89690ea62cac74092cf18ba0afc03392370aca02dc64a9345804a43ae1fe81d120b53a067c98b41246e3a0284fc1cb213d1d4e3cf87010ea5335606a8c450f71246e27d86c68fe722b441b47b9a25203543dc87f3161e2e5c5b18b2719aa2eb448d918923d237a44ea892b24d243ac57a52698d161fdc55d8ad90b7631d248dcb2716c62e5c45e891b221e38b459e804315ea2aec80683e915b127ee2dd89fa8fe71ee406a87f321d70ca415f910f1bba40ec41d8e390d0e179a3f9d1290f72335487591e9104a4adc3f98b492682451e2db8cdaa1d7035448d90dda96a230a806c1d1067e427c119822f0556080a716c5bb068220f266ac0d5026222ac436910f0522335493483da9bbb16ec86e4cc98d2a33242f44cd581aa22ac41a85b7026221b414886db07b61a74a4986c70d9248fc87549fb869220f248dc8bd13f51ee6894891b161e2e5c5a88b8116c62c9c2c187b927aa2eb492093271f16313c4ea8b3d125625a42b1846708d2377466a8af49bbb246c5c087b9172e2d8c5d693d516a2160c9938c4f167a44a419482bf00ce40ec71c8e2c99ab2a5c52f8a25201a377455d830d1f251ee648d8b9716c644a406a87b919aa4d1439f8329057e49ac40a869d0d3e1a848a389e1013200929a2d12901aa0cfc9a28b9ea8bf1d943f44d4783c234f64968beb041533567c18ba517022d445b18583164e2c3c6a38af519aa00ee1d2818d01820c44345892f125624244a280f5232e0fdc01d8ad9052a34f29e5c69d173d4d1634e93ca99ab519455d47b9984222a43dd87b928be49a46c0491ba522335477c891b27aa4d14a5c8afd16064d7457f8b1115f62c2c3118f36a68b246c66a8ef922520354a5a94b916062bfc5888623268a311ca3454b999aa246c41293d51df22d145a08b1516a62caca5bc3ab189d52d634e877329671b1c364923f03a6072c88b526b857e326c8ac85550aa649ac4e754b1983e52c248dc8251235081e68688a9040d52c61508f9a9237335489480d512362d2c34e8c9b0aaa154c50594af8396273a48dcb45162a225c57e80d528c62d2c1a0891b0d3a4d049e5c1d122b237ec4e788190efe4f2aa56d36921d71ba43b04e2da1d6179a66ace2d01aa209466a94ab8b7a237266ad3d516a62d045a28afd162a0eac67489d91b9a188c91b946315520ca415f903b031a38e466a866e9c5b38b44128afca8cb0d047c94e2da8ca44a406a8e2d1a8f0ca415f8f931a8e38e481d914729531a7464d4e1b9c36205469285470a2a51ce71d88749c5b44a4a32882528e5315e32b80d518ae451c71c8817058a38b402e805b029a1e64a5485e2a28f179c2f6890b09e218648a3879902ae0b9440b82c529534b1c3634c5780ea525443a817518ae179c2f6890b09e21e64272949d8d3e1b1aa4cc16f034d522e55283a5154151fe3458aaea8e72d3485a946306923e4aa31d37115c62c54554831128c5519e34e948f24e9519689480d51842343445487bb0f7216f4438946522120f6493454659152035488788a910e20e8c06a8837061a2094a315269915221c406a883718421ee43dd891b191e) (ReplayFast.packedGroup 6 0x214144876324f613cc85e4a3f85e6031c062922680330064a5849e393c628fa73ace7500c13ee609a8fb89463215c51849f98b7a27e20d1c8b50345313e71392f48b17162c62748cb867a431243ec87d1195454618791508d63227c3584f378b2e3cda7a7c4691e9d150e3028542a2c70b2c9f5419b8d36066a8aec81725291076160841c9f374a8c9154a1980323e6a2d4c5a91431450e12491749c473e4c90c484b9096388a7a3c8bf1e8d44b602f915ca23b016c8a150418b0641027e6c2c11f993ffe0068ffea1bb18e4a494105820a0f12852c2912339412e1de93d888df4a8c237500f80be4f0a801c6a526193f8e0be92d09f83154c9b64a8d80262a32296c7090a593e76009912c9ecb002c88e4d4b90fa352a79fc5f11e7d2fc61a68bf09e930c9ca194eed8b0a3312775c7c528ad22be32188ae9d871b448c34bb9902a2ee2402c8151009176e2ed8dea9c9b0b0c8ca4d678d4e359a6b7c69b1fc5344e35090a4978b162c8b14a85880e3b0a253c34d094d1ee63198eea8f470c8c95546db8a3a4a2231dc63d0c7515ce16191be873722ec1cd436186c23e722a4c57320951246214900e809f09bc02741e391da23ac5e781e3119912163bd8f4888a718940c3866e83c71e8c0f186d6813f0e8c22d409b8ee62f12028c0d501361b6c3dc848521ce4abc98884530a9a43b45178e9d09221d042c085b51062152494585ef17ea2124422809f1ade3bb45428afd15f22a8c57d8b0512f606342228531058a0142542c09b0db6121487380d50f724abc9888a2f08a6153474e90ed09221d04418854925162fd44248845013e35bc77685ef150a16d42c084a71c9a344a776cb79224a27740e682c505c5393694585ef0e8220c42da85811c9a2c7c59a8b85234a2acc2228531102e0634028c051141139362a680d50f3e36144ea89d913b624ac6ce8dcd11c2209c58e90031561344e5a48b45162a2aa425a879f031a19d46898de89adf026c24280d50f7228bc91a4549a1da153415f8937293648ea248c54d0b6215e441d823f212e37d469a84ca813f15343548deb09c24774714860b013d114e04d848501aa3bb479d93e30f72026c24290e70db64c445428eed0922035479d90ed1eca39341a0928f21ba0afc7e08deb286a114c4238fd9073e505c26d8d6f00ea1522947d0e7262212447b292630e024c6a931cb330df64c0a726c7b90136121487386db26222a14776849101aa3cec4148e4d1db93d9657e8b0315fe2bec9cc8b0489233be42488b929e771a743bd94b29ddb0354a5580d5013612145178a850db6439c3dc8829246e48d47268edd160e2c0c57f8af915462b743cf86231c96448276ed2372622129c62b92771dda2bb44ea89691ec9393606a809b090a28bc87686db06520afc81d8fc12936179c2f1943f09b63f641724c578f3e48dc6c289d5125631ac62b882716b1315e3cf8d8513b237344ea89691256315c552945915bd315e4958f3b12d23674495879f0c463d2c76e8563003a11a4726868b02052a1636d8485013603545a98bed145f1a743bd84950d91121606a8a85090a23be1a08e1a89232df45858b5f164652dc59c4485890a2e42232c8ef0922119446a4485950a28bca328a2f01aa026c36d87b918ae22cc5428341090a498c0e88ad5276d498e92c85e3247e1b2c36788170f1e427292cc8150aa6273a7b6c3410ea63e4c5954a2f81aa026c3dc86db18ae22cc5178a85890a498c542854d0bce178c9478f6d01320d7c64d4f6d8af23db42bf4a85a4c6121404d8c5711661ee406a8a8506520afc81d883b0bce178c64d943f1bea4b1417281d10d7a3f64a1c9094950b2c2436d9263090a026c62b88b3116a21dc3dc84a7174249dc4ea89db12d223847729259162e2d5c5558a85232e0de456481d1067e4cd292cc6db0f72026c62b88b310ee22d42538ba124ee27544b48ee5125631ac4ed88e1246e498c24280d524b2516455a5259916622d456f8ae91542465c3118abf289e4962a2cc68b01823d2c58d544f83a20cfc99a8e73908e39cc7ec533585c60bac40c9291a87e179a772d23716be2adc3738ee4a4c71214931854d0bce178ca1f928f06520afc94c92c51c52070c21b86aca51f1534947928aa4c712149318329057e40ec2f385e3103650fc21b86ad03660b9a931c09b18ae1b6c45a88770f724e7c96b8b091b0a27544958c6b104e2c745758ab10d162d62718cf6515d92a1658b8b5715ca2aac1888a8498d72d0458a8aa90d162b8a242c09b18ae22cc3dc86db01aa2fd44248845090a0d0470d8e3103a631ac36450dd868221245fa949b057e20ec17182e5038e411e07e80249c632d2c9ce8a2f86822e6c72393b70df2513a242cc57013621144248bf50c1222cc3dc80d5090a074c36486cf102a205c34f924905c60ba42278047106250fc2f68df51262145c264448598ae026c4248bf50bde22cc45a87b90db60354718854d090a2c2443b8ba125ae129c6c289d5125636745cd8b4b17222dec82385970b3628bc558504796f62c8443b8d8513b623844ec8dcd13aa36744958ab5200721dc0c691970cea14c45178acf16663a162d88c74945f348451781d708b215dc41885b100864fcc0e6822e9c63212430585ef116622d443b88291742400c58492d7246e38c47428b4aa0070ca415f903b1036))) (q (q (ReplayFast.packedGroup 6 0x2e5c45090ed172105565a492ff015b20945cb401980a2186c00c8aff15fa2c0c57c8155015a2c2c44f816b1d422c44642879f196602dc77b8f4a82d72bf4028864b0c9a44241eb90f5051e21bc450927682ab2bfc57e8b030b062be453789f500a2186c56e80ad1616227c0aa8b110f3e0ec443089d512d236747a58d7d28d2158c551846908ce2fdc6048ac10e061b5a0aac0ad16162b7457c8aff00a2186c7d28b0502aa50b49ae41559606227c57e8583272e3724a328aa2815b2bf497f92768077209c582401980a2186c056816b00323a849888c85007605545b28b1716be0ca487a8cb307563e2c3cf81d702f639944ea870d1b3a2d6436b86f70e021c0c887909f165a2b2446392a30cc1055602880191d4232140b58ea32622055419490f5196607f400781b9036a34c474b80b301fa330c41d88c7227e4dca0aac16b003201447508c8502aa4c4430d8333010643d465981d7016e05ec73292a30e7e2e0c58d83ab1f161c344ea8b7712d23a342c085648e7f02dc988861b0b0615944ba8969180627549c18825175a198459f8701188519860bd8ea11cca146414f8bf7293601642f54155a6222c8c5be8ba719660eac67480b713aa25a47a5403b82aa0144056816b003200ec988861b0cc24e245178ba1191240c2330c155015a05ac00c866082ab02b40b580190076081c0aa422b904e2dda103c33f00a23a849c481d1213e080c1158ff305720b8c13488171bf5055602880ad02d6006401d931127fa05549a7870124c62cfa0aacbf718ae2fb201dc16b0032014430d88c7040e1cfc1a085bd107a1cc4894401982d6014430d864b0c9a00ec4508019119622848ea815514670f5c8e548cb8c36192c32688a1003243b41e2815511962dea0aac3c521da0afc19491a3223e40ec9fc881b253221446ca81550169232e450910f215a46749fe88cb07ae3fc205dc0bb005d006600c90ed27ed006600c90ed16b9006600c90ed16f50a7e19f8e56803343b41e2801923460a7c59049e3956200fc575429f8b062e6c577803f14ce28cc54f904304e60a7a00cc33f106e1bdc39e801916462c4c6c48b1c8033160c4138b3300322e2201fcd7d1b361a2a01dc0510c9a192c0b5861b007620946c0832907ae3dd48e59297173e52a449b403b9f0620945b18b81152e297c5938d81174a2bd42c18273053e2b6401d934b167a25d44bc896908c614c438089ed1bf2262c6ea849f0ce61a2c3d0803f030e32ea01dcb8116c6160c5d2873d19b616f4894803b15750a7e38182a30fee0c3c496892f12562fac60188f1128a312c4f183af197505ae028816b25fe3a8464293d51bc232cc05b882516c62e045d69327053e01a26f0d3d50c36081c39f8bf7104a2eb45938af515b235fc6d187f68e7f129c9ea882516c62e045d6858b1679081e91b882516c62eb45938af51bc62aea0b5d2ff00a21934325816b104e1cfc4548c8f040e1cac58e8b59159e2baca3e8b328e7f0144325864d02d622a4647861b232a48dc4128b63164e2b6457a8abb1fee1fda0b5c16b02e339940358c3c82d70f5c91341478e7e2d8a056c0510c362c540a38ea10ff22d4c7c589d5015a4bfc5a68753165632140b58b47271205c419482bf00ce43d4659909f03fa0744865417192563db4635416b9d4232145a68b1516a60eac3fc861b0e1a05ac0eb90f482d72c545a983ab169a186c3fc870d0d5e3e2c4ea875316563b745fb9400815b2c545a980510c361fe47c589d516a202b44638b4d289a1d4c5958731221e3db4a3140ad8ff22d140288de1168e1cac5a5869d296a1dcc04d86c70d9237ec32d844d0892072c0e9816b02f605c40368061068216f40568110828f051c5a888a121da2d2a7afc28f10dd266e37c8d99133636a20a3c0510c9a192c8d2861b028e208c5a38b4b0d3a49ac5a68b41216a4bd439981d11df22cac25a8a830d96118c380897508763d7a935c329295239fc9358f9320754bd65a69463216a45962de8cda828f2d044549227191e0f5ca319195028d05a68b28168a5d30d1439e883ca5a31a0c85b52c38f3e1c045ed52aba15a31aa94aceed166d4a3e2db854113ee011c85951878556461a944c77b090a1ba43ae47ff90221ffc4055277904a2c3a8c7d1d50792463a7f8c009001a002c8e78d89130136361e48d8c91b717ac46d8ff0a47746941e4886f0f8a2d2a833c3470b7a419a915c32f078e4df28d2c009001a4692913c8a90f7621ba5fbc5bd008a1cf4289865b02f605c45fb52198ef651d200cceed12d2262c4ba89ed1bfe118c6c485311e6e2a1c2f785fb109a127c3398765003235628e7c009001a002c4db518fa31e21ba8dfc3491c3946960058a0aa33b0ccc85685c1107142b639e90ac896722c439584b31069465639b85bd1a19464e27c8546a30f1ce44055163962a225c5a24019913e00628aec85724ed28c69748a30834718140d148cba396232a358c5a50d6140ee2a6903aa26f003c8b1419b8d6e066a88ec2cf22b9286632492c280ff01fc50c4e5d9132473a2d4c7150b51212e4258e5ca18b1cb489b50b1872a4472820c8872081400e23f90029d871f5c7614d1d859642c265ac7bd28961a8c3168d1d10da19448624c83916e31046859192947322ec51c8cb5190545d63de88ab10da18dc351864110de05f4862c07b0dea) (ReplayFast.packedGroup 6 0x2c841d8858b14dd3d4636384ef089613ec85d900093cf1cac414801905820ca484f883b1322205434f89e70b823b3c0e881d30d7a011c012805906be10743ab90a11d5e14f42624ecfa1463aae3c3844d175d279e3958329213e264434f88150582279c0e88ecf0049279e87587870e560ca484f92f1175e02bc27d8e9b25b5264619482c121aa256c7c280250aa600d2149c09b075a20a400c9023118e26445d088c705263d447558b1b15d20ec468b89e69ea30cfc4db4eab852648dc31184b71cb327544b48eab15dd26de7a888368527231c1a08e591df20a4a4c8c873221e1cc4149cb9f17362e845bd8b4b0c4617f49fd409b875a20a400c902305821a7414991530e56026c74087731cbe1b240e581d313224de4850806125de0f8c737806d0aaa02c47dc4991889a136c22584fb217627bc4ee89eb139a26dc4c883b10b15454e41480190582408c815902c93cf2e0c8a98aaf13ce457287ec825164d43ae1a090b489a31a743be84db26d24c2c6de931d09a217b409a936aa1ab1ccc19f9158a16b0b0485090a305ca074c05980609cb31cc472c507386823962816c9951776155492f502b8d3a0b040e58249245e1dfc3be8fda85271a7419494a91f0a2eec81d82930e561dcc84f8dfb25690a4e463829301d5408e16083c5071a1f947fb902320562114304860b17ea40b45e090a30aaa04d481c882f198e08e4836d31f0d9d40ae1c6910b195e1e3c3c8812f1fb6331c7e6824307c605f403a895ca0473fdc1c682c106520abc84f82e3205a32bc0978fcc9fef1a743bd902d0d9a043c3644fa596ba1a746448ff707aa47543258e8709be1f0c436877f1f493fde64480a71b1247527f8c5d906e53c3e380907290e73be403392368ccf17bc1f883f706f2199c439885287f701ac0068e6520c63c3c1fd4fb79f3219d27d2cc270ec64a8ca204f879fa209321d6d3d509664c4214ec3ad053a0fda7afc5311ebd150e2a190869edb0b1c1814f5f98621fba775cb3f00ce2bda76ec4670da93a962318ea49d9f03241af4ea383be2f3a740c72b00d1395e32683d510e11f964508f4d04ef0cc48bb416384ee1f945e781630ce506262ff81890cdd391e150876b1ab135b61638d6c9bc32134921884e9b8b0f546c44c8999120b3c09a906c9b1304cc7838d3780e6193465d93e69a630f4c1ea80e6997713841ab4c898f8a091c77586a918af13843b14c4b8c96029c26f87c3184e4a8c95385ed12163f0c621c3690ebd31061e9944497ef242c7e14bd3858e0c146e2830a97771aa486a4b8d8e6e391a545c009001a43f2512c4e1049201b241ec5b70e6220f250ac4652251277ea158b5891b70cec4608fb5057e4794181867f13be4df20a3c14715fa40ac46d927682d70c3c669414782d6236c0a392cc91b722cc1e2414791b6014431b861b028e47a49c189d512d2367450a8329045e28945378eed0e7d29be4128b3c94cf48fc9854a2596822d349618b2a942b051c028861b11b618dc8f4938313aa24ac50a8a250e7d294e3998dfa944b47a49c189d512d224ac7768825259e2c9c59e873124d128565a88c6b268216ec461c73318e9051e0288635117a1cac716910f142a52d44618043201a051a50ac8bd0b6e150441e90972165236e0288637256d08be2db8a4a82d74f8c02886370c3605ac89492ff0c0a22cc4268851210a35cc7ec84f917424b5c46d822f16b9236e459860510a23f64609908500a218e41948e052076236a117c4a710c627544b48eed104e2ccc2db891f0d3105ae02886370c362c545a08b53168e0eac89492ff0c0a22cc4268b4d21da1d94444879f1f62383c69b89d508c62b1c4958b2b1aea4aaa00cc01902d6059494e822f246126860e887350d96427c8ac8449204521963c286c9218a3eda101c1d1213e080a3c5c77b092a28bc13086cc82d700640b58ba90f160f144d0895f10ca2e7434e877b0936528a4d0c01902d62ea43c580d5045d249e5fa85e6845f28bc5ce4203846608bc14082028f17006494e45d1831a0c44345892701e1126e2e88bf5108a3b3a103c8a318822fd43c5894a82d7006493340698d3a3e1a00cc0690031055686d885c80d301a45a48465015901a623288cb08ca081c330925500a2186c24d815517022eb45d2918910b227544b48d9d00d202dc6598c3d0746075c38686d7171a1c0c0b590eb15b105564128465289a0554740449b88ca081c330925500a2186c24d8b6316a22e045128a97175a2e948c48af5266e160c42c858b1e9e275459e89691b3a01a46be8563018e031455d846717a62fdc36b870315b1126e24d8753904a2d0224dc2070cc21194894882508ca49545a28b53169a2b8c740849b0e6227543a98b2a919749dc57e473f904a2d8a330c465223644a2103c46500a2186c325864d040d11969848bbb2719081e232833b0fe622b47e58207231e1bdc2c088ad22523874398882529062bd456c934b167a21bc0f0897508c62682232c8ad06760f1c87a8f5f26f9081e456923a82d7443c0aac6f70e620a4c9db401980a2186c00c8a5316f22d2450a8a8b16b62c1c58f858302aa2e4ca11816b1d422e64642882507563e2c5cb89d513b2276c49589691b9a23847a58563208240fc05b8cb315da031c0628827170a081c568830f22e64044178837b03ba11920b5cb49104a)) (q (ReplayFast.packedGroup 6 0x32e42bf4cfd96421bee5bd82ff1e0a19ca2a5c09b0b6216d42c0854d28324a2c2f7860b17ea1bec05a84590a951bee96b8b8716422e4437d86d519fa2dec17f8f050ce9152e2da857f01b605e480741e98a9a256c1998dd903d2152c677c6450c9215bc0358d6c83d316c42b890c7086635b40f480708a970ccc6ec854d12b60b1c2da85b1008615fc06c8e65057a134c21b917700e207a40de91cd06ea20b42ec8cee857b178c29186090a9506e64f390232622026c2a68d2f03720af430d864901b615ec22c90bf170e2e8496b87b113aa367471f50bfa6222e8496b87b113aa367463a86b18dee1b545c842bd8a9a15e47f8861701b617b42f380751e8906e6697902313ce185404d854d058e256c89282bd14320f340dc85750136286432280470a9a256c2f286b1085a20bc6f09193098613f485f41b994d606e4185442d898e10b46bd46b1879a3db414390aa8bcb186c17dcb21170e2dec5cd8b37156a1ac456942bd8a9a256c16385e508663acc0dc81bd05f611d497390c306de099c15e42fb8a9a15e416387431f4a20d441d884905f60dba892c09b058e34bc81189e706663764a188a198c8a19240058a189bb30b1c1e68dd89a5f279c811809b1a5e2e847a98b21170e4b5c5778b9121de2b4a71fce3f172134be4f39311013615341a48e1b0dee1cf44db8ba105820e34712929324923acc05981cd17ea44ec885861b0eca4b5c3d88d2f13ad3afe3058bf519fe32bc0e786ce8f633afc3d851079b4e2cda86bd3e510a6135c8bb509b8d8e214c2259176a0a7182c5fa8caf039e1b227f8c54d0aee15e42178c1d8c2e17b24f3c09b0a9a0b0474e899510362eec60e92b3280604d48168cb10c923f5c004906f048e40e4850838909b6279c3af4fd7879a0f3c96f4fa58a9a15dc4a785e29f270b3c06b83cd079e01ac18349fd81a227f27a9c2c71ea6034419a8f090c8a4b9c01245a78b4e378273fc84922ee136c85d4a7d806a00dc18340f78a9a0b341678eb309c203dc5ef88451fad03de07b8a7d1b7126de2da854d1ea603448798645218e15ea268cff12645026e2688a150135134604d911b01360cec414801905820e041728e8f03a6384426888ad1f960f048298107136d134604d833b10520064160838105ca3a3c0e981cb261213445a5809b261220a400c8e8f0396074c19d82c107020b9493684d187020b041c292fb00c21f2c1df83bd02ae1344734cd81189720948d244d189be4a8c2f54385870a1342513c12f1fcd134634e877d09b61344951930a8eaf0d1c7c943858efa50321adc69d07760b1c1978bbb1f0a32fc18180351ca64fbc1c28fe6813720a400c809b06b61d5c5ae8a27191239a46258e7f1a6e4752513d3b311523eec72b91d48eaf026c414801906b6408c7d2435b81360d6c5ae473f83a249221adc09b168220a400c873f25fe3fdc1ad87570d52289a1adcff725fe1aac1ad4a27944e155460e50959152323a054c2e106e9026e054809b274541865bc912516f91ec696b88608eef0b0435582490f62487c3d7800b02660dd43bb90a0a05b04d440a8e4314de17b27f1d3d510b13d461e78eb581a632ca054c0a925fe026c89447b18f62091c90f40a9813602a473491289cff322400592651b1139d619f873d239939a645090ec8153026c41480190152205435486ab183a44a26ded10d03aa09ac81c4c1d85820e3460e943d1cd200dc037806d006a435a60ecbf522161e0473a40a99052006404d80a906b644a24eed39b17590d6e124800f05820e348558e4d06ea04bc5ef8bc125c250a2054c82900320b04132875706b602a417182e9068250fc1ba890d0482091c1f189dd00ea01b47f187d30162488403040a9a1420e2426d89dd2566155409a89e70bda02a4985435b90520064160835b03aa4434136826b25c20dba1adc82900320b0419f81cd13ba4acc2aa813513ce502c1ad80a90cb64c2c7378a6f89b642824f3c79b1f8630721adc1350aaa0b048d492c90bda0d6c26d909b05c92776270855313561e6c7e184fd1bd6245c75a865a9357154c2708dbd248e4da498e8dee8eaf0b04132838d0eae01e41718341287e206c5dd8cc70aaa4a5c03683e28eaf0b04132875703aa09b49708e688eaf0e34160833f039a0b945fa9437221650fc3c08e75198e154c94b8fe307c509967c28bbb006e0992056c7871c0d026e4148019013602b48118eba85270174149453d8d921b2c27e88030527016c3cc40ada0460b0434e8c8921aa02b41008293075b1a7416081cb285d0a4e160902c815b1a741948e7f213e264204dc8290032408c16083ad01360a4c39589e7015a48dc29e8a6f102a1a7c3508757026a03847e8878903a6242c1c48fe3265a492a3abc6a10d3e41844e689ab13c227744f78623141617f46e440e185821d5c09a80e1083a0b740514a6f85823b3c5378013039630b402e9301071604bc7ed890d04860f8c03a84e524f929be7678a6f1d5d3b3e02d81d318593abe8508061025e107229ec0ad01360a4c39588290032408c84f900100be29bc40a869f10761704767844d0a7a074484a8eaf0eae00e2537c7870d8e3d4453750018582428485182e503a650fc20e4f518f0e3d42056c09b015a2d2a537c4ef089613ec88340ad81362e8414988290032026c4f39023075a51945bd8aef015a) (ReplayFast.packedGroup 6 0xec259809b03061ce412d80432019060e2a682c7066643cc6ec869f0d4229f409a80d70f9a028c1e78f9324961914349403b830607b401d8251031241841128b1104fa2e645948ba715ee2b6c55e93170fed089601d81ed031209440c180510c364c444d489d513b624ac4708e471b2a384a0c4c03b03da060c9888189272632045d04189807609440f6809b0306014432486450c364c444d489d513ae27644ed892b1bfe37344708e471c2608942d88db10e620c3441a88c7145e45bc0c447e78b36063433987e707ed27be26484c709ea151a0c4c79f15fa44245818af904e60622112c1ed03064c44028861b13522754495803b27e638fc12889d71bfe276c4708e130f3e27bc73e82611afe08943b28759244927be0c1803b04a24c44028861b03da26a44ed88e11c2633f43cf89d512564fcc71f809b13ae37fc322854d0ada20c41e282250eca489471f8e9d0d3a299c4f74225844a1fa42988fcf170139f641a88c7145e4892709cb79163e4d4c5689197156533f6128809b030607b401d931100a2186c4d489d51256275c6ff92731c7e27646e6854d0f3e33f41308d7f118e20e42b6922513df1a745268759103642343b282c5044a25f43fb89ee9aff0984919922499fb4c4441d88370b02231c5178cfc84a309446bf8b5328ca2fb26bfc251013616d401d81ed0306014430d9311135227544958d7f068220ec7098e47a4362c2a709c9a913b623844ea892b0a9a384c6cacd950e8a2d1ca00870c9c272c7c9a98ad115da2c1c18782a31dd20fdc05b81810af612c408a4d958f3e36544138e0f963a2bac3fb8ace9b2b2be45608b0521de2b726bfd46504a3026c2da803b03da060c988825127262e841a0883b0e86320634e878a84a300ec04d82510e8623ba128c1ed030600ec98880510c3626a44ea892b27e6275c6ff8e3f00923ac404d85b507ba19242a6891f0682231c41d82610cae48cc7568b9b0c2a4b5c5bd85310fd21fbc3b2829510a64a141cf839d0a020694128811714c2045201dc09b007628ee2d88cda93eb0bcc774933093534d946bf935910c10ece39e825b8692386a01dc1ed0076096c02183ed2251096e46391bf225100ee0f6803b133e08ac0c180510c3607b401d825b0b02267c9cf93110766209c5a48745162a2d3455484b50f3e21840c68e7c87672e148178b8907662ac24cfc04307d91ac658a8aa906222b8a1f6c733067e080a12dc03b03da026c0c180510c92186c2a6825b118642fc22c857b01b634a46ca8e2884b7060c12d822b0306096c01d805103da186c988939f07da2c545a68aa915c612d45958afd031a3a9c2d28e7c87db0fb458f936317262cd4559818d13b2165c29890d287db4ff43cf83090b36209c1d9cb1d16664d9c0c685311cf90c264138ab084b71ccc79d403b830601440f6861b2622026c2a685b50692386c74686f704b62e843d88aef25ae27546ce86b108b215ec05b8b4b16f64c4459087b113aa27646e6892b00763ba459b8f052772165c1f6425b907e0814988854d1d3a4e7c12d822b84562d1212dc25b055f267c58a425b8dee096c5a48b8526c62e4c59a89d513ae27642cb84450a6238f46ff8dcd0ce612842958e4700fd096e37b854d04b61d145a38b4d15c612d457e879f1aca1d94707810f08b215ec52680cb1415096e9fe86f70f3e00ec6bf89d713b237fc6e688271f5a28445758b330b2e14c4295903f1aca09644d441ed8612096c0c1805101360abc2da856f03da48f415f83291fbd0abe975825b813615341848c810b62384c15f8329223e0abc7149137253206cc8e2418993ea28ec5608aa30e060a8c6b89197031a166c0c487ef04b60ecc7634e138b623d22640c09b030601443248645190215bc55acab5187932061848329055e1d0c41d42af86520abc41d46fb95f641d4560430981360c242d882ca861307b404d818300a2186c37d85b50611315e6408ab580f632ca4f3c06b23991bee199818303da026c028861b2622153441d8ba10dee4b5c5c893ab13aa367436a84590af60344184d31117424eac4ec8dcd16421bec5a58b7b0b2e2cda165c3331c2507b604d854d037224dc04d818300a21924322833303da15bca0983070612205c16482cb07c20a241488c5700dd07b6199809b030601442a68a1903da3a7415f8c811776035c53e41b98a9a52a20c1d311013615344f38183037216c45d0923d156a0b0432b881b10f22f2430d90311a5f27646e68b7b1a5e2d2a71fcad517262b443898b349a5f2e6c5cf85fd220d2f2604d854d28da4a2a55ac2c70136060c46389e721e61a7c35089c901ae179419480248bcb0ccc70e454b8c2e07a62f68f450bcd06e64f38183247a06e44f38183118e4c4404d854d106a20e4398830d174207a430d87b113b623845bd8aef16420ec41608657123e206c55a869f0d7218fc0c68a611fc907a604d88350e6215342bb8579129e17b448f861683734bac0c1c9e72622026c2a69023283206e45d08183013616c42da85810a96186c3d889d91b9a33f20c1d31113ce408c04d854d283206e42d88ba10b6a160430a81e916961794649809b0a9a4b5c5c88bc903062c8265cd43f06e1060e96b8b7b17362cdc55a8ad31e0a11140c190749793324c58e8b7717122b3c5588b33007a063418d853120ea2f244d78459120a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x256c34f835f24050e4600b80270d3a0e443038c911fce501c991824125c210dc26f85d909c25144964806f0fa50e4634e801717fe37ac0ca8391025e17847f3936a8723005c0ca83851bd62ffc34e80830bd2137c132937907c640ac94b426590320e44973826487233c1c1b5c03518b106566f58bff0d3a339c2f391a9086e26541b5877f21bd026e365826d0d8d020e00b80272252005c013808323d2065404d839104c204cc96480df02fe1a241a885e727fe48fc26b881909e601b41bb81af211d0e460c9902b00da155416789948567064c09992c91e0e01b20c9c07300ea32ea04dc017004e06548f4809b032609861d193a68327009c0418133259221e406f817f032637c440c855306ee3f440368c9100c206bc1a884f31cc506c609983510bce4ffc91f88152689026e03a80730fa604cc1c2809b032605bc7f3945500c1065600b85bb032a026c053804903620d04a4341b1802e16ec0ca8133004e4b240bf88791be220647e88c91257e1a4427693fe814f0d24746409b80ea01cc3e981330d3a0e142a286910c0e32447f3824125c25142041c133058e0f3c1bb8fd12592324490b806d036a43d2013c8b30c0a358c6f08053072245dc27c8c130d2a1a3c1a885bb0341005e04d854d0106191c02880170b624b942bc847508e23af445088a9014e39941e992c913fe10dc89440178136020c32380171152009c0d8883483730f0443840a780ea30041ea8d892929005e04d80830c8e014405380172251029e32388a11a86169c4388e5707a2360c611851b0a85005e04d80830c8e01442a687e5086e06e413082b3014e34dc00b42b38136020c32380510fca201454440a78a9a26540538367196109863f2864707a632249648879151106e62a684370fca191c1e8895b25922ee434f80388107020c2b79128810700ec04d82610076020c66091290076446c041c1b90076020c232923c8107020c0dc80510c3600ec9848d2e8373026c01d90e7037244a4130c33b1b6106e601d90e72252020c04d86ad0136153434e881b037200ec04180510c921914159833b1d3a0b1420682610eb23f9c360839505d6055c99f84e100de0f94349440d813600ec041805121ce153434e881b081a0b1474e833b0c8a20ec2b6875700de1384526930b08961b148d582eb214e4cfa3abc6490c8a39a2206c33b1c3609849948758856700ec04d83451d1a16d44cf41b98076439c04d808300a21924322854d065e06e420682b3126d103696f83c30f9a3dd49598bbb0d5213844d58bf70802017402d879a837306e404d40838136204c324864519aa15bc041803b225216c42a68db1086e1d5c3988a19106a0b3c09a8009081a07b2409c09b19aa16c42b78813010600ec4d484b299ab15bc894803b0ade204c66a861b223634be92a8ba11a5e4eaa5f4ca11149e2a1c5f44cd58ade026c041928b1216204c01d854d247a10dc544869f13fe04d496485ed077a13c4126917d20712a262a68df094ff13fc3cc49ff807200d42bf49a98eae44a2425c5b10a9a15dc2bc847508e226a42a6939114c2500c1de8fb8902715bc894809b0a9a3832349c7d3001a31cc95d882d082515be01d90e7169600ec98490e727410ace1a288bf1c4106f627f86c6834701d4039813300da0d5c12684f11c01020e04d80830151060e45a884b00a5020e04d803b065e32fc06c83bb0f9a3db41638f090a9a1a4c6ec808300d627fc26e847b0bda178c09781a30c3213dc27d84ff0a46293430a88bf05661ce4409403b8306014430d803b01364bfc2b781bd22521cac35688ef14fe2de458f8b9915a22acc583887d172d29fe9ea8a7f061a2a245d68c571b463aa253fcdb116122e7c66a8b291a2e29fa66ac72b19a933f65818b1b15d21fdc5664c57961e4e0459346ad8a9a1cac34e8773296a206c36485b105a6292a0dec56f00764bfc04d873918ea06f419f85b10086080c894456f80764bfc04d818300a2192432286ad22520afc194872b213e20ec2b780248d5b1ce463a856f18ad06f639c825a830700ec0c18737013616c42a68c1d107606f4160881b0d5a44a25e4c2c1178204bc0f646ad86820b042d8854d0d3a195c34f84b3257619143248135001207b485082db1d5510de350808883db50941ba41bd8136060c2d890f90075060e0f68ba1007630740f68cfd0136060c054854d0582206c9ea8b9f1c262f2404d854d283202a4160881b183a4a2c112890b086e1ab40d981bd18563f6c418883309fe13dc719c81310120a1415a4437886e10cc2a14e13973e20145e4c61b096e27646e68b2116f62d2c12885fd05fe19ba402c6a10d3e026c5e48039100907b604d803b183a07b48944d95a18221726bfca6f0ebd33f604d803b183a16d41a093d3107502a62a682c110363d4c1949137223e06cc53e869f25324434a1f80a899df1a7c3508a0a983b22c4533cde1210e182c6814183813600ec39c8e85030528ee06c8e6494333acc06d8e328a87153496585ec8307060c01d87390a8644a24d4c2cd1efd150e45885428d270ccc6ec8a1906663764677454b916242ba0c1c09b1476060a259c54d0aee15e47f884750a9509461288b2b0b362a9a128c5970b4a2aa2112c54d0aee15e44a78c1c83db153434e8e810ee648fc72f93af0bda17ac9f08cfe83132d144128b808307) (q (ReplayFast.packedGroup 6 0x42843cd805b287a073a1a8c60309b60d4485d906f07c6309c14492b30d521d8a1c9c38505820e4c35586a9256604d481686350c724b7c83782891afe07b21c2c69d070a0e4c3bf8c911fb6091c3a8835107c50e4e93d92e10726502c1f18c910aaa28941a843df87220f7c116838d22510f7e1e6805907be0fa2207c6c90d8e072c0e9844d1d5d10363818d7087d31cc4160801728ca08bc1f4800f0aaa04d47e880e087d3005c12e82c110f2206c96981cb0a790f7e1c29378879b005c02c85b723a20ca45259128872749ec97083e3192218e48d44391802e451c02c4345962e2b7c50b8aa485631a7c3508070855711bc224807084cb0b3c66c425d8c0a09920cbc1e102a31e7c6794059802e01640a88661028d054600b8059117a05441608e8f07020cec17282ab0776446c0cb8043287e0dd4886873904b9065e6a881970e720122155c38117ba10540cf943e854f22f41588c910d2a103c41b425d917a0d1420c89f682a3016400b908902a244a2116c2c1121a0dbc0978135221a2f020e7c26d100506c615a825d04ce0dba0cecc91242d065629f868527fd054600b8059117a1cac0ca81510c6a18e40ce81b104ee073c8378283051234b440587891fb5073e0e7812f287e1e5480780610a7e283469641cf858224341bb90a104fe34b20d8c017045a01620cec059002e065445e872b13f6267a0a8c19500b2005c84488bd033a06c403b853907c64b2411683910d2a3eac0d085e702a226c20d8c01700b206740d881952112073c1168277054e180c3038c911b960982153c8bd17fe0a9c5e481cb03a60aaa11ccbff048608e4155d21700dd0a9e850838b0a7e280a13bc0e723aa473c076906320860fa4992422d8e5622f471641cf802e06c439588bd13f6010c73482ab1a5a073c303812f12b9073e155872b0f2a01848c381cf187e08b20d8c8bd1d021dcc91f940919fe113c29f868f0b7633220cec72b002e422445e807500e620d40ce81b10faa181c3428795101106767408193056648fc67f927c832b01643958017117a443a02cc01700b201440a386350c72236c50a8017028e0cec46080510c7218d430d930907be010c93983ed032a2e7c5ae8ba1173621ec13b8fb0832b1a740ca82a707260a0c93d841b033a3f9a1c9c69d082a104c0ce828504fe3f9c3ae42a787ca1f4c6398412832b1a748d5839309b61df488b4059802e016431a8639032a23041e6867b0c0618146488e69054e50721e6c017032a23040299129002e06544608059079a412c31c863528410f7e6a88347033e16ec85b873300910f3600b819511820e148be82c11d1e0cec708904b03a6470c172806106d7053c20d419791820d1c6c94195802e06543029129002e065402c86030ba618e431a8465058242840f68008832b016430d8197032a0f345d0836b23d2277c13b87b0879b065c00b832f225106560cb80590c3606545d0836b23d2277c9d5827793aa25a413b436b802e22cc1adc38d10a10d6616383331ada01ec1824195858e065c00b80590c6a2eec1978fd7032a38d435593b0865f22cc2d3427796964a545c84197802e09948f480590c72186c0cb8277065e2d2c5d093ab13aa25a45cd8b5d27a238c46f38b36865f0e14160902b26f2265494b83e284ef065c00b80590c7218d413b832f06b60d6485d910f247e313a1adc5530aaa15247e092e713910d66163881b0d3e10dc4e4432f802e016419781970cfa0ca4939911f10761ae44c8432f8666179433e8e8c84ef1a740ca4197802e016431c85bb014e01240cb891f06824b42132c8b304ee21420cbc5bb0c7218d477083350d060454064835f1cca256c1e68f75252d065600b80590c7218d4163895b1f0a2eec2ee826480b3005c01380592251020e04d86c709e6018202cc195002e020c4608e770092016430181970776453419d92732001065e00b80591922181c30180272592098202cc0170106230473b8049032a2ffc02c83bf07760ef48a6819724f24ac20cbcbff086e178c54c89c880b32ffc00b8083118239dc0ca8615004e01641b5801717fe01248a680df032e20649588359287e0cec2b9405997fe0b1c197840d00b23db465f855300da06d490e4195802e009c89480170106121c27684df070a0d6c4608e77009245340ca8819282a0e8c1df83bd23aa418c8e780ed264a0f7c82144ed9bd62ffc34e936b144e17a2243c3850d3a181c6488fe704824b8499185d91c01119600b83918c06181c648826183a6200a0e4cc912351020e00b80272252020c00b82611922119424383e30722205494b81c925050e4600b82610c060e440418465090e0f8c03b8dcb06d5121e00b839104c2324430182c7090e20542a985550bae4ac411e81c906ea013c6a94487802e09843018391086e0ca4875900088cb005c1308c910722009c964931506d710dc2324261802e009c1c891e904c213b41c886150106005c013805917422c848f492cf07624e9a1acc5e91fa20ddc91f8243035e002c84784d30f3101662a9848710322ffc00b850f025e17841b5805906b214cc030844f047a07241b7826f211d016640c934318b20cd402c436b8aa64a8c1b5450f90322ffc00b85e91fa20ddc9d68243035e06d40058bd324b23db428780dd01fe404a276c391086e2ffc232c9c90d3e37c2206c437058e) (ReplayFast.packedGroup 6 0x5c04481832592042c4858a7f22521c6436486c70a1e109c27d911d007245f44c2435b8216005c044818325920acc15e8bf70a6a27cc3928532857b060c38c85350efa3f9ca0a812f203220643a885ec8307060c11cc8b51959042e044801717fe10cc085853d0a86455c11c8053225108e62a18bff002e1c641ac83911ac2394c1ad86cb089a45f2085c10b0112014c75d410b821602240298bff002e0acc27680ab8aa6005c94b803914ba02ac268410b81122ffc00b85e70266042c9608239223a49148ab42398472485c1c18dba8217179c099808900a62ffc00b8deb23520e0c71b80370072297403786f101574b8c2574053916a014a044c017021602ac2a683fb057a4b245fb8def0556151474180888a930b349224545802e02ac2a682bd25920aac0858def07f62fdc22b8089811211be485915723ee10e4278861920324fc41264457a592153415989f30833003400589fe857b005c05583fb0a9a042c3049177083212042bb857f0b62387c15582bc883318242a684190d46372c155441997ea18242a683df12b638a46e582cd223a08b48fb85cf0832143a1fdc54d17fe179c11682ab8d4a1a9c4ff422d9036256c16691f7259502ae00b82ab0156205c35286a700e204d49648bff1fa22fd2055c2ab00ee01d40858017045a1c9423b808b0a2a115c1fd92c908de004c0558ce5228111be9518def08dd0fee1fd84578556005c03b8075045a1c94045851508ee042c5ff854300e202ac8a0845509fa3e22116c2ab021608b489482bd802e151403b80750c122fd422b931510360b34167911d292e11f454c82bc8a8b3a0c1ef8bf6845b0aac2a1822d021644a22a1c07700ea154c54c85e2845b0aac5ff810b00e20e34726822c8a7b2ffc3df8deb1bee01c229ad2c9056627cc006800b00721342155c10b055644a2299c00d095d143e37886ed051e1f42276cdf70f82002a268d1ef12dd12be241896f0f8239a2243c8251b010aae00b82ab08cb1a8c21986091b961432219c01717fe143220ccbf5262a0f7c21c85d9181e103e3e883b685570aac1fdc3df02164e8a155c01717fe0d8c2078725055620642a9915707f6104e37781f5036a4ea48b3440f802e0d8c5ff8df11032154c241915707d20fee3e8823921550fa637a896f036a4ea21efc60922ee2fd43058bdf048213421e8c83b095e08c2155c81b0bc6179c155911c86c70f4440c922d0f02136c42983630bd10f4640d91f118221e0c42943cd9bfa2cda1c9cb59171e45e42b1434997be36e2155c42f026606f63788c3f0dd90146393848301560142085c0170d361c64085854d21e610dc40d82cf13fe47dc37886ed0a863e740f7851b09c21f42085c0170e32042c46392c90d360aac160881b0aa60e149bc8349089a06f21c2c7190d3614f40e5915686934de4226877d1a4a4782155c0170e3220dc62883410b8109de34d848304ee273a085c0170e321a6c085807500ee0d641c8834908ee45ec28a8393070a45045ff844d055645dc72943938d36414c0f592a4869301dc34d8349070a0d6a1c8c51b0a2e1bb21c2c60917ea45dc98a895b21710d6e5ff85e30aa6358492c43598dde147c37843498d362a3482992a317fe179c2f1812f09be4b1c041410b802e042c7fb87190d360d245fa809b262a112488e881a869309740978caf0d8e214c22691768217005c38c810b06b23fdc1a44359802e1c6434d860917ea4c544ad881b0136113c95e8f9c86931a6c5ff825d025e32bc36486c721364af413bcd610de109762f4895d09de4d12085c0170e321a6c546905317fe014490b87912135014624180370de1005e02c80170c6e014409883d5115621b4611879d200a009c12e85b7106a20e4398873d0e6e09dc29a87c30d1e1a5c3c98607021e068408584c284ef0f541e992651a620fec0069131001203b46c09325002a1d9c44a899a84c34994950425d802e016431b8051004e44a402c80170c6e014409883d507a20f4c80288ab10da1ee40e3804307da09dc28d85151992051c30186071922155413041c7868230ba0a3c5ed026a0d9c158881a81ff1cf41a48c6e81c302a4732835881530ccc6ec4059802e016431985ad00a2009c05488c11e3a3ed4112884b096502a600b80590c6601442a685ad0af23da401380e10582206c21980ff08ea336c054814713ba4174160881b1d3a40b4959414790362654a48887881ff005c3198051058215347b485ad1f4a253c3018607192217b485081351782071c01c40e18c6615342d685791ed222f48a4883901c2089407f86970a72431c6f840e18c6615347b49149129e17b445e85ad21e626dc8638fab0a721a5a02cc01700b203840a388c1067620f450a40e1802e0164070825d20ce1cdc94786351e723d1a12ec01701c2230402c85b725d20b0474783810676412c8e1883d08360b94886819f039f50fc1ba40e1802e01642db80e1117a33da070c017079a0f7c0e780e1247a22cc302835a81c30f341ef81cf00b2005c12e80e105260e14850879904c2098c81c4385802e01641c883cd07be073c12e8ba1173e47a439883a30b6e14ec22684c108b20e12070c7310582103c40a86a110f25194117813501c20e240e981ed20d90e1696b92d913aa36744128b4928021b721a8cad31736103459041cf802e0cbc1c2839306a2))) (q (ReplayFast.packedGroup 6 0xab4607837317ea0a1c8bb42ad802e068c2e985df21ae10e4153c4fd0ced0a2e45986051ac645dc1b0828789ae17aa142c3cd04e206f44598605085e358c1b085ea811300d401380171be220642a9854d0bba0224140807302fa0ddc78381b50fa2402a140c00b04860ddc0d882910e4a120c53442718cb647dc0de42479f0e0dda0dbc7c1048e1d8c13284e10071067631c93dd00120f320cac28505021bba055c28705161bba01ac027002e01dc94d851d0a421bb439380351036256c0db403580ee01d440c92a30bba07dc86c4027806a005c0ca86a30d361a9c3528815004e230465680ab00e236f47474027802e06543518815004e02ae055850c804f00d40138017032a1a6c35386a5102a01d403b8071026a4b245ff85ed07c6146c28b819d0e4e1b84893419d8de60be441b86871075065601a8017032a067438f88bd0f6a14e41c88811101209a464886950d1e17a42dd82a71f5506761568013001e005c01a8195033a009c1c29128839335045a0419d86b6137c3df8271254632442f14195806a005c159871f117a06740e48013059a30a4005813303d2153441a85b7032a120c37881b506ea0ddc0b786950c0642820e4c01705560aca0cec8bd0e3e1eac7908367039206742a6835c86cf09043bc875c86bb20d42db8482856700d415682b3004e44a401a8013001e009c1c280168567005c01a82b30e32009c89442b3802e00d401382ad06ba0d9c8948017004e0acc0d8816f0a9a004c007827721ba16dc51686c90d8e17540d6869109461bc21b3c249059a009c15981b102660dd40b7854d0026309c37686ef2286175424181ad199a16dc251869085670acc276435d86ce0ab601a80270113005c11682ac806b005c01a8c1d0112205435386a328de1432055c13501562ffa044c017006a1c7c044835d18520e0c03a835903ee06b492943838706005c01a871f06ba004c60e8089036204cc6f8854d077e120c89480ad04ba072c9958618877f0b3438f86f1035a06d41ba838b185a44a21b4c36916a10e0e1ae877700690da65c0858316c50d7600b803505571c7c1554349921618641268159207100d601a801702171a6c35193a2806b00d400b834902160d74116801706b206b4747435b89be0d6a1b3c2cd248a005a1aec10b069200d403b80750112005c1f181f7045a0d621adc7bf184d042e1a482cd1036042c02985d70479042e0448349002e0b3440d810b1c5200d403b807507460f8c0fb83590e321c941ab835b06d20d742eb81bf10a2214c417826d060e1e5c05b84f906ce1e74291845916962e8415e8f9126dd0d9e5d0931110b60d964ea896926dd0d6e11e85e886af146c28b8d66847b0b343048bf522ee08f41ba4349811200d495181a310363fb40384035802e00d440a86a3070610cc09a80aba8f6372a01ac035002e02ac116c719225102ae04480ab002600d400b81b1077e231c6f8854d106a0d24116850f0dde120c25281ad199a44a21a4c017036204cc166824906ea29bc93e804f0ec102ae00b82ad015637c42a9855522ad02ae01a83490aa615542a6806d01550d2600b87250e3200d40448357026604d41b483491bd62fdc5f34357802e1c9438c8035011217b42f384f109c22fdc30c927b02ae3ee4036834993fe12ba156c017055737c4114c5530aaa0f320d8c1bd00f6308c3774035802e11940448017034600d400982cd248a38a4085822d04521c94241896f0dea04cc0d842298112005c01a82cd248a042c11686ef00f604cc114422d85221f42114c017011200d416681b1836a0e341ba410b859a44e4114824910a60dd40978bde806b068c08581b11032154c94b803522ae00dc03690e70b4e0f8c41783068363068c085881b12b60d9c2f385ed0c1606c48ab842f081e0a4414686f483630d948738349227e01b483741a38aaa4e92085c3cd0aa6206c1ad83670c1617b41a4842f0a1d022600b80890e3e307496481a30a9a0aac4f485490215068e0448c1d2592005c38f850d034601d403b87b506b2022c376847d0a2201c416681eb036a394c1bb812f036222fc4088409106d06c638f81b11a221e5489441a9a4822e045b18b2715ea1f6c2b141a3983a4b2400b871f035222fc0d182cd1852002c099837118ba20dc1a3840b2225068e45f8c1d2592005c38f822d079a154c1ad890b034606f40068473055a1edc3ff41a9983a4b2400b871f0216004c1668c290826002c3d5813306e20ddc0d781b50de2120c0d4805d02b225720d4d0f506ae0d0406fc0df035205fa1abcb8d1855042e60e92c9002e1c7c1e6855306b6042c21783570bda1edc09786ef0c320a0427f84f710190f3601b80390de10d6e2f185e7026606f42178038845b4b2415985350f5639b40428a5d025e4a5c645410b802e1c7c3788405006d022600b808903064b241c1810b0a9a08b403a84810aee15fc2da90f301b508b600b810b0a9a152411642bd96f62e6c1e68b86845b005c044818302164b241c182bd06b615346f7846f045a179a1adc54d2592005c22b8bf70bc637ac3a58df713fd0af62a6818325921c6421b822d23ee179c15e850e8217005c044818325920e0c085835b07f644a2268c47d17a90fee03b890b0e320d641fd8a7f0d921b1c0d684fb049a3e5a1fdc7bf1bee327423e8a5c8707143400b435b86b6) (q (ReplayFast.packedGroup 6 0x40fc2ef8ad726b611642f045df99122c343e282730bbe126c87645e18d460d740f792090e522e2c6fe8b3a8bbf296c51082a320220c3c1d7837b29463b1c63045dd91b22f845b086a315e6158c1d2845918764d6c0eb8ef315ad0b7641082dc8b2b4d1c64d42dd8c8e2ecc0fa8c89169a0b7435186f70e220d745634207914e0f241c3859510a107d632581f50f76081c00b922711521c7c14682830bb3342437987ff095233822ebc8211681081e0fa82072461175657e840ba8c62d42149ca9f007e2afa0fad2712746005c3e480df0c9a192c32387190d3607d464e81b108164af48c18553065e1b1c04d88a110360a4c53f84008a570ca415f91bc891f40fc298852b1e1e118424742dd8f92193432586470c36208494e8b41162a2bf434d81f505ba4a5c7138ae326e20c4c41589b917c2236417889230ac5123e25b867283eb1a6c6b7871b03ea06f494b847324250a1659c848f0509174e25a8b4c8b9f32bc92e459597ea174c607457596f22d145988eed16ad15be0398077242a1a8c0d845358a6a17b22b6cb8916ee2ac45679287148a2c722a4c04f22b5151602e805b14b21e6c27093608a871cd48cc453d87ae47fa29ac517085e07a226bd49502ea21d209bc05d09ae01b409b40f1831a0c4407845338d36206a28ed2851fb2456a13fc27f0dd114460e986c889db37147ae4305864e0c1225ec049021912de0c38c30859b257c447941e84870b34005824324ca0dba257c33d22b10d5e3238077090210248f3835681071a6c1c889310d8e0a4c041446f8d7e043a232c64b0c9a02120cec6a50339115e1df929e88672e0457a8b6315b22c3c55d82a30d1610b66788fa68827522c551440f847e13940f4805d1d99102e325864d06b510161c2886d10de19341ed828d080a06c21c4c2c111c60e2412f837488131f1ca3943bb974a0eec59144058de61a9436d43fb8f6630821f4c3d723050d5e78c8a9906ae50421e9cfd313dd0f461648c0c877f192c326800c877b527c88443bb956e2bc45be8b5f1616517475c43b7984221bc32683da870b192c68d438390e24f3420a43779b7e2f6a1b9c58f0e063a921b3c46306cd068e38f81a286cf43340f0905e86c322b4326907e86bb1f04841435b890606f2199c1f1066633446e94349916620d21a2d2cf18d620945938b630d162aea197c391085e06f2153c017054e043a17dd19f22510be68e38a56850f2bfc57e8add142e2a8a130c3451629091e3e08762806f00e401b806f079a1bcc35187d0830717b42f1814d0979037e00b8053030601d432683d50266395c802921502622284964824700261a9c166924506e20ddc2a681b5071643d406f82ad090608b4378424782660f5403982c1048d060e029801703061c7c45493b31f76068e3d991668307060c0298017115a0f04802918327da18b43258e888307014c00b81830346186c323864b04c21c9c38c872505ba0a1c16780091b7a0f4c6449183105e0b9c05782fa85bb004c00584830f9229a2143c0530346005c3258287001a0af60358039051730ec4e4426180a6068c32580170516098400483d32306099445080ab05671a6c89442ad86822952155c33f07a10a2e35382cd001649943e4841284c3014c0d1864b002e0984143d29700de1a946f84261801a14341e641a38306014c00b8281050e068c38c828b04c2002a0d2d30703490a2e00b871903060a1c2868183050e005c0298281051600348ec80848517014c00b87c7254601c42688d431bdd0a1e00b80530502003c2aa813517fe00242f687c709be134c6a1834885030f4c7fc41a3802e068c353805300161f1c1ac839110ea022c0d6828124b2051a140c1a30016005c02982618f8e08f66a19128836f2d142ca8b4c8347014c00b850d079a06740d88ff9001906763e3847d0dd9060e029801722ea22ac31b81311a360f4c130410b8aea15b405182dd1075040634d881508f216c4216857b107604040234053802e042c01a801700a61c7c6224053804e014c01a817d02662f72029c035004e005c0298df10aa615542a681831d360d6c32d41838bba206400b88c1030632b438c8e8f070244341ba41838c6a06c40de84ed0c6a06dc0ce4053806a009c00b81a30306014c1dd83bd0ba64b049ef823d0a3a0edc04441a3802e08b4013801701124b040d880ab0346206492b41a3802e152400b8027011206c496080ab04ca06540de8035007209c421788c10346105c33f8834834700d48be8603278a17aa01ac027002e00d438f8c1d0112068c00982cd1852002c324813302fa39bc1bb81b50de2120c85080ad225106a61b481a88347005c155803481ef158c57240898a3a14843764035804e005c01a81a30112004c16692451c521774140807302fa3c1c3e8841320120fa2044c0170112068c01380f70aa615348ab832f1d3503de00b8089034600d4013861b12b603dc0398639026605f40369311055a1f4414583b70e321c9422c828717410ab61ef8cca851702244ad8027006a03dc32486392622005c0d1806d00e6186c3e8850f0dde1164239842f03f63be448b90530bde0a1c5b28b83174e3bec59f4287896e275471e82bd16950a162b18b5e81ef005c40d81a3004e0a14143832f0b4e196c41680f6850f005c01381a310360a148ab92c10516196c8fb900327e2) (ReplayFast.packedGroup 6 0x2f0209ac12f225104ce00481e91e32002409b84e4825f031c00b80ab1142350c4388d1b0f7a04bc0ba81330e321a6c7a6833104ba013c17741338156031c00b8d430f7a4e8a097c0c7002e02ac6a187bd1142346c096904881ab23c42b340c7a46204cc09780c7025a02ac09a80d5145e4a72099cb9d018f031c91840cb8d361c5c37640c78266031c2a680ab253a032c0a3913510da057426f869d1f19057605580c702664a7406581470a9a0f4403a812d02ba321c8f984d309ba50420aec0ab018e04cc94e80cb028e4be411280d50a9a0f447cd84750a2e11ec2b8815d0bc6398475f83270049089603a854d09020d5c2698c86828f153468a82c70a360c12065d29d25f204cc06380ab019644d471d8e2a81974a7409980c7015601d42a68437028e31a42bb80cb057a16cc89e8a610c2e2ffc5fa86090711032e06380ab0a9a04cc94e814718d204b421b8425044a032c1588df0887f2c7c59a907515a1051e2a6851f0a2e051c715442589021f1c90742258b8a089220cc43b0ab90d8e2d08aa90b322aba0aec5c50e8104ce91880ab025a031c937815d06c604ca1efccfd16f10e3e36a8b4886c702ac09680c724de05742a68193242a1a8c2ed9274856715340bc81750a6a31a2132c2c31c51064e004841882bb15348f8878304820e3c81c8be702ba38dc4ff415d87aa499400689fe818f49c409780ab018e00640969231026b1a8c90a87bd169e209c0c98b8a818f48c493880c7253a1a743bd8e86818f175c93880ab025e04b40638133010b48543de86a307b20212063d271025e031c3de813399024a72063c821015649c409a94a5025a04bc1ed8ffb056613340ae85db074651c45d98a0114f22d1458a8afd15c60c4c13280d509162d245de882b137626e45f084ab05e651e40f381e5018a031c54e86211812109421d921902650ace93e94a10bd90996351929d03271deca3a846f251104d6055887482672d1c24d843f165504be938812d01560d8c09984ed0f86137c61392a3254e17b4485812f026a01841ef89d0826709947ae819307aa04cc15943df8d5248821b1d23124e2208429542658f8615bc436413382663c1c1b1806d0eaa09921b1c3df06c515be26f8c2725464a9c8f8884504821d7a295c12d015614ac3e18c41234a064c0998f070b4e01b45ff8e7f1c860f7a295c0ab025a0acc43a886d234a137c61392a3254e17b44228c4288b70f648fe800914f9103e0578cee8373229c0dc4401969a116c60583d923490ffe0e88e7320b50c1640d85ed026a0ac2159c3d510e900c615f8030851707c49044031819a0c12016c031005a159c523428187fe2baa11ec18d154d06c661883f681e303c4554412d815604b400b80df1ff21f241448c211a8621b411e854d03621a8c2b7927b0ec61c644168bf709e61e6c2bc85e700b63b320d8c12d015608f42a6801700e61f2406f8ff9051a10044368d4300ee103c2bc882d056606c211ec077025a005c3e480ab1ff20a3403980df08020a2c11e412da4620a040968b610a561f14715929d0d3a1dec93d452b825a2e7215ec011057904b6096923089831a6c7f5412d8a5602ac93785dd01aa04b494e449b9a6a37d424d8fc709811776055926f0f8a3fe435182890eba16563bd929c8a8b2c0c57483a5163514ae644926e857b11c489e4281850248c211dc313177d04b603980770f8a1a743bd8e4f26aa08ec8ee812d252e249a140c2bd0502157c2958821003114ae6448b9d10420af615e8281015603549ba8a2f1695126e6fa9206857b32245a5428180ee157c3e480ab1ff20a34039828108020af2040c081186223b41bd83f08803004435286f507af154c2178f18857b4a74145c69b230902ae325864d01560efc0358009001600e415e828b002d0da638c869b03790af6055895f0c96193441091a4854f30ec82441f58012002c15e40ab8c8e07d4055801703e618b445083d708020a9c41283688803005c0f9862d1142489c35187c519121934325864703f23ddc37787190e4a20bc2418f85237a1384a07854526d23f0c20042a787ae20940fa80ab002e0b740f9862d114222b491386a30f8a3224323861b174a2d8c5938b0f15ea2b641d2830f054610cc15384590ac625e46fc88e105e20bcc1fb81d7016e060437782ad068220b48dc42a7802e1a8c3e2864d0c9629a40de9297054e37cc526896e87af02ac00b852b0156005c0fa81f30c5a22b458a9227169a0b7456382a319122bf44508b5106fe1a8c3e2864b0c8e2b8c2ea8f73046a1d8c91c84e1193a519424142dd8d461c9c1ae41f3802e1a8c3e2864d0c96191c1468289036230ec3b187251ecd02ae0fa80ab294a48c2055c0ab2461031e5a08bbd018e2bf2055c1f502d207d464486470156006441081f284e71dec242846f0d9907ce0fa8c890c8e02ac00c8bb316922ef40f9869d176107ce30d82730c8e2d046448afd018e36dc24d83d70f8a191ca5182bf0b2a3e145dd81f3143d031e58a8a7914022b8c9b88313105626e45f088d905e20bcc0f280c5018e2a742b140ab83ea02ac91881698f8a228c0b440aba46207d435187c505ba2e8c2ee86f706ba02ac56b875d0ef6396a2eec2dd0c8e2e8c0fa8b2516fe1a8c5d985dd03f20f5c2ca45dd969e191c6448b0d0d461f1430d8af30bba261c4d6894112b2)))) (q (q (ReplayFast.packedGroup 6 0x2d3a219cb7d16f236cc5c14425968e2da42f88b76881320642a78d6105c510167178b73170217c45a843fb84a22cc42cf8aae87b312c402443d18e4e20da1e0c6f7192616f466e43bf9ae237046c243bb872213921dbc4fb0c250e4e81e8969103e0e4a1d3c473089213121c4c061195e381a1c3c817103210e21c2c8a7079610521b0c0af199d0d6e5a88b6316e617c44b14357968216345a143318a9e15ea18cc6550032196a182c4ff0c25059600c8164846346aca40806083df07bc154823085df074494e42cda356482c030429985320e9c7d342bd8d361c6c36342b19162000a0e2c30f03c230646d44145839607041f3865f00762e6437b87310e561b0459f8ba7262214c41518b53028a0ac416391e3038a19b433a861b031a2af415e85b51e22246457b830f202d07163958ba705460f9c32f93110e622cfc37b898b131a24746ff821320ea2af43ce8ec30b6a07143ad85770af6146478642c78cbe2d947688f36857b0f9c32f9311174e478c2da8b530562369c30d85771e2211648aa8af685670a8c389889f0cbe1a6c38c8ccd0d8e07043b28d59135e26d448e8dcd0426369c55e88ef1da109c601d869b0e32333408281cb0452206c6f98e2723663e7421784d10bc6245c13842b196a6197c2f785f116ea0f1442988c900761a6c38c86c903960b54114881a80ff25b463d89ed1312128403f8674851b0e5c45a884e84bb22cc427884d048718347ec4145967e2d4c2c0859d0b3e165c5d58abd17060d0463e404195ee2ca455e8311031a030432f8a9b14c628a497f8ba72622090c0298b110d16174401f8929125e24ac05286210c4a265c48488f11b9a251407a8567053a465c1f988fb179e2b6c1bc814511d20cfc040804105d613ac24b8493038207443598b8e8487014c13e422d8cbe157c5ba8ed10bea3722103cb290cbe157c06f8b5308aa2dd476885f11b9221dc9ea93110f0a000a0f9c69d0ef63cec0e2851f0dc61f4c4a79368838b1a743ad875d085e253c91f86cd035e47dc2a89212837700643b181bb1d6e43ec03b8073231504ce34e8fe70d9a074c0e5911709e20182098d1f70afd04be95692a8818f006432284790a1d026e19e89a0810b2c5444a8b4c803304c404280190c6e22ac00b8385018e45d404d812f209104c604280190c6e22ac00b8385018e45d406f83611a0e04cc004800b06d22064838905906760be204dc085002e006445583850c6e031c1fd80df22ea4abc0988ffb038a026c00c808501be18dc9579128838b0064042801701be18dc957822c8137314434d808304ba16dc2f686031922154c227809a810b021493890ed246106e600692b8833b1f14a5341698e3a37ea0a3cedd005d04ce00c8637001a002c0994135a34a22bc58a40c78f9221b2055c69b2425021600c88a5246100660428877003202ac00b862d0f7a1a8c43681f308c902ae0638019010a21dc055888d026a514a055c019010a21dc39d864b0c9a3d0c05540c7a4620064042873b294a05a497b4019810a21dc00c854d0c8e21b443882910566064c89a8fbb01be0f0497b4019810a21dc00c80c7002e0e140a3819d0c9a0d841fd8f82833b0024006800b283e068c9dd8d80828f21dc83d91830f920a341418f830e3e176209ac0850c96193416640c7a46200660428877018e04bc00c8017070a0fa40d18009001a002ca0f8015113e48ac073412f8c9a271a096c7bb28c1031e04288770032005c1c280c706c241f482440c7810a21dc00c8017070a031c096871f20f20fec3d984050c9a0edc437807b0506338425486f2825b4fdc04241298b023b7c77c401982523304094812d025e031c00c412f810a21dc1c28e1920fa21c418c8218825b04a466080c7025204b400cc0190b7e0212096c64d0c96021483e83bf1eba0024005941f1132330400a4129964202145bd889d1739031e06381b9070e192c32682070486115a063c0df010a21dc53392f681573d748e9941e810b02ac09680c7002e037c09492150f7a1a8c2ed8135193a051c042812f0a9a484a0a3c01708ee0672097c0c7002e04a43de80ab10da22b4097814721fa2c520a3c0c7026a005c09487bd193a037c05592150bb60ac424181c510da22b41fd812f28ca0eec2ea8825028d09de41285d4838b031c00b81290f7a04d406f80ab242a176c096886d115a0f6c35187190dde07ac03682291be504a605580c7002e0fec09780df026a1c6434d8083038a153440d85e30bda04a47b041c5818e005c09a871901560fec34d812d04ee07147c290550f8e0af409483d9045207dc87a41c5825e4b54063801701560fec09a871904ee04b415882bd02521a6c11481c50eca072c36441c58156031c00b812d026a09dc15882bd06c22c840638017025e02ac1fd81350e3209dc09682b1057a04a440c869b0452071406f8055104a2e94156814680ab2d4457e8ae3169a2b1c1bf8a7700aa210a0e2c69b03d607142a186c9037e13f41318798857b1a6c38c808b184a0da213bc1350156031c00b83fb04ee067600b869b0e3206741ac82b1139e3e146b04277818e005c09a869b0e3204b411281290aa6155413b4129818e005c09781350e32020c34d80ab0bc617b44858a7f0252246c03042b181be005c1c288ad08110896006835a82bb1c9c6b44147961e4d242194137a602) (q (ReplayFast.packedGroup 6 0x34ca1b7c8150aa608a40fb8ee686db295c04882f883ff0afc1948ea1190a43d465981f703fe004474b4345a7b62bd2116cbad248208b213ecbad0bfa2d4a116cbf30cd5049637687fb099103d63528124800300f40c68905125638f407a9173093e3cac78980b9083e0002092c427204103c62f780f1024a4bfc45890e3045909de58a8ae315522d4c57e9191168508b65a585f116d903c607885ef024a22c48718b7a844b209c5b4421b95762c9c57a8b51175a2dcc0c6859b0c3e373c87442078bfa086c55441a796b2209c5a041918be237220c4c03f15c6063401f8af715ce222c5f885f11b9d049e6a49128824b009c89440f786ea0dbc0ba906e81e3009c077cc83225100d65718b4116a60aec5a18663188e00d206cc27d094e4d6201ac85b10c618ac24140278e3e1a6c013801303963ca401a80cb0fea20d406c85b7139d036601a80cb0f661c7c013909f06521a6c00981cb1e521fd407b88350b021e143b9879d0f0e0eec6168341061a0b0c98086cb21aa311425893d501b20494052943f01de03c430d85e91da503c67f189d5120a25a4130882515c603c45a040efa7aa2bd4897924101de21aa092c2e911c60de42ea846513b62384412838a81ef2f944e7403588b203dc45e803481ef1a6c38f802703961b2c0098835094a273a01ac02703963ca43c387850e3e427c1a083290d3630b41618c290026311443b88a90fea13040da89bd0d361b2c21d89cf22f603640c49237024a00d44718127080a3b44052836d074621744ea89d9133224144b48dcd0aba03dc13080f109c904962ea88cb068a24ac4ea882524823aa206cd237175a2e0c57b8b65157a081c13b40278d361c7c092801109be22f40138cdd06520afc19980d9193a130482a847f084e11f40fc85c100921b1c11281910f29036626f88bd024a1fd406c4027824a126c23f81250936109c6f684df0d361c7c36387f5098207ec03981d70f2a333445888a908b213ac45e86af188a1b441eb8fa9061a0d0416d82df1d42069c1168027095209dc57a847716c508b677c8611256e056c08c822c89371a6c38f80cb0942125a1ebc4df117a1c7c09284eb0b8220c477c88a9116221dc008869b188a37b4363849700921e543c387f5016643ac26081fb00e63a84071810d03020f5c2028ed1093619bc4c38c711d524ada275c44908e637b424b44e595562d5c6d68b1689bf1a6c092871f1ad2443c24b8431106e109c66684d385a6206a116c22d09a62b9c5658b19165e2ab41d88ec489a718ac2b1897112f225a449d8df913aa172c26984df15c617e457a44df876219ac17b887f1e49134e59385f9162912a659f91b515ee2d9455e827d1d89120e5b1887f162d11de59e8abb15b24c9c762422d8ea62d8a0d4c4a705e1049634d871f079a0b1486a84d3045a443c41a8497035216dc2528ee3024906a68e0848309be07ec1ac41258e3e1a6c1e682c521aa08b4887849708b220dc18688350b0203ac2698ecf188a17040568061094a11dc2548e81199a0b6c26f800903f6477c0928c5f0f3a06a426880b702f2387c95b92cf146227544958ee9119506a69ea8555083a06a226fc19519c1125e34d901f019508b6269869b0e3e0f3416290d51d9e311445888bd1036025c04e822d0f2a0184363844d09ea125c24987b50f6e120c5394497858a337419485c105ca12f47a883a0845b22f4458871f0d360f34162881b0aaa101426988a91da2027404b887721aa311402e822d01961bc425884dd0f3a1edc3fa81fb0d8e0ca47a88cb310e6113c17283a328ca0de495b885f13b2276c6e688e10cde0e2c4128b15031a2aa21c5cabb15b22c9ca028b0e845b22f4458871f0d360f34162881b0aaa184426988a90142027404b887721aa311422c849709be1bac25e81a7246e056c1c5822d05ce0ca40d444bd86820ab40d284bc845b184434d81a7246e056c16d8ca50b82022c0fc81a98baa06a45d68b2917062bdc5b2822d157906a641281a8892f116445e88b10e3e1a6c1e682c51036155420284d311523b44050809d012e21dc86a807500e6120ca329237092e07ec66e83291966129417283a3057a0de43b292b710ba27544e989691396158c4218b62892f22f4a3292371162101430888a91da221dc34d871f188a1bbc61e87f51e521b1c25284971f520b6c0ad8181259e19bc4c5898712d231c4130866b256d137e37783590f6e002226ec0cb0f6a0da2269c71f0d360f342a88df286db0e2c1b644d1858a049444844c590b627544ec89991b9a157458a8b431552063454740d98d361c7c36387b70f6a37ec76784270892112c00686f1009201840fd8cdd06520afc98384d1098a28f406c817d1965134606684d089632d5c2588ae9065235240c44191819a0644268c0b30219131622485c08963032c3d98b830e3e1a6c2508acd188a2c6c37881d70f6e1e7417683b1061e07ec0e5909f1e520d043c28aaf27aa03047cf885a8943323c3fa8dfa89371a6c38f84270d8e1e140c44497906a22f43d58b7a89271bbc406819503f5122e574861f15cd120606d847b82f615da232cd8526b2216a230c33f1071115e060858f07dd11563c18d0a880f365c2038f088873256446c8bc4852f074c030418f88ba11845e841618a62050c339816100ca063c48a88ed0ed60a5c3f84437a116) (ReplayFast.packedGroup 6 0x31c48f5861b1d4d0bde264800b0012003450583bd05ee25f21dec1a30b5a507c005800d0012282c00b8a810be205c483180ed068616d482185b1239e027c00a8115062a12840738c4b077913261eb834302e2418c0d185ad283e16d482185b1239e002c00680091416027c00a8115099203b400b8a810be2150c9928315094213740734543801600340048a0b07ae027c01989e709bb059c24343d78346002c004800d106620c426483d71ad225f2264c0090016003404f803900d600dc37987bd23e90f5e19d80e7061a0d0c0d185ad283e16d482185b1239e002c00680091416027c00a811501da005c86484a0877b333c4f0434380160034004809f002a068c2d6941f1126278444f8ccf01cd0bde399941a8347002c00680091cca01ac0d182f70371068e005800d0012068c505834310710bde005800d0012068c50582f70687228424342f7867e0c34176800b001a00249928c4b13c20bdc073800b0012003404f8015054600e4732857d034618f4a0f889f1d6615345408a0b0be2186c08a8db520860634337899311c2465c1fc83a3077a0de46638d0110a10bde7e581a3801a00240058eb30a9a00e4732857d0cb2068c81480e683470034004800b1cca01ac0dc81a3001a00240058eb30a9a00e4732857d0cb2282c1a48486834747ac004800b001a027c00a8c07007239942be861b224227546ce86f7034644c438c873301da36a499241a3801a00240058a12813f15640b8906323aa002c0068009007200cc2a191cf06860c641eb80e70aaa4c94187941f022a282c26485bd2086030451191eb0032068c54080ed0be2187422b81e11b9225e444b8df913c2027c17b44c9801600340048a0b007200cc2a191cf0686507c39b83d701ce05c483181151af6132426e8525002e343454091eb0be2222c46790e88aab150c8e78737001600340048039006601ac2ac91d50aaa410c2de8d7501fe201c26445598a86473c39b800b001a002401c8033068639940358c350b62005c2be8d0d0cb11556005800d0012282c01c80330a86473c1a1941f07ae039c0b89063144642548f545538c3a37222a1c00d00160024505941b091a002c0068009141600e426e83d70e5600cc0b8900d090e1cac4588785099e113c27a805f1c65133e367883705b6213a1ebc00d001600246678d81188a1cac91143438b6e0d0a0dccc3d13d5067e495894507ed045624f8581001600340048039006639940358a0b037247542c185850b12507c8e79043068600541eb81150302067c55a8e75055a039c8318017038e4c941518a8123d60c3c3158889076219ac77a83f687af002c004800d093e282c0dc91d50b12150a1a3c62b1b490d0e39b8fd48373127c2c0800d001600241eb8877107206e4a0f84cf0b360054821889f068e039a0dcc49f001a1604004800b07ae21dc41a93910c7606e48e787370e62005496f88890686039a0dcc0090016160400693910c76127c1eb8877107220d42cf9043068e039c444855303710f5e00680090016127c1eb81b9099e30e42a9c72b2835133e00685810012002c24f8eb30a9a4e44a0f86590b2e22a45f291ce87af127c26783d7283e166c2a143d78b02127c1eb902701cd0f5e24f84cf07ae473c2cf85438682410a1ebc00d0b020024005849f1d6615349c8863b180e18f43eb861b1cca29ac01c803300d630d407687d310b2275c6ff8543106a1cc439e92df264a343c206876507ad150e41786810991133e2c0849f1072133c4598486899f00342c080090016127c759854d272200cc732941f0cb2166c7228f8f2085127e006800b25b90f5e3ad90488483016c120913e868b039ca0f89e106870e64824427da7aa2e04202821a845b4f5411642278b5633d2103c343082a106c1e383cb044e038c08640f193de145426440018da24d7413e8e3d120a157c1a293d50e3203c447788c71e7a05749268251000234fc2988b5107ae2aec56c85591ef5000612885fd1402290c58a8b4d040e1ac45548949031a174c5638dcd1eae1c4c000446d857e4562182d101051a35cc182443d8be236d479e825102ba1f5c64986d10abe209c5998b8f15622b3c29888870c3e00f478a898b131238f449d8f2b093e1724220843d0a0e11b426789528a6b0afc19d90f5192a07dc1b6447b857e0b0c69491f708f514ae1a082bf1b2e3c240b781a48a3f1a6c64e912b0de1145e40b90a111c61f2c1ba81ed0e9e47ea164cbc708fe07c438e869b06b20a2c68e83cd0592348c6898a3a89db0e5c3c288b9109d13ae27d93010c25137e27684eb09be16245638b491e462d3226fcab309be2a7a276cac916b63c8c5af44eb9bc60a4c55984df9e462ada260caf716ca2d4c55e8b291622162401f41a1a16601d4289868f0d2e054c0d044b19b62425c79944a9967e16945d38b9915b60c6c25085f116a5129e02781590d521b3427d84291786018211dc23b0b4620aa252cf0113b110e65708aa115d2169455f8d17094217c4571437388720dca250c2a30e0214c401e818d0cea262c4c6891d1c7a37fc6c7849f0da63c3a24dc62b1bcd049e013812689072eb430f8b7285ff0bfc590422d845a2aea23bc3a31219107e58d8ae9155e1a2c581422d964e08b457a43d795762b645c08b271ab62cf21c5cb1b159a0e2c55743bb955a2c64565838b8636))) (q (q (ReplayFast.packedGroup 6 0x29f445988a1116a05c47688877030a033488680a9049a1aa45ef943509b21d6c3ce81b9121a0e8c43041b9a2d600c409c41a385820e348558375079e04e2066c2c1071a0d0417280af0166037c17190b50e7e072c0e98caf14fa442c34f844b09e21b1c38c8025019a04e4486906b074641343ad418586820e3406f88b3116a0b0417182e5015e05c44508ed1116221dc05980a513aa27644cc89691b9a061485a94650e7e072c657887314fa442c34f844b0bde1b1c38c8575150600942ae80b7050a15946d38b2c830b22cc0c2822a832f209c5a24185916248d41a0838d01be22cc45a82c105c60b94057817111423b440c28163032708945a1418585820e341a082e50166037c2f7910b17be2db4160838d06820b9405981850bde17c48858bdf1695061630f82c1071a0d0417280af01660b8c06f8161116a22cc43b81630cd6061428583a3206a42ac663893b221a04e44c49165006236845704185830a064c0b881a68327187c41393c082e323bc2da834102e106161a08b4115c616d447781718a56076c068822307b210242bd416393b237344e9893b05820e341a082e501660b8c45888a1116a22cc43b85cb02320dd40f6890d221a06bc12f824d286a018427d84f702e219b429881850b7a058a0c2c5d3104e2cca0b8c3410b02058c77c88ef042e088c0ed948707c5058e022910282c322d41574143a2fe42aa08ac51313dd03b6160838d109e21446268caf0f22053498081cb0839039e450833b051a0e5c7e5910101ce018c51c85b70e85039e1cb828d067622848d1809f995e01ae360932080c7018c20a887102a63b02031c3cb07923a7c20d8269056d01460758c5b1566465c58f4037915a36346d79081007100ce1098f411e5500a60c685a50ce9005647785b50a56076c068821d07b215f2006c3171ddd002e24f8009801a002c004809f002a00a401b803323d500de028803701da00a443b800b0012003404f80151ad200e4381932480a31bdc01cc019006e00a443b800b0012003404f80151cca2ad401c80e7113e2254a0f89e104ba3d9473387cf10de0f6c4c782c122da214201cce65156a418c0c991d5006e03b4014887700160024006809f002a04547e58ccf1b02224ca0f90590b6e410c50591cf0182018c23193250ace078454889750fc23daa01bc037034647aa01bc00b001a0024014809f002a00ce443888910f60d12014c00b00120034014941f006627848248a1f04b900ce02891eb006e039c7328ab520c60ec40058009001a027c00a8039107e00cc992830f1516050c28f806a82872a2c7328ab520c600dc073883f00664c9402891eb0762064c8ea800b0012003404f80150dee1c6439880ed20ee473a019c037013e0034005800900660cfc4f38733256501ae0cb80ec80a300a4a0f80510b6e473c2dd9043001600340048a0b0326475445580391cca01ac55a906300c64c941b382a701d9018e7328ab500160024006803302ba0fb4a0d40518052507c455800d00160024028846112f901460058009001a399403581b903264754014941f11560144060891f208501460d180ed03c200dc073830f00160024006809f002a1c0c0c991d5054600a4a0f88ab022a014447885650c360bd4496892b1bfe2514438886d07461e741fb87ef03023eba028c1e1061e43fa025c6630c563bda01bc00b001a0024014941f141641241cc8486805300dc01491cf0cbe027c005800d001200e4019805113de012c65180e680a300a48e7800d001600243988a1a809700dc00c8a81001600340048029239e282c2f885bd2086064c8ea861d022a39940358dc9037100de01491cf00160024006809f002a47ac01b80ed0f3e064c32f91eb0012002c006809f0052473c01b80ed23aa188c08a80390066012c42c86f713aa27bc4b485bd02e2410c6be9062806f1c9401b404b832647548f5862310b227546ce819323aa3b74311800b0012003408a893f0096399403588591e9e27544b485650dae30240dc4029832647540058009001a027c00a802901da1c0402891eb0f3e4ed2028c00b0012003404f8015005203b438085310326197c18c91d5022a0064540861d178a25d44b48dff131619b42f78a6513c222846a1884d0f3a517a014c00b001200342468193005225f428680508053002c004800d007201ac01482a723d500a6031803d00160024006809f002a00e41b489810e1214c40c991d5022a24fc02580290c46301c0b081631e56110c6ae89d713b237fc6e682590fde050c339829b0309058e31187090a6225644f68e3d18e226344d788610286096479387ef0fd223b40b141618c5e2564293406380160034004809f002a00e41b489810e1214c40c991d5022a24fc02581a323d6188c603816100c618bc22f8987135a256429681431eae41d412c8ed482c3064c8ea862302c1068e00681f482c3002c0068009034600e41b4809f002a301c42c800b0012003404f801513021c24298819323aa045449f804b005227544eb89d912d237fc6e6907504b23c9c3f481430cda05847ff88d70cc6260c30041a380160024006803906d2506a0c9c00b0012003404f8015022a00e40358a0b034616c42da85ad239e410ca0f853102e2418c1a183d709921bdc17b83690e4e2604992844505f23cac82488190582256461d819312f6) (ReplayFast.packedGroup 6 0x28465782e522160ca441788310bde184c27b84fb0996265493f8b4b0f622e6c4ea89d912d237348838574813302a41c682c10e7e011c0908009001e033445985511036265409b812b0132024c65782e500f2442c41788310d7a184c27b84cb0c7d04de160838d06ea107402d80e0803f048400480cd1162228445a88b310ee02a4160838d003e154440d81370d36265458f8ab317322d245bc8b6b25ae06342cd85f10c3e19bc4c48987127631c42e58861023211da09bc01f058200242a8881b0242003c06688b301520e34046943f01620dd4070841d0d464f8a070c05f04c6184c885408d8242002400780cd11660b041c68a2b00be016c309851c803f007c5ad81a701522aac06688b5162e04845aa88b116be22cc5ab88a11da2002443b82c1071a1cfc34d8ac9246e2d046f985f101421394486899307464a0200fc0cd116622840908ed1001222d443b80a905820e340708137003e2c6458f869b1be6028404b890d05ca0e8c194850b188e098200fc38d058202a400480e1001e007c17182e503a650fc04b89950839007e1c682c10152033445988b5114200240908ed101c204dc39f808d0022003c4588877069a0ca441781b3003e147c1d180ab0142331a09bc87717062dd45948abd1732163c34d8df316a6025c2f882e51b920ca457b40e1819a22cc4508121001222c4054838d02c203dc1d180e1273d048606688a100a503de004800f05820e346638093201e28aa070ced1011a21dc160834d003e0ca41728a9503ae038200fd237003e2d9c5578ae91c96142a00fc01f155a2d0c5118ae681c30b0491b80e116ce2abc5be8b7716f2142c4ea891d12d215946be80b715d20ca48d682e3159a0704151870b0636082a070c2c1069a007c5568b4316d6288c5738329060246b417182e5221a073a00fc50b13aa274c4ec89db12d224ec6e688e10ac6159405b801f15522d3415d8b49232e2b8c8d68ac6803f40fc2f88f3f08a6172c2e4866f0a0a0484211818d121e2adc4aa904508d5002606688b1114222d4459887701520b041c681372216037c0d1816101ee0b8c17280b5287e35cc1ba81ed121a1d3c3a682490ea244341d1800902860f3c070895b0a9e10c454a86530a46075c10b81f10a4a06145cc8b6b1692007c0c88b78830b3b440c2939f04262dbc5be8b4d0323064428542138f3e1c344308b4716ee2da40c8c9d91b9a3cfa0c2cb5f16ca1c345ac414381be21dc1f18e6f02f2050c416881b0a9e10c47388190828706140a18191834e040e0d98ed1246e084c0818af716a62dd40c88abc8207040c0fa4213955e2ba4725843283eb2d0c5a68ae305761e7c02541038206288c18441b3956606cc5cc41438a9e15e207bc0cd0346037c09b910b1162228445a88b310ee02a4160838d061a0cfc1949097105e20c407b82e917820294a1f805d00b635cc1ba81ed0a2e1d3412481fb10361bbc004854f08563f740a1927e83672d6c5a48aed14462de20a1ced1206248dc4ea890512d2516c4138a8281ef0b041c6826d221a0754855837501ee050c00981b302ea01746b983e30ec601dc27141a3819a0b041c681f505ca20c40d141f5826e442c3c8877b071a0b0439f80df0eca033445888a1116a22cc43b80a9014a50fc1ba81ed121a10741d180130d4249cc0e581b5065220bc36583e3139e303421d81790aae30d40d78ba103734b5c42d89d71bfe0d420d7cab317322dac5a48b7925ae166c2f884c4834702a41c682c10e7e011c09b910b0ef6037c06688b1114222d4459887705ca01e4194882f03961b1435d80091036153c2188ed10a3e131c71f8b9117424b5c3d889d51b3a2cdc5ed8b5c82c72acc5c98b79182e2cd209bc0cd114202a4160838d108a014c8b68137035e097c004816302ae0514172869f105e05c66c586c682c7002405a806105ca28ac27d882f293903360b180df0199058e1c6884f10a213fc07682c1001e051473580611f9a024c896414580b6055c51540cd871a213c42884ff01da0b048b6826300c204dc0ab81af145502a6160838d06820b8c17280df016602bc0a1825f00c202a442784ff10a102a6160838d06820b9405782e301be02cc0a181af0012097c0308877116622d445080a9019a0514768817100e609345ef84d90d521d6c3ce885905820e341a082e50166037c057814305c606bc12f88b5114202a40b88073049a2f7c00486a900c2442c27d8075116213643ad87d3030a20b436388b304560b041c6834105ca02cc06f80af02860b8c0d7825f116a2284054817100e609345ef80090d52018488584fb00ea22c426c875b0fa6061441686c70bde22cc0a28ed10326058c91a4185a06e32948864171858204e40f683e312190026038806f00da00220a2c2c106820b9405780b301be16d40a2807100da19649c841458582153c40d8a6b0d52033c09c841c82870b041c68142819b22841c68b530582033445a88a1165222cc5c182c1071a0d0417280af0166037c1718ba115b62f7c885916d0c2613ec0d7910d139a1a7c3638719028902a645888a1116a22cc160838d06820b9405780b301be0b8c17681a3035e097c53e806101522d4c5c18b7516522e9c2f880cd221a2b6c657869f08963bac36382b30289033639f8bec81530b041c6834105ca02cc17180df015e068c12f8061035e)) (q (ReplayFast.packedGroup 6 0x1ce42af882716862d3458a82af8c3a0aba121c733105a4e8c8428243012500e639c86f7067e0bbc3208643146600e2177c25d0b7631e48278871214a1f0c28a8d731fde404c02782858c1a0a12167c2cf21c90b767938f5e859b275487442c996b22c745c48b85113e3cda159c92912e24cf451f42af96562d0c5a28b411df241146e38cc485532d142f78d75215a0a2c554923715c637245a042a7a46e372214dc89f0a6200a2145c73d193d09b6431902f189a4b5a131c14d00c1097e5a98b451686174c6a541fd8652427c0e88073057e009466e80dd0ad6326a039c2bf06520094039817903fa43d2126d09f057e4b140bd802501fa432a0bdc69b199a1b2427e909c82db0924a13412f890215ea044c58702da04bc11280890aa2153c0368819253a1c6c93991ed1aae0d2c0bd9230848f342c3479085109a13e43cb417b872e22ec653884f1eb615246854089825e161c0b685810af615dc0bd8089253908961b1933881131a6c38d8088837b09b40ea4089811206f210ec8192039061635187bd030a30ea0b6c58708f204be40e8ab9169e167c59d406f82da1a8c03783370e4e04bc726821f044a08746f882c11c221584172826d012e45843cd42258d4613cc85e8224843b01bc10e877d225108760b6812f1c9a087c3938c5b10ee230445682dd00de0cdc10e822b05c63f14136879a8457029420287271076160416e8765057e0b1475b82d900da02d43ce805b0f3637b4224843b008608cc14a822b0aba259c4b68c711bfe4adc9fa88251fd21fb2115c581169a2d0c5a88b530ba62d146a588d30fd9087e3938c5b115a0b74351806f00a608a46f9881b00da0a2c270891709fe3d6c10e412f80de0e540974215971e2ddc30f8b6882eb174c336416d80de036c097cfe72251036e02e805b072a02cc7d9879a80df0cdc1cb806f01b604bc3c08bdf0f060664059909905d652143d182c1058a01b40b688a7108a056c10a841122e205d41f2813d09c2091a10ac2a90442087c1458173021905b620d84150552088410f9033051504be11c8397025e3ecc92e4143a3ee1bb4a4b850e825f01bc11c80b30b9d036e40b86a50d4e0d8463b406f872e0cdc0b6823900de161c1268397066e036c8a282eb1f660b94a4287a3102e0b04653806d09fe50ec68582cd02a61f8c20d84151ae60aa4110821507460a2c378838508b23b440978bab17462dfc443822a825f161c097839324c1036e1268f5b194d01be19b80db057e07c48d691db0f46475c03780d70286472405a86f50f7e0cac6b940db849a08e41cb833704be098c39187290e3a036c2e28093050a13fc6534263849a0e5c19b8ca709fe3d6c17582e5290a0b3440b91f702a61bc410a841a84bf0e5c19b816d858a0b8c11c82ee81b70e5c19b80db02da0b8c0e1806d23ee0cc20b6c819058647dc2bd40db872e0cdc06d817902da104411082e3103211ea126c239049a1c7494e424d9172229c1cb833704be098c14d8e25054e205c15f82c5049a47dc2878075011228d2153c2390a664a7214dc337102a20642a8915918ee35cc05a42638ef6098a12fc2390b2a097a145c6a300160cbc7fe425f84be22ec45c88a710ee08e41cb83370eca0a14145869b22b10a2e6f681d1102e0b0415f82c5049a0a2c22492bd0a1d0a2e40c88170b0e01d41c8808908fa3c6437683871da208ac3ce8449008608cc14a9261266627544eb89691bfe208477285d30fd90a166b993190f2d098e11c929c84bf08e43c7929c849b205c16182c522ad01c645a8c5a80df47948ed406d80da01c4037800a84572eac55c8b7115e62c345b0862b1c963a9a112c74b0dd9087619b914525fa4bb43cd87ab20ad06a67658cf10351085e3db87b50015084e350835f14d5073e0468ab10b122d620d9cb07163e2bb43458ab2835b0ca419d808c83470c9c78441938f0a31220c8c1ad03f506164b0876282c30cf4022873503a212bc84f8203199a0b1422483cc82870a2c16481f1178e308c0bc830708fe480209bc6510243193c00541038e661fca07bc8af1156363400586411b21039e0738c5a81c318ac9e340cd8e262fac4f68d8f1cf21272054c8ab106902662d68348812721443078e6a811b2d6458e89e31609007e71d886f0a4221c2004c09301ee0e8c0668161003e1b440908009001e22c445088b5116621dc05482c1071a0234a1f8097016202441ba81ed026e03840308bdf221617bc27884f710361d5404c810307c601d4737920d0af216c48634103871a02a406688771166228445880090242007c049816101ee0e8c04680a5012e0244007943f026e02c45ef910b0bde0b041ba80e100c213c427b86d110361d5404c8329187a24dc17181d7042e31d470a858104564e7c081861f0325040e42e89d513b226646e6810316fa1c345bb41038cda19bc2e9818d0aba2ac42228aa681330b043688ed10ca648dc0d381031ea230f455a81d70a4611640c2856312e225d44b4893b1806275436e86d908661f7c0c99035174d024e00f86d10242002400780cd1162228445a88b301520b041c6873f008e026404981ed121a04dc7b7877b0d3a2654007873f03fa004404b809d05ca30f4417883107c61b1c03a83d319fd024e0908099019a22cc05488a1003e1b44768838d05821cfc0238009116222d443b812b0126) (ReplayFast.packedGroup 6 0x214c43b88a1116205d416d82d516a62d349c1883b10360eac4ea85b10b7a155c386892b013a075c61e8c6a83eb01943c0805d00be028412e817f1692005c13a829f067e38548b28877114222c40d39237043a2d4c64d81f484eb05fc032805d00be02840a0878104ba2d141468b1500122bf45a3801716862d2456386fd04ea2b8ca0087f7125a24ac60189d50dae43a43ce8b530eb622846094275865233742de911e82831e0412e8b4500122bf4146805d00be02842468b4909ce1bdc39e8737169a4bcc0af893704be050439e800900ba017c0508781295a443487884d5182644fc87a88a124f64b8a12fc013086a445a0afcb15158e0a8c5008a7915c650049b887f7061e3b64496892b06f60df45f5894511da08448cb90f682831cf400b893706524b1488f809713f2155a050c73107110196894877d0d3a019422687310d8d0196894869d0efa294c5638b5102fe005c5a18b4900be01745218b2b0e0e028474586cd0e5613bc2258b4d04be2d1420285d322660b245a9879f0c3e216467d867113aa274c4eb89d91b3a24ec6ff8dcd0dae172c83a8f0f1e2a09d40a0815f00c90b265a4869d14a62b1c5958707002e1d849b4875b219e1f0c005927510320b241a082e305ce025c0368557075a00dc1d042c996562aa4128821d061a0cec2508b1484bf44a40bf869d0efa294c0508e8b0e562d3436684f509f6112c2778b2b00ba097c5a981c7115603dc9b4875b0d323fbc3e1901304ef190c005425f96922b1c3838b51002e2d0c3cf887b026a2d0481485ad162a4e14089885b13aa367436b81d728020ca40ed911e82270e8c1d892cf06524dfa050d12903962cac34e877d14a62b1c0bf801716862d24050872b169a044c3ce879f16a623e43ad84d900da0b1440d81f1013a2d0461e846315c60d9c8668aa91346071c4788bc51689075630f85c92126216209acbdb1b3e4052089d12901421cac5a681cb02fe2d2434e877d14a62b1c595870700922d4400b8b4311f204d426c806d058a206c0f8809d012e2d0461e8bdb15c6268c1b388f115522f141a081130b762d1209ac1cb03822d2434e8a53158e1c1c00b8b43295a4da43ad8df103e22d045ed89a3134a300c478820d13ae2f145a2813516a621ec80a41358f8604d40e38c631551028689481cb038205fc5a4869d0efa294c5638b2b0e0e005c5a186c709de112c03682c51c9e52b4167881b11f202843ce83811682027461e8b1503aa2b8c0e28b5305461eb45a641eb9b9a097a0eac4630c5637542c088dd0b25028689481cb0efa1a74363844b00da0b14277817f1692294c56387071c9e52b4167881b11f21e745a080a1013a025c61e846306e20b9457183a3061a25aa0bfc6a302fe44a43be871914a61b1c364844d09de112c0e5806d1c9e52b49b482cf0f7e002c7738f51032105fe351878102fe1c6436384ef05b905fe3c086a300be0174004828d04ba2bf458a8b4505ba133427884d909aa136c6098853168621dc45088b106f205d45a98b4d1f160eac4ea89d313b2276c164892b126a3734470811906a608d489f87c1001649d440c81eb03e201b4329809d012e05fc173830d06520d0413b417f968a2bf40ea82db235a40dc1ee8c6b0b0205fc52a8181096a19ca0f5c819169a2c546ef81eb037e070c56381b7054629440ed8ae283d71b940f588ef036d0b763c0828d162a002457e825d0d46017c02e9117295a1d843ad800f05862f0411a879d0f7a0de45a987f907563c7c42d42c986aa173447a893884ff20244058539092209fc3af4015857e0cd478481db19420052163c8b31c090aae1cb88b51e35080637c87a1261e1fa20ffc8150eba146c3b041f18aa2153c03641e98ac6159c30e8cf8832b1a840df82010682329201dc65f008206543938c75007617020cac3292076389c004929903fe4a42078cadb00122c4455e859b0cbe03c40208329057e040481d881b1c4e491494c86a50d4607fc1b6943f03d232cc03a807707c1040659482a3031a166c3eb865f26222dd4768866f1312264c49d88e10b9629141a7919680832d94004865f008103c63eb865f032a2cfc01d8725055a16c423c8047020203c43764195832a23bc38c8bec832b165c298848d0fae197c9888b2900862af414d898b131a247471e8dff17da2ca43eb87190d3600cc56d8169067e07443c88233032a0ae2019c2a30e26307c3b28032808313040208ed0839b1c4c59482a316ca1f5c32f93110a6218742f88f3f1312263449d8dff0fde307c3b2879d0b9213346bc8ba082f30b1c2f88b7480771cf419f883716a622cc5c188b5067e38545b280090b0605e4768803b14aa015c0204179867e385445a80090e7a459426083ff17d9015e09382ad0e7a0afc8d691db03e2432c0bc81cd07c2015c14882ab0de5088e9ce8b8f17123bfc599418b802e21dc2f78a4314f228045a18b4d16562d1c5a4944d001222cc45a88a102ea2bf45a285d3162a2d4c3cf8cfb2706275c3388dff030e062c16e4175916622845a2861f16a505160ba8b4481c7157c39387390e66002419f8581105a43b484281971c9a39ac0ab814502a60bac16285c10442088c086841b016e038c748817910e203649888ed1273e1594623915c832f17bc39387390e66157c1cb81971db62ddc5a382c91665065e39381971a76))))) (q (q (q (ReplayFast.packedGroup 6 0x2d140ab813f0eca17bc5008a7914860cfc1e882e5169235a441c82bf01c62b8c9b88b411b6a2aa4358829b131626343a4892b1b3a37fc35982f31ab2080422180bd186101965a68157017e4bcc03240bf82ae0cec14f8d2680cb2d0c0328b49168a2c5405f828b1b6a16c45638d271552330c151830d031a4dc40cf81f4817f2d142f78b43168218741548d2706520d0457182a7155101965a287251e7a04a479a910f18b62d045548ae3162a187401f405f969a2d140ab930105d60afc19d833f06822b8c9b88b1525e62b1c554870b0546465c4a28947125637fc63587f71b3235645a4879d1a322caa02bc69d0ef63134426815900c209ac2538d52800f21dc45088b1116a22cc5a98b4d162a017c003879d0f3e2d2435187251a321bb422c8b451682188c00482ad15fa48dc4f88f8a800f017c4598b45116a2c544588b4d11422d4c43b8a0114f2290c032876517be1dec09f8b4700122bf46f489d513ae276c4958d9d1bfe238402b8d99002e2d245638b431a421be4100833f02ea075c3f58f271c2a0a546188b4101fe061c00380bf1551019645a8b1511422d4c43b806502fe014c57e81451bd105fe03288a116a621dc5a1817510b205164ed88e113a624ec4ea892b00be22cc5a288b1169a22d4450800902fe015c5a386f91691019602f88b3168a22d458a88b1169a22845a988770096280453c8a4300ca14a42978009250a2bf42f78de913aa274c4eb89db1256367449d8dff11c205fc5a38057002e2d241c78b4302ea3df42e58145023e04742118c311f46078a02bcb53162a2bf41d582ad1552465c563833f00ae3854635417f80964a142f7800900be1a743988485145e52b45a184cd028b05d42e4406580be22d458a88b1169a22845a988b310ee012c5a28009250a2bf42f78de913ae27646ff8dcd0fde0a8c563833f1c2a2d04507858119b5017e4598b45116a2c544588b4d11422d4c43b804b1656174c02f8145168e1c240048afd00ca2d0c0bf9285032e062c1288ef90f3a030c0a08ac682ff01945a188a116a622d458a804b1166017c0a2800915fa0eac7ec88b1169a2cac5a387090d46174c5a288770eca2114122879d04b62b1c60f89ad18e23e2c674861b168237ac132854d02fd096e3c180090d461c9c1ae8e4d0dda092c11487631be610bc50f42459b8637a20cbc00915fa22cc5a288b5162a22c45a688a116a621dc94285ef03161e746f4814113b22b1c6e687270052283c63a8aa90b6a2d020c5cbf50d465284a078f3102ff37cc0364141a0ea37046f440658096017c0a2814100c9051638c80091e7501960ba88b11166174c5958b45116a2c545a688a116a621dc5a3870900123f6457e8f8b13ae27646ff8dcd028a17bc42987651ab21fa43d28064828305d4025805f116222cc2e98b45116a2c545a688a116a621dc5008a791486094477c80c3158e012415188ef0e322d1c004852b15fa1d147548ae313a6275c4ed830f1b4a24ec6ff88e103ba3df41d78c930fde1fc43d2876901022f3a061c72704b5017e45888b30ba62cac5a288b5162a2d344508b5310ee005c5a48b430f3e1c040ba805f10b233ec56389d713b237fc6e68f0f0fd21d94032858104a2029c0c5928480cb174c5958b45169a280453c8a43028a19cc2f985f7096d017e595870710ee22c445a88b302ea2d342e98b1505461e7c701404b80962cac032878102fe005c5a18b4909ce280453c8a4300120a3412e8afd162a2d1402f8ae326e20504563819716a61fe430f8ea913aa274c4eb89d913b6367449d8dff1b9a3df412288b1169a174c380879f137e1fbc12c8cfb127a117461888eb030e001c06188cc848b0cfc12e884d191e20e42f785810289065e19f800915fa4dc412e8b45162a2cac4509095109a35a44278e1d10722d3497985ef06f2065c0d385b515521ac40c681c39fea0a6a0a0c05f15c601943c0825d168a0a3458a800915fa012c595817f002e2d0c5a487f70e0e4a34496892b08c6300c4ea8b411b5243a43ce8b531a86228409b8c131d9221ba02fc0650f0209741468009009605fc00b8b431692017c02e82bf04ea206c0a08ac7038622840018db7109a304c88791b102661eb43a141c396561c1c15f8329168a2c5457e8b530ff20eac64b858b13aa2d0400a8aa904a2087401e818d06360704332414180be01943c0827500120afc40d825f065209745a2828d162a2bf4025817f002e43542a58b4725e609140a0806d0aae070c4fe821c848b1e0402f88a11b6e304c8d88761222e1f0c6ef91f9048909d6032878104ba2d141468b1500122bf4025817f00be205434e86a90d5624dc5a3806d0a964bcc0a08d45114213c46db91b10f86429475a800a82832d3400b8b4316922d4c30f83ab260a1c3406b8c64809701943c0817f002e2d0c5a48141102a1a745a38009051a097457e8b1504ea24dc194854b05960a7c70a8b4d25e616044508175034e2d4c1d5879f0e1a3234025427580ca1e040a0869d04ba2d141468b1500122bf45a3817f002e2d0c5a48ae326e207d4494892d125624d460189d521d22d4c6a288a109e20a7c4278ac706f21bf46d483530f3a08d43af41f595c62c543fb8ac7067e38548b28c6a828305fc032805d00be02840a08781051a2c540048afd168e005c5a18b4903ea52b427884d91826) (q (ReplayFast.packedGroup 6 0x2d4c43d812b0382072c0f88b410b26126c5a4871902ea18ac2c9871318c6378c48c92cf18e20ca428582e5074632e2095c04d00ae2d340038b511656043c07b8b5310f644a434e8df105c60ba47478329287e025c58a8ae302da01b41d881f1028a401c98240f7800e44a434e8df10e7e2b1c554804d22ea03dc5a48b1502560b8c1748329287e2b8c0b6836703e22d02095caa9158e0c6c5a48713225207040e58c6303e224645a08be111b2118c2c994770ace0ca4868410f800e44a439f8ac7009a015c5a6869d16a22bf40878b53003245d445580f710362d2458a808506fe3b649678329221e330c88f82e50d8216b40e9809704be155a087c04d00ae2d34595800722521cfc56387131552012c09e81c10256043a09ecb5110f644a409e8719029e05d6a5c8b14829f21ec389831b05460dfc1d58cbd18c504f6389801716922d0c3cf8135168240a458a8c63182a37a2087c00716a221ec894873f158e1a7417186cd0d960ca419d87650e322c5472483be80af001c894804b1d021cac45e805f089e20dc21582d31329013600391290d3a012c02b81d3039601343b98e8100ca043c095c145089d043e003804b2252015c0e980610d3a072c02687731d02019404a8027002e2d0c5a481d1168a112403680b105ca0c34194940102ea01560f88994809b015c0039129021e0b4c162804d0e6251940a7404d800e44a402b81cb021e0b1403682d905a60afc1608b512266012c0e9806103a22d1434e8049009a1c64652851f106e160422c91f7085e2d042e08055118e1ef40dd40558fe606645a9810d0e8a188c05b8568809b001c894805703a2012408782d9058a0b4c15f82c1009a2d448998ac70096074c03081c1002e2d2430884052802015458a813d16862d34595871315c62d140038b511552094418a803d02ea083c01b81eb1241043e02580072252015c0e980610396074404a8aa902561cc438c810e8257001c025912900ae074c0308095155201340e581d102562bf400082e50162053c0878ca50b8207c45fc410f958e2d345958007168a44a434e80171692043c5a1414f800e44a40e5806d03a2011c5548ac7168a1a74025815b1b62005c5a481fd16865004571831502e904ae003912900ae074402581d300c202540238aa9169a2b1c0e58b450d3a037c5a18611025601b40a7815b169207f4a008ae3062a05d40f88df082eb2b8c5548b410392366c22b415b874e11cc2a385151939053e5548b45000e44a434e814f1036153c21885c119ba147a0a7cb2b01be2d0c563800722521a745a483731be2153c5a04145800e053c894404d8096001c894805703a601840e5869d16a21d94420804d0d8e01940a280df0c2204ac036814f88562652095c095016204ac172890d02b60ceca4c414583a6018434e81cb0d8e019404a9133169a07445638afd028a113c03680b105ca0ca419d8ae3162a518c76c8b4908f2147a0a2c69d085252b2032c2c1058a445c214806c809b29e40038b51169a1db4500804b2252015c0e98061027e1dbc0268951108244cc0e88ac7039607045a2869d10461bdc39887190ba6012400b8b490c22051416082bf05a60b1416c8afd15c6500476c8065162a04f60cc815b021a05cc09e414596862cac5a68b45012a2aa4087c373168203fe0f8881a812b0d048d74065965628045548251062a00f41078c53088d015e5a2800722521a745a8804b00be2d34899805700ca1d944208afd0d921b346a986f70e621c64087842b16562d245a1938b000e44a434e8a53158e0afc5e58ae328021e7476c86d7162a268c60188f113ae2f145ec8b41006e2d4a02fc69d0ee63bc202bc00722521a745a8804b169a44cc0328afd0002017c17582e3012a0afc161806d15c6015c00b8b49080a03fca3280b31656174c0308fe70e023cb452986c917960154416879d162a3f2c6b28b5281ff2d245718b4d000e44a434e8aa901c62b1c02a9401062a2c544568b530f3e1d1467940e38e66080c74686cb0972010a02bc00722522d340328afd00020b8c16182eb012a01b415f881916a244cc34e804b0e321b24666877f1fce109c21480570166147c0c2933f045501965a280072252012c06f8e8f21d6428c16088e3080a2c54554943f061a0ca419f837103da05b45718ac7074607ec8cb8945129224ac6e682f317f60a6c05b82bb169230d4595405f800e2d448998b4d2252012c00082eb05c620dc04a82c300be1bdc398871900da01847f380b51656174c5a48f2d1b6a2f2c5a0879d06ed0006194833b0001017e02d912900be0cec73b82eb029e105420d8283056d017e15f834d16a244cc5a29129162a000470e883700aa1c6400b892480032d4458a837f15c60d348998b4d168a0cfc1a08ac700aa06dca318ed9124a25145a480190001015e2f7815726020bac15f833b067e015458a40078096001c02b8b4700123f648428afd109e39ac04987650eea0194980881700bd0196003804b00ae42147ec8e6b02a6055c42787830382019419d8d27083608846b44065800e012c02b8fd9109e1dd45a68b4721da42140048afd1cd6024c3c1806516561c242e981570eca2c5497980e3158e349c60f8341135e2aa448e8c6281c7001c02580571fb2213c3ba809325e62c545a68b4721da42140048afd1cd61e0c0328b2b0e12) (ReplayFast.packedGroup 6 0x4945a2889910524a7434d88c510ae232407683c515fa2d0c1d58c9713aa275c4ed8ceb1bfe23840b0814f11321c4418e82a314e220ac33483f682b303b43bd9085189a000c0ac813282c30f143ce8b4b0ef61d6c8428c4d09e23bf2092c031169a0004414929d0d362314092871d158e05841bc838d072e0e741cf8afd162a342c657889b140e2d4c1d58f0b1286250449a8c7106a637a411a879d227e2d2a0b0c00110524a74092871d158e1c6c37b8031169a1a6c4628a39162a0c7444d8151114a2d4c09588530c0a342c30786790d0e2d0c0e986cd19fe0044215842727d215dc5718b41076216445e6850a82a3213c42887911a150496092814f958e052e00088c510524a7434d8e7b02d1049600088c510524a7434d813d1a16049458a814587362d2a09ec7910a210496092812b800223144148e7b25390496018800110524a7434d88c50d8e281c8858b5315fa032c07acf6f1695032e1d58b4d0002226c46283791fb23c2c2778943128224d463883531bd208d43ce875f169500c60008829253a1a6c46287170f0a064c7678031116e342c42a83971fb23494719403180022d140958b15113a2314414929d0d36064c563831d0e2e1e1436481cb03821b1c07a81251656237c6e889b918e204f406586f10f3a1ecc10b81d716a616a442d8aa9074600c209ec001118a20a494e8193158e2d1444e8b2b063a237c6e889b918e227044f68715057e10ec3c28459084e12740368cff007a252c8858aa916a62bf419380af0192325c8dd8e291685049600080f5057e2d140958b15113a20a494e869b0e2e23143c286c903961b1c767819310ca11241c490c5168601b40588d5f05ca2d4c193861f01122aa4023818d024a04d44b4898b13aa19bc64b85ef22162bf2092c2bf01620b9419387210de2085c17e84d103e2170c092884e826b116423c814481eb00045a2812b162a2274414929d0d361c5c46287850d92072c0c98ac70d8e3b3c571849701ea116409a8e330926228c3ce8b530762216c4ea896919d604f4595886508f20d5a0a2c58d168104f644e8715047504d6251922882570004414929d09da2312087c64104ed03de34d81f10a9e52bc2d88f7108f21f1c4f740df86523a4a047c71320e902161a085bb1949017e00c9129060a071c19d839722020a141464001969e00045a54057811e2a72026c8a110e221bca4a85210631012e5638ae3280205aa01ad1290e56443a003c10905d50006025800722521a7402690a123562c540008057067e294c86a81d10e6646847468d69009e09bc3b98fe710321b2c4e78b4d029648fc21385eb168600d45a480e30b7616d45a28405055e2d0201ac58115fa4dc40c28c9d118e1e742d685bb0069015e0008b2b0096001c02690a115fa46ac894869d158e015c38c802700be02149678329221e05ec0e080df0032326c3de86ed0dde42f48d340df969a2c545a88b53118e053c6ee8aa8810b001c025804d23562d448948057004e02145a68ac7162a428457e869d061e29dc4a28941125631c425581d71c161e743de8de916a5017e38c82bf05aa0b0c66689cf084e147a02bcac7000e012c02691ab162a428457e837922522d445a48057057e0b54571805f169a021476c405796922b1c00391290d3a015c40d8001000e012c02691ab162a428457e837922522d4432e81f11d02072c8478b4d010a427476c8329259d015e0008b2b158e2d2438380171686001c025804d23562c548508afd22521a745a08463251a4b3c19480571936377c0128073013a01b406e842b038e3a045a28405055e2d3202bcb41002e2d0c5a480011656001c025804d23562c548508afd22522d445a9887f075604d42c593050f3a2d143b98e810e5622f413f805e8003012c00391290d3a01348d590a115fa015c5638731162a0de45a894651552037c5a280011b6220dc5a0923701ee009c454801716a63b4443e40f795522c545a2818d16a2458c0db88c7129200646e68b43080a258a000c04b000e01348508afd22521a7416d805f0d921d9400040df800e012c02691ab162a44a434e90a115fa015c563946515520c6c3988b510b6e02a466e883516a603645718877117a2d341518a77027a043a02bc33f14a607448d081611c2a08bc205404d800e44a402680f700ae16dc4618ac7009a001c89480f700ae1cc42db80a902562bf406f8b4318fe2c5466e8ae316a60ec45a8887f0d622aa434e88351be222f45a6813d169205140eb83ad1c1607c43ce8b4117e6216a0a2c3b119e60d1c3ce8d19168104f6571940102a104ae02680f700ae16dc00391290e6231fc58a8b5106fe33741a68ae30d621a745a9887f106a22f45a68ed9054629dc087cb49035225040eb8c711c161e7423240f7809a001c8948b510096071c1a090eb15fa03dc04a829705c503de2dd8341194a2d2415f8839270e3a34571940110ee22f458a8ac7169a0a8c18781a880af2cac026800722521a74554804300ae2d3407b82c1057e2bf4087871902560cfc52981d100de0d74119877f057104ae8ba8b53000e44a438c82c3058a01b41608afd057e1a745638f9d027a109c88c410f95c62d34595912916a22d241f68ad528022b1c01e836722a22d048148b1481ef001c894873f158e013402b8b4d15522cac34e8b51021e037c6f88b4301ee))) (q (q (ReplayFast.packedGroup 6 0x172c7d0827907de114c02b41258bde1bdc98080790d72072c5548c9b03e225343ee41218f3a2d2c3bd869d1ede1d743ad8c9b09e210d427185190c2601dc68a86e92601032e00088c5012e2d140258031169220a494e8379071a0e5c1ce839f1fb22bf458a8caf113a032c3ce8121169a2d2c34e913f0eb62584277802128ea074416d8ac71db20c0c5714121962a1cbc4a588a3158e13dc4078295056a29040968ae28197000404b8b45118a0e5c58a889d00961bdc0188b4910524a740658b2b11be04943eb872f11462b1c18e8dd11382300c36b8bdb03ae50045a0812d13ca048420041258002025c06588df16562d144628397162a22747ec84e7071a2bf41bc80311052012c0b28b430dee2d245008a7914862d343a385d3024a2b8c9b88313105626ec4e089351bfe300c1aa82590daa24f422e8be2824b0004414929d03a2032c5958097168a23141cb8b15113a0e7c65780310096059437b8b49064a04945548e93063e075c65b8e08824b0c9412981d1015e33bc64d86cd0856155c4fe806c8197000404b8b45118a0e5c58a889d1fb2139c414929d073e32bc1c68afd06f2012c37b80311692123439a872d089a2b1c5a6831d0546057c065832703361b340e0812503ae306a092c327063a20a40ed830317660e8c671882a81972c54563831d168a22744148225236e06da04bc00110524a744628097011302241ce839f195e04d204bc031000220a4025816516861bdc5a4929d118a280453c8a4316a6049404b8379071a0e5c57e8b150756221442d89d513a6276c6ce893511c21b5c36a835506a6047c08e827b0356063c59587350e5a2b1c7858b4c812f0004414929d0196051417482e3064e053c7ad80971ca2206a0a7c00110524a7407a88c4828b00044628829253a074c68580f4819700044628031169204945a98829253a0514065412596a61e7c6418b4c81972b8c58a83b100022214414929d176e012c37b8031169233cc42d940113aa074439a8ceb05c620ac19e881c80970004414929d118a39ec0254089914a054203cc0b30249012e03c8b1500622d240008829253a2314044813d1bf61b1c5638705019604e45a9814f168a02b457e838d221617bc5fa84fb1686018430f8157029a1f741728cc715520e8c1938c991b46012a056c001118a20a494e813d0d92072c363834d169628bc79d94ad015a1124271851b00ee25da0a7c8b71a1638cc42a853f1fb1032e0008829253a02246fd8ac70d8e231409e8079029e2d4c58a8001118a20a400188c91a16442c42980cb15f9053e03c8b15000220a494e80891bf62b1c5a682a3063a00c45a487050d92072c0e086c7118a04f409a8b45029e3974554816115c6500469e8bfa82c3006464d832703e210ac01280c90aad053e00088c510524a74044813d003200c46fd8ac70d92072c0e086c700f20e8c0a78c9b03e210ac2ab809d169623e4185414f87462c545a682a3000200c45a4870510524a744628ae326e2071457e879d16960e34885890d1c9e098a09ccd5f1296228c7ec84fb09ee1b3c0e88e32826b342c503412b815e049619382e4820b13ac4294089800220a4728929c80f30004414929d1ca20004414929d118a00c45a4812b09da2d341cb884f114e2d4c3cf8877177a214c51c8b45027a37ec3638bf5158e13ec5a190990c3e2aa411290a906422f32018c00110524a744628e7b01120004414929d026a0af459588c500f22c541cb8031169a04945a2869b138637344278853114e17bc0828b531aee187c5a14089800200c45a68125168a2264414929d0d3605a456387110112231403c8b15026a0af446f882b062e2b8c3d180af01660afc196839710a6041409c896502662d2a09ac031169a0004414929d118a01e458a81250269052e225806c811320a40448d55155104d634d8169158e1c441cb8b45113220a44278853114e13ec5a981350e36112409e86c900c22fd40e58157029a2d0c03687a30c3e0b14571909918ee0c5c04484031056331c4dc925115f904d627d85ef08761c445a28899165612d446f923f19fe10ac2138e2715c60c5c41589c1138627b46e68f2b1aee283c554861b0c3e2d0419c8b430afe42d411f407980622d340008125168a2264414929d0d36053c5a980191686052c5638711063a0a8c03c871b165612d446f870f10561d944e089b91bfe2fac4f688d914e21e7409a86f503ae082c0e086cd247e35e45a541358d36116424c858d08762d04366847f039607c490940798002052c563831d00622d34388814f16a600645a188c5024a2d1444c8829253a1a6c03c86f10dde11643ce8161039604d43b286c7084e484c0f88b411766361c2c641358e2222643878d71165626bc4b4813482c3006434d86c9199a1e3c65784271fb2273c909816b08f2155a03cc031169a052c56382a300020c74388814f16a60f9c0928b45113220a494e869b118a075c03c8afd02c21b2466687650f1e32bc3878fd9165611240b5806d0586427c0fb944682d70b1405882e882c300c45a6814b158e0a8c000831d0e2204945a2889910524a7434d81c10396082c48c8beb17c22704255882b15c62ecc0a4c1f1193501e641482c10a6601e40e081cb041607c45f58bb318cd01e6160838d0d361b2403c817b195e02cc0a49442829f0f9c0188b4d0002) (ReplayFast.packedGroup 6 0x425c0d04035800220944108ba90e56311401a92cf000220945c0803110422ea4013801716e62e5c59380571152465484a8be51576345c56c8b6303c2030474a845680af00044128035006220845d48027002e519413e4035800220945c0803110422ea4013801716e61cac7ac8cdd221e019c59385810b6221dc4548abb16c6490495b818d06b6262c4c3896918e205543314031800220944108ba9004e2e5c00b872b167a00c443b88bd117e22a45c08405256e165c2418035057e015c9e590d480af0ca484f82bf19ba2c9c5cb8ad90e0e09340e08025016e015c5b185b51576063401e831b0cca4ef202bc4630b16385c1d1932703ae3db201ad2b700022094593882117524b3c10d83b111de162c5b140318002209459e88211752009c5cb80170e5600d496780eb1576010c1f68ad9007a1c1c1b3831516c630e488d827d006224b462b8bfb180a0e8c09b8870806307845f58c03042236a414a879d0ffe193c61040119eb60044048937b26ad00a63c2802911621cac15884ce8053000441080290396074456b8057173a13b40008821164a320c5bf869d02b201a443b88a30e2e05943968e9917562e545b8843716761334018861f0b2e17244bf893b12d2274c8708f8b16c22c340f8895a80af00a40e981d10002208436186bd012e2e5493887ab00ad025e00088210f0a13b401481d30d8604e435e81d115ae320c5bf803124e21af436181d303a21e1402b87af012e28bc24894ac812f0afc1c6910b27920dc427d826280af13b43c28e4f17961d6c9428cff17ea124403b8537056a2032018c6d117562c9457981e1061e334c49589d5173a43a45b88ff70f1500a60008821005200c43c282b10e5a012a018c00110421e1401482b1247e00c4025c485173900c600088210f0a00a415880030d6e3a645ce40298f0a00044108baf001b00845ce4001800220a4462929d0096205c0068b5300522d343c288a31abe000c16a86cc805300044628829253a00345a98089168a006402582c3058a01b415f8ae3102e00c45a487d70dfe226402b8b150626025c0e880ad00521d9406587351439032e5a288990fae237c2e98c6c805307445a28dfb0d9a1cd42258b2b11be174c7ec92850c2620ac2f7815713860bac6e6833d00522aa2056c79d16961dec5e58020812f000402582bf15c6015c58a831305822bf49b888c510524a740068b5301122d1444c803116921bfc53c8a43158e5004a3c82a31cba24b44958df917d6300c4a289c51b1e36a41d7823b00561e84472405780022314414929d001a03e45a9400d8002012c15f8ae305822bf40188b4910524a74462874500ae2d34440879f10b62754495800d158e074404b84851695025e0188b490002012c15f8ae300ae2ef45a6879f05821d14440885b13aa367436b81e70daa116457e892b001a2b1c4ec8dcd13ae37fc4e9893b10ae2064414929d118a280453c81650e6a2d0c5959305012e2c5451c8b4511be174c30f8f0f0be609647be82a4812f1e7c440885b13aa24ac1f3831313ea28dc05b85810af5015e000804b057e2b8c1608afd102e00c45a48829253a23143c28c83032613b40568b45158e2c540b2800d168624ac166404b80620004414929d118a012c37b81651686025c5a2805716a6187c44180cb071a0e5c57e8b151f16275467580f5169a1cbc3968ac711be441207ac031000220a4025816516862314065838d15fa015c5a98397162a0eac1bc8097168a187c4418f8b13a624d41aa811f023a0d4c4ed88e113aa367437b8b49253a280453c8a430f3e3c2c36a86d7158e09ec0d58735031e2caa065c097168a000402b8b53110600c4414804b02ca2d0c30f86f716924a7446280cb169a1e7c42c89d513a6367449d86d70242232407a8afd1c2250044b281191fc217bc2e540f5800220a40658057012e231494e804b00622d2437b8b53169a1e7c5a2888302ca2d0c30f885913aa367436b86d513b237344e9893b140229e45a58f6f0bde172c2e48d77023a047c2838423165600bc39a8ac68197000404b804b10524a7439688df16561cbc5638b4500ae2d4c441803102ca2d0c46284ed0ffa2c542f7831d1ba226ec4dc893b18e2325c81a8afc80af012c0008829253a231406581211146032c04b8b45000220a402586f7253a23145a6889901f22c5402b81d120b61cd41718bb71656237c19e882b1552270c6e6829b0bde03d202bc001118a20a494e80310096025c06580f9162a2d340b28b49158e1d1c02b8ae328020a8c0928853025a184c22684f1026a0b8c17486cd081e0d2a09acb4d05461bdc0e086b91c820712096c001062e012c37b803116922314980814d0382082c48c8be10fee2fec57e83a3198d04963c78caf0d825122090c84f10a232bc360930081f3229c0ac8b4a80af012c018800110521d1c5a680cb118a025c0b2929d0242015c58a83230f460f1c4538d2b070603e420a4057958e025c5a280011132032c02586f710524a74462831d0546015c3b28caf0fd601e44d7822519bd015e0658001118a025c5a280311052012c0b28b43253a214c2f781250c26113402b80211695015e5638001063a025c5a28899006220a4025816516861bdc5a4929d140229e40e086b90396326c0f88b411766114430e89bb138226e44e18dd512762fac60188d91b9a)) (q (ReplayFast.packedGroup 6 0x17c456587f716d500d600d801f10ae001c3eb9311001203648ae89d71bfe27544b4892b002e3b4400e8341006a519479d857525ae00ec0e891bf014e080c084921105d6211c529403b800e1f5c71f93f3087e375c5ae40358682160441d4029803a0d0400f885700360024003869b0e320ab409e80eb213e3be479d80690a3e1164014861b1da22fd41149115015500a642b87d726223aa44ea89690ac62d7200ec01f10ae006c00480070fae00044109237006a00ec98880d9009a188c67489d513b2276c4b48dcd11c200b47a582610ac6410481f84bb003a1164014869b0e323274378813d03ae0a3c15c80911b4a2a84318818d19ae06c2048c719061a345c65281d11bda08cc25c85c08053007c01a80070012006c91b803b009a188c42b87d72622036467489d512d2158c14382611256005c0d9818908c62a8455380290e620cfc0e8829f1ce6038c40b873e809b215c06c87d726222c6c20f8b03009a24ac22c89d522ba009c020c79d193900ee00d801f001222d4984815916f6215c7689237000e221c72c9332806b2b9401d88b5006900ee0048aff003e0ed4003801b16ae221c91b88570fae000401d801722ba3b445aa89d90be23734272403b80121a6c38c8b5d0ef6121451786c7295a0e44248401f803e2d94450803582b22d7200fc01b000e000400f869b0e3200d419482bf066621cc887816711422e0c02080f10bde17c401d8b7480830afc38c869b0666443c4508adb0652059c17680671dd607345ba836f193500d600f87190d36006c0038001006a22d44508b83249e01041a09465213e2cfc0348adb0a3e07345ba82710452109c05540698d3607440b48caf108e4c8201ac01f0e32006c00483c501d6316c01a8ed1098100d634d8719027a314400d80eb0b8202841cf8837061a316c0ae812902b20f14004800710a217bc031851f08b2013401a83a310e2186c57784131642227c6e4404d955e107c574892f0182035201ac035009a07a2031cddf0cad01364bc8df911c24d7c5528bfd15bd00d65608ac315961874149401f8036002400387d70002018c03481591742013401a80e7003e360c6a1817d063101a600b8877116a22845c1924f173205e40209465167d018e031873303a2179424288a11741018e00387d700c622d407382aa80c70bb400b801b0012001c000806310ee22845888b8315b62dd45cc81790be23bac0808abc80c7006c43982bf0652005c0038159221e1cc40cd8c9b0242377c1cf8025195e02dc42685ef166e2dec5b683ef12d2262c8228b2080af156c079403f982a318a014cd1709bd009e4448de8803722cc12e8151073e32ba003c001104e2094410801b17462e245d2800716fa22cc01340078002209400d8ba5104e2e244108ba30cbe001c01f8b6f0c3e18740148ba716be22846da403f8c36002400c80590dce1a6c38c8e290a9a099409e8a2f058a2f5c5fa8143247e178a014c0290c36197c004861f0c3a2e9c5af88a11a86056401880358e6635a2018c8710522011c0188329003e3cbc3e7869b0e3203dc32b8df3026100c61489273106e07c438c9495006a0f6a014c65f06760e5c45a930916de187c5d391010206018c1464007803600044128ba510422e8c4138b89000e22d40134007800e0004413801b171220845d18825174a2adc2cd80310e32005c5b785f100122c2c0148ba71142009a01ac19b193500c6000801b104a2e944108ba30012209c5c480311e762e6a018c0010036001c55b859b0cbe20945d28821174600245858827171200d45d38031007e4c4c59180291f1606342f889d513b22dbc4b48dcd0ce6149402b9097065236ac77240578d3649cc6d8822919363b9201fc33b233500c600d800110422e8c4128ba5000e2adc2cd8035174e0024585882717122e4c00b8b6f0be200c40148969072e22d44ea910f04da0ed4578403580122c2c4508835221e316c2d88af1164600fc5af4031956e197c0048b0b174e00a419d88b51b62443c7724029a6262c8c8608f8a800f197c00d8001104a2e944108ba300122c2c4138b89005221dc45a88a116462e9c7c589d5125625a401888ef16be160c2b28563016e519422c88ef16be0d0484f88a1116a002492d869b194a3274378813d051e0ae479d850f00ea0f84659851f02d207441198847000d00c638c87310e662e4c59c8e471dda00545af40298002006c4128ba5104e2e24013c1591735006e00088271042009c5c5912925fe22c4077801b0e6e2f9476d802920e62ac2014c82710422e2c458910f001203940e78031170d006e0008827225220845c592ff01de10945bb800911622ccc2cb8029191e006c16885b5171e0854558802f188a0cec1cb884f072e340c3c6880106d6349a018c775051900be58e932f1116365200dc001104e20845c591291162323c567802901de2ddc599859725fe10940048b0516d22a1c5278a11034e170476d80e5068203ac09386f7170a51ac6eb846312e225d463d893b1806172c2e48f7d0db2047408f850903be23dc01788ff0842006c2ae40298002209c0778b77166644a44108b8b1162330c4588d09170a2bac0048b0525fe2da46478d05123e2b3c58e8e0f156224ac1b389d516b243a41688b8e804f0004412882100522ea4013872b006200d445e9149107a15042db8e2d0676) (ReplayFast.packedGroup 6 0x369a009d48d0d7e1b0c91f82e310320b0c9c29369084e15ec2bb80cf14da002a001c0070012006c00980290dee1c643998003002e01241a08db50b6a21dc45a88b3114214ac00e80311ede00d41db8132806b02cc7b140318d3a1dec06c87d706f23f649ca803109de1364010938503960152018c75b0ec21e7411a846513aa274c4eb892b126a37fc1ef83530df62be2014c0130036001c3eb88ef008601c401483290062074482d839d00a100c6018802919ba0afc194801b00260044477824d226e00941af81fc806300a400d8013002207c47134029803601c4009801103e223bc02180070fae00c401a869b027a00a4028c1d1203500d600d88ef002601c401888371142010c0048f3b0132005c1f6801c8027006c00480070fae1cc4a328db10b620264186833b212e0ca419f801310ee228401a803b009a116423a8471270a01444ca8067016e15e432c81772426084c7bc810b09a20b7c65781050d9d019e06c80070fae00045d092d725b227544ec89db125636746e688e107be27d4550848b15da2b7c3f386d480a3036443b80070fae20540f881cb090a39cc36486cb05d22e843b2843b014a06e40d7404d822a27bc2bb857d00ea452a01dc5b10e6236ac23c8f710a2a27ba01acdb1065216c4a32873100120164517869b018e12ca018c01311420cfc001801b002207c4018802d00b100c600d8003002207c404c80091e76004c450833f003a00b634d80298a3e11fc9094013867e006c00180990012001c3eb83c502b220d42d880130d360074014861b27ae001c3eb8009067e20d42d8809916f616041868ad3005a2c1c58f912302c63e64028402d800e000401a80668027006c00188350b6200440f884d30025007600387d72622000471f8b7b17424b5c00e85f10059004e00d8003106a16c400881f10b0205641e2833f061a026400480070fae1b244e786cb0eca1e3c21d84271fb2147c71f88510bde00745d080290c364f5c0038b7b000200c4009803522462c1a018caed15ce10e456f4013800e0004009892f1b9a441a014c159001200c46a14013800e1f5c71f93f305e60bc429880b70afe186c336898b131a38f46ff849917221b4c3f4401180261a84a57400380221a8416181cb24e620bc090839f195e000c36640118012001c008830d105e0cec194815900524f5c000873107f61c6400b8733000e00ec01a807315a500d62a28b21009a0e9458085f1006901ce003806796420a8c0268bfb1256251417f83f6809b10e4573403b8e661c645bc8b0715663c0c58f8b6b15a2448c0c691970be23eda014c7190e660044194882f02b20cec00480070fae022406c8ba11642222401d40118036409438c8733000e004434e86b503365234146837927ae00240148006806b2c0c57c8aa315822bec68b84a080534e3c584401d800e1f5c42b931101b20132008c01b03e21c6400b87330e621bdc00480070fae00d440d82c500da019c03e8877114220b401480d9002201cc00e85ef009a07cc097404d800e1f5c00092d725b227544eb89d9125636746ff8dcd07be4fcc21f8da7009a36a424540739fb20b544238072803b2ed4175401183e2001c3eb80a505ae00447b7801d25ae4b6405b89d513ae15ec4958d9d1bfe11641ef86d5087d01f6162809100fa0b5c7ad885080fb0bac03e839f195e2132048c6c105aa213a03ec2eb1fb2013c039c44b0d99019e1cb88b5194e0a347ad86c105d50136003800115a22b2c562861f1dfd00ee96c848913a900d60a4801a805b2c0458c8b2f02822b2a014d3110e661cc438c8abd16ea2e0c2548b28803b00041fd80070fae4b5c00e861b0aee116401489071202300c63886d526a64b62014c38b0c3e0eea00ec0070fae4b5c00083fb267627544eb89d9120a37fc6e6838b077610fc2f88eff0cde08f4589401b803a0ca415f802d24e6006c38c87330336007e039802501ba027440d401b803a0ca40169273003600a415f801f000e1f5c8878cdd0b820ffc126804703a600d4050805d073e0b94058806d02b607f201ac857000e1f5c988887300021a6c34e801725ae00947688859016e27544ec89691b9a15942728b570be22d52016c01b003a00a4194802d213e00d405980af195e01b434f813d0d8e112c03040358652427c8878067057e094c1728049108e00d40128cb3021a05bc25e403581920d7c0b8806c805b0074033801f10ae006c00387d700524c4443982bf0652002400086f70e321ccc00b8ed1006a15cc0128073016e0694711882d02b24cec96b89d513ae276471e89691b3a37fc6e6807d0aea00b42b28b21087e2814596848f0da900d6004801b003e007419480290e321ccc00b8035073e32bc7ec819b05c202bc366844b00c601b201ac8571da2066c00387d726220afc171812b013e074c0e5806d004a02dc40d825f06ca4cea014c2bf06520e5c45a8c5d0f46315473b82e30e321cc40e590470b81007600e834100520e5c45a8071013e213a014c029003a519400f88570036001c3eb9311162e2c6c58980010b06188c42b800901b233a44ea89690ac611644ec8dcd0682001c4138da71bce17c458f8f171632427c1e280690a3d00a600f88570012036400d80070fae4c440008029002e457476889d513b224ac4b48dcd006a1cc43998ef91f7e15d4a3493f31b4e)))) (q (q (ReplayFast.packedGroup 6 0x29ec6f1892f125618ac47889d516e6159c42d805908b2010200dc0030002209455d8011067649cc00d88c11079006e00180110e620cec3f98001104a2d8c00387d717024954920800300221cc419d87f3256e0f9c0008589104a004c56c801b259e0afc00e89d512d2158c2b28459016e00946598c9d23ca1efc5cf401d80221cc4001800700022094674885907462e7c3ce879f21ea32cc34e8b9703f24154069808a803700042c4882514be2a5c00380c11afa0c544bc89691bf22754774906517fa0bd442c83b903ae1e746b78b968027004439880030002209419f81d1053e4594746822f1b6249cc43b8abb0b022e045b180130fe6384495b9241003615944b489d519d24cdc5cf869d08d9006e05b80c1259e416c1fe8cb2802700044128b63170216048b28abb053e21dc19f80070fae2c9c463818d00320d6c5b984051316262430e8969127637242b183ef0b924b3c22c80b7099a0afc82d8cb30a7a3fcc433886908b608cc25f85228023000c00387d70026006c00e869b0022057419f81d1206e05a46f689cf09fa109c738801f010a008c01988c702121ef48a2879880471a6c86a82c102d237b427e833f08da40dc3f9806f25fa036c84881070461007e0ae80430b8223040194011803a1a6c00088250006006c5b1801300222cf400387d7003e00a400c8053045200b455d802306520afc66e94a90b821a1c33e8083118238e42f4402d800600044128b3d003e21dc00d8b630b0a00a400c92b700a62c3c009801d0d360044114808524822e7ca5492cf0a3e1b7c7534029803e21dc00e80010006209459e801b16c616140098011000e2dcc01480851702101430e90511316261c4b48c710ac60fbc22c80b70a3e327465983a310ce45a2014c001104a000c5b9801f10ee2cf40038ad90e26007400d8b630b0a004c0088abb00460ca466e824d0b82070445588c1256e2c9c631891918e223648b490db0cc5008e000882515b200f400387130b0a4b3c28f80c1062a11642b3897512f227b447e80570939007e000882500062b6400e869b167a006c5b1858500260044003910f106e03ac62d92cf0a3e0c3455d8b2708b203046a6803d12ea25e406688fd00ad007600088250006006c5b18013167a2e5c00e910f259e03ac55d804306ce0fb456c401d8002209400b8b73172e1614003887709364adc4558b81080a187479b401b8026000c0008825167a001c3eb88ef00860074593801b003e2b6419f81d1040608cc028826720b5007e0038001104a2e5c380801711de2aec1028029003e24840188dcd1702101414d401b803a00040018825002623bc0218011000e1f5c0198ad9003600640168329004500ce34d833f03a205a4119826900a1006e34d8001104a000c00e8b27167a004c4778abb0b3e001c3eb801b00622e047c184050a620a6c4c5898d123a38f46ff8032806316b4054401b80022094001801d002623bc0038205002207c43eb802d0652147c13e847f0b5a4e1400d402d907620dc2d688c6803b00040018825167a004c4778abb0b3e001c3eb833b20521fcc5c09255256e00745cb802d080a120c78a898b130e38f463888590f3a32744de845903a248143898ad8805b000c0008825167a40a4009833b0fe600745cb80070fae00c40168ad880630cec3f980530d3623bc021801103e207440b48ded03de087c4e789bd247e4f7c0c187d0805b004c19d87f3000600044128b3d205200745cb801103e2008ca548b9e804708140f8802c803b1b4400b80228027000c0008825167a1bdc38c87330026007400f8031006e2e7a018c001104a000c3998ad90e322e5c37b8b270052246461980030dee00044128719172e1ccc56c8b27005224645f08abb063600c419482bf033649cc07f4031800220940018ad9259e315c0f08da905e20b045cf879d074626546fb81f0805300044128abb063600f40038c631b1e07040eb81e101be4b3a00fc001104a2aec56c8017172e001c3eb92b72312008c8148b2723d2007c36b8da903ae4b3c87a8329223e0e8c0e0803f10b5007e00387d7000220945cb8017004640a48f492b71806275c00f82c12699008e95b80070fae00044128b81080a4954018401f9806275c4d2820d000220945cb80070fae462495b8ad9164e47a4631885b0382044a00ec0010006209459e801315761ccc56c8719172e2d8c1b392cf06520afc0cd9273003d004e000882500061c6400b8b730e662b645cb86f7167a001c3eb801316c61614231801d12ea25a4601898b17b61b64866918903ae4b3c0e390f5170210141e39045164d00760008825002e2dcc4d98023256e071c5c040138e66012438c8017000600044128b97167a001c6da887700263aec00e92cf005240a47de8b81080a4adc018c4831dfd00a634e83791b6a21dc2da83410e662b6438c8b97164e3b6458782c1132a4ddc0f881cb04920eb40ca828f0eb900762da8db506821ccc38c82bf1b2e03440ed840703464ddc01281b50a56521c03d868303fe15e2009c34100022094001801305820b8c0e581f1003726545cf401380063aec1a0948d0b6a000c0008825000e004c00d806b1fcd006e6da88770b6a0d0439980490e32005c5cb8b3d0d9a074c0e594ad03e2253c40d8c9b0aee4e1416c861b09b2045c030868303322e042028c5720d2) (q (ReplayFast.packedGroup 6 0x85464b89d513b224ac4b48dcd003a2ac42de80151c1e1cf41d98045034e160c4d98e551e7d00560008827000644a4004801116ee006c00b8425000e003c599801f00262e3c10a801d15622da45828b1d113e325c4e9893b0b96047c08e89d51b3a2e143eb902f150e284400a91650782069c56786d70f52051a00ec8270b3600ba009cb85163a2ddc44f8009160a1f5c4509085053e2b3c94391a300262ac41bc884f1cd61e0c0ab8d2706520a042168e0e8037004400088270006003c5999129001200745c780191142006a00ec0010006209c5bb800f16660ab4558859b003e1a8c392912900222c7400480070fae007419482bf19ba206c2d8903b22f21094017401d95621c945bb8aeb14462d642d8847919b6011c026401b8e4a0ab476f8f3d221e160476d808c80272c745bb889f159e1f5c5c291a31db22ac42b68aeb0b3606344a48cc31b9a16c476d866e802300044138003001e2ccc894801f116a0e5c76b828d1cd61e0c05f400f80060004413912900122c1400387d7091a004c0d38585003a21dc0118b1d06760e5c0168b8f110e006c5bb8b690c5601c4682938704862ac4567874300222bac15f87a30a6a0b8c1e191c308362a1434480b510aa003c0de402d800644a4000882700462c741cb833b003a21dc009848d000e1f5c02f8fcb0fe60e6473585c1012a02cc0cc90b1058a081a011c01d10ee000c89480070002209c44f8b7704ba007c22a9084803f000c9d1401d8002000c00981a70b0a123489480070fae209c00e8b8f003222845b4801f16ee3b6c21285311e6e19b49ce898b131226340ae8969127637fc5678c930ac6172422c84cd00462c7460f808f0eca1e746bc8b868047000c8948009000e1f5c02f828d0f06061200fc0030002209c00e8b8f2252001c3eb801f163a0e6402f401f80060004413801d171e44a400f861b1a861e7412e8765038e2ac44508013034e12340048b05000e008c5c284630e021b544d18d9d11e226bc6a6840d15d62b3c88780391985008e3ce88710fae057468d8acf192642946b88aeb135e24ac345401f8006071c89488a10002004c0d38585091a002400387d7104e06b441c883704861d0c8ba805f039e0fa408782ee803b000c000882700462da400e82fb170d007600191290002209c0118009003a4cbc58e80070026069c2c28de5160a2a1c5278a1116ee45e42988ce9003e27544e989d713b2276c2fd85ff12d224d46ff8dcd11c23e543398187186200b41bd83eb17d21e9c333402d86aa0d4c7aa8123121e244446a823711ad008e0008827000644a4004801d265e001c00981a70b0a171c24d850b170a27644ed8dcd00462ddc2129050804723840008827000644a4004932f163a2c1400388b302ba2b3c943802306f240441f88aeb06360b1c5584023800644a44598001104e008a00ec0010006004c0d38585104e44a400388b500362da424d8b850472341400e8399170d0076000882722520e5c24685c1216239ac5c3401ba1ce2e1a009c48d000644a400387d70002209c0098b8f003a0cec8148397116a3c745bb8887003610f45b48ca91956214498c8bf4803b000c0008827225200745bb88b3170e00a68428093009e0972011c093170d007600380030002209c0098b8f163a22248948009265e123458287d70cbe14c42cb801b003a2da42a680290bde17ec2ff80231f16275c4ec89db1bfe37344708673031a2ac4477801501861bdc5758acf250e356418787d9011d008e0019129000e00044138b1d111200249978b05150e293c508861b0c4e18a401185e71862216c08c89d313ae24d46ff83551ad61fb2014c001104e000c8948009160a004c5c78b1d000e22242988597003a2da42a687d7091a006c997801f0c36008c42d89d713b237fc6e6808f05362b3c0618ab080471e745c386a321da3a746f98f8d09c201b200fc4a51f15007664b861f0be2129200dc65f002e085421282228027000c0008827170e000c000882700262c742469129114236d49e78ab10abe002400387d7196a42145c285ef00362bac140801d16ee33b412e863d048e09bc049401d8622001c38080030002209c8948009160a2a1c5278a110a62227c0c6829b1316264c4958e3d1b3a23846a782f107ee0fcc14e80bd017207941be818f0daa12643d084411861006e6d78db712e6002a009c0032252001c3eb805f00e21bdc01b401181820c546be8d9b1dd1000e008946500022094001801315b200443988007003636c42d8830d06760ca441a8b27259e21dc00e8031256e0ec400f80b7229e24ac4ea885b0f3a1e7c7b88b96803f0ec40038001104a007c49589d510ba216c30d879f044e2e5a00fc3b119a62fec0eb8c35172d00760088731003616c441a8877000636c419492cf0002209419d8b27061a004c0238abb15b2001c3eb8b81007601342cd818d172e005c22c870303c2101436c899d1346269463d8dcd041a37e433a8d8f05ea149407484190961006e0018001104a2aec0098ad900221cc400387d716c6162400d8b27003a2e047c1818d003e443c463801916e60d6c30e898b132625a4470856521b6465a00fc0070fae3e0c000882517022c9c55d8b630b124b3c116801916e610142a9401d800220940018b270b12004439880070fae16dc66e80a9259e4adc8f480c10762) (ReplayFast.packedGroup 6 0x2c34009801916e210dc00a801716c22ecc30e80050da21a6c00d8af3003e4bdc5928dc9074a0c3c00e8b3b0e360e2409f802317c2236448984ab05e6158c2e481d9018a255a011c30f074a0a8c4c3891912823cfc22985290a5e02044738bcf00560774104401f8d3607441cb88a720fa440442791c3032232bc360835902a6086420b401b800648c4009801b186e00044108003057e4a74002869b00122dfc009801916e2005c5b0861d1766005421b800b161a074456b81d32462001c3eb92f7164a0a8c00e8b3b0e360e241cf8079157206343378989132624ec47085cb148a0d3c7d3401da08a234c047401b8002208400192311f024a72002c003000220840048b7f002600645b8801716c218745d9801524624a740e88ad7000e2e5400d87031bae0afc59d801d000a32bc35d86c10d8a01e464d80470b863f7200ec0011042000c00b8b61172a00245bf801300322dc430e8015253a074456b80070e062ecc6ea846708d2006c15f843700162c340e58a5b14422a4c91887d7072e0b6c97b8b25004a02dc1f7897112ea25a449d8c031316172c7d086d708a6047c4688ea2800b000c00088210012005c5d9801516c24a740e88ad7000e2e543818b7f002600645b8861d1bae2cec6ea846708d2116400d82bf086e48c40e581c114422a4c427885310ee229c59282a3003a184c03c8ab9031a0c6c337898b123a25a41058565000a02ea00ec2bf09f613dc8c6832705ca009407d80fd0985005e001923100260064005929d000220840e581d1000e1f5c0f8801700360afc64d899522be1aec89b80d705b60b7c42980a3029a04ec32884d6803700044108003253a074456b8007172a1c0c00a80132462002c5868af31b5226946fc8a75164a229c0ac8b9c802f000c94e80011042072c0f880152462004c00c800b161a074456b81c100122dfc00385331c4e0b1416982d505b22bcc03691f71f3a1bdc36186c10e3602441c388531676012443b88a709e22c9430983a5061e023c0a989af123a24ac63182f31bb62ae200ac003000220843ce8b9d000648c40098019000220840058b0d253a074456b81cb03a60704003877b0d3a0564a56875d10ee229c11a896121f6092c59280770546124436386f7002a2bcc1878f7306f23dbc27890bd18762e546a38a74802b326c0ce81f1268d004e0058003253a000441081cb03a600245bf9231000e2eac44380130f3a1e7c5ca8b9d0d361dec24a94ad0eba2dc421b84cd0496187c2e48077127612444c482bd1b4e2cea009c00700060004410800916fe2eac443800b24624a745ce877b0d3a1254a568b71086e13340ea400b80064a74000882124623e0400180011042070494e81d103a6072c91880ed071a0b040038009001e004c59287d711922b5c15180152216053403084f109f61b1c37b8b9d15ae34e43b0875b22e21e743de87c3172a433c00581c502e60c2c57940158006001c3eb92310002208494e80ed0012004c4648b25001e074c8858bf516e217bc160838d03a22b5c0e58b7f14422a4c6638d1f083a07b41d1886707aa2bcc0c8800b10361d6c187850303e2133427890bd16c22ecc61d861d172a172449d82b280270004410800700064a74918800901da003c0e9910b17ea2dc42f7887705820e340e88ad703962dfc4538bab0c3e004c663841d0746100c42e82e513aa27640ab8d9d1b9a01846d384fb09e22cec363875b0e361bdc3ce8b951b522594579401380060004410800916fe48c48858bf516e2187c2f7929d01da21dc08c814d0b96018449d84f113a621643ce8086801f1a745ce4009800220840018b9d000220840019231253a02245d580070ef61a740ac839910ee2c940048f6f0c0a1a1c33c8d0b0c1a2dc412a81d3027a3cb437b800f002a2c340098ad702d21cd45ca8b3b089e038421584270aee2d8200ad3230482146c2484013800e0a8c0008821000628845498827104a0eac01389d313ae24d46ff8d710fde13a43b889a711e60df408d8354801f1a743ce879f14922e5438d923e8013000c000882124620e64592929d02b221dc34e80891756001c1bc838d073e2c341d580091572003c56b82a306360fc44a18941126a31c41a98de9046a1e745f7400f800220840019231071a2c341d58379253a1a743bd800703a205a46fd8021172a1cd400a400980060004410923107322c9494e808917560e3458683ab02b221241cf837910ee1a743bd80070012003c579801315ae074419e806900422e5400ad23f0f3e1d8401382351e3d004e1bc82a320223dcc4a0823518e22fbc3ce8de8801f000c94e9231000220841c6800701122eac0ac887707322c9442480091e760e7434e877b0fae0c9c0078b9502d2389c12f801103e201b405780c90d19004634e81cb230209cc0ed8062801f00044108003064e0afc94e9231071a001c0448bab02b221dc1cc8b251092002479d8b3b161a0eac7ec87d70da226fc3a3845908c64efc5b0844b13fa16bc0f8935080130e3458683ab1fb20e7c1ce83790d3a1dec2dc8389089a14ec04d871b0042140456b8b9503960b6c17084d905463b643cf806d15e6009c06489db022223840c083f48007000c894801f001222cc0144009803e000c000882700222c740078b3322520024582800716ee227c00d8b85002e2da42128013171e))) (q (q (ReplayFast.packedGroup 4 0xea41bd837d1d8e0054504401b8002208400180070fae4a749188009001e001415f82e905c60c9c11280a5001610dc4a289990aba005621d8014803303b468f88c8802b000c0008821253a48c4002800c801f001c3eb8003253a48c400088210012002c0028015195e003c00b81050019005e65788170d9a0edc429400f800648c494e8015195e00147ec800f102e0b0c162814b0d99003e000882100064a7400780011042000c00b8b6115e62c94918838d161a0e947ec84e706f2001c94e8009000a1f5c0058437002a32bc97b8b7f0d9a1b2440d843b089a1bdc0f88b3b00322ae400d8ad705460c3c7b99011046a25140df892b1205006e0008003104200245bf8597000e14c43eb929d2462002c21b8b2525ee00141029111014a15744b3896d00fe24cc6ff82a106a6095c3f84019831a0c440e14017800600044108af3164a48c41c68b0d1fb20e741bc929d002a32bc00387d70012002c97b80050abe3f2400b869b22be2e540578ed922222b5a00bc003253a000441080070fae48c4004800b000a157c03186cd09de445c5ce401580060004410929d246200141cf816b22be2e74009c39f00b61dec7b7802126020b0c032400b803223241e2400580060004410800916fe296c5108a9324624a7400387d7038207440e98ad70016) (ReplayFast.packedGroup 3 0x1c1cb800500124a74005877b0d3a00841398104801f00044108003253a48c4002804a8017000c938400780060004410929d2462003c15f8007001200143eb800b086e00541cf8caf071a0e747ec801116fe4bdc5928b7106f22ae400c8ad7064a08744ca8b9c80230afc19392f1015e457c36686c9089a112c0369181002206fc1818289049d0066151859b031a29144a48dcd053619bc59d861b0c3a11345b086cd0d9e2054256915e802b00044108003001e0afc00480070fae4a74918800b086e2c9497b800516fe296c510905b05d20b8c56b80a5061a0c9c1518ab9044a50fc0c68019161a006c8cb83f90532)) (q (ReplayFast.packedGroup 1 0xc94e923100161e3c02e800f000e0e5c002800908de005c082400b800648c40038397000a002494e8011102e002c7b782730026184a008c0032462) (ReplayFast.packedGroup 0 0x1923100022084002929d001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095566 : (runProg 6 (evenMask 217) (s1095566,get4 s1095566 0) p1095566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h53 h58 h90 h106 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095566 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z949,(R Z3917 u106 106),Z949,Z949⟩,Z1619,Z2354⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3269,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z3998,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,Z2469⟩,⟨⟨Z561,Z3432,Z561,Z561⟩,⟨Z1365,Z4081,Z1365,Z1365⟩,Z1952,Z2653⟩,⟨⟨Z739,Z3739,Z739,Z739⟩,⟨(R u90 Z1508 90),Z4145,(R u90 Z1508 90),(R u90 Z1508 90)⟩,Z2223,Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u58 (R u57 Z2949 57) 58),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z990,Z3933,Z990,Z990⟩,(R u1 Z1647 1),Z2387⟩,⟨⟨(R u65 Z412 65),Z3291,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1178,Z4017,Z1178,Z1178⟩,Z1825,(R u121 Z2523 121)⟩,⟨⟨(R Z601 u5 5),Z3514,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1395,(R Z4097 u53 53),Z1395,Z1395⟩,(R u71 Z2004 71),Z2679⟩,⟨⟨Z786,Z3789,Z786,Z786⟩,⟨Z1531,(R Z4161 u53 53),Z1531,Z1531⟩,Z2239,Z2812⟩⟩,⟨⟨⟨Z163,(R u58 Z3176 58),Z163,Z163⟩,⟨Z1039,Z3956,Z1039,Z1039⟩,Z1704,Z2416⟩,⟨⟨Z484,Z3309,Z484,Z484⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4034,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1846,Z2580⟩,⟨⟨(R u6 Z635 6),Z3614,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u90 Z1417 90),(R Z4113 u106 106),(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2054,Z2695⟩,⟨⟨Z845,Z3862,Z845,Z845⟩,Z1564,(R Z2271 u106 106),Z2845⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3236 u59 59),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1091 70),Z3976,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1752,Z2444⟩,⟨⟨Z525,Z3339,Z525,Z525⟩,⟨(R u90 Z1312 90),Z4065,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1895,Z2624⟩,⟨⟨(R u7 Z691 7),Z3658,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1460,Z4129,Z1460,Z1460⟩,Z2177,(R Z2751 u125 125)⟩,⟨⟨Z907,Z3898,Z907,Z907⟩,Z1584,Z2320,Z2867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2906,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z3921,Z972,Z972⟩,Z1624,Z2363⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3273,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),Z4002,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1797,Z2474⟩,⟨⟨Z568,Z3437,Z568,Z568⟩,⟨(R Z1373 u123 123),(R Z4085 u53 53),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1974 7),Z2659⟩,⟨⟨Z752,Z3759,Z752,Z752⟩,⟨(R u90 Z1512 90),Z4149,(R u90 Z1512 90),(R u90 Z1512 90)⟩,Z2227,Z2792⟩⟩,⟨⟨⟨Z88,Z3052,Z88,Z88⟩,⟨Z998,Z3937,Z998,Z998⟩,(R u65 Z1673 65),Z2392⟩,⟨⟨Z434,Z3295,Z434,Z434⟩,⟨Z1194,(R Z4021 u106 106),Z1194,Z1194⟩,Z1830,(R u121 Z2531 121)⟩,⟨⟨Z610,Z3574,Z610,Z610⟩,⟨(R u90 Z1405 90),Z4101,(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2019,Z2683⟩,⟨⟨Z791,Z3817,Z791,Z791⟩,⟨Z1537,Z4165,Z1537,Z1537⟩,Z2243,Z2823⟩⟩,⟨⟨⟨Z189,Z3200,Z189,Z189⟩,⟨Z1048,Z3960,Z1048,Z1048⟩,Z1722,Z2421⟩,⟨⟨Z503,Z3315,Z503,Z503⟩,⟨(R u121 Z1257 121),Z4038,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1850,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3618,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1421,(R Z4117 u106 106),Z1421,Z1421⟩,Z2062,Z2727⟩,⟨⟨Z878,Z3868,Z878,Z878⟩,Z1569,(R (R Z2297 u41 41) u61 61),Z2850⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3247,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1099 70),Z3980,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,Z2453⟩,⟨⟨Z529,Z3353,Z529,Z529⟩,⟨(R (R u90 Z1320 90) u122 122),Z4069,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R u6 Z1921 6),Z2632⟩,⟨⟨Z709,Z3708,Z709,Z709⟩,⟨Z1468,Z4133,Z1468,Z1468⟩,(R Z2195 u59 59),Z2765⟩,⟨⟨Z926,Z3903,Z926,Z926⟩,Z1595,(R Z2326 u125 125),Z2880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2910,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z3925,Z976,Z976⟩,Z1634,(R Z2376 u106 106)⟩,⟨⟨(R u65 Z396 65),Z3277,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),Z4008,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1801,Z2483⟩,⟨⟨Z576,Z3446,Z576,Z576⟩,⟨Z1381,Z4089,Z1381,Z1381⟩,(R u71 Z1991 71),Z2665⟩,⟨⟨Z766,Z3763,Z766,Z766⟩,⟨Z1517,(R Z4153 u53 53),Z1517,Z1517⟩,Z2231,Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3097,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z3942,Z1002,Z1002⟩,(R u65 Z1681 65),Z2401⟩,⟨⟨(R u90 Z453 90),Z3301,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1204,Z4025,Z1204,Z1204⟩,Z1835,Z2560⟩,⟨⟨Z619,Z3579,Z619,Z619⟩,⟨Z1409,Z4105,Z1409,Z1409⟩,Z2028,Z2687⟩,⟨⟨(R u65 Z826 65),Z3829,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1541,Z2257,Z2836⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3207 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1055 u69 69),Z3966,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1742,Z2427⟩,⟨⟨Z510,Z3319,Z510,Z510⟩,⟨(R u90 Z1296 90),Z4042,(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1879,Z2594⟩,⟨⟨(R u70 Z673 70),Z3641,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1449 u25 25),(R Z4121 u106 106),(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R u121 Z2106 121),Z2736⟩,⟨⟨(R u90 Z886 90),Z3881,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1573,Z2304,Z2856⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3260 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1105,Z3988,Z1105,Z1105⟩,Z1774,Z2459⟩,⟨⟨Z550,Z3376,Z550,Z550⟩,⟨(R (R Z1344 u25 25) u59 59),Z4073,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1940 70),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3718,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1477 u125 125),Z4137,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2205,(R Z2778 u53 53)⟩,⟨⟨Z933,Z3909,Z933,Z933⟩,Z1609,Z2330,Z2885⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z984,(R Z3929 u53 53),Z984,Z984⟩,Z1638,(R Z2381 u106 106)⟩,⟨⟨(R u65 Z405 65),Z3281,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1168,Z4012,Z1168,Z1168⟩,Z1820,Z2487⟩,⟨⟨Z580,Z3508,Z580,Z580⟩,⟨Z1385,Z4093,Z1385,Z1385⟩,(R u71 Z1999 71),Z2675⟩,⟨⟨Z777,Z3778,Z777,Z777⟩,⟨Z1522,Z4157,Z1522,Z1522⟩,Z2235,Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z3950,Z1032,Z1032⟩,Z1687,Z2412⟩,⟨⟨Z477,Z3305,Z477,Z477⟩,⟨Z1213,Z4029,Z1213,Z1213⟩,Z1840,Z2571⟩,⟨⟨(R Z628 u69 69),Z3595,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u90 Z1413 90),Z4109,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2045,Z2691⟩,⟨⟨(R u65 Z834 65),Z3858,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1558,Z2267,Z2840⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3232 u59 59) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1073 6),Z3972,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2432⟩,⟨⟨Z519,Z3331,Z519,Z519⟩,⟨(R u90 Z1303 90),Z4046,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1884,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3652,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1455,Z4125,Z1455,Z1455⟩,Z2135,Z2745⟩,⟨⟨Z900,Z3885,Z900,Z900⟩,Z1579,Z2311,Z2861⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3265,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),(R Z3993 u106 106),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1780,Z2464⟩,⟨⟨Z554,Z3384,Z554,Z554⟩,⟨Z1353,Z4077,Z1353,Z1353⟩,(R u70 Z1947 70),Z2648⟩,⟨⟨(R u71 Z729 71),Z3724,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1481,Z4141,Z1481,Z1481⟩,(R Z2219 u123 123),Z2783⟩,⟨⟨Z942,Z3913,Z942,Z942⟩,Z1613,Z2335,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2902,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R Z3918 u106 106),Z950,Z950⟩,Z1620,Z2357⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3270,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z3999,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1794,Z2471⟩,⟨⟨Z562,Z3433,Z562,Z562⟩,⟨(R Z1370 u123 123),Z4082,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1958,Z2654⟩,⟨⟨Z745,Z3746,Z745,Z745⟩,⟨Z1509,Z4146,Z1509,Z1509⟩,Z2224,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u58 (R u57 Z2951 57) 58),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z993,Z3934,Z993,Z993⟩,(R u1 Z1653 1),Z2388⟩,⟨⟨Z417,Z3292,Z417,Z417⟩,⟨Z1181,Z4018,Z1181,Z1181⟩,Z1826,(R u121 Z2525 121)⟩,⟨⟨(R Z602 u5 5),Z3515,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u90 Z1402 90),Z4098,(R u90 Z1402 90),(R u90 Z1402 90)⟩,Z2005,Z2680⟩,⟨⟨Z787,Z3791,Z787,Z787⟩,⟨Z1534,Z4162,Z1534,Z1534⟩,Z2240,Z2813⟩⟩,⟨⟨⟨Z164,(R Z3182 u61 61),Z164,Z164⟩,⟨Z1041,(R Z3957 u106 106),Z1041,Z1041⟩,Z1705,Z2418⟩,⟨⟨Z486,Z3311,Z486,Z486⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4035,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1847,Z2583⟩,⟨⟨(R u6 Z648 6),Z3615,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1418,(R Z4114 u106 106),Z1418,Z1418⟩,Z2059,Z2696⟩,⟨⟨(R u90 Z873 90),Z3863,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1565,(R Z2272 u106 106),Z2846⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3237 u59 59) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1093 70),Z3977,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1754,Z2445⟩,⟨⟨Z526,Z3341,Z526,Z526⟩,⟨(R (R u90 Z1317 90) u122 122),(R Z4066 u106 106),(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,(R Z1900 u69 69),Z2626⟩,⟨⟨(R u7 Z694 7),Z3660,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1462,Z4130,Z1462,Z1462⟩,(R (R Z2191 u41 41) u59 59),(R Z2752 u125 125)⟩,⟨⟨Z911,Z3900,Z911,Z911⟩,Z1585,(R Z2323 u125 125),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2907,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z3922,Z973,Z973⟩,Z1625,Z2365⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3274,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4003,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1798,Z2479⟩,⟨⟨Z570,Z3439,Z570,Z570⟩,⟨(R Z1374 u123 123),Z4086,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1976 7),Z2660⟩,⟨⟨Z755,Z3760,Z755,Z755⟩,⟨(R u90 Z1513 90),Z4150,(R u90 Z1513 90),(R u90 Z1513 90)⟩,Z2228,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3077 u59 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z999,Z3938,Z999,Z999⟩,(R u65 Z1675 65),Z2394⟩,⟨⟨(R Z442 u26 26),Z3296,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨Z1196,Z4022,Z1196,Z1196⟩,Z1831,(R u121 Z2532 121)⟩,⟨⟨Z612,Z3575,Z612,Z612⟩,⟨Z1406,(R Z4102 u106 106),Z1406,Z1406⟩,Z2022,Z2684⟩,⟨⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1538,Z4166,Z1538,Z1538⟩,Z2254,Z2833⟩⟩,⟨⟨⟨Z190,Z3204,Z190,Z190⟩,⟨(R Z1051 u69 69),Z3962,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2422⟩,⟨⟨Z504,Z3316,Z504,Z504⟩,⟨(R u121 Z1258 121),Z4039,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1851,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3619,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1426,(R (R Z4118 u53 53) u106 106),Z1426,Z1426⟩,Z2063,Z2729⟩,⟨⟨(R u90 Z880 90),Z3874,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1570,(R (R Z2299 u41 41) u61 61),Z2853⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3257,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1100 70),Z3982,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1769,Z2455⟩,⟨⟨Z533,Z3372,Z533,Z533⟩,⟨(R (R u90 Z1321 90) u122 122),Z4070,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u6 Z1925 6),Z2639⟩,⟨⟨(R u71 Z714 71),Z3710,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1471,Z4134,Z1471,Z1471⟩,Z2200,Z2766⟩,⟨⟨Z928,Z3904,Z928,Z928⟩,Z1599,(R Z2327 u125 125),Z2881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2911,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z3926,Z977,Z977⟩,Z1635,(R Z2377 u106 106)⟩,⟨⟨(R u65 Z399 65),Z3278,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1158,Z4009,Z1158,Z1158⟩,Z1803,Z2484⟩,⟨⟨Z577,Z3467,Z577,Z577⟩,⟨Z1382,Z4090,Z1382,Z1382⟩,(R u71 Z1993 71),Z2666⟩,⟨⟨Z769,Z3764,Z769,Z769⟩,⟨(R u90 Z1518 90),Z4154,(R u90 Z1518 90),(R u90 Z1518 90)⟩,Z2232,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3098,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1003,Z3943,Z1003,Z1003⟩,(R u65 Z1682 65),Z2409⟩,⟨⟨(R u90 Z459 90),Z3302,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1207,Z4026,Z1207,Z1207⟩,Z1836,(R Z2564 u49 49)⟩,⟨⟨Z622,Z3589,Z622,Z622⟩,⟨Z1410,Z4106,Z1410,Z1410⟩,Z2039,Z2688⟩,⟨⟨(R u65 Z828 65),Z3830,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1544,Z2258,Z2837⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3209 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1056 u69 69),Z3967,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1743 u106 106),Z2429⟩,⟨⟨Z512,Z3320,Z512,Z512⟩,⟨(R u90 Z1297 90),(R Z4043 u53 53),(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1880,Z2613⟩,⟨⟨(R u70 Z674 70),Z3644,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4122 u106 106),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u121 Z2107 121),Z2738⟩,⟨⟨(R u90 Z889 90),Z3882,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1575,Z2306,Z2857⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3262 u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,Z3990,Z1110,Z1110⟩,Z1775,Z2460⟩,⟨⟨Z551,Z3378,Z551,Z551⟩,⟨(R (R Z1345 u25 25) u59 59),Z4074,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3719,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1478 u125 125),Z4138,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2209,Z2780⟩,⟨⟨Z935,Z3910,Z935,Z935⟩,Z1610,Z2331,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z986,(R Z3930 u53 53),Z986,Z986⟩,Z1639,Z2382⟩,⟨⟨(R u65 Z408 65),Z3282,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1170,Z4013,Z1170,Z1170⟩,Z1821,(R u121 Z2516 121)⟩,⟨⟨Z590,Z3509,Z590,Z590⟩,⟨Z1392,Z4094,Z1392,Z1392⟩,(R u71 Z2000 71),Z2676⟩,⟨⟨Z778,Z3784,Z778,Z778⟩,⟨Z1523,(R Z4158 u53 53),Z1523,Z1523⟩,Z2236,Z2805⟩⟩,⟨⟨⟨Z141,(R (R Z3102 u122 122) u123 123),Z141,Z141⟩,⟨Z1034,Z3951,Z1034,Z1034⟩,Z1693,Z2413⟩,⟨⟨Z478,Z3306,Z478,Z478⟩,⟨Z1214,Z4030,Z1214,Z1214⟩,Z1841,Z2574⟩,⟨⟨(R Z630 u69 69),Z3596,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u90 Z1414 90),Z4110,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2048,Z2692⟩,⟨⟨(R u65 Z835 65),Z3859,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1561,Z2268,Z2841⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3233 u59 59) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z3973,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1748,Z2433⟩,⟨⟨Z521,Z3333,Z521,Z521⟩,⟨(R u90 Z1306 90),Z4047,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1886,(R Z2619 u59 59)⟩,⟨⟨Z682,Z3653,Z682,Z682⟩,⟨Z1456,Z4126,Z1456,Z1456⟩,(R u58 Z2137 58),(R Z2747 u125 125)⟩,⟨⟨Z902,Z3886,Z902,Z902⟩,Z1581,Z2313,Z2862⟩⟩,⟨⟨⟨Z315,Z3266,Z315,Z315⟩,⟨(R u7 Z1122 7),(R Z3994 u106 106),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1783,Z2465⟩,⟨⟨Z555,Z3385,Z555,Z555⟩,⟨Z1354,Z4078,Z1354,Z1354⟩,(R u70 Z1949 70),Z2650⟩,⟨⟨(R u71 Z730 71),Z3733,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1483,(R Z4142 u53 53),Z1483,Z1483⟩,(R Z2220 u123 123),Z2784⟩,⟨⟨Z945,Z3914,Z945,Z945⟩,Z1614,Z2340,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2903,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,Z3919,Z951,Z951⟩,Z1622,Z2358⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3271,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),Z4000,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1795,Z2472⟩,⟨⟨Z563,Z3434,Z563,Z563⟩,⟨(R Z1371 u123 123),Z4083,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1965 7),Z2656⟩,⟨⟨Z746,Z3756,Z746,Z746⟩,⟨Z1510,Z4147,Z1510,Z1510⟩,Z2225,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u58 (R u57 Z2952 57) 58),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z995,Z3935,Z995,Z995⟩,(R (R Z1661 u41 41) u49 49),Z2389⟩,⟨⟨Z421,Z3293,Z421,Z421⟩,⟨Z1184,Z4019,Z1184,Z1184⟩,Z1827,(R u121 Z2528 121)⟩,⟨⟨Z607,Z3546,Z607,Z607⟩,⟨(R u90 Z1403 90),Z4099,(R u90 Z1403 90),(R u90 Z1403 90)⟩,Z2011,Z2681⟩,⟨⟨Z789,Z3792,Z789,Z789⟩,⟨Z1535,Z4163,Z1535,Z1535⟩,Z2241,Z2814⟩⟩,⟨⟨⟨Z187,Z3198,Z187,Z187⟩,⟨Z1043,(R Z3958 u106 106),Z1043,Z1043⟩,Z1707,Z2419⟩,⟨⟨Z490,Z3313,Z490,Z490⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4036,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1848,Z2586⟩,⟨⟨(R u6 Z650 6),Z3616,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1419,(R Z4115 u106 106),Z1419,Z1419⟩,Z2060,Z2697⟩,⟨⟨Z875,Z3864,Z875,Z875⟩,Z1566,(R Z2275 u106 106),Z2847⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3245,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1095 70),Z3978,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1757,Z2449⟩,⟨⟨Z527,Z3351,Z527,Z527⟩,⟨(R (R u90 Z1318 90) u122 122),Z4067,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R Z1901 u69 69),Z2627⟩,⟨⟨(R u7 Z697 7),Z3663,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1465,Z4131,Z1465,Z1465⟩,(R (R Z2193 u41 41) u59 59),Z2753⟩,⟨⟨Z913,Z3901,Z913,Z913⟩,Z1586,Z2324,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2908,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,Z3923,Z974,Z974⟩,Z1626,Z2369⟩,⟨⟨Z368,Z3275,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4004,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,Z2480⟩,⟨⟨Z574,Z3443,Z574,Z574⟩,⟨Z1375,Z4087,Z1375,Z1375⟩,(R u7 Z1978 7),Z2663⟩,⟨⟨Z758,Z3761,Z758,Z758⟩,⟨(R u90 Z1514 90),Z4151,(R u90 Z1514 90),(R u90 Z1514 90)⟩,Z2229,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,Z3940,Z1000,Z1000⟩,(R u65 Z1676 65),Z2395⟩,⟨⟨Z448,Z3297,Z448,Z448⟩,⟨Z1198,Z4023,Z1198,Z1198⟩,Z1833,Z2537⟩,⟨⟨Z613,Z3577,Z613,Z613⟩,⟨Z1407,Z4103,Z1407,Z1407⟩,Z2023,Z2685⟩,⟨⟨(R u65 Z821 65),Z3826,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1539,Z4167,Z1539,Z1539⟩,Z2255,Z2834⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3205 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),Z3964,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2424⟩,⟨⟨Z506,Z3317,Z506,Z506⟩,⟨(R u121 Z1260 121),Z4040,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1852,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3620,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1428,(R Z4119 u106 106),Z1428,Z1428⟩,(R u121 Z2102 121),Z2730⟩,⟨⟨(R u90 Z882 90),Z3875,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1571,(R (R Z2302 u41 41) u61 61),Z2854⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3258 u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1102 70),Z3986,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1772,Z2456⟩,⟨⟨Z534,Z3373,Z534,Z534⟩,⟨Z1322,Z4071,Z1322,Z1322⟩,(R u70 Z1935 70),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3712,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1475,(R Z4135 u53 53),Z1475,Z1475⟩,Z2201,Z2767⟩,⟨⟨Z929,Z3905,Z929,Z929⟩,Z1604,(R Z2328 u125 125),Z2883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2942 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z978,Z3927,Z978,Z978⟩,Z1636,(R Z2378 u106 106)⟩,⟨⟨(R u65 Z402 65),Z3279,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1163,Z4010,Z1163,Z1163⟩,Z1804,Z2485⟩,⟨⟨Z578,Z3470,Z578,Z578⟩,⟨Z1383,(R Z4091 u106 106),Z1383,Z1383⟩,(R u71 Z1994 71),Z2667⟩,⟨⟨Z772,Z3775,Z772,Z772⟩,⟨(R u90 Z1519 90),Z4155,(R u90 Z1519 90),(R u90 Z1519 90)⟩,Z2233,Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3099 u122 122) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1004,Z3944,Z1004,Z1004⟩,(R u65 Z1684 65),Z2410⟩,⟨⟨(R Z469 u106 106),Z3303,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1210,(R Z4027 u53 53),Z1210,Z1210⟩,Z1837,Z2568⟩,⟨⟨Z625,Z3591,Z625,Z625⟩,⟨Z1411,Z4107,Z1411,Z1411⟩,Z2042,Z2689⟩,⟨⟨(R u65 Z830 65),Z3831,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,Z2259,Z2838⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3210 u122 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1057,Z3968,Z1057,Z1057⟩,(R Z1744 u106 106),Z2430⟩,⟨⟨Z513,Z3321,Z513,Z513⟩,⟨(R u90 Z1300 90),Z4044,(R u90 Z1300 90),(R u90 Z1300 90)⟩,Z1881,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3645,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4123,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u121 Z2109 121),Z2739⟩,⟨⟨Z894,Z3883,Z894,Z894⟩,Z1576,Z2307,Z2858⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3263 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z3991,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1777,Z2461⟩,⟨⟨Z552,Z3380,Z552,Z552⟩,⟨(R (R Z1346 u25 25) u59 59),Z4075,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1944 70),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3721,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1479 u125 125),Z4139,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2214,Z2781⟩,⟨⟨Z937,Z3911,Z937,Z937⟩,Z1611,Z2332,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u58 (R u57 Z2947 57) 58),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z987,Z3931,Z987,Z987⟩,Z1640,Z2383⟩,⟨⟨(R u65 Z409 65),Z3283,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1172,Z4014,Z1172,Z1172⟩,Z1823,(R u121 Z2519 121)⟩,⟨⟨Z596,Z3510,Z596,Z596⟩,⟨Z1393,Z4095,Z1393,Z1393⟩,(R u71 Z2002 71),Z2677⟩,⟨⟨Z781,Z3786,Z781,Z781⟩,⟨(R u90 Z1525 90),(R Z4159 u53 53),(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2237,Z2806⟩⟩,⟨⟨⟨Z161,(R Z3104 u122 122),Z161,Z161⟩,⟨Z1035,Z3952,Z1035,Z1035⟩,Z1695,Z2414⟩,⟨⟨Z480,Z3307,Z480,Z480⟩,⟨Z1215,Z4031,Z1215,Z1215⟩,Z1842,Z2577⟩,⟨⟨(R Z632 u69 69),Z3610,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u90 Z1415 90),Z4111,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2049,Z2693⟩,⟨⟨(R u65 Z837 65),Z3860,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1562,Z2269,Z2843⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3234 u59 59) u61 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1086 70),Z3974,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1749,Z2434⟩,⟨⟨Z522,Z3335,Z522,Z522⟩,⟨(R u90 Z1307 90),Z4063,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1889,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z686,Z3654,Z686,Z686⟩,⟨Z1457,(R Z4127 u53 53),Z1457,Z1457⟩,(R Z2139 u41 41),(R Z2748 u125 125)⟩,⟨⟨Z903,Z3896,Z903,Z903⟩,Z1582,Z2315,Z2863⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3267,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),Z3995,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2467⟩,⟨⟨Z557,Z3386,Z557,Z557⟩,⟨Z1356,(R Z4079 u106 106),Z1356,Z1356⟩,(R u70 Z1950 70),Z2651⟩,⟨⟨(R u71 Z732 71),Z3735,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1484,Z4143,Z1484,Z1484⟩,(R Z2221 u123 123),Z2785⟩,⟨⟨Z947,Z3915,Z947,Z947⟩,Z1617,Z2341,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z2905,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z957,Z3920,Z957,Z957⟩,Z1623,Z2359⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3272,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),Z4001,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1796,Z2473⟩,⟨⟨Z566,Z3436,Z566,Z566⟩,⟨(R Z1372 u123 123),Z4084,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1971 7),Z2657⟩,⟨⟨Z749,Z3758,Z749,Z749⟩,⟨Z1511,(R Z4148 u53 53),Z1511,Z1511⟩,Z2226,Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u58 (R u57 Z2954 57) 58),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z996,Z3936,Z996,Z996⟩,(R u65 Z1670 65),Z2390⟩,⟨⟨Z425,Z3294,Z425,Z425⟩,⟨Z1191,Z4020,Z1191,Z1191⟩,Z1828,(R u121 Z2529 121)⟩,⟨⟨Z609,Z3572,Z609,Z609⟩,⟨(R u90 Z1404 90),Z4100,(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z2016,Z2682⟩,⟨⟨Z790,Z3816,Z790,Z790⟩,⟨Z1536,Z4164,Z1536,Z1536⟩,Z2242,Z2815⟩⟩,⟨⟨⟨Z188,Z3199,Z188,Z188⟩,⟨Z1045,Z3959,Z1045,Z1045⟩,Z1718,Z2420⟩,⟨⟨Z493,Z3314,Z493,Z493⟩,⟨(R u121 Z1255 121),(R Z4037 u106 106),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1849,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3617,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1420,(R Z4116 u106 106),Z1420,Z1420⟩,Z2061,Z2698⟩,⟨⟨(R u90 Z876 90),Z3866,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1567,Z2276,Z2849⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3246,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1097 70),Z3979,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2450⟩,⟨⟨Z528,Z3352,Z528,Z528⟩,⟨(R (R u90 Z1319 90) u122 122),Z4068,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1905,Z2630⟩,⟨⟨(R u7 Z704 7),Z3707,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1466,Z4132,Z1466,Z1466⟩,(R (R Z2194 u41 41) u59 59),Z2764⟩,⟨⟨Z916,Z3902,Z916,Z916⟩,Z1587,(R Z2325 u125 125),Z2878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2909,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z3924,Z975,Z975⟩,Z1630,Z2371⟩,⟨⟨(R u1 Z379 1),Z3276,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),(R Z4006 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,Z2482⟩,⟨⟨Z575,Z3445,Z575,Z575⟩,⟨Z1380,Z4088,Z1380,Z1380⟩,(R u71 Z1988 71),Z2664⟩,⟨⟨Z760,Z3762,Z760,Z760⟩,⟨Z1516,Z4152,Z1516,Z1516⟩,Z2230,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1001,Z3941,Z1001,Z1001⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨(R u90 Z450 90),Z3300,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨Z1200,Z4024,Z1200,Z1200⟩,Z1834,Z2541⟩,⟨⟨Z616,Z3578,Z616,Z616⟩,⟨Z1408,Z4104,Z1408,Z1408⟩,Z2025,Z2686⟩,⟨⟨(R u65 Z824 65),Z3828,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1540,Z2256,Z2835⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3206 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),Z3965,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1741 u106 106),Z2425⟩,⟨⟨Z507,Z3318,Z507,Z507⟩,⟨(R u121 Z1261 121),Z4041,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R Z1875 u5 5) u53 53),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3623,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1431,(R Z4120 u106 106),Z1431,Z1431⟩,(R u121 Z2104 121),Z2733⟩,⟨⟨Z884,Z3880,Z884,Z884⟩,Z1572,Z2303,Z2855⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3259 u123 123) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1103 70),Z3987,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1773,Z2458⟩,⟨⟨Z537,Z3375,Z537,Z537⟩,⟨Z1330,(R Z4072 u53 53),Z1330,Z1330⟩,(R u70 Z1938 70),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3716,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1476 u125 125),Z4136,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2203,Z2768⟩,⟨⟨Z931,Z3906,Z931,Z931⟩,Z1608,Z2329,Z2884⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z2943 121),Z35,Z35⟩,⟨Z981,Z3928,Z981,Z981⟩,Z1637,(R Z2380 u106 106)⟩,⟨⟨(R u65 Z403 65),Z3280,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1167,Z4011,Z1167,Z1167⟩,Z1809,Z2486⟩,⟨⟨Z579,Z3472,Z579,Z579⟩,⟨Z1384,Z4092,Z1384,Z1384⟩,(R u71 Z1997 71),Z2674⟩,⟨⟨Z775,Z3776,Z775,Z775⟩,⟨(R u90 Z1520 90),Z4156,(R u90 Z1520 90),(R u90 Z1520 90)⟩,Z2234,Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1009,Z3946,Z1009,Z1009⟩,(R u65 Z1685 65),Z2411⟩,⟨⟨Z474,Z3304,Z474,Z474⟩,⟨Z1212,Z4028,Z1212,Z1212⟩,Z1839,Z2570⟩,⟨⟨(R Z627 u69 69),Z3593,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u90 Z1412 90),(R Z4108 u53 53),(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2043,Z2690⟩,⟨⟨(R u65 Z832 65),Z3854,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1553,Z2266,Z2839⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3211,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1067 6),(R Z3970 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1745 u106 106),Z2431⟩,⟨⟨Z516,Z3327,Z516,Z516⟩,⟨(R u90 Z1301 90),Z4045,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1883,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3651,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4124,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R Z2112 u106 106),Z2742⟩,⟨⟨Z898,Z3884,Z898,Z898⟩,Z1578,Z2309,Z2859⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3264,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z3992,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1778,Z2462⟩,⟨⟨Z553,Z3382,Z553,Z553⟩,⟨(R Z1347 u59 59),Z4076,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1946 70),Z2647⟩,⟨⟨(R u71 Z727 71),Z3722,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1480 u125 125),Z4140,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2217 u123 123),Z2782⟩,⟨⟨Z939,Z3912,Z939,Z939⟩,Z1612,Z2333,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u58 (R u57 Z2948 57) 58),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z989,Z3932,Z989,Z989⟩,(R u1 Z1644 1),Z2385⟩,⟨⟨(R u65 Z411 65),Z3284,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1176,Z4015,Z1176,Z1176⟩,Z1824,(R u121 Z2522 121)⟩,⟨⟨Z599,Z3512,Z599,Z599⟩,⟨Z1394,Z4096,Z1394,Z1394⟩,(R u71 Z2003 71),Z2678⟩,⟨⟨Z784,Z3787,Z784,Z784⟩,⟨(R u90 Z1526 90),(R Z4160 u53 53),(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2238,Z2811⟩⟩,⟨⟨⟨Z162,Z3158,Z162,Z162⟩,⟨Z1037,Z3954,Z1037,Z1037⟩,Z1696,Z2415⟩,⟨⟨Z481,Z3308,Z481,Z481⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4033,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1843,Z2579⟩,⟨⟨Z633,Z3613,Z633,Z633⟩,⟨(R u90 Z1416 90),Z4112,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2051,Z2694⟩,⟨⟨Z840,Z3861,Z840,Z840⟩,Z1563,(R Z2270 u106 106),Z2844⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3235 u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1089 70),Z3975,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,Z2435⟩,⟨⟨Z524,Z3337,Z524,Z524⟩,⟨(R u90 Z1309 90),Z4064,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1892,Z2623⟩,⟨⟨(R u7 Z688 7),Z3656,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1459,Z4128,Z1459,Z1459⟩,Z2170,(R Z2750 u125 125)⟩,⟨⟨Z905,Z3897,Z905,Z905⟩,Z1583,Z2317,Z2865⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3268,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),Z3996,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,Z2468⟩,⟨⟨Z559,Z3412,Z559,Z559⟩,⟨Z1360,Z4080,Z1360,Z1360⟩,(R u70 Z1951 70),Z2652⟩,⟨⟨Z735,Z3737,Z735,Z735⟩,⟨Z1485,Z4144,Z1485,Z1485⟩,(R Z2222 u123 123),Z2786⟩,⟨⟨Z948,Z3916,Z948,Z948⟩,Z1618,Z2342,Z2897⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095566 ok1095566)
