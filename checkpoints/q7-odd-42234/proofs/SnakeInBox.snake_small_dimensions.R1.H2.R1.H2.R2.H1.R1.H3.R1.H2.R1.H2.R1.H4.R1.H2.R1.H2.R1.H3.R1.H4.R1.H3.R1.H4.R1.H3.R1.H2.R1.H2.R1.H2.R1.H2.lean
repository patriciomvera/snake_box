import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2466235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303956185305) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 3441023) (lf 56628540203047) (lf 56628540203047)) (lf 35738356162593) (lf 68725987057755)) (node (node (lf 1302663) (lf 141304359002337) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 15033171975) (lf 11611234469) (lf 11611234469)) (lf 48933703852103) (lf 9371954918370892693662)) (node (node (lf 31337759301641) (lf 3490073) (lf 31337759301641) (lf 31337759301641)) (node (lf 12617810068) (lf 109962437656616) (lf 12617810068) (lf 12617810068)) (lf 5302214727) (lf 132506789159081)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (node (lf 35738222026797) (lf 138552693194836) (lf 35738222026797) (lf 35738222026797)) (lf 999917878962077846) (lf 140203907735759))) (node (node (node (lf 172037) (lf 140754468831420) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582308) (lf 12214902838) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197728417) (lf 121510733455517)) (node (node (lf 1204243) (lf 141303956119745) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 11274616849) (lf 4228243499) (lf 4228243499)) (lf 8560262138234951729288) (lf 141302345490641)) (node (node (lf 7969714099905612644488) (lf 3375401) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515577) (lf 119858981978166) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 129758144315562)) (node (node (lf 53328528793625) (lf 3342687) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953559197) (lf 139652607492186) (lf 12953559197) (lf 12953559197)) (lf 66526426865689) (lf 111225898279995991999184944))) (node (node (node (lf 1122313) (lf 17249067231) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 1089638) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 53332690034767)) (node (node (lf 117108525670547) (lf 3350935) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 15033171985) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 15839592612)) (node (node (lf 120409073885339) (lf 3506487) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288719513) (lf 131953878499386) (lf 106115288719513) (lf 106115288719513)) (lf 132506252353741) (lf 16980484331)) (node (node (lf 8264866511433774596240) (lf 3441003) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 69823350956063) (lf 136355548954736) (lf 69823350956063) (lf 69823350956063)) (lf 123709622493337) (lf 141303419314385))) (node (node (node (lf 9887797121271134814212) (lf 70927023808577) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167022243) (lf 10201653272) (lf 129205167022243) (lf 129205167022243)) (lf 47834058006599) (lf 123710025195735)) (node (node (lf 47832447049751) (lf 3162383) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766697) (lf 102264782405656) (lf 106114751766697) (lf 106114751766697)) (lf 14027432139) (lf 62129454243881)) (node (node (lf 12684861595) (lf 3178821) (lf 12684861595) (lf 12684861595)) (node (lf 34638710399003) (lf 117661166649416) (lf 34638710399003) (lf 34638710399003)) (lf 118761551593620) (lf 69826572574823)) (node (node (lf 11611185315) (lf 3252619) (lf 11611185315) (lf 11611185315)) (lf 140200686117023) (lf 1558297154291458122) (lf 2089175)))) (node (node (node (node (lf 1204357) (lf 1153058409375531192) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 57349) (lf 100616656707747) (lf 100616656707747)) (lf 96718788228421268288241696) (lf 53332555767885)) (node (node (lf 1695903) (lf 141304358969537) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 15704342535) (lf 12685025453) (lf 12685025453)) (lf 99135754527523827993837576) (lf 53332689952801)) (node (node (lf 84628054252200188107210772) (lf 3277083) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638307581975) (lf 123156577386536) (lf 34638307581975) (lf 34638307581975)) (lf 100949364644900102929465414) (lf 61030211084331)) (node (node (lf 10805829783) (lf 3359063) (lf 10805829783) (lf 10805829783)) (node (lf 11658900734477227884572) (lf 14362132566) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 66526426882133) (lf 1144046262788374734))) (node (node (node (lf 1220741) (lf 1153060608667254972) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678565896) (lf 12885991488) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933595480224) (lf 139103322218709)) (node (node (lf 1234000593027235859) (lf 9482770506747171569856) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 91277957943850287122169894) (lf 12482723857) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829979623499) (lf 123709622460577)) (node (node (lf 7969822190145161560200) (lf 3522857) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772715033) (lf 131953610063926) (lf 31339772715033) (lf 31339772715033)) (lf 53331750395977) (lf 62129722712141)) (node (node (lf 53330676293661) (lf 3473761) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980091053) (lf 136354475212896) (lf 16980091053) (lf 16980091053)) (lf 66526426767385) (lf 111225898279994892218925104))) (node (node (node (lf 110512261243017) (lf 17114718431) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 16107217008) (lf 58827831861283) (lf 58827831861283)) (lf 13490495683) (lf 69825498701911)) (node (node (lf 14295441557) (lf 3514795) (lf 14295441557) (lf 14295441557)) (node (lf 35737416605737) (lf 15704342545) (lf 35737416605737) (lf 35737416605737)) (lf 981897982156300482) (lf 61029942616135)) (node (node (lf 120409073868947) (lf 3440955) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526441) (lf 109964048269376) (lf 12953526441) (lf 12953526441)) (lf 8855446076609906966672) (lf 139104127639725)) (node (node (lf 2885984291) (lf 3244397) (lf 2885984291) (lf 2885984291)) (node (lf 69823216705583) (lf 139654620758136) (lf 69823216705583) (lf 69823216705583)) (lf 136904298930377) (lf 9445818464107210014928))) (node (node (node (lf 1417373) (lf 70926889590897) (lf 1417373) (lf 1417373)) (node (lf 1053944578930204834) (lf 12214919222) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630151012419) (lf 123710025162959)) (node (node (lf 118207768879251) (lf 3293455) (lf 118207768879251) (lf 118207768879251)) (node (lf 7084346957107568115856) (lf 117657945423896) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027432133) (lf 66528037642313)) (node (node (lf 14832378013) (lf 3424585) (lf 14832378013) (lf 14832378013)) (node (lf 11584834534455803985946) (lf 128656283091016) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 52232775721031) (lf 69826572574767)) (node (node (lf 11611218085) (lf 3449251) (lf 11611218085) (lf 11611218085)) (lf 140200551866543) (lf 122610379350219) (lf 2039929)))) (node (node (node (node (lf 1335431) (lf 8389369917) (lf 1335431) (lf 1335431)) (node (lf 819750800968704134) (lf 1187845) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691421881) (lf 68725987057693)) (node (node (lf 139273) (lf 141304224751857) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 16643981319) (lf 15906349229) (lf 15906349229)) (lf 128107132035271) (lf 106390194929471083827036192)) (node (node (lf 88520954929301) (lf 3359011) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579666835849238) (lf 136350717116456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040730831) (lf 1630363545496281130)) (node (node (lf 12819095707) (lf 3490135) (lf 12819095707) (lf 12819095707)) (node (lf 106115557187741) (lf 138552827412566) (lf 106115557187741) (lf 106115557187741)) (lf 53332287348761) (lf 1144045712696787118))) (node (node (node (lf 73735) (lf 69826438225983) (lf 73735) (lf 73735)) (node (lf 101716705222793) (lf 14228168788) (lf 101716705222793) (lf 101716705222793)) (lf 4765294659) (lf 139103053717709)) (node (node (lf 84672462880915) (lf 3162371) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040468655) (lf 13422362641) (lf 16040468655) (lf 16040468655)) (lf 12175328513094859710530) (lf 9445746397716005126304)) (node (node (lf 50031738707987) (lf 3326251) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023593) (lf 105565599039546) (lf 66524816023593) (lf 66524816023593)) (lf 101553310987325458780586000) (lf 68727060930637)) (node (node (lf 87046201075363972919820304) (lf 3359079) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244535) (lf 16107044966) (lf 35738356244535) (lf 35738356244535)) (lf 119311441764505) (lf 141303419363561))) (node (node (node (lf 237585) (lf 1153061708313116862) (lf 237585) (lf 237585)) (node (lf 102816082665643) (lf 16912523388) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 52232909938767)) (node (node (lf 17044108140563) (lf 3211529) (lf 17044108140563) (lf 17044108140563)) (node (lf 91882494582086001678942224) (lf 16643981329) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5167996997) (lf 1612349146718330950)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (node (lf 16711622825) (lf 123158187999296) (lf 16711622825) (lf 16711622825)) (lf 6241820693) (lf 139104396091597)) (node (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (lf 106115691405495) (lf 9150593986187843240136) (lf 9445818464106941382832))) (node (node (node (lf 253969) (lf 70926889525313) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 13422362631) (lf 3020251173) (lf 3020251173)) (lf 118210990497987) (lf 140202833862815)) (node (node (lf 7895918115861830975622) (lf 3195157) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827363070096) (lf 128653061865496) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906480325) (lf 16712081641)) (node (node (lf 8117414157133615939732) (lf 3162443) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399583387) (lf 139651399532616) (lf 103916399583387) (lf 103916399583387)) (lf 1540279456911376406) (lf 69826438324303)) (node (node (lf 25841275035683) (lf 3187075) (lf 25841275035683) (lf 25841275035683)) (lf 7084410014100092207262) (lf 122060556427466) (lf 8120901689)))) (node (node (node (node (lf 1597603) (lf 141304224653501) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 10201636888) (lf 26940786663433) (lf 26940786663433)) (lf 106115691389089) (lf 139103322218715)) (node (node (lf 1187977) (lf 141304224686273) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 17046683655) (lf 3288719399) (lf 3288719399)) (lf 128107668971721) (lf 123710025212065)) (node (node (lf 101715631349909) (lf 3227941) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639127) (lf 105565330604086) (lf 12416639127) (lf 12416639127)) (lf 14966972615) (lf 131407411765419)) (node (node (lf 14966841503) (lf 3490139) (lf 14966841503) (lf 14966841503)) (node (lf 16980091067) (lf 128657491050586) (lf 16980091067) (lf 16980091067)) (lf 53332287332425) (lf 62129856913457))) (node (node (node (lf 1122439) (lf 14093889002892771967038) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 14630821978) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277955) (lf 9298154428528259072156)) (node (node (lf 86321931657363) (lf 3227907) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 14362001425) (lf 12819226791) (lf 12819226791)) (lf 129206509478091) (lf 15906709669)) (node (node (lf 102815008792731) (lf 3359031) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639145) (lf 119859250413626) (lf 12416639145) (lf 12416639145)) (lf 132505178595529) (lf 16175177963)) (node (node (lf 123705863938201) (lf 3506535) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738356211759) (lf 131957099724906) (lf 35738356211759) (lf 35738356211759)) (lf 136903762043081) (lf 141303419347177))) (node (node (node (lf 368645) (lf 70927023841377) (lf 368645) (lf 368645)) (node (lf 129205167038635) (lf 1187847) (lf 129205167038635) (lf 129205167038635)) (lf 7822338331541218279556) (lf 69825364451359)) (node (node (lf 47830836387863) (lf 3244301) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 17046683665) (lf 132503030849709) (lf 132503030849709)) (lf 7315529805) (lf 1612349146650951718)) (node (node (lf 6241394717) (lf 3473729) (lf 6241394717) (lf 6241394717)) (node (lf 136902151184537) (lf 136352327729216) (lf 136902151184537) (lf 136902151184537)) (lf 119311307415701) (lf 9298240007368015970476)) (node (node (lf 1315075282931302404) (lf 3457393) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 106115691372719) (lf 1794139) (lf 1024085))) (node (node (node (lf 9961593105864873607174) (lf 70926620958785) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 14362001415) (lf 7315267629) (lf 7315267629)) (lf 963880284776317062) (lf 140202699612367)) (node (node (lf 18143619768341) (lf 3375385) (lf 18143619768341) (lf 18143619768341)) (node (lf 12684927125) (lf 139648178307096) (lf 12684927125) (lf 12684927125)) (lf 5436465227) (lf 16712016041)) (node (node (lf 4228128799) (lf 3359055) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844155546) (lf 14227914836) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610110881943) (lf 110621361578709332567638062)) (node (node (lf 56628003282983) (lf 3441021) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588483047582) (lf 122060489179290) (lf 17249018041))))) (node (node (node (node (node (lf 286725) (lf 141303956185273) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 3473791) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738221944865) (lf 53332555816989)) (node (node (lf 1433735) (lf 141304359002305) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 15033491552) (lf 12684992683) (lf 12684992683)) (lf 99135754527527676485877828) (lf 9371950412022486253726)) (node (node (lf 48929945346057) (lf 3522841) (lf 48929945346057) (lf 48929945346057)) (node (lf 103366442385556) (lf 116559507521576) (lf 103366442385556) (lf 103366442385556)) (lf 7449731147) (lf 136904835670185)) (node (node (lf 6375596055) (lf 3375445) (lf 6375596055) (lf 6375596055)) (node (lf 35738222026781) (lf 139652204838996) (lf 35738222026781) (lf 35738222026781)) (lf 1777753) (lf 140203907735727))) (node (node (node (lf 303109) (lf 140754468700348) (lf 303109) (lf 303109)) (node (lf 89464347790445215167578120) (lf 12482723845) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7121298999747529801888) (lf 139103053766861)) (node (node (lf 1543675923) (lf 141303419248833) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 11275477032) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769480) (lf 123710025113761)) (node (node (lf 7969822190145161576596) (lf 3408169) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953558569) (lf 123157516910646) (lf 35737953558569) (lf 35737953558569)) (lf 53331750412361) (lf 130857655943338)) (node (node (lf 53330676293663) (lf 3375457) (lf 53330676293663) (lf 53330676293663)) (node (lf 16980123837) (lf 15033221216) (lf 16980123837) (lf 16980123837)) (lf 66526963769417) (lf 111225344864161882050265136))) (node (node (node (lf 40134926082057) (lf 17249067199) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 15704342533) (lf 1400875) (lf 1400875)) (lf 11953868503918561476612) (lf 69825498701915)) (node (node (lf 14295408787) (lf 3416479) (lf 14295408787) (lf 14295408787)) (node (lf 35737416622121) (lf 15033573472) (lf 35737416622121) (lf 35737416622121)) (lf 129206509461699) (lf 15570862244)) (node (node (lf 102815008776339) (lf 3522871) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184567) (lf 136351925076026) (lf 136902151184567) (lf 136902151184567)) (lf 132506252353737) (lf 15906726093)) (node (node (lf 8265006124671624773776) (lf 3457387) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 34638576148527) (lf 138554572243056) (lf 34638576148527) (lf 34638576148527)) (lf 136903762026697) (lf 141303419314353))) (node (node (node (lf 1286289) (lf 70927023743073) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 11274616839) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 123710025195727)) (node (node (lf 84023517546408279781031942) (lf 3211535) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833321) (lf 105563317338136) (lf 132503030833321) (lf 132503030833321)) (lf 13758980293) (lf 66527500755017)) (node (node (lf 14832345243) (lf 3195205) (lf 14832345243) (lf 14832345243)) (node (lf 34638576050203) (lf 119860189937736) (lf 34638576050203) (lf 34638576050203)) (lf 120960574849172) (lf 62129856897103)) (node (node (lf 11611185315) (lf 3375481) (lf 11611185315) (lf 11611185315)) (lf 105015911309487) (lf 1558297154291458074) (lf 2089143)))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 1105925) (lf 100617059360931) (lf 100617059360931)) (lf 96718788228421268288176160) (lf 68725987057749)) (node (node (lf 1695919) (lf 141304358904033) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 15704580202) (lf 15906250925) (lf 15906250925)) (lf 99135754527527676485877768) (lf 106390194929471084095537232)) (node (node (lf 84628054252196339615170568) (lf 3178785) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1396149973103861798) (lf 11275124776) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14027448523) (lf 59930564976683)) (node (node (lf 12819112095) (lf 3408215) (lf 12819112095) (lf 12819112095)) (node (lf 11658900736126696652828) (lf 128657222615126) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 48934106603545) (lf 1144046262788374702))) (node (node (node (lf 1351813) (lf 2089087) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 13422362629) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933327044768) (lf 123709890928797)) (node (node (lf 10134659219) (lf 9482770506746634698944) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 12483436602) (lf 11879702699) (lf 11879702699)) (lf 58829979639883) (lf 9445746397716005191888)) (node (node (lf 1269787) (lf 3195179) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 136351656640566) (lf 66524279136297) (lf 66524279136297)) (lf 62127843418185) (lf 62129722712109)) (node (node (lf 53330676293657) (lf 3490145) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980091037) (lf 138553498501216) (lf 16980091037) (lf 16980091037)) (lf 123709622509781) (lf 132507192107241))) (node (node (node (lf 6198790635083801870468) (lf 17114718399) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 16643981317) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 53332690001951)) (node (node (lf 14295474325) (lf 3547567) (lf 14295474325) (lf 14295474325)) (node (lf 62125695672361) (lf 15704662122) (lf 62125695672361) (lf 62125695672361)) (lf 1053955576194228418) (lf 61029942616103)) (node (node (lf 837756402579759250) (lf 3522875) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526425) (lf 116561118134336) (lf 12953526425) (lf 12953526425)) (lf 8855446076609906933904) (lf 16980517101)) (node (node (lf 2886000675) (lf 3309933) (lf 2886000675) (lf 2886000675)) (node (lf 69823216705567) (lf 139654889193596) (lf 69823216705567) (lf 69823216705567)) (lf 123709622395033) (lf 9445818464107210014896))) (node (node (node (lf 1679517) (lf 70926889590881) (lf 1679517) (lf 1679517)) (node (lf 1053944579064422562) (lf 12483354682) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 140202833862871)) (node (node (lf 100615985504407) (lf 3326223) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855234388183685070992) (lf 119856968712216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832771277) (lf 66528037642281)) (node (node (lf 12684861589) (lf 3457353) (lf 12684861589) (lf 12684861589)) (node (lf 1414164371814563866) (lf 131954818023496) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 48934106488855) (lf 69826438324327)) (node (node (lf 1384613) (lf 3473785) (lf 1384613) (lf 1384613)) (lf 140200551866527) (lf 122610379350171) (lf 8658034793)))) (node (node (node (node (lf 1597575) (lf 68726792364093) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 1089553) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691421857) (lf 105181121517887267174711324)) (node (node (lf 270353) (lf 141304224751841) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 16644104312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906183) (lf 106390194929469984315408416)) (node (node (lf 119307280507017) (lf 3391779) (lf 119307280507017) (lf 119307280507017)) (node (lf 1396149973036613654) (lf 138549740404776) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 13893198023) (lf 13355938164705535279146)) (node (node (lf 14966579355) (lf 3539287) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472891) (lf 139652339056726) (lf 139101174472891) (lf 139101174472891)) (lf 66526426882121) (lf 1974385))) (node (node (node (lf 188423) (lf 1720445434923434078) (lf 188423) (lf 188423)) (node (lf 128105521225897) (lf 14362001413) (lf 128105521225897) (lf 128105521225897)) (lf 5033730115) (lf 139103053717661)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 13422960712) (lf 11745452199) (lf 11745452199)) (lf 12175328519691929477186) (lf 9445746397715736690848)) (node (node (lf 10404224882845128286226) (lf 3522863) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524816023577) (lf 109963645616186) (lf 66524816023577) (lf 66524816023577)) (lf 101553901283135817486237712) (lf 68727060930605)) (node (node (lf 123705863954585) (lf 3408231) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356244527) (lf 16643981414) (lf 35738356244527) (lf 35738356244527)) (lf 123709622509769) (lf 132507192074449))) (node (node (node (lf 368657) (lf 2105473) (lf 368657) (lf 368657)) (node (lf 129204361732267) (lf 17046683653) (lf 129204361732267) (lf 129204361732267)) (lf 13758963909) (lf 69825364451415)) (node (node (lf 30238247673875) (lf 3227913) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494649641645491191824) (lf 16644186232) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7315497035) (lf 1612349146718330918)) (node (node (lf 4093878299) (lf 3375425) (lf 4093878299) (lf 4093878299)) (node (lf 16711622809) (lf 12885737536) (lf 16711622809) (lf 16711622809)) (lf 12544200349672429617172) (lf 139104396091565)) (node (node (lf 11476983971) (lf 3375473) (lf 11476983971) (lf 11476983971)) (lf 106115691405487) (lf 8265118743802991411352) (lf 9445818463007429755056))) (node (node (node (lf 385041) (lf 70926889394241) (lf 385041) (lf 385041)) (node (lf 4094009387) (lf 13422878792) (lf 4094009387) (lf 4094009387)) (lf 118211393167559) (lf 122610245099727)) (node (node (lf 7896026205551489900678) (lf 3227925) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685090981) (lf 131951596797976) (lf 12685090981) (lf 12685090981)) (lf 15906611405) (lf 16175145161)) (node (node (lf 1302559) (lf 3195211) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 117661971955796) (lf 105015911211163) (lf 105015911211163)) (lf 12617996333166656798742) (lf 69826438324271)) (node (node (lf 30239321546787) (lf 3219847) (lf 30239321546787) (lf 30239321546787)) (lf 9371810785588751548590) (lf 122060556427418) (lf 13872528070709319761976)))) (node (node (node (node (lf 873787397950718084) (lf 141304224522429) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128487) (lf 11274616837) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744825) (lf 123709890977949)) (node (node (lf 1319057) (lf 141304224555201) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 17046757502) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769540) (lf 123710025179345)) (node (node (lf 119307817394325) (lf 3162407) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (lf 16040714439) (lf 130857723322570)) (node (node (lf 8191210140627843104918) (lf 3539291) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021037) (lf 131956025983066) (lf 139100906021037) (lf 139100906021037)) (lf 66526963769429) (lf 62129856716849))) (node (node (node (lf 1237127) (lf 14093889002892771967038) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 15033171973) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624713411) (lf 9298167940976408625308)) (node (node (lf 10268876947) (lf 3252619) (lf 10268876947) (lf 10268876947)) (node (lf 16040452263) (lf 14362484822) (lf 16040452263) (lf 16040452263)) (lf 120410282221763) (lf 15637979301)) (node (node (lf 120407194837147) (lf 3408183) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639129) (lf 123157785346106) (lf 12416639129) (lf 12416639129)) (lf 132506252353743) (lf 139104396091627)) (node (node (lf 123708011454621) (lf 3539303) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356211743) (lf 136355146301546) (lf 35738356211743) (lf 35738356211743)) (lf 119311441666201) (lf 132507057856721))) (node (node (node (lf 630789) (lf 70927023841345) (lf 630789) (lf 630789)) (node (lf 102816082649251) (lf 1105937) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 69825364418639)) (node (node (lf 47832447000599) (lf 3260685) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783081) (lf 17046839422) (lf 106114751783081) (lf 106114751783081)) (lf 6241755205) (lf 1908841)) (node (node (lf 4093878293) (lf 3522881) (lf 4093878293) (lf 4093878293)) (node (lf 136901614182553) (lf 138551351017536) (lf 136901614182553) (lf 136901614182553)) (lf 121510330671253) (lf 1957999)) (node (node (lf 95119098552483) (lf 3482023) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372703) (lf 52233044189259) (lf 2089209))) (node (node (node (lf 1302673) (lf 70926084087873) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 14362402902) (lf 4094009381) (lf 4094009381)) (lf 963883583378350214) (lf 140202699612319)) (node (node (lf 18143619768329) (lf 3408153) (lf 18143619768329) (lf 18143619768329)) (node (lf 12617973924) (lf 100066832859176) (lf 12617973924) (lf 12617973924)) (lf 5436465223) (lf 15638012073)) (node (node (lf 6375612447) (lf 3490127) (lf 6375612447) (lf 6375612447)) (node (lf 103366643761306) (lf 128657088397396) (lf 103366643761306) (lf 103366643761306)) (lf 14564384967) (lf 140203907735787)) (node (node (lf 56628540153895) (lf 3359103) (lf 56628540153895) (lf 56628540153895)) (lf 9371806279240076607646) (lf 1810525) (lf 16712016089))))) (node (node (node (node (node (lf 548869) (lf 141303956054201) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 3506559) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 70922862469153) (lf 68725718605909)) (node (node (lf 1695879) (lf 141304358969585) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 835591) (lf 15906218155) (lf 15906218155)) (lf 99135164195684672269221896) (lf 1843297)) (node (node (lf 48932092846103) (lf 3162395) (lf 48932092846103) (lf 48932092846103)) (node (lf 1499191) (lf 117659019165736) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 1117024664621220008)) (node (node (lf 6375858207) (lf 3391829) (lf 6375858207) (lf 6375858207)) (node (lf 68723839311931) (lf 119861129461846) (lf 68723839311931) (lf 68723839311931)) (lf 53332287348821) (lf 140203773485263))) (node (node (node (lf 565253) (lf 1153060608667254972) (lf 565253) (lf 565253)) (node (lf 89464347826474012186542088) (lf 12483338298) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595545776) (lf 139103053766813)) (node (node (lf 1812111379) (lf 9482770506747171700960) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 12214255633) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443753096) (lf 141302345474265)) (node (node (lf 7969822186296669536392) (lf 3424553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558553) (lf 12214648886) (lf 35737953558553) (lf 35737953558553)) (lf 62127843434569) (lf 1941613)) (node (node (lf 35736342732825) (lf 3408225) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472877) (lf 128657893703776) (lf 139101174472877) (lf 139101174472877)) (lf 53332287234073) (lf 111225898279995991998988336))) (node (node (node (lf 79790579942186610048679940) (lf 141304358887615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 15704563818) (lf 58827831877675) (lf 58827831877675)) (lf 112713432342723) (lf 53332690034719)) (node (node (lf 10537345173) (lf 3449251) (lf 10537345173) (lf 10537345173)) (node (lf 62125695688745) (lf 835601) (lf 62125695688745) (lf 62125695688745)) (lf 129207314800843) (lf 15839297700)) (node (node (lf 120407194820755) (lf 3359035) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107875993) (lf 138550948364346) (lf 101717107875993) (lf 101717107875993)) (lf 8265082710607389065360) (lf 15906726061)) (node (node (lf 1335331) (lf 3506539) (lf 1335331) (lf 1335331)) (node (lf 34638576148511) (lf 139654083887216) (lf 34638576148511) (lf 34638576148511)) (lf 119311307448473) (lf 132506789224625))) (node (node (node (lf 1417361) (lf 70927023743041) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 11275395112) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687899719) (lf 140202833862875)) (node (node (lf 87421443301523) (lf 3244303) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607917) (lf 109961363914776) (lf 132504104607917) (lf 132504104607917)) (lf 14832738507) (lf 66527500754985)) (node (node (lf 10805813397) (lf 3375433) (lf 10805813397) (lf 10805813397)) (node (lf 1414164371881812010) (lf 123158724870216) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 990910679573102740) (lf 62129856897071)) (node (node (lf 1351843) (lf 3408249) (lf 1351843) (lf 1351843)) (lf 105015911309471) (lf 1558296054712582170) (lf 1761463)))) (node (node (node (node (lf 1597573) (lf 8389501021) (lf 1597573) (lf 1597573)) (node (lf 783718705347707014) (lf 1089543) (lf 783718705347707014) (lf 783718705347707014)) (lf 96718788228421268019740704) (lf 53332555767837)) (node (node (lf 927837191354318982) (lf 141304358904001) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 16107044871) (lf 12684992677) (lf 12684992677)) (lf 99135754527527676485861384) (lf 106389051217826615441096736)) (node (node (lf 84628054252200188107210760) (lf 3211553) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1396149973103861782) (lf 128654135607336) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14027448519) (lf 61030076604459)) (node (node (lf 14966595743) (lf 3424599) (lf 14966595743) (lf 14966595743)) (node (lf 12953559227) (lf 131955757547606) (lf 12953559227) (lf 12953559227)) (lf 53332287348809) (lf 1080995317913600174))) (node (node (node (lf 1613957) (lf 70927023726655) (lf 1613957) (lf 1613957)) (node (lf 128104984289447) (lf 13422862408) (lf 128104984289447) (lf 128104984289447)) (lf 9445602263833815416992) (lf 139103322218701)) (node (node (lf 10403094675) (lf 9482770504547611443392) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 12885426193) (lf 11879702695) (lf 11879702695)) (lf 58829979607107) (lf 8302034753247350751392)) (node (node (lf 50031738724379) (lf 3260715) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136281) (lf 138550679928886) (lf 66524279136281) (lf 66524279136281)) (lf 62128917192781) (lf 68726792478797)) (node (node (lf 87045020344130017658339344) (lf 3514795) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9298023808194401632412) (lf 139653010145376) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 119311441764553) (lf 141303419363565))) (node (node (node (lf 7379382255801213173892) (lf 17114587327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 16644087928) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13758931139) (lf 69825498701903)) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 16107044881) (lf 62126769446957) (lf 62126769446957)) (lf 1679437) (lf 57731273252903)) (node (node (lf 981871590655615122) (lf 3277117) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711688377) (lf 117660629778496) (lf 16711688377) (lf 16711688377)) (lf 8855446076609772716176) (lf 16175177933)) (node (node (lf 1306066984232058915) (lf 3342701) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 69823216672815) (lf 136904298930329) (lf 8892402629997261095088))) (node (node (node (lf 1679533) (lf 70926889590849) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 12885426183) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 123710025162911)) (node (node (lf 118209782161559) (lf 3391763) (lf 118209782161559) (lf 118209782161559)) (node (lf 8855301943827497320592) (lf 123155503644696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906513101) (lf 62129453998121)) (node (node (lf 14832345237) (lf 3490121) (lf 14832345237) (lf 14832345237)) (node (lf 105016045559979) (lf 136352864600136) (lf 105016045559979) (lf 105016045559979)) (lf 1540282755513507910) (lf 61030076833871)) (node (node (lf 1417381) (lf 3506553) (lf 1417381) (lf 1417381)) (lf 140200551833775) (lf 121510733373595) (lf 8658034777)))) (node (node (node (node (lf 1335443) (lf 14020102025498287898684) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1187973) (lf 1384489) (lf 1384489)) (lf 141300197744829) (lf 123709890978005)) (node (node (lf 401425) (lf 141304224751809) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 16912449543) (lf 1433647) (lf 1433647)) (lf 128107132035269) (lf 123710025212113)) (node (node (lf 119309428007063) (lf 3178789) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819308727) (lf 139649252048936) (lf 12819308727) (lf 12819308727)) (lf 14966972619) (lf 1630363545428901930)) (node (node (lf 12819095703) (lf 3391835) (lf 12819095703) (lf 12819095703)) (node (lf 12685107373) (lf 123159932829786) (lf 12685107373) (lf 12685107373)) (lf 48934106505241) (lf 62129856946257))) (node (node (node (lf 319495) (lf 1720445434923434046) (lf 319495) (lf 319495)) (node (lf 128104984289417) (lf 14362386518) (lf 128104984289417) (lf 128104984289417)) (lf 5033746499) (lf 8265136760400524181660)) (node (node (lf 46731190542357) (lf 3195139) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 14227767313) (lf 12819226795) (lf 12819226795)) (lf 113813212455107) (lf 9445746396616225063072)) (node (node (lf 10404368998033204142098) (lf 3178801) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279021593) (lf 116560715481146) (lf 66524279021593) (lf 66524279021593)) (lf 101553901350691461298487312) (lf 13429788191944845393964)) (node (node (lf 123708011454623) (lf 3424615) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356244511) (lf 16912449638) (lf 35738356244511) (lf 35738356244511)) (lf 136904298930391) (lf 132507192074417))) (node (node (node (lf 630801) (lf 70927023841401) (lf 630801) (lf 630801)) (node (lf 102815948431523) (lf 17046741118) (lf 102815948431523) (lf 102815948431523)) (lf 14295834821) (lf 52232909938719)) (node (node (lf 47830433718291) (lf 3178765) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318524526761) (lf 16912449553) (lf 97318524526761) (lf 97318524526761)) (lf 5436448837) (lf 1612345848116068390)) (node (node (lf 6241361947) (lf 3408193) (lf 6241361947) (lf 6241361947)) (node (lf 106115288604825) (lf 128655746220096) (lf 106115288604825) (lf 106115288604825)) (lf 121510599237829) (lf 16980484301)) (node (node (lf 93469629776035) (lf 3408241) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405471) (lf 9150593986187843240088) (lf 1024121))) (node (node (node (lf 647185) (lf 70926621089889) (lf 647185) (lf 647185)) (node (lf 7315234859) (lf 14227767303) (lf 7315234859) (lf 7315234859)) (lf 7896134315035445444742) (lf 140202699612375)) (node (node (lf 7896026205551422750854) (lf 3211543) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685090965) (lf 136349643374616) (lf 12685090965) (lf 12685090965)) (lf 8707854109071898132676) (lf 16175145129)) (node (node (lf 2214846491) (lf 3260747) (lf 2214846491) (lf 2214846491)) (node (lf 104466222637226) (lf 119860995244116) (lf 104466222637226) (lf 104466222637226)) (lf 1540282755446259734) (lf 69826438291535)) (node (node (lf 56627600613411) (lf 3391869) (lf 56627600613411) (lf 56627600613411)) (lf 9371810785588751548574) (lf 999920078253801626) (lf 17249018089)))) (node (node (node (node (lf 1089541) (lf 139104127525053) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 11275378728) (lf 57727112241161) (lf 57727112241161)) (lf 106115691323553) (lf 121510733455565)) (node (node (lf 1450129) (lf 141303956250849) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 10200743953) (lf 7449485359) (lf 7449485359)) (lf 7969930299079227113608) (lf 141302345490649)) (node (node (lf 119309428007061) (lf 3211559) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292327) (lf 116560447045686) (lf 12819292327) (lf 12819292327)) (lf 16040845519) (lf 130857723322538)) (node (node (lf 1318945) (lf 3342685) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 136354072559706) (lf 139100906021021) (lf 139100906021021)) (lf 53332287332377) (lf 62129722499121))) (node (node (node (lf 1368199) (lf 1720444884026638398) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 15033475168) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 1826911)) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 14630469649) (lf 16040583343) (lf 16040583343)) (lf 129206375243971) (lf 15906414757)) (node (node (lf 102814874558611) (lf 3424567) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 12483084346) (lf 16711622839) (lf 16711622839)) (lf 123709085556937) (lf 132507057873101)) (node (node (lf 123708011454617) (lf 3359083) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823350956087) (lf 138554169589866) (lf 69823350956087) (lf 69823350956087)) (lf 123709622493385) (lf 141303419347153))) (node (node (node (lf 368669) (lf 70927023808625) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 1187975) (lf 129204361715875) (lf 129204361715875)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 30238650327059) (lf 3293453) (lf 30238650327059) (lf 30238650327059)) (node (lf 132503030849705) (lf 92369177608216) (lf 132503030849705) (lf 132503030849705)) (lf 7315497029) (lf 66528037642343)) (node (node (lf 10805813403) (lf 3547567) (lf 10805813403) (lf 10805813403)) (node (lf 9150449853405433495704) (lf 139650862661696) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 120960776315076) (lf 62129856929895)) (node (node (lf 11342749859) (lf 3506545) (lf 11342749859) (lf 11342749859)) (lf 140200686117047) (lf 51133398212635) (lf 2040023))) (node (node (node (lf 1433745) (lf 141304359002361) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 14630469639) (lf 7315365933) (lf 7315365933)) (lf 963883583311200390) (lf 8265145767599913156766)) (node (node (lf 31338296188951) (lf 3424537) (lf 31338296188951) (lf 31338296188951)) (node (lf 12617973908) (lf 102265856147496) (lf 12617973908) (lf 12617973908)) (lf 6376005711) (lf 136905372803273)) (node (node (lf 2080595991) (lf 3178833) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 131955623329876) (lf 104466155389082) (lf 104466155389082)) (lf 14564384919) (lf 132507192090831)) (node (node (lf 56628003266595) (lf 3383707) (lf 56628003266595) (lf 56628003266595)) (lf 1581121) (lf 53332555817045) (lf 16712016057))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136904835801273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 3539327) (lf 96218610196643) (lf 96218610196643)) (lf 96718788228421268288241712) (lf 51133398294557)) (node (node (lf 1433759) (lf 141304358969569) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 1106022) (lf 11879686309) (lf 11879686309)) (lf 99135754491495030974873608) (lf 53332690051105)) (node (node (lf 84628054144109948558278664) (lf 3195163) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 31339772698647) (lf 119858042454056) (lf 31339772698647) (lf 31339772698647)) (lf 7449862223) (lf 1925227)) (node (node (lf 10805829787) (lf 3424597) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311901) (lf 123159664394326) (lf 68723839311901) (lf 68723839311901)) (lf 48934106603593) (lf 140203773485231))) (node (node (node (lf 1122437) (lf 139104060407996) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582280) (lf 12885426181) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933595545760) (lf 123709890928845)) (node (node (lf 1812127763) (lf 9482770506747171700928) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 12215001142) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 141302345441489)) (node (node (lf 7969822190145161576584) (lf 3457321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524816023607) (lf 128655075131446) (lf 66524816023607) (lf 66524816023607)) (lf 62128917192783) (lf 68727060930667)) (node (node (lf 53328528777241) (lf 3440993) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472861) (lf 131956428636256) (lf 139101174472861) (lf 139101174472861)) (lf 66526963769369) (lf 111225898279995991730552880))) (node (node (node (lf 79791760533807327459983364) (lf 141304358756543) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 16107044869) (lf 58827831894059) (lf 58827831894059)) (lf 117111478853827) (lf 53332690001999)) (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446959) (lf 1187942) (lf 62126769446959) (lf 62126769446959)) (lf 129207314768067) (lf 129757942939812)) (node (node (lf 120409073901723) (lf 3391803) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297257) (lf 139650460008506) (lf 136901614297257) (lf 136901614297257)) (lf 8855378520966094717072) (lf 139104127639757)) (node (node (lf 2617548835) (lf 3178861) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 138555109113976) (lf 69823216705591) (lf 69823216705591)) (lf 136903762026649) (lf 141303419117745))) (node (node (node (lf 1679505) (lf 70927023611969) (lf 1679505) (lf 1679505)) (node (lf 1053944579064430763) (lf 12214255623) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47834057990211) (lf 123710025195679)) (node (node (lf 100615582834835) (lf 3260687) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607913) (lf 116558433779736) (lf 132504104607913) (lf 132504104607913)) (lf 15906480331) (lf 57731273269289)) (node (node (lf 12684894365) (lf 3408201) (lf 12684894365) (lf 12684894365)) (node (lf 1414164371881811994) (lf 13422608456) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1761367) (lf 69826572574799)) (node (node (lf 11611218085) (lf 3424633) (lf 11611218085) (lf 11611218085)) (lf 140200551866551) (lf 1558297154224209946) (lf 139654621479094)))) (node (node (node (node (lf 1204359) (lf 8389500989) (lf 1204359) (lf 1204359)) (node (lf 819747502366670982) (lf 139269) (lf 819747502366670982) (lf 819747502366670982)) (lf 96718788228420168508112928) (lf 68725987057741)) (node (node (lf 1187857) (lf 141304358772929) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 16107233392) (lf 15906218149) (lf 15906218149)) (lf 128106595147973) (lf 106390194929471084095537184)) (node (node (lf 84628054252200188107194376) (lf 3277089) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1396146674501730326) (lf 131952670539816) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14966989007) (lf 1630363545496281162)) (node (node (lf 10671579287) (lf 3473751) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187757) (lf 136353804124246) (lf 106115557187757) (lf 106115557187757)) (lf 66526963769431) (lf 1144046262788145326))) (node (node (node (lf 1105927) (lf 70927023595583) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 14227767301) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 139103322218653)) (node (node (lf 10403111059) (lf 9482761497348356702400) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 12886089792) (lf 12819243183) (lf 12819243183)) (lf 12175256455500821782594) (lf 9445746397716005191840)) (node (node (lf 50031738740763) (lf 3309867) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953443865) (lf 139650191573046) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192777) (lf 68726792478765)) (node (node (lf 87046200935750735069642768) (lf 3539297) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1564735) (lf 15704342630) (lf 1564735) (lf 1564735)) (lf 136903762043093) (lf 132507192107217))) (node (node (node (lf 7379454313395251101828) (lf 140203773386943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218878664867) (lf 16912449541) (lf 96218878664867) (lf 96218878664867)) (lf 14295802051) (lf 69825498701855)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 16107315312) (lf 62126769446953) (lf 62126769446953)) (lf 5436448843) (lf 61029808136231)) (node (node (lf 1286173) (lf 3309885) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 119859653066816) (lf 12416524441) (lf 12416524441)) (lf 1744981) (lf 16175177901)) (node (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 69823216672799) (lf 136903761928345) (lf 9445818464107209818288))) (node (node (node (lf 918828892453732484) (lf 70926889525345) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703019) (lf 12886007872) (lf 3288703019) (lf 3288703019)) (lf 113812943986883) (lf 140202833862863)) (node (node (lf 6715326495144419672198) (lf 3178773) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827497287824) (lf 10201382936) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14832738501) (lf 66527500509225)) (node (node (lf 14832607389) (lf 3539273) (lf 14832607389) (lf 14832607389)) (node (lf 105016045559963) (lf 138551887888456) (lf 105016045559963) (lf 105016045559963)) (lf 1540282755513507862) (lf 61030076833839)) (node (node (lf 1368103) (lf 3539321) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 122610245001371) (lf 8658034745)))) (node (node (node (node (lf 1597587) (lf 141304224653533) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 10200743941) (lf 31339370061863) (lf 31339370061863)) (lf 106115691389105) (lf 123709890977997)) (node (node (lf 663569) (lf 141304224686305) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 16912539772) (lf 3288719403) (lf 3288719403)) (lf 128107668906181) (lf 141302345490653)) (node (node (lf 88520954912905) (lf 3195173) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639143) (lf 102266795671606) (lf 12416639143) (lf 12416639143)) (lf 16040714443) (lf 130307900137643)) (node (node (lf 14966579351) (lf 3440987) (lf 14966579351) (lf 14966579351)) (node (lf 12685107357) (lf 14630568026) (lf 12685107357) (lf 12685107357)) (lf 66526426882073) (lf 62129856913489))) (node (node (node (lf 581639) (lf 1720445434923302974) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 14630469637) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1450199766641705027) (lf 9298167940976811278492)) (node (node (lf 10182981046450943836164) (lf 3219847) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452267) (lf 14228267092) (lf 16040452267) (lf 16040452267)) (lf 120410416455883) (lf 15906709701)) (node (node (lf 87421711769747) (lf 3309873) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526455) (lf 117660227125306) (lf 12953526455) (lf 12953526455)) (lf 123709085573321) (lf 13429788193594314162220)) (node (node (lf 106113677893785) (lf 3457383) (lf 106113677893785) (lf 106113677893785)) (node (lf 69823350956091) (lf 17046683750) (lf 69823350956091) (lf 69823350956091)) (lf 123709622509721) (lf 132507191877809))) (node (node (node (lf 237573) (lf 70927023841393) (lf 237573) (lf 237573)) (node (lf 129204227498147) (lf 139271) (lf 129204227498147) (lf 129204227498147)) (lf 14295867589) (lf 69825364451407)) (node (node (lf 30238650343447) (lf 3195149) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783085) (lf 16912621692) (lf 106114751783085) (lf 106114751783085)) (lf 6241787981) (lf 13208364209916567142438)) (node (node (lf 4093911069) (lf 3440961) (lf 4093911069) (lf 4093911069)) (node (lf 136902151184553) (lf 131954281152576) (lf 136902151184553) (lf 136902151184553)) (lf 121510599237781) (lf 16980484269)) (node (node (lf 1351717) (lf 3441009) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 9150593986187843141784) (lf 991317))) (node (node (node (lf 647215) (lf 70926621089857) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 14228185172) (lf 3288703013) (lf 3288703013)) (lf 927851487757353094) (lf 122610245099679)) (node (node (lf 1253401) (lf 3227927) (lf 1253401) (lf 1253401)) (node (lf 12416491669) (lf 138548666662936) (lf 12416491669) (lf 12416491669)) (lf 1695823) (lf 16712016073)) (node (node (lf 2214846487) (lf 3342667) (lf 2214846487) (lf 2214846487)) (node (lf 104466222637210) (lf 123159530176596) (lf 104466222637210) (lf 104466222637210)) (lf 14967054551) (lf 69826438291503)) (node (node (lf 30239724216359) (lf 3416479) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751483038) (lf 120960977551514) (lf 17249018073)))) (node (node (node (node (lf 73733) (lf 140754468831452) (lf 73733) (lf 73733)) (node (lf 89462576903014139050622984) (lf 12214255621) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744817) (lf 139103053766869)) (node (node (lf 1712273) (lf 141303956250817) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 10201735192) (lf 3154468903) (lf 3154468903)) (lf 8560226109437932765320) (lf 123710025179297)) (node (node (lf 6789122479188201341064) (lf 3227943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855785096552431766) (lf 117659958689846) (lf 855785096552431766) (lf 855785096552431766)) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 35736342749209) (lf 3318163) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559213) (lf 138553095848026) (lf 12953559213) (lf 12953559213)) (lf 66526426865737) (lf 111225898279995991999184976))) (node (node (node (lf 1630343) (lf 17249067247) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 835589) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 111063963566275) (lf 53332690034775)) (node (node (lf 10537312403) (lf 3326211) (lf 10537312403) (lf 10537312403)) (node (lf 8781505959783715651750) (lf 14630920282) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314784459) (lf 15839592644)) (node (node (lf 120407060603027) (lf 3473719) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719529) (lf 128655343566906) (lf 106115288719529) (lf 106115288719529)) (lf 132505178579145) (lf 132507057873069)) (node (node (lf 7084274890716363292816) (lf 3391851) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 69823350956079) (lf 139653681234026) (lf 69823350956079) (lf 69823350956079)) (lf 136904298930389) (lf 141303419347121))) (node (node (node (lf 630813) (lf 70927023808609) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 10200743943) (lf 129205167055019) (lf 129205167055019)) (lf 56629748359235) (lf 105784551419033653416149022)) (node (node (lf 47832446984211) (lf 3326221) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607919) (lf 100065759117336) (lf 132504104607919) (lf 132504104607919)) (lf 7315628109) (lf 62129454243913)) (node (node (lf 10537361557) (lf 3391811) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (lf 120960776315028) (lf 69826572574827)) (node (node (lf 11342749859) (lf 3539313) (lf 11342749859) (lf 11342749859)) (lf 140200686117039) (lf 52232909840411) (lf 2039991))) (node (node (node (lf 1695889) (lf 141304359002353) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 14630838362) (lf 11879686315) (lf 11879686315)) (lf 1646665) (lf 9371954918371161129118)) (node (node (lf 48930482233367) (lf 3473689) (lf 48930482233367) (lf 48930482233367)) (node (lf 12349374612) (lf 105564391079976) (lf 12349374612) (lf 12349374612)) (lf 7449747535) (lf 136905372803241)) (node (node (lf 4228112411) (lf 3211601) (lf 4228112411) (lf 4228112411)) (node (lf 1548349) (lf 136353669906516) (lf 1548349) (lf 1548349)) (lf 14967038151) (lf 132507192090799)) (node (node (lf 56628540137507) (lf 3408255) (lf 56628540137507) (lf 56628540137507)) (lf 35738356228129) (lf 53332555817037) (lf 16711884985))))))
set_option maxRecDepth 524288 in
private def p2466235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31cc36d8a1f143607bc3f18a3f14a61b2c36686dd0dc6291c5158c93144e0b9c6264c938356218451d88350a862804462898d0fae1f542b68a2f149e18f42de8629112e1aaa639ca1f18ae324c6394c958732293a649ca1f143607bc648c3af06720c7a639ca1f18e6286a647c1ab10c228ec41b863d0ca628dc646c6150be531ce51f8a11003a0ce40f582ff0fc60bec529816b1896291c37a8c3892eb31cc519800512ea321a645c35705ce08fa4baca1b12ea28fa63fc74b0fa525d636d81ef01ee1b8c5158c7f12ea289a644c3a500dd31ce5198c591466001407f80fd061231cc643c7dd149532164fb898499072f944b24c73946603dc012801f18e606ac51d87e1147e294c43087f313c627ac46688c713f625ac41a86cf091231e45154c81889e157263fc1ab18fb31e451d4c7b8eba1cd263cc5b30fae1f545178a4f18ef1154314855c98e728cc50d81ef144e1f8451f8a53189631c652386f512e931361a481eb0471312e42e87610fe620d4624c9e317cb27f44fd497983d60bea4baca11141600743eb891f145e2f84026491f83d60d2411e490b8da231144f1490993ce27a44eb48bd8fae2f8451748bb88aa1b0a412c9eb0fe512ce23186d0880b25ac201c9db13d5086e5078003141201e410288e50363278448f4005800a01645258c4b03371f7c50f40598dca28fa002cc7301b6287c62b8c7301b6287c10a80ff01fa06745088023003e00141148927118e27ac3f988530fae1f545178a4f18d2289c19b83a3084e0bec21683d903da20843a582ea800b31cc06d8a1f01fe03f40ce817d0256033c5088a0b00ae283c001800114120a6402c8a230266241448388b3116e313447188f5123a1fcc03c820513c613dc46689891362001462f8c49035628dc5218a3b03620df412f808d0cce066a0d8ca1114160f941f1808c80b30a6463980db143e086c07f80fd02fa015c50780030002282402c807911c2238c47288b3116e22ec4858c4d120e247c3f98135040a278c4668945131227ec6388057141e06c431f856d0d9e20cc02dc7e314a5016650f8a3f00b2289c00288cd0fc6278c52987f310ba215442f88530fae291c5278a3b145e0e8c3a58629104901662008403080a1fcc4f188cd128a0d92002c29902fa016c02c8057141e00140008979131226c462f8135120a241c48488b3116e22f4485893511ea24744ba81b105a631243b184b317c931d6441881e98e7312c6234c718802100c1b24c6f88aa1292636c48912db23244b64c6b8e82208210dc1ef053e086c51f81fb143e31ac3728c5698d7287c0be80ff01fa033c02b8a0f0046007c50482291242249c46688c7131226c44f587df14961fcc3eb87d5145e293c6238c5d00f22384459890b18d2289c0d8833710be0c7c1ee8a5298d3214c0d588771476291c3148c678e96207a62ec46d0ada141c3684c47943e1f94519492d907a09364c689e91401086e0be829f188e0d8c07f80fd00b2015c50780030002282410d892d026a312c50f8c59146628fc62e88cd1312317c03c88e3116e24ac1268c57141e282403c88e11166317446689fb189a1f8c5298c658ed620d2631c74b18c3225c40f4c5f8ca211b42b64c5d858206744f187df14961fcc42984050faa289c5278c5b866e314262cc7e5143d315e3ef8a4a98ab116c3684c538bf61782628c3a3085924b610d829f01fe03f402c8a0f000628244828907121222cc45b88bd11c623d448e892d00f209346258a1f189226c446689e30fbe292c62687f2989f220c1d18820989b24d4485805900ae283c20281b110ea0b4a625c1fb147d312600180011412038c102846d0eda1b42623c05900ae000c0008133049624244e7892c988b27f44d84c438abe158417e816f188313bc0374c3f88ae156418083a1187b0e7c0374c2f89ca30ba61dc297049530e636186c109e21d3c0374c378d861b042788458937b27f44de4c3589ce0a140374c33844230c64d889fd124130be273881e985b09441bc4c2b87d60fa40464c2981c2037c5fb4c2786161b4c612c93f1847276c4db4c21833217ca60fc1490be5307606d830c983707ec18549839306262260cc83f1041260e4668982982f188c0374c15873a3002609c71d0e460a44273806e91af01840d788d713e62432608c8e3181f018445b88d6981b1d7436948b19162001a605c4c70e4130260038061116227c446a4c0793c630164fe8938980726c43684c018e921d1c0374bff898a2ff633c85f097f70e341bb4bf9878e20d2237c46f098210fa5fbc1ff04022fd60038079116a27cc4714bf391c601e25f8c43b0e352fbe0f5804904792fb60ee82fe97d703242b04be797da2d5c58c8be706560cb41908aff15c61f5c5f58b4a97db2fb45948bb1064e1fcc36d86e30fae1afc5b5845517b12fb65f38321064e0cc41998afb15be1f5c58e8beb83d62fa606482fe97cf1fcc36d86dd0dd21f5c35f8b7908aa2d9a5f2c46d0c8e149c2844be38db61b7437186e516d62c3c5f0c45517bf07ac3614bd797a22f5c0f58bdd96322f6e1988afa97b32de436e8b7c97af2f44195832703d62bfa5eac583179e157422a8bd397a62e1c2d18b6097a7163c2c98b6497a30c8417d4bcf979e2f445b9858f16ed2f462cd8589170d2f3e5bf8b8f0b0a2ea25e6c029015a057c0a5807b00dd) (q (ReplayFast.packedGroup 6 0xcdc66d831e80b7007c010810f120223244f6805b14361f8c51f8a530dca21843f94c738046007c6394c6388aa1afa02dc3390fc6294c1db897914461f5464a40018002289c631805a99cf1d343e9405b8002289c02d8021003e043c48088c913da0cfc50d87e3147e294c37287f3189621545238a4f07461d2c4104cdb83de31ca19fc33f111132f63a88ce680b7016c631c321066a286c444c979074632f23ccc6e319b628aa02dc8530042007c08788f9119a27ec44487d514a6293c41b889b18c50006010801f0666043c47c88fd1202233446288c913f6255c4f680010f32016a666cccd0fe50006429800100b531b663689b89947016464ec0db0335321e23287610da1320e23286d498fb320c41a4c638c9228ea507c4650ad928261f383768003000420640578c9220da000c057141e00045048837106a196c329829d18c5315e06d8a1f0b2e315a02cca330fca01623ccc799197931c64198c2b97ca268a48fc2b9011922f64c38693026723144d34059946604ac50f8133144e01643ee8a4b117a222452948bd875e0f1c5fd8a2291131f5444444ff90be1934348810589fe20ca02cc00302fa03dc010801f020a0c1c45e810f11f2240446688c913f627b402c8c9c9113293c3eb8a2f0746328a239c025003e1b6c615848d0a5e291a02cc1ef1422282c00e87dd149628fc0fd8a1b08e6013402c885d18e111ce2398c7c80b31fcc36d8059123e286a239c85f19d504160018c871112033c08287dd149616842d385a9145e28ec5158c9d0b061f7452587ed08e5339e3a9806e88e72844505801d147e335c41b88350c7a1d6c3b0876b0b02291c521847308e2150c35586b30c4e18ac30a81b5099201bc04682530e45337660289209113000c0be8021003e214c674830719ba043c47c88cd13f6339c51d888919d7015c5078001141220dc41a864d0c860a946314ce7913622846734ce980063374643488994a6220c4448ce7949e33963ea8a4a99c7043c670c9ed19bf26b44804c87992e0cb46434c978042007c0878c9711f133763ee8a4b0b4e28ec44d8cbc99b71b6c3728be1143533663b586d899af2804462893d06153356228855c99a724e44fe8952826728cc45e813299a323144f34cc9917a28ca482c9f1120933164f389e912ad30ae37f8a3f03f6286a45ec8bd190d241e46189bf0e2922f62c185a10b4e16a45178a3b145631dc65e46cb8d9628fa45bc4550ab904ce50f83250006008400f810f11f2233449c8cc5075e0c2c1d788fd118a255c47c88cd13f605f445e8a4f19920ebc5088a0b00ae283c0008a09081210341c28299144604cc48388b711c601e427b8c2b14a6333e41b85071069333643c8ca51475332e2fd85f2998b23e44668939198a1f845298403877a0c2a07fc85310fa21fc5258a470fe6100c07f4cc582fa0c2445e8a4f198a33264368c86998b23f44628957025610241bf838506ee288a45ec901119227b447e88c512ae23e446689fb117a1f845298799190d318e03c813511c627cc483479990c2103441a87f305821d6c36d8799148e1d2c3e548bd90a6103414c88bd0456294a45ec85300ae283c0008a09106e20d4283807911c622dc48381350c8628ec44988971496291c3cc87f28457214c43e887f1496291c3f982cf01ff1b6c3748a1b117a28aa001c0cf01fe000c06d8c63045533061c983768457289c50f819d1422282c6608a3b04560ebc1ee83d907b6294c0468cc518ad331e37f8a46998b19245088a0b003a217c41b8a01118a26343eb87d50ada28bc527845b07460cdc17e82fb0186032c0f681e5003601bc22784b5087d08ae50f8c57144e287c65e8a1107460cdc65c842305f60c7c44c82ad050e08ac1754cc1944e287c62b8cc11979330e62488369983226c3eb8a2f0c5232fe1d18822997b1f545274cbb8ece20ca65cc3a3196f0cdc2134cb585ce10aa631c1ab1476000c06d8a1f0256318c62b83af0faa32945278a53076e288c659c39906ed32c62b18caf85f21b12656cc230da932ae29d87ce991f308c3694c638006036c50f80ff01fa04ac62b81ab14761f8c52987d70faa21845178a4f0c52323c51f89fb119a278c3f98c6317c532a622b806e8807008c00f82cf0dd6087c20187f2994f231c4934ca5942200743eb87d5145e293c3148881000b208c40f83a90756001247ac673098a17e2001ca33190e000c1d78a3302561f5c3ea8a2f149e23d451383a31946294c5fd8a23078e3162651ca11003a220c650c823104218c43198c9f8eae01ba47aca3311ea32763f08a5291eb05f402b800114120edc1de813301c6241c4f988f4993718c440f49f593ee27d2001c0031496311e3ee8a32923b0f5c5fd4003800603fc07e891d188d326642f8c938c8620da48ec91d1436324c64bc8cd12720c2a201c403124d324e011801f124231ce02c822498d32184529491d861624e446689e3123a28fa4bac2e70859247648e86db0dba1b8c5238a2b0fae1f545178a4f08aa07ac3a586c6923b0674508801d0fe6214c3eb87d5145e293c0f58c69144e0e8c1a4842d06060b840658821000b1d54037400382fa033c002897501b631cc50f8a1b03de015c001800114120a8c101891d116e241c09983af0fc60c7c529833f076e289a639c97501b6287c62b80cf01fa03fc002897501b6) (ReplayFast.packedGroup 6 0x348e3ae8ac69a4331645634d138db6344c5634d1d80ce018c68e4d1f8c32208a68ec5570c69346e26585f899270edc6494d1990fe208268bc87f103d256e50384091197232c4ad4d158fbe2a9a689c4651a231dac3684d0f8c9220ca686c52f0f3d342e43d852f0f5134263b586d29a0f0cdc2164d058eb61b4a681c0db1a030ec41864cff83f61b5249cc93913fa23e245ac9f3116930460d48931982201e2460c931095e23044bb4cfd81b60c3a67dc4650a5e1b4c67cccdb0905300e4fe8c0289a71c5438884d3095d33de3b5819a99eb068c1dd840c99e70d4412048d591aa0182459c63d107922c645988b099e3278c466898919df283c56343dd87ba2a9a673c42d155d33963718ac687bb0f742154ccd893e2aca664c2450492178c2f0812d026212b42548c08907321941db883892e327c44b84c9b9132331c64487511935331e41188210c6632f2651c54119cd32261d38c88993b13b427486be98e731cc63ec62d0eaa207a639cc9f103e20843178c8898db30bc2644c698dc22eca62bc4ef08b1311e04d809f15762b0c2da86b29887310c5878b010dbe2c2a621cc430dda1b9c5d84c4396d61b845b34bef94761d543ab8bee98632b3c4318ada982f28ec3a9875117df289c0378a47874e208a51dc81f10420e945134a2b972616bc5c14a278c4a305a50fc5170a161f4250dc3a305f9285e33486aa930b03242e0812293070ac43e4496b93b625aa493c3c700ad1e66146806e83370ef441a40059496000450b819b06421e6449388090db61f6c5298a3f0fba28cc012801f000a1bc437b8a4714561d84232894598da1b42493c7db14a628fc3ee8a33004a00842c185c70b9e17345178a2b1476249c2328649144e15b4664898b190a154a47fc8cd131215b23ccc19b149623fc3ef8a1f0fee0c840008a170f3228bc3ec8a4f112a289c1918a1b12f207ac40c86c091ff200442988ff145e1f64527889110fa224c44a86f7148e294c51d8a27145628fc651859918f9066e0cd8a4a925323344d886d48d97192419fc3bd106d066e0008a17188e0cfc00286cb0b9e17340cd8a2b1476289c493c7df0fb6287c51f8a53077a119443389018c92015c464c24d0ad9230e4f4898c8d970d4c011801f10121f7c36d8a1f147e1be437b8a1b145607ec23286d518620892002c3530b0620243cc8a2f0b0e001219fcc470002285c42988c30d96171c2e785cd145e28ac51d87d9149e224443e8895148e294c19f8a268d97000450b83530d9628ec4498a4f0fb21e6451746cb988e230c4298001142e232447f8a2f0fb2293c448887d112a1bdc5238a530d96289a47fc00111fe285a464c85306a61f7c3ed8799143e28fc5298a2f0c921f645278891112a291c5138761077a20cc63e89fb140228ac46688c5124224f4464830b143607bc5f748c38002285c2c188c3145e23fe1a987989187161462b419b8002285c1a988c30b8e173c2e68a2f145628ec0cd8cc6918720243ed85c70b9e173451f8a53145e28ac51d8465198e19244c1856c88e727f44c4419b930a230c239819a9193008c00f86e101fd1e66508801d0192310c17e828d05fd1b2e515833f947e328c63e40ff859e08a2002c6f71455000664e8a4b067e00044948c9d01fe036c06c8005144e287c5258a11003a0cdc3eb87d5145e293c1d182fd05f61b2606581ed00de1d543188826800b287c51f87e314a6292c3eb87d5145e293c3cc800518d2286c4f1833903d6233417d894506fe0e6451183b706cd13fe29086b0843707ac37a86c0800b284400e821b147618a400288970d961bac523421b90c2008400f81ab0c92043c47c88fd11fe240446688c5118e23244c489fb134e249c4f6856d00ae20cc27f87f3077e31cc364821a994b1d4c1d4882099431b7462cc4650da103fe51980ff18b131e60f586f50e721b02634c7f3199a31a2365c3330046008400f88530fe627ac4f688c71192249c4808229021e0b3c0d58a47112e28ea082c4fd020903fe64e8a4b1252284400e80ff0d96289c3eb87d5145e293c1d18ca092eb0d244ba46cb946628443f08a530fae1f545178a4f0d9606740d58a3b18f216ac31486af0d6a157440f866908ae1d2c2a346cb90c20cb4010801f021e1b2c64bc9030fe6232c4f740ff993a292c196892910a603fc5138c97149e220c44c8a53148e28fc3b086dd0fe6312c4f18309119a26c43694c97993a3392115c38d05f503fe64e8a4b065a28cc4948ce5149e03fc0d58a3b194a225c63c8a53148e28ac1de86e9189628fa07fc853193a292c19689290042007c08788fd12022314464895713da1fcc3658a5301fe08ac184840c8d97007c010810f11f223344fd83bd192e1b2c41a49a1934233b603c88c111d533ae41d840d0f361a42674c52f0d21336e4d889fd12c9327664e8c46917b22f42a94c7d804a007c29786df0ec231f42464cc7804a008466d447392ce248c0128023003e1b6c2398225091a286c2978cc699b7154c664c5fb0c1632fc5274ca3877a066a64ac7751065315e51d88930fb2293a494cc57199124963a6806e911327bc112805b919624a202cc7610db1000e4f489248003000c0be80cf00b2036c50f8c571946292c000805b067f0cd41998a1b144e0c84444405b875e008400f810f11fe231c493805b144e0cfc50d8023003e))) (q (q (ReplayFast.packedGroup 6 0x178c0f784fb086a133c0ba84b112ee2544475807903f22a8c37a823e9a271b6c37186bf188f115455946a587ba34b404f809b00fa01fc3c8887f0d662b0c3a5809f013a21fc3e986f115a61bcc55985a30dea2a8c36d8d1907462abc43c83310fe627ac4ed89b71a26339a1eecd2d07ba1a143528d21188e0ffc5694da7876e20d2690cd2115a6019c03183dd0b7e18e42e68a9f0d4a160c55f8c51155e369c6d4c7db15b5369e3298d891a2936963b084651b4723244194d8981b60c9469783bd1a9735041864c51813a026c1a68c509a871d043c64d2187fe0f723cbc7970dba2b3a68ec30d18520c2a472c8e500f1344e3ad8d2099df11942b84c5b86660cb45578c5b154d0ffe3ea87d715ae18a455b43dd8b062afc04d809900c6019c56186350c6e34741ff83dd023e16c42e285c706422aec5598ad30c7e339467887f310f20d2c55743dd9586160c2fd83dd15a6170c2d78ab3157618fc3ed8cef11222b6c2c1809f013a2b1c232856d131e26444ed89ad136e28146a18d690f9e1cec6898aca9a87224456d809f013a026c03e807f0eb61e44419883d0e76219c1d787d3155e201c2154cef8c7e2b3c618852f0d16269c4f4898d19dd31fe23289758ada263c471c9db136e1b422bec6df158d0f76561857d15b60f7443c8875155e2b3c1d1881d8e9634623cbc09f013a1b6c63f43dd8afa2b6c54f85551586160c04e809b0bf6238c5678975103a16b455d863f0f2e27a44d3868f03562abc44183dd07461fcc21686eb06922a8a4bac58312e9238e2be88e315b525d64ba8ce78fc22aea4bac9e313fa262431f8d2f1b11238e43f809f013a20743798c7e903b1fa43f085d68afb2a7c2aa8ac30b0617ec321885f0afa16b4559881d13d2279c4ba89ab135a28144714975813a026c6b8868f159e06ac5578899074610b44ba8321154625ce37787f291c7217c321881d13d2279c2fd8833106e1d6c1d788e3134a27dc4ca85e1094e25cc5678d271a962b2a4b9cd690db61fcc19a86f51545238e04e809b1ae21a3c56781ab155e22646a1481d90be027c04e809b0bf6269c5008d710d1e20cc41b8acf03561d6c1d78aaf113220722becac310be190c3f48a9f0b062aec2eb847f0f2e27a44d38a010af91e5e04f8099131a279c2b6845b093e1b6c3f983350df62a8a2bec85f00ae190c41982a714b2023c347868b0342041403c88e311c227cc4f8897312fa15f44f289e313ee27f44ca89890bc215b426784350a66349c258457d90be1a3c0d58aaf0d16015c1d78833013a026c6d18aa707460cb421487f311321e5c56743ff8b0601ec52e85fb019e339c56d864307fe2a7c2be8abb01e61f7c2b78ad3131226444fe89ad134628146d143ff8c86160c52c808f0bf603dc2d885c50b8e2aec5598ad310be15bc4c58989132227dc4fe89ad132a268c4f18a050bc635c4347868b00ae20cc567815102ea04143ad82a71ad201e436d88e70fe6273c1ff890f0359368e04e809b10be015c34783af03562abc1d183370845368642f809d0136226456786e91ae2269c4d589e9135a279c50287f3106e0c841d78422903b20743e74d9f98561a3a6cec74b0f9d339e2fd8d9d155615f46734d2b835621e4347813382661fca673c7e3157618fc067858314b2027404d808f00f629745088aa701e617142e381150ade2acc569898b131226444fb89fd135a251c4ca89a3128235c4567887f1a562b2c6648d9f06ca0c341bf832719cd367e04e809b075e0ec42158aae9b3b01ec52e8d9d0fc61f8407a80af19653676067858300f629741d783d707ce2abc553857d157603cc31f85c70ade2b4c4c88327135a25041864d9b935a26aa68dc0170292346a6ccc49d1565365e30f8d4c9b2b221c6bb4d93953e364604d809906a6171c6bc4d8f835634bc6c6cd870d1d34f63ed8ad29a670c9c1998d3d154e2a7c07380c91a65362e424871a9b131f8c5534d8788e6268a696cd2d15ae35dc3ed8d869aeb0d345574d2d9aea34b403f807b0c3e18a433e4d879aea34b403f807b0d0218543414d858fba35da6c1cd510dad35d66ba8d569b031e7c6bfc9fb1afb27f44e94d758fc235d46bdc7d515ad35e606481289aef1f545694d759a5a01fc03d861f0c5219fa6b9c75d0da135c643a852f0b461a2a6b7c37f0e4a20826b6c0c3060103b604d809906420c9c1998aa7153e03b42d881269ad703241ae48c7936e231c49f830a9ad3027c04e87d1102e1f326b3c7e5154d35963b08832918b26d44628a011065358e3c7871a9ac306ac3474d5f954635760fd86d29ab716646acc52f0d1534b66968d4d1aaf1f745694d5590ca0ef466b833e9aa7280449ec9e9127935465008d4f93d226d26a6c7d7156d352e3a0871a9a93026c04c80ed0682049a6a3cacf1a8b1d845634d43874610a269dc09d01360c841938c51155d316e04e809b18b534b655b807f00f634ec55b87db1a5935064c889ad128134fe08e8115016134f604d809906420ccc0938a9e87bb027404d8321065a0f7240ec81d085104ce09989e69a771a0434186191a731f6456b4d3783f634d616782269a67026c04c807b14ba03c407a833b025134c623989e29a5f036c2b74d2d8fae2b4a466c0db119a26242b74d2b813e02743bd873b0f9d34a616787a09a4f1d7c41946cb90ce1b2a692c37f104d) (ReplayFast.packedGroup 6 0x378e297875d0dbe1c9c3cf4de185fe0bec0b580cc986f30dc01686c29bbf13b42a24ddd8646376e1d8830a9bb3077c3604dd383f6309a6e6c1fb118e1b4248fc03d123d36be014802d0ac1333637886c698ab16bc2af4c51952602324fdc7db0fc22e3a470c9f111c126d621d84ca935700a40b58cbc930f00a40168562900336542b640f981f226d46d983dd1356187c55b8619158616145638567013e026452e807f0bf6374c55984650fb62b6c6e686491b5d03e63ed85fb1b6626ac1ee86191586187c55b89b518aa2b3c2c2807d142a01fc0338adb18621e3c3248c51102e20046ec8a0113f633344f489fd08822fc422c8987131a268c2a985cf0ade1a3c07c8a9e9bb32b1c4da8acf0ec20f744d586191586343c6d94c51958e26d45678adb0ec20f744d58619158636cc324807f00fa1e3c61885fb0c3e2adc62a883313fe1d0462889f710421c74557894706fe0e641218aab076e0d9262acacf0b0a2b1c565875d0fb62b6c6188649106627ec4fe89a31b9a1a3c55985cf153e06ac6e48aae936b34844d5c3dd15ae371430a8ac3135621646d449ab936a2b3c1ee8dc50c2a2b0c6d98ac70bf631542c185c70b862a7c55986f108ca1f6c56d86491bb2227c55781ab0d1e26ac4d68a05067e34526ecc09f013a376c3e94c559b5226d456785fb07ba36cc6e2861515861bc456385671bb22acc232858d013e027404d80990c92376c3e987cd113e1d6c5578d0f140227ec35f89e913fa156c4c689a30ae61a3c06781ab18a9376e324873915961dac4648d0e9bb31bf46c24dd7859e1ea24dacac71baa36cc6e28dd715ae0f7430a8ac3158e17ec4da4d99958e1b6c36f8d85156526de04f809908b611946cc49b590de26d46c88ab3153e163429784650dbe26dc3684dd7958e37142e18ab30dbe36cc23283dd0c2a2b0c29785c7153e160c56b886f0bf626dc36f84651baa1b424dbc9b1136e27f44ed89a312ca263c245857101f61a4a6eac7611b51374e37b84a50946112423e4ccd813e026450089fb13d227f44c689a30ada339c22d8ccc9ba3170c4da4dcf93d2261a6e6cacf15b630c43248d5a91fb27a447e48e391c6280a6e5c7611069372644a8c509b672aec6d98d569b8f1f6455b4dc59a722ada6e1c9e912d137065618615156d250e4ae89429b7f07ac3624dbd83d608da202c405090536ce6bd8d979b2e0f726d5c75d159536862ad81209b2b308c4c74d85813e026452e807f09461294223847c9ad331244194d599abe2562678c7dd1575339e2c68d5898ab048454f46a599a21fca1eec6a515ae36141ee49898b521fca1eecd2d013e0f7404d806300ce1a9431b86b315ae26244f3cd9515b5262655f8abb1a5a027c1ee809b00c6019c35286370d662b5c31c865310a61f54569889d1b222b3c54f8989156626d637b8c6e931316546d28ac691d71b6c3748c6f15651a961ee8abf1a5a027c04d86a511d62b4c62a8853136a2b3c6b48dab0de61bd443f88990db62b0c5638ab315462b6c55785a30c860cc43f989e713c627a44fe8a01131220dc69d8a0f157526d64758ad307fe33c45598ce715b623ac56983dd157e018c03385fb158618d463786db136a2b1a673cc5510a623ac56983dd157e34b404f809b0132018c0338ce711062b0c31a8aaf08aa31bc24e86db0df6116c55183310fc22aec31f858f0ada367669887f299e323ac5698c5510a60f7455f8d2d013e026c031806719e2339c4418ac30c6a2abc2d187e11b6533c64758ad30f26315440d8abf0bf633c41ff8ac29a770ef46b34cf195b62b4c34285a30c8636844564c5591d62b4c35283dd157e34b404f809b00c6019c2fd86b30c6a34ec5678cf118de2acc3748c5498df027c04c8c6e9a77027c04e8d9c99e31b6c62acac7013e026c3598ac310ea315456d89b58ec226d262ac09f01361acc56180990fc21f8c55d8aa70c7e163c69d87f313c633c44fe8ab31312115424e845b0ad926d643a809f0132190c4198a0113f627a44fe89b5134635c4559845518aa12726dcca031b6f1e9c6afc9db13b123ae35288eb1596348456783dd157e34b404f809b0132018c03387db0fbe1f7456d8ac7154e2aec3af86531b721acc56186351862349c50089e912d226d46db8d5f094a2acc6ddc6df18b1357e36d86f91abd36de22084551b6e2aca6dcc7db15b62afc3ee8abb0ca62b1c35288eb15963484567806300ce214c40b87f51126349c35f8ac30c6a2804220845513d22acc4b48db78dbe16346dac4651a8714bc24148eb80fa019403f80670e821c7438d84c9003210ec13186bf07321fd441046a580fa01fc35288eb15a61f6c3c748eb8d4a01f403f8d4311d62b1a6d9cce50136027c6738ac3157618fc6788d330fe523ae35283dd1a5a027c04d807d00c601fc033878f11d618d4673c8810d6523ae03f86a500fa1e3c56783dd157e17ec3148ac311d6339c55987e1157618fc2328db19ae236be6c3856c99cf1154362856105f23062475c58f19cd1a963ad83dd157e34b404f809b00c6019c2fd874b0d4a1c1c3bd8adb158e34845698dab158618d447585a3156636b63798c629b57225c3594d218e96027c04e88911a271bc43e948eb8c86296404e8099011e217c4198a0113fe27ec4f489f713fa26d44f3899513461a2c3478d130fe60c8436986d10bc2)) (q (ReplayFast.packedGroup 6 0x3a165d4860117393a0e287851909453a061d88385080d39fe1308e029cfb14b429389309cf70ec41b34e7981960e8417e4e7781b615ca73ace7515f60cd456f4e75865a0cac56e4e73866a010c1144e71831a0702737c92500de115c3624e6d84c238ec38e4e6b9c761c6a734c08b0a2a1c8c52282629ccf146428a843e9ccb2bcc5778de315c9398e0cb80f29cc3143c2a54e5f8a3211f270ecdf71c3939761db83c7163137de41b8cc11bed396e6608b291a4e2c9a72cc75d0e1d394e0c9814a9c4301fc03d86809c3b2cc419f8b1699830f1c41b4c738a5e010c2454c4b8a3a1e3c54dc0870d012a5e015802905fd2a4e04280810d012a3e3d887b90e352a2e6a0830e950f2a1c54585a30b522bb2545cb650b4e2b92543cba915ea16945b64a6988a21272530ca6914c1013e04c804e95072a0c57d832515b92a0e197832315bd29fe00a82b304c601940074a7b95d6036c5904a6994d22e1c2cb8aec94ef29cc31b855c94e715840b6855c94bb34b430e8a5c94df0bac1458a6b84fe1c72534c58f0b4e2ba2532c9ad0b1e27da530cba9171e164457a4a5d8bd21884522806e94b70ec4191840694a3113c263843e948b1c6c1428722947306ac197840e945b0ec419181fb0616334c2034a2597e2115c264871a942b0c8c0fd8227008e16446974a1393b21ea2506c89b18e5282e36e8c4a93fb2164687401b9492006a4fbca3513f927ce51889f693e328a44f949e1944227c24e7ca5113c126b651e89ce933f29344d6499994aa267a4caca4513312646516899492f728644c8495f948225ea4aeca1d12bd2546512895c929728e44a8494787a23302499ca15129500e65098946804f009c01c402f941a00ba00ec01d126502361558e52809f009c027404b804e012a026c0270099011e0488046808b024402240478062011a022c0310089004e009808c80230044046400f801e023200dca8f003527f653d801a93ef29dc00d49f394de006a4f8ca690035278654b801a939f2a0c00d49ad9526006a4cfca9b00352666545801a932b29cc00d499194c2006a4bdca870035257e532801a92bb29ac00d495194fe006a4a5ca5d0035251e52d801a8107020c00d40818102006a01fc03f003500f601e801a807300e400d402f805e006a499ca0b00350216042801a807700ec00d406192a20182003c951000d01e64cf807891b7273c46d48bf939e22fa45cc9e1117124664f0891891ef278447b48f393c223ca469c9e111a524ae4f9892a922f27cc48b48f193e623c248dc9f1123510de4fb8436839b27dc0e640a993ee02a2489c9f7132924464fb894691bf27f446f42a992ba0aa2481c95d129523b64ae89028a1326b428448e9935a2662473c9ad132114264bd8508886f257c21b42a992660aa20e6c9130399237e48881cc815323b4054407991d201e246dc8e700f1018646f806091b3236403048bf91b60182003c8bf000d22e645c80069c33216470e4c3f805a30fa614c03318512fde01a8bf6982f226460b4bd58fd22f526f1c86f1bc534ce0768d329943218467b44438eba3282169c35b1c410b461ad8e1883b3025416941af812a0b420d6c093035902de04981ae8043008405b402380460762071c03301c5080e01a8202840b00d41024025804a110a298c0970a61011e00f8046808b007c0224535812e14d2299c0970a65395e1a6822a9ca702747294e078692381a6efc09f1bbd315e0168c568a97027c2a5447d807e11f223ac03f08e911e601f847888f700fc23d4477807e11da027c039009d153604f854c8a8b027c2a24549813e15222a3c09f0a8d033601480cc85d7027417542e9813a0ba2177c09d05dd0bc604e82f0837f026c0df404b8072012a026c039009930ee1378c3a8383026c0e040ef807603ba078c03b01e103ce01d80f2842300f410840f5807603d222cc02d08b10bb604e82ec8387026c0e1420f807a083a109c03d0425083601e820c9c17026c70549b589c626d272ac5971a5d394e13f82ec9ca313142f84e4f837a1ad2726c1b7085914463e585110fa5276e262851e9387276c4e14e4b86921092724c9e317ca349a723c7170bed26fe4fb89be9c8b05742134e438b4e2b9a720c4530d8d38fe3a1871b09c61afa71ec19306ed38ee39e873f00dd38e612c837491c3238403c4e3789721c6a71ac28504c938ce27786c49c631f545c04e2f891612342188442854f0a9c152830a9c5b193c41b48dd80c2267c46e4e2b8ca615b2714c60116e9389e42b852f1b02343a4f4c2c1048127664ec89db135125a64f48969091538960dd8428916b22d40034e2384be0dd24b1c9f312c5388638185cf1011387e0e983749c3b343c70dcd7f0f41386602485cf024d385e1268d2e9c2b0a041ba4e1383fe1b4a708c76b1065383e13083749c1b112435f4e0b830e05740e0498d93d226342b74d7d8f3e26c66be89b09c13228c2a187d09c0f07ac1154e0588a61afa701c37d06ea05846094e0180f2238446749258e9e24926ffc1fb16f137f63b08b789bf70f1c1b34df997f220d46fbc3b7163137d630f88231a9717cc2f8829102c230bc03743f581b6352c6f843f387ea021c1f94df39b022fe26f8c0db0b2a15c26f7c8e3106937b616783b7080d37ae15b82649bd318cc318806e9bcf18b4317806e9bcb191c34884fb0ad9) (ReplayFast.packedGroup 6 0x1b7452050098cf617c2802c4651be1400e00680090016400c8025007801a002c00487d5200b40144e74f7b9ef6273a802c02900560e8c1804a9786422a5a801c02900561f54526834d05fd40061c683749fff0c8411b4ffd879638b2673c63f19cd3fee2068157080d3fe6441882094330d3c50c4ff79fe6267a3b3c65b0ecd3fae7f5895c9feb1f5c5184ff38faa273a7f8c7d7133d3fbe1e682a710693fb612f871c9fd707ec5204fe9859e296a7f3c7d914613f962328d729fc7162c6c44fe1825204940c481c29fbf283c6c38d5a9fbb1f644e74fdb833a1a3a7ecc5150bed26be4d784089faf06340e14fd590ce192470e4fd38b56157a7e8c7450e8601ba7e7c3531f9b032417e4fcb8ae23f266ca86d49f8f336c245440183f6036c23286e7008637c44c78993194e23b44a18227021a10041884fc58dfa12927e1c46b08da2fd27e0c3a9075601ba620c821103e0ea41d58c408f33208440f86c102de1e627dfc1410bed3ef62a184a29f7710e423e4fb98a861ad27dbc16306f53ed61bb828306f93ece1c28e909f630a7c0e5824a9f5f0ddc1bd82b51c693eb60f586c09f570b3c37587a6870f0e1c0d2840e9f5306340df4fa783d61d143a182fb05fe05ac0374fa59586004400789ac830b00dc60781849f4726c43d04fa1869608aa077c18f01dd0616282818517e53e7e18682a3061d117622e85709953157c2b0816f195130f673c8c3c9f3b1ae435d84f49f3711447a94f998022004c01d4f978dce2eca50bc53b142d3e562d48595171d3e4e04b8091091a2ac27c8c5410d693e3e17287ce9f1b18a430a8b9e9b4716242b747678ece11846d14f8b821a23b44c94f898e0a1b027c3c1bd0d5d268630a855e8cbf268432f4f858c5e208a746cd4f18b10e96746862f07493e0e6af879e9f03025c04a87a69eff026c04f8db30d611da63b48834993f1d5464f4f7d82ca1ad27bbc741005600b43624d2d9a5a3dda7bdc029005a28c431485649a5b026c04f8d2d0d693de6314855e874b3a346fa83a51bcd3dde04d809f0d6528d651a8abb17de2e127bac53100c226027b9c5210d693dc61bf84269edf3ab441b45b38b6631da7b6c6e517613dae2de8f698c2a22da78cc32f1e313d9e14e82a5044d3d96113822504ee07627b1c32f035610327b0c3c714153d7e0fa86d29ebb23c40104e29876e38a27adc4650905234e46988d8935f232c4d74f599e82120a719ce330d8a1b043d886f317e211627abc45d0ad93d5622a8f538b5a15727a8c7050d7d3d3e2d8855e9e9b0a6c1134f4b8c3e157a46dc61f116d02de46d80b69e93138c2fb4f4793ea24ea7a2c6c10d8a1bdc22c48e38eea118c4718c949e8711542b04e7d812e39f27a0c47312c93cfe3ef8b249e7b171c5774ec9947e3b2279dc71b102e17c279cc3b7106d3cb679685f09e631ce435f4e8b8c063cc20d6c68f0d1605dc0d6852d1d153cde2c68f358a5e339c0ac86908a5714ac394879e9e6707ec5d14f31825a178a797c04309113cb60c985f6921f06b446dc8db121d135e34884d70d1d3cae2208edc9e530d9c793c91112a93c960fd8bb29d2f00dc0188e9714e13c8e3a088268a273b4c5f94477887a144c23b4f218e821b1278fc76117653c761e583c917e53c6e0c686809e330edc78a4f1789c2151278ac3851c5306ac2044a578c1638a2258c6e5172d001e258897700c2295c0034f13830205e40864f1180222572787c011133d3c2e7858b2a9d8724441b3460f8c1e3b0a74cce99177524364868bf3035a3c3629186909e171924784c7e5171d3c1e2d785c715d13c1625f85449e0711543634f01916e2ac2464c65b119232521d3c61f103e208c1d38d4a9dff208c4108757144d3bf6324856e9df71dac5d24ef98de61f2a77bcba70ebe2e9277ac1d304c53bae7758c0114753bce5ae83b1165d3bc6048809504513bbe5ab876116a53bb65a986f10ec22d5a775c625148d3ba612b871c807b004c007803c9dcf07ec5da4ee58e721c12771c7450d893b76021848c933b1dac5da43a7874e322461784f10bee3b742b1461380c226743094d4b9046352c40f4df5980220824c3c61f1046207c14889871bea1d043aa806f02c205ac2fb85631dc314544da4edf9dae0d9a76ec0ad1ca53b6e0fd8d549db31d7c5fc4ed79206281a76acba30ec22e9a769c60d0c12303a768c76117f13b3e3048ec29d9b14bc2d2868a9d9714bc3af879e9d932b14542893083e307c44704ec783f207d45fa4ec58b6215722ffc5ff1d8714a43454ec1993a151275fc2cf080d08161148227038e081251cc2cf147131b63a08c6d1bd2207a75ec1fb1a113aee5dc852f16d131b63ab8821051a0a0c362871d0e42113c28b8c6c9d7323fc4f14eb79b361a2a75ac949132e3ace66483649d633ac45bb858716c93ac62c2858d16bd3abe12688329d5b232c5034eab8de21b02754c3c718353a9e37b8b669d4b0d644044ea3878e0c32750c9ff10653a7e6978b289d3b113c21f4e9b87960f244984e998ed62eca604c13118113a5e297848a9d2b025c04986909d273a343198631180232244104abf957e004c007801112953a461678a2c9bff37fc1854e8f92860c2a746c81f10460e9c6004e8b917e243a647c9eb03f6323a743ce871d122e543298b869d13190c3248b849d0f2eb45c9863f1741)))) (q (q (ReplayFast.packedGroup 6 0xa6c3b4508786ee0df40b7828300dd42161a883530095420e4748a04a103165463f507f8b5e157283ec4f302de01ba83dd0770c5e379c65e90798736208283bc823103e0e7465e507598020eac41150738e5212a438750718ac61af4180506f848e1c52836c5430b7a1aaa835caa70022003c00989e0a0d318547e95067a0ca2d6c4308bcaa0cb21544368b5ca0c72d6c5a28ddb16593f667ec85f292f72a7c0088013001e25ea296c52d0c1240ea306c1a90c1a1a3a830cc1b1711310624b8c56801300246204c3d801230f27e0c0091f813e660048f98993f002464f4fd180123f426fac0091be93a4e0048e929f4f00247d3479980121e62654c0091951352e0048d4a9dff002477f4eeb80123baa51dc009147500f6004803c874f00241d34e6f801239ba636c00918d939b60048e6c9cff002473f40838012020a549c009152539ae0048e6a94bb002452e40818012020201dc009007502160048084807f002401f4de9801237a2492c0091249379e0048de69c0700247014e3b801238ea6f0c0091bc1331e0048cc6997b002465e4c9b8012326a5f7c00917dd28360048a0c991300246444c178012305a513c009144d30d60048c349873002461c406f801201ba609c009182530060048c00982b002460a505f82de058c1bc505d8eba31fa82dc0cb0ac541663298832a0af1714090505589c61322829c28905d94146160823aa09305840a54eb39222244c759504184d60a4a52ac62918c11b2600489330746412444a899f14aa0bec17e87d70d9227ca71ac28104c529560049049113626b44418999112a267c429904100360e8c041832106920d2c19b841b12ba25ec4f086eb0b4e1fcc4f18be514aa25448288375104e1d0471a5051801232cc4298081126641440b1814d06ea289c140830094ab0f1c52a5051801202040b680cd0c3e252c0a68643196633044a85049801241041d18083209241441a482eb05162082828c009209241041d18083126632fc410828b09e60bac037816d209f07ac1814ff19fe227ca824c009074624cc8248c9f1041412600483a3126601a4827842d069a267c8248cbea09f0e8c0b48822a0830e8c44c90410ea62082820c89907464104411504d82ca10a2820c00920820d344cf89332091412e0b1814ca09337a48225041926622641d188210012410465e4dbd869236f2823c321060541163eb89f2a08719242c28d88a083208c81fc16d05f940f620d8cb2874b00241d2503b8c921a2a817c881103d40760df86b0874b226c1d2501781b60422805c6ff1011401e0c780f09feb194c6934f778f5e1ac26d7c63f0ad9181e5f98607181d325606c86550add2a5e32d8c94949329241064a559416257a526c2630e39292615d902e9483109c21187c311492886329856e820b041429a4a19834624c2016c653106d00ae31f856e805317c4006c51d0e35002e0bc817b106d0026006800b001200a44cf8ff3001a002c0048029133e2884016802b143228f45244a19943221743f18a5489ff043c245819d09fd28c66ca8570944328845268029943200a40158a29867a0bfa510ca41005a00ac51087250d892886006800b001228844ae901d152e36bc4f58d5f200e28a4518801b059e1e843ae89951eee3fca6d7c02d0052003400580090fe6160c3eb856113e528c6006800b001200b40158a310d89288650c80290056287619c82fe9433003400580092076267c50c8a491442287480b8a318e963fca510c00d0012002c4af8daf144240ec4cf8a310b062a5c80e8ff50fe6278c801cc0518353fd6006800b001240ec4cf8a191492400c514802d005621b44e78a3d8e961b1250cca310b062a5c006800b001240ec4cf9003145221dc80587f3143228f45108daf13c63014186802900560bfc180837f13de232c20382cf143a0d3c4bd80db13ee16ac7fa4a19801a002c004903b133e400c51488771b5e28c42c18a97005200ac80582ff06021fcc1bf89ef1196101c20482cf0356286450e4daf801a002c004903b133e400c5148a21076225446d78ff2a07728c4014802b1fcf1ffc17f4f7b9402036c49e83109b5f00a40158ccd87320c02518d00314522884014800d001600240158a31076225441808399139e36bc7f34a31952e28c4006800900163dec52690031452333400d88650fb62952666cf7b199a29327f5c58b1a5d3dee54b8a31200628a443c8f7a9463400c5148029001a002c004802b1fd624f44ab903b149a0bfc180835106fe257420382cf14622922666c02d00561bc43614a31801a0024005802b005a36bc51887d9139e1d2c6664feb801a002c0048feb133e40ee006800b00121f5c6d789f29fd728847f5830a9ef728f4006800b00121f543eb8f7a9fd700a4006800b001200ac17f83511fd540e616790378a5e1e9a813c0cf204d40d61f48374a06709dc20350318b621582469c25f06f901164698044a05f0acc38e502d857a0fe2815c25f07d20df2814ccc50811118632d84610ad9409e0ce8120a04b1d7c41a5023906e333c32f5021821624e4187501f913e1bf440447718ee2238280ec6e514810f3e1e7901b81ae0c3280cc2bb0425405e016802b0dea1b1a80ac61f0ac5404e32188370bc60ebc0958376a02322fc4a6441185fe104418044af886612ba807c943061d4036070856ea017) (q (ReplayFast.packedGroup 6 0x2642d74cf3819225a61a782fe8b5f07ac67944db83d60a8e1a482fa830b2a8c0c28ac70dca1b9c5698dd1156506166bb8aa3030a2b1c2d78abb07ba2b0c6e88ab31b222a7c2d2804308ca136c567852f12d20a8a4dbd00f1375136e378809f013a01f403f87db0fee43420c2c3dd158637445598aa31b222a7c2d28185158e136c56786f10fb61f744048adb1576214c44f87df0c9211945578aa7067e093473b44db87ba2b0c6e88ab31b222a7c2d2804301f214bc1518dc31dba122c22089b720fe2aea151c3dd158614bc43789d71baa1e7a0c2caa31b222a7c6e88ab30642389c3788acf1aea0f74561852f10de1694021808f142206ac1678dd713ae27744ef80031b86366c465822704523b7424586930d22103c2068387054609ec26d81849c4f1f6c5518d91219e2b3c56d8d4507ba2b0c6e88ab30a5e21bc6c88a9f0b4a03e43cf8e2713ae2aec6e18f2b20fd433e04f809d00fa01fc3ed90cf155e227c868c7d30fa21ce43c850cf95b60f745618321154637445598a9f008606ac19e8aa718aa23e45f286cb19e131561ee8ac31ba22acc2d280f9021e043405980db18aa2aea866c89f1d4940461cc8826871340441c450cb8192158a864c2610e3937061ee8ac30b06166c6e090a5156d431e05785f2a15b0cc43f9447d910632fa21ec45b07ba2b0c03e807b00fe2aec23e856d087a42b2862c9130bc1430e49985f2a17f0e8c56b4cdd861e33741124fc59f8a3eec2514efd87ba2b0c03e807b00fe18f43218abf1dfa17ca786c4df09b21a4a326c64d1e19234646880469dfb131c4994e8d8b0a3bf24c6c98d140136663fd855c926701ec0318933002a09840a5493380fa0194499814904c534b64338643067d33ae39d881e98b7090411f81dd0425279e1de88671326230c46589a7140233aa1eecc5b156e0f7455990c31ba22b4a2dace8d14010f7669685b515ae0f744f34d478b8235e21eec09b07ba027c62d8ab721862b4c2df86ad0c7a34b444e8acf1a8e42fc8628abb106628045638d991d1943168618d569a8f351c696889d15a6430e2da8d7aa183194c5074d479a5a16d456b8d4713cd34b662d8ab70b6a34b456b50bf98b62adc2da8ad710a634b669685bf1aed0f7662d8ab70c2a0f7285ec6eb154542ee23288ff12c942e63ef83f8a153036432e856e9a73079418040ff80860cbc07f4c5b8b6a34e25e6c1d7044923ae066830089fb13f4283879e8b6b027c04d90bf0b6a214c449889711022b4c475863d0d5a2f3485c8aba979b16d44498ad310a6220444b88eb15b601f403d807f0ca62f3455f4c47877a30723cbc4c70be116d669685b515a61e5c62d8a9f0b8235323cbc5b515a61e5c56d90a9013e026c85f86b10c7a34b42c1874b0e822b3c565885d1a4e280466890ba8f2f42a462390bf0b6a2b4c04f809b0d6218f46968ac70f2e1d2c3a08acf15961d748578ab30b7a35322dad0a9013e026c85f86b10c7a34b42c185b50b922aec5598ac7141e263c61184651a421d045678acb0dbe35ca854d0bf103d2f3604d90bf013e23ac31e86ad0b06226c5578adb159e1f5c55b85c10be62a7c09590bd13ca278c4888be5179a1d04791837f21521d6c418871d04860dc41b48aaaa1532b6c03e807f1b4e2aac1b88cc38f1e1c725e6c5f10be601f4032807f00ce2b2c4da84cb0ebe158c00c883521522f3413283af10320dd2475c89b155e2b6c85f8acf11d60ebc1de83b7154e2aac6618d2721822b2a661d0bf198643061cc8f22a17f18641ee4cc39406357c56d8acf00fa01ec032806315961d7c1cc90971966099400a81e5029a0bec30c8339104e2a8c39286eb1a5123ae56d889b155e2b3c04e809900fa019403f88eb153e20dc5008d4f19a2330c1908331154607ac12082fb046e1b6c563878f10320e640f78ef51a121c745654cc399862aec1ff85830b961fcc3748ab29987330c55985b31a99330e2db86e90fe6167c55b80c91ef123ae44d8aaf0666330c55d90b9106e280466887d7156e23ac2d989891565330e44d8aaf07fe165c66190bd866642ee3eb87f3156e1ba42de8ab2a17316ac6a650b784f2101a85ac881104542ce30f83dca16305241bd4dc187ba36cc2c785891b8142be2c98c7ea15b18f431f90a6a143308c50189fca10306ac6cf4f7f8dbe34327b4c1490bed34ce36f9080988f2aec3358f7e8d0704a409380ab01e90ffe5638567215a0ffc62389e30d0636145598d331a9936162398a0e9a67159c6c286f308aa2b3c4db876118051a0e4158567013e026c03d807f0d05311e4158567013e026c03d807f188e1a0e2c4858f0b262adc5618ab31ed21a0c1ee86ac988f0ffc2b390ad2142027404d87f30fae1f541908ab715ae34cc55783a3085a2264567876112ea119462389b6a15b027c04c807f0db61b8c8518ab287ff1924561809b0c7a027c1ff86aca15714cc34850a980ca019c41385f307322f32853c5f1157d4296064855ea147128c7dd84a4a143214c42f8d2d1585427e3a1844d0e36146c21f509d87a2426c0af8bfaa1370cdc17e509985ce1f2a84bc39906e9425642e8832a1272c5c5a38ebd167d42460b68c57002e033252dc3b114b63c9e7938364a11f0984390476985fe0bec0b58768a11b0bec845c395072e01ba844c2ff05f61b04361816b09e21da6148806e8537) (ReplayFast.packedGroup 6 0x304455d86490ec20e6441c8aaa81db1c946b38dab0f41023e00a81e51bc1018e0478ad300c6345203dc6430d1d018e03d8ad71b8e018c557808f15a616bc551832301da280447e83dd1586364454f81ab00863152076c07b15ae023c56980ed1aae31d44428adb013a027c37887cd0eb60f745618063155e21cc4fe88351a762aea047cd7b00f703b46ab8d2115a601ec56d8d971a2d01ee1ee8ac300c62abc0768d2115a621e46ab808f08fe01f403d807f080a04044f18be51422209c1cc8aab1e72369c31e86430eb62afc2f885f3136a10ec499871c94232b4c1ee8db32166159c52c440581da34846728ad282030f745618063155e21e42d180ed1aae1fcc198821b154503b6567840515b62b1c3b086df011e0f7403180ed02022844859881f115a2b0c297844117a233c4656c4651863120c601896497a30f7456185a51b25040650883dd158604042d185a51b262b4a080cacf080a2b6c6a2840515b62b3c56b8cad1596061403183dd01da2b0c557887b0a5e1f545698101106628144068eb6820303e40804a11811e019c23f845908760f745618ab70b32101456d8063155e2b3c43d852f00fa01ec03f8d4514222afc5e88acb158e30c407c87dd1c4217c2618cacf195a2b5c20280ed07ba2b0c2978063011e110456988ad088636cc40f4c1187ba209c41080f911592f4603e807f011e1014076806708fe30c422c4a598ba20ffa508c6430bfa31c434544059a7a03b45638acf0dd20f7456185a300c62abc43d852f011e11043f08abb0fc611942028be689bb068c60844438dd2110a076c063155e2b3c6b38acb09ba2b4c374857d14b203b46918a1094b3023c37483dd1586168c297844115762b1c221c44308ca33e22becd4d15a513763ed8d6715961c941ee8ac309ba2b3a031c3dd158629645e880630e4a355c6b38acf1596137629787dd157615f426e406394b2027c04e80630de2227c3e9406394b203e45678063159632b46158ad6995b1c9c0c24063811e29645e8806300ce11fc22c807f00fa1e3c07c83dd00fe1f7438e8a251c42430a615c895103d2436615903a80c7018c5e88a5901f20f7456187251aae359c5678acb0a5e2b1c36f890c80c7023c5e88a5900fa01fc031889f112a2b3c56b81850e4e30c4565406397a22964047807d00fe31d40318c318f1e2fc2031c3dd1586296463a8acf0a5e023c2278ab70b32110456380630dbe120c2328cf080c72f4456d8acb07ba2b0c6188acf12ca370c5f289d700c6378c56b4c75813e02746894bd18fb629665698d7b14b22b4c6cb847c94b32b4c047806500ce2b6c52c86bd1aae359c5678acb0eb21ba43af83a317a2284252ccad315b60f74561885f0b461f543eb8ad7156e0e8c859882911322b3c3748a591402334465687f315460c844bc4a5987463c8c031c3dd15862b2c0318d05157528461ee8ac30b461c946ab8acf0a5e21d43cf890992121fca080c07d00fe2b6c3c7871d1dfa1c6a047cac7011e1afc6ab8acf14222b4c37483dd158621d42978d6715961c940808abb0eba1e7c71389d694230404678490d959e1d741ee8ac300fa01ec03f8adb18621e7c4ea89d3137e2f943878d27094e18f432190a68203040456344dd959e0f745618adb18621d7c6c08d048203023c1ee8ac30d7e1c946ab8d67159e2b2c29786df0eba3f946a789d70f3e21d469e8c30811f1b6c63a8abb02022b4c37886f9159e2a8c5638da908ca0f74561852f0b1a29640478a1110c619243b08c031346274c4b28f350d221e9c3cf848b09060b1416782cb09ba010c10c8c0f0dae24346118179140620ea682c6491a4d32b63f987d706420cc419a8ab7155e2a7c1d18fcc820331d455d87e90db611fc5638cad159e1c146828101188a3f9456586c51acf1c943a08f2a82030f7456188750a5e2aec232858d013a02644f189650fe61f5c2458321156e08dc0f78be91f96040454f4d05995a1fa423f81eb0e0932b663a8abb158e11941ee8ac30b1a1b6c37a8d5715463414553832b1ace2b6c65687f310d621e456b8aaf07463462656c1fb195a27aa682c6db18ea2aec563847f0dea34146b3907f8fc62b6a6c2c58d141d359e1ee8ac30b1a217c32487f31b0a278a682caa30fd22aec1ee832106620cd45578a9f0fc62b6c1ff85d11f9a1f5485f4c7598ea2b3c37886f515a62a8c682832b1acd341663a8acf0de22b4c56386f515461b6c68285671b6641fc2b18d4ca0ff03246a64d059aae1b140eb83dd15862b4c2d18a9f008634140fd8d669a0b355c04f809d044a24846538c4513d61fcc4298d050f9d355e392874b1e5531d66ab86db18ea389e66883dd158621d42d18e27155e1fcc19085671b661f5c55b855d0b622a7c19a8aa303d61b1417d872507463cae0c28ad69c4f1fcc0768d4c98eb0f743f487930ace36cc713872518ea1f84456881f1af531d67138a010e4a35ec1ee8ac310ea1e4c2b38db300fa01fc63a80630f1e3b2a031c5671b6631d456d83dd158601f403d806300fe019c5658d270c8618f455f85f30be2209c2658393002e052a713c9d707ba2b0c43a852f0db6389c3cf4ecb80fa01943a0871d1e461b140e8839304c5389e56387610fc22b6a0c2c1851b8d37563768eca9aeb0f7456187db0fbe1f7456d8aa70d962aea0c2c7d515a606142d7c6f9013a))) (q (q (ReplayFast.packedGroup 6 0x18c7e04c9f80c6327a788c0631fa137d60318df49d27018c7494f0f80c63e9a654c0631951352e0318d4a9dff018c77f498780c6261a775c0631dd528ee0318a3a874f018c1d34e6f80c639ba636c06318d939b60318e6c9cff018c73f4e6b80c639aa008c0630021003e031800e8027018c0094de980c637a2492c0631249379e0318de69c07018c7014e3b80c638ea4d5c0631355331e0318cc6997b018c65e4c9b80c6326a5f7c06317dd28360318a0c9913018c6444c1780c6305a513c063144d30fe0318c3e986b018c61a4c3980c630e2025c06300950136031804c80df018c0374c1380c6304a600c063180130560318c149dfb0dec1ba819120953bd603186210c3a01ba767c63f141d3b2e0b38fcc9d8f0ccc2cb87f299df164c6774dd181923742739c28f060139a603180131e1d314603186790cf63142724c06303d63eb436184f10ed138f65e283bd16ad38d67998b229c670ef41864def8ec21b7c6f74e298d5e1acc27585469c4f35cc612830c9c43018c8454dd180c63f3417f8c3d051a05bc1d64dc985220a3c1814dc780c6300438e4dc580c601bc51384bb0be11eb63d68f769b83018c0098f109b67018c7e0874b1c0936ae6d5886910d62e9a6d5cba910de2f026d4c86910da2d5a6cbc7d71655364e0cc8e3c9b230ef41e38b5b1cae2d126c0c4630a46122a6bdcf590ae135de03186270c5601ba6bacd510da5359e1de883a9aaf1c8438d82b704c535360318011001e004c4a84d4990961c6a6a2c3b1064e347269ec2b504c534ee03186230c4a3f046fa4d3380c641d440f4d2ba0ce2f1a3ccc0630e9638143cc4d2380c6115445b86bf0d8629cc279828f00dd34864dc88e70b1a19245074d1583f61b9c36a4d1386ae227c8054d0588ca16540808cf99b2a15ca261c01909860992678c063097e01bc30d813b0be5339600b80f08f7b1abc3de86ac992f05940df4c75833231be0c885f298ab05041bd4c4784b21c72553c701154d304638087d297a30b643e74adb832a02c2118cfc500c608c40254ad78a163c5a569c3c706252b3e07280809597116c4ba4ac7834639f2561c2430e212aee2c2863f0d152ade0ca83f0956701a431d4aaf864a0ec42be4a5780c6003c7cc460594ae2ddc3028b949557018c0088013001e273a553c049047d2a8e15d803d80c600f2200c59508012a7e1fe8fd494b30c94623443d8b4e10f2508c8631a091e2e031815f00dd1e263c4808b0f1506b674a81ac88030c8c20049e7806e3f0a499c7391c65247e01a8ec68887164c221490f8dc642ba41cc75d1a65175625a909e8b77219c78c45af90ce38a22bec8731e2915ee049890e887b0ccc695440590ee3eaa1ffc5991d9d0f7628e8e68830b1bbc73941018dbe3f92077c2b31de903b60e88e34813f02bc077409d80c60044007801312bd026e0318011001e004c4f84099815e401a03fc063123d00f6008803c80fb2e045e58e8d1721019e1c9882280cb1104363406380ca019c569807f1546018c1988aae80c7019c569806500fe2a8c1958aa720fe019c5698063156601fc551807d1576019419a8a9f07fe17146a6407f80ca0c840318ab3013a02640f586fb048101f60338ad300ca018c559832b066a2a9c54f85bb1a91019e0318ab30dee019c5578dc90309019e2d78aa300ca1f7c1918aa680cb018c559806501da2abc6e4883880cb2b4c6a680ed155e019456986db080a0f74561806315661bcc56788750fe6278c5f280671af642cc23e406795a6018c5598ac707ba2b0c3798acf10ea01f403f8adb0f1e1d845e8857d02022aec68289fd15962b5c8598eca80cb2b4c0318ab300ca2b6c52c83dd158610f455d864910be101435f857b1aae359c3f98acf1c922b2a032cad3087a03b4557806315660f7404f809d01360264032806717a2129435f8d571ace1d6423e83a32166220c2ea834b085906160c28ad6887b3534080c5671b66018c7aa8ab281f30f1c18540ed93ce2b4c3ee89e715a610143ef8aa700c62acc6e88ab701f203b45008cd10202230c1ee8ac3013e026455d843d030a128c56b85cf1a422a7c56789331b51279e20280ed14023344080806315660f7456188790fe629642bdc6bf0d86355c0f590bd159d04060318ab307ba2b0c36d86f715a621e43f940ed880a018c55983dd158604045538d7515a621e45558db313ce2b5c2bd86db0df61bcc3f98aa3159e2b1c4f589ef059e357c46580ed142115ee5558abb00c62acc04f8099182212942bd849e982335d45698bd180c629645594aab9aea2b4c6bd8d7515a6353455583dd158635d4569887902022a9c20280631566115463790b30ac61afc36185c50166355c0f58a9f159e2a8c0d580db0dd6325c0844aab87ba2b0c6ba8ad310f20404553840500c62acc36d86fb0de61fcc5518acf158e27ac16781fb1abe329c11080ed03ae1b1452cc4551a992846413837f07323fa455549e79aea35da0c2c1850e4a018c55986bf0fb2115455b493381b606ac32489e71d1920e66e88dc4880b018c55983dd158610145698dd1156e1614678440587ba2b0c2d38dc1153d04063ef8ad3080a018c559845507ba2b0c43c87e30fca2b6c55d87d515ae04046ab8d67159e34145654101958e018c55986bf0de60402202c7df0af9040656783fd07ba2b0c3f187e515b6) (ReplayFast.packedGroup 6 0x52c034815f02c20574133907f092e157a83fc6bb20fe1f6c89b8704888714bc221514b820226c46f1513783aa1f8c421822f045a10b41f8507f8dea38d60ea87e304210c6e00c86bb063612dc7a2913d18573c5441343439c6a2c2218dc6bb063a022c0448019002a2ff41fd83f720fe3d141a1806b00da052c2fa863d0ce6198c28e871b04ce07540f7831b18561bdc37c804f0de21b6c17d9151227e45d42c19149226e1f645bd88c516f144de8a58b92a0ff0c74044808b17fa0fec1fb86bb075e45f489b851d0e3641fc229913d22d732244135161a16a44e619b82faa0ff006422c907f22fd44de0458089003200543f285f5029601ac034816102ba116424b84950df61ab41758827179e22948b5842d22c20c8489b8bc714162f0a89bcbcf226e282c89c517f83aa01b4133517d81120c740458bfd07ee1aec00c8015075e1b6c3798c1708b201ac036814b0bea18f433986630a3a2f3c88a916b04ce459441b81d5140207bc4619161118a2da45078b8aa2f721ac5d651798fae2dea8bbc7d5179145d62098127011d412e0b08300882b209c20a881e863b022c8258fd906e61aec37a831ca2e7106c20b87cea2cb45c48b28bc6a2e3215442f8baaa0cb0d2c7e64d2ba0ca34aa8b7c88b0d5545b65b78b91217a2ef28b5cbc922d31f5c5c1516797921f545e5516590b22ea28b1c2e911521f3a8b0cbb322bf1f5c5bc51458116022417d8301019a3e8419d83f8a097022c8258fd906e61aec37c9144a2a32dbc8a88bc2a2bb0d4417d515b97962e443248baaa2b32e8c3248b88a2af2f145c68649174d45562328b8a907320e45c95153976e2d4c5d18b8916162ebc5778a111d5a421a8a8cbcb17222ef45d58bb51a4204028a7cb8d178a2ec45dc9147229b1dac4ba514b975a2dc45c18bb70c163f7a8a4cbc5176223145dc5147976211945b5483996e22f145df8bb710722be28a2c7df0422075289fd13f178a21645d3513f90ae44fa8a1ce5707f145065d68b830b0a2e4a18ec1d5063a084289fc86f175944865e2885b16ad412e89080890d76412c7ec845508ae0dcc1b7814103aa01bc83f818f052644ce1708704a09744848258663226644f2825d04b227b449c89dc7d522731f645bf513796fa1f5c5e05135971e19245d45133904e207c1c988aca2630bec180834f019944863ed9120a25f21c44378b50a25b44b48978ae70b222dda897c5850b162bb2896cb8716e61674574512b8fb22dca825d12b096e412a895c5f506de209a890c6bb22423f6422a845706e60dbc0a0870503aa01bc1168292a2431aec33c83e70116448437d821103aa0dcc2f951218d76006422c870509c617d41b9836f224144a658d8b29164e2c946f18b22a24f2f1c892c7d71701448e6d58bc3178e21d45d5512185f608bc0ea511f873a01ba88ecbf70615446e0a087dd0be619dc0078e691c42209c88cc7d51555445e279871aa22b01bc25f8e6aa2271c7439e8e3b18ab388462a418f85720fe2057c18f015e03d21e2c59b0b122eb43308b9287870f0c1e28bf2a22307ac1a483029f0b26fc4d94a0d91363e14506510f83f21dbc36950e1802243827c8c8a31f2144367ec89b50bed442e7ec85f7136a158a884c85310ee21a45ae8bef1795441e3e787c9055609fc37a82e8a0cb41945ac885b17911116222849f09c210fa882c06f216a42da881c08701121e32880c4ef216943fe37a8e48a1fb18fc2c7856ca1f716c485250f98b6243dc064855f09de37a478a81e7060501160d481ab008943de0649030958f2b1c20650f590ee168c4848d0a981304b460450f390ee0cc475f50f190fe1d42877c69d0d2e1572876c4c70e35438e2d0859f15c90b2616490e2a1d71ad43348546a1d30f441bb50e790d22f12872c2af0f9d438e0cc851d057a4386007801313310b2628e8199057a004213dc27b059208a286fcb5d10ee2f1286ec7d10f920a2c1744ac395860dd286dc167037d4366009800f002227da86bc8790135038e05180e2998b169c3758cc5210d0bb664b86b30d6216ac0b680cc847f08fc11e828705d9435603784570ab9434e19a80430fe633840854889866a010c44487f2a1a30a1c17550cf8b8235dc2af50c383ca0bfa85fc1ed0ed21b12662ccc50fe533c63338cf08ee71d844ba47718ee61dc285ec76b121d42de06282fc8f871f0c3dc8292a16b0e841cf806ea16717cc2f88141097e01ba71cc39b1c7142be31490b4a14f0ce43b4509fa13e2b8c1938adea13f0ccc1968b189f531ad47d486aa8ea3331c3a8908d9042207c3188f14a10f21ec843508b9aea20ca462c76b118a3422844c36504861c72843c2cf1ec51d463a88f14a0c32c7c8308b0484bb097400850858c5240ba83fc2090e0941f664f8826a0f71f04357507786f606440a650758c02404a833c391071e01ba825c82720770e741cd806ea067208c40f839d193d402e37d88baa00f3f94663839b1bd13f9643f8f189fab0bec6b583009e57225c7954fd188ca194c5b14fc584fa42da13dc27b20653f0e19181f308053f064ff89111bf53eae12a83749f4f0c8417f4f998efa1dfc0074f77975217f45ce406380c641f27acc06321093cd603190868ed3018c3b44f3380c64232795c06320f53c6603190769e2f018c84443a580c60e92004c063001130f60318c3c9e2b)) (q (ReplayFast.packedGroup 6 0x47ec89e861924222fbc644841b05f5484e3eb8b34a42322b4004520f8832106c359520d914e1acc0c58c9707ee0ae415a80bb2417075404152058b42162457451fb89de47ec51387e3240e4812904c7d713d62dec5be8b7916062c74611919aa40f220c5f7520598620fc415a82af24073c541495201a3fa1f5c8ffcba9178221ec5ac51fd96fa2ddc43d8b4a998b0ccc66251fb89de3d1489e51f3a3e621c66d48bc110e22d628f9cb5b178e21dc5e151f186760bfa8e0c51d00252ade7748d49230617b41f88ab7016202028dcc3f71152439615e90e4a30f461c5d5886716b5461e42d885916a145ae04583faa28b005c21d831a9e6f2eac2c78b909ca322343c08f8e98df30c44da800f06370c6c2fc4c31811206444da85f8882b1a0404587df07f50c6e0b18191029505f618d841502fa1aec8c18c6f1862113c63a845508ae34f472891ed010a183c37885470f1e1c7412c806f0fea446c3fd86811efa157a728cd3d2306307c85985f3010a09641b7871d05261ed43c74d3d909a42cc12c884b0e3931be791839b073a0db403784e30e4130c620a918302fa0c6c637819923da30c437b84491fe130c66378199082a460c618831b23ba1c6c28e8013230e183a637c41523061aec0be831b0f2e307c2f88c6f13e6021425f8f450fae39a2618c84d02fa105418d8797183e4702601ce21060105f620a831b08821aec8c1916b089e31d422a8457186245148b5844f0636115463a84152306110435d845718620f7400789cf02fa46e2307c00f1fed05f68b58c75082a460c18d84410d76113c22a845718620f746a6800f132200bc01c801d0c7a0ebc36d8847109e19d4332871d13ee468c7d2809d0486098c232858d04da09fc3e7801b10de14bc241896712ca25ac4888473180626a41b585730ec61d943078f3702fa24c2618d1830db617cc728831d0296157c034815d0b0634f438e8c3123730fdc61e83faa30f1bc43c74c318eb639444c885f1098a1f84422877b13ee02742a3801b08ca1ac47d2852f186145ae20a91830636461c0cc83dd00263d2437b91b8a28b207c8b59144a37306648f95187882a460c18d87971e92114c6378e5123823c547914e519ca2003a7a4d1dd1e9211628a2c84707ed3d260368d56882b10548a2882706de0e6c1ce8f4900dd451618d8415075e1b6c8a2844f221a476c0a4884d1fee1bc437c87df23f1451618d86bb082a47c48dc86db228a1bc437c86f723ba461c3ef9142a3f327844e78999132a006c4ae895f10ae47de8cd91f59aa231928c3cf6907ce0f5c5fe809b20d6004c555809d1b82265400d919b1f470b3c438875d0e4e3e8a8a2c31b0d7610548f891b9230e476c8f691b11fe2004c2fb836f028245128f9c013001e3fc28f8c08b056a0abc4da8f690bee020c1b78141089a46d28f6c00f0a2a3da28f1c44d062a3cca8edcc1f236217c28c3d1b907d2461c33c8c510026003c822518787d246e460f91b117fa46aa20ad187082a478c22b844f23b6461c8dc86bb063647b41fd808323df42d46b651eda3c6115c8c386bb187b0cdc61e82fa928b2eec5b68bb316222e3c57a876b08ca010c4a251c996d22c345d78b8b23922bc2384c70906c947ae89f91b7106e28045018d4f1abe47a489487d916f62de475e8b02a3d32ef45968bb51d7a2c4a8dbd1b71795478e8ed91b923c20fec04589b5230e1aec8f185f6a3cf21545de8b91176a42f45b751e586060c742fb51e3863a1042089c113046d424e59e909315f947863ef913ca3bf164c2c48b5ea3a7474c5c150e7a1ce2f2c5e3885d17854776271843b08b1476e8c391b90d76476c22b910d063a475a8edc7db227947665d38ba3174a2c8c8cd8b08a3af42d418051d586ce2d0a8dac29300dd461e8dc91b507ee022c4da83f30d760c542fb831d05fd4486890918710e22d728e9cb710b0e2e4a8e8cb8316be2df45b98b79239f11946f7505d977e2dc45e28b9320ba2eda718c7d71c61472e8e391cb2249473605f80b0a3971f548e351c988ca3cba8e3cbc917762db45c78bb318ca11946a88d10a38b2efc3938bc4a36b21348da51c396622cdc58b8b33167a2bf42008ae0a383273c8dfc7d913e546f655587d518a146ee5a68b4916a604045ab51b9811226d48be51b78fb22e0a8dac7e30be617c40c889b501160fc28d9c31d2096052a8d8c9b5087602128d7c31d221946b600791ab95561f5473451a98fca1a028c6d18d1e71469e4da85f0933b26745de512fa25e2d5c4398ba6a34b0d3c17e51a3892a13a42a251a18ed631fa8cfc00f003546762cc8b86a33707ec6065199a092209a873d0e71792215c5e0431d815a0c728cbcbc316b621ec5d5513fa27e2f2c5e1886317554656035806d0759464e5e58bc310ca2d6a8c8c1e105250c6e18d8c7500220ad403f86bb03a9463e5b78bbd176a2e445e18af71a0a2cb2873c85521cd341606d8d04a31b3ab42dd518b8572096c0ea518987d20fac008518790ae44828c2c837106a455c3b09158a3070af415a871ca303228c3e743c5878a2e0a8bfcafb210e2b7a8bec199032217d283fd16101960784037431d82be052a18dc089063a022c83f83fb07ee0c6c35d845722c145ee5e98b6d171e16345d45175a2ca2f248bd8bcaa26f2f2c5de88c5176941fe18d831d0116022400a8bff1fb2) (ReplayFast.packedGroup 6 0x2ecc5e08b591f662caa6c5cd8b0be1099e4da808b00d204fc13381d5236149764da923d0cf2214292cd2591639496e25f8f14a4b30ec45a552578c162e8a92ac14b04ba14742fa5237a4a612fc91c871d04a648da929c71b056e1c82928d2510ec22ca46608b40a4a32cf46608b24a49f094c0418207840e0752926c7872472020a925c1db03a949265a28df91795491e043878f246949163c382530e39490e0be8145010149060f382faa47f229c3588187037d48f628b89b4a4772cc41de8b169daf3b5c1b2523984ba1c7291ac13b028a48d40374d0f96ba2d346878b50a46f01bc13180c10105064e2f881930bed48d67748080a4672e445da8a0f16dd48c61d88b2ca45f0f1c58e522da21a3d2c0c9c193063948ae574859315c9489e5d48af50b3a2dfa8f1c3c7165546e65a283c71659450e5a28b6f176a2f1c5968b9115ee0f1c62c832d184a3072899cb45176a2ef4596876b17f121165a283b716b5107e3b58da687bb2cfc1db8b5486df0b7c3e7417d801e052a08cc17d09de0f7408c836f238230c435d87df0fb6107c4229142a1cb43943b0875f175d43965d8876b177121167109132883f48ac0374373869a0bf21b7c17d09de04641ee86bb1e8a156c601411987ba05f42778119087610e48e08c310d7611241b78a270c320e6c77f9133002643942a68845115a0f4420f829306e617e433987e6908b489c422851ea1cb04641ee91c118621aec0be836f144e0e6c8998c171a32478c1fc436f8232113c22486bb07ba4704618843b02fa13bc872922d0c3601bc8dc91e306de1f9a899c2b5055e0a4a1b7c6610bf20dcc1b78293055e44cc1fc51b98c36005c1f483d7244e17e41b9836f052644c417750e58d760f7408c91c1186210e421d817d09de48bc30d806f237217e41b9836f05261f14872522f82fa13bc1ee8119089e1aec916c63b245705b460151c188761c848c18bf106e617e40cc91c0a4532f0c43b8b5aa44f0fa433c8012a44b096439050e58f860a4c87287b52447147c009522187f230c60cc8c30a4331154382409f813e160208cc17d0232156c1ee84ef0d76300a8fbcc6f17562f1c43c8b5a93b719e43c289da98df31bc5ac8873175131be435886d16a104660be83dd18ae1aec379811923ee31ba907d18304b2483638e8721098a1e3a8fbc619227946a688c899e9c4f2f245dd8b1117662f048fb8b2a98df13bc90b8f330c76002420d88ac87e7289c1cd8efe823305f462b86fb092a1aec62083dd09de0fcc3328118882b09547f8411987ae0f9c7108f3306020d7442181190d65104612a899e87e713bc90b863b108600221eec17d09de1aec1f99183082a0f742088f450ab61f7c90c43dd80320c6c1ee8199002510460be841507e6460c2088615241e066452e83fb0a3a46a2208c17d188210541f991830d7613bc62b848f092a1bcc90e84110c3231bc8b0920d1c4d48762f4871b0a3a1e3a620c5551881483e20a83f323061aec0be84110ab6389c90c514593fa2cda208c6bb09de315c620848f0de61044637c3fb032a16043f34ab790a645d45f7916a8823458490b88ad082110561f9817d156e1f6c20a4ab78bd2213c38d441587e61aec0be84ef0636105430a8c57188212548c187e3156e0fc485a920f05f52ade0c588430d6510560be83f30636105477a855b08aa13bc3f18c6f0e0a39444258ab698df0fcc35d877b0e3a0a0c180441587e61aec0be84ef082928a600890451cd110564219217082334ec31d431b802e131c18d43f38d7605f42778c6f033210448a28a290fba1054331861b002601bc15a82af05261f7c85a83f2882b066420a51fb912a2fba8b5d16b23962e9c4328b50a397218c4338b56a2d72eb45e2887b16b928a68a28411089e112400c8c6f033205f435d84ef145245ac51386190d02022c1fb826b17de322420f8292a2d70ebc36d916b21ce472a8b5c3af0db648748b551b98cc61a5c34a90e5002545ae0cc83f322d60fec34082bd055e1a548c04a29882231bc0cc817d0d7613bc3398013056a0abc5149203144d464e430885d16ad28a60be8411089e13bc63786610c761aec90b48478c3601ba208cc6f033205f435d88470c2a156c8a284110fba1a04514916a882345140be88470c2a31bc0cc86bb09de1044340808b22d630f41fb4411a28a05f442386150c3e156c22a8c6f0d7613bc33991a323f6066420891b8a28b2134637484798de06640be86bb09de315c7a286f3108e44f451386191e2a00244569161083e0fec15a8292908f211c004913c98df05f48a28c6ea24344848c9521b96f6486c5c1521f86020bec19d80cca43b458469591caa43731945bc521782da05bc18051fb8e0a287472883f2a2d702248b54c6f98de05f48fd855b0d76485c90cc41107e5485e2ad8e27862a0bfa637d1fb0fc631bc3f087db02fa3bd430f855b08aa185435d84ef0db61c147288e26a42b2ef45b78b91176a04045e14e51a16a4442713d17b224630c41d783f101160ad415789b5052617e41bf812b05fe0c841a78e5117762e3c5b68bb316562f0457a846501b6389a728cbe713ca1f544888367168931be0be91fb0fc630c42ad86150d7631bc8d1808b08220fc2637cef5242a0f7c7288c6ea42b30c41f882bd055e210c3e744798fc211e28fdc6bb02fa13bc62b8f450de6))))) (q (q (q (ReplayFast.packedGroup 6 0x41a272dd0e70db6229c8b390e524d6396c9398b4317762db45e38bc116562ea429787271be549ce87d909f150e1fca72dd0e51cb549ae83480c924d5482e39387a09cb727ac4f18d5f17ca44cc6fc8835241644a2151d0b505452f9e72d8be7167d478e8aa90e70db6459c7cc91cf8faa2f0c5da8b9116de46e48e746a58d4a2802713cb4323c6389a935d0690cc216ac64bcc970d5d486635d860f24a24864886831d14393bce7798b46a4c72d0c8e383b716b1495659e83b716a549463078089136a3cb290cd2192279482e1de8b30a36b44d45e451a78faa1fcc589832b16593e665a191e3238d39c6928883297cf349c5a0460f8d762f9c89e8457005239c43078f992472469a7ccc77f1f3246a600891a88c1f39c489e8029011a2f9c35d860f23464952738d20b227a00a422b808d17ce1aec08c91b52346498c738923524d539c679687b50f6239c42f9818d216a10a2738d0b51ce1498e37a8087042246d479688a9249e1c64931926b8be619dc3f35263828a0754040520ba27a00a422b808d17ce1aec90592632346458492ad2551152493a931d1610c1d48de35184288c1f00a492a871d2472498c2f9926b0abe48dc307526b8d3a1a6c9275263a4c639bc129817ca4ab1dfc7cc91aaa41744f40148457011a2f9c35d87e5236a468c8b091b50de61b6c454920b249f441c38e520b9a5645ec796875b0e32482c2f9863d22ce343c50088c31a9e48cc3ea8b6d176631645c7520b9a56051404081d503de459c6878a011a9e1b4c5d991458faa2ed2687cd0f1b4e2d148a28b3aa36b199c2f99235030e1ec43d986b0a34f47bc7fb4e71a46a04ec38c91b497cf023492a8be70d7604648aa87051e92115c01491a7249e482c45292490fce49342f985770abe05940378e7105c20d54212524d863a3d3c7055249948208cc214520b8052469c927920b24e617ca905c31d1ca1469e927920b24921a048d38577001e157c92980c1246e01bc38c82b10525492692785f3234e003c09f9248a34f469c935520ba49a151c90592738cc21f9a905c8a724161704355524fa49e1f9a014c4c50051499616b82929ec30cac7b051a784ba469a006c4c5001949863248b36a48f491c18e5255a2aa2f9c35d90490e094926037825305aa0a4a6a6c09b1a9a3ce4870520b914e17cc358815d247d412619c82fa97cf2f9c04691551e923f6622b90b49e93477422c8f490e361c84929806b002a4954044878e9987433c1ae4be7a32a330c04686bb22aa1c1422c9261232a0dfc87387e7249e3f6406189690abe2a1c2bb85f3025605841d682830e3a1d6c5f38b4317922cac7e08df897cf2f9c4f18be50faa49227ecd0491fb2482a930d195249a4984932526b810646aa932d20b0fce030c834524f8112491c33b85f29987330c35d9155249e1c12930d24d0cce491c2f9524fa16a28742718192a49b131433185f0a417469c12e828324c1469e38e8aa324161e3a661d195011a1aec8aa84590e0a28740c9816b018613141d68283249e330a8aac45522790236046881f104e21048d34ebb975e2da475d9155090548162f985f70cf226d28d3c5f12013138c78a4d8b971234bc5774d3f971634bc5784cfb88a63c5213cc7a704f21e7a133c22d171e2dfc2c58af4845b48145b9859715cd023608c808d0cf6099c69f808701121aec22086db201217cc2718187028a48d4040875b0e321f8c3f0883f03aa38d40f7822f045a1bec21585470d6245ec8918cfb17ce1f544f58bc317562ed45c88b6f12d636d267dd17b16da2ea45d98b8f19f62f0269fc67b0112469a133c67b011240242f984e3136a1dec91a408d8d76046489e845708aa023433285f3063a268483485c104ce2ffc9268a7f801e04fc922806e84cf19942f8831d24ba1f8c44782ff0642099c5a28bb517222dbc5ad8b2d046a2bda133c7d516862db45d98b8f16b22cac57a823588ca0ec41fa41138cca222c92e80ef8ef62142046d13d08aa115c35d811904ce2ffc93287e11b161c1404680ef001e1e1c922923705b61c74037855f14fe04fc08940ef82321aec89e845504ce49943f187e11b161c140468bff01ea03bc2f9884924723fda077c31d0296157c0b0815d046a175a046cbff115e49340078787248a48dc38e885101de157c04685ef0227175c69f81130161493692691aa9eb72c6c5918b1f0a5e3d6a485c4651215499689e826717fe468c35d877b24721c7493285f310821f3c88382e505be098a932c77b0e3a48e493192651cdd099e89e84550d76443418e855f04ce1f843828e4592d2175a481c1611c8908d61aa811f046a108a133c11904ce214c8fb925d0be219e48d188490f9e0b7c9358c5084cf44f4886831d0d76046413386792346210442487cf2096240a938c46513d639ee6118d14920739bc16c817c84cf115437a804f221a0c742af858302561aec36d85f1136a49743f187e10116223405782110bae099c737814b0386005408f826b06421f0c1bf89030fe61f544f28b4516b62cb44888e7a92072d0c5b68b1117662e3c5ac8b2b08ca0ec468a8367120626ea937cb37163e2d341d89060a4db2c6c5078b249eb72c6c7ad8b24a4d73e94934c86b1555499e5bc8b7316ee36145af504d82d64132932d24502f9498e034813f24c3020c1314e959d2a2b0292fcb431622) (q (ReplayFast.packedGroup 6 0x20d43ec8a011a9e48527d0cb1d0fb22cb2475c38d1f4223aa8b7c66522dd46763bd9114a32f0234808913ca25f423c0428f618e36494c3c74f5b89c6388435d837506ee300c0a4878b04b209548d84a9b81162a6a75dc1930abd32167b08bca811b3214046861f1ddd0236642808d0dee315c758c7f5103d35d66e18d4f23b23aec6888d091aea451c5c64d759a9e370c7ad8d7503f611945824da9968e2edc5e28b1516ba3a445974c85811a1aec6d48c850ab63ac2894c3c719ae2fe22ddd13f0b764542758c7fd05fd39962ca90209a1f064c88689b501120c72642cda908ae023435d8c85069a42d417d4c859b5202343788c851a1e390c7968eb09c87494c0148d629a1f023464286bb0de21bdc6d484571c8626d40448eb08b773d848728d0f1402280c503893d1a9e357c465926f23b2424c89485bb1cba30747324f61968e2edc5e28b1516ba3ecc5974eb1a21a0c743fd855e9c8713142a387fb0fba1fd43fe855f214a0bec0659247075a3ea42f9828318961c726d4c08d0d763d1437b91dd18ae1aec6d486f723ba1aec1a6819305fd36a68ca8193060135d65b4919b160132163ed808c988344bc8cb4ab79d622d848ce8b72878b495c5da40ab86020bec1a980cc811b1b6c35d808d188236a430f861918ae123c37d86f3190a2adc0558bc117922ecc3b08b11168618642778009115a458459581fb1aea2fe2055c6190c4a289c30f84ef00120ea445691611ec2475c17d83210696033405585810ce619dc2f4800f24a6469c31e83c517ce28046a787d71c8647628d3d2090fe53d868b08bcf24261f5c5c18b7916fa2c0c7b08b1c990b02346d4861f18ae1bcc37d847f0c321aec22086db240e1f845e79201190a2a445688b4317662f045888ba916b22e3c8d392498fc62caa8d3c2cf03f60c8c1d88ddd127e250449e8ca71846239c4ab822719ea3d8c0238c5d0da6233c3b288e0990b481c513861f0bf63734909860f07521f8c18080b31909183e856860e990b27944f18c85180a154c5bc91559606377458e4da9811a36a48aa917521ce18543798c56a2ab36a404684ef0d761b6c8aa86f30dea315c2ad8ef50c2a469c5a18bb317922c448eb8b59076e48a418082830fca2cac0fd8ddd127e308c369875b0e3a34245dd522997522db45e4917b171e46d402b824d141d469e30a8ef522ce1f548eb8b45176a2c4c5d58b6f16b6211418085a306620a0c3f989e317ca369c632875b0e3a2ef28aacda9011a13bc35d91a716862f1c5d98bc917821d848aa8c570e0a156c30a8ba91ca228745ac8df905fe25a41c28a0706422bd446585aea34f36a404684ef0d76455462b87050ab6185472891670faa28745da8bc316b62eac5b78845165a168c1938a0aa0d31d846d34dcd8fae2d2a6d4c08d09de1aec6d4913d0ab637348eb91f69b9b02346d4913d08aa1f848bd855b09de17ec35d84411b9a2d0c5b68bb3171e119483486f516221f8c595914323ae2d628a1cddd1cf624fa6eec1fb1bb941a65d98b6d08ca2ea436d8705178214bc241896b13521a4c7288b59035625a457a4dcd9b5244f422a87e122f61b6c6e686f51dbf1f543f18bb517222c4c5968b6f24e2469a6e6c08d1b5244f422a87e10ab613bc22086db0e0a39448bd87d50fc62d6c5968db5064e25ac4124db5976a2e445e18bab1b6a2dba6d4c08d19f7185489e4cad9b5248a2307c7d7160502360468dcd0c1e207c4138cfb06fe214c36d914316862eec5d98bc90ed641a45d48cad08ae4434644812b1dbe2d62656cbc917762ecc3b58b6d1686110436d91dd16fe166465686f5182e2c445ac92631b4e28046a78ebd1f831f945954cad97661dac5b68b4306fe1b6c5e0852f195a2e3c2fb85f1025618f43f28d271f822caa834cbc910a6226c9319009136a47740449068a28702346e6860f103e209c8a1924924a13b7e1db8edf1b4d494667d88530db6494437a8c1722d21f5c59a8b5f16062ddc5a583b70662168c352921aa17b2d345a990bd169149461d188aca2870234307881f104e33ec429889711361c148a1924988ae3c528a1c6bb23ba40248a187d7166a49648e8514383262872804c6610be13d261db90f29b9b0234307882719f6373437a8f491ddf115c6154e5b9e723bbc4194dcd903e209c67d870520122a3a307c08d08821b6c30792511cb61bcc37a9249227a3734834917522ce49e42208dcd20d245d48b387d51ee747a46a891329b9b459c6e6916524d63e626e6d16722862d0c5dd8b6d16222ecc5958b8f1f3211943b583c710a634ac6e68f730652160c8528af4a287459c3ea9219176a2ef43b59142a4f32d0c5dd8b1117662cac3b592759d7a35445fc52498fca492220fcba31676107c5a845bb967e2ef45d28b55161a16ec5785249811a396c379860f0d761b6c89e8457249245848ba927524ef498c5e45275a2ce49ae3ea8bab176a2e445b78bbd217b192485e4f7397762ecc5c78b6d08ca34444dc896d128a120c2e081bd1ee5492636d86bb0de6115c924524d8f8a10aa924d1611a56459c93192190faa2d6c5da8b9116de2ef457b8ec70ed6242a915d22b1f2a165c5b052198b8242928d7c837235e0f728f1c03d14ae0c7a8d7c76b24a9396e928860f011a046490c915523c644f483488a51cb6115c85a8705249249348865069a35e) (ReplayFast.packedGroup 6 0x4a67cccf90a3d28a651481471d6202023d8c6f10d76466408b8c4109de1bcc8ee8459087217e40b1814700de4a2c1cd8eff0f821ec421187c29e372c0c0fd8b1c9b9b48c45a24dbd8ef62fc26bad22519f317b47da4ba596d2168c5d2444396b62ed45de8ca11659108e128922287ff00fc01d858085af0b948338292822f110c08b83ff188213bc21186f119f2046435d86f905ae3d1267cd13f082a45aa16bc01910a617a430c861b0cc61a64753912100de3d843c482d698970a0c39043ff822e1f741ff4c2d976e2c545df8b5d165e2d1c8cd8c251bb92f465878bb1165207ec8a44a3ba0ce0de234bcc5908ca33e21ffc3ff08871f6c08b43ff822e0ffc3fa8008882b225451d43ff87fe045c62085e90c7a13bc37c86f7082a312c38d84231aea1162211cc410bd604642278ef51f6a023220ac1170dee1be41ff8c410bd218f427781190db6185430d86630cce1a5c34c845900de3d84009801920ba1e2493f8a011a9e485420a82d70fbe469c3ec925921250b5e16b87df0852083c14182be882b1be495543ff8de2045a16acb3316022d9c58d8ddd1691045e2218675023231049458a27082a4ab41ff86190c4a4664277801708921aec382921105aa322414982b322220d246de80cd022e108a50cc7d716f9110e945844310a60022307c87516ad110e1ff8c41251618648cc91d9082a18f42fd844108922f3c2218ba916fe2e3c5d98bc11fbe2db2221c7d716fa2dec5af8b7716e6110c5bc43ff98824a2c30c8bd107fe305c94e43ffa3b22f4408c8c410bd64a2c51384150c1e4ab4616829504da18648cc863d0bf61b6c2248c171b9a292c5488ad117522dfc5e48bb316da2d648d7859911c628146cd83ff0c1a28643474dcda516305c37a84150892476408c8c410bd6289c30792ad185a18648cc863d0db637348d78a010fae33445818b5f16ee2d2c2d190ac9b9b2f448cc9168985b0e6c616460f97a231049458619144e46648ec84150bd613bc08c860f10a64a7464482e508524a3c78d4bd198824a2c30c8a27082a19e433d887f2346004c3c18bd08c1f2f3c31e86db08921bd460b929923a6278c93b860f1b994a661cd8376a3d704841ae51e58b462dba8ecc415003231042f484ef181600349298ea7002619ec8cc91d91aae01a4141863b1ec22a3c41051d984b2289c89e5199889e1052758c25506f9310620a843b23323ac462085f09ca7171c8524c41a3321f6c62092a50c7a105421d9289233204648ec808b010e113c729868108761b6c35d84490df211348f287e5236e44fc5f38a011a9e424c72e91eaa3cb0d3485a91e49ca7476421d8019002e1124226808b0a8e1be494c87890bee394c034826905e20afc3ef820ea5334a642fb52b1869a0bea94cc8a11ca64a640ae88070d69476631e8ea7089e4764956c6730cee004a8ecc6f91aeb44fc6ba4ea78cc6199c0094c41a54a105421d919902323cb49568ea710a644fc6208679255e004a753d1990fb63a9a8ddd1bb16a93a9e956841508763cb4952928923323a9c04587dd0d013a9e21d8f2d0c7a004c339844f0df235d63ef91b724fe28045028d9b0db6353c8ec844108922adc6ba8bb11d4e2de41e28d5aa55f0e341a692a8a55b105421d92890232466495286f908763cb433180130fb617dc0a092ab803211343ef8789041e01bc12882bf05120dd2954c37505561092932d06724ca01ba953c2df08514a963789198a533240c7295187a30e2f2c5d6887316b941ee83d86aca333105421d801725324a2c2fb8f2d2331479e8f38bbb17662db45bf8b8f0ed64a6a951cb5f0b462dda8e9cbe508e646bc5b88b93176e474c5074cfd963a33f457351afa35e20ca950d0df17924a7e5e0886516b1437e8c990dea53b4a745e48b5910ce2ea294ed29d10c2217c5a8529d975a21e45ae529b88ca161c4ba5299a0224a2a94bc9e308e648ca946c837251a349c71e526584a2499294acb2b077a2d62949c59f16c92f765ee9291864e0cac57f528f8a1e14743e7528ba5161052946cb55067e2c9a945c44f22794a26796802924a6004a82ed1d320b94a1e5d78bbf16d22e2c5d290e5250b348462c492992522592941d0e70cca448a940c67b029240ac8f6527fa1ca20ca1b7c783111a0dba93ec5f10be6138c0a0806ea4f70e6c4134e1b9a4e1d7c70d526f84aa07528a9cbb717623fdc8a9526b976e2c545b88b93165e2d742008af8a4af2ec442b8bb699b736d466d9214a4a32f0c3af8bca9c7b38f45944ff796a60ef45924faba4da2c7a7adc06f071e3eaa24bc26106f910560468119082a125c277855b1dea38567108e151805125e20a8497011a1aec22b87fd1e6537861c69064892f105404684970ab21aec22b8c029b233eac0374497882a023480881190abe030c06584571c4201bc1ba82551fed10560468119092e13bc62b8e210d761bdc1ba83770602052420a878a892f023408c8f5b1b22125c8cb8de10ff617428cbc5770be137866c886bb011a04647ad8f69232e201c2e68de0a48f0c0408e82faa2c71e448b15209828e199c2fa4d91811a04647ad8f690d76465c37886f90dee3d1472b804f00d636443ef85f11e5a1f743fe8fd70d063782900c7d916f1364672b8f6920221f6c804912f22421f7c8db91a71f420ef46c887d91695469e8db90e523a2))) (q (q (ReplayFast.packedGroup 6 0x108e2da883284d740440f68a2681e30234078826b08463d7c61d800d1ec212fc2f78ff120bf38841bb4ff1a30606647344423a11e098421184bf098a1c740f1806f0f1e05048c184969877230461d899e9ebf09ac078808d0d8a07ac0f681e50e0a29244608f5f001a3d8425f85e91c4201bc7118d93223647b45498f6b1fe13d7e3ea88c1187644bc4e784bf098a09840ea81e30e3a42cc037878f2306417a61dc1491c3e307c2fc920f230612fc262806f2392003a460c4c7087e1c6c28d8f608847423c13081d5098a1c7415d878e84d7459c07890e521ce0d7c04686db0bb21b140f584230c7a49fc50089ff1406353c66889bf1abe487c5d98b1117822f1c5dd826b1ebe1c9c70d870f0e221e7c61d84f9099e10d4460521f81e2023436281eb0e0a07b487386db1c623dac77a85631ea603245ea87b08847023436281e503da03c490f8423133e474c901521f83d61c140f281ed21ca439c36d9223075e20d45008cd10846487c3d88e31019248c677a8562884705242118c1ea43f160c90f85f30be2050403784bb09c200fc013849ca43f160c21185ed1dea211c90f522383ca07b470f8e310faa3bd42b189cf0be617c425d878aa43f2f3c1ff8471087d48465d98b6d17822f1c5dd81011bc62e3c3308ba8a40717cc2f88141097601ba8eccbbd1ae62f0a70fc149183e3ed41bb85f91dea211c0b784e50c7511be23780848d5b0e3c70f926e88431aac21086ac81e303c47f691630dea02348ec92031cd2051c0cc81970cee125c106837724221b12901d1d901e23fb437a808d0d8a079410692030332065c33b8d9324230bcc18f87e6a20b0d2c88251c9832a4722734c00f1cd14766078808d0d8a07b48ec52039fda458c88c51d9a166474e77a913ca39305b405851a38022004c00790d90b2626427f6c77f1fd9388e8c18e22908f185c4235163898a1df438d40f1a2ce03c431e86f3011a1b6c8b191a317662db45dd8b8f0ed631646118a03106620f442991751a56479c1d786150cc6199c1c68bfb0aba052434f92a71cd1469e1e992a6a34718f48a2916d8faa45b28ccc6150ab9458e078863d0de61bd404686db0cc245d489e90f7150e458c5d98b11177623140fd8fc0a2c743dc31e87b113c62f9441991630ed645128b1c7d517791ec63f987d516260cd457b40f1a2ce03c489e86f3011a1ec4578caf11e8b15742b180c90bad1ec689e808d22922bc47a285f30be2158c3d882f4a29300540a48c1f0186108c30e904183da300a7a2caf10be617c42b186c503da07943c584bb12bd2bc677a8a4183da1b123d8c0f122ea1bcc89e808d21ee2a1c36d87e50dea39d43f987b116d22c345938af103f622240eb86c48f63278c5f280f122ea31941d787b1002a052460f8fb508451ec689e808d21ee03c437a86c503da3bd42f985f10ac6050470587b105ee0be452044ff9f6a3bd20ecc8e1126a0762082c28d1de903c689e808d0c2a323460f85f10aba158c0a384a70b0617042d580f105ea459c05986f30dea1b6c082885310aa2ed45de8b1316de2e4457b876b08ca0cd40218c591372337c4b684fe85eb1b140f681e50f1612ec4cf41058d0a1bcc37a87930db61f9c3ea8bb516262dbc57b8105066a2622082c9ed19be278c5f289eb184625ac05982f515922a245b48b8b161a47245788a9708ca010c47f848b09aa04144be83350216060c47087770da10bd64f18be513d6308c4f289bf0ed63424632871503de0ebc121831f05ea0dd267cc4c1010931062608012956701b45594c19a546166c9494a29a42e487a403cdeb220d1ec60f681e500de12dc25d84e10106458a211c5f909ca388420ac37706f60ad413242ef90aa47a2135cbb31a222eea08cc013028e17e208bc78310a102363d887db18820464211808d022e1ec4312843b0bf213bc37884150df2005c0a5808705de00640448a270d763d84135920282331ec43ed8c4109de045c8cc86bb0846023421d84490f621bc43ee86f90032005c08c86db0bf2058c0a5806f0c76022404381871ec209ac51488a11c52201c2138289085528a689082ef05260dfc3ef8da91ee6469c3ec8e5d166924ce3fd87f51c511ec63d88c412516289c211808d12662fc46058283183124ce3d88423011a112408c8c41022e46649458625087617e400b814b12661c1404380890d761e34428881b226124ce43f80088f63108c046801718824a2c312843b022e17e40a5808701121864513844900321aec27787b124224664620928b0846023435d80190876289c00b8625022e17e40a58087145224cc6058283104128a635d826b09de3c543e180088f63305c64487051ec20b84820451f9cba3bca24acb3f168e2cf45988ca1162d123e78a924688732c145c48d5d163d108e67c87db188204649458a271c720464620928b144e3ed42f68cf908464a2c8cc8495091e3104513839b022e13bc08c8c1906ea147c1288a2888474a2c6208a2719f218643d89199022e13bc08c91dd08b2153421c85f9028e0e6c60c842306e93ac65bb852f16bd33e635d9199022e31042778cf90dee3d148ee80170bf2058c6bace21015533e63d886bb2332045c62084ef02324a2c51386250c320e6c77f88ad24ca3ac424784951aea1e2467c8a298892346c5144eb1a3ba11642a6922508721e242fc851f028e) (ReplayFast.packedGroup 6 0x1b6c5d98b4316222d645dd9263076e3194500893d1bba3f02485c7e522f523064f18be51b4e46bc5a886490fca2d32396d0931aa21252257c74b0c323182176d1671fee1cb44b882ed06723a3a177c4c711821e5c2fc81631e210bb639682ed12162d0c5e382ef1782439c58884af140e232c61e8321066e2d641c28dec987b12bc50388cb0e5a242c17790e705da2d0c588897117823fdc28288c10d8a07b40f28d57133e12fc03780bf027e0bf4058837f0742039c5ac8af5059e0edc1978406895f1cb44b8890b05de439c1768b430fca2ecc5e087611fee20d46d38833075e2d6431e91b5066e141446086c5095e07b40f2831f108e431c4cf49718e5a242c5d982ef17821d845e382ed21ce2eec39389710df62db40f58339143a0bec1bf8c3d136627d44df88150e1e17ec2538192987b0404784497185de242c5e08bc717761c9c5d9872d0ec22b4452590e71fee1b6c3828b11227a3dac7b88ba915ea1f945c791b5130a27f470c88c512ea280416281f5118642a42b780d513cd1cb648582ef17820bb48738ff70db625c437d81eb187a3b8c362872d1e2130f65b68b4317661d845958bf91406357c4ff89bf178e2eec7cc8de30e4e2ea438784a719f640224b8c90b16562ecc1778bc10ec21b6c1768b4321ce2fe45008d4f1aba2c42485c2ed05de439c7fb86db12e238c43ea8f4d0df607ac50e8b6f01922bdc485898906662d6c61e861d0326139c362490b8fca242a7a6c7d5176a0bbc5e187611c6225c48738ff70db61c147b58bab1ee23d5c4f18be51e9a20ca7b8c5c517d53d5e57b85a70f613d363f2915a9d1f07ac78786c49493039c01d49858b062f3c5f58a6092e30bbc87382ed1fee1b6c71887d5176a2d145e18b2d0ec22fe45008d4f19a21b4c0fd8b130df6473c5b790f715ee0cb44c445058d721d0c3b44303818a0c0a27ec4fd0a0a275c6a78d10895f2924257820b2419242e5da8b6f17862e443b0890a928b058c2fc482f89aa45a2177cff705de1ce436281ed05da07946ab84bf00de1cb689e84d5819648c2189cced13020c4a0bdc18302f512be0e98a4885eb07e47a642ef85da0bd48ba8d2b05de459a0bdc17b02190c4e244848b09aa14d2177c8530de61bd47fb86db06262ed45e38b45177a2dbc3b582ef066e1f945c8859318b226cc4dc891111ce38c491986150c7a20bc2f9856302560c741b38191030e3dc2177cb13176a0bbc59691b913760cac0fd8e8e86271a1437986f50f263fdc36d85d910aa2ecc5dd8b6d16861dac18987e5171e31646118a03128a25c4396883d227a19748f684ae92e32db44a28bb317761dac5c78c591372239c2304945971e3e542c38af523da2dfa257cb6d17662eec3b58b8f18b226e44b689b3137e11945888ad115222bd44a280430916135429a897d12e22384257906e8e5b21545b68bb317761dac5c78c591372239c4d989bf16862b44548882f1e3a479c4b1854f0c2a158c90c855d0326160c25389451eae1c3c396802486272d0c5888bbb17662cac75e81fb078e26ec4a1830b06260c8419480cf15ea06f44c2913c85eb0bd48b3516d8b2603648694f73834a24c217ac2ed0de61bd436d82f5176a2f1c5de8b6f1ee61dac3f28b9118b2164c611916d13d638c48ad87b123db185490c51ab9892262217ac2ed0de61bd47fb86db23561f545d98bbb16da1dac3f29263171e0cdc62c8c23140620cc31e9135227a185473c8c8d0ac617c449280c305e947264f58c2316662cf459f876b18b21f9459b51ab8faa49e27fbc6b701190bb607886b905da1d0c78881411c42485c723837a9f0714bc7c14e3d906e20cc71e87611fed0bb68d580f10d721adc39286db05da1f948f686fb23f201ac27384f309da48fc5dd8b1123920cdc11551c997922f048738b59059e386c31e91c9226948fe89e90e71ed6158c06485f114c21ec431e89e317ca49fc8b351c9a39217d28fcc7591c423ccc142831506e947b63f290e70e0a459c85384e709e647e48f685f0a3f317c431e927f1402353c475c7d524290bb68d580f10d721adc36d82ed0df649948fc875900d6139c2798f69247e23aa8fcc38d050a487c85883af07aa0f4c108926f23f211bc0095265a4ca0e547ea913c85db46ac07886b90d6e1b6c38282ed24cb1d6427384f3227a48fe2ae91970fcd0bb670388a721ce01b403490bf072a0a146018321069e42c41ba837b019a0ebc0a383f901161f9c2a3924705da48fc5d48bb317822f245e38bbb16da31946bf8de2a48f17ac2bb855ca47f229c87382ed150e1fcc4f18be522ce488e8728834a43f0e3c908c28506e947b631e90e717822f245dd8d271402280c6a78d5f2421474e4df870ea393229c35585cb247d46ae07886b90e9a249460180cb2279446e94a8bc8900f3bd42f945b58b6a03c404686c503ca201c1f483eb223647b460f511b99f246aa403c08d0d8a07940f685b50de603c488d8e21071a201c3e084f5239221042f951c99c4212dc0f28149028e0dc48e4480781e2474c1be880709c217da8e9c149028e0dc467c91c98fc61bd410791ab0f06020c15f84bb0f8a3e7288dc41506ea05240a0826519f201bc04184bb087e1f8423d4cf999f22ff27f8cb6f08ca2e427afc47b087d30ee3c087ce8b6b023436281ed23a50fce1f9881e81e303c4046826b0d89)) (q (ReplayFast.packedGroup 6 0xfa484984ff2501251626292c1128a2ffa93bc4c524ed07861ca81e0a54b1cec95252c19c76458a95fcddd16554af65c0858917214aee56291af156113fe2f584fea5672d6c5d58b2d17224acc57b52b78fc64ada95ccb3d166e283c59952b78112022c3c083f110a14ad662084caa56706ac80b52ad808606ba955c1bb0d614a9e1f48e7f010546762f9831d0ac535266a486790a893c16035806d233935263bd88511a92458c78252a5a54a289c68b5289898e4a22952c0690ef6371c1418d1889ab01a426a52a3980a0c4294fc769060203141ae529987c219ec42840e987d64624009800f13e500ee074803a874f019c1d352958326158a52cca01127a29624adc95b18c930566008625182a208a2d0c5a70b422dda159c2592161074e15981d3042549861468289046d391e0a08e4718a9107e930841ea5271c5c0ea5291875e425a945c549093934ee69d8d32a4f3079c0375277948a3e62939cbab0b4e2bda932cef50ab9498e87b92312202419292dc26103a941a65e18b5b20d22d1291fc16502ce0bf2918c5c52149423e39e908e8f87208c3dc882683c309540f087c2a41b0ad41bb51f9894e17d2885c9430621331e12883749357187c6638ceb103e32f44d581612215479e25382430e293e960098fa4a3a7271c61551cf9ed227ca8e4c09701261a4a849ce7f2126267c39f8e3b098e3bd47df51af812e024455c8465091546668338d96a3230d3c57a511f872a49020edc1db04ae0a4a884c355037a10b2847c4bf211d43b60b6806e95b7387c56d800ea1c7315425f8720a18f131c8b18fed0231315662a806ea17f39a485ec1471f6a201a849ce7f21da267a837c77508da1b427e0c3e507c639a27cccef521653d3612b91909e9338846cb4e5d812602542064dc1801e3702713cd971c72447a6cbc37706ea05046cb4ded9c72301a6dfd0b507a242741ba8d9784b201ba67dc037006a1b52603ca272165271e25f84f492e316f48cc48db830e1c4e0ae81be87bb438c57385a916bd0bb603690be8407429c8ca904881e30bb41018bc901e2214c8848bef178a12bc94e40f185da3fdc07882ed07ba0e8c26d820305da0f7467d8b2f176e2efc60b8bc50eba2f2436d8705162a357419587d718462e0c4f58c0711b503c63a080f111810f761018bc905da3fdc1ee81eb0e261b12417c0c30ac50f761018bc905da3fdc389820307ba1c145e482ed138e3c54311881f115a3dac8b44713993e1d5c41743dd84062f241ee82ec892b12546df43dd8e963fdc1ee88270d8a0be42b1916887bb1d2c7fb897084070bb4101885317de4a7425790df253d080e7fb82ed07ba1d0436282030e26365c1d18dbf83da289c7914d978e82271c24ac28d0e82079478a84bf1aad0f76176849519f60f743898b430406125487286db16b20edc6d38a03140e357c4658d970df61f948e34d9796b22f041768ff70db61c1458882cf0f421e9c3928521138e0dfc78a84070816188c27a8321065e067440f84bb0d8a2bd445681e505f2172c09180e7133d0f7624a82ed1fee33ec1ee81eb20920eac64f86c499f70cdc1d182fb0d7230f60f68a27104d0f7624a82ed1fee1b6c1ee8a01140e33444658c3d193e1d5435c87570fca13543b483210676099c3f94c3d84061c1438982ed138e0dfc78a8623103e22b47b587d716062df459a8f4916950f7624a820321ca1c4c1768ff70db646bc911863d07ba30f43928c9f0eaa1ae43ab87e50c4a0eac26a876906020c8419d815f04ce17d43f984a723a6279261ec71304061c1487282ed138e3c54311881f115a3dac3eb8b351b4e2d2a24ac20321ca1c4c1768ff70db612545e08b431c4e2eec59583c70df62fe45b691c713fe26fc6df8725193e37cc38786250a5e129c396d00917511256101871305da3fdc36d872d0df607ac6df8725193e1d543ab84d5092a0d243b44495a1ca12545008d4f0fae2de45be8b3516be2c745a592590da237cc19384811415301e2c187f2938f209c77f861911591cb610190e50e260bb47fb86db0e0a1cb464f875709aa1f5c59a8b1d16062de44e38ba59aa235724e3d0e517f2365c58e472da1ca25c440f882706fe0e8c456872d092a3dac72e8a01140e24f446589c725220c2c3eb8f1b180d271e5948afb21e62c624b8ca41144d242e5a08bf9165112566fc84948e27080c1768ff701e21c943a08c9f0eaa1ae43ab90e5028218941ce8eff09aa3ccc6598faf06f60ebc20d918b048622b44b880110cc617d4253890b17662eec632891b0e2525c633385f29217439448589ff137e1c4c8bc490b921649fa48dc9c31405242e31e85f284070bb47fb874b01e2080c460c6c503da07945138d5724b63c8a101c2ed095e1d2c0788c170de61bd47fb86db12e21f5c6038ba51216080c3b58b7b0c3e1f947a242038db61bd43798c17187a0c14257874b0f26202c7fb88c10fe61f9436281ed144e207c41387c11e2a13347ce84a704062c341988b54840733ec50089ff1a9e26fc369870f0e2a09d412382490e6e271c48d8203066242f45a84cfba35e369c20f8649169930f657e8b31239242b25d2cba50e59301e5bc861f1962209a5d2cc3d0ed62c345938b55174a4a446ee8c070fe530f66fc8a01127a353c66882d518b21b4c21c8f1b0c3e49ca4b8c2ed0e9603c460b86f30dea) (ReplayFast.packedGroup 6 0x3bac5ac4c8fa54a4b14775860e8f5714ac13487ab191e448a96cc3df07c2231c008800f002621a400d529990a621448fb92dd2532231c008800f002626b44358e68a5af187c6a552c590ee21e45d3460f8c1e2d42295c52b04d2214c921ceff1e2a47563aa8623103d440e96b88509183440c94c452b8a561eae89e80f104d2214c3f08ff70de61eac42892c51dea1d3c520452b84d2448c89e826910a603c47fb92d725c2440c42842698db616d413488c117822eec8ea852b0df62db496c8bc70e4e2ecc3ae8b8f18b226cc6a789bf13ae1c3c6f184a7175244f430a85f08a5709a458885b50e0a23048ea8ff701e21b6c3f08bbb17662f045c7913d0fc62cac0fd919b1376250c7b88af50a27036c194830e808b16642978bb30eba2b445488a4b171e316423289b91a9e25d44b68d9b13ae192c323848b0f4e14ac13c8045058e144c34951d584d203c42da88c11ffe2ea45e092df0df62db42978215240e2d645d98bbb0eba2d0c5688a4b0db6490c96c8b8f22f6316423289b31372353c488896d1b36275c245879f0a5609e402287250d2617ec2f9882702560dfc8ea52df84d22c442da80f1240e2d644608b4317762f0436d87e3138f2ecc59592bf184a466a460cff7138e1d0446049c784d23fdc07892f10f2e2ffc2f985f1097e271c3c38e69028a04ec97349c78b6a4b7c3828ff7138d4bc67fb913d1dea4bb60f68ee2a5bf3fdc96f52e7933e01bc924c1e31dc5490e5ac83b1249126f64de89d288f30f7c1f08e6884d311e4078826925da20fc6a54dc58a2e132a134c47901e216d497392071fee4bb46a585f30be24bc4979884325de20640b083a91e2a1b141788dc5096e07941078269057e490a977c827193e1ae497752fd8ac6135464f92fb995e209a97ccbb125ef2d5c5948ddd161d4bd65d78b55164e377458652f38fc603c2978d2ed08f217cc6a58ff703d61b1464f881925df057c1804a1d83d62872976c4791fee4bae51392e98eae2902973c4790e823fdc46052e5851a05840374fff8c3222046a54eeb91063baa23cc5b508f23ffc3828f6b22794b8e28d8517087e02127ffc6fb1ffe11e42da80f10faa2ed45b787e30fc22cb490a8b91137211944738e311be247b457b52e18c2a467296bc61525893ffe23c85b5191f323c89e4e45908e17ca678c84719e217c2647cff71ed64b5c3824479a27a11e42da8e450e0a1d6c7fb80f10db61f843ea8bb517562c4c5c8858f1ee21f8c3d88c8f1659391689e84790b6a4b84722878d05620aec04386fb1fee1b6c8ce8ef503d24b645e987d517862ed45d58b6f1722485429784651372308c4b689eb09161fcc0208ffe9c8b44f423c80f10a2e1f8404486fb1fee46742fc8ef5063a07a47228560a5c34b8437d847901e21d6c36d87e10faa2e445da8bab1626163c3f18b2d0656323c3f952e19fee16d438292dfa27a4b5e91c8ef5100e158c2f884bf0f1548e60f48ee288f33fdc2da80f10db61f8c3ea8b2d17862ed45d58479177a48e437d91271626466c61189eb1ee23d5a91cd13d0b6a1f545d58b6f0b461c1423c8bb501e21f8c5968ff70db64b645c8921508ca26e461188e713d63d146f887f30c3a2bdc19380c91ca22d6a53fc4a71cb111e67fb85b508f21c144e3d13d25a64b5c8ce44798faa03c42da8ff70df611e42a592d908f6449496985f3138e46724edd23914fe020a2a6c3491d1d11e604584c525961c8c38d82630e8600642a6847913b54b5e96988b70be6126424989c6a5a7188477a8f111dc60a0438e49c782763c4452889c724694b2e2628a44a22f304c14183ac95e312fc88b48c787be0f8455545b581e2231c7f285b501e2231c7f292d2918f1bcc4638b6d176603c45788675171e1194332917b0c7a1bd458887e316564b2c68a52cd8daa4b2e4dc88e7141d2bc64638b430de62db437a8b11176603c4578920725952bc6578913ca57f4afc5d949ab90fe26aa578c8c7176603c47fb8b430de62db437a8b1115e21f8c59592d70fc22e3c232914316b24b7473492990f571eac3d992cca5bb1e0c1ef8850a5b711948a152d98fc203c2578c0f11fee1bcc04487e1233a1854310892515e14b5e07888c717662d0c3798b6d0dea2c4444692cb96b21f845c784650fc6450c59548c781e2231c7f292d70b6b44f407886650cea3f943798ff7259616d43a789251dea29cc2b180c70bad4b5e46392d3a5a644f296ac3eb1c3e0202969c0f125a24b4c43f83f2a5a703c4968924f0b694b463a789250282201a927c77b1e0b1ce438e82591f31231e07888c71dbf1d2c68b8d190752289a463c0f1118e1bcc37a86db1dbd35263bd87391e0a352438e9239249e3e3c1b782629dbf199433a8bd31dbd20966118824a597199433a877b14bb29747a2529786624a5c3f948c79fee03c4463874b1a2e3464513828d0d89231e3798ff701e2231c3f092cb10a21eac3d992cd22794b3e2f986b102fb061c0ae817ca59b1b149648615191a158c358818706394b2e89e8ff701e21ee4362888b0fc21bcc964c1ed1dea3d12963cf1b06162c72961c77b0e724b0a463c0f10fc20ebc37986f50faa2ed45898b6f172211943f18b2d03f60cac4638d14a58b17cc2b1819106394b0e8c192c18e3a4a0607686c49fcb21fc7f28a270ea641e208ec11b023a10aa849cc510f06)))) (q (q (ReplayFast.packedGroup 6 0x2cfc57e864903f64cf2943cdf9140227fc49e89bf250d0bbe07981b90fb6241499d88951126294c8ab9341265e07ac99b82eea65f17c48ee86c2a50f0d4c2f88e49094e4bd472c87251c0a30aa8aac93d06a645545a5490b86a62d044858a01127a392497b5157978a4cbc616cbb7185a1b8458a4a538fba1f7c0dc933b112624143ed8a53268e2d1a529c7db03724cec449889510a6241428f8a53230a280450388c311963a7c8ab8b4d170e2ba49a2908706fe2c148aec1eb22b9455e3ed890503724cec4498853112a147c52991851402230c74f893d2686281c465912d01e64a1c449889516322c8c56f90870c922bec8ab926ca50f230c49e8893112a214c9a58aef250e4d229a5cd0301b63a345a85349912a2b8c5728ddd15ba455e0f5835105f620647208f149d3f44b45c68af322ae3a7a529d12d17262e0c5298a9915f22d745d68bc5165e02d60d58d03064a250449e8cdf11ce366c4ab90171a5e10242068551016a192c1c082c726354d1e8968b3b166e2d045708b17167e192470b8a109b17362c5925345969a2e1c58f8ae9064a16ba9a1cb7316962b9c6818b1ca6834cec0dc8817144e03cc99fc1ed0d814cf637088c4a677490c0dc53398fa614442a24905a5ce06e209ac905026906e63ee81b8a66f4cdc37386df161d4cde5b586e1160148be78b81eb048208f416d82129c8b2cb46ee8b128c772c8c6ee8b08837303cc0dc834d0c76228475288090b92391485a86170be2477427386be9c8b0bec17e81ed262239128e1cb7916e62e0c5738b1d245e2d7c5818f1b08ca442a31dc0f303720d343ed863b227e4cdc5da8bcb22b616ec4198a011a9e4ccc5e18e4923862c4a99bc0f3037218ec3ec9303869a1f6c89f8b7916ee2dcc5c18b7d0c921d844198a011a9e4c0c99ac7df1f414c4e0f59048a607392458191c38dc2357278bc1e51e2d1efe3b086df260518ee07981b9069a1f6c989903f124a18ec27786be837303cc3df91c3168a2ed45c88b5b0fb62f2c0dc85bb2242369c500893d26624cce3ef8b2ca663340c6ee8af716264cbe1a98e4883732d6c5c88bb5113a06e43ef932916de2cb457b932b08022c4a996c5cd1a39470e3ef87bf0fb6470c07991210fb22de49958fb2a3871f6c079889d03721f7c994932b238614ae3ef932b0fb22de42958b72a65707ac1a88f16a65317341a988088e271ac438985f49a3b0d6c4044ccb8be617e442391dd0e9e1afa0dcc89d0b92150c40486b30d5608c40dc88471872249414387d28f7f03cc6658b45176a2e045d58b9116b616143ed91871796456c4228f39120228045b7893d118615b4235846d0fbe2cb47f18ddd0f7e2bdc58988ab05a51efe56a8a95149e3f8c6ee8d1d15ee2c4c19081eb05a6012412087bf04354c9e0fd9325927e329c1104ccb99964802991d187156e2ddc5b98b4b17062d7c1db8900a6431ce498fc6bf0d82477498e49df80b6277a98ed253232b03b43904ccb81e61f6c3ec9187166a2ddc5b98b4b17060edc02b8a01127a332c1a987df22ab39248aa4ccba30e2e0c5b98b77166a2d2c1db8057140a366c324912d0afa2b9c19e81ab232a332c347531b9cfa1a4a2bed259163a2d2c573832516ee2dcc5a58b1d15ce15f498cccd31a053a9645085cd1d49340e1928d02846322742a186b30d5605a442381bf0112021c11893178fa61f4439f8790a5cb07ec7e55195a6220bf417f919525c94c56146806ea627227c079834d0fba20242f985f1262a4c3c85a84bf09ce138498953158ba64c4417e90b5097e139c29f9313896e1f243e982b10f214c46056815f01994c3e17e811b063a0644213503f874240fa986d15b246509a65d1887b16a503ce079841f04d14a1e6d284650c9237bc1db8b50883f1fd492142efa1ca45ac94382ef14024a346fc841ea6172e0c5bb886716954c1e1918d54a5cf22446528a2718cd49969008bb49c5322842e681bd06b238a404486828f570f6417545bb97861d845e540f384d21f6c07942ef9a9e1eac21c40f384d20bbc7fb92f30df21bdc98392e70db61f74079926506420d341a985baa4cb3fdc17782690ff60bb49324dc983da3724362528b807e02149455309a1ca1d745df53078fbe09a2979c6150b7e1572177c2690fb60bba8a5cb7b22962d7a7d9cfb31669467e008919ea2972ddc8a58b7285df09a43ee82eea3a342d491f84269f8f3f1c36842efa3a209a437b8ff725ce0bbc982915085df09a437b92e70fbe46dc979885705dd4c1637b87fd0fea1fec17688470be24b06355850b09c2151a8e8c26925ce1f7407945059b2a1b5a177c7d9245e4742079c2690fbe1be437b804f1fee1ff43fd82ef05da141436281e51aae131425f92c100de021c041923f017e04fc34180f301614b063c792c0a607353c62c8b72a6030a1c1448300a5ff12fc30b85f0a5e71f645be52f196ee21bc5be4fb396fa2c0c58e8fb316954b9e3788268a5c326ec194900f81b6403a885cdf101b60ca48858992a49b227437e86ff009e0d640de85cd024e1acc3418195249924062328900a5bf192473b52db88ca16344ba522fa45e2cd2952cb690ed62dc2775cb7b0ed62e0a3d5c93d1a9e1eaa647cb4516de2c4c5ad92db16591eae62c82d48a572d2c5af8b1d25b62c0a134c0f104d214ac3d58fff254a323c5e08ba910f6) (q (ReplayFast.packedGroup 6 0x20247ac90a288cf06e433291b680fb0d9c09585f6808b01f42338bc9171e2ecc5bf8b43179e01142be88c9236a03c45d4913d182e0e8c4828bc1177649fc6d28a0113fe2db449e88c31a9e26fc746860d066e286c17d81ed144e209c0c9872514fd18365d9856d08d62b445258b2b078e34bc8cd8c2906162bd45888321009248ba2becbc9175245d44318c171781119e022807d05a1107e37d8e4885a3481c89e404580fa2d0c0228b59179203c45d98b7f253a0edc91487d9178e490c456874b0d8236cc61e42ad876e2dfc5d98ad114962cac95f8fe3223a2c4457a8321009208f60f58f17047906363a08495120a02d67fb86c4808b01f45ac8bcf16fe06345e38edf0fc62ea45e0887b171e2d0c5d98a9115a22cac05a86db01e63fdc31e8c51052a285458886fb16da3984975804517761d048e940b596862cac1d8887b171e2a44525890517760b4458882ad016a2bd2168cbb30dc2271a156c87b176608540f5834f1e2e08f40248b6d0dbe011211ec241047a0ab410941f783560c946818939202d063689d807d83ee01f45bc91fb0af901f68fd841f0fbe47ec3ed818d227e06e431e846717222e045d58a4f15aa2f2c5e185bb165a46e42c28833120223245008b6f1186353c03e8d2f0ada038406f8af708d62fdc16886d30dc22c4a233d12b0fb606343ec91fb227e2ddc5c18b7d163a4c0c49386f714021efc5af441fa68e2cd20c6c7df03721f6c0c686810a1e147454d826987f61bc444f834d0f921d348e88924831b227c1a681b90332063421383a1216a1bc449286bf08a647742778f2c84731f645c841f7837218f420f8a8517462de451f8ac517122cf45a9858510762ec41348a23176e1f641db8f39176a28045028a07127a230c6cd88cb1d1a15b4296860d0fbe2c9407080df04722c2c1918fc31fd20c2c1c081f708cd288e5bc87d9176a21f4921483b96f24b9c2bec7d91769107e20f87df166e2cd459d858516622aa451181b90c7a2c5c2be8b4110f61f6c5a38761077a20ec50088c31a9e3a3469792b90ada2b84236846b05a230a457e86e10da515f659a92e7268d107e3ef857d1bee1f6c8b581b90c7a455420f8b93169a2c7c71e8a01127a377411c8b04883f15f43ed8df7037218f4829841f175a2d445918ba716120d0c983441fa0a606e42be8df70fb6455428f916b0c7a161420f890525ee30b471e8901119228045028a07127a230c6a78d9b11960b5497a8e8d0ada3a54067800508d64c2c8bf83530b9e3c5c7eb80bb018a4d3c5494fd785fa048c1d58fd6a69f327c706530b95fe466c58c517f950644748bf52f7978a4bdc6a98e3ca0a715f46fb87db22aa08e61a881b91536107c0f58f17042608e482982faa2ab37dc3ed81b90c7a22ac8aa930b26470d4c700c5cf19eb1bdc4044c5d9a5e35046814a158dc20b3c6ee8323127e250449e8ca71846239c4ab8c5d142a33d47004df783721f6c97387df230e18f48aa930b05a21f645e58b5b165a2c4c6fb8d531bb94c2e28f91870fb22e445d58bcb12022dba8aad12d0fb22e445e58b5b165a362457b4ef9991e2e422bec1b90c7a2d2c3ed930b17063ce4500857d083e1f7c49e9155268515f60dc87df17022d2c5c1863d26163ce4500893d0afa2c746ee8b0305a24c8a6a4c787111a0b7c39c8ef91a914d361ab87031011347637f8d1c9f7317247dc534b9726215c5c653498096428a984c2dd2611377e3e88ddf0f954d1e3ec8b44a68b0d642e7901ea6832be46978b2ea677003c009933a85a3173c02487031d061a040cb818d05a14cf600780130022264299dc01113e54cbe3ae8b7aa63f1ce48c1530f89da1522984c6ff0f9546164159184a5fb4bac97e522d8c3e48b2662c8751989434e2d490d291131bbc44447998de61e626d9c6f31b6514b6431852ca3371b848cd50f9869e43e284ec793261132961cb909c98db261c6364c7d912e32946f38c66941b226c5068c7d1911447618680e101be447250acd85142935264858d489c8f391c037528d90564a3256dc14915b54b761a5930e92031634480528b804e4a2a8c6c85923193f7e2cc8fde919311b4464524da49a3a920ecc09503b145b6377916ca5530f4c954522da45a4242869c6ef21a522262d48888a1eb1ba487a4dd590c63752296c5850a59251633c8944a56f21fc95b52d9a5b232b2957c3d3255d0b5e03682d69c2b01b470a4d0f8ab6343a55dc5fd15752a7e1af8a9ea58b161c50752a78f0e4a9a18dc31b0f2d3b3e2c68ece8a3f0d7c28f522b911a4b727ffc6651ffd424630f855c8c1f4b143074a1b866e286a82ac7e92455130e04584c2909f156c84842c9909e0b2221dc43b20a9018e148806283fb303c46a8bf303fa22c2943c093012a103a92ac7410d8145660d1868e83fb1d940fe86d2a2af1d8c5f9476f8ede2cfe10086d294a71924708490b8e72458a177c741263d06e617781b901e624163a084950d810bbe3ee87df0fb6294c9a081b92676224c44a8853120a03cc8ab90e505de2cf451f8a85158a2de45d18b5317122ec492a9159175e2c946fc8585140227fc50288c31222366c746856d0a5a183407080df0be604ac1b3836b0702091c124846791b23b2423388b885df241407981b90fb64cec42988951126294c8ab90e506a64d0448582ef1c924a1c59d8b37162e) (ReplayFast.packedGroup 6 0x3941f988a11ec217b43cb8459062213142a386b10d5606ec3fd917d00dd0c463cb8c1f225e0c442fa45ed9ec2186c4238f1104b2483c91285ed14750fce3ef917f01ca0fcc8e28999002e052470f8c1f0bf20fe430b808b0995266607291d30be247744cc801903ca4c1461b499981ca0fcc3ef917f238a474c89091cf1331474e07291d18c2e186c4238d7583da35d28e7d1db24064c148be4c9da2422e445da8bcb17862dbc5ad8bbd193a2cb28e2c0e523820fe48c18745108e42ca8e0cf611e9127c636f8c14933326544c8801b12be27dc4f8899913c2327623286df193945fe0728089028e17cc2fc8617108e3cd48ee818b126645f6361828f0d7d066e872819aa2ab2e445da8b6f15ee2c4c2008b2c8233021c04481189a3f07b418043f39126186468f83f300ce0e7481d84ed185e1ac435592090b9a06fa521ca4315122b2449843f787ee478a31dcb3b0c762d42722cb451c8a2d6a8a9c0ab02824546906837aa2971f4c3e482b105d132f63128cbca227249435f50ed8946128427485489cc74be45a04e43809a34426cbcb4b15ce0c9458e4d118df20d4411e423f807a08fa072c7dd01c9335e1de844c993b0ef460a4ac38e4a20645614c15a3ea34424c6c82709ea40ea1bccc1507e509ae72183110bed08e61bc922481cb039411c91fb04d5113666b883481cb08e43f4804523f6395c1c6834d03ca07b44c686f10fbe227c3ed92af01ca105466981490e9a327435f87c9089a02143c840e583da07944858e610e72398c6cb87d913e6039499d4d97939e0394555498d8fb608e41a687e9008a0e3417e8e5703da381c8fd913f1b2e26345bc8b7716fa2dec5818b830dc21f7c3248f1b1189263611c91fb0fd201147038e5703ca07b41a6838d05fa365c20a81490fb244fc5da8b811756293c5e5915b15aa2f0c5de8b13139e1614464898d0dc210bc9998c291189365e1c68f611b2e01bc3c583d507a605b484790b995561f6499d508f898a17da4c6c98d1c210c460a08f1084d744ac5c8423986222dcc11c87e904d60112731c44d23823d224d8c9b1176d0db613090b922261df4008814706f6423c71040e5829202240728e6305f242c46c9836c9cc705240588e6315b5039605d80e5016142e63bf825f22253f761a88703047d0ace1cc8fdd056638e4041808121712bc6578806e86db05248598e1f0bf20db425f90ed05f944ee3fc82fa9fbb289c80887471c8d0c463ed83109f671d3470243c58eba0f127bdcf6f1769288e0358a229edf2f0c5b78c3d1779288e03487588687079492d43118fd20114135831106861bc43ef8e1b144600640f28c3900d6485c1cb814118aa0ddc12d83f90112132c8be4a239c36288c6694e1b80d207b461c4cd39c4201bc0a0841494471d3435f8a2319a5359e7108f3305fa07b4988841494471d345114cd389c6113427791ce94471afc271844d09de3da47ee48ab8a7e127a1a1c3111f661fa4022826b0fbe22ac81b915313620d0c5bb8b4b16fa2dec5818b810c921c9c37082cf1c3526c65ae8bcb178a2efc5978b15238a42741e2c6e1233626c46944343915640dc1e28b5116460ef45418342878b19249468a01118622ac324912d1f420f146978d6715c522ae45583531c0245443ec8b7922962df2188cfb30fd2011413587df06221bc44858e610e723fb436081e503da288c7a48e2100de47041fc8d93010202fc56d4a2388a612fc22684ef1ed227c44d689e1133226444af83bd12010c463f48045206e09ac3ef8fb31f423d847a483af20a6288c190834306222d2c5be8b8316062b9c3248f6f210d0d0e5d6834315da3dec8c243118b0a0f141888b53176e2bbc3248d8e86230c443ec8b5a8623359c5e28af9162a036c0fd908719a60c42511ce211e923ccc17e81ed26223154037825f02da02fc1fc8a230bed414e1a9860a9ec31d0c25f92531ec2390c90e85d50bf2052489750378df24caa6b3c5850c92363c3ec8af68c17388479982fd03da031403743c58b0a22ac1e2860b16b616ec8ad8d671402230c7f5930d26462bda6fbc74318a909ae92183991bee40ac3ef8c21102e188c3128a2704d602ac79981492162200c659825124421b1a610c3992022327c3aa8757028231546598faf04b630841fc502b8e8209ac7f1c6c5011a1b021bcc5ed06f13f5e36f90369f873ed41324fb3a30e4b9c8b542c787720b1c2064d679796456c6b34eff88d61b42639c46518e539863788f309cb71e846ac840e9bef21f46d9ceff1afb475481d41a7834e1a3a67ac1a30d2130f63ae852f02021b7c6be4c17806e00cc01a8fca96632aac549c3eb152529fe53f814920552a4e0a38497010e19ec96a8119898e046253fc78704be4a9c263872281d30fa40744a3f906e20cc1d7875b1cfd288e263826101011efe2e48cf484d306e433386630fbe0d3445086650de21efc40493210d3e1a6c13482df08560af43e842698f2209a250ac58716d5271e2e6868288cf119c59a852b268d20ee19184028f7f1bf42be44678a56119c932452b9126490a233c7df0a5606e431e84670cca448472d8a01127a1efc41d823892731be47d6483ba242396c50088c3127a4b143ec8fa116b62dbc37b93308f7f2e049a18fb306a6183637c8e488a5706e433186f10fbe15f4295932b1df115f644e85c90a86))) (q (q (ReplayFast.packedGroup 6 0x411c734905d1a1e443422b854518e6249435e904aa18f3eec88c504793221f6c2da811d135619d4332917b0cf619e431e8f451a1e443422b85450faa48cc5da8b6f1556239c3718c7313da249435e87f302c2411a639c78310821f2208ec9911356199433d86790fb631cc08e90b9a162314208ec991135619943ed8c7323ee214c33c86751f763fdc08e50b1a4d23e9208ec3d70fb60b7c2b1855d023a175a639c7db132216d4639505d8ac615742eb80c722253eee3c1888d05be377a639c8491082264433286791d821f243a68925028231cc33c814102d617dc8a88ea7099536c6008825b23120dd24c8c7db0cea19948bd863d132217ec30f92831f0a27de3ea8bb517222dbc2328db093231f6c33a8665132240749418fbb0882343c7fb855f13ee175a816d0b525b927de7c2917b135a310c3ea8cda935b0d3c72449918cca19e433a87db203a4a0c7dd8ff71dc2113c22b910d1ed20504037895f03c646243e886c092bf265400d89ad13ee26444af89cf0e4e30f27c2cbbb17822f1c3938f84a03b21044c34fc38fb63d127ddc7db0cca19d47a2460f8c1e47fa7c2cb6d171e2eec5d48bc1187a2eca7bdcbc3162634a45ad4f618be2022c04389b523393cd644092d69ab335647f44db197862eac5c88db116dd3be60618e2998060e54140837a9acf2f0c6b38b568d0738a43414ef79f7643b2753c6790cf6004a721c6790f0a49da714c1c302ca05a42af4d7d937a1c426bac0bd0ac10fd623283f49acf2bcc5948ba7171a2d0468dd319155d2b865aa8ae09a0b2eac7bd8b9099fb0d4488f4ccb96aa3702651cddf0f9e02342a2856309c2064a64ecef9176931ce902856297a302cc0854bb989aa01ba5d7c5910dc231ca5aac4651a2a07ec9704b0d966e2cd458b8feb15c10b861708b4a94df021c5374aa396b60ef45964a6f9f860df2233c46716f926c667e8b728db3096439f871c8c4b09541bd449b8e1e246c41a44678ebe2dea200cef7175908e6311903b144e1894600825904710bc63ed81b8857f4a945b3426b913a1bfc99641b98fba066e07281b90336119c450826a833703940cd88a1037209ae1a687be846322842e4934d1d4a4d220cdc0e5037217240cd889d0dfa20242be93290cc608c20cdc7df057e10040dc80e504d60bc4511819b1c421d646ba82852161066e07281b9206e1f7c15f840104d61e240cd91210dee0ebc2e4853d08a6126c22d86d885e31bdc1784789a24226c236cd0e5244628046a787d916f23c6c36c440181ca3d842008745108e315412f871724120fe215fc7df206e03940dc85c90dee09ac89091c10f12066c17887d10a7a114c252804b057e26c23e8ce2124221d62178c6c10d7e07940f6845319a50afe87286f701ca1724829835300d601b430b853d08a63c5c1788c370d7e126c10785f10e4a397c31e8ea710660afc4ff8a03048626fc6af89830fa248024c1c71117711f46388871396aa2c342e6c6e11a51066e8908bb517962f0c5ad8b13165a2ef40cd8d51233510068c1920f07f2211c33390b286232c644328b2885c32d3458c8feb15c509ae30c831084d307ec3b0844c837303940dc826b04d2119a135c0e5037209ac1c6834d05fa22741a682e107a20f541c68e5717a207940f69311108e10542fb91dd1cc10b861c68bfb084e06f498842dd8a76198c3e882e5083a211c35842b19e6a17ca135c0e50372227437887df04d6198c33382b105ba1004170902d055e0ad465187cb0e9e3152170c2e102824c444928e1500de15044c18ca285c30ddc1be8e210556328a16ec0e505c206e2158c1b901ca1f7c44e86f1265a390a135c7df03720394795889d04d60ac4045853b07f2387c17091d10d62236c2f942b181ca06e413582b10fbe3cac16e82e10802173430b861b108e346c6ba45cd913a307c2e6915303ca07b4389478f983e096c1288713a406020a2e6ce21072e150480e44018136436499e809d20d625ec2008dc085c31bc444e932885bb0394378889d265a013485c82dd19460b8430d83fb828217ca170c2dd0de22494037930903d22a8c11d42b1913a398439c91dd218e315c22c85410d561734389426b8de203940a38cca837309ac3ef80e508ce0d3445081b90cce198c31e91fb17a201340478d110562463c3ec91c285630b841fd82b1055e460c21681bb1e210ac6213842503760ac41558f110e390fee1fd878f14de1092170d0b5073e12fc3a18d5684d7039413588a105c2199c3ef8baf17a24abc33386630c7a3a9c007801121b24cf404e906b12f6006c682899497a33a941ac81bd0b9a1a0c37c804e938f0d640de89c6975f039413588a11ec2419c72b834d1c0e4abc0f690d105fa01bc0b2842c84d7039413582e10c2e17ac333866323a638848a8800e96d30964788872084d70b8431e80e5062244843ef826b193a359c8728e3d1402280c81b88c31a9e357c6218bd1237610e45b487271a522c2c58192c516012da65bd8baf258a2da26b3cbb716e226665e286df20b909ae3ef80e505c2199c7b0826b0bde3d241fc83f39c424542188c8931afa208a170c31101ca0fcc45087df1ace185c42382e1009e2662170c3570df20b840f48ea5009a09026b3c5f30be205048ee8c370ff64b0261bd17d0d7e28ee273806e933338a41a6808f1acd17b67c2870e8623) (ReplayFast.packedGroup 6 0x3ba42a287cd04fe0a241438c0b1ada02021c7c7970be217cc25f813b1c7648d2183c6c101da1c720e1c0650226493a08ec7e102261f540e180f300ca1f6c8bd89050fc62cb408e8b6f17862eac2978bb5172211943c68db51af625944b58c4513d61b5418387f28387044c0328f9914fe390c08b8b30823b110496486c2822f187c3a4927a822701943ed86790cf6199408b81c3022642e403281130fb6045c0e192830cca19ec53f8d488227045c33286790fb6044c628811d178216d47dd411d8fb6044c5b68bb30cea2e3c232806518a21e1c3328ba922f618f408e411380ca045c0e187db0cca19ec33c81130b6a431a0e1c8831d25045e33280650fb6045c42991f70c3e33ac30741178fb619d4332917b0c7a01940e185b5022e2db48498bb3171e2d645a18a0f0e723eb44c987e31622250c95f411780ca070c3ed85b5135619d408b87d50e723eb416ecbb517221f8c64741178cf619e408b41c38fb619d4332917b0c7a01940898b6d18a22ea45d98b8f17821e1c232811d8dbe14bc85d848308822972089c7db0cea19948bd863d203a044c2fd89f682271f6c33a866522f640748a281130dc618f47a284410faa48cc7a08db4822f29fc88c41138faa2dba032c7e1023a01944298113022e070c30a85f1191a48ac1c780f305b90e3e91586150be232341eb814710a231043c08dc5002201b4151c2652001070e08e81130c2a01944298419022f047408986150be2019442992d70fb647cc0e181170a7603cc4da91030f5e1afa089c7db023a019442992d7224647dc089838f0545044e08e806510a64b5c3ed91f72246044c151c0f30546188477a861d05ca249499c42a3823a03cc032885325ae1f6c8fb87e3224617c420b85f28227214c96b87db23ee448c91583d710a21e0485e90b080cb1f8403282a3111e047430a85f1191a1f6c2f685b52456044c16ec2dd0f0248f40be92cf233a15043db813b07c201bc1cf842885bb223c30a85f12206214416e89b4918317047c3411387ae05040898c368bdb019408e82a3111e185420cc5f1191a23042f6831d233a138c92e89b5216a142c17e84190d611e3636e86e316d517b644786150be20f5c42885170f1a1e3c80042a3823a019430a85f1094e32340958f350fb60a8c5b68bbb17662f1c5c78b5905b22f0444581c3022e1f8c29d8b43165626d41c283b122060d9c3c1894902fa24f43578d030b822bd216cc75d0e4e17b408042a3823a019430a85f11e6a0b6407991ed0546070c2a0853b136a135470d806e8fa31b8c62c42d9823a019479a811723da0a8e3ea8bb516de2d6c5c8921515ee1b8c61189eb1d8d045e64681470c2a17c444581c30a8214ec2658c4107d2045a0e1c88b191a18548b786b10b82236a032c7e103861f6c0328bb316da04745c78f850b6a0b6444687e316560e3c3e88ef50c3a0b941cf933920ca0a3c57a82a316aa2c423e8c5f10be63d1468784e30abe40b42eb438f8fb6223491583d710a21e0485f42d98fb601940e18f850b6a0b641c787d0915f2cac95f8d0323222c423e8c11d0fb617c42f98f451ec2328a16cc0650fb6070c7c285b505b20e3e70d8ef485b301943ed81c313223e120e1c065023a1f6c96b887f0fc22db45d98bc10dbe2eec5d4852f0c3e45ec5c78465020226e44b6848308823d12032c7e100c902be17181e7048101963ed82d91dea187c057811d01e6386c8bd87d5176a2f0c5d58b911ede1b743928cdb03da0192057c7db05b2187c30e8ef5023a02bc1eb838f03861f4470a83750ab60a0415183f18e0a1b1a0e1c3d70b6a223417288510f02151490f87d2815f0b6430e8ef50c421f6c1f885550ab6388470a8e2918060bf41f583e7015e079c0e1804f23d50fc63ed811d07e216d496892c90d8d0fc63ed82d91dea187c30e88af07e20f9c7108bd722f645f436d87f313d6308c47543f1823a214470f8e2106ea094412a92e30f190b663f087db07e216d408e85f30be230d416c888d0fc6105e0578fc31a1e26d492e8a1f0abe105c173841d0bae013c08f42d9986a1f6c1f885b505b204742f985f11f86328e687923d136a138c044850b0abe175c70d89ad00de0ba409f87cd0d7a46ca61ac7db07e226462da811d0be605047e191db24fa2494247c1e30d810fc63f082d9023a17cc2f887db07e226442478fc31a1e138c2af85d712bf42d4832448f87ae307c0a081471882257c00884b71eb50fc616c811d0be21f6c24788af186a3f0c92e8c310fc60fc261ac48f0fb60b6408e85f10be6307c0a081471882257c00884b700de3d147fb81e30d821c943ea8d04891f1f6c08e85f30be230d40798f451a1e3d2c2eb84e3051a04fc8d881e5091d0a3664f806f104e0a343604c35823a4b5c2f985f102820dc4421909686e30dc461a88269323220c96b42d98fc21f6c08e85f1011626d47a2411d8fb619e433d8665132226ac08e86210c3a151416c91f7217231ce492836e85b3199433c811d0c3a151477a862113221f6c33d85b518e60b647344c7393221f6c2da86650cf2047430e85451dea18844d58c7305b31e0c16c89250f9931ce33d8679223104764c889ab0cca19ec33c87db18e642e44c889ab0cca1f6c63991f710a6047433c87831f760b7c1ef8ca31fee2494826856298e704744c886650cf619e433a87db0b6a)) (q (ReplayFast.packedGroup 6 0xbec059834f08322bd214ac39900ca2ecc5ac8ba9052a0ee43708b1103d6333417d80b3069e2bd498880db083232cc2b888f9075e1b3495143b98eba0d7c5ac8ad1152217641dc893f1abe308c1668c0d0ede3bfc676807912ee24bc7d884d287730e643ae8b591b660ee460e830b15ea07ec588841183d60d3c17d43b995a22a442ec83af0772425c6598ac319da090c0a4901112ee134c513842f0821037e1588e6880ef01dc3eb80651dbe2df203bc06522f201945e7846d0cf61f5c3c98a2f156a29d45bb8b79166a2d2c58e8bd90eba0b4403b864701bd11b6032846d0cf50b36166872b0f4111b63c980650cf20e640328bcf17ae1fcc4f589ed1846337c3eb839916ee2de45a58b1d181a3c6c0f5846c8563051c1f582b10c4617ca3c6c037006615c453c464b8f4e1e9436d86ed0e4a1afc5b686c108a607b432546658e560b2c3d0446d999a0bec059834f08322b9a079c06505e203cc23689fa8c97289c615446d8fc203cc032867a81e70194079913c863749e461c42958c964032143c32717b503ce079856700ca0a1c3eb804481e701940799207169503ce33a828701e60a543c1887f0f2e0abc3e58cbd1a950a5603282870cea03cc5bb82950c8e24140328b7d16fe2f6459a8b7914ea2ad45178567179e2dec3ae85ed05a30c9c3f989eb13c6308c6028eff1a890a1e33a8399050e0c6c513429580ca0b44236806516f22dfc2b38bcf052a0ff476f87e30f1911b6032846d05a30b445a5446d80ca2de42b38bcf16fe19d41f4879717b22df453f8b7b0eba25d4235846d07fa19941cc87f30fc62f5a3cbc78310fe21423c7c381181d1e365b98bd901be2cd205ac741016a495206fcb4b156a28bc58e9259064e1fcc4f18c0508e60c2c18681ff01be03844f3856c85a30194168467580ca0bc433a474995ba317457d467b8fae2dca33cc7d717b119d6032913d1082490a332cab5145e2f3c4f589e3184611cc606856f185217b63f18b1c88df3ac45be41e38f1a2d9c3748bb083832e8c5bb8b65258a2e1a0a5cb43115e2d6208bc04920ad0196032845509aa045c0328145924a36b208bc1171ed6019208bc06508aa05140f181171dea187c0e080c308de052a2dac0631ce511be53f8e4315b507060f181171dea07040a5c0f322f9045e0f1814517fe1e5c2f885f3097e1354417806f0296045c8ce92490101045e0a287db028e045c8d6414b810e29fc0a541e3828a078c23785e91dea18849698f111dc61e1c8ca446f83c6051426a8563032612fc976806e83c7078c33d8679028a1f6c53f91bc83c7051430f901503c6064c25f84d5180230aa0f1c84106f1051603287db028a214c4c39283224618542de85f10d5614dc4da8970828b01947b5806508aa078c0a284d501e630dc8be8ef50be10a26160829283c7051403287db08aa452426a84170fc607042f8846f094e2eec5e08bb3178e2cac3938289186d070603284551dea18740f6839503820c6c0f18c031b62004c2ab928a88df0514032845509aa105c8a485f10be6158c0a3846f00da0e5418d81e3256911be3c584e708de120e0f286c488df480c7f944178c3e327c808431b87d2331a143c78f2069078e045806508aa11bc8be81e304aa1bec71a41c187d6051c7da414580ca1f6c33a8455050e2eec5e081c11ee22bd40a28ef5171e1f8c8be8b2b0df6036c5888bb3233607ec19489b6828b019422a84d50fb62eec5e08563028a064c5e384a70fc630dc3938bb316560a2637d8e59162227046a7919a83831f6c33a8287171e2ea4628806508aa19ec31e83e9130a3dc426a841715ea07042b180b30fc62cac18d841916b20e341448374883306ac19290168637233447c428780ca115433a863d0fb60a1c77a861f130a3dc43f1831b22f9105e2f5861d1dea01947148ef9072a45442ab867b0cf23a9c008928a871f124c74e428780ca115433a863d116e158c5ea85c509aa051414381930fc630dc18dc6db0df61ec44f18473060f1f545c88af71caa2cb2143c1450cf6019445b85c508aa13540e08679050e0f5c1c6837522320a26155884108510a1e33a8bd5028a019445b85c508aa158c05987e30faa427c5c88bb515ee2d6c9598be319c23b1a0a2c06508aa4bf208ec1a11cf9044e36087cd055603b2032c7db023a0a1c08980f300ca0a240a286211dea3c4499f41458f2e17c42f984bf027605140378f11091e267a144c06505122ffc3c292cb1de90a2603287db023a39a43f0847b14a20a243108ef51e224912144c113050e03cc03287db023a39a43c38e3f0be60e3c8ce4287823a044c03287db1f3229fc721811702fb2a4c734411d822601943ed811d10a64b5c0be877b10a22514782929901e64bfc18d8615191a31d4143417d8226047442992d700ca1f6c89191f30c2a32345ff85f125b212fc42885470f0e1ac48cc817c850f1ce44ed8306823b0194089811d0c2a1e5c646828901e60a1c30a828900ca044c2f884bf0f2e2ffc646919d082e1e1c1c7441780ca18545ff81130f2e3cd43ed800f23510e3e4ed8f110d7a04fc8d9428980ca044c2f884bf1f323d243a28d3c850f33c40a28745091e02020e1cb6f19062e4208ec11300ca1f6c08e877b0b6a070c143873912163cc470d8e3f0d821c746de880713b603b2143c089071e188477a861d1c76) (ReplayFast.packedGroup 6 0x1945904c838b461fca5d7ceb7140927de4fb8bae98eb1d8436f8c2098a3157440f882309e23222626c6531b4930d67fb92f29867065c0934c21a14231625ffc4ef0c6d26862df89a097fb091c1b2478f87061e3a5f1cbcb0c862e7a5eacbd515ed2f6e5a88b2315da340c59d4bd596b62f545964a59970e2e443008b848d9729643654bd59796456c52c833e96632bdc5898bab16b62cb45cf8b6f172206ac528804301b63e2a578caf716b62cb45c08bcb173e06ac2ce86431b3e34b254fcc5d163a06ac62e8b2f1642219c54f85fd1b3d2b6e7a084888a3f3bcc28f923a958f2ba45c38d6116992ace1c28814826f04dc8e6407b906a28045028dcf1b36154c5a58b7515ce06ac03d4a93979616ec4194a7f8cc614dc35549f993f2265c1828e1d106618042f1812b0faa1f645ac8b4b1dda29fc1bf8e21102a115c39286be94ff0c1470e8837075e0dda535cdf9247620d252ed24100dd294606d85910055287e2e38d749433230c80249f792ca11cc76749db83da01ba4d5cc5d165d267e3a58dac88c7117c2318bf4834f180c0d349959eee2dfa4c8cba7174635945d646058c0a2e7c5d585fd17010e6e410881f0736379a4c2cfcd214a018c84649779f9e032440d8f15129311442b24945880e10241618f72925f065c33e468180de327c702467d8cfa0194340490f89e618d2485cbc1176630345dd48eb80ca03c2466c2c307663d8a457c45514e51ebe81b88390f5e21061a68e7890731bdc3dbc5c31a451ebe3ef8747009e1e5e06583530b8e3b2c09447478fba49aa39fc89100111c0e19181fb18663572366c68517263a1c7ef467b8746225441046799126208440f862d1e29191e381932a882f2cbc5ae8af9064a06ac06d868525ce2f148b584170c8e2d1c68181f7127a02cc4ab908708122c541bf8351209d191e9738bc515f206ac1cc82f10c3e261c41386470cea0d444028b151e96421c059895711fa042233ac2fd1e66032c147806e8c8f0bc41cc861f104e4b9c2b384e709e21d1c2f8855d0c7a170c41c4417875e3bcc65982f10282105a311c6850ace2e8474386011b1d15ae78886c503da07946ab84e500dd136e857902f074f05ac64f415982b228048b490e517f2484a0acd15f1a9e1f5c8cd8b0280ef019403b90e702b22f245e0886310ca2ea416dca0d16b10566032807721ce214c5f790de80ef01dc0ac8bc700ca2f245e0863d1776349c5008d4f16560e8c5d9919b09b62c42156c7250746209a0acc1591432056403b856b1785056603b863d02b219841568a0d22790ab603282ad17962ef46938a011186188a0acc3a70fae2f641d3806500ee1f5c5c1863d16f6349c5028d9b1406357c5008cd108ce2ad45178b770bb205645af86470fe62f3c33b8673267603c45bc88c503de3c6c16d8c4c8c8f2c74190832d06562b9c581861380921bec11e4443a13a2eda1d3c63d00ca110c5e58bbd165a2eac6938a01140628146688d5f1b36184c0328bcb0ebe293c56a854f0bb205645b784551ee22bdc2d383a68c271b745da44438ad601da0acc5a30a5e35c43cf869102b2110a2b5c61f07464bf441384571dc2443435e8c9f23de3cb40a091b288871ca43958612874f0cb43f942ad913618641d340778c7a0194078807717762f245958bc717822ecc9468a011186353c8cd8b11055a1b7c5b6863b0cc2198c7b58b8f16fe3fac57a85cb0092428c3509242855b019431e8bc9251a28046a7893d17762ecc5ac911b01e2305431d86610c32471c5c78f6b20de11ac61082ad168501de2218bc30fae01dc5be444380ca03c43238bcb177a2cb45ad8bb508860ef419386dd14023054505893d0b0644f4719856b172219845d58d2323c9191e32386dd0dd22d9c33a8f6b22bd19d603288ad130e457a323c63d0c7619843eb864721ca4a345008a03127a353c6af8f8100ee28bc5a58b1d16f22dcc1de83271dfe41bc88e464780ca2edc5c98b83213a243c7b58b708c77019445692428c4747b4183428d869e107a03bc065130e187c456869d21de48b422b910d1fee0504146406580ca0bc403b45a1864a2bd22b8c73f14d61f2a269c013233d02de0ba8151016d11b60f48c388773004c0078011132901de032913d1ffe019417883b900ca0bc490380771dbe183a1bcc6f30a890ac673490d71f4901de03282f100ed02ae90b80aa84732d4c5b39039161505f62d08ae70b362bb208cc1ef20a21032079c1ab05821032077c63b174501de3f0806500ee44f2074c88d01dd01de03b818d00ee03cc33a806501d204640be8785098a2ff42fc8ab302822bc2074c3b900ee1f5c074411986f2301c4218e3881d303cc33a806505621e14074933b0232051c24b80810472307a158c0f30cea0194158933b098a3cec1bc442f9786106636e86d28427073c10943b980ca44f203bc065227a481c03b42959ff62b1a03bc7e300ed037e140826480ef019403b804501be3f945e040df80ca01dc0228b2b16b203cc33a80df052a0c84192832315ea2c441cc91a501760bec0f381dd144e33e214ac67501e601dc032804501be2e3c5d98b2b16b22eec5d48bcf052a23ec4d9919b16220e641dc42cd8eba0b343b78e7d17e61e7c3948c0e852b13dc032804517662d645c78ba9179e26fc1cc8295131e264c61188ed23362c441dcc1eb199a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274870801d1f4a1f7486c8011001e004c135801b07fe19fc6268c35129519fe04e87dd21b20044007801304d6006c1ff867e8d071f6c87087dd21b20044009800f003a3e942df85c9267a09ac00d83ff013a19fe1788c4d157d00763ed8011001e004c135801b21c202743b087dd0d0a43840078011002609ac33f933d013a436432483ff007e009c00e88330db6280487688c30b9e1f7c4bd8d2f20d500763ee90d921c219244198a011a9e1f7486c8eff0c920044007801307fe00e400e883311922804461856f0da630a4534467f8fba4364008800f002609ac00d809d0dbe1f6c87087612509128e36489ce89431b2404d426b8fba004c008800f094609ac99e86fd004e00fc2e184550941128e3ef906b21b20044009800f007e009c135933d0d32267c04d8fa513e6128c2e7867f12f5128e0088013001e27cc01f802704d64cf434c8fa50dfa267c04d87df20d60ffc251852105e21f6c55f90e10bfa219c4868d2c8cff410c3ed90e084d7267c3ef80130022003c013867f0fba322c4bd85c7199625741358682999719fc645897b0b8e003c00880130fba436404e84650fbe41ac4cf809b228625445f5845720a5322e04e87dd21b21f7c8358ccb0dfe1f6c870867f133e026c3ef906b0d963e9463bc89d0b7e0d44404468386b61a0a33fc0110026003c4f9847f133e1bc4995867f0de222443a586bf08b213a4036914a933f1f6c3788c77133e4cf263bc0130022003c1a6889f10121b2455585c3237d267e01e80130022003c013899f0fba43641a6889f101202748708dc10fbe41ac1ff86e708ca33fc4dc88e72182252c0dc85c70b7e25ec96f8fa4933f1bfc64546998b92267a34ac62919d50ffe1ff87dd21b231dc99e86950b2a25ec34c858300260044007802714ae049606481248d2b31dc99e83ff0fba43642ca869498ef0ffc41c869894d31f7c4f0469987fe160c0088013001e00fc0138a57007a27cc34c90d90b0a161c2c58fa5267a25ec4cf801b14d2049c0ce81bd0fbe3f7404d906b05e21f6c6e082cf157e4384191865310ca0ef419f8ead081929a6008800f00260ffc4f9869921b2162c34a4a658ca635524cfc6fd1f791a663ee83fe8d2b0d4c4bd467f8fb22aaa335c53d14d10ffe7348011001e004c335801b18ee160c33f83ff0fca18f404e87e120d643843b087d50fae42544e789f31402136c6a7933d1aba16a44ae90f912f519fe7348011001e004c86c91a314ca16242cb89f312f61a64918466b9cd20044009800f208a19ac73485830026004400788eb0d2a29941ff87e10cfd1a5634a897b0b521bcc99e46958d2a1a6631491188d2b160c852466b9cd2160c0088013001e009c52b899f267a468c2cf85a30b520ffc4f98fa512f619ac3f28695214a1a646d046958aba158487786991aee1a54093931705c60b946b5499f9cd2160c0088013001e00fc013899e98ef160c0088013001e00fc01386db013a352473486e30dba31da6a4c09d0022004c00780271a92006c370895d0fbe34426a4cd49267a160c0088013001e00fc36d80270946150c7d284a114ae11543ed82f113e619fc2c2858121b1352604e86db0026004400786e72656257263bc4d3267a267e25084a308aa150c4f9859b1f4916ce4508549869a202226dc455007e02040428083004e15247b585bd0c5216cc55f84a1093a159486c86db0de61bec37b852109b6283404e801b1b8239a4870809b23260b3c32987611b7242522a4c455007e02040428083004e3e942a486f30e96128424f86c70b8616b42e2853f1936027473490d912f6026c61585fb0c3e37a455f81e90c7e3704372843c8a930214040808308aa31dc86c801b1f4a35242a4806b00da1d5434086db0df61bdc04e88eb1b8239a455f86c9202221d4532863f01362544198899f0fe628044f18d4d180a37744c6c7e313c115266a480850102020c22a8c7721b2006c7d2803f0072009c00e85492516127c2c185c30b8a1b6c37d8e6912f602744758dc110ea0cd455f84c90fe627ac4f18c2308e643f40158c5f08d6035406c891f181a0ee43a086c5131a4c726a4c45525d237a263bcf530b5a18c49454c478b7a31da4cfccd10fae27cc4618081010a020c2c78ecf0fe61f5499e86dd139e267c2694af18026003c00889e1157e295c01e802d10660ebc3ad831f013a1d8426987390e3610ec26486c500d605341798376954f01a412c8dc68f8f1d1462345e980ae1f9486c42d39cd2026c193806521c20ef47d28867130e187c456874b104e0dfc20481ab21f625ea120c55d0bd210fa109d1871756181457840498b8e0124169835b0d06022404390a30f8e2a9c109824097ab2e448c38bd48c7305bc31c4d4589d213bc3584d3d8fae2f643a58e309a0b44042b04cf98fb22e7a678c1eb0d7a012c2524ce1819641c266dc3a30e9622644104cc789de0c0490b855b0c6924ce3ee87df1d4a06f492689c7011224ca3a4ccdb0e92331c2c58b0316f23b6c5be4cc795de331c56e4cdb960a2e2476d8b8c8e9336243a48aef198f3b6c579457d965e2e4c5c18af916ba2d1c2c58c5c837f428c0448e830d561acc0b481be8a371f742e486f70a8622742be87bf01160d347ac90dd0a36128a65ec4ab0eda1c3a651c8a10b924d32625cc4b00dd323e55e806515b13236324863f165e) (q (ReplayFast.packedGroup 6 0x315a017c0130732009c056802e80f70e641bd841500d201b41428635202100fe01380130732030c6b682fd03da20146f4855e803b009c00b8015002621f444a82f1003a307c7b4882f05663b8201ec5911b1d009e01f802720221d5c3a0839922ba00f417887250026224443e88951126214c00d80b326220dec1bb841504860ebc04781e510061b0c220807b01362d745e28bbf162a427438889bd0561026e872883513fe280c4df8d5f0e221c4c4c1407b95de2edc5cb8b79174643942ce85fd00f500fe1cc802f002500f6013901100260e6464f8755019619d466688050d7a159201cc55d0abe13c43c540278026006c1cc8817003a3bf40138de9050244ea013c0ab0502009c0b6802f8ff20bf2013c0cd00de0bf427788030d7d007630f82f080370e641a98fcd05f60bf417880c50176006c140806f003a20842798822803b0e641a982fd018a3f3417880bb00360bec0e88281112a21f43ef8027010e0994600801d00de022444884bd1ac5009e0a6915107f20dda00ec0850106020400e401b873241dc84b4013873220844118c6b193e1d5c0b1921703ca1052008c1ab0b4a1a4a007c09d007a370400e8e6907fe004c008800f007200bc37280f321c2128c04d833110c21fcc4f58d5f184620044f0802707820efc3f290d9007e0d14169865b1f4a33b44c086c9139e1c0400d84050b9a136462c8530868b00fc00e8e69007a3704251809b06621b941ff80f321c221846b487f2807f004c00780111002278401384a3013603cc87083b712a21f9486c801d1cd200f46e083310dca0ffc43087f313c62f943b5883107722bc4009800f0022009c1d784a3013603cc87083b712a21dac1dc875b0ec2134c36c911500d63d22013c013001e004440089e1003a39a401e8dc10946026c19886e507fe03cc87088610fe6278c5f2803f004e282c2f484d31f4a257486c802d129603c44bd8465068925ee079801d001e00440098e69007a3704251809b06621b941ff90e110c21fcc4f18be5141620044f085e912ba4364016894b01e23e94269803f004e25ec1a2d33d068a41124bdc0f321c20074734803d1b82128c04d83310dca0ffc43087f313c62f9441a8777199e004c008800f005e00e441b8a0b100227842f4895d21b21974016894b1f4a27ac4b5890d12f61f5c8f689f292bb004c007801110021f944f0490d80860c4a400c01d1cd200f46e084a301360cc437283ff01e6438443087f313c630140fd840289b70cac75443458b7a3ef2158c75d0b9903ce00e8e69002600440079045003a39a40799118847f07ec4f58c230dca1b4a079c0f3007a370400e8e690dca0ffc0098011001e128c04d83310fe627ac4f18c23180a08fc6ee8951056231b41dc919b200e134a158c013001e0044079803d1b82007473486e507fe128c04d83310fe6278c23984db267a019455f88811f4a3b3c3f090d8847f004c008800f131900f615880110026003c11f89f3007a438400e8e6907fe07ac1a2906b01e61f84679809d21b225ec06d83f720164cf21fbc6e31b3a33ba079c4a301e50d1601e87e321c10ac601e90e10946026c00e8e69002600440078327131908fe00e87d71cd103ce04d801d1cd2004c008800f10da0ac443b83f7139d00f600e8e692232295c0098011007a003c1a289e119220044007801301e6006c11f89e317ca007473484a3013621846e5809c8e030edc795895081e703cc63e8fa4868b03cc7d284a3013a0d141fbcc7d09a50d1604d83bd003a39a419383ff141508fe00e8e690946026c430823f064e0d1211fc0110026003c00e8e690946026c43083ff0faa273c0798fa51056009c4f0833907ee1f9404e8f2b21b2006c11f88eb0df62afc626933c868b0044009800f003a39a41ff87d5068a273a079c01d1cd2128c04d886107fe0044009800f01e61f544e78801064e0d163eb87f313e6136c04e86e3267903ce4f18be5003a39a441584a3013621844868d4d01e61c044f68d9b08e61a141ff80130022003c01c802f14ae00f419f883713c20ebc1e083bf063e1f941a290d90cfa02744bd8a53152e1d840d583b911c2135c3488e3912fa14cc6038ecf157d243625180f30e02278c5f2875b003a39a404d88611056004c008800f004e00f43218831129617a4078906b07f2027465087610772134c39d871b0e3a12fc713826301da09fc11d47018d922aaa079c01d1cd2446425182d3003a39a404d886107fe004c008800f004e00f43808a01140e33444658801064e0ef43eb87f313e61b6c0f58cf3047603cc4bd4801894620ac0098011001e278419c83f707324c4a380c01d1cd2026c430883285a70074734809b10c220ac0098011001e18f4324864321b2252c3f2906b07f2027436489cf05a6369c65089511bda0ee2169c01d1cd21a140098011001e281c46587d705a627ca364c01d0faa39a2341c87519d1128e00e8e690026004400787d5094512866f3882884d70b9c3808e08803b0044007801304d6006c00e87db21c2215c4e78865094109a6473856e803b1f6c870801d01361f7c83583bd0022003c009826b00361a0c6e0832304d11a0e00e826b00260044007802706a21be411f426984d2027233fc1fb0899152640086d6803b1f6c341801d1f4a228433f85488d3328843298eae8cff19fc37b933c8cff) (ReplayFast.packedGroup 6 0x2f660968c0900c212b44e68737093529965bb8b7916f61dac5a5809b10c220ac71887d50fd228bc55a8a750bf6289c5ba8643106627fc4888913137e17842f184a9025601ec59a83b71d1633241b2871106fe0e044108061115a27343c9873683fb1c4439581fc9363026c3f48e3116f226c466d8b7d074620844418b830ec2214c5ec8827141a2ddc3378fad0d7e289c58184ef16ea44143218ae702fa425419a86a49363026c7188a0d013638c43f487570eaa4414573874116f21d2c0478b7d16f634f464f872516ee05f443a815903d61af458183350fe627ac4f18c45009635cc22d8d5f0f3e148424f846e82b32df443a8b7b074645848eb82fb242e2c740af834908fa056481e8066817f02fc180456b80261d046998c6b001205bc2b5483b9042208c3ab8de68e2702fc040466f8eae4cfa233c09b1c621d045bd872516fa21dc37584671a5227544e989bf17ca1c446d3883504864a4459a45b9876e2df404d88771c620dfc78a90f309c625544a9891117ca0d946d382430eb61c7c233451b8cde316a04dcb7f01362dec1788b79206e146c5be85b90e262ddc58186e10fb61f743ef8b831d0e3c6c43188c48e2722841a687bf206e30b22dccb7f0a362df481b8b0316f2026c5bd8b4b0e262c748cd89bb1286173c2dc47138fbe2dfa28dd03705e22dd45bc809b16f6146c4298885113e22745c18b4b16ee190c7088a01127a1f7c2e7cb03163a3c6c41d451ba06e2de404d851b0fbe2c7478d85cf17021bc440487db06420d345c18eeb16960ef442d844c8b9f146c3ef90370b9e0d3480f8c2c8b9f2d2c81b8b03163a0c8c5bc8f1b0fba2dcc1788b750136006c59a92591bb624f450087db17063bac329883c8a371f7404d8b7b05e22dd42c18b73206e2c0c5bc851b16be1b9c23280ab0b731f6c5c1451ba06e0bc45ba8b790b92173c2dc8b770fbe2b9c4d88b02867b35fc693409b8136322c19e90b51696388459a8b81206e2c0c3ed87dd0fbe2e0c28f8b7305e22de458e885b16ea1c4c6ee433da2ba0cf46658cb50dee17243ed8b830fbe2c742d98d9716960bc45ba87dd0a362dcc5bc8b7d1e362992665cc8b06a630044ed82fa996b457461649b19e362c7419489b0867b0cf40f58c8b03da01bc6008ae716062ddc1788b7516f21f7c78d8b1d06521f744d8cb1d15ce2dcc4d88d4114a130061a990b6867b0cf455fc7391d550cf65be833d157e2cd219ecb771916395c8298f3318062d2c573931106420cf41a88377163a2c0c1d7908712ae24f46ff4abf81360bec19e834d157d0bae213842d055e0baa55fcb8116960e1458e92f116fa0d445818e9116f1026e6008c8b1e2a208439d8d3b1a6637d404d816d196a47f455f4cb5869a40fa55fcb4b0fba2ddc2fd8b7516e618fc17e833d06a62c7455f8ae6992318fc62e4c0190fa22445c18b7d1bfa1d0444a8b4b10fa2e0c429801b166a369c4ff8913191630ac2fd801b19221bdc92a8905263a2dd42538c010bc132464488b5f16fa21f45c1885305e22de45ba87610dbe21cc3ee8b72935f26bc55548d196962c0c1678a2f156a2c7478d92591bba0c8c748893f127a0e041c18ca712ae303c113908711a11a0637b868099171d0c64584530dee1afa645c743127230b262dc671001d30b60278b5f16060bc45ba8b790fb61f743ef8b8316e62c7478d84650ca62d5468a8ae7137226ec1a988e7128643042ba92670b06033c09381bd10762d2a612c6430bc2420c419487398b2354482c462390e6164431140a3821a043c0518020983f1df43bf800e933326645068bac93330e8c8fd8ba10c7e159c2a7889518d62efc60f8b7118d620845db874b1331307e8fd8ba10c7e161444a86470fbe2c545978799176e2f148cd89b911ce4d041ac8e00804f02240134c0789de1582469c3e311a515f6063816f0abd04962e383530249105e5c9801b0d0a15f420b8e868d9b1b342fe8ba09803224c43e8b770c862e0a592c37b06ea06441fc4af18ec241621f4c3eb07d2003a55fd12d1b1d2aae43d852f00212a4e41e8c6b21c929a631082f094bb0ddc90f8a5782c601ba060c5bf1306157c64080c1010127ce5498bb493c309841bd49cf9646330459d49bd91464aaa251c3e107be128a4cfc41321b5263682a8b8f15ea16545b649839aee43524bdc6c10d7e07b44aec45700dd2546065862b0abd05f60be92268e5b2db42c385990e5a2e3a4a5c3d506e920c61ea800e905f0e84062911081071d7c5e040818102020a042c3491cf242d452e4083810a020c00744e189c21c6a09dc13b0bed201683383d50851200e37f85c70fbe013462d48018ca62e7a2eecb3d16a62c946818aee84ff09fc17541ad9fea28146cd865313fe244c74589bf12221d7c1e3836b035a177438a41ad835a1cac38847139aa600b2380c5bd116d1b2662489728c273df47d445e98e96086a269c0c90b823de21ffc02d049a28821f7cebd184a136a1dcc34f0c250d5677a9294868b0d5465a42d38b1e1a3a159c6fb18c503ce329929a819b0e6c64f862f073a208a055c653229902761f7800e8137208c3178df4811f4cbc5be403f985a2f12017c4f10ab9009e04583f8803700740138017002a004c448887d112a224c00d839922ba00fc02587dd005e45441bb807b1e461d043ef87f50fee0fe435f80891dee))) (q (q (ReplayFast.packedGroup 6 0x2c0c60c90ac853f026c3f4835f11d62dd4718815907322cd40478b8307462d2c1db837f04522ddc321885f1e7227fc4888367026204bc1b28a07119628046a786db16f228bc55a8a750ec243cc36886d316060a7c0e586fb08c62d7a0acc22916ee026c0478b8310be1fa41af88eb16ea190c36d8b791c6205645be8761106628044ff8d4f12261b4c1ee88ad07ce2cd47038f1b128e04ac97784678bf6178a1f3c09b0fd2056404782291c620d7c1ee88ad07fa2de436d8b8316fa1d845bb885f11d62dd432188331402353c36986d1140a366c4ff89bf122624443ea8a2f156a29d474583e716f63c8c2fd85e30bc235c409781310a0210d45af891f0df62c0a1f3c76120e60b341f38279981e3c7446e894f07160d9c097827887cf12ac23487150bce072c60442cd8e560914388427991aa237474d88e1129e091c1c5836483fb41cc36885e30bc2332409781310a0212b40fe4159813608a41af87e90de630645af86f516062ddc0478b8310be23ac5ba8e3119b61f0c5a585fb066225cc4f289e312262f9464990131669023e1af809b1c6209e41ee887f04f208a45bb809b0fd20d7c4758b750db62de47188a2f156a29d45be887502b22d2c04781eb20921bec17d8b1d17ae2d7c60c834f0fe62b9c4f589ed0356357c6118d9b0d062aac32086450bf6180c1668f2316f5023e04d8e310fd20d7c1148b7704f205645a58b7d11d62de458187050fc62c7478d82cf07ce209c233863508a613943628b7d059e1b6c0eb87030eb61c6c047446781360cac1af86db16f238c490b816303ae08844908c051bba306c59a83af19650f9e3aa8c9f0d724a7a1eec8211046327c35c921682b3220c2b588210eaa327c35c815884f3026c718822916ee0d7c5bc837f07320e8c1d58f15166a2d2c64f887904f21d6c1ee8b7d011e1c6c2718f2103d62c0c74885ec87bb2d2c37a8d1710fe2c0c27587cf058228b42f64279813608a45bb8e3107462d2c43c835f0db62de41ee8b5f183209e437a8b03066225cc4f58c230da61f8c78d4279813608a41ee8c1916be2ddc71883a3169621e478a84cd07322cd41bf87e906be23ac5ba86db16f228bc55a8a7516fa11bc3f18b1d24b20c9c3f989e513d624446af8c2306ce09e43688e1308be30221eec09b04522ddc71883a3169621e478a84cd07322cd41af86db16f211fc37d86f316fa1f8c4684229813638c4114822d8b720ea41d58c9f198d08a604d87e906be23ac5ba86db16f238c45178ab514ea2e0c1f3822906fe0e641d18b3516960edc4308835140227fc5038d4f1222232c36986d106ce0d94098812f053e072c2318b5f0df61bcc58190f316f908a65c1835f013638c41ee84a1169608a48248b03045a1d2c233422d813638c4410809b06be38c41ee84a1169608a418082fb06764c445bc8b83112e2df419d8321062a1f941bb822d166a0edc50542299706026c4308e3116f20f9c36d87e903ae07ac35c81ed0d762c0c6f38331202220a47918b35112e2dec1db8da716fa1c1460a8a011406282c167845b0006357c2c187a704521484020849c8943226c19b82fb0d7207b425043dd813638c45bc83e7170628341ee43e797061d8463e8b7c87bb2c745a583bd013621845eb835f0db62de422688351e3628040f586fb19a20bec3f9834f07b90d7e5bc809b1c6228bc55a89b116960d7c39287410e961d5469e8b7b011e2df478a887707ce16e45c18467160607ac8538769163a2f5c1a78ae719420ef42268a01182a126c49e84350a020c341e780d317ed16e6440883a87cf026c718835f0e962de43a0808f1a7a26c45a585b9149a2cd42e683af07ce173c58e82871e36309a2e6c09b1c62293459a801313622d2c1af874b16fa21dc3aa8f1516f21d040478b7b0eae1c945618377137e1e2c4ea8ccd0b9a30b2526c5b9136229343f19258949b2ddc4d88b4b013638c41af874b16fa21dc3aa8f150e822dec64f872516f2173c5818331056233144eb8ae7127a031463592c68b9f16e40328b7516ee26c45a5809b0fd238c41af874b16fa21dc64f814f0eaa3c543a08b7b1a7a1c945bc8a2f156a29d40f590a70ed22c745eb834f15ce05f43f989e513d6278c4df8d5f1846301465e901b059916e604d8e310fd20d7c3aa8f150e962df44d88b4b16f22e0c456846700262c0c59a81eb214e0edc3b48bd714160d3c0be435f93622d2c5bc809b1c6219bc7d686bf16061b942dc8ccb170633ac5bb835f166a0e6480885fb144e13bc5ba806f0c8605b40b1843d05fa32cc57383af067632646a985ce86bf026c7188b7916963eb4581866f199633ac5c183310dca1b040f286bf06be0edc532890505de4c747d984490992145c0458a4c94cb2d2c04d8b8310c238c4532921b185628042298cd118321fca675c8971bce452c41485411e2916e604d8fad16061afc718866f136233ac5c18b4b013638c43f48009115a379c80888270b722cd2675c9b11696026c7d68b0316fa0b3c1988b790dca1b040eb8ceb0fc62c7478d9325183533ae04d8e310cde3eb458186c103ae26c43f183af16962df4167809b16f21b947188b1d24b21c0c59a875b011e0e6480883771c7e295a665cd191a2e21fc78a84ef09d61b1c0f5914a998f379c8174cb5859e1c0a645c0bb18d70cec17e4c5b998e209a616c1eb1605) (ReplayFast.packedGroup 6 0x102a0fec823121e20820dccbaf1e7106b606d83291a5e35047514005831a1e4c04787d9000a06b481b8b1303720d4c70087dd26661f6c4298b91176a0bc48db85bb0dc22e7c5d2905883731f74002808f0fb22bdc5c881fd011e1f640028b5b0b161f7c3ed8fa1236e362432981b9173d07f6002808f0fb22bdc0d6834d03fa22843df41fd800a1f6c8db808f0fb22e442c5818d0f2644fc3ef8bb505e23e842dd8b9f01b61a620d6c08f0fb200143ee8b91035a2dbc5da82f103fa1f7c7d082a915ee01345aa8d11162507f604787d905e22e7c5da8587031a214c62691b7110e2eac302863f1fbd06b604787d9000a1be45898bb516de1f745c8858708ca06b44c78c231a2a4cd20d6c08f0fb20bc45cf8e2b0fb646da002c7dd000900fe34789a7134a353c48989bf1d1607f2002c7df000a06b411c803e835b0d4c1d182fd018a327c33d403f800a06b401f882b037e06343c9916b169a2d441778b48835b1bdc0d642ef811e1614324818d1b4a2d4a11cc03f1056006c28f81bf031a1e4c8b5808f05e246147438a01140a24f44618d9b04721bdc37c8ab71f56070495c82d51ab617f458382e19bba2e5a11cc1bf007e20ac0c6879322d6006c28f91851406357c5008d4f118624f41788e87000a0b840d682ef0382439481b818d0f26310c16a823918fe10e2170cab7035b19bc34083ab1801001601f859d031a006c0df912d000a06b4324882b0f2645ac28f80571402230c58682e105e22a7c56f903708dd06b6415851f0f2645ac5ed893d14024612002c59d037e44b401f882b003606343c9889523f615ac743800508022bb45918b3b078e24b4697400590563a1c1fe912d031a1e4c04787d90fae218c5f38a0113fe28144618911122626fc6cd878d1d1a2c342968e95000a29ec2fe8e8b1576149c87281ad164e0b3413c41ad90c634bc69f8cc90359167601f882b037e006c0c6808f0fb229e455c8a33170e2cdc58f88630b3a0ff444a91fb0ad628d47438b8b0bfa349c3af85b993fe244448989bf1d1617841669073095609e22cec01b166e00fc1e3818d037e2e1c431912d10561e4c04782f1230a3a1c5c28a050bfa366c563403f807e1f6c5c9441790f6363a01fc1bf031a1e4c04787df082e15ac3ed801b133240dc01f441785e2006c3c98853112a21f45d69141176e1b3420b8b710dee191c6d4866f06fe3004340453988ca28c2295c465015511be541874886bf21946d341bf912619e441d83ab193d063604787d90fae06345e08bc300362d040df8ba70a56224c1168b9b0ad62f143ee8b8d0ca60d7c99487df15e62ca42c58c5d141a2d5a1afcb8d0db61bdc50a914e837f023c0c687d7178206fc1788b9b0c86084e3ed8bc4837f063404787d717821f645e181bf15e616743ed8bc500362d041788b9b0bfa0d7c10988c30746225450087df15260f1c594435f8d0a1f743ef8e9e8427472c5ab90811e7106fe0c6808f0fb22f0c3eb8bc100362d040df8853112a21f45ab8bc51e72280449e87df206e398a0dfc08f031a1f5c5e083530d0a1f645e1856b0fba380455b87db206e453c99b8bb0831b023c3ec87d7031a2f1c378835f042622743ee87bf0a861724994834d1eb206fa109c35f011e1f643eb8bc705e22e7c5da8bab23c23e8410987dd268a40dc5c88af716260f9e06d8a51065207ec5454213811e1f643eb8bc70fb6084a1eec0db15162942109c08f0fb22d6c8f08fa117560d7c3eb8bc705e22e7c5da86f1236e084c6968a01206e24f47d990531c890d7e04787d90fae2f1c5da8b6f06be214c44e889f110a2eac3ef91b7011e1f645ad87d7178e3e841de87dd12022e421afc08f0fb22dbc3eb8bc7176a0bc437887df1f420aa457b804d1a222c4c5aa87dd17210aa63ee932917221f6c81b8e87258a11945898e7b131d0a7e0fc82c3055107c660488d503e207320c6c74b031a08a6378873f0d7d063604787d71766023c3eb822903ca07ac588829f031a2eec66d8b5918fa2ea45488a4b15a2075c3a586bf0db623ac3798b9d132a2db41af887f1a32004c1bf8b430fc64afc595893b07620564488813106cd0d7e04787d716b22f2494e835e831b336c04787d718fa2ea42b58f3110a621fc47586f3151e2f245d98b9d132a2db4253818d0c8616642f0899711864304784429f811e1f5c5d9808f0fae1d2c66d822903da1aec6658bc90012214c0f58b1116b231f45d481e503ae063414f835f144e1f94808804486bf023c3eb8bbb0ed62ea45488a4b15a21f645ce89950c8638444ff8911122617842f184a9095a12ac095807b16860edc6648131025e0d9448f8381039a2f6214fc6bb03da07ac3a5829f0efa0d7c482843b26390d7e1cc90111f820ddc2778a56853f336c3a58e3f17e21c6c6158c57144e10ec045853905d21f320c6cbc916b22cac88d81fb0646100c226893d0ed628045dd8d2d173a40ac0c6422984521d2c37986c084531d2c51e91dd0d82023c3eb874b147a1cfc004887f1792214c5d98cdb16b231f45d48a9114962b444758a8f173a265462d8bbb0c860dfc1cc8e11168627fc1db8eb282b30ec46ee9143127624fc49e891118463ad41b2876f0c8a0924231408f81361fa4718835f0db623ac5ba822916ee023c5c1864310be05641cc83a3166a2d2c79c8a0119a20a7c5be86f50de6)) (q (ReplayFast.packedGroup 6 0x44f48088a27173a190c2fd801310a6063409581630bc601bc48984e513fe20cc69380dd8eb61c6c5dd40d1800a023c3eb913d01a22d0c009889b16b2214c1cc818d045a2f240738bbb0ebe292c56887d901ba404430c8de7173a09b40f6866f0d8a0c0417d832104ce2c4416780ff13fe281c4df88cb20e605442038ffb071105461cc8301075e446c65980ad145103fe04787d7000a44f40688b4301ba404430c8b9d0026226c42980e7177608b45e4818d204a3fd4784911a81bb001489e808f0fae03445a1801310a60e640c6822d1792039c5dd875f0e4a1d543ab80dd0d7a0c043c58cb306f60ebc121902512361c4206ec005227a023c3eb80d11686004c64f889b10a6039c5dd822d1792063406e89c3140640941d7911b196605045ce8ff51e110376002913d193e053c04787d701a22d0c00988170eae1d54392889b16b2214c1cc818d045a2f240738bbb0ebe292c56887d915861c441d78243204a31541bd8a07173a4bbc3c588cb20e61b0c17e81eb06422c44167840704e60e22068c18d011e1f5c002913d045a2f240738bbb0ebe034450080dc81a303fc0c6808f0fae001489e822d1792039c5dd875f0d0a034435f86c50db610040f581ed1622379c21c89ff1406281c48889bf1abe232c166815316b2219469487291a4a0634167808f0fae00145258ad106ce101c205832f02a205d446b41538746226c41440d19a9e001404787d701ce2eec89e822d179206343c987250eaa327c3ab8f15029e03440f58b1103e2054c429886517662d648cd81bb165632e43d58d0683e30ebc1db83c716b22cac44d81bb1971054e0c6808f0fae001489e822d1792039c5dd875f0d0a292c5689025093627fc5018911137e357c16681531a520b3c37682ef0f49054e002808f0fae039c5dd913d045a2f245488a4b15a21f645ac889b17de2e7425584a904f1034607f86c3011e1f5c002913d08021d5478a822d176603c45ce80d110a620ea068c005227a327c392818d011e1f5c1168bc901ce2eec3af8c65093603444ff40ff811e1f5c002913d01fe08b45e483b705b503fe0a98005011e1f5c07f8b9d227a110416d818d011e1f5c002913d045a2f240738bbb0ebe2a445258ad110ca0d7c24d89ff0e561ca448989bf0e2a091c0f885e70bca196432b860683e3001404787d701ce2eec0c6913d045a2f243af89bf0e2a091c1248a9114962b44097812d1812235421b88e108d22eca0a9c005011e1f5c07f8b9d031a44f41168bc901ce2eec3af8a9114962b4425684ab095208e40eb81eb162228345ac83b706be27fc48889bf059a0aa41b2836b02a604bc0f842a9831a023c3eb8005227a08b45e480e717761d7c1af89ff137e0b345018d5f12220b3c1db8865095212ac25686851522292c56882490e1630243d087a506ce1bb41c18f748473001404787d701fe2e7415480e7177612a4256913d0472379c0c6822d17921d7c5488a4b15a21b04200843913fe24444df82cd074a09246048d2506cd10e63af835f204a2d6442983a3105110061168bc9076e0f1c5ac8b2b074612821d2c005227a34941b242a9800a023c3eb80e71776063489e822d17921d7c3928c9f0d7a03444ff80dd86be0b6a068c14f000a023c3eb80e7177612a425584ad031a44f41168bc90ebe2a445258ad1122626fc166871111aa092412388b11812238432c85e30aa202a406880dd15ea2cac06291f081ff001489e82391bce063404787d7045a2f240738bbb0ebe1a145258ad1248628344298b5906be27fc50189bf1abe0b3407f8725193e206435e870f029e129c1548b11059e34a432586ed05df133c27c8f748553023c00280e7031a1e4c3ec904900ee17c207fc18d011e1f5c002913d045a2f240738bbb0ebe28345ac835f140e232c4ff89111402000c1db924310a63fdc11c8de70d0a2a445688c2b104e3eb4360845309c60dfc58881d716da1cb4804836706ca0b3c37680ff171e091c2058767016d08e6002913d07521d5c11c882684cf1bec1a7884e847317ec04787d7000a44f433783a903da01a40368441031a08b45e480e717761d7c5068b5906be28046e7893d05de2c4495f8a290602322c3f280b304ce154a073c08f0fae001489e822d1792063438387410ad60e944298b5901ce3c8c30c862f1bce18b45ce826d03da19bc77186db1e3e0aa45a1823916220bbe37d8459002e44c2154d225154e145c21d4239831a0b3c04787d7000a292c56887d9076e0d7c4ff8a031222357c69487a709b21cd44e588dd070604b41b340e7800a023c3eb913d074a2d642b58853045a2f240c6837f07320eac5a183b701ce2bd411c8b11059e0cbc203895512a624445f283651b4e090c3ad8c128473023c3eb8005227a0e645a183b706fe1d040c681eb1f5a3c845d986fb05dd039e002808f0fae44f41d28b59045a2f241cc8b43076e15ac40d83ab06fe214c3a0818d01ce08e459582a9162207ac7908bb305df47743b0872106be090c76b42a986fe0b3c7f48a5b12a6090c5f28c130eb6369a11cc005011e1f5c5d9808f0fae001489e8399031a08b45e4856b10a60e945ac881b01ce2db45a183b71bde119478440e787322d0c1db8f1506fe1d042e584530a7a0a3479084f516222ecc0f282f305f212f41678e910ec20204595835f01ce281c09188cb033a) (ReplayFast.packedGroup 6 0x200c0458dde882f06a4348410586a2171c06490a5234a041417f43a5977e0e945e2440b9646323458f401d803a0bc2200c35117d90e965b88c3d176d007600e90910fee261a00ec01d130e343c3fb8f4a87171a446c38d2e871340cc6f4875720f10ae615c821086071d8466b42efa4ae2ed216dc7850f0e003a166d0eb0d5d0ac63218e10855311949664279960e194c58a42738ea20012114c54f000906365a38af913562d720bac3c71839047604480870f2103fe5a783b7167102fe44880bf18cd03c6058808081cf170c00240d187c210a205fc2290ea637a400240b58c52001203ecb890ca62e5a03bc5bf000900fe3798fb2801313cc0318a5c800b001489e807d00120e8c89c8005227a01f403b87550d8a001489e80770eaa00fc00483a300fa03447fb8c5a80ef001489e8009074601f406891d705f60d2c988808f01ce01da047c7411e4202d462d40778012023c3eb800500fa475c89e83a305f60d2c9888bbb017e1c9464f921700ed02fe002913d00120e8c7fc803f00120ff404787d7000a06345e4875f01fe03c45ce403f80fa1b0404787d7031a001489e80d1175201f4004803f24aa0e8c3928755193e1d5c8b080bf0d8611240408f1723ae485c882931100ee039e81e801280ef0634002808f0fae2eec89e800908fa2f243af80d11752218c59583fd0f261f645a180ff078e2e7424d807723f100fe92a8bbb07462db429785990d821c943aa8c9f0d8611048b0803f01ce2c4201fc3a3023a013401f40e796561bb45d9875d233626e46a7896d13ae3b743cf87a315ea214c160834b1c9900fe1d18349209208f2004c07d000a023c3eb80d1227a06343c9863b132a00fc1d58008807f023c3eb800501ce03440c68793227a18ec4ca8b590c1e01f45d48a911496412418082fb162202cc190833b059e2bd40be9311035605d45a18273210e103c46683b507020e0c73e803f117909ce04787d7000a06343c9913d01a2039c03e830105f60cec9888175168605f4059863b132a255c6e78553007f110401f8bb282eb004c50488ac807f001403e808f0fae44f40ba8c9f0d861b6c0a787251e422eec5ac80d11752039c17d833b15ea06ac0be818d20922c4416783210f2618ec4ca8b9d0c1e2a44525875d056200fc72d89d713ba19141c08d4f1b36443c98d403f831a1d74002808f0fae2d640688ba915ea06ac0be8793227a18ec4ca8b9d0c1e2a445258ad1007d099e62d86c48013327c004423983560c944d741f1817625a2073c005227a039c64f8175800a023c3eb818d0f2644f4068863b00fa2654004c7930c762e743078ba90d8a316c0048f15115a114c4fd8b6d0c7e3f7c5d940e7800a023c3eb8b2b01a206343c9913d0c7626545ce8b5900fa2ea41d580e7023a2bd40be8175171e1f8490b88ad104505d631f8416823b0d3c18140e781ce001404787d716b2063458882cf00fa01ac59580d10f26183c5d48af506ba3ccc5a1811d0762254c7b140e7800a44f403e80e6823b001404787d716b2301495f40e787560314180407d80fa1f8c04787d7000a07ac588818d17661b8408e80d100fa01944ca8b9d227a039c5a18ba91522292c5688b2b1aba26cc4dd8913137e250c95f8b590746220c2b5882117761c9464f82cd20e632f4388814f181e091c664864517e50476002808f0fae06343ad811d17761d745d9411d800a44f403e8065011e1f5c0738b4303d62c440f281ed03ae06343a0856b263a1c74441826316b2022c167843b0d7e1b6c3f18b2b06462ecc99392be80fb001404787d7031a2f2478f818d000a023c3eb80d117522f2443180e7227a01f45dd8741092a4c745ce8995094e309203ec005011e1f5c5e480e7168601f404787d7000a2f240688ba91522292c568913d031a1e4c5ac88ad076e0d7c92189ff173a26544888913137e190c66487111ade0d9203ec18d000a023c3eb80d11752218c0738b4303d62c440f6913d07fa0e8c07f8b9d144e209c3aa910515ea01f489a87e516562ecc1e383290cfd01f600280d1011e1f5c0f6913d0746039c1fe80ff173a289c4138755220a05f457a8c9f029e1c940c68ba910c62d0c0f58b111522292c56887d91a4e28044ff8a03140a230c48889bf1abe366c166870f0e223754253824716da04743048ed3117e25341c581751e3a01f20bac4a7000a03440be86b9011e1f5c0f6913d144e06343c984f70a024c3c2b68cf102a3465c5c7411d8d1e047434540ff831a001404787d701a22ea44318b431522292c56887d90bfa190c2dc883281cf001404787d703ca07b40688ba9227a06343c980130732039c3a087551f5e2eec669878b02562e744ca82fd01fe22b45e4841b0c861d7c56185e311d2271207fc005011e1f5c89e80e70e822eec00981eb1622075c0c6888316b20b3c3f18bb316561d74370870281cf001404787d703ae07ac0f6913d0026063406880e716b21e4c4568b11059e03fc808816300de139427786bf0db605445dd87e317662cac3ae870282a320fc38d40ff800a06343c9913d0026034407388ad108632ca073c08f0fae001489e80d1002607b48088a27173a214c1cc81eb162207945d488831792190c0738cb3082a0ebc20d883705fa28040b68d4f00de13bc27286bf0e361b6c3ad8bb31aba251c59540e7800a023c3eb80d11752)))) (q (q (ReplayFast.packedGroup 6 0x56637381588c970cbc4a246418c9227e214ac87b052918ee09b8b3080934d14024413f827e2f2a31ac82b1c790b562b382d4871716441c5430390ca0c0a0dcc867037108e643d82388c5f21c492f46238d96188a1fbc59307ed0fbe37283ee8c5b219c64941f78b461a0a0cdc14314dd05362c881f6818701940cd40818186020209ec13d0101050e0a18080817302e404040bd817a020205dc0bb010105260a48080815b02b404040a18142020200bc0170299005600a814c81eb005407a4609962622245b745fd95ee2c4c8698b6e859b045c00241b78bfa456208bc741036e2d6c39c8027178e32b408b8bc3176a1b7402282cd0b0616c42d58af717560ccc3f989e317ca16ee3f085ec859b045c0db8027008a3c443a187410e721c9453984550fc22dbc5e38cad17862ed436e85bb114e0b345d585ed08d735fc68642cd8c563f4c0b282cc836f045c7888005036e16ac4a841b7822e001439c8741004e048c5e18bb51e221d0c392860917562f1c36e862d14e6110422a8b6f0a5e34342d189d71b86334424687f308d6010419081b71af118b65d58bc70dba160c2d885ad08d62dbc7c189ea8c131ce43a087e10b75048e3f090e6822f1d040138bc70c12045c00287390e8232b478887430c5642d467041178c121d045c88027178e045c57b8597176a3c440918b2d065a036c1fb862d16dd048e3a0873917862ed40228b9f004e2e443a18f11022e048c4f18be515e21f8c5e5462d800a18ac380412397222f1c57b85970dba3b1c89287b102462d6a304c7411722009c5e3811715ee011439c8bc3176a1b748918bab0c0618b45ad86091d8d18b63a080450c062eac39c802722462e445e3811715ee165c5e18bb51e221d0c235860993c62f9423985ed1caa181e3f18b2c88d72f1c36e91250f62048e0658e50822f1d0439c8bc3004e2f1c5da86dd008a2e7c788860722462eac3018f370c5a18bc0db9125022e1fcc1958608822f2e445da8ad5149e278c2398daf18be00ac919846b019e30a44f68d9b13d6329c36e80c70b8a115408b9057024615945898041064217ec11f82270f361a2a317c62d0e82009c5e386071e6e0114301873922462f0c5da86dd1e222d6c19387f313c611cc91980050b8a22ba316c741165a181c01387390e8218b43928f11008a448c5d587e317862f1c5da86dd0b7617b450180051abe031c50e8f7a8c5b1d040138bc70c0e3cdc39c9123172201145cf8bb517863c440db8341000a031c3f18bcb0b761a6409f80cf0b8a048a303c7450c0e3c4230cc7e321cd18264178b128c0f001406390ce81c319540708da28c0b2e6c5cf88571741180e5cf8bab0c7e2e422f6cbe313e517965cd8ba1172e2d8c63a8b848b9f2f0c5e58bb5173e2dbc57b8b910b9b1654626444b88962bca134c65304d1161682c84651b0515ae5518bca887f2eac5ad81ab15ed0fe68aa8b5a85ab362c936856f141e036c57240c18c56030209bca8315c62bfc1948b18804f1f6c01340b183ca0752013c7df0e8602c47108f11004e16141bb402781620b543a18e210ad61f7478880270b9a097c38b83f9032a04dc040843f1806032c002443f8d7a1ae421f847b0f6e00122e6c74301623884788837b0b0b058c67080048ad709840f28e0f23162c9216acf11055f210400240b19e2202c4031816d242e0bf435e87ff01df29cc00240b19e221d0c05887690d7a416c00240e5885a0abc21340b1a06e1f7c3ee8f1106420d4c1a687ff0ffa02c44a8800481631d0439c9121190a147c5ea8d67230a280449e906101de177463a87d905aa1edc96340459e2202c402280e514d2135406586bd1fce157a022c0b10ad61f943a080651e221ce40228bc317962ed409f85cd00090116058856b0fca1ce40068f110faa01122b5c0650e821ce4058913f001a3c44392856b0faa16122e6c45509a916e636e8b0a8b0b01945d98bc117922d0c5d48b2b0ec22fe45018d5f0fb22dfc26a84551efe2db2022c065176601145e08bc917522e3c26a845518ea2db22b5c741165a00143a0800d168a2f1c0588bab00ca2f2c39c8bc3227e3c4439284d508aa2dbc374852f1be60c5e2dd8bb4827f1d845d58b9116de34846dd40b18e8a0034002856b0b0a154c475884700ca3c443a184d501961af405880811e2e0c043f38161062e4a4c2fb40b18196019409f876901620c643f3459d827e02022cccf170e260bf22c2c745108e1d0c33085f30f161612103c1df040d16167e980048ad7131c22783548aa73c4417880cb1341003678881410e8a154c38b85f90e8a3c440a087431c4245440328d93001e23d4006908f1b7e40fc1a687e68aa737dc871400d80ca00343a18f111c423d24723816d05fa0c5401345518ab6347c77a452d874632fc410816d193d135e26b90aa8a4f3db458742af855e4342225c1890009100631f82a883e31f741ac81bd138e30cc49941898b8e03242b084a10fbe04940c480c906a6171c6798fcd0802079c040844b0afa01ba0c4c1eb03e104960648353009e1e5c09284571f9a4c5417f4125824a0d4c2e38d790312287c87b80f489ef03248f844a19072001224ac9ff106d11be1eb842688933bd42ae855f221a11443c5443980ca0bc481b804f0e8e1e5c2e391ed01923f8221bcba31df62eb220dc6ff06ae344c44f82e70b86) (q (ReplayFast.packedGroup 6 0x2f943ed8ad913861f7c0eb8aa503f6087a4e1c07100e6014c03a805100aa3b2455f8a430fbe33dc55249b18fbe2a92223c4470ab926be434887710ea2b545568a0d1581252642d894491eb21944a2476786fe0e8c9438aac8c8b21b456a887910ee2b0463e8acc8c1b42d4313894888db166c2d185a70b1e2ad4558846d153915f62208f92821b036c086446da4c62ae2224cac10b1a10e63ee8ab8874b165c2c48ab501922a721a8c04922cd0d1e12c837a831b01144758c62818301bc6bb8cd4809300140248767031a0d1c3fa86bf0d82115c0ef81e9018201ba1a3c0490b7e1d9c32282c98df220220c6c18d004e0e920c6c7670df2012432287b6809301241d28767004e24e2024c0050ece0d1c05f8049020b0d6c0648fcd214a0414057c5610afa2ffa024c0490ece0d1c6898b5d017e2f2c5d68af906a21f743ef80af17262cbc21c8d1b0892447c5a34049809202bc024818d017e1d9c1a3835b0abe158427786370afa0bf20c6c0c9015f1d9c1a38d130fba1f7c0c640498ece0d1c236855f05923aec25f80cb00de0d443ef8049015d0b2623683470abe1d9c0658cfd06da3e641649114868f0d1c3b383570c190d1e0028347017e0e943fb8c6c868f2eb400285c715f22d740d5890f176e170c5b8854f1456160c3b38bcb0e5a2e842368347074a1f7c5978d1b14322d1c4d38cfd216618f447a434797961d9c37f83470ece00142e185c706a22eb42c1854f14562dc44878af916ba06ac5db872d08722e824d5c66d001d24ce373893293331ce47f147ad8e4a1b02215c8a308551e069158781105e1eb231cc7830a361e0400786c10c721b124caca9114962fd2251c88b10a2128c3c8853b05ca10746bb86b08d671dec38e4639911606d46a280650f6a1ecc3a886b10d66155431c494f8dea42624a6cb9d10d62e524a3c857128b1f6c56c493388ca1dac7e3404980ca02fc3b385c31a262d745d68bcb0dfe2cbc3ee8b9300922be468d8cfd168d02be37f8105009a02ba322c3510ecd0d1e1a38e4888db0194499846d0c8a2f2a499c06511d624cc3b3446d88da01944a2894705e20e9477a804503d23f8a4a3c06522ed2516032880b0ece459a236c80b00ca459c032876705e23bd4310846c92671be4475464b8ab6155444b46458c3e0012275c5ad21ee3d4c2b08a7300960204037847109d50f26796867d0be106de475817b8d7e45f43ac416b8752432a0adc4550752055e2b180cb193e32bc414413b8c8a06da02fc16f02d604ec26380f080bb1bbc3f989ef1196278c5f289eb194e010c66f815700be01741e48835106e05ec3258f6713d6329c02186ef00ba07640ad8bf287931bbc3f989eb194e010c1e583b707923c740ec815b922e061411381c70045055e0ab815b021d17262e485b2925b36548cd491f95e62d5c5948d0317192016076808b08751d9e2508766831b2be45c98b2f16ba2eb47438623031a006c5e544eb89d612723b3c76715f22dc43ee8b15176e1b9c3ef8804921f243c8c3491b8192225a487c0bf22d523d65d68bc522d633a2474c1ab065e043246bc6c5089e0202468c0bd0abd1bb63ef84a116e200145db87dd162a1bb4402812515f11f1e2df87c70182260a402cb930b2a2e4c59780db08ca4b923dfc1b510091ebe38e87210a2e13223c4c7bf0f4d191e4c382f087c70dd41f283e3001d0e961d281bf04522e0c3d783a50b7e1f7c81b89830f120e7c0f692b0874b08a45c18bbf178a2eb43238bcb227e1c9c41c83a511a1191e5d68b83178a084c00e8bb711ae2c5432387dd16e22e4c74388dd8dbe4b6a46bcbb7003a2eb45e282130dc21f745c98e8710724b6c5b848d18fba2e4a45fc0d901aa2fd20c6caf90b22063211cc3b1047100f631f803c917b033c09580f0888716541ff4213a1ca084c3ed84428427439410948b5976a2f0c3ae8bbc912f0bfc0f68ca905f922463ea881716b52226328865511c9221623285951ced0db67a4836d097e1cf430e85f72512052240bc885075337a41d48816910b2214443cc9f01960eac8384885910a3bbc97d48859dde158a40bcde903da205c180487d889e1b1240bcde903da18cc64f855b0d89099e1c4887d1bd2187c40b81ed04cd21f68088ce1193d21c67d18100908f1d948ab482f836a003a40cc32f1d7d1f0e69487bf9afe41623dbc89d0b7e20223d5c3c11c590a9636a82a50da11e9619d8fcc811b023497947358fbe1cd437f81248f47228c173854318211e4629d87908f2f33444b94791911a30ea3c3c6770ce6003a3c2c7cb0a221e423b7c24d13f91d9e3ef812500090f6e1ec83db001d1d7e45190b5084e10940dd82e500dd1d4e28d88508ea306d406844dd8d161a3c26c84dc8d2b225c34a4345837a228c1a247498d8225ec0f681e501810eee1dd819f0819193e3278cf48cb7196c65d473f800a1f7c39f47478dee318a39fcb3d206e2bf458b87dd10722cdc599812515c11cd62e390cc8e5b180438947179b0e3b3a389c63f1b1a3b3a385c8930c5216fc6284703a63a3f8a366c6df10e51a0e08282f08a8f151c044850f192d10ae0de83410855141e283829d11c1002e327800b0d1d1a06788897a8cf716b469143c3917222d447283c317f919e67bc8629018e320464f8983091e02f2337c5c10abe320405e433d8e4e1d7c321833d1a19) (ReplayFast.packedGroup 6 0x24410446d956211b434986fd10da21dc3c446fd889239744ab8cd10faa1fcc56a86e90ecd11b610f8aa10b3e16a4236460d83ce2a72066c5c9154a033430683bd155a001437e8ab10b52378454e46fd819a160c10f83451541183610f8aa115b21f8455c858f0b2e1624560846d8c1a2a721a2c6fb1a4503362e48aa508da23e466f8473068a2a7437e8ad9191e1f8455c8a5115821f5456a888101991bf62e48aa5077a1bf4556480b90be215442e87a995821e2656a87679e562b3237ec21f1c0e2a82236c5c9154a087c550846d068a2a740868ab90fc22b641de8e0715590d164f6857d068a27b410f8aa10afa26bc10d8acc827b04f4037457d8892087c55087f30db626b2236c07500e601c402a805100a625b437e8ad90fc22ae4764810d153a11b42be472d958218fc74a457d843e2a840f5857c88db1c942248095012e0d142368acd0dba24243d4446d8e9611b21a2c21f154226bc566874b15aa21ac4368ac1068a2ab2086c5c9154a1124048809302191bf66cd85c9154a1fa40498097077a2ab437e8ac110be1a448e4863d0c8617ec55e88eb0be605042f8872d243e28ea396c5f10be6050410f8aa11fc630dc0f4927c8dfb172455283bd0d272ab41cdc39b08d915f610f8aa10d821b1436d86fb0af91a362e090cf018e260a1cdc89b07260e6c00488228c8f024c04b86930d1a217c31f8c8e8b93172410f8aa1000a07ac27b462d8c7e192464745c9843e2a843f285c9083f0ce420f45c9953a2ac42e48449043e2a84048807500e601c402a809300a2014c76486e3257625bc476810f016628722e4c62d153a165c2e4462d843e2a843f28ab90b1e1624560860d83ce2ad2224c449158218345568327154a18b42c785c88c5b18b45668321043e43fc550462d8c1a2ab41938aa50c5a1722243c6dd0ec2121c50188348c5b18b43068aad08922b0443c8321043e2a8404980970c921a444d484870dd2107c558462d8c1a2ab41938aa50fc62b62306c7d515aa0c841d182fb043e07ac55044879abe121c7c04449843e2a842248a9d06662ab400287d5010a189c56a875502a515a63718ac4890f1d845624449843e2a841d2c00503cf032467981e7219d087e10f8ad1090e0cac1988335154a2ab454e8569157211242c185890b26163c1d28ab515622b0430687a4889315a455c821f15a2121c1988aad0892024c04b86471582217c32486911352357c3eb862d156a1f545668c9b15a9191e10f8ad1090e0cd454e87d7156a1f542698ad48c5b1124038807300a601d402880551d92087c56886e5012a025c3b087a68ad3087c568848706561f945524487843e2b442b4848708d915a6224807100e6014c03a805100aa3b2410f8ad10dca02540488acd10ba1d847c089d713a6000c6a78cd117ca089c3f981fb154a425436885690b931f9455c4487890e31f45604487889201c4039805300ea014402a8ec9043e2b44372885f090e329c4f587f3000a160c2d183a91e01121e224821f15a2217c038807300a601d402880551d921b9404a8091044e3bc40fd81d7154a11f455684870ece0e644a98aa917ca0edc3168c65157a2664564448780e201cc029807500a2015476480950122087c56886e5044e07ec5528ef103ae112442f809305f60c0419d80b3153a169c67187f288fb0e8c89c444995b21124566847d15aa21fc139447d843e1f545684449843e2b44224846d8faa2b52224cad9045a2b645608449155a220c10f8ad110ea01c4039805300ea014402a8ec90dca025404b847d074611b42fd882123921c945094449843e2b44560887500e201cc029807500a2015476486e5012a02441988487044e11242e44487843e2b44198807100e6014c03a805100aa3b243728097194e000c4ac89d70ece375c00287250752209a224c21f15a20cc45608875101601c4039805300ea014402a8ec90dca02540488097044e3bc40fa81d7004624644e484490ece25646af87a718f6375a224cac1043e2b44198887500e201cc029807500a2015476486e5012e023c17d8a4306761d7454e84050b4e242210fc005043e2b542248ac10e16087c56a84491582224c3238abd00e201cc029807500a2015476480bf159a1f6c56c87610dc2025404b8aad11ea1e2421c4449843e2b5405f8acd090e1124647448789422ac4038807300a601d402880551d92087c56a80bf159a08542438a9d13ee10e2243c7df02491126431807100e6014c03a805100aa3b2410f8ad5017e2b343b086e11f02275c6a78d5d1361087e25087dd1572087c566894700e201cc029807500a2015476486e101262ac42438ac1089231d43968c8e890f01c4039805300ea014402a8ec908ca025404880970fb62b643b08f810f12275c55e8dc305e24bcc22084868b9307ec552444988922ac2111c7610f11087e10f8aad042a1f7c55285c91562013c111858308921f740f88ab90b2a2a72111c07100e6014c03a805100aa3b2410f8aad0fbe2a942e48ab103f601c4039805300ea014402a8ec90dce025404880970fb61f7456c8ab9235e24cc4b78ac900b62afc0eb82228b93024c04b86fd0b924d143ee87db15822a7455c8ad90c9221641c5421f843e0c8c4d8421f9292087c72e87df154a0ef44a2421f929201c4039805300ea014402a8ec9012a02444ab89530006))) (q (q (ReplayFast.packedGroup 6 0x87e0498a9100662a3444c80cc82730d244bc80958dea07ac1d08c38806b00cc0498a910db61b7437186e5151a29c453181eb069225e485a874d1c8100ce0498a91012a2a5401986db0dba1b8c3728a8d14e2298c3a581eb1e060012019ca6d01262a4409c8a67064e00d40198037136e1b520c6c3a9000904e602c87e514f102560498094820f311467d409380b21f7453c405980b22a643ed8a91019a024c3718a710dba2a3402c8a9910fe1e6204bcf0303d237a202cc09300b229f401a8033006e194c2ba898f18463364544809715221b743718a8d14e2041639c8dad0009025e02c8a7d006600dc3298575131e308c01a8cd91512024c01380050e8e29c449c86e714c5024e02c8a7d006a00cc01b80931522025c7e48574812f194c3ed804880b3016454880971502163c60b80591522025c540858f00ca2a6401b80330c9215cc01a898f1846336454486e314e2063400240cd8faa2a5204bc0591522025c54a80cd020a29c42c98c16820b016454887d71ed629d2079c8e70ad9033636e84af1519025e02c80958faa2a4202cc0651532025401a8031006e0bc402c85bf25e618542208097151a1d8490c8a5f019a1b5c4dc896d116e29c42ca8488819b1b7c45b8a70812f0bc430a921905e21f7c53387b7064226840598567006a00c40198a5f012e39945384097913a0bc430a89a10b7e150c7dc8a7f02ca08c47d4405985e2019454c8035006e2a0404b898f1326230c6118943140233645448059151a02fc54a885900ae0ebc06687df14cd03360328a99006a00cc569836d0e7d016601a803700b1025e0328a991502192401980370ae9025604a8a910db600d401b86f10dee2a3404b8a811252033204bc09515221bdc53886f1151a1be436d8035006600dc3ed86ed0ec21b5c4dc88e7012e29d461a8a7d0ca615d2066ca710b1a3a5a04bc5670b0e1e3204ac6db012700d401980371f96162453a859714be164c53880918b0611545f540778b3a03c203ad1df16c2167c5b940738db61afa038c26104b2050c09c84bd00dd015644c8e930009014e4008b90803f014400f8031126101460668ad100ee2af4178809500a23dac558405180ee2af40668ad105e202549798441134202cc08283a5157201c4039805300ea014402a8ec90122024c04b84650b2a12144b788ed020e036c4d84095819a2b4403b8abd05e210e456a8c8f020a0e9455c80f300e201cc029807500a20154764821f15422b0431685911d2a268c5f289fd0eb61d84566841b08922ab203bc105074a2ae407980cd15a2024c04b8077158218b41c589b080ef03345688077019a2b443ed8ad9012a087c5508223156a0d6c63b8acc86b703341dc8ad0812b0334568821f15421b6c37f80948447033456889b1020a0e9455c858b019a2b443ed8ad901e6036c1ff83bd0b662ab2082ca9d000a0334568894508da033456885c7043e2a8421c835b04462b3444e8104844701c4039805300ea014402a8ec9019a088c568435b88da033456885c7043e2a841ad88091a3a1b6c04ac095159911b60668ad1043e2a843418abc88730334568821f154210e455e846d0d062a72236c3a5157203345688439157a00144c38893158247ec5568c8f08931b2c4d84439800a033456880bf159a0ee6038807300a601d402880551d920ee456c8223812a1b7c41c8ab0812b0e9455c80f300e201cc029807500a201547648095012e088a1d2c0cd0fba2b42079c0cd15a210e4038807300a601d402880551d92033456883a515aa02fc56688f5155a0ee456c88631582087c5508ca315621b7c3b091fb157a03cc3858ab4877303343ed8ad0874b033456883a5158221644a243a5819a2b4410f8aa112922ab44a38acd0dfe0d5c3db800487371bec6318004872716b445743458c4e3e42135c5c10cf1043637d8be0819b0334554810d07362ac41358ad9068a2ab400287d515aa220c0ad43458b922a941d88345072509ae0668aa9021a0e6c55885c90fd220ac13587e6873701c4039805300ea014402a8ec90b922a9410f8aa107362ae43f08ad9078e121c56687d50bd22b521cdc07100e6014c03a805100aa3b2437185c9154a1fa410f8aa10122025c2b384650b261f9c245882b12ca323c2398ecf1be22b041d28a9c821b04343228aac821b26bc1dc8acc819b03341d7810d07362ab41eb8ad910161124566848715891126066810d075e0e6c55683b98faa336c56a439b88920e6c72e839312ae15a4558439b90f221b443b87a88727112472e89570afa2ae4135c0050b5a09aa086c0050b06043456085a304d62ac2086c583043e2a841358ab10b521832066c0cd021a11b41a2c58304d7087c550834500090436236839b10a60434566886910ee2b541c98aac821b202c56c87e11572214c08689a704d62b547958f19158217ec323426b90162b6410f8aa110da21ac5568ac104d61e8c42480090f0104362e4821f154223f408683b915390e6e236821f15420e6c55c80050b5a0d121cdc5c908921fa404a80930ace15f43f38957134e20ac2068c8f155a0e6c396457d91fa3344086857d153911b62248ab108da2b042d18693155a21e472e89570ad333442b487f28d2711b45608ab10b461f5456a839310a622644418acd15b22b142248095012e1b8c3f989eb0ec236da1c9c39300ce) (ReplayFast.packedGroup 6 0x232c5018d5f1a9e1f6c013890f003a012441c876104f21b7c68683a918b21c945748827064a0dfc2d74279837e2d8213bc5c706a6394c7e7881b130907c601c801d0fba2d345a78b531d9e29445a48ae30b8625dc1a9898483b3001444a8cbf0c6237a464487571041009e0138004835b09dc0ec41378816030a03ec1fb06460c0a013c4390b7e009c7bc88930c5220ec1d3881e804f40dc01387db2242007402487dd00fa2e245c68b4d160a1d841de83230cfd01f60d6813680a720e462187db0072007402487dd00a601f42c74137804e1f6c8908039107216fc00e80490fbe25440928897130604dc03682ed03da113c20d8f3305f6020428f828301621ebc0f78213089906b641c8c43004e1f6c89080390b7e007402487dd0ff21ff44a893290d02014c1098279059201f60fd8504804f0d340134053960a16345838b0b161e2b742e68b00804f009c10985bf1142202436d87db00721c2c00e80490fba1f7c41c86f9009e07c4029807d04f206b45808b0f160a2c1c2e68adc84f32d9c5c48b9715de036c2ca8698835b1f743ed801d00721c2c2df88a110121b6c41c86f90fbe0124013804f03e2014c03e859f14461adc176898280fb012430282ef00fa1632029c053231d009e2df88a110121b6c3858039003a1f6c02487dd0fbe09e410a80270c0a0bbc0fd8839009e07c403e8b9100a60c5c5b78ff115ee16542a4407d83f601249a588570ca6112c5b591470b2a442c4168548804f09e410a87db007222842df801d00921f743ef8839004e013c0f8859f16ce2e245cb807d15de036c2ca8a21035a1a64461873f0eb6280451f87c68b3f20e440486db007200743ed80490fba07ec2c78505171a2d8457487610652010c369801d0fb601244dd8c2300b6250c5018225044e03e441a81d705821cfc1d786c5084a115c83345058ca63f445b18b9b15d637c43b085048b1f20e400e87db00921f741648761171a112c5b5914701b60ca4021859511fe225c47c8bd0859307ec84542798e1616fc01c801d0fb601243ee87df05922c3c582858d160e2c2c13c8af1140220e4461804f160222140f88adc859316fc45082c88b1b2c3c42b8b128b172c4c42c8b0880bb20e45b2405180a22652018c03100a201722c4c03100a222222bec03100a222fa2bdc03100a2408a26ec03100a213722bac03100a2211a1e1c03100a20f0a283c0510062141a2b9c0510f1d118e018805108c50566018805102b115a60188051121902de0188051016d0a56018829485a300c402882d083b300c40ec455380a200c432f431380a200c418944af806201446044487806201443b8448580a2279a237c0310af511b60188e7c889300c445c440b806222c21e4c03100a22fca1d2c03100a223921c5c051006223821adc03100a233b203cc03100a201e2030c05100c1063e02888d882bf014460740c380a22352046c05117ed00e63ee80c30fb61f7c1c5835b13424bcc2df83a5221a343c0a3808d00720a44147828506ea30d464085b3015a063c0ea408d8fba030c1c592f306b60e9488685bf134202340af8c811306123c05643a587161f740618553186a1d221c5c7dd01860e941e4840b05220a1414782fb06021ff41a6917d089e0e2a205c31107930e943ee80c31dea102c1e485f7221a139c5dc43c98fba030c77a80390ff61ffc78b841b09aa158c61b80ad0792399c2f8441b88ae1af43b4440b8fba030c7f181e508163fdc886844f0b3a25ea205cd990d7d0e963ee80c3008a3f8c1d28ef5251200a41e484bf00de032c0f280770b3a24bc40343a5808a0c460f68fe2837f2d243658ae4803b1f743ef83a5165a102c0df80c3003a261c3fa8904837f1f6c02487df074a2cb405f8b29037e0c444318a0d164506fe3ef83a5165a106c0df8b2288371f7c59087dd163e0e9459680bf0fb60124329840b1ce228044618f3f1d9e128458d440b8fbe0e9400d8b2c86af106c689835705ce1dfc2e18802874b1f7c3ee844908162c8c1d28b29000a1f6c0248b1f1e7e20e458d858d08da2c9c013846f22c61df4590871b2182180425390c5131511be3ef846d164e009c1d28b291cc2001441c8b1b0de2112459187dd163e3cfc3ed80491d8211bc81b83ff267e032c310884122961fdc2af446f8b1a2c8451290c10eb61dba236c7df08922c8c3ee8b1f000a20e458d8f3f0fb601243b58c210dce40dc57d44498fbe0e945948005087316fc4a883ff8de20ee6492897a874b00143ef87dd163e3cfc3ed804910ae20e458d8c75164616fc81b8951024a260c56f81ed0b9a2c841ad89a125e630d47f18c810d0216cc14882850717020468787db0fbe2c948c5837486db1b9c62c435b8c2a030a178c38d129509fe0fd8b1284e735dc7e9422384461f6c487423187323edc0fe422390a6183c13991f6843f3b9c589415b871a4aa20abc2ab04fd041e1c6846e8127041c1cf8092820f00142e280c9220a11442b040cd8032355a049d06500090166216828b05d500de33489aa806b1ba46864033934a1a2a018ca85012600cc02c8a79006200dc54880050faa2a541d4815b21f629c452f86e30b5233ec4dc896d091211040ab403381262a4401980351136033201aca81006a024c548805914f21f5c53a85ad116e0ea40664035843e00d40498a9114e2168c74b810712c9)) (q (ReplayFast.packedGroup 6 0x17c400687d50fd2001431e8089015e3f8c0f58b1300ee02fc0658028817f1fa40329167000a1f542af85630b06115422b8b6f00de39e46958b5b106e0cc4364407783ca001417b82f30abe158c22a8457089e01bc2ce807702e215e408a869f0bad02be3f48069005102260578004801b1fa403291670faa00141d78089017e003442291b9066e39e4014c00511d625ea006c027001a13fc9298029001d02fe00285f1015f0c4477a4089811201943ea8045177a1fa48b380af124a49445e18725075e001484a89ff137e1c4412180bf06ea009c03185f0817f1fa403291670faa01140578925000a21148dc80bf01ce01b41aa40e78eb20a3c8b040bf89e21af48b040af800a01ac06584d50d7a300c05740898fd201948b387d5000a18f4044806b0c42032c26a83fb0d7a02be8eb8844811318f41d787e900ca459c00287d5124a17c42fc861500c6154477a88a522b643dc14582851c160dd4214884481072e442d58baa804b1344012405f8ec213f44198a0113fe353c4df86d10a02396202ec76100ba280c812829b054235f4905405d8ec2357c61187a10532342200cc213003100e63a686c6804f017401384571c41009e01c805f00ba020c88681490282009c1ba825512b9009e18a80268073017c02e8083221a05240f282fa804f00e43c3805f00ba020c886814904b60dd4339800d004d020e77a861d0bd60e5405f405d80be003404180890cc619cc2878515015e017477a861d0bd602fe71486250101017602f80650ac63d1402e80c911d6127c02581dd20921f9a03fc1e500fd02be1ca8ef50ac60be403f4089801a003c04492470aee45442ae83951de90226006800f00be019454d86150ac6020412d808903aa0be41f187e68113082c3f3408380ca14642bf800f08ea25c454d405f80ca003402f844f1cce003c0418a9b1ed63d7c2f784bb07e5020e2bb857f0481017e02f85f11dea113c057405f80be050426089b511d630da02fc00d100e17e41ca9151188100e603287e68033020c5dd400d828e022401c80bf001a3ed41be8ef5100e3cb40cb80190996066c27381d11fc500660a383771f6a12fc24b805f00dd003600c800d18164a2412c8ef48033006401c80bf028e29ba05fc1470332201c05f80af028e066440381951fee30c4227800d091e03c205fc147033217cc403855b015f23ac8be407f91d61b0a02ec1490bed014e5d48b8f236a18fc0328b9c804f003c03f82b5016100760d481a3026a030a00dc005031200143ef80270fb6014c3ee801b17aa02bc01387db00a6006c02e9187003a01245718aef15da0ef44808839037d02be02e80270fb6006c02991870072007402480db015e20e405f86230b2200ac4618a010c8102fe06d8b5116ca0ef422140af972a188c5a7405d804e1f6c00d8053230e00e43ee8e87003a01245c38a59169a0cfc5028d9b00ba2ba4563912d0b4a20e45b0405d803600e401380f7000a3c1c7e780c9015e394a029c0050036014c02e80f706b23c1c08d405d80a601743ee8ae900362e443ed8049004e2e1c42c803914b22e247438b8d00ae12845b0405d8fba014c00d8b9100ba02fc2e1912a817f01743ee8027017e174a02ec89f069a1bc440440578ec231c4766405380a6015c05f803900a62dd400d8cf880af006c01c8b9f004e2e543ed87dd09421792029c01b004e00743ed804900ae017418b800501ce3b54528844b00a61d8479e40e7804e006c3ed913f00721f7474380490fbe262c4618913140239c44c8838d20e901763ed8039003601240138057227e1f7474388331402230c00e80e70b0600140298a510b2a0172029c02700361f6c89f834d02362bbc81b8052823742946f080c9180e3742073c7db0072006c024802700ae44fc3ee8e871066280446180e7000a3f3c06485c71a0a394a073c7db0fba00e40138e870fbe128416a4057869a015c073901e80af227c1a687db0072006c3ee80271d0e01243ef8057024a21645da8b6f1b0a230c500815b107a0ebc8dc86f1071a0ddc4048373084e046c705415b8fb61f7401c80271d0e006c024812510b22ed45b78d85131e308c00e899d02b6162c37381fb0385056e01383570009049600d87db0fba00e40138e87003a01245b28125131e308c81b8ba308ca34542c5412596ca056c5d140578fb600e43ee80271d0e0074024805717462d9409288331402230c0adc88503821cd45764125913e0d343ed80390fba009c743801d00921f7c3ad8437024a230c50089cf106e0e3436c8a3f075e0dcc1bb842702ca1e2c05684bd1cd504965b28ba3110a070457683570249015e02b801b176a1f645bc80bf90820ffa02bc7db00721f740138e87003a012402b88331402230c6c28a5115ca1cd40024057913e0d343ed803900361f740138e87003a01243ad80bf16de0afc300815b131626944ff8a51124e015c572873f075e37841c68427156e3f6a0adc6010fb600e43ee80271d0e244c2f084a7055e39aa05fc89f069a1f6c01c87dd004e3a1c00e80491b0a24044c583af078e244c39f8bfb02b608ac1c6812b12060dd42f381d1050209942538e6a803700143ef80bf03b21f6c3ee8039004e3a1c024890f0c6a280449e801b04ee09e40f88bdb170d09e62ee8b8883e3280446181f1017e24f400d873f0fbe1f7413b891f140e) (ReplayFast.packedGroup 6 0x53c09b41958e0e04cc3ea80a5000a06542c181b6832b065409987d5014a2dbc00281bf14e606a20dfc7d5000a115c0df81c1165a13dc57b85a90f6106fe00289eb037e357c0378f7b0196475a0e0c7d516260cac00284571786262457b80c90602475c601837f16b63dec6ac8b44837f2f0c4f289eb137e357c3888f7b0f42090c85a8288832b00342568707014a1f540998a4f000a288c0df8457089e01bc1368291050a0c0405980c90ab202042fe8af7032a07140588b2d03de034c304840b122a008a0dfc7070266288c3ea80a516de00140d781a9036f16ac2e087b113d6308c90a41a9800a1f5409980a516de06bc5e1819503522cb20d7c5930b522e4487b8af683531f540998b13065602945b7897313d6308c8cd8bb4832b1f545898b6f000a13dc57b85a9066a25cc4f58d5f1ef645840c4c06d130502963ea8133001a129c002845503121c940ca80a50b7a066c36d86b90de61bec5f58bc3176a045c45a8b1315ee012c5de84ab095206a42cb87b113d608fc6af8c23165a3dec6b9916108b619aa0d4c7d5000a16f40cd86fb16261ae422a8beb15ee0cd4379811714462ef445a8bb517861b6c342872508fe2e442b08983023601b414280810ed202c40f7842f136626ec6a789bf1286275c3888f7b0f421e7c14b83370a622cb44be8c1b061e06041c540a5832a06243ea8133000a115400685d9175602940cd86db0d721bcc37d8117177a06a47ab80c90602018c2b241a996262ed45e189eb13c6308c5f2919b0c0e17b20cdcd230009029609987d5175606540c4800508aa00342ec85830b5a17145c88603014a066c20f8b13035210fc0d786eb1786158c0658924835f012c39284550f6227ac4f189ed1abe11cc6cd90fd0d22116c290849f0de63dec08b88b483531f5458987e9000a0cdc73c8f11124a2ef45e186eb0f62278c5f28a1103471f8c8b3419b8faa2bdc5c88005165a0c1c19680db1326239c476894313da0c3c3f986db0ac602cc08586c3043a05fe0f58b12814b00342ec81330faa00142d68603172217142c18bab032a062425385fb09e6155c0318637029e058c0bf9111213639d4052417f8faa2eac002843f05a6269c461830121fa00ac0f28170814b1f540998af717220034002854f22222c4c84d8b2d060e036c4c589931186239c48988ed1286269c4f685e3061a3e7c187868b0fe605fc10e84f902160f240528f5c832b06243ea8133000a11543f4800d0bb21fac3f781950ac615842fd84f300c616b42de85c5224645d48fb86030c6e1ce48888163177a2c4c48e84ad09562d1484d87d515ee2e445278b2d060e036c4c589931222244c4a185e3061a0c3c097813106c207cc1e14195800a032c49290e723e6448c00285bd0196249478880c915ee348c3808bb5116a1ae437d862722c22c4c59681fb1aba1f844dd900f17210626099800508aa1fa40c48195032e06660658a4100dd065e00284550ac216f46d69122832b01b400284551b5a448c2de8d770ab906263ea8133000a2ed41598b130dca115400684a7031201ac036819503ca13ac5c881970192020457b8c631d3a165c22d84930f62260c4f18bab08e643f20cbc7d500da001415984550bb206540f284eb17222ed458986e50ac615842fd86270b0617145d586030f6227944f1891308e6178c87e802b025605c20cac00508aa1b120c4c133000a115400684a70d8a1f540028bb505662c4c372845503da079403784eb019629cc5c885630b0616f42e2816317561ec44f1847321fa00ac0b8c45b019e056e74e80f0826b0ed40978f2921e504ce00284a700ef00d41d48076824b160c00283a90aba157c22b80cb1e2a41f208dc4711d390456281850112e9039e22d8e9c817f115c27a40af90ea35c42d18132811306ac1999029131101de0028c2b08ae02ba006c077001a129c04480af800a0ea42ae8563019625ec36281ed03ca0be40378081105213d474e87c109221a9c286854a8113003403b800507523bba03fcc65172d01de0068035800a0ea444340298d7a158a006c7d50fd2129c0028b9f00ca00a401a800d21ce34ac49284d512a21af461f400d8faa00143f4803523da2bdc253800d005201dc3808b6f0b5201340228bbd0e4a01948b3807f106a28044ff8a03140e230c66889bf1abe232c388808917861ba43d889890f4207ac475832113d1022612187d5000a1fa48f68af700ee1c045b785a90d0a01145de806522ce1e4c492874f0e9a032c26a895118aa1af40418b4505fe11848548247048a0c048eb832107160dfc5ad8973126a06bc203407f808a2ef403284a700fe001201ac4a7001a00a403b87d5008a2ef43f4806522ce00148b8803500ff494438689250e9a032c26a86bd18060c045a2837f02c20d942fa89110c7a125201ac7e900ca459c8b887d5175601dc0228bbd0e4a001441a8a0113fe280c50388c319a226fc6af88cb0e22090c01a89250e9e1d3406584d518aa157c22a86bd168a160c5b782ff0602475c190837f16b625cc2d78b1312d22bda01ac7e900ca459c8b887d5175600145e1803516de22dc22a92311ea623ac2c185631722456c183856d083e01fc0bd845b0096111404040778faa01145de87250fd201948b380050c2a13cc3108bab22e224945e19251204a280c6af803516de11540db40298112))))) (q (q (q (ReplayFast.packedGroup 6 0x42c81088fb11f207cc054cc0508e602a2018c00702661fa430c87e90266001c2538005030a05dc19b8e7900de115c01841778fd204cc0bb8006832b00140508562830b01b40f6916102ef1f8c695409d87da027208bc1330fd2045c19c8e490dea186208bc7e902661f540f587ed0d0a02945b7800d000a2cb405b8d7703ce2bdc0bb802108ae01bc04280cb16b60c047e98c0306fe2e445a2811718ba0ec449d85df1d8505de3ea87e9000a2f0c8f980850692115c7478135177a2ed406d81011b2a33ba05bc06900da07ac4298005010a079c8f9804d0dea2494171848f047640643e540078d0a04cc3ea80a516de1fa40068005000e07ac05b8457089e02145ad81e715ee01342d483330fe627944f589e31222308c5f28c0508e606140418b9112a2260c0bb8a1d0602300c9808b2d06fe2d1483183b103de0d9c11d85df0fc21bd4738916682ef09b409987d5000a02145ad81eb149e003404081c502ee2cb40ca819d016249bc1218257168a2ef41d884ad095212bc1b5419d800a07bc1178bb51c361a0445a86d2832b3ccc920906303de49820c2c1330faa00140428b5b15ee0ccc052804d03d6045c05980cb010201bc0e280a902ef412419c814f84124982054c56702661f540528b6f15ee16a4527800d165a0c1c06d85df1f3e117405484490b11045e0f58a1d18062cb46818b44816f001c0f586c502661f54253800700422f0c5da8005014a2dbc0d781eb0d0a00342ec8117177a12ac05b8135020226e461188e713d61fcc1908be90faa2dbc5da84650ace2bdc2e78df10c0d04d63ea80050106157205bc7d50042001408b88b5177a2f0c5da81af03d61a142798d7700c6429c1428b2d016e032457b832d131227ac6118c0d23b207bc22d80b1036d02de3ea8bb503d6293c88881bf18062d6c1688b44804307ac37a86c2800f129c00280070042028405b874f038102de0028563148235da018c74d0c4e00c2050c0050196249436281ed1aee01bc018c54109e9008600387d502662c4c0528b6f0fd2129c002844108ae113c05b8021016603242ad80cb0ab2020457b87b1124a01bc4bd8043066a27ac4f189ed12d62f9466f8bb51dba3cbc0878ff10a4206743f087e50d6a459c54781e12265008600380b70fd204cc3ea800508ae11043c980a5009e2c4c3428b6f149e003409a8af70f62010c19a89eb13c627b44f78ca712d611cc4658edd1e5e133c27c853512fa25fc4c088f10042300c8eb8b4516b60284136815f00622ed48b387e11fe10286527800504e601bc5c8814f192a01841c583b304f500863ea8005089e115c5898b6f0a9e075c0f681e50c120614139806f01420a645c8814f004245b41c54135800a170409a81ed219d04d63ea8b13000a13dc601830123ae2cb47d38b4506fe2d6c4b983b113c627bc60288cb1a02409c20440b782661f54002845716261a140528b6f0b061fc42d48af7214a246c064833b069635dc5968b5b03da300c1808bb5168a0dfc7229143076228b449d893d0a020b0c488895706ce02dc20440078faa04cc58980a516de129c0028bc3000e1d6c0ca81c308ae04d42c185a915ee429448d80c909ee0d2c6bb8c0306022cb45ad8291168a0dfc14182cf0e3e296c3868bbc826b1fa409987d5000a070c22b8441094e02945b78b131786001c0ca8503001a04d406480cb0f6205dc0d441358faa001417f8c0323ae0c041908b4516b60dfc4b98135059e27ac4f78ca712d6232c7f490f3165a0ecc27b83a515ee06c40218f2f040a1b3c69a41c3894e04cc3ea80a516de2c4c5e18007032a00140d781c312e61ec41908be883871fa43ea8133014a129c5b78b131786001c0ca83f1000a06bc00689eb13c627b4653896b180a11cc66f817705fe070c0e3c5c10ac1070e0998685037e0c8400287d5014a2dbc0d7850317862c4c0068af700863d9c0128185044e071c64a83c9122e008c13681c19aee158a0dfc7d5000a020c2b0402582661f540528b6f00860c8428180050a9e1e6c167848d091622442188025066e2584596838b1e26406a0bbc9ed19be27ac4b58ca70a062f0c5898b6f149e153c05980c9019617f457b8f1100860cd45de8f67021e12a4928875d02ee1f841e483a51722258c0d880db1c5e1e6c10241958faa00140eb81ed03ca35dc90c8af70b52010c19a898913d6329c4b581850f3606fa003c1330faa2f0c58980a516de129c0028007032a075c0f681e51aee486457b85a900860cd44c489eb194e25ac0c2879d037f1234245844108b6158c0dbce9d010106a6382897a832b1fa405287251f1104de61189eb1311001e3ea8133014a001409b8bbd000e06543628ee31e2235dc82d41958faa2dbc3f481950e8a1c1499f41958faa001422b8b1300de032c17f827323ae0c845c88f7b0b261e5c4eb400782661f5409b8bbd17862c4c0528b6f149e129c00281d703da07946bb921915ee16a430487b113d6357c4b58f7b0f421e7c1658521099e13e40ca844108ae113c79790b500de02040508435029e426c00381f316590656002856301963c4427a806e826f04cc3ea8bc316261a140528b6f149e003400284ad095612a40ca81d703da07946bb921915ee16a430487b113ca27ac4df8d5f0e221e843328297039604dc2ae8563010602cc2be85fc826f115c227806f0142) (q (ReplayFast.packedGroup 6 0x3f8a013c00700ca2f2447580051766009425385f10c7a009c75d81930b06158c22a8b6d037e2eec3b58c7f02a106fe0228702804f17c47df8681004d048613d8121014506c6040855e830b2b3c0784169895e0d9a012c133004901de03b8004804b1b6c0b481350036001c5888185000e006c58886db000a00940658c63124a31a45e04025800e006c00280250db6066c2e28af50b7a16b40298b8f0b0611540b48563036207b40f28ef502e21afa0dbc9a7134a230c489856f117a178a0b8c5fb000e2ea4253800500c613cc84d863716b231bc0b181ab0d1e269c461856d02e215ba0d8c00508aa158c781818180c60c020b4c6db000a05a40d68181035f17140cd41ad81920d3c0f582fe8303001c00d8b6d1f2e2c420b4c00700362cac57a8169162206040c2cf9716d9060619480070db600140cd85ad0b7a160c5c7805301b634bc4c989431e4a0c3a0b4c6db000a07ac45d801b000e2bd4026800700362db401281eb16561b6c0028bb3047a1b7c190834917822d6401c80a918062d0c1d883f5171e045c63780b704e5045e0038b2b16da2ecc11e832106922d6400281eb178200e40548c0316860ec41fa8b8f014a2ea408b85fb1fa5045e003823d06922d6400281eb178200e40548c0316862cac1d8832102d23a04160823b03de0c2c08b893a82d32d0c1a48b5912aa27d45598725043502960038b59000a2f0401c80a918062d0c5958685035602945578955022f27d43d68ab2815300140658c388073115c01c40a596b23a1440880651332459c88d895b17750236300803c806334b46a98402804b001c006c01b178d001e3ea8133014a2dbc00386e31769001e3ea813302d22c4c01280b3001a001c5d5803115ee045c59680a516de168c054832d0fe6278c2398a51172227b466f8be50bb22ed40c080d70119060657b8bab021210fc09c85ba811b1f540998117165a00c457b832d014a2dbc0038bab0b4602a43f989eb1846278c602817f004a293c253800501a6023404485030da105fe1538b3e811b1f540998117165a00c457b80d3004a02945b780071756168c054832d0fe6278c5f289eb184625ac527800d094e001403c89d101121b543688309011a326425684331a861de2044c45b011105a601280b302661f540528b6f000e2eac2d180a9022e2cb40188af7065a1fcc4f18c0513d6308c6538a4f094e001402190d301ae034c5da8d151836116c17a80899d3a118c0e28080804b04cc3ea8007175600c457b8117165a02945b780a902d205fc0448b13004a2ed2044c7d5000a07ac1a48b5b087a17ec2b1845718062d1418083b106fe0222012c1330faa02945b780071756168c0548117165a00c457b832d0fe627b466f89e3180a27ac611896b194e1fa410a804303f6306c6ae835d1b021824187822703020bd401283fd035905fe09987d5001a001c5d5803115ee045c59680a516de168c054832d0fe6278c2398a51172217643f08be282d304cc3ea803115ee045c59680a501520bfc0eb81eb043e1822090c8f3031d00c63ea8133022e2cb400280c900620c84195817f05fd00c6003800d0bb204cc3ea80a50242180c5c88005019202a45b78bab0b46129c3f989e513c6244c239802b21fa05a4067845b11223a741a58e79218600c407885630256119a0b4c1330faa02945b780071756168c05487f313c611cc5f2800d0bb2048408b8b2d0fd234b48b381852465048600280c9206216c487d8457089e225c31b834f242e05a402781e5007604820c2c7d50bb21f843014117815204cc3ea80a516de001c5d585a3001a1764002811716b606145e181af019206a450e8603252e2c4a0d7cb5b1756168c57b843f06661fcc4f68d9b1556176c0fb41858fc606120d4c0c9067616c444b419d96de2eac2d185d90c0648ca0c2c1330faa02945b780071756168c054800d022e2d6c0bc8b1306621fcc4f184730bb22f8c3f2923282f31bd409ac3391c91045e3f487d516de2eac2d185d9000a0ff419b8e790246115c08b909b071a2d1444b85630bf61f8c8b38be3026a05de3f285d6826b2dbc5da88e3000a03dc87b8b91246621cc389890113161ddc0bc89131d1611ba091c9db22c1045e3ea8bab16de176408b87e30faa001406485d90fca173a08bc7d5000a032419b8e79124a086c5da8f5713c61f8c3f2847317c636145c840a9800e04cc3f491750fc6001c3f481330faa02945b78bab0b4600342ec8b2d23ee45d48918b6f0fc22e443018bb5027209fc1544031800a115c85a8d1f00dd001e09987d5014a2dbc3f48005000e1fb43f78117162600c4596812308ae113c09a80b30192032c0408af700de071402180a917221f8469590b502ed02a63ea813315ee2cb406d80a9021505de3f487d503ca459c87382e5124a3d341498bbd04aa2ed41f78b44826b04d40028457165a2c4c5b78fd3172205dc85a906515ee2d545da4177826a00147e9921907f104d600284570ab635dc0f68c0323ae34ac3f08c9c8247045c3f787ed0d0a1f5409987e9094e04d40bb8b91037e0284091417782661f540028b2d162602945b78185016603240bb8af6815323ec05488f8830b1fa40028d7703da189c2b08dc90b82475c1ae41358faa04cc08b8b130fde1fb40998685026a1f5459680a516de001490c856315ee02cc0bbc04301b6) (ReplayFast.packedGroup 6 0x13c0378a4906761e940b3811e80c7018c00281e503da011401084a70ac615740288081071e1afa031c00503ca011401080071766009425386b90d7a158c2ae87e50fc6032c0408583171e014c5e48681124a3a748728aca808b00840038027173a2ecc01284a7000a01140f58701243200ac2ae80a10b56018c5c7402b83d62c4457a8b6d008600aa050c0050e0206547a84063800e0084002804524322bd43808b6d094e01dc0138b9d17661af40ca87e317822f2487385cc808b00840028701000a13dc2538077000e011450e83392092032c3f2806317763a3c78784571895018e0038b6d004e2e745d98025171e263423280ab034501160038b6d00422ecc01284a7000a2c4402281c10d8a1b0c5dd8705014224943dd87b90aca0c047e981670d621f8c2c18b8f0c7a46845e44045800e2db400284f715ea010c0138b9d17660094015c44116da1f8c3f28bc9171e2634860846515b500862538077004e001402280210056485c0df862700c61b143618925214e1c12031c007004200ac90b8005004e129c03b8045037e189c0918b591aee3b8c5ce8bb3004a039c2de8b1103361bcc36287e3178247cc39287e5179242743e18b8e8057008402284a700ee001c0138b9d1766009400281ed03ca35dc5d4802b16da01442b0858302ee16c43d28b8f00a6018c7678c7f11861d6c50087e30e362f248ba8e11177501460028007004e2e745d98025094e03240658081150e01bc3f18e9d0fca2f2422d847b171e02ac2ea8bba805700140f281ed1aee07ac0108045000e2ecc01284a709d62e3c029802b0192032c0408a6100de1f8c01f8e9d17922f0422d8772805700140f68d77000e07ac0f2804509d6014c5c7847f17522c4401085fb094e01dc5e38027173a2ecc52580250ac2160c2e2811515ea012c0b8819700a207d40fc80dd0056262c46189f5134e069c345868f099e06ac0d08b590716426c4be80c306fe14cc399881481bb001c5d98025022a009c5ce8a4b094e036406a857d090a12b406e897480a3001c00285610b8a2bd42c181d7004e2e745d98025094e0144067811b1b5e116c74e81b701e21a3c09580fd01f6178c112805b1335046e0028025094e262c4c789131846178c36a812b08b6056a028c007004e2e745d98025094e00ac7e5898f1186116c61189a70da61a2c3ad8521093e1bcc38d890a804301140038027173a2ecc0028b2b00422db40738b1103f601440f681e51aee13ac5d48b8f01de15842e28af506520f72077c007171e009425380050192020457a8a611d3a036c22d8fca80a3001c5d980e7162207ec5ce8025094e001407780c901962bd436283290e4a3c444928bbb12162f0425684ab0eba26cc4dd89bf12861c441878c1b0542035c06d80d300a22e3c0e2811b010103be0c086c481cf1bec5ef4021800e2cac02284a700ee009c5ce8bb3000a11fc073856708ca056458881ad03d62bd46f8898f184600842eb80ef032500860038005004235dc5e09239020304045dd415988ca00145aa8d1515ea26e406488e71d9e071c5d440e788fe001c5958045094e2ecc5258025000a2e3c87b8af501ce0564588832903f6010c0b781c103ae337411280d701a624846228c051a2a35740bf875b08c61c8c12188de83831b1477286c282df129c022847f02de001c00290f715ea2c4403b80271766292c5dd817b03ae06fe90b81938c6e13cc362417b808607ec194802519ba089406b80d3124624846228c051a2a35740bf870d039a118a0b7c17b000905660f583490d8a13cc3b440e7800e01140028b8f21ee2bd423f8b2b0bf6129c03b8bc717662d6419280e700d6189c2798ba902b22eec0b781eb0d8e1bd45e08de313b22aaa0b7c00716562bd45ac8325094e01dc0138b9d17662c440fd803113f6459a0acc007004e2e745d984a7000a1a0438d86c503d62c4438281fb0ef600c45e440e7800e2d64022800521ee2bd459585fb094e01dc5e380e717764bb46bb806f1752032c0ac81eb0d86300c37a8b4317820e1411c4159808a001c0738bbb25da01bc0b78005019643dc1ae82fc81cf001c5ac8045000a43dc57a847f1656129c0738b1106ba05640bdc5ab1aee1584050870522f905660218007176607ec38383250bf6129c03b8bc7004e2e745258025000a2ea431b80690196058c0b782ff218610540eb8b4319ba0e14069815881cf129c03b802703d6039c90b863681cf07ac0038b2b008a001487b8af516b20c9402685fb094e01dc5e380210b5635dc05b8bc10ac21c9c8be86c500c60a1414580e70cea08dc5a181ef07622acc7a3830a81cf00140038bb3004a129c11787e124962f2488d808101ce3052022c007000a115422b844f0ab6192c5b68321008a485c60191d7060201bc5a1837f00c60a0c1368169894e01dc0038027173a2ecc01287af177612b4254815116561f8c3f28bc91a562e3c3b5887282a32d6452583b1026627ec5e48d2b18ca1dac4ff844d122207fc0b4413388ca00141d883f522862bd40d68b10808b00143258321089e001c22a8b6d0ab6115c0138b9d176600940eb81ed03d607946bb806f16222ea40b180f1019e0c6459581fb061e33744a0804311ce2bd4767803b171d009e00288eb0266009c3108ef50c3a07b40228151124a018c2a8817a82a325ec0024045808a))) (q (q (ReplayFast.packedGroup 6 0x42203fc01b173a1f5c5ba80ff00fe2e8400d8b9d0faa08b45cf412596c6006c5ce86e9024905667108457196103fe0cb8181169d01fe03f8197169e006c5ce886103862e5c3b0815913d6278c5f28833184603fc41a415996c6006c5ce86e910c204963ea87f3024a2e7a07fc07f172e1d8407f801b173a070c5b18197169e0f041df86851abe1014292836d0aa503fe0e18b6300362e7403f86e916ea05645908197169e218458381cf143a0ce457580cb172e16a44c48a0b13d603fc6118c87223e2e140eac5ab130501fe5cd8159164201fc0bc8b0680ff2e6c0ac8b21032e2d3c00d8b9d10c2070c5b18b750dde073c575898913c62f940db8197169e006c5ce88611e561a5407f807e839f170419d891a82b3006c5ce87d503862d8c00d8b9d039e1ba40cb8b4f077a0c9c4308b750d0a2e7c7c684d315d626244f18be5204a2e643a0901102b1073e5cd816b18fa2e7a0e6c30105fa07ac66141cb83d62c1a0e4c1ad160d070e00d8b9d0faa070a0d8c4470361071e3eb8b74838700147c6870083831f2c35087cc837f001c48341b78faa2e7a0b8c171173504f62a186f30f9101c612f825900e2003c25c84c3027906ce27684e083470f4c41841a1914614ec2a0800f216a48ac1ef82df246d066e1738e4a80ff01fc5cc419780362e743ea8a0d173d065609c8b0682b330145f2801b173a3fbc0ac4193837a17041a2895e8303006c5ce833106662c1c0f38aea82ff006c2588b9c82f7006c5ce859b0b4e05de5ba906515d505c600d8b9d0dba2e5a0b7cb9f02d7006c3ea8b9c82d3001c2f0416788ae05aa03dc39903fa08c490b816303a201ea0adc3e101d105665758b39065a05d41e383cf0af5054629486890ae610220a5c0070e1d050e2de813f9aee22da005c9ed1b36278c5f2800a82670cdc2a0853b07b61d7a08dc2e72211045e1268e2a81d706cc0758126822b083c10882b9057639fa080c61309d2151a07ec14306ed03ee1ad898081df14c4030898081cf04fc5e140e5839e0832071c9d5137e001c72c40dd808623a206ac007093501de02188cd01aa01da06cc00705b1035647b83a481231fa45e78a6101222f4a05bd19b172d02a68c0853b0a821efc00740a58116021c33e40a196222cac57a89fb16aa2db204bc6a70d520392042c54d08ae0212044c913131501de0d5832f11d2038c08740638b7a0176379819a80a314e462c404599ca0202003c01b000d00c638b8ce680470724011402b91060014014cc4f193e18cc52340278df63d541c98c9f012d00963b087c2804307ec0184007800e2ecc01284a7000a00840158b2b005201145b6921915ea009c58881fb16aa0ca45c78fd30b56032c6408983010207b43f08bc900a201744dd8943183603e41d786ad168501766ae8ebd0eb629145dd4051805200140108007176600ac595921915ea01145b6802716222d545c78fd3019616ac4c181ed04da157422b8c8106520d747ea87691e660dfc14181691685009e003802100562cac014804516da2ecc00281eb004e158c17f8fd308ae0c841a48b8f18062d640998b42804f07ac010800700562cac0148045000a48640268af516da129c03b8bc7004e2e745d980cb00a22e3c2d58c810aba260c0408457016e1f840428bc916b20c9402e81ef06062f0437a811680bb001c5ac826d178e49bc0588b4304ae0e145dd84ad09520542028c005019607ac003921915ea2cac0228b6d1766009423280db0b2a37c47e5898f132607bc611894300a2115c037844f0102021405882550506052c17d4051800a032c00384a7032a1b1478881011781011638080048053001c0158b2b00422ecc002804503d6079458881fb00522db422a8f5301de158a014c00700562cac02281eb16222ecc010800503f6014457a832903ae292c01284a702f6010c5dd8cdd044a035c0698921188a301468a8d5d02fe1d6c04480290e3501460128007000a48c48528b6d0b0616c45c7805305510116003802b165600845d98005008a115422b8b6d00a2032417f91d718060c845ac8b4302663d3c5c74051800a0114003845516da115c2208ba900562cac25380771766009457a8a8700a22e3c06d846516aa35ec588852f17821bd402e4051800a0114003845516da115c01384a700ee2f1c7428ba900562cac5ce8bb3004a014402e8bc11b56018c06586810fc22eec19e8bc880c70c048eb8c0306fe2d6411c8b4280bb001c5d48bc70f2602a417f91d7064247dc0524051800a0114227800708aa2db422b8027094e01dc5e38e85175200ac5958b9d1766009435b87e1179245d4321805717821bd458881fb065223140188bbb16b21c6c8eb90b50f6a032c0408f4d00dd01160138007094e01dc5e38ba900562cac0108b9d1766009400285630192032c57a86c50d8624947888bc11b562eec0228b6d1e8a0cf43f09166808b00147a986fb171e2c444968a508057001c01384a700ee0084022802b00a2001427b8af5178e2e745d98a4b004a158c2ae80cb0b061f9436287e3171e3d140298725124a3c445e49175083e2f045dd90e50d3202ac02e8b11118a036406a81f50909014600284f715ea2f1c7428ba9173a2ecc22a845716da2a1c8b08b5923ee06ac3898f08805701140038027173a2ecc012800503da07ac0f2806308aa115c227802b00a2) (ReplayFast.packedGroup 6 0x49e00d8bba823f006c595411380362f02082c01b114903d600d88a881db006c5b640e98036175a069c01b171d02de00d8af480f7006c3f3407180361c12033c01b1765019600d909f165616845ac40558ef61ce402a888b00ca019c07487530ce206841b740678ef601544458065016e1ce438d813d2586213425191dc80cb0154445877b0e721c6c0b88065220e14ec21d8067263e003c1f592c280cf0154445877b0e7205c4883853b0e3601942a084c910a21d4c34d825301a6001202ac055016e05c412f877b0e721c6c03383eb001e142c421910680cf006c02a80b700f605c43bd873921921c6c03887e100ce3cc436286f30dea013c1bb82f31c420e5c17c84e51fc200ac2e8406780aa05c43bd873921921c6c0388066816f05c43bd873921921c6c038891c80f7001400d81710ef61ce402a90c90e3601c403d87e100ca36b400985d7108602dc033c37709c6388202ac1050ef61ce438d817100ca044c3798ad700ce03b436284e323ba0154074888d1f1e45cc73c806e80ab1dec39c871b00ca05c403380ed0d8a10ec08986f315ae1bd436d80f5020a01543f080910016441c95b88530f62278c23987d50339019e3bd87390e3601940b881130de62b5c07a87e10dea015404882b50fc60aac1b780670faa18ea089c739022503d63bd87390e3605c403280f50de6044e36088051e6103d63bd87390e3605c456b81130ef61ce438d8ad7020a1f840b886f5009e05ec074888d0fc60dbc0ad8f8f22e61f3c0768263083a1b1407a812723ba156408f417b8dea1dec39c871b0fc22b5c02a8171220e21fc3ea82dc820b1f843bd87390e3605c40328515014a10ec9404055820a1dec39c871b15ae01543f0801b16da2ea42538b8f00a62ecc6c2808902ed01560b887390ef621fc02a910682ef006c032800b00a62f1c74285e082e31ce435940f18e3a01c438d40b9817203c20b7c88b0d6105ae5d5843f09ad059e00d88a70201015e431805682a312bc2f3414d90f628e2092c0650015045e0218f64821f029c4c541098ed6035a06fc1d101bd03fe053898b1d9d0376820806e81af190c0538ea0805f13cc01740d38e362fc425e8a7300dd02de2ae8a7709e6139438d40a7922618040b440a38b4a0372047c117005901fe71b806e80931cfc5a1404180922f2201ace230e421c74592851707c500ae73f8e030e72056438d807106ed004e39c871d1b5a1c6c56b91068017002c59c807f016e05ba005c01b173a004c5a7800b06620ccc5838aeb003b07ac6798004801705ac5cf801b173a01fc5ca800b0b36168c2d38b7516c62bac1d4923080170014015816b173e004c5a7801b173a01fc5ca8879003a0edc4158a37006a1fcc1d489e313da27bc0058be51b36232c6d38f39199e3a1c7aa90fb16c62bac0d58011081a054414e83c8805705ac5cf8013169e006c5ce807f172a21e400e83b7105617ec00287d7005600d43f989e313da27bc5f28cdf11961eac6d38f391d0e1a1c87d8409081a2bac1bf838107060a7428388ef126a01040514035806a1b6c0bf8fad160d010600d8b9d00fe2e540098b4f10f23c8c7aa8b9916c64094956401d80362e7400e81b6804f16b47a1401d81fe2ce40138f150eaa13341d5837f1742006c5ce807f172a004c5a78879146e010457585a70666023c00e8108811f006c5ce807f172a004c5a788790fae1fcc5ba86db12f5010607f8b39004e3c5400d8b9d02ce071a00ec3b113ca278c4f78911180a232c680836506ce1024203826f014e0072013cba1103a2e6c00d8b9d00fe2e540098b4f10f2009c5758411160e0cc437580410fae1fcc5ba83a9005501065d0802715d610445838013169e278c602804105c22c82020c01b173a1e940e34027903a2e6c00d8b9d00fe2e540098b4f10f228dc2d38333035605dc58381eb0602412404780b316422e640a683b1170a009c4f589e313da27bc6118c0519be232c6ed8d01021e035c163840d03de034c02082c102e208ec37d8b9716c607fc2318d72804f006c5ce807f172a004c5a788790fae04940138b7482ef004c5a7807f172a006c5ce8cc5076204263f18b2081ff01fc05bc39904ce001203dc77b10fe1cec68c903b073a30bc73540678ef621fc42887cf251e06cc2a24029910600a2015c07f172a006c5ce85a301223d545b1401380362e740db801317320e8c0c68f228027060403f801b002625340338b9e8027004c590802b174205ac5cf8a1b110614b2015c01b173a06dc03d807f172a004c5908b8500362e741d1802b01fe278a015c01b173a1f5c08481768027006c5ce807f00f602445c28b9502d62e7c0098b3900ce00ac74489271402230c6688d2f0fae1fcc5758b7506560722033c07f172a006c5ce887519b62e6a009c16b173e006c5ce807f00f602445c28707172a004c0338e0710a6220c5cd8b071742284419586a480f7006c5ce81b719b602da033c89900ce326c03d40b7830201fc5ca801b173a2e6c43a819502de0e8c0bd80b702de00ae0158ba0816f065c4f589e318462f9476c8b391c0e02dc583419780362e743eb87f316ea0cb41d490fb15d506563f28b208303006c5ce8b9703021b745cd418180362e745cb86e50329042603f8b9500362e742d3816b0fe62e7c19a81cb08f903fe42f8be514a62e5a06bc19f01ae)) (q (ReplayFast.packedGroup 6 0x1cc014872508ae02a485a855908ae03b48eb85c1016e16ac0698555023e1aec07c82e703022d5403340f981b6160c45185110f961f4c4da869b0d5210a421681f703460af419080410092003c0ba8191128209a410640a988ae00a445180730e4a3f64054804102121e4410f80f9001e1aec3c187ca8213228c17282df1aee01bc28d81bb0d5d03e64518791043e07dc007825708522144351836e8153115c03388a301da047c093882b0036042408d81810dce07ec75e89bb1846250c50186c102aa05dc03782930152156c8eb40a99146058c0da81bd016e0ca407c804904a202a400787b3251e1aaa0bbc1bb0c56058e21486af075e22ca0aac8a305ca1f146bb8e6f03761ad208dc8a302361bd4173894f009a1e1415d823a821320ac22b88a30d760424173894f04621e1415e8e2482131aec0eb882b00ce115c22788a3023e049c0c086e703f63af44dd805b02121f2c3c282bd085206ec4bd410985820b94110806f06421662039c02900c60ad4623800c8053049c39281090082019c0aa82b5022600343ae8005005205c40b180ed0fc6047c22a811300ce0acc36280730302075c65a4163821201040aa812700ce044c3ae87e102fe034c02988dc811304940bf80d302ee0224767415580ce0424020812502fe1c9400290f1001a18040aa80d300a605fc0b4899711863b3c0dc415582121f84020403ba1ee113c2d890f7214a13bc14d921702c6079401d415185fa0c040f58194821300140bf81270e4a05540a8800d03960ad4084804900ce006c6d6824d01da1b6c37a82490302034c93a817c849b019c6d680ed02720604373897b1cf20c841268337023d09361e38dd28493019c61086e7033f04e40c0410982a2003415a81cb02aa05fc093872500ce006c084819f01a6294c500893d1bc2381c12a80b7030208bc161811e845f07ec289419f80ce1c9409c8181033e06e66d680ec833f1b9c0cf89b3184626fc5018c65075e001c38a82432001067e6ae817d8fca047a084c06703960034084817e82b7113c35f415187520ab40aa406180c227fc15840618c86001c3b58913137e05a42f38e8b0e2a137c097824704ea09241b1806102be11b40a8883d07922814234850882ab049c165817d00ce05fc0b8822305b228146cd89ff1226244450088c3127a02dc006882b0e4a08bc182819f02aa01241c4815b1b5a03b40dc88272076115c762824d01a506e607682891d9e0b4a0aac00d02aa17ec0b4828882ab05c41db800d044620ac0bf817b0e4a209c40f837f02b60d9c1b287931b5a091c13a80ed02aa1f940e1415583721364291806102aa13720dcc4170372137c030422f82e2047c11780491bba06b40c0422f845e00320bec2cb001a088c415817f024e1c9407b822f07524234024817d02b6019c16b8171076e06ac4ad8c650706281413e8d9b1e1909f63c9817b05a209f403042d182e20edc0bd879305ae01842d782751e4d0b2e40682b50e4a0b2c16880b685b3319470883bd033d0b466d680ed105605c40bf81ad0302019c00d86e71842034c0d4811f03e60a1c6e942cb824e0ad439282cb05ae203c16842d781ee05c4032832f05ab05e40c042d180ce05c40bf81ab04460b444ad42d38fca034a168c17102fe06ac11182d10d1e268c5f28e1100cd0b4641581f30fca014a165c0f71b5a0672164c5ad08aa3d4c2418a73075213ac036829a849b294c1268d8481871cac39480c280c301844e6873684ab0a3c145806f03da0b5c12a88d718050a0e36d828285870cdc73c812308ae15746d687e501d105f62c1817d116e067215fc37b22a2037a141cebd00cd09b6141826d001d01d60488205039e01d215cc88b0ea508e611c8af6856b049c3938112855f1db42594287850e047c1918180854f1e8426c87a68543097c1f140258dc2009206bc85901ad03c686480f0853b01a45b4429b8bb218da00ac5d90029005e2ec8016801717dc00542998be2002a14bc5f3001505260a4800a85231674005428f8c3a002a145c621001505060a0800a828f051c00542898c3e002a142c4bb00150a0e33b800a8503199c005427f8cc6002a13dc661001509e630d800a84ef185c00542718c2a002a137c4c5001509b6339800a84cf12dc0054263898e002a12dc4bf0015038e36f872710de1d7429780e30f3d04064278100804b21940124257941a18e2122c1f11ef50086191802084833d5c006423d8dce21c211cc609001908de0f89068818316f406042318dea0c6a057c6e9015d0006000857c845f0e64133422d864a0eea113c8670c9d087e4478750843b16f43354215a4e60032011c2710045084e3a2933e84233cdc006420fa57a00320c5c18b133d08362fa800a841717e400541ff822605fc0338fd701d902e6089806703021b840ff403b807602e200dc01b1d31073600d81cc80a7006c02940a180360282104c01b2541081600d898c82fb006c0be41ff8036242a0fec01b257d07de00d847883e7006c88d41f1803647ca0f7c01b1e89078600d90e683bb006c8ba41d9803618ba0e8c01b1fa9072e00d91648393006c89341c78036448a0e1c01b22f506de00d8d2a8367006c7ca419f80363c2a0cec01b150d065e00d8a60832b006c1ae418d8036229a0c0c01b162105fe00d8ba882f7006c525417180362d620adc01b1159) (ReplayFast.packedGroup 6 0x5860a38281052d03be15380ee82bf234c007415385220a5a077c0ef0f4d052e0f5807081fb098407e412b92761d6c4889088814304ac050414984b6002c063c0c7028e307a09ec12700320352098c3eb002d04be31f8643172504b61428080823b049c00c801b01a9042e1438bdd02e103e6137829881e7096c39040f181e22fea063c141018639b40a440c384c61c6a018c601006102fe36f812f025a04c40af818f0aea384c224845f0da102f6929800f05020a6205ac26f053a02d2019c00d01da044c0bf81c700a6070c2978601014e00ca05ac0eb016309bc13f82988157260c0638272813b096c14c40738dc21b740c0404584e21c02000c21911fa353c0858eff000100a64df814a80331c940148073008a0ad40068229013618a48428041141a209c104809d0fca019c50681710032049c314811301a6311c07686df18b2119461189f114060edc93f9059009218f481d839d05320a5c1338285028e0dc40a48207001d0276392802900e6011415a800d0452026c0938629104e0dfc8428a0d041205c402080190fca034c0898181059e019c3708725210a0104314817b188e03b40388c5908ca09ac4dd8c2313e202dc4658a03077e0f0404e840f0cb60e2c0d280c2815302044a880b1049e260a04ac5830b56025204ec32f02a605c2022c0730fca1c940148073008a02d404e80a901360474069806700c603b431e8c61001a049c0b8801b10b638445008d4f06da0b52054c725005202d4054409d824e1c940148073008a02d4630800d0e5e019c0b8809d10a6222c020801b02f2060405f80050092034c03180ed08ca1b9c60a816101560ebc2c182050aba157c6408457018e364405e40bf81a6019c6d38a011a9e0db405f409d824e1c940148073008a02d4630800d0e5e0274079804901f204763f1804081f3034c03381710036216c6d38a011a9e4c4c0c0836d02c603b2079c09d01a63184006812700ce1f8c02081b700360554076846501f2047432990591402230c6a792c518b203cc04d411d824e0a6408e85c10aba1aac29d89b4823b0a5c0a0829901da119404d91dd0b0e02ac36d86e70d8e06040f481df00de0a140b740f981a603b42328205015603cc07c40ab8da2305405589b3075e26fc1ba91e7053102760698c6100ce02743f18041036e006c0ba846501da150c09e86b10d5604742e590da82eb0124069800d02e2049c0b0800501e71b6c069806302b603b437381811bb205bc3299059140a03cc2c188d1040905be0a4829682c301243688c151366308c1df83c1137e280c54b90590fb20f2414c8297013624ac25381610e2a092c0e28149050a4c5443e409d81a63184093806702e21e4c34280a90136018c0bc921901da060405b820508ca1b9c16b804302ea049404e88510eb60db44ba89b913761954328896d00b60c4c12382f5053d027604e818b0a7605ba0bac171008206dc1db8c148153318405441638436150c3798e1b2295033e06990591aa20db205fc15501d902d601480b5017e01140db804100e600a4033801b02c6001413887e5019d058e014815580c6001208dc33b0c15033e07680d320b2194c50088c3141e073c10240bf8fc601ca022c229013600a402280730c56189c09140458452026c067802900e61c9408d804507b20f6c209841d0a76460428b80bf02a9025629580d2808b01cc3f280950052046c0da88a300e6011400782df066e1092022c0950052046c0da82290136033c45188c100e6022c19b91390336426c07281e5008a0c7a04ac0730fca025208dc2290136033c01488a300e61abc2d5809511461ac429d83db0a8210a416f815481d709dc13c806e81531f6400640958452034c0678029114601cc093809b0fc601040548133032642d41cf8143040a189c04a845701da1ac40c08067036a1b9c2b1852b063a0a5a067c0730fc601cc0b186db0de6019c37a8181009e03ac3f28041003603b4014807307b20b7c21580b70086049c31e88a30e4a034c10289330d2e1484067811b066e0c7a075c12701da18f401488a300e61c9428d80370082034c00d929b013603ac007853b04fe14747c7852b1aee160c727820481d70a042958583040a0d0407541638052228c03981270e4a019c0ba83db02c61d6c3b581c100820b7c15c416380e61c9401488a302ea058c00782df02661f4a0bac53b0a3a1f220b1c12700ce18f445180870ce20a04336811d0f0a0104069894f027a0b940c080ed0dce14ac94d82050d1a026a0aac15502c60f6a0aac155001e058e29d89bd0245055645181b5196d02a603980a90051046e16f82bb0f9d042616f82b70f9d03e63ec809a81530f444518337071a08ac21281ed03ca0b7c151407380e60012050c63d052d01ce0938725005202a407c8a55001a05c403980ed014201241c2821b023e0ec40338181050e07f437381fb1276309c48887088143019c0b880ed023e086c0c082870dce07ec08480a124320324346862720810426033811f008207cc00d8c2681f302a40b8811f0052049c39282b5022600348428629008207cc1049025140224f407c8eef0ab903e631485ab0b82034c05b8d0320220122054c02901520ad4506800c815300a407c80a900d60622054c0f90e4a02a40cc856081f301cc076811f005216ac2e080d3016e019c5aa819e8153)))) (q (q (ReplayFast.packedGroup 6 0x6ec03082190fc608a45aa80838fc20712030c1df0b461b8c09287e3045207ec00282770802071202ec1f7040e04940498219027206ec02587e3045200140b683e70389003e04f81b70faa081c0dc81e90492003c1448209046e1b745058a011406281c0028d4f19a2357c46584190da20ae410486dd043e08c40dd8245080a43cc16781f91f8a13ec2408383052a03ba007c7d503d2027c124821f0372081c0db800f000a01840ef86e300ba08a40a981bb04e609d40fd83ef0042250c2b3844d045607dc04189ef0eb625444c1898903da086406482690601054e04f87d5040e003c00281b7037207a4124806103be01743718c79035a095410c91ab14d501760bc805d03750186002820704621bcc031845503ee3cc412a822b00c2035202ec6e503d206dc02e89890526073c10c405d93c62f943f28164801f1f54103809f000a017400786db0dc61b940ef81bb00c619ec146827e801f1f5402e8229000a07a404f82490372081c0db800f04aa08ac53583ef01aa28040dd872519a206b41598210801f017400287d503d2027c1248207036e0b3463c8dad04e6077c13a893d128628044f7800f0525017600287d503d2027c124821f0372081c0db817903761b940a982550456369c60a8a0119a21fcc2c1805d0fca0a720a9c20702f206ec3728793059a1f946d681c503be0a7403a890112e623240fb89eb13c6073c4b58c2317ca086415282ad0ad105160e781eb083e2874362855902cd030e46d86b0801f09ec2b3868514d63874667875b0eee030c38e871b0aa6096c1378173001e097412980eb02a601ba04fc0050faa081c0a282090dba0a240f081e90372027c114824b1da2113450081fb19a206ec15cc10d035a08460ef89890431027e3ea81e9013e05140f08289040e082436e81b3039e08643f281c515e2165c35241b383ee190c4198a0119a20b043f94145800a1f5409c81bb040e051401b8063032604cc0e281df04322d5411441458faa04e40dd809f03d206e410381dd03ee190c0a2822909b6354c66041458faa07a404f81f70c860774103813903761b943f28211028a1fcc6988250813f00143ea82070572082436e81e103d20b0c022827103be486410c809f131206cc4f58a0b1846092c0da815e85871f5415c820903d2081c15d824b14160b06108827704290aee082820704121b7414481e103d201a40918457051e15742c187f313c62f9441987e504ad0ae63ea81b9000a081c09c81bb0dca07a4096822909b60fbc4a1822b13de0b346d681df052600dc03d429383ba320c0fb41b5866e39e40c88122825b04b415d82628323115c03687430182052e4bd814b0d89058e22b828f0ac6157463184830932058c040413391460cdc0998e79124a048c22b86270906158c27a8081096a1b141ed82f9084e10940da8190828b0cdc73c81448523115c22786bb057104b609983371cf209c4492812308ae120c27a812d0ac50336066812284c70cdc73c89250246115c1478dad03dd074e131829080d30cdc03483a1247e4c4c17540cd80da3c4412d8d56815347740668458806f16ac4a8898300da048c1cf81ed11462494172887d0526074c8eb80a9033200dc61c855b142e20bc83d42bd9eaa13cc16442bb84ee0cdc73c892502460a3c16142b98102475a13bc34b0b62246a0d8c5bd036102f61478f9a813b0a3c136809c816b09dc3a1825b016a02f20b0c1610162003a15bc2710e02027a156c65d079620da155c10d03bd05b637985ad004e11547aa816d094a14fc14d4165849200b40e2415f840e077c0e282550fa10446088815f00f5044613880630fca16ac7e9827b013e0aac14c8165015611dc24781110b01027e13887e50b5609ec04f4165924a05943de42ab84e216ac13d866f013d0a9e145806e8547077410382571c2208aa03fc6d900fd057e1388161018e02c40af417d890e0e2c1e68834811305f4044403382fa00ca01dc17d007508e60be8238853705f414d429f82fa373210ac17d042905ae0be816a82cf05f40b340e782fa039a041c17d010509060be8240853b05f47f8428982fa0c5a143c17d11690a060be843e84ff05f45ea427d82fa15aa108c17d042109e60be9136848b05f4122427582fa3272139c17d1c89083e0be820e84d705f4463423782fa08da134c17d222d07c60be81f0840705f4101426782fa1ec212bc17d22b509560be899c83c305f40f041dd82fa0772128c17d2465093e0be91e8849b05f490a424b82fa46e2124c17d1089091e0be8350839705f40e541c982fa07220e3c17d038d06de0be81b6847705f4831423182fa293a0c6c17d031908ae0be8bbc820b05f408240f582fa03d2114c17d165900360be800c843f05f45ad421982fa2bda106c17d170108260be8bc2840f05f45da41f782fa2eaa0f4c17d1795077e0be8b6e838b05f45c841c182fa0eb20ddc17d162506e60be8b4482930a3c39e8148834b031c1bb9151034609b4137820a833f16ac138827b118241b43f2809e83371c742b887cb05560ba2088c11120f5062e0dd818a83230b7c00740c7828238ec063416f8532098c0b7418b8722062a0c7c6e70a55062e0d18428828f1bac2dc40f984da03e414b8147001d027e14c829708ee027a0c4c3c701a905f640b800482ef0f14033417583e620d20b1c28509e9) (q (ReplayFast.packedGroup 6 0x4b403d40bb809e158a04cc00f1c0e01ec007803f071a007489c833707a243a40728099063d002e0058395018e0d1c00540b19aee06c2057c18d0185024605882a102c101360a480c71c4245441bd80f904b20a9a023c38d05e20f5407e403f87a6097c800401d81221f5406e803f003a081a01fc7d5038a01340578173007e07c407381c8803b1f5406e81c5003a06ec05d80af045201340b9803f0412087c07b89eb13c649c411f8ca708e6077c3b287631a6e01dc023820d119e03841c540e78fe601dc2c981de81bb1f5400e81bb0176003c00280ab815600ea05dc7d5015e049410387d5009a07a4114803f041201f410f40af815e001401f87d50412013410f81ad039e01dc0b381bb03ee077c16790f4815f1c94002803f0faa0824026800f035a073c0d487a5017601dc0b381f702b21f8c0ef812f0bf602ba064c0c901ba01b482040dd839a35dc0ac4091807e078c14681470a4d013e147828b01b900fe007803f009e0314002404f8faa081c01f81250faa039c0e281f70c7e024402781bb0fc608a437281fb055202a40ef40e78fc200fa062c88b0192486486785b51c2a4c041f4884b195500fe062803f0faa07a402681b7040e02a40ef80e7038a0a742c98005011e073c13e40e7807e003c0558004818b00fc0498004807f1f54027804d02ce06ec01f820703ee1b9400280770076077c0e282931a623b3a01fc00f009e01343ea8167037600fc0ef86ef0526278c5f289eb1846031407380bb0009039e07a81e9036e09f412788350eb6059201ac0f5018e3fb40b2803504da1c6410540ab8b6e032487b80ab08ae4102062c739124a0e5c0a080c51a723eba05dc11b0f4a0a3c0ac404f869e43fa005c0eb001500fe07a828d007e1ce402780c7026a059405d8185183d00fe379803f1c3638840378141018a34e420a409384e24862005c0c70016058412d83f2809f031c13089e11c421cf4079402f805e01ea026c00f1bc20012017c38d0349003e026802f001e1f543f18182809b0014026800f035a05e2026c7e3005f003c017816b000a003c017801d00ca0c840f58a1d083e4c4c101887d01960134040814f038100be002802f001e013c3ea816c80c3189c2de8f550a7a08740d88c811cbe07942109138809f00bc030800f0642024c02780e904ee1f5407340e9837a351a073c0e7040d00be002802f01d2003c0f38178805f001498990b5074203a4030810d036a115c017814b0b561c9412390e50faa057c1158029805226ca074c00f003a03a40bcc7d502f103a600e8061020a107c9898069216a1f940748005005f115c017814a830706ec195822882f308a4196821882db06ec19a821880c3003c030816d0faa05ce10f8327045105b6030800f02f205ae3ea8167843e0cc40dd41658e361c740cd825b04de0de48834061801e1f540308219066a0cb40dd8179045101863ea800f00c208a419581390375018603087d5012600140ef81f70b461f943d28257216a001c128826308ae262c0f7891318a5055613885bd036215742af845120fd04ee451819e826b1bcc7064129838a083c2cb87a50431025e24186bf0d8a4bb46bb85630aba02040cc82f705f212f404b40fb8696170448d4097812e3e72077d2ed03320a9c2b1405d8b5643ec7e981670ab9003e00281290faa081c07781df01f608640e2800f00ba04d40f883f701b604ea09ac207053a077c0e287e304522d546f881bb131e308c042824c81df1f5407d8129038a003c02e81b901de086409a821f0412081c36e859703e21fcc4f18c051a0604ee3f18228826b001444782190b2e082410386dd0b7a1f8c11480db021a11540dd804b045e07ec49f89411f96308c473845b083215bc24e875b0c7a14dc135885081f701743ea8209040e1b7407780fb03e204a40e280a903be164c3f989e3180a00140d681cf04e504a63f0800e81f7024c07d80048183048c03680c081f71704064834b037a04a40f3804e81df1f5407d800f00ba086410a8005040e082436e81c70fe6278c23981f7024a04d407781de826b07dc09284550fc608a452881c5021a3d542d682bd14e60a6a090d3132272426c03881e502b6020207dc05d038e003c09287d5040e08240fb86dd0152077c2d187f313c611cc077cecf010502a603b80048147355c35f84e3015101de06485c51e85017600787d500ba01dc05181550fc61f8413a40a380ee1f5402e821f040e003c00e82190fc608a414f815503be1f841fa81c480ef1f5402e821f001e015411581b9040e08c4092822303ee03bc0dd86e5026a08641408215048227ac4f189ed13de329c6118c0508e6337c6cd88cb221e377407d81df00860abc76780a300ee060c09d83b50bfe069c09040fb842a0a0410c81f704461e4c23f86f3000a19ec0e2863f192a379407d816a826b1f5407781bb03ee01741118207001e049409a81df0b4625cc4f18c0508e609cc76781538fca071209ac6f3035e001208cc7d7041903be3ea81f700ba088c10f8207001e007410c8281042a07ac37a80ef03be0134371898913c627bc60288cb02f20a7c08c823a81df1bd410c821f0372049409a8229000a19ec64881c480bb1f54103800f00ba1f8c1148061043204e40dd815503be2d54002809f806e0712030c193000901763ea8207001e07dc02e81df0272) (ReplayFast.packedGroup 6 0x74005804100ce04e400a80190302034c09380d702fe018c07d80ed005b08140c7401d80120124005804100ce006c39c8c791b5a0604076801902e206dc1db801d01a61194016808f1402070c102893d039e07f200ec0090082006c00c817118f206043ad8049001600742d580e512a207b43f2826903a10076006800902fe00ec321918d016d006600487391b5a002c0208067002a005e069801700121ce46d680ed18f2060407d8133016e2d5408f401780120034069865301da03fc0bf4015801201243f2803704ee047c0bf81dd002a02da005c0050012007400b80d300ce00e40c0802f0096049c00c800b01da00a41b6400b8de6115400580ba8097007400b80c301c201ea017c009003a005c06180410eb6006c0888012803b00140048041009200740b883b7036e005c0698067005e369c5008d4f027a00d6004873918f236b40c0836d01d900be00680090082012400e8171076e0e1400b80d300ce1d6c00d873918f21c7438d8dad0302090c12d80ed01de1b9c23284410026024c13880b7040a3cbc4b38965122223fc0508368802703d4009401d800a030c00bc0050012010400e802f006a006c09381b700ce00e40c087e502ea047c5008d4f002e3af2017c009003a06dc0b8804100920edc08e800d0012010400e817100920edc1c281b700ce1ce463c87e50302047c08581fd03f604ac226401d800a002409c81810082019c096813b04ee047c0bf81dd016e07ec0038015009200bc093801900361c3c4e08d4f0da6005e14186e70cf603b200ac00902720604194806703f60ff40208793078e0c2c226893f127a006c3ba8777194e280439c8ffd1b5a01e407689370dce045a007c00902f5003600680098012003c3ea82070dba1b9410481bb00720462005c0cb0771002600287d50016020c3ea8015002e0a1c00481f100161f8c114801d0432087c19982071d8e036c11f83f7009d005e3ea800b0106003c00480150072005c71084570faa081c00587e3045206ec0fd801d009608642cb80db16aa3f2c0ef845b0de622aa00ac01d0faa0864004821f040e002c09282cd00aa1f840f881c51d8e278c23987e30452401452881df03ee115424192ed016100263ea8207001e002c1eb8e07002a40040dd824302ae002411587e3050e08a46ae81bf1365005e007800b0fc600740ca806d024a05440e880cb03ca005c15f81310159005e092837506ee09940568087002d008e7108397032100261eb891d071a002407882db107e061c0684009871a3c440048ce0802b003c00583d7200224741c6801d00aa1f844468015262234e41808e151bd6037c428808b05be469c05286a3031631ca00ac00b111a015400783d720022474092801d004605740c38e0b124a005400b81a1021209940408e1480470e3421491a705ca037c18080cb1cdd002e00287d503d2007410c82070046087c199800b04120134114827d141601f42d4804f855606ea026c02300161f54104801d0432087c0db820703d201343f281c51d8e3124578404d809a002c00e87d50432008c10f8333036e013c02282b703be04dc126404f8faa013400e82190046087c19981b703d208543f989e317ca1f94151404d8faa002c1448023036e087c0f4801d0432003c3f281c51d8e278c5f290591066024412b400b804606dc3ea821f040e07a400e800f0072002c1148195009a081c0078039037608a40fd801d059a04546d683430472075c46b82fe8017002c00e87d50432008c10f8333036e081c0f4804f0456016403181df0b5214ac0a940598faa07a400e821503ee1fcc62482b0809f002c3ea8023036e087c10381e9003a086416687e51b5a071414e80751d8e194c75c400b801e00e43ea8023043e081c0f4804f0452002c026c22b049e3544650400b803a003c026800b04fd013e0078023036e1f5410f81e9003a086407087e5038a3b1c4f589e318462f940af80630545008e3ea820703d2007410c800f1c0e06ec01181cb03c204cc03180370452077c5aa81c480471f5400e800f1c0e05b40dd820703d2086404f8289009e06cc02c822903f60184115824f04f226cc4dd8c230cb2195c4df805b128627ac501817d000e099c48a830f0e2a008c081822480c3003c70382cd0132045404b80e506860a4410940598faa07a404f8289003a003c703816d009e06cc025838d040e32940da87e5024608ac0e2812900c214ac0ef404f813e1f5400e800f1c0e05b40f4821900b2013c1278c2313d6099c4c48215008a077a027c00f059a00fc04c80f9013a013c2ad80ee80b300740078e0702da0e3415d8337194a055405a806d1306048434f869d00b1027e3ea801d001e381c0b681bb040e07a406380e7045207ec074825504f206cc329809e81d3081c0078e07037608a40fd838d003a0b3408a8dad068608e40eb88d70601039e06387d5003a003c703816d03d20f446528133124a06cc3ad80f104a9031e3ea801d001e381c0b681e9025a030c0268037049e085441240b5871a329484d9139024643a40f280ad051e0a1414c4091816a09c47108090806b1ce47f68c79018e002c01a80f904da082c2728e2081cb16ac4a881d480db01b40f68f32807307ac37a821b007224940658c0281c3031c005814901ea004c82f83e5183d03762d58951112e235c0f681d48187))) (q (q (ReplayFast.packedGroup 6 0x4c08f800103e2019c02081f30ec220d450089ff1a9e286448880d300ba09c42ad815118060dfc02480bf1bf50046004872503d61b142208fad0db60e6c0768001002606b403280b700ce05fc0ce8011024a1f8400e80d28023000c0048007001a00040b881ab0a5e1cc43998013023e07c4033804103e61d8441a8a01140a281c6e18d9b1196123400882270c9a0b1c308801e80271f8c002800d000e00240338041002603b40008171002e012400c81270036060411e82d28037003400380090006019c00980ed0082005c0248019024e038c0bf81cf0ec21b7c00081f1067207ac50e9313223e3ccc06580e51aee260c0698159012a108c27684e70c7a02bc1054019800600340048007002603b400081f100ce1f940698c7502fe073c04882051899005e001800d000e002403380410ec200040b881f1070a0edc1af802f140e232c00b81cf016e006c0c083391e1e006200dc0030012001c0b881f1103100660018339028a192c7474017800e0024006804100ce004c076817f18ea0b4a009c7e3000a001c004801300ce01040008171021a01140c08015004a0b4a00ac0090006003422a85bd056a4bb409f4013800a001c006800902fe019c0208761000205c420f818100e60b3c0058e1905a5002e0018009000e003403b80b7030211540bf817103e21c9415a848325da13ac06989fd140a281c6cd88cb0026204c0a640018012019c0008015024e002c00b8009000e003407687e101b2034a00bc0030012001c006811f024e1d7415a8019030201cc0148d5c802b000c0048001024a019c005811f002a060400d80d3002e03b40388b55042602dc1a58f17003a223c07d81bd020e44143a180a2803b0024001800d000e05fc0e38030802f002408f8125000a002400680d3002e01dc0bf8053016e065c0878d2e80371f84000400b8fc600060018009000e0034033804103c21d8400080ed0dbe007408f800b056a049c0108e0700360602010c009000e047c3b081890091002e00180070012007408f800b00ce000407686df00821d840f08015030207ec010858501a5008600180090002019c076800b002a01c41098041000a0024006800704ee039405b817f0c86180402b401d80060024003800b000203b403380410ec207843f286cd01a5002e0048003001a001c033800101da1b7c020876100160ad409380210302007400d811e803b0024005800101da019c3f2801d01a500860018009000e0034033800101da002c0938041056a07843b08e070092007406987e50312047a00ec009001a001c06c81268017007403d80070012000c03380150302007408f81fb000201c4020876103c20014004811f04ee1a0405b828b0652002c01f80f8803b00340018009000e000400a8071042603b40f0804100ce0cdc3f28f1701a631d40bf80eb036a026c2c38da50c7a05bc14b829903a6033200ac085000900060018009000e003403380410ec2005408f8001056a049c00c818100e6006e0148ebc8033043400240018002001400bc003021a11542de809725da3c446bb80cb0ac900560008005066e39e40604001800e0034004806700821d840bf80d700020012005c009023e44a40244001800e00340048001023e05fc03380410ec201dc05b800b01a6014c0cb8e1713f9002e00380030012115403380410ec2043405e85ad004e06040cc8a7303f61c9478880b90052049a000c003020a01a40918005001a0024001800708a605fc03380410ec2078403b841f02c602f414780b7032e060403987250e86034c02985631c32049c93f80b3058a017c4628a0103ea085c0004007800600240894003800a002400580d3002a001c0b8806700c603b400b811f000602dc0328b5507ea06041d880188007002400b811f00ce002c069801500c603b4232800702e2000c06281ad0092450c0c040198072012200bc7e300050056004800d000e05c4001812500ce05fc11186010016034c02980a71316269476780ed0152004e004805302fe02dc0cb8d60800f002403381390302001c00187e3023e002c0698005001203ec03180b716aa03b2003c0050012000c00581390302019c3f1811f001a002402980d3024a05fc300800702d202244cb80ed127a01dc11780b680171f84001c005001a002400a800b0082019c01c8181000606dc009801b01ae05fc03180ed019e003400480410016004c00d80d702fe000c00a803901ca0e540f687e503a1004e0048003036e005401c81810016010403387391b5a03b4373801701a6194c232801300321d6c21140198012034c39c8dad0db243246bb866f005608141d7808e8027002402086530e7236b407681b702fe004c767875b1d5d005e0048067002a00e40c08739000605c4005804101561f9408f8115032a0d0c06e802102fd000e0068009002a00e40c0800b0082019c6f08003024e006c06b817f00c600dc076802d01a5000e004800b0082019c39c8dad002e002400a80390302378405b87391b5a03b402180670dce002c02080370fca05fc0ee811f0c8607ec19480190eb6307c4198047140221f40018bcc80331c6c0788ad7034645cc73c807e802b001400480490082019c00e801502e206dc6d38a01127a353c01780350032034a017c00900820edc09e4019801205c463c81810fca07f200ac00d0012) (ReplayFast.packedGroup 4 0x4407680710d02084c03580cb072e300c0e681d702fe08844ef8d0a8023000c00680090026000400781d9022a0d0c08f817103e201dc22a80b725da13ac069807b024a00440a1817e80230234006400f8012000c0058013000207ac0d680b700ca0434076800f00221f8406980150092008c0a882fb01961a040c88f1100de08cc0ed88d6802b0024033800102e2004c11a811e8023001c001800d0012002c0d680b7021a003c07681eb0026047c000817103e2019c020818d03e61d8441a8a0113fe28644fa80d300ba03942d585fb0c4e4bb40808ab318060122007c003001203b40bf800f024a1f84019400f8006002400380670dbe004c00081f1008207cc3b0846b1069002e004800d0006004c0008725001e076400580150192008c03881950d02056c2cc400b800600340048013023e00040b881f100ce05fc005812513f6180401e801d016e01dc076400b800e000c004800102e2060416780130216019c08f81f1008207cc3b0800b2006274c0ff400f80060024003800d0e621ccc3928013023e00040b881f100ce07ac0d6839b1f5a1b1405b806501da1b6c2208011001e1f84069820501b6119450c8df11af6255c4c7879d0f2a14944b58c23045a0e1c24486d70402007a007c00d00060024007800708ae03b405b87310e66)) (q (ReplayFast.packedGroup 2 0x19c00581270eba003c0c0810d035a03b405b86df0002034c10280db00a100063f08007001a002400180670016049c3ae82b5002600040f8804103e60352007c00d000600240038127056a004c08f800102e207c40bb400b801a000c00480070026047c000817100ce002c007818103b201cc08582cf03f6) (ReplayFast.packedGroup 0 0xa00240038013023e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466235 : (runProg 6 (evenMask 217) (s2466235,get4 s2466235 0) p2466235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h90 h114 h115 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3095,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z916,Z3883,Z916,Z916⟩,Z1595,Z2332⟩,⟨⟨(R u71 Z308 71),Z3293,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z3963,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1804,Z2433⟩,⟨⟨Z535,Z3437,Z535,Z535⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4036,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,(R u7 Z1971 7),Z2692⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1483,Z4121,Z1483,Z1483⟩,(R Z2218 u105 105),Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z973,Z3910,Z973,Z973⟩,Z1629,Z2362⟩,⟨⟨Z368,Z3309,Z368,Z368⟩,⟨(R u7 Z1124 7),Z3981,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1849,Z2469⟩,⟨⟨Z575,Z3508,Z575,Z575⟩,⟨Z1375,Z4068,Z1375,Z1375⟩,Z2011,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z746,Z3757,Z746,Z746⟩,⟨(R u90 Z1519 90),Z4139,(R u90 Z1519 90),(R u90 Z1519 90)⟩,Z2239,Z2881⟩⟩,⟨⟨⟨Z141,(R u123 Z3243 123),Z141,Z141⟩,⟨Z1003,(R Z3928 u115 115),Z1003,Z1003⟩,Z1693,Z2384⟩,⟨⟨Z454,Z3328,Z454,Z454⟩,⟨Z1163,Z3999,Z1163,Z1163⟩,Z1889,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z616,Z3578,Z616,Z616⟩,⟨Z1407,Z4086,Z1407,Z1407⟩,Z2051,(R u114 Z2784 114)⟩,⟨⟨Z787,Z3805,Z787,Z787⟩,⟨Z1544,Z4162,Z1544,Z1544⟩,Z2262,Z2902⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3271,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1048,Z3944,Z1048,Z1048⟩,Z1751,Z2409⟩,⟨⟨Z493,Z3382,Z493,Z493⟩,⟨Z1200,Z4018,Z1200,Z1200⟩,(R u70 Z1935 70),Z2654⟩,⟨⟨(R u70 Z667 70),Z3632,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1431,Z4103,Z1431,Z1431⟩,(R (R Z2167 u105 105) u122 122),Z2811⟩,⟨⟨(R u90 Z876 90),Z3854,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1570,(R (R Z2297 u41 41) u61 61),(R u123 (R u121 Z3037 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3104 u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z3895,Z926,Z926⟩,Z1610,Z2340⟩,⟨⟨(R u71 Z312 71),Z3297,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z3969,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1823,Z2444⟩,⟨⟨Z550,Z3446,Z550,Z550⟩,⟨Z1339,Z4040,Z1339,Z1339⟩,Z1979,Z2704⟩,⟨⟨(R u71 Z717 71),Z3716,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1506 u26 26),(R Z4126 u115 115),(R Z1506 u26 26),(R Z1506 u26 26)⟩,Z2226,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3210 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z977,Z3914,Z977,Z977⟩,Z1637,Z2367⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3313,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1132,Z3987,Z1132,Z1132⟩,Z1860,Z2479⟩,⟨⟨Z579,Z3515,Z579,Z579⟩,⟨Z1383,Z4073,Z1383,Z1383⟩,Z2022,Z2756⟩,⟨⟨Z755,Z3761,Z755,Z755⟩,⟨(R u90 Z1525 90),Z4144,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2243,Z2885⟩⟩,⟨⟨⟨Z187,(R u123 Z3254 123),Z187,Z187⟩,⟨Z1022,Z3932,Z1022,Z1022⟩,(R u114 Z1722 114),Z2388⟩,⟨⟨(R u90 Z463 90),Z3337,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨Z1174,Z4005,Z1174,Z1174⟩,(R Z1900 u69 69),Z2600⟩,⟨⟨Z625,Z3593,Z625,Z625⟩,⟨(R u90 Z1412 90),Z4090,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2061,Z2788⟩,⟨⟨(R u1 Z798 1),Z3813,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1549,Z4166,Z1549,Z1549⟩,Z2266,Z2906⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3275,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1055 u69 69),Z3950,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1758,Z2413⟩,⟨⟨Z504,Z3388,Z504,Z504⟩,⟨Z1210,Z4022,Z1210,Z1210⟩,(R u70 Z1944 70),Z2664⟩,⟨⟨(R u70 Z674 70),Z3654,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1452 u61 61),Z4108,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2175,Z2815⟩,⟨⟨(R u114 Z884 114),Z3861,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1575,Z2304,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u58 Z3177 58),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z949 u115 115),Z3900,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1614,Z2345⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3301,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z3973,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1831,Z2460⟩,⟨⟨Z554,Z3477,Z554,Z554⟩,⟨(R Z1347 u59 59),Z4045,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1994 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z726 71),Z3722,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1510,Z4130,Z1510,Z1510⟩,Z2230,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3231,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z994,Z3918,Z994,Z994⟩,(R u1 Z1644 1),Z2372⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3317,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1146 71),Z3991,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1875 u5 5),Z2485⟩,⟨⟨Z599,Z3525,Z599,Z599⟩,⟨Z1393,Z4077,Z1393,Z1393⟩,Z2033,Z2767⟩,⟨⟨Z763,Z3784,Z763,Z763⟩,⟨Z1535,(R Z4154 u115 115),Z1535,Z1535⟩,Z2253,Z2890⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3261 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1032,Z3936,Z1032,Z1032⟩,Z1730,Z2393⟩,⟨⟨Z475,Z3352,Z475,Z475⟩,⟨Z1186,Z4009,Z1186,Z1186⟩,(R u6 Z1912 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3613,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u90 Z1416 90),Z4094,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R u58 Z2136 58),Z2793⟩,⟨⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1561,Z2270,Z2910⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3279,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),Z3955,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1774,Z2418⟩,⟨⟨Z522,Z3413,Z522,Z522⟩,⟨Z1215,Z4027,Z1215,Z1215⟩,(R u70 Z1950 70),(R u114 Z2684 114)⟩,⟨⟨Z682,Z3661,Z682,Z682⟩,⟨Z1462,Z4112,Z1462,Z1462⟩,(R (R Z2194 u41 41) u59 59),Z2820⟩,⟨⟨Z899,Z3866,Z899,Z899⟩,Z1581,(R (R Z2323 u105 105) u125 125),(R u58 Z3068 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3199,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z957,Z3904,Z957,Z957⟩,Z1619,Z2358⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3305,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z3977,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1842,Z2465⟩,⟨⟨Z565,Z3491,Z565,Z565⟩,⟨(R u123 Z1358 123),Z4064,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u71 Z2002 71),Z2742⟩,⟨⟨(R u71 Z732 71),Z3739,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u90 Z1514 90),Z4135,(R u90 Z1514 90),(R u90 Z1514 90)⟩,Z2234,Z2866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3235 u61 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z3922,Z999,Z999⟩,(R u65 Z1670 65),Z2380⟩,⟨⟨Z448,Z3321,Z448,Z448⟩,⟨(R u71 Z1153 71),Z3995,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1881,(R u114 Z2580 114)⟩,⟨⟨Z609,Z3572,Z609,Z609⟩,⟨(R u90 Z1403 90),Z4081,(R u90 Z1403 90),(R u90 Z1403 90)⟩,Z2043,(R u114 Z2780 114)⟩,⟨⟨Z778,Z3791,Z778,Z778⟩,⟨Z1539,Z4158,Z1539,Z1539⟩,Z2257,Z2896⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3267,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1039,Z3940,Z1039,Z1039⟩,Z1741,Z2398⟩,⟨⟨Z481,Z3375,Z481,Z481⟩,⟨Z1193,Z4013,Z1193,Z1193⟩,(R u6 Z1921 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3617,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1420,Z4099,Z1420,Z1420⟩,Z2158,Z2803⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3829,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1565,Z2276,(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3283,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z3959,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1796 u115 115),Z2422⟩,⟨⟨Z528,Z3432,Z528,Z528⟩,⟨(R u90 Z1312 90),Z4031,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u7 Z1962 7),(R u114 Z2688 114)⟩,⟨⟨(R u7 Z694 7),Z3680,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1478 u125 125),(R Z4117 u115 115),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2203,Z2830⟩,⟨⟨Z905,Z3876,Z905,Z905⟩,Z1585,(R (R Z2328 u105 105) u125 125),(R u123 Z3085 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3096,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z919,Z3884,Z919,Z919⟩,Z1601,Z2333⟩,⟨⟨(R u71 Z309 71),Z3294,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z3964,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1820,Z2434⟩,⟨⟨Z536,Z3439,Z536,Z536⟩,⟨(R (R u90 Z1321 90) u122 122),Z4037,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u7 Z1974 7),Z2693⟩,⟨⟨(R u7 Z704 7),Z3707,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1484,Z4122,Z1484,Z1484⟩,Z2223,Z2841⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z974,Z3911,Z974,Z974⟩,Z1634,Z2363⟩,⟨⟨(R u1 Z370 1),Z3310,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1127 7),Z3982,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1850,Z2470⟩,⟨⟨Z576,Z3509,Z576,Z576⟩,⟨Z1380,Z4069,Z1380,Z1380⟩,Z2016,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z749,Z3758,Z749,Z749⟩,⟨(R u90 Z1520 90),(R Z4141 u115 115),(R u90 Z1520 90),(R u90 Z1520 90)⟩,Z2240,Z2882⟩⟩,⟨⟨⟨Z161,(R u123 Z3244 123),Z161,Z161⟩,⟨Z1004,Z3929,Z1004,Z1004⟩,(R Z1718 u50 50),Z2385⟩,⟨⟨(R u90 Z457 90),Z3331,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨Z1168,Z4000,Z1168,Z1168⟩,Z1890,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z618,Z3579,Z618,Z618⟩,⟨Z1408,Z4087,Z1408,Z1408⟩,Z2054,(R u114 Z2785 114)⟩,⟨⟨Z789,Z3806,Z789,Z789⟩,⟨Z1545,Z4163,Z1545,Z1545⟩,Z2263,Z2903⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3272,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z3945,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,Z2410⟩,⟨⟨Z500,Z3384,Z500,Z500⟩,⟨Z1202,Z4019,Z1202,Z1202⟩,(R u70 Z1938 70),Z2655⟩,⟨⟨(R u70 Z668 70),Z3633,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1442,Z4104,Z1442,Z1442⟩,(R (R Z2168 u105 105) u122 122),Z2812⟩,⟨⟨(R u114 Z878 114),Z3858,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1571,(R (R Z2299 u41 41) u61 61),(R u123 (R u121 Z3038 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z3896,Z935,Z935⟩,Z1611,Z2341⟩,⟨⟨(R u71 Z313 71),Z3298,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z3970,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1824,Z2456⟩,⟨⟨Z551,Z3469,Z551,Z551⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4042 u115 115),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1988 71),Z2710⟩,⟨⟨(R u71 Z720 71),Z3718,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1507 u26 26),Z4127,(R Z1507 u26 26),(R Z1507 u26 26)⟩,Z2227,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3211,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z3915,Z978,Z978⟩,Z1638,Z2368⟩,⟨⟨(R u65 Z396 65),Z3314,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z3988,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1866,Z2482⟩,⟨⟨Z580,Z3519,Z580,Z580⟩,⟨Z1384,Z4074,Z1384,Z1384⟩,Z2023,Z2757⟩,⟨⟨Z758,Z3762,Z758,Z758⟩,⟨(R u90 Z1526 90),Z4145,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2250,Z2886⟩⟩,⟨⟨⟨Z188,(R u123 Z3255 123),Z188,Z188⟩,⟨(R Z1025 u5 5),Z3933,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,Z2389⟩,⟨⟨(R u90 Z466 90),Z3339,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨Z1176,Z4006,Z1176,Z1176⟩,(R Z1901 u69 69),Z2601⟩,⟨⟨(R Z627 u69 69),Z3596,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u90 Z1413 90),Z4091,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2062,(R u114 Z2790 114)⟩,⟨⟨(R u1 Z804 1),Z3816,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1550,Z4167,Z1550,Z1550⟩,Z2267,Z2907⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3276,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1056 u69 69),Z3952,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2414⟩,⟨⟨Z506,Z3390,Z506,Z506⟩,⟨Z1212,Z4023,Z1212,Z1212⟩,(R u70 Z1946 70),Z2665⟩,⟨⟨(R u70 Z676 70),Z3656,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4109,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2179,Z2817⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3862,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1576,Z2306,(R u58 Z3063 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3178,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z950 u115 115),Z3901,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1616,Z2354⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3302,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z3974,Z1105,Z1105⟩,Z1833,Z2461⟩,⟨⟨Z562,Z3479,Z562,Z562⟩,⟨(R (R Z1348 u25 25) u59 59),Z4046,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u71 Z1997 71),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3724,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1511,Z4131,Z1511,Z1511⟩,Z2231,Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3232 u59 59) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z995,Z3919,Z995,Z995⟩,(R u1 Z1647 1),Z2374⟩,⟨⟨Z421,Z3318,Z421,Z421⟩,⟨(R u71 Z1148 71),Z3992,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1877 u5 5),Z2486⟩,⟨⟨(R Z601 u5 5),Z3543,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1394,Z4078,Z1394,Z1394⟩,Z2034,Z2768⟩,⟨⟨Z772,Z3786,Z772,Z772⟩,⟨Z1536,(R Z4155 u115 115),Z1536,Z1536⟩,Z2254,Z2891⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3264,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1034,Z3937,Z1034,Z1034⟩,(R u114 Z1731 114),Z2394⟩,⟨⟨Z477,Z3353,Z477,Z477⟩,⟨Z1187,Z4010,Z1187,Z1187⟩,(R u6 Z1915 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3614,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u90 Z1417 90),(R Z4096 u115 115),(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R Z2139 u41 41),Z2794⟩,⟨⟨(R u65 Z830 65),Z3826,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1562,Z2271,Z2911⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3280,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1065 6),Z3956,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1777,Z2419⟩,⟨⟨Z525,Z3415,Z525,Z525⟩,⟨(R u90 Z1306 90),Z4028,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u70 Z1951 70),(R u114 Z2685 114)⟩,⟨⟨Z686,Z3663,Z686,Z686⟩,⟨Z1468,Z4113,Z1468,Z1468⟩,(R Z2195 u59 59),Z2821⟩,⟨⟨Z900,Z3868,Z900,Z900⟩,Z1582,(R (R Z2325 u105 105) u125 125),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3200,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z958,Z3905,Z958,Z958⟩,Z1620,Z2359⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3306,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z3978,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1846,Z2466⟩,⟨⟨Z566,Z3498,Z566,Z566⟩,⟨Z1365,Z4065,Z1365,Z1365⟩,(R u71 Z2003 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z735,Z3741,Z735,Z735⟩,⟨Z1516,Z4136,Z1516,Z1516⟩,Z2235,Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3236 u59 59),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z3923,Z1000,Z1000⟩,(R u65 Z1673 65),Z2381⟩,⟨⟨(R u90 Z450 90),Z3322,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u71 Z1155 71),Z3996,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1883,(R u114 Z2583 114)⟩,⟨⟨Z610,Z3574,Z610,Z610⟩,⟨(R u90 Z1404 90),Z4082,(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z2045,Z2781⟩,⟨⟨Z781,Z3792,Z781,Z781⟩,⟨Z1540,Z4159,Z1540,Z1540⟩,Z2258,Z2897⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3268,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1041,Z3941,Z1041,Z1041⟩,Z1746,Z2399⟩,⟨⟨Z484,Z3376,Z484,Z484⟩,⟨Z1194,Z4014,Z1194,Z1194⟩,(R u6 Z1923 6),Z2647⟩,⟨⟨(R u6 Z650 6),Z3619,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1421,Z4100,Z1421,Z1421⟩,Z2161,Z2806⟩,⟨⟨Z872,Z3830,Z872,Z872⟩,Z1566,Z2278,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3284,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z3960,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1797 u115 115),Z2424⟩,⟨⟨Z532,Z3433,Z532,Z532⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4033,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R u7 Z1965 7),(R u114 Z2689 114)⟩,⟨⟨(R u7 Z695 7),Z3686,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4118,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u123 Z2204 123),Z2834⟩,⟨⟨Z907,Z3880,Z907,Z907⟩,Z1586,Z2329,(R u123 Z3086 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3097,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,Z3885,Z924,Z924⟩,Z1607,Z2335⟩,⟨⟨(R u71 Z310 71),Z3295,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),(R Z3967 u115 115),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1821,Z2435⟩,⟨⟨Z537,Z3441,Z537,Z537⟩,⟨Z1322,Z4038,Z1322,Z1322⟩,(R u7 Z1976 7),(R Z2698 u115 115)⟩,⟨⟨(R u7 Z706 7),Z3708,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1485,Z4123,Z1485,Z1485⟩,Z2224,Z2846⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3208 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z975,Z3912,Z975,Z975⟩,Z1635,Z2365⟩,⟨⟨(R u1 Z373 1),Z3311,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1129 7),Z3985,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1851,Z2473⟩,⟨⟨Z577,Z3510,Z577,Z577⟩,⟨Z1381,(R Z4071 u115 115),Z1381,Z1381⟩,Z2017,Z2753⟩,⟨⟨Z751,Z3759,Z751,Z751⟩,⟨Z1522,Z4142,Z1522,Z1522⟩,Z2241,Z2883⟩⟩,⟨⟨⟨Z162,Z3246,Z162,Z162⟩,⟨Z1013,Z3930,Z1013,Z1013⟩,Z1720,Z2386⟩,⟨⟨(R u90 Z459 90),Z3333,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1170,(R Z4003 u115 115),Z1170,Z1170⟩,Z1892,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z619,Z3589,Z619,Z619⟩,⟨Z1409,Z4088,Z1409,Z1409⟩,Z2059,(R u114 Z2786 114)⟩,⟨⟨Z792,Z3808,Z792,Z792⟩,⟨Z1546,Z4164,Z1546,Z1546⟩,Z2264,Z2904⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3273,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z3946,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1754,Z2411⟩,⟨⟨Z501,Z3385,Z501,Z501⟩,⟨Z1204,Z4020,Z1204,Z1204⟩,(R u70 Z1940 70),Z2656⟩,⟨⟨(R u70 Z670 70),Z3652,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4105,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R Z2169 u122 122),Z2813⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3859,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1572,(R (R Z2301 u41 41) u61 61),(R u123 (R u121 Z3041 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u58 Z3175 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z947 u115 115),Z3897,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1612,Z2342⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3299,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z3971,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1825,Z2457⟩,⟨⟨Z552,Z3470,Z552,Z552⟩,⟨(R (R Z1345 u25 25) u59 59),Z4043,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1991 71),Z2716⟩,⟨⟨(R u71 Z721 71),Z3719,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1508 90),Z4128,(R u90 Z1508 90),(R u90 Z1508 90)⟩,Z2228,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3220,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z984,Z3916,Z984,Z984⟩,Z1639,Z2369⟩,⟨⟨(R u65 Z399 65),Z3315,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z3989,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1869,Z2483⟩,⟨⟨Z590,Z3522,Z590,Z590⟩,⟨Z1385,Z4075,Z1385,Z1385⟩,Z2025,Z2761⟩,⟨⟨Z760,Z3763,Z760,Z760⟩,⟨Z1531,Z4146,Z1531,Z1531⟩,Z2251,Z2887⟩⟩,⟨⟨⟨Z189,(R u123 Z3256 123),Z189,Z189⟩,⟨(R Z1027 u5 5),Z3934,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u114 Z1725 114),Z2390⟩,⟨⟨Z469,Z3341,Z469,Z469⟩,⟨Z1178,Z4007,Z1178,Z1178⟩,Z1905,Z2604⟩,⟨⟨(R Z628 u69 69),Z3602,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u90 Z1414 90),Z4092,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2063,(R u114 Z2791 114)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3817,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1552,Z2268,Z2908⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3277,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,Z3953,Z1057,Z1057⟩,Z1763,Z2415⟩,⟨⟨Z510,Z3403,Z510,Z510⟩,⟨Z1213,Z4024,Z1213,Z1213⟩,(R u70 Z1947 70),Z2666⟩,⟨⟨(R u70 Z677 70),Z3658,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1456,Z4110,Z1456,Z1456⟩,(R (R Z2191 u41 41) u59 59),Z2818⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3863,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1578,Z2311,(R u58 Z3064 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3182 u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3902,Z951,Z951⟩,Z1617,Z2356⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3303,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z3975,Z1110,Z1110⟩,Z1837,Z2463⟩,⟨⟨Z563,Z3488,Z563,Z563⟩,⟨(R u123 Z1355 123),Z4047,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u71 Z1999 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 Z729 71),Z3735,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u90 Z1512 90),Z4132,(R u90 Z1512 90),(R u90 Z1512 90)⟩,Z2232,Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3233 u59 59) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z996,Z3920,Z996,Z996⟩,(R u1 Z1653 1),Z2377⟩,⟨⟨Z434,Z3319,Z434,Z434⟩,⟨(R u71 Z1150 71),Z3993,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1879,Z2487⟩,⟨⟨(R Z602 u5 5),Z3545,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1395,Z4079,Z1395,Z1395⟩,Z2035,(R Z2778 u50 50)⟩,⟨⟨Z775,Z3787,Z775,Z775⟩,⟨Z1537,(R Z4156 u115 115),Z1537,Z1537⟩,Z2255,Z2892⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3265,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1035,Z3938,Z1035,Z1035⟩,(R u114 Z1733 114),Z2395⟩,⟨⟨Z478,Z3372,Z478,Z478⟩,⟨Z1190,Z4011,Z1190,Z1190⟩,(R u6 Z1918 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3615,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1418,Z4097,Z1418,Z1418⟩,Z2154,(R u114 Z2796 114)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3827,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1563,Z2272,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3281,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1067 6),Z3957,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1794,Z2420⟩,⟨⟨Z526,Z3424,Z526,Z526⟩,⟨(R u90 Z1307 90),Z4029,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1952,(R u114 Z2686 114)⟩,⟨⟨(R u7 Z688 7),Z3666,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4114,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2196 u41 41) u59 59),Z2823⟩,⟨⟨Z902,Z3874,Z902,Z902⟩,Z1583,(R Z2326 u125 125),(R u123 Z3083 123)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3204,Z35,Z35⟩,⟨Z961,Z3906,Z961,Z961⟩,Z1621,Z2360⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3307,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z3979,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1847,Z2467⟩,⟨⟨Z569,Z3500,Z569,Z569⟩,⟨(R u123 Z1366 123),Z4066,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u71 Z2004 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z739,Z3749,Z739,Z739⟩,⟨Z1517,Z4137,Z1517,Z1517⟩,Z2236,Z2875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z3924,Z1001,Z1001⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨Z451,Z3324,Z451,Z451⟩,⟨(R u71 Z1156 71),Z3997,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1884,(R u114 Z2586 114)⟩,⟨⟨Z612,Z3575,Z612,Z612⟩,⟨(R u90 Z1405 90),(R Z4084 u115 115),(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2048,Z2782⟩,⟨⟨Z784,Z3801,Z784,Z784⟩,⟨Z1541,Z4160,Z1541,Z1541⟩,Z2260,Z2899⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3269,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z3942,Z1043,Z1043⟩,Z1748,Z2401⟩,⟨⟨Z486,Z3378,Z486,Z486⟩,⟨Z1196,Z4015,Z1196,Z1196⟩,(R u6 Z1924 6),Z2652⟩,⟨⟨(R u70 Z661 70),Z3620,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1426,Z4101,Z1426,Z1426⟩,(R (R Z2164 u105 105) u122 122),Z2807⟩,⟨⟨(R u90 Z873 90),Z3831,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1567,Z2285,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3291,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z3961,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1798 u115 115),Z2430⟩,⟨⟨Z533,Z3434,Z533,Z533⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4034,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R u7 Z1967 7),Z2690⟩,⟨⟨(R u7 Z697 7),Z3689,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4119,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u123 Z2206 123),Z2835⟩,⟨⟨Z911,Z3881,Z911,Z911⟩,Z1587,Z2330,(R u123 Z3087 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3098,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z3886,Z925,Z925⟩,Z1609,Z2336⟩,⟨⟨(R u71 Z311 71),Z3296,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),(R Z3968 u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1822,Z2439⟩,⟨⟨Z549,Z3443,Z549,Z549⟩,⟨Z1330,Z4039,Z1330,Z1330⟩,(R u7 Z1978 7),Z2700⟩,⟨⟨(R u71 Z714 71),Z3710,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1497,Z4124,Z1497,Z1497⟩,Z2225,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z976,Z3913,Z976,Z976⟩,Z1636,Z2366⟩,⟨⟨(R u1 Z379 1),Z3312,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z3986,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,Z2478⟩,⟨⟨Z578,Z3512,Z578,Z578⟩,⟨Z1382,Z4072,Z1382,Z1382⟩,Z2019,Z2755⟩,⟨⟨Z752,Z3760,Z752,Z752⟩,⟨Z1523,Z4143,Z1523,Z1523⟩,Z2242,Z2884⟩⟩,⟨⟨⟨Z163,Z3247,Z163,Z163⟩,⟨Z1019,Z3931,Z1019,Z1019⟩,Z1721,Z2387⟩,⟨⟨Z460,Z3335,Z460,Z460⟩,⟨Z1172,(R Z4004 u115 115),Z1172,Z1172⟩,Z1895,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z622,Z3591,Z622,Z622⟩,⟨Z1410,Z4089,Z1410,Z1410⟩,Z2060,Z2787⟩,⟨⟨(R u1 Z795 1),Z3810,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1547,Z4165,Z1547,Z1547⟩,Z2265,Z2905⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3274,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1054 u69 69),Z3949,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1757,Z2412⟩,⟨⟨Z503,Z3386,Z503,Z503⟩,⟨Z1207,Z4021,Z1207,Z1207⟩,(R u70 Z1941 70),Z2657⟩,⟨⟨(R u70 Z673 70),Z3653,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4107 u115 115),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2170,Z2814⟩,⟨⟨(R u90 Z882 90),Z3860,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1573,(R (R Z2302 u41 41) u61 61),(R u123 (R Z3050 u115 115) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u58 Z3176 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z948 u115 115),Z3899,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1613,Z2343⟩,⟨⟨Z315,Z3300,Z315,Z315⟩,⟨(R u70 Z1102 70),Z3972,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1828,Z2458⟩,⟨⟨Z553,Z3472,Z553,Z553⟩,⟨(R (R Z1346 u25 25) u59 59),Z4044,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1993 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 Z723 71),Z3721,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1509,Z4129,Z1509,Z1509⟩,Z2229,(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z88,Z3221,Z88,Z88⟩,⟨Z986,Z3917,Z986,Z986⟩,Z1640,Z2371⟩,⟨⟨(R u65 Z405 65),Z3316,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z3990,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1874 u5 5),Z2484⟩,⟨⟨Z596,Z3524,Z596,Z596⟩,⟨Z1392,Z4076,Z1392,Z1392⟩,Z2028,Z2762⟩,⟨⟨Z761,Z3764,Z761,Z761⟩,⟨Z1534,(R Z4153 u115 115),Z1534,Z1534⟩,Z2252,Z2888⟩⟩,⟨⟨⟨Z190,Z3257,Z190,Z190⟩,⟨Z1031,Z3935,Z1031,Z1031⟩,(R u114 Z1727 114),Z2392⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,⟨Z1181,Z4008,Z1181,Z1181⟩,(R u6 Z1909 6),Z2613⟩,⟨⟨Z633,Z3603,Z633,Z633⟩,⟨(R u90 Z1415 90),Z4093,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2117,(R u114 Z2792 114)⟩,⟨⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1553,Z2269,Z2909⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3278,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1060 6),Z3954,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1773,Z2416⟩,⟨⟨Z521,Z3412,Z521,Z521⟩,⟨Z1214,(R Z4026 u115 115),Z1214,Z1214⟩,(R u70 Z1949 70),Z2667⟩,⟨⟨(R u70 Z679 70),Z3660,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1457,Z4111,Z1457,Z1457⟩,(R (R Z2193 u41 41) u59 59),Z2819⟩,⟨⟨Z898,Z3864,Z898,Z898⟩,Z1579,Z2317,(R u58 Z3065 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,Z3903,Z956,Z956⟩,Z1618,Z2357⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3304,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z3976,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1839,Z2464⟩,⟨⟨Z564,Z3489,Z564,Z564⟩,⟨(R u123 Z1357 123),Z4063,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u71 Z2000 71),Z2736⟩,⟨⟨(R u71 Z730 71),Z3737,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u90 Z1513 90),(R Z4134 u115 115),(R u90 Z1513 90),(R u90 Z1513 90)⟩,Z2233,Z2865⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3234 u59 59) u61 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z3921,Z998,Z998⟩,(R (R Z1661 u41 41) u49 49),Z2379⟩,⟨⟨(R Z446 u26 26),Z3320,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u71 Z1152 71),Z3994,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1880,(R u114 Z2579 114)⟩,⟨⟨Z607,Z3550,Z607,Z607⟩,⟨(R u90 Z1402 90),Z4080,(R u90 Z1402 90),(R u90 Z1402 90)⟩,Z2042,(R Z2779 u50 50)⟩,⟨⟨Z777,Z3789,Z777,Z777⟩,⟨Z1538,(R Z4157 u115 115),Z1538,Z1538⟩,Z2256,Z2895⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3266,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1037,Z3939,Z1037,Z1037⟩,(R u114 Z1736 114),Z2396⟩,⟨⟨Z480,Z3373,Z480,Z480⟩,⟨Z1191,Z4012,Z1191,Z1191⟩,(R u6 Z1920 6),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3616,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1419,Z4098,Z1419,Z1419⟩,Z2156,(R u114 Z2797 114)⟩,⟨⟨Z845,Z3828,Z845,Z845⟩,Z1564,Z2274,(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3282,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),Z3958,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1795 u115 115),Z2421⟩,⟨⟨Z527,Z3425,Z527,Z527⟩,⟨(R u90 Z1309 90),Z4030,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1958,(R u114 Z2687 114)⟩,⟨⟨(R u7 Z691 7),Z3670,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4115,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u123 Z2202 123),Z2824⟩,⟨⟨Z903,Z3875,Z903,Z903⟩,Z1584,(R (R Z2327 u105 105) u125 125),(R u123 Z3084 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3205 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z972,Z3909,Z972,Z972⟩,Z1622,Z2361⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3308,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z3980,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1848,Z2468⟩,⟨⟨Z574,Z3501,Z574,Z574⟩,⟨(R Z1369 u89 89),Z4067,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2005,(R Z2750 u125 125)⟩,⟨⟨Z745,Z3756,Z745,Z745⟩,⟨(R u90 Z1518 90),Z4138,(R u90 Z1518 90),(R u90 Z1518 90)⟩,Z2237,Z2880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u123 Z3242 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,(R Z3927 u115 115),Z1002,Z1002⟩,(R (R Z1687 u105 105) u113 113),Z2383⟩,⟨⟨(R u90 Z453 90),Z3327,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1158,Z3998,Z1158,Z1158⟩,Z1886,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z613,Z3577,Z613,Z613⟩,⟨Z1406,Z4085,Z1406,Z1406⟩,Z2049,Z2783⟩,⟨⟨Z786,Z3803,Z786,Z786⟩,⟨Z1543,Z4161,Z1543,Z1543⟩,Z2261,Z2900⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3270,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,Z3943,Z1045,Z1045⟩,Z1749,Z2404⟩,⟨⟨Z490,Z3380,Z490,Z490⟩,⟨Z1198,Z4017,Z1198,Z1198⟩,(R u6 Z1925 6),Z2653⟩,⟨⟨(R u70 Z664 70),Z3623,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1428,Z4102,Z1428,Z1428⟩,(R (R Z2166 u105 105) u122 122),Z2808⟩,⟨⟨(R u114 Z875 114),Z3832,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1569,Z2291,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3292,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z3962,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1799,Z2432⟩,⟨⟨Z534,Z3436,Z534,Z534⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4035,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R u7 Z1968 7),Z2691⟩,⟨⟨(R u7 Z700 7),Z3690,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1481,Z4120,Z1481,Z1481⟩,(R u123 Z2213 123),Z2836⟩,⟨⟨Z913,Z3882,Z913,Z913⟩,Z1593,Z2331,(R u123 Z3088 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466235 ok2466235)
