import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 140203773452495) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 3441003) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200686117051) (lf 128657893703776) (lf 140200686117051) (lf 140200686117051)) (lf 119311441764505)) (node (node (lf 1695919) (lf 141304224653501) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 15435874309) (lf 7315365933) (lf 7315365933)) (lf 55530505183301) (lf 12913153249393488019486)) (node (node (lf 84628054144109948558278664) (lf 9482770506747171569856) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12282388627) (lf 1785873) (lf 12282388627) (lf 12282388627)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 12819112095) (lf 3408183) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184537) (lf 109963645616186) (lf 136902151184537) (lf 136902151184537)) (lf 114912858317001) (lf 131407546245323))) (node (node (node (lf 565253) (lf 111225898279995991730552880) (lf 565253) (lf 565253)) (node (lf 97318121824421) (lf 3449251) (lf 97318121824421) (lf 97318121824421)) (node (lf 9371810785588751483038) (lf 131957099724906) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8265118743802991411352)) (node (node (lf 10403094675) (lf 141304358887647) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 11274616839) (lf 4228259887) (lf 4228259887)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 7969822190145161576596) (lf 3547567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366442385556) (lf 17046683665) (lf 103366442385556) (lf 103366442385556)) (lf 1053962173398221003) (lf 1071984270166999238)) (node (node (lf 106113677910169) (lf 3522881) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911211163) (lf 123158187999296) (lf 105015911211163) (lf 105015911211163)) (lf 119311307415701) (lf 68727060930667))) (node (node (node (lf 79791760533807327459983364) (lf 9445818464107210014896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 3441023) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421881) (lf 68725987057741)) (node (node (lf 10537345173) (lf 70927023808577) (lf 10537345173) (lf 10537345173)) (node (lf 35737416622121) (lf 15033171975) (lf 35737416622121) (lf 35737416622121)) (lf 127008023044291) (lf 106389051217826615441096736)) (node (node (lf 981871590655615122) (lf 3326223) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552530070) (lf 138548666662936) (lf 855785096552530070) (lf 855785096552530070)) (lf 14832738501) (lf 66528037642341)) (node (node (lf 12013838499) (lf 3375445) (lf 12013838499) (lf 12013838499)) (node (lf 106115557187741) (lf 136352864600136) (lf 106115557187741) (lf 106115557187741)) (lf 122610110881991) (lf 1135039063399416012))) (node (node (node (lf 1417373) (lf 141303956185273) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 12482723845) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 139103322218653)) (node (node (lf 100615985504407) (lf 141304359002337) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 10200743953) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485861384) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 3227943) (lf 12684894365) (lf 12684894365)) (node (lf 12416639145) (lf 139649252048936) (lf 12416639145) (lf 12416639145)) (lf 16040730831) (lf 136905372803273)) (node (node (lf 1368103) (lf 3473761) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 126458199326806) (lf 35738356244535) (lf 35738356244535)) (lf 53332287348761) (lf 69826438291535)))) (node (node (node (node (lf 1597573) (lf 8855513644349823500462) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 3285391) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117039) (lf 139653010145376) (lf 140200686117039) (lf 140200686117039)) (lf 119311441666201)) (node (node (lf 270353) (lf 140754468831420) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 16107044869) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 84628054252200188107194376) (lf 3162371) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416606373) (lf 819217) (lf 12416606373) (lf 12416606373)) (lf 1663051) (lf 13208364209916567142438)) (node (node (lf 14966579355) (lf 3522871) (lf 14966579355) (lf 14966579355)) (node (lf 34638710399019) (lf 123157785346106) (lf 34638710399019) (lf 34638710399019)) (lf 132505178579145) (lf 130307900137643))) (node (node (node (lf 1613957) (lf 141303419363561) (lf 1613957) (lf 1613957)) (node (lf 101716168335497) (lf 3187075) (lf 101716168335497) (lf 101716168335497)) (node (lf 35738356162593) (lf 136355548954736) (lf 35738356162593) (lf 35738356162593)) (lf 122610379350171)) (node (node (lf 12013756563) (lf 140754603065566) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 12482723847) (lf 11879702699) (lf 11879702699)) (lf 56630687948871) (lf 9371954918371161194654)) (node (node (lf 1269787) (lf 3326217) (lf 1269787) (lf 1269787)) (node (lf 1396149973103861798) (lf 102264782405656) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6241755211) (lf 1071983720075411622)) (node (node (lf 123705863938201) (lf 3342663) (lf 123705863938201) (lf 123705863938201)) (node (lf 855787295844155546) (lf 131954281152576) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960776315028) (lf 59930565189677))) (node (node (node (lf 7379382255801213173892) (lf 9445818463007429755056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 1105925) (lf 58827831877675) (lf 58827831877675)) (lf 106115691389089) (lf 123709890977997)) (node (node (lf 7822122132367603810436) (lf 70926889590897) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 15435874311) (lf 62125695672361) (lf 62125695672361)) (lf 8486466157489772093574) (lf 106390194929469984315408416)) (node (node (lf 4093878299) (lf 3375385) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 105564391079976) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 66527500738601)) (node (node (lf 15235080355) (lf 3424599) (lf 15235080355) (lf 15235080355)) (node (lf 16980091067) (lf 14631469140) (lf 16980091067) (lf 16980091067)) (lf 122060287959238) (lf 1135037413930401964))) (node (node (node (lf 253969) (lf 140754200363192) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 13422362629) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 8265136760400524181660)) (node (node (lf 118208171532435) (lf 141304358969537) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607913) (lf 12214255633) (lf 132504104607913) (lf 132504104607913)) (lf 110514274869385) (lf 9445746396616225063072)) (node (node (lf 14832607389) (lf 3457321) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184567) (lf 116560447045686) (lf 136902151184567) (lf 136902151184567)) (lf 14966972615) (lf 1117024664621465800)) (node (node (lf 56628540153895) (lf 3375461) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356211759) (lf 138552827412566) (lf 35738356211759) (lf 35738356211759)) (lf 53332287332425) (lf 132507192090831)))) (node (node (node (node (lf 1335443) (lf 1974385) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 3457393) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551866551) (lf 16643981412) (lf 140200551866551) (lf 140200551866551)) (lf 123709622493337)) (node (node (lf 1319057) (lf 2089087) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 16912449541) (lf 15906250925) (lf 15906250925)) (lf 7822338331541218279556) (lf 123710025162911)) (node (node (lf 119307280507029) (lf 3227907) (lf 119307280507029) (lf 119307280507029)) (node (lf 12013838485) (lf 15704342545) (lf 12013838485) (lf 12013838485)) (lf 120410282221763) (lf 128108608643239)) (node (node (lf 8191210140627843104918) (lf 3277117) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455803985946) (lf 131953878499386) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609906966672) (lf 129207851638955))) (node (node (node (lf 581639) (lf 141303419363505) (lf 581639) (lf 581639)) (node (lf 128104984289445) (lf 3416479) (lf 128104984289445) (lf 128104984289445)) (node (lf 35737953509409) (lf 139654620758136) (lf 35737953509409) (lf 35737953509409)) (lf 122060556427418)) (node (node (lf 46731190542357) (lf 140203706269886) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 13422362631) (lf 11745452199) (lf 11745452199)) (lf 113812943986883) (lf 1843297)) (node (node (lf 102814874558611) (lf 3260685) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149973036613654) (lf 117657945423896) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 7315628109) (lf 57731273498697)) (node (node (lf 8265006124671624773776) (lf 3457353) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738222026797) (lf 116561655005256) (lf 35738222026797) (lf 35738222026797)) (lf 1761367) (lf 110016824868412175078228012))) (node (node (node (lf 630801) (lf 991333) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 1089553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171361) (lf 139103053766869)) (node (node (lf 47830836387863) (lf 70926889525313) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 16107044871) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 48933166964805) (lf 123710025212065)) (node (node (lf 4093878293) (lf 3490073) (lf 4093878293) (lf 4093878293)) (node (lf 31339772715033) (lf 14631108648) (lf 31339772715033) (lf 31339772715033)) (lf 5302214727) (lf 62129453998121)) (node (node (lf 1351717) (lf 3178845) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 128657088397396) (lf 12953559197) (lf 12953559197)) (lf 122060220711062) (lf 69826572574827))) (node (node (node (lf 1302673) (lf 1153058409375531192) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 14362001413) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 1826911)) (node (node (lf 7895918115861830975622) (lf 141304224751841) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497287824) (lf 12885426193) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119310502125705) (lf 15772442819)) (node (node (lf 4228128799) (lf 3260715) (lf 4228128799) (lf 4228128799)) (node (lf 12953526441) (lf 12214632502) (lf 12953526441) (lf 12953526441)) (lf 1712209) (lf 1117024664621220008)) (node (node (lf 96218610196643) (lf 3359079) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956063) (lf 15436824678) (lf 69823350956063) (lf 69823350956063)) (lf 66526426865689) (lf 132507192058031)))) (node (node (node (node (lf 1089541) (lf 111225898279995991999184976) (lf 1089541) (lf 1089541)) (node (lf 89464347790445215167578120) (lf 3252619) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200551833759) (lf 131956831289446) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930377)) (node (node (lf 1543675923) (lf 1720445434923302974) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 1105937) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 954875284611965060) (lf 140202699612375)) (node (node (lf 119307817394325) (lf 3416479) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366442500260) (lf 16643981329) (lf 103366442500260) (lf 103366442500260)) (lf 129207314800843) (lf 131407143526599)) (node (node (lf 53330676293663) (lf 3408193) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399648939) (lf 109964048269376) (lf 103916399648939) (lf 103916399648939)) (lf 51132995510293) (lf 1062978719843958954))) (node (node (node (lf 1630343) (lf 141303419347121) (lf 1630343) (lf 1630343)) (node (lf 128104984289417) (lf 3539325) (lf 128104984289417) (lf 128104984289417)) (lf 96718788228421268288241696) (lf 1810525)) (node (node (lf 117108257235091) (lf 70927023841377) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 14362001415) (lf 16040452263) (lf 16040452263)) (lf 127007486189767) (lf 70925010313297)) (node (node (lf 120407194820755) (lf 3211535) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 126454038577176) (lf 101717107859607) (lf 101717107859607)) (lf 15906480331) (lf 62129454243881)) (node (node (lf 2886000675) (lf 3195211) (lf 2886000675) (lf 2886000675)) (node (lf 11658900734477227884572) (lf 13422592072) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1540282755513507862) (lf 139104127639757))) (node (node (node (lf 1417361) (lf 827477) (lf 1417361) (lf 1417361)) (node (lf 129204227498147) (lf 11274616837) (lf 129204227498147) (lf 129204227498147)) (lf 141300197695649) (lf 123709890928845)) (node (node (lf 84023517546408279781031942) (lf 70926620958785) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751783085) (lf 16912449543) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527527676485877828) (lf 141302345490593)) (node (node (lf 10537361557) (lf 3244315) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023593) (lf 128654135607336) (lf 66524816023593) (lf 66524816023593)) (lf 7449862223) (lf 132506789404841)) (node (node (lf 11342749859) (lf 3318163) (lf 11342749859) (lf 11342749859)) (node (lf 16980091053) (lf 139652204838996) (lf 16980091053) (lf 16980091053)) (lf 66526426882133) (lf 69826572574799))) (node (node (node (lf 1433735) (lf 8389500989) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 15033171973) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 69825498701903)) (node (node (lf 1253401) (lf 141304224555201) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 14227767313) (lf 1466531) (lf 1466531)) (lf 128106595131529) (lf 59930162274341)) (node (node (lf 6375596055) (lf 3178801) (lf 6375596055) (lf 6375596055)) (node (lf 16711622825) (lf 136351656640566) (lf 16711622825) (lf 16711622825)) (lf 62127843418185) (lf 1630363545496281162)) (node (node (lf 127005338443943) (lf 3506535) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216672799) (lf 16913219708) (lf 69823216672799) (lf 69823216672799)) (lf 66526426767385) (lf 131407411994831))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203773452463) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 3457387) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691372719) (lf 131956428636256) (lf 106115691372719) (lf 106115691372719)) (lf 123709622509769)) (node (node (lf 927837191354318982) (lf 141304224522429) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307651620) (lf 15436128358) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042054213) (lf 12913288357382309134366)) (node (node (lf 84628054252200188107210772) (lf 9482770506746634698944) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550824099) (lf 1786001) (lf 12550824099) (lf 12550824099)) (lf 8560262138234951729288) (lf 1612349146718330950)) (node (node (lf 14966595743) (lf 3424567) (lf 14966595743) (lf 14966595743)) (node (lf 136901614182553) (lf 116560715481146) (lf 136901614182553) (lf 136901614182553)) (lf 132505178595533) (lf 131407546245291))) (node (node (node (lf 1122437) (lf 111225898279994892218925104) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 3473785) (lf 92919941079177) (lf 92919941079177)) (node (lf 9371810785588483047582) (lf 136355146301546) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 9150593986187843141784)) (node (node (lf 12013707411) (lf 141304358887615) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 11275395112) (lf 7449485359) (lf 7449485359)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 7969822186296669536392) (lf 3383707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1499191) (lf 17046839422) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 1071984270166999206)) (node (node (lf 123705863954585) (lf 3547567) (lf 123705863954585) (lf 123705863954585)) (node (lf 102816351084699) (lf 12885721152) (lf 102816351084699) (lf 102816351084699)) (lf 121510330671253) (lf 62129722712141))) (node (node (node (lf 79791760605864921497911300) (lf 8892402629997261095088) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 3473791) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421873) (lf 68725987057693)) (node (node (lf 117108525703317) (lf 70927023743073) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 15033491552) (lf 62125695688745) (lf 62125695688745)) (lf 127008023109831) (lf 106390194929471084095537184)) (node (node (lf 981886983952629915) (lf 3424531) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 828762948696850582) (lf 139648178307096) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906480325) (lf 62129454227529)) (node (node (lf 15235063971) (lf 3391829) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472891) (lf 138551887888456) (lf 139101174472891) (lf 139101174472891)) (lf 122610110881943) (lf 1135039063399415980))) (node (node (node (lf 1679517) (lf 141303956054201) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 12483338298) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 139103053717709)) (node (node (lf 118208171548823) (lf 141304359002305) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751766697) (lf 10201735192) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614661) (lf 9445746397716005191840)) (node (node (lf 14832378013) (lf 3375401) (lf 14832378013) (lf 14832378013)) (node (lf 12416639129) (lf 102266795671606) (lf 12416639129) (lf 12416639129)) (lf 13893198023) (lf 136905372803241)) (node (node (lf 30239321546787) (lf 3490145) (lf 30239321546787) (lf 30239321546787)) (node (lf 35738356244527) (lf 128657222615126) (lf 35738356244527) (lf 35738356244527)) (lf 66526426882121) (lf 69826438291503)))) (node (node (node (node (lf 1204359) (lf 9372026984762365821102) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447494) (lf 3375473) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200686117023) (lf 15435874404) (lf 140200686117023) (lf 140200686117023)) (lf 136903762043033)) (node (node (lf 401425) (lf 140754468700348) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 16107217008) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416606357) (lf 1187940) (lf 12416606357) (lf 12416606357)) (lf 1486230763086635074) (lf 1612349146650951718)) (node (node (lf 12819095703) (lf 3359035) (lf 12819095703) (lf 12819095703)) (node (lf 11584834534455803985946) (lf 12483067962) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353737) (lf 131407411962059))) (node (node (node (lf 73735) (lf 132507192074449) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 3219847) (lf 128105521160359) (lf 128105521160359)) (node (lf 35738222010417) (lf 138554572243056) (lf 35738222010417) (lf 35738222010417)) (lf 121510733373595)) (node (node (lf 801725406134829203) (lf 140754603065534) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879702695) (lf 12483354682) (lf 11879702695) (lf 11879702695)) (lf 98530627489893313900199942) (lf 9371954918371161129118)) (node (node (lf 32437673631771) (lf 3178765) (lf 32437673631771) (lf 32437673631771)) (node (lf 1396149973103861782) (lf 105563317338136) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315497035) (lf 1908841)) (node (node (lf 123708011454617) (lf 3375433) (lf 123708011454617) (lf 123708011454617)) (node (lf 846779546229620890) (lf 136352327729216) (lf 846779546229620890) (lf 846779546229620890)) (lf 118761551593620) (lf 68727060930661))) (node (node (node (lf 7379454313395251101828) (lf 1859763) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831894059) (lf 1089543) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744825) (lf 139103322218715)) (node (node (lf 1237015) (lf 70926889590881) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 15436144742) (lf 62126769446957) (lf 62126769446957)) (lf 8486466157489704943750) (lf 123710025212121)) (node (node (lf 6241361947) (lf 3408153) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558569) (lf 109962437656616) (lf 35737953558569) (lf 35737953558569)) (lf 5436465227) (lf 57731139051561)) (node (node (lf 12013887651) (lf 3473751) (lf 12013887651) (lf 12013887651)) (node (lf 139100906021037) (lf 123159530176596) (lf 139100906021037) (lf 139100906021037)) (lf 122060287959190) (lf 1135039063399170220))) (node (node (node (lf 385041) (lf 140754200232120) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 13422862408) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4765294659) (lf 9298167940976811344028)) (node (node (lf 118209782145171) (lf 141304358904001) (lf 118209782145171) (lf 118209782145171)) (node (lf 7084346957107568115856) (lf 12215001142) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119311039013063) (lf 15772475619)) (node (node (lf 8117414157133615939732) (lf 3506473) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107875993) (lf 117659958689846) (lf 101717107875993) (lf 101717107875993)) (lf 16040714439) (lf 1117024664621465768)) (node (node (lf 56628540137507) (lf 3391845) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356211743) (lf 139652339056726) (lf 35738356211743) (lf 35738356211743)) (lf 66526963769429) (lf 132507192090799)))) (node (node (node (node (lf 1597587) (lf 70926084202605) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 3482023) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551866543) (lf 16912449636) (lf 140200551866543) (lf 140200551866543)) (lf 136903762026697)) (node (node (lf 1450129) (lf 69826438225983) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 16912523388) (lf 12684992677) (lf 12684992677)) (lf 918844288368394372) (lf 140202833862863)) (node (node (lf 101715094462601) (lf 3285391) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685090965) (lf 15704662122) (lf 12685090965) (lf 12685090965)) (lf 129207314784459) (lf 131407277777095)) (node (node (lf 1318945) (lf 3309885) (lf 1318945) (lf 1318945)) (node (lf 1414164371814563866) (lf 136351925076026) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855446076609906933904) (lf 1071986469458690250))) (node (node (node (lf 1122439) (lf 141303419347177) (lf 1122439) (lf 1122439)) (node (lf 128105521160357) (lf 3441021) (lf 128105521160357) (lf 128105521160357)) (node (lf 70922862469153) (lf 139654889193596) (lf 70922862469153) (lf 70922862469153)) (lf 999920078253801626)) (node (node (lf 10182981046450943836164) (lf 2105473) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819226795) (lf 13422878792) (lf 12819226795) (lf 12819226795)) (lf 118210990497987) (lf 70925010329693)) (node (node (lf 120407060603027) (lf 3293453) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957911) (lf 14630977560) (lf 101717107957911) (lf 101717107957911)) (lf 14027432139) (lf 57731273498665)) (node (node (lf 8265006124671624741008) (lf 3490121) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222026781) (lf 117661166649416) (lf 35738222026781) (lf 35738222026781)) (lf 52232775720983) (lf 139104396091627))) (node (node (node (lf 368669) (lf 991317) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 1187973) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728441) (lf 121510733455517)) (node (node (lf 47832447000599) (lf 70926889394241) (lf 47832447000599) (lf 47832447000599)) (node (lf 91882494649641645491191824) (lf 16107233392) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 40136939708425) (lf 123710025179345)) (node (node (lf 6241361941) (lf 3522841) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136297) (lf 123156577386536) (lf 66524279136297) (lf 66524279136297)) (lf 6375989323) (lf 66527500509225)) (node (node (lf 55528357437477) (lf 3277149) (lf 55528357437477) (lf 55528357437477)) (node (lf 16980123837) (lf 131955623329876) (lf 16980123837) (lf 16980123837)) (lf 1777753) (lf 62129856929839))) (node (node (node (lf 1433745) (lf 2072701) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 14362386518) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 7896026202252887867526) (lf 141304224751809) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855301943827363070096) (lf 12886089792) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128106595147913) (lf 15772442787)) (node (node (lf 6375612447) (lf 3309867) (lf 6375612447) (lf 6375612447)) (node (lf 12953526425) (lf 126456051843126) (lf 12953526425) (lf 12953526425)) (lf 53331750412361) (lf 1925227)) (node (node (lf 100616656707747) (lf 3408231) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823216705591) (lf 15705260138) (lf 69823216705591) (lf 69823216705591)) (lf 66526963769417) (lf 140203907735759)))) (node (node (node (node (lf 73733) (lf 111225898279995991999184944) (lf 73733) (lf 73733)) (node (lf 89464347826474012186542088) (lf 3375481) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7084410014100092207262) (lf 136354877866086) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123709622395033)) (node (node (lf 1812127763) (lf 14093889002892771967038) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 1187975) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 122610245099679)) (node (node (lf 119307280490633) (lf 3449251) (lf 119307280490633) (lf 119307280490633)) (node (lf 103366442500244) (lf 16644186232) (lf 103366442500244) (lf 103366442500244)) (lf 129207314768067) (lf 131407143526567)) (node (node (lf 53330676293661) (lf 3440961) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399648923) (lf 116561118134336) (lf 103916399648923) (lf 103916399648923)) (lf 12544200349672429617172) (lf 1071985919098699946))) (node (node (node (lf 1122313) (lf 141303419314385) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 3359103) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96718788228421268288176160) (lf 53332555767885)) (node (node (lf 10537312403) (lf 70927023841345) (lf 10537312403) (lf 10537312403)) (node (lf 16040583343) (lf 14362402902) (lf 16040583343) (lf 16040583343)) (lf 127008023060679) (lf 53332555735073)) (node (node (lf 120409073901723) (lf 3244303) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 128653061865496) (lf 105015642841239) (lf 105015642841239)) (lf 14027432133) (lf 66527500755017)) (node (node (lf 1306066984232058915) (lf 3293515) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 11658900736126696652828) (lf 126457259802696) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 1540279456911376406) (lf 139104127639725))) (node (node (node (lf 1679505) (lf 2039929) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 11275378728) (lf 129205167038635) (lf 129205167038635)) (lf 141300197630113) (lf 139103322218709)) (node (node (lf 87421443301523) (lf 70926084087873) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849709) (lf 16912539772) (lf 132503030849709) (lf 132503030849709)) (lf 99135164195684672269221896) (lf 123709890961569)) (node (node (lf 12684861595) (lf 3277083) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023577) (lf 131952670539816) (lf 66524816023577) (lf 66524816023577)) (lf 14027448523) (lf 136904835915977)) (node (node (lf 11611185315) (lf 3375457) (lf 11611185315) (lf 11611185315)) (node (lf 16980091037) (lf 14631485526) (lf 16980091037) (lf 16980091037)) (lf 48934106603545) (lf 69826572574767))) (node (node (node (lf 1695879) (lf 68726792364093) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 15033475168) (lf 7315267629) (lf 7315267629)) (lf 15235375299) (lf 69825498701855)) (node (node (lf 31338296188951) (lf 141303956250849) (lf 31338296188951) (lf 31338296188951)) (node (lf 1466515) (lf 14228267092) (lf 1466515) (lf 1466515)) (lf 128107668971721) (lf 6778560549)) (node (node (lf 6375858207) (lf 3244337) (lf 6375858207) (lf 6375858207)) (node (lf 16711622809) (lf 138550679928886) (lf 16711622809) (lf 16711622809)) (lf 62128917192781) (lf 1630363545496281130)) (node (node (lf 127005875314855) (lf 3539303) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691405495) (lf 17047437438) (lf 106115691405495) (lf 106115691405495)) (lf 123709622509781) (lf 131407411994799))))) (node (node (node (node (node (lf 1204357) (lf 9372026984762366017742) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 3539307) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691372703) (lf 136354475212896) (lf 106115691372703) (lf 106115691372703)) (lf 136904298930391)) (node (node (lf 1187857) (lf 139104127525053) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 15704342533) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 123710025195735)) (node (node (lf 84628054252196339615170568) (lf 9482770504547611443392) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550824083) (lf 15033171985) (lf 12550824083) (lf 12550824083)) (lf 8560262142083443769480) (lf 1612349146718330918)) (node (node (lf 10671579287) (lf 3473719) (lf 10671579287) (lf 10671579287)) (node (lf 9150449853405433495704) (lf 117660227125306) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 123709085573321) (lf 130307900334283))) (node (node (node (lf 1220741) (lf 132507192107241) (lf 1220741) (lf 1220741)) (node (lf 128104447402149) (lf 3506553) (lf 128104447402149) (lf 128104447402149)) (node (lf 9371806279240076607646) (lf 138554169589866) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 9150593986187708924056)) (node (node (lf 10403111059) (lf 141304358756543) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 12214255623) (lf 3154468903) (lf 3154468903)) (lf 47834057990211) (lf 9371954918371161194702)) (node (node (lf 7969822190145161576584) (lf 3178761) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772698647) (lf 92369177608216) (lf 31339772698647) (lf 31339772698647)) (lf 5436448843) (lf 1044962122311188646)) (node (node (lf 123708011454623) (lf 3178821) (lf 123708011454623) (lf 123708011454623)) (node (lf 855787295844221098) (lf 126456722931776) (lf 855787295844221098) (lf 855787295844221098)) (lf 120960776315076) (lf 62129722712109))) (node (node (node (lf 110512261243017) (lf 9445818464107209818288) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 3506559) (lf 1400875) (lf 1400875)) (lf 141300197744829) (lf 12839492372788570325020)) (node (node (lf 14295441557) (lf 70927023743041) (lf 14295441557) (lf 14295441557)) (node (lf 62126769446959) (lf 819207) (lf 62126769446959) (lf 62126769446959)) (lf 7896134315035445444742) (lf 106390194929471084095471648)) (node (node (lf 981886983952621714) (lf 3227925) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855785096552431766) (lf 100066832859176) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906611405) (lf 62129454227497)) (node (node (lf 11476983971) (lf 3424597) (lf 11476983971) (lf 11476983971)) (node (lf 12685107373) (lf 139651399532616) (lf 12685107373) (lf 12685107373)) (lf 119311441649815) (lf 1080994218401956012))) (node (node (node (lf 1679533) (lf 136904835801273) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 12885426181) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 139103053717661)) (node (node (lf 118209782161559) (lf 141304358969585) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833321) (lf 11274616849) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125765) (lf 9445746397716005126304)) (node (node (lf 12684861589) (lf 3408169) (lf 12684861589) (lf 12684861589)) (node (lf 16711622839) (lf 105565330604086) (lf 16711622839) (lf 16711622839)) (lf 14966972619) (lf 132506789159081)) (node (node (lf 30239724216359) (lf 3514795) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244511) (lf 131955757547606) (lf 35738356244511) (lf 35738356244511)) (lf 48934106505241) (lf 132507192090855)))) (node (node (node (node (lf 1335431) (lf 9372026984762097385646) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 3408241) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911309487) (lf 15704342628) (lf 105015911309487) (lf 105015911309487)) (lf 123709622493385)) (node (node (lf 663569) (lf 139104060407996) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 16643981317) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 123710025162959)) (node (node (lf 84122774184073) (lf 3195139) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685041829) (lf 15435874321) (lf 12685041829) (lf 12685041829)) (lf 1486246156383649867) (lf 131407277777123)) (node (node (lf 14966579351) (lf 3391803) (lf 14966579351) (lf 14966579351)) (node (lf 1414164371881812010) (lf 126456320278586) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8265082710607389065360) (lf 131407411962027))) (node (node (node (lf 188423) (lf 132507192074417) (lf 188423) (lf 188423)) (node (lf 128104447402121) (lf 3375485) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738222010401) (lf 139654083887216) (lf 35738222010401) (lf 35738222010401)) (lf 122610245001371)) (node (node (lf 1220629) (lf 140754602934462) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 12885426183) (lf 12819243183) (lf 12819243183)) (lf 98531217785703672605851654) (lf 9371954918370892693662)) (node (node (lf 1270031589472165906) (lf 3195149) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1396146674501730326) (lf 109961363914776) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 6241787981) (lf 62129454243941)) (node (node (lf 7084274890716363292816) (lf 3408201) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 855786745484361882) (lf 138551351017536) (lf 855786745484361882) (lf 855786745484361882)) (lf 120960574849172) (lf 62129722662989))) (node (node (node (lf 237585) (lf 1851570) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 1106053) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744817) (lf 123709890977949)) (node (node (lf 30238247673875) (lf 70926889590849) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446953) (lf 15704342535) (lf 62126769446953) (lf 62126769446953)) (lf 1646665) (lf 123710025212113)) (node (node (lf 4093911069) (lf 3424537) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558553) (lf 116559507521576) (lf 35737953558553) (lf 35737953558553)) (lf 5436465223) (lf 66528037642313)) (node (node (lf 15235113123) (lf 3490135) (lf 15235113123) (lf 15235113123)) (node (lf 139100906021021) (lf 14227898452) (lf 139100906021021) (lf 139100906021021)) (lf 118761685827734) (lf 1957999))) (node (node (node (lf 647185) (lf 136904768684216) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 14227767301) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 9298167940976811278492)) (node (node (lf 118209782210711) (lf 141304358772929) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855234388183685070992) (lf 12482723857) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035271) (lf 15504007363)) (node (node (lf 1302559) (lf 3522857) (lf 1302559) (lf 1302559)) (node (lf 136901614297257) (lf 14631223350) (lf 136901614297257) (lf 136901614297257)) (lf 16040845519) (lf 1080992019110232232)) (node (node (lf 56628540203047) (lf 3424613) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823350956087) (lf 15034171488) (lf 69823350956087) (lf 69823350956087)) (lf 53332287332377) (lf 140203907735783)))) (node (node (node (node (lf 1597603) (lf 62129856946225) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 3506545) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200551866527) (lf 17046683748) (lf 140200551866527) (lf 140200551866527)) (lf 119311307448473)) (node (node (lf 1712273) (lf 1720445434923434078) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 17046683653) (lf 15906218149) (lf 15906218149)) (lf 954873085387358340) (lf 140202833862815)) (node (node (lf 119309428007063) (lf 3326211) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416491669) (lf 16107044881) (lf 12416491669) (lf 12416491669)) (lf 120410416439491) (lf 131407277777063)) (node (node (lf 35736342749209) (lf 3350935) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559979) (lf 138550948364346) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609772716176) (lf 1071986469458690218))) (node (node (node (lf 1237127) (lf 132507057856721) (lf 1237127) (lf 1237127)) (node (lf 128104447385737) (lf 3473789) (lf 128104447385737) (lf 128104447385737)) (lf 96716463925156082222497824) (lf 120960977551514)) (node (node (lf 10182981046451145187332) (lf 70927023841401) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16040452267) (lf 14227767303) (lf 16040452267) (lf 16040452267)) (lf 127007083520195) (lf 53332690051105)) (node (node (lf 120409073885339) (lf 3326221) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091751) (lf 123155503644696) (lf 105015777091751) (lf 105015777091751)) (lf 13758980293) (lf 66528037642343)) (node (node (lf 8265006124671490523280) (lf 3539273) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723839311931) (lf 14631370824) (lf 68723839311931) (lf 68723839311931)) (lf 52232641372183) (lf 132507057873101))) (node (node (node (lf 9887797121271134814212) (lf 1024101) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 10200743941) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728433) (lf 139103053766861)) (node (node (lf 47832446984211) (lf 70926621089889) (lf 47832446984211) (lf 47832446984211)) (node (lf 91882494649641645356941328) (lf 16643981319) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 44535120453641) (lf 141302345490649)) (node (node (lf 6241624093) (lf 3162395) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136281) (lf 11275108392) (lf 66524279136281) (lf 66524279136281)) (lf 6375989319) (lf 136905372803303)) (node (node (lf 10773096719422698307588) (lf 3342685) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 139101174472877) (lf 136353669906516) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348821) (lf 69826572574823))) (node (node (node (lf 1695889) (lf 8658067565) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 1785861) (lf 4094009387) (lf 4094009387)) (lf 15235326147) (lf 69825498701911)) (node (node (lf 7896026205551489900678) (lf 141304224686305) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499315) (lf 13422362641) (lf 1499315) (lf 1499315)) (lf 128107132035269) (lf 1053968771877191842)) (node (node (lf 2080595991) (lf 3326251) (lf 2080595991) (lf 2080595991)) (node (lf 16711688377) (lf 128655075131446) (lf 16711688377) (lf 16711688377)) (lf 62128917192783) (lf 61030211084331)) (node (node (lf 127004935774371) (lf 3424615) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705583) (lf 16107913328) (lf 69823216705583) (lf 69823216705583)) (lf 53332287234073) (lf 140203907735727)))) (node (node (node (node (lf 172037) (lf 111225344864161882050265136) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582280) (lf 3408249) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9371810785588751548590) (lf 138553901154406) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136904298930329)) (node (node (lf 1234000593027235859) (lf 14093889002892771967038) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288719403) (lf 10200743943) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 140202699612367)) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101167016476820) (lf 16912449553) (lf 101167016476820) (lf 101167016476820)) (lf 981897982156300482) (lf 127008828350631)) (node (node (lf 53330676293657) (lf 3473729) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399583387) (lf 117660629778496) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237829) (lf 1941613))) (node (node (node (lf 40134926082057) (lf 141303419314353) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 3383707) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96718788228421268019740704) (lf 68725987057749)) (node (node (lf 117108525670547) (lf 70927023808625) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 1785863) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393151171) (lf 70925010214945)) (node (node (lf 120409073868947) (lf 3260687) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 131951596797976) (lf 105015642742935) (lf 105015642742935)) (lf 14832771277) (lf 66527500754985)) (node (node (lf 11208532131) (lf 3342667) (lf 11208532131) (lf 11208532131)) (node (lf 12953559227) (lf 128656283091016) (lf 12953559227) (lf 12953559227)) (lf 12617996333166656798742) (lf 139104396091597))) (node (node (node (lf 1286277) (lf 13872528070709319761976) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 12214255621) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 123709890928797)) (node (node (lf 100615582834835) (lf 141304359002361) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783081) (lf 17046683655) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527523827993837576) (lf 141302345474209)) (node (node (lf 14832345243) (lf 3457315) (lf 14832345243) (lf 14832345243)) (node (lf 66524279021593) (lf 136350717116456) (lf 66524279021593) (lf 66524279021593)) (lf 14027448519) (lf 136904835915945)) (node (node (lf 11611218085) (lf 3408225) (lf 11611218085) (lf 11611218085)) (node (lf 9298023808194401632412) (lf 123159664394326) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287348809) (lf 69826438324327))) (node (node (node (lf 1433759) (lf 14020102025498287898684) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 819205) (lf 4094009381) (lf 4094009381)) (lf 1017924579749298371) (lf 69825364418639)) (node (node (lf 48930482233367) (lf 141303956250817) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550856883) (lf 14362001425) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443769540) (lf 13134568226422339960868)) (node (node (lf 10805829787) (lf 3309873) (lf 10805829787) (lf 10805829787)) (node (lf 106115288604825) (lf 139650191573046) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 1630363545428901930)) (node (node (lf 100617059360931) (lf 3359083) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115691405487) (lf 15033204832) (lf 106115691405487) (lf 106115691405487)) (lf 119311441764553) (lf 140203773485263))))) (node (node (node (node (node (lf 1335429) (lf 9372026984762366017710) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 3342701) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200686117047) (lf 138553498501216) (lf 140200686117047) (lf 140200686117047)) (lf 136903762043081)) (node (node (lf 139273) (lf 140754468831452) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 15704563818) (lf 11611234469) (lf 11611234469)) (lf 97926681115943859833552900) (lf 123710025195727)) (node (node (lf 84628054252200188107210760) (lf 9482761497348356702400) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685090995) (lf 15033573472) (lf 12685090995) (lf 12685090995)) (lf 8560262142083443753096) (lf 1612345848116068390)) (node (node (lf 12819095707) (lf 3506487) (lf 12819095707) (lf 12819095707)) (node (lf 1531963) (lf 14631256122) (lf 1531963) (lf 1531963)) (lf 123709085556937) (lf 130307900334251))) (node (node (node (lf 1351813) (lf 141303419363565) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 3539321) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581121) (lf 139653681234026) (lf 1581121) (lf 1581121)) (lf 122610379350219)) (node (node (lf 12013723795) (lf 140203773386943) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 12214919222) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 8265145767599913156766)) (node (node (lf 7969822190145161560200) (lf 3227913) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307581975) (lf 100065759117336) (lf 34638307581975) (lf 34638307581975)) (lf 5167996997) (lf 1071984270166769830)) (node (node (lf 106113677893785) (lf 3342661) (lf 106113677893785) (lf 106113677893785)) (node (lf 855787295844221082) (lf 128655746220096) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573102740) (lf 68726792478821))) (node (node (node (lf 6198790635083801870468) (lf 9445818464106941382832) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 32438613270563) (lf 3539327) (lf 32438613270563) (lf 32438613270563)) (lf 106115691389105) (lf 123709890978005)) (node (node (lf 14295474325) (lf 70927023611969) (lf 14295474325) (lf 14295474325)) (node (lf 35737416605737) (lf 1106020) (lf 35737416605737) (lf 35737416605737)) (lf 8486430125394151096454) (lf 106390194929471083827036192)) (node (node (lf 1286173) (lf 3227927) (lf 1286173) (lf 1286173)) (node (lf 855784546461073558) (lf 102265856147496) (lf 855784546461073558) (lf 855784546461073558)) (lf 8707854109071898132676) (lf 66527500738633)) (node (node (lf 12013854883) (lf 3359063) (lf 12013854883) (lf 12013854883)) (node (lf 12685107357) (lf 117661971955796) (lf 12685107357) (lf 12685107357)) (lf 122609976533143) (lf 9298240007368015970476))) (node (node (node (lf 918828892453732484) (lf 140754200363224) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 12885991488) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 9298167940976811344076)) (node (node (lf 100615985488019) (lf 141304358969569) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 11275477032) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 9445746397715736690848)) (node (node (lf 14832345237) (lf 3424553) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719529) (lf 109963377180726) (lf 106115288719529) (lf 106115288719529)) (lf 16040714443) (lf 136904835670185)) (node (node (lf 56628003282983) (lf 3539297) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823350956091) (lf 136353804124246) (lf 69823350956091) (lf 69823350956091)) (lf 66526426882073) (lf 140203907735787)))) (node (node (node (node (lf 1597575) (lf 9372022478413690945710) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 3441009) (lf 1384489) (lf 1384489)) (node (lf 105015911309471) (lf 16107044964) (lf 105015911309471) (lf 105015911309471)) (lf 136904298930389)) (node (node (lf 1187977) (lf 1153060608667254972) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 16644087928) (lf 12685025453) (lf 12685025453)) (lf 117111747322053) (lf 140202833862871)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685041813) (lf 15436226662) (lf 12685041813) (lf 12685041813)) (lf 120410416455883) (lf 128108608643271)) (node (node (lf 14966841503) (lf 3522875) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371881811994) (lf 128655343566906) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8855378520966094717072) (lf 131407411765419))) (node (node (node (lf 319495) (lf 141303419363537) (lf 319495) (lf 319495)) (node (lf 97318121808009) (lf 3391869) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738221944865) (lf 138555109113976) (lf 35738221944865) (lf 35738221944865)) (lf 122060556427466)) (node (node (lf 46730922074131) (lf 1153061708313116862) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 12886007872) (lf 16040468655) (lf 16040468655)) (lf 98531217821735768159698950) (lf 9371950412022486253726)) (node (node (lf 120407194837147) (lf 3244301) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 116558433779736) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315529805) (lf 66527500755045)) (node (node (lf 8264866511433774596240) (lf 3424585) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1548349) (lf 139650862661696) (lf 1548349) (lf 1548349)) (lf 990910679573102740) (lf 62129722662957))) (node (node (node (lf 368657) (lf 1024121) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 1187845) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744801) (lf 121510733455565)) (node (node (lf 30238650343447) (lf 70926889525345) (lf 30238650343447) (lf 30238650343447)) (node (lf 91880723694654925561987088) (lf 15704580202) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 44535120453701) (lf 141302345490653)) (node (node (lf 6241394717) (lf 3473689) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023607) (lf 117659019165736) (lf 66524816023607) (lf 66524816023607)) (lf 7449747535) (lf 66528037642281)) (node (node (lf 8338730055520019054755) (lf 3539287) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953559213) (lf 126458065109076) (lf 12953559213) (lf 12953559213)) (lf 999917878962077846) (lf 62129856929895))) (node (node (node (lf 9961593105864873607174) (lf 1153058409375531192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 14228168788) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 9298167940976408625308)) (node (node (lf 6715326495144419672198) (lf 141304224751857) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827497320592) (lf 12483436602) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906183) (lf 15504007331)) (node (node (lf 2214846491) (lf 3195179) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297241) (lf 123157516910646) (lf 136901614297241) (lf 136901614297241)) (lf 8781650092566125297862) (lf 1117020816129196200)) (node (node (lf 88858040197222780681601030) (lf 3506533) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956079) (lf 1785956) (lf 69823350956079) (lf 69823350956079)) (lf 48933972287513) (lf 132507192058063)))) (node (node (node (node (lf 873787397950718084) (lf 62129722499121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 3539313) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200551833775) (lf 128658296356966) (lf 140200551833775) (lf 140200551833775)) (lf 136903762026649)) (node (node (lf 1204243) (lf 1720445434923434046) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 17046741118) (lf 15906349229) (lf 15906349229)) (lf 954875284410613892) (lf 122610245099727)) (node (node (lf 101715631349909) (lf 3350935) (lf 101715631349909) (lf 101715631349909)) (node (lf 12684927125) (lf 16107315312) (lf 12684927125) (lf 12684927125)) (lf 129206509461699) (lf 128108608413863)) (node (node (lf 53328528793625) (lf 3375425) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559963) (lf 139650460008506) (lf 105016045559963) (lf 105016045559963)) (lf 1744981) (lf 1071986469458493610))) (node (node (node (lf 1368199) (lf 141303419347153) (lf 1368199) (lf 1368199)) (node (lf 128105521225897) (lf 3506557) (lf 128105521225897) (lf 128105521225897)) (lf 96718788228421268288241712) (lf 122060489179290)) (node (node (lf 10268876947) (lf 70927023841393) (lf 10268876947) (lf 10268876947)) (node (lf 12819226791) (lf 14228185172) (lf 12819226791) (lf 12819226791)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 102815008776339) (lf 3162383) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 10201366552) (lf 105015777091735) (lf 105015777091735)) (lf 14832738507) (lf 62129454243913)) (node (node (lf 2885984291) (lf 3162443) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311917) (lf 123158724870216) (lf 68723839311917) (lf 68723839311917)) (lf 1540282755513507910) (lf 132507057873069))) (node (node (node (lf 1286289) (lf 1024085) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 10201636888) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 139103053766813)) (node (node (lf 47832447049751) (lf 70926621089857) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318524526761) (lf 16644104312) (lf 97318524526761) (lf 97318524526761)) (lf 57729259986953) (lf 141302345490641)) (node (node (lf 10805813403) (lf 3195163) (lf 10805813403) (lf 10805813403)) (node (lf 35737953443865) (lf 126455112319016) (lf 35737953443865) (lf 35737953443865)) (lf 7449731143) (lf 132506789404873)) (node (node (lf 95119098552483) (lf 3277151) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472861) (lf 138552693194836) (lf 139101174472861) (lf 139101174472861)) (lf 48934106603593) (lf 62129856897071))) (node (node (node (lf 1302663) (lf 8389501021) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 1785989) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 7896026205551422750854) (lf 141304224686273) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1532083) (lf 13422960712) (lf 1532083) (lf 1532083)) (lf 128107668906181) (lf 7315693605)) (node (node (lf 4228112407) (lf 3457325) (lf 4228112407) (lf 4228112407)) (node (lf 12416524441) (lf 131953610063926) (lf 12416524441) (lf 12416524441)) (lf 53331750395977) (lf 61030076604459)) (node (node (lf 100617059377319) (lf 3457383) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216672815) (lf 16644784248) (lf 69823216672815) (lf 69823216672815)) (lf 66526963769369) (lf 140203773485287)))) (node (node (node (node (lf 303109) (lf 111225898279995991998988336) (lf 303109) (lf 303109)) (node (lf 89464347826477860678565896) (lf 3424633) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9371810785588751548574) (lf 139653412798566) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 136903761928345)) (node (node (lf 10134659219) (lf 1720444884026638398) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 10201653272) (lf 3288719399) (lf 3288719399)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 7969714099905612644488) (lf 3514795) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366039732372) (lf 16912621692) (lf 103366039732372) (lf 103366039732372)) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 106113677910173) (lf 3506497) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911276699) (lf 14631305280) (lf 105015911276699) (lf 105015911276699)) (lf 121510599237781) (lf 62129722712165))) (node (node (node (lf 79790579942186610048679940) (lf 9445818464107210014928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 3408255) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96718788228420168508112928) (lf 53332555767837)) (node (node (lf 14295408787) (lf 70927023808609) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 1785991) (lf 1450033) (lf 1450033)) (lf 127007486173379) (lf 106390194929471084095537232)) (node (node (lf 837756402579759250) (lf 3293455) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552530086) (lf 136349643374616) (lf 855785096552530086) (lf 855785096552530086)) (lf 15906513101) (lf 57731273269289)) (node (node (lf 11476967587) (lf 3211601) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187757) (lf 131954818023496) (lf 106115557187757) (lf 106115557187757)) (lf 1540282755446259734) (lf 139104396091565))) (node (node (node (lf 1417349) (lf 141303956185305) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 12214902838) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 139103322218701)) (node (node (lf 118207768879251) (lf 141304359002353) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 17046757502) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485877768) (lf 9445746397716005191888)) (node (node (lf 10805813397) (lf 3227941) (lf 10805813397) (lf 10805813397)) (node (lf 12953526455) (lf 138549740404776) (lf 12953526455) (lf 12953526455)) (lf 14966989007) (lf 128108608430249)) (node (node (lf 774711505958748292) (lf 3440993) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1564735) (lf 14362116182) (lf 1564735) (lf 1564735)) (lf 66526963769431) (lf 61030076833871))) (node (node (node (lf 1695903) (lf 141304224653533) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 1089636) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 69825364418591)) (node (node (lf 48932092846103) (lf 141303956119745) (lf 48932092846103) (lf 48932092846103)) (node (lf 12282388643) (lf 14362484822) (lf 12282388643) (lf 12282388643)) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 10805829783) (lf 3359031) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184553) (lf 105565599039546) (lf 136902151184553) (lf 136902151184553)) (lf 101553901283135817486237712) (lf 131407546245347)) (node (node (lf 127005338427555) (lf 3391851) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115691405471) (lf 126458870415456) (lf 106115691405471) (lf 106115691405471)) (lf 136903762043093) (lf 140203773485231))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x226451d8923132e35f421e4dbd8d4236ee40088a89b7312ec3904db7912a36d667889da9a0f22ac68388ac9b670adc04149c5938a1b246d8c91b13bd36be3aa88668a9f22fc33c86c70a9e22526a2c01f00361cac3b38d449b5b008400d872b1aea13842be8a889b571a142e54d838c0e360a6c9c37510d536062e98d930ba634542e68a79097636024f5ca3113d536a63df80669b4f317c4b14d77999612ec54081e914b235dc1bf886c92a327944a84da5913229a466c8a449b4317c42f68da09b4717d42fc8da194f223fc5464d9f996e276a6c9ca6d0bda17bc53c8a690d1e364a6cec8670ec21d6c6c58a8915021f5444b4d6d9ada2a342e9801f003634544338a790e5617d453487610ece2a2452c88db1a87086c16689691a8610f26cdc76110cd36665248cab10ce19c42e685691b1622646cbc8bb118a231c5488a8914f21d843aa865b098e11c42d24cdb8bea17b466d4d959166348c44c8a810ce2364e25d85ce9b231f743854d8f91ce29e42f68a6d1abe32aa6c6ca790bda29b465586711132362e520891b13060ca26c4c48f0b49361e4bf8d85947a265a6b1ccab10d6219c3388d571ac535ae2e98d6a9b0735dc4334d818bea29a26b5c8671aee29a42fa85ef1ad535de65c8d769aff246c50f4d7d859a35c26bdc5d3114a172a6bcca1f1442266a6bac7550ec635d45404d6392c6358a6bbca810ece35d60f48a589ae7248c51d8d19113135c652c8d6f8ece33e26b6c5f10bee35ae5368d1514f1156644c8559112d35a61f683289acf1a3c4564d6585ee0e9a4abca2b12ad358e6b1837914b1358e395801f003607a410f8a81059a1d545444d61915a357e34c8a749abb0bf41e183a69ab71d8c5444d5986d223cc434801907a60bd4662831908ce06f4112828d03bd355e4918a3b113135561e9835f08c1354e1e483a69aa30bf41a04d4f86ca21aa6a6c36510d6183c6974d4b91e235265488d4790aa29f26a2c21b14b1350e48e899c9a83137452c84a303f62a0269fc2f506ca0d0269ec91d12d134ee34b85190c6d34e624685a49a6f1d741bf88689a6b1fb44554d338cc6221a517ca31145d34c62ff8d2f94da216453e4d2d91fe219a695c85714d934962ff886c99d70db46754227844e3492687c36911d2101c1a282031a1d34a61b48a4900320bd46628d17056e081c00881bd06320c741e884450192349e2ff886a9a4b064c5248d1314f20674532836911d2101c1a0834508ca0bfc155820699d707ec3ae834319d613046224d23916623ec44b87d51511089e1b681931a2629e40ce8a6511d2101c1a28465044e21a2690c8e919c9347e39587390e7e2a2453488e51a3b181c4334d1b8802314a689c6051a25346633885ca9a2f0bd41af83409a2b17ec689c68f0b95344634d85d09a1f293c5248d0f0d421a8c0414d0f949e29242e884c30e3e020c20588ae9a1b1f343914d0b8c8e18c2684c605197d341e35187f5010534161ea80669a070bd41b083429a0323cc4354cff8936173267eccf1135533ee3028cf986f221b267bc49b0ba133d645e87d510ba225c679ca1b19e328f451d4cef9442283a676c6990ba11286250870299d7292400c830105fe005a4b0ca1912c133a64798ce786d221a2672c37510d1262e491898a99c7293c5248369068a1014201808299c3238c4434cdf91e633761b4886a99b729b453489398976332a487c06f121e24e266cc4dd19af247c4d94955921625540964cd5951a214453e4cd3895216dc2ac8702921f243c4ab812c99a327245108a40999f0dd447e8868999b29a425184dc999717f42e64cc98fda211a663c3d308cd331617a83650685330e3028cc18eaa32fe47d8866997b238c65dc3d3111132e625d86070b9925c64ad8a0912e132de51e89f0996b15040334cb3818a0dec47988f111061994331831b0642019c17d82f903ba16ac00b848b0096048c093817f036132c60b4866d0a6e15143cc4caf91ce18744354cad879e019a648c537192132ae2ff85ca99530a7412749b7936e28a44d24c9f8ad6327a653c8030ad6020a652c2630f35328e3cf877a99431e9c3bc49fd947a27f264fc2bb0105327647288a899371bbc00b4c998a720a2c0334c978a7218d264ac217192727c451e8962992314e44434c8f873618c2646c2530751322e3f988df1151320e06b80d5190532261948705190f2614642ca1313ed320e0f581ed121b24340014c81882a1a8c4584c7f874e063c3184c7d827a18c263dc0d3065531e60f4832898ef1e0c450888898eb1bac4264c738caa019a638c3cd18b131be1818305002d31b63ca879b052e14e40334c6b91ba22b2634c939125b0154487892c98cf07e415e4c658f9e1c12484c9090005318e378851b0f31318650d8c5f947a25fa62ec8dd1155316e4f8870298b31eec3dc806698af146462ac69d0c5d314e17b83bd074d31164258c4498a30fcc44b4c4f89761722626c51508f92436037890d145624e2625c93900dd312623a84730f25311e07285cc988b07ec3924c43818a16aa620cb65187f0d645a24c3d987a2f742f98bb2987b177c2f18bb698770d2418c4c399872304460d872d185130e661c8c0b0e6a303a61cc72f0e82306261bcbdf0bbe2ff22f5cc370bd62f1c2ef8bca8bd717ac2ec8bdc986f2f545f385d5180930d642888531799) (ReplayFast.packedGroup 6 0x29e426d8a950d722994010801d1a8a2a142cd89c312321adc52e8d0f044d1ade67289ad12ca008400f801b0e5636b410d84e114b215f46ad44db8c0a29e42ff8a6d0c0e29a435c8a650042007400d84db1a8a2a1435e859b138624644d684e10e56339226dc60514f217fc536860714d21ae45328021003a006c6a28a850b3627044e18923123228ec4d688990ce21adc67b84da9a8b008400e801b0212252c48c89c31a57166c542c6390c7a25b454846b98042007400d819d150a0424463894b129e2a5448c891d138626c42cd86b914ea136c34c8cf68e1316cc3848d9314c934566b08a948e13032c07e8a710b661c22671cd4f14b91c263848d2e950b008400e801b033a04244a5894d1232246c4e1899b0b3610e431c863d075e222c5484709803a006c65585cd0ce221ac2b48ce3123a253c084819d14f2345454a870907da2a12671c8670e56173424d8021003625a44d884dd14d2353c6a28d8314b91c2624d88671492365c3844c6f88e2131a384c8670e56008400d87091b492a161b28a5c8e13219c3ad87671a9e2a0452c8a5d03d236722d9ca7101fa032c010801d003622cc2d987090c0a17fc303886314f229b45348a8514ca23cc47e8a911aea2a22542c3df0042007400d819d0212252c48c89c30b3618f454888dd152a0f9c1f68a611aa22972384c5b314e203f40658d5f14ca23cc5488d2b11fa2a244748a9511fe29e44598a4f1492008400d8cab0b9a19c424d85690e1229a42be84db135626bc491891b1476277c35f86390b4a29d4238869b098e020c5428a5d0406338a542c8b3149200641f9889514c21f446378c7515091c2665585cd0ad2126c33884bb0e122a026afca7101fa032c010801d0036360454a88e711ba29e4548819d0212252c48c89c31abe32ac536863d0b3536062d983df019635ee1f68d779a7e2972649c7e1112916ce4598a7101fa032c010801d003616cc53288ff11e623a447e8a7915222a545448c930bfe181c5368a691aeb18f42be859b138624644d689dd09b635d435f4d238ce21742649c021003a006c6498a690afa348c536863d0b36270c48c89ad13ba136c35f849b0ce2173a691c57d0042006c65585cd0ce2126c26d8d571355324e6958cab199619c42b4889914762904491891b12c6260c6918c9314b916ce4598a7101fa032c010801d003616cc30285ff0c0e29e45368a69033a04244a5894d129e246448d891d1386277c4d8859b0c7a2a444778a890afa1b1c26d8d758ce233da2d9c8b301fa008400e801b0b662a5447388e514f22a240ce8109129a253c48d891d133626c421e82cd14b233e46b7872b1ae729a46b5c57d09c116ce53880fd019616cc53688b31ad629e44788d7190ae2a426b6c36510d935ae00e801b033a04246b989489ac719c444c45b394e203f406585b31955352e6ab89488b6719c4459801d0036226451d8923129204240ce80ff9a9629e207ec0fd0b6603fa66dc13d075925b61e9888a81ff03fc66a4219924225b207fca7101fe174c065821914ca336c6c9470b8faa1c2a66dc5d3116623fc47488fd1b46368453c8a95151229a45368cdb199612dc6558a81093619c4384c7d5112a28ec52089231236258c4fa8d2314ba35dc3848d450e7221b41bf8a589a470da4671886d03c23512649cd770651086610c8a5d1926348a4b3ca2112cd350e44c8cf113d1348e2e98d4e9927086452e8a7101fe032c6df8c93152a35ec69f4d1f831e0adc2104c93998a0d942e9886d0e560784459801f0036375c52c821b1ae6258a10cca710ba6032c5278a491926347c1ef832707da2a546c088ad11562a0434786a30d4229e404185f50bda1fd45348a6d1512332c24d886704321d9c52c4d1f81fe03f42e980cb1a3e2a546b58d811ada2a0453685ed0bde29e453488670d1e1d843b385cf1512296424d82189a3f03fc2e980cb10ce347c4628a891aea1d846914d1f81fe174c0658d431b06358c68f4d438ba63674691cd991a3f29a42f78a6c992729c407f80fd0196348c1f68d8f1529086600f801b1a3e0b3410c8c930e0d348e45985d31a462a546c088e711ca2a0453c8a890bea29a46b8801f0036347c0f48d429a4722cc2e9801f0036375c52c8d231502336c53c88fb15120b3421e89971336248c48d8a3b12ce365410f875114d1348e6eb8a59116607a46c688b31a4623ec51d8a8912460b344cb843c9baf174c6b78a6914fa17d453c88f110aa2a426d4c7bd1b51373e1a4802100360d5c52c8cc503f621a4540872b0ece29a466ccdcf094633644fc4dd590d234dc39587670ec62a045348a890946374e3ea87029ba3223c14a81de9b9f1cac0f081fb0ece2a045348dcd89461c1a6e5c34901f2205e4f489ab12c6008400f801b05ea331469f8d4f03c2100c434872b1b96296410c8ccd15021d6c3aa8a6914fa2a2427088170df9333652480210036006437f8207002206f418c831d07a203243098ccc9b971cac010801b1a6e1d9c6668a8099fb33f444b4d4994ca23cc6a44dc98c1e34aa6e3c7d50e5a1c126e2c4a30b6d370e1fd8d509b8307ec3914d418042007c00d8cc506ca0784434872b1a8a086c6a08a689afb19d444c45b381a6297406585d30bce17842f285b301fe2a3453c8a691a9e35f46dfc3df1a7d35f645988ff11f6239c5328a89152a)) (q (ReplayFast.packedGroup 6 0x119a37dc6fb1993214458d49d399921372489c0551262244c4e986449bc319c43174ddf81a637761f0832a9b3b18e4664c47f0b5931860f487069363318419546fb9b3a2b9c0e886fb199226c46edcaff1baf17fc6eac85915f526c62e9885915f6184c307861715ee2c1c571874b007a215458f8dd5015a167c6eb831907a62bcc1ab819d0212253c48e89b109ba1384251857d161e2c5c6ecc75511de21a26ebc05b00b20c3c446888b11de1f126eac321063a0f4c1e482f515e62bbc5758357033a0f84069832b020e37464bf8a3d1291332642c8cc915f617fc57f4cc986f62b8c1ba8af306ca2bac43283490ba6034c42c8afb0c26183c57b8b070e9600f40ce81071292253c491891d138e26c42dc85bb09c219d4251857d16462c3c6648b169b9f07241034da387921082677ccef129936760e88093011e368c587885116361d746ce4dcb8f9a1c826e4c19d087d31a6634806e9b7f126c2dd4dad81a616ea664c0950126016c02c87ed19921f244214da39626368c58b87cf0e5a07442e98093011e214442c86fb16362bec1bc86130bfe183c11d8af715fe2c1c0f084a30afa1c1435b84d89b4b128c2be8c5b9032282c51e8c5a9b4707446d0452b8efa1dec295850a87d706641f5843c9b43024c047885116361d8c6cec3790485332604a809311be33226ccc699160524ae4958054921719c43178b029213242c484489b918a0f9c44d4d9788e614d424b4d95837a0ce418e4d3391ee363c68287bd1a65363e44588890cca36a26c6c0a701dd360e0fd82409a0b0f5c6824d8183fe1c926bdc7f103fe1c8a6bbc367067d35d660888110e8630e425d8bc0892315042484d73802a130439087250fe208126b8cbfd0c0a2f7a6b5c541092d34be6978d6116961d145dc4d618ea21d0c5aa4d5f8fe2211a6adc0350072174455d4d59978a1d2c60a4d2f9a5e303a6a8cb1711862c8a6a6ca6b0e9629fa6a4cd450f7e1ef463980671a8f0f5c4454d45910e22241ea8c729a8300f40844d3197d617fc5ec4d2f977e1d2c5ad4d2b9a522eec3a58b569a531cc43998b4a98e7195c6394d15880e22b20d5c37d03560492687c3d3063533f625c872099ef0b8c12141f183e208fa675ca131361338e1f98d7c99b30dec4344cd58dd61c82666c1e1068532ce49189c70b6d27064e08a8c95131f9c64e4a858f3a207a534c675138b0fb444c49c181f629544e089c513b9299633a8d7d14bb33442db4a59944227224eec37b10d5270607d8a551382271630b8d2e938334bc07d8a55149e292400c80c514fa27042d449c386f621b24e0c85519662a424d9ca3d138d2596149831c92830b3410f49198f7e245e1ec88888d7b0f6c1ec86bc902f128c3814709817e04f405546db8b460c7a35ec7bd00cd1ae616e845c8d03008400d874d1ad516d617b83bd063103ee07d8cd4844f0c9c21e40ff80de245c4a040fd927a244c4eb868081f7032c11380d314ba16d41a480fd01f603fc6e78a651b96248c4358a3b13e203e400c8d3f198a0bd42038a951baa1ae453c86bd15220f4c6ac83190db606f46e846bd8196089c0698a5d0b6a0d2407e80fb01fe373c5328dcb124621ac07c8a3b0d72372453c46b99a7e101c54a840507be0bd452786b11afa22e454883d31ab20c6c0af81ae8b6715f436340ff8d7222cc69f8cc507be03fc53288ff11e623a447e8a7915222a5454486751afa28ec49189db0d8e1b0c2be863d14d2184c53640ff86ae29640fd8a8101fe0f7c4598d47152223bc46e8a89152a16cc53486131a5d1ae61a4886d0e5622cc5248021003634fc66282f507be0adc35c8a5906ae299447f88e911fa111453c8a9515120c646be81bd1476081c491875b135635ca35cc72b0042006c6b7875d14d2336454046b793e228f44d545b5844e034c52e80cb01fa1adc67186bd14ca0da4434872b0036007435c8109032603e400f8d17198a0bd440b83df080e100c0f08923152a35644f88dd51522296410d896b123e26cc6668a810eaa1d6c5448a69116e16d235ec6bd033a353453c46bd803a006c08486b9929e24744b489b11a8116d6010801b12c625ac491891f147626cc44c85b509b91ade07f8a5d0d6e06746a446b79166007400d81091292248c51d86b714ca23a454a8dbf1af91ade00d801d0212253448d899b1292248c51d8d3f11660f7c21c8d7d152a23742088a91076a298226dc13d0c6d089e53880fd0196089c07d84db1a620d2443544db89b618142ff860714f229b453486b914ca0d3435b8dbf14b91ae64598021003a23cc47e86b88d6f136c3028a790bfe29b43038a690d7a2a541a6835714ba296467586b715011af64598021003a237447286b995222a2431e857d0b3727142cd46b7916616cc54488ef1ae116ce010801b0afa1cdc3ea8cfd09c1136e4598021003a136c53288ff11e623f453c8a91151216cc536863d0b36270c48c89dd1a321b0a2d9c4db14ca0d24010801b19561734338886d09361cac2d98a690afa13743638db1135d16ce07c875b0ece29641a88d2914b9136e5278a49069a0d5c52e8a591a7e33140fb85cd0b9615a40c78082844f29c407e80cb0b661c2430285ff0c0e29e45368a69044e0f7c35b8a6509b6345235bc6b91386246435b8d768d73008400e8d2a89b70f7c6bd42278c0e29a42ff8a6d0c0a) (ReplayFast.packedGroup 6 0x21647728885099e2e6c5378432899f17fc78044338f3a36a40b4849b0e563bf44458d8f0c72059c5d88bcb08661bf40e88321063e21941bd8d8d0b9910ce26884cf09a61b0435f8433043937e66638c8b1bf2020a77dc7631bf937e647286a311521f340c58cab0832102c64583df1ab63c1c77e85cb0ba2182c24d84c708f221347868df9060e21a439587631e222e8c59b8b5506ae3bea788cbf116a23c4442c8b9b16d20d5c48e4f11964e2cac787c34b12393c363e6882510d20d241bc8efb1a562d44784891d1e1721645e74f0990b22da277dcb7118162ee45aa873f123b07a448e87029ab7322c66388e50b621a6445688a91512356c3fa8083030e062c31886370ba2195477d4f079916331c47287ed1d5236bc3aa88ab0d4617043938db3806e36ca782c7f51e07104c4554c8b8d42322a780cd8f1dff009401485aa9dfb181c6cd4efb88ee147a77ccabf01053bde20c88ac9c33210442387bd0b19375e2ff85a89b9f20d42c6853d110d331e4728093012a389c6ed8b0b1dee375c45488ab1c8a211c3b18e27111601cc0388a9b198e386420d88650b860bd41a18dcf1099375e47288251bae219a77bc8e51c4e3bd61e4888a9de7106435188ac9de32b5c0414eef83161742514c15b0c6924de51489369ddb11cc28f4eeb97ee184c5da4ee9804a05946d446bd94fe1af2772cddb11163b941ed8da91dcf009401485ac9dcb29bc35e4ee38fda2c5a770c8b1115210044834edf96363b764288b0a9db710441a34ed99d922bca76bc8dd11513b5647288669d471d847514ed3859a208a768c2fd109927b651089ec9d9f29642db4e27960639743288e269d9b0bdc7594ecb94822536510894c9d733ae45214ec991e6331a763c8e910d53b1647e8dae9d8723f46c94ec18f2218da4d7ca21135d3afe2fe8c4e9d7b260c1954ebb817e0c6a4c4c9a313113ae664287029d6f1e441d64eb58faa1f4458786eb16253ace03880571d6302a409f4eaf8fee22a2756c2f510993aae64d8dd3161d3aa646f87ed11513a9e2db87031d4b32144e54ea3812a023c54d80750a0a141c24584ca9d4333cc44a4e9f812a024c3e687dd108a1ecc5894e9d8792106a74dce8913393a6604a80930f9a211472287b3161e1f745894e9795ce1d9c2824e958e5a374c71788989c6b177471a4e93812a024c3ce87a710861f945894e919afe2172747c7cd0f253a362fc885c9d171f447308e0e9d13284c5084e87894615f426c4e859cc616da741c2fb10993a061f388969cff1f542518e7d94ba225273dc0d3069a387c1f68e799c520caa663c09301220dd46634e778656320c194493b927601ba73ac86508c939ce6da86c2943f067446c86c3143e2172738c8e31a29278e4f289e29cdf01c454d80c5017e03ba736c013027a37ea735c2f7109939a6048808f06f6185c72a4e67833a387c73186c29ccb23a40498091080e0da42324e639366276a6ccce5d1b32389c03a80710ca2196c3534e61903228ee51d8e5f947a282a72ac0c5024d36666cc8e551cbb2c7c72dc85516153966433886d06d2240a72bc36f02493956713807500e2194432d86aa9ca71d745734e518f9e1c0a727c8d50afa17cc35f4cff819633fa726c3df1155247e48f89e292ff25fc4f883290e0a0f7c3e688aa9c9702fc18f4e499b62213248ec9f7123a2614194478d8f1a0eb2723c60b13b9391604a809311de390e3aa8846923727d448d8a411129390625d875b0c0e141271fc60710d938f60ce86c29c771cac3b38ae71c7307a43824e378bd238d62be86be9c6723141f68d8b138938c652089839442260a717ca411c5b28844fa4e2b8dd61e4a48fcde7123e2852714c9cd13ca261a6d8c01100261bd264dca9b14a61bb464d4a1f9b62287a713ce2315f53896166821c9c4721645854e2186f6049a70fc0d30b71386e0398059115622a444488871c360e5413281cb1c3b07344264e1b80ea016c3cb87950c4e11ec28e4e1990d6110403980710792353c20d4e17812a024c3f387b310893856166881a9c27070c4264e118126023c1b68d829c1f1f4444a4a69918e29a2706c6510c5d382e1b683429247248c5718dd50c2e3322704c3af1119248e4918dee9bfb0de44344923924637f4428885916362bec46e859f1115381e39587551bee2c3a702c2010e51380e10087249bfb248c6fe888b0b3e3752700c64b111537fe0ce85b29bfb2c0c491805b00b237f432588f50f8a22326fec8b316262c8c49180f90ba601d4039805b00b2015c5298b0710a22c6c47788f3162e1f1457987d1111a067431c859f0192004400982fb0142099c28f83ab0c6e2bbc33886c31b6a226a6fdc51f0c6d37e646f88889247248c6644ddb91be221a491c9231bb5368637a884c9247248c58389a18c1e3752491c0f91bde16c405680711536015c42c8afb062e0c4c05f83c907a6167c09f80f112462bca4b4ca470872248649089a09247067442c8afb0c262bdc37d85d312d22b9c49186710c622c0a4b4c093011e016c02c82431b42217c3e2888692471d2c01e8357021225244a78923123a271c4b485b90436034c0f08cc515d537de2518df58fba1c0a6f9c675112937c60ce803d06ae04226f7c855163d37b62be88cf104537ae1b282f5063137a62be88189bcf236c2be88229bcb1f743824de386be))) (q (q (ReplayFast.packedGroup 6 0x18c09f4d5d804e00941904cf5807200dc3944adf8f262acc3e54adb8e5a2d5a56bc6270ca62acc0334ad3817e2b3e18e831b15970a4c0ef4ac78a36144c31384930b492b0e3098abf8eb621b255dc3e1069610da55bc51b08f92ace3c9828b0f352abe0ce8357087d2aae1f0834b03d20ca46c38436954f178470f4aa38d8a28444114a9b8dda35ca39ac73519e92a6645c8df295271cb46e940179516005a543ca731535296e5378a989493299c5244a3194be28c2515ca931455288653d8a2094332a3c50c4a13952e284a504ca871411279653589e493b3295c4ec49cd950627324ddca7f137526e652d89b89347298c4d1499594ee265254fc3fb1ab9020e5298082931f294c4c7498d94a22632019c023006525de00c8976949b0aa47b8404b8046012a023c023008d012601180488083021c020403f810e00fa021c087008501060158040807f00ac01f40438056010a041ca4d0105003e0078082801b0034041400b8016020a00bcad3002d2a6e55d801695332adc00b4a49955e005a518caa7002d28ae56d801694432b0c00b4a1995ae005a509cadf002d2826567801693cb2acc00b49d9953e005a4e6cacb002d26ee563801693732a8c00b49a39556005a4cacabf002d263e54d8016931b2a6400b407980f2005a03bc077002d00e601c8016806f00dc00b40338066005a4bbca49002d01ee03d8016806b00d400b4055932a0152001c995000525d64ca897492532654494406f93b201ba4b7c9d9137524c65048930922b282448a4911943224424afca1912bd251e50c8946928b28644a249279432249a4aeca2b1371254e515896e813b288404e49439462263249fc9a3131d24f64d18952926b27944e6428394260a0a0ddca1303750a0e4bb8282837725740dd409d92860272037c93f00dd24c649e806e80ab24d402a492f925e015248ac93100a9000e48a8002922324440014ca58de632926b9c00f1ae5320e0168c829ab700e46ad4e49815239226a4c8f71a913a8e3098ea29b2b0bfc6ca4e1b91ba386a783c2ff1e0d3ce61c18f389aa70bdc6a94d7b8dde35ea6c0c6ef1b011a062f98680994f00e465342d381160b4a168c08b05a10b5604582d48167007405942cf81160b3a0eac01f03a9036601680d883df00bc0f744ab806212aa257c031095d12b601884ac890b008424240418036010201fc01b007d02d600e80b48aff02342bf40438036010a7a0c8f31e813dd61ba85b49ee3024c7b8497f812a25fa637c03918dd385e46f8e16892300a42484e118eba38426b5c0291ad5363601a8d8c8b2702542c944cb8072132a262c0390989132601c84c8898f00e4263449580521252025c0330095165604a85948b1b02542c64591812a16422c7c0950b1d032601280c885db024c17642eb81260baa178c09305e10bce04982f2835b02440d641b3812206ca023c033008d06d604881b4809300cc0244ca984e232a20d7c091035d327e01c8c9e81df00d407740f1806a03c207ac03501e903ce01a80f2841700dc1054205806e081207bc03501ed0bbe04982ee836302440d84209806e0822106c0370419081e01b8206892f00a424b44938052124a24cc0290931077e01381de9e4b02447924eed8a6a3bb26cbc0291b2d3dce0ec81dd04cd3dc614282ee9edf0bf478b4f6d808a04927b5c5190f313da65e6885117a93d9e26187289ecb28ec44b4f63908215844244f6187be225a7afc5190dd61fe43c94f5d8dd61ca27adc5190add3d666da86c69407284c5014f57808a049a7aac7890c6927fe51889fe9ea7055c2304f5190961c8a7a7c189074d3d363da87b700cd3d2e12d83a4926f24dc0374f498516099a243c4df09c211ac2434f478cf6226207ec0fd00dd24ce02a89d912653d16420853f108d3d0e45b857d1cc237ca508ca11142627827a0c3c311113cfe3b388689e7b1e7c5e84f3b9476206a79cc0450c3e049279bc6390d853cd60698b2e9e67334470f4f318c3e21b2797c287074907ae0f5870490df1d9c303886e9e5b1f7444a4f2b89661722794c69911613c9e4a481069e47126c7914f2582fa055c0d74f238ae213fa790c76310d1272651089c90b71397e40c89f19cbe27c278fc7671c7d3c763b3886c9e37144c5e44c6d875a0e940ad8c6c8f8701bc49b89248f831f0403287c29e3321545eb4f1783f60cfa78ac7451c293c4e1f9838e9e23314444b8f0d87ce2d92783c201068d3c0603180610f893b96328888b1cf318c4317829702b632440334d8581a639e470c441f8316063c655441d883e01f420e49c7869a067470f84391b0a271a75cc67f11313a767308c509c071bbc7014e1981a617942dd4df99d72225a4fac9f51442290444b4dcf820a040c0ce8b53007a2eda6adc4c50aba15ac4214d078cca198c0334cc78cbe19840334c8b8ce61b1c2a685b6947b114c222833e93ef063c21049e9863a0c640b280c892ff14fc2c644339ab62afc21946c187a63a72268c34b099f0f8419444339916331c4728d071916239477e8cc71bf21fd415688a90d1e38643b18d5b1e0e2fc46ad8df9082e2db46ad8bef16a237e420488e508660d241a5835110d6182c595443383d237e415687f511ca331c454868f19163bf470c8dcf108a1cac3388417081201f41ef832912fe261451e8a1313d2276c4b189f70e0e) (ReplayFast.packedGroup 6 0xcfa0bdc031125a05ea87fc9f1103543f61b985b4a1f7061407750f98dda1bbc504417b8aaa05ec625449d893a16ea87bc1fb06da08fa656cfd519593f0e4258fc2a1eb123c85750f3801a003c01a50f18b9a15a463750ef8bf217945f34b038c1e337253bc64b160629da876c08d010e138457a4a7794ee331a875c2e7108909ce47a888a84a3196c3238bf8836f06dc13982509cfb1f6424f8e7ca1d31d045aa50e791e2196c2d786e90dc6157c29d886709ea163a872c4e721c711c424950e18c8e16a2815d02b207d437e40b8a6aa1bb192c53b50db88ee158c26250d99c5a205a86bc0cb1b562fba86ac8951c1e1f5460b43d59fd619841ea50d39d122062868c08d011620821fac3f5219b1f6c44b50c9a19a4322867c025005229bc32d85aea19b024404a8d990dd1432e32d85a887ab3fac81d83d5198d432604880950dcd431e3aa886ca18b0d5c84244af8bea12ba84dc57d0bea409c2bb86c70c86426a861c357033a10f2860c609203142fe23990bd8a6a124a85dc3e720fd42e6493892ea16f128c2de50a3a146136285ac49d0b6d42ce0cd81530d8542c605685aca15f17f42d250ad8c0216a2855c6510b5142a629a8634a14f15f45a54fd7811a3f5a852c5bd214726cc4d550a18eb636e255fc61f157d395e072860b1cad427e3c9887f0c5d313e3038c4ea13b0f9c44c509b832e31a284ccfaf0c69422e845862ea12f0c0442650958bba15f471a814f0d8d424e2bc87a31031424617f908f8de62132846c03d09b9422e0c486348a5b1b1c29686c2a113080c394508792862662257c03d09be12bc2704ff7806200ac7fb8ab0a10b0f9c84050838a661632840c3b520ff067421c507d8c7a2f2283dc163024d05d60ba809b025941e600689b8a0ef003450c507593c61b0a2bbc6410aed41ce3ee8c1a8ae715cc36340fb8bfe185c598401d803a006c07d8104a0e3026c2dc506f8c164062649c67d14ba324a81bc651110e222c81b8e78a0db120c26e506b8eae36e2834c6750b71419e5ff90658fba3002831cc030fa230026c5cd8b112d41860e282649a33260451f832b1132032c68c505fa09231646a2505d975e0f845be5059a0b208042e886972081416e30484bb0b99416610084c32081415e043808b043d41563758794a0a7120c37e50518c0e3fd2827c7d5174925c6096897104a1413660787d11819412e5d387d11751412632b8d46a05f0e0481750478c0e141a161c81b10320b0c7eb50458de609643ca504381a62c92820c00f001600da81fc03d09c140f63d6857b103140de1eb8d051922150c31a90370b5939e64458e79110d40ee62c8888a07315947764ee5a0620e3a514c6511116221c14b8ee71dca28a40b28067192218d481bc0a11f5d28a614b86511dce16a42d686130a86124c0338473145140d63f28720a0671f446285031927e291a817c60b10d540b65ff87d5180540ae675894ea05318ec2bb50278afa17d435f50258ce2032c6554a0780aa281a257c46b095d3a2e3cf857d1d15408e2be87d1103140862ff8866a03f2c345648c688ea71d4c5dc501d807a0674083501b8c02406607285ca8aef15dc35f50178fa22fd280ac2cd086d404e0728340a02307a46f2500f984215f45de500d93c61afa805d00b1796175c5db500b8baa17745d850099242291a803c4a31d4d40161c08870a0070fcc19550018ad613127ffc2cd1bcd3ff6425834085071d54434424983a60ec4163824905053fee30b8ff986de21aa3d4c6170f513fde2be84de9feb1d6c4334ff3811a02243634ff19fd619943318c591a0a22227f7c61f10d53be65818ef89fdb0b3455547a9870221aa141c7a905053fae443888b07ae31627f4c2ff040d12b60188551095a000e00189a89fcf2fec5f68fe58cea2f6a7f1c2550f2d3f862d584710b993f7e35086a3001d3f762af85690a093f6e7df84790b993f665a48745175131b61318c6c9faf15ec2ba8c689fab031c1e8831a9fa7034c2de4fd19fa22d141ae8b269fa30d541a98b249f9f2dd43d38b709f9b06240a04fcb830606ba7e4c1ff0e513f1e7a687929f8b02042b28fc38f362acc1324fc18ad2159423e4fbf807200d42e64fbd831a03d27ddc55f0b251b160ce86c49f7315a42654fab9e1a3eaa7dbc3e707e62d92786c8991f523c327dacc270f4e30527d9cfa916ee383c5ba4fb18f9e1de27d7c189027d3eb64918b0a9f572dfc4e28b629f073e0c61087a7181d3ea61f988989f4f15f401e84de98c32d8460f8c6116f93e96352856d0d5601f40c6880d0e2617327d1c56d101a3e8603e86ac9f3f009c012831c9f3b1bcc354c2f910991a96354807f0d493e6e03d80770d593e6641488330f253e5e378884c9f2b06340784f939f263e542f985f916693e565db85f716593e4e6028b3f0bea2f027c8c48f09fd374e24584fe8bbf177c6e94f8f831a03da7c6c6ed0e411d3e3a2874f18213e2e17c884d03860c627c4c31b06420be40ef404b811e012a7c3cf85168a0d345924f8586ae0d2c5934f838f421eac6064f8197fa17dc59b4f7f9666034c5b645df8bbe2f742f38b349efb16ac0b385a495af36643278ad69ef703ac1a045df8bbe17dc5984121818a04827bcca210bbe2a1a7bbc473091a2b7a569c01105f62b4a7b8c7230e5213bc3b84dd3980a2f9c2f08b3e9ae7)) (q (ReplayFast.packedGroup 6 0x2a2c2198ed514e6437c89cc671232532e652b8025004e46140118009000a001c18e8a83151e0dec459918314ce017465c8017118a2a5c4ca864b0d121b8c4568181035932e65418a8f219e295c0128027230a008c0048005000e0c741bd89d906f226e44598a5f1b5e00a44e681e9065232244c289870f9a321449a8cb9152e379450487b322a132e62198ed714e619c42ed8e1e95074614011918314ce23648c58a7a8047460c5338a57004a00240038005004e008c4c28983190a266c5418a8f063a0c7c1bc837b075e26e44ec8439086e0b340ce8a8b14f646dc47d8029001200140038daf139a1c1c89c8009000a001c6d789cd227a29cc25188670ec22792011c009000e00140118a1915070024003800510a63bfc52d40238046297c194832b0196460c5338a57004a00240038005004e0c741bc837b137227640f480d315062a1c65c8eff14d635345379177007a17bc4cf89e3133626bc4a68009000e001453d819d0212215c51591b9002e15f481f85998b321b228dcc8ef1b5d008e52f832b0196460c5338a57004a008c0048007000a009c18f83af0872064c08f89d901a6067453d80050012001c8bb8a86a31700240038005109e214c8c551b7a306299c52f8a57004a00240038005004e0c7418f8379075e26e421b81e9059a2a0c6608a8aa36b0b348d9c57d104146c613b8436a35f18042d551ad84c20eb285cd0b9007d46ae15d84228107460c5338a5f14ae01740048007000a0f7c1f088ad1156268c34986950d12020a8d4c26108260eb26bccd79087119f633e849f0b6d469e3e88896a34b05fc07b51a38eba21b28b6d16d113146867148e1e9dcf3b9c53d4fcd8ce615ca041cfcd01060ad41d6519f820a3744196519d8c32219a8c4c8fd0ec221c21fcc2050e5105e61fc832b02f22262067c3f9019e0caa8b5c6510b59264648a8990805300a4011872b22d635328c1c005000e00248c19188a337298c1f986752325433e0048007000a296c30790cea3330c74220831ea32f11b4285519593120cb28c9c5e12281112622486e2a323035c2dc518f98be0cb28c6c4a31c3146268c48a2aa317433c5154c8983d24614644518994ae0094013918787a60c7a8c2ca5706923e7a8c1ca57004a009c4278a8f06ea0c728c0c855145545fe1de83a4a2f718bc4ca5173855e0bb20a6c43d029a10da8b2c8e1115138263ce8e0894af0024003800514ae28648b9916522f545f64288a7e87330e64132517b8012001c0028a5722e345c450c4e7d8cfa39f28bcc689115945de6d58994a2eb214450c517390a629ba8b8c84f145545be4298a189dcf002400380050c7218f47738a5aa2db156407e5151a2a2221a8b5c58b0a0d45a60c781890751459e34a8082a2cb00a40128009000e00148a785aca2c71fd43f98082a2c318148afc8ff1b25456639087250fe2081252bca57227a44e2071c0e3036135761c1886a94af0024003800514ae3574515915921b94576372885f0dc1456e1668abaa2b3183c77f51558c1e437642b8a6e9abb295c5398009000e001447890dd22aa21ac30e89d91aba0bd45185157894639426aec86b0ba6222c1d78009000e001419180d307a6299c1a682f714c635741f08a9722820cac3388981132a250c31881291e25455652b88f121ba0c1c44551538bb639ea86ed0dd14ad45463258994a29b049c091817f036138de6e28e631c6d295e0028007001245345158a572272453e3288994a29b215453f514b8802452647488ac94af002400380051dce29bc52b914790ae28aa89bc7ab002d295e52b88f312d9295e17a9137152e29cc53d8ee714de175452f867514ce39ec52b88c700ba00940118009000e001417b837b1f56290452c85b9019604744ca81b102fa44ec31851458ff23f0a8a1c5650c6944de17a88dd11160bdc1e9805d0012001c0028307226e35744ec513f85ee268a89ec5ff1dfd357646e8a6314be002400380051aba21ac1e985d314ce0f841a6913d0ce2450489f8a86a283034c1958987126a16e289fc009000e001434c8994a27b297c6ae83d314ce298c1f083af11ba21a44358009000e001476b88ad057644f420d8a7b00fe062c86f8a870c0e174438984c6a1bf067476b87cd069a1cac0048007000a034c1958985130632144cd843911b62a2c754876121be273289ec60f227144de46e886b004a008c0028caf226e182c7c7811d2277060c0d8513994de216453f51379dae22b415d841b0316060408e5135918e19d47d551339aba222c7138c72a263236c71a512f8bf616a2896c37b2257031418d512980c601843e451278b763a9438351258d6e137a891c1e901a6128c39f803d1c32272c4e78d3d127a262410e810708520cba890c3d907b6019a65ac889110e0f641ed8cb4a23f0f2c1e68d0700ce44762a18886a23728a4328888b110e0f2c1e6854300cd446609a8634a22f162c282511588e2132a889c0d316853fb61d3828907590a961da8fec849f0a940dc824ea22335941d582b31e91443e42680a3060600e2873c8c5113628ec78a44518cb6221c445829721ce019c29f86df0dd21144886c1830359439e0b0816521cd442e1b28cc5067e027c20780f0a21310441d244858a4e1212883cb07001a002c51051058b621c1c0f0833f0686440e20c80f0a06b1bac81a510186ca) (ReplayFast.packedGroup 6 0xcc4c785a50a86124c86e8da918b2005c83a888b106e14148ba80051f7e2a1c42588f311ba23c43b38a49142628844dc8a8b0cea439c89f50dda29e433e06385a8906f00144dd899500f620dc2c888f122e942663e79006a0eb0a5c3e2848f1dcf0c3c2d64c8f800a3b9a4cad14f191e26521ccc28907313e7e14782ee991f001403b888d191e263c18785ad1f3e44841ed853521313e7e00283cb07360f3431a853500cd3b9e2ff8fbe991f18c46478e1982b604fa666c65b11ea221a581c28704c92a2e0028a8a823304644798a8e8233046458183d312da222453982910a8a1f1208cc3d3111600141e98e1908ce263c666903b160601dc44485450f8a0a541908ee7023203146c98effa2de296a773c1af0cb6032270cc375151d35361e981631115333682489949973058c0d74c8982ba0502581c005131e35244ca4a7394e62a3e5378a1895171f343ea8cf5139929ce002898f18b20f6c3dd8a7311ba2a3a53dc31b063e0de40ef4a73800a00d401b8cc51462263c62c83db0f66005c3dc87bb0f3a01dc03c8033142629cc2118a4905de23141f68a7b15160c6c18c816702b2077c4458d53048223c44d1872b0eba1d9c51089cd13ca1f5454bc57d1d392a2e00283db002e26ec01c803300f60dec1bc89d91372077c1668745063e031c0b38497111623c44318a210b2213fc86189e5133a3a246f34a7b800a1eec4c78c5914e629245098035006e331451883db14f60c2c1bd89d915162a3e4458c7313292a2e002887f11e2218c5108fbf0b522a1c52d8a7f8cea175473d4a7b800a00d43d987bb00f2109c177898f18b20f6c4dd8077007200cc03d8a7b10fe2a2c0638a7e9517001401b89bb00663e24120885f0b5229fe42c8a5a94f700141ed888b226621a44358665198e058c0b386ab023a3e242e887670c4129ce00283db00ee00dc01a807914de2864662837511e6222c0b1816708c20c6c17b842494df21444dd43d5800a0f52535c36103bd299e33a86be94c7238444343d591f20f5252fc36707f63dba52bc3670689294e069810294a31d848ce4a4b8c323fd24bdc6192311243e3b188708aab23fc58141d38fee22aa0bcc18501e100663a0885c8013131c2e84007858e074c10b40058012001c002817900320d942aa48eb8196333235ec1e1047d166630788e710d515568be8a18893b3214882421591e621a20bcca571f3d05ce3ae90f682e318bc058c56d0f2502be3fe869d1161020e0b881731131017e15682ee805322c441488ac804f0adc103402591d6101c455401994fe00240038005003245d2011c96112f5006601185d3230a460c5338a5f14ae00940048007000a009c18e831f06f20dec43183af1372276402f8017059a00641ef83e107da00a44d18a9714f6020c0ce88db145622b421f8ee70ce241d44cf40198012001c002805f002e295c0128027063a0dec4ec837913720c7c1d780230ba646148c18a6700322a1c89e86050c0e29bc53d8a6b1a9a067446d803d0afa10e44cd899f129a26bc4f181090b32138200cd18314ce0024003800514ae0094013831d06f226e402f8017059a0dec4ec831f075e008c2e9918514be2944525801901a60cac4c28987130634f44a88935133610d421b819d032a234453d8a2b0c32433c8a08a6b1a9a00f424e8e19043a04142aa81e303ca02bc486405f801200140038a57004a009c18e837b13b2008c431831f230a297c529805f152e085451583c9016229cc8cd8a7b219e2654325888710b21af2058ca57004a009c18f8005000e002410a8a2b0792298c52f918314ce0fb418e837b13b20de44dc83af0046174c8c28a51149644f4302860714de29ec53588c7033a00f485d899b1332265c4a68983128633c40838109065205e41c78559019a02c40f2890e842b00240028007042a2a1c89e90dc842b0854011867522aa29ea10ad18314ce22ec52f83ed001200140038a57004a009c18e837b13b20c7c1d780230ba646144e28a41148e29644908439033a29ec3028e1f14e5017e0118a57004a009c18e88632306299c52f805f0012001c002821507be0f844d188ab1e0a22b48b187e704ce06241d6421580120014003821515162a1a10ac009000a001c54789cd14ae0094013831d06f627641bc89b90046174c8c2918314ce297c10a8a7b0c32448c5354215801200140038a8f139a297c52b8025004e0c741bc89b903d246141bd89d901a60cbc4c1899b130e254418f83af0046174c8c18a67033a10d421c810711a6085451591930ce23b5c3e68c88951f008c53f8a8f14f6183c42c8a6e951f297c8c2802314ae0094013831d151e29cc0048005000e0dec4ec80d310c632e475e899b063e0ebc8c18a67033a10e44698a2b22723aa265cc3df1a692a3e0048005000e2a2e89e8433228e29ba541c8e51b5d020e52b8025004e01761e4831e8047460c5338a5f14ae00940048007000a009c01183e113460c7c1e48a2b1dfe4372014ca5f2306299c1f68a9711ce020a011d1852306299c52f8a5700be01740128009000e0014013802311660c7418f8a83151e0de44dc8cb914560f7446988d1117629ec5458a971b5e00a478289cd19121f3464e869322cd32e60048005000e295c0128027230a008c18e8a83151e0dec4ec831f075e460c5338a5f197229ec46388db152e)))) (q (q (q (ReplayFast.packedGroup 6 0x25404987ed1c8547d62518cb3135519fe662842281a3034433f85b8a3e70d9c78b4ecd8ea2250601e835712813ace02b86311d9a21324c7c0a91d660c0c4c743b7876e10da76fc2f7063d26864d088f11dbd47be28d862e9343268476f50c984ca1e6a4d0d0c913422c2a8f4c07300e23844360510587da31ea83ac31d013e27a276ec1970d853b6623c84c69d5711e42654e9791c2222a40ac79d102a22341d7843680af015c76f4e23868e08ac1a04c9b827a0eaa4dfc84b06ce0d023e4c0b90c4515fe4df857e80af015c5854441817e16b202bc0571c4e016c6ea87c91f5a1bcc3788440921732145218a988f93184c6a885ac80af389c7118afb0b52326c7138e2315f6169423a85a900ae1bcc220c0bf131d015e5858b0f08822c4c6d88057164623746f740578f922c5c3e78b0b0f3e1cb402d8e271c462bec2d284750926110402b8095011e242c42a8e0f163e290452188f31c5a3a245798eab1e2a126c74b47c99c4e388c57d85a90f92326e05f8c9a8f93016c7138e2315f6169423a84930ec2110447288ef0b520254049807300b201d405f898f0de61f2440788429d6b1aac2e54e9991de37ba739c19d1ce5396e23a8496921701cc038807500b619c48f48aff0b92172c48584791df2147c31886f3014a263a71dc7371bd11dfe09e863488831104591886b10ce389c02b805900b638ec58b8eb51cb62c7c443879d0f8a1bac3bf4e3b9616219c713805b0ec238ea220c8671c4e016c2208b170ec22c2c71dcd5123dd11062208e5c9aa311d4249477f96162c3c408837506f20d945798ae70eda2bac78a89f11c751106408886b1c4e01cc038805900b6222c44387c50efe22ac1b286c080af22cc72d8b1f1dba2c6c713888b110e015c3d9877f162e3a6443590c9160e354446d88ab08822bca74cc057161622cc72d8b1f1dba2c6c71388870f662c5c4d08b0711b63b6202bc8b31cb62c7c713888700b2016c02b87c49c0f1cdc8e240579166396c58f8edd1636389c4438057104a219c7d68e2315f6184c24e85ac80af396c58f8edd16362c2c4598e27110e025404988470ec2015c8f7849d88ea437202bcedd1636396c58f8057164610cc57f8e07161e024c04a88b3108e1d8457b84a30e5622a433888ab1b622c2c713888b109601cc03885d310ca21642db8afb139639a424e86c09c0f1fb472240579dba2c6c58588b31c4e016c02b86ed1b5e3eb46ea861320e9015e4598e5b163e3b7458d8e991626224471388870f3a222c04a809300e601c402b80751b62203c423876115ee47cc57f8e0713e627fc3bc8509079204fc88251f3916647cc58388c71db147ce30290c8814f029c42640918122023c03891ea87ef0fdc3ed889ca3e326cc33e51ef8b4a37528f6c1e10e4947ae0938125013e03da8f4c095012219c433a86e1160d479e3178ef8a3cb03142d451e38a0a445428351e187ae31628efc76323bb0db443451db8792476617b83a4a3af1e7c3bc51d5917a225285ecc492179474e5b18b9720222e3a843c343004e0d02248c1670922004c0644abb87c22aec843838ca3a3098c3cc51cb863a0c640b291caa39f0bdc18c91cd878a0f1c03351cb852e019a866c303060a28c2150c2a1219947263ae8cf8a38f0de41bd8046a38b179480351c390aa2dc28e0c69b027218c28dfc5ff0b4946f62a2816900cd46ee17b912aa0d712ec49c906b0e4e3e3406f86ef006d331e8db8661198e36a41e58888a36f222c44383cd1b51467662c83db1115466e2c5860d0dbd464e0fc8722a31723f48c58461033e019a8c5c8fd230b0b9c22f51838d4645f620588aca2ef238c8bac803081222aa8b7c8e91a6d459e575800d0016003c51851639d7e24e48aac18d01dd454617c82fb191d453e44b855901060a8c6255147a28e2eb44608c32a28f22d44668baea2870bec37582f919ea0bd417b8fc30a7211dc3908729040a00863ac87ca803f008400f86fca28302fc0638140a27f450c318513d95c60034007800b13b144e62bd863b14cd44ce0cd863f0d8544860c580f0a23f22b47ca8346a237443c194832b03d2034c59c4aab859a236c555510f98f22f82882c6351df132d61658c68800b001465a50f7800a446a879c005223d32b60028caca1cf001489050df800a43ca81dc00520753fc60028ff0a0bf00148874451800a114273cc0051cf14166002905e9a8b00146a25041800a410281bc00520b13fae00290369fb700147f54c6d800a31b203cc00500f13e6e0028f9a9f8f00147e34ad7800a2b5a03bc00500ed00d6002803480f7001403d4037800a00da7dfc0051f7d00e6002803899eb001467a4f4d800a3f6a683c0051a0d331e0028cc69dcf00147a649e9800a27a26c7c0051b1d36a60028da89a6700146994d05800a34126a4c0051a9131ce0028c729933001464c4067800a019a62cc00518b131c60028c709b3311dc3588d9900e201d426086a71d9a18d24cac16902ba0ea241bc9bb106e26543099174932b001401b80391096437c39289cd106e174c4dd914f13ca265444588b314de286464786170c1e23bc47988dd150e276451080171492284c251857d033a19d45498d9f0d8d26568a7899521ba3b9a86fc837229e2654547861310be4374773888aa1bb150c2495075892616b241bc0051376453c4ca879d0072) (ReplayFast.packedGroup 6 0x366637590f89a530064006800b001e2732686c019001a002c0078a4899fb33f45914179814a05e2664c62f17ed2c8e00c800b001e003467a4b1f803236ca58dc00d20812c5e5eb8c3320d22fa2589c3c311152c3e1f98328961702b418d4b0789361c1a00cc01916152bfe4a68967020e23ac10d443188621b1a57dc30310992bde479888695e7182c4e149d393a616b2577c6751c1d2bae17e8411067d2b9e33a8ae38b7a293e6688d7c93df0bd407283630685274e188884c935b0bd44f490750022421a4d0c013027d26463a89022931f0ed48ad4923818a21be1bb831c8f870dc418c46fb81e23312240c1c7040910ce0e3884c8773078468642a786ca21a2140d19513f5084647e900482f723a43d440959d123b4a049c4771f8502460df81de811f0f24446408593220ee201fc7c3007d01d630a85a880e307cc19f405786ee18540628f56803300647348ae28033024459189a1160e0064587807113de335c042885510b2214458f8afb1636389c445805b15e6015c58b8e1708663a8c77d8aff15ee01d45738d290bc2128c01e892313a502160488b231bde2374664407180e237ba039c401115501c66ea8071162e02445918e271c2e237c44580730df601d64288b1b0b520c4c435407380322c3c0388b171baa01cc57b873101222c8c46f8e27110e1e7470b86fd08fe0212039c0730c263322039c07301222c8c76a8cc880e71d8466440719bde02445918e2710a22c6c02d8af300af268458388db033a02445918e2711ba221c4458057075e1e7400c8b0f0e5a01cc03883c915de391457586c107c222ac21c87cd133626744c18e8918f63c5440c8aff15ce15f41bc886f15ed0166008805880af015c1e98af3069a3ab4575405b91c625b202cc1bd13d100666ea8cc900322bdc71380911646015c04a808f00e6016402d875b0126184c43385070a0a237424587cb00ea1fdc3ca872320c2417c2d4407580322bdc3ad8613012a023c283848b1c4e015c039807100ea3bb477c8635131e213200cc0191bdd02162d28fad0b5900664288b1b003208444d68b1716262bcc0428ae71c4e0244591805900b6237444588870f8a47a40e9408593422c1c46d819d0afa17d40428a4f06ae00f4166920b043a25ac69e896712a2335c4ce8a0f021240fc26f8aaf2186208c410815109020a04153817a962737bc4288ec9163526b60488b2301263322108c09116461d1c3a18b1b162e024e4728e4280330244591805703c2479c57b80190e561d0c77187228033078402b80930e4600643aa8cc88033332458b8019141e268458391e715ee15f40f0805701261ca424d87230bea389c3ae8ae7007a137c4d689eb1626366410888db119e484c5794d9981222c8c3ce8e931c362c7a108c0911646078402b87230eba2b9c4d08b0715ee15f4394807510463b4c1088af320a623a457d9211115213146cc8f96962726845838b170afa016402d8b130f8a1e7c8588ed3242900664d08b0723ce2bdc2be81e100ae024459180930e52126c3918e1115d6485c2fa89af1afe137c00c803d1ca62c6a049c09116463844575921723ce2bdc0f08e2713422c1c02c805b0f9a1fb43fb8b1716261f142be879f216220645078d7f1cca00645738b1b0eba024a858c9a1160e22cc4678887163d399601e89a1160e15f42fa894d135e35fc42c903f00322bec23f8b1b237e2bfc06990b1020938464d08b0723ce2bdc2fa8e2701222c8c4288b1b1cca38445798ae7033a1d2c1ab803d24321f343f687f7162e15f446d82cd1042283c4a6896710b2042410f8afb015a1bec2d45219a3ce2bdc4288b1b1c222b9c01e874b01222c8c7328af313422c1c2fa81e100ae1ca4391849b0eaa2c5c2be88db2416137c33889af1dae283c58f87ab1da500662fb88d50031485e1a6835106aa2bcc573916f1635479e0f08dd500ae02445918e27012a023c039807100ea016c4288b1b0c261d6c43385070e46228424587f70a3e479a048ccc901224856579885524273b2458f52118bfe364a907ccdd205e03ba906ce2f1139482e3a5803d06ae0674166857d0d8e277c4f08967135e3a2410f903f0df2379a904c365158539a67348cc8a40f185c863453184f60a0421f452f8a6214bc36445738cf215ca902c2f522013a4e3d58b170eaa3a4a834c5d520d13ace0de81de81230244722c2f500ae2132048caeb01222b9c7229201161e3acc66452038f5e24aa900c34b0e6607a438289fb131235a2759cdef1c8a2bac0488ae706960fb44d08b07118e2164734889715f62b8c5208a47033a260c4908c7b087a2bfc16685ff23722c5a74fc9c9148139166f78aeb01222b9c1f689a1160e231c3e68eb3148e24844288b1b1d3e2c3c7228b17059a430c5718e6990b239a457d4e9f8faa2c5c4778e9e9d672bac713807100e601d44d08b071df2231c4e286711d653d963e88f651e29024e049808f06f2090274cc477098d02460488cc89cdf1ecc443409181222c5c74c8efa812333246ea8aeb13422c1c8fe8af70afa39bc57f85dd24022b8c30b83830121480633a83ed118e06746ab91ff93b61b1a737ce2700b646fc2ff8dd7092611c473785cca3fb184c6b74e5d8cea178463d8e291fa526864d08e5ca3f7436452051f998be31ea8fbc011027d32d61628cb49fd30d047f483449c87)) (q (ReplayFast.packedGroup 6 0x23cc4ca846308be058c1c0806705160ea41d28f2502fa0c143258140932b1514148806702ba26541d382a906060bb43d98266a5f30dfc22f846105c6058c03352f78f2e1e4c0e68264a5eb102c45552f39e0a22ac3f99104a5e3030418d52ef83f60d0a976c08100fe019c0a0851925d60bc43e08298a5d720f44198298a5d30f441e78066a5cf375c8df81650a86019a972c6310c5e04d4971c51300cd4b8666c89dd0c3e1db296fc36f06da011a96ec5ff0b913d2e1e58f4a9d2f196c74b52db8ece184c1b6886ca5b30d8417a91caa5af4b5c595834f164d4b5e1ad835516c94436374910d0dbd4b566c792c325a14b4e30987611da94b4644488870cc6439a134c28904d14b3e20b9234a59b1d6c10a52c991b64b2248dc7dd12363792965c8f31fe14b2616690c2a58f076418c52c59116221c961c7bd21cd400639190010e49097e12f800ca583196c53152bf900622aa95ec83b0dc54aee1d5818702810f061e083bf00cd4ae644692b7879a4ad61e58066a567237c8db4cc791ea331a8d8c3fb067d09f613e91b0a5630d2c0f18d68a55f28fc4a18f12a55b095c1d251e18fd21fac0054075817201d239ed1e116aa1cf460551e18e5e1d245ab4019803247828c5c019231546f600c91bca38f00648e351cb8032472a8e7c019239d331e00c8cc6a36f00648db43d580320f52002c019000943de00c90f6a1e700648794cad803232b2873c01921cd437e00c90dea077006481d4ff180323fc2228c01908a139e600c8e78945300645144d458032351281bc019206d3fae00c8fea9fb700647ed4c6d803231b27e3c0191f8d003600c800c80170064005400f8032003a7efc0191fbd341e00c8d069dcf00647734ee980323ba26c7c0191b1d36a600c8da89a6700646994d05803234126a4c0191a9131ce00c8c72994f00646534c9980323262023c019008d012600c8048993f006464f40678032019a62cc01918b131c600c8c7099130eac1d2818719114aae25c8726a553006458d800b001e003401c8726a54f1ecc3cb52a58032194c3278066a5470314950c1630b514a7e1ad85e710b94a7637786ed14314a6e00c90e711124a6614a831ea0ef006400790769de3006434e869f1de14a5e4558fad068d1f1e00c8d070f8d4a562a185450b594a4e61683ed17514a462e38fbca51f2dbc0f48bfea51b0b3410e89671336263a945c3ed065537e63ea87371bf14a2637186e70a7a163a6b3ce51190e0caa276c68f1ace22a415d841b23d206042e784ed0dcd4a1e47d8efca39b00648e6528585264a0e0b483dca5030a5c14a8320a4ff03041b98f88a4fb1bb437789b8a4f700643ad850109fa187c0235279803231643ca52778032019c63985110c5d41e600c800f20f13f3600c83430e4a3f3439152758ace18dc676862f24e7057489a5271a4e223244658c02a4e330144678c28a4df23244668ba8a4db172c935c09f01dd3d3e0c78f4ea4d30fb41f98bad1eea2e52933c84b0e4a3e34932c2b90409498e2d485ad0c1a124a930c0190cb21974033525d91b60b348618b4106f61d1421b83af163a2b6454881e924ba2e548dd925f90b22f5a92ec8db07d610dc0a68329076226147448c850e0e1c142ab87d71fae312c41187ad1259496e1808011198a0d9404f8acea4b317746e25257913a38bc382520d8faa48346e352558c9e18d2929c8c524a30fb444e524f8032002c0078a72a49b1e643c982b504c9492e00c800d0016003c4d152498f261e5c379924785660992922c0190caa195c873903aa33b00648ce8886a0b300644799058a48727e449a85dd0cea3712920c6751cfd48fe0f4873f0e0d243e1bf88fd121d48f625185e51c863a9675285bca477158c23b851ca4731d743915237802603c291ac803116144d60c29134a467057c0d65231831e061c318522f826a0eaa916c4b70b9148ae6da8d7ca4531fcc4545227831e1b92912c3f30661488e2c786dea44306647eb521f848a1dea90ec1f5047d486e30285c8a4331f74900521781a6449a90ac51b0989484e29b851ea3d3062c20d51e78c6e18bc0ae813ea3a30184337515797221eac5c55135814a04fa891c019115a3f34454510b869a0f8474c51098e621cb45df51058032002c86f50fb8e061ccc3968b5aa0fb41f45f650f983c20afc11e50c58ab614cc2c850bb9b2e18dc317815d0a8219ba858c1f7067d421679c80450362057c0915081882e414a830c6a120bf1ff445450538ffe22aa820c5d50e5a128c241857d21463712814c2bb1011408e00c800d001e002c515501f8a06141429d8496a00b0ab41204fcd8316327a7e4c04504853f1602282409f5b0ae458d4f7b81da172a58dc01916353dde2f28f7695df109c89a4a1f869a44122fbc5f7143d20564618aee900f0c047bd480580320564033466b900a020440346678cce018c3354813902620524e3c5e1138d3dde1a591229c0f1f3c7034f5d85fa442a771c8c721893b2646390ba9d47234c8424e9991a64202749c4751eed39a6540901e943f0d6c50f498f91a2263a732c5dd1f99394e2f49028895b11bc2564e458ada3f12721c73722ad389e3ee88969c371bbc7e44e178de64742708c7f71eb912162fd90ca88db11b42424def85fa44226eac2b120c10e662b18e988397072c1cc4b03837e2c0a6d9c0a521f5) (ReplayFast.packedGroup 6 0x389ca0ed0091dc5502e7c1940b1825506e6a186fd1716303c5b88c0d17fa2ee43e88a96a83321546195415a82a505e3799400a82b01f49fa801500224dc409f93f900c6504e9f78492a82309740e7540f8826105400653f5a7324fd2a06c8b72571502e612879f185550265aa8c0b181a2dc471394079c5e4042a02cbd116d22e6c5e68bd3179e2d343e89200a807226444b93c10faa4f0aa00c2bb05661e529fac015092e365c03193f4a7ff4b2459353f5a7ea4ff60c781870c654fd6008813f0c694f7620c8417001908de11b93dd27ea13dc03f8011227e4fe42d453fb85fe4fa406381db00cd4fe60ac813ea7bf159c4224c3d987a2f045f385dd18094efe9df8c3127be30ca9fbccf11c4d4fd603f8237002a00442498063027e44fa9f9cbeb183e37345e253f19866309448d8c1ca7df13dc2d4443388661ca29f6d0e711194a3e9478b52a607101c98153eb9a0a22329f4d2e927cf0d7c18c53e589ee4f8e27385c8a7bf232c60453dd846e020403f80150022125c6cb849500c613dc09f93dd084a10849ef8cdd11e64e729efc237010201fc6cb8011002a125c031813f27ba1084919888d088a221a9eec69d0c6508de11b8303002a4f743b0849300ca14d429d8e1327bd419e8338e2d10aa37da9f0d3cd18654f7e317856d227e0e5c1818f7527bd419e5208899113e22e483353df8ec60204175884510c20c626fbcc0d17be302c6fb8bb8a7bb44fc9edc397111a4e269c4938b909e4e2a223c44b088e21129dfd3db277e30ba9edc8b5117e301a9ecc373225541ce8398c22a7af30343ee8c0aa7a74cf461853bf9172301211bc303046e4e649c6913f072e04d41d093d30ece123c9df8066a7ab07a448d53d38eda4f461bc92c6a7732f0c9dc8c2aa79f0de418c53cd90aa30529e5c855181d4efe70993bea7931f443bc53c798662fa433a8c06a78b21549d1d3a317bd4f0e5ff867517c14f066168be50cea300a9dfc08105323dd417853afa75e2faa9decc1f174a2ffc5f08b57182e2ce440a93bba0124b229dccc3317d230946038c1d276f490c72153b597ca30b460c8c2127621f7475353b3985a306448d8c20a76330642518bbea75f2f146168c27183e381c5a15399a732023c92f53ad981a246c60553ab8c6a0e5c446939ca74f4e9c61688b918054e9e45b93a6a75330245ec85d517d54e9e4678c08a57330b445d8ba88ab72f9c33a8c04846f156c89f8397026a0e8418192b9091e019c181938d0ed6075c14c8237239d4ae63b487710dde07d40ec81ce8ab7156c95c868724664e9644688870786241295cd2b924654e8e33a8bfca7430c6418f8377019148ce9cc9232a73f303c4288c28a5db2f9c4288bde8ab71a7495c855b08020c0c008913f07420e5c09a862f109a143c2b381c31aa222a43b392eca73b4e6492fd25f18254e6e46888cf17414e6642a885717994e5e9cb9399165e17845e553998baa176c59a539797ba2f1c2f68b30a72b303c9c9c85917a54ae69c9850f25714e4e3199391872e22329c7c769271b1bbc426455b8ab61a743178567115149c69388c2b185e23546035233a71630ba2adc69d0c5e1004483869d00fe0054287855b1b2e124c30690e10dc20314919538b90a2304a9c4cc11270f21546175385879a019a545ca8b0faa1f446cc89cca707213c83b5381801e4dfe811937d90aa26ea9bdc2f70f2a1ed4773922fa39a48ba9bcc185014a03da9bbc6531bad4dd64ff89f2a65b0034996537385ba100c232405d85ee01729b8d13f1dda18d29b7d13f0c6a3bb42d6536d80ce4ba4978521d83b248729b5c54125d14da63fb88b0a6cf213417c82fb00714d96425831ca6c70bec17c9340a6c318048f2535f8c024d6c06285a90a82341c873935d83ba0c8285cc19b033a42e29adc0c5235d4886910843ca6b31dc4393501591ae0d6480a53579d7e24e435186a1220941ae3ab906aa6ab1bbc3768a30a6a7237c96a535186020bfc41b4fa7968230ac7d38c06a45b17f4916534f882e1064007534d83ee0d129a5c5ad022216929a4c6d5269131163af84b518894d2636785a4a68f1a4c8b25345839a3d22955c80125554d0e0708344a683130401c532f833a302213ec27d265d4cfe37787290fde1fc4006533d90a2305299dc9e30d8d4ce62608728a66f0d9c977533581d64c32999cfcd23e523264648c2ca28f0ab44224153975e174c5b08c150e5619c45908a951686216c5e28771007a451c7468a23144a289c124895113c624849998c090c4a067474c85f70b2e0424296815312254cce2fd933190b22f628a3cbaf1166451c46c8c090d9609ce44392c304e54cbe0c7856d05764cb6005800f142509f62b6818f0576003210fc27d058e087a995c0eb0ba14ca62028b1f05ea0d7c201910506854c9e3fd87f922094c965d788d71859257e4af892ea647146c926521fa43e0e92990c2f506c23c5a98fc4c10986002c01c531d801e002c0068a86a6370bd498cc36125dd4c5e9548b230e1e174206cc09901b14c563fa87f321bd4c4e88284171f5a22c2988c241047e0a34177530f85ea0d84858530d8dde1bb401a49e993d24c2e064806103bd4c2614682eca60f184493085a8a60b080c20b833ea607241c4545301809604927efcfdf0ba14bfe25b85cea5fb104445852fb8fd60b7c42149958a8a))) (q (q (ReplayFast.packedGroup 6 0x42f44468887292211144528420a17b523c11b8153291648c4a4892490026002c89f856d27f24fbc85e5249a91e08dc0a9948b246249242128421289e13dc245946900f63e6c2aa9382a89f42fc31a813f00c601846a8924ca493523c11b81532462315ca2750bda17a492424954918c5e18c485f93f927dd523e11b815329160aeca438c49217a01e427b80bf0b5152365b88355166d522e6cb93fd290e52243178e450ada396c924c065249152266cb8d730c69521e15d8fe3249152165188a2b1426282400b89b9139a22dc9d594839c5e389aa40c00b0aca1dfaa3fcc7d088e18baa3ed2e91c970bec7254cad85ea0d7c6568318a8b32ef45ac8c1717c6516459d5011984a2dec60e901116bd51ee2e885c90c1636ca8e9cb8d23a62d1aa3cc80b1645517ea2f8bd8916b22d46198c2f117a30aa224c44b089151ce5c687d5172151c69fc8632a21f2dac8878b4ea8db300c5ff8c0116de4eac5a95461a5d20c7aa06c38f17254ae695c940d11a22ebaa2fcbc50bae2faa84ccc27178a30b45f59099183d5166251908ca8270bd483a8342a70330c46118bc117ce306c71384a314ab38bc6fa401d803a29529accb9d17322e947218ba8a0cf047c19b812695ef2e9c7138ba49203020420d4153846e48c40a99371027a0e5c1cf888d088e18bc48083fd08022bdc83394131f352bde34b938092032bdc0a9823726e204f4223862f072e22341cf923112024d642118079282711d442653f58fba227a9acc41318aa4e02480c40d08222404833c687270124069c4884d08ea323c7cd44479dda11cc03d415395ee48c41ef872b088e22349b88887075e4fe40ad88b3088a42ac09f91350ba613dc42f80a9217e18bc33888a50daa108420e8081056e1ab43008d0306860d240a988991482291c6bf892110ba2eac602907f167d054e5cb8c2702a630c2223caf7246208dca098901088e419c212945926b24e243079460a6b348c4833842501021ab49c494711bad419e918840326b2419c2aa93f4a0cf4d64338923107be11fc395945f28e613dc2d0938906d251b43ae93b920ce4f32a36d3a728164f8444c8a41148627b4744946d28ef0744a3ac2f5063951ce9189460a8e34fe49b8546d8dfa2ee46068b5517fa2644607545f880651c4a3444bd8bf612f29acd23128be4e241b4946d09ee4d62a36cecb0b523bb423990bf00f61d9c180809f210d517e9c4875b26b13b2ea2f8632888f504c57b9231088e51b421282bb055a51647659460a8db2bdc48084470aaa4e22a32c35f159d111e48094132462111c212808105760ab4a22884511fa4e22223c90128262bdc918946528da1684a3886ad0ada157c22393890ec623f442282e708863e228fdc7dd23f6227aa38c4030d2e17fca37c00b27074e0c811546da71251ae47e8cdca8d31a5c007800b1f7d51969c4876126b342fc31744bd8b96172488280eb097a00e2480d41315ee48c411b8421083a0aec15b945912024d6434294650c1e16a466291e5017e03c2a32c08128c651943b484f7091616a4a33c0bf00f1519639486ed26e201e49fc80a521c24c6c27b8770a8c7139ca2a53598102240c356935928c61da43b685ff06da21aaa31c4e70916332c0758078a6b3240c9ac85ff1a9d4d66a3084f70b82170c98d9358a8c34dc4a2fd3f90b51240657b923128261084a2c82ad0576020420e83df12023b2c9c4944b91f6353a765c6d30daa2112480c671288a1ab4a258845116624046eb87610ec61d540568c6f0b9a032c072945d184a2eb46198c1d16be301c5a08bc31c4e0d5c2fa8ecb1b9d517642a945b97162e8c60a8b5517fa2cdca0ed41d2139516604094579dda18baa2ac4710989514e05280f0a8a330943ee8c1ca8975114422885f1201504e57b823726e2061ca0986710d3a229c45286890d322c7ca22944b289f003ca26c00b26fd512e0c393f9055a105c2048845289611c424584750e521da42d48617119350a4464539ba7362ea44698c02a8534f2c42a8bb916e230346058bdf28522cdaa25c0790152512c2d48e4910ca1d74567544b81523a0c2d48e490e1e13dc311935909260f74a235449971621445c9544786ee0c6aa22c4f50a761632a09caf726e2061c9fc862f0a6a11cca0953f58d0e4fd2a21cfbf1f350fe63ae83f8a883002c00b54338bd22f729fac00f001629bc83b53ab83d2319257bcaf71b2e4eaa57bcd9727fa4fd49ce943308422bdca1b543f917e300aa1ec2f51a1d50ee6168c0911aa30c2a19cd9727fa31546b994330c6535ce007800b1ae6125a9facd970c6a4e7403e93f5286e1d6c72494399c322232a1bcf69286b21644298c10a867229444348b5916a30c445b8c28a7f302849fc543198562eb446d8c06a85b2dc45ef8c7b166d4e9e9d38c331856230c60354178b9a1ab2a0ac07d0102508c2e186aca7eb125424c80131ae50f76031806507b94f6e2738471092908de11b9231001a505ca0a823727ea48c40069371072e04d418182ad05660aeca1693daa85f30cc61588c5175950b69c68015285650b49e8876d091e019c0ed8298a85b1d84422853b092550ae4308f8aa7b750549ed9370a82b08dc9189415001923265e18c25183a2fa46158b4128522dea45ac8b5119150a6069923ca84f17042625425859a2e8aa11c403066e5086481886aa83f) (ReplayFast.packedGroup 6 0x305a7b5c89714863a244108c19177e205c5f24da198321f74610433b86ea0c6a0a9c33b02a6136e23a8e6a82a736840a9854129a6535c19d90e5092e124c32892a509ea1d6c12d8f6b2802212c37984db0c56523a26dc7970576513c2b684db00f53dae2098415119a3daaa63d2dd298e17326d0c1530a82534c19d84970926168c952875b05ee08dc0ed8da0a9af1d8424954d585660ab414c54d382a65346a499436a99f104c34e800ea99b096c3cc54cb8eca124aa26cbe30cea30027b5cf6b2899532675f8939298f1a5c88254c5884642f60c790bca987213418283031f7d525603c84229eb7212c37994949197232c6038c2f11b22eb2466c69d0ffa3d6a465c8cb1756234c60248cb919623345d054c18d32172211bc2f7046d5006a00825b0f2a1e6428c880ca97f062c88254bd96ea1e845bb54bb8c4e1e4ca5cc56d101952de54c8b84a96b361c96454b391d2364aa58c319064252be17d80c8a95b21347ce82fb00ed4606009851b230152aea5594ad180623145d054ad9186231c5d454ab981230b446d8baea95330a44618c04a94f230445e8ba8a94b1934033542f85f20bec7df52b9a57250baa4fcbd1293e2f62a51c31f06320d8c064549f9c4e2f3aa4cc16702d20c7a854c07f215152161b09474a8fb2e140698b28a85b30945e18be9183a390c6155423857622a29f4ceb10c6d4dfe17a93e8a4df301461488db175547ae5e98bcb11b62e6a77fceff24de30a44688baa9dff2eb461788d718551bee1b194748677054c19d8eff031e189ca4386fb189215b400746fb8676054c77f8627290e063c8f592a51ed6191c37d854126fe1ab42108f9b0ada1e5c581947ca6ff19440c7869d289947ae2a08d6b1cb60054722800e9dff1bec19d81530a824394a4c84f709f213d477f86470ca6168c32892a5091650b4a52937f292647ac03f807d0316061ca27904500ee0bec05551eb883a4a9421282bb208a528c1c087a9089e47aa9bfd48527121d9c3ad94230576513c2108f6b0a324dfc1b480270c6e44d41a154239eb64114a1193290841508ea00948700f2508ca4f5485a12252127b5c259001a1bcc7b554a58ca21d849c454a3a9461092a32c2f528c952160c5818700ee0c04055542d82a60ceca4c8eff09164a9432885a309ea13e427b86fb0a824394a42840b081250b43fe9382a90b4a94328948529261d9ca5282bb0836061c31b8f9d0f163a0c03b54a5a54a194c323904511522184a528ad300ed52960d8841b024e528ea00948700f203d4a4fc84b0c5602aaa4ac0ab00ed521620c8417285a1ff49ee944ca85b3d6c822944c9dff365ca168d6a8df70cec0a9854121ca1bec0c786270d2e521c0079105092e332c24946fb82a6150487286fb09ee172237dc541093216742e4433b82a6150477f86470b46167437d9485031e525419d86ad01021084212836919ba1114a4f848b26fe0c6aa4fcd511d590ceea4a9485031e054c37d8eff254a19442ce85a30c8e15048728697163e173488282bb0676505420e949f091645441ba94a1a5d20c6aa4fd0e51aa21ca43b6837f2937077497483208677521434b818f02a615048728eff0b3a52542e691050576191ca2286fb254a1d848758d51109a0cec20e51478576451aa42c6fb02a63bfc95286510b3a168c323854107be1caca4a949b09161d843b3875b293e0dd49748ad306420c6c0ed82f52909527e20e949d9206353aa4dc1532933150485f942d0925525ea4b8c07118e2eb2a4bc8bb11722e82a4ac1531dfe524e3289388a91707ec394542d80264602875c8fd21d542a604084248df7054c77f8651254a16742d186530c8e150431c86fb031e229445386990d3a518c58f9445271242a49edc00f2707002c8119249801a4df2854c86b07be0acc1568417081221140d890a9091611d439483790ed942a6a058349092613e43b3875b21521bd46d881c301ee0a6408f83af15564e6c43e8a3310aa260ca164aab972a301c5bd8bad183a30ac5558b5ea153213474182f900f11bee0a986fb002611cc8c046fb9dfe42f40a986510b3a168c32986470a82124c27c84e70b9242a492493890eb61bec47488a90ace18dc833ce49027d1bee20d81b120ce4dfc42686f51b62072437d537f85fe0c0403d5249a17a3bb4005918184fa18da85ec07f030e3bb431b50a982a63bfc32886530c8e020403e82bb08123bb431b813f115239243ad8757120d3bfe0a985411b2e4f6c6b58e5b0932004c27b827d273a192c31b818f1dfe50dc85486ad0102108466f8424a1531734426833b1b1a1074479902e9dff2294873888884fb05740c3813e846f473418f4153a17a054c44683cb079a0e5c854806682a74dfc77f9231217a522c924948102a608dc395827d091645c68c089ba84fb48c4a40867107be42fc9c186350f9a15b413e83a1001e1e644f291710dd634a444f8a411c5a205c647931ca6ff48c485e948b249252040a98237114a229c34e8c49110e4dfa924d0bd02a608dc15d82b3280249249c1884b027a144ca47d1cd0755522e91890bd02a608dc8f78c7d0c6201e44dd807b072e223442a90229dff42f40a982371b2e4ff43bf862f24924e0c453856d001e125403d8eff289f1d843ad880ca7071e5c1d08634a4930aec6248078a2e3002c8b850bd82a608dca459231291e)) (q (ReplayFast.packedGroup 6 0x402e8058bb328662f1a4afc95f17d1557618f831906f603228bcc63521163ac2669c8e722f1249616681e906960f842688985130e260c69e8c85126a266c10e83eb218601046698705124a1f5c49b522b980a30f45f3922b14cd556e6028bc1186230f45f3855b1afa33446e255598faa3a02a1ac4d1286a2612268c1e909a15306a608f290ad6131a743cc1d17d230ac6038e871785555e8048e80aaab1a143175351a6a22132a78d09d209e2252808d0111c5e53c2a72cbff171253945d054f7971e30946008ba716b23b8c59d50efa9ee43bc2f38bb2aaa72e041f38b98aaa318448f2554f913252dea5b94e2aa9b2c6c8828344a96f1f74aa347c3a5d21f0a7d9cfb3296e2e3a748ce911481552666b8a14a0bb41745cb5381972655249c0554b972a2e2431e8b82aa930f9c5d55547971a0f9c5d25541831a5502aa2c3ed16fd156e2ad8c30aa8706142e85541830a18caa9fd535112952de7078b909be737cc7408b95296e2e220b8c51902e102c628c80b0aa6f2e24a98c6751709413e8278ba8aa570bd41b08318aa4b5484345952b0c61548628c86870c5d542e7d68344a91f18c431a869d1dd9428e2be84a321464962a44cbff102e2edaa29cbe11c3e2ce21c5cb8917422dbc1f0838a84f7208413d88189ea7056c7a95435990a48faa12cb8516d62e741f0910ea55f2d9c6e28b72a2a73fcc58250df97262d7460d8c2917560a945bc495f97ba18f45e341d592be07526b9cba907c22dda4e3d45316d120a6a128b548db32c8c70d8cf484bf4e24a6f825f211601fc776851327d9097e9c494df1ae6271c12f888d110e524436a90e12a26144c873425f9ae6271ca9b938929be20a40a98497092a365c12f806309ee13e431786352a261dac75891350ce21a1c342888707aa437c36c811f286a30c45f38bd516f22eac8a98b3e938f35cc9c494df1052054c957876909ee13e427389c72a3e2232670c09f0069271ea6f84971b2e018c31786352a263ac489a86712a621a7434c94890ffe542c443888d19c222cc1d781b1023e50d45c98c0517ce2de45d58b3f07c2271aa1ad43510a22f32a29c3e117354abe6b9938929be20a40a98f5f04be54943b8949109ee139ca2995210d5935ce9c494df29de35cca1b94ff0daa221a833c385159d35ce9c494df29de20a46b9876909ee53fc24b8d9700c6419c31a4d73a712537ca7786711052054c6b99437111a47849b88887075e056c27b812911662414758877123e64f4c9c79449255e3eca9c7cb7110a22de26b9d38929be53bc41481530d3a1a6477686352a2635cc44690ab110e056c27b862311423ac4a6e84930ee24e3c42681f900ca09ac1bb82bd04624d926b9d463092e12546b9806300ca1d7c8bb88031d620bcc70d948eaa7b0dc418e553b8f260ad43cc5539971631445b85537a9b61a24a74862f0c6213dc27a8d970dc205f4a485535aa661f545bb8fa9172154ce5c68fa916e554c66b584971b2e018c0328635211644d47d780110b9a3e8c35687972a5f0204132552d8ffe3f8aa8bd51700f154ae03e880d2a19543e31785190b525244a87952980fa2032a93c13900ed54963af8f5f0dd6097c85f849329d21e4c92a80630ff60624a6e5521aa424da2a91d04500cd54863758f5f03a61a7c4508e110f2a0ac459154538dd63d7c2e489390d36441499387950e5209546ea425f8dd63d7c6b584971b2e01943cc908b04be493286fd0df03ee0cfc1a3836b28a553ee40181f90e5153860ee8318a9b31a142e454cb85ba117a119c31b04660c7aa0bc2f927194786a6c937129fa16a2715d4d926e216a434f93f89053054ca70938929be376c41494cb0eca018c29a849529d218d4a89908b111a34cc33881291f5e02947588e6f075e4784a7d88b30f2e09149e9944907233edc7869031072120a6a708e2b09ce13dc9c494df1bb639bc446882911ea505ca8fc48f21cd54765bf83ed16c5505ea6f84971b2e018c032862f0c6a422c97b8faf014a0204a0b551ba0620e32a8cc5cd013e3efaa8bc6f304be1e52a86c12f027254340335515a402459a6f9cbaf173a37cc5d055138c5e53f431a4e2ba17e1dbc3f28e2aaa2337541a3550f8c62524440280a12a1b411403b550b9b2e52243cb8635056244d41a3550987c22deaa83cbe31802538c6be550586820cfc01a81fd2209540e1f98b68a9c34e24a6f94ef29c213dca7f84971b2e18d40318faf0eae3922a80d0091d9153fe9b890ab29fb06249fc54e1a712537ca77867129c2054c39590bf0926125431a8063111a34cc0948faf226a221c1d780a1015222cc85585d329f653f43ac8e48a9fb2b4c1a493d31f56290451f8d7f128621745c98f1316f153eea7d876f06c252141128344a9f721343888346a9f338bc44f54f79662178c59650df8016437c58d8346a9eb2e541f98b7aa34b049c56991a5024553ce27b84f50dbd53c65ca8c1d184a2dec3ee8c50a9df18bca6c8d96a9db18cc370817d1d9536ae2fd8daaa9d72e2c1f38ba2a9d342fc24985410c5d539e5ca83e7175953963ee8e80a9c72e3c1f38ba6a9c34e246ed94df8ca235aaa6ec00b027d536e3238d6aa9b318bca4894d380fe3bb241ec6f5039a00340e487f5115620f415e548f84d60af4a27c711109950061f08ba29ed7368444b8e2f1ed536866d087d50fa2) (ReplayFast.packedGroup 6 0x30cc60488d3175d40469cc88fb110e16d423984750d161a1c007953b02a64e64342867109b640449ce8cd30eaa23ec3b0872b0c1e364c9f091fb117656d642a8ba2a3f730945e18c1d17d2539c8fd50118d0a19c49ce8cd311f6183c6c993e10eaa1d8c3b0872b294e29047168df710aa353c80844db89b616d2a1cc8950fba517a95ed2bd0dc14e662da847300264e649c48635211650e2aa7c48b27395006a008b8aa94f553c44a5325918230c461488c517552306a539324917f22fc6188bab118e301245fd5b5118222fc5d055b5981223645d752b5911a123495a55b3a9f61dc2ad8d1cd074956be44c945f1c1e4a4aad6cb7907da2eaaad5cba3138a2dc2620cc41069e0d4c5a455a98abe15b4422545f974e27145ba4171a11605c4a9d800ea133517c84c55a7919e005aad2cbdf177230546fb924317f9568e60b8c27177a2f8c6008da12b43490c40b559f91ca3c12acecc0118124a3c48d559b91ca1f9c4555599916a1a249384eb7909618b475b483d860620f2acbcda11129565631786310a6a04d4033559396ea0fb45d3559182760eb2ac7c3051099563646f93889e77383c3e88f3aab171bbc57d46e986061bbc37481ff001956161e5888caaab0c0ca085479983e306479793bca8b3307c5b08bc517d62df45d78f771685490660c88b7183d3a1e5de8c212482300235bce870d6e50b2a08c07900f601dca3c52ad98561f446195293a5262dda797cba507da2dca6b5c19d167120f613183ac8b6b097c0a982f71ad616d42a085a3254a473479782368b6b35ac12f82f7011e56142da84f70b42219485f831d109a1dfc0e191708b6b097c6b5808f05ee16a405f958b1ad616a405f91e52aaa097cac2808f05ee054c95690bf092653a492a883d282216d47cd54118d2e131ca088db30b9916d6ac2847f04be35ac047955523ca054c2d492ad29d219c485f883d1c2e16d43b180bf0e56536c69f93e11cd6070c7ba94972812558ca2c885516be30749ea8b7aa8b32ef46008b3b0bea2ef460b91f528b150265b88ba307da50222dac76d06f207642da9420907b19c484585a9017e479404782f729821a74426941122e2023c70b883d11914ab605f80c72559555612f8d6b2b0a023c17b860f21c202fcaaa958ba71a45c2aaacd6b2b0a183c87080bf018e054caa8825f011e4ab485f849329d2422caaa853b0ce21a1ca6d8d3f22e2023c17b8e17001a09741d283bd221a23ec46452ad85ee123c8e68067255a45c2ac4c2f7077a4f62ac3cba30f4e2e9aac2c25f2733023c9c44d6b9ad64e6412f556397c22d3c5ce8be324322daaaa0cbcf169a2e6c5e8921916d1537e09d868b0c65504669f83652a825412374d411001912563c9953b1019097e12f86e929be221c42f888d21ce14d424a95132155125637494df04be22341ed90e70a6a45e44438861092a1d9c42695132ac64d92ac1d40510b25606a759408aacb4cc460a46e984be4e74374875b217e124c031854122f21d74ab785a110ca4e34567550f93223032a6dd54101e11ba612f939d29b61ba27d0c0811f41536e3b090bf29ae018c2a091790ec6536c47e837510d61684ab2831ca9b7150403290bf07ba55bc2d088651f11474ea4b91d31be6541c7d587dd27851ba6374825f273a23340a994db2a1d55fe42a8bdeaa7b09943cb550fa17e124c031854122f21db41bc950f2ade168442f86172a7a08c42328fcb1e4a18caab7d5130b5155ae42a8bfcaa1f018c2a0917907ba240c18d85a110d5536ea87939d091e097c3b3837525d22b4ca6d85a3254a0c840ed9170a9b74e7427b85a929b655daa87c8cd0dd2097c9d3876709ee240c6a793832afa55bca87956aaafb30746098c2b16be2eb45bd957b8faa4802ab5d3a7270655acab7d3a712064b84a2e556ba78655acab0550f8ce24f92a6dd39d091e13dc2d480c700ce02fc27386e9119a543ca6d8f9d2a31536e7cd8fa320894e0eab78c328dd3097c9ce94db0dd21d6c85f9382aa4b080c19f53838c1e544c87046e984be4e7430790e129b64e0ca6b88fb00c614ec374886b022e0dd4886538384be4e7430790e129b64e0ca90d0bf2a254e0e12f939d0c1e438405f94db091e23349c19576a3a729048088e2d23a62154abc5383aa4a54847ce8079270555e65b883f328114ec69d88be4aaef544c9b88eed2aeb01fc9fc557387e639761a88e5caae3163c03f855f1d9555be5cb8c1f185a2d845d782a516f9233612f81532ae223343ad90bf09261254031854122f2544c42685a90e1a55baab8c25f11ba28a46b58886919b054c12f939d2ae213dca5988ccaae342fc24994e900c6150492a869f0d3a544c7d794dd0b5239243ff956f90be22aa466c15304be4e74466876129ae239401490bf00c64954455869f0d3a1fd4a6e48cd919a42fc249876d00c615041ee837922f2544c18d48cd99a650c427b8767119a2e546098c07183a30ac5af8bad2ade168cab38b7b09a20f841a5898313364972ab7d1e10b523e7405f8a2a919b1d9cab088cd0b46559cab5956d90aa302aab5d3cb10aa55a65aa8ba3054a2dc2ab3c2f506ca51d4ab2c84d2ac7070c567556190aa2e2a466c76709ea139c27b91e10b5223347ce80bf19c226e403c80771492273400b8d3f054a459aaafcba507c22dcaa19cb8b10b22e0aa18d39b2861))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1254aec4d438736150495285a302a620b2368d42901620e6c2a090e525ba535c00987610ec642fc3238651254a168c32981530e5618dc368882d226a04fc03f807d288a203c87591d2905b08dc17b82872b611b46a148761217e02c431b839b0a82439496e876300963544a6b86470ca24a942d186530b3a18e40a9872b1892318ca9d94cd1f321f343f4882d05120a1c007913502fa576c08f91fb1a9e0c841a486d128ba21549d194588da347ec6038be9186619d46b541218f4e2e8a058c39b0a82553c09080b105b31d6c24c40b187361504aa7812109ce02c4459815305b2334c24c8767000a19bca18806102c605a471542d987361504aa7812109ce02c40a9864d1cb6126424b876705b119369d395d329550b6600a88b30c4e192c365864d0d0e1b44adc92b900ce125433582d889cf1d8424c4121816222ccaa7839b0a82054c2ce85a30ca2191c27381210d321a6c8fd93a729ae004c9078fe089cf22cc3ad8755092657149d341218736191c32892a50ca61674aa780b1116618a42a08153024221ac273943102f60dfc7e5876d0916097c1d483c1050a118a273d5bb29ad04861cd86470ca24a9405888b32a9e189c2a0815323f64e9c7d082e70ec23544ad494450d5a43ac0c1880f08c60a243cc40b1aa9e0e6c31486270ce215040a9872b1c4202c434c86970d3604846a184f709ce1d9c3ad85cd1cb6441424a93b3273a574c42682f50666560c2da53b3a73a32346394d4382420e6c2a084988b6b307c5b08c27175e2df45cb93ab190e1342199cb5b18322ddc0f493b2824302c434c8685073618a40a9859d254a0484245825f1fda16d4182944282430e6c32892a50b461674aa780b10d361a643428e210c52189c338854102a611fc39590e509263544ae085cd00262134a9d940b02421d74ae4833310c2240c1d4956725d20c840e8941b10aa1bf461994f51a85506e60a8b8b16e20fcca0d528da79630aa7c7cb551772543c5fe43a987820ea2199c86b06660dec07741218eda571c430949b120502c6aa780b1024223740024ea590b2303a492c81709463a92090d39d01621a74a31869f02a6553c6698e21073619c42a0872b0b3a194c2d181210eb61d742498d510096004c00795c5109a200c4748729211244ec0f08f8f023e0bdc4928855180e2f0c5af8be918562eb4aef8b40924b2e2c5aa8c131772303c5d18b71166e3e1401e928c82433884058839b254a168c329859d2a9e1a7c34e815319a618a431386712ba22334009848b001e1db4a96837903ba52147638f8f2276048446440b19c42553c1cd86290ce215040a9872b016231cc32b864b0ca2573c7d0801508ea126426684f709f21d9c3ad94bb1aa609b4ae9913b05e200148738861109a0a6418882f5024e4e5ca3c959d2b0630b45908add17d62ebc5b08b97124a2df2ae9c8f31a8902c69ce95d31f420e6c2a090e51c42553c2d192a52b9e005423a95d50eba02c4adf956707f102c6ae9839b254a573c245954f2baa1d7402584750b46167471086710c72054c6248c6301621f3412d8289050a1ab40c68183023e576caeed5dd185a30245f58c15178a2ebc5b08b432bbf177490555dd9be629144f1945d180e2f0c5f48e351855576e231886108b95756ae9839b254a573c2458e210e563e8caea95d9a772575e42a95a51815573e1cd862902a6573aaeac39b0c4e31243cb825b04bd574e1cd86472739573e12f85b51fda0c147cd42d985b23374231820905120af2710d54f073615040a987610ec6535c24c804b0026167432985a30c8e574cae7869b1fc2559c76180ef22763882ae9c8e52b75573e1cd954f0a821d8424c86470ca24a942d1859d29ae004c3b187550c52054c39595cf2ba2559c7c78ec323a5574617b8fecab9f0e6caa785410ec212643238651254a168c2ce876300963544a6b87550c4e19c431c81530e56312463180b11f321f34416825b05120a1c356818d0306047c231956706420d249f08d6b9be6290452289831c5a278ca1295cb1ad65736ab58c06ab972e045a58bbb16ce13445cc4d6b8bba205c3618d6b1749572615a82b10e51571634e869f257e003aa1fc8bd287d56f646a8ba8aa9f50a4a1b4c8d87963232a14d49307351ade4f18e348b6b0c0c12b83ac873716d4009847308ea0e6c35b862ea57b4af43b65399827e4fe470c806114f54af669f83f8a2e7185c8f24f538c1e4af21cdc88d0c6a422c426839b1c311ade7a985b508e611d40b893990026054c26d95bd0d3a1a7c007954f0d6d38ae474846322e622aa35bd48f1f5e018c34c869f0d3a334c338847f0e56126471585d30c2e217c4328f9511564afc7d686b7068a50a2adec4db1ea616d4239847502e24e649ce847508e6004c24595c52b79571e4358d5d06da03baae2c60f23c1570e34b869b001d570634d94c78bfe531aadfc56d101556f633886352116544c8f08faf1c324ddc30b886500c221347c4875d27720bd4a1455b98d0e1a2c00755b797fa233c6075359a6b22e9a808c85517710aa61d282a908bd3d4e9cc95b7273a054c2da801308e64e6423a81712022136c7a987550ec61cacadc86170bfe217c7ca91d32b771a7434f88ab0fea003a8e9d3e11a7e474aadcc5b508e611d40b884db23c13d4e47e8d9310ca18d47a98faeab6f23bc44351fba92e) (ReplayFast.packedGroup 6 0x4dac245942ea6d74d6cb0e936b27b1589667991d4aab330ac5d695591729588e0af816106353cae795942e8be317c439a56218c92161c36f561f90aa2fa2192c32527a5420e42290830f2d587630a91e4ac2f4a0412f55fb8f6a57eab0ac88b10662232975c25703b64baa9c0c30307554dbe15983a6864b0c944599107a86e4e24774c6511b1e39bc4438da91dd2056c9b7483b801e441a2c4c011019113561b881dd04750c9639585890eca4e2441d961718362f0461187dd286e19446998bab270219c4796891b148229144a68e2d13c60a2440b8be70d365854192825f26e220cc7248e191b1d0c963428c0503c219c42d285ad0ba6170c30080ad167e067436384d51a060424080832516f158563289614ac0336c4ac75381a71250dc69986511076585c2c487650e5618c43178e79217e0e6441985ad02b258049c0961ba26a1742b0bc83b271216243b2872b2c2e19c44288c0b177230347968a411c5a35fc6fb8c350d0a19446998bfd174617cc42e835b2c334d8459b561790764e24326885127ae58545c58c351a6618c45d194eb1cf204a47408833147e22344a183af071d58568db8833011d584e57c848321d920ee9c487b301621934443883b2c230edc9f6407185fe01c2b07c1f716351f0e17b8065078a07743e1952b2a1d58361e281dd05ee0c62b05c07b0a3d4c8e00a86f12645075e0eb825905315826378851b156557ee2898e16a45f0bdc91780668b13162441993890f7e1ef4639876fa1ce222a2c4c58916ba306c3b780b1271257ec61187dd2c122e4cb058895148e2484a1b86511a6622342d28bab23a20ebc30a8c05167e0d5c764560ba86e19448e890af0ab558269c494372c03194404755fba71202c43b795fb2c0250da371c13d060a1b8c69d83ad0d3609840054c6d8de60c0c6365607860a1b8ab02c7e109521c0ab01d009213957c6207840d20ed1626af885890f664e222c4c76f2be250dc2c493892c0319449f655ffa54a4b92a0dc6f10a36506a9f7d2a52852031c9f755f585ee4734afa45898f6a144c2c4848f0c9e151aafec089011610f283cc00b20f157ee3d985130b1219542a355f98b12151a9c2d5f51e964e12afac3a7074a04d4afa50c18ce22e845b28b2b0cea43045ce55f78196040aa82c35f05ea12dc2599329100e541255bc6f1156d079e0f387e30e0957d612d8066abe700c40178706876f144c2a342c7858e0eda8e8c60d23a102461438090abe31dbc9c5943710a23524139865125aa4f5c5aa8ba317fa20cc1ac80b1111a023cad883af17162cdca808e8084e7192c47a8272abdf23d444755ed82fa055c0d6519b8c8e466aaf5cb551c722dc2af4c0cb020d579e07584b30071579660c8de51841578e9948340abc30d641ad8b24abbf1f745d355dd971a1f745c755d9943a288caeac9ff1d121de4ae8cc211802403c40c55cf9ad62062ae3ce2f1c7140565bb8b45202a2d92ae0cb9118a22ddaaddca03148556e6a538e8129ca19d45ce55b18c2a310aad6c0dd006956a62e985eb1886177aacec0c1064113be2e884ef0b95560e0ae8636939b3a0c4e65429818e50a2ac0c6472aa1434e2be90d2a527226444a92930faa3cbaaa7cda1112d55061df828b074954b64ff8778aa1f56b461854d7a54a18c2a5dc1e9065d5206a408c7c98c7318c62a54a58d3a48a2a51cbc309462fa2a4dc39f0a2a18daa2ec3cb18e55166207840d001951366788d572786389ca26544586060eb415e813b0019326e1828c9a892b146c23e87930ad61252a14d2a50b59506e259847ca57b18c431781350a22019a371c13d18fa3fb41d38637254a4af40b485370cdd13ee37284fb0dc54db61b9936ca0ef002c83b50cd85fa433295ec6492949483e1cc85d08013003c8828008a3a714643f48792a3a3191c2d250eb8b4a16b4062862298d73fb495242d3926e25e41694c638a2a01ea624c515001d136e03291d0873735941d582b304cd0a2660d8df51845054e1ba8ace81630e6c2a0825f2a9e1d6c249801321ca02c416c92dd0c8e19442d186530b3a1d7402590bf0eaa054c23f872b0c6e136c89a813f02fa047c1449369115a22c4a0588b310c223a43e68715068a4a346248c0716be304c5e18be916822eb42ee857d1e2a552481f4c4990aa2d545dc8b8b17fa2e8c5b8857d131e3a6c769428984be553c3ad875d00960e6c2a082d90ca642fc058863709b644d42d1859d0926004c09f817d023e01f403f8d51002a439496e86470ca24a943aa863902a631ac6248c630f9a0a2414295db274e57749e388551cb74e8c60a4c6b8eaa1d743ad880b25791936328943689cf003c09d863689332f1460491b31859097e058815321d6474c63590eb23a6574c058825f0736150424c84970ece139c6cb86370c96195c0098e5b02a61cac326920f226a04fc03f84951a7e4ecc42c954117b14eceac08c14a41f097c1cd85411cb639aa8e9c25f286d43ae12f939c9fc3439ca514e2b9f6e4172710cb4f17c238e45b54d6b979615f45d84d43a39a0bdcaae48cd969a07a45b4425f81620e6c0a986530b464a94a14825f115a00a445888611a86233400984730c6e04fc03f807d1012318c144828706411b460ee831c84bf50a4058839b0a82439496e86470da21944329872b1a86097c009847308ea122c31b813f00fe)) (q (ReplayFast.packedGroup 6 0x143c317482588561d8c3b0872b11ca22b401494a511521f343fa882501624e74b29864f0ca637ec20c840b030e18dc28496852bd62e145f495bd1c415a166058855183957aeb3f8855171656f4af5550d930638b4a86567f972a2f0c5af8bad2cb62deab1ec8d3173156f64f989fb13fe2624b498ca12c89543640b95caa9a32e2446c8b7e885710ac4599389286e49d63288e78a4e7235c46c8c02a2cb56f45d04e77915239dc456510791b22e9273bd27520512816323862e936318bc939863692e3034c326c351065910ae883864d2cfe10aa326d38912e210ac01187ff0ffa41dc7ce864d127f47bca9386308857008c21589b1271110ae011910712e22e4c3958c292a1a2eac9c491652d3630146088c230f3e306c3e7876916322b5454694d10c6218bc09485091f62280450289ff130638b449f8a0d1032206c2ba963d2d0a2f9c5bc8e51094e0e3c2158e76ad370f7c45849fd93fa282aa86d3892a1a50da4c5c98b071d5a265c68b91171e1f3cb4d4971a712008cb448970ad372e445a38e1516fd5a662b3851ead2f3064b4acba916ee13445ad5693982e2e9c5ba84d116b15a465ba968f97c631ec59d568d9802067459d568b8ca250a2b44c64b11c239e2b40d029115926c64718feb286d25c68838971136259feb3894d1292250da4d8d1070ed225c49c480230e5650dc4288651292258745c58b372d0258f4b3f8f8125ae2e8c5ef8b7110ba034c1f089b0ad0f2f7c5f291d717c21f3c5f2568191c622a2a0dcbcd28362f3ab1ec63109de5a0489a963d2d055a16b3f8e491c3204fcb41cf011119240603f8900ad035904794567f883222c2b3ec07f0026145409f8636a8371f3c8eb415b82b6019a4b8d389286e1944a48863123de04e414ecf9d00ed03a6277941b01d244120b7c43708720a740b78970a837506c01a84eeacf7144c3c9567998e6220cb3bc1dd2a5554363288631292247bc317812f0a263164a86567587ba147ab39c56b0ace11f403d567180fe01f4404566f852e0c7ab36c8ed22f949d62b59274acd714645595303a60622c2b33d667115959a62538c82accf0aecb2084ef193e49d4882566597160ed45d14e23aa9a038417a8e22a26f002c00691371375598e1b881d9064152861b894a0acc30b8c22e5491a92250a22d3d3f90b4d597e38389f9126a3712b2ec8df1dd1596e2519434acb31054b038076acaf05f49fc56558a6e18dab29c6310b5a061c9fc5629860a31aaac1c51923a6560c62b53e38a3258a2975c3c525d54bce46f93e2a3a73b9c8e9529785fa10449799296ac97003400789ba80531a64014964aac9f593c5dc4c6b8c5231aab28c5ad159e0c740ed92a4ac872e8c5fe8bdf16e2590c59b5647975a301c5bd8be92c862d02883d647220d00a61db84ef294a00a43fa94beac9f302c6e28bdeac9b2f3c5e38817176137eea6e800f1bf5592e34c83b7294a00a43fa96410011592620b88aaac831a640c581872c8218dab23d58d004559165aa8ba309a22dc2b21c19d14a55906277920ea9df104c6368078a85318c49fc85aca7c71f9c45441718de2146c0b84ec1827a3b0464d4a8f80c250a23e1c30b1f2d0ede34c88a8864b2f745f48b851d322e72144c0df0069008e01193d284bf321474487d70e0a0a7c40d4023864a008c12f8c0f117a304212fc02311664e241928851185223144618bab180a192c4b641a996263faa011d389064a1dac10787690e5650dc3288289181e302c60887d52c3a4b6459b81a91f021f0c4828c0d084e0f4c446879d1e02097c5208a3f148638b46bf89ff1d12319442e877b10360d5414e81b904e20b3c01181ee84bf30343288f2d1c4e19c4a7793a283530a24a1b83250ed24e243288c112c3a2cdc96c8c0b181e1dac30690e123a206a447c91e1017e097c2a1848b17462a3c3e293e306b6095c5ef91db0bce0f7c39a4289a71250dc32883250ed6083c3b4872b10a2306c61487d5076e30143e18c230f3e4b64482842707a622347809641148228fc5218e2d13fe3a2414491d7194640f440d88190a9611bc14e8271059e25be4b7850aac83308c3288f2d1c4e19c42ad94ef87be18bc8578c9923b653ba96cc6511116221c1e490e70a8614e4927d5130b591f0e328919d120a0f4c4468c590f764fba1dbc851286e0c943b493890ca2587459f8c1b0ed6183487091d1018e097c2a183b721ce1f1461191e129ca07743e193e317564b647138be716f217c65208983143d06a61db83d500c206a49278ba327de2cdca75835b0be22f324b7c96f12f925a64b48e26ac7f316432b8c71111558f631884ef014a3862b1dc25b193558e61228ca2ac6f04f403d56358a3601e2b19c293051e08eab18c7bb149a0b5c93c87990ace2032917c37107a6195463981dd05c613549bf831905f2083415b82b108be21fc14c4f55826a3d54917553186e20f4c3288c730cae52c60ee94b0a9cb23e470052e5aa625392927c64b00c64fb403082f7270a48bc97282b304c61a1c345924e876f192c62c80b1076e22320d4c61b06ee03040d48f56876f192c8ce90e71102161c1db562f911a511c0608c58ac5b164427f562b85ea40644f790130d2e1a6c58f5245a48a46729f1c6030d0a4f8c8e85629956657fab13d2812549585eb0e80c52b62585c952536bac1a4a92304c60926b6) (ReplayFast.packedGroup 6 0x55c430385c8aae3032c5f280f120d24b844788c02aa1b0bd41b295d311e625b42a291cb052a31ca074c42b04fa50b4074924520b222cc4789395106a3ede7db8b9717162d1c5b1957b16fd3edea76872b1f6e5434a94cb4d10b22d52a86ce3310b22f64abd8b68a9db2ff46048b5316de55ec5d04e33982a4e8c5b881e9069638ca7dbcbaf173a2d945a4904f1f6e19d40f49256a85b23bc48c8c7325894b0e961888aa85755c4a76427d84fa5a12887ce21190e443aa00c00b13754dd6318862f073251ea656d1ef0c5e21341cc86f30ba24cac01a4aab98561f54619491d981e1f5460a40a98c6e2acc054813f00fe54a23c5c5450f951256716950d1c4109f69ce842b104a09f43b38379123a2aac24a85a52ca6217c4564495904a4e74656827d123a10ac3b3837915561254a0586d1151e1e2c395864f254a0774a158f0f10be310c024962d2c8259f42649675109611f4284940110aa30ac612942d26ea3ec2a00cc0f17722dc45ef8b3717463034a0084a301a6359e1a68d66aceb58b442694e108f658cc31b820d00fa04fab20c07700f601e46fd562d85f23e2c42681c92c6550ae76392e92293167c190449588563e741bc878b0ece2a3c368849522e12476215827d0ece4e74412872b123a1f04058969f2d42569442a93b8923b10ac1bc8767104a2474555d0bf29d202c4317848d0f96168c940491d88561d9cb508379151e1254b2086d188820bec05f86d12549125655b967d099109f6656939d08562094395876d0c2612543c5891d0f8202c4547969f2b6216942d580470c72193c05f94b315560ebc13e90ff28563c3e45688a9120240a213ed67d0b2213fc7558477109a18dc13e8eb12ce222c2555d43128162aac43e8a33146a260c74496892ad25a5248ec72b1f3a2474058848f09161f2c14b82951c9645c248ecf9d0c265a7cad885a50b56011c32780bf21fe460455b88b109361f348a494311e1e55a45ca8b5f16822eb45bd835107c22472ab4c8552ad22e2a787cb9116b62ddc5d48d731e1d43fe01c807b2c5912569ce842b104a32b439584950f8202c4b4f93a72cea0dd487f56a7aa723052b3ad3e127662154abe50ffa73a10ac412876d0c2612543e080b10b5602fc2d2864f2b62011cb4f93a7151e502c656872b10d6240c9748f8b22e259f42c884ff093612cc23b86371e4a09f4aed82bf2cea5a9487f8702ad4b36843e78c26aceb4f041994495904a1db424a80b1091e122c3e58297052a392cb20cf9d22e11256412842b0eda184cad885ab017e1694952969f1f3a45c43788f972302146c24a830b061e18dc148886b1e4a11744814cad85ea10ac1b2939d104a32b43c5884d2c821f046d880b1151e4d3c37a81c903863314880947508320314078534f85ea2134b3e847b269e26c469f564185ea3e7441a8f970ece53a4b20885f0b5602fc67080371989590645688a921021ff4a2d4cad85ea0d94b2087c101625a7c656861325b656c42d285ab1a9e2b4c327890327f6421cb3a80f12a0a4b72b3ac2f500fa10141039100995b59043e080b12d3e1cac3b69675195a4ee2b4fc6470c1e1692b3ad675195b17fc8df8d4f0c9e4a9448181dd195959d642a95a4ac830bd41b28f9d106a3e5c3b394e922e2110405f92a503ba51d2a20c00d288157065b48d6b1d39501e6108b5b16ee501cae05125a24a1c0a632ccc51a7e07841ef948318c94f967168817178d39de8058b9117ca2efc5bb8c0307e629923c8c3652d3d1e2e21588250f161d9c52a885f115a39dc454964120c20aec004478b885620943b6860709de172479589b1096e12cc891884d11d2218410486f32cea50aa104cce1159d03a63b6842b0c0e172425984b71e5613bc9f288351f3a21344d880e9041233843c5879102a6107415e82f32c970a34147831eaae718646a7545b88323eb48828cc4a32b002cb254f5391d23452753c1d1015a51d2412c8252d0939764fd835101a64652412c42b104a2a249f0882508562a243b1876128b62e545e1939d1ea65a846038be909463a9c45991fb16be20d43d48b7b29ea39745a04ea78946301c5af88351d4e2deaa2dc82508562a243b0876300964e747a996a12ae647ec42a93a328b620d48d256a39b0e13428d2c0c506f6185c8d2557388561d84412939d2d423d4c3b188fd10aa2ee45c58b5517fa2f7c25188350f522dc4ab98b36ad4317fc52a569d8c3a3fe2532c4a314c95a6e25186751fa53a9e6718e2f247d2956b4d85ca906b0d947ce82f52ace213484386f119c12096b42842b106a23f442f88b3104a1d843958a55172a30cc6128bc328a22eb47408a411c5a37d440b849b0b922fa252ac835085623f445988250ec21cac9ce93cd1d4e21545dc8a5509462f7a753d2dd0936215452acc0d14aa5a7241ad685273a20d4412842b0ec21cacb508b95186630945e18c0728a25a8c9e38be90946177475356a3986617fc65592dd10d6032c24d83491bea27ec4c490031a9e2deab50c72b08561d843b18825106a4e7442a8c15181a2e2c5fe88b92af2353c2ff93a31bee38bc796569fa0de26b2b4ecc0d29d6389a41ac42b273a191c30786df0b4a20d40585657802603ba7a9c6471a16183c7a996570b51540ea818b82ad3717241cc89b0abd72ef43ee8bc4a7af4f5c60a55bd97a21f745ec46498c92))) (q (q (ReplayFast.packedGroup 6 0x2cdc6ef8bdeab974e5c5c48b8517222ca45b18b8f0cea3ccc40a5331a8a62dca972cbc717362cbc6ef8b689ce714e43e246bda73a4ecc47888f311665b34b6780e918e639cc1bd92192dae1af4a19521986f6220c639967905ea21b418c831b03b6044484346bd86f655949ca8da11e22290471686bd26620decab29395241f3cc490c872d241d486691792e48d7b2f3c5e68ff9280a371c0ee80450d7939ce9d9939d110631cc31c88f111e65b34b6780e91ce64864ae59432ada321645c555cb916655946d08e2b1e2229044c18e2d272a5b4499896df2dc217a42f695cb166d5b86b6f96e12dc721645d156e191663c445238921148a278c5208e2d13065b6cb6c56df90b22ff2b6dc8b3033a4b24364857d2b962d545dc860719f1572e6e38a9303c2126c2e488630c0e0124ae581dd047d5b6642c8b36ada336845e78bd1179a5014396879f19f2181cae04e739106195c31c88f111e622cc42d95652dbe5b446d093972db25b6c73956df86ca0bd4426831b1b620322b6dd6db2dbb21645ef56db9e2229144f18a411c5a29644c196db17425aaeb558b6eadb719d48348a671fe61b0c2db89c10aea59a40ce8e1f16c959a659c8b27166e1cb4b3487049ce74e5c5e58bc717362cbc5e886751ce62052b6ccc0317522cf49e08e731d01579e30385cb2bce1722b6bc60b10d94ece9ce80e928360a9c0748cd927655b5642c8c149ff32f3c5ec95bd179a44247fc53b3a73a5b34b6780e91bfa4404a5596d32daa219c3038d2f10b24ecaa03cc2d18323684a0356d5ada651e4719c85917462d547198c0eada750145ec4f6390923d8c2c656d197062e245c28b7f172e2ca453f8b62ad9f4e7407488dd10d25b34922837506ca3c3ab66d42d27395b2e42c8c0c9e6b3cd45e356c9979622e45ec56a39c62400a74ccbaf18122d0c82e8b7d16c25a8c74c4009915222b4a5287f500115b1e22a8242ad8b5b1439f873716b55b165df873916955b0e5bd84d116bd5b065b784d116a55afe39c8e38ad7b334467153e58faa1cdc9f256bb91d221a2b5cc6191add5ade1f38a64ad6b3b4c16590b8ad6754ec58187989387187c4e156b1a01235f2b57c5050a0e44542b596ad920222c2b55cddf16695aa64e38b6917362cbc1a68bcb178e2e6c5b48b2f2d133a64b43cd871bbf0d346ef5383a5724e0ab3ec17f0359483e39b8bb88013181c00481870316483c31b4f199e322f32b26c6071b66172ab10c0a102b2032290cc36510da181c90c55d3870621b2995cb6120062d1290cc2f50636059c0648013265603ac40384c7198a0adc03f842088572ff46048b531742300490c8b6e84fb1cfc5aa40e9885609f40748a290ca2217c2d486310b4a05640588c592aed56e65ff88db1749568e52d8859137503a6074827d085623744568ed7285a491481485670c5e1954ad090e72b46046ca958f0eab4709f421580e911ba50b49228ed7115a40a42b3862f2b424b848808f0f06ca26b2ad0c65518e6439c14a8888a96303ac84352e59b4252acad18495148256bc78892e49ff32ec45e38bcb248659323c8c61f1ff113be5ec8bcb118e2e6a074c27d08561caca0d879109de03a43b394b12ae648bea16950d023648ba074c0e92ae51e463c89573979e4cc642c8c0aa45f5694a55933082370de4ae988f312da54c49178c7313ba046c940550daa1a491482c88b311e2402c9988bb9182a4e8c73f8bdea6634cc43ea9393170a2e04ad08b88a7271f549c98f10aa1b50b49ca54b188560de43b3827d26ea295432a865718e6182c87394b0a95f23c49224791885603a43b3827d285a1caca86879109de52bc7db941b91e2192c73c4fb7ad4a5694a5593311f6e506cab954af89de03a43c8842b04fa54343b39245116623c480594af17723054a758bfd14ca2f7aa57c27d0856491447887670e564cc4a579573970a2e0c5c08b892a5319d482054afa48a23c4459950d0faa3edca0dce812727290471688592c993ede3ea8b99173a56845d044ef885609f4a1684ef181d1e4617a842b0ece09f452a884d10be491473c8db10caa195c63981dd1fc113be215827d285a4e4a074c42b04fa50b43b680e90f224e54880941b29563edc27786071362172423b85630a3e018c32a91350c61506e47886191c0258848735101a85a574c479837520920f4c4b68c7325c2430614a9281295e0c623c8c0e9085609f4a16876d2a1a27243c894ab021a44023c8c2f508560d9413e942d0eda21343c884ef1362070c23d8208939323c4ab9410da85a5a94a86876d0e5659f4a9480f913925594a1692e10eda187c17a83650e563a045208a3f1486296471689ff1d121c0c382849b03c2331406590c1021a2d345a99069169d0436065872b059a3854410879d0ae202c427f810d0636220c87385470a121e7ca0d968720d22ff2860cbd117c641a460049c986462ebc5ce8b9b17422e9c86095b90baa319452080cb139154a6a94967d970a2e5c5c58b4717122e3c5bf8675059a1e7c79d5529abca54a4b3e8c1529d62ff459b93bb1d0159f699883e72cfa30047b2c79f1ec959f61f38e811486291c74489211c2a4b24b3ac79f167557965d1957190b22e6a880c42b04fa543417a80e9285a1db43958b91185a2f4c5d48c211b423a045208a591c5a57946fa81e10936331492d91010316) (ReplayFast.packedGroup 6 0x596c5dc51a181521a7434f957711ca3bec3389453272e215c5f48bad16be2dec5a091a109a155deaaa910516363312aaac4171e713a1eb3f8be898b702a462d8f19285a2f347d089f717a62e6c5ec83e709de19c49068e8727cb07849024e8797362f641f38bd30ce213bc906909d14824f945d88e871926233262dcbcb01521a7434f91bd2aaa2f5ca1688dd23d62f4c9228bd1179a1f3c3cf8c5b2aee105c90282b9115555de5cd8b692aee560c3b38b4c98b72f1c5d88d6b0946316aac1c72d1e2a27c471c5577938e2e6c66c8869165e4b941bc8983169a266c964555590aa2f32a94c61f1add4d361b5934c92ff04cc0b548478e6e205a420c84712fe2102a86c00b001e0034a6790411375414e2049052a9ff18d47248e18a9df0e0430f9188a9b30da4203954ca963102479c51bd8016003ca584f3991ca1fd44554c938c3e01143b38fdd0d5a06340c18f38803746f452c89df139633ac74484a3208215f46498b090c7218ec44384df0d8e1e7400d8de6a99f002c007800d13c952c60068a5a98b71cb43e7879f18b551a61b6945b0c4221aaa2dc76723b9514e3b0861f1da950f64f18f36a84f14fc2c8541dac7a2edaa0acb3511a62caaa01cbdd11a62e7292ec34b24b9006e46d801aa7df105ca0a53d19122500a6f9d4971be54c4e07693129c474c3c7114fe185ea3f8271bc5f51c6d11464788450a6b300449ac5323860a4c8a98bc651262d4ede34d9468a173022485c4885910a3d0293fc3d124fd4ece3988816a7571ce49d54f5b8de23d6a9afc37726bd459640891649cef268c73b539391ea246453b92c48037006cb5a509b919e426a161d0d1058547868f085a489db180c2764f559eaa019a9b9c8912b5d37ce4488df2a29f022c8a74a658bba299287fc03321fd388e1bb8e22a41722e4a0e4e3791b6482a228c60f08a1324e2f48e36895312a46495359860252c212fc72d04bd0b4e04582d2a647212caaa42a987fa0aa21cdc2f707354c5ea7f8caca173006c85c44338dde10ca4cad105262d221644289949323230c4c8529b80ca4a6a93fc06124fd444617b9110a26f003c89b52e78d3a560a939c2bb28b5079e39981e6905b019441652678b4655da90cc01524cd2bbe1c38aeea06f080c81b520f86c658aa8dec5d71b89465e3ff94eea3031a54b3644d585c613528b2c6ff2d4944e603093eea1df17eca6c5099a30247ba7e4c18f299d3cce17c93d09cef0a5c9734e058dde38126a6c36726e51f1e2a287c6889f113c6a64e2b870e38aa656c6510b492c2e939916495030d7ca1e49cd90b643ba4e1c569284d149e29391968923168c24849a3852e46f22cdc37d1f9112960f68704893319d479640a981d24e74b6796cd09324164a0d94ab138649147ce8a8114aa174c3058863195a4dd431c8c73110621fc0548e77161612945c18b7f16522e045c589a3033a120c2be82fb0b3512969ce96cf0932416407496cd283652ac4e18f9d248a2a0452a8863195a4dd4639888310fe02a473b8b0b0c72129430585d31c5627347994b0b97fe53b451081dd05f60c624e6d3750c722954431860b0ba642645d28bbb1816273459c84830afa212c0ce859b9616166a84cc0e90faa3c445208a45148e260c71689e3124221645d196db166d3cce5e78bcb17362cbc6b587d5033a1b246da8e809cef5b349ca4cada48a0bd441a967919592a0630385cb10da26c48e390c51b2e141a054c6f123de146c991884d0cae02a24e1d5732d9a4e7424c90592d9e52ac25289c3150203a49228f331cee426490c82f5106a58bc87385130c5d426682c94ab15023ccc7db87372a193ede5dc9109272539deb66939d09324164b6794ab094a270c540885b1cee3a1a799cb8317122e145c0952917152a068058a811831270e07489c3273a126425296cf20b25b3442d9397272a39dc7438b8d17122e145bf8b2916c61f5433a8f3324a53a1e9cb94ab1c562704a0193c316e6290452c94529cef4e7424c924506ca0bd441a96790c6218bcb10851321ce0c6a4e0c7d5272e3c44520898325ca5b743ea8f11148a278c5208a5913062704595964d16c927064c196ab14b238b44c187d50cea41a47f985b7138212a4b348ddf0d7b21645b844a5ad9e559224cc0e92b962bccae580f9273a4ecc47888f311665b34b6780e9094a0dbc43685d30c3e00fcab98a810d7a3fe4b6e8a81093236847408a411c5a3a1c7218bb90e5a3eda540cc0317222f945d496b7177d1af65c48b85171e4edc5c0449997422e749ac9243173100fe5f58c1f15ba2c846138baf181230b45e287cf0e6e128c721857d2132449471686730cee283c24c82cd058a00fa252d6cf0d7a4e749d988f111e622ccb6695651b4239dc5c68a8115922c345e78bff174a2f8460c95472786305c5b98f110baa290451f8a4514b2250c4f190690b6e44e489980d701aa18c4094838f07260ec4125824d125e39a425289109cef03a49ce96cd2d9e4ecc45988f311e2572cab28e7706f6483a73bc37b1e6239da2dacc1f0b6a1ce45b0564d9bbe034c8348ba0ab971af4ae586310c5e5884b26836505ea559ca3a884d03b211ec37a564dac9a4dd2ae5c6bd2b960d9417a86310c5e2134b10847b0dea070c18e55cba73a4ecc47896cf11e622ccb6695651b42572c7888a4113064b9442c8ba316e2)) (q (ReplayFast.packedGroup 6 0x1d9cb7596d51b425b8c17b83c91f16511c42693cf1f7e3d3406081dd08d2032c63996ab24ee023c29186710f3a5becaea8a41147e290c4c189ff1d1257443bd86bd07da3a9440d88190596152c28589bd12ea093c198570196e22dd43cf8b76adff108c1d255d59b425bec51f95d514855bf63638db51e595beeafd8f2f2bf63cb4ac953d5974a2d249ea8ba6adf33a244c256f78b92172c23b8c979b6618da371c03f05ee3e744268f970cfe45c4371813d1d8234ec34d96f7001646ac1308c9b239a0f142898c970f2d5bde206840f27b55bd62e483990c5d5bce1578240ade30bf483780e506de404c34b9459210d58feb1f945caddf2c7c1a156ed806a00dc1a156eb8c1641bc0728ed10d2e3b642e656e788ca117c7b9c161035d27067b98090807f270401f52f9982a247454c4885880223a41e18b130caa4be444256d38a3218d2b67d59f11ca5294b0f931c807f00fcb27d6dd178d58ee61994512dcd00feb66803eab43239477d4d43975a30945bd8b5f0f9e560a01fd63b10b6006c01f8d4327394ea663e92bd1411350e17b83c911ba22244458f0118e656841458c9b2ab900fe01f939c99274594ac1403f807e216c00d83c91e66324ca55963b2da5324e01f885b00360f241b28f8a807f4e74a55963b10b6006c17b83c92d9e36c401f8d43026a557404891db07be396cb74963b295600fc42d801b05ee5b3c6d883c91a8604d4aae809123b60f7c72d81df052a023c314863902761bd423c847b0cd60d94843840d019644142b785711925396e5cd8bcd17a62f645e88f651699324ea5593a91926216472d53a9a95617549d48ba11ff32ff46018c011eca2d4a649c5b914b2277c35f96de807f58ecb6786f510b6006c1e494ab05ee0de49e7831b03ba31cc1cd92bd2c4219c47d08c9301f23dcc805803f23b636841ef889d14822964b2788591ff15b4eb6996e990b25b82b72cbff29da300ab70cc0b181e30545aa8739281157ee6d0889c9a870bdc1cd83ab00ca01840488d42a6f70bdc37982632dca4dec3f4800d02760eacafd91cc9d8304f476096e10c6d5b9e60e8bad182630cc5af920116f55b963f5826126f558eeb1d939d11ba4912b1dc85b00365b3c37886f30cfe4e727aac09103be0a4c64d467f85ee0f247aa963b1e9600dc03c8077006a19fab70c5132399325e3e5878b192d3d56639808f0f723d52b6dc69f2cb159a63e79668ad9f216c735801aad6f30ac5e18e4318495ad67218b98ad574734033813507355a9642b8c32acff128c91f566d8e7e401ab34c739275627c64f88e14a367361c19750cd8e6e46ca542d197015e500469446bb8c7210dc21e83af0d762a144464edb9636003c8829167219a3b6ab2dd197015e500468643e99fda099a162c3e9058a10f2b26c895186558be2be962eac7b0bf419f52518cea4942b17ccb51041129e2538702ac572cf4acf88e5294a44f4b0fc69f2ba7105445655cb8cee1b1aad7c81b1d3610fa214ca41141e277c21486c6aa1b066436354ff85961ebc6f34429913a10a44104e0b85fa382a721c7cf0afa390c39b8e5ea24f00c4016802f224d5176443945d111151a68119433882a50028d4d3f3280246548cbd197060a04f48d45401827620f496153f38826503c20a800f28014b0e03e869f245e596293cc413082a3432924c7672ba548be28d84e6a32f1ffc13091970de2478e28d879aa203226444a83df0f9a31b2798c7611e613ede005800f2491376eb0f8bde9ba3470c5bd4d95aac22e522c5c76111f618642c58871238e478a62dd39d11e2192c44590e719224674054868b29fd293e121823f0556083200dc01b286d24660ce834d1bbe374452948df91be246463992c31bb5006e00d89c1a73a046e08d9100803755cc00d9432821b1e7cac1401b815219c462d8a4f00363e84a5589f7138204345f58b9d17ca481469f909d0faa07845208e2d0e0a1cac39b8739054e2ecc5a7922f12050436054801b1f4227dc5278fa329563edc9f98365240a34fc1038011039207146ca8f95018204446a7886d120649e408653f3949e006c0548fa113ee3edca558671240a34fc0f093f318122e841f3920d17f94fce06594ab0ce217542dc89cb14b2321452094f110ae30cc9178bc50e6e4fca917c18d1f4244142b28f3f192659e40bc86349f6f52ac5d48c03185a34fc1f38d7d019638ce5208a5920d1388e5a493ab16c927064e08c5b149e006c71949c18152316c527801b273a52ac75289c1245e1cdc7db8bc49383324c4e096d48037293c05486710d3a1a7c9ce88dd0036388c46e931d28d2105c9874e238ce21a7434f88dd003651a471196dea8d3491417a836525c226b4ad0884d2ace222c6d881650191388e46e82a728b651a47528e23082e543200dc01b2dbe3a9446d96e280375b7400d96de9e7f0de479f401b80364b84b7185d528a721648d0cb37162e2dc200dc37910d21cac3b3801b17522e648208ba28037175442c8bb90036303a58bce1f1c52377a527c0a9234250b47d089f723f6514c69f80cb10ae2fa46038c3329ce293c58b5453a3f619c4a2995af1926215c6198bad16f62d7c7868e3109a156be71591fb10ae2fa46038c3314ca2f0aa29d39710ae2fa46198bad16f639ec5a051a1a85a02a434f869d2aee21648d088e51df62e8c5ef8b5516e2) (ReplayFast.packedGroup 6 0x40a464f85671e5d046e08d939ca93f55e45c542e185c2100cb73547b80c601843e5545985721e6aa22cc1d16be2dec0f493f088a7114c9094c6994fa2b145848c68a82700e401a85d08237046c0864f2186fe23f4790539981ca0dbcb779012a6eb0b7c9b7c1f704814d666199291267738c47d54e999d322e5a985cb892d822e82948cb952d862eb2086d6cd021949de17b884d1ca600e409e8ec10d364a4400580ab0626484e9b783aaa36f1d846b6483f909220fc15782eaa2cb45945dc50b9a1724e728b2cbbb2bd62d2c9008b66a17323bc847d45d236e195c6d44f2fa8f618da729c303211d340ea1c8f2f11310bce2e485cb2dee12dc1794c97992e2ec42f68b2c992f17a42fa8b2e919b17242e58399192d10c64188240821b043468184311ca65b944668b9720ba307c5d78c2d16fa2d845a194b509a123362188d031ca60434054867129561ec45208a471306248489288cd217144ce28285030a76164285ccbff174a551c5ab92c91671394eab28e53007e182c2188d03021a02a433894ab0f6229044c1837b10da42e4892d697172142e63d88a47124229044c190b9119b1f5483788cd10b25912466d503179a233490650b9974a551c5ab8b73171a0d2c1669003087a032c0c985cd09e60492837cb7f168e2e2c9008b629ca710c401f8a078eda2bca218c03f0862181c6b7489d8656400caa247b1aa6a3c34a8e889c8b8b0e0cb6b443188624e72270cb9b165e0d345b444318f62043421880a91a0619c4a55956509c22e6c5e98b2f16d235ac5d88b83033a3ea42fa8f5889c313845d2953318322eec59c819d148a17a42be933a89c33a943ea96d90bda21645d18bb92a7206742be8f58886304340548d030ce252ac01f860b07065b5c39584e12aca5bec2e28da1148255cc7169445093617340658a0708625b7a503cbcd17a62f445c1879f2b8110c6a5596e31d4a3684b7d8a41148a278c5218e8913065b448018859177217a42be843121991386439820f29563e74ab284e10f635b7c5e544e1abca1cac3d88bcf181654cc60c8bbb1482290c52285e9090615f44d78e8913c61b1c2708e5329fe42e23d8c72b0f62540c5e68bd316d235ac5c187d51d3a1e7474a80b10936173455b80df14b51ec675287730e561f54b688f0d1486291474489e310b2434453e8b71177217a42be8e5322663a7413d8a070f61340e9ce803f1a0641bc89282f506ca26b442693592ace070c98551258c0e483a837c03f021a02a434d869720de170c7a6cf4d198941be68183650eda21b2705cb81236a2d1a681c03f021a02a434d86971c16170c6818f4d963e34fa785cb1b2621382e1b6810d1c1600fc054869b0ce252ac93b886d10d607dcab2872b1b4255ccacb8a411c5a1c0c24d85cd01d60394b3c82f5282621340ec86f5273211ec31a4e5b86da3c72705c835007e0434054869b0d2e0db470585c32c1e0d0c1a2884b05fe0c0421082b30576478c03c4e0b86da00fc08680a924ee07dc7ce82f51a063e5c07596ec8dc75b1460c8b570ea22eea335c3ed1b150436086939c85e736cc0e6c637242618c2086c6e3295658040869565039a00fc30395730c16174c17986712df629144f18e0a839b52ac371803f2c02043430395652ae6182c2e9866b05fa3b440e68d2f1cb63c2cb7186710d2e170c2ca9405123607841a39459081a570c37a4f0b807e3684ab988591e15396e17e8e5b07be0f24ab39621074d3c2e6978ba317fa303c5aa8b37177200f40ce83570afa46d48928a0f09362534af485d09c171654ab88d9f10b22f2c5e98b2f1ad60674b7e4d9f98025a3480786c68b2b2e8c5fe8c0f181a2cdc5dc819d0afa5bf2179c03f0c0e182c2e9960126ea18e432b8c730b2a032424d82f28b2b17146d0856f2ae23c2c88487031b3e16541f690848b8b1af45b4459598025a3480786c88adf36846058ba3181e2dc45dc83ed0e6e41ba179c60b0ba203bc0c5882c839b3b441b690b105e6073434b869b0b862c6c70542f38c0e171476c84791c1607cc03d41cd86da42c476882fd0c16181c02485d101da4414179850f08f64adc03d81f3039a4c441d5885f0c5639e2179c62f0ade19542ca410d8dc652ac01f8f4d05e64594338869b01de173424d949f2dc2043487dcda12df629045218e2d1d1243ec5d295d5182d527ea5595651b425bec5208e2d19f2511639587032ae545962e596f71b6603bc31b863100fe484a179c6e30cd600fc8b282f324ee0d94a2254838a0611d480f5445881a58f415891daa43f1e74440921ea80b30046108bbd167638dc5ac42f39da20bf42e484791f7e07240e69405096e5164a2283a5051e0bcaa02c5cb05fa1db4b7a886710da220c19b83a4a2cb00fc76886e329560db4436872b216249dc2e4849b08f23efc03883df22ca2f3c5ec908517a14596a5591652da949de34b869b001a4eda858c2fd081a42c28b2cda10b92126c23c8fbf00e20f7c42c906ea10b520c6fa506f981630344fa8df49e9b1b8ca55803f1e9a2f3c5cd8bcd17a62f645e895bd0f3e1cb48378b69280a0fb41c1949f2dae290c3b38e892b9d41beb78906f01ca5bac1b7869b21093d36371803f1e9a5bc493b410d983e2ebc6168b7d16c2309c8b2810cabab30645ab93cf8f3e3c5293bd4ab2dd13d363718387295600fc1c196d70e56)))) (q (q (q (ReplayFast.packedGroup 6 0x3c6478a872e163974a67550ba2fa23a47a9840706d21a644558f952a155176a58917d02f623a4b88837f1d8e16642ff861308ca003c89e8d291012459c98e94cf002e282445480d30ce248f2232c37f11d21024a2e82dd115a11940b08fcaae2352c4474970fae165c363b68ce4ae17184ca5954b1a2fa05ec47494a525a652c4790800d20f24414007800b299e44f401c94c7150e42ec69497091cba28c2b84c40706d23fa272ec4a31cb942ee3aa90ba9cbb48fc0f48e5ca2fb23a434f917ca3271fec8c95707898a5802b82c1fb06da3f3478b570391e2219ab7bcb8117221d445a356d9abd211dcb0042d998b60b6405854afa95e4e724f4c9e9159d5b563fd879aacf300e401b80792d821c9c375880aac1f0ca45bb411b98b6114c08d869f082a4da4ac5813b082a01f4a9cc2f707d142ee3f692a89c372eb45af8bc3180e38dc5a04d97802a003426288031c35046e229811b18b61a748de841301524afa64dc37b157d13c61bc84f0838b1bbc181800d281e200c0e2466f900601e425a8f8c8237046c2298c5b217219bc64d90bb1b2e003292dd623036142ee62d811b0cde114c85c90bb0dda1c3452d807b1dae59e285dc11b0cde316c22990b9217646f6ade91bca177114c62d880100f6313476b90ba8cdf316c22990b9002204f463e800b0c6e200428c850f1dae19ba85cc4132469326e64d800d18b6114c6cbc80119b73b5c9ce4c9b88a6316c36586ed14b601e403d95bc8e3314f42c846cbad821954b6b9235001d195640084bf0e41046e2298cd318b61a244738dbb0826046c811885527e5114e62d86551cd61bb437786eb08a604ec0c796ea89b723f467341138976181ca4185cd10da044c0234453a172316c73586eb0dde1bb442586cb08a60fec1b495252dda04f41f444538d96316c73586ef08a61d7438c44538d96316c73586eb0dde1bb4425865509b61a5c66d80390b824c7c09e886708a621b226dcd970d96316c73586eb0dde1bb442586550d5a3e847cd85690ada04f4a40872707d208141bf8d37042a111426d8c9a9b2f1b2c62d8e6b0dde23fc69b8719ac1e3d547ba46cb8d961c647358c5b24b6583a38ccc5b1cd6583c09e86eb0dde212c38c953924251c6621183e88d97316c73586ef0dda212c32a86cb1b2e1c642b4803925521ab409e85c70b82484c055831310d9365e3658c5b1cd61bac37786ed1096195466d80810ada01ec393813d29020fa421181fb066a3d54434890311065b62365cc5b1cd61bac37786ed0caa1a1434386cb098a336e66d8b1f2daa1c9a66dcd9725521c9c03c82b119b5365eadf82b519b601e2365cc5b0caa39ac36986cb0dd61bbc376861910da365c01c877f20725bc68e385069b2f141427e80331b2e1dfab77c755199d5bae03e8077060a0fa26bdcd7b00195ba65d683ed16f55b9e2b4856d0e410b662a182d887d30fa41d64f77855e0aac39146d38da61b5c43346cb8d961b3c4334c9b84ce326a32acf770ca95b9609d81cca4a330cc9288b7aac0f413460a5251975a0fb4a994f4999ea146c56f4e6d827a39b463e4f4197ae301c2ea8be895f72e8c9288bfc8cab316c32a808115f61bb437786eb00f604f463e86370a6e3d04337c4db0cde099c0b48c9a9e83195457d8c5b0dde1bb403d813d0c6e158c2b38c7d0a6e1bac425808100fe581c63992b719363d241438f4108465b6492dc75d0e22496ab6cc727066a0c621c0c381157d526e3e895ba95f72beca4d56558ace158c702558f84ae0eaaa4dd6070caa563c426949b00f539b6b2a8e6cadaf580458f8c9f0e455b5615d880aad9b1f443cf95bb8ef256ec44b56c5856e1ca2b61c0f3036a0642b60c03700721c92b55c62f0c6204ecb0084770071313625f8c4cad2f23cc69b568d8dda1bbca09560798b61954735884b0dda1bbc03d813d2c0e31f47f68c728cab19549ce567f8e4a1c8415c880aacf3215c8115591896a4862831d0631811071639181ff038a56449545047a08e476ab1ecc7d0c5e51fc01c8033218a1402928cbdf182a2dc433a925089e321b427882409edf0db47b7465598b639ac375960f1cda195463e560f8dde1bb4ad1525194ba4942b00c7251f5a1c82af5c01523de51faaf4c5670ac61c822b5c7230ad61c92ae7c4c5006e1c92ae0c4150826503c93c8edb001e46540058d29204641e400b87ab11a2560aadec859232932be1bd8cae9f8b1d9c1c18fc4a1630db48585579ac420eaaab9caeb168155c642a96e0aa8b23c43258ef4aa730f249ce55358e723852a99d2b91866304c6158bad16be3d9461255038a22151a66dc30519b534ae0f487d51b1509f6695827d177153fe5ef8bb918162dc4b3f8b5484fb09f460554df974622eca0441219f9e564c1f68120850b0bac142828f0749411e63e825d04a64af403c4c5b8012411c62d54cb90aa2e52a2ec37f2995411e00490470c964e72823d39d001223c477a4f7782364e72700c04904852bae42a8b368dcb2fa460e8bc316822d7c7bb8b7a879b01f403f922e823723c43258e0128ba2c4c1e692b70a7e324437286df29be18740d640a991ba4e7201fc6072732396c575804710c2411a004c03f02361a6405488e5005200244335401880222b2797c07f19021054a009670815300fc08d869901524e7434c88dd1dae58fc456961f0822) (ReplayFast.packedGroup 6 0x3072178c2a52ad22ce45ab8be1171a2dccb43898e854b2cf45bb8c03172244946c3910a80530bc4152802914520e84840836d10d203a434e869f27b500a61528a01229600a4178817b2c3e58fc8cb8e531a86334c45688ab015e596c5429431107619c434c87cd001644f4a67800f033a17d498e80170e6e15f486c89df0d8d350e1788e53232e58fcb0f82a51402452c014817b1a862124aff4d438ce21a6434e86891f9249e476d8d29001644f498e94cf107650c400b85e1033a128c2be8fd314ab398c36346db8bba24621d0ca5514520a9401482f102f63e7479f83791bfa21ac2cc872b01d250c434e869f09920e8445587cd0ffe408c694800b001e4c74a67883b226e369400b42a585e220d417882a51ca6465cb1f961f005205ec17b8f9725c21b6c66988ab015e596c54294310f9a3b6c811800b20f246a489b9583002d1b6e8cb961f1a8622a434494310db5350e3e687fd2b811b6e1ef86990d3a49e476d913d263a34a4005883b20f23e1c0ce80d3002e0b340f491b308790a96152860f0d1203a443342a5945205ec014943114aa0bc47ce82a50db6350c8e38fef008d29568108699115217fcb338a54854b22b445580af0d3e1ffc8118d0d1a52002c83c800f2496459c15280168db70bc47ce8a29005205ec4808d430c26219c074869f114e106c15986db0b4a16a474994668db74a94327862715ae16443cb884b1d5613fc4d182950db5350e0bd8901099200a4178817b0eda219c1d088a921321ffca74841b23d2594ca5681870b3e3d6a1d0cf9d02f61a7c453841b05660e846a18d5da17e0c543cb4d43956e110403c43a1a54a189c56b859f0f2e212c14a966e805356841788a890d3e00a496994a500960e84acf92972d9e3b6ca678d29076f41e48d28e5d22790e8617887e711562a2434f94a51dd20e8420b93da87430bc4544868925a61f9c45594a502f614cc15982ad21063b9c5478315a17e12743cd42f182f60c5403f80810d3a529445688a9193e1f342b08567298e18bc31b92a50c8e0edc208839f072e0e84426884905e1280630b8d5c90930de4b0642f1a4ea1f04178829903861bd497080471092184c6e94849ad0a50c4a0584490b1a1c666158d4318251636371858d2afd11265d48449174d163638c956b1b4a2cf42c68c208e332efc5b38bb92b062d2a2c6ce4316ee125672e8b5a876f0c5434e817b294a3c3c07482a6862b0c5424a8809115222ac1db86710d3e003c005800d263a28242c6911f1db634a4007800b001a005c3e7817b227a4b64069923d13ca184c43387672b8116360bd9105163e331420d44958052447c24a40298052408224ad2d3062a12548ef858d115a22ac338869f0f9a34a489e94cf263a41e42f2966c8b1b1064abb4495a5a6204418a84952c3e3b6cb67962b1a52533c72e95a120f11256ad0817b062a14cc3e68ee925a61c6413e8e871e0a1a7c45680e907be42f40c388692ca618dc1a486390c9e1424887858d2d0a523c24a899b1402542c8a3879d1f9e212415f941510f210daa0ad41d282a234c72e8b52a28f1de4a6a88d318013c16694913d299e4c748b38e5d20f114ce64e88ab0d3e106a18ad11f02f61c6418a8ee925a63c14aaa87f5076e3ce415688410ec63a1c03e9457109a542c7c3914723c2174c29991291d622214056940390aa21165fe8b3716e22e2c48c8bde8a67210442280b10b1a16b42999512a28f3ba474383df0c72193ca01858d0f3a451aa85cba516562e745cc8b491cba2d92a2bcee90ec63a1c1ef884b1b622324a2b8639254a193c2c691470f3a268c14a83190692500ea85941d28065054b3284a310aa36145b8566597fe234c5d2550ba9aa28cc71694ff90aa53faa6ac87d10aa5992a47ca33147238b424a892129122ce45d28b8d22162dcaa2bc5a50b5a544c432847b00f2147c1ee8f8a9d0f3a1c60e48c9893a02c238cc6472d3e1a24a2b43158e3222a4455911f0826105c51487c1291e184c433886b11924784189831529aa4a92a58cf872d111c6688f8718a8bb43dc656511f8c2e2772464c86721563b1c2d54719a5b21c6442688c90c26219c43587c101620c2c2d548c98576517445686991f2a34fc456869925b2232238cc07d05763eb4a2e92d9115a1a64425911f0e32452c03e82bb1f5a517496c88ad0d32212c88f948f8d32232238cceab008e1f044648613226602c427f87190b49232633888c8a8bb36c4741514b8c2639d63b38866910b523c2d64449974a2e84b5a8b9c82f723a40bd844908cb1a746dd444991d205ec8ba888522fa4f6a0bdc8e902f61a748a580e919c905ee2328885089252c48be817b11d2002c204905311560abc67280bf1ce911968be88e908ca1a748a5945c9cbf5c343098d9288cb397c474817b22fa52c4a85970b08921194b87570b801a5c2a442c8e9110a3faab85c00f0de9542e72f88e91fe21bcc37891708893191c307868919a611242cc545d9152159c8f34e5f8d523a0c72f4e759cea3b1e3e080b09ceb16b42d58cb91ce9397e8be8e5f0d3a01ec28a914b23cd397e42694b122fa05ec474950b28ba3fc4829800f1a52408c6478017150e5c2c58d803313720dfc76396bb0b3244dc309872b1076533c467857d1cbe1f3445584011f86135428990bf151e019a72fce5f102d5c2e8b3817b227a)) (q (ReplayFast.packedGroup 6 0x1ca423b8a329b3f1bb4b6c8a338c6a18e4952826f1d5650c4a058d2f1b3e3e1c5198db19c36304a519d4d52ad628cc51b894d135e278c00e8ff70d861afc0cc819b1fad367e5428c2a8b1b009c2c6869d0d3e367cacf90ba9b3f3c3c2c6817b004e012434e869f1442562c2cc8e6b15a61bb403c8cd38d3e1a7433882a5232a44f4686883b20f2334ca674a218eba468c43488e511423c2c0fc923913cb1c9c37689c28b1b009c2c686cb8fda32722c6c03b1e1e01242c686cb0ba6009cac5859902f634bc7358ad305ee1bb46cc927d26aa5944510801713ca2a1c4ec8a4913760b341a580ad11b615f401e80d30f3e208c67781049a871bb403d46cb804e42e42cc817b0eba21a446e88e5262207d46a180370d961bb432a86532d55350e0098305027a596407a8c7d0b3e02aa365c0370dda1b2c20a813b2d85163601391a3195a39ac56986ed076f1bbc8b8403b804e2b1c01d86eb0fee31d484b8ed119ea146c7e18ab32102555495288dd1d26493a01dc365004e3c3c01d8599158e05ec1db90bf24ce16342ce93710c5e422c62a81791a8651544349601114a3ff22c6d0c710da42ac76343b7804e3c3c01d80490b322b1c0bd83b70b1a1a7434f8d4310d22294450954d04063d44a924d438d3e1a74338875d0eaa217c36882a5227a343441d9079299e46540058cd39c6e005a368c417257d16360138ac702f64b3c368886911ca228c17a8a8f15a64d3cb7643b7804e21b42d5858d076e1a7434f8f951e992b1e17f938c914707ec98846d1804e217c23288ad24e622a22c6c02710da3df42d583b705ea4d3c9c696ec876f0c0484b809f0e220d0a01dc4111da20bf43778341260a05e41f4402996a62d3c8988b4a804f00ec0138699195600a491695e727ba4c4c9024029804e1a6496e85ff00765a842088ed108f25302013c03b00524b6c41a8026872f06745944281a22a44ca057c2fd18d500a60148365007500a60138397007600a40578281106902be01d8027106a00a4472803b11ba02bc1cb83b710da163484882f50da23e5cb76458da9d216748f743b78eda0a0407443978052237401d80af11ca185c1b7886d0eda03a434e869f114a2284563954d2ade07dc12a92a4815f0c8c20891971ca602bc1cb43a1a6e21102013cf0f004d0a0634e869f114a55340fb8345067e0c047ca402780760bd41b2884d1b620a040e4803708f6009c0fb8475151e0a949a7936b0c5d0a9634e869f001d009e10382b9004e421c7ca88b085030d9417a8cc522060cfa01dc02911ca237447388b302f600ec1408c07054a0edc34c85ff25ba126c2c682f324920e822c6cc2b183a30943e78bc30e6e15f47288e2d141e502c40c43b78052237401d8281054a2394459817b076e47f41d042a5a32e394c152849520450ede01488dd11ce0a0460388e5183a2fa4459940b2d6d0a0601d802911ca237414086990bfe32ac79783b70b1a3c3c179458d85021a642ff8f0f11990ede8cb8e53092a441216bc47129d10a060bd95b50052237401d88e505020edc72982f7109a3e5c16b885523510edea0591fd251a55b445991c310aa3034b348b54850300ec01488e511ba239c459817b0502334c729965b114a228c1db9278892b1a743fe83b78a324f8c31b86f12c6d0a06787828085e306c40af92a0854b01fc9614281807600a4472817b00920a0415291971ca608341784397a5863b6a178c2f710920de442692a52622217c46485a4854b55b401488b311ce2394152828100764f2cab5901111ba2394a0588b32afe390c59d85f50e6e212495288e511ce22cc2518e431b4a1f3417886712752535c45883971e650bc66cf8e631fa50a965b78b671e0a2daa140c049007600a446e82f7109a0a048cb8e531f2e5b6c16b82a51a510b5e34e8ec100f50a9676d931d076e533a140c02911ca0a043718f8711ba239ca0582a516722d5c5ff8be117762dcc0ce85e5059a00f40698de719de041a152d40b050222cc15287cf0b190a9659d8b7517c62ef472e8b588503306459e8b7717ca12545df403b9e1e0b5c074802911ca237447388b302f600ec2ff8cab25ba5a8443680cb09360d241408b95183a30ac5d68c0716f62d0460983e1033a1cb41958985130632144cd8707259210f40f08b5f057e13c2140d5b523fa0a94ab4956c80770b5c01488e511ba239c0bd8281172a30746158bad180e2dec5a08be907c206741a685e11bbe034c4c3898312a2266c609810724ba00ec6a18b5e85030bc48fe861305ae03a401488e511ba239c459817b008e0a04b5790c50c5e193c2c88901015d0bc60bd95b50052239c472804905ae22cc0bd82f11a87350c45880e906f23fbc03e967126223e741064fef916203a47ad80af0ace18dc72491e69eb73c2c7d696f29a8703a41bc8d4300fa061c98894d72c5a08326a1c90108362c7c80242d79e1e350a12ac25505ae0af2787c61723ca03141bd96270c2e0dec62180b110d93c165bb94bd1c862dd26a1c0290d3219c446e88e702f6350a774c4a31b09350e6a18eabab6a2eb26a1cd43172a301c5bd8b4117d2178458b4d43aac255ac57591c32216266c4c18ddf2afd334e5d48ba70f421122542cb3d16ee300c5f28b910e335a1c885428187420bc45d28ba916562e9c5ce8b4916ca034c1a88e2303d20a021d0d40b0e32) (ReplayFast.packedGroup 6 0x9c9c441c788021a7434f81c5254a193c3148c6b0752212c1828253054a573a08fc0270d12047c0bdc65121d504e64288ba2823f1a7434f8689120e2884401803b9de200a64289194804f009c014803b0d323afa01dc029004e1d6c01d86eb0fee31d43908723096a071c7418036807700ec013802915861d6c0bd89b1023e200476092ab066a22c208fc9b10052009c309875b10ce2374969940b0076239c4598ac302f613f42459267039a028c2d481290c72279409c800b05e2200c967923507be2c7c39384e9023e1adc8fe8eab14665354ab08a2d076a262a519cc0716f62fa45af8b9516820b346ef8d8721852796309875b282e0fe24d8c029004e184c3ad886725a600ec4738ac30d3a1a7c45092a909fa122c4d880790dde4e340e387229363184c3ad8ac309fa499c2d486291ada3a0c42580ab19363ef227ec6130b4a193c2c896f0807700a430980270eb6219c47392d31586562c4f2803b217213f403f880109724aac67e92fd1f1a0814425963d00f64924114813d01ea140c2d180aa89fb39b41fcc3f9091600cc01c913287f3169432790ff0b2212d427e403b93ca009cac580290c261d6c433869d0d3e229445092a90cde0c1409e8c6b26e21692014c02700521a642ff8cab25ba130c260803b014650bc63a40a39362147c0e68063226900ee013869925ba130426185ff2b1627947368fbe8053009c0bd803b00521bac3fb89e507f21a7434f80a316465154ae483150f290fe63fb86eb26d23b0484c84c51c221c8421982b707f1028e01489e5004e31d43fb86eb0d3a1a7c56b8d97164616b4a8980a32c692796013858d98ea1fdc3758e53232e0c1424a8cf5054a48ba16bc69d0d3e5c1a014c03b004e05ec51989e50052163401d802718aa28e416b94e90dda21341bc9218947316340148c55146642fc01d802702f61a7434f94552c0228dc6a893712ade018c43194dd1006106a519c02714662a0c01490bf0b1a009c62a8a39217253a4273c6ed0caa139a51cc58d0052315451980272b1642fc34e869f28aa28dc3bf8a3898ab218405890f70f8128e6433960111421bb401b8726946f193c3288d510f8202c4b004a33804e00a42c6886310ca1194b0f90f71442200c9ed40298076009c0bd8a330052279647287550fda106c76a40299e1e27942d2864f0b563df4519858d004e00a418580bf109a4e343769640805327942d28639195a28ccb4f858d007605ec3388379005128d60fc872680531adca18940b1a5e00a24f2ca332d3e163401d802702f6174c30b886310ca1194514940b28621adc20d87cd100628d431c85ad015a279434f9653115927968b3931d1a1a20ec89e89192495106e23288a911561a7c20d82b713ca5b5a51aca35146d28ce0138a3311ca52943aa87ed2c3e2882519ca33147216ac65680272b1639ac05f86ed22e128e601390b90b1a218c232961f24ea4f6a519c58d14663c3c2d28629254a16ac013958b2d3e05ec1bc830b017e0f149098cd294671a7c34e80272b165a7c0bd861710c62194510880300160de46694a219e064aa236dc2f7046e0f1414383aa8b1b16340138a8502f642fc51986170b3a168484586db0c5e1a74a2a8a2110d228a47634a21809228846cb885f2c02212c56746db8b1a42fc0138a85146616748458617009216640bd958b28fe315451094550db528ce435886d11ba3b1a36dc0272b1642fc0bd859d0efe334c401841300f2571442f8f8c8b1b16340138a850b3200ec0bd8f0f14663b0436d875d234621a42e98e5111662374a0586b71e0a1f3451b8a350c7216b40568f0a946f2eb46038b7b17d22f0c6098b95168215f43a18ddf2df2206251ad4d5146a28dc51c8e8913c624847a88ba117462e643a18de89ea355ac7a8857d10321b243a1819d166d3d465b38b2d22162e02782c8b1030e073431b8a0388ee3e3236dc027150a28cc787858d0b3200ec0bd8a0310d621b465685a51efa16ac459940b0d6e18e432780ad1d563c146038b7b17d22f0c5ca86db16813c160bd94d5146a3a240138a851a5e05ec01d8ec10b3255ac5698f511e0a01f44588187039a18dc00a86ed08ee0fe27a8cd971bf6479cb208803246a1bb423b96c49407009c5428a331e1e16342cc803b02f6174c50185ad2ca602b445688dd1e162eb46038b7b17d22e5448c8b409e17500cada4a038b1a009c5428a331ca201f4697817b00763c3c2cc86390ca2167ca0594310d6e3aac785885f115a22a40c387cd0c6e14245018b5f184a304c70a89fd23ad280e69794d5146a3a245018e152ba232845aa4f0b8d6e3c2c6038b7b17d22d7c5ca8b411e5f0f84b4392c89e171adca18940b1a5e5354ab58a351d12594442584810e463c163e688191c2a429a76dc4c50e4139460bd802700763b04a1486530c9e3942760c8012d5939466fd8803246a22a415b885f0e4e5b5c6cfc6ed09892a164728282946705ec0138f0f00921a7434f8a210ce216342cc803b1a5e28cc4358cad0b4a22cca05863900521ade6158a85175100a66d894d5005228dc5d08b9d0d6e2e62014d4d52ad628d451b8a391d12278c4908029059a379c5b3898f170128ce0bd80271e1e012434e869f1442365c338858d0b322a3c5698faf19a601e451988dd25b128ce01386ed10060a6c2e9803b02f6367c42f92bf056e))) (q (q (ReplayFast.packedGroup 6 0x2f047788c0518362f9c61491970ffe128c39b857d23ea136423f8ab70172241c617908121be43ac952862715ae3f8c0ee86f31346392c50c40b98ca245ac6568ab72a26188c28980b9018601e462c9522873b009c34c8689187a19c401d8655073a18e42d346558ca20e7634480270d3230f401d867121d611fc61c839d10a2303c5dc8bfd21462f7a1cec85118150a9645088a50ca21a7c8cb94811ca60a9441b884d270a3adc3dc87970c6a0e7444641bb837619544c5c98b05e11f263e48c168e77302c5dc8bdf0e76205a541c6510c5e18c409a89090822476a172c2e503ba090a3e4cbe3177a4ecc6064655804e524c0dd803b0c5e18c41cc87c90caa5bd42e88601014a06146d9931525fa42fca14472f8e5e1cec5dc47c98f9200ec0dd862f073218c401386552dea17443008185220a36cc2b3930325fa42fcb454655837618bc85f86549363159c7704909873a326444647c9807606ec31783990c62020403e8eed0f92102448496f50ba2180479488ad1b663eb415a942905fa28f46f7499591c649d23e4c03b037618bc1cc86310f921fd448496f50ba2180479484171b65242601389088f9302040dd803b004e1f244839681115124260dd862f01023bb487547c9810206ec3178eed00fa50a420990468e1b031419041bb8f9206ea37ac303001a0974a0783a48b4f213c60e8be91786128c4d841bb804e524c0dd869f0076009c2d3937127121a067248e192d063eba32ac02721d513f64718fea8377009ca4980272712009c01d81bb1cd613f42d384750dea09748ed45a7804e1a2434c90ea8b1b2c2c93744fd8d3e1a74152800d0de90b5e879888a83771a7420993f310a23bc201dc03b03760b5c34c92f305e10b5e0dd803b0d324da416b909929d216343238dab1a1617ec0c585a685af1fdc375869921724f8c640899484b327f440c41bb8f9206ec0e2c65105e106ee01d86990c6206ec31790bf285206148e08d11098200e4b4686a8837700ec12c81bb0d32009c16b88011cda5a34a4986312d5604ec0e242d78d3242e40138c811dc24aa432884fc84b31a646d58d0b21de02940c284c30982329c01c80a3281e3ca20ddc027292600ec34c862f0c6242fc0dd82590e26550ca4842598d3224220ddc6990c6218bc01390b918fa04ec62494130e1a00344008ee0807706ec01d86470d12342c62b91ef26d2061c2628b1f1c2100ee0dd87f70dd600ec16b936911524264a74858d25ce13147088721163e0adc3ac8833030e10643ca94d704b208122c6d3692ca61fdc45493690dd6009c95286512cd62214483840b16450b5e0dd87f70dd6009c34e869f0caa2b5c2c68a830d020b5a541c7f70dd62a0c28d84c51c222c7c15881d310661e52541c6eb2daa3e6415981d28b1b1a7434f8d9703761bac3fb8ad70caa00ec0138a83098a1634009851b1e9218d40318fae950756ccb00458d898a11c42c68cac94731d345dc4a378e863042516c6ed0dde01da4f2d65d271106ee01394930375221640192351152102448341bb804e06ec44289d5a712262e47092749213594c4584885804e06ec31790bf21d506ee0dd87c9acba0bc2340cf8d08e243aa0ddc027292606ea13fc80303f21c8c6cf87268377009c4c59389004e1a2401d93170c4621cc34e89e50dda13143e4869f1b2e19c42cb880300f245dc39380970172078458f81f9040645ac44288ab009634bc9bc847f0926437409988b30a46223489d83af023a0d24a2481bb1782308c6028c2918222d745bc8bab0afa1e7c7698e9b22b506eea248d2f187a21745118a1b144a289c62f89b313c624849768a21037635ccb0741bb99d643b47448ff7145a393c2be8681216a425432289d113aa28dc4848055048e09fc0dd4a37904621444144a2d97322d9c8ad8b4a94432dbc2678ba093cb1f2434f869d00760b5cb0096d908e2493a3e4c02729261f224d8cc2b180e2fa45e18e851c9d1f263e4898b804e3bc434e869f00511f2634e869f1b2e1a2401d802713161bb446491e100f21f242d6498b8076262c013869d0ee21f04a7d80b1098a11dc927498b8076009c98b95b30b1b270c23884772a2645aa01dc58d0075195634e869f1645139e05f86da823f46544289076807700ec08f80270ca90b6e3768c4d001d047e08f803b0d3a1a7c6cb84e7254a194431382db27b6104cb14807885b71fb43768fc9054a34d412982db10660af4058871708f9139e01d92b305e100ee01d811f09ce02c485f8e0d0f81139e01384e72926009c01d811f0c5e18c463e93890e1b1adc42686ef0e1a582c458853927211ade181883689cf00ec85c80150dda31340078415027654e201dc69d023e009c3b8803b28c602c446490dd29f60a9201dc0270d3e1a7401d80270d12104c95f90eb254a193c328862904a60ea4483411f823e42fc273869d0d3e1adc6bd94550fda58049548f8d1aa201e409e925489cf42e4a7490bf09cd1ade08f80270d3a1a7c81c81c528aa5804376849d146e1dfc03c92a91142221c9c446559d524e2227ec62f18fa13f20bdc6ed0ca9047e08f817b2172009c3238d0b0c5e31f409d8c4909fa147c9c488e1192105ee013817b05e113f6af486ef18c5047e013869d0d3e047c3f6958d144113a66118c110f4e30ba0e3c7470e922d2a08fc11f038e0bc44718b1285e3) (ReplayFast.packedGroup 6 0x1cac5c18bcd2d521d145eb8b4d11ba37f224acfd9174509fe13f8d2e8537009c9ca84952d96009c2198c5b0d320a6c271900a853710cc0138c5b0d321a7408d849509c219c414d8c9b2da25b74a2996e2815302a46fe429b89c20a6c13f96d12dba5b8c9ce885911ba29f45848ac517fa2ee45aa882916e20f8424f8de7236a1e743ba8889075e2aea24fc34b141e285c4c18a5912420cac19490b50b6e0fac06a81e3093e243224ac0270866046c62d869d0d3219c45e884951705138e64d9396892b13845e6879f092913861b282f5260912565cd8bcb16d2271c24a8bb119362cbc79a84e12d523af45eb899b11ba4b2479f8b4c892b2f1c266857d04fe2d347698a15142e278c490913122b618e41d7939d11ba222a13fc75d04fd118e0138c348867009ca1b41bb9ad62f4a0d9cc730c52323205cc463022e117a051c1fb255501d624a86368053138c4214027804e2794014403b85620e92014c0a3005200ec01380b9091e01d421993890022194449f81b280eb00ec05c848f0052009c34c869d0d3e10cc00882fb017e002c3ff81b3037613f403a8fbd015618b409980671fc60a5c14a8e4a89fb4a9431381c51fc506ce05f803b0ca20e749f690e700ea06cc4bf8c58886700ec05c848f091600a401393890ca24fb47ce8a7285e31d245ad42a5981e2ff459b8b5510522abc5d1429d97122ca46e48b7e838b268c94c40b9838a02e209fc703183902e605c802918ae47bc31786310a262a3c2208067027e0a9414e9428854b00a4013813b0b4e51ba09fc07d232e04fa05cc0b905e10736031806115be1f2c28d9516817300a4328916b0172544c2898a8f18b24fb205cc2a52c7d00a601d8027005222cc96c959924e2191c306862f0dbe161477691d0805300a4051c689131500a601d8027005202e427e80a3091e30440e693868147009c05c80290146524c21940a3951e13f405c8029004e158c17a884d253a028c32884408ac7009c01d80291d7e56a427e8be72b622cfc05c8b93180a2de49c48027132a45ac5d580ad123113f6013803b09fa00a405c848f2712073693386510c6218bca69866e8147009c981888510021bb438d81cd01460d1c0c394dc886718c4219942889fb009c27e93888a4f30946158fb1183913f605c80290ca218c4b4584330ca245ac0568027007642bcad484412d162654ad88a2d109a0bd44288845174512562b18477039910ceb388187116106161be8f6c817300a401380b9030a4e2401d848f239a009c60282f70ca22654047862f2c3a56545d5828b052a472c7768b3f150607f41d28349245a2de405683df17ce177c24a91f91291061601380b900524e24013803b2b622cfc60282f70ca226541e4808f215e45ac541862f175639cc1458be72b5202b45bc834d092a0e944a483df23f102e6014803b030a122c24780b908664a942d186db046e04f40ed8a6e886700ec247848b004e18bc4d8851e817300ec0c2848f239a122c17b8029004e19444ca808f0c5e5874a3f9595052a147c2b38563150607f461d922d086602b42ef8c39017106169c58027005213f461c803b2b6219444ca90af22d62a0c96b95a9030913f617b80272172213437786ed09fa3b84b6d880127b513f6328808f0c5e110429c960a892b06741a68a528053009c0148c1109fa125481c803b091e122c01380290d3e4dc42939267271219be9f68f010f8a3ac40fe4495804e00a4608849509fb19449c344958d3e2a3c01d95b1035e00a40138b3f0d3256a47788be7180a1a7422085a50b5a02b433786f52a26431445084952712009c5c9869917ce3bc496c84fd114a2eac987891916f11bd60138c231852306c3e785ad015a1a6401d95b108823e5459f8c110f3e4e1c17b80271de2104c34c8be723b6016c12282b117560d1c0ce8b79069a294c4a589ff0ef519be05688030ed64a747b8884d163e0aac10182f706160c3c5bc8b9308ba24645d5452798221a7c34e877f14321bd495b938688db11b44db85268377105c98788ab28ca241a014c1c50d3e1a74014803b004e06ec17d8441017e123c9b8813300ce4e240fed3ed21ce4a620ddc2f103761a7c01d931703fa122c9b884f709ca01e46c0868083fb009c01d92d90cde2294b0e81bb09fa1a647ca85ad2a26232c17a8347109a07f423d80368cdf1cac61c866f04ba1aa2465d61d25ae02b42ef80b8914311dc7dc476b8ebe07e433786ef0e45132625a847c892b1dac023850083771a7c34e81bb0051097637686ef00f106ee0139389011e104c34c803b004e1f04780961d05ee016c8ed8d530bbe05e4129825d056204f4033834700f2213496b86ed252a30e40c2c0ad01732174512895110a2590a01dc027007602e44ea403b804e524c01d8027092a01fc05c81bb23de06144504495804e232c6088495017206ec2649386892b232c05c81bb004e57fc8cb84950b4e50cc83b4ad7978637345f448cb817206ec4278ad71f3a232c9c54ad7817206ecaff9197092a169ca3448cb8ca224fc26448a1a9d243aa24ac7fd0a32329424a4185a3de18c4263818519d919565ee93b317f9169e32887bb2b091326328968b23de53a205cc027037602e49c4839d91c63fc205cc6890376009c05c88b311961944737858c8173009c4f280270d321a2461e803b0d3a132433881bb073a)) (q (ReplayFast.packedGroup 6 0x3fe01380ff116a07b46188c2911862314602825f175507b601380ff116a230412f814fa87e50ea095c5f30afa393c40c86c7029e1e8c3d2891281ff03fc0958c2f03da097e0d4943683db308c0138c310ce22de42138c0504be07b4a1b425f98521f446088e0f147e27fc65191d714863a245208e2d0f3e30e460d8f3b207a206412f8a93275609c4167857508de25ba0f6cc111846009c6188c290fa219c47078a3f13fe475c28486512116290452c8b7903da1b641fc8be705ae587470f8b3e87f330a436c872b0d2e35d42fe893929923604855809f07f107b62cb8c050fa2383c51f89ff23ae290c7448a4114b227b43cf8b79103215d42be8bc108da1bf40e883d32c3a392c59f916317ce0b5c70f412ba712192c0f6943709d6194461c8671004e04ac4288c0d16e2383c5208a591afe1a249b08f81166e0d5442e468998162dc412795a48c9703fc32585e391f225b20d4c8f90c9606a20f6d43709d61944338802703da1cac36c8741182a30345b88e0f14822964127869b097617f4a6490af1b0242ac2459518849f30dc5ef8e1f049d142e5b88355049f587459b41eda71e19c407f812b049e19440f6835510a258620f6c24f0ca2009c42893612c0e3e040f6424f849e10ce4288b70849f1944013824f06aa2144b038bfd166e0f4cac4961d111a2e2c5dc879d152d0b5e2e982cba3ca177a127c02710a2581c61b81ed9d224752095c02727a503fe2f18671004e30e416b8a8d15aa2c646118c3116f230a4a878bab1822306c3e7879f2df6421492b8f3b293628fc52181ed05961544237894313fe3a2465188190a4a142c4de897501fe0154127812b07663c4a16bc5e3271250dc01384330d0a192c61c86710d121a2c16b93d30daa5bec42891e514822e8c5ef8b371afe4a7a345d34925b110ce21994368bc750dc2f193890d13009c98b92d90daa24122f1d39f0d124e2496c868b0d0e1a143238671004e4d2436a903926e243843bf93d3271e1a7436c93731482260c6bf92ed0d3e30445d18bb9069e178c42e469f90a22eac50f9581167d1a76245848f26464adc402888d05160a541d286e929291a269c48433804e241496c40a9972a2e444688b7e804f02a42198689004e506c9ce4533869a2cfa275c851181d138e007944088cb003c005800d141106ce5a4835d165502a605488b3004e06cc2758c5b08ca138c299869f22fa1b2ca1845338016003c006883b2176569c81144e3916645d495f8803056e0ab4a18875509c513ae45281b3815222cc01381b309d610cc62d84650da242ec005800f001a20ec00b88db29b23432275c69f1ded06ce05488b3004e10cc62d8465036645f48bb841b8016003c0068118836702a445980270866316c23281b30d3a1d548dc86cb0fda106c34f853311562c7c1568d5f09d61c9a34ec027015247acb7191eb2dbe236c75241b3804e046c4bf88450d3a1a7c0d9811e92ff009c08d80a91166423c2c6494b8eba37f249fcb952a1228ca3ebc0f32d8606440b186308e5f5264aae425988ee1312054c0a9004e4e72054c0270866316c05488dd1dae22b43fb872f0fae02a421988dd115a1cbc0c3841922fa252c1ef802718b63b5c3fb87cd1d5239e485e863718e6142486283d911121e7412c8f3f24f5096612c96e32dbe25fc310886710d61d741a48859181e2f7c59b893f16e125fe66c872b0eba21646078c0d17722d543bc89fd236909665e88bd3179a06ec5d8874304b2475a397c0270866316c05488dd1b761cbc8de494b804e10cc62d80a91dae1fdc46e88ad194e061c03a493f96aa52d463d49079d364b2246fc4c126cd232e9858bfe8faf062c0c3807519d912963eb84a4914b009c91948a1837a0832442c6ef159d211647194008fa7053491047758f3e1f4c1258e1513fa328a3b5c19d16590bc63a78c2905e2303a3a7c74f21d22d723a4c6d91852303c3a38bbe8db31b6451b8bc08e5f009c2198c5b100602a466d46f597122dbc1f08ba08db31d0451c4699869e2e8a337c677232118b61a78c3e8b4f424cb174563abfa32d449683b1086d118e1d8892c839b131439440a9804e1a7434f91bd0d32009c054843318b6118c0e988dd0ac607342d388571e8107360138c5b08c6074c46e8f390dd61ffc8cb869f0d3a1a6410190890e461d6c43084c5212e4c1428d9609039a54ec3c591788b4f158c42b80a90866009c62d849f08c6074c46e88e91e721bac3ff91970d3219c46158be9175a2e545bd8b5f07c20d2c1668a330b4e126c2db89cf13122484194832b087a078406581930e46326c1bd885f2601169e0138c5b0dd61ffc34f869d2c020b647418ab70db1158e013843318b602a423181d311ba3c6224fc6eb0eba464a231c02718b61bac3ff869f0d3a1a6415b82b32dae38443cd875b242902a601380a908c6316c474917488c702a434c8027093e118c00d81b3246513f6974845e8367238c20483c30366222a24fc027015245dc91940a98d3a009c05487f5093e316c79c88e50eaa0adc15684e39b5e1c9c42084eb1abd127e01380a911be48ca14dc72f17761d1c605427f97065aa45eb40a9804e4e5434c869d0866009c62d829b04fe046c33884e119364e5c24f96d1015212542718bdf0e8a2d3a271c4e30e8a4682271cb25162e2d12054c02708660a6c39580a8893f) (ReplayFast.packedGroup 6 0x2374459869f0bfe01243d191bf195a18e4683888310fe2124b1681dd29c254ac425824f1956173433885691f4a126c1cc86ab0f2601f41368299057e229445a8c2d175e302460a8bc5184e06742be879f154522d66d088b4914b2d0c59c8b37167a2ca47158e94849f1e8c8df8d070eba17fc3b3884510c2220ca70884b03ba54ac024962d109232b47be872b11e62374459869f0196363403e818d041a4b7411d849b2c62093c5a18b3916522cec7159084849f22946d0824f1e222904716870317e122d67d58a41148a38b44f1870318322ffc8138bba914b30b45d78c1f184e41746b38b7c8f471d7442288610ece1e943d182f5114a341c44194e0914b17fc42288dd11e61d9c430875d0f4a03ac07688a50b920bd44788dd7018e22d487388c1a9c2019a45ac2f50a861234058808f2dda1aac038808113ed2296872847118de00e43318543010201c404784208f4b17fc3d248458bfe1eb61bc886a8f4b43c465547a38bfe1a9c35bc07f031a31bc96e46a7a4d603bc2d480130cc6124a34fc76311de408234ec7ad2405040e0818bfa8d17316c5fd467394b246322cdc60f2e05160658b8b7c8ac3165c30b91131a61141e47e8d9a89e713cc02545038d1a4bfa265c9a325a112e63ae8868896344b4062888321ce122624785ae83571bac3ae97048343581cb534185abd2147a08ccdd528b1042e0c680de81b7212c23e40b98d6e036c022837d0246031405c939c81bb1b445fc40b981b606140d0804506fa048c05b80c5021606ac1e980dd023202e4258848900ce0774171859b1fc21d7c3b384cb0046037c25c86aa896312cc25880df8d4e009c35640b981be036c022837d024602dc062810b01ba04640c281a10962003c16e80b9163e3f14a1b40b9808a0df406d8123016e031408580dd023206140d084b1001e0b741e980b911e650da06fc04506fa036c09180b7018a042c06e811907a606ac244806703ba43f4171859b0ebe03a42cd876701be3da2244c4890a0613fc3b28581284e14f444644cb8102157c10684ff09aa122403344b987a6238c02d85c911121a3c0f8c5450cd1042e1be80c1034e3d5a06dc0db0ece042c3049436821707c417a810b0d6e03142d594a10a8258720f8c6b70216015c06281a10b56587407b85410d3d008e01380228217036c3b3943681bf214c5fb40dd83b20be41e993a081b7036c35b81a100ae35bca1b40db81b61adc1be804502163d5c34581a71ade037c88284b709621574339850700220bec06e8d0f149e0774033848f2465037e35b868b01b60df402282dd0b3609040ec81f70996037c25985c72825042e06d86b706fa011406280b70182042c0f88ce10972140c25884b3220a03dc16e936e83e300540ec81f1001a19cc25b901e8973338424492e900ce0b8c34e40db8d6e0df4022875f0e82036c88284b90d16141406280b70ac2520c6e08db901ed036e3af837d008a487435b80db0316068403b8f57096a030428285030a764ba4b3080668e8307e416e82408da321545f746cba0fa2fe235bc61f0c2a50da34fc2fb29411a7634c824108ba0cf41064699810201f416e8241163e1172345c37d008a3d5c2828503034e14ec33bd2e926ba019a265c20d010201f42654673806a03dc0ec81f3047d132e265864b802603da160c2c107c6430a2baca8f018e018c87b90e710c60c6a297c0c706f6185c951812689af0d2c0f48c951c71134e1e988f3111105464788889110e197c873410386f2468c62d404396fa2ebc5a1834d033a034c35885b116422b7454a942d185a52ac2ba8103172e377c48c8b171302261c4c180ad0ce619dc4f58951126a278c4cd81070b760b1496484391276312c5b083af02a2249c1bc856300860c8429784d709a6074437e8c14820750b46168b43033a0f24229865125b22234325868906f2218c5b090ab259202b44cd894d02051a2617b831b239e031c14a80668c97114c1e48651111a50b42d885390a861ee431785a50b5a19c4309850b275d15d6a1683df20ba0bdc8ed8d530792114c09a865125b22424446862f18b20a2c7d087c51382150c18c88630b49149e08d8bfa8a172fec22980bf1cd6562c3768a1288db363c413888c87f3212ca4542d798b62e1a12fc027170d093e3288b86825704ac9c441ed88da149a095c4eb01fe07b4095843283db194431792750c62097c2e98cad215642fc29a848b24ce565405093eb0d6e0a54aa0844b239d04ae0958851181904ae0f680ff24ea1944318862f04be06a4428812b18721b6475f93a31c1e290452c824e825719443178851035204ac16b93a3215e48b477642d78fa206a4328862f0a1242fc656885127462ee43008b3707a60d54746888d0f3a5762095c7d10b2e383c5208a43148a35fc74489e310a221748688a7d17fa142c0958bb884bf009c48283f9217e32b430885fb25ae097c5df8b3d185a2ea45bb8c0f17ca1d1c7468a1b18be287a12fd0bf195a184496b85d30a12009c36c885d143a27fc12f8b7d16ea5c049e4425fa17e32b42e9861125ae217450d8c5f0bf61424013825f184e564c16b43f98ca2009c30691d121563bb429a848b24ce0564050807f01024adc35b89092dfd0b5e85f8cad0c225a3a12fc25f143633c450e89ff03da1f4444b91d707da2e8a12fc8510d3221720f6c0272679)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x37ea285cac3217e142456982f72ca2167c28544af8bfe174c2578c09175e2df450c8bea8a170bdc17580cd0a164e3473583ed0dda3664add8a2b0f4e26ea31ec7cd158642fc28485ff05ea5944056863d1eba1c6c735463da7c212be2ff85d31be6290451f8a47129a27fc49094f7095e32845fe8ba3166e2d542b0cee3171512be5a08b5f180e2eb46f88bc2813b536c9fe8d3e806f02741b284af0ac22b4c01b8a2d1d5917c65998b9f16a20d5c6e74037813a0d94257856115a61d546b685ff240e0bd40788f4d06861fbc1008037097e3e322b0c09d06ca12bc9038ac300921d546ec8a8505ea18e466793212e0a4bbc9ba818b261a1084a4080dc895f02741b28dd9273909fe0c59204813f2b3c04f89e8813b1d5404e837919f2376413f85ff27390cc681a84c1141109fe04e83791bb21d5467c827f0c2e4e7213fc09d06f2376413f8dd085d70bdc4269355088242fc3bf427f8eaa333c4db809d2b420de46ec95cd05d609fc198811b0d950cc61bc863923fa2124024921d095e15841988b9f18fa03322b0c63916664af463e89d8895f18e45ed92bd18fa2a1a198c63908620c1e2858bfb2b2a16b2163cc33278e0b1a13fc755199e26dc04e95a106f23764ae68cf90ba60c1c4af827f2a9618f45a08bad278e2c5a183c75519f2174c77d83791bb2568466791fd00920c1c1988c3317d62d0c235c719172d0cc6ab98331088f2e14218c5f114d10cc66ed832594d238c46ef430791662cac5d78b9d16fe19d40698ce31482260c52c832524490bae3aa8ccf136e0274ad083791bb23bec45995cd19f2174c3388fbd05d62eb45958baf173a18f40698b9b23fa012490e830713623eac520898314b20cc4192cfd303c2126c218872685d73ef43aa8ccf136e0274ad083791bb257341758c3317d62d0c31e834d17b247f4024921d060e26c4b448b9685d719c477d88b3138a26dcad08fa10d4a1d5477d88b306f2376466782eb2ae50c1e35282f7109a1bb43848f9a85d7291c4908a4113060fb431c834d033a287c21c8325075e0bdc7998f4f109a037ca408d42858f17c44e2409d8c7228cc04e8213804e2fe405ac0270da1027631c89fd146626dc3aa8ccf23f602d4863834906f60b1c04e8b4116be2eb45bd82eb186606741f693c717d2355c2f080d31afa265c4a48a41087a041c4c18213065d027631c80b5218e0dec3aa8ccf136e28cc8fd8307013a3f9c5fd8b6d17b62ccc5cf82990be2226204ec63913fa02d416386430c820c1c04e90c7136e16a42d280bf0616122c504938d088e510c03b947f1d95027616390c706f60d243aa8ccf136e28cc8fd8597013a16a42d29417017e11ac504944328fe499a235c6ed146d02765fd8b6d17b62ccc5cf85e101390c1e31c89fd016a1d54175ca9b22a2375c05f938d1f7d0b1e3aa88a4816b1d5466789b70c7227f451991fb0ba6185c2ff861305d60c1c41f95cd0c26185c2e98597016a2ebc5be8b611a622d0c5e285611f0e067401e81071292317c6ef8b970a163b7a05ace4b0bfe185c05a8b2b16ca2d245ce835101a619d40668fab2d462dfa066c2f7109a4e343768a48816b392c2ff86171f0e02d45b58b45164e4d5433a920b1cd62d8a05ac6410c86184c2ff86170ba6165c04e957e800700f40ce894d130626bc08392b109be40fc25780cd08d6000a04ec3ed14d219d45208a45148e25344c18a5913c6248400e8ff3143e2c9454e8b2d25620b1c85a892f128a244405a80d520e2027241fd1fb16822d7c6038bad16f630cc9e38be9178649a40ce834d007a034c6ab8f26860f27f42ff86130eaa26dc31c8307002a1bb48ac847113a50c367f38974860f18e418386eb0dde077c03284930b5a02fc7cd960b22f50c1e8008eb3037a0a3414a8d5b22b10bae4fe86130bfe1d541758863060e0c5c1868293159e2214759801520010c1e4fe82eb10c62b4c2ff86170ba61d5466789b70c7228cc18380ad107e28e437686ef26f928e63aa863913fa0bac4318ad3060e0c3c4264a19968624645cb497597f62db45998b9f05320d3450c483f96822eb45bd8c33069a25d2183c31d26ca0be42d6915908e25b02175c9fd0c2626dc3aa8ccf10d20c4c183883f05d6437424e8015146f11c48ac42eb85d60194b258f62907f27f431c85ac85d720fc29d8f631aa23ddc1754a3391de4b1250cc5d31dd62fec5ed8b33173e2d447bf803d118e355c0ce8f2693fb27f49ce4a1390b22fba504c755206a1bac7ce8e83007126de3aa88fb10ce183c4db89fda85a25fa4f2cf7f0b7527561d583a5030e46aa4e3c3df074a26c24dec11b12fd26de3aa88fb10ce183c9ce49b1a0ba38aca8e49a79f9e2dea4d2cfb5186526565f78bf90f4e2fca4c5cf7f17b525fe5f78859179125d68fd8b7b24d24f1c6a5964692df2cc45ee8e3d1739249e5fc8857179123467158328916b0ed443e48a590ce23ec8dc95cc908b1d8c67c417d8f4a31bc03f926a80ab26944d3893700aa155c13d416182c205f40d8424f8bfe093c67c47a3932e33c44cd89831f56409444e46a78b9a17240c686a68d3f1adc935456f9e22547444b424fa6be093a1cccda10ade0e6444b829985322e7a1ccca41148638b4744870318322ffc5dd8c170afa1e7c40c429987da2db2136c3032b1d093e3ae884510c21d9c39588f111e6) (ReplayFast.packedGroup 6 0x2254006800b001e141c00b89bb0e8615f43c8931d006626344bb8a43148a3a244f1827b207a206484a86bf226e244a3c8c00b001a003c64791bc8d5f101c1a245d989f64cb2283d1950016003400791bd10aa28ac271c8ef25a9049647d860f06f221c201cc6130a0d00ce2ec8033227a0dec01c41178cb639ba01cc6af0067045c271800b001a003c2e985d91f7e4c7401c80330bca1784a678c3b1075045e005800d001e174c7df931d022e533c09285e50d5f44f452d85d3001e00340058033220a03140914125822e533c2e9800f001a002c7df931d0bca44f41bd85d8822f20442ec85d3001a003c00580390066049408b886122665c0c9ed4117801e0034005811722e113ee0138ef8822f296c2e9800d001e002c01c8033022e13ec45090e71d2d13ee2ec8a5b001e00340058125220a00e4665931d1076178462441178ba6296c2ec945d1fea34a44088125229641e4007800d001626ec43391050072332c98e932d0d5e1f5408b883b0bc244f43d487912a2a343208bc65b09f653cc2d7811708a104962ec8a5b0ba6049468693db11e6517477c4125801e003400585d9220a2c6c092815f998a28c2092c00f001a002c2ec8a5b13762b0c69485d310da1d9c83c834b059a07a4092913d02be55ec996415f94b61764006800f001600e48828599199620ec2f0931c824b109c52d85d90ba6003c006800b0066441409281230326057c0d88599265a35a446283ed1306266c21e4a5b8bb20034007800b14b62a4498e85d70bb6533c89e8c9b187d31261bd913c987f316c77c4c3b8ec2445a548c00f0ba6002c0068fbe94c73a5c32d829714c522862c38f908bb30034005800f0ba63efc83b800d0016003c98e8f790bb2179c52d913d2b023be22f8c49b247d0ece1bc82ea858f4e7460382c716f630ec1d98a910eaa431c2f888a10b512a4637f8b5f0b622eb45a0834d18660fb46038ad9152230ac48192c9204241444cd872b178636c42fa857d0cf2000a61dc379186f2114a104bd78946490c5494b238ad212dc46646c58b92173434d86971b6644146c692128767301c1638c1d0bfe47ec609963b0d8a0bdc7298f97076628ac05f8b0b8b562c1e2a08dd68d8b2d7c3998b7b03d24d649488671130a4b746428b06876717fc8e68e53076628aa2f8cc07058e17fc4368b410c7247ec6198bad16f60de44508047153616ac2a084931d7e390433885710be21b1256fcc0715fe0b1a450c0bf15be228257fc02717f12b7e37686ef14552286185884c86fb228412142c78d6208e65f491fb058d03de1be846108ce101c205823901ee0472551c5c7031a5802543c05b09a63c040f84a8585ea0dd49028d170402027a093c3df27c9038e2ff837b0a5e03144528123024e23cc0714a8386f60bd472b90130302496a537c75d05ea4c6c99a970494a721545fc4a49a4ca1c9251cc84b239a08dc40283ab24261e1c9a24a378a820c7ca4c85a30cd128ce5be8beb17b22d0c5d78b970bb62c5a516c6df0dce058c0d64a1986e25832504cb01004e2c824f4c67513b32df44e9c02716d925d68068a4492bf0b3439b857d007a067436489df13c2259c4d78e891c4a137c38090cc92171f5439b88179216205a452c6170a5e3c3c9ad91e50a8219b241fc60f21c120c608d8b6c8faf009c599471b975e1c260138b9e8d4b2694235c02713290ece17b8011017e0ecc2d585a914f61504231c0610cd90ede44c88951f56517c1ef87cd05ee1bac6368f971d0633d21d9cf551c950cc61d98462861b1d5419842eb9bb20bac9ce4307a4761e4a175cdd9136e57341db9207158601243aa830d05ca431c2ff8dd9150a26dc66782eb1fce4f1c952957f0ce219d45d78b7d16860c1c23542eb876e431c2ff92070eaa21a445985d31bb22a1401b89b7199e1a9416382eb27990b1e1638b4085d71d5466789b7006e2a1486385d310d222cc90385ff076e1a945618049061a0b9417586cb948229641d0c8550b722cdc0698b7085d73eac6be8299254a0bac1f68e6b019a1bac09e83a08d4b2fac5ce8b6b12de17c66da89c4876f0c349038ac30092431c2ff875510d222cc2e98dd9150a26dc17a93212e0a07ec97783df0dd61bb412080cb02f220c4393849b138601d47f38bed17f62b8c6ed430d936e0edc5f68755199e0edc5cf885b0eaa333c4db8037218e2a1443488b3240e2b0c2ff83b7061a3f9c2e986a50be21b0c0ce8b328be30bd44ef89db129a33c444c83df240a34fc10080cb159e02b42f846a585ea2d846ac8b43178a0d5c0ce803d0d86277c4a68aff0c4f3a9c084430d861a2fb2257cba116de2cd46ef8b88876f431c2ff92070eaa21a445985d31bb22a144db8ccf095e189c3e683b70dda213417b82f5243226c424d863d112e29044c18a591bb61a945d08b6f143e2cd2352c6750b6d0b1e5d682c716f518f64d88c09175e2df46198beb168652c45cb43b795a60edc569863c8c4f2b4c313850b0c7b505cb6046278bfe00543768f8d0e4611c425f8a8f0c4e037c42682f727d1189e56985ff00fa081417a809d0b3e5942257cad3218e17fc5618755095e280c28595e91db5142e3778a2d04ba01ec95444af958642fc547850915a6431c2ff92070eaa21a44598dd9150a26dc66787cd0fde1fc43f2863d0a16107425780ad0b5a18ac32786270fae)) (q (ReplayFast.packedGroup 6 0x1bac7af8ab323a631643c54a3997d6009c5ed4a37971a2e945b98ddf167128c659b8745164928ae5fe874516a52756609874516bd26ee0138bf493732fbc3a28b50931b21b496f8fdc92ef009c5fb48a191da45d2416d1bf1bae213485f878785ee544a3bfc36320251ab60628611219519fe952961c8147105c20c80a3001d19a66ea879a8cc31a8c350800e8b6b4a94927456f9c6215ba2cac65b111515d6007869320bd139e62d8b6c88572ddc5b8872d16e50e6e30297028503222c330903a83fb2f7c5d191a11715032648088ab0ada22b205dc3751a0102962da8c2c80c30f2417b88a111e223cc46e88ef0192004400980610dfe10ac05d80bf014a0c6c53d8365238e218443180650b56139c24981370502020421140cd8b96181c76c40bb88a625fa030c0cd05ee0324426845300222284478857507920294030962101760eac0fe839b0dd62fc20fec065051619a4047406188a6032400888a111e20bdc1e48a7b00ca018433481fc814b10ac06484531142237447988f105ee0f2405f8e4b0bfe093c20f95670122108c1d58081014a3ad2066c453019a2f6a0dfc3650635033645088f111ba114c06488ef11e615d41e480cd08560f7c0df8bfa88a703240098011114223744798453131a31f43bf84410cfe40e2215c0c900220bdc1e48d53014220b453d41bf85ee10ac2ca8365063606fc7ae45958b2a2fb2215c013002222cc17b80bf1c960c6c53d837906ca019414a82870db6275409b8423010214743cb8ff917e62fd440a8a4712422d441cccf65067b4b2459b41bf97da0bdc5998bc917e229fc5b68365067a4c6c18c831b012255e2064c8a111de15d417b83c90732023c0df842b06360324b108f0107561e1c426459597922db453f8b32885722840df811b0732023c47788dd11e60bdc1e4837906ca10acaae806300c228e4426442b85ee0f2414a809103be476c1d589d50a0e00540e1818700c63c04211879b010214720dfc42b0732023c2ca81bf1142023c47786ad0f8a1cbe2a185a48d5b433c62c45cf818e31620dfc8a111de23cc526857505ee0f24431885f0c260c643448049037e02443dc8267056209022cac8a1019a10ac1cc808f0f3a23bc46e88f311e222cc2ba82f70792476c1d583df030e173c18d868922821ee429c85430c5e46fc65686711f421ab42e9885f0c26108cadf85691f165bb47ae8f8d03c216546048c2d184e307c5f58e43178916566d095fb289a29044ed8e2d12261cbc2ca4913967230645ff8dff17751cbe88487048b9f0bdc1d588630b2316942d48543100910ae1cc808f0f3a228447788dd11e623c4459857505ee0f2403280610f760a2c424868923b60eac28380cd008e0d944308863027636cc6568423109a3544040825d050244ccb708cab093619c487d8b7d185a2d846498c1e8733228447788dd11e623c4459857505ee0f244c68c890e5e341c33288490cc6096c1438257008e0c6451b85cf06ca218c41d884d00fe3d3c06684790dda164496e84ff2dc23f9ca3c940508560e646168beb178a1e7c7214399adc209f41cc956309464592397c72f037e0a1c48980c914f522861e4888b12ee2284013898d8ca2114a4bbc3c91112222c2a282f70022244c81d80672222028494d491380c2059c53d48a187922224445854505ee32241458d0700ce1cbc0b381bf14f520ee17b81412426108c6b245cf80f601e403b800a8a0f0bdc1e485068aeb0f241bd91bb1379033647983c9019a0dec8dd85ce819b23cc0668b9e8a0f4aec8ed40cd879223cc47888ef0b9e22cc17b8651011e1e742838379049e0c6c34480bf0f72150c06685a50c261122283c8f311e22e8446e8baf11de173c328808f0f3a22cc17b849510762e7433a850710c615d43098ad318b2033422445078ca2023c47988dd175e22cc1e490ab195a02fc0638543019a316434493d50a0d20ee0238651011e23cc46e8baf11de23c445982f7079217fc42691bf1bae12742a180c70d921a2462c836516ca0bcc33893d48d9317fc25d875b1d7e17667ee91328b9f046c5cf450786ca2d9227dc8dd06ea134c1e994b300b6141c27d86190ed9141e46e92e089f713ec23088ad02c63f2a27dc40b081232e4233829105d913ce60f84a7804e2fc2232c8e920a641848c184fa883706742fa86c8845b2bcc3058a8313de039411684f30b9d0bbe79e8bcc82bf3a8442e411f8f9e54d2019c29105dd005e3dc967a801f002c08f400d98b22232005c5d9001a003c00580330a0e005c46288b71a1a106c5154033801a002c0078507002e4414019883b094e343427d932d1e9a459c1f68fb7145623c44dd815f129641e47b2846514e605420afc00f001a002c4dd803310763edc51588f1220a3d348b384fb265a129c6868507002e34a40af87d524021eb44dc479183d2362a254c951126a041c2dc81930ce24a22253c4a70066457c41d44a7806620ec006800f0016183cad1415f806620ec3078c3e806713ec45094cf001a002c0078507002e4cb40af8d290faa002c006800f0a0e2284a67815f1a52005c019872d2329057e3ad967880671e4498e932d0cea22545208e2d0f224c742538675001a002c0078033131a25dc8828b1b112a12a45208a590b721c14641815e914313ec9968791263a19d4006800f001656f428380171516) (ReplayFast.packedGroup 6 0x1ee42698b9b00c22e0c0a886eb00ca018c92696b30f321e4c00882f92aba09143e687f7075e2f6427783e72a36225a182c30500ed27be1b593428fd700543779000816721b44358761120502660838109013202ca3f4c7e90fd6003a116c2f506de404c4f78d1f045920ee47888868f2b0bdc1d5451d990e38e226ac7950ace1e620a0c7f91ecd033617b814118ea03320a0cb2305ee02041309213074a103415d8db302820c7c18d8e53109a13540ef8a910de217fc0328fe30236147226ac08105ee394c42685cd03be2a44378927700ca14747f1414185ee484c13083a5081a36cc209807d01420564b10883b0bfe3e5c65586851ca6510a066c2f7019a0c6418d8091074a0eac0c38141001d033659182f706ca33b40488263063e2134378807719c202841d38cdb001e063c06684d499b701fc66d842299db0e941d58c93030e36cc0078cdb8d42418443185ca828302840ac9621028217fc34b883524d92c8e17b8f75077a0dd4048831b074a1f941d583fb07fa003c05081592c4236cc0a085ff0b9a05745914313a39a0c4c2d485410b55334e20691ac994f3a4cb048ca3a54a46fa519c07f01021082086c76706f221a408691fd17b104364788c0911e60de478f8beb00c2165c2ea8a331fce043455f84f1008528ce1bc859711e61a2c55f8f1f00c228cc278c2eb19361d9c17a931b264207ec83a818b03ba108402f82bb09e21c9a650d0c1122d197e62d897e862b197c18a4c95a0222f0a649c3ab074a061c2114c8f977e236c5cc4c8d91b62e7a63bcc7722d1322678088889903046c5e44c7d94221afa631c8db18c531be6048baf295630b4631c57d0835199e08d80610ccd315e3b38d1c817b02f403b4c5598b62fc2624c3c3074930fe8f78c7d00ed30ee60f8baf16fa2d842688b9696370bd41b2908700fa062c103920495a7588c0d74aa384c64e0254bcb6f1f522e2253bc6ed0982172434689cd8b9a2a8c2e447c7939a2f9c59f85e517811b7e2d481c50f8d1976063865d0b5114fe53b86df233a221c29f87c495230a540ef4a8badce5802334c6eb0fee19a470848378dd602043fc90c8803f007c53e47fb83ea073a3f2c3ff07491e0e3fc87fb001d1c7e39082250e511c561ff800e8c4b1c84b39967e8a434d0439484d5163d145e391856b101513f62e885cb0976189226ac18f1ddd1246375800f2db2451218acf0121821f120d2c0192d2e50da03cc84b05f20beca08401986e2006401085430a7214fc2a2844100f20f4c18c912b03b201dc37684c908fa169402484bf26820c543a0800f034a43ac212c8f319c9069647c81a5244e118218ac37107a644ac3ae862329ca06a2172c7d1185106a603d8bf680f3006401085430a8a11041b8807903ea076437781cf03521f043c19239271106a63ac82e9047901e603c80190042150c29c80770dda132418a80c5062e01249c483710eba5b1c672407980320dc418d8319017e07640d4807780ee01e20d4c0190dda21320cfc85507422dc4b5e8b8a82af2904671407b90a22fba010c3711faa4ba4460401986e2212c17c82fb00325b040ab802100f6150c8948677018a0c440cf407b804200640ab82fb05f2212cb6083710f820ba403d85390a8a13242d680c50622380203dc0210032055c3e082e922520bec17c884b2d820dc4974867700ce03141728049096a132439096d9104e1092010c01902ae0bec17c884b2d820dc4699821500423c040d487c50cee0a54062807a8353212c29c8545099213f203dc7c505c6090c11e804903f212d426487212bd2202c013852080430dc42a18f010f8a19dc14a80c5033d006617a82f706e21e7439587590ebe1d7403d854300420064780867724ce0314248805b12da22cc47c8bf710a24f4cb038bb9181e2ff45b88a97171500662e7801880431d7c2a184930eb21f040108e9300321c54062804909a901ee3ae875f0eb20bec17c884b0352019429c85450b5a0314188804909fa1f0428b80db295a01e603d8079001d145e3ac87c106e21c5c389823b05ba450a27ec2fb05f2212c41b896d08fa23e49a090ea83531d743af875905f60bd417b82f906e24ba427e87c11e021f1443988370cee0b8c062804909aa1c5c38a80db0a2e1c7c29081a901fe54c4875961b0c611c7e03f90a908ba117c47c81ae8a2f212c01388e30a423f0445444fd8eba00640638c5927111096233818109f9055e00c831105f2031c62c80c5017e1bac1b896c1033e055c03382e30486012425a84c90f021c820cfc5430916019c0248cf682af1bac8c980650a72450c23e84c90e3e012411f40198dd6055c8c98019252a067a18ac371063652844d18a5a833f0dc494094a10f961f948a1401982ae0dc494086eb18b200643dc8d071a1e0c84b31868905f620dc58185ad091611c418a87250ff208847d6819f02d6061c22e415786e24a0428b815715a60e7462c80190f72341c540832102d61a24118845d030e109228bc75906e24a043fd81f915224a0437587b91a0e1ca487285ac82af1d645458371001e1fe45698c590032113c68781572cc6359417d88370a2e3f0a569c75906e24a04548c78b14b61f2a545c3712502067c62c86770f16296e2a185ac8fe304bc31a437d8ec6185c8ef804906fa09023f7c7f10fde003a0aecd3b0a321a5c317815d0ff2))) (q (q (ReplayFast.packedGroup 6 0xe2496444ef85ea4f9a216ca490e41106e80490c28763247c631439986ee567218ac3510f210306a1b939d062a030407bc8f1103d03062d388591a86169c42c83b10b4e21640608bb919360c5437580f71746214c4088ead166e1d6c5fe8b7114fe2f7c30384bb1ade011c64343158b4e216407b8ba301822ee49ce80611716214c4088c0d1a763054b0388c529d62cbc5238921083623c45fe865f19362cdc1cc85ed16aa0de478f84f10629106e42985a710b203dc5d18d3b182a23140608bb9273a204420d89c90c32292c73a96e08837169c42c8d3b182a03dc0608bb9273a018432f875b19363fd482882a70ba60c569d181fc83e3222c0f88888848f0f6c64440f78b4e21640608bb9273a214c408822d062a03dc60a422d91e60f4c7ed84d320761eec20d40f78b4e21649ce80c117722b8c60588f300c2214c6068f3f084a364c39586190c0e2ff4b2788c31a1a527c0658c648183169c42c939d10a608b4b27842d174603044098c1481834e742d38859085a2e8c1e98375048e22cc11684cd10a6204418a94b32d760f5481d862109de03040d3927f05f603da216c5a710b2214c12388c50761091e2d38859048e0ec66948c14848f13349ce88531022169c42c8a6d17de316c12388f1283652bc0a8894b0ce230343ce8d2f10523cea123d39d0b4e21640308a6d29d62e8c429822d2c9e175c73e8b8b16122b1453e8bfd274615f46be8975148228fc5218a45148e18ec31f8a5912863a244f18921216a1b1c0cc8cb5025a0ec42168c690fb61aea096c38f071a41c4096895912b62444123891494db169c116964f10b24e74429881397de23cc1e98c5b1a8a539482c96970f3a2ff4606899116a908b69ce85a710b208b41ba83d311e640bc5f78d452092222c8608c72845b169c42c939d045a2ff4409867128362fba40fd19d0502268c0a848138b4e21649ce822d17fa23c42d88d7110d60d246a78b7110a634ec60a8ba3118a01845c5909d1482260c86b8ddc845b214c2d388591a7630545d188c5273a0184a758b8b0d6215f42f48d4317de354c31c863b0c7e207c84e8a43148a291c74489e312421b1c0ce8b3715e608b42e2872b16e22d544148de70696204c536481fa73a214c2d388591746231403094eb17162c245628a7d102219c433c867b1a9618c465a8897025228fc52189431d120e3c704881e9aa7169c42c939d00c22e2c69d8c151746214c462857d0bd22fbc4088d4329d625d43388d4b112e290c5228e8913c629b46318b550b8a2cda6a5c7cd209a1bac9228f9d1d06427c28d807692eb25d484e4d4398b62fba69dc5a710b234a60138bee9a3f41848408ef3001d347606983511c3e38a48014d0d9c662052676c60514b9249e62d892699b7030483d4c878bb217225eac75119d9232e4658c8728d92f4e6468bec8ed71dac5cc4bb191b6399a5a6c18f01bd2cbe4628e8090a7169c42c8853181d2b8e1ba92cc90a7169c42c939d10a63044a168bee94e7316c5fc4a3b990e31e234ac2f905f601da349c63517ed169e61a81ba85df03041b1831a83774e745ea81bb17a650b45e442658d261a520ddc1bb15c62f620ddca3b1736336c5ea81bb17a21f444628a7314863a24132875d179a0bbc78a8b4c84cb4e745398a471242290c7448a41130628ec5cd88c517aa06ec5e887d11122336c2d3839b17962f34177806104ca2ec46b58a858e862062536c7512369169e5e3939d14e6291c4908a4513c6290c7448a41130628ec5cd88c517aa06ec5e887d11122336c5368af9156a018454288f1179619d41328bb1201635ac73e90950d8e06642d3874317992a1666c82a7165e287c5b44a7394762e6c4628bd503762f443e88e8114e528ee5428bc717aa06ec5e88ae317b2336c9ce82ef06ea0f4cb4b92cd169a2ec44c88bcb29ca2f224c8c81514762642542cbd503762f444088ae317b21f4466d939d05de23cc03091611c8e5a5c8288b8317962d345d88d6b1a5e230c4c88e9d14162da46788f6115090c56013939d150e32bc1ba83d300b60c542694cdb99b62f5267bc8dd19eb22b44559671192f15b406f41bb83764e725e7c90315c7009c5e44a7399022e0a52ec8e710cd23be33a80cb15c513be1bd92f085db118423382ad05d906ee0dd92451791106e0b383751e7e3e220ddc8b311ba23bc47988f117b22f4c5cd81bb08361f343ea8bcf0dd61d6c850872109362f2c5e3867500c2326c5c1939714ba427220dc1bb11e22f2c4798b9b11de2f4c46e8bd9116601845c18e811482291c4c1892119b609965ec8b9b17060f9c64d8b2f25922d341bc84f11e3e4b920ddc8f1179623cc5cd88ef17a623745ec88b309de2ec40dd8cdb179a1d0c0308b83179209949f6841b19ee325c80587cd0b8a33b45a64265979223745ec88f3173613bc4788cdb00c22e0c87388ef17a62ec45e687430dd606ec459879d10fe34343e68265169a3b4c5058cf1213a19c48f786a98d5233d2132c7bb00c21bac3ae91931e661c84132879b1d0611dc5394d0d9cc23a0220dc061170623c45e588f3173623bc5e988dd17b222cc9f6863919ee1f347408ced148a2d344f1875d0836299c67c8b2f0c162f1a67bcc730dd658248228cf59d0601da676d1b514763a022e2c75d0b8913be2778cda8d2b1a540074cdb98b62f22277d39d1e36) (ReplayFast.packedGroup 6 0x391a37dc0c50df535c607287a49aa726ec6164c71ac2e316a1e5cc9f079631c46838886993f222c332903a988f03047878bf4900f185c05286512156030c00646dd86f60304305c61710d5171e1bd860b23ca038c36e8e548a430dbc3059019188e130c2e3818f0a42212c9cc45c7900e171a290c60b188e130c80c818f2732327c17f83010a410f461e8845c8b8f4d042e38f06997f063cb6b4cb9849e145a651c09d0ed9313695285a50b524dc42478804949f03148a648418c2602ca22ac6ff004e4f5c052845528311c7e0138633814a4f821bec37d17fd164e060860f013a1d8c65f437da0ca3022174c76306fe243c47e82e90c260df4040884088ab009c03c80a50883514442a93d685f717fc422409d80f20304052802728161f0438f809d0e561d9c058969f2b9a4a341bc93e11b4232546f48a0b19e2115486a8ddb0ce246fc9b580e8847f3cb417d8df4830b502c0c28da1192a205c7a18c18813b0de404e419f92161d0c6054185984e08fc616409d804e029403c80c1189a145c3e0871f030a3ccc04e8871054e185c309819e813b06147998027014a030462685170f821c7c03c890319f247f4787819f1bd60bd40ee831b00424a942d080bf00ee1444a8194db013a3eec6e19470833f01243e08a4f03ba4a940cf84410b5a2a3c03b80670a22540c7dd8593257a55d4319419f804e4ee42e98ddb2b9a168485f831b0c5e0bdc338819f275d3136060860f10d91c7e01388b3274e4ae4307969f06fe02c443841858182061405287c12d3e02c43078cf88a2f17fc81081ed90da0dfc481418583da029401380792b9a1f0406081851bb621546078c151816242c8fe8bb888ab19d4acb41ed814a009c9d380790f82502c0608c33184a304c6158c1d0e5a07b40e88379030a4ee49e38767123643e479d41ed814a01e401387c10182165c0c281ec85f719c424d92dc83db30ac6098c1d0e5a309461995cd28164ee46ed84cd102a290451f89ed1c5a27fc37e960503d906161bc80270bfe33e461b80b1079e328a03cc0c1014a009c3ae8a852392174c2ff86130c1e01241d98dfd06f24874a0587c1274e240c3a0844d00f2090c0c283bd27c20bec6128c131856301c5e18b7b172a1f442be87431d390bee42a8bfd17be4e8c0cf4185830a0bec75d418588ee0774952802700ee061422a85ad08e218bcadf871e88ab4a9406385a100ce31342c9950280f3009c1718455254a11dc28b82210632392c1908079030a1e1a23bc84b1d7611da226cd83089a4c82650c6ed0c5e422c4e18c218fde1c9a4f4cb6f13d22daa542c6170706468a48ac9151b71280e0c18460830b009c288818490170f64432885f19411a06425862585f2354a2ebc46708be060465c45a7975e30245b08fff1789159e8d395068a170db48d140a5814a030223bc6ed0dde01da229c0631e024fb212ecfbb0c5d061612e8a030a160612214c4c11f1909762b3880b2d3201f412e96d8847f2f147218c1e814b138c3408cad0c26185c02484531452217c328823f111a45aca8985390f8a0a544318291048634bc3ce85090ba646fc31288f111e622cc013844123963e2c6f58477136202944659407293610a211fc681195a185c30980490ca2114c8b595131452218c42f91bf0c4a23c447988b309c6009c440831708824fb41878511109a01dc0e4938d047e175c69780a528f2169cb70940722ca2f5cab1468188a6499c85586130ca24dc427190bf211618bc340865108a6499c8558613217e18bc51488f11bae422c06f88f3004e28cc33893710c2e05e4431885f025211fc31288b30b2e138cb73884b093a0d0444683af26ca07445428c2718022e3c5f18b3b064a2dd2542c0271362174c54285811a612a169b98a3f128607f45428b911e262dda542ca3f128629044f6879f0dfa1d0c1c78b808c4b114c51488f111e622cc32884e3004e2ea45d38baf1742412c31292672156375c3098b9d173220542be8a431d122e8c3cf8a848c4b114c51488f309c6009c5d7904b11e22e845d38ba90ca246fc8b58b9d2a2620542848a3f13fe475c5d144299842309c5f18c17177a403c6d086750e6e4364214447780ee1bb4013916b0c4a11dc3c342b78d8e398c70f420b856e082a335c7d50cd535ae9208c1c9acf556460e4829905206049444829a51220a40d64d658d4248a23fec7fd0ffe003a6afc5c90b9a356e17d91549aaf315c46e810c9aab093c0604d5385ea0bec9a0842c9a97131423b80151f863e5a228c4e30c1e11444354d45a9563fc461088c318010e1e1c38a2917e1350e59485f51711138e639942d09c62f2269dc4a32cbd34362ff86a699130d0419f8f950022081a639c59701811a9e2e485cd0d4e063493585aa989f48fc5a84581972e2d0c2c08bae96b30fcc63d4a7f973e0f9c5c340ab815601da536c98b06552926455818f1151273600780df0fea3272073c18f115500d607380349393341c060495b8cc603024acc65b0181247e30780c0922b181c3ad84bb189e15b44e6407391d201ca429c2f7079201741d580a102b2141a414d28900c6058c9114813915a102c00742e180fa0b8235dc2f5068235540bf8ad28c7f2d643d38b548c77325c45545d7a40a448466245a797120f9c7fc43898cb657ba08fc2cd033a1f3c08f95af141a285c4ff89210ef6)) (q (ReplayFast.packedGroup 6 0xb5c0a38643172a2e1c05286eb18b221340b88694890f1d4476941cd8c263fd202ac05516fe3a1402a8b7f18e62e0c31c8b87090e073430b85a92a421692243cc7317060b5c223c375158507365948c7317062e245c38487168e204431c82d714c22bb45548b812dee2a8c01e853116c60d4435a8b8528fa21ec2238b8f0f9a1bac3ec85ad015a544c8cf851b0a3207840e647d998e62e0c16b86eb109a1f3443988111d261a5235ac351007a15f446186391bae46fc056847f207e26ac4da8ceb19e224f410c89e10212041435a83f7112a22643ec832721360b2410e4531970231cc5c18b870c7214c46eb9521237d14c65c48b870c720b5c5c2887b171e1bac67e909123de146c722853090f71e844c84531a116037a243c05516fe31cc5c182d706fe1d7469b8a85158601245c3844d05ae1d741bf8ac3150a01243a08215172a22444088cb9170a2a8c5c48b6328fa006422387cd0fa22e3c3758f5f1a961c82223c6751d3e2a6202ac89110222e246398b8305ae01545c0875b090e2ca426c8b4725b632e42238b6289b32e24594881105ae2b0c10780470d922e14218836516c5121e64d82d680ab2e244618c73170615f475c84d900aa121c75d8eb4890f230c5308aed1552382c5c54055899a2e2440882d718e62e0c02a8a852dee1364461857d168e3b4c3ce82cd1d72109c448863914c22bb455489e712423af47fd89031716382c44683f103320ebc21d405589b231cc5c18eb9171215f426684271186224440882d716520124551819d00aa1d7465c8b850cea10c43638b6313b60db467888a3102a127c5c740558afa1334461881114c22bb45548b472dee3714769803d0fb614c44f389b51d6a137c7058055090d14c61ab82cd033a2484557853110f6021226ccc7317062e242be84cd1186204431c82d7141e28544d789e31d763984594819d0d8e19c433a8b850bfe46fc96e847f2392126cb7b84d89cc313345c48c7317060b5c542861700963af41b78e610d8e064c72a4ebd85ae31cc5c18a851ae53aee2668b8918e62e0c16b8aa30bba2a145c2804b0b8d3ae65c48eb917162d1c3ec8679099a0b5c3a18dc51c6e282c5948cf124a62d8c2908b850bba47c275ccb890cf215f426688c31122204416b875d150a32e45948aa3170a06748f891fe9d6b19eca864e0b8e8615f465a8e0b10461f6c49b869c922b1d6c48a41ab860206aa30ec61d13b93aa605f884c8aeb15d43ff4ea781d61e92752c6170421393e2188e4e91d73cb45208a591c5a16f44758d9085af097c16b4c9f91ce1142265cc9f09964672725c8d311b6392a750cfa113ee32225c6c36d186d0b5e5c582d709c6532a16bcb9705ae2e345c895610faa2e545c38ea11d4a2e141278e6e9d4b2e343ea8ea105ae28a44788b8917162f5c5c092db1cdd3a8616b8a2911e22e240a28b7f171a2d8c8378e79049e3a562238b289c97392c5ca4e85972a05145c34e838c2e21b273ccf0f18b509769f696110a26097273ac695063d1b5e3038d6f008e4144720875b0976321c36b921a9cdf20d40524e6d880e0d9c22f4e6787e23ae2731c7db07de225a730c6710cea406c5c24e578cf63b72728c2651159393e12f8b969c97138c5c84e498e8a0b341f5814d0fa624dc34e8ed29c7b1bb43778ce09c771c3c76c4e3392ee30c22c7c18d264d15762c7855d0d1a17222ccc5991c5317fc06f4e19980e15f46154e0b91b658ba01fc2fd007d1e8e19187a28fa7236c3e946038c0630ca278d2db09e1371646d8e0a9283224494946e38dc625024bac5b11b890ade2f082b68cd723143354491802a1242463c8c712e933de2718cf692bf236c4af4da58e6e3692704c43117f513ee27184fa91a30c8c46847758e8a1dd2104c6950411334e4628f6495671fdc5594ca39946008a09bc1372dd524662f089188b1726dc2c542ef85ea0bba252c72d0949311617e8cd28eff0bd43bf414f90b6053a180cc45017d051682c80a4817f0bfc0a24077817e01da098c13100ed04de09b807681d703ac03b40b7816e01da09ec13d00ed02860508076828b0c0403b4097812e01da009c01302890046008814481df004407740f1802203c24a0cb5716722eec60c89411749257e1ab895e87a30dc41e84e0197f62fd45f88bed176a1f5471d4dfb97ea2fec5f88bb512162f6a6f8c89529e251ca6f3cc47167934ae5a88d2b17e13766b748c329bab2dcc5ab8ba522b62e32005c6612ba6002a6e7cc07175a06745a040f39bd238545cc40a7814e03ca372c6e51759371699892af0b7237140698b2c8aeb420420c85749b9b0dd447482ec9b933e1c5958b4906a22d926e1cb8916de2e8459a8b1717b92ec65df8bb717662cb45cc8bb116cd1ffe47388ad11561ffc1324db59d063e5c03b4db18bca2c5a6d5cc33172a2dec5f48b5f1a3a2d026c0c4671b0211826b3cc1d252238c46b34d43ab925b5267ed097212201da41bc519106d141e8c985069547350c5c046038faa301c5f48bc32486211a099c13300ed0c16013921315465312181c3030609141e00787f919f9140e301850282cf059c6838651017e0a1c2834d9f8a8a118422f81630522019a6ccc5b11b2f1ac44ddc9bb27812ace3758ab30cd1363e1e981a51111361e42583430392421a6c0c2ad261135ee29780669ae7012c8d285c78b8e) (ReplayFast.packedGroup 6 0x21cc55184e908d626947c18675105a2d1e2ff8ec2957f009c5f947a792f61e9a551c873271525ee7c18873109e13a455187ed134a25ec45c8abf14e525ee439884f09d22d1c4bd9586968f2a8c3e688731f061fb44d2884f09d22d1c4d383ed112e291c49082eb136e0d241bd8a7310f241fc43d4aa390e626547c18873109e13a43aa8b85154623ec53988fd2b0e11ac4d28b47134e2e3c43d8431105a10a41a6819d024222cc34a88790872266c3d189832516562c065807717a304f40554b8f90e6213c2748b851f061d545c3c37b1d052e16439884f09d227f47c14aa390e611ac7c1884f09d22a8c5c289fd0c2e36ba5c2c873134a29cc7c1884f09d21d545a389a710f64e7466790212b0e10c46ed4aa390e6213c2748b8500063e0c16b8aa2970b2e145398873109e2afc2744b8590e63e0c42784e90eaa2d1c4d3939d199e3364810958710f61c646ed4b838196039480e887a97031fbc58fcb1f0e4d2d1e4398f83109e2c1c2744b3b8d361a5c00747a798161e9c60b446b90e611aa583c36505d52b2e7188ce292f75bbc7c1490f957e21cc173860b10f6302c7c188730aaa183c4d3890f0c7e45841ba882d12f63974530460b90b621cc274837b10e613a41738f83240e21cc3058e831e6222cc47288fd0e561d8c4d29409104b012c4124abf936e3e0a551c11b132929ce5398bfc953316c433a8a7327450a0e141938894e71e9c600482d97c61e9c5ef4283905a0a0c1a4940b29de0bac5398d7305cd29ce175946b14e60444ab34a7385ea361c4264a6797a21e9c5e64a61977a1e9c5dc483785ea578a416c2830692502c4168b5f175a0d641a584e9134e0bac798804b104a29ca416c2830692502c31f882d17460d641a584e9134e0bac798804b104a0b9a416c63f05060d24a0587a7174e0d641a584e9134e0bac798804b0b062f44412c0c50c2e3fec29788fb2299160e2cb82e798b62652141c5830c7e21ec1ab958714c2269c2c1887b0c7e0d74274834928161e74221828300ca0f3c8c582e68507160c31f887b06ba13a4a058a61134e23f4673834905061e74221920528d60bd441b882d1d660b841de88251359110e2018405001e23f4141946b05ea110a2c1ca61134e0d24a05879d16be2d041ab835d175a13a417a82eb11fa353c5339329080a110e1738a991bd646649bf89ad0886160c2cf85a127be151a54cc2f51c26077a173c8fd05d60bd403283cf05ce4dfc6f181db15a6421c2aa809e94cf2d045af8357175a502c1ae84e911fa0d2453383cf2309299e53089a716be2d041ae84e91a7e4814a058357175a23f41538d4f06920bac17a8837105a3acc17083bd20ea20962ff8c89104a2652530ca6116be0d445a04a618c7e0d4443d48378aaa481475989ac905b20dc31f887b06a20d747e7882d09d121ee59d87a7166d20de5af8b4106ba0d4427489a7105b48147598dea822f23d408b46b59f9a0cfa2aec8f1149513661b78abe88af181c82884bb11fe321c023837f2345000e00180c085af183c660425f8dd633f2113c8f108a106c63078d2c80070b5c0d8800304032a1402acc9b1ae5000e6ca800311e21362001c00306ea2dfc1bc91c7069206c45b180551722138c6ca405596522e240ce8e4b168e015416b8811059a393c5c286c917025bdc551803d18c6277c4f3894d12ce248408382271c49000e59481b105ae0bac5618b9117020804551845709722d1c2ae825f0005157616b8ac3036221ac2ff8b8505d6097c5c08b91171215f402a8b971186299c33a8d9513b63fc46788fb288af0b5c5618b8105d62e441008b890afa2a8c59481b116c601544598457168e1d748e485ff170a097c5cb86b514ce19d45bf89df13b623cc52c8cf1172a3f4c7d98a9909361bac6e5445785ae2b0c1008aa31652097c0d882d715862e041758b91000623cc6ca4003972e2d8c1a88751171215f416b86ff14c22aa45bf89b108624b2475c800313350806307855d10d506c616b880705ae0d9456180e1009220b417582f5063651d414981b10bfe0804565875d12964c846c1844d00bd06c61b2947505ea0c6c1498ac32392077c00a8201160e124a070c36515860bd454286171ff6031437d912d0096048c149852f1caa03840338457036223c41ee482d85ae20b441b88070b591f661b282f5067e33140c5923684030d9417a82010fb120de1b282f50b3e0c6ca3a8293254a2e1a416c2d70b56201e17a8ac7109a1bb403b47d9867e331404ac18b01e1015602a8c731706183c04a855d1a9d025602a80950abb23c46ca40a99f3a01da04acb6305ae31cc5c180550c1e33045c886391496219c4358b810e561d741a48b471ae6457c5948b7f007a14c45c2947d0bca15742d780ad018e1144082910d172a02a44a7857122ae02522aec47f007a19742d4910d015a15c481581048a63183c8af91bf0cba443429d855c89b328a45c3405580aa2e4401b82d680ab2e246398b830c720b5c12f8b970a6201543208b95170e029437587d90f7613645b1909126a220dc8f7851b2ade422c71444d99712097c5cb853100aa2e1c6398b830c822e5451487d91102201c59480a505ae1bac0a28b7f102218e435a8431168e2e1426c882c8fb32e2412f8b970a6201543208b950a4618e49f646b5972e2e2416b875d150a32e474a45318c72)))) (q (q (q (ReplayFast.packedGroup 6 0x32ac065926111e2054443088b322be0124936807f00fa38ec46f876d2ae6131c42481dd002a000c106823b082620340198a4d0f2d104e6e893e11b423aac1a6856f20050f1e15a90e508e2196429d8695078e1a3471d884c878f181432e915f195659f48ae42b58c0a277457980c123ca4d6c367865921ca4b720a8c8e708260ad44018265195e054448f915f100226dc41488ac856b239c48f886b06f229746a7915f02a213b42098d290eda138c3fa87f31056099400786e7030217b43664151856a000c473891f14ba1cac2ed84150826054413288030f9a34a46578d4f10aa20b43ff42b581821054209815104ca0ad445388e7123e297465782f7074a0f141e3926109ea443220ac91f22bd054648f915f0826209415d8151123e176c4738ff514a2209420987cd0aea570420a85850c3a28b22bac8e7123e297439585db1fea294420988250f9a34a400188710aea207a438d0291a9e2402412c8e71159207e42a87ff975a2dec60e8b5f0a3a1342347c2bb297d13b6473868f1a26448c90d441391ce104c34788a88827009c473891f1a9e2db448f915f004e2e7c65780b5082620b45f44413995e02d447384130006247c6a784ed22be34a452e886b06f21ffc25389b7104a19c440f882d993e030240fcbc31b622d023ffc6ff0eda138c366c8551d0d13b6473891f10d60de41a48a5d1a9e32bc8af8413000634a4528875b09da215436687ff18ba2eb460e8b5f18562dec1f0882c8d9b239c48f8d4f004e2db448f8a5d0eb634a40138bf111ce29440138bf511ce247c8af8d4f14ba21ac1bc875b195e13b41a4885507be009c438881f17f113d636684f50b4921c60138b51105b009c88d8985190a4eac5f944ed91ce104c2764825915e24044144413915622a420982648abb2154612453fa68e2924b24800e82a30184473891f22be353c064815109c632bc13288a9105214fc2ae87bb10111e9e4c585b88bdb239cacf8e508bb718643b38a5c8b071d746e045559a1233e46b696e0804b470c173855509b651ac01c8f210e561d542ff95d70eaa23f41b482e12e123d4c012856d0215110e47d860f10e10b9e8e1861706de51ac4368f310ec62092090c873109e13a44bd890f05ce29847c18873109e13a43b08583024226949698a670bda176c5398ced10590486439884f09d2110cac38f8310f6269c090834d132a299c43a88fb14e6067443c84432b0e22ec3d38969153126564398583109e13a41738a611f0617b42ed8a73250e20b243dc2e714c23e0c439884f09d21d842c185d31ad9160e1738a611f0621cc42784e90ec2160c53386131ada21cc42784e91f060b9c530858314ce21d447d8a7301f2110cac3819d10f62a8c4ca86710c260bca551c2e714c221cc42784e90c263e0c53984432b0e4b4c4d288bb154621dc3614aa38886561c45d82e714c23e0c439884f09d21d844bd89db19e235b4681487b90e6213c2748f8305ce29842c18a6725a621d447d8a730886561c4d2882d0862269c3b086131ad921d6439884f09d23e0c1738a610c26366a2c1c873109e13a44bd85828d4b0ddc527463f87e23d1a2c9c6911ef50b9e43982e7271111ae2a08d50865f0d8c89542e790e60a0c4ca400b91ca567c6b2800a85070b9c41684432b0e25ec7c1879d10e6009c62d89a50bfe22ec2358a73065e0bec8df85ab0c7e0a0c31c92a5015a164c305836510d6483c43d819d0bea00f4084894d1336277c75186c3000619c476892eb25ba11e403b460b8bfe35b22c9c97b18b60b9c41684cd1f060bec13e844310e6009c4d2885529bd0cbe3ce8f8305ce20b44bd8c5b08d621cc01389a50886561c45d832f0b26048422088968b2725ec62d85ff0f3a02c46b6446b9a121156058969e865f2904197894d05ce20b44bd8c5b0bfe009c26684432b0e21cc5398b8d0c7e0a0c22a8d710f4a21ec2fa8b8288ab21cc22182e7105a009c4bd8c5b0bfe29041978b8d050618fc539894d2b0e16ac056920f10f606742fa8d40865f25ec62d82e7105a3e0c17d844310e6009c4d28121134e38b44c187a705ce20b44bd8c5b0bfe18fc14181e9247e33fc19742e78886561c3d3897b10e6128c17389a7132a009c4d2812108d62904716923f0c7e164c539843108aa21ec9d9860a88d7110cac38873004e269445d897b18b61e74534889914e621d4b4f860f0162219a173c873132a21cc1738a730d4a110cac388d306ca0bd423587a70946009c4d288eb1533215460646a58cea1a92173c97b1f0621cc47d8d4f0c1e0b9a487c87b10aa182a43acf8310e6239447d8a99134911ae7c185dd0bca29cc43d88fb2d39110e5c28873154613a47c1837508862984309918888873e0c4398aa309d22e145a3882d099a2e3c43d85e510e62a8c274837508d621d44bd890f139629646428a4108865aec4d284411129110e7c18873154613a45c284cd171e1e9c5a3882d09460dd43ce872b0ec61c1c31f81e103d2269c2219204971f23f47fd8ea50ec635ca487cf8310e62a8c2748b850f3a243c43d89951d4a185c0588c42921f1e9c7c18873154613a45c28b47105a128c23580f9121e3f4c4d3490f90e62a8c2748375170a11ac7c188fd0f4e1e748ef8d4f08860bd41a085ff019642dc416446b90e62a8c274897b05ce21cc55184e908d629cc42a890e88d7) (ReplayFast.packedGroup 6 0x15f43e682cd06de28544cf84872186502c1ef8c5c86df0d5c01e8751033a17d42be895119ae278c084903f18c602b46ce417386de3a0a02fc1730b0607ec1b68d8310960cfc146805e90931574366483b8ad23b5a417c077063520362ae838703f2348421294188fe72fac4b88b7c8d77212c37786ed00ee22120fccd211829044e1c38113101a0302089c3870d760304089837b08220e1c3e684290fe61bbc0fc8727097620ae03b846b8bfe375c23585aa83f31bbc2ff81510e3a1724a8c86611bae16ac0fc8541008e1b2424947f3870e10443e686e788521aa2089c11308220e1c3e6839b018240840198db912723afc71e86cf225d0e6e48190210181044e1bd86e708221fd42ae83870f9a0e6c089836506f220ac8318bc51ac2581c3f99564905720b446e8ed718ba29246de85c1163d044e1cd8d571b7220ac08946e78aba1b9a416c8dd10cd104620887f58aba354a38fc0cb025202aa2aec7f50e3e1574615482b808e1b22414c077159d20961de82f7103f11dc426480d86ea3492403c6c1109903467338cd101a11fd63e8855d184a1c7e42a904c8e37369c71246c18dda1bbc03b46bb9a4a03022aec0a50ab9175e2f28d1c8abb175c5fa43878aba02945f983870aba029480b45d78fa22fca1c3c55d014a0e1c35d8bf089f723740a880a509f60de4543805b09a628042eb46bb8aba029438d8bf4870f1574052875b176a15743e687f51dae1aec330917711ba1d6c3ae83870ce205440528e47098e3434af28bf516a22fb45f78e3716651aee3fa81510f9a157446e8a491dae037c3ad875d070e029435d80611ae62a1c06446bb8aba1fd43e68c5d11ba292476b83870eba054435d80de8baf341c4d185d68d77020446e815100c2091c36080c91f96222c4448dcd06ea175e14885d6870f1fd42ae88dd014a0e1c7fd897e88231574052871e870f157446e880728b61d743e68ed711ba592433086bb014a2fd43e68c5d0822000c46e80a50e360e1a405c6910ed9201e2ae87cd1dae2374b2486611492201c3ad83651a9e091c309880b135a077c75980f11989201e76b88dd2c9219843b686910d7723740a886211a9d141617a86bb0a0a101456947f58aba02945fd47f38f3e17fc5e2857d16c2012c2e38b430d4e00f42fa849b09be26bc50780bb0b4d157606e80272c0e157442a92ac8abb0374013855d2c0d1f3e46788b71802054461347b18c1e457a297c37b0c2e14bc52747858bea257a38fcbf10e371f3c5f946e7957e309a366c71f17f51b16307845510d91a4640395668ca7424432982fd0bda3e5c346d2a5027a096c1e283aa8ca7194c328928c8ca742443298f970de247bc28d91791c8a422c3c39377107e037a329c0bf109a194c3c2956f2a26184c2d692950925194e329883b2519194e12f9091251a39bc03b91fd22d6187612f9091004e42fc24994e91d4e01947d18fa12a7917b617e8f970bd918165558c1c8bdb3b448488c3f027a311431a913f001e48c475b458b96de30248318c508aeb31bc5e242d98dd6213434a86250a36130416c80da8adf15bc90986310c6a1594007456f827631fa298c7d123ad14161e98d8106310c161828efe89eb34bc0c243398cea1c6a182c873257205449cd428f927212ec2828339105e1c9a11ecc5b0c2608f45b28e5b1cde3aaa11ecc5b0c262e940138baf06460a3c52089831c5a08f45ce8f0f23fa37245a481e911a2000c182876110da0c4c362849b1b2203345d34305974a2ea482796be851f316c3098027175e0a3ca2e84e300c222cc3d8428f804e2ebc62d85310ade22cca4b8efd23361a1c2c5423d804e2ebc62d8a59047a5a7c5d08675051e56c45538b2a847b316c11e86511d550a3e5d28b990bb639e4595423d974a009c5d78c5b22e608f433886751742506c755423d94b215d471689830646009c5d78b2b01a6176c5cc848f0c26122c03385a90d2a01dc18281db16fe13d45ac92250632472c6e481e1051e02c411e45db894617947e94575804e2ebc06386530b5220fc2e986170c262e84595969b17310c1617b8323004e2ebc2ba91cd0bb604d418283a68aeb150c29a85751c2e577a2edc2f706464734033912d1e66095c5958b491b92271c06994ba8aeb123c5cc93b317451556afa937b0aa915be6818fab113244041ef95f50aab144c3da864f0c6a05c409e4531975e250482792b9113e01844d844f586920dec5ac8b2a81430bdc08d883f0c8e5a7c685938d2bd602820dfc2f5037d13b6712918f12c50ad62ff80c080670ad43028033204221ac2988d4f06f219643b684bd098f1c3c46f44bd8c0a486c2e68691082749acb2b84930b5500ce302865d056a0124019921b0b9a1a3434886cf2692003c897926b06ca0bd46b684130eda080ca928e3d0d1e1ca2209c1f7261e0ab411d81dd03b2019c24680ea806723c4459860522be0ad40a8849b006635b44368cf90692104c25e8659098e13b48e680cc89db05443028d6d11e233e4459915f0aaa215492844c79ba2000c4d893831ace3aac64a928d076a1e8c6fc8dd4897b46fc0be912e882718140198a770d2a104c1e3912e8827181453b86950cb2124c2d583c7a71a01da019c605056a012443083c7269216ac2d292610066164c20988070ed9104e17a94e12c6607dc0f984bc80675a7c32c923b0c0a)) (q (ReplayFast.packedGroup 6 0x1a4035806d009a2144634461d891616aa2c7c6eb09821ca42e4858f0b99149e4288b18889f1bac394932706850b3e15082ce827f30cca28813e821b1a54010404380ce49846c44007800e0434b5c8042879723c4434410d81822fec081c0432d3e191c30790bf2ade55149f04043800e010c8e48c150c3a040c1e586cd0086001ca0c810d17f6149c65690bf0c5e18d4ab78fa3026a3294227813c8c3b040c003824f27c1040e0218103000d0f2e0038043108905f61e58a28808705f45fd80c127c2138c36684cb0c26018430b85971a62174c60485271f3a010c17a8f9700ee06fc2d688810c391fc64fe87919206252a345c51b060519fe23f85ae8ccf23b43fb826488132b54546890c84cb22ac454840904c918f63cb82451c9a0e32319d6e7197d187e5fa88cf17d9182e46788b70bb32c840a88b048b8f19d457e45a7804e2af22c0c8f91fe1149e0138527018115d69528c6b1fda36cc655455d83ba0bd418e85579f2e01da293cc150ca25062280c13d07551366a3f90390c6904ae43983d309de003409544ab9d7e24e40c680ee883317f49ad90af0b563df4023807700ce12cc20c44a5a116037c317416982d205943f8851b0155125e328888c83cf079c3f183ef13e9091e12381f088d323fc525445f967a2ea45bb8ddf17c9098e5a48b65174a413c3c8422d96b62cf45bb8d1d17c9044e181884c800f001c5fd863302261d6c63a804185ea564434a4007982a044c1318c0916c22c8454a8add183e1ccc1168baf08be0bd417b8b7d187626c40f4834b130a260c7448d3d190a266c00387071c72155c02084691686140431e44698696187c1bd89dd1e6222cc62384a51c91010624d82f516fa0d2c34a8469099a16c43038f2b0b9a12ac0c689a91b1a24a407c837b00823cc47128c2c88bf08b45d78c1f0226098c6048b6108be2df41a584971686136461d8e991362260c619899b0a03138c9648c2c89b301849f040cd8626033224bcbfb06f6316c33f80c512ca44aa22fc8350d99106629e84fe845b044c366822d27c1103e07882088227044c0bec40f0d9a4b2c9f04113a7c22ebc20c8b4304c630245e2817d17d617745b084e3185a1b3460a8e371fce044c345804304bb1bac7564113978a2d846048c2d175e305471b86710ea21944089862f0f3a42fc12e4113978a30245b08baf0226169a227cc592569103e5ec840f2d49104620891fa883303047878bfa8823138ca55417d809605f463985c717b1043e08787a4881f05145fd417d81822d845e28b43007a098c60485f50bfe05f420885cd25ba032c3388419175e067420b894d13be103c6048c2d295616ca20cd2dd0bfe1734076836928d63494366876d264e1bac702908901d6570c5fd4417833a0d5c083441182fa1044260825f0d9910460be860b081e1db20bec5ff082e05f496e85cd031a49ac585417d882e2d846ac8b4316fa0d445e2803d04c610640be91bf0c9e2fea0bec49b0bfe30245e28b430bea11fc2a084dd1bae26d467580ad02fa24f44f081050212032c0ce85cb175e19c47628c2d08221b3220cc5ff0c7246fc6eb90bf02fa11c436686eb2986544c5fd44178826105c31c90e3237d104e2ff92dd0b9a0634209441796c235645a18b7d06a217fc5e2803d04c630242fa849b081e30b4366857d09be26ac4da8ceb196e24f44f08c610aea130424985ab015a041406585cb0ce2104681388b31fe24e9a207c4e327c1098e60a86cd10aa03dc619420b85ee3e5c2078db504c631b410581ce881f0bdc379831300ee0c7a183c7cd0aba0c1c39043c7a8ba316a1c3c3a5081e1034007429991f62942114c2991a550606479837507a6117c2338181089e06ba102c05f1b060abc451411386de285205ac0c10aba02d40a887cd070e1fd4208811302f608144068baf0c1e33e45b083230452266c4c7800305ee05445fd969f107e213423a83c684530544307886d06f62d0c67c8b6113061fcc0f087230dde1bb403b883f17f5081605a81510aba2df41c3891f1ad905ee2ae80b502a208a205ac1130aba28e40bd83790822125c05a40a381460db41808f1682f705ec05a84110aba08140138baf088e0302102c17b0aba0e1c5fd8d21173d05ee1028417004e1b440bd441782f6109c43980b5022610442ae838712060734433861f0a4e18f2102c42702f621cc1c38205004e240c15342058aba2fec05a8411070e081420b8419001e4aac19a849795860302102c411016a1f341c384d9008e044c45588b1040a125c085898d0c2605ec213887310ae2f3a24bc84b068e3ff438e88630bb108163e68721096a3aa20bdc4110aba0e1c3e6820502f6125c4388bf8892f1574114cbfb040b009c0528c3282f71f341c38411022602d45fc85811dae20b462e88dd0c26063c43480df010215a4b7392ab02f6157c377820522de08a406485010cce447424b4581816a044c208855d070e418c7f38425193601845a185e10b01121e76b8cbf18b902d64068849004e121c08987cd10ea2fe405a884890eb3b5c62e88dd031e037c03080c88e13174c7758b33173e236c6ff4487818221240138bb51092009c5f6880d070e21240b980270e12121c5994709901a1c2442448719dae317446e8417031e21a400783350ad21c9a243c7cd070e10440b9804900be009c5a887f511b6) (ReplayFast.packedGroup 6 0xb491285550005084630b8173154a08445348aac834700bc018870a8247009c56e8ac1011b19d401680310b7d008e0118ad5158a0234088cad109c6215456c408d958a008c56a808d1582215456c80f7014a2af2046c031005e1cac38389f919ae008c56a86ff011a449c2f08a9d157a0dec638408d956217747fb40238dfe216c0118abc80af031402b8849008a0ddc0d1869505ea192c091408b916622fc9df8cbb1522199a044c2f503f64c841b0931b1f9a38f418d408797be2cdc6d68b7080db01f403f8387192501ae5fa84e317ed01a662889e91129013e0278051950a0302027c75d0dd61fdc028802717f21f5c0a8875d0fee45bc37585830e46127c0fa804f004e2e7c5f68bdb16da1c64735800280a31c8441d8486809f1bac3fb8721085252b498f404d889e02243668b191602013473c8ae0809b023457e86cd16322c0419380a502fa23c458284df028a2bc450484e3162a022c034806b009e01b40268051011239a40888ae50bc210c48a98ae913c2021c96d873715e902360888ae50d9a2c641bc808d0d9a2c640888ae5042a0c9c12785ff077230da193c0890d9a207458c4215842a1b3458c806900d6013c036804d00a223c421a42158d9a2c640448d271039023622786cd0b8e2c62045c6cd1632022c58e84e3162a1e3c2f4408b8fe61b3458c811115ca1764578860b162a1d8c1bf808908862072044c6cd16320444572875d011222cc6fe4089941222440888ae50d9a2c643ae83cb15fa33e41d985d3162a022c58286f909be02244ed83df19e24c847078ae916220fcc3758e6b15d9022e3668b1902222b941d98b150eba33e410a8b1d011601b4035806900a20134046804f0c322bd463487ab0e860c9caa4882287971b3458c811115ca1d741e58cfb16090f2e10a8b1d02222b943668b190eba0f2c578837f1a4a20321e5c21502222b943668b190eba33e421386b1141222443668b1902222b942ff87f0842b28240888ae50d9a2c643ae8871079608548d18b0515e2174c0308aed07ce02246aa8afc8113022404684df1eb235f2438c11115ca1b341bc8b1889bf19d450440879d1233ac86887cd02222b94043808d0fa21f545888b0d03f61bac3948dc109361d7c26f8af48127024c05f4849818a248c0ee93068feb0bf48d8411182221fd2333c2f507a64f9a088c111103a199c58e8871160a23c4088860f109121c63338b1d09c62c544388a0890eb012c30b852f19be35ca438c8c3161201a4035804f00da013402881111cd2199c58e84e3162a1f5439c90d1141633c45078e2d1b8e38e40f08ae91ec24812424c3c71601207662d8b008feb1b3458c452789161692088c04f00a201a4035806d009a31a4293804f00a201a4035806d009a31a408888550fea2c72406c85715f11fd60528b008fe72c1445c8a088bb3234c45d85d88f1f231446d85d88df3174c5828b2122a619d415a8afc82230444227466780da01ac0348051009a013c42a8c6887732244504411196121be458a811107722bc446b88db118a176458c43b982221be458a85c71632235445e866682231bac4288b190b8e2bc4088834b0f1d04464288b190b8e2bc437c8b150e8a022c044806115da044421e83e71411044608886eb0116021c4cd899d12ce3a2410e83b921a11be6271852682231b3458c844f02221bac37c878f9d5a2ba237cc20f06a20d2c5708af124fe316426945e995e2171e0a28b00889f013c028806900d601b402684358fe631a2193caf50ba6183cb094111809e0144034806b00da0134634820f0d9a2c643ad8af5009604443f985d3017603dc58285e90bea2be42978ae082231b3458c875b15ea1d5458a804f00a201a4035806d009a31a4395808b010e023408881e1043a25ac69e896719ae278c4ce8a0f21da120c57c8327163a1eac4118ded060a1ec458243278116022496584cb15e222cc46e88f1087a43448a98893000d04463668b190eb62bd43aa8b15009e0144034806b00da0134634872b0dd6022c043808d022225ac4b38cd7141e43b426f848309362be439487cd103a43443d588b309962c72088c6cd16321d6c57a8755162a013c028806900d601b40268c690e56083c0458087043a415c0e8811115d20c9c21a81d1089e0c7a21ac75b0eaa2c543958695086a33ac4f08855163a0a0458286f91166237442f9153000e163c2e346f98996216457c428191e20a0221ac2f715da1a5457a86eb010e023487684df08fe1be424d87291c2211f400387cd0f023a7445988b711122c72193c72b0eb62bd40e8811115d21bac043808d075e0c9c17b8695061e2bb421a90ed09be11fc241849b156e2be4394847d0b5a16ac30787810f1e217c9688cb0886b0ebc4da8921086a2bc41e987f2886b022c04483e108690c9e395875b15ea07440888ae90eaa2c5404580870112113c18e837506f621845788ae10fea26d449e8921020e0c9c21a47f595ea43b42418af909961fce42a8b1c889f2bd40e881110dd6022c0438089011a02b422790ed09be120c37c849b15f21ca46b987cd15c220746778108889f02b40438089136a24f40848ae1018a0302088c08b010e022404682f51bd648141b28cc5075e0f7c0c5831d0196113c24d84df136a24f44908107086a2b845788111147a3372333cb210cce2c12366c04f00a2))) (q (q (ReplayFast.packedGroup 6 0x160c2bd85290d7d04ae3388651004e216c333812b01fe031c547813509ba461c19085d30d2a0d241b8821108e2122c3b892188bcf030496c88810ca2422c31a862f109e216c34386d5001e55bc2c884dd04a60bdc1c380fe89df030445992d900f51366323942a88f704f426c43ff8f9a4154172c0b505c90f36040836726521ae2158cb370bce2f7a0b4d2a50c9e18a41e286db04da01da09dc2f707f60ef41af84ef23b20cfc15889c0826f01f409d8137002a05a417b83e9031e18dc1d3c47b109901d659d807525b905a609b83cd0a361bc484592a504b6533414b9168826f04ec0138303026e05a4a6b8fed04b60ffc1e2806c82d304dc181818f031a31ac0b4908a826f0c0c03f96e5031e04ec1d68e1d026d0b961728c2282d304ec1d38fed0a2620f40b4806685a70d0c1a081e105a5156e09e863489e325dc2ad4199833606644aa84f08d3b2e8c2188bfc8c9b2fb47048b9e8c971f546db902685d32fc45f68bb5171e1774251873116663f4c40b89cb0f9a32141748c4e8bab17542e34443946e2f82204c44317650b4e1ef840884ef09dc169461d981e138c60941258ec6049230cce5d17711026a7c8704809b01342044023804601348b6460b809a008c7244331809a0cc22f7c04d0d3904b6011804d0259075602681d48ac7008c2b145eb80461f4a2f4c023009a32d2169c02305a503f6026802301f9021602680848bb3008c8a742c380460b0a2eac0231221173e011804d1895171e011804d127516fe0268023126d169e011804d126101be011804d00dd160e02689328a4301344974507809a24b2278c04d125513b60268c8289bf034c492423d867208f2243d5cd1d56121c6ed44dd8ca24fb4262c5cf2155121e218957289070d44233c85516a90ce65d083391739115eae88c170e6e2ef2227ce2f2765110e5cc8431165910d67168a590bb64ecc59b43cb8c8e316a165c5d3059617aa0e3c1c70ea62d521e3c1c3037a00541a1833f031628ccb6b933f0eae1312008c187002102561a18095067d0ee66478bb68703062464b42ed85f2384a123cb6f16ca236c4698b7709c62dea115cbff220e306a112d3dd067d085634a82f50e5210a4240822b044a0c82108d4491872068c42e8a1b19e254fc9e941a3987230a460d8b5d18622de43ea81e907e6495a0bac02707a6238c12341498ebe1bac283408d87a60bb4046891682470f4c93f800c822321445fe403180620f3c06080a38c2a028a018c0c10c2a0314018936d091e16aa083c38d072605240ba40a380624f62017c6950c2a00ba046c46705220bb2018c695005f031430e402d8e9a37a2015c2fd07920cba011c123042a008c560802b136608440468ab88047008c564803115621d6c30c9703034500ae0158aad00462b240188ab10eb60dd46728ac3156a00ac55688f3070100ae4a480311562084455c80231592028c552802f158200ac64d8a9c805700ac016819d069a1784083402f8146258c0118ac900622ac4017802b0c32326c4db8d6f1f0e2b445508e250e8a2b12051c023159200c4558875b014618646b640a382222ad4213894900462b240188ab10eb6084455c802b005a2b042ea8c9b06ca2a7420b8aa101461fc403084f08223008c564803124122ac2018c211157200c42f28a9d01823c3c55e403184222ae42d38add077203042668023159200b40188111153a2a145508751078e2b0433a90a51fed0f1e0d18111153a030430b88f128ba2af2088c5a715ba03041088ab9005600c41e58675157a2b04b4f847f022213744da8219078d0446060860f07721d440888aa08797084455c83b9099a00b401885bd139634f467583c715823fdc3a18ac4878f0ee40608023159200bc01587b10c1e2ab48e48aa106ae1d4471243b995a2138c0d1438190ae2b62108c023159200bc015802d00622b14108905115620e0454e83b9155a0f1c550874b06ae0f2c55a85ef090613744da893d0432105c7128ac119862b421e5c3b9155a0e0454e83c715420d5c0118ac9042241445588ac50e9600bc01585ff1b5e2b440198e2515820dbc4b543c780462b24108894a87732b141e385ff07710f1e1088d928703391c108cac500462b24017802b005a068c27188f315a22ab455e80a50dd624545588743042214842e28aa515420d2c27642118346138c5688ac500462b2455e80a50dd62454558874311e62ab41088ac1005600b454e85f5033a3fdc4da893d082e041c550834d14de2a92193c75b0702115a108c8f10345044601191c91591008e091811100462ae437f83270e5640841084327abe62b144fc8cd700462ae40918111005600c41938c5706f22ac4693886b156a174c8364327824657cc56289fb0222008c55c8aa1064e2a941b28d270773216455a43278222008c55c81231c8e2a744c4802f005a1932154c3bd05ee500415486608223048c56281110b4e2b74562802f10aa1f546e38ad9190a23cc0308a43155a2cbc55442158b4e2b72108cc5b1579008e55e802302472b544288ac480471bfc011812303472b6442a8ac48247316c30788f1078d008e37f8c5b004e2b74011802f00622b0433a81231396273c52c8c851312277c5208d91159a068c56884e315b2084445c8a9d1afa17841ef8215154a136c556909d033a000c36186390bd908560138add005e) (ReplayFast.packedGroup 6 0x1b0c237814b02590a3e06080c517560f9c331889117ce1ab416585ad180a22fc278848d1afa1a545208a3f124629644a181d90b72081638f838e82ab01ec0f181f9010a2eac0028be718221cac0608205051e03141bb8155288e0c845e0884b0d2a4e4c0ee87311a0e306c875846d08e21c82147c07b17ce078c3958b3f051e2f043988c1b01122de42188c0504e709cc5fb428f80f61424060828f0c1a30142188b7905ea0d84a70831b1a0e031c2d08da92bf2019a147c0c1051e0e24602843116f20bd41b094e11a0e2232147c0c10f7e36a468390ce840b07e45d588910e560304614874918724c940448b792a1e055459f8431143e30144c1865b0c1a290444691a7184613145fb4155818203141c9408583c607e403d8bf707a607e406084971a9230a41dd8c38800b01ec0f181f9182203040028c2926a64f4c1028bc10e961cc45ae8c1b010a0caa067c3310b9d02160f180c126be012403d8b3f17824d4c54688730e56142445988f511ee30141868f93175606741478b792a1e0d344e28a41148a291c4c189e31242033c19486c30ae614b421e8439053e05542e7833101090a3e990931b011203b41b093751b4508160f181f9018201ec0028c2918221cac2fe820516ba1ccc60d8ebf097624e40c687ef151641ac35d804725aa34cc1478384840b078c03d820501820cae96c8bf6861b19c47068bf6840b01ec61480c10bfa08140638da9061a43d49f6430d80f60304182c65117ed081606085a90b56341c441848b03ba39d2002c0c103f21cac408874f1aea13bc36c8c390bfa3afc49c818d151638f40a4884b219616a42d586df000a198c010890483f321cc39580c109c601842cd8425000607e4810824f0bfe349457988b311ba34bc24a8d6d0692001c36b83e708561e8c102861d17fa0cf45aa4205840a1d1456d420596b61ccc60c41f98e561094060859b09c607e418286130c2e4424697804906f237f446e8007061a0cac3a18c0317522f9460c8431040a2dda195cbb717322ecc5dd8431040a2d9a186cb2d0e86379a182c1f900c2000c39584250182166c271882d10da33e46b6800706f6125418683051462379a186cb4f0e8a2f92182c305180636642f0822c860b1d145158431168907e639584250182166c439861d17be07e4416886d19f235b460a837b14620ade34e8b7083f31cac2128ba30182166c5fe88730c3a236c030800309c6174c3098617177234bc59b857d1bfa067446e8c150cea3d6484e41e38e5603042bd88552712078c5b880cd06f247f46fe8cf91a4a3a0c5dc85d30c1e376c59b81971e42568434e8c14832f21545fe88b32712303c2be85e703f219d473e8e1f056e29640cb89df148215dc40a83f70a1a25742e740cd90aa078c5b893890e5603045aa832b06ea0dec59b80cd181e34bc39c86131816219c36b8ddb02d20a0e0a885e682d3376c1828855181e2e8c5b89389182a240c50f8983133629044c795ab000619c40508bee819b21549c4832b06f62cdc1ba8ba306922d540f18b710e56030401b8c0b04fa07a4309829925a62ff460a84110d3a0fb46b48d8b17be260c220899b019a158201bc85506f62cdc1ba8ba3238e2d545b880c105ae2ff42f38bdf204217fc54d88e5182a00dc75f84bb127212ac338818d1fba546490586ab1bae05a4001403790aa03041ba837b166e0b5c5d18bfd11a6179c5ef902111ca30541a485ff07da34645178bb90c522fbc01b8ba3061a0a0c73588b5171518a6377882a8bcf1a742aacd29000d0cae39580c110da184c13e82eb1a5d078e9c4872b01820d946b68d250c26376c0f1827d160e34ba0f1c85501821cac6b68613177205cc024860f0ba60a9c45983651a4a035c60787371816113410240d790aa2ff417a836501820ecc79095a11816305425193a314ca23ac1ef94eb181a15545f7404d86520cac0f181e501aa035c02645d5a93219b22c1cbb716a61d44601457b80f630bc2bd85831839152643388fb0a91160e0608c130e5a1cc4399928d17862d7c30988448af701ec61780c1182615ec3098bc30e961d0c5af83b3251915ee39591c91ada21b44ea837b06ea4a344db85499daa0b1a294c1f50fd514864a285208187030c0b544ef8e9e1cac3a48c3926ae12ec4018a34810b09e404243bb834a1d3a1c9c02f288d0a5630a85ae84eb06741ad8d791d1904ae379879880f7214428480c1271604ac03d80270ca2125c31788870c6a0ebc33888b30252305404783d317162e8ca75838f20624272125c3e71dc904ae9c5885109de2fbc06085090ca218d4094862f0ce2422c013885114fa305496c888102561efc3de8d491b5223d43d9846d107216444028ba3151e04d45fe8c0d0ba62e2ca75909d148228fc4c18a591afe250c1c982450eee092c126827516e210741a78d692516078415e8b3b001e2f7c57d85490cde035423785d484eb174c17a831f06360d241b0885d1522071c39e84e51c0904ae06092d910a2009c60a85090ca218bc338884f10b6303c09580650f72150c07f8c0d2c0e16d49a482f51c1e241451f83fb13fe487a095c851181e030496c8881004e305453e85090ca218d4094862f0ce2213c42d85e717fa2414213812b052a019c2c88805028e04d42e98a8117162dc41f98fa9147e29144a189e307260e3c13a83bb1326)) (q (ReplayFast.packedGroup 6 0xeec42680c103fa0c2c2cf886c83fb030433190e70c721424044859b067a0cc41dd884d0d2a05cc17c842d08e2126c0308003084a138c002807b0b56174c13788b311ba218c43f80071fce0c84183822d03fa10acb59879f17e509be6e480610006138c03d80c109964b443ce826f0772091c1d88dc305122e7a1d8c33907c2125446d8d9684df138c05a80c11a0e09bc31c8dc90006001403d842b0aa62fbc19c89e907c20ec45db849597ba361459a43b19b2e12545988b4f17660b341d8449587c227944e589cf16a22fcc53a8e8912421dd4305442b89c6370c5d8806b0afa31f46f443f79482290c4c18e891bd2117a1ddc0c110961bbc37686bb00ee0eec3318d0709264a6c43185aa877703042d485ad10c643744434393818201fc07a838910961bbc37686eb00ee02ac0a1866508a50e26040884d090215aa19ec06101821944052862f066a1bac7ce8e448663022403084e30a12030412791fd0a520cf41988651013a18bc3758e448663022427180c1084a01840b98dfd11ba22cc67c824f0b360cc219ec0891bfa237445980c119f2093c212806102e6166c271850906620cd632884a48663001c2e9800300f603047f38fab1b862904522898313c61c2422f432b96622e746ff8bb282e7022427180c102e633a4030869123fa37f4990931b00922374519868f00bd0c264618e9c8513236c03542059b92300c5db8a21166a2e845a9803d0e35078e5b88b6516ee2c9c5a289e91c6e2d9a044c0c12712078c42586ef0dda01dc0fc820500f6078c3758c230dde0304376807710964e246088bab022a04c4044827396ba0344331929504e6023c5c940d1818201dc87380d1063d09ce0608663252a16b42d492d1091e188c9c988e1185230c41f38cd281130304284938903c604c403d820501124c6c8738179051104c637686ef10960d8cad692ef0d75045603d8bab0dde03043768077109604c408a8b9307920174a2380910a022fda08ac07b01821bbc3768077109604540948273063e511c068427380f62de41f080c10d5a30145f383af071e250c51f8272822b01ec06086ef0dda01dc4258509015604548738289a4aa2fda08ac07b0dde0304376807708ee0454143d0ab17ed04c603d86ef01821bb403b884b0a1204c40558fbd0c6e2fda098c07b17561bbc06086ed00ee04a41438b93079204c402e8477070a07746838067252a2232143c07b167e2de45f383e11bbe26044c38943126a0e3c1d782cb09e2177c70f420583c61bbc06086ed00ee212c284938900f6121460281f917560a1c2d685a90c0217f459f8493093a067403192d1111a023c45983af17260a245bc83e1069a10e44cd89991306250c1028ddc85131bb4377884b01d602ac1848143004e40dc6508904850f030437786ed00ee121442586630ca2199468390e7253611dc18f828703ba0a241c280eb01560c240a191db070e37bc19a84c318422412184c6ef0dda03ac425818703120d1c38e85d085131bb437780c1235e0a2482d8d5083f301ec06083d3230e343c1b880d1952203420f1d38900f61424060884d05ee1a5414f81e306120c440fc8be70c4a12140ee8d0727da069419541f9a712213414f81e305f20cc40fc93ed034a2a420fcd38901820cc442682f5053e439c16585b103c60c4418486950cca19dc020921908e207e2198c07b2712213417a829f21ce0b2c0f1831106121a5417b850901820c14195d0e7018216b49f6876f08e24a04390806708da114c3348904859701ec16580c0853f0bd434a807b0a120304331848d0b5a169406d84c9018a0c3c2608b3f0c462f9c9c98e97053d078e42682f50d2a4e2403d80c121ce078c3928471096a13045f382cb03f301ec060830521d5078e9c490e700f6213417a8b7905ee2e4c34a8509000a03040f081f906420d240f18be70852130431284850f9a036c1b88377180a122c5d58bc10d4e133c2ce898527da1dbc2368e890f3a22cc6f48c2883c7213417a938900f603040f182cb8cb64e4caa88e970bc6055459f41e383c20b2c5d5837306e2078a165cc0506920bd45bc82f71726133c4c18a4104e72bbc71941f980f6213417a8b7905ee2e4c34a85092712030405680c5018e2cfc033827317ce0b2c60281f912322eaa165c2f50182196c9c98a63053f178c0aa42738182130406d848b0b421a9a0fcc0c1018e019c426830b018a1a549c4807b0a12078c0d282e327da090c2d184c90091078e59f82f516f20bdc5c98b5d0082189424087c717ce13c48bb8d1d186101361a5807b17822f9c60284f1245629a42a58a4113062964026415580f62de461885091756287c4c18a41264a27143388cc88297030496888b316f230c4446808f07a63eac5d5950f14820d2c4c18a590cfa013685a804c825b037c0079423115900160f1807b03f238cc0f181f900f6030418281e30182142403d81f9000a1d3c6148c1116ba1d2c5e0808521ce1ccc60d872b01a2010406087bf1b52031c18f81df1d661bbc236872281a3125c5fb40858cc61ef424795f8800b01ec0f181f9010a001428480c102aa0ebc1e490e707b62e4c2918663051e03440968749091e18342c3910d1102151a096c07b04e6078a068c07b167e2eac1f3889117ce2a3460288bf09e2177c0ce8d7d01a2290451f8a4514b2250c4f185b7071e) (ReplayFast.packedGroup 6 0x4c61e981a511190456034807b0022174c06086170c02185430884f10a1201340a58759018a05a408a884d05ee1a5414f85ad08e2439c9f68ab304de1f1208ac0c10022180430b8131022905a661889050ede222c1d783c9051e2e4a0a5cbc117ce03045ae877126a64b5469996151066052c1ec83c906c60bd437d83c703bd013606080c500f618e43318d0721ce09bc5ae877126a634cc61888bf175601345bc808985ea0cba026c3ed0099004603d80c1011205a400880c5050d09be1bb935c80230224034807b00222f9c26385cd04de0bd499a884c84df01a4044807b00222f9c06084c702d21a9c060816900d2022403d801117ce12ac75f89390ebe06349358d8d159e07e41c2401180f602240b485090b620c142ef801106160f24165401180f602242d8830502d203042ef865b05ea09bc008430582d2022403d833105ee09bc0b4807b01120304182807b01122de40b4833107920bdc2d88b3f00d2023cb0a8c29066e016c2f181a5186230142788b5d1c3e0d444e78a591312290463d881507be308c8ed8c532a821ee4048880528c10cde03d8b3f02aa01ec4bb433180f6022428481690617050c5fb430780f62fda008c01126424c6c0c5830680230bd4034944f00220d1c060884d1c7a16a2183c0c101e248dc068c0770b51004603d808902d214240a182f500d20304a27801101a20cdc17cc6bb1099034617a80d080230bd40bc931b00220d1a0a1c0c10ca255ba068c0c1109a1bbc3768077015500460c380110286004c03180d084df09bc5fb42898dd60c1a137c0c10ca232b47688c750dde1bb423d4169a7120226034850901821d6c3ae875501120a240b486911ae505a606086bb02d21a4442686950982036c246841282d321ac06086bb1bb61a4413781510f62001c0b48dd91b922d045bd8bad178621347358d850bca1a5424d8e7b01b62fe4338848d09b109be0608691251a21ac45986bb05f209bc735893f17590be606086910d7652cc73582a5800e376c00182a510aa2d045e193c70bca36aa152cb3716aa2dc45dc93a30bad0a26034875b0eba012c060808910d623c405d852f0d760a243488509067a018446e89b10eaa078c6e488b3000e3f9c7d58a41130629b2144c0c10d2221349b186a6811301a43aa875d0eb60304430837506ca0dec044806125b2132c968879d05061a9c1dd88de8507000c060845100f60a0c5e98c0305122ea2141c1e3016a2ccc1418c0317ca365c5d48bbf0bba2c5a141cbb5000a0a0c5ed41e383c62dba141cb9f1bbe26147448de91c2a2d4a050cb710bce2f7a044c37b06ca0dd4034886106921d543ae875b000a1424060928d02e6022442a8b3716aa2dc45d18bb9007a065c6ed80d30bca179c0a88007143e39ec4c3867117de12a4050864909b1065e42a8bb917462d5459b80c100660a0a044c06906ea1d540448173a5720544a18408986f62d04034875b17860d943ae8b5f06ea2eb46098755251a001428480c105f2054492886eb1cd62fe4128956e80d30014044817300d2219c4368d6d239222cc1a4837506f6065c1528b41061601045fc884d004e1bac928430b96be2eb45bd8c13251a03045e182f902a200cc6ec92511bb636143758f9d093610b217cc0c1180e38641b78a1512d63b4c37b8ecc854b4a3445980c110aa2cdc5aa8ba304de1b5c0198bb905072ff41b7857d142a267c7698879054909be42a8b71166e376c1418168832f0dec1ba91c91ada00dc2a4416990aa2cdc0b48b5480d302240b982f910d20bac06086130c2e01242ff8ddb0c1e174c28480690b3a168418589030662065c5a08b7b17f24f1c70f84a50c5e2964b738a410dd609ba0cbc85517722cdc0cb8b7086632b1c226946486170be417580c10c26185c02480271a42084c27088a30d210be606086170bfe183c1ba836506f2021c01b8ade810f0d941ba80c10bfe376c30b860f0c26084c01381030616215415b8b3680d3030404486130c2e01240b982eb00d2021c0138d21042613844514213818217fc6ed86170c1e2fe442a8b370bce2dc2043c08905d621a4060860f02e6240c41280890182183c2ff850900d2184c2948617009221a4175817312061d0400c80871fce113400388b31bb6174c10986eb1f66290452c87a68427001c426869501b6126c2db8a5914823ecc747822c810f0bac060809d151e1bac3cc8e6b1b6a45e458181cb229101a60b9808905d621a445980c10bfe376c30b860f0ba601ec28486910d760e244268e6b05f2000c216849b0426001c48183310b6a12941e7859f06424a0404883ff00d2290452c80870b6e21549e343319fce1b446d5430b92060a9c11c43078ff21e6a137c0b5045b001c9d3889483fb1a7459b4173811203045c3808900c2000c21281730182166c27180050a120cc402381fd0c261b5c0e68041105a0cf4459884d271a001c4d88fe707261bb43759373226601dc5208a45093616ac2d489ed130629644f1847f0c72220c22f831f03a208b413784af17de1784b3a86fc84df2f7c5ce8b4f19a62f8a116c5b712dd07f6198808907762134312808906620eec426869502e60be4216847100c2000c21280c10b36138c0028509067a07f42d285ad0ba6031c185830f10d2223400688b311ba1e7405a80071fce3c446e181e307ee10220fec0890662))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7c06092cb00c2132c00188b311ba001c715954729d60f9c3ea920503c2371c6428a43112a0ce41278834828703040348227023e4b2c00880050a12018426588b311ba001c0be87d5112e29044c18e2d0e0a07840a18155049e20d4a76415581822f740aa84af23fa0d940d2c1f91989050e03480c1023e132c46e80070a12004496588b302fa1f540028897148238b4381849b0e0a07845238921148a278c52c8983034a050c10f8b9e8287018406082270ca2050c19a862f0ba6184c5198671065648144ba421f966603040348227023e132c46e8011000e22cc28492cb02fa1f5444b8a411306291c49080051c5a1c0c24d81a51fce29144f1821f23fa092c5328bb484972ecc119c5f50655087e3ea8897148e24849648b50834b030426588dd000e22cc03080032596138c12785ff0b9a20d40658dc904c622749ff932a82fb0184060822709c62e940be93d10bfe050c5f8417d96722ffc2718a45148e278c49092c916ae093c8fe8be127861784489411f80d203040be88dd0dba047c3ce92d0825b28ec9d5411f843e0044034817d023e04540d28cf711ba029427180b5000a030403089011a9e184c1198c031bce2f946cb812d183108ce06080690c26174c05a801117b608cc19c8bb517e22fb446d8da4846700141198ba517762ffcadc8913142237a2119c005200e2ed210fc06902fa069406081691979047e0be80c100d22374008824f09c6349c1a485ff034a029405a800500c202ec9688e471a9e000c3ce88cb173e085446d811e842b30645bb8b5b0a3a5a5208fc00517e22fcc5a8811f166505f603481a5002203040be824f042a07ac43a421580d2138c0d280c102fa17fc05d8061049e0294008800500f601aca558007016a08546428a4314fe225a10ac00729562fc400180c10bfe02d43818705093607842e485cd0ce2063406594f10d5629045198983240a5a4c4d88dc92812388c669932a834b030430788f113ba11420bec069000e029427180b50022001403d80c11fce05f40d294ab2b2e29044f689831c5a01848fe81eb17e21c0c382855108de01ac5f981e10006001c10a940913623724711879f19a6007c995942509da2d1210ac36518ca07e690287d90316103a0f5d1fd0c26138c97081d5805e12c20d2c0c10c2602ea0bec069018205f44798cbb02d323cc3d4816882fb01a40528fe7000e138c05a8011000a52acacb8a411c5a37dc0aa817d034a1e7c3e441a59fce565c5218e891c0105f66f38bbf0bea4ed20aad48917b904b68e28bbe822b054467b88dd09c604b48148a4880d301ec0348bf681ff0314683888304dd0266350922c811701942314069a71201ec0138c310182004428488730ca218bc33892d9116601a417b808f223231646d48c231b4203fcacb8a3f13fe487c1fd95f10d0e2412034c0c100f64b6445985090ca218bc33886350252009c6188b9300d222341d783d31756092c84e40698182194428495130b5a11fc03d92d90c5e050c36a8c05172622cc60886710c6a04a40138c310022306c54680050f3a220403487b3001a30a448281470faa2a0444a8b790346290451f8a4307e60c2410789ed1c5a250c744838f0a4a1bf40f5881b04f20752034c0c100f64b64440879d0ca21424a8985ad08fe18bc0a186d5172622cc608867110e6009c618801118360014611891b0fba3cb40f08a41147e27b44ff86fd0ef60744122831f0d2a0bd42458b7901fe0fcc699846d1072556c20e82bd167501360be80a4802301a428480c100220134045875b10ca217c3ae860f0bfe1a4404c811505ee055415292d102d306044b682911a0d055634a88650eba1aec2ff860f10be45d424081550e524bd445484bf0b31055634a87131002036c096848d08164ba450188ac822b0be406040998182022c034875d009a004434888650d761d5442f875b1cd603042ff860f01320a9401382128133030496c84cb25a21e74141408b809a0044034800500f614240608b3f022a17ec2fe84c7180a2f04045884b05ee1a5417a8b9301b62de49c4859d0b42123487393ed0ede58543ce88b318521dc40d28bab120a0d34a7d82151fbe1f340658de92df23772045c0c1022a505c03d80110bfa2f042fd8c0500d2013459f8a8d0ba600142cb884d27121bb438886c103f22eac0ce827302d225344b3823301d6055498d8347068629145238b5d0ee20f7c1a489e3124200f49a98109011642cc296821f0a420262119cc05167e2eac0ce8b7920ce0d343ac8c290b1a15f436389e7124208cc1d783c908720f845c9427380f60304284830c82d329044ef8c05167e2eac0ce80c1109a1b04a0b8bc102aa419c3ac8c290b1a16ca0aac0c1109a1c443769389282e03ac98d83470ee20f7c9a98c31011622620a5c1d9290904569c4807b17ce01340088509018204542d086c1109a1a5417a830f09920b2c311411580f64e24608804d0182045417a8a8118ea21345d58c230dde1bb41398115271201ec026801100d21424060875f2636188c0bc865b0d2504569c4807b17ce013459f801100d2030408a875f0eb2188c32d85e3059616b40aa90e70a864b0208ad389009a004403481150c464e4c3b84115a712004403480c109ee45ac183404d8022030430b938900220304308807b0c2e180427886150ba601a4026814b022a) (ReplayFast.packedGroup 6 0x72442640db818201a400f814300f6004442a8b7123fa036c0bbc2f506ca030442695671b0e05dc0bec077163648da0bbc0f1039209fa06dc0c10c2635b43b082f506ca47f442a8835109a1f046c380db01622fba06dc0c10c2635b43b087c110aa47f4ab3803f08aa2fba01fc0c1237e03b406382f5109a47f402386131a9e0d9456980db0cda022c29e841909fe3e2c0e49505096e4a0c01f80b281b703043098d6d0ec2353c0138c4d0c9e240c1e793fb26fe579c9db828d27de576a050c6b70f49007e03480db00f605dc00f814300220304b42808706f247f40be8855166e2ee405085ff006634a461b40a197460d3419180a11bb6054477483ed000d05f603480c100f6007c04391fd06f20044b42817701b60c8c0a18b41175a2f0c1a6817d02a200cc6ec8ee91bb505f603d801f010e0044b4280db251a01a457f817c8387375c8df80ad2bee1e920bec0c1186e17fc301417781b6007c191814300f601a4008800501821ec49469685010e47f40bb8b41180e2f0c0be8007274e180c2ff81c3119a1a6c338864b0c72375c8df926b0f49070e03d8bf882fb01ec57f4177ad0a4a3406087b110aa2ff45dc81771bb6242c2aa417790aa2ee406087b117fa2cdcadb85ff2966001c48e86d1119a19c444a864b148621dc869415599462fba06dc01f00f601a406d8f21010d036e00f814300f601a406d83230182376c04381252b42001c11c885503f9036e00f807b00d203042ff8845010f119c5af401f828601ec0348011010e007c06d88551746030401c81552d0a2cdc30c8dda82ab2d1c06040db81822d045d68c1d00722f0c72e8b4717d1007e0438143041e01ec0348011000a030400f80db02aa2d045d68c1d06a207a40bb8be901a639741968bc3130a184c6428e39296618120bbc32308ca001c3028d8b164653d20aac08710aa2e8c42a80db003e083c0a1807b00d200440aa8465000e5a140f48b37123a0d446c583f31646000a0aac07b00225a14107807b00d20044002815511fe23a442a95cd1bb62474ae392f882ab397c06040db80f601a406d8855251a233c45b800702a22ff206dc06900f605cc4598143002200140608b41183a07a46c985d30bfe184ca51921717d1007e0a1807b00d2004400280c1016a007c459817301b62d0460e835103d238e44fd8989065a034c9088be881b705cc45980c1251a233c45b87cf000e05445ff8b3506a2364c09685ff07be33d200fc07b251a001403480b501b638e47168a0f190a290c4fd898913e628bc4f581e9010e050c03d80c12816007c40c881b057e0b240aa8855166e2e8c1a887b106ea31e41968bfd07be032c0bb80d30586190c6ed814710fa32ac6928fcb075e576a0aac0c116822eb41a887b1065a386406580d317862fa43098cab296619c411640db80f60044b424087800a004403d808701b601a42138173016a4a34b42940b13e238e206dc08702860c8c7c2807b00d2004400280c101b64b4cb4281e906463e14213820f02aa27ec4c484d1065a000c0058ddb0dca034c575415591ca5a140f48323041e030471c87070f9a126c64e88ab031e0554a7f86e482ab17fc209800b0b9a01941ee80ef24d6363453d40dbad0a07a400384410a3a35a2043c08702860c8c7c28427041e01ec0348011000a1424060968503d205544c089851286321471c87070f9a126c0be87b70f6a3b9c06381f901b605444728a8925a622ac06484131699036e0fc8003084e0c8c060800707da070c42586950f36036c122848b071a104c1da86e4838707e40608f970386268c73b92630b52184c15241c394f60c7c0e180910f3507e617b8ca5239a29ea0bec427064603043c9879710961bc43798245012201dc18f8acf075e05f400383ed071a000c130820b046e0e54142886310ca3d120bec3af0f2e239431e88ab072a000a0aac1e918f235a41ef959b000d021e0a183231f0a109c03d80690022001428480c102e64a3416680872d0a07a43358007004e054410981550f3204ac3cb884b0de201dc3e685a90b56135c2a081d10ba9055619184271f0a07a43358007004e084c10780c10f3a1b4460995830f9a1e6c42586f10de601dc548831f134616a2043c07b251a0b34034842702e6083c19181430022030412280871cd605f4001828b0f9605543c585432afa46fc0038151127d021e1078091048a4a34166842702e6030442586f10de601dc18f8acf075e2aec001831310ca021a0bec07b00d2109c0b9820f0646004400285090f2639ac3e680030ffe0914213820f064639ac0018215059a05561da8aba828701ec03480c11e1e037208fc37b1d06123c27c8d7a80f701a4008811f00f6030430b89dd03d603dc43a80ff23c901ee03480c1023e4b2c2718011000a089c0a18c031752306403084cb000622cc46e800707ce01ec0be8b5b02aa2614642870703d220d45bb417d89c6030412791fd17ca29945df4155906a449203dc0690182047c2718143099623740038011183207e49658ba900c2000c1f388b3044e379c03d849b0e0205545ad8357043e4274520898302fa583a10fc67125ba4f020fcc0690182047c27181430996237400388b300c2000c0088c1925962ea4002807b1d022904716870302aa08540bec65300d50556271824f23fa4ec20a1c0c100d2089c08f80110286)) (q (ReplayFast.packedGroup 6 0x1ae01e82c100d601ea08cc2f70eb61d7408d884d11921b0435d88650b5503ce013805a818703cc6f48b4a802734cc9658ff10b020e741e9805d02ce21fc62c87b90f76031c540811902460e641b9935f034e030c08693790b5a0474239822f07a242a40c38335002504660638769009208442d6849d092611c42398015152216a41b880210c4605ac22d8241023208320b5c16b0d3236cc7e194b90ba108467c980c71166518419085ad0b521a541a4837108b211c4311816b042236cc691421386e61c32105cbb70caa2ffa0d1c1a31725059e1e98497259606a202ec3d3073a16047f892cb1a660bdc0fe805d274a341c12d8f4b10a6112c0b38d0e80bb0bdc7f88c590f723f5406380210896017404891da83fb1944006813522321a2c2b741f986ce0c040fd933283ab21441584175815a19fa0b4c36b2b5a0d0a022c04506ee336c352406b928e171a02dc97f0da22fe40ba8bf304262fd45f7805b16a205a45cf80f702a22fb446d817b00c2000c035879f059a206c50b8921141e38b446e81d516da4eac1f08bf12592015459941d59a9e0a9c309880a82eb03dc3688bf911ba132c060416980b603dc10986d117f202360a884d302d202340ba407386ea23a40a88d1b28020aa41c0807280d7016c42d89b900d603345fc40f797de216c0fc81d517da03043d880f703fa07545f6800700b62d445f78b9f14fe334c5f9828114a503de06e83d303fa07545f6800700b62d445f7885b173e29fc06e806b19a603dc5f941fd97de018452941d597de216c0ea81f980d6294a0eacbef14a6284c5e4800700b62d445f7885b03aa23cc9658bf30f3e364c2ff8eeb13222f6a0eaca1317921ac45cf81f916da075403081fc83ab016c5a883571666185c7fd81d510e907f60038a7f000607e45b6805b16a22e7c16688c313722fbc53a81fd17e21f540f38e811486291c74489212a6a20843d785ea83fb284c5e4805b0d2107e65cf80071186284c5e4805b16a20c8c1a583ed03f2018402a800316663cbc96487a317b507c631f900907d5023627188f306ea0f4c046919d02c607c202dc97f17de016c5998a01041607f45f6420b80b62ccc113876317ea2a145f88383044a2fbc105800717ae21545ed824f17f1082e02d8b3317de280446e8a5280b7082c31c8bef01f208a410a914b176a08b45f883791df6349c4358bf517b608ac003823100b602d42658a5280b72fd45f786b10c72216c9d98da513f21acc30f89e30e12016c5fc423197de1e743d5888717f108b64a5821581f20de48fe8049045a08541d9875d264211346c182ad114508565f78bf1042a2f6c1188a52842b08545f7422da3fa03e41058639045a08dc5ed8011a37e00446eb423797de0de4112822d17e21cc45b682290bea47f4459820b14ea08c45fc86410c8608dc47495a1173e2fd40ce86730afa1eac4ef8a0f1cca37b4ae585e8846f16c43588bef000e3f9c32682e91bf508c642d806b11ba08ac003422d96da0de4114875d1a4a2f6c3688bf900c223744798003000e0c945cf422b84522fbc5eb8bb5044a4b6c1bf8b6d08622e7a109c21317dd08a65f78bed03fa183c3d6422787063a0a112c85b176a3bac78e420b94262f245f7820b042b093c529420b97de082c109c4e314a5082e1058bef03fa2fd45ed820b14262f248fe8bb517da17742be86d117f2018446e88f30006001c7f388c7173d082e5098bc923fa2ed41bc8bef1a4e12e443588691df62f6c5f8860f17ea2fb45eb80070da22fe42658bf3016a13ec3cf8c8d1b4907f64788a5283f308a45b641ef9c5a211a0e9ceaf0c66074a0bbc57d14aa49620aac2f722fd053e040807d01bd050ea1d814f2951041611595b909c63062078c5c712c207ba06dc35118f103661a88b591c6240ca03dc19d06ae105c06c810880d32d9c5968bb3176e1c645cc403f89c60d9433388f3030208c4282401f93062d62008c69f0f49001600280c1002201a403d8143003e00fcb428dd106ca0bd40788b411786055460385f502ee07e46938b4705f6213445988e5175a021c41a95671b0e001c01e8357184a02b406580db020907e65e18b41180e17d41b296851bb62bfc00393c71a7607849028cc50fb202541ef820914ca22cc77d417780f600fc0788155003e374417a806906ca004457f928d2d0a030430185ff1a4a349c426876d120600845fc80c11192193c2d2415580f603c401f801f1ba2004403485090182183c0938d6d0eda2fe4128809d21c217b4a8940f180f6007c6e882f500d20d940089685007e050c00285090182215459b8bb901e205545fe8151006624746ed91c517de19c4502415590aa34a4946885517725a1406080071216376c4268d2508d60554080cf9d0aad03c642a8b3705ea0d94b4280c11a52001c0938bfd0bea22e40788ddb168e0bec41a884d2ace2e8c0438c0d1b0e02b40ce803d0196040406dc94f1292321406d41278c1e512a078c8b90cea29940938d3a81b733c411f409585fe025204cc0bf01d6421a01fc0690182007c03d80db16f64b6c309814300220d9417a8d4f013221348438acf041220d40bb84752bce4d2401f409980d2007c03d80db16f603043098d6d0ec2353c17a836525b6050c00881f9240a33141ef818b01e220d47c58a3d2a66026411241f980f6007c06d8b7b05ea) (ReplayFast.packedGroup 6 0x22cc69b8246846f04fc11b823987662dda11bc891046204fc3ae881119722da442b8d5516f504fe09f8b6f0463470c026417784522dea09fcdd1045a2c9c273824f16d6178435889e909c62ddc5b9813f16ca08ac0ce91fd02ee2d9a09fc4e7049e2dac2718b77045a0dfc4798ff1027604fa117cd011ba108b60608f0f16d908ae5b28247009a054445d8b7c845305145b642258afa0dbc50a8ed28433146c37591ef0b5a39142388d43001d07b631d8d1483cb25dc45f41c391664b520d9d5e1036506c6037897c834b0b9c62d417babd209620bac6ef0dda02dc44240e791ca032407389cc82a7001c084953e81ef2e848fd909c80470fd4011404d82a201d447880c1009a03da09fcb75164e2d9c7038b72825b2e9c5d48b65174a04b45a44109864e240c82840f38f9a33540bd40ad8fb607946c54075a4be03cc0568075044a184c01c87610a9103ce0568075044a2f0c08485ff168e15243b18bc3021201d45a38b5f015a2dec0a98c1d03d208945a083511786042400885ff01e630cc5d682c71ad219644c284bd190a17c2084c0ad16f6054c60e822516822fa40848e5d16bd04260568075044a03cc79087630a92183c11c40ad80ea02b40938c06815b01d41128b41015a174c2fa91b7178502b63588153183a03cc03a8225015a22cc8fd91df28d6136c01c83690bfe1caca5193c70212272c642870703c20692084c5b717d102b63588153183a01d41128b41182603cc0ba8be90bfe51ac5d68dcf171a2d7c399835703622f0c09f803d03c2070c4fc89fb12a20864084821b015a0d94a3b41c38bfe1ac4079807528d62e345af8153183a304c3998c330e0a20d4a2841b18bfe06c209fc17517d217fc35880f300ea51ac5c68b5f175a08945a08bc3007a070c33892dd1956032c20b894f190a126c0a98c1d18262d7c39980f3106a04fa0e1c225168201d40ba8be90bfe51ac5d686b101e62e345af83571b9e054c61981c303da22620e1ca41148a25344f18f37038507b61ef920482eb1ac46098153183a03cc03a8225186616c433a81750c262f0ca51873103da2eb447e8f2106d20b847678a411afa0f7c7f48215819616f44e58c8527ca1c1a0f6c153183a304c0ba861317861cc40798c330cea16c4a5182251682109c0ce821503c22b5c0f6943d13f10856662920507be23ba0f6c153183a304c0ba861317861cc40798c330cea16c49f88ad7190a290c5fc8d7d0bda539a0bac0f3186619d42d88153183a01d40ba89db196646dca514175844a2d0403a946b175a1ac40798b8d16be0d5c0a98c1d18261ccc6e78c330cea16c4361863903622f0ca51803d196625244d5810902ea42320d8d1b700e9054e03a8153160e2dea0a9c0750eaa0c8c667807505ae1d5411280f30a9217fc11c407581e601d49d387b1257101d611280f300ea054c2ff81b10eba142c28b902114ee00cc2558ebf1272338436785a88363054c2ff8075044a03cc02381b1040e00cc0f682c6840f1b2475f8e410eb61b4a0f6c5ff01e600cca4e41b180ea1a440a98075044a17fc1ba8d2501df131c2e485cd031a03ba0a9c1530f6206c403a86910362054c0798be900ea49443758e6b0ee603cc5bd8bad186608945a080031bbe260c52083b717f20944338883f23de0726a0b80768363054c30791c900e9054e5f48075044a2d0460385e102a62d7c3ae81b11a6e0dfc09d804903922dec069882516f61d740798c33000653d46718ae714822fe424d8983013a489437591ec83930dfc3ae844c83630894079890323ba08e20a9c0f3278e01d461582251826083c0a98903039a386a0a9c20f01e64f1c6038be900ea08945a08c3310b6054c3e682e50dd6016c3488b7b06a2034c0d78b95026e044c28d8e930f36098416d41af9596400a0a9c2251682054c5bd80d3180e178474f80f32c99054e1128b41180e17840798c3300ea0da45618bc301ee225470c8c2b18261d146038b411482290c4d78e89207e3e9c6f4847f0936502c55b825e80eb03cc03a80f68277184c78e407581e606bc64a8613036201d48a5876703d900ee0e4803b040d01d65af81b101e630cc0d78c950c26304c6158c1d0e5a18141128b4100ea20d47ce8b7b058e0d440f48e3913f626245878b9505ee3e5c03b815280eb06c40798c33035e32543098c13185630743968225184a01d4a22867105e64f1a03ac7c10c26353c1b28d6d18ca240c0589139027616942d580e9226a4a9432793fb1f960f3c9bf817d00ea0a349f7845c836303cc61981af192a5a7c8fe82150f8202c436281b106ca55f210ac1af192a5a7c24580a9107d06be6098c2b183a1cb40798605044a2d0426681af2b9a00cc1e5969f17d242fc2f28de1200d06be2668c1d044a03cc35882150bfe08a4050876d1cb102862ff809d19722e34848822b1d4e02c4050848d21ca39dca3d81af079a531a115d1bf0c9e0bd4010422981e6133460e86b1042a17fc1128b410bea30ac2be8c131866004431c864f0826126c54989f913c61afc33888cc844f127442642259e1e2fe210ac603185508260de820681df03bcb2b8208842323943aa87ed1b5e084464e8d650d4617045c0421191ca34d2106c755076600de01b82ea834f2ffc08d8be082d72d4c08d8b4e82cf0f9c091c0052b75046e33a80f3000d01ee07993c5000d))) (q (q (ReplayFast.packedGroup 6 0x333c00396c90ba61cac3b088b92b122f745ff837d166a137c5db411980c2046427180750016015404c8073199e1cac3b095d68233002c03084e300ea01ec42b80cd00aa026401d8033173a2e945cd805b004e08f40818f0f173250e45958a4114b2176a030c0cd0016015404c826502322ea45d3806100ea1e84224823d00b5046604c81a904ca026409b807502320dd413f886d00760154005807500f60264139872b066602d40039597148238b4710946d04fe290c7448a5900665624023828102421f04ab9881900b602c42f08f231fa50a0602a876c84ff01d442b82730016015404c8f192b9a376c30984f484e7002c02a809911d209ca132c00b00aa0264459826500c24e9c139c40119e90336066842704be098609e841084bf054402688bb000d0336066806104f1033642d80cd01eb04f411b40cd813203d406680990241092e2048bb6819b00ec01983ed1122015404c8c0d27ae048a005c055013200ec125826109c6002c03a800704e6097c13f80cd281109ce13084e300ea215c139827f179909ce13084e300ea002c00388bb04e62e8c13fc26109c609e642a807484e72d1c130c25f04c20996030817284c3026407a813d0132097c1258055007655c212fc2b500c201d442b8f1900b6562404c803b05ee097c1798c4d0d2e2cec1df825302fe0e9212fc2f700aa00ec00888cd0aea1a5c0bf424b813204dc17d89bc826f027402d411990ae320207ac1a900e901564de82f700aa183c02d880721c101564de82f700aa0ef41ba881e80ab018403a803b049626f402a82f7027a0834481805b026e0464426958b20421b0437680f517a1092e04c824a84b317fc05785ab092611c420942518d7e1b0c2be876a849701e402d41a9814a016a04cc9bd1ca606a40bc8098848f240c09ec02700b5044e88c805a813304f404c811303530bdc7cb411386061e34089413d813231b409e81a900b509062a2872e8353098412d81372bfe4a940078565227e156c1d18f96827b0264636805b027a212c8f18302827b3e5c09e83ac834b16a42d686131ab9026604c839f1ca63e5c0bcc13d00b5026604c805a815f17fc58540998076009c09b809908460acc3ca91cd0a26495204cc17f2da6146432792a50c6e0f0412d81a90756212cb35403b85fa26f402d803b1f2e17b4848868c80770d940bc805b014a0bf44de884d004e02643098ac310da31343b080650f82115442083fb0fea0f0401d409982f20bf402d89bd109a06946928d27119246fc95280af08f21c3c04c92eb194502be4de805b026e531c96e840d015d06964de805b05fa21340d2860f2d3e232443641a582f226f4348805b014a01d4013817904fa575a0bcc179137a4b6c1b6805b034a349443488b310da183c01383fb014a240c06bc5d300ea376c06b8c94834b1d8c3ae8ca282f342c41b6805b014a01d417e89bd109a04dc1918f6f00e20d041f4813d08f20274a6381a502f108fe8e686888473000c5c94237800e30c205ecd070179016617a834300b2421a118c5070afd08be17a832f018108b617a90e705de23020ccc3e70bb210bc28382710719026e1f08a1d1436289c4a18c5f124237741c6838f087210dc138809b033108ae8bb86608453238c8bb8dbb1025050637581fb02824ca48f98a57017e03b49939338844b0f0c4718401280222ac63b8c9683fb0bd41af877f1a2e11740768ad283db0d7c17a833e83c7101c47186af031a07b205ec5270179074e29380d083530aec0c7856d001d05fe1fe871482ef23b4450918104ca2004007405b80b606a20b8c35f05ea4ca422e8ad302fe20da09fcd3901a1011605c8615008a5872020c041109902f62d285a9091e02f403341158d2a36d2064c6eb03a500ce01989d8811b032408a403396da470c5bd808d0ca202940198613195a123c26e4033a3862dec2718b77009a0234019822d0022078a046c4e700672dc47848b7104522d9c09f8b4502e22ddc3a881fd04562d940bb808d045a2c9c2ff841f00662dbc8e1836f044a38dc5bd899f2e0219c435392c90dd64da426094c3136108a609f875b0452138c01b8b7a845308b436b817683fb2dc40bb822f1e1105de11889d303fa05dc8e18b7b046e27a41148b6f10622d945be813f168a08b45938b6313624eec7864237a3862dec5be81fd02ee27a45b7813f168a08b4593806103c62b8c5b289b127763eaa0f1c81116de2dac09f8b45045a2d9c0f188f31fe22dd4b80899082ef05dc0fec17116ed02360b88b77011a05de1158177116e233c5be815116dd02360fe808d16d2215c0bb408d83fa111c5b381fd02e22ddc09f8b450f622dbc1178b6b23862dec4798ff1028a2dd4b80808d13222df210cc787043108be1ba85ff045d07f6118817116ee04fc5a28b65059a08b40238b2716de470c5bd86bd16d207f43ad82070c2620b45b58b7d00c22d8c4d8841b15dd07f635e8b6902e22ddc09f8b4516e21d145b78b65045a2c9c5b381e31c6e17fc33882250b965c046c68c7482e3138c1068b7a827f04fc11c817116ce47f40604171846208b409f8237099a05c431091c882e304fc4a5813f046e08c44f4822d164e2dbc5b585e1047e15f48e18b7b2d2e2d940ce86c713b633c446e8b7d102a2bbc5ba80030dd6044c5b6865103fa22040b84237846e276211fc231027e) (ReplayFast.packedGroup 6 0x974a0b884d00663c3434a8a41148a260c4f1845f014e18e43288e351206073412540a78a36422c10c4051803e009c2088007002e002c04e80a5281602d44818df3039a290c6978e8901864a32020c0e10401006e07382ea802f04f402083650066007c0538c030016000c5d0801b16a6014407c80f717ba12bc4c1899b131e01d45208987126a034c37a800708223ea4628856727a23f9c3e686eb248a005c431886109ba03cc9cb8dbe81ef216c07a804106ca00cc00f801b16a62e840538c0300a20d5c092811f01ed04965ff928f0cd5047e0208365003e002c37a80a71806014407c801b008e2d4c5d08003040e160c10281e1023230046698bfc823317fc375858f0d51029e00f80a681cf138c03a8365041902ce969821100c1010600f8041014e300a020c01f17fa04f400380b317ba002c0018ba107ce1044028801b16a60d5c53c8811059a28ac6698c0101ce398c2ac8e6727a2173c2df86eb0232266c507814d0ac617bc7698579176e1d6c02041198166007c09e8411000e002c0018ba107ce2f74073801b16a62ff46698c0110224f44375805101f2260c75684ae81cf006c00f8a2b17422d4c0058003027a001c16680b317ba0f9c208805106ae03e45208a4712ce260c49084af086e0ebc0df8deb03a2085c0f08cc50fb2025467040b38016000c00f8ba1027a001c1f3841100a2006c5a9835714f22ff40738bff0e66079c0598c03205a0b345978a411486291c7168e8912422a4ca9a8821087a05342f7854d032a16fa059c01f09c6018430380b281cf007c5fe800b00062e8409e800707ce006c5a9805101f20bac36b8c030b06039c1028cd303c2300407b85ff04b2163c05440f796a62ff4005800307ce0462073c0c100361a42011c2f5159e05f4843401b80a203e400f8ba10016000c00d85b106f204f4003841107ce03345e5885700ea138c78f8c030092197c3ae8a6f00660d3402d80a5093e0574988800f03c205b46b48e310045033600f824f0bfe30da00dc01f0036029e27195cc803704f4053800b0006001c00f8ba107ce10449e88a411c5a40b4066885b00b6006c96d820a819b029c00f8bdd00a203e400586f5095e260c520813d000e10449e840a7827a007c5ee805101f2002c0018007014e01d403d80f71482260c2578b070f21029e0d484e310e6007c5ee80070016000c5d084110eba014407c86eb019a06ac0a4841d095e029c4c18a411d02427402d87cd01e619c439184b503ea549c0c8863102c606d2066c49f0dd6138c00f8bdd000e10443ae805101f22e840058003009214a407384af1306290474080cd1099039e3ae836d1145033637584e310e6002c3e680f302f63f0a028c01f166a039c028801f023e033459a80e72a52138c5d0800b000604f4003841107ce40b49e88a411c5a082a08fc0e7019a007c59a85c5049e197a08cccd31802043e16c805a81cf0304066801f166a21d464d81ea819b01d400f956a81331f545ea408d859a002c001885b25922abc1ef83e7075e0ed490282371bd601d410482b918b900f6030804b003e002c0018ba517fe2d5c60c808d007a2a0c59c92c907ce13ca01ec99b12ce25340468bbb16ae007c5ff8ba500c2012c541836516721b8c1ab819d0bea00f4313408d90b602342538236811b2d5c5d280330696002c001955f00c23064166801f2b722ffc04690c3140e2ce2046c00b0f46197a030c0c109c65a14271804d00c2349c472808d000e002c03a809910aa53aa04cc0070096007c4528075106a002c001801f2ad621545d18b55166e507c606408d80c2349c472801f011a00ca030c01f06ca00cc09e808c809b098400fc00b02a201344398857003e22cc12f817317360b5c09282990c1e2e945a48b9910d60d241bd8365006626c463c950b130a00446428659247e126c25e401f8182002c0018151000e183c00f82d711f60494433886b0692049c1bd803313620184043898314823c3433880e900b5021e00580030066446c80190432849007e00f860f001647f4043805a803f016c005801f0c1e021e87086472a425a7a00fc60f009a21cc005801f1d56119c1a58357006655cc17a86fb065e03149428293023e16ba00fc04d10e60544003801f15863aac0058003251a0ed41f3846710aa0b346058437123a555a00fc01f2796013200fc15100160d94019837b000601344398007013255fc42a8087003e2e8a04cc00b00060d94019804d10e6054400387a31d56263c233401f90aa263c59b801f1335018647d8d27024a4a1c16b804d10e60c8c03086591ae612f424d968510e6002c0018855010e3254a1a8ba2811b0c8c0468d731b9102362088007064635cc271800b0f460c8c00886392ae62044005800307e602345d08b99169217d439f81e901b600f46c58985130e1f8c3f08d3d13c6086c10e8e5704ed023627180750016000c88595cc80e70c8c5ce8b31069a002c0018b9d076a2f7403d8ec920123c32030c5ff0b5246fc087801080ab002c46e808c807705440058a8911ca1f9c0739061115617fc33082b3055a35748418f7d1dcd002e005804d019a56d420a800b819a015401d800b00660184271807510ae04644598073173a2e942088b9b1df64b4c6b98b491732397459540738232002c03084e300ea01ec42b8055013200ec01980731d86)) (q (ReplayFast.packedGroup 6 0x3c3c02d40178066002400b801f005200d60a2805a8053002401c8033027a01d4358800b0006001c9d3957301a6120c0d7401f8066005c5a58b2d01a60d4402d80090016000c0138145020601d445c81ae802f002c001811b0d620024790837f0276005c59680d300b6009c0a28103274e0fcc74f88988037005c01e8b30802f17740394009806e00a401a8137001200d400d84e305f6249a004c0350012007c00b804d00a2138c06b884480a300a409b8034807b17d45d94017806a00a400d801f002e22cc2088efb00aa05ca00bc0090052006c00b807509c6015402f401790e6376c0058003002e006c019803d005200d40048121003e01a42518051174e11245d195a10e62001c4d8908480a321cc38c9572807b2e9459c871917c100d609e801b001209f400d8029001200d403a803d00c2007caeb403d806a01d4014801b002e007c0058003016a05cc060813d000e240c01e80510bfe349c6a78349006626c46c5812d0f4607a48858b2480a3007c01a813d1206006c005807500a20d9417a805b054e3a84074403d827a001c00480290036007c005803d1832551c9de40738bc22cb201ac02903510026014801b002e002c0018009174a302c59c80352abe01cc5ab808709c65a12043cc17016a306446d8907279d01ce8fe8c54806b006c0048b39006a47f432f40358036302cb42801b16ae00a460b8ba5002e007c2718105016a306401a95d48013016c014801b003e002c0138009014a001c20891fd00ea2104090834906ca00cc4d880730f4653dc3ee8122806b3a6c04640298036197c045801b006a00dc8fe802900e600dc01a91fd1b9200a400d801f0016138c26588b311ba001c4d8808727a101ce03a813d00a3007c03d841100a100a601a861323fa00dc00d801f0016000c045807900e6138c0598075000e104402d8f971f3a034405492a50b561edcb2580291482260c04c968480531d8400580031f563c4433887cd00524b7204cc8552c89022e01a91fd003620d2039c037006a184c03980798d2a3cac2598d5b199501ce01a86131f3a074c00f8f97015216ac01d80730116071401380b101cd01ce005928314f500ee328805a806b00dc00d803b09c600d41278f9d0eda20d412c8d250f8601da01ac00b0076132c46e80071166138c01b801b002e007c02f82f51f2e02646f88a4513c600d45d28bbb17c217744894035802e006c01d8073006e138c26588b311ba017c005800706f20bd47cb80991be202b452289e300921f5403c8b2d2aa62ecc5dc85e1241a4424169825103c218e404a920501a2157403b80351466491c42f8f5b034902b6271865317e902663388fe529d202a48b540798faa37c45208a4503de278c03c405f8016000c003801b002e007c01989b108124f445208a43148a291c4c18e8913c6248422f84430faa1cdc02f843500f308cc598405f802e007c0058003023619e433d8339274629c4598903d00bd01ce00580030076132c46e80071166138c01b801b002e007c41a80331b9226c4028840904c605ac4dd8099034d00ee00d801f00e610440b995a1106a00ea039c13d00ea007c03c807b00e6002c01b801b002e001c0568379186e3bec2438eab1bb6174c6f88c950066291402d89e30ca6242c489407980e6006c693902106f201843b6407380ea00dc00d801f116604f4481807900e603340304073827a001c4598075006e007c0618073019e00ca061c075116604f4003801f00f6240c01b80ad00f230dc2e980c3148229641d080cf80ea22cc09e801f120600dc056807901ae30da061c01b0016000c84e8fab11322e945ce8b9917460f7c2518731042a34fa056c075003e01ec00d8037106a0146003800b1362372402840879c62021a03cc0070016006c00f834906f20d9403089b100f6014699d8086809f0c442ab4037803639e402d401b8016006c01b804f01861d74028804100f1014600d8037009e030c056875d00a1030e3e684e3016a1bac37340ad8bfe093c27186d7282e1a4412c86a7098201da028c01b00f200da027c0370036014402785c500f3043c0d4404f803606a401b801b09c61b5c024800b00061bac03c837912961d74537804f093e22cc4268033000e4c4434a8c5103c213042488a41130648940658d1100b501e601b810f00a300dc00d84e30016093c2ff80410dae014408c86eb04ba213435387170c4901460d4801a806f216c07a801b006e030c02d40378016014400d8037169e01e45988041018101e65ce801709c62f9446d800b000600cc1a583e7015a0b340f888912592266c4cc899700b6259c4c1894319e20294468900318a2469c2ac86eb03c21f342e7872312ae254c3ad8107176606dc7664037806e030202fc34d033a236c16280cf1d9100de00d894b11ba001c8e485d30eba138c0288017001601048fe8529006e19c47f280790ca21bac6da91ef0d2900de024875d173a005c5f288db0016000c19589db19e23ea444d80330f9a017a00dc05100ea55fc079875d0e5600dc00d801f027a240c723817300ea065c94640f3806e04f4073c01f073500de03a83b30eaa2c1c01b401b99361d6c00d86d701ce38fa00dc07510ae014400f8bc7039a006c12340e1909605d2061c25d01490146060801b00b6009c003801f0822002c0208017023616c400180510dd6) (ReplayFast.packedGroup 6 0x4a4066823907ce22640beca3f128602320bdc53527d905d601d808e82e700fc0138003089e12620b6c03f00721e7c00f416b84d2073a070c6ef0dda0bd41b195ad25de03820b4c7df0941058e316803d0696015202bc2cf05a900be2fe802e808b015c022405b8c6a016a0aec62f00b5054e318805a82a3549c02d41338266016a0a6c51500b5052632b805a828b18ac02d412f825e016a09ac13500b5050e288805a82771a6c02d41378d0e016a096c68500b5049e28c805a824b143c02d41218a36016a08fc51300b503b6408845680f303b414e402f805e01e208dc8d904e90466045858a821f1cec00f410da02a00f2021c60d008500b646a802c821302fc0b440578c36015a036c7e500d9041e03286da820b0d8c11641038ebe07e207dc2fd070d03e64d18d9e81ef0dc433b40f38cc643d2077c8e10a7d03b6a68823881d33e0400f40e79676016a06ec84b0dde080c37680dc81c703949a640dd81d60d1a06dc0c70021000e001907281af000c0f240d180060bc2067c00309e10336001830c8187000c4bb40bb8006419a05ac003034502ce00184fc8163000c99240af80061d22056c0030f8d029e001858c814b000c27440a18006543a04ec00321d502660019388811b000ca06408b8006050a043c00327a501ee001944880eb000c61e407380064e92034c0031f25018600185de80bf000c1c2405580062d72028c003180901360018a8c808f000c5d540418006241201fc003184500f60018b788073000c614403780062f0201ac0030c4500ce0018be68053000c59f40278006306a012c0030ed1007e0018c108037000c3b84017800630e2008c5a90b5a17f486e400b80064b5c5bc8533175500261e282530f29001e00181391755000e02d80c1003e009400487b1002e1334013814502064e9c03a80031806001c05a889514863a2442a803c800f009c0608017099a040c00380090f62000c5ee800b0022010459a85e5004a051403a93a7003e00d43658a968007000c0128009028a4a32001c00305ea00d401c884c800700a400b857d0182002c0088041000e133400d8025001205143d88027274e040c00f800300663ea45218a451d12278c35f8639006e00f6004814500ea009406087b1004e4e9c00b84cd0206004404e897b1f1d00e60088025018200241ba809d0d7500de060800b00221bac4269417014e1a5201ac25d002100a6004814504f1004602d8011004a009c00481451ad601d40608017099a040c0038be118321ec45ff800b1816067c3d581851e861f347ce8035254a00a485f8d5d2a5e129201ac0c100120dd40329609021a1a54414402981822a3c00592e30b69001e0088025001203043d88375002e133400580030bfe349c69294b3017622cc395800700ea00a45ff8c190afa016c7878ca318161db43d580a11f3a00cc12c80771d3a1f346534029801203042ff83751a4a002c02091c90d2203ba00fc0c100120dd40058671003e349496e805b098e03a200fc6710022002406087b100f6069c00f800901821ec403d80371fcd004600480c10f620dd400b84cd002200a407d8d93017621b46ed9573018a038c057804b046a4ba41094029802204f400380251bce002406087b1002e016c0a28f0f00ea242c59a4011827a00a407c86ff004a00240608375002e133400380391bb634943b6800901821bfc01480f9000e00e46ed80250f624e9c01a8017099a573400880a100b5004607c86ff004a030400b84cd002218e4325928c8073009400480c10f620dd400b84cd0016000c96588f3084a060401c8d270e560afc0198be517ba0fcc2be88c31ed500d600480c10f620dd401a814511e6349c7f340358ce2002406087b106ea002c03a807b1a4a03a406e402981f2002406087b106ea005c00580030b621794251813d000e00a41ef83f300660bd4902834103c2032c2dd8a59148200e403a807b004a002406087b1274e001c00b8e7f180600d43988d3a8073002406087b1007e109201ac02525f201d2014c0170bca16c4012800901821ec40148c03006a39fc02d807b006f051403a40359122009400480c10f6200d49d340299122009400480c10f62005c08d925914ca296445993a71a8a29049fa4025804a005c266805b004e002447e8efb01822e3c00584e30f622d1c19182a4804b138c03a800906ea0bac47e8efb018200cc41a8024804708ac114401f845201d200bc0c10012005c00f80390c2604f4003802300521ec405d93a7006e00f417a91fd0012182402386131b264ca4222922d096e157c19d8ccb1f22374c9fd8ce0807b002430980bb00ea21548fe83751a4a1cac9028d3f03c203b4a8292dd0ce220d49d64037801200e40148613017601d4ab680070016000c01983f3001200e430980bb0f621824ab98075274e47f401b84670faa0c5201bc0070016000c01983f3001200e41ba8d250e56184c05d87b10c1255cc9d391fd16b607a406d898513063214520870702a6126c10f4029801211a482888f30211008e30980090176376a00fc017176600242ff80bb003d005e004801700461ec45db40238012184c1ba800910d6340447f95cc802f16c435880170052016c004861306d2002c09d8ac319ba0bd44368f0f01d2008c0a78c89012a06f42228dea8053002401a8c94803f404403a4017802e)))) (q (q (q (ReplayFast.packedGroup 6 0xec023803d00a2000c019843100524b140778833104e5874019801f006e05cc091c0c50b5a43742388f8c81df011c01e8051000600cc2188029018a224400f808f27da035c01b80df02e5000e077804700164d84028803d07da00fc00188991c4e03340a980271b6624e485f818d0b5903be01e804707da19c444c80511122007c00592c5000600cc0a7843100520314b0e85ad006e42fc0b9805b0312003c0778833093a5b9a077c08f0301000e5238921011a00fc9b08029033a10e41d7888d2c2a11b46d480db0852000c09140ab85ca048a04ac7e9254d018e44580259b520102005c02500160252024c0350b51002e024866300c6002c17a83490df6031404480ef03b216b424695ad0156058408e8223021103be012800706b221445aa40d7891e0a52031c6ad004a018c1ad813880c7018c012409582720d6c031c851166d0126012800b05ea0d24873808906360c64063806703ba06ca022c0c71b51009600582f50692011c02280d7012a00a41ab8055031601241a4800b008e011406b809500520d5c02a818b05ea018c021814b027e51d40b19353109a03bc3608025055e3e7a0b1c04501ae02c69c980b08297196c459888f1d2e36a4058413f81ae196c4598317223a16b204ac65b0df6022430882ed027e439a024d0e700ce031c18d4025809200941214045808e002c022809500aa0d5c01486fb018a022430a829321ce341c24440e5911632441e48190812b0d240058045027a062c683961d05ea0394063804300ce03cc04a8077028602140c880411de9039618d951f0b59011609e8044812b07cc04a4045808e002c17a8349008a00cc426814b00aa1aec6c3835701ca00a20a5c03b00160bd41a4935f009206a41e490e702c616b40a590bf091a03ac0ae834303ee039a0b1c2f5062e06440b1814300ed06a600582f5109a0d2418d81a51116223406384751b5216942fd804083170f64b3b416383e601c41a1823b03160ab42104045846e16c400f8047069200ec02280c7018a00a41ab805502c64e4c01c80a5047206441f385092d9a00fc006811f21cd0296063803b07925834052888b034a019c29c848d269205720b1c0c5007600d404e90bf0322016cb068591011d011601d800b05ea0d2418d85a90b5a0f2487390bf0a86057444386d50301002e00580c502c64d7c02286ad0362341c2d690bf014e06a409e823703564de402d40a78386029a0d8c3d904dd06a60d48006835722441a4800b0356058c356935f008a031400381a9003e00f402880cf006600dc4e28a3f128608e40d8912b04de212c34a8d07111616b444680411066209c23887b30e4205ca0d8c3af21ce3c4c33181290b5a123434a831d03b202aa0d5c3c9237506a61a7843282c7058c620804682b700ec356961d0082027496885430edd00661e98019111905662d485ad0daa14d40ae412f80761ac4448867102b60f4c0204125a87e00ec0c381251a0a0f0c1eb8899112e35f4338815d02a614d408f91350b5a36840c681a8824b50fc44c803b111a50fc338867502ba054c0978159035200ec0a9815d030e50fc78090bf193216942d68601024a476c89a818d2a9d06a64dd91a717c5056601d800d02b206a2097c03b111a054c0ae943f035600343dd812702421e0409781590266164400785ad0022139427b93d103fe1c9a0d5c509287e553c75f93a313765b345f14187807650fc44880411ac6056e443888b052e05740a98c9102b5049601d83df287e224409288990ce205740a9818727f206a685f85ac824b00ec039817f07fa2c4c2258125006a090411f41258076039c0ae8125047d069e45985950115069634a92c700ed068e42586f30de220ba0bcc05b02ba06247584019803201541a8941700522a44109414582f213540a2417990961bc40bc83aa833f230c745414584b653340bf8145075104de09b815c80af19ec33c8893104209ec15081b100ad065e08f815c832b0104445418f947e0014a96417d8ce205720bac859003d05b637684c108f905960fd8a56820f04dc37040a592b2023a046c0c1011a1e740528ccd02d90236046801e820b00ec44640f18a120572059c95b020900062e7895d0efa14ac000846f1bea364439980f08013023c17b9417109a05244ad86ed00ce05e40838009016e38f407380b2811b31cc052816d037634cc05281bb007e030c11b816d0f3a011c06b803b111a0ebc0ba823907ce037c0138e27147e250c0b285ad02f6016c094808c82cb08dc023823907ce035c01f80271c4e291c4908a3f1286000c1d78051032206142d2816502a619c42b2817d0c0217f42e18029006e3b24398834900160c3c169417d8ce2174c11b83e7007e009c7138a4712420144019814f02e6203c01b861500520674764843b2dfa0d5c15f857100aa1d94421416584720ebc094838e81bf08dc023823907ce00ec44683af01ae01440c08165032206142d280df02a604a489a818d006605f46be418d8ba213040e440df84720ebc06b8047046e01443388565031a1fbc06f800f0c021704014818f1f56002ca80418f8d8242220c6c237008e08e41f380d700a204ec0c6818f006635f45238921018a0ebc02380291d920d24005830f068106460ae94fd00b5061681c8eed2aea054a0c0c237008e00ec44683af01ae16b40bd803b00b6) (ReplayFast.packedGroup 6 0x505c135805f0b5a05ec031848d02f205740a880bb01ce1fbc16f8c6681030a6c034802b144a254400e8a271242286c6788a1d128626c4088808101132f145d7811b1685020644b8af72bba10dc21c819b033101fe01a8049809216a203ec07d00cb03cc032407d810e01a4057885d19e6061a00ac025022e4e4c01283c91362439c33183af0006002c057801500fa17ec2d2853b010e0114aa78671148e1b8449081930872001a03ec0af015a217450d8cf110a2068200ac025002a121402fc30f100d005601290e70cc602bc1e489b1075e000c00580ad10ba286c5138c5f1242010c024819101ca0c5c18786c1002a1b540a1810d02a601dc19493f903c201f40b540438cc616b40ac854325a10056873866307920c5c024819101ca1b540a1815300ee4fe400a807d04d1009601d813d00860034063888d0f66132c012805f008101b6b2a8288808704f401d80432c3a0092021c03b004a010c02f80030016222c446806d0b5216b40208833104e122c2728695063e018c09a813303b206f4393807f267a214450d8c0d29d64fdc605406380b640e40a9405f8cb618342d440438076009402f80c7008617f4031804880ff1cf442e807b90a203a202fc0c7004a010c2fe865b03a6196c85780f300ce17f4096804900be09b40ae8db30a063bb2021c03b018e010c036c1951b522232032c851010e2cdc15b8bde80c7018c0474043804a196c30680430091005600a86950d821fea024c191030a1692021c0250cb618340e980c70092010c02fc25704da03ecaf68585020d012600580030cb6331c012860d03a6031c02180150d2a01940ed825700da324c040851f0dd2057400b867103aa4cf442e8cf32df5009601d8024808f22646044025827a009444684cb0f66010400680c7015616a2012c13d0049011603d8045148235fc06f4045a13a412c44a4025808e0bd4445888d008a089c0124045911a222c023808900be0124022804080bf021c023800300160224056888d272602bc42e8a1b19e2114c44582f500be027486e85ad2692064403b81530a7247dc03f851e813b0e9c0ae805b0312268202fc88d2726114c44580a50036017c86e85ad269201dc0ae8c9921b6476c70183df2a9d017e446939308a6222c00a911100be03ec484828b02ba1b542c8405f829a04da023c04700be001c001800b111a4e4c22986ad010e02bc056885d143633c462f93730ce2057464c809d1362038422f8b90813b027417b89c7014203868d3969081432cf450f8b76813b2f8c5b58be507da469a023c003267a017c446888b008236a40638049104e20cc03a80030016027409190bf008d017e050805e81bf21744288b370bf22ee2050d3610bf6169444690dd08e21a9a02fc00326c201a4005888b111a01040128da90f7a20cc41390bf092610a499e8047822600ac50d8cf102fa529a015c29b10b900962d685a5018e17ec01240038016011c001802b0996017c1d783c921ce220c050813d21ce132c44180d7005203cc01983c904720f6c1ec83af046e036c021805081b70f9ca808d7c81af031406b40a1827a132c050811f03220562054c2f502021212050c239046e0f9c02880a1006600dc12e8a65004d0286028823705ea4d847cb80a90b5a00a485f8ec9019a580a02fc02b0142017c32d860d0cba003202fc13d0056132c02f80408143000c01582f500be028432d888d001a1eec3dc80c7063e0c6c1b081df002a498a050c039006e022401482f5008e01447cb80a10c72341cb3b8c7500aa1e1401340a1911a003486e80c70b59017e3d98104805700ec02380030056017c05083c9047204f4046803f008e08dc172816681433a5c11b82e5011a00fc050801f1d2e08dc172803f0072029402a93cf19a628341ef89ff2c72476a052c2f506c2029418d40a182ce08e202fd3930057023401f800305ea014402f80c50056022485690e70066035c01b80a10072390c01380e1109903560cf823681434d4c3de818080bf017c0148051008e002c05083c901ea08e41d7803905ca3b244cb8cf1025e226a050c13d032a017e0148051008e002c9a9823700be02841d783c921ce08e407983e71d925ac401940a180be007c2669353046e204402880470052067401f800305ea013444687bf1b52051c063831f06360d8402a81df012200540088033019e018406a80a10471035684e8a411486291452c824913c614b43638c8b0461028609a879480bf00fc9a9823700a2011c014819d0016017c1d783c921ce08e43de83e712d2037c013405f806e007c02f8033006a02848678da881434d4c11b805102e6023c06f405f80060bd444687bf1b52031c06d831f06360054535400381421ab400180a10cb6035430681d300be045e1ec83db0085017e00a8695001a031c18f831b03b2017a06ac0030996028432d80d5018e00341e490e701df047c0c840d58cb6432c055c5ad0daa42fc0ae40a18142000c265813d008102860018773008e002c08b93530f6608dc05080ab00760314028803d011e22348568239075e00cc57781af148228fc52380d51306250c49083291e260e3421c84370372066c138816e81574d4c05082370006045c02887b3008e002c014803b011e4fb44468239075e3b244cc8943071e04a408f805a800703d4046803f007a011c1f680ab2726)) (q (ReplayFast.packedGroup 6 0x26275800107a60024117800d001200041af866705ea0f4c02d808b002a034442880e9166e30345aa835d10ba286c6788e0f234e4e8c1ef81fd067e00861559308802b0034004800106be2a0417a83d300b659dc0608021034a341c00a81430321003600480010cce0f4c02d808b00c621440748b37001a03445aa8031009e0d7460593a310ba1f54b12400d8012000454083d32cee03040638d070019018e00480010cce2a0417a83d305de316400680630122019c0ed812b0a6e4db2033c091016e1bc4090879880c700041e9800905de02cc006405980020f4c063803b0019013e000835f05ea00d402c8f9d013d00d600086671502004c07993fb009d00c61af82f500624ca40b89525261100c6375809109aa01b4548402d800247cc0fd8165017e27bc993800b07f209542388d0726950056000836707860fec54f82fd1e4a31241e6966100e2099a005c6eb0029000e01a8002801313ac005800900b6022c000885117fa2dc40319607034229045218d7f1d120f4c01880af177230d42f9802d10ba1e741a98cbb111a03fc5aa4063801200040188c3500bf00041b983d327b2031410981a30026009434a8f890122006c90c87bb0f321a0486d402580023fc400980ff0261002e00080092b1230d2004c05b001603447e88009004a214404580e91d220682012c4eb0012002c7e880d100b6022c4288b7101d22e2c42e83f314361cd46788c0b1f524e8c375884d0d2a1a0409084c1003605b427b8d5e801313ac21982f700be002c7e880d100b6022c00088512c0e30340748b5510ba288c50d8c8519e24eac44b8e0f18160f7c9d1815500120244403918680130bdc00083c300123c04a0b80251522461a02fc0650181002e0058c348097012c00083c30292256c62c806704b60b8c0eb8144809700041e1888d001a044c09081270f120c0c0bf8c488017016c03d80010096002c01d806b009217f402f8a3f13fe0f4c098888d1b421e7400288510ef2303202fc05b01163ecc03189e900be54da035c03b009601a600083d306e2068c00680c71f3a045424585ac805f0004079802f0041002e02d808b0002017450c8d07001604c400b8da102ba21443388b71166e0d540af406580ba000202fc3f30249000e01d85a5000616a2025c0010096004c02bc03b0261012e057805b011613ac0258851291a2172025c0af041e016c0458001084e28745118a1b13fe3a24678805f1f660684031812500ae403c01d804a80c704645c4405f943633c45118e890002022c50c82f71a0e01cc098879d1b42011c076405b80860302029c3d50001012e70785310ce203c2023ce0f234e19c41ef815d2a8239ca022c9590bc60002021c00111f2196c58985811976165414b8e731a0a064452d40418ce2256c0cb400180020302015c6eb0ebe07ec18086b4804b1624b109110802b00541fc401d9c221fdc0fa801b0e41005684880931099002e7398072800f02bc01b8039003e00fc02880cf033d000e85f8190800304f400080b1014d000609e8007004a439c331800126c20f641e480150016000400183630df6005401290e70cc64d8406b80c507b60f240ad85ad0f7a05ec031815d02c244d40a789f7023a0d14111804a80070094873866300024d8400a83d90792000c005c4cb00821ee4331811f02ba016c0a781890fd24bda001c02521ce198c00080d700064d8400a8075018a148c1ed83c9075e002c0ad80770b5a1ef40bd8063091a14ec0bc815d031219c44e18c97003a00ac42e872b038e210c610822110dd00764d88a1b19e2011c7d58a9516fa026c5cb4015804a439c00080c50085000609e8045004a439c00080f307920ebc001800b000e21440438b3717fa2f7c06d8b8a8003001c01283c921ce0f6400a82f500ca01f4040800b00060114034807f144e248451289e312a2286c6788a23190a28744ff85b110220c8c29183af0b2e21cc00e83df00be000460a8b43172e2f146138c0909e61d1c0ce83e507c605a421f85bf0b4e01ac4bc89d113ae0b4434180530c8a17da000c06907e20fbc1f3955329d6538c5c48b2900f21d1c0ce854f00de25cca5b95471bca00040dc8ca880bf439c17a884d0f7a198c02f80dd0b5a039c0bd815c810321343de8663023e1bcc7cb815d01d604ec0738095290e544203fc2f5109a00ac42e94170dda071c0759318803b287450d8a25144e250c67889511242007421b843900fe4cbc5a1407f9132225c2ac8083054603f40ce819b03322ca203ec045004a439c1e4803500ef198c02480ef0b510196022802521ce010433180e5252a4b42022c025022e4e4c001800b015e0114056885d1446321401290e70cc60f24001804300ca06440a18077282e2144b03810e808b00948738663015e00541ed83c90006002c2fd80a90b4a164c29d81ad267a1b843388044802b04f401290e7002a132c03e804100fe047c042407f80fa01a400a84cb0082009487387b9079226c433183db075e000c005811f032205e40ae805b0b5a16a43388189025214ec01a87e9012a47dc0738fc7048a02ec97d86eb0e5600ac50e8a27128624841c58089000e0e441cb843880fb00540128065a1ce198c1e4811f0322010a00ac02521ce000c00a80650016000c01283c921ce198c00a807f136201f43de841d0a460f6c1ec83af0102) (ReplayFast.packedGroup 4 0x7c011800f007e014400680330072006640a8005947e27fc0028530801f0094004803d0046000400782370116030405c8051001a00cc000802901a600ec0328019035e08e2012c009001a008c0678051003e00e40578037004a00fc09e80d4804b00b401280c0805b008c007808b001208dc01e800d006600a4069802d001201440068033037641a40258a5902ae08e2017cd3300010036000800d002f23dc65d87bf1b5227246a3400d800200241e980c3008a022c11b800d011a00fc17280c1006a005c018802f0bfa03cc540967727f602f2018c009003e014401c8037006237a40668a0d0a1227fc2984035805a0302018c01f007200dc057819e805b015c000400d800200b40068035005e004a006d35f00020504006402d801206ec00481748047000447c8d8e801304f4004401d800239c44718407115615b400e80232ce2202464b80e305ba35347b98e6c804700044718367080e39c4455856d1a3e42043fe8fdb0216060c07c8341137e11840e587990a6e341200ec00106ce39c401181fb03c5003e0008229004645dc0bb88e30fee0324375822514921d7c0078569003a3912004c009010d005610993d903822a42006c00107a60dc423b8f9d0262213408a86630cca130407b859f1abd002e000802d18ea101420187830015))) (q (q (ReplayFast.packedGroup 3 0xe4000808b046e0f4c333800d05ca00fc0028815112e00cc1ef81fd004207b2006c00115020164060400b802e0002001c0c1005e002400180f4800f00240614003801200e4001803f003e003401980c1008600640284003801a002400f8003000e030401d8068800f002401380330072000401b80130376014c02880cf2081000e004801f001a00cc026803900021bfc0118051001e00740fd8a5f046e022c11c8003011a00fc00382e5102a13340818301147e1bbc3768d77266e27fc084809707be032c298877b00c22b9c12684ac8007008c007800114be0304005800d00020d9c0158a5f0005003e00480f50012) (ReplayFast.packedGroup 2 0xf47d48a411306000c05a83f300aa0d4463d90030066032c49c8c7500361a02005c0c1000e00041e980050006002c01d81a7001200e4068888d007a023401f82370fa200540188029001a0bdc0c78046801b00fc0018055007608e402480d90bfa00ca003c0011a66001a002c00b027a002400f800300a2)) (q (ReplayFast.packedGroup 1 0x2c6998009000e00a400180cf0082033402c803b27da04840084007800234cc1e980a300bd000e06080070002002c6998009046e022c02e8239000a) (ReplayFast.packedGroup 0 0x132011400080050182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  intro h45 h58 h90 h105 h114 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z2849,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z939,Z3805,Z939,Z939⟩,⟨Z1564,Z4142,Z1564,Z1564⟩,Z2253⟩,⟨⟨(R u71 Z313 71),Z3199,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z3927,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1705,(R Z2404 u45 45)⟩,⟨⟨Z549,Z3313,Z549,Z549⟩,⟨(R u121 Z1258 121),(R Z3997 u45 45),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1848,Z2613⟩,⟨⟨(R u71 Z720 71),Z3574,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1420,Z4078,Z1420,Z1420⟩,Z2038,Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2884,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z978,Z3861,Z978,Z978⟩,⟨Z1584,Z4158,Z1584,Z1584⟩,Z2271⟩,⟨⟨(R u65 Z399 65),Z3245,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z3945,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1752,Z2425⟩,⟨⟨Z576,Z3339,Z576,Z576⟩,⟨(R (R u90 Z1321 90) u122 122),Z4013,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R Z1902 u69 69),(R Z2641 u123 123)⟩,⟨⟨Z771,Z3619,Z771,Z771⟩,⟨Z1468,Z4094,Z1468,Z1468⟩,Z2158,Z2755⟩⟩,⟨⟨⟨Z163,Z2907,Z163,Z163⟩,⟨Z1002,Z3883,Z1002,Z1002⟩,Z1614,Z2343⟩,⟨⟨(R u90 Z459 90),Z3271,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1168,Z3963,Z1168,Z1168⟩,Z1786,Z2457⟩,⟨⟨(R Z628 u69 69),Z3390,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1371 u123 123),Z4030,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1949 70),Z2658⟩,⟨⟨(R u65 Z826 65),Z3707,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1510,Z4110,Z1510,Z1510⟩,Z2201,(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3096,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z3911,Z1045,Z1045⟩,Z1636,Z2371⟩,⟨⟨Z506,Z3293,Z506,Z506⟩,⟨Z1198,Z3979,Z1198,Z1198⟩,Z1825,Z2483⟩,⟨⟨(R u70 Z673 70),Z3501,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u90 Z1403 90),Z4047,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u71 Z1994 71),Z2690⟩,⟨⟨Z898,Z3761,Z898,Z898⟩,⟨Z1535,Z4126,Z1535,Z1535⟩,Z2230,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2855,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z948,Z3823,Z948,Z948⟩,⟨Z1569,Z4146,Z1569,Z1569⟩,Z2258⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z3931,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,Z2411⟩,⟨⟨Z553,Z3317,Z553,Z553⟩,⟨(R u90 Z1297 90),(R Z4001 u114 114),(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1852,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3579,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1430,Z4082,Z1430,Z1430⟩,Z2049,Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2890,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z985,Z3866,Z985,Z985⟩,⟨Z1595,Z4162,Z1595,Z1595⟩,Z2306⟩,⟨⟨(R u65 Z411 65),(R (R Z3258 u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),Z3951,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1763,Z2431⟩,⟨⟨Z580,Z3359,Z580,Z580⟩,⟨(R (R Z1344 u25 25) u59 59),Z4018,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1914 6),(R Z2646 u123 123)⟩,⟨⟨Z778,Z3651,Z778,Z778⟩,⟨(R Z1478 u125 125),Z4098,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2166 u105 105) u122 122),Z2760⟩⟩,⟨⟨⟨Z189,Z2911,Z189,Z189⟩,⟨Z1013,Z3896,Z1013,Z1013⟩,Z1619,Z2357⟩,⟨⟨Z469,Z3275,Z469,Z469⟩,⟨Z1176,Z3967,Z1176,Z1176⟩,Z1797,Z2461⟩,⟨⟨(R u6 Z641 6),Z3432,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1375,Z4035,Z1375,Z1375⟩,Z1958,Z2662⟩,⟨⟨(R u65 Z834 65),Z3719,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u90 Z1514 90),(R Z4114 u45 45),(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R (R Z2217 u105 105) u123 123),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3100 u122 122) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1054 u69 69),Z3915,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,Z2377⟩,⟨⟨Z513,Z3297,Z513,Z513⟩,⟨Z1207,Z3985,Z1207,Z1207⟩,Z1829,Z2487⟩,⟨⟨(R u70 Z679 70),Z3512,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1408,Z4066,Z1408,Z1408⟩,(R u71 Z2002 71),(R Z2694 u114 114)⟩,⟨⟨Z907,Z3775,Z907,Z907⟩,⟨Z1539,Z4130,Z1539,Z1539⟩,Z2234,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z3829,Z952,Z952⟩,⟨Z1573,(R Z4150 u114 114),Z1573,Z1573⟩,Z2262⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3211,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z3935,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1741,Z2415⟩,⟨⟨Z557,Z3321,Z557,Z557⟩,⟨(R u90 Z1303 90),Z4005,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1883,Z2624⟩,⟨⟨Z735,Z3602,Z735,Z735⟩,⟨(R Z1452 u61 61),Z4086,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2061,Z2745⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2894,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z990,Z3875,Z990,Z990⟩,⟨Z1604,Z4166,Z1604,Z1604⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z434,(R (R Z3263 u123 123) u125 125),Z434,Z434⟩,⟨(R u71 Z1148 71),Z3955,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1773,Z2435⟩,⟨⟨Z612,Z3376,Z612,Z612⟩,⟨(R (R Z1348 u25 25) u59 59),Z4022,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1925 6),Z2650⟩,⟨⟨Z789,Z3656,Z789,Z789⟩,⟨Z1483,Z4102,Z1483,Z1483⟩,Z2170,Z2778⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u58 (R u57 Z2948 57) 58),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z3901,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1625,Z2361⟩,⟨⟨Z481,Z3279,Z481,Z481⟩,⟨Z1186,Z3971,Z1186,Z1186⟩,Z1801,Z2465⟩,⟨⟨(R u6 Z650 6),Z3437,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1383,(R Z4039 u45 45),Z1383,Z1383⟩,(R u7 Z1971 7),Z2666⟩,⟨⟨Z845,Z3742,Z845,Z845⟩,⟨(R u90 Z1519 90),Z4118,(R u90 Z1519 90),(R u90 Z1519 90)⟩,(R (R Z2222 u105 105) u123 123),Z2808⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3104 u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z3919,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z522,Z3302,Z522,Z522⟩,⟨Z1214,Z3989,Z1214,Z1214⟩,Z1834,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z694 7),Z3522,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u90 Z1412 90),(R Z4070 u114 114),(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2011,(R Z2699 u114 114)⟩,⟨⟨Z925,Z3784,Z925,Z925⟩,⟨Z1544,(R Z4134 u45 45),Z1544,Z1544⟩,Z2239,Z2839⟩⟩⟩,⟨⟨⟨⟨Z35,Z2880,Z35,Z35⟩,⟨Z974,Z3854,Z974,Z974⟩,⟨Z1579,Z4154,Z1579,Z1579⟩,Z2266⟩,⟨⟨(R u1 Z370 1),(R (R Z3234 u59 59) u61 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z3941,Z1105,Z1105⟩,(R Z1745 u114 114),Z2420⟩,⟨⟨Z566,Z3331,Z566,Z566⟩,⟨(R (R u90 Z1317 90) u122 122),Z4009,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1892,Z2632⟩,⟨⟨Z749,Z3615,Z749,Z749⟩,⟨Z1459,Z4090,Z1459,Z1459⟩,Z2135,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2900,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z996,Z3879,Z996,Z996⟩,Z1610,Z2329⟩,⟨⟨Z451,Z3267,Z451,Z451⟩,⟨(R u71 Z1155 71),Z3959,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1778,Z2449⟩,⟨⟨Z619,Z3384,Z619,Z619⟩,⟨Z1356,Z4026,Z1356,Z1356⟩,(R u70 Z1941 70),Z2654⟩,⟨⟨(R u1 Z804 1),Z3663,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1506 u26 26),(R Z4106 u114 114),(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R (R Z2193 u41 41) u59 59),Z2787⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u58 (R u57 Z2954 57) 58),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1037,Z3905,Z1037,Z1037⟩,Z1632,Z2366⟩,⟨⟨Z500,Z3283,Z500,Z500⟩,⟨Z1191,Z3975,Z1191,Z1191⟩,Z1820,Z2471⟩,⟨⟨(R u70 Z664 70),Z3445,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1393,Z4043,Z1393,Z1393⟩,(R u7 Z1978 7),Z2680⟩,⟨⟨(R u90 Z873 90),Z3756,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R u90 Z1525 90),Z4122,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2226,Z2814⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u58 Z3176 58),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z3923,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),Z2390⟩,⟨⟨Z527,Z3306,Z527,Z527⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3993,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1841,Z2560⟩,⟨⟨(R u7 Z704 7),Z3545,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u90 Z1416 90),Z4074,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2023,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z931,Z3791,Z931,Z931⟩,⟨Z1553,(R Z4138 u45 45),Z1553,Z1553⟩,Z2243,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2850,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z942,Z3806,Z942,Z942⟩,⟨Z1565,Z4143,Z1565,Z1565⟩,Z2254⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3200,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1079,Z3928,Z1079,Z1079⟩,Z1707,(R Z2408 u45 45)⟩,⟨⟨Z550,Z3314,Z550,Z550⟩,⟨(R u121 Z1260 121),(R Z3998 u45 45),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1849,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3575,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1421,Z4079,Z1421,Z1421⟩,Z2040,Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2885,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z980,Z3862,Z980,Z980⟩,⟨Z1585,Z4159,Z1585,Z1585⟩,Z2274⟩,⟨⟨(R u65 Z402 65),Z3246,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1120 7),Z3946,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1754,Z2427⟩,⟨⟨Z577,Z3341,Z577,Z577⟩,⟨Z1322,Z4014,Z1322,Z1322⟩,Z1905,(R Z2642 u123 123)⟩,⟨⟨Z772,Z3620,Z772,Z772⟩,⟨Z1471,(R Z4095 u114 114),Z1471,Z1471⟩,Z2161,Z2756⟩⟩,⟨⟨⟨Z164,Z2908,Z164,Z164⟩,⟨Z1003,Z3884,Z1003,Z1003⟩,Z1615,Z2345⟩,⟨⟨Z460,Z3272,Z460,Z460⟩,⟨Z1170,Z3964,Z1170,Z1170⟩,Z1789,Z2458⟩,⟨⟨(R Z630 u69 69),Z3405,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1372 u123 123),Z4031,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1950 70),Z2659⟩,⟨⟨(R u65 Z828 65),Z3708,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1511,Z4111,Z1511,Z1511⟩,Z2203,(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3097,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z3912,Z1048,Z1048⟩,Z1637,Z2372⟩,⟨⟨Z507,Z3294,Z507,Z507⟩,⟨Z1200,Z3980,Z1200,Z1200⟩,Z1826,Z2484⟩,⟨⟨(R u70 Z674 70),Z3508,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u90 Z1404 90),Z4063,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u71 Z1997 71),Z2691⟩,⟨⟨Z900,Z3762,Z900,Z900⟩,⟨Z1536,Z4127,Z1536,Z1536⟩,Z2231,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2856,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z949,Z3826,Z949,Z949⟩,⟨Z1570,(R Z4147 u114 114),Z1570,Z1570⟩,Z2259⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z3932,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,Z2412⟩,⟨⟨Z554,Z3318,Z554,Z554⟩,⟨(R u90 Z1298 90),(R Z4002 u114 114),(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z729 71),Z3589,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1449 u25 25),(R Z4083 u114 114),(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2054,Z2738⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2891,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z3868,Z986,Z986⟩,⟨Z1598,Z4163,Z1598,Z1598⟩,Z2311⟩,⟨⟨(R Z417 u105 105),(R (R Z3259 u123 123) u125 125),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1142 71),Z3952,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1768,Z2432⟩,⟨⟨Z583,Z3372,Z583,Z583⟩,⟨(R (R Z1345 u25 25) u59 59),Z4019,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1915 6),Z2647⟩,⟨⟨Z784,Z3652,Z784,Z784⟩,⟨(R Z1479 u125 125),Z4099,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2167 u105 105) u122 122),Z2764⟩⟩,⟨⟨⟨Z190,(R u121 Z2943 121),Z190,Z190⟩,⟨Z1019,Z3897,Z1019,Z1019⟩,Z1620,Z2358⟩,⟨⟨Z474,Z3276,Z474,Z474⟩,⟨Z1178,Z3968,Z1178,Z1178⟩,Z1798,Z2462⟩,⟨⟨(R u6 Z642 6),Z3433,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1380,Z4036,Z1380,Z1380⟩,(R u7 Z1962 7),Z2663⟩,⟨⟨(R u65 Z835 65),Z3721,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1516,Z4115,Z1516,Z1516⟩,(R (R Z2219 u105 105) u123 123),(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3101 u122 122) u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z3916,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1644 1),Z2378⟩,⟨⟨Z516,Z3299,Z516,Z516⟩,⟨Z1210,Z3986,Z1210,Z1210⟩,Z1830,(R u121 Z2525 121)⟩,⟨⟨Z682,Z3514,Z682,Z682⟩,⟨Z1409,Z4067,Z1409,Z1409⟩,(R u71 Z2003 71),(R Z2695 u114 114)⟩,⟨⟨Z913,Z3776,Z913,Z913⟩,⟨Z1540,Z4131,Z1540,Z1540⟩,Z2235,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z957,Z3830,Z957,Z957⟩,⟨Z1575,(R Z4151 u114 114),Z1575,Z1575⟩,Z2263⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3231,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z3936,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1742 u114 114),Z2416⟩,⟨⟨Z561,Z3324,Z561,Z561⟩,⟨(R u90 Z1307 90),Z4006,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1886,Z2626⟩,⟨⟨Z739,Z3603,Z739,Z739⟩,⟨(R (R Z1454 u25 25) u61 61),Z4087,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2062,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z992,Z3876,Z992,Z992⟩,⟨Z1607,Z4167,Z1607,Z1607⟩,(R Z2326 u125 125)⟩,⟨⟨(R Z446 u26 26),Z3264,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u71 Z1150 71),Z3956,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1774,Z2438⟩,⟨⟨Z613,Z3378,Z613,Z613⟩,⟨Z1351,(R Z4023 u45 45),Z1351,Z1351⟩,(R u70 Z1935 70),Z2651⟩,⟨⟨Z790,Z3658,Z790,Z790⟩,⟨Z1484,Z4103,Z1484,Z1484⟩,Z2177,Z2781⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u58 (R u57 Z2949 57) 58),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z3902,Z1032,Z1032⟩,Z1626,Z2362⟩,⟨⟨Z484,Z3280,Z484,Z484⟩,⟨Z1187,Z3972,Z1187,Z1187⟩,Z1803,Z2466⟩,⟨⟨(R u6 Z651 6),Z3439,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1384,Z4040,Z1384,Z1384⟩,(R u7 Z1973 7),Z2667⟩,⟨⟨Z858,Z3746,Z858,Z858⟩,⟨(R u90 Z1520 90),Z4119,(R u90 Z1520 90),(R u90 Z1520 90)⟩,Z2223,Z2810⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3158,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z3920,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨Z524,Z3303,Z524,Z524⟩,⟨Z1215,Z3990,Z1215,Z1215⟩,Z1835,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z695 7),Z3524,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u90 Z1413 90),Z4071,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2016,Z2700⟩,⟨⟨Z926,Z3786,Z926,Z926⟩,⟨Z1547,(R Z4135 u45 45),Z1547,Z1547⟩,Z2240,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2881,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z975,Z3858,Z975,Z975⟩,⟨Z1581,Z4155,Z1581,Z1581⟩,Z2267⟩,⟨⟨(R u1 Z379 1),(R Z3235 u61 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z3942,Z1110,Z1110⟩,Z1746,Z2421⟩,⟨⟨Z568,Z3333,Z568,Z568⟩,⟨(R (R u90 Z1318 90) u122 122),Z4010,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z1895,Z2633⟩,⟨⟨Z755,Z3616,Z755,Z755⟩,⟨Z1460,Z4091,Z1460,Z1460⟩,(R Z2139 u41 41),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z141,Z2902,Z141,Z141⟩,⟨Z998,Z3880,Z998,Z998⟩,Z1611,Z2340⟩,⟨⟨(R u90 Z453 90),Z3268,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u71 Z1156 71),Z3960,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1780,Z2450⟩,⟨⟨Z622,Z3385,Z622,Z622⟩,⟨Z1360,Z4027,Z1360,Z1360⟩,(R u70 Z1944 70),Z2655⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3668,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1507 u26 26),Z4107,(R Z1507 u26 26),(R Z1507 u26 26)⟩,(R (R Z2194 u41 41) u59 59),Z2788⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3052,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z3906,Z1039,Z1039⟩,Z1633,Z2367⟩,⟨⟨Z501,Z3284,Z501,Z501⟩,⟨Z1193,Z3976,Z1193,Z1193⟩,Z1821,Z2474⟩,⟨⟨(R u70 Z667 70),Z3446,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1394,Z4044,Z1394,Z1394⟩,(R u71 Z1988 71),Z2681⟩,⟨⟨(R u90 Z876 90),Z3758,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨(R u90 Z1526 90),(R Z4123 u45 45),(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2227,Z2815⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3178,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z3924,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1685 65),Z2392⟩,⟨⟨Z533,Z3307,Z533,Z533⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3994,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1842,(R u58 Z2561 58)⟩,⟨⟨(R u7 Z706 7),Z3547,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u90 Z1417 90),Z4075,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2025,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z933,Z3792,Z933,Z933⟩,⟨Z1561,(R Z4139 u45 45),Z1561,Z1561⟩,Z2250,Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2853,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z945,Z3809,Z945,Z945⟩,⟨Z1566,Z4144,Z1566,Z1566⟩,Z2255⟩,⟨⟨Z315,Z3204,Z315,Z315⟩,⟨(R u70 Z1086 70),Z3929,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,Z2409⟩,⟨⟨Z551,Z3315,Z551,Z551⟩,⟨(R u121 Z1261 121),Z3999,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1850,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3577,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1426,Z4080,Z1426,Z1426⟩,Z2042,Z2732⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2886,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z981,Z3863,Z981,Z981⟩,⟨Z1586,Z4160,Z1586,Z1586⟩,Z2275⟩,⟨⟨(R u65 Z405 65),Z3247,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z3949,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1757,Z2429⟩,⟨⟨Z578,Z3351,Z578,Z578⟩,⟨Z1330,Z4015,Z1330,Z1330⟩,(R u6 Z1909 6),(R Z2644 u123 123)⟩,⟨⟨Z775,Z3632,Z775,Z775⟩,⟨(R Z1476 u125 125),Z4096,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2164 u105 105) u122 122),Z2757⟩⟩,⟨⟨⟨Z187,Z2909,Z187,Z187⟩,⟨Z1004,Z3885,Z1004,Z1004⟩,Z1617,(R Z2354 u45 45)⟩,⟨⟨(R u90 Z463 90),Z3273,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨Z1172,(R Z3965 u114 114),Z1172,Z1172⟩,Z1794,Z2459⟩,⟨⟨(R Z632 u69 69),Z3415,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1373 u123 123),Z4033,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1951 70),Z2660⟩,⟨⟨(R u65 Z830 65),Z3710,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u90 Z1512 90),Z4112,(R u90 Z1512 90),(R u90 Z1512 90)⟩,Z2205,(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3098,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z3913,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,Z2374⟩,⟨⟨Z510,Z3295,Z510,Z510⟩,⟨Z1202,Z3981,Z1202,Z1202⟩,Z1827,Z2485⟩,⟨⟨(R u70 Z676 70),Z3509,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u90 Z1405 90),Z4064,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u71 Z1999 71),Z2692⟩,⟨⟨Z903,Z3763,Z903,Z903⟩,⟨Z1537,Z4128,Z1537,Z1537⟩,Z2232,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2857,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,Z3827,Z950,Z950⟩,⟨Z1571,(R Z4148 u114 114),Z1571,Z1571⟩,Z2260⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z3933,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,Z2413⟩,⟨⟨Z555,Z3319,Z555,Z555⟩,⟨(R u90 Z1300 90),Z4003,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R (R Z1876 u5 5) u45 45),Z2621⟩,⟨⟨(R u71 Z730 71),Z3591,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4084,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2059,Z2739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2892,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,Z3873,Z987,Z987⟩,⟨Z1599,Z4164,Z1599,Z1599⟩,Z2317⟩,⟨⟨Z421,(R (R Z3260 u123 123) u125 125),Z421,Z421⟩,⟨(R u71 Z1144 71),Z3953,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1769,Z2433⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3373,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4020,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1920 6),Z2648⟩,⟨⟨Z786,Z3653,Z786,Z786⟩,⟨(R Z1480 u125 125),Z4100,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2168 u105 105) u122 122),Z2765⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z3898,Z1022,Z1022⟩,Z1622,Z2359⟩,⟨⟨Z477,Z3277,Z477,Z477⟩,⟨Z1181,Z3969,Z1181,Z1181⟩,Z1799,Z2463⟩,⟨⟨(R u6 Z647 6),Z3434,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1381,Z4037,Z1381,Z1381⟩,(R u7 Z1965 7),Z2664⟩,⟨⟨(R u65 Z837 65),Z3722,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1517,(R Z4116 u114 114),Z1517,Z1517⟩,(R (R Z2220 u105 105) u123 123),Z2806⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3102 u122 122) u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),Z3917,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),Z2379⟩,⟨⟨Z519,Z3300,Z519,Z519⟩,⟨Z1212,Z3987,Z1212,Z1212⟩,Z1831,(R u121 Z2528 121)⟩,⟨⟨Z686,Z3515,Z686,Z686⟩,⟨Z1410,(R Z4068 u45 45),Z1410,Z1410⟩,(R u71 Z2004 71),(R Z2696 u114 114)⟩,⟨⟨Z916,Z3778,Z916,Z916⟩,⟨Z1541,(R Z4132 u45 45),Z1541,Z1541⟩,Z2236,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,Z3831,Z970,Z970⟩,⟨Z1576,(R Z4152 u114 114),Z1576,Z1576⟩,Z2264⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3232 u59 59) u61 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z3937,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1743 u114 114),Z2418⟩,⟨⟨Z563,Z3327,Z563,Z563⟩,⟨(R u90 Z1309 90),Z4007,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1889,Z2627⟩,⟨⟨Z745,Z3613,Z745,Z745⟩,⟨Z1456,Z4088,Z1456,Z1456⟩,Z2063,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z993,Z3877,Z993,Z993⟩,Z1608,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z447 u26 26),Z3265,(R Z447 u26 26),(R Z447 u26 26)⟩,⟨(R u71 Z1152 71),Z3957,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1775,Z2439⟩,⟨⟨Z616,Z3380,Z616,Z616⟩,⟨Z1353,Z4024,Z1353,Z1353⟩,(R u70 Z1938 70),Z2652⟩,⟨⟨Z791,Z3660,Z791,Z791⟩,⟨Z1485,(R Z4104 u45 45),Z1485,Z1485⟩,Z2188,Z2782⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u58 (R u57 Z2951 57) 58),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z3903,Z1034,Z1034⟩,Z1628,Z2363⟩,⟨⟨Z490,Z3281,Z490,Z490⟩,⟨Z1189,Z3973,Z1189,Z1189⟩,Z1806,Z2467⟩,⟨⟨(R u6 Z653 6),Z3441,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1385,(R Z4041 u114 114),Z1385,Z1385⟩,(R u7 Z1976 7),Z2678⟩,⟨⟨(R Z866 u26 26),Z3749,(R Z866 u26 26),(R Z866 u26 26)⟩,⟨Z1522,Z4120,Z1522,Z1522⟩,Z2224,Z2811⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u58 Z3169 58),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),(R Z3921 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1676 65),Z2388⟩,⟨⟨Z525,Z3304,Z525,Z525⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3991,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1837,(R Z2537 u114 114)⟩,⟨⟨(R u7 Z697 7),Z3525,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u90 Z1414 90),Z4072,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2019,Z2704⟩,⟨⟨Z928,Z3787,Z928,Z928⟩,⟨Z1549,(R Z4136 u45 45),Z1549,Z1549⟩,Z2241,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2882,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z976,Z3859,Z976,Z976⟩,⟨Z1582,Z4156,Z1582,Z1582⟩,Z2268⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z3236 u59 59),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1113 7),Z3943,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,Z2422⟩,⟨⟨Z574,Z3335,Z574,Z574⟩,⟨(R (R u90 Z1319 90) u122 122),Z4011,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R Z1900 u69 69),Z2636⟩,⟨⟨Z758,Z3617,Z758,Z758⟩,⟨Z1462,Z4092,Z1462,Z1462⟩,Z2154,Z2753⟩⟩,⟨⟨⟨Z161,Z2903,Z161,Z161⟩,⟨Z999,Z3881,Z999,Z999⟩,Z1612,Z2341⟩,⟨⟨Z454,Z3269,Z454,Z454⟩,⟨Z1158,(R Z3961 u45 45),Z1158,Z1158⟩,Z1783,Z2455⟩,⟨⟨Z625,Z3386,Z625,Z625⟩,⟨Z1365,Z4028,Z1365,Z1365⟩,(R u70 Z1946 70),Z2656⟩,⟨⟨(R u65 Z821 65),Z3670,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u90 Z1508 90),Z4108,(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R Z2195 u59 59),Z2793⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3077 u59 59),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,Z3909,Z1041,Z1041⟩,Z1634,Z2368⟩,⟨⟨Z503,Z3291,Z503,Z503⟩,⟨Z1194,Z3977,Z1194,Z1194⟩,Z1823,Z2477⟩,⟨⟨(R u70 Z668 70),Z3483,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1395,Z4045,Z1395,Z1395⟩,(R u71 Z1991 71),Z2682⟩,⟨⟨(R u90 Z882 90),Z3759,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1531,Z4124,Z1531,Z1531⟩,Z2228,Z2817⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3182 u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),(R Z3925 u114 114),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1687 u105 105),Z2399⟩,⟨⟨Z534,Z3308,Z534,Z534⟩,⟨(R u121 Z1255 121),Z3995,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1846,(R Z2564 u49 49)⟩,⟨⟨(R u71 Z714 71),Z3550,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1418,Z4076,Z1418,Z1418⟩,Z2028,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z935,Z3801,Z935,Z935⟩,⟨Z1562,(R Z4140 u114 114),Z1562,Z1562⟩,Z2251,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z947,Z3817,Z947,Z947⟩,⟨Z1567,Z4145,Z1567,Z1567⟩,Z2257⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z3930,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1718,Z2410⟩,⟨⟨Z552,Z3316,Z552,Z552⟩,⟨(R u90 Z1296 90),Z4000,(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1851,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3578,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1428,(R Z4081 u45 45),Z1428,Z1428⟩,Z2048,Z2733⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2887,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z984,Z3864,Z984,Z984⟩,⟨Z1587,Z4161,Z1587,Z1587⟩,Z2304⟩,⟨⟨(R u65 Z408 65),Z3257,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z3950,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,Z2430⟩,⟨⟨Z579,Z3353,Z579,Z579⟩,⟨Z1339,Z4017,Z1339,Z1339⟩,(R u6 Z1912 6),(R Z2645 u123 123)⟩,⟨⟨Z777,Z3641,Z777,Z777⟩,⟨(R Z1477 u125 125),Z4097,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2165 u105 105),Z2758⟩⟩,⟨⟨⟨Z188,Z2910,Z188,Z188⟩,⟨Z1009,Z3886,Z1009,Z1009⟩,Z1618,Z2356⟩,⟨⟨(R u90 Z466 90),Z3274,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨Z1174,(R Z3966 u114 114),Z1174,Z1174⟩,Z1795,Z2460⟩,⟨⟨Z633,Z3425,Z633,Z633⟩,⟨(R Z1374 u123 123),Z4034,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1952,Z2661⟩,⟨⟨(R u65 Z832 65),Z3716,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u90 Z1513 90),Z4113,(R u90 Z1513 90),(R u90 Z1513 90)⟩,Z2214,Z2803⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3099 u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z3914,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,Z2376⟩,⟨⟨Z512,Z3296,Z512,Z512⟩,⟨Z1204,Z3982,Z1204,Z1204⟩,Z1828,Z2486⟩,⟨⟨(R u70 Z677 70),Z3510,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1406,Z4065,Z1406,Z1406⟩,(R u71 Z2000 71),Z2693⟩,⟨⟨Z905,Z3764,Z905,Z905⟩,⟨Z1538,Z4129,Z1538,Z1538⟩,Z2233,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z3828,Z951,Z951⟩,⟨Z1572,(R Z4149 u114 114),Z1572,Z1572⟩,Z2261⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3210 u122 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z3934,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1730,Z2414⟩,⟨⟨Z556,Z3320,Z556,Z556⟩,⟨(R u90 Z1301 90),Z4004,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1880,Z2623⟩,⟨⟨(R u71 Z732 71),Z3596,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4085,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2060,Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2893,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z3874,Z989,Z989⟩,⟨Z1601,Z4165,Z1601,Z1601⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z425,(R Z3262 u123 123),Z425,Z425⟩,⟨(R u71 Z1146 71),Z3954,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1772,Z2434⟩,⟨⟨Z610,Z3375,Z610,Z610⟩,⟨(R Z1347 u59 59),Z4021,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1921 6),Z2649⟩,⟨⟨Z787,Z3654,Z787,Z787⟩,⟨Z1481,Z4101,Z1481,Z1481⟩,(R Z2169 u122 122),Z2766⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u58 (R u57 Z2947 57) 58),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),Z3900,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1623,Z2360⟩,⟨⟨Z480,Z3278,Z480,Z480⟩,⟨Z1184,Z3970,Z1184,Z1184⟩,Z1800,Z2464⟩,⟨⟨(R u6 Z648 6),Z3436,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1382,Z4038,Z1382,Z1382⟩,(R u7 Z1968 7),Z2665⟩,⟨⟨Z840,Z3724,Z840,Z840⟩,⟨(R u90 Z1518 90),Z4117,(R u90 Z1518 90),(R u90 Z1518 90)⟩,(R Z2221 u123 123),Z2807⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3103 u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z3918,Z1057,Z1057⟩,(R u1 Z1653 1),Z2381⟩,⟨⟨Z521,Z3301,Z521,Z521⟩,⟨Z1213,Z3988,Z1213,Z1213⟩,Z1833,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z688 7),Z3519,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1411,Z4069,Z1411,Z1411⟩,Z2005,(R Z2697 u114 114)⟩,⟨⟨Z919,Z3782,Z919,Z919⟩,⟨Z1543,(R (R Z4133 u45 45) u114 114),Z1543,Z1543⟩,Z2238,Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z3832,Z973,Z973⟩,⟨Z1578,Z4153,Z1578,Z1578⟩,Z2265⟩,⟨⟨Z368,(R (R Z3233 u59 59) u61 61),Z368,Z368⟩,⟨(R u70 Z1103 70),Z3938,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1744 u114 114),Z2419⟩,⟨⟨Z565,Z3328,Z565,Z565⟩,⟨(R u90 Z1312 90),Z4008,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1890,Z2630⟩,⟨⟨Z746,Z3614,Z746,Z746⟩,⟨Z1457,Z4089,Z1457,Z1457⟩,Z2117,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2899,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z995,Z3878,Z995,Z995⟩,Z1609,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u90 Z450 90),Z3266,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u71 Z1153 71),Z3958,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1777,Z2444⟩,⟨⟨Z618,Z3382,Z618,Z618⟩,⟨Z1354,(R Z4025 u114 114),Z1354,Z1354⟩,(R u70 Z1940 70),Z2653⟩,⟨⟨(R u1 Z798 1),Z3661,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1496,Z4105,Z1496,Z1496⟩,(R (R Z2191 u41 41) u59 59),Z2783⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u58 (R u57 Z2952 57) 58),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z3904,Z1035,Z1035⟩,Z1629,Z2365⟩,⟨⟨Z493,Z3282,Z493,Z493⟩,⟨Z1190,Z3974,Z1190,Z1190⟩,Z1809,Z2469⟩,⟨⟨(R u70 Z661 70),Z3443,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1392,Z4042,Z1392,Z1392⟩,(R u7 Z1977 7),Z2679⟩,⟨⟨Z872,Z3754,Z872,Z872⟩,⟨Z1523,Z4121,Z1523,Z1523⟩,Z2225,Z2813⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u58 Z3175 58),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),(R Z3922 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z526,Z3305,Z526,Z526⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3992,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1839,(R u58 Z2559 58)⟩,⟨⟨(R u7 Z703 7),Z3531,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u90 Z1415 90),Z4073,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2022,Z2716⟩,⟨⟨Z929,Z3789,Z929,Z929⟩,⟨Z1552,(R Z4137 u45 45),Z1552,Z1552⟩,Z2242,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2883,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z977,Z3860,Z977,Z977⟩,⟨Z1583,Z4157,Z1583,Z1583⟩,Z2269⟩,⟨⟨(R u65 Z396 65),(R (R Z3237 u59 59) u61 61),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z3944,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1751,Z2424⟩,⟨⟨Z575,Z3337,Z575,Z575⟩,⟨(R (R u90 Z1320 90) u122 122),Z4012,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R Z1901 u69 69),Z2639⟩,⟨⟨Z768,Z3618,Z768,Z768⟩,⟨Z1466,(R Z4093 u45 45),Z1466,Z1466⟩,Z2156,Z2754⟩⟩,⟨⟨⟨Z162,Z2906,Z162,Z162⟩,⟨Z1001,Z3882,Z1001,Z1001⟩,Z1613,Z2342⟩,⟨⟨(R u90 Z457 90),Z3270,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨Z1163,(R Z3962 u45 45),Z1163,Z1163⟩,Z1784,Z2456⟩,⟨⟨(R Z627 u69 69),Z3388,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1370 u123 123),Z4029,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1947 70),Z2657⟩,⟨⟨(R u65 Z824 65),Z3690,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1509,Z4109,Z1509,Z1509⟩,(R (R Z2196 u41 41) u59 59),Z2794⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3095,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,Z3910,Z1043,Z1043⟩,Z1635,Z2369⟩,⟨⟨Z504,Z3292,Z504,Z504⟩,⟨Z1196,Z3978,Z1196,Z1196⟩,Z1824,Z2482⟩,⟨⟨(R u70 Z670 70),Z3491,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u90 Z1402 90),Z4046,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z1993 71),Z2683⟩,⟨⟨(R Z894 u114 114),Z3760,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1534,(R Z4125 u114 114),Z1534,Z1534⟩,Z2229,Z2818⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3198,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),(R Z3926 u114 114),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,Z2401⟩,⟨⟨Z537,Z3309,Z537,Z537⟩,⟨(R u121 Z1257 121),Z3996,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1847,Z2594⟩,⟨⟨(R u71 Z717 71),Z3572,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1419,Z4077,Z1419,Z1419⟩,Z2034,Z2727⟩,⟨⟨Z937,Z3803,Z937,Z937⟩,⟨Z1563,Z4141,Z1563,Z1563⟩,Z2252,Z2847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
