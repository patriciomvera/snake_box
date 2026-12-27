import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1848421 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13422878792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488486564) (lf 14027448519) (lf 132507057873101)) (node (node (lf 117108257235091) (lf 1015860) (lf 117108257235091) (lf 117108257235091)) (lf 35737953558553) (lf 53332287332425) (lf 991285)) (node (node (lf 12684861595) (lf 136353804124246) (lf 12684861595) (lf 12684861595)) (lf 105015911309487) (lf 52232909938719) (lf 1157561459784024256)) (node (lf 1026915284114751620) (lf 56630687899719) (lf 1892455) (lf 3440987))) (node (node (node (lf 1351813) (lf 15033573472) (lf 1351813) (lf 1351813)) (lf 8781505959783715651750) (lf 8265082710607389065360) (lf 140203907735787)) (node (node (lf 118209782161559) (lf 117660227125306) (lf 118209782161559) (lf 118209782161559)) (lf 136901614182553) (lf 119311307448473) (lf 136904768684216)) (node (node (lf 12819095707) (lf 126459138850916) (lf 12819095707) (lf 12819095707)) (lf 96718788228421268288241712) (lf 140202699579551) (lf 3211535)) (node (lf 100617059360931) (lf 8486466157489772093574) (lf 1908841) (lf 3408241))) (node (node (node (lf 1679517) (lf 131951596797976) (lf 1679517) (lf 1679517)) (lf 8855234388183685070992) (lf 121510330785989) (lf 9372026984762366017710)) (node (node (lf 119307280507029) (lf 126456722931776) (lf 119307280507029) (lf 119307280507029)) (lf 855787295844221082) (lf 122610245066955) (lf 140754602934462)) (node (node (lf 123705863938201) (lf 16107143280) (lf 123705863938201) (lf 123705863938201)) (lf 9445602264933595545760) (lf 141302345474257) (lf 3309873)) (node (lf 128104447402121) (lf 128106595131529) (lf 136905372803303) (lf 3383707))) (node (node (node (lf 1187977) (lf 136350717116456) (lf 1187977) (lf 1187977)) (lf 1396149973036613654) (lf 122610110881991) (lf 141303419347177)) (node (node (lf 10404368998033204142098) (lf 139651399532616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564735) (lf 123709890978005) (lf 70926889525345)) (node (lf 15235080355) (lf 125907571876035) (lf 15772442819) (lf 3547567)) (node (lf 837765199746654370) (lf 5436448843) (lf 131407546245291) (lf 15033475168)))) (node (node (node (node (lf 1204359) (lf 15301927012) (lf 1204359) (lf 1204359)) (lf 3154468903) (lf 14966972619) (lf 132507057823949)) (node (node (lf 954846693886673028) (lf 109963377180726) (lf 954846693886673028) (lf 954846693886673028)) (lf 35737953542169) (lf 123709622509781) (lf 827477)) (node (node (lf 14832378013) (lf 125358956118106) (lf 14832378013) (lf 14832378013)) (lf 140200551866527) (lf 123710025195679) (lf 3219847)) (node (lf 56628003282983) (lf 118210990497987) (lf 1612345848116068390) (lf 3408225))) (node (node (node (lf 581639) (lf 10200973336) (lf 581639) (lf 581639)) (lf 62126769446957) (lf 14430150867) (lf 132507192058063)) (node (node (lf 118209782210711) (lf 126456320278586) (lf 118209782210711) (lf 118209782210711)) (lf 1414164371881811994) (lf 136903761928345) (lf 2089087)) (node (node (lf 14966841503) (lf 15301836900) (lf 14966841503) (lf 14966841503)) (lf 106115691421857) (lf 9371954918371161129118) (lf 3473689)) (node (lf 6715398561535624495238) (lf 99135754527527676485877828) (lf 66528037642343) (lf 3506545))) (node (node (node (lf 1302673) (lf 100066832859176) (lf 1302673) (lf 1302673)) (lf 12282388643) (lf 119311307415701) (lf 1974385)) (node (node (lf 88520954912905) (lf 12885917760) (lf 88520954912905) (lf 88520954912905)) (lf 1548349) (lf 999920078253867162) (lf 70927023841401)) (node (node (lf 8264866511433774596240) (lf 17046683772) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4765294659) (lf 8302034753247350751392) (lf 3424567)) (node (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 128108608430249) (lf 3506559))) (node (node (node (lf 1812127763) (lf 12482723892) (lf 1812127763) (lf 1812127763)) (lf 105015642742935) (lf 972895731106496662) (lf 9445818464107210014896)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956063) (lf 121510733455517) (lf 70926621089857)) (node (lf 1351717) (lf 125908377215173) (lf 59930162274341) (lf 3457353)) (node (lf 3020251173) (lf 14832738507) (lf 131407411765419) (lf 16107217008)))) (node (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 16040845519) (lf 1080994218401956012)) (node (node (lf 47830433718291) (lf 125356540198966) (lf 47830433718291) (lf 47830433718291)) (lf 35737953443865) (lf 136904298930391) (lf 13872528070709319761976)) (node (node (lf 8117414157133615939732) (lf 139652607492186) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9371810785588751548590) (lf 140202833862863) (lf 3514795)) (node (lf 56628540203047) (lf 127008023060679) (lf 131407277777063) (lf 3514795))) (node (node (node (lf 1630343) (lf 109961363914776) (lf 1630343) (lf 1630343)) (lf 97318524526761) (lf 14698602707) (lf 140203773485287)) (node (node (lf 7896026205551422750854) (lf 12483264570) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399648939) (lf 52232909840411) (lf 14093889002892771967038)) (node (node (lf 53330676293663) (lf 136354877866086) (lf 53330676293663) (lf 53330676293663)) (lf 106115691323553) (lf 106390194929471084095537232) (lf 3440927)) (node (lf 1384489) (lf 114912455614661) (lf 62129454227529) (lf 3449251))) (node (node (node (lf 1433759) (lf 116559507521576) (lf 1433759) (lf 1433759)) (lf 837769598262853778) (lf 972894631594852500) (lf 111225898279995991730552880)) (node (node (lf 7969714099905612644488) (lf 119860189937736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311925) (lf 1810525) (lf 70927023808625)) (node (lf 2617548835) (lf 13624729795) (lf 9445746396616225063072) (lf 3391803)) (node (lf 129204361732267) (lf 129206375243971) (lf 136904835899593) (lf 425989))) (node (node (node (lf 10403111059) (lf 14362001460) (lf 10403111059) (lf 10403111059)) (lf 855785096552431766) (lf 53332287348821) (lf 9445818463007429755056)) (node (node (lf 120407194820755) (lf 14228095060) (lf 120407194820755) (lf 120407194820755)) (lf 106115691405487) (lf 1008927826794610844) (lf 141304358969537)) (node (lf 55528894308389) (lf 8412670170696942895236) (lf 130307766132901) (lf 3359063)) (node (lf 12684992683) (lf 15906513101) (lf 1071986469458493610) (lf 17046741118)))) (node (node (node (node (lf 172037) (lf 10201735192) (lf 172037) (lf 172037)) (lf 16040452267) (lf 62128917192777) (lf 62129856897103)) (node (node (lf 47832446984211) (lf 12214829110) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 123709622493385) (lf 136904835801273)) (node (node (lf 10805829783) (lf 131956428636256) (lf 10805829783) (lf 10805829783)) (lf 9371806279240076607646) (lf 122610245099679) (lf 3178765)) (node (lf 127004935774371) (lf 127008023109831) (lf 1071984270166999206) (lf 3457383))) (node (node (node (lf 7379382255801213173892) (lf 123155503644696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607919) (lf 14698569875) (lf 140203773485231)) (node (node (lf 84628054252196339615170568) (lf 117660629778496) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015911276699) (lf 122610379350227) (lf 141304358756543)) (node (node (lf 106113677910173) (lf 16644915320) (lf 106113677910173) (lf 106113677910173)) (lf 141300197695649) (lf 106390194929469984315408416) (lf 3424553)) (node (lf 89464347826477860678582280) (lf 119311039013061) (lf 132506789404901) (lf 3391869))) (node (node (node (lf 139273) (lf 125355600674856) (lf 139273) (lf 139273)) (lf 1396149973103861798) (lf 1540282755513507910) (lf 132507192107217)) (node (node (lf 1269787) (lf 15705112648) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 53332555816989) (lf 70927023611969)) (node (lf 12013838499) (lf 1613893) (lf 15369789603) (lf 3440961)) (node (lf 102816082649251) (lf 129207314800843) (lf 136905372803241) (lf 12885991488))) (node (node (node (lf 14161240211) (lf 15435874356) (lf 14161240211) (lf 14161240211)) (lf 31339772813353) (lf 53332287348809) (lf 15168323762)) (node (node (lf 981871590655615122) (lf 125358687682646) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691372703) (lf 69825498701911) (lf 141303956250817)) (node (lf 125905692565667) (lf 47833655337027) (lf 1062977070778040484) (lf 3490135)) (node (lf 15906250925) (lf 1695823) (lf 68727060930661) (lf 1105972))))) (node (node (node (node (node (lf 1204357) (lf 14228185172) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 14966989007) (lf 132507057873069)) (node (node (lf 117108525670547) (lf 17046683700) (lf 117108525670547) (lf 117108525670547)) (lf 31339772715033) (lf 66526963769429) (lf 1024101)) (node (node (lf 14832345243) (lf 14362312790) (lf 14832345243) (lf 14832345243)) (lf 105015911309471) (lf 123710025195735) (lf 3162371)) (node (lf 1368103) (lf 56630687883331) (lf 61029808136231) (lf 3490139))) (node (node (node (lf 1613957) (lf 1015825) (lf 1613957) (lf 1613957)) (lf 1450033) (lf 8855378520966094717072) (lf 132507192090831)) (node (node (lf 100615985488019) (lf 119859250413626) (lf 100615985488019) (lf 100615985488019)) (lf 864792845495894168) (lf 136903762026649) (lf 1153058409375531192)) (node (node (lf 14966579355) (lf 15705342052) (lf 14966579355) (lf 14966579355)) (lf 96718788228421268288241696) (lf 9371954918371161194702) (lf 3293455)) (node (lf 127005338427555) (lf 8486466157489704943750) (lf 62129454243941) (lf 3441009))) (node (node (node (lf 1679533) (lf 10201563160) (lf 1679533) (lf 1679533)) (lf 8855301943827497320592) (lf 121510330785941) (lf 8855513644349823500462)) (node (node (lf 101715631349911) (lf 15705047104) (lf 101715631349911) (lf 101715631349911)) (lf 855787295844155546) (lf 122610245001371) (lf 1153061708313116862)) (node (node (lf 123708011454621) (lf 139654083887216) (lf 123708011454621) (lf 123708011454621)) (lf 9445602264933595480224) (lf 141302345474209) (lf 3391797)) (node (lf 101716168319113) (lf 8560262142083443769540) (lf 132506789404841) (lf 3408255))) (node (node (node (lf 1319057) (lf 11275305000) (lf 1319057) (lf 1319057)) (lf 105015777091763) (lf 122609976533143) (lf 132507057856689)) (node (node (lf 87421711769747) (lf 117661971955796) (lf 87421711769747) (lf 87421711769747)) (lf 35738356244535) (lf 123709890977997) (lf 70926889525313)) (node (lf 12013887651) (lf 117111747289283) (lf 15772442787) (lf 3342663)) (node (lf 1053937981860438178) (lf 6241787981) (lf 130307900137643) (lf 15301910628)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 16040714443) (lf 132507057823917)) (node (node (lf 954848892909928580) (lf 117659958689846) (lf 954848892909928580) (lf 954848892909928580)) (lf 66524816023605) (lf 119311441764553) (lf 827445)) (node (node (lf 12684861589) (lf 126458467762266) (lf 12684861589) (lf 12684861589)) (lf 140200551833775) (lf 123710025162959) (lf 3326211)) (node (lf 56628540153895) (lf 127007083520195) (lf 13208364209916567142438) (lf 3440993))) (node (node (node (lf 1122439) (lf 100065759117336) (lf 1122439) (lf 1122439)) (lf 62126769446953) (lf 14698586323) (lf 132507192058031)) (node (node (lf 6715326495144419672198) (lf 15704997946) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1414164371814563866) (lf 8265118743802991411352) (lf 1720445434923434078)) (node (node (lf 8191210140627843104918) (lf 139653278580836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691389105) (lf 9371954918370892693662) (lf 3490073)) (node (lf 8486285992611741450374) (lf 99135754527523827993837576) (lf 62129454243913) (lf 3252619))) (node (node (node (lf 1302663) (lf 102265856147496) (lf 1302663) (lf 1302663)) (lf 12282388627) (lf 121510330671253) (lf 111225898279995991999184976)) (node (node (lf 101715631349909) (lf 139650862661696) (lf 101715631349909) (lf 101715631349909)) (lf 35738222026805) (lf 999920078253801626) (lf 70927023841393)) (node (lf 8265006124671624773776) (lf 13356277955) (lf 9445746397716005191840) (lf 3473719)) (node (lf 8560118009301034123400) (lf 1663051) (lf 136905372803301) (lf 3539327))) (node (node (node (lf 10134659219) (lf 12885426228) (lf 10134659219) (lf 10134659219)) (lf 855785096552530086) (lf 999917878962077846) (lf 8892402629997261095088)) (node (node (lf 120407060603027) (lf 126458065109076) (lf 120407060603027) (lf 120407060603027)) (lf 34638576148511) (lf 123709890928845) (lf 70926084087873)) (node (lf 29139809902627) (lf 125908377247941) (lf 128108474425541) (lf 3490121)) (node (lf 3288703013) (lf 15906480331) (lf 129207851638955) (lf 16644087928)))) (node (node (node (node (lf 1597603) (lf 1015815) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 8781650092566125297862) (lf 1080994217999302828)) (node (node (lf 30238650343447) (lf 126456051843126) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023593) (lf 136903762043081) (lf 141303956185305)) (node (node (lf 2080595991) (lf 125359358771296) (lf 2080595991) (lf 2080595991)) (lf 9371810785588751548574) (lf 140202833862815) (lf 3547567)) (node (lf 88859811084653856798556166) (lf 118211393151171) (lf 128108608413863) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 116558433779736) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783085) (lf 14430134467) (lf 131407411994831)) (node (node (lf 1253401) (lf 139650460008506) (lf 1253401) (lf 1253401)) (lf 103916399648923) (lf 1558297154291458122) (lf 1720444884026638398)) (node (node (lf 53328528777241) (lf 15436054630) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744801) (lf 106390194929471084095537184) (lf 3178789)) (node (lf 57727649128485) (lf 128106595147973) (lf 62129454227497) (lf 3473785))) (node (node (node (lf 1695903) (lf 117659019165736) (lf 1695903) (lf 1695903)) (lf 11363464596172608667668) (lf 990909030104334484) (lf 111225898279994892218925104)) (node (node (lf 7969822186296669536392) (lf 123158724870216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311917) (lf 53332555817045) (lf 70927023808609)) (node (lf 2886000675) (lf 14161600707) (lf 15504023779) (lf 3350935)) (node (lf 102815948431523) (lf 129207314784459) (lf 136904835899561) (lf 1089588))) (node (node (node (lf 12013723795) (lf 14630469684) (lf 12013723795) (lf 12013723795)) (lf 855784546461073558) (lf 48934106603593) (lf 1859795)) (node (node (lf 120409073901723) (lf 139652204838996) (lf 120409073901723) (lf 120409073901723)) (lf 106115691405471) (lf 1826911) (lf 141304358904001)) (node (lf 88255274378863047984037892) (lf 8412670172895966150788) (lf 128108474179749) (lf 3408215)) (node (lf 15906218155) (lf 14832738501) (lf 1062978719843958954) (lf 10201653272)))) (node (node (node (node (lf 303109) (lf 426001) (lf 303109) (lf 303109)) (lf 12819226791) (lf 101553901283135817486237712) (lf 62129856897071)) (node (node (lf 100615582834835) (lf 139650191573046) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297241) (lf 136904298930389) (lf 140754200363224)) (node (node (lf 12819112095) (lf 136354475212896) (lf 12819112095) (lf 12819112095)) (lf 1581121) (lf 140202699612367) (lf 3195149)) (node (lf 100617059377319) (lf 7896134315035445444742) (lf 1044962122311188646) (lf 3506535))) (node (node (node (lf 7379454313395251101828) (lf 125354526933016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751766697) (lf 1744981) (lf 140203773452495)) (node (node (lf 84628054252200188107210760) (lf 119859653066816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015911211163) (lf 122610379350219) (lf 140203773386943)) (node (node (lf 106113677910169) (lf 1917052) (lf 106113677910169) (lf 106113677910169)) (lf 141300197630113) (lf 123710025212121) (lf 3457321)) (node (lf 89464347826477860678565896) (lf 128107132035269) (lf 136904835916005) (lf 3416479))) (node (node (node (lf 270353) (lf 126455112319016) (lf 270353) (lf 270353)) (lf 1396149973103861782) (lf 1540282755513507862) (lf 132507192107185)) (node (node (lf 50031738724379) (lf 131954818023496) (lf 50031738724379) (lf 50031738724379)) (lf 105565801365676) (lf 68725718605909) (lf 70926889590897)) (node (lf 15235063971) (lf 55530236715075) (lf 15772475619) (lf 3473729)) (node (lf 129204361715875) (lf 129207314768067) (lf 136904835670185) (lf 13422862408))) (node (node (node (lf 7748434236364146507923) (lf 1916980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772813337) (lf 66526963769431) (lf 1024121)) (node (node (lf 6241394717) (lf 126458199326806) (lf 6241394717) (lf 6241394717)) (lf 140200686117047) (lf 69825498701855) (lf 141303956119745)) (node (lf 125905692598437) (lf 56629748359235) (lf 1044961022799544484) (lf 3539287)) (node (lf 12684992677) (lf 5436465227) (lf 62129722662989) (lf 12214919222))))) (node (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 16040730831) (lf 130307900350669)) (node (node (lf 117108525703317) (lf 102266795671606) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136297) (lf 53332287332377) (lf 1024085)) (node (node (lf 10805813397) (lf 139652339056726) (lf 10805813397) (lf 10805813397)) (lf 140200551866551) (lf 123710025195727) (lf 3187075)) (node (lf 30239321546787) (lf 56630687948871) (lf 1612349146718330950) (lf 3318163))) (node (node (node (lf 73735) (lf 1187964) (lf 73735) (lf 73735)) (lf 62126769446959) (lf 8855446076609906966672) (lf 132507192090799)) (node (node (lf 118208171532435) (lf 123157785346106) (lf 118208171532435) (lf 118208171532435)) (lf 1531963) (lf 136904298930377) (lf 8389369917)) (node (node (lf 12819095703) (lf 131956697071716) (lf 12819095703) (lf 12819095703)) (lf 96718788228421268019740704) (lf 8265145767599913156766) (lf 3375385)) (node (lf 127005875298467) (lf 1646665) (lf 57731273498697) (lf 3457393))) (node (node (node (lf 918828892453732484) (lf 139648178307096) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855301943827497287824) (lf 117112149942421) (lf 9372026984762365821102)) (node (node (lf 101715094462601) (lf 131954281152576) (lf 101715094462601) (lf 101715094462601)) (lf 846779546229620890) (lf 999920078253867210) (lf 140203706269886)) (node (node (lf 123708011454617) (lf 16644014200) (lf 123708011454617) (lf 123708011454617)) (lf 9445602264933327044768) (lf 141302345375905) (lf 3359031)) (node (lf 128105521160357) (lf 8560262138234951729288) (lf 136904835915977) (lf 3441023))) (node (node (node (lf 1450129) (lf 139649252048936) (lf 1450129) (lf 1450129)) (lf 101717107957927) (lf 999917878962176198) (lf 141303419314353)) (node (node (lf 102815008792731) (lf 119860995244116) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956091) (lf 123709890977949) (lf 70926889394241)) (node (lf 15235113123) (lf 125908377182403) (lf 8634112179769926238370) (lf 3375433)) (node (lf 1053944579064430763) (lf 14027432139) (lf 131407411962059) (lf 15436128358)))) (node (node (node (node (lf 1597575) (lf 1917063) (lf 1597575) (lf 1597575)) (lf 11879702699) (lf 14966972615) (lf 1080994218402152652)) (node (node (lf 1237015) (lf 119858981978166) (lf 1237015) (lf 1237015)) (lf 31339638497305) (lf 136903762043093) (lf 696373)) (node (node (lf 14832345237) (lf 131956025983066) (lf 14832345237) (lf 14832345237)) (lf 140200551833759) (lf 140202833862871) (lf 3449251)) (node (lf 56628003266595) (lf 118211393167559) (lf 131407277777123) (lf 3473761))) (node (node (node (lf 1237127) (lf 102264782405656) (lf 1237127) (lf 1237127)) (lf 91882494582086001678942224) (lf 14295916739) (lf 140203907735759)) (node (node (lf 7895918115861830975622) (lf 131953878499386) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105016045559987) (lf 1794139) (lf 1720445434923434046)) (node (node (lf 1318945) (lf 15705358438) (lf 1318945) (lf 1318945)) (lf 106115691389089) (lf 9371950412022486253726) (lf 3522841)) (node (lf 8486322024707362447494) (lf 99135754527527676485877768) (lf 62129454243881) (lf 3375481))) (node (node (node (lf 1433735) (lf 105564391079976) (lf 1433735) (lf 1433735)) (lf 12550824099) (lf 990910679573217476) (lf 111225898279995991999184944)) (node (node (lf 101715094446217) (lf 116561655005256) (lf 101715094446217) (lf 101715094446217)) (lf 68723839311931) (lf 990912328639266970) (lf 70927023841377)) (node (lf 8265006124671624741008) (lf 13624713411) (lf 9445746397716005126304) (lf 3506487)) (node (lf 1400875) (lf 120410416455883) (lf 132506789388489) (lf 10201636888))) (node (node (node (lf 10403094675) (lf 13422362676) (lf 10403094675) (lf 10403094675)) (lf 855785096552530070) (lf 999917328870719638) (lf 9445818464107209818288)) (node (node (lf 120409073885339) (lf 131955623329876) (lf 120409073885339) (lf 120409073885339)) (lf 69823216705591) (lf 123709890928797) (lf 141304358969585)) (node (lf 29140078370853) (lf 7822338331541218279556) (lf 130307497681093) (lf 3539273)) (node (lf 11879686315) (lf 14027432133) (lf 1071986469458690250) (lf 1015813)))) (node (node (node (node (lf 873787397950718084) (lf 1106044) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745452199) (lf 1712209) (lf 1957999)) (node (node (lf 47830836387863) (lf 15704965174) (lf 47830836387863) (lf 47830836387863)) (lf 106115288719529) (lf 119311441666201) (lf 141303956185273)) (node (node (lf 86441664369572614550798358) (lf 126458870415456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9371810785588751483038) (lf 122610245099727) (lf 3383707)) (node (lf 96218610196643) (lf 127007486173379) (lf 131407143297191) (lf 3359079))) (node (node (node (lf 79790579942186610048679940) (lf 117657945423896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751783081) (lf 14430134419) (lf 131407411994799)) (node (node (lf 18143619768341) (lf 109964048269376) (lf 18143619768341) (lf 18143619768341)) (lf 103916399583387) (lf 1558297154291458074) (lf 141304358887647)) (node (node (lf 53330676293661) (lf 139653412798566) (lf 53330676293661) (lf 53330676293661)) (lf 141300197728441) (lf 106390194929471084095471648) (lf 3162407)) (node (lf 89464347826477860678582308) (lf 128107668906183) (lf 57731139051561) (lf 3187075))) (node (node (node (lf 1695919) (lf 119858042454056) (lf 1695919) (lf 1695919)) (lf 1499191) (lf 990910679573102740) (lf 132507192107241)) (node (node (lf 7969822190145161576584) (lf 125357748158536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723839311901) (lf 53332555817037) (lf 70927023743073)) (node (lf 11208532131) (lf 15235342531) (lf 15772459235) (lf 3375425)) (node (lf 129204227498147) (lf 120410416439491) (lf 128108474212521) (lf 12214902838))) (node (node (node (lf 14161207443) (lf 15033172020) (lf 14161207443) (lf 14161207443)) (lf 1515577) (lf 66526426882133) (lf 1859763)) (node (node (lf 120409073868947) (lf 119861129461846) (lf 120409073868947) (lf 120409073868947)) (lf 140200686117051) (lf 53332690034775) (lf 141304358772929)) (node (lf 95119098552483) (lf 8412670172896167501956) (lf 130307497435301) (lf 3424599)) (node (lf 11879686309) (lf 15906480325) (lf 1071985919098699946) (lf 11275395112)))) (node (node (node (node (lf 1122437) (lf 1187892) (lf 1122437) (lf 1122437)) (lf 16040452263) (lf 123709085556937) (lf 69826572574799)) (node (node (lf 118207768879251) (lf 105565599039546) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184553) (lf 123709622493337) (lf 140754200363192)) (node (node (lf 14966595743) (lf 15033401440) (lf 14966595743) (lf 14966595743)) (lf 35738356162593) (lf 140202699612319) (lf 3244301)) (node (lf 127005338443943) (lf 8486430125394151096454) (lf 1071984270166769830) (lf 3539303))) (node (node (node (lf 9887797121271134814212) (lf 126454038577176) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132504104607917) (lf 119311307530437) (lf 140203773452463)) (node (node (lf 84628054252200188107194376) (lf 123158187999296) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 102816351084699) (lf 122610379350171) (lf 140754603065566)) (node (node (lf 123708011454623) (lf 17047568510) (lf 123708011454623) (lf 123708011454623)) (lf 7121298999747529801888) (lf 141302345490653) (lf 3522857)) (node (lf 101716168335525) (lf 128107668906181) (lf 128108608659657) (lf 3441021))) (node (node (node (lf 401425) (lf 15704850472) (lf 401425) (lf 401425)) (lf 1396146674501730326) (lf 1540279456911376406) (lf 141303419363561)) (node (node (lf 50031738740763) (lf 136352864600136) (lf 50031738740763) (lf 50031738740763)) (lf 105565801365660) (lf 53332555767885) (lf 70926889590881)) (node (lf 11476983971) (lf 55531042054213) (lf 15504007363) (lf 3506497)) (node (lf 129205167055019) (lf 981897982156300482) (lf 8855486620552901755048) (lf 14228168788))) (node (node (node (lf 1220629) (lf 16107044916) (lf 1220629) (lf 1220629)) (lf 66524279136309) (lf 53332287348761) (lf 991333)) (node (node (lf 10805813403) (lf 15705227350) (lf 10805813403) (lf 10805813403)) (lf 140200686117039) (lf 52232909938767) (lf 1157564758855909600)) (node (lf 774711505958748292) (lf 47834058006599) (lf 1062975421309026468) (lf 3359067)) (node (lf 15906218149) (lf 7449862223) (lf 62129722662957) (lf 12483354682))))) (node (node (node (node (node (lf 1597573) (lf 15033491552) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 13893198023) (lf 130307900350637)) (node (node (lf 702645114753925252) (lf 105565330604086) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737953542185) (lf 53332287234073) (lf 1024053)) (node (node (lf 12684894365) (lf 123159932829786) (lf 12684894365) (lf 12684894365)) (lf 140200551866543) (lf 140202833862875) (lf 3195139)) (node (lf 56627600613411) (lf 98531217821735768159698950) (lf 1612349146718330918) (lf 3375457))) (node (node (node (lf 319495) (lf 92369177608216) (lf 319495) (lf 319495)) (lf 35737416605737) (lf 8855446076609772716176) (lf 140203907735783)) (node (node (lf 118209782145171) (lf 125356808634426) (lf 118209782145171) (lf 118209782145171)) (lf 1414164371881812010) (lf 136904298930329) (lf 14020102025498287898684)) (node (node (lf 14966579351) (lf 136354743648356) (lf 14966579351) (lf 14966579351)) (lf 96718788228420168508112928) (lf 9371954918371161194654) (lf 3424537)) (node (lf 127005875364007) (lf 57729796874311) (lf 57731273498665) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 11274715176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550856883) (lf 121510599237829) (lf 9372026984762097385646)) (node (node (lf 119309428007063) (lf 136352327729216) (lf 119309428007063) (lf 119309428007063)) (lf 855786745484361882) (lf 8191345281055680184474) (lf 2105473)) (node (node (lf 7084274890716363292816) (lf 139654620758136) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9445602263833815416992) (lf 9445746397716005191888) (lf 3408183)) (node (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 1712273) (lf 12214255668) (lf 1712273) (lf 1712273)) (lf 101717107859607) (lf 999917878962176150) (lf 9445818464107210014928)) (node (node (lf 120407194837147) (lf 123159530176596) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956087) (lf 121510733455565) (lf 70926621089889)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 1876069) (lf 3424585)) (node (lf 1053944579064422562) (lf 13758980293) (lf 131407411962027) (lf 1917061)))) (node (node (node (node (lf 1335443) (lf 16107233392) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 16040714439) (lf 1080994218402152620)) (node (node (lf 30238247673875) (lf 123157516910646) (lf 30238247673875) (lf 30238247673875)) (lf 66524279119913) (lf 119311441764505) (lf 2039929)) (node (node (lf 14832607389) (lf 14630748250) (lf 14832607389) (lf 14832607389)) (lf 7084410014100092207262) (lf 123710025162911) (lf 3482023)) (node (lf 56628540137507) (lf 127007486189767) (lf 131407277777095) (lf 3490145))) (node (node (node (lf 1368199) (lf 105563317338136) (lf 1368199) (lf 1368199)) (lf 91882494649641645491191824) (lf 14295916691) (lf 140203907735727)) (node (node (lf 7896026202252887867526) (lf 136351925076026) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105016045559963) (lf 51133398212635) (lf 1720445434923302974)) (node (node (lf 53328528793625) (lf 131956831289446) (lf 53328528793625) (lf 53328528793625)) (lf 141300197744825) (lf 1843297) (lf 3162395)) (node (lf 8486322024707295297670) (lf 99135754527527676485861384) (lf 57731273269289) (lf 3424633))) (node (node (node (lf 1695879) (lf 109962437656616) (lf 1695879) (lf 1695879)) (lf 12550824083) (lf 990910679573217428) (lf 111225898279995991998988336)) (node (node (lf 6789122479188201341064) (lf 117661166649416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570860085) (lf 999919527894007962) (lf 70927023841345)) (node (lf 8265006124671490523280) (lf 15235326147) (lf 9445746397715736690848) (lf 3522871)) (node (lf 102816082665643) (lf 120410282221763) (lf 132506789388457) (lf 11275378728))) (node (node (node (lf 12013707411) (lf 14227767348) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 1777753) (lf 9445818464106941382832)) (node (node (lf 102815008776339) (lf 136353669906516) (lf 102815008776339) (lf 102815008776339)) (lf 106115691405495) (lf 1008927827197264028) (lf 141304358969569)) (node (lf 55528357437477) (lf 8412634141899923931268) (lf 130307766132933) (lf 3211601)) (node (lf 11611234469) (lf 14832771277) (lf 1071986469458690218) (lf 1089660)))) (node (node (node (node (lf 73733) (lf 17046757502) (lf 73733) (lf 73733)) (lf 12819226795) (lf 53331750395977) (lf 69826572574823)) (node (node (lf 47832447000599) (lf 131953610063926) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184567) (lf 136903762043033) (lf 141303956054201)) (node (node (lf 10805829787) (lf 15705309280) (lf 10805829787) (lf 10805829787)) (lf 9371810785588483047582) (lf 140202699612375) (lf 3227913)) (node (lf 100616656707747) (lf 127008023044291) (lf 1071984270166999238) (lf 3424615))) (node (node (node (lf 6198790635083801870468) (lf 119856968712216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849705) (lf 14698569923) (lf 140203773485263)) (node (node (lf 84628054252200188107210772) (lf 116561118134336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015911276715) (lf 1558297154224209946) (lf 141304358887615)) (node (node (lf 53330676293657) (lf 16108044400) (lf 53330676293657) (lf 53330676293657)) (lf 141300197728417) (lf 106390194929471083827036192) (lf 3375401)) (node (lf 89464347826474012186542088) (lf 119310502125705) (lf 62129453998121) (lf 3219847))) (node (node (node (lf 927837191354318982) (lf 123156577386536) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638307581975) (lf 1761367) (lf 141303419363565)) (node (node (lf 7969822190145161560200) (lf 126457259802696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557187757) (lf 68725987057755) (lf 70927023743041)) (node (lf 11476967587) (lf 8338874188302428700867) (lf 15369789635) (lf 3408193)) (node (lf 129205167038635) (lf 129206509461699) (lf 136905372803273) (lf 12483338298))) (node (node (node (lf 12013756563) (lf 15301640244) (lf 12013756563) (lf 12013756563)) (lf 35737953558581) (lf 48934106603545) (lf 1728691)) (node (node (lf 837756402579759250) (lf 123159664394326) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691372719) (lf 69825498701915) (lf 141303956250849)) (node (lf 125905424130211) (lf 1630279) (lf 1062977070778040516) (lf 3473751)) (node (lf 12685025453) (lf 15906611405) (lf 1941613) (lf 425991)))) (node (node (node (node (lf 1220741) (lf 12215001142) (lf 1220741) (lf 1220741)) (lf 16040583343) (lf 132505178579145) (lf 132507192090855)) (node (node (lf 118208171548823) (lf 109963645616186) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184537) (lf 136903762026697) (lf 140754200232120)) (node (node (lf 10671579287) (lf 139653010145376) (lf 10671579287) (lf 10671579287)) (lf 35737953509409) (lf 140202699579599) (lf 3162383)) (node (lf 127005875314855) (lf 8486466154191170060422) (lf 1071983720075411622) (lf 3375473))) (node (node (node (lf 1417373) (lf 15704719384) (lf 1417373) (lf 1417373)) (lf 7084346957107568115856) (lf 119311307530389) (lf 9372026984762366017742)) (node (node (lf 101715094462613) (lf 125357211287616) (lf 101715094462613) (lf 101715094462613)) (lf 855787295844221098) (lf 121510733373595) (lf 140754603065534)) (node (node (lf 106113677893785) (lf 136355548954736) (lf 106113677893785) (lf 106113677893785)) (lf 9445602264933595545776) (lf 141302345490593) (lf 3178801)) (node (lf 101716705222823) (lf 119310502109321) (lf 128108608659625) (lf 3359103))) (node (node (node (lf 663569) (lf 131952670539816) (lf 663569) (lf 663569)) (lf 11437260579666835849238) (lf 12617996333166656798742) (lf 141303419363505)) (node (node (lf 50031738707987) (lf 13422788680) (lf 50031738707987) (lf 50031738707987)) (lf 105565801250972) (lf 68725987057749) (lf 70926889590849)) (node (lf 12013854883) (lf 117111478853827) (lf 15504007331) (lf 3522881)) (node (lf 129205167022243) (lf 1053955576194228418) (lf 131407546245323) (lf 14362386518))) (node (node (node (lf 46732801155093) (lf 16643981364) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558569) (lf 48934106505241) (lf 991317)) (node (node (lf 10537361557) (lf 131955757547606) (lf 10537361557) (lf 10537361557)) (lf 140200686117023) (lf 69825364451415) (lf 1157564758318907584)) (node (lf 1026913085091496068) (lf 56630151028807) (lf 1062977070777794724) (lf 3391835)) (node (lf 15906349229) (lf 14027448523) (lf 132507057873125) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p1848421 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b6633484050ce12b5e1ec855b0c6617b256ac3d908252b4e13d896495a3060c1bb859a959f0a7455a4acd81fa0d02565c6050bda0f9c2bb46018c02180c022471f8e3e011a27dc4fb0d5d2b2627f845891cb135c47249e7812e09ec12e874d08bd08164f382be840708141018258958f057c0ae82be958b1a1c4374ac383060972560c41d0a912afe0ef82be957b0e242344abb8a2e1b1255cc4310cf12ade2ec869c956b174c34e4a538c961e5652987949567176c5224ab18bb61a82557c3d706ad278e3dc87a08e430b1c15f81010e41183e30589e28c1b1834021860e949301e45244aad833e09aa555c5b30c992aa617682a8954f1edc3568aa585ca221a551c1a504e52a862a9838f0b3529ae04b8a6b0f610c4e0928129130d0c461898051062128ae2af8a2a8f63025c23f845c8f331e6435647978b161e5c3d887c50d59071610c81e2838707140e183c8953f22ac16688c29307260c011857a953b0fc42104a9b84fe2a66171825892db062c4b68584939f00bc4e74a978c5e0c1c35f4a958d1a1a2c4744a93885212342274a91824a11b238fc7b50e3d2a3e1a683de951b24a4345888095170c141394a8994ee11624b6c96d04b12a1e376869a8ca708ac3294a85848e19e2541c7c50e4f1ec439347998f321f1a540c6f10d3d29fe37c89ca8ecf1ec43b34a5f8916297a3a7c7610e9d17ae2f582c694fb01dc07b4a7b8c621af253cc6150bdd29de4b58776947f11e451f4a758b7616623d3c55912de05642be47a58f4e1e92539c479070210641d44a718b9a2782537c42908c929b617286ac93e7185c1c089f30d5529ae3a6825a94d316e42bb4a678d320d12532c38114c711643bb87998f4e1e642c24a619476096a3c7c7910f1d297e2148190934b004407a89a494bb0d9452dc5770b1e0d5a52cc1371462295e2998a558ee21e1a3dfc7bf14a71f043cf4a518c8e17b2412c8250d0e2072527c29b01a9293617086be8e231c443c74a4b8c2a1afa524c5650cf1179e2f382c6948f16ec3234a4589261a82521c18b0b0d29062408a3f883214c251ec6d705ce1c344fb4a3b8f8a1d263d8874894731f1451bc7b10f2d28d62ad85ec8e23289438887a88e9b1de43c8874c8acb003c0088564946708ac0dc4a31812e116a326c22b0c9928be14c8a1893f31b644fc4a2d834a167a515c1a50b3526961ef84ce8ebf0b944d247138e261d7a514c4f90d55289e20c864a944b1bac20c86529447025c510c2e304b5287e268835908a51d163a287c10e491c6e38d804693d327a41d449578f82255a38cc2cb06451c1638c803c8e071c1438149bf886226fa16ec34d07ce0dca16dc2dd007e0b6a50ec42b0991286e03980aa9433067c0e54a1787e20fb42bb4a158c56068c2cc4a078732281a509c3f306d928365068a13109e16cc46a4a138b6e16c442c4a0d941a2492508c5530af5283e14680330179283646d85b510bd169e2d388d70b6a216a2d3c5a50b4e213a505c2fb0d81282633984509353123c4d447698f4e1da2503c6290b2d28162fb8576940706941374a018a7e03524ffc2ed13ad27f60c185988e2b1c543ca858893f718844ba49f989f227de17386ae93eb13e44eb89f389fa11623bac7b10ee91dc63e0877093e308ac0dd49ef870216124f6c5550cf127ae16782a893d31e543e0876493cf19d42f749c9886227224f2c34b0739278e30480448e7b1c4c39e47398f621ce24f0c3690aed277e30b858493bb0e0422c49c185de27024edc19f0b31276612383050581275e27c86ae93ab147c4e9c63b0d7927461c88596939f086c02b49cd89ae14ca4e5c5c10d351d0e3dd87429393140c233472b8f221caa4e3c5d70d351c363e2870d0e9209624e2c7450f821d523d7c70d0f5d1cbe3da872e87fb1abc1fe86ac93870b9c12c49c1848e09b239dc96b0b111c3e387873a937f14544dec3d9099d26ee2e3829d0d3926e631386be8f731eec3dc49b78aa616ec2cb49b5892226ce37d869a9363123435049af891a1a7a4d6c48d135716ec35049a9885211a24d3c4930d35269627b86ae934713cc23349a18922262a4cfc99d0ec91eb61b2844c8da31b4430b86910d5a1eb44cec7c10f7d266e28b846c93330a5c34e4997852e1a7a4cac391131d264e2dd869a8ed71c443b54991893e1a6a27ec7750f621f121c2c4fd070a11624c7c429091611a24c6c5c113171bdc34d4989821e13bc1f483f70be5261e214848d08cd26162bd857907ea182c02249838af615e41fa836c92ef103c4bb49818c7a103c02b497f83be17d24bec1990b8e166a4bdc61f0be925e636486ac92ef087c02b49758dda1af24b9c7950f821cda4b8c677056613224b7c5590cf125b63a5896b8f4e1e624b4c10f0581259e07a84c892cb025c12d4963831609624b0c55b0cf1257e2be85770ba605f2390c5ef0bea07fc1f580448e371c84384c03d0e121c6a381c703000125762b083db0be5256e000803d0e061ed438c49598f821d124abc7950b0925561ec851b0989254e33a84828f6f0bb43564191872211920c7c18f03221c1e00080470e0e1edc39049518e42011a4a7c34f069a17b24a6c0a108d1120e0cf859a88f70d942284475929a11d4471847b11cd11d6241847511ed2536477890108e2246a4a5c67d0cfe23a2024c01f00da03fc07b80490089) (q (ReplayFast.packedGroup 6 0x114a5bbc7310ead0e1e01983ad070e0eba5bac5bd13a12dce1728b7087cb0f941224b71859a04dc191481d903a0024006800b0ec1239626f88e496df154c4f04b6d885211425b5c00b00712da6005878296cb123c5b24b678b9626625b2c0a104da26a41388249049611341a5802e96c70da42bf495b86d211320b5c16b12b52d8643e861710f12d7e2a989b7072e260a5aec70d0d59268e0ae81e08e8f1d1c3e1825b0d5e02344d14b5589522d525adc8cb05c6226a24ac495072211a25acc3590af92d5e30b88c096ab174434d4b41853e2d020d9c64b0366193a5a9c4a916092d4624983c8969f172c34e4b4d8ac607542f74b4b801a00240174b498aaa181c2be4b4780660eba5a2c5530b7215e25a1c409151d2d0624b869e89bb185c3db441789ba105a59fc419090e14c259ec4f3011a261a1c3c349070d2cee246869a8e0f10a424781898142119a0c3c189030e1c1a26ac4d5082f105c2984b398af615dc0fe817c966f285c1224b35814209b2599c22b0fa92cc649b841911b12c6e2dd85cb163610644974b2f86b205a45084b2d83522cae009815513052ca652a8a3e964f2c9c473847311a52c9e238847911992c9627e86aa9647275c5718b218e261f2a58fc5cb0af12c76115828706412c6e2dd85d111ad2c6614f86a2962f0bb412d4b158f861aaa589c40f07352c46216836506ad2c3e2008244961b170434e4b0b89462c2614d869e960f128c3b14b058b8a1a6a581c22b0f9d1d8e14f869e85270a6c34e428f849206aa000c0010ec50a2e43984f510e10a1614282930516211a142c84d051e21aa13ec27d050a0a3c433427d908e09f44244b0196022c0c48384ff11ed2c0e27b84f911e92c0648f890509ea244257fc1d10be12bf628f852100192bee201840d078d2be61718af7859a0c82390c1df0e412bd641f80971129117e04b845e95e704740a44af18c1e01141b5857c95df086410e816695db068c2cf4aeb8c0217b2574c05508122b2e2fa87d703c12a96018802d08d12a8609b853494bb2a8452e4aa385ca0bb44434aa18d5e296c5524a9d824603da52ec89d13ee2212407c80f126d012600385550fd2012252dc2ed0d5d292620c80330759163e29184110a52014409386470b1e11a2293c4110c8e014429545238a4e014c2914a29809e012c2954a1b885a158433c49df824e02b240bc74d04b9205609380b080c315742cb401d80c20072408c29104fe20aa407c5f912450126215855506ca0f6c22985ed0fae13343028048901b244c26b890890171a1c4334809906e025c44648078026058c1ee85f4900b200c277844c90071144086844c900310bc33c47e9904a139c3f447ff814e09b23fec34d06c61fc23fdc5f910ed1fe6128802d005e09c23fac04101ed1fce018802f0b3d1fc62f687d70c251fbe0ae826a8fa7055c3e947eb90520a6c43347e9897613a43eb80448fcf10ac1ed83d309760dbc22647e5893e1f8e2e286a08fc30b8c13f83208fbf2224124824b0ef11f761ed83568fb7127c3ecc5d10d411f5e2f681f30be91f5609b8291064d1f4e0f7817c8f9f0b8c13f818b04b21b464e283208b5316a436847cd8d9a28a22d1c5a313bd00563f480148f831f7c3fd47bb8fba1fe23dac7d90fe91eae3ea87f28f231fbc3e047858fc21eea3c1c7eb0f691dfe3f887aa8efb1f9c3c847798fb61e123b0c7d30f051d4e3e6877e80b31f943be40578fc61de201cc7cf0ec100ae3eb8752803b00740154037803a00da01ac01d0071009602c80250069003600680568017002c02b40098012015a00ac80f00291fee40280148ff3200c00a47f58ffe00523f9c7fb00291f0640a80148f77201c00a47b5902200523d5c81700291e4640680148f0b200400a47838ff200523bfc7f300291df640580148ef3202400a47618fea00523a9c7fd0029013602680148097012c00a403180620052017c02f0029013e0278014805b00b400a40018ea60002023c785008d1c5e3d587168e6b1ed439a47518f761dfa398c7bb0ea11cb63e0877c8e471d84396471d8f221e0a385c7910ef104563988114808f1c8c023403d8e3a00f2000c70b000125fe2b1897e942b157452e4a138aba296a0c7c027031d279603b8a48934b10e44d249818aaa2b2a4bec5bd154125ee1248aa292ef157c50a442780622602117c05d045d10962ad897a845b01741164173803605ca0c9c02703250e1e01483868837157c4be4035802e00d202fc05f0835019e0338a9c884700c44f240238046284a1d1c02d14350e8601883a2873700c41cd439f80620e7a1cec03107410dc6018839c8077008c1b8402b805600ea210c067084d091603384208483019c212408780ce108a00fc01f010d022600f80888117007c045406580ca090211fc065047d051e032824480c7018c0a3414d80c6053201bc02b006d053e031814e807300ac01c414980c605221bac03112ed02ae01680aa815b00b405640af805a02ba0d6c02f035906a601781a8816300b4058436d80460db2121c0650485052e031814a835f00bc0d741ab805e06aa1b9c02306e50dbe011836e8303008c1ba4021804206020bfc02102fd05f6010817c951f0f9c54742dd80460b72573c5d30d412b961238aac95c704dc144832295c3010c16f4adf87b2131256ec3d90be52b6e20884030cdd) (ReplayFast.packedGroup 6 0x31da5f0c24717c12c462ab8b10934708544d14c83880e32822b6c56d190531660ab8c5897bf01c45ef4cd3878a10041e44cd1904a002c004800d00b11ed6412800b001200343da4c4980e23122667c8250012003400587f2939f20944e74b4b80162d2a666c29b17550966176825899970b9c0c58c6699930ea44ab8764998f093433c4cc5885219e2298c4f709ae14c20ddc033052206ea661c7d30bdd3306123830504d532fe23c89dc997b003c00f4cbb859a1f8265cc2e718cd32de0af81a8996b06a4659c15f0cf132c61b28b38995f1be458c4cad8de22c1a250c4a1089d266e218899a9957065c1354ca985ea1afa2dac011003d15a62da8033052204dc11584190a6e1e2c3c687390ece1e940dd8b470ad22892653c4f70d5532962fe870499471b6427b89f699430d441b84c9f89fe27723fec3650ff9327632385ee84530a6c3504225844a08a2147c26d051e09c264dc5bb0d39326621b867892cf10e44b349f18b6e00cc14889f0940b0d645024c9787b61312241c5bf09050c9e1158326992b0b9c4b2431f863e2892649c35506e132461aa83a0991f03d41624c8d92d61f1c3e64c8b869e0dca644c5ab144d321e07a84cc990b0d3c1b74c83869e3182640c07500e619e263fc687103931f60c1859a98f7035c06a806b016131e62ec82990d392ed64a78bb4800b09bc002826c98ef077c2f94c75849a093c3d5471d8e3a1f22532c47f14c931ce214848d089931c621c84370f5531be1fb810f008931b60ce859898d70bfc3604c698c7a0bf435f49bb8de226ea40fc81f0016002400687aa953323244588a9911312fce2158bf31439206640c800b001a00243a94c6784ee09625f4c3c917d20f12632c84710f2219c43e886b10d221d43e7c22b0dd61f3a5e0c96311f51c6e1de8022845308a438d400380062f025edc00317b52fae0018bea96cb000c5b24b4b80062d2a578c00315e11c860018720809b000c0264a29800628a2575c00315d51fa600187e88097000c025402d800600b23fcc0030ff1013e001804e805f000c0174aa580062a92018c00300611fce00187f28c1f000c3074601800618024c2c0031309257e001895e808b000c0224c63821e040c1614c6187ea0dba62fc4ff0d55316e001867718b52fe65fc805698bb0f9c1ee4c5b891a2a9262cc1ef03c1315e082834298ab04240a44c538ab618c42cf4295852a0bbc5724c51852a09c2627c5d7189b129434d4bd58df62f52608c55b0c6a3042625c6310d7d312608f80ac988f13d422c45018a32119a113c37108d9025604a850108b505be113816f036931160548272988713fc22d4c41811a0b841364c3f89361bbc34f4c3d89fe1aba61dc4f508b52f762e38bdc9873131420885ec8cbb18dc28d86c4800f1b1432e86c0800b086c0d54003800a000c0038c00986f1bcc17d86be986b08ac619c4190ca12db62478b6c8b87170c2cc403d83ba0b1a012c03d004930c610f831682db077418382c682d705b40b5471984ee0b8c38c4c2f8b8e1a82616c69f0d36174c151474581721d1412e4c2b831630a61c089e6984f25643c34c258352167a611c42b08a530863a7825c980330043b04c1f865a152a60ec6870ec1306e4ac825c947f13d451f4c15982a1e0a60cc5070d81305e27a8bec982b19ec3c84c138cfe1e0a608c1dd0bdd303e0948123058530363b5875c9817165c2cd862b0351302624b8c0785421a7a602c22b0369300e1d1805306e12f2e5e580b88fc308ac3f04c018d0e1e425ffc0d701a62ff608c814a97f7277452a8a4097f31a2c3b04bf785ea1bc43604bf58bf200525f9c40909992fc6346876097672ecc1914bef823a052a5f6c6eb147d2efe2448bbe97d7181c302804494ef29dc2c4425f8316025c1c085af00661ec43bb877b0e1e1c8c3a781b901760c7412f4be986a610041d04be7858207c41634be5859a2c0a5f1c42b178e13845bd84c90fce13325f0c305057d2086410800b00121e125efc11f01552f760cf829903912d9e37c8b66959719d45654bdb801600340164bd98c3e16625ebc469081a108a5eac49b132d29a61b58a6897a701ac00f423d847a19b25e8c4e1121d2f3e37d8b06979b02ec5e5c7230ef52f261d9834b06dd2f1e21584e1089d2f162a585510806021a5e1ca3713dd2f06287850b16952efe214844e96eb154c5ba4bbd89321384215895a977717043504b7385222dca1c3c487070d2df61248b7c8417081c10581b897730a4409b8324976f0d345dac3e706dd2dbe5bd8452941316f45b74717893e17441b48a090af500f638b803c97671c4c3c94b9f973e0ea25acc16916b12ec61bc8458975f10a4245844c975b123c2274bab89521f625d4c5790afa17441b64ba7885210ac5804ba586d211425d1c55511852e863d2864e973f1dc43b24b9d814609b23f1c4a90fc5293e0508497149d2e6e12582490f69064624981908e5b1cb43c34b9985ca2c761658b1c972f0b943574b95880209025c9c419168d2a7654e84cc9723127c4ad4b8f95262dec50e4b7f96fe13125c6c5ff0aed2e2e3e985f2971310e4125867881b7136406d4b8785ca2e161658ae281f711e420c8a3f01f614da5c1c249096b158c33c40db81b612d25c0c03307552dfe09184cc87c714dc1f1853296fb06841354b7b81fe01b400f4b7981fe))) (q (q (ReplayFast.packedGroup 6 0x164e55c85730ab21984126801306da164c1f38c77099618fc15d859102cd2ae62ac824d157137366e583d91b71372e63b8db89b93157c33c4db998de24ea330c24d00aa004c182851b1b7219842ac85d10ae616ec2e98679035a10ac0b3836d05760f9c26546618a3636e417a824d001e1b9c5f9842b05760abc07684c50cf20f34205815b190a1af42ed86609b8f1b8c37088bc91d31a0c34288e89b8b37146e3883308fa239a6e3c47108ee20e26e2c8f711c6121441a4db9849a36e42ac8dbf1b8710ac33c4dc190f61a1c49d4dbf9b7e1a1c4a2867f11e136fe4408dbd8cf621fa2c9c5730ab20934009836d07ce0fb4265841305760e7c2c981669b7336e4373851b0856131420586bc8dcf0b7463b8dba8db71b6c4a089450dce24726ddca9510f536e628d80130d6e36dc262842b06e600ec1f683b3082536de1ec8db592721a0443d4db38a12046c2a44db199b236be341805695d701141e98aea9b5b049408f82c69b57047c03880b09b5313a45494da78d0e220a6d2c0d715ce007264bc437192d324e339855308d2119c2068c928b9f10ac5f98a8f099908363368667041a07b42e7823e9b4718c43624a058f4a1da43258a050751368623284670732027c5ed4025826a04dc0124d9f8aa616fc2cc499594be2654290851f17b536762a985bd1a3d36264218941149224720d3c5210a3e36740d38d890cea09246c7859e9b13069c1398d8908c62bb26cec24b0012069c68a4d9b8d16015a6ccc02f04e5365e124804a9b2b05241a24d9388a2200c00f40c188a6030422649538b920e2c4a94d919a66113c6bd801e9a9718ec6a545c38c4e170a6c7c3970061345e0548d169b1b00343be4d89988a09cc68a8d171af236240164c45861a31126c5c2d10645120e2a984829b130e5c2cf4d87882204a410f800a9b0b19bc33381f9047d082629080a9061a01444bd8595041211b421a804a9b070f6c6954d81872e0e64004803084870034004800b0f8107260e581c903ea090a6bfc6370d8935f6022836b089935ee0208105010e15226bcc55f0aba00b26bbc401073535d624e8d33089d345e31d863d17b51c0638086bc84132bf4219846c83d30c1436241738a12345a0a8c151041207a40b94d7382be05640e3466585fe1afa316ca970d7e18b45ed466180aa014c02280f907b219840a3860d040119863328661040135c65498c7302160fd4022419383261322399c42b143a064e26280ed07a601120b9c1930e6605ca6b7c437087201626b6c29b053200da6b5c48d14dd35a62ed849f05321a826b3c49f0bae2a1a47cc8f90d06240a5dcc6eb177135960bb857a9ac734bc3554d618c0a16ec4db85991a3205742fa4bb984562ee26afc68b11f135766ac89029ab71a0c47c4b138b322c4c2cd4d598d0e21c26abc63911f935560ed800a9aa7167c2cc85bd0735354616c82d70089353e177826a830b09fc0c289c29a9b074c15f4c6f8d061a1c43b4825904a31ba001c82500052fae4128bea95e320945784721904a1c82575c82515d5002e412800a80132094004400d904a003257ec82515f9183e412860e8c0320943004427904a109a4c2c825130900de4128036806b209401a4375904a0dd2022c8250089352e1c7859c9a9320945a58009001a002c018859c9a8f209427484e70089351627a89dc96d320940068b689a871afc65082729a83250c17388c49a7f223c0c589149a7b0b9c12d47998c2e16ac3cc4d3b8a96153c1f7808696d720940068b6a99772094137859b1976166269cc40b0862133c4cd84c50dbb040c67a46db9a721b6c36e89189a73246c370893e8dbf1b6c36f88c49a6f01ac05540618cea166c0308d35843a06a25cfcb9f08b934ce41284eb09da0112698c68911e134be51c85869a5b139c2664d2b8be617b410c81e09a5320940058009001a00aa692c5ed1a4a17c2693c8250c422bac2f886bf1a4b158c691c21703c13486342886e9a3f20941b4895b0aee15ec40183f703fa01123cdc29d15ce1cd2385c79b0e1611e427c89dc9a3b13e44f94d1b831616bc2c44d19880e0d441ee4d17904a0f4c02284e501ce132268ac0a704e52bbe0bb8aee99eb047c67a4d13820a018a688c5b90b31343e2de85988e6b21dc34188808e671cd43994d0d8c5a1af2685c2ff05fa2072684c50b0a1e2072052c0a50095341e1ff83e49a0b0bb41304d03810e151a680c49108c933fe14b826a99fb0fa41ef4cfb84ee2882632c86b10d20b346324cf9824a0c3a67bc4cf098a040c07b4cf580e203da679c86b10ce20a44348b7185020b8c5b84bdb904a00245ed48e591d61a3443c44db91ca239c26d890699e3076415f4cef833609aa676c10b05bd33ae310893a99d30a64163815d0355339e0938ca099cb0c2c66e4ce385fe0c2446482cb1161338628f8cdf8c6e1af266ec6390d7d336e10f864299b32094005800d00121e4266bc3c5078e0fb41b94cd58422072a65dc12506e9328610e8b4b904a2d2a12fc47f04bd32561408c9496bf16ec5af47ff84961ffa320c82501fe011231fc63f00aa190212fc27f04bd061e013818696e71b645b94b718dca2dc25afcb7516bd1ff61a787fc900f19d44034a698dc632ea304c60914d12d962148b64970f1b645c344178902105a574c41115d128562168a1495db157c5764c778ac6) (ReplayFast.packedGroup 6 0x36ce4b3894b098934fe0048409190d34863be8c878872321a659c92d0c2e24da612c68d0d0e34825f8cbf10f75307e1978c1e98270f9c1a6836c97f722a430b88ac9783222c5e0885296ef020c16d8201008911d66e684750dc6232a5b4cc130f750aa616582a88d1b23c4346888095ef01541874a9d86622da24a5ca8f069a013a49cc42b11ca132a491c6f9132d23be28a800d00122a92472c593089d1b9e3738b96915f0d2c1cd48619b8e23143728918901f21f4371886a8feb2a9451447b38b8e30923d7c48111ed1b5621b877c8d9310dc21c804e8d23003400487f506e519ee004877c86530ca42a8459380da1b22142c94111921bac48e427d9baa25244a086d512390196032827d0b9a002c1428ab90ab215cc34843479292250436b88c8850b019413e85cd0016084410b821f139e10ac00982e10b2615642b983690bde059c3d78a8f0492173c262846f0cf6036408080fd09e6118457683c10b96174c25186930d32123424d8347127631941428dc70e010a166328701050a2254455885d11862a7c581428591520a145bb89ea8e0324bc42f88db112e210461588fe88c311841cd45cd8252048450e45938b26014413e842b001e1c041de85cc8f5f10ac00785cc8e03014413e8013001e0dbc02080f70b9d1b9e5908b728b9b113c36485ce8b27158c479427d80ca004c13e85930ab215cc3308691001603cc09484cb151e0f4c0ef836d0bde16f42e686468d23093410d867f83b2059a330c3070612002a2c9c6e704f911d63658dcc855f203c49d427d8026003c13e86730ad60dcc16e8041153a131213ec0650f660eec1d983bd0b4221fc2b985bd0baa17442e688e5151e23cc0058db3025223cc0058121024a0b8423584c908ea19dc38086470bde057433086db0cfe164c3e287af055e09f434842af855e23ba330c475024a0b8417c826f04ea1b6c33f85930f8a1f2c3d787130d2224fc43088af118e25141158af68b271abc35685930c2e1982380c67711e6002c06782ff035a059c2f4870091e7087c10b85ee91cb19ec4728d870bda252a474c68718c9239626580e70016273c10b81670cee131243fc8e91a6224a23d9c01300760db42ac857300820f9c33dc67b0dfb04a409084ca8cf7003c00589cf01ee085c266867702cd033e186830b0015019606780650cf60ef4029842b001e2fcc22786c981fe03da33dc0650cf61564364840908221b4e2f68dc08d9310ac56f8dc087830f04340c6871b7919ee02980cf00ca004c007836f008203dc5f945a990ea1b3444144c7877a113a1e6ccb30b3d019600986810ab215cc03283cd07b22ea44a5408b81a60354082808a855f1a3443f4285922a22a44608879170a20f20f2cd3f10ad056e218846480cb1a042b98559019e014c009800f00ca2ea402080f7099610442f68dd080cb033c340805300aa0a1418c83150ab20b841578065082217b46da406583ca01540298013001e131c26580f7008200fc08080fd06da0ef41dd85d50a92019423a86fd0cfe0d1c0ad82750cf625142d489408cf711d46e785a911e5131e009800f0862131c07b804106da0ef41d9846483cb09242b9855900aa004c56b85bd034a0db40b3804303c90abe02980cf050a1a042ac8013001e0b842e685b906da010402180f7099613cc28a8505082211d4575867f055e1abc3e2877502b623644ee88fc850b1a042b98559019e01540298013001e168428d867b098a03dc33b8431008200fc07e8ba906da0ef41d983bb0b7a17542e6854908261b6c30a863703ca059c0c181ad05f611d449c82850f6625ac2c388e48d03033c0298013001e0dcc16e8041008603dc26584111a4a36ea33dc51b0995033e1268681085625bc06780130cf6175c1b783e71b9519f634189228cf72fec204867c866319ec198467d98ee19f2157c6c9055e2512364c6c90da624725fdc681085613141ec867c96371a1c43d4ab998de2a3233ec9230cfa24e2340c0cf00261a042eb85cb00751a0606780130d0217341b683e718ee252a142c2850d21252e49d867b11e71a14477467f928e19fc479468185ba31dc4a58938878325143408880866319f449442af8d9a246a0adc9310cfe23aa067c24d019e10ac4b7815b0812372a0adc24d1572033c2158bf3055e03b415d8013001e13141e6840706de01146b583bd0782176c227833102b619e257ac949120613e448e4661922a13e447d4593928623fc27c8918866301540298201028e0cac19882ef18f6007a067cab90cc2004c37385d106da164c02083e70a2a141463b80ce902b0e0447e40cf89e617442e9801d0b76003c57a881508de1a6449d89371ba617442e9801d0b76003c17088fd011624dc5fd86af0f8a1f243ba878f08b6116404680cf025a37142dd8915163614da6e2c38111b12fee48f88e111e624d426f8bfa95eb24ec6ea8dc505c223f449e86af0f8a1f2c3ba871308b611646ec8ddb05de2bd26edc8e50702234c45a884f177220c26ecc92f0702236a6ebc1ad02cd37566e989430d9a24626e9c6cb1ba5205602a80531baa0c5c40a829f0116034a6eac2ef0dfe2c226e9c6e1123d37364a186cf11892ae61268dcd0ab2370c55c840918ee36d26e8c87b0d0e36de34688f095733734330859307660eec2de8db71571373e476867f127d2ae663b863f0825)) (q (ReplayFast.packedGroup 6 0x1f3c6ef88689bf325ac4f74df7972e23143554df5910637ce4348b9710d537c613580bf04e537be5a58bdb04e137b620683709bd71a1c43c4a29928224cc48188df077a28a240ac815122d01c6038802c96b72d6c45944cb824e132a6f4c769168d2276173889c8997047c2654dcf9b9e1aaa6ecc20d0bdd30e634387b710cd2d5e1ec8c38846708cc100493f9aaa24fa462cb5711892d365a685928653304c1b683290bda17cc6e98041001e376402986469bcf10c40298b4d0a321322284cde30a122d342644de58492092c60e4de387b21414262493f8bde328449f8646966332841384815925a236459888150751378647d8a3110792cce4198851166622da4f4c9e90b15377e168889c959b04045664daf911227744494c578216315a361ca8f1b5e146c3614ddd8ac6376e035802c9bb303dc6aa84110995322e6e983d319c617bc0e88c8a9ba717b410c85f29b9f373c30b889714b622b26e7c8a914b6224a0cac19502cd37360ba8166969b01443238b4c9b9701443234d978496365a6e3cda30ab62b5c625851d0d6a314c2f78215199d37162818a6e9b7b1a0c4484dbb846a0cfa6dac68710e936c634189129b5f102c5474d2b913a0b9c4424d2588d201ac5524ce38ac635542f74cc98ac607542f94b4d81ce03c45a68044991701140f08083009930a62628c2909992d365a6804a98ff240c49989dd11bd30a60918592877b22c4176889887770ef41dd854697e3132c2a481171271266e5db836f07e61312272c8b105ca23220b8c17111010c6611c866c855b33cc43a402b80560ab41b28c24855b0c64015899b1b7100ae1e0831900560fcc5da8bf1157215ac2b985bb0ba62ea42158d47055a13925f8c02b07e60f0418c8ab90ad615cc5d4842b17e219e260ac00b0ef92fc6127824d0ef92b562158d6b15aa11a2156c30705ea051c1564bb58b96175c1b74b77842e08441004b69899e040c278499b869e0d3421b85f311e6253c15d84cf0252266a56fc3070a36003256ec1d70be50ab6156867895ab14545ed417f825205fa523c679049e0934552498f9206220444c8ad310851c6e28d863715a9056e28b815a89cb23cc0eb85ef0be60f643234373824a2f6a156c2b7055a080218cc02b07e60b8455c856b0ae6370447984e50e360f042e585bb0ba22ea4270844b1a8e09f41b98319062625e43438a4692f3220c43e887910da28a443846fd914a221442588b310d2227c45488a1105a062c27c847918510dce21588f3131e19e44bc83730df91c6e009806515d204a400645cd888e1c6a272cdc1157215ac479857300560fcc56e80650782172c2dd85d3175210ac27084e91a8e19e456f85cd05fe25e427245cd861e2bfc3438ce30b992bfe632888095bf0c341b982490dfb092c37e4add89761aec2f64a9d89c23092272c25114fa26f40044065886e00441ed806488eb1394022434788ea0d1a523c8df120624cc4a0894914530e043cc49eb85b6080249fc1670099231e63f8cd88dd323b447386eb116d1b7e37486df127e1b8c46346e991922514374894093371044006498f970625524bcc1d50016158c56e4955824a0484025824b00f5249e47488b111922204477c2cb0b991f3e16782cd10d51e0e3c1891d0db223223c1c6cf0d9a22f233dc00d001233640058dae8b9b22c448e8899119224cc4a087cf10c51306006800b0cf50dce124824b009d019603284ce82ff014c0908a8f099d0196081812101ed00ae0328dc100562ae42b588f302fe0d9421585cd0f06130469f804f06e6172c2dd8647124e17ba3c1c42b09821aec2f782b70cf113062158a1d057227b20bfcdc1157215ac479802b00ca1e0c0948d3f02fe17441b08b6882ff1e0c094802b1b822ae42b588f309820194609817f08220034477837289832ae42b5802b1b821e0c35d817f0bde1304493c2b713d91e0e0158dc100ca325c4b38bf08eff1a1c43e44c78bae1714323417f8bda17c433982bb099900ae0bf84c706ca01941b485cd1b8215ac479835906d600ac57480090dfb31fc3c8437380123052015c42b11e60b842d08a1d098a0dcc06c859301ee0f64015844f007e03f42378d230bde1e4430a86fd0efe20744f587310f8625e43c188ef8b96291a37ec61506e61de4016802f006213141ec899b0d6e314c31087c119a2021c00a83810a9a208420c8cc8898f37040bf856b11e60194263812915d2003419485d1025236d2348c43111dd131e6e0817f0ad623cc0328c9706622fc41b9c43915be0022198c121009610e42644329982636ec1b6417f82fe01946e083730b9a10ac1948691002200245f984110b26131c198469182fe01946e083730b9a1a4418c831508561bf41de835f11de013c5148bd515391bf65db84cd01ee010401f8c851a551a460bf80651b820dcc2e6842b12aa00340048db086632ed4348836e865310ac26284c9176e164c263417f80ca37041b985cd0856015410f821704222bfc4a78bb507a601341de83b30776113c2c9806b010628744c780450dfa14ac19885db02fe08045bb86fb06510cc619889270d06251237ec211042e0bf45bb817f0bb60f021b9c2dd0dfa2bfc1b986c9098a2ba42088c8b0d23010c692437385ba1a4400684cd06e619cc6ddc0431a552bfe10f8aff1a491b564b386d51b6536d6006800916d1) (ReplayFast.packedGroup 6 0x7540c980d50a0a13142648db3157625c454782b51b9207ec02a8ab902cb15ac2e981648dfb1bb454b450583aa00ec06a81931686133415983b386522ae20ecc93d19661bf20b2ca851bad03560c983c10076075401580d51b662aec1268d4c81ab2d0c6438b7f01aa146c3be824d19e2002a06acb43099a03b45bf84f3191628a41268ac7057e074c0ec81650016103420885150a0a167c6dc804506b216842e8836b127a1ebc65980d50d55064e1e0803b03aa00ac1d98a5112ce1314264819312e203cc15a81fb0e023824362470187ce2ed41ec81d5098e158c380893e898f0f9c5da83d9009a131c2f7856b17f1294601581d518e232741d98a5115ae3002528c02b03aa31c45288d2114a200ac0ea8c71078200ec20485eb176e17145a6867894a300ac0ea8c71078200ec2b585bb16ae2d344f643b383aa00ac55f83b30c8f259c60044c78c8e131c2dd8bb68767327401581d5157e0f0401d8a5118320ecc28b8ad70f0a01643e080150ec20ea46cd4715857a17ca1d4c3590b4215ac2e985d113da2a1401c877918ea106423c838103160ea438a876494a300ac0ea8abf14a23474690cc8717f1347626182c1049e2fe2528cc9d0056075455f83c1007615ac2dd8b5714a2130c16082c3049e077402588c6993b0f04645c5cb157131c663b84c30f2d17ae33a84c30bd52afe1268abe969b093c158804d19391e5e126879695af147412780f502da34fa379ccb30d550c6631786f306312aee26284c907ce03b40224a29968634821d9cad70056371c31883b315760e6a3ddc24d0e03157c33f81a300150b760e9816680770754215843900760b743808c7717f11c066dc803b88560f0401d8439086219dc33981d500560d642d085cb0ba617446098a2918ee17b438087bb005e1de40168d6f0f82005401c8615183211cc13983810f0a31c420c89e9831627a2514c42b1ba100ee2dd85c5007505c60b88862920b350444b48e191820b9c44948159b5e222a193c93711860c9c42e479783be0b1a37ec8c311b224b447e889507021bf233fc67f00151c0663b804f0b9b17b46e986468b1b10ac614844e83ab008c55c40d58f8a1d9c40a4023878217442e9801d0b76172c2b9856b0b1a008c21580d50b9a112c6a384e104fa1e5c380814504c21c34470829f1682035c0698337067602741008aa503aa2c6a386c8b112662504431888111320ef40c586170f6e09e438648e19c062116343887d10f2211c41488670316185c14182ed0e1a1eda130c27d028a28a46ac868704c221b423c88748f2f172c27085d30b76249c380c42b1c211bf6173879681ab008c1b583c10ba2174c2dd85cb0ad616342d086fd1b820354237848d093609f40a28261123a24cc46f89411a3a240a130cd590d0e21b443e88791a3a21d20a2cda7129103562158e1116ae021c227807d169a287427980d50d8e09f42a88503028a098428486cb1266237c43189031102226470988428a13236c47f887d108211fc3804261908a241206ac42b16ae2d3450e84f306e203546f384691a4a023467186150a1224cc431894911320ef40c586ab14760982284cda70d561f1451b868710f2211c521886681ab10ac5ab8b4d143a13cc03e801d0a1214ac08e812711c20a7c06a48e19c16322c48e893311be240c47089489917382c6ac8687108a21b443c887511c311e44f9450988562d5c5a68a1d09e601f404386fb0a1215440a18145003e0024645861511c224cc46f8863120625244408899077a210c1c0827914d523866ac88450d561f14343886d178621e2422c93510ca2384441889b108a384e0c5803304f2025c23f87449b8b10ac61485cf151e014c2c946fd878216342b585cb0b76174c01185730ba20dac6e0842b16ae0dc470886fd091a2a4c6f38dc508d219e437f83a3159b02fc34f46fd8856384456684a309361bf47098afe959b10ac1a38e1116ae0b6c2d0844f169a28742798dc300de09440b185ef0c2a191c1098201008a021456689331282218c4a488c91132062c4088a3c959b35645668a5d0f8a1d2470a889f178622a270ac68710f2211c4358a9b10cd384e34388ee9c2319e4707c249049637943c84e0d810e014c20189389c0f230c44a892d16062172528cdd316ae2942566c8b3126a250c43288cb17ca226a194c56b0cf1008e1e085d10b76172c2b5858d00460ca46e8458d878200ac56685bb0b8a2edc1b7803b00820fcc2158a7d185219e4227858d1c0d38262f286789c0f1a4c35f4acd959a2ae2700c9210d1621e26fdc6831249229e34188a6959b0f04612842b005615ac33c8dfb0de21b0435f851d0a362b344cb8e071a8e12ec7048e0d12752b3637885cd0d32380453e8acd09993836378802b0d7e1b0428d851d085615ac33c89971c0e351c25d8e091635382e46d891911fe21f423c87009c13374c664800904a1381e215844f185201bc36182510c72002a6fdc3c1184a10ac2b586790ba6172c0158c191c0a381c4408dfb11dd381e6f288e89c0b22c4701c68710d1380634986990d821afc361851d0a3618e46f788e38012002c128428590c20a123d7cb27119e1ebc47148ef91de232253ec677099a2dfc53e4c198dde3062697c18b1a5e1eda6ffc713163937f630b8a6c9537062c54d4dfb8492092c3c8415b82b62aec20783709bbf)))) (q (q (ReplayFast.packedGroup 6 0x379433c486984f20a34415480f90d2211c4338d0b0f9e203c581886a982b305444046d18da2319a647c941045624744218d89181b30343ea426187822ae42e8826117ea3092130c3c1157217440118c9d184a10ac6108dc104c215542828e10982b23bc60a893a80d30b8c03448ef91de22c24a5c43112960f0202bc00900ad321e4a08617129131d64928617125531c60298dca8b130fdc30940f78b1203dc1ce4c218856138424d844c953f2a7c455494b96ae1a4c3608a8f0d7a252c670821f03cd305637886c10d7a18dc18c437380120dca609c6f114151e763ce8283012e30825fac48d16ad2c262538b08975311cc23f883296df05540174b6b870227d25abc43116ae119a5b4c01101552d5e2328c830db92a3e35e86c1151e336a5a6c42b09c2131236ec4c50dba133a4f1c2cd0c9a278c3534af788160f7a56bc917026e20fa56ac01304a12aee0298af695470c2c36240f780a600441ea80f7099d2a7e54f8e068c87014c02886428deb1bd46354a8f881e34e2528c96b1485141621585050c0e2d240f7c1ef12b914161ed8c970a0a1c82514c4e91a8e2fac5a481ef0bdd24161ec87d6876b1b0410f843112960ed41ba8d3917b50f4e004800b17ea015a18cc2fd05fe336211ec309009608ce21c823283ab15540ea41e18aaa18842ff83d3120a17bc6718dd9047a0c640f049eb87d2133a4f4c00b1b190b3e40e82cf1a5125c662c857c8efb0f643be462d848e0c143168d4286e7002c0068056800f145c4b8843111ce0ed425e80070c5e0dca4b8c4310a2e239c25e80070c5e079c4a5c517024a048426783b503ed24fe28e88c6927b0c1c29a804c920b241428d824487a7010402183d2920b188435e40d58ac20f6c06a48e78a2e1af21e9c3d30089162621b858891c3027401643d387a6349a43fcc29184520863e2874919291fd607a804e8fbb0f6c02644a1885612823d7c085178d1df63eb86d28cdb25044648dfd11610f9633683e50be10b7612682dc8edf0934162473f842e0b02399c00d10410bbe1248caa8053091c1778d5100511c7e2b181d50e3e002a390c0130ac2360a38fc62519c51c062b083db0fad017e3b7805e8a6b158c12687208467093c119405f92a2017c09885348da7351c399467f80122daa014c2c1057e03b401440b7811a02da2c4c5610fb900a60eb8044804f00a401385888227029c1c4803080d30aa467d811300d2063a293ca3914851416267810317d5026e04d802c876b11b41da846689e312fc6a38b6e89c70b3c15340238ade008a263c6af0d56241430b88e0897f351c50e44bd8a36343225cc8df0702240a23ac3030602002a235c24f191d0ea621b83db06ae17b41a0c40f0b9908ce07a896717ce0b042678d47044e043c1f484f082cb1f4c0b2817c845f091c63a422789c611d20fbcc8308d9079e0068bdb044d07561ec86230bd9060638f873f045d05960fd82c2828f155c2ac802c80b3008c1e0803b8b762ae2015c437001a03cc267402380b221fc0b281d500460d3421b8059046600ec1f9802b028e30645b4414780760fcc11980590ae607540118437069a0d840b281810ba6004c008856b0056133c08180f7008a13c40298051022e17340f381470df634ec34c834103ee0d120a3c14713d50ca65518b5a83b3239c20c88cc83ab15cc2b58059046600ec1f981650ba22ea46098437099e040c0228add1b8105966df8059957208cc0b2802b07821b1430a800700761384223842b06b216842e985d106ca0ca40ad81d5049a091c1278c75002a1f043bc80590f0a00e423c8419070227a20b2c2330076059464e84e9085607640ea8011069a0d3c26780f700a617346dc41d98076059464e802b1b72351c25e81d712b905961e0803b09c2327413e8d4709d2111c215823307e600ac2d0856b0ae617441b2842103aa12e4542863f075203d425f80f308d60e7c2638413009a0594126867f03060762235c46b049a0ca2263c63f073e104c60a44bd9a8e12e433a856317ce03d45fc44b995ba075c25f83d903a62f9c5a682c288d700c4016846a8753133c0e98be7049e252a0c0c5cb0bae06020f8c1f10be508ce1e082330752174443f43a984660ea428a85170782327401d84bb07e606042b585bb0b9a3742119c3a90a2e140c01d84bd097200ac2238d4704660d7c0ea8be703a6093c3fa4233875208cc55c43e78efe25021ddcd51058508ce01d8d470a2a0f0425e84b9005616ec19483650846075411981d3049e01321d4c3a910fe00ec1f983c107760ea428e851b097615ac2b98ba9001a374c6e843a9993a0eec55c803b1a8e00ac1e08c19097a12e42dd832906ca07540e9824f0f0a00543e0805907521df21ddc3bb15710cf61a1869506790eee64e83c1007612ec2b585bb0776149c36943bb953a00ea1d9c89f109e235c4448a9b11690b5e10c82150b3d074e12681d3058d00ee01d834d069e03546e883651b7108ce28c81cf891a2b520b2cd5102ca01120c9c7831292247c37288ca82cb073c11940d5886e2dfc5ab8dd3001900ee01581d500760f0406a86c70326259c2628abb07ce2ed4360827d05ae0eec6d98a8f176e09346e481d300aa15cc0b242d783aa075c1f38bb500560d1c26382d7157d0ad643a868b1225064e0ea803b14a22d0c643877d049a0eca06ac3c10076) (q (ReplayFast.packedGroup 6 0x606464886311be24740c0884295db004c005839b0c7a2bb2647c8c910c6323c46f4cd78df22662062c5530ce60e442498cd708d21a8406280369c7b1d2470d4e3b80a2012c12789a49c17382c34e497792ee002a71cc8c905ce2262524c40d0822165a4d2ca49058d083e109820f0b31086610a82190b3114ee29d853d0d35180e0eb86030bdd259e07a89a512cd2b860208ae09c6f36d448e49eb8816101c51649a593d6269271accef139e0dd42cc4e33843e1912017c02f0062166a718c24d1b9135862cd8597043a1912572c29915c933be2cd8ca10b2d332e20584070b2d1b8e2cc840f0b351b464a88d6085a30c2418382e1103a19846e5822f001a00246688cd90cfe0054168822b03161b8c3684943853233ba49acd991085232e49a89431196226c441886505a208ac0c586d094a324cc4a489411132332c4318c870e9616b45284cb38aae156402745a78b4e235465989209c5f004c59c4e2d97d617ba6ddc29d1b7538ae2aa81d717d617ca714c1fd0aee0fac0224d998d0620ea0a3ccc7048e2a142ab81471b3107f62bd81fd0aed389e481893311be210c431825f113108ce71380f304661e5c0254e2780a2014c015423985422b9a0a4c23905ee0522710c041007e184a55bc29d0df22ada59ac0a105360cfc59a4e15914a22f44478a9b10ad384e2ec808a998f1564663473f8e7e0b12665c933110223244318ccb113102a60548bda957b2a940558abc896b093425a4485886211942338e15071a3882240c481119a121441844818902121c4194c83886211942338c831c253896414868710850fb64058898878f0f1c1e283ed0481227612d8b17113924be2ed808b85422a3a02ec05d0115217e5a581c890b7217c497885b0b6e235a711c2e716b92ad614c8ab49c432f7c67ec4cf19fa132270fc5db0d35335e1e2834f19ad016e28a85190016016a677c247060233ba70ec27704fe211a70dc27704b53866019807f0e89385e0bd85789c2b10c4232846706a2384e5ef84ce8397084c0e54e0d83fe0b7a19fc9cf04dd05261a2833f020e0522495c92b18ea1f32364c3d90d921332705c29f0955381e14f8baa9c071bf437684bd06e6090a193c8c315ae0c9a6fec30505dd379e0c986aa847b147411e4de5808200fc30844df89be29626f0c57d00b215e26ebc16d0cba375c1214c338b5630ca545c16d0cba375c668422f969600345ed881f045e2a2a6ecc6fd0dda12f46e587b50a3a1b025c6c16d0cba375c3da4a4997ce078a502c419140924f61c08a488d63172c5c64651971a24ea1b9c51d06121b02099c1330a650c763e287a30f1614dc358831d0ca1015e02b8dd706e605b649e824f01ea05b26ebc0f30f2e374202bc3070cc20c2400680569ba3014428e802b0479372e18383090f69371e2548cf18bb633c2015c3db005524f631c81dd127a15846e2c3db0be933a6123826d19d209ca6dfc6af0d560b8430a85349933158464c4db3894a1f626d2c683117d2e362aa8b8c9b37025c40b4d8394621d345114d71861635c2334c5ab13dd019e33780670cd1355e12182fd1aad337617e8cdc9af70bf46b8c6ed0c5e1afa3bcc009001a002c3bc4d579aae1afa6b0c289105535061508ab495ab004456a469187e209020c0c48703010176007805c80b71464348401780b6005a0d3c30b034d2e6636b8b989a2b16944f74c658c3635024eac24b1a29239e31888e70ab6312c4ea86bd0a42273c2cf8ccf042e17d447983eb1a31278e37189e283c307540f04b6b8abe3582368c2770da11b9e23c8b6a8ad31b3437341818dd615a202ec24b18c9009602e8180802f005c01241a78c7a069a1e6c55f079935be0868d7a9a9b2eac6d243d3801a0f4a514c55514511ebe2258dc4866304a4198406180260182298c6cd0a61127624e87ae9a8b11cc4ee493d8c7224f237ac5130de901960328c9695bf04a456f4d4183fe35c2516c55f1459343e2a98d0e9a5b0fdc3084aef8ab22bba62ec4791a890ca62158d2c854b0a94194495186363502230c40d08c118262a98608904b0d3462e461b83fe20920c6c7090e0a25440c68702832f0bbc0cb830b0391063630d818d0b0d07562ff81d49957234c45a886d170e20c2449cde11125044e249846702261192547c4970d41236e655887c8e5f2e144e28ad281c31cbc07041f784c21bc434d88db0d7a2a3c3608ce10c7207da46dc6bd0d8212f431781f690bf236c2d785ab10bd236e46d85ad109d350e378869c8453129c1144d4199f60a044144d3f8aaa24ea62ccdd318b217ca69ccabb0d89349e084812a9a4305642bc4d1d85422eaa685c9c514452c6637d84a71631288e1408a2299f709dc13d882e83ef10c424981e7024204940fb84ce99e30a843504cb38b5e2162655c86b0dd621d2555c877108e2aac4354af7802210e457b84ce98cb029c0024c1592ae1e7c3284bf196422e1a130c261129737ac499480f9c1a2fc2130cc9d07822ae401185d304c23094610894b182a2c6c64e83c1157209844a58023184a30842e9868710fa319437886c10d7a18dc407494b87822ae40118c25184210ac64e85d104c2252c2e985a118260a1465588b111be218c4818881123a23241c084790596323c251844d08a2351c040893b0a0a2d240bc879099572ae40118c2516362c0e21585550a0a) (ReplayFast.packedGroup 6 0xbf62518937157208e454f4031803e00c40f3c4c1119100c6215801f000e1b1c37786ed09e6145c35a81e705fa15543f48b91006222c44a0891d1132210c48188df026e11f45118419184e14da018c42b003e001c37784f30a2e1ad40f382fd0aaa1fa45c88031122a23dc44788a51072234c1718281070229aa018c0070dde1bb428b80310856007c36384f30d6a079c17e85550fd22e441b980070dde1bb428b80310856007c36384f30d6a079c17e85550fd22e4425e84c38d0e20a225ec4bd16e21d643a48a231ab112f609b88891116106423f85370f161dd440a42fd85fa369446442fd85fa22c448e88991086240c23e8d8285fb229c17e8db086e722844548885113e130c41642fd9b3236f45b887590e92288c6ad41e7803e24ec0f388c2848710ac24f8b9106d2347c2738c9104820f0a0f3c0070dde145c36388ab10f61b4444a82e3107e23f456b809703ed013e44c82e30ac900c64208897123223fc45680099a162dc2003cdc1097a001c0278ce5156a0a6434e82610a36147433d4007897a0bf401880071b82007c215837302da12d40f38c190d821afc32e8b8d15160a1439984f30a2e185400488190ef2003409b8487048600542d5841917861e2c29b41e79b8210ac25a816d06e612f417e8031000e007c17085070d7a185431b822f19a2002440c8779001a079c40e87c1002a16ac5698df90e95141e27985170a36141c56f8dcb045e3344004881904861de43998285002a130e23e81370702106422f823794aa14da027cdc1003e10ac02786c10d7a098431c869b061e048426784c90bca13a42238e291571013e11b84bd05fa00c40038dc1003e146c28e8507009e1afc30a86391a52336440f87b519a20024006881904861de4399800b16e200542d58bc30eb1013e283801f097a0bf428e814d05b600c401a8dc108561aec1878ab9042e08442aa86790fd217bc2fa804f17d6130c03781108acb22c4464891d1132210c440872f12051306343886a897b370425e825519ca13041b983050cba08ba260c42b1b8212f467284c10d82197449f44c199ca0c3426086bd04c218dc34e800904c6382467b44c1861a146c46344bd800e370400f842b09820dcc0b684b5097a16842b28c190d821afc32e8b8d15160a1428b861500121ccc33f800d103a375c00a822b0d16015c1e987790702106460a45659b821304003801f0aca1af431b82d08acb146c16844c18982126c28382610d35130600f8007124d12f634d869d076b128c15142379676145c35e848d076a2d5a0f0cbb707aa17c2003cdc1003e12f46b380070c4227ec35f851d0a0e0b840f085d918f22a1c34e8067094609d411b881919b2090c3da8733103a207c09b80970dca07da0f0cdc10c421afc17089fb0a3a001c6b384bd003e078437e8e031bb208bc3bc8cd10cfe0e040c585af103a319c39d874a83c337044fd85070a3a359c0f08ab887ab2edc2b685f485fb128c603425b8f2a30d211acc9d150d001e0038b3a83ef096c4e28d8a839f21343ce888680ef0d9459c86991b25013e2e98d7304a100c624f8e1e803f1bc4635801f18d201dc00680091696002c027803118a501de28d89d2809f1bc400f8c6918d6130200fccad0de2007c28d8bf714161af40fb82610c6e350c34d829d093e073a00fc077003e19d40278c6b195a1bc400482fd19ba08d436086bf0aca145c65083d319fe073a1e9c5d11321073e49688d9112a23f442e879d107d01de63586f10856073c28d8bf700ed073e0e7801f18d627a41e9804d0ab236e21e9c01f039e155c6dc41cf803e15542b1856117f1013e270849b0a0e306460f8c3e803f31ac378842b0cf2013c007824d003e002c28d80778d7a102c67b401f8de231ac0278077085619e41268159001e073c65682fd18321afc109801f07aa1a6c6dc85790af63794361844714f9007e62b801e80ef3374005851b19bd013e215867918d61bc4027807707a6183428d8bf30d7a139c57b460d88561bc4635804f0cf201dc1e9806f0022073c656800919fa0bf428386bf046a084c1ea869b1b722ce422385ce87ab10ac1ea80230c1a01621eac45308a2315453343d399ba00241a2c51b1379013e635842b068a146c02783d517ee33da1a2c42b0cf2073c6358cad0de21eac1a28cdd001a334466c8c5b002a1f045798039053a2b3c5408d43187e0f4c24f85a10e661de4370841914a6185435f82f504a1294e52989ee95e7207c6568819001a316c3e08097002a16b4141818b04ba1d2c4b58af316621e743bc4b318ba219ea49ec47d0b5a24f2579c00d18b61f04378869b04a2127c17a86bf0ef218544f747ab98d61bc460982fb052e145c35f89df16610d166358cad0f560a7461f8d8d046b0a7437882fd1b7608d43608345020e2bca3d5c42b039e31ac65686f11b1a0bf40268c190d821afc28b82130f560e7468d8cb11b71346e21585dd1622008c25d8453089a315c34c8d948f5732b41af849f1b25073e6358cad0de212f46b38d7b156e002c33f8bdb001a00243bc88190062073c3e08d1b19a20a3c3ce87aa851f0bec14b828e8f3b0e043ce4d1b8b8235223cecd1b03161e72635c6f10a3a31aa636c63518d9390e1cd8cee86db260c59c817d00860db265dc19f053232ec5564e418bee15dc1574e3f8c6a17d26a4c6271a91))) (q (q (ReplayFast.packedGroup 6 0x1bf60298127084635aa035c42908a2364c0358011130e37b423446dd812e11f461d4373894610bc1b946d18946035c069845502122ff2361c5fb19491aee3b2877118b91a660aa8b128cff0ddc4db44d98df2271a099c4d90265136e26d890f123a134c478467d8b8e32ea33dc64d0f7e2a9a333c1270a49153e2a989db09060be41ba43578cea19dc1ab45258a4a001c29543b9880a10442a742138ce215dc02a82130772199a338c57715b219c41dcc3b9166d19ae247894c8cbb058c33a88070bde0fac2fa460d8cee1eb2305c68710e517960af86770cea1b8c2cc86350bbe2dfc00545c988ca11a428f852100e600b45ed8639100d16e631b863106e107be0f787208b3b0f0402b8c731849164e31c8aa28adb05ec4c2451d860a1b0228dc63d0d79145e1a8839a84b7096c521450581e633f2278c60b0cd512162a985b90b2d0f5670a8914875f05740d4437d833e367a00bc017075d0d562a98d10861f154c6a942fd8b76154c67742d78ab6171c6364007800e3092089c41906fa2894089853680ef172403b41d983b223b2167c05100aa368c2ad8e3485530d140684263833e352a121c1e317c1068618581a1049209ca118c5f9110108be2ea8d64844b16f42a981fc8337190c09086c4832f154c33c416d8aaa07f20adc8f71a2a244a015c02b1101051e2ac81790af1044e0988224800f001c1e040f7923a22c44648b85110101964a088630c9a232202bc56f00b1012645a88890fc2213a015c8b10552232200fc87510fa2894436400d8aa60d946638679049e00ba003c00d000e10ac24f8d9d15710036003842b003e145c4c38d6b07320e5c006802b0ab6368c189803b1c6900ae36e83df19fa010467a400d800e145c6b58397073212342158e31001a259c552401f800e007c21580491b82156c318800d00ae146c28e802b199e22bc16b89b707aa17ba02bc6310ab6368c02b80650736314c2cb83cd04361eca015cdc1001a001c21589610c62156c28d851d0fd22bb46678453185201bc3ee400d800e10ac4b086310ab612d40b6824f090a1fcc006802a80ef06742ce40578c7634e2026c6ed1619012e31389748093001c21580311b82156c318896117122a143f983db15961f5c6b88d470ffa21fa018c2491b9100560cf81c8800f10ac01880070a2e0054089823d1571005600385171ad61234018842b17ea0c14542835502b5001e01880070dda1bbc00a8ab9093e1f642e883691ada334c1214039989209ca00ac031000e1bb437786c7003e10ac00a89331282232448e890311be0e0423c85ab00720c3c5c188b1009215540a3888117120b2c3c88c8f06ca141414c8056809300540038039061e22c4377891d1206237c23c8933070200c437686c7003e066c024829900ae012a024c9411266237c2d588c9191e0b2c4404039927600560188255000e1bb437786c7003e10ac58d822f17062ae42aa81470cf22e2402482990d2a098c42d8077167219740268d9717361f7c00a80390ea61e143e08359059e11e420c822b181a2d1a024cab900622c6c2aa8b89085619e45c18007045e03dc35c86b500921fe207bc42b0aaa00c45c48b83045e2c0c1b28c1c8097001c3768031085608bc0cd82310d42012c215899b088e325a025c01f0062001c376842b045e066c1188035032e1bbc2788043007e108407b839f0e3615b417e8d97173a012a2b6c30d0616217a118c5dd00ae09820cdc42b000e00c411786ed09460a6c35085dd04c2146c28e86b90d6a1f9c6f7858d033608c46a3422f84aa0c140b684b50cba08ba2b2c287104d13c621584f0847b09244b741478062001c21584a305361a84011844d08a202040a382610a36147435c84bb073a37bc5888b7d0099051e182814680af146c28e86b91bde066c138826b0496277a006c51b0a3a0032018c03100ae08f4187c42b02da12d4187848519b108f649d8057885600c402b8cc716361a1c11e4507894608e202bc031085619f425a823d090a1a2c02b44858856146c31b83d90efa133c2b087f4847b0c3c0b6842b047a20742b0851b0c6e1df21a2c14b020a0424227430f80a6374211ec16d047a1d8440e80f5068908be6e8822e81e321b434588d48063001c37686ef003e00c413080f109461a84150892681e300c4130842b01e212345fa8485157207062aa8d1e81e3001c37786c7003e03c4027c8b1009e2322078c0f11572127c0188261000e1bb4377801f08562e441b482431a3e139c228805315761554659859315ee1b12078c0350062098400386ed003e10ac55c850703821b1418786430aaa19e407884cf097e177c70b430f8062007c0038261006a2ae428381c10d8a10ac58d85550cba18e44718678838310ac55d81c1024212fc0bd830f0aaa181c2bc430f824205fc67e855703f9070655d842b061e273c0e082110d2e071c0bd84bf1a8e2392283c0070dde1bb400f88e881e3155407380f117d6348412844bd8022004c1288a1a85fb1b1413081cb0cba102c26789e519ed072e42f8ca10395070655d830f139e3352018c0070dda1bbc363801f0a2e146c28e86b90d6a00c417e84a31102336447782a1047233c4350893b0fce16342748d4717de08c40e08c7a84630744118822085fb128c21582fd1572155433c87e9089e0204042825117d6338a1b9c08108a1) (ReplayFast.packedGroup 6 0x25d2051c1290d7d00b6051802c9123219c34588908ce3126c61242138ce2084c2bc4191892617141c881910822207200fc22b0c9221b42db801e96071bc46544a979a7601040848d02829301440a447118e2214e2140c13705022a5a52cc4f514b1269e2e889a695f721c414584f9000e220a57bc097050628c43a68b1695df0ddc5774af393da24ea552c5b715491c7638e84b295df18544db4a598dd62962576c6d714d9205e04b88170db908fe2ac817c8427084c0fa823e95c70ddc2df45138a22144a56fc55316721a741518b5310320db41ca88ae95b3060c5334ad78b6e30d2568c37709052b0604685a2957b10442924aa78aaa17fc58f4aa5986a1efc5364aa38b8e022a54fc7bf0d552a5e5d985388a27144c4634a3993de28e462f424f849e3002548c0130abe2c4a545c49f03812a262aa85770af231643e98825081617ba540c555096a27b459c824f06ca300253ec00d1671175e350869f0bae1bfa533c6e30b362c4c4578e2e8b23004c0078b6f0b2215e2311c6230c4a231a52fc5bb1c16264a44ec05311390efe2ff8ab8876f0a840e38035076e0efc1ab4a5d8ce617bc20585f287d717bc2fa83eb07b9101e20385f4886b10d42198c0090131af435f8a970252231a22ec45908ba13d4404403d860200f2524c399149235aa0ddc22b0b6e194c2fb81ba94a72ca462e4317858a0afc090831694171f1465149f98c7223f229cc6eb0a7127ce43e882910ea236c435886d0a73106429c49e990da351443849e589d230923b7c49b139e113c3d6876181063002323cc970c8d11de23b8bcb08b508be3b089328397077c3b741c9839201440e541ed885e10b4600867306d208ba0bac17503da373231ac1190221088646381a31aaa18d411049df8aba0e5c4eac4650a162076234881d08c9273e6998d7c85e70bcc46349bd9b1e167c4de89ce938f16643718644938b10e421b8c00937b04a4548499b81ce13321a1cd5105e60d0a314c62b0c52231a4c8c4ff121d25be2ad8bd892cf1bc44cc45b3925216cc43144998932256a49fc155035124f661e84fd1885098e185830d04c6231a489c9a30be900be1be802f033e120c1ba812504de0e5c6cb48fd8a42147c463487f9a8e21fa472c5d31a85238e37a86ef19ba2356463851119bd0eae2db870f0ed228cc56883aa8d471bec35148ad8dde1a6a455c30d118d229e55d86bf08221b021fac3f50899227602a8316913711f452c485f889a113c1fa8640878f12341c885c514be2bec1e3435396260d4c2cd41bb83762d645a34539826e121c29c4791808605f22dfc5bf0aa6166a0f6c1ed038d1cfe0c58b5c8e772a242c545a3988613fc592446b893e13621c6c4ff147908ce235869e81731a3455c891d10be2324421889905022524173819311021cec61686ff0b961a8415180b904661d2470d808d1276172c21486b103821c6a119c8811086226417387590f8a2b8c65182c9121e24ec119838c8a2b0e0438585a288d71a842ec86fe84670c4c28c8232871b10a428a838d096a33640ee846b1b262af4055871a871b10341c68c828a2b119423485190a2a2f7c5ed83a30e7d1d1622883f3152502e62e08275156e1d14214848d134202e454384510e76003455c474591322adc13a884312061d1424d8697123a217c003890f0dba1dec3a789b905c225923a2c5c10e8902e62e080b9156e1e4413a848d13422a1c39d848d085219e4523806f1b26225e1b28ab88e77064c39d4745950e272c42f86f7123902e613a884300fa226443180b900220a8c37c8b3b0d36240c237849f012e237c019874503062c4c3c8c553157102e642188990f2202e40038a870c4e243c237848d0936165c2cc8903123a0ddc0c184f513ce22023c8c55d0abe1e4205cc07d1132218c13a884305461be459d869b120611bc24f849b012e237c57a803301721d1439281830ee2166c1bb845e90bf14bc1a4c90303260d22410c4eb1581091603382451b09207e04f809d12ee00b240ec463024e33ba40cc553136e34d42cd40a9806e0f22017c483072e067c2df85530dc60df44ea802f049225ec57780a8902b0a6457341f18c36043c2b083f3069a07c4022480789f213d444d800711191fe62148a9308a21fd61b584ee8fe712342188c73089e1c6c3358d370a3229ba35dc6bb1279160e11585ab083200cc09b85390f161e3439c87670f4a28cc1d6858318651f8630b85ab0fc11fa627f89f28fcf015c61047e1991a27ba3efc9b7072e2dd42a985bb16be05540de836c8fbb126c5e34245848a010c11f47c1807e13ba3dac94909ee243a1a4c84311920d2444c47b391ee240c26b88f48693252457a8348870f20844fc4349904227da0c2c84310c624744648899121e237c48181370dba00cc04b8bcc811f15743d94001806604dc39387490ece02ec0c283ad168e0e1c047834900011ece1a58c0a8f0b0e6c6bb80550f090a965ad82a51a551eae40488f48f2b223417388ba8f0b18a46c2477d890a18a417e47798d0e21b2335c71b0846014c69b433f85361c1c5b280a10cd609242068313067d1d864a48c870d550b065f38ced05811d4e4fb82e71c7a1f1239dc949123a210c44c8881119222c45c387338eaa26743ac874914ba2cf444e472f8dfa34da390c875117a223c1738e1a8e3712342148bd7130d)) (q (ReplayFast.packedGroup 6 0x128c0428109020e03f422a844f06ca10bc60081cb124d007e2fb8d5d039a02bc00f814d020e03f408d811d0d8a178416188e8815f3204057401f839a007c12f81cf1169097e40381cd07ce079412f84f5122a215c3ce883884bf2154485825f106d073671388c8803f142400e81e5039a0b443bb87a5003e073e46081cf105d007e343801f108d079646988d11062222445a84d7035b11f452c41858bca2fac2ff85f707a6039c00e885b030a1b0435f84f30c2a18dc55e8667023a06b40ed85091ab200743bc81cd1bd60e044ab873b0f3e07943708a2683b7021425180d0839b11bc23c847f1072021406841ad92662264431891d1206237c1c0818b08f21cea0c2cbeb01ce0f4c00e85e500b617fc2aa82e1035a076c0c282f519ba0bfc46386370d7a13cc20485090bea07341b989330ae32264271c863081b240c421879d11bd0dce1e983730d0e21d4414847d10e10dce6ac82d10ee61dd4398878b06e6103443a887310521b8426b8b3e881b138c454882d109630ac442437390da138c44f42d1912636bc22d89dd012e20c20c2c3d3003a06b40ed8beb01ce179402d85ff0aca30b4237818511d217fc2aa82d10c6e1af4204840d12fe17d45888c01056e20020edcbeb0aaa021465684a30d3615c42b7880306e6115433b842d1802186c081810902ce072c06881db19f117965f586050bfe1bbc4718461061a309461f84ed09360f4c151814116550c36672830d11a91546276876e8a9b222c48188fb1142214c5f288b88a571bbc2308309060e2352264c049113d118637786c10d7e18e4289445d8482100c21bcabb1afd094627f888b05ce22e2076c5490d2e1532075c77508b9039e2468429167615bc401408988fe360a041c94911622264481886315ee210a02dc3c10aaa016c612842b0c0e03b421b84a11a8e02240038beb0b762e4433c84610bca09440758083097e113c6d480e70a5512865c48b831801123e6178b31132511861ec863312261b8a073cbeb01ce266c26485df08c226da02dc05b08731a3c1e0405b8bfe0f9c044860717d6016c61280070856351c0428adf0942128c24788dd128a251c498891b0fc2240202dc05b18490c3e1de898e832b2ca444f405b8bfe0224076860717d617dc6a38437061e0f040ca848d00b62e3a0cac94b000e05142158b91000e09f424e81950871127630b855112390c3e30380ed086e351c21580070bfe02245f5805507822e441b8830f093a252448e8933190e154648188df0e1619a224ecdeb0856181c076843717d6351c5c880070bfe022413e85f7087206546d344399166227c45287e111410c3e215848d1b521fcc5c18d24832b185c2158b91032a1f1c3d286871b6a3224436419588561aac3db84f3143a2e3c0758807047a3002044c089078105ce0bb81948017309421c8607044e2fac2aa842b1bc6002c4cd849c8017181c113842b1bc610e400981730bc6177c00581a30aa21134244830e8aa3155402b85750bca059a21cc607044e03b45f58555184a10ac5de8de3086e30040758083099a308c5df817300ae390a21bc42b07b60d9443f40898c0e089c044800f08721542044c607044e022460084370aa31dbc61240898112181c30286410fba3092044c0890856309224ec8c71aaa38fa044c607044e2fac26684c90bbe13cc281823d184a12743ee8beb020a181c1138de301da001c30285ff01122e44610849b010e22bc2a889b70d8e1bec0a282a512f2373c15287c50d0e1d244c740ed81da309259ac7971b0e25fa076cbeb01da181c2158d47099a0f6c127c9ed02c3093412740058cea09bc0b0800480bb028414d801d00b92cae2a585510a22021a56fc08509d2113a501cbb70ffa31842f6434189de0fa41fb85ed0682163a4dec7db1849258e51d89628fff10244bf42938b760a4c3ff494d995a30923ffc9931a8216ec2a98b5509462b7c5958a66892b128c612409d8b8a12540c8809d1af1118e4d58ab886eb004c1cb881883130a6c05081890cee280c21a41898536125c0c4894d0732118c09483750cea2cd2231c7ff08c50dd624b894d073206240948b3506ea092412589bc88c7363c231897a945704a471a40c58722031451584350321275e62089d6971b1384281808b171d2e162468b3b0d422cc614e86fe8cdf171c14c866e90572cc441588670512221a5bac86b05ce220a403c88f100e222a559c4a3054230ba280c431092e027c28041918322274250cc5c705322acc01880350cdf2f7450c81f5004106fe2cc81bf0cdd2dbe14c8c2e93a7083c0e3451b8d82274c28d8309118d096e29b8a551461086e375825a835b086c0d64b658b962a1a5afc6171c452d6e2c0886b108e220c5b08b5985ce1cfa09ec053027a143c69d406380c62a5e08d8d3a8cfb19dc339867c8acb2a5c417856510512a5e54b828d0512213254bc86b0522211a031cd3b152e018a5abcb85163a209a28fc51f1a192d4e4a088c91086247429c88de969718dc31c88c6819f033c1cc8a2c966f10a4612458f88ca11a4093858f0a5210242f64b3192a233ec4354ae98ab6312c3188a7b025214944538ae9081a28b2594c82d090e229253bc38114ee2772432c85509fe2192592c79d10e110ee21d8c2480f701ec6004b1f893e3092145c87110ea0a2c4358d83105118be46385250c5e) (ReplayFast.packedGroup 6 0x1b6418e449d893a25222e4c0070b911c2e3548de685a3115c168447188e227d212dc47d04b51b6e36b8b5e8da31bac5ab42818dd60a02263c6eb098d137e37284de8753001c1d4468f81f21dba336c42b10fd023e009808e8337048c0cd408b81161b6a17fc43305fd154607c85508cd71b643af40ef81de38ea320c6eb15ad182e21a8d248b7310ac56f45938866277a01ec2470079160e3188a34885b10b43d6442f92a6383a07cc42d01f103a60748c0081c7038c60040ef81de3002053c0a7180102060408c0081eb03d4600406f80de300203cc079180101ce0398c0081f310bc600406d80da300203ac0751801004600880f8801f003c07c40ab801e02aa056c00f015902c600780b08aeb0a4460244c78522160a19fcbeb14b908be420882f104e2c7441641e582360f020b3c05500a214942c94143921e247427a89028237002461240e78f6a08ba045c6c7159e0a12004c01f0ba6016c5f586050bfe155406b811b0012022c246806b102a0d9438d80e7170a13b45df866b1a6e143c6b540e7998a300c2e44009803e141c004404f929212744994009803e035c2e9805b17d618142ff80090286126c40a88ad068e039a004c01f01ae174c02d85ff00122ad440a86c708de07944b380e502ce013c486416782ce0cfa0f2c01f001220542378ab50d8e046c2aa8a8501ae016c2ff85f707ce38dc6ae845d09ea07941ea84998ef2237a0f2c78b0f121dd43dc8c7f032b135c12f4009803e035c02d85ff001211bc0ca828507ce38dc6ae81e508bb21cc343890e83cb13d416887750f160f540f288de87ab13d420c8a3f0a6e135c0a64195801211bc00f80d700b617fc14e88e504fa065448c833f920e245446988f70fd2247a0cac5ff00b6007c06b829d11ca09f4072800908de059e027890d1222242c46887e111e9013e343887d110621e443687e910e1002600f80d700b617fc004829d0f36239413e868701c9002671b85ff00b60f9c142811b17d6200c1b2801f01ae093c0278ddf0012222c3d988cf106a22e445082e30501002626184c1101600244518195105a135c52c411b803e035c2e9805b0bfe1554214842f085a141c60081770af60d6421e881515ce0a7408d88ad07ce059c499889911be2474421890308320e042d58487012e2e7a0b3c3e70d0e21cc433886d10ea21c4435882909ae121c52c411b803e174c2aa842f085a30040bb857b087a1a6c3638ae7053a2054283842901ae016c2ff80e781ca05146ac833f098e1f143ba82d1098611fc3bc40e592822524499890f11be210c481847f0fd1035e2e981ed1515007e5f583d5184a039c276801f01ae10a424c401f81ce16e42ff860517d6007c1ea8c250c82117402d85f70aaa216c072811b1266321c33687bf00c9046e2aa85ff0c0a2fac02d801f07aa309407380e50b72190422e86070aea10a42a88167023515d66ac868f067f13fc305411b801e126c2768429177e046c19f8d6b1b22041420080ec82cf0f5412485550bfe18145f5805b003e309407380e509da16e4320845d09e61a3c08d8c730a1e142c2ba871b1aaa099c0b3468f90b6356434787c5146e1a1c43c8b6113de21b2347c6ab1bee2fea072c49b09da091c5428a1b085210bc60085e501ca152404383ff080a25fa072c1df048e1a3c08080e5057e14b46c387fe8d1f1e5c59a840908e9179608380fd0395039e2dc85ff17d6007c1ea8c2500b61bfc1e980e68b7317fc3028beb003e0f54612864108ba016c2fb829717aa179442d811b0b7224cc4878c8711be28e448145b990b616e208dc429091a200c2b786a081cf2c2c073811a8c831b1c13e834707a6050a22ec01f02890f5661283d508ba17962e8849f06d22a2c7038429006e2fa222ec5ff0c0a2fac1ea8143003e016c2fb845c82871bec276849b02862f1222ec85b04fa17944a089491266243c64388df08ba24722f2c27d10b6369c2dcc68710fa21cc5b0886d10ea117627b8a9f144d0f5600f85ff07670ecc1d0868706e50ece1a38a5111960ecc46288c110d6213444382790e7d0ece4058e1d0d0e2d6c43c43a19c7225221b9cb7510cd007e00f8c2485ff2bf4232424b8de233740e78ce10a42231a0e7c6f119ba1af4360863705fe231a0a6c91d119204dc421401f97d6155400f814d198a10a424682490496200c1b28c5a829b007c2f2805b0bfe035c0a684a3023505362ff85e5003e035c02d814d0ade1a8414d811a829b007c0c280d7003a17945f5814d010a0a6c368414d803e035c0a641858de2265a0abca270c9a22d20a6c5ff0bca016c08dcd5d023636d4343887d10e621e442388290d7621b208dc9411266243c431891d11be1aec42140d7999a174424f8369006e2fa4545401f8bca016c5f586050bfe15540c286f1003e17443ed849f06d22a2c1518b390af610a4216808502ae115430d8103039611741e18d190742103c2fa401f80b62fac3028555003e3314214848d10061c6c1b2807318b617240b18d190b7217d200fcd5d0aaa17fc5f5805b0bca061436386f1003e128c042801d0bee046c0ed80d7011a36ac34a81cf05b6053408887bd15fe1344477825f9bbe1a9a0e7cdab150210bc2168c01016204943cb414d8eea1d241d983d508f230ec42a890b1146223454d88ba823715542ff8beb00b617940c286f1003e))))) (q (q (q (ReplayFast.packedGroup 6 0x21863b58d0e90bb001c4a4476b893e36741b480f902aa2842329c90f123a1ddc3ba87a50f16194c60b88631566136a12dc91d11be22640a18843029a096a1eac47907a91cae14880330b6e04dc24384190e561dac3c780bd168e14e403e8a1e907f0a6c28147e58af6055459c47df853e140a3ddc8c311b2245c29c883e8e6f10a42468a9311421142388c2e305011bd627a889a8ddf2fc433546df9362309236bc4a3068a0204068469590e620a443386dd0e9a259233dc6dd113119c645d84d71191191e24384c68c3b15ac2284331848e326419845eb990e24ca198c42b150a2e0c32380f5007a13345f988c7066217aa219c49108663404234850f16d10dd62dd83748c1700bc50c45f98cee1132288c5110dbd14ae23f8c9e8a432dec1604513891a16ec2e8806a8a230d1c03188608a1b0da42e8849f07920f14200823e89bf370c6124463870211fc22f42a9812e0ddc63e8d0484af2ce42bd857702aa195c53a409d813a095c24b89931356154c233852111fa1ad453a81970fbe068c03782a884af125c4c680a084630f04000c2a310ce21ac70e88470462137c43882570002220a12bc82910d6118c4368033000e018c026887310ea21f409b8487045616dc286848d10de134c4f9878b0f261c9c39c8713017628cc12b8bb88a1b013443e806310ea001c43989ab10ee22042fc84d70e21137e433886b1052118c436843b10de137c0038063009a21cc43a887d11b613d409b825b8832096a26fc82910ce21ac231886d08fe025c4418373070e137c43a893d093621cc4d58be310f5137e36386d7161a21f2231c5c50fca1a84437846f09261294438887515f6137c4404231984a211c43382a310d6387439a8879031620a43ed886d0b5e00cc3ce8871091a01ac4d8871b0b96023443e8a3318361cda000c2a3184a000443c846115721f6c2e589b11169000661282a31052219c4358e1d0d520dcc42387d10fee16043f2886d084621d41c3848710e208c424689ab1776283443e861d177210640004423984a126c2314231854620a4354837310d6211c286842310fa1b5c35687c70f961e943898bb910ea12444d5887704622aaa286c86710d638743548373108e21e4440886703161b3c5ae446190d61aa443e86d708c1108e151889f177505d60bc8559006a02ac02984230b7626ac2bc82a303f235cc0cc8174877305ec0e3430d8b6a32f430541479a6e2da41b7845081872ae4050cb3707ce12440318239014226d4350869b04520d1c13a830d0aa627542c98399114a0ee406184d10a7a34cc233809f11c2231c0a38179034617dc3dd8a751c0a1854286886d10d6211c44085b713c5030e03184910d42154c2c98b3713aa0e6413a8229136a08e454980c3010a020428789cf118e051c0bc81a30bee1eec53a8e050c2a1434436886b108e220c2db867a8a1b0a9470286871292232443188990e662c721dcc0a1092208e4114830d0aa6164c59b836d1306056433c432d82160b0a061c49108ce030c076430d89221a8413a89b5061902862488239003a2cdc19686c70df61a541dc80a10a1907ce0f982c28a1b16ec0318a510d0e1186435887910ce38745ad43b99402119a186c06306190cb65a08491047216ec584806309221a7c13a830d868e2944343887916b6219a031cdc115721bbc0318b090ce21a7c14f88ad0ba2264c348852b08c2046c2aa88a711e6232a031c063061a238c377867115721a7c4c986910d7a1b0466d832d07710c363388ab900c6061447186ef115a174c2e889930a1a144437a892d11b2217441f8d570f3a2252031cab90ce222b42e886ef13261a446e0852b08c20c3408d8555157623cc28980629197144c4638053152d022646f8089108522d643388b390da20a459288469153154c2dd86270b8626dc0de88af1421229650b808690d321a4414828310cd0bf653387bf00aa01440d18e4305fa228e1a58b388f7f2cb45334667830629d227dc5c713b511d62ad8247150a304407c8c7703be27ac23a88c71b5a25ea147c64d0f7e317a0a4c5c10df20a5c0a4828f182630dc208866685d30ba427d48a187e6321244fc48d1849224e246829b00d5202625189ca8b3f0a8c586451b8dda146c20188088abb28b405382690aba167a40fca3b13fd0be61cb8399103d0bde1cb8e0e823f0bdc17c88c68023004408f800e802301c408f80108e3f1c7c47047e385361f8a017c299005d22264738c4b05f62ba242ac05b10aa07bc2bc46a3852e1a8a442c6f914bd21fe24d898c875714e41d5878c90af07b468f48558ab61282425c5bb093e0da41e283c9071e08fa420c49b136500060008758824b04940564837894616d2329c5b70ca520be24f8b04905b171424f86ff0d35202e0aa817c90031714218819087570a4401985530e1e0eac59789f080bb125c02e47ff8ba22782186c30d08c11a462e5898a8aff01ac1b28241814e1c6a11fc3690d2209044f0857f008608fa143c6170dae0a1a3f9c4a3195d1fa626b87788f5b1bb463c477989ea295c62e4233853208ca3b7cc591bc1140e25186a0850f0a1c5ac44cb98962aec5158a7a891312244e4850309c2132c49c475f8916347a071c02d01c601ea39dc0f90cf1063648e84191281009e013818c8e67095439946d9850a323a02ec18900b919ee36b867a863b) (q (ReplayFast.packedGroup 6 0x1c8c3e289d70175099e0c18903123a069444c89e709f221740a1417d9102154c2d08c25132626ac36383f10d2229fc5438609136624744648949003a095c1b287ab0a3212142cc8183161e07d40be8045034a22641518cb90b721d24505890e82fb25244648691123a220461280f9089e05f45788d47020604243da807b11320a8c3a9808d03b501ee707826700f507d601f84f103ea261228ccc251326095c1b289b30c121a442a986570c5618a45a285191626055449f80f91c21146661284291526209c0be80a5007e261c28c84ee8f5730944c9825706ca26cc46f8a8714fe1a4436388631102154c2228705168a1d8431487ab14ce0c4c407882782b23722407cc251bb60204037827312011eae30a807d1292247461281550b2a376c04084691086053457a8487141e2a0c3554761968a154c2cc815500de19e2382c9930aa630943078657010a1d842cc81a51201095e2a9825687e326ac43185530b4230944a085b711be0da44f082250af62ce43e986d508aa06444a98de507e232f406683c883233674215890f10c2185433b85530322240c4f0894113261b1c4408beb0c620514451810b01fe317c42082c50f9623242728dff11611b562a989e11a66228c696430b861622aa2e7c55518b215f22a3cc2506d6010c02089cf08aa32f407c44bf93da21ea1efc5550bd90f3e2b185f28673016c49d41f389c207cc1ef83ff00a6151c2a483391a2507ce270880e82db03d436a40c7818e02fc2284165957203ce1e080f300a210ac66381651a8e12fc5bf812902da114c0bf83cf07b601140f1810b181d05fe663824f01dd05b62158365049e173a0b2c0f3085605941b28161049e05fc5f341658856331c079816d17ce19d40fe85d302ca15f40ff81f282db001c079842b025228740b685bb0b9631c45148dc08a0b065c1cb816082db014c0fe816d0aae1412098c9c501ea1332070c13502620384382450990e221b43ce882889c706c42718145117606c442d85090c2e1eaa3a6c7951c090a1e49088bf10b20a1c43b446390a621944238827109e2b4c3a684628a5721c443988290a5621b2462c2c51c0922f6230868714a120f646b88fb121620f404b847f0b4522ee0a2881b8d960f9a3d5c18b1ac51b0e40d86c282d7206c3d5816a8227206c3d58112804f206c01340258f560092034c81b00d1017e3d5881b00bd1c0e3d58702808f1eac40d80468e13206c384470590361c120c3c81b030d063e40d818e911b0e1c414488b91aa21ea41dc7c5146e1dd42318d151075221e34388469027218c44c893311be12e42d7896c84df31dc1f488c0824b09bc092826a900f17d420483ea8fef004423447f192e628ca3d5c8130d0e1fda202c5590aae23121e1c5bd0aa60e444e8859b078628440aa8405086a207228dcafb10e90c3e68c87f083ef38140fb87c50e921a1c18744cb9322240a0fbc7b7100e1aaa075c1f701d62acc61242d787ce240c464814311be0634329845883ef171c2ad863109f626ec03186c7050a132c586851b037d03ae2e3855b0c620b5c27d85990332278c0c1859706ee018c0038e2501d6240c48e890f113227c444040eb9c4a018c2e386311376156c27d859706ee16640c182d70332278c00380eb1176241c47a87ab111a21cc09b89eb03ee13cc1708da281d7389403185c70c6226ec2ad84fb0b2e0ddc2cc82d70332278c00388bd100e221c447888b09ae04dc23e853301d61e2a45ece250b8e156c31882d7137616640cc89e30306165c1bb806313e622f445c89f110d527ce0318e371c4a171c318855b0b320b5c0cc89e309ae1bd46ac49f189ea27ae23e89e6835b247448788c91132210c0d6890293c7156c318859711fa36046d183131849246647e8da0904722f455b89189037208c40d41f784ee07da4efc48b06d207b440143538ce60d4a4eec1ed1b392756707835f0bf11c1e1238d4e868b10a42518707149e04741a249cb8df22c324e4c397086526ce2de882f10c2195c50448a390c218c445048238d0e208a030c8a300c1089e2b083db01aa2b7411345518aee15e41b5817702f61544022468f82ee05ec347499b86a2195c1a58a12931715546f0498391fe1b8447b496386ca10f4708461d8ce618724abc29d15cd2126434884904f6209a250c555094115b66a384e90ad91b564e286d516861332262cb7f0a4a13124a9c57703fa1842462c08108a12306009856306051e56422870c883b1a1c11841d18c4a17bc0e88aea84a31aac12886ac86c315542bc83610aed0946128879486cf10741b383c88e7f213444388c1118a1cfa1b0c7d306ce0d8418149479142309249cc1610cf106462e28429032124c62a98ad8923f0d94127491b8fca299a489c0bf0e3524463638b41032502ee09b829101752436246806a920326ac53f82a291e7123453f806a828f10a42468d6b08d2049c0a348e78c2a29d2471c081089d0c065428247143603e40ef830314ba0c0246ec121001d2356343870c860717bc2f9840b07b90c0657082bf06060c0446348d182362ae2465c6f7189d14b602a80510a59230e354825510d621e4438887306e6211c3678963187922b637d8ace91430f4c44f8e070dfd227e1e987db0dfe0a7401b850c912b17441b489b1019a2db2395c72b0f5110be395875c84c7098c14c842f1559) (ReplayFast.packedGroup 6 0x70c43a81370dca19243e881b10d422054543827510ce0dcc0a2838710e2011c3a48d3d011a261c27989f70f921f2c3c78713064a0c8c10182d305aa1a9409b8aa10a660f841fd84870e12017a023c6e50eb21f14192832305d21ab41fe820705a6011c3a0822c8387126c348417b984a00b428380b90d0e20a41e582ef10d61684288887d0386018c24d8145102a219c1b982ad10e210a41dc84ed1a6614ec0bd846714de2f4c38b845110da05d41b285ab00e6065c43c43b98852126c43e85070b42256c3478a93006a21b42d588790aa629241dc8d09033a274a1dcc4671ade2f4a156c3cb184a32543a487c513ee30f42798b4d10e5070e2888c250a0e1a1c414886b0b4221d41dc8883000e21cc26b81c310e211f41e141c38d0e30942d083b9110621f4283848d13622054156886d06d22ebc4ef815103850ab6612848d08521a1c43a800710e6135c414886b0b4216ac29c88790f26154c5248713103a141415643c3984a141c414813710e22bec37a853310ce1e2c6b4877510da317422c8ad110f10ee643a8507105221ac3548b850dfe21c455a838710cd0bbe61285070d0e168414e8ab7115a255c3ed89b111ca022c237814510da21f441485ab10f2154c03d829590ce08ee43a887110fa2bec20c8a310eea1e2c3e285310f9a21cc30a8dc100b617b203dc553184a0a744d8887111ca051428387db006a255c2378a2f033e0df414a854f0476258c3368c510c2a2b04439402d81721a1c2d08c2500f611bc24f849b091a128c01681f901c7335c423887510e220a44338869116a2bec04b8a3110f21dec2a98a670e9e2b0a016cc2500f6126c05c8687005a21ac3728874805b309403d849f01721a1c016814503f23094246849f0d0e1684376884710da16bc43c855314ce189c3f2848506ca1e12016c07b01721a1c071886b184a1a1c237849f0936123425188470b4221d44368871105208c457d85af026e15a443c8e050aa6299c12384df0fca06944398365089210f401684d706ee14cc52a8ac8854f185408d83de83eb233c2d788fa81c7309424f80e280f702e434385a1184a1a6c35086c700f6018c4208691028a07d41b48bbd108e21f443588730b5a08ac43c8a090786218411285f710e2185436a8c5f08aa1f1c3d2864f082a0f240fdc0cd006d07d603d86910172038e34381f880f702e434383cb01c607e41e580b901c61a1c61285a1150e051434d86f903f60d941b586a104ea211c43a886d10d616bc43c8553017a14642428599161e060c0fa804500f603e421581a510e60a24433407b830609d4612844f09d2040c439828910ce069403d4289994628ec4e140bd8d361be4435886d10ea211c6128a87028a0d9435082750d8e1c142228b450ec21854413807d184a02046ed8829026e121c01980bd0e4a267435584f308ce2bea0fdc5a10d3607e4423886d04ae16bc43c41f9908e21b42db887c81c716843508687184a0da40718879136607ce4258225006e1b54066845481c71a1c2d08875108e30941b486a104ea16042d6887d09b22a1c44180d703e610a45f488c31ada219a06bc687150e220c26c886b108e30941b4842b12b6347c22888031a8e19d42ab855900da183c267808116c613cc41487d303f615a446240b98b4210e44a280b912662ae407180d710c616bc2d68941184a237c1b4865083e730941b4895b1a3e200c2ac860f09de1e445b140d78b4224cc55c8c250a0e20544ab802b128216ac46f80d71275070e44f800709dd05461b483f707de070c5b1402b8d361bdc01540e38872251405c89331572309424f849b091a128c46f89030972210c2d785ab10c6250455b88c911020a240718899069229ac37682e119d61afa071cab71206247461282990f5a25240c986e705c21394177824701f22bca05ccab9087225142d083cb184a22040718507023e2dbc4ab800b0d2200ae54380b8801730941e58439128a220408f89dd11be255c46489ab04ea2dbc44c89930d8e141c421855307e2252437f83a10aa200ac481817d012e11fc535893d0ea60ddc4878bd109e62c443ee800b184205b42a381f2805730942a98439128a0f2c440811f12ae264c28386c7135609d44a083f10dfe2dbc1d089491132210c0d885670b022e3421485930e8e243c3a18731148e00aa05ac1f9077100ae46488810872251461288b10e6600ac16582a70e3212c43a98a3d016a054412943f1887225141a1c0eb1275047e6128507108611bc24f849b091a240c10989410116047c44c81c9000e26ec12d41c99206025c13d855312922bd4518877b0eea1d3c3e2825d0d56060c473411f984a126c283849f091a084c045817d01f2240c01a846f0aa60a6427d819f09062f7430a840f150a258c0e4817b023e259c3368c5112922b044874213806a154c55b81bf069228bc27d865f18f106fe2a9804d0dda189c4548485080206fa0bec1991521038e44085530b423094431817d08de127c24d848d0946237c53385b70fca25041b58365089210f413389b70efa189c57a802d034a05542c883490106261432b865b02720d0a016c77d0aa620644aa8e0f005a2d9c071826d0c1e1a5c109426790c6309424f88df0946210c019848d1206126c48e846f06ee0e6c02a82670352383c5b388c90f0a1b1c34b86ed12922bd422c877b0eea))) (q (q (ReplayFast.packedGroup 6 0x154c3f283650106047c65b407b957230943b5852f0a0e2adc0cf81bf0426051402fc68705a5011e55c855307820f2c6128a75008e26cc5338a911626017c39d8a1515aa195c55a40479572154c2cd86e3001a14bc1e083cb184a00bc005868710e6001c21584c51142351c45781fc805f154c0f98c24801b14bc55c855307820f2c612800d0eea00bc023807b03e601ec1e583c1001a1dd401780470e922ae42a9802d184a1dac3f283650106047c0d480d102ba37040aac6330be9047e612811d84063842068cab9184a1dac2a987e506ca0e6c4db861501060dac0c183e7070e12b42978819196e05742c88dc9087a1a6c35086c704ea0344318814516021bfc35587df066a0cbc3e487cb057e1e3c3898e0503ee05a444040d18d8e17dc55c89b70c2a0f9c2a98d610c221bc435b81ff02ae0afc3d08a990f720652041c05500a2390a03dc3cb078200343ba802f008e12b42978ab90aa63094214848d032e05f4708807b02be32dc03782190ff238fc01f8de5101615e203dcc2507962ae40be8553078210a47088a49032e2cec0068775005e011c256852f14ea01ec028863d0a521bfc4c387df074501ee55c83c10aa629d430a8c2516761b1c1e583a708521d7c0068775005e011c1f384ad005a0d4c0a289c709ee1aac54487c70bee1e945138498808f12b42978ab90aa630944d9801d008e2cec214848d1362065c0be8a49074e1bb437c881d1c220a8c18882f9130e14a4028811d196e03440ed880f02b22612023cab9184a26cc256852f0aa6299c3f2804711be240c0a1847908b20ddc4db821d00ca258c21e8cb480cb2ae43d58518808f30944d9801d0a5e1a1c26b81b310da21ac57d887108f21b9422c845b06ee02344db86150c4e051435587c90f1e14cc09681371052128c05e80d0805f00343ba852f15720f041e58c250a0e0194702808313662adc01781bf0426064c34384d700f620a2017cab9184a123401780470055020e6128ab90a0e14bc2a983cb0016022c1f3868709ae20a403d8429091a00bc3af895710ce21b43e7871110d501ee438847d0dba0f0c433807b10d501966128ab90782141c00687750aa60f2c1d3805f00161a1c43888290dba219c33e8a8480bf309455c85070a5e154c4d98ab7037e084c0bd81450d0e2a14169400d895a14bc55c855307820f2c612878b0f461ef43e280650ed6020c1d3811f0a0e05ec174800d0bee15ec0de8c9b15ce1b1c2378155156e084c02f84d70d4d055655c800b07ce1a1c26b886d147e21c208fc3cb07822ae41d38c250ed614bc2a9802d0fca0e1c00680f90406111421e81550346057434d85790d8e17dc08f83e704761bc40ab861512fe370211dc145160236fc6e0411f957230941b281610aa629fc28c8a87130a26dc18b88af02022274163408395720f0461280650ed61f143c587590a5e154c702811f0fca0e1c041868702d20f9c0d9886b0cd6051454386ed1372012c4b18abb145506ce61287f30df229fc59d846f01c505a6612876b0d0e21b426b85530fca0d94256852f0dc228fc4388b3b0852065c5248e11196e057c433805100e629a44c3886b0de214a2041cab90aa60f040328759023e1f941ac83871c0a1f143d1852f184a220404183e702d2210c41f87df11320a1446482e3163905a629783c1184a1dac46f818d0306154c01683cb051a00cc2438b470eda1cf40db81690af217dc49d8607134617d430a863104fa06ca041c881157230942a987e506ca3814256852f04761fcc5b386f914fe2cec23782670286020c31389b684772ae42a98c25119219ac0a28a87009a128c4b182a2823f2ae4612876b0aa60f2c283819f04762204005811f156e00aa11dcc250a0e14bc3438cf3105221b44338957159e1bc455b8487091a08ec0a24065878201941928387910e218a192c7c51572154c53a83250c2a0e1c2978ab70b86064c6538144870f2c6c005406587821f1455c855314ea0c9429783cb03620e1c03243258c2a14bc4b7863106490e1e2a98c25070e0e9c0f9ca6706d2127c0f987da874f154c6128429091a05f452343878aa629d461289b30c52299c214817d062605fa032c1b115720f042a98a750c2a1f14612806507ce26cc3138a67028a2cec27b837d8d8e1aaa032cab90782154c53a86150f8a12b4297864900ca0c960a284f70649019632481b115720f042a98a750c2a00b41e58c250c7a0d4c533836907a6390437886c70c9206c43de87a300ca1934338825e86a7309459d8429091a26c40cb817d12321bc470782a2864b051413e86aa864721f4345892885df19bc6b4803485a70b4c43540158aa628bc107801485d330942bb867906ca058216ac36501f224e2169c867111a21c2145c83911ee223c04b8720845f0a2c433422d9c0a0b945c3822e81732254286402d957202e40168680840703e421481a506a505f61cb8b1082f705f407c402d879602e401682ef184a141c34385a110d620a40bd81c310ea1b9409b804708de127c246886d10e22bec10388670f5a051410185330a6e134426b83a710e611643ba87c51be60cc443d42078dca0e1c44d888309ae001c43942038f161e1c3ba899d197e1f3443c861506f9017e3438afb10e23094283882910d61b943528ddf11360f0c4338873048e10ac25f4047984a141c343882910d6) (ReplayFast.packedGroup 6 0x4fe083893a82771bf438d41078aaa046c1278c590af103f646f800b126600144218ab9078200b41e5890309721ec43bb896b1276034e15389ee816f0fcc5e4814680fb2a4c639807d016e1c6a058c68710d620a44388afb040d000600283c10016000405880d30d0e21ac612846b0166142443c40b38df2309423580b281a7309442188c9126611ac37c88df0f3a240c059c8f316762ae41b58365176902c60008005036200dc1e0800b005a0f2c6e080b1108623244998283031602cc48180970f3a097446f874b12d6290c2f5806301422ae2059c25501663092058c0010d0e21ac6e08255000a0f0400583cb184a02c4059c429091a092c55c8555023617b433c85cd18e20e8c207846881631a1c00588790d0e00140d8803704aa0f0401680b10df61bc405980a1116902ce34182b511f231d4293892a8163309445a83d3157100060008dc08143143461240578dda25d412284031b0900060d883c100160f2c0008ab90aaa046c5c58aa680032ae41e0800504aa2044005802d079630942aa811b0bda1ffc30a8001108624cc4a088df0316290c01987f080030c6c0d882550d0e0002002c3c100160f2c61284a3157208e4002829b053e028402b80b116ca02cc3438aff198e21ec2aa811b12722b741b2895e816737041e08005053622640058933053e23240588c25005a2ae42518239014238dc1c383cb0aaa046c2f687ff0c2a188446f821b07cd02c600583c1157230942518239000a0a6c14f80a100ae38dc1c380b30796064c1d985cb01621a1c49d8555154e046c5408c588163051413a886b10f21fac1b9818b02be2d7422e861510f6016c1ef40a1984a018c0e183b280af309421483c1000a0a6c251802d00162ae411c8387016638dc02b817b01621a1c43c87eb10da21c457d80a081633094214842b11be050c49989031132028623c818b14ed015e61284410782002c55c80f90796041a002cc250782128c0058ab904720f2c3ed869f003a04ec05880050886353406981090232150c0a54005984a140c2e584a30d3e1f6c11c805700c6150c05081451a9a22f411e800501021cec5428b11073a01542078acb1b8102c609d800b07822ae461285030b96128c11c842d016202042ac80fd00c6051409f8e11117904fe00583c115723094251842d016202042ac83cb088a05e207ecc2500160f0455c84a3085a02c4040813b0a06172c11c83cb01fa1114083cdc1023631dc2e740fd8ab2384466389268163002c1e08ab9184a128c216813b0a06172c34f82390fb600741e58d4d0c3a034c549844f08aa04641cf867701f210ac1b5856f0ae602c4083813f008a050407e86ff084227640d9826b134623046e041b386161adc35c8412827f034c08c803f19922ffc03185450a7e18fc20988c716ee2df2083c11905b6041c16f800f05ba09a40e9413b984a0f04251869f15720f2c0d9813f1a9a0cdc09d413f80160f0455c8c2509460f2c0d9842d010a02042ac813f008a0dac0bccdc102360f3c63b8dd312e104fe00583c11572309425183cb036610b40408559195a051434f85030b961b1c11c8179027e11347088cc70ade3324445413f984a11145a48dc08277309425182390fb6007434f85031a9a034c549844f08aa04ec09f8333067619dc07c836b0ade15cc05880450fde08020d9cc2509461a7c37d82390fb6007402b86730cee03e421584290886110408f8d4d01a6042409d8333036602c41fb826b101615f202bcc2500ae043422581b300860fdc3d380810aae257a0d9c4ef008a3704715807a80af309428184a31a9a114408480570fe9065e44884610d160a1a0cac47d05a105f6638831482f70da43ed8b910ba22fa422a81ed03f505a60b48365112505a62148893047a09020afc18b0511055e2148bac800b155c04d8004823f010c3e040d180b6262a03dc55500b61dba005c3c10076002a023c631159500e6182803913b100361a380630509002e1e0802d184a2ae42a9800d1c6e018c4208145008e126c4c68423068e0f9c13a807b0d0e240c00588c9070e047c533818301a21cec6e481a5085622642658a3c823f309424d898d07ce018c0a28ab90aa61ffc5de88610bee117430a828e80f70f04612800d1c6e126c4c683e700c621041a38047028a2ae42a9802d10e221ac03d87ff177a21844ee85f708ba1854147838680f70f04612800d1c6e126c0238ab90aa601ec40a82031c22299c1b287e480f730941e0800d1c6e2104435804710e2108c13a849b131a0f9c0318347028a2ae42a9886706e60ab4414850714ce060c068838d0e763724215845c808f0f040068e3700c6051461288411572154c1e58b3b085212344d8875f02fa0e9c3638275023e38144c680c309120a94151845d0aa2079c00585f7059a1a1c43387470f721cc412f84af1551003655c8553078200b41e58c25001a1174003842b008e20040a28b3b091a05f452483a70b1a207408f8d4706ee07f41ac844b00f629d430a81570ada14620abce050d8e14bc55c8553184a0f9c24786ff070e1f7c0ab88df108622642438b81133e1eda0abc687098630e443687c7090e281203dcab90aa616543eb8dc0808f2ae42a98c25001a11742158679000e14bc1e083cb008e1dac0a280d10a0e067c03d848f001611bc3438829052a21b2068cc250ed6)) (q (ReplayFast.packedGroup 6 0x1ddc58182fb0ea21da4702889914e60d6c00084b701ba037c0c7408b8112018c48e88df00e6210c243818d000e00340a6808b00c601cc03e8c25029a003446480890b02250446f89290b6224744218487031a10a40b5814b0c961ea43c785390a6e1344279893b01fa31cc6b58b83069609020a5c48d055e052c31b8639118e04ec035414b855e018c00381f3029612340bb416b9b82185424681f302d605de1f9806a82d7018c6e08615000e052e0e98c851405022e48e81430296240a044c93311be01cc03e80891276022c2688933184a01cc03e89291282018c003855b01d618c40c08a0318e6050a044c84300c62474003845d0de224ec31880890eee05aa045c933011624ea0b5cc690d7e1af417d88fd11321b74481408b80e601f442188df00c62474003845d0c6202243bb878d16a61bc41258b031206222433d408981d6218c0198941125216c4031891d090e06343878769075a0ddc629818310c622040b8828d036d01ce039894d119101ce612893b00e60224045808182d61cdc2b08563010105ae0b58a0302762d2a0b5c063000e074c639804307d216242f68dd30c6e23f4463809f130d022e04484a300e60c6c0318007001601742aa811b110233144778161049a0d94216811f12bd022625188df128201cc49985ab00c62474375800708ba240c62e87770eea1e943b4878b14e628fc1ac84d1089a19cc55c800b03ca15f443187d314f21902039cc2500e62ae203ec9410016218c46f8063123a001c4218487011223240a6807d0b7601cc26d83aa80fb0a44031891d11be121c4a085b7031a001c22e8933098e1aec26884db120601f4639872906b237a2044c88100c6247446f88430016218c4a0800708ba022449986bb1206092c49d40899b6e01ce005886311be25042db8063031a22042dd8553123a001c22e80731206299c23c81830fca0d64044884300660a345a387650eda1dc439e86dd146622644b388c8811316ec2a980730016299c3f283650106060c031891d11be240c23c800708ba050c43189410b6e063444087ed195a140c41f88c9001a09d444c893f045615e42fb8a2505ae194c3d187a906f230ec39c878f013206d407d84d502d501ce44085bb0aa6002c00e8063167612342148a490de220744648377072e291c70282cb00e6027448c88e1034618f453a407390c6237c4a085b7123a210c24386d88017309400580eb1b81002e003800b1206018c0a1891d11be174c0f38843090e04fc4648c7f0eea1e2c0de8ab511320224039400b80c6247446f85d303ce210c243813f029a26c459d848d08520a6436386ed031a022c29b8b5309e613444c38c73089e03f45e9855301d63794005408b80c6174c59d89b111020a6444c86c7027e079c0a688c90f261c4c38c80739162066449d400b8ba6079c1b2857902ee03e4045848d00161c6c03986788117018c48e88df1086121c09f88c9000e050c481808b18fe1dec3ba874f0f1606f455a8899131e288c170821b11621afc0bf8abc837b018c48e800708ba1b1c37683d51281022e0038903027e174c03181bf16262504045819f04b5002e0bb85530ba61a8434d81bd162629d42df86b50016109a124c0550d89091671885530b7629f211dc5550b7618c46d182cf136e29d44c08d190bda1f5c2fa8b6b1a4607a40d442378202004210ec555023615e210dc2e10d8102c60588e36842713e427a8145000e1172103cdb50d0e2bea0adc8d302b62452100cd1906e2103c2f641fb87262aba0fbc36914e219cc20241f398e62a4c38d8a030ffa377207ecc7301fa2a4a018c67d00620bba0f3c2a10a05074e214848d18e6200c27741b38aaa10a42dd824f085a0d941a0810d16da144a0cec1fd0aee0f240ce8a170c2106762bb83c9078a18145ca41998aaa174c07580090af215dc0bb82d480bb333424b8815003a0d1402e4195984a174424f8369005a0f242a08c72823b154c2e589b30239007e2aa801f060105f651b866882f30c1435f84111ae218b4093812319d1052e11b8cbe82830d5c0b0405580aa014429241338aa61a642bc40db81b61cb409940e38b96038a09fc29d11c90496341880d117e242437281370ef1041e0ca82d108f220c207ec72f0e35028652d8b3d162d000e5248199033a000c463800b814a261a002c3871c0a23544338b611a5e21e2000cab900020fb400283c100160f2c61280a10ab208f412484291b82046c63b8cc90bda374c2f98c5902ba2a9c2be836b088a110402280fd052e0b6c0838273189218d4056410782fa18dc18540fd84920492050c3c1000a0f2c00580a1184a03e406b8dc1184a155408d8e110bda2c44207839c81af12342bf40d386ca01aa050c001000a0f0400583cb184a127c05088991ad200dc55c83690ba20f140168389085204fa050c3c10002002c1e58ab90d0e309424f83d30fb20da42e88867102a35b41e4802d085231cc401854107de028471b80d709dd00b61b483c5079210046488be91a3d00061e08c2500022ae41c385d3005a127c0f681c11b8100b655c80050782002c01683cb01fa1a1c43c882910da041c43883810f621ddc4b580d310f5041e07e800507822ae400083870ba6002c1e58c25085212340358365020e2c6a07ec3c1157200041c385d3000a002c1e58c2501fa10a4246806b06ca) (ReplayFast.packedGroup 6 0x299c43488430306205a02cc02b1206012c46f891d08f202ec43180a1113216ec005808908ba25244a0827d0b6e02ac02c87df10861b7404b87770b461da430a867f1b1102ee05088990aa616ec005808908ba252401589030096237c55b8957115a250413e846f123a02ac02c87df1086220436e827b012e1dec2d1874f0c2a199c12e40ab8f161e1c3ba899d15922bbc62f40a18aa616ec005808908ba00ac4818949052e266435086c70df611bc050854f13b6067c30a8ac104e102862dd86a1092a012c2dd86a10aa600ac25589630aa616ec48d4089984a10ac032804f011224cc2a980a112762a1442a40a1913202840448933184a019402787df1086002c13e802b1206012c46f891d08f2072444040a1811224cc2a98c2500ca013c3ef88430056240c025891d00162bd44a48b67156e272c44c888114ce09d404b818313d609741bb8749136e1df43e2861501e60ef43594089984a019402787df0056012c005807716ce2adc2b84077893a2502027c02b0096002c2e585bb009e2502032c7e71081015e0c180971c3100ae02b8089005601dc53f402b910236dc02b808900ca2cdc2e58553140e1234015881d072e3842032c0570112012c05085cb134224740058949092e06245478a7f113209d446480a508ba0a240c1806506a902960c48375092e29fc2e58553140e00744d084310a0220744bb82f90dae0db2044c0a110c6015c2e589a1123a002c4a489330112125c5478caf04ea0a6c464889902be24ec48785550bfe075461285b90a020744463408980ae172c04486f916761a32044c0570b96012c0448c2502d226c2050c0570b96384c55b808905321b7a044c02b00ef12343464059923a23c426d87b51481015e612804b091a015c02c884117aa030c37d85130b7604f42b5871b074602ac39d40598096237c246805712ae10a402c89b10fbe0a5c69f867900ee0914069816080ef24744218487113226c413a800b04fa250443185b7085212344a48e050e9a292440e83771b12019e3b2899d12b2028202cc48d009601642ab85591926376c30e40598b76002c214848d009624ec08d806706ca0dac02c82010b1d019e2dd8057001609f4033893b023612344ab8429129231cc401857d068207bc250870c80cf002c49d84290cf205841b285bb091a06cc02d83a880af10a424689410096237c00589491192003402b891d0dfe1a6c4c985d30bd6218c552864111621e7c4ce893b01ce1554127805b00b20ea202bc00b00ae16ec2e98a5100ae16ec02580c300ce035a039c01f1275019e214823c80af10a402b823d00ae012c0618d3f1362123403389871ad602ac0298119114a03b4699817503f9019e59d89b1006a14f4285850f01fa231c10c820f054635cc0b940579a7e2cec24680570a7a2a4c216806f0e75015e69f89b1130e015c14c8cb1014d015e6b58987011a003469f89b104ea2324246800b129222641d080570b2602946ed8d81177e086427680670f8a1d2470d888080cf1ab449d86151c59015e00589490bd62984356404b984a012c24985d10852070449d404b984a012c2e8800b093e26cc1b489dd1142089450888631a661f4c22a81911b81012e0258057052e26f202bc04b0ba2015c6d984a51ada065434d4057963e002c02585d10bae35b4440802d1b6d012e499800b1292226402584a91b8e381c5d5886314a2232413a818b11962474144890f184a16e430781f68097002c0258067009b174402684d9128d013637d8c4c809722644818843012e002c4a488c906921294348800d184a2ef444084cb0ea5002e0038063123a002c0268057157201cc44c80770286240c044804b1a3a04fc421889b1191012e003800b00ae2ae4025893b03ca0d82044c4d109b6127c0bd407780e62ae4025800b00c6001c4d38a4509261bc4612842906d2347c4ad81d3080a054415140739572012c005806300e601dc52282991ada22042868db680ef002c55c8ccd00ae012c612849f1ad200dc01640738016359c3464067893e1a3202bc00b00ae012c3f18dc71276001c2ad86310b32165c1c7838b07d608541d7405780ae002c0338c2507221bb40318d6b132a0f1c35a8077006d019e4218063000e240c03384d109b624ec2ad86310016127c440804b00c62474003845d0b32165c0c1837713e222644ea81a5127603e44b0406780c62474421890308fa001c0a180570de2053446486ed12820134025800b0a6606b43c58263184a1ce443180370a1a24a449d85b302e2156c31889fd0ae9015e005882f0d190136363804b00162c7c34d404b80161744546400b80c6247446f8067120611e4003814300e61bb4044804b001624a4026893318fe12e42d2869d0f5a1dec53182a10e9e1854526898e809b0d0c025c08900e61bb402b80bb009626e4026831906562b6a05dc06700e61bb4499869d19ae0a7c2b840578112018c033807300aa02ec0e68d7119d6015a05dc0730dda125434d405580c6189c025805500ad02260448072811700cc05d406780e633ac03986ed00c625d428f86bf11fa084403380898b962a3203ec6ed137101ce039807d125202242c0808b0de2037c69889af16760a742ee40df81161bc4039807d125202244a088df0b62018c48e8843090e001c22e87ed0286240c5328c5d14ee185430c8a4b0ee6)))) (q (q (ReplayFast.packedGroup 6 0x77c0a141638852091c50d84b5014d01d63a884d7000212ca00fcc6f019e309400f80090aaa0c0200fc01f019e309403a88a1028a117448b84f709ae1bfc58587830de61f243c787bb126d01d600f80cf184a058c03a891682c7172c1b487db093e35b40168b51083e074a03ac14508ba13dc2e5801f0f06033c6128075053226c40b14075984a172c41f80cf02d2243438d808d00ea1f14045c7270d0e21ac423882910da121c0454075828a117427b801f0f06033c343807482d3033c0a2845d09ee007c3c181638d0e30942e5883f10f201d427e852a819f31bc61280a90b76080c2a98a84803f30945ea8683003e21fc0b180cf1249058e612849b16de02a42dd820315022c6a00fcc2517aa126c3438c6f102a007c43d40cf8c9230941238dc108ea258471080f91c1a033a062c6cf18be1f1c3d2868715550226182807d0111006e2e280790189006600c801b04a5054e226883708a505462ff85550bde29c42f68d07041904d62458ba481c317ec2fe813501c21b0c15581530e05048e55f879702460404007414f882231c4294414d8c62158c4b083cd02c6101c32e414b846e0b1a094c21f0252104446340cd85e20bca065c5d50aaa215a064c685001502a62de85530152032468f40bf8b7a154c1b48a11167205642a9867901530da411285bd015202fc06484550daa0f02064c49f078102fe4d983c0815307b41b482250b7a28444058d0f12fa19dc2a989e1087e02a405f80c9010a37c45f5830b1c6503262de855313c207b41b482251422202c687843f015202fc4be8429085603e401b8cbd0792105411f86150bee379431883c10d460514005800d08ba1dfc343888710e221ac62f822b17421f1a054c3690c1e196404280a8817f10fc0f685bd06d2154c05f819d006e03345d583c0817f10fc2de81ed0aa627841e08063009a1f6c06482a3019a032c05f81db17d5032621f81ed06d208942de8a111016343c4be8429085603e42a989e10c8a37944a9852d197a0d9c0648820828717cc2f78c710816328206ac16501aa058407a82c717e60774463413d8bb2079a08ec68700150466290844f08a20fcc277810312d103de2148ba30ebd013e1238165085612d43118331143627940278d4681e70dac1b283690852001c00485550cf208042e440ed8fb60f4c6b6819481cf077c55f8ae11181039623d824e81bf174c00485550aa1035e253876281a7332c28b40578aa616ec4da80570df62662067cabf03be237416240a38dda229c051862e8177069c47e40a18c7618f468b830b118e25ec1048435188a0bdc236408f8616033c1cc84350aba11b2044c6ed02f2147203cc67d0312182a03ac2470d5e1aac170861510f614d42ff86b10aaa27b42f7894f00f2077403a8ce880ff1be45a7407396061bc414b851d0e0e27042088ce680b304140a74057915a16ec42082fc809f18040eb80f50be200f41ec88c68097207c58b402b893e2ac2005cab900162524025802b1206015c464804f00b216ec2a98c250386126c4a089ab04ea01cc114850714ce1f9444c818306ca0e34041890f196e137a039c059009e309424d89ab0aa616ec015804b00e601fc1018a6704ca27b46e0407f80b2013c612805700e6126c15189aa80e700ac481804b11be210c23f8059009e309424d89ab00ae070c00685530b76002c4a48551053222641d08097127a0ce44874059984a002c02b80590742012c01589330972013c46f807312910166025802b126612e402780570016252446f805909ca3094039c1c3128200343cc4059809e015c01589030096237c03f805908de11cc40a807311e10166015800b009e01fc4a484cb00ae01641a381c3184901fe6128c21153a10ac1b28331047a05b202cc247009600ac49984b9009e002c48188df127627b422c877712d6016411485a10b9617ac4f74059984a013c015804b0016070c21580e4809f015c015800b00b20d24346804f085601fc1238af280ff00ac005805700b2210c0c98af51192252470284e5172e1f2c38980f6809f002c22e868d00ae016401583491086240c02588df123a11e40c9804f1192252444086ef1162091c03f8553015632ec53383d50fca25041b2811c80ff002c22e89490056015c464891d00b2210c44086ef11621a341a4893b0aaa07941804059809e016444c883f184901de2a98cbb13b6120c33e899b1c1d0166027805910c6079c612405980ae232413f81b104aa013c48e802b0096002c4a480591266154c1498a670dfe095c0c1808f0512020c48787bf127e128c2dc898480b3015c464827f0362002c4a482e704aa00ac025858100ee204c49d86150aaa07946618aa680af00ac025800b00ae24cc02c804f00ee2d9c55b86f91132218c34e829f0819016602b89330016252401580890996012c456886300b2172c03f88f117aa2f3c271889880ff015c00580590b9617ac02588df126622b443185af0df600ac25c80891292132c4818d450eee1dd44b587c50d66162c17081830316226414b8b0904e2210c440803300fe0a34046847680b322b443186fb00ae24cc015804b16322664206889880af00ac481804b11be16ec2a980a1113202ec431805910822c64478888114ce21a44218ba900ad016605d8863014222642a985bb0112117401589030096247402c88850fe6) (q (ReplayFast.packedGroup 6 0x58433a800d0a6a075c02c894f00c3257c55c405980520584081834b0022077406688c701820af433a800d0a6a004c0eb80f90012033c229844d0936127c251839d015e16d402c812b0082148c03e86bf01d6018430940cf80520584081834b0022077406688c7057a19d400685350026075c07c80091a660fdc0678045093e128c084839d015e04ac291807d0d7e03ac2c480618d260182081c0110bc600a40b080f596222ae2077c5230255039e3a4878f139a0a2a066c0110bc600a40b083bf0ffa03ba060c01100520af415881610cea003429a801303ba075c07c80091606030429180cd094602bc07384490b6a041409588c707ae17b4077c0ef0281039e00480290cea003429a80f90022075c00981610562030406684a3015e2c0c29182bd03ba039c22980f50bda0f441eb80451a4e231a07ac00d0a6a03e40738453001200a433a801103ae004c0b082b10182033425180af1606148c15e81dd0bc60fdc0a08045021204ac46380ef872a2342073c029112e0582066c0cf06c61ff44a780cd008a1be422781090d36198c19e40cf889a20141fb83e90bd903361b187fd129e011437c8c570cc61a6a060c49b1a66210437d8bcf089a113c2da87fd129e198c62b409b93da01c2027c097098500a600685350051004e0ee81d702ca1b4c6a388c708122fcc09882bd1931004600685350022004c33a8dc502c1004e50d80f5058d004600685350026004401eca1b00da0b1a008c0110026003429a80f90cea05842fa834d089a128c2da8b7b06590046009800d00120fb42688c63009e011401e81ff0c022fac15f82c3001613bc33a801116f6018c2fa830f179e26a40a283470d0e2dd4073403d8a6a08142f78d510cea158403682c0802700f4009804f87ee0fa42f84013801a00f46318012807b003429a80f9089e114c24f891f03c1004e006853501f2011400989390c061ff42298451093613ba009c55500e1003600682b9002600a607c89ed1571004e00682b914360aec25a85630856237402083030026033401483bf0c66046c7104029896a10a4004801305ea10ac0a2800b001a237415c80cd0636040c2f2845d0ac6286c15d80d905c20fb44bf880707960ffc0278b01096e1e043a887490f8636fc36386cb0d9a16a45838823107223dc42489648027003415d84b508560ae450d856311ba01041818121001200f41f5880701822272006c029001a12d40ef81cb0026230452e80cd15c1021e435886d0c82211a009c00d0396077c25a8013019a0b6419f8ab8802700340e584b50852077c2b180130052117470680870136198431b8807018327ec710811b033208ea04dc00b040e05140c98dbf0f8601d471b4087801a072c706810b0bca2b84014808903be158c009800900c6126c44e845507ba0fac59a803d077e013c6388e21010e0ec420d80be8113077c30d826e801b00a400480f90136022450d8561056e00342468313007a17d41a6835107ae31cc40184511ad611a418680c10a5214f4566400d8112286c15b8561013600a422e8009001603bc2fa85f30c2a00f41df8309001a051406782510f861d4408784d10c1a2ae2087c0010d0e12cc27f887081df002c0448a1b013600a4170834d07ae03040a280cf0bf2134407386cf0981039e1e5845d0d0e21c427f871d1879033e004800b07da126c25180b081830c2418388c6815b21c4529886c814f093c55c409b8112002c0668a1b0ac20f5c15b85f302aa046c637408981f2093c0384073891a1d12038cc6f0015013e24d8548807b2d2c6184029885612d4014842b019a1b241ec84e71a8e133c6a881d702520b1433a8904805310ac0058165000e0024618803d099a0f6c014403d8856002c6a387010053093c6374009848e30940048007085605940a28dc114360cc45c189ed09c2139c6a3804f01ea002c01481d71baa1bfc6d282b517ce00f41628b0b05c2231c1648935137e1cd459188f880632c6c0054009848e002418280310532250c6fe826d00e22694008803f0202090a038c00b001201cc182824700620a641368c251bfa03e45728d6900c6286c0cc816300e2026c6ed89d9014e022422740a7821e13bc1f98451011311bc15a893511f2380409280f08063309404480f9006200240398063023e02b4182824717c22764081801104e608540d5896103c50226018800901120c140398063023e029c06780ad13b2066c081800e815b043c16f40a7957e158c0ef8988806300241828073014e00c401ccabf0f2e040470680e6806330940048247014e286c182807300c603e439d803112c227b429081191526114c24f8167190a06ac5708038814f00241828063184a091c056873b01de0304053834f18e5030607c812700e231241a780c0824f0b1c5f389a5038a0922077c009184a091c39d80f9060a01cc031826d0536148408c8a9308a61a5c1a7851d0d7e03bc55e40ad801202241828247019e02b413981a1158e33a4080819b001d02b60048089060a01cc61282470286330414d8521024e2a4c05641278c86049c0f4414382ba052c56340cf80120224031845d001601cc0068c25048e157c0d28cc51982081c13a829b00720b2448b80750eae0c9a004c009001500c607c84a311c5007e55980308013033c00f82970e0e31bc03f8b1b184a091c00485550e76) (ReplayFast.packedGroup 6 0xc05a81c71a661a3a039c04f001601c434380df10f501be065887a80db3564005406180e2013c24d8063028a002c00488150a0e0fb4152882b00c2117461e87c50e921a1c4b2882880c3126c0048bc709c2308434780d10f5d013e24d800b00c201c401f804f0d0e0f9c443887b0aaa01b42158bc709c20344216867902b201ba036c22b00c6051422b80091c0a002c16682e508ba30f43e58713064209d44d58978809f002c030868710e2030c2b2804f10f50186038800b00c60514054868701da1182027c0451572030c2aa80091c0a018c0a2800b0d0e377c423886d10d6130c43e81f9006608ac17283210eb21d5439c899d14662bb40c1861514ea2d82022c1c300e100960128275191626c2012c00b028a1a1c0128ab9108e21ac43a85ff0d62057c38d813b06ca1c7c22e402580161a1c12a82308023009412a80310022214c022813f11f101160128255006200444298007001201142aa811b0ba608742bb8c59104a102421b404584aa00c447c801184961234022804f00c203f40368011089601aa036c48d01e62432030c5070101016624689af1676302402985d3016e01aa029c48d0852113c639891301f900966e0802509e606c40318255039e013c103800a804b06c40318255001200c40128045009e23dc45c88ff0dd61532027c009085212340278555023603cc66284510afa056425e806e809f01142ee89b101020a8a022c063001227ec3768621014633840a886bf0852123447e8217042207841f288030c010096018818b03620024702800708ba018c12a831b0de232b4125800b106a233c3d988f703ea0a0c0198045009e192431086650d7e355c17083f917821d2c387896b037206dc0f580250416161a027c8f7130623fc59f80750f110116097809305d6037412e87490229010e031800b0d9e0512016c49f0ba200b2004c00b00122c6a020ca49062638d201ec5530266299c04181a8807302c41f6402988de1a1c07140219012167a009c4f700ea2c52008c48d085201cc228836f0696051a007c2930546326a006c6fb01ad00266128013001a002407c879708562afc080800f00a60364044812308ba00a400886150016081c01c81cf028a00f463b83cb004212dc65e8751160e1f0c1be403d97d631ba010c145040e18541e58825096e11543c08751093e28dc3e186ab1baa1b3430f86b102b5004e006800901f21e5c2158abf0202003c08b80890246126c2a586fb007100260538009001a286c2b082bd004217cc1a6801318c62de2009c00914360af42b080210be60d341e884b5002600f42778152807b002450d82bd0ac200842f9834d0936114402185b48043002450d82bd001a00846318beb15710086004889708a6113407f8836801312d4008800d001201f450d803d0bc2177c16181ff0c3601041b18365008a0eec30980210216109431286570cb6195422781af0d3a0edc1da404188a611340858836807b0034008807d143612d401e804f00b21144229849b0946010202cc36300b20112020c49f08de004c22e800b0052081c0048561015e286c0088615001a134422384ef023e257c1e88dd302820ddc207839d0c62187c0a280411baa04b435587c50f921dd43c78ac90a6623da027c4b5001a004403e8013007a15842da84a30086013c0eb804506c60182027c561058617cc4c4834d0899004e009895c808700a40088615044e3574251800907da010c0278e1d04ee01b2027c04308ba018c0a28bcf0016128c00483ed0d0e013c461806d84721cd2027c063028a2f3c005887f15661dfc12287fb0189010e5e7803f8982002a01ec00d002201f42b084b50052002401e810b021a021408282c301aa02bc0ee85e9112e00fa020c00b040e18541f681450a4604ac31188c71baa18cc355883d11f220ec078403f801a004403e8a1b00520504401840f0936127c1ce88c70c6203ba01ec00d002201f401e834d0bd2318c229403d801a004403e8029007a127c01f85830c6e0e7407a403f80520024006801100fa158401e84a3015e126c23784b50be6004c22e8a1b0562374c30a83ed028a148c580803f0222114c005812d06ca010409c870b03261f1407387c88083002c0a284a3093611bc30a86231baa23e402785a2807f111c08481410256103c463403d81ca2ae2014c011001a002421484b5005200f401f80e900f900fe214848d100600fc020856106be0d941a6834b028e374c23484650b7202146ba82ff013e1044294403d805210a425a8011001a00f40228073008601b403ec1610bce24e2036c429096a00a401e804500e6010c0088615143615841b183d118e605040fd895f1ba60ca42da8d3306ee0e241cb88c7013e261c27989f9028a24440a786ab1c261f142d38a370b0a3802021c06d143615841e88714807b00a421484b5091a00340eb8043089a2a4c01e80598cea05841a68adc80870034214848d005201640eb8043001201f45f3867502c22b744ae81f106a213bc23484650866031c29e869e80fb0034214848d00520164159809a80b3075c15f82c30cea058456e895d06a21fda014c429091a004400685e118ca0b0c0148beb00e100a601f8c6310bd0046006853501f200440eb80290cea058402c848d00fa03040228897100503061fb83f480fb17b44a783d11006011202cc0110052))) (q (q (ReplayFast.packedGroup 6 0x146c010887d11b61f440048e0505c6003c03e82d31be628f40258dc70f8a1f0c3e387c9013221b43ba87310f4a1e3c20c851517da16c423c8bb101f614dc43c8ab310de134c238841701c2044a007cab9001238140078145002a0004152800303260fb4010807d003221ac45c884d13fe09e43e2873f0e9216ec12c8183005d00660078145184a000400a83ed0042000c70e811d10fa146c2308a3d015216ec498400f984a000400a802100fa000c004800708ba0f9c00c80710152003c363800b1bbe081c26b80750eae1e242648a3f1ab100664a5802100120054001858111d2002a000cc25007e000422b801507da0084001801b0b02004400c86ff00b100660048e05002a0fb400d800108ae160400881450006064c1718429091a008470e846100861d1c16587430e620f9c00c84dd0db601243e287990e920dfc1bd80688037047455c88790b76006c00a82310002007424684290aa6292440e83970082264c01080030dfe246404e8051041e2384110887a80370004436802110fa00541f680091c0a0b8c03e800315462e140058829000e11746ef84d7050100060048e050036001c22e801507da01f46128001003e24bc2ed800b1572389441584d701ee020c5b8401f984a00540108003003e26c415180b91571007e2e88ab88037005401081450036007c2e285d118de065c191401f8006309401086ff1675006e61280210006176c5c2401588760054010807d00060024702801f0072009443786e9116e23ac165818900f2006c41984811666214446681d90eb21d6c39c87670f4a2a542a981ba804b005401280270176028404786c4804f007c4a54025803e01140018015091a008400586ff132631ba00fc01f004a04744374025802a123440a8ab8803f005400f83a5166e008403e80030012381400e8027028a064c61283450072185c01f82e5004a29b459086d0807300841f34027803e0e942c08015004200fc027806111d9007e6128ab9004200542468003102a017401b850d09310056612802100fa000c0138d69002a007c08e886b10e221f428d886d08f216ac20c8035028a2d840be831c806b008443880030a36236c003845d010a002a00fc027008a00566b48ab3006a0a6401085c7002a007a013c039004e2c2c3638047000e11744a5807d0016135c001820700420f9c55c8687199a02b2023c0271616008400186fe804f00fc01b80390042000c0048e05023a236c013814515720b940168978804f011c03e811d105211f409b802110fa211c01c88790b5a000c46d87d10426159401b80091c0a001c22e807301b600b443b80550eb21d7439c8775146e1e3c1c28095188e116c1f183830122009c0c3816e80ab08ac03e80091c0a1f54166800a808f00dc01c80210012381447d88711172214c47f8081028a01cc0168d5e8073008403e8003001200e40a2819300aa2ae42dd8553107e080c53387e506b2011c4388835119e22e442988ff085e08b2023c07d008e05140018193007e01f41098021000600247028b970f8a1f2c3b38713045a32ac42381f910522e4c43e405580720084001882c807300e401dc0bf157100e601d8038808f00f404588348073000c1018039006100f623c80888073001c004855b02ce18c44b0814d0b2e034c0234025908e21b4414887d0e56021a010c00b0d0a2b1401280210dda17046b38b3b00721eb402a40398016000c01285c100421bb459d88090071008601285c100160024702807d000605140c9805f157230940008687070e02a443582e500da0fb4118802104fe128c12b8365017a00f421480a50e8e055c22e875109a213dc259403d8152154c533803d0306183c14485b908b901b600580030012381402f868710d60e1c6128ab9028a00942e0807d00da20fc10385691c4901b62e08b3b0852154c12b83651c21017e0058685158a00942e0805f003e01dc63c405f804a2acc0018193028a0024005805f00f90096004800b00fa000c612806d028a064c012813d011a017e1f6882b00be1ccc3438cf280bf017c03e408d8006064c0a280090016381403e82331ad21234343886b10f221b443882e50dcd0096645800300da0514612800b00fa2ae4343838710f2023427984f7040e2e9c4c3845d091a00945c8875f026a0da4274840517a5023643580030326051403e80091c0a37d42b487c510521d242818a9b0fd501b6612800b0006002470280071ace1bb411a846f091a128c0368c79023a08ba036c41d00fa00fc585806c8117121c467408988fa20c2042c07d09ae294c1f34083801238143ac87570e921d445108b3d096501562e0805481032e6430b8b2115d901f600580031b6901ce001806d00df047443a406d808a357424c806d023a20a2036c00708ba04dc00584790dca1fa2030c03f08ae252c00883ed004a013c08e887c809f001c22e894b003a000c612834500160474423887510da20a426b8646808b047443c404380121ccc6124025801637ac001803f1c6e2ae40058c25091a2d942e58003008620fc1f680251635010e00588870016309455c890d0e3602342468b65028a38940048e0516e6022c3ac40038016000c02184c080073094022849b001238140058063028a013c0308071102a174c28383ed105601b4399868710d62be4111806f006a01cc2a989c90aa2) (ReplayFast.packedGroup 5 0x1f8443e400d88560024068805b03de1282002c003000e0514000800b0d9a14bc61280090fbe26c45c282970e99000e612800b1bd60014006852f002205140008cad0016000c00a801307da2adc00783a50d0e22ca00ac00d0dc21dfa001c45d001a002c26b80050a5e081c0078001002205146568003002637ac3bf8a531ab1004e00089670f5a0522001c011028a001400783a507da000c00283ed08ba003400584d70a5e081c0008011028a32b400783a5020e1dd4343878b129628fc284877f156e211a008c005001a003c0048e0500220fb4176800b0d0e1b3443886e710f100460008297000a002c008807f15710046006800f1bd61dfc3f08d58800b002c6f5800d000a00440a28001091a265c363800b124611741f3861700250016006852f002205142468001001200543ef8b071222002c2d086f90d0e1e6c0024015801200340088145091a003c1d280011c0a01ac07e871b02760fcc5b4836f12ae002c36680b3108900462468457001e0e94000824b030a0fb4008892c801b00340378c250016018c0a2849100021bec00783a5001238144d78b0716762f54029829d00d613ac05b8365176a206c3ca400d8876117400783a500020024702806f00c6051408e887110de21e400684ff17aa126c41483ed0f3611fc1768af708c5003e6128015001e005c24f8001009a2ae200bc0010de20f4c47c80010496370200ac015001e005c0548ab8802f127c0008457002e0a7414f8037005a006403182b480330004235849f002e0a5c004829f053a38140a2800b108a1b2c6fd401780021f6434f86fb0569005600a800f0002127c14b87d91571005600a800b0d0e21b40008e071571005600a8017006e115c01d802d1571005e1f68015001238141098001109e00f441880970506005c22e8c3b15ee1dec0a2874f0de2259412e82e10316235c62588d8802f00247028007028a002c366804a802b000414e802b001f04744364001800200fa001c01111f5000608e800f002a0fb40008951002e006c43b4001802a0fb400088710006146c010887d11b6002470282e3001e01f400c8877003a05146fa82d3147a1f142838dc703061dd44378b2713d211645718878803b0004438800f002a01f400386950037141c064886e802f00541f6800110e2000c28d802110fa236c00781b100fa00244a88dc710da10642d88479003605146fa85150f8a1f1c3e488790ece1e943c78ab30a6e21bc18f835d082e17f400b401b801e371c4368001003500660008871002a0fb40048e0505c6003c03e8019028a001c34a8dc710da006e344886f156600d443c4019802a0fb400088710006)) (q (ReplayFast.packedGroup 3 0x15c3ef80050d8e002c3788145000e0fb414b89ab08de1be434383e7083221ec006845d015614c2003c2070006003c0048e0514b61f143a487750d0e21c443a882908f20aa422f4005801e0e94001800100ae16ec3ef8b3b132611bc64d827513320fb4567855314ce060c08e88710a3620a46cd8a308007003c1d280010006309400580050df22adc58380071572070c2e580290d35001e61280010df22c1c00783a5091a23cc4d78b3b1246008c05b8052800b000c00480310022001c037800504c22ae403d84bb0b3900460018c25001e0e940008065179e126c5f140078006001c0058145001e01bc08e887110f2) (ReplayFast.packedGroup 2 0x78230940058c6f0006003c1d28001001238142dd855300ae1f7c00286c70df21bc40058145000e26b42468429170a292413a829707ce20741f683770d0e38dc261884703f21064243803300ce0eb2003c0010006003c1d280571c6e002c6ac8003000216ec2a9800f074a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1848421 : (runProg 6 (evenMask 217) (s1848421,get4 s1848421 0) p1848421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h53 h58 h90 h123 h125 h126
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1848421 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3956,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1105,(R u71 Z1991 71),Z2782⟩,⟨⟨Z451,(R (R Z4061 u90 90) u126 126),Z451,Z451⟩,Z1381,Z2234,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u70 Z667 70),Z4129,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1571,Z2395,(R Z3316 u126 126)⟩,⟨(R Z896 u90 90),Z1754,Z2594,Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4000,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1158,Z2059,Z2834⟩,⟨⟨Z510,Z4080,Z510,Z510⟩,Z1421,Z2264,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4147,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1609,Z2427,Z3384⟩,⟨Z935,Z1797,Z2647,Z3827⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4028,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1212,Z2148,Z2854⟩,⟨⟨Z557,Z4096,Z557,Z557⟩,(R Z1477 u125 125),Z2313,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z778,(R Z4163 u126 126),Z778,Z778⟩,Z1636,Z2475,Z3550⟩,⟨Z987,Z1841,Z2678,Z3881⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4045,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1348 u25 25) u59 59),Z2201,Z2896⟩,⟨⟨(R Z602 u5 5),Z4112,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1534,Z2356,Z3278⟩,⟨(R u65 Z834 65),Z1722,(R u121 Z2531 121),Z3620⟩,⟨(R Z1051 u69 69),(R u6 Z1909 6),Z2730,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1122 7),(R u71 Z1999 71),Z2791⟩,⟨⟨(R Z471 u90 90),Z4065,(R Z471 u90 90),(R Z471 u90 90)⟩,Z1387,Z2250,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u70 Z674 70),Z4133,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1576,Z2412,Z3320⟩,⟨Z905,Z1774,(R (R Z2618 u49 49) u59 59),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4016 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1178,(R u121 Z2093 121),Z2838⟩,⟨⟨Z519,Z4084,Z519,Z519⟩,(R (R Z1451 u25 25) u61 61),Z2269,Z3211⟩,⟨⟨(R u71 Z732 71),(R Z4151 u126 126),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1616,Z2432,Z3436⟩,⟨Z945,Z1820,Z2652,Z3831⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4033,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1257 121),Z2158,Z2859⟩,⟨⟨Z564,(R Z4100 u126 126),Z564,Z564⟩,Z1481,(R Z2325 u125 125),Z3265⟩,⟨⟨Z787,(R Z4167 u126 126),Z787,Z787⟩,(R u1 Z1644 1),Z2483,Z3575⟩,⟨Z1001,Z1851,Z2683,Z3885⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z4049 u90 90),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1365,(R Z2220 u123 123),Z2907⟩,⟨⟨Z612,Z4116,Z612,Z612⟩,Z1544,Z2362,Z3282⟩,⟨Z845,Z1733,Z2560,Z3656⟩,⟨(R u6 Z1063 6),(R u70 Z1940 70),Z2742,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1144 71),(R u71 Z2004 71),(R Z2803 u126 126)⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,Z1392,Z2255,(R Z3077 u59 59)⟩,⟨⟨Z682,Z4139,Z682,Z682⟩,Z1582,Z2416,Z3337⟩,⟨Z916,Z1780,Z2627,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4020,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1190,(R u121 Z2102 121),Z2843⟩,⟨⟨Z526,(R Z4088 u126 126),Z526,Z526⟩,Z1459,Z2291,(R Z3236 u59 59)⟩,⟨⟨Z749,Z4155,Z749,Z749⟩,Z1621,Z2456,Z3463⟩,⟨Z951,Z1826,Z2659,Z3861⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4037,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1263 u90 90),(R Z2167 u122 122),Z2884⟩,⟨⟨Z575,Z4104,Z575,Z575⟩,Z1494,Z2329,Z3269⟩,⟨(R u1 Z795 1),(R u65 Z1679 65),Z2487,Z3591⟩,⟨Z1034,Z1884,Z2687,(R Z3907 u90 90)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4053 u90 90),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1373 u123 123),Z2224,Z2911⟩,⟨⟨Z619,(R Z4121 u126 126),Z619,Z619⟩,Z1562,(R Z2381 u126 126),Z3297⟩,⟨Z860,Z1743,Z2580,Z3716⟩,⟨(R u70 Z1091 70),(R u70 Z1947 70),(R Z2750 u125 125),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3980,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1152 71),Z2028,Z2812⟩,⟨⟨Z490,(R Z4075 u126 126),Z490,Z490⟩,Z1410,Z2260,Z3098⟩,⟨⟨(R u71 Z717 71),Z4143,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1586,Z2421,Z3372⟩,⟨Z928,Z1789,(R Z2642 u123 123),Z3789⟩⟩,⟨⟨⟨Z189,Z4024,Z189,Z189⟩,Z1198,(R u121 Z2109 121),Z2847⟩,⟨⟨Z551,Z4092,Z551,Z551⟩,Z1466,Z2303,Z3247⟩,⟨⟨Z768,(R Z4159 u53 53),Z768,Z768⟩,Z1632,Z2461,Z3510⟩,⟨Z976,Z1836,Z2674,Z3874⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4041,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2191 u41 41) u59 59),Z2888⟩,⟨⟨Z580,(R Z4108 u53 53),Z580,Z580⟩,Z1510,Z2333,Z3274⟩,⟨(R u65 Z826 65),Z1693,(R u121 Z2523 121),Z3616⟩,⟨Z1041,Z1892,Z2691,Z3914⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z4057 u90 90),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1377,Z2228,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4125,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1566,Z2388,Z3308⟩,⟨Z878,Z1748,(R Z2589 u122 122),Z3722⟩,⟨(R u70 Z1099 70),Z1958,Z2764,(R Z3948 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1116 7),(R u71 Z1993 71),Z2783⟩,⟨⟨Z454,(R Z4062 u90 90),Z454,Z454⟩,Z1383,Z2235,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u70 Z668 70),(R Z4130 u126 126),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1572,Z2409,Z3317⟩,⟨Z898,Z1760,Z2613,Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4011 u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1163,Z2060,Z2835⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,(R Z1422 u90 90),Z2265,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z727 71),(R Z4148 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1610,Z2429,Z3388⟩,⟨Z937,Z1798,Z2648,Z3828⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4030 u126 126),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1213,Z2150,Z2855⟩,⟨⟨Z559,(R Z4097 u53 53),Z559,Z559⟩,(R Z1478 u125 125),Z2317,(R Z3262 u123 123)⟩,⟨⟨Z781,Z4164,Z781,Z781⟩,Z1637,Z2477,Z3564⟩,⟨Z991,Z1846,Z2680,Z3882⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4046 u126 126),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1349,Z2214,Z2898⟩,⟨⟨Z607,Z4113,Z607,Z607⟩,Z1535,Z2357,Z3279⟩,⟨(R u65 Z835 65),Z1724,(R u121 Z2532 121),Z3651⟩,⟨(R Z1053 u69 69),(R u6 Z1920 6),Z2736,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3968,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1129 7),(R u71 Z2000 71),Z2792⟩,⟨⟨(R Z472 u90 90),Z4067,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1388,Z2251,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u70 Z676 70),Z4134,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1578,Z2413,Z3327⟩,⟨Z907,Z1775,(R Z2619 u59 59),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4017,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1181,(R u121 Z2096 121),Z2839⟩,⟨⟨Z521,(R Z4085 u53 53),Z521,Z521⟩,(R (R Z1454 u25 25) u61 61),Z2271,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z735,Z4152,Z735,Z735⟩,Z1618,Z2433,Z3437⟩,⟨Z947,Z1823,Z2653,Z3854⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4034,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1258 121),Z2161,Z2880⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,Z1482,(R Z2326 u125 125),Z3266⟩,⟨Z789,(R u65 Z1670 65),Z2484,Z3577⟩,⟨Z1002,Z1852,Z2684,Z3886⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4050 u90 90),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1370 u123 123),(R Z2221 u123 123),Z2908⟩,⟨⟨Z613,Z4117,Z613,Z613⟩,Z1546,Z2366,Z3284⟩,⟨Z847,Z1736,Z2570,Z3658⟩,⟨(R u6 Z1069 6),(R u70 Z1941 70),Z2745,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3975 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1146 71),Z2005,(R Z2805 u126 126)⟩,⟨⟨Z480,Z4071,Z480,Z480⟩,Z1393,Z2257,Z3095⟩,⟨⟨(R u7 Z697 7),Z4140,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1583,Z2418,Z3339⟩,⟨Z921,Z1783,Z2630,Z3764⟩⟩,⟨⟨⟨Z161,Z4021,Z161,Z161⟩,Z1191,(R u121 Z2104 121),Z2844⟩,⟨⟨Z527,Z4089,Z527,Z527⟩,Z1460,(R (R Z2297 u41 41) u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z752,(R Z4156 u126 126),Z752,Z752⟩,Z1623,Z2458,Z3488⟩,⟨Z964,Z1828,Z2660,Z3862⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4038,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1290 u25 25),(R Z2168 u122 122),Z2885⟩,⟨⟨Z577,Z4105,Z577,Z577⟩,Z1496,Z2330,Z3270⟩,⟨(R u1 Z804 1),(R u65 Z1681 65),(R u121 Z2516 121),Z3613⟩,⟨Z1035,Z1886,Z2688,(R Z3908 u90 90)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z4054 u90 90),(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1374 u123 123),Z2225,(R u121 Z2942 121)⟩,⟨⟨Z622,Z4122,Z622,Z622⟩,Z1563,Z2382,Z3299⟩,⟨Z868,Z1744,Z2583,Z3718⟩,⟨(R u70 Z1093 70),(R u70 Z1949 70),(R Z2751 u125 125),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3983 u90 90),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1153 71),Z2034,Z2813⟩,⟨⟨Z503,Z4076,Z503,Z503⟩,Z1411,Z2261,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),Z4144,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1587,Z2422,Z3373⟩,⟨Z929,Z1794,(R Z2644 u123 123),Z3791⟩⟩,⟨⟨⟨Z190,Z4025,Z190,Z190⟩,Z1200,Z2117,Z2849⟩,⟨⟨Z552,Z4093,Z552,Z552⟩,Z1468,Z2304,Z3257⟩,⟨⟨Z771,(R (R Z4160 u53 53) u126 126),Z771,Z771⟩,Z1633,Z2462,Z3512⟩,⟨Z977,Z1837,Z2675,Z3875⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4042,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2193 u41 41) u59 59),Z2889⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,(R (R Z1529 u90 90) u126 126),Z2335,Z3275⟩,⟨(R u65 Z828 65),Z1696,(R u121 Z2525 121),Z3617⟩,⟨Z1043,Z1895,Z2693,Z3916⟩⟩,⟨⟨⟨Z417,(R (R Z4058 u53 53) u90 90),Z417,Z417⟩,Z1378,Z2229,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u6 Z648 6),Z4126,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1567,Z2392,Z3309⟩,⟨Z884,Z1749,(R Z2591 u122 122),Z3724⟩,⟨(R u70 Z1100 70),(R u7 Z1962 7),Z2765,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3960,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1118 7),(R u71 Z1994 71),Z2785⟩,⟨⟨Z460,Z4063,Z460,Z460⟩,Z1384,Z2236,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u70 Z670 70),Z4131,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1573,Z2410,Z3318⟩,⟨Z900,Z1763,(R (R Z2615 u49 49) u59 59),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4012 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1172,Z2061,Z2836⟩,⟨⟨Z513,Z4082,Z513,Z513⟩,Z1428,Z2266,(R u58 Z3177 58)⟩,⟨⟨(R u71 Z729 71),Z4149,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1612,Z2430,Z3432⟩,⟨Z939,Z1799,Z2650,Z3829⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4031,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1214,Z2152,Z2856⟩,⟨⟨Z561,Z4098,Z561,Z561⟩,(R Z1479 u125 125),(R Z2323 u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z784,(R Z4165 u126 126),Z784,Z784⟩,Z1638,Z2481,Z3572⟩,⟨Z992,Z1849,Z2681,Z3883⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4047,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1350,(R Z2217 u123 123),Z2903⟩,⟨⟨Z609,Z4114,Z609,Z609⟩,Z1538,Z2359,Z3280⟩,⟨(R u65 Z837 65),Z1727,Z2537,Z3652⟩,⟨(R Z1054 u69 69),(R u70 Z1935 70),Z2738,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3970 u53 53),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1139 71),(R u71 Z2002 71),(R Z2800 u126 126)⟩,⟨⟨Z474,Z4068,Z474,Z474⟩,Z1389,Z2252,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u70 Z677 70),Z4136,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1579,Z2414,Z3333⟩,⟨Z911,Z1777,Z2621,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4018,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1186,(R u121 Z2098 121),Z2840⟩,⟨⟨Z522,Z4086,Z522,Z522⟩,Z1455,Z2276,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z739,(R Z4153 u53 53),Z739,Z739⟩,Z1619,Z2434,Z3439⟩,⟨Z949,Z1824,Z2654,Z3858⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4035,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1260 121),(R Z2164 u122 122),Z2881⟩,⟨⟨Z567,Z4102,Z567,Z567⟩,Z1485,(R Z2327 u125 125),Z3267⟩,⟨Z790,(R u65 Z1673 65),Z2485,Z3578⟩,⟨Z1004,Z1880,Z2685,Z3904⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z4051 u90 90),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1371 u123 123),(R Z2222 u123 123),Z2909⟩,⟨⟨Z616,Z4119,Z616,Z616⟩,Z1547,Z2368,Z3295⟩,⟨Z856,Z1741,Z2573,Z3660⟩,⟨(R u70 Z1086 70),(R u70 Z1944 70),(R Z2747 u125 125),(R Z3935 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3976 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1148 71),Z2011,Z2806⟩,⟨⟨Z481,(R Z4072 u53 53),Z481,Z481⟩,Z1406,Z2258,Z3096⟩,⟨⟨Z709,Z4141,Z709,Z709⟩,Z1584,Z2419,Z3341⟩,⟨Z925,Z1784,Z2639,Z3784⟩⟩,⟨⟨⟨Z162,Z4022,Z162,Z162⟩,Z1194,(R u121 Z2106 121),Z2845⟩,⟨⟨Z528,Z4090,Z528,Z528⟩,Z1462,(R (R Z2299 u41 41) u61 61),Z3245⟩,⟨⟨Z755,Z4157,Z755,Z755⟩,Z1626,Z2459,Z3498⟩,⟨Z973,Z1833,Z2663,Z3866⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4039,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1322,(R Z2169 u122 122),Z2886⟩,⟨⟨Z578,Z4106,Z578,Z578⟩,Z1497,Z2331,Z3272⟩,⟨(R u65 Z821 65),(R u65 Z1682 65),(R u121 Z2519 121),Z3614⟩,⟨Z1037,Z1889,Z2689,Z3910⟩⟩,⟨⟨⟨(R u65 Z409 65),(R Z4055 u90 90),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1375,Z2226,(R u121 Z2943 121)⟩,⟨⟨Z625,Z4123,Z625,Z625⟩,Z1564,Z2383,Z3300⟩,⟨Z872,Z1745,Z2586,Z3719⟩,⟨(R u70 Z1095 70),(R u70 Z1950 70),(R Z2752 u125 125),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3984 u90 90),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1155 71),Z2048,Z2814⟩,⟨⟨Z504,Z4077,Z504,Z504⟩,Z1419,Z2262,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),(R Z4145 u126 126),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1595,Z2424,Z3375⟩,⟨Z931,Z1795,(R Z2645 u123 123),Z3792⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4026,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1204,Z2145,Z2850⟩,⟨⟨Z553,Z4094,Z553,Z553⟩,Z1471,Z2306,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z775,(R Z4161 u53 53),Z775,Z775⟩,Z1634,Z2464,Z3515⟩,⟨Z979,Z1839,Z2676,Z3876⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4043 u53 53),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2194 u41 41) u59 59),Z2890⟩,⟨⟨Z596,Z4110,Z596,Z596⟩,(R (R Z1530 u90 90) u126 126),Z2340,Z3276⟩,⟨(R u65 Z830 65),Z1707,(R u121 Z2528 121),Z3618⟩,⟨Z1045,(R Z1900 u69 69),Z2696,Z3918⟩⟩,⟨⟨⟨Z421,(R Z4059 u90 90),Z421,Z421⟩,Z1379,Z2230,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u70 Z661 70),(R Z4127 u53 53),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1569,Z2393,(R Z3311 u126 126)⟩,⟨(R Z892 u90 90),Z1751,(R Z2592 u122 122),Z3733⟩,⟨(R u70 Z1102 70),(R u7 Z1978 7),Z2766,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3964,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1120 7),(R u71 Z1997 71),Z2786⟩,⟨⟨(R Z468 u90 90),Z4064,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1386,Z2241,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u70 Z673 70),Z4132,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1575,Z2411,Z3319⟩,⟨Z902,Z1772,(R (R Z2616 u49 49) u59 59),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4015,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1174,Z2063,Z2837⟩,⟨⟨Z516,Z4083,Z516,Z516⟩,(R (R Z1450 u25 25) u61 61),Z2268,(R Z3182 u61 61)⟩,⟨⟨(R u71 Z730 71),Z4150,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1613,Z2431,Z3434⟩,⟨Z942,Z1805,Z2651,Z3830⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4032 u90 90),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1255 121),Z2154,Z2857⟩,⟨⟨Z563,Z4099,Z563,Z563⟩,(R Z1480 u125 125),Z2324,Z3264⟩,⟨⟨Z786,Z4166,Z786,Z786⟩,Z1639,Z2482,Z3574⟩,⟨Z1000,Z1850,Z2682,Z3884⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4048 u90 90),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1356,(R Z2219 u123 123),Z2906⟩,⟨⟨Z610,Z4115,Z610,Z610⟩,Z1541,Z2360,Z3281⟩,⟨Z840,Z1731,Z2541,Z3654⟩,⟨(R Z1056 u69 69),(R u70 Z1938 70),Z2739,(R Z3930 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1142 71),(R u71 Z2003 71),(R Z2801 u126 126)⟩,⟨⟨Z477,Z4069,Z477,Z477⟩,Z1390,Z2253,Z3052⟩,⟨⟨(R u70 Z679 70),(R Z4138 u126 126),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1581,Z2415,Z3335⟩,⟨Z913,Z1778,Z2626,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4019,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1187,(R u121 Z2100 121),Z2841⟩,⟨⟨Z524,Z4087,Z524,Z524⟩,Z1457,Z2285,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z746,Z4154,Z746,Z746⟩,Z1620,Z2435,Z3441⟩,⟨Z950,Z1825,Z2657,Z3860⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4036,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1261 121),(R Z2166 u122 122),Z2883⟩,⟨⟨Z574,Z4103,Z574,Z574⟩,Z1488,(R Z2328 u125 125),Z3268⟩,⟨Z791,(R u65 Z1676 65),Z2486,Z3579⟩,⟨Z1032,Z1883,Z2686,Z3906⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z4052 u90 90),(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1372 u123 123),Z2223,Z2910⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,Z1561,(R Z2379 u126 126),Z3296⟩,⟨Z858,Z1742,Z2579,Z3690⟩,⟨(R u70 Z1089 70),(R u70 Z1946 70),(R Z2748 u125 125),(R Z3936 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3978,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1150 71),Z2022,Z2811⟩,⟨⟨Z484,Z4073,Z484,Z484⟩,Z1408,Z2259,Z3097⟩,⟨⟨(R u71 Z714 71),(R Z4142 u53 53),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1585,Z2420,Z3353⟩,⟨Z926,Z1786,(R Z2641 u123 123),Z3787⟩⟩,⟨⟨⟨Z188,Z4023,Z188,Z188⟩,Z1196,(R u121 Z2107 121),Z2846⟩,⟨⟨Z550,Z4091,Z550,Z550⟩,Z1465,(R (R Z2302 u41 41) u61 61),Z3246⟩,⟨⟨Z758,(R Z4158 u53 53),Z758,Z758⟩,Z1629,Z2460,Z3508⟩,⟨Z975,Z1834,Z2666,Z3868⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4040,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1339,Z2170,Z2887⟩,⟨⟨Z579,Z4107,Z579,Z579⟩,Z1509,Z2332,Z3273⟩,⟨(R u65 Z824 65),Z1687,(R u121 Z2522 121),Z3615⟩,⟨Z1039,Z1890,Z2690,Z3912⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z4056 u90 90),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1376,Z2227,(R u121 Z2944 121)⟩,⟨⟨(R Z627 u69 69),Z4124,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1565,Z2385,Z3307⟩,⟨Z875,Z1746,(R Z2588 u122 122),Z3721⟩,⟨(R u70 Z1097 70),(R u70 Z1951 70),Z2753,(R Z3947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3986,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1156 71),Z2049,Z2833⟩,⟨⟨Z507,Z4078,Z507,Z507⟩,Z1420,Z2263,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4146,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1604,Z2425,Z3382⟩,⟨Z933,Z1796,(R Z2646 u123 123),Z3826⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4027 u53 53),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1210,Z2147,Z2853⟩,⟨⟨Z556,Z4095,Z556,Z556⟩,(R Z1476 u125 125),Z2311,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z777,Z4162,Z777,Z777⟩,Z1635,Z2471,Z3545⟩,⟨Z982,Z1840,Z2677,Z3880⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4044,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1347 u59 59),(R Z2195 u59 59),Z2894⟩,⟨⟨Z599,(R Z4111 u126 126),Z599,Z599⟩,(R (R Z1533 u90 90) u126 126),Z2341,Z3277⟩,⟨(R u65 Z832 65),Z1721,(R u121 Z2529 121),Z3619⟩,⟨Z1048,(R Z1901 u69 69),Z2729,Z3920⟩⟩,⟨⟨⟨Z437,(R Z4060 u90 90),Z437,Z437⟩,Z1380,Z2232,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u70 Z664 70),Z4128,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1570,Z2394,(R Z3314 u126 126)⟩,⟨(R Z895 u90 90),Z1752,(R Z2593 u122 122),Z3735⟩,⟨(R u70 Z1103 70),(R u71 Z1988 71),Z2780,Z3954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1848421 ok1848421)
