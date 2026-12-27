import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2476231 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304359002337) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 14227767313) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956063) (lf 139103053717709)) (node (node (lf 270353) (lf 3522845) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 119859250413626) (lf 15906250925) (lf 15906250925)) (lf 55530505150531) (lf 59930430971973)) (node (node (lf 84122774184073) (lf 3391835) (lf 84122774184073) (lf 84122774184073)) (lf 828761849185206420) (lf 14966972619) (lf 7315693613)) (node (node (lf 12819095707) (lf 10201636888) (lf 12819095707) (lf 12819095707)) (lf 34638710399019) (lf 16711950553) (lf 1859795))) (node (node (node (lf 303109) (lf 141303956119745) (lf 303109) (lf 303109)) (node (lf 31339370061861) (lf 92369177608216) (lf 31339370061861) (lf 31339370061861)) (lf 140200686117023) (lf 12913288357932668928030)) (node (node (lf 12013723795) (lf 3309867) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 123159530176596) (lf 12819226791) (lf 12819226791)) (lf 15638143173) (lf 15638225063)) (node (node (lf 32437539397651) (lf 3457381) (lf 32437539397651) (lf 32437539397651)) (lf 828762948696850582) (lf 132506252353741) (lf 139104127590573)) (node (node (lf 123705863954585) (lf 16107217008) (lf 123705863954585) (lf 123705863954585)) (lf 9224227823600260169882) (lf 52233044189259) (lf 1153058409375531192))) (node (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 105564391079976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738221944865) (lf 17114587295)) (node (node (lf 99516339626131) (lf 3440955) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 139653010145376) (lf 106114751783081) (lf 106114751783081)) (lf 119860593524939) (lf 1908965)) (node (node (lf 2214830107) (lf 3457393) (lf 2214830107) (lf 2214830107)) (lf 66524816023605) (lf 1531272257522401300) (lf 140203907735727)) (node (node (lf 15235063971) (lf 12482723847) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 9224371956933029675162) (lf 139105067180253))) (node (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (node (lf 95669055742114) (lf 131953475846196) (lf 95669055742114) (lf 95669055742114)) (lf 7121298999747529801888) (lf 141302345490641)) (node (node (lf 100615582834835) (lf 3195211) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 14832771277) (lf 16712016041)) (node (node (lf 14832345237) (lf 3441021) (lf 14832345237) (lf 14832345237)) (lf 136901614297257) (lf 14967005335) (lf 141303419363565)) (node (node (lf 88255274378863047984037892) (lf 16912449543) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472861) (lf 68725987057693) (lf 141304358985951)))) (node (node (node (node (lf 1335429) (lf 141304358969537) (lf 1335429) (lf 1335429)) (node (lf 11342766243) (lf 15033171985) (lf 11342766243) (lf 11342766243)) (lf 69823216705567) (lf 9298167940976811344028)) (node (node (lf 1319057) (lf 3424547) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953940561512599404548) (lf 1603340847951945764)) (node (node (lf 88520954912905) (lf 3277151) (lf 88520954912905) (lf 88520954912905)) (lf 34638307581975) (lf 1712209) (lf 62129722662989)) (node (node (lf 14966841503) (lf 12214902838) (lf 14966841503) (lf 14966841503)) (lf 1414164371881811994) (lf 16711884953) (lf 1040505))) (node (node (node (lf 1351813) (lf 9482770506746634698944) (lf 1351813) (lf 1351813)) (node (lf 57727649128457) (lf 105563317338136) (lf 57727649128457) (lf 57727649128457)) (lf 140200551866543) (lf 123710025195679)) (node (node (lf 1220629) (lf 3211569) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (lf 127557845942408) (lf 130857454813350)) (node (node (lf 50031738707987) (lf 3228009) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558581) (lf 14698586323) (lf 1135039063399170220)) (node (node (lf 123708011454617) (lf 17046683653) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026781) (lf 1558297154291458074) (lf 16980598971))) (node (node (node (lf 9887797121271134814212) (lf 3178761) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 125355600674856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208974138999439392) (lf 53332689952801)) (node (node (lf 117110136316053) (lf 3277119) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607913) (lf 139653278580836) (lf 132504104607913) (lf 132504104607913)) (lf 6241755211) (lf 16175145129)) (node (node (lf 4093878293) (lf 3252619) (lf 4093878293) (lf 4093878293)) (lf 35737953443865) (lf 121510599237829) (lf 1974385)) (node (node (lf 15235113123) (lf 14227767303) (lf 15235113123) (lf 15235113123)) (lf 106115557187757) (lf 1810525) (lf 141304224653501))) (node (node (node (lf 1302673) (lf 3522835) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 102266795671606) (lf 3288703013) (lf 3288703013)) (lf 9445602264933327044768) (lf 9445746397716005191888)) (node (node (lf 12282175639) (lf 3440973) (lf 12282175639) (lf 12282175639)) (lf 1387141674337476628) (lf 15906611405) (lf 199018987487306)) (node (node (lf 2214846491) (lf 3359103) (lf 2214846491) (lf 2214846491)) (lf 136902151184565) (lf 14899937430) (lf 141303419347153)) (node (node (lf 125905692565667) (lf 10200743953) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401632412) (lf 139103322218715) (lf 141304358756543)))) (node (node (node (node (lf 1597575) (lf 141304224751857) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 16107044881) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405495) (lf 1826911)) (node (node (lf 1812111379) (lf 3309863) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 119859653066816) (lf 4228243499) (lf 4228243499)) (lf 125908377182403) (lf 125909316706469)) (node (node (lf 6789122479188201341064) (lf 3440993) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 12396644407632502292496) (lf 68726792429613)) (node (node (lf 53330676293663) (lf 14227767301) (lf 53330676293663) (lf 53330676293663)) (lf 138001528627387) (lf 16711885013) (lf 8121032793))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 89464347826477860678565896) (lf 125354526933016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7084410014100092207262) (lf 140202833862863)) (node (node (lf 46732801122323) (lf 3424565) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605737) (lf 131956025983066) (lf 35737416605737) (lf 35737416605737)) (lf 6107537483) (lf 1908841)) (node (node (lf 120409073885339) (lf 3457387) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 1728707) (lf 7584211023)) (node (node (lf 8265006124671624741008) (lf 10200743943) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860085) (lf 122610379350227) (lf 1144052860663316666))) (node (node (node (lf 1286277) (lf 3244301) (lf 1286277) (lf 1286277)) (node (lf 3020251171) (lf 139649252048936) (lf 3020251171) (lf 3020251171)) (lf 141300197744825) (lf 12986944728738600517712)) (node (node (lf 7822230218758660702340) (lf 3440961) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 138555109113976) (lf 12282405043) (lf 12282405043)) (lf 7315497029) (lf 136905372803301)) (node (node (lf 10805813403) (lf 3473785) (lf 10805813403) (lf 10805813403)) (lf 106115288719541) (lf 990910679573217476) (lf 62129722499121)) (node (node (lf 55528088969251) (lf 15033171975) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 53332555816989) (lf 1153060609606910140))) (node (node (node (lf 1433735) (lf 3408153) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 123157516910646) (lf 7315365933) (lf 7315365933)) (lf 13624713411) (lf 9445746397715736690848)) (node (node (lf 6715326495144419672198) (lf 3342673) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996995749) (lf 6376005711) (lf 199018987208746)) (node (node (lf 4228112407) (lf 3473791) (lf 4228112407) (lf 4228112407)) (lf 106115288604825) (lf 53332287332377) (lf 9445818464107210014896)) (node (node (lf 125906229469349) (lf 12080021521) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244535) (lf 121510733455517) (lf 140203773386943)))) (node (node (node (node (lf 873787397950718084) (lf 141304224686273) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 16912449553) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691372719) (lf 69825498701903)) (node (node (lf 10403094675) (lf 3506473) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 136352327729216) (lf 16040468655) (lf 16040468655)) (lf 125908377247941) (lf 1062977070778040484)) (node (node (lf 7969822190145161576584) (lf 3539297) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100617327796375) (lf 16174948559) (lf 132507057823917)) (node (node (lf 53330676293657) (lf 15033475168) (lf 53330676293657) (lf 53330676293657)) (lf 9224227824150620029098) (lf 15101272217) (lf 140754200363224))) (node (node (node (lf 1122313) (lf 3293443) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 139648178307096) (lf 101716168335497) (lf 101716168335497)) (lf 9371810785588483047582) (lf 14967070879)) (node (node (lf 46732801187861) (lf 3408183) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 125359358771296) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 120409073868947) (lf 3285391) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136297) (lf 1744981) (lf 17114734831)) (node (node (lf 1306066984232058915) (lf 12080021511) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738221977629) (lf 122610245001371) (lf 208915598639164))) (node (node (node (lf 1679517) (lf 3162383) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 116560312827956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 12986944727638820388896)) (node (node (lf 30238650327059) (lf 3178821) (lf 30238650327059) (lf 30238650327059)) (lf 12550856883) (lf 13758980293) (lf 15638241449)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (lf 106115288719529) (lf 990910679573102740) (lf 111225344864161882050265136)) (node (node (lf 55528357437477) (lf 16107044871) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138605) (lf 53332555767885) (lf 2089087))) (node (node (node (lf 1695919) (lf 3195163) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 138550679928886) (lf 12684992683) (lf 12684992683)) (lf 15235375299) (lf 15369789603)) (node (node (lf 84628054144109948558278664) (lf 3473749) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 103915996881045) (lf 7449862223) (lf 7584194637)) (node (node (lf 10805829783) (lf 1106053) (lf 10805829783) (lf 10805829783)) (lf 7084382990303170461848) (lf 1777877) (lf 9445818463007429755056)) (node (node (lf 8412526037914533249156) (lf 12482723857) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356211759) (lf 139103322218709) (lf 1153061708313116862))))) (node (node (node (node (node (lf 548899) (lf 141304359002305) (lf 548899) (lf 548899)) (node (lf 30239724199971) (lf 14228267092) (lf 30239724199971) (lf 30239724199971)) (lf 34638576148527) (lf 139103053717661)) (node (node (lf 401425) (lf 3178785) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 123157785346106) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 57731139018789)) (node (node (lf 101715094462613) (lf 3440987) (lf 101715094462613) (lf 101715094462613)) (lf 846776247694688404) (lf 16040714443) (lf 8389501005)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 34638710399003) (lf 15101272217) (lf 1859763))) (node (node (node (lf 565253) (lf 141303419248833) (lf 565253) (lf 565253)) (node (lf 26940786647049) (lf 98966247473176) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309487) (lf 15101321435)) (node (node (lf 12013756563) (lf 3440941) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 125358553464916) (lf 16040452263) (lf 16040452263)) (lf 127557846040772) (lf 16040927399)) (node (node (lf 50029725442067) (lf 3506533) (lf 50029725442067) (lf 50029725442067)) (lf 855785096552431766) (lf 16175079633) (lf 1135039063399366860)) (node (node (lf 123708011454623) (lf 16643981317) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 51133398212635) (lf 1153058409375531192))) (node (node (node (lf 237585) (lf 3514795) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 116559507521576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779568176) (lf 9371954918371161129118)) (node (node (lf 117110136283283) (lf 3506491) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607919) (lf 131956697071716) (lf 132504104607919) (lf 132504104607919)) (lf 119860593516738) (lf 15638241449)) (node (node (lf 1946378261) (lf 3482023) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 1531274456545656852) (lf 17114718415)) (node (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 9224371956933029609626) (lf 139105067180221))) (node (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 136351522422836) (lf 1417261) (lf 1417261)) (lf 9445602264933595545776) (lf 123710025113761)) (node (node (lf 10268893331) (lf 3293515) (lf 10268893331) (lf 10268893331)) (lf 6863008549520194945170) (lf 15906513101) (lf 7449976907)) (node (node (lf 14832607389) (lf 3473789) (lf 14832607389) (lf 14832607389)) (lf 136901614297241) (lf 14899937490) (lf 141303419363537)) (node (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 68725718556701) (lf 141304358985919)))) (node (node (node (node (lf 1597573) (lf 141304358904033) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 15033573472) (lf 100617059377319) (lf 100617059377319)) (lf 96111964126363120197550110) (lf 9298167940976811278492)) (node (node (lf 1450129) (lf 3227941) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (lf 14295802051) (lf 1603338648727093284)) (node (node (lf 101715631349909) (lf 3318163) (lf 101715631349909) (lf 101715631349909)) (lf 4228309031) (lf 53331750412365) (lf 62129722662957)) (node (node (lf 1318945) (lf 12482723845) (lf 1318945) (lf 1318945)) (lf 11584834534455803985946) (lf 15101272277) (lf 991287))) (node (node (node (lf 1613957) (lf 9482770504547611443392) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582308) (lf 116558433779736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866527) (lf 15101321423)) (node (node (lf 29138736029715) (lf 3309873) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622121) (lf 139652204838996) (lf 35737416622121) (lf 35737416622121)) (lf 127557846040712) (lf 15571108006)) (node (node (lf 10404224882845128286226) (lf 3359083) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 14295916739) (lf 1135037413527748780)) (node (node (lf 7084274890716363292816) (lf 17046741118) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311931) (lf 12765570287955624935450) (lf 17114816731))) (node (node (node (lf 1286289) (lf 3211529) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 131952670539816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421881) (lf 53332555800657)) (node (node (lf 117110136348821) (lf 3309887) (lf 117110136348821) (lf 117110136348821)) (node (lf 7084346957107568115856) (lf 136355548954736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436448837) (lf 2040041)) (node (node (lf 6241361941) (lf 3408249) (lf 6241361941) (lf 6241361941)) (lf 66524816023593) (lf 121510599237781) (lf 62129856946225)) (node (node (lf 8338730055520019054755) (lf 14228185172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187741) (lf 53332555817045) (lf 141304224522429))) (node (node (node (lf 1433745) (lf 3162391) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 105565330604086) (lf 4094042157) (lf 4094042157)) (lf 9445602263833815416992) (lf 8302034753247350751392)) (node (node (lf 10671546515) (lf 3490125) (lf 10671546515) (lf 10671546515)) (lf 1387139475112755220) (lf 8707854109071898132676) (lf 199018987487274)) (node (node (lf 2214846487) (lf 3383707) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 14899888278) (lf 141303419314353)) (node (node (lf 125906229436579) (lf 10201735192) (lf 125906229436579) (lf 125906229436579)) (lf 9298010295745849426076) (lf 123709890977949) (lf 140204578824415)))) (node (node (node (node (lf 1335443) (lf 141304224751841) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 16107315312) (lf 11745419427) (lf 11745419427)) (lf 106115691405487) (lf 53332690034767)) (node (node (lf 1812127763) (lf 3408169) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (lf 14295867589) (lf 128108474179749)) (node (node (lf 7969714099905612644488) (lf 3473761) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 12396716465226540220432) (lf 110016824881924623227781164)) (node (node (lf 35736342732825) (lf 14228168788) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 14564368537) (lf 1693419987324829752))) (node (node (node (lf 1122439) (lf 3195139) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 131951596797976) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548590) (lf 140202833862815)) (node (node (lf 29139004497941) (lf 3473717) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 136354072559706) (lf 62125695672361) (lf 62125695672361)) (lf 6107553867) (lf 66528037642341)) (node (node (lf 102815008776339) (lf 3506539) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 1728659) (lf 7584210991)) (node (node (lf 1335331) (lf 10201653272) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 138003676373211) (lf 2072701))) (node (node (node (lf 1417349) (lf 3260685) (lf 1417349) (lf 1417349)) (node (lf 3959791659) (lf 100067638165556) (lf 3959791659) (lf 3959791659)) (lf 141300197744801) (lf 12986944728738600517664)) (node (node (lf 7822230220957683957892) (lf 3473729) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 139654620758136) (lf 12550840499) (lf 12550840499)) (lf 7315628109) (lf 16175145189)) (node (node (lf 10537361557) (lf 3506553) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 990910679573217428) (lf 62129454063665)) (node (node (lf 29140078338083) (lf 15033491552) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021045) (lf 51133398294605) (lf 1153060609606779068))) (node (node (node (lf 1695879) (lf 3424537) (lf 1695879) (lf 1695879)) (node (lf 90673421238059478307651620) (lf 125356540198966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14161584323) (lf 9445746396616225063072)) (node (node (lf 1253401) (lf 3375445) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 7449747535) (lf 1941613)) (node (node (lf 6375596055) (lf 3506559) (lf 6375596055) (lf 6375596055)) (lf 136902151184553) (lf 66526426865689) (lf 8892402629997261095088)) (node (node (lf 125906229502117) (lf 12080783412) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244527) (lf 139103053766861) (lf 1153061709118554334)))) (node (node (node (node (lf 1089541) (lf 141304224555201) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 16912621692) (lf 1384489) (lf 1384489)) (lf 106115691372703) (lf 69825498701855)) (node (node (lf 12013707411) (lf 3522857) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 138551351017536) (lf 11745452199) (lf 11745452199)) (lf 8412670172895966150788) (lf 1044961022799544484)) (node (node (lf 7969822190145161560200) (lf 3375461) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642742935) (lf 132506252353743) (lf 139104396091597)) (node (node (lf 87045020344130017658339344) (lf 15301640197) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9224227824150620029082) (lf 136904298930329) (lf 140754200363192))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104984289445) (lf 98967321215016) (lf 128104984289445) (lf 128104984289445)) (lf 9371806279240076607646) (lf 140202699612367)) (node (node (lf 86321931657363) (lf 3424567) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494649641645491191824) (lf 131956428636256) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 120410282221763) (lf 1621361844068098088)) (node (node (lf 837756402579759250) (lf 3375473) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136281) (lf 48933972254741) (lf 16175194319)) (node (node (lf 11208532131) (lf 12080701492) (lf 11208532131) (lf 11208532131)) (lf 68723839311925) (lf 138003676356763) (lf 1711436585126035516))) (node (node (node (lf 1679533) (lf 3211535) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (lf 106115557105825) (lf 141302345490653)) (node (node (lf 10256524826167014998022) (lf 3227973) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12282388643) (lf 14832738507) (lf 16712081641)) (node (node (lf 12684894365) (lf 3375485) (lf 12684894365) (lf 12684894365)) (lf 106115288719513) (lf 14967054547) (lf 13577312605488510795824)) (node (node (lf 55528894308389) (lf 16107233392) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138589) (lf 68725987057749) (lf 8523604031))) (node (node (node (lf 927837191354318982) (lf 3244315) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 139650191573046) (lf 15906218155) (lf 15906218155)) (lf 1017928978064244931) (lf 1859779)) (node (node (lf 84628054252200188107210772) (lf 3490133) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 6936804533563976614036) (lf 14027448523) (lf 7584194605)) (node (node (lf 12819112095) (lf 1187845) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433495704) (lf 16711885013) (lf 2056419)) (node (node (lf 8412526040113556504708) (lf 12483436602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356211743) (lf 123709890928797) (lf 1148555359906676926))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304358969585) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10846928735012479320070) (lf 14630469649) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823216705591) (lf 9298167940976811344076)) (node (node (lf 663569) (lf 3211553) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 125356808634426) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 101715094462601) (lf 3473755) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163456660) (lf 16040845519) (lf 8389500973)) (node (node (lf 12819095703) (lf 12080685108) (lf 12819095703) (lf 12819095703)) (lf 33539064422427) (lf 2040025) (lf 1728691))) (node (node (node (lf 1122437) (lf 9482770506747171700960) (lf 1122437) (lf 1122437)) (node (lf 57727649128485) (lf 100065759117336) (lf 57727649128485) (lf 57727649128485)) (lf 105015911309471) (lf 123710025195727)) (node (node (lf 14161240211) (lf 3457325) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 131955623329876) (lf 16040583343) (lf 16040583343)) (lf 118761216049288) (lf 16040878247)) (node (node (lf 50031738724379) (lf 3539301) (lf 50031738724379) (lf 50031738724379)) (lf 855784546461073558) (lf 8855446076609906966672) (lf 1135039063399366828)) (node (node (lf 106113677893785) (lf 16644087928) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 52232909840411) (lf 17114833147))) (node (node (node (lf 368657) (lf 3547567) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 119858042454056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779568160) (lf 1843297)) (node (node (lf 99516339658901) (lf 3522875) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 136354743648356) (lf 106114751766697) (lf 106114751766697)) (lf 5436448843) (lf 16712081641)) (node (node (lf 6241361947) (lf 3506545) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 12544200349672429617172) (lf 17114718383)) (node (node (lf 12013854883) (lf 12885426183) (lf 12013854883) (lf 12013854883)) (lf 95509714816837451367415836) (lf 9224362949183415074970) (lf 139105067049149))) (node (node (node (lf 385055) (lf 3391763) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 138550545711156) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545760) (lf 141302345474265)) (node (node (lf 100615985504407) (lf 3342667) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 14832738501) (lf 7449976875)) (node (node (lf 8117414157133615939732) (lf 3506557) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703145) (lf 122060287918230) (lf 141303419347177)) (node (node (lf 125905424130211) (lf 17046683655) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 123709890978005) (lf 141304358887647)))) (node (node (node (node (lf 1204359) (lf 141304358904001) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 15301640209) (lf 11745435815) (lf 11745435815)) (lf 96114251527134608588390430) (lf 9298154428528259072156)) (node (node (lf 1712273) (lf 3309861) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 139650460008506) (lf 3288719403) (lf 3288719403)) (lf 15369543875) (lf 1603340847750348836)) (node (node (lf 101715094446217) (lf 3375457) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579666835849238) (lf 62128917192783) (lf 68727060930637)) (node (node (lf 35736342749209) (lf 12483338298) (lf 35736342749209) (lf 35736342749209)) (lf 1414163272302936090) (lf 136904298930389) (lf 1040439))) (node (node (node (lf 73735) (lf 9482761497348356702400) (lf 73735) (lf 73735)) (node (lf 89464347790445215167578120) (lf 119856968712216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551833775) (lf 17114603743)) (node (node (lf 46730922074131) (lf 3375413) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695688745) (lf 123159932829786) (lf 62125695688745) (lf 62125695688745)) (lf 1044953874766004360) (lf 15973810342)) (node (node (lf 10404368998033204142098) (lf 3391851) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 14295916691) (lf 1957999)) (node (node (lf 8264866511433774596240) (lf 1187847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504365) (lf 1558296054712582170) (lf 17114816699))) (node (node (node (lf 1417361) (lf 3178765) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (lf 141300197744829) (lf 53332555735073)) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855234388183685070992) (lf 138554572243056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315529805) (lf 16712016041)) (node (node (lf 6241624093) (lf 3424633) (lf 6241624093) (lf 6241624093)) (lf 66524816023577) (lf 119311307415701) (lf 62129856913489)) (node (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 53332555817037) (lf 139104127525053))) (node (node (node (lf 1695889) (lf 3211543) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 116560447045686) (lf 4094009381) (lf 4094009381)) (lf 1597507) (lf 9445746397716005191840)) (node (node (lf 12282159251) (lf 3211601) (lf 12282159251) (lf 12282159251)) (lf 1387141674136010772) (lf 1695823) (lf 1630363545496010794)) (node (node (lf 4228112411) (lf 3408255) (lf 4228112411) (lf 4228112411)) (lf 136901614280873) (lf 1777753) (lf 132506789224625)) (node (node (lf 99517413531813) (lf 11274616849) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 121510733455565) (lf 140204578824383)))) (node (node (node (node (lf 1597587) (lf 141304224751809) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 16643981329) (lf 12282290339) (lf 12282290339)) (lf 106115691405471) (lf 69825498701915)) (node (node (lf 1234000593027235859) (lf 3424553) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 15369609413) (lf 130307497435301)) (node (node (lf 7969822190145161576596) (lf 3490145) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642841255) (lf 14027448525) (lf 139104396091621)) (node (node (lf 53328528777241) (lf 14630469637) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276699) (lf 136903762026649) (lf 141303956185273))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 136349643374616) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548574) (lf 14967070927)) (node (node (lf 46731190542357) (lf 3506485) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 138553095848026) (lf 62126769446957) (lf 62126769446957)) (lf 6107521091) (lf 62129454227497)) (node (node (lf 120407194820755) (lf 3539307) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023607) (lf 14698569923) (lf 8523735119)) (node (node (lf 2617548835) (lf 11274616839) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 122610379350171) (lf 208915598770268))) (node (node (node (lf 1679493) (lf 3293453) (lf 1679493) (lf 1679493)) (node (lf 3959808043) (lf 102266661453876) (lf 3959808043) (lf 3959808043)) (lf 106115557171377) (lf 12986944728738600452128)) (node (node (lf 7822230220957885309060) (lf 3522881) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170915) (lf 139654889193596) (lf 12148170915) (lf 12148170915)) (lf 100344827939109294114947140) (lf 16712016101)) (node (node (lf 12684861595) (lf 3539321) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 972894631594852500) (lf 13577312605488510992464)) (node (node (lf 55528894275619) (lf 15301640199) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 68725718605909) (lf 1139548160517701820))) (node (node (node (lf 1433759) (lf 3490073) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 131953610063926) (lf 11879686315) (lf 11879686315)) (lf 15235326147) (lf 1876195)) (node (node (lf 48930482233353) (lf 3391829) (lf 48930482233353) (lf 48930482233353)) (lf 103916265447573) (lf 6375989323) (lf 7584194661)) (node (node (lf 6375858207) (lf 3539327) (lf 6375858207) (lf 6375858207)) (lf 136902151184537) (lf 66526963769369) (lf 9445818464107209818288)) (node (node (lf 6641602578041397330052) (lf 12214255633) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244511) (lf 139103053766813) (lf 1153061709118554302)))) (node (node (node (node (lf 73733) (lf 141303956250849) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 17046683665) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117047) (lf 69825364451407)) (node (node (lf 14161191059) (lf 3162411) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 139650862661696) (lf 12819226795) (lf 12819226795)) (lf 14564335813) (lf 1062975421309026468)) (node (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (lf 855785096552530086) (lf 15101206733) (lf 139104396091565)) (node (node (lf 87046200935750735069642768) (lf 15301910628) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9224227824150619963546) (lf 16711884953) (lf 140754200232120))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128105521160357) (lf 100066832859176) (lf 128105521160357) (lf 128105521160357)) (lf 1581121) (lf 140202699612319)) (node (node (lf 99516071190675) (lf 3359035) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 136354475212896) (lf 106114751783085) (lf 106114751783085)) (lf 120410416439491) (lf 16175145189)) (node (node (lf 981871590655615122) (lf 3408241) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 1531274456747122756) (lf 16175194287)) (node (node (lf 11476967587) (lf 12214255623) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 9224371956933029675210) (lf 1711436585126035516))) (node (node (node (lf 918828892453732484) (lf 3244303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 123157382692916) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 123710025212065)) (node (node (lf 10256632915856606773254) (lf 3342661) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12282388627) (lf 15906480331) (lf 136905372803241)) (node (node (lf 14832378013) (lf 3391869) (lf 14832378013) (lf 14832378013)) (lf 136902151184567) (lf 14564352151) (lf 13577312605488242360368)) (node (node (lf 55528894341157) (lf 16643981319) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472885) (lf 53332555767837) (lf 1720444884026638398))) (node (node (node (lf 1187857) (lf 3277083) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 105565599039546) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 1859747)) (node (node (lf 84628054252200188107210760) (lf 3539285) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 846777897163571364) (lf 14966989007) (lf 8389501029)) (node (node (lf 14966595743) (lf 1089553) (lf 14966595743) (lf 14966595743)) (lf 9150449853405299277976) (lf 14564368537) (lf 2056403)) (node (node (lf 8412526040113757855876) (lf 12885426193) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823350956087) (lf 139103322218701) (lf 141304359002361))))) (node (node (node (node (node (lf 1204357) (lf 141304358969569) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 14630920282) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705583) (lf 8265136760400524181660)) (node (node (lf 1187977) (lf 3277089) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 131953878499386) (lf 15906349229) (lf 15906349229)) (lf 11953868503918561476612) (lf 1603340847951945796)) (node (node (lf 119309428007063) (lf 3490139) (lf 119309428007063) (lf 119309428007063)) (lf 1499191) (lf 1071978771065200842) (lf 68727060930661)) (node (node (lf 14966579351) (lf 12214255621) (lf 14966579351) (lf 14966579351)) (lf 1414164371881812010) (lf 1777817) (lf 137454121795762))) (node (node (node (lf 1220741) (lf 9482770506747171569856) (lf 1220741) (lf 1220741)) (node (lf 57727112224777) (lf 102264782405656) (lf 57727112224777) (lf 57727112224777)) (lf 140200551866551) (lf 140202833862875)) (node (node (lf 7748434236364146507923) (lf 3178801) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 136353669906516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127557309071496) (lf 15973810402)) (node (node (lf 50031738740763) (lf 3178857) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 1745107) (lf 1080994217999302828)) (node (node (lf 123708011454621) (lf 16912523388) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026797) (lf 1558297154291458122) (lf 16980599003))) (node (node (node (lf 630801) (lf 3383707) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 123156577386536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238511067168) (lf 53332690018337)) (node (node (lf 117108525703317) (lf 3277117) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 138553766936676) (lf 132504104607917) (lf 132504104607917)) (lf 5167996997) (lf 1974505)) (node (node (lf 4093911069) (lf 3539313) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 121510330785941) (lf 1144046262788145326)) (node (node (lf 15235080355) (lf 12886007872) (lf 15235080355) (lf 15235080355)) (lf 106115557187765) (lf 9224371956382669815962) (lf 141304224653533))) (node (node (node (lf 9961593105864873607174) (lf 3424531) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 139650057355316) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595480224) (lf 141302345474257)) (node (node (lf 10671562903) (lf 3391821) (lf 10671562903) (lf 10671562903)) (lf 1387141674337476644) (lf 15906480325) (lf 7315480619)) (node (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (lf 106115288703129) (lf 14497235094) (lf 132507057856689)) (node (node (lf 99517413499043) (lf 17046757502) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 123709890977997) (lf 141304358887615)))) (node (node (node (node (lf 1335431) (lf 141304358772929) (lf 1335431) (lf 1335431)) (node (lf 12282306727) (lf 15302008932) (lf 12282306727) (lf 12282306727)) (lf 96114251522628260181950494) (lf 9298167940976408625308)) (node (node (lf 1204243) (lf 3211559) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 116561118134336) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 13134568226422339960868)) (node (node (lf 119309428007061) (lf 3408225) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091751) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 53328528793625) (lf 12885991488) (lf 53328528793625) (lf 53328528793625)) (lf 1414164371814563866) (lf 123709622493337) (lf 2039929))) (node (node (node (lf 188423) (lf 3162371) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582280) (lf 123155503644696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833759) (lf 15101321375)) (node (node (lf 46731190509587) (lf 3391797) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446959) (lf 125358956118106) (lf 62126769446959) (lf 62126769446959)) (lf 1663051) (lf 15973761190)) (node (node (lf 102815008792731) (lf 3441003) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 1794259) (lf 8523751535)) (node (node (lf 8265006124671624773776) (lf 1187975) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504349) (lf 1558297154224209946) (lf 16846119099))) (node (node (node (lf 1679505) (lf 3195149) (lf 1679505) (lf 1679505)) (node (lf 3154485291) (lf 138549740404776) (lf 3154485291) (lf 3154485291)) (lf 106115691389089) (lf 53332287299617)) (node (node (lf 7822122132367603810436) (lf 3408193) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320592) (lf 139654083887216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6241755205) (lf 1908905)) (node (node (lf 85837127663781805736280084) (lf 3449251) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279021593) (lf 121510330671253) (lf 62129856913457)) (node (node (lf 29139809902627) (lf 14630838362) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 68725987057755) (lf 1153060609606910172))) (node (node (node (lf 1302663) (lf 3375385) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 119858981978166) (lf 7315234853) (lf 7315234853)) (lf 5033730115) (lf 9445746397716005126304)) (node (node (lf 12282224791) (lf 3244369) (lf 12282224791) (lf 12282224791)) (lf 11363464596172608667668) (lf 5436465227) (lf 199018852991018)) (node (node (lf 6375596059) (lf 3441023) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 66526963769429) (lf 9445818464107210014928)) (node (node (lf 125905692598437) (lf 11275477032) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 139103053766869) (lf 140204578693311)))) (node (node (node (node (lf 1597603) (lf 141304224686305) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 16644186232) (lf 12282355879) (lf 12282355879)) (lf 140200686117051) (lf 53332690034719)) (node (node (lf 10134659219) (lf 3457321) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 131954281152576) (lf 12819243183) (lf 12819243183)) (lf 15369674949) (lf 1062977070778040516)) (node (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642841239) (lf 15101206735) (lf 132507057823949)) (node (node (lf 53330676293661) (lf 14630821978) (lf 53330676293661) (lf 53330676293661)) (lf 7010609527555859234970) (lf 16711950553) (lf 141303956054201))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 101716705222823) (lf 138548666662936) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751483038) (lf 17114587355)) (node (node (lf 46732801155093) (lf 3522869) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446953) (lf 139652607492186) (lf 62126769446953) (lf 62126769446953)) (lf 12175256455500821782594) (lf 66527500738601)) (node (node (lf 120409073901723) (lf 3342701) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 14698569875) (lf 8523735087)) (node (node (lf 2885984291) (lf 11275395112) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 122610245066907) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3326221) (lf 1417373) (lf 1417373)) (node (lf 3959775267) (lf 105565196386356) (lf 3959775267) (lf 3959775267)) (lf 106115557171361) (lf 12986944728738332016672)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 14027432139) (lf 136904835899561)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 990909030104334484) (lf 13577312605488510992432)) (node (node (lf 29140078370853) (lf 15301927012) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 51133398294557) (lf 1153060608667254972))) (node (node (node (lf 1695903) (lf 3522841) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 136351656640566) (lf 11611234469) (lf 11611234469)) (lf 14161633475) (lf 15369789635)) (node (node (lf 84626873552489231146975240) (lf 3424597) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 101716973625493) (lf 7449731147) (lf 8389533805)) (node (node (lf 10805829787) (lf 1089543) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 15101272277) (lf 9445818464106941382832)) (node (node (lf 8412490009117514285188) (lf 12215001142) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956091) (lf 123709890928845) (lf 1153061709118423230)))) (node (node (node (node (lf 172037) (lf 141303956250817) (lf 172037) (lf 172037)) (node (lf 57727112241189) (lf 17046839422) (lf 57727112241189) (lf 57727112241189)) (lf 140200686117039) (lf 69825364451359)) (node (node (lf 10403111059) (lf 3195179) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (lf 15638077637) (lf 1062977070777794724)) (node (node (lf 50029859676187) (lf 3424613) (lf 50029859676187) (lf 50029859676187)) (lf 855785096552530070) (lf 16174948557) (lf 139104127590605)) (node (node (lf 106113677910169) (lf 16107044869) (lf 106113677910169) (lf 106113677910169)) (lf 9224218816401005428890) (lf 1794139) (lf 136904768684216))) (node (node (node (lf 11342651529) (lf 3449251) (lf 11342651529) (lf 11342651529)) (node (lf 128105521225897) (lf 102265856147496) (lf 128105521225897) (lf 128105521225897)) (lf 35738356260913) (lf 17114587343)) (node (node (lf 117108257235091) (lf 3391803) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 138553498501216) (lf 132503030849709) (lf 132503030849709)) (lf 113263389532354) (lf 16712016101)) (node (node (lf 1286173) (lf 3441009) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 1531274456747122708) (lf 140203907735759)) (node (node (lf 12013838499) (lf 12214919222) (lf 12013838499) (lf 12013838499)) (lf 68723839311901) (lf 8191345281055680184474) (lf 1711436585126035516))) (node (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (lf 106115288670369) (lf 123710025179345)) (node (node (lf 87421443301523) (lf 3162443) (lf 87421443301523) (lf 87421443301523)) (lf 12550824099) (lf 14027432133) (lf 16175145129)) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 14967054487) (lf 13577312604388730732592)) (node (node (lf 88253503491431971867082756) (lf 16644104312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472877) (lf 68725987057741) (lf 141304358985967))) (node (node (node (lf 139273) (lf 3490077) (lf 139273) (lf 139273)) (node (lf 12685025453) (lf 116560715481146) (lf 12685025453) (lf 12685025453)) (lf 46734412128323) (lf 1876069)) (node (node (lf 84628054252200188107194376) (lf 3359067) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 846777897163571348) (lf 16040730831) (lf 7315693645)) (node (node (lf 10671579287) (lf 1187973) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 1843417) (lf 2056371)) (node (node (lf 1368103) (lf 12886089792) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 139103322218653) (lf 141304359002353))))))
set_option maxRecDepth 524288 in
private def p2476231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8c1ee83d3196227fc4fd80a903320c043c982d1129a27dc41f83f111a2111265cc2fd196b0b4463a4cb187460f7465889fe994b03cc35b81db13e607440ec81cd0ada280c65783a307ba27fc65b8cb5135e25fc0548ca5060211b416a82d7003132de37f84850d0d32d66588cb38afe282a658c34f03321e4c4a68953107e210c46888750892088c07f4caf809625fc17e830505ae033a656c6c510221e6a633c08d01161bcc37a8c669957324c5094ca99436329e37e87b6994b26b44bd807d015a02d457c4ca38d8a324a122c2451943161450b4c9f8f520e6264ec08d01161bcc37e87791032286a64dc6f50d661a1a122c1cd0116021c3c5824513ed20ce4ac88329933023404386cf094d325e0cc8448992b065c427c84f00cd324e046808b009e013439c8c7f0e561dca648c26d04d21122647c5911405323637e8aee991706441fd844699130db41254c63811602241a0832f18c627fa643c0b305d1321605b854099070e942224c8186820e941734c7f811a022c3ff8b4298fb172c29e42458d9e083c1224c7b8d9e1a9a63cc84d009131de20e8c758f1627da639c7b918e3258441f88b105d131be124820f13ed31161078c4498db02dc29f4c6b8f12287a57dc83115f531a637e87b498c7318c4fb4c678ef2284a632c6b31425318e20e846898c30eec3dc4c5f816e0ba262ec25304ae16a42d38125025212d42588af898b7076c62b8b610d1131661fb87dc98af02dc0ed834305d5237e4ab88de98ab11c426c849a98a714a42e04b99903231441f0871b173131463e987d10c062efa5f1c52117c5313e05080f0989b0d645bbc20f04910f861f08b769897138c26f86969893084c3554c478e7a084c3544c4586b20c72621c4e900ba17fc3954c418a6230fc353856b0e7a1cec077807a987f005c35386ab0e7a086261ec4e5093530ee39e877698730134027808d0e561de261ac3df0e3e1c8461a4c378cea1a6a61acaff00ba30ce1f087d287bf1f3c3e883df15fd30c63d287a715a618545594c2f8a5e171c2de856b013e17d409d4aff8bea2bfa616c41d0f4a1fda615c5990ce130a61ee82fe984f1e042aa4c258e721a9a5c6c57d1719308e16484629843123434d4c1f907a243c3294c1d840e0c8260dc62b0ad1306639d86a6982f00fc08c4c158f26304e5b3894a98230a0c02e4c0f807e045a606c36f0f35302e2ce879c981316743cf4c0786de1e72205c0670816232642f89391191301637b87b69807162c2a94c018afe15a25bdc36516f5218e16983c705f920ee033883b10c52ffe1d8838897fb23d44af890e97f71b2c3cf4bf98d961e625fbc6cb17eb0d5c3cf4bf382720e825f8c71700b92fbe1ee87d29137211444d4895929e22525f6cb5f12352fae1b08be98dc21e7a5f3cbdf0f712f9624b869697c71c5c3bc4bbf8e362efa5f0c41d17012f7e57388b097bb2b9c47b4bdb8d961e6a5d6c41117592f6610786a8976b0b642138bb497af2f044494bd58c7e2f4e3a187f297a30ec45ad4bcf841e2dca5e6c2a100f52f2e41f891097930d5c3ce4bc79786233a5e2c3690f392f0e4af88ae9783257c48e4bbf8e3a01725dec91710e92eee36d8798977320fc4a64bb7929a253c4684bb58f5a0e6a43cc95910f12ece16c83cd07352ec622c839a975f0f4c1cd4bad85b20c7a5d5c5970f392ea624c805c974f0b441ab831e974b0eac3dc48979082225a5d1c72100b92e863668b9f86e61e6a5cec1bd04c12e6e39c87f4973318043e74b9792962e564af895c972715ec3cf4b918d7e1e7a5c7c3690f352e362938566971716143cc4b898dc22d9257ac7ad082e2bd25c3c7a70b812e163708b6297071b843cc4b8185a20d4418f4b7f8a4e15dc316856496fb20342344b7b859211aa5bcc6e10f3522de42288b696ef0f7c02e4b7592be22bc1754b7385a20d4c1904b71908623ea5b7c8150f3923e6490894311f12db61758b6b91f62da648b88b496cf257c47a4b658b0a1e7a5b1c36d0f3d2d8658188b296bf25ac4b44b5d8c6e15aa5adc5cf0f712d6628d866e96af0b7416d8018917b0d743cd4847908e22f25aac7390d592d4e010801f05d52d461ae879c969f1afc3cc4b4d8b221e625a5c369103e1e6a5a4c6750d552d1e29385790acd2d1636086aa96871ce43bb4b0d961a22ba5a0c2d106ae0c8259fc581167b1b1459dc81d0f312ce636386ac966f0f743e84b358d9616143558b338f02159a598c3b105cd2cbe403859b0f392c5626d8b14965b149c2bd856496570a3412c4b2991be255c46c4b278d361a64273871900b92c9637a86ea9647082436686aa96431bf43744b1f8dfa2bbc58ec6e91637256c495c96b12552c6640287f2962f19f400c4b1589ba1f3a589c6790f0d2c4639f87ff0fe52c3e48e8b0d92be252a585ca2f016e2972576caed00092c26054853e960f10ac32087fa960b04e42e04b0390822482580c56d0ac52bde00281dd15ed2bfe2f9805c95fb161c2b3485b839a072a427c85b106b012441a884e95f720bc0024af9800a2bde024882f12ae213257ac2d3078e0e6a579c78315c12bc63838aef87761eda576c0671066256442d4aeb90b6019a574c11d0152029a573c83f12c12b9610486aa95c703a42b34ae1841e1aaa56fc34114d52b765358adb869628f256cc4970aa12b5e197833514ad) (ReplayFast.packedGroup 6 0x16445594d47804e057c5df4d45804e00ac2ab4d438ff61fcc20b882c9a8314f447c868a9a7f109c1924d3d8ffa345a69dc2b70ebd34e617b869a9a33164468c4d378f6a2f7429e48f7929e23da69ac2d90f0d34ce5738688923f253c48f4873929e21ca698c8090f3934be6388c6096d32da46664d2d8da21e7a695c79d0f3e1b6c4144d298af233fa693c57f0ce1340607489f696d334042bc8b6918e9037635980dc998f028c09d4b699a02161c5b44b5792fe26bc5ab4b6998ce349c3d38a031a0215b42978cc70b9227ac2b580ed162e1e1c18c82d10d5627cc358834716d1349e680804b009e15fc3074d258cea343268ac01501e215aa686c2d10f0d3406633852f198e158a633ccc7011a0224025804f1a023494303860d1a1a34546338a1e9a4b34046638cfe9a471ffc39c8d169a4311f42564d1f8d9e313268ec2090d51346e35f86a89a331b546894d178f4a1fca4a0c9431281345640986709a27125c046808709593446609853c9a1f1b0434b4d0d900219c2685c2d70f0d34062bf8d009a1319d40f88c158d861a6a5b4c0b7182a14fa47dc8fb16d20ba2683c6d30ef1037637a80dd0d113416361869690bb21740334d038d7a1a5a680c04b009e15e430348418e2a21025a1c08d01161ac45a1494d8332194c4a68792923b0d3c48e89ee985b200c6164915922e245267fc5270ac533f6245855499f71bd43444cf996361baa67bc2d918e933d6130839c9243005409c892099d333a44fb4cf38e7220b266fc089010e16441b78cde99e307343444cef8dee1d5a676cc4d13dd33ae1d887b899d31e2c50b4ce78f72076c672c967116e0b9a4b4c96912d624ea671c2d30735338616f826099bf032408d4ccf8dee1ed2663cccf198d33765ca890e99b31e7c1ae8828999f333c027804b0c5a18dc3058cdb13ee1e9466c4cdb8f16333266cc5790a4e023404389af12fe2d1c25280ed0916006458b82db0f0d335e16c839899ab0fbc39687f499a7030c1814b8d81d22e3263fc6c718fd33460ed8688999f013c0258cc70c5a18dc3034ccd9982285a665c81119931b6c5c54cc7943e33166608c6699871e3450f4cc1811a021c65fc6cb0b0a12aa647c571191d32f605b82ea9177253c45d4cbb85d614ec3454cb98112021c074835b023132ce07481189963012c4bf80e901da033a60fc7fd17b52f2e026897f037e07d247acc1f11e92c5e4d7897f0cf62c5a4a6cbcb1299328e35f8a0e993b0adc1174c8f8332194a5f6c0a502792c3e13083a090eb0adc3ab486b91aa286a41fc08b010e0d845bb483d97da1a222a5ccb9015221d42b6854b10d62c3c50d883d107e285a637c36d0f3520fe2cb8a0b18de15b43da8961107e23dc29f8c8e98df176c647483d907a31aa48ec08b010e0c9c19d8c6e907b19fc426808b01121a2448e883d12961e4c3c58327069a27dc4ff841d08c12c3e435854b10ea19fc2b68c9d1946285c65888030ffe27fc509834d0d661e4c5878688996319fc2a58c9d0f4a013c02687d10e4e1b1c6494ca38f4a013c02687fd0fa2328c3934caf8ef632a610a86ae994308543554c9d98d63282435c54b0de61bf437a8a1b1426210450f886b1022319e3c48a16924312fc2e3486b8dea284c3638c6690831e943ff87d08a9702a42b68585142e210437986fd0dea286c509886b05f232bc4a5883d11ea1e2450f88af0b92152c29f8a02915f1e943ff87ce90d721042c28a17074603cc05488750cfe15b4026804b12fe27cc066834700260bbc0fd88af107a252c435879291ab1e943e7486b8dea284c3588c9d10d521062c28a17074603cc05488750ada012c4bf88d513e603541a3854d05de22cc42089210d121adc64c89ee91ab0e8c17c82f511aa1a2448e891f107a20fc4a58961195232be1ee886b90d627fa46ac08b010e1ac435b824b13dd211642288d499571eb43fa4ae795ce247a652c35705a20bf243ac0dd194120be045808706c2092a06ec56d01ba20f44a5882f13fe0734435c67f0f12287c4188793109b1ac43598caa90631e2c4fb8327069627bc0458087041e0902417c1cd105e27bc0ed86b713e61e243c58a1f13ee2f8407489eb069e1e4a417c08b010e1e2c4fb820f06b2090210ec21d088503762c3895d0af2280c06e8a1b0dfa15fc3e2ca0b048b176c3da40dd923a09144f781db03b207442c28ca50af2280c50b86b713e623d42b6804b12fe037405482f5019e023c6598cb7135a25ec03e87c5090600144178831109a0124421c5dd0a7d1f16343853d0de617242e587d50f4e281a06ec57f141624742c28a17048a27bc35b81cd03b607646528579140632dc4f5832713e619fc2b689ad12f601f4657894d12a620fc42188d110ea1f1465d83a307ba32c41e989ff06f602b405a89fb03320c1c0248445089221341fa8223106203f443580dc9977013c02683030efe0b443e987d506f6206439347c58ada09144f781db13e6161450b86b7194a32bc0e687c4995f0c9c3c947c58b9227ac1938a17129a20fc4688911196a0c0c1d183dd07a61f143e589ff13f60664222865307de0fdc30887f7143d329612289ef03b627cc4ae81cd194a286c37e85790b0e280c65783a30f7a15fc2ed8a0a994b329465cc58713d5329612289ef0b0a285c35b81db13e624740e6856d069e32942bb8a0b1972)) (q (ReplayFast.packedGroup 6 0x294a709ca3b065e28f2708c3a5135d30c66188abc9c1f2af42e78ab29c1b18fc32080109c1713f42554e098a1e14344274e07893a12843b94b97972e329a702c0cb07b60bfa701ce03147a0d3c5124e0386760ce45104e018dfa29ca6ffc183027937f656085cf156d37ee56486b714a137e638c805d1bef126434e4df5853e0a8c0e54df384261aba6f8cca7158937be36386a69bdb140423d4deb80aa01443058d449bd300d42b34de78f1a28926f2c1990ca9378e1fb840514d537766ee8de18dfa2b226efc183027537763438ac89bb71bf43434dd98f1a29a26ebc6f70dfa2b0a6aec0291ab9375601480270601345624984a49883122c2524c3f8cf61a9a5d9c6b50d722b125d7c2ff060a0b540fb49e793ce28f41998a2093cf0d241988a2493c7001c00482e293bf15540b0855093b703b418f49d791c2173c48549bb80260b5c4dd49d387621c1c4df89cf97be1eda4e5c0590275271e01b86ae92f306f44bc49c394460d8c52949bf83b62cc24ddc0c3136f0c0417f828303ed26ce2c88bfa935f0cf40ed82e6934f0fc41988442932f16445c8497f83320d24224497984ee07d24b5c1d90d11257e33d8c4092b319ec61f49578a623452490c7af124100664d080189287264c4a14939931e24e2494c9891251245e4d38916921726644854907934a241a480c9ab120123fe4c288fe91d7260447548e9933a23a2473c98311cd238e4c688e291c3265c470494f8f522eba4a4c411176501ee4bf807a919b25fc4664033804a00ca020c025008100ee03f803a807b01fc01e403b805a00ea01ec02d007901ee4bc807a8023004403d400f801e01ea006c00d00f500664ed80189287272c00c4939938e0062494c9bf0031245e4f180189217274c00c490793be0062480c9e7003123fe4dd801891d726cc00c48e993ae0062473c9b70031238e4e1801891c3273c00c48cd935e0062038c071003101be0378018806f00dc00c403380660062039c073003100d601a80188093233402440679216019a002c90b0009235e48588e290a724e44294839927220e241bc949106d23164a489289117252444548bf92b2238244fc959113d22764ab889c8373253c0dc485f929e217a26ac95f09a902564af8094914b257c48048a392be22fa444c96b11fd053e46b814e90af235c42b488191ae231243bc8d710ed21a648b886890c3245c430487f922e241a139c94304e5135647384d490d323ac26a486791d21352139c8a504e521964518272837322240dc414f9102053a430c87f029d0256432809490bf219c04a485790d20252033c86100cd214e42f80668093215c024485190a2012241cc8530091001641c8004906f20dc0024c4180223102617c7a7185d30fe0088c3e9a2b004468a49218a6e248261cc08b1871369e1bb8da69af30b6c6bc4d6386b6358a5d7c2d3175d2d0e3ff8b42988f19f46234c498cfa3122631c32718c52ece3d48bb281b700bc06d42bb81060aea15cc0830571066e040819a833b02040ce41df8042077a0f0c02103c1081601882048913008c24444878046121a288c0850a212c463d28b10964719f4591403b803a00ea289c0850a2500f600e803c9ba71b545b24da9902a36a2627c36910c520fe366883e987b00ac61e4b2b806a313a583c7ad160d14960468524819b009c06640d1804e0342067c027019d034e01380d2859b022c16642cb81160b2a0d5c089035506c604481b0808300cc020426584ca2caa0d6c089035903c601a80f0843300dc10c40d5804e0352167c08b059d07f601481fc835f02240d7449b8056126a0fdc02903f507de01481f683f300a40fc41f5805207d26c7c0891b1d352e26c8d4a9abf35846af4c55805631526e8c6d70f3d373e0cc833f088937360b1860f1b97016c1f64dc98ee213fc3bc4da98f5236a26e3c789154d371639c8caa9263250c4984dc38afe128a6e0c57f0ac536fe01f811a9b7b0dcc6c54dbb85ce22c64a788b0925b257c496495d92ba252a42cc85900cd36e613d82609b6f18b43fb4db581660f0c17448558092242c42a4db38de61a726d8c5cf153d35fe6bf8754919323240334833906600126d7c5cf199d236e4a488da9b5b01d41304dab81520ba26d4c3cd0fa1369e3708da58b3a1e826d1c03f0221368613b82609b3f07140e183989b3b173c3da495d92be25743db4d9b84ee0e626ccc77d0ac9365e26e87289b2b123434b4d938c6e1fea6c8c52f0f0d363e0bb81510359363623e85090949362e36b879a9b131c1c6c04d878dc21e826c2c2d91af9360e28c84a69b031d5c6bfc7b717e32e5449e4725892a1a5a38cc71917e11c8e391805b0e4935f6107831c9af71ad443a4d79842a0c926bbc05900ae1c9a596c5290bde1f4c62985bd050e055458a805c886b06140c48b2c886710d403a8432994319f46504d75856e0fdc2214bed85b21e1c1cc839f084a2fb26b9c3971ae30a7c1304d6f8c06180402e4d6d8bfa17fc02e4d6b80b2016c1f34d69831210da6b3c8050f31359618082fd02be033a6b1c41b01ca0c7a6b0c7ab0f5e2a326afcab70f5a2a026aec02b0d35356e4028cc89ab3079434c4bcd806e2f326abc74108521fd26aac027005615526a9c27f07cd35462938d4f8af6154a6a6c9df00f511de2e085c308ee12fa42cc95710b1352e23884be9a93) (q (ReplayFast.packedGroup 6 0xd0419a8f809f87002c00480071f2a241c3c2802b004e15b42b78fc18aaa250a7dfc7851f7b002c00480070b92176c6a289429f77002c00480071f2a241c3c1878913563ee639c8dee9abb35744ce4fb78f1226aa4f1c417083a278a7dac8e305b23eaa7d9c63116213ec60058009000e3e547d7c789120d3eb60058009000e3e5448382d11f571e2c4c44fa98e821cfc03d4fa78f1a26225e2c82117893e96355873d04313e8e4038f8a9f0b014401380251f093e8602980250052091c1258295059d3e7e1bb879c9f2b1b2c7ca4f9d8d62002c0048007104220744c780190e0e2bbc4b086cd1f373d6c4734f998fea3e5e320863f083e01ea747c027004a3a3a7cac02b004a161425449cf939e0ba27c9c9610f6d3e462cb87989f1f0adc4d34f8d9042165c5e24f8b8f1a26aa7c4c8131f0f165c5fc4f858236045c0bc81ae9f07066447a8c6c9f0324a41688984862b0c543574f7f882e20243fb4b6b96d614f27bec48509062be27bdc6f30e0e1a744ce4f798a0217127bbc59d02253dd60be81ae98170dbc6054f73835e04427b8c5771e153dbe0ee86889edb0dbc7b5c0c905fd1cae02c80570e553da636d84ac9ecf0f8c1f2805c98231f443e7869902c630427b2c3d507ae35bc02e84e70f9d3d8e2e58e449ec309ec1cf4279873609e41d04f5f99c60e7c14e8db89ebb07c434c4f5b83b63c3a7acc6b50e5e1a1c7abcd7b178224f277cc5111df223b20c9c3bf032611224b4cc5912d235ea24fc5f90f9e1f4c143849f00ba138c334867308ae3d560be81aa893f056c0af849e9ea71eb421383989ea3131c2434f4f9416003c006890a95ef075457b471187821c443db4f4d86ae0c727a5c3b10baa23ea7a4c36710c53d1e31f87430ff5397e4048e5e9e8b203c6db4f4382fe03c27a0c17515d53cfe1078361048d3cf605582e89d2b207c74a4ba98aa615540b18ba89e77003c00880349e73009c01585589e6f16345a84f358a4619ca799c5210ce53cc604b80cc9e5f1df440b87d29e5b1acc5244f2b868e2882794c82116a13c9e3838754822b06a408a4f2592b622242d348819102259a08ac35b02293c8e15784429e4306a43364f1f867e317a24fc8130bf21564339849f0f313c7629485e50aa53c6e35a8cfa9e33208478bc597169d3c56317862b1c9d3c4e04280830eb92e8e38f8ba29e2339ac0ed8a0c9e1f247c3444f0d8bf23c2e293855299f7076c67d4f098a2201244784e89875e3a22783c5d30a793c161a2833d15313c0e1d28e389e031bcc3ea4eff86923ab277ec3490332111a77dc6fb0ead3be64b588349d530fdc7544e258d82389277bc5291d953a5e74b8cea984f164436a8497184e1a6a77ac50d0a1e06441f9884e8297065c0a586529de7125c7774ef188fa326a777c5270af21542776c57d0aa53bae29485ef0aa53ba62bc85529dcf16745c84ee5972a3012771c6d50d313b865ef8cea9dbf0d0c62f4edd8f6e176c37b8aa48e1f1b6c3cf42b385661c3c3ab4edb99d633743284ed9810a382276bc33f1cf13b5636586a69da716745fd4ed18b0a158a767c88912193b361fb8e2b874a38aa765c59115b13af675e85bc9d931b0434d4ec78d7a19d438a86989d8317447604ec587ee3b0e1d28dce9d8304942d44ebf8cea3aba75ec1830b893aee6a585c49d73085c3574eb782a602640664eb59146233a759c153013204ec758c47109b201dc25f4eaf8d821a9a643c3af190d3ab61fb8eab87563aa60cc84449d4f27cc0068011001e23fa752c6fd14bd3a8e5ca8cea9b63176c6d84ea1892e30da74fc011001a3a7600788e69d37003c4834e9991460e2274bc965122a194a74ac6d111793a4e3698c369d231cd442c4e8f81d2045a746c1cf15f13a2e24885509d1302e41764e87816214fa742c6db0f413a0642c8e8115d53a0e33a86989d0331e473488329cff392c7224e7d88fa1a6a73dc85915d6217441b8c791c9639a273cc3a51cb139de2ce8b4e9ceb2a741f88a7a91f723ec29f4e7385b60b744804e7181d22bf2737c52f042a15ac31a8e4e9cdb1cbc5654e6b80fe020c1184e6988fe14f2733c6d30ee139962c3856487bf1e9c1ef4e638b0a2fe2730c9811cbf0dd46054e5d8b3a2fe272dc7570eaa0ab47044e59816e373c72bcbc705d139561d281910889394e1d78e5181720ba2727c011001a00da6a7c6750d7a1a62596c5011a952c563d385ef0fa61f3c14385291a8a2cb46a7815f00ba2c542e280991bbd353e29485ef1a9d39363608c369c9717742ec88349c930d141d6454596d61512723c0b716da391208ac0e9022939162b88c6c9c8703a42b24e41874a0ba271fc72d0d4d38f66948b470d4e14140c386429c771a6c34b828503e938e615b84429c6f0d6c71ac0e9063d0eb61d68e3383ae0b9a0dac231045e06d41024e31856e25fa717c8c1120638b662e83869c570adc19e84428f470dd43d14e298cea1afc3534e278cea1a5a712c67517c9388e2048407109d3886362879a84e707641d382b104a609ca70fc3630f3938760948af8910f16544434e1b810a020432b4a07940e0044006800f11c1221e1ba879c82d722244958c5d0dd5024e0b58093028204aa139c70104e5066e0cd8839110d38662ec84850a79385e47b89029c2b38541a5834114753856520834514ad384e7098339068a) (ReplayFast.packedGroup 6 0x30563618c369827149c6aa45998016002400385db1f7a14a44a1444b88963e5c2cc466d88de12da2ccc0070012002c2cc844b1a8a26247e280070012002c308805300a220246098cab0fea23fc4c683eb0efa1eac7a5862d000e002c00488e1182623fc48b89991bd6275c4c98e611aba26041ba846503163a5a2cccd450896200c3d28f98889735144c4800b0012001c6d9844b1a2e245a225c009000e002c22588ff1e0226643368598965f1eac2e0466d865e0cb44d28b2f1301166678089990f6636cc7b987f9082e263400480070016112c47f805100aa1fcc3d588e10cda241c60a89810352166260acc15132615cc6ae466d800e002c00488e10f66105c4c68b2f11d619b42b68f7a8cdb0144015802700aa15543ce860d089e19b27bdc58d1aba264a597c375165d3c066d98f730012001c005844b11fe3d2c7804f738efa1fca7a5c327065e0cac4d28b7913053c0632287b31b661fe420b898d0012001c005844b11fe1e2c4d287f30f5623846f589931e0239862b88e609e033d2c05b8e609b670024003800b10123f12225c43f004e00a418083031e02112c3fc4d459312002c004800713c635146d98fc49e0310fc0138029060211641814ef58bb6333a6d9c421101219043fb4d459312002c00480070efa1e943d687df0f56245c4c688e11a8a26646f589930f1626947308571182623fc1968d5d816e3d2a609c43f004e00a46094d4593c6068c6a245998b3218342c78d549a8b1eac3d287eb0fbe014402a8d450c1a15fc3364d458efa30562bb8d5493c71d144f14c1386d20c024f1c74300f51d461e38398887f1e0c01580291b66260c21f8c15133910fe0058009000e3e544838c1313323f0c7e0894b17863f1c49482d9131a0b4447f8f01131e32041d28f811a8a25544228951128235747dd80190f0a25dc00d81dd1dea0abc3a8875513c611141fa843f1db2250c6438fcb1aa9278e4be89770036065c0c88e088ea30024003800b1f8e24a416888ff1f2a241c60989991f863f044a58bc305b22634780898f1902077477a8fbb0032278c2e48953122a2d9c34287511f6a14f44c94ef58012001c0058fc712520b4447f82d9131a3c044c783a51f02351460989991f863f044aa884512a225046ae8fbb003225f44bb801b08921d7422181971de936ce780898f1a8a304c4cc8fc31f8225444a0894b1786002c00480071f8e24a416888ff05b226346ae8fbb00321e0c0158029056e38443ab8db313393c060058009000e3f1c4948fd11ef5392614c82cc9a8b001c00580091f8e24a416888ff1f2a241c3c1872d1a8a0d1472489829a8b1cb44f185c9182626647e18fc112aa2114003800b00123f1c49482d9131a0b4447f8f7b1aba3e54483877f0f123f444d5898f074a3c044758dcf129a0fbc6a24f01800e002c0048fc7125239563c28e709a8b18443fd49e3800e002c0048fc712523dec7ca89071f7e26043c48fcd1fa226ac6a280e90e5a278a724c6cf17b1351660989991f863f044a58bc3000e002c0048fc712520b644c682d111fe1e146a289931ca62554422895112823dec6ae8fbb00321dfc4bb805300a2006c4c783e70faa1bcc3aa8757055e0ad476c83f51ca9278e60989991f863f044a58bc3000e002c0048fc712520b644c682d111fe1e146a289931ca63efc4c08f7b0efe014c02889e307ce3c0472449e39ef61dfc40189e30fe9392660989991f863f044aa884512a225044a58bc3000e002c0048fc712520b644c682d111fe35747dd80191f2a241c4bb801b131e3dcc1af88e7056e3c0c724875f07e60fd476c4f7398261dfc0288027004a3dcc0888f750ff53dce6098007001600247e3892900a2009c012842f062e3dca7dfc7851a8a264c60989991f863f044a58bc3001600240038f95120e3f1c49482d111fe0b644c68f7b068e02dc17483a51fa224e2609c00b0012001c7e3892905a20b647bd877f00a601446098fd30fa63f441f34c13800e002c0048fc71252304c4c0800b0012001c7ca89070f1226ac074862d1f7d3f4e7bd88011f6226aa7e0c00b0012001c7ca89071f8e24a46ae8fcd0f25304e7ea8993001600240038f95120e3f1c49482d111fe35741a38fc1016e1e4c6098fd29fab3dec3c2802b004e17e42ab4fd38b9214fa0a3c447028e110a7e4c8011a2d3efe3c28fc89f6b3f0c3c2802b004e35542ab85c90cb206647e5443f801600240038fbb003225f44bb801b056a10fc7288e089ef7002c00480071f2a241c48b8f7b1f6916662cc866c9f5b189c3fb4f7b801600240038f95120e35743c28fbf13323f4c7bd896117721e4c3c4856d1f821e2c4d58981125218b47214f7b9ef61edc1d88fad13093f4e004800b000e3f1c7e94fbf9ef6002c00480071f2a241c6ae8fc31f7e1ed44b08bb90f261e2c7e9cfcd12513f46168800b0012001c7ca89070efe1e244d58803185a278c320863f0fea1d1403d4fcf90361f4a7e0c00b0012001c7ca89070f0a00ac013856d0ae63f027e6c009000e002c16888ff1f2a241c1a28983068e26047c08939064e1e244d589e3041e03a41914d5d801600240038fbb00323e5448387830d621acc6ae4fcb8afa26027e4c5830ac93f1e0058009000e3e547e2c78b120d3dee0058009000e3eec00c8783005600a47bd4f81801600240038f95120e)))) (q (q (ReplayFast.packedGroup 6 0x2f0c70882e9130602dc1058bab13012f6e004800700160b3c4838fb71f4e015217dc053005600946c1407b80a610fc0158027004a002c004800700522f6c17d88ff1b6626647478d8300f53a3e0058009000e0b3c4838d2f1326263c1208055087e3f4c18f8953177a3a3a03dc055084a108c03d4bdb80aa10fc5ed87a91f3626ac21387ff063e1fd43fb81871f513e7628d876e9f37002c0048007059e3eba747c0550016002400380d701d23e8c4754d55833203ea5edc00b0012001c16789071f6e001c004800b122e0b3c4838e4d133a01542138fd312962e546aa4053887e009c01480531f812eae072807a80a7014c36389a080a709040058009000e0b3c48386b10f26252c5e08e4d133a014c67d88e680a71d2402a843f00a600940148fc2859f002c004800717b62664167891710262eaa167cbdb13320024003800b1e7e23fc4c78e4d133a3a3c40e8f9d00323e8416786b511cd3a3e5ed8bab13310b3e726899d00160024003870715e225841678f9a97b72f6c0058009000e3f6448b881100323cfc47f80551a5e264c4c78241087e3a3c47580b703323f6c488891910e6211407d80d7063e0fbc22382b71fa13f6e4c7800b000e002474788eb033200ac0128fdd1fbe3f6c32b4fdf800e00240058d2f1326172c470852f0c223b427eec02b004a19647edc5090b0a1b2c2564fd98012001c0058f3f11fe34bc4c9898f04823a3c7bd88ea9faf109c6554fd58f4a1ffc3fb4fd3848239344ce8055087e1e4c35b8d7d1305090612089a51fa60c9c747ce8f00a93f4e004800700160c9c12089a51e7e23fc47583431fa30b3c4c14e8f8b123a3a7e6c8090f353f2e282807a9f8b20543cd4c8d991a245a7c2c8051f093cfe21f8dd4859f015401280290d9a3cfa120c32700aa014c01280291f963f144c1820f0482091c14b86c91f8e0b3a7e2cfcb00aa002c004800706963f1449c4fcb80aa0c9c21f800b0012001c6be831f11ce0d3c07489809f8f015421f8789135610746be4fc5883a3eda7e1c20f1afa3eec1204fc1860226127dfc503097d3ef618d856a9f770a5c1674fb586b63eae0748bac9f4f10b4217807a9f47066405b80fa9f170adc1dd8d809f0b20247d04f818f6e3dd65ca88ce9c9b00a40158e4c9c670d6c0d4846080a30e8c4c7805500a601441f78427085a10bc22283e900f606647d98998931316643da405580160024003898900aa3f12716c65909e2144a02ac58513121e2c3c689a5135601544d0844b900a2eea02ac9890f162694003800b00121e344d58055130a10fc013802906020db4473836f11d63e044cc83030746112c4c782b712fe233c5ca8e2d0ffa245c2cc87b89c5b26243c58bf9134937fe21f8027005235c61e983029aab0e8c6534c138baa1ee2587c8111775275e2ea853e92ef0edc719455b8bb633aa02ac0551302161c2258055130235542ad80e700ea263c4c48051004e00940058009000e044c0c58f7502f605dc6cc89771906275c47149778ab601544c080e7004a009c089817b00a2112c6aa8f751b323e9c4d587f712ee264c4cc8007001600242b2852f11c2172c0bb80751312233c5ca89d7131a33ac48b87fd1f89275e21f805300122c3a4bbc051004e00942be852702263dd42b2455b93123e2c2258d551312263c4be89770016002400d80071826184431b88e10ab61e943d68917131a0eec4eb8c6107e2256c42388891c59156e02a89810b0e10fc02a89810896355402881af1826156c3c3863f00f6001c00580090c6e23846ff861113322624172898f12fa25dc015802700363e142aa89930b961e2c4d2837713c619d4473899d1ae226341f883a51c5e22c47084d71887e014c028842919560e6c3fe83ec8ab7009c012855b0ac2044a609cc1313121e2c4d289e31a79304e2258d5500a206bc02a898105ca014c0058009000e245c1f68d710b0e112c6aa8055130226240138025001600240038f850226035c7e2844b131e0eec6aa899900aa26044c4800b0012001c60983771326239c2ed8c61043b0ca44b08967116222ec42282e7043a0c326b8c44b131e262421f80530016002400383ef07e2238c3d68d7107313e664678b9518c135564c48d551f153e5e15284389aab01544c08007001600246aa859b1f03201c5fc4e8d83ae3a32728c3b91ca1320e19483f1190535c66b887fa9e031bd400c40558016002400380551aab3eac4834d2f8a4e15e46aa40559312112c4c78329001600240038d2f13323c0448b8f7b00aa250a7bdc3bb1e7302dc2ed857111f501567808d2f00a916664cc800b0012001c2cc89d69e0316144c48f010ffa3e2a780c44b01e63c02609c57b182534be2c08c13132634bc2e480b701e62624225898f06520b947bd82e91e7226747d1879d0f321b5c1bc4f7b8016002400383a307760e9448b88e310263d2e3d487d29e73160407982e50896263c0058009000e22c44b08f39122e3dec40e8af100313ce6079844b1e7134be225898f000e00240058f4b122e0eec4c48329016e34ba7bdc44b1e030b947804f4b8b0203cc22582e51e73204c780c79d0f321b841bc444b9312112c7c540558b220144015802700aa155479c85290c153a1640f8e849cc31cbc5924deb812204aa6d9c02b004a148c2bf84ac9a8b14a42ab48c79072231a611c8191845) (ReplayFast.packedGroup 6 0x15fc6e18ee1057e3a3c780849b18aa139c78a8f371ada18bc33581790ad13cde39d862b0a0d3c5639e86ad052a1dca780c9f70d8e15fc2918dc31d1e0afc2938b471a52061c3158d6d188e24a461dc0970aa50afe77089f70d8e15fc2918dc31d1e139461e85fb168e34a402e81870cb618ac6b682bf18753b864fb86c70afe148c6e18e8f095619d475f8c190d561cf46b6862f0ad2039c0758041041200ca747c0170a6211d461f85630d561cf461a4e7f9c9e1ea42ff8b9715fe39be1ea87d09c9f1ea43e987cf07ae2bfa726c7d30fae1df43bf85570d2a0c0a6ffc6c9041a1aa26fcc7a510062f546ea8d6d0c8237a621087f69bab200c3d28db38e8a35be20f87f49adb27dc007800d002224a26b2cd29168e061c0784d2f804600843474c538a523de46294cfb97fa14fa66ac9eb001e004400688ea98cb065c2ee865296872d0c6324c8d856a213a628ca1312fa252c5e080dc800f001c7b24c43800e3d9a61ac0071e2930b60038f3a9747001c5d14c11800e30425d4c0071751127e003849e87bf001c1ef4bdb800e393a5dfc0071cdd2eae0038df880e3001c038406f800e01ba01ac007006901ce0038072806f001c01b4b9f800e37a24e3c007138d2e660038d6e8e33001c38c4b97800e35b25bac0071ac92c9e0038c50961f001c6214aff800e2efa57cc00717312bde0038c3487c3001c1f049ab800e2bfa4d0c007164d0176003805c909702dc0cc89a501fe39fc425803c933b058c0ab839c933311f4343498f8b222fe24c6c0070f0600dc35886aa930b055409d49819f5e240247fc7f10ad5113e1ee844f02ba05643e988d58efe0bfa3dfc78d12011dae0ae81ac8ebf055c09e466389e23d0221fc2ff06060db40fb42419002235202ac3bb0f7d0146242848315ed00ae0ec81d115f1009e1ac84111b0900962cb8e84803703bc18f400b8dba1e82004c8211e6d001e00d856d00aa00ac01380250016002400380511f2a241c2b9856f1302266407481130ad2198c25240538c5a34a2028c0070012002c58740299dc22cc200dc055001600240038053003626041b189071f6e001c00580091c9a267402a8053003626041aa88ff06be239c0ed835b131e0d8c48382410d6e1e4c4a58bc31902238c5ca8427005226846e287ff191900a6003800b001239344ce805500a6006c4c0835511fe0d7c4738363120e090435b879312962f0467d401b9c9a26740058009000e014400d89ab00523c0200dc05300aa006c4c2800b0012001c1ab8fae80a3014c02a801b130a002c004800706ae241c7db805300aa006c4c28351131e01440cc89990ebe37fc4c6876b0482002c004800706ae241c726899d06a6239c35b879312aa21144a889410f4a00a44008019056e35ec66a844280a3014c02a801b130a0d444c7875f1bfe26343b58241001600240038357120e39344ce835311ce1adc3c98955108a111422483f7056e26ac4d080298ebe1e9400d8985087e009c01483030482002c004800700a601541ab89071c9a26741a988e70d6e1e4c4aa884506a21ce40288b558ffe1fd23afc01b130a10fc01380290ebe001c004800b122e09040298055003626141ab89071c9a26741a988e70d6e2e5c3c9401b800e002c004801b161f34bc4a149898d6a3d6a4bec6b30f2523863648bd88b3320643e8401b9c9a2674029824100aa002c0048007003624e41ae8359120e239c35b82298f26252c5e18c56803702dc726899d05ca03cc0298241005600940058009000e10f400d83b7134a22cc5e18b03119e252c4be88e706fa0ac44bf89990b2e1b2c25685231312006200dc0b71c9a2674120801b03b62db412080b71c9a267400d81db16ea233c438843d00a60b94079821b06fa002c004800705d622cc5818c6d0b922c3c2cb8797133216640cc85cb122e03fc47087a70fa61f3c1d186f3089208a43444b0f816e39344ce82410036076c21e805305ca03cc10d837d0016001c00486cb05d622cc581802b004a12b44c489a10a4626647bd8b0f122d26267268f1b1339260e4098f90803709044c1897d1296254c5de801a92fb002c004800700aa014c1b08907041e0904726899d0f261ac4359878913422d544d5401b930602dc726899d12fa00ac012801b178639444f18485106a212c367803d01fe12a40cc898893c72d9c2a049a5876e077417748c99192103a4c9c951128235ea4c4c57f13311dae1d28985087e009c014875f87460c0a167c0ef0649014e02982411c9a267402a843f0016002400382cf1f6226ac20e831f0ebe239c3b589071fa6252c5ca8bc31312264c3d68dd5131a26fc47f49938fea1fdc0c389e2931339344ce800b0012001c406880f00321c1c4c4476b8d963f323afc0531f6226ac3af89a50dc23e145cf475f9f8e014a17dc5851d090b3e029800b0012001c48b82cf13560bec7e28fae85f70bec36589a485f7014c7db82cf80aa10fc20e8c2d059e061c18f42cf80aa10fc20e8c2d10061e9418e87f505463f2a03dc46508c21dac4124053931e002c0048007059e241c029807b00323e8447382411c9a2674359879312a225040058009000e006415b8e4d133a1acc0158025094e142437a875e80f701ec4c6898f0012001c0058f3f11fe0e9416789071c9a267469789930482015421f82fb17b63f4c18f831d1296)) (q (ReplayFast.packedGroup 6 0x2c5c026804f10d6149c4c48b5705b60b4424881f51c761a7435e87289313285c4f78b170f0e26243d58c6a93133fc4505806b00d201b450385cf0f6a25845dc90170f260d3c1a2834b0f1227ac4f989ff1686287a435c11b19d1152e36086a88237037468c8a0e8227207c3d140dd80d601a40368cc5143e03744f5811310d631d44028a130236337c753854b12c226240898c6301ba27ac63bc37717d1152e036806b00d203744f581130236337c7538cc5143e31d4404854b13fd046e08d811318c603744f5836f17f5046e6628a1f022631d43fe8a1b1fe2282c50185db100a284c631880913fe21ac06e89eb00d601a40368ea7023601541bb8961131326244f74c75822631fc660806d00d601a463a8ea718fe286c435811316d203744f58c6318ee221c3ce8f0b13fe0c9c0548fa898ef31fc50d8a130226318c036806b00d231d4753886b01ba27ac7f88a0b1406046c2ed837506ee27fc4f7805503b61ad46994c758226037460589ea90d72da46628a1f0de631d437e886a98eb044c6628a1f0ffa20147ed8a1a98c703744f5859d022525761ba884d8b3a046a2a5c7fd100a286c5788a12822703744f58a170f1627dc72a80dd13d6285c3c589f701d2405c6628a1f0226257440189ff0ffe284c426806b00d201b42a5832706aa0d7c3c98ea713de252c4a881db056e2f0c44b8c81045627ec0ff8d3e8a9703744f58a170f1627dc0748089010e152c08c4c39837a07da463c3d30fa90f1646383c492bb044c50b80dd13d63fc44ae8749105a31d40898ff112ba1d244168a1701ba27ac61c878b1f5627da61ccc3902263fc44ae8749105a285c6628a1f01160224026804b07d631dc2304c3982263fc44ae8749105a285c06e89eb198a287c3c589f7168703a45f0495d9426286c37e895d198a287c089880d13fe213450b80dd13d61e2c4fb90170d9227bc1a590270f2627cc4a582d106aa3ec24aeccc5143e19fc649484d942e331450f867f1099044e50b8cc5143e044c35886b3168630e2089ca1701ba27ac6628a1f0116022463f8a1b022625741b38c7708d1257606e89eb1a021bf44ff8c6313de0d2c3c9894b0f162e543db89f71f420d544ae4d019fe2282c2b6856f16d2280c0648f0a96bb14bc5ae4c6381ba27ac1b58c63066a27dc1688d009f632e544ae4d0181ba27ac10780e90641318e06e89eb204a1e4c06e89eb06d61bf44a58b951fde27ec169895d81ba27ac7f88a0b0f6e1ed41d185db1ed6280a089ca1b0dfa331450f806b00d201b47538c631f6227fc1dd895d204e27bc06e89eb0f2615b43c58d010225409e1dd8f5b1f253ec66628a1f01ba27ac7d88c7586b631d27d8c08b011201340258fb108d53f065b3853c98ff31fc6628a1f0f4a19fc5b4804d009e3f02812c36b1fe2282c044856d0ade36fc0648a0298ff331463f8a1e987330e450950239fe2282c0cc82d305a227ec4fb83ab06660fc47e987b6a0431114224828f0571348620b87f499831b6c61cc67f18712de61b68b78923b1e944018bee81bb3fc45058cc1142e247436786c713de284c1a7901d12962f045098a171a42285c046808701ba129280fc5330a622332690cef1142524766608a17198a287c7f88a0b011a021c48e901f0e72348280fcb170d4d348650986b3203a1bd44a58bc10d0e03746904cdb99b627da80ec57512f9347e04580871a3d32e62c38cb8a037005406650198b2a1c3a80bcff1141615bc2ba8a03171a27aa80ac6111a51404e57089eea0230cfc7bd4f4d85a23d32807c7a91a69403637e8ca70d120e8c0e682fca01706ec0fb470b8e1631e2804c5370a6a2332803c24b049206ec0fd454b8a96044208dc089010e012c08d8119012e034a802c3630f3d400e1b78ed2991b0abc6465001883a1fda7ffc6bf0f353ff637b8f8a9ff702dc1774ced8116021c35886b919d93fe629b81390f5e17027fbc1eb06053fd623e86969fe33fc46664ff38e0e3f627f8cb69011a02242bf866b0c5a31aa7f7c3ab0f6d3fb63c28533019e0c0a278c4f109f21d527e5c6c315c131462398786962f31440278675162e3f2a628ccc1142e1e0462889eb0f1639c44fb4c9981d20442628c56d009e19d458b8fc7141e330450b808d010e326425389ef0d8e0d3c6284feb8602025c5ba4fe9831e194a7f3c8010fa52c5e3c08b690af2154c58b8097168d319e2f78c669fcb02340438497094d3f8e5ca8c689fc304e41cf4fdf91ee14fa7eec6fd0d11043e0f886d90495035608780d49fb71c1c5094fb787760ba2289c8ed0a25376e3838fb71bb534de37b8d369fb317543da4fd39eea11127e8c6430ac93f2e7e3808d010e12927e3c47509353f0e09c85c49f831c9c3e74fb79606258c3da4fb188d2105c1f54faf8116021c107835f0491044e044808700d601a4036811902260dac0548ea71f530eec4e74fa78192154a5cec41106a2015c7d1815302b20e5c2308293173a0bf27d1c35105fd3e8616982d114d60eac5344f9b85921dc27cac3d305a60e627c2c6f50dd13de600a80ce934f0fc44d38eb5070d3cfe18082fd02be3cfa7b3c2d305fa3d961e783d100b93d0616a867906020bf434c869b02be139c79fc28700b93cee1b6836f00813cde2938f009e2b19e434e4f018af61542770c4e902c60172747c2d31ed50afe29186c713ee) (q (ReplayFast.packedGroup 6 0x3fc77e8171044e396c69d87331c110ac643b88fc809f336c02786f30722280c15889eb143e3ebc4f742b1810e01b40358069021e3a9c7f890111415021e0438a1713fe0ac41ae8cda96d30f347a542b1810e0ac450b49f78bb6391a043c9ff010e27bc3c58d1f13ed021e63180871436287e02786f3021e086c06e8a0f162e013434c81f50376287a1c8c0dd141e2c5c5f2408798c601b40358069021e3a9c1a289ff01ba283c58b839114261ae463588030f4a021c24b8d1318ce1a6c2b687d3039a1e4c1d1894b17860b9a043c06d00d601a40878ea7068a3fc45058391142631ac3d288030d72280c2b7879312962f0c5b487d307463b7c4f5808d010e161c2554391811a022c04d88190ef1043e1c88c81142e043c4f78c89069627fa644c10f191227ba087c391064e0374507808b010e043a644cc81142e0e4419c834f13ee32e44f54c8181ba283c1c883271ba52f2e5b480dd1de6283a50fcb170d550e461c88cda8f8b0dbc6e9439181ba283c1c8856d0f8a285c1ab8b908f8b3fc450585751a0227aa1c8c0dd141e2c5c1c88497143e286c02786f30f8a1a5a50fc0dd141e125c6338eee87232f2c50d804f0de6280c1c88a1701ba283c58b8c810d2e3d7423e89ef1912252c3c987890d72287c5098c938e723afa644cff11416176c7e04c8181ba283c3e2c6d30f8a284a5e5cbcb18c703743608a0e97970e4450b82d116fb2c5c3c48a1f0f4a1e1c650901e96131e9c6c849f3802607ac5ba49898776257619482e6907f0b7c3c34831832232523e2c6f7009d1516293878687d70b64213831c81a70b4407483550641027600980cc8137037450786f30e2a013c50d408983761a6a027c09d01a60374507804f142e0da46e9404f813a034c04d804f14063fc450585db0ade0fac4b088f717721514584832701ba283c0448087060207c44f7834f067227ac64c89f68a8b3fc4505856f011602243c9878b0f1227dc50f835119da10745be8a12813b013c5018ff11416176c04680870a8a0fac4b088f71772027450b856f0f261ac429e847d094d0276069809d13ee0e461ab82b181ba374c507409d81ba283c06987b3009e3fc45058a030bb6026c4ff854507d6258447b8965122a259c422809d03d626244f78b17203e1e1c6618ff11416037450787ad13f60fc44268eab142627ac36882ab8b12359a04ec98913de27fc5018ff114162c5c4d6807d009a012c4bd87c507460fa41c88787013a0c041b789eb0ae206644bf853f0a7a1964329844505560ac405a84cb106a198a04ec0dd141e012c17a809d1dce033a1c8c3910f5a287c3c689f706ae2e9c65883008f8b280c7f88a0b05fa0c0c1b780a913d615c429f454581a627fc06e8a0f0a8a285c1a589ef03e220c22a2c32713fe0374507898913de0d2477389ea81a7034c036806b00d23a9c06e8a0f0116021c2a28a17068a0cbc1a089ef13ee27fc3618c4c8a8b01b403580691d4e013c5018ff11416176c3e289eb0a8a39123e2c06d00d601a4753895d13fe0cf419489ef107e27da069c0d3199915160278a031fe2282c2ed88f712c21ed21f5c04f14063fc43e240d380da01ac0348ea7009e280c7f88a0b0bb603745078b170ade034c4fd886b12c223dc4588bb90a7a2cc43c9847d020f0734358869a81a7013c5018ff1141615bc036806b00d23a9c2ed80dd141e2c5c3da896111ee2ee43c5879313ee1e243588e450a7a287c4f5847d084e3ebc0748d791c75026e04d8a17020e01b403580690136285c65a8ea70a8a27ac0278a031fe2282c2b785db0f6603745078b17009a012c1bf83b110d60fac4b088f711622ee406982e70f26073435883179cfa14f2069c06d00d601a4753808b0112021c0258327065e0d044fb89ff05ba11840698317022115162a28cb513e515160278a03068e02dc050810799ee27ea050c3b1139d026e0278a031fe2282c2ed806b00d201b4083809b05c2028416b82dd13f63a9c4fb83b10f7a2584458854513d6233605b832d05d1151604480871eed041e06e8a0f0daa3fc4505804f1406176c08382d313f61ed44b3884505a227dc63189ef0a8a284c42689ff06d21e6c4048cc2909b0eac7c74545969627fc81189eb043b0dbc604410798c63fc4505804f1406176c06e8a0f162e01ac034806d1d4e2f2c08389eb0ae202dc10e869b08fa151458b8c631796037450789ef020e27ac0278a0300da01ac0348ea7043a1a6c76f83b113f60b7c24688cc843b03746514107809e012c0698c6300da01ac0348ea713de280c7f88a0b0bb602240438c7f109a0dd44ff83bb00aa3ddc4fb80dd141e023404380d7020e08741f889fb05be233424684a498ff03745078c7586c63b9a631c04f14063fc450585db00960374507808b010e01ac034806d0dae262475380d318ea27fc1b9824b039a1ed44b088b118fe318c4f54c7f816e32f4176832d076227dc16c89fa98eb01b4035806913123a9c06e8a0f0dae013c5018ff114160eec5778961116231d419383771ef627aa63ac08b0112021c1258249039a0bb417380b7065227ac4fb83190221318e4c483771099262606e8a0f0dae022c043898896870eec672498983e23222435c3b10f6d013e02780dd141e1b0c7f2426b8f5a1e1a027c0dd141e013c3588fe4823709b4135822a809f046c06e8a0f0f66) (ReplayFast.packedGroup 6 0x3672820c27d059940fe36786aca07b085c2168cc320771dec3575039842a19f4357503783d60c0281ac7430e8a2df2819ceaf0a2e141c62a84a4a0633834298856a976f2edc3c9502d81a60854817902d006d40be2988e70a05b14cc7384ce1884e1eb43fd499d85ae0b544804295852a0b323e0c4e90f8220544ce846708c605741ba805d04f60e741cc8d8f02ee0b842f4813c933b13a43e0828100ba055c4ce839b05263382748c7371d2140ae21087f4a053031417f5025841e0c821edc5d50b590f661ed83d900b92f1e2218bc705cd408e40f8cc8a03f0d8c1b0804099ff15ec67f4fe78bf21e947f350178f4a404e4008db6a0131b847f8c5911fdb0d843cf433b867628a419a8a2486770d3419d8a6a9eab19cc7aa86689fcb2c9c7d58fe4889716442254fe58fa21f3c3008c429fb71ea43c341e583ca1a6a7e0cb9516b53bf615b8efc9f63078c17e4faf8fa61f3c7d5c71b18853ea62fc82409f43124c2ac4f958f0a079c1f183029ef71d143fa4df79ef60f8c1f28df69ef71e143be83031ef6151c5d187d49f070e7c0c0813c9ef71e1406583029eef0f2c1e4805c87af0f5c1ea805c9edf1f4c3e783d717453d9e258884e9bef1e0402e8ba31bed3d963ff8f53164e3d661ea8b989ea71ffc7274e7f902e39fa7a8cca70dfa33e27a5c7811e871d0c3574f4188220c7279fc7811b813b8655e85cb1565012e0258ee09e77012c79d4f0d80963d9a73fc04b1cfd393e0258e4e9e17012c7a040078096001a621c04b188530d60258c34985b012c6164ba380962e8a608c04b18212ea60258ba8893f012c24f4b1580962c521efc04b07bd2efe0258bbe9757012c5d5400f8096003a006c04b0019004602580109c1b012c7064b9980962e6238cc04b0e312e5e0258b969a8f012c6a3495f8096257a593c04b164d2c3e0258b0e95ff012c57f4af980962be257bc04b15ed0f8602583e09357012c4d549a180962682020c04b00810176025805c8ebf0e7c1cc81810ebd052617382eb0d16052426888509df31b1c39d86ac9de7013c3564cb386be32ca74fc04b0be217b402e4e9d8a4e15f42aa4e9b867e3cf273ec80b1b6d396e0258c430fa2395614283029c13012c0088e9a9bff14146574d4d809618ec31e8d4c9be7012c6f986410c7e00326f9c04b0c8218fc0078e0d120d37ae3fa89ff064936c60258b990e51364602581f11eba1a6c2738f3e9aaf14cc0784d5580963d9269fc28302c60fa2699c5db18d1347e02587f50fe62f540c4842d1d3d34662b1856b0b0e03c2689c04b00223a725f8cbf10ea934062818cf78a5e171c5ae85bd19db055c5ed4ce9812e03c2672c7ad08520e6414f87fa99bf1e0c3558c3f19b70a8c10c45fb809617dc2fd805c91c7012c007800d0022238a4efc04b092e2b6434b869b13be13a4142805c80170dcc40f800a90af20d441980af0242215a666c6cf0d553316076832499871d143fd4bdb82fe2f6a660c21500e532e619d8a52996b10bc2168ea69963333c5304ca38b5a169c0b78dea99331cfc3f94c9581d601ba644c1911db132161048246990316042b148bf842e1aa2430c5db18d2258c4988b251642256c444894112c2247c4b286fd1bb632dc34487550eae120c0db82670a1a0a3476c8aeb113e22fc4198265096e04a40578ec1076a19244304c7f85060e62635ca8503b628fa633c1850861318e2e385bd02ae04ea607c0570c1d2fb6543870715092f6e04f813a979b295c5298a2314aa2f2e19983f11d552df6025800d18592d5e6d88aa10baa2ab258bc4db097d287e27d84d70a49286e2b88f828417082c18e41b1816e0cfc6aa41af835e06c40ac8c0e942f057c1f64a13830e27fa507c4a90956137c24d4a0b83b6391a501c03f049527fe151804e93f703bc2b249efa0222892027c04b009d27ae02586411c1a003c0068d6d006e00d419249e39b621ed24edc6f51eb126b62938fec90ef15d443b497b8e023dba4bbc2dd13b51826025815300b9181630280590c1125360428ef88057008401540518042014243bc34d129920be19e89768cc71cf46ff4391810a198a113c67d1be505c63d68d56821f1ea47ca40dd8aee3c3204dc46f1ea1023616c8f528117027c7a140878096003c0068011127101f63a180690d5501b6025800d0022003c4e3406b841e2932034c04b1799013e0078bda809b07d434e404b81ba283c360808700da01ac034810f1d4e336c0258341067e285c63f89ea809733340258bcb1405012e0278a1b011a022c0258a1301361de43ff8c6a80973fc4505856f00da01ac034810f1d4e01f466d8b1700960b9c5e1894b0f261ae4809404b99b6021c036806b00d2043c75383a513f60b640278a1b0f520e8c0b88b17009601340de8b0917d9013666d808700da01ac034810f1d4e0e944fd82d9162e013c50d87a90f0e0e8c026804b201209845f6407d839a01f4036806b00d2043c75380dd141e2c5c34d84971406336c23e8ff1141622d45b88171142e31fc4f58571190905c606e8a0f162e1a6c66d848d16ae013c5be8a1a80fb336c06e8a0f162e073434d848d16ae125c50186990136284c23e86f3009e286c03e8b7d142d01f6036806b00d2043c75380871ca23fc450581cd135a01f44bd8c7f105e27ac4f78571033202dc4bb82b713c621c4467893d01f6))))) (q (q (q (ReplayFast.packedGroup 6 0x216c074904b147209b4837ca51205b083c666426d8d7209b242dc789205a294435c826d14720d6c42d832084db0c3c3c48a67068a28744d480b70ae61e4c4a58b67178614fc2a08edf18ae32f4267814d04da214446d8ac90d821224650846d120141963c4830f14ce023c07682dd205a29441a286b91ce228e402080b70ae61e4c4a58b67178615048328c5708fa2b04564857f0d8212a2832c9e5143a14fc2a082eb05d2176c0a685cb00a22b5455b8ac90cea2c22817c2dd042e1064662502d86b240926a0c4110735281e5a380ed2095264e694857909fa310247ac6f518b5216e8179064869b0a5c3ba430f8f12281c42d9061069a18448168a3905a20c3c7a18993120203b466285671702085c61a856d153a2b040cc8b471556350400681830c72029c55b80a90b9623d429f4d418c2218d42828ab71d7e172c6fd887693270d346a081870f12281c33d885b20c20c3c7a18a5105a2264c3158011042e0c7435786ab06a21cb482286c1153a2b3c56486f51af624fc49e891f20d724b464d8f851bdb11f4257847a93270d343c48a071a82157c0c3867b205a28e442d9061061e3d0c528834f00820b4456085751a22004432182170d561b0458489929a2315d43c4867b09fa18d42828ded18822adc6f78ebf08fa2aac5678ac90b96344480e4d418f12281c33d885b20c20c3c7a1834d0c2240b451c82d1064a159c5c082170ada2a7461a8ac10332350461f8505002218e455b8b471556172c43b86531bf6243c24688a508f612bc2d34d4194722b0430886b10d4621dc33d8b4709422aac6f685cb00da2ba631c8ab6861f1e248168a0714720d340c4906b00d218ac56085750636085c5df8ab7041e010427e830f10b6419c1f7861113ca28744d482d10ace2ba461f86a7120219d44db89bb159237ec0548aab0b96129c29f887708fa23dc54e8d410822073454682fd074638ba574c789147218ac560857514a20d3c30886b10d421e4c4a58b67114a2d1c2508aab1bda172c480853f15d216a2835c789140e0d3442d906707de40b451c82d10d5e1ab43c0867b120203b45e7856706420d448358a9ca0cf062428282a520c70034008890090b70d3410a867d10b63d0c75786ae90b71e245038a510f12281c42d867d042a0d341688ca10d5e1b04363872d0a0a2b245678eaf1af20c740c38b7d06a237d454e81cd1de31bd47ab86889d5f14140c482a5001d216e3588ca0869b3abc3c48a07205a28e48389067153a0d3442d89010cf614c42b58563030a0c6c831856d0d5e1aac56782a50d621b045be87931592140c4a5847b17823bc242dc789205a281c8338a9d1d5e328442d8bcf0ad21e2451c83ef20d741ac3638acea0d729441a6905120d5216e3c48a070cfa0854357872d19421ac48338a9d1d5e0b440c29063159e1b04564885b0dea24f46bd8ccd14a1419e757906920de1b04833506fa0e23284039867b0a623ef43555067940e1e2456482d11d5e0d4420d9067159e41bc35c902d14720d3c83490711a522aac2b987931296216c039867b0a6215ac2b1831b0d5e1284281847aa0e303b4299856a90b724b45e082150cfa1abc39686f5164a1a24126885aa0df281c3c48a51041e2f3c076906da0963332835c57f158141a620d806905a20d4420c8b7d0641419e831856b064214cc2989065842a2402831c0ed063641148264eaf8f12281c8168a3905a23abc83280ed2096418c3c3499395aa3d0c6fd8ac914a20b4418e86af06a21cb48228a9d159e375c4c98792a0c703b482580ef1e8629441a782d10a4e14c455589010ae60854650831d0d5e1ac41a8872d208a2a7456782b70f2625444a09062a0cb35e42b590618a6614c44804eaf8f1240b4503877b0efa417c757872d14723d0c528834f0ad6158c07690450ada2b3c35c879312a22504830835106262a7435582b720c71d5c37a86c11591418651c8f4314a20d3c8228acf0d721e4c4a58bc105a20c744ff821500e6140c23d847d1936123456450458e761cf45be4eafa05a1dec357877d0ef63d0c168856b0626085407685631d5e3afc4db4eaf8af23abc8228feaa0bf1df482ec0ef0ad5416e3bb876f05020b2a503d049140d41564458850a0931904077842f00ea35e4818856b0a6601ba7f2c0b51db13d3e39c880d0ff103d61a6878b180a1bdc15b896112ce360444a8bb9108a1cc43c9844900ce03d444881b49e870b441a98d7c940f281c824862d1801335615b8d809983085433e8f43001d2f860ad81aa940f41542169049140e1f9c3f48b73206215ac3c0853319821aba5b9c06d0f0215aa503d04917c2415421683ef205a0b4482d832116e60c9c50390590e861ce48188f4f001a021c689800f19aa414400c4a07a0920b4482a905b06420c9c5b98be1085a109c1f7902d0c221fc43f7863f0c6e383468f8ef31e9e00344718087001e335450386b120a23f0443b8019122e172c7f28942a0b701a43a1863f20b33dcc2b5505585a241241929055042e415e31f804ea0ab0b448248325042e013c3a187fb0efa15aa829c27504c1364e3d58d92a0a315d435c8bb71df93f061d58eab1f82233a827c161019d4126076903520924136357904b8cfa19ec01a5049a06a03b481682d10626085c1078215185a18fc75f89b71a52411e5ba9045819e015c0fb5043972a) (ReplayFast.packedGroup 6 0x1fc4036411b820e1e2c1878c7d00321f843ef8149207a046a0a4c1070f160c3c63e80190fc2417a08dc78b061e041c63e80190fbe1f843f187ab0f5a1e943bf877d0ef6330411e826d0ad6158c35381ff006e03a42b686b1023628ec52a8a5b14ca288c1a7879312962e540a485d50b9e29642bb8a5c82932e946678a571e9e298208dcc7d02360d14795411b8d6215b4083878b061e31f400c87ab0f5a1e943c9894b172a046c5108a3f148a293c6ae83b114862d6c2bb8a468237041c3c5830f18fa00642bf86b10ada1e4c4a58bc312a2225c5ca8bc108da041c3d587ad0f4a1b04788811b155e2a1455c8bd1158d046e5a981db05ce1a2c344811b09a2052446d8487144e26fc51b448798ae121a00cc7e70c8218fc00c87e90fca1fc44f5878300d91fc610b87f10f061aba3f8c2170479021e16e800d042e331200cc7e70c7e190400c80ed05ba00342168dea80331f9c31f864100321fd468f8427085a107465a8d11068a238c6608c2d00da3bcc043867516661ac4474856d161a384200cc7e70c7e19043a287390fe227fc70689eb19823a9c68980190f061e144c683450d562e7c2b6879312962f0478d86c111d11f9e83887e70fe61ce447347e78fce1fec66182cf1af215ac8188785006e0c923f3c42d085e1f9c6608b7300e619ec818831b0d5d2dce6168b7291cf2f5480087f70fe6344470a83ef084e10b42178cb5059e238c660800d010e15a447380191e0615b435c8bb69dcb0ec4435888191020e22764cee5119d3abe1d187d49ce703a42c185689bf715e44ef4ded85360c920a0c6b9068a1e4c4a589531786229448a882f0b52194c328814102d23b625aac7a50e822d526b9c48b0aa13446216842f002131f6262810692ef18c47e449018f4a1e1a47fc23d0fda1aba47ad0710c8209b226bc7430d591316367820f199a2bcc3568781047a0b3c47f40e5885e039419142cf81de40d2136d0710c7e003211ec23d064a331481a904c847b10bc16741078f12041c83082150f0a08f419287810d5e35cc2b4826d0b0e28e2136c0f30f1208f40839061042a1e143c086ab0642149c5558533061e1e3c66686c706fa09b4567423d8f12041c83082150a4e2aac3c0830f14ce03a40778a390d563b243588acf199a1b0452888f51591041e187878914ce131454e8341020e25dc07480ef01da28e411e8217041e085402780411202158c3158d11158108f64bb878901da412c0748a39020e1314187878f199a158c35586af047a0df43638d730ae60c7426b8aaa847b1e241878a67098a2a74083897718fa03b482580e9147203bc1a086ab0d5e1ac4822879312962f045e1892d047a0b6426b8a8d15560e9462f423d8f1225dc07780ed20961abc8228acf020e158c2828b7d0e5a1aac07484c5061e1e3c18e837d188208f45648df519363e146f6890098fb03b482585631ae61aba4bbc1070acd08a61dd8444820f0c3c3c48a67098a2a7411480d701d203b42af8a39209641bc2b683410f1234a42bf8aab158202dc0d88871177a2d9c5e189530a82315c65e879308fa041c56442298ada0c3c3c48a67098a2a741a0856b12ee2b242c38b4714722aac63e8a511bf608a2586cb0d0f2531f63678c7c9ae73abc8334c7d841e32843568af320ce0c924bbce710f12310452886750ad615b41878a67098a2a741a0878f147225dc56786b90f26252c5b38bc3168e1b0455580b70a8232f423e81cd0d35310633a8fca95d31b0c35549778cea1af43558ca10d4e083c833837d12ee41b448044c5861e1e2453384c51882085c107821514a20d145748c7d1ce63064353804f0f0e358c077841b1472159c2b5831f0ada30d40c18639158240bc71d8ab714ce2d1c2468aab1202172c0538e4701aa073402b815f1a9e35cc38a87b0a05f0c3c3c48a6714a20d145648dfb0f26252c5a38bc318ae2aaa739c6c7098931f6187878914ce31041078a51068a08540ff84c50cf619d435286a112022b246fd80ed03b6159c2b68793129625445e088970d123f7411586f315aa0aa440c877095d31e24620820f14a2085410b84c5061e299c3c1877f05b239cc18c8a8d0ace15ac2b68c35158240bc60c8c7d15d2013a817c3450f121ac435e87931592252c5e08bc3205d31f63c48c7d1bf641b62468e3a98fb1e245338a51068a1e4c4a58bc116ce2f0c8178ac91c7611f42488c7d155540be0ed8689137e0b9c3798ad507461662620c4c518821e0c36386aa98831e246208ec91df2418c20c873d205e41341924ec98cfa1abc39d873d001d3106077841b0649131676484c501da2d1a262cec9171a13145a384d78f1239cc3c183191a52157c666804109ad13167648b470f123b245c680ef098a24046208217041e013c4c9c041132531068258b8d20da0104694857909af122c4c98c4108f6287c26b8623098113163c4904b01de0c3c7648b8d147208546508ccd20961abc39684c51bea30b4784c5051a5113163c48a510d62299c1a38acf143a26a40e686c1159207f478d86f504c6246c4928b03178224ac45b8951127a3e14175901d0eaa13bc05984c51e11419638387b49d931e245678aab20ca09b47648e7114713b263c4878315560c3c5338347016e15cc42d8a510d721e4c4a58b671786150462b8cbd08fa2b240e68ec890b71e0c816426d8f12)) (q (ReplayFast.packedGroup 6 0x1b3c37986f514e619d475f8ccd0e8627fc34b87ed041212343c8892880731e2c00c878914f603d43f58a6d0ade052453a8a6b147a1ae41a582b70f2625444a081b514e61bd43c58019029229d451e86b914d61e2453d80f50fd629b42b7834b0f26254444b82b7128206d453982bf03fe08bc01c87ed12962f04322878f1a761d5c34385090e5a11f40a084a507de161c8288a24857f1e2c00c814914ea1ae42b7834b0f26254c48a89511282252c5e082b7137a27d44c386f5193632dc3448d3b0eae120c0e8872d0e661abc3c087e3011e0afc0158833072231920dac6751d7e1b0439686ab0eae086437981bb0d3105d60f6830481eb1e2c00c878914f61d1407a814d841a40fa0a0c7f90ff61e9441640f58f121e2c00c8a7b029229d40a68a6b1bf229e437b80190f161e2453d87450682364c53780f514e205345358df914f2052453a8141147a1ae414589bd13ea36744b1895b12822224171817509e206d2171c0190f161e2453d87450682364c53780f514e205345358df914f2173c0a0828b137a27d42d385a9096605b40dac067119610320a6c78b0032052453a80f514e228f41a0878914f61d141a5814d0fea32ac3d28a6914f20eac37b87b712c206d4171414d829210f407a878f105a1e243c5801914f61d140a682e39d7e29ca0a6c7890f16006453d874506821e943fd86110f66052453a8a3d056e0d2c07a8a7102821ae46c98a6f051626f44fa89870dea06d44688903122224fc69d850f07061e4c4a58bc10d123c6c0ec82e303220fd42248653029a0f12171c50d1db2019c76082e287071e2c00c814914ea03d4538850d147a0adc1a581410f1229ec3a283411b2629bc14589bd13ea192c32785a9089205b41c188c885c7232c20741b58f1600640a48a750dea1ae448f8bb90d0e3c6c3c9901d08fa294c2b78a2511d229b207ac1410f1600640a48a75147a1ae41a0878914f61d1414589bd13ea18b480b87f90ff629e440787ad14d629a41a582b707560fd437b8d810f6e03d4398896110b2019c44a8849112200ec0da414186821e243c5801914f61d140a08a6b05c618b440787f885c71e2c00c878914f6050453587450682364c537827394e23afc3c580190f1229ec6fc8a790b9e052453a8a3d0d7229cc3838ddb1b3a11f44b0891f17721a2466881d903a2294c1398a6d11d22894701901c84e700643c58a73029229d43c48a7b1bf229e43838d9d12c2247c34481cd12b6211c5dc85cf1bb626f44fa89870ade12142418fdf0f2602a4193830507460f1c53487e1071105063c58019029229d451e86b90f1229ec3a283411b2629bc14589bd130e0d2c24387e90f4a20043fd8a710c2209cc53482e314da15bc2e587930282252c52988a5021e134414d87e685c7089c03c8527057e1f8c494848b1dde11ec26d84c084e71e243c5801914f61d140a48a75147a1ae41a584870fd2200453888770f4a238c1139051144a0d043fd861114e6364c537828b137a261c1bf82730f2615bc5368527057e1f8c494890109160b8c474c0c91d3909ce15b894b12a22554452894104e621147608d3b11cf322422348e394e61bd453a47e980321e2c243887714e6052453a8a790e0e1fa2243c78b0032052453a83410f1229ec3a287f519561e945348a790756121c60248778f1600643c48a7b0e8a3afa3f4c78b0032052453a843d06821e2453d87450f1e20b453c862d0ff61eb453483ab090e3fba1a0c7890f16006453d8745029229d41f782a1083e29ac1a087e910ee238c51e44879eea121a471c6af0f021f8c79f82bf14e121de15087890f16006453d8745207d1fbe33a86c30d511f860928e1c86831e2c00c878914f60a843a283410d5d121e1a58e3886831e2c00c878914f6107c53582a107de1d140a48a750ef61e043f187f30c5a29c415f903f14790afe1a59051144a038c57e41498f121e2c00c8a7b0e720524535880d090e1dec5ea87f52056107c6b641498f121e2c00c8a7b0e7205243f082bf0682184431686410c7e18dc3f68a7100d229bc1068b55147a29e46f785cf00321e2c53987e31c0231a4813895b14a6222426843418fc21e243c5801914f61ce41a084870ef619f43fd8507854208621a0c78b00321e2453d87390d920d0428387918a6603ac2b545078fc61a9a1a0c7e100320834364878b0f1229ec6918a79057e0d040a48a73009e30643c087830fc638042b58563012e15b43c9894b17822e547ee87b715de07341d1830314a50afe3f0834100321e2c0a48a730f1229ec39c86b10f221adc51e820d0d4e0afc3c087e314e21fac53687ed1a4615ac53c80d701c603ac6998a25009e25840cc851910e603f4283803918aa129a3f6c64120ad1fae6948b470c8218fc5be47e780321e2c35787e38cfa19ec49447e18f1600643c48a7b0d171ce459c44d185ae0064299878b10ee16a4512811d017a038c05343418f121e2c00c8a7b0e720d2c51e86c90d5a00643c5834b147a0d04529843d06761e2453d820d0412121c3c087830cf624a405e80e3014e15ac0c19056890f00643c587891f7229ea187c62d1a45052600c87890f16324c53d411b8cea1b044ef41079e361bd47ab401998fa041c187878b00321dec3be877f0236052413687ed20b20c6c47f426d8ff20b3c2b541498ef6190431f87ef0fd6) (q (ReplayFast.packedGroup 6 0x18d46144c259a9611c4039443b80322a2454c8abd146a0e2475a8ea8886716ec2dc8c25086612845868cb5087614a4245807118762d1a688c2d1060132d66948b0d196931ae6358a54996b10642948d111969344e1a889b69a23106431a857b193532d631a8011001a2e7a219cc250b762c342dc84370866122c5a380ed00e132a62458070961b01dc5864955827625525dccdd7150e2b0c54b8bb91fb930962dd87ab0072060409d852912a9170e2508b9e8b7730942dd86cb18aa170c65487af15bd32a631a8c9b801a30a600c8e0895bf14bc2de4ad796fa2d723f4c7e914ee0ca454c47e995ae2b7a2ddc5b9184a16ec3f449cb85a230a23f4cc550b8632a44e58c9b0fd132a662a8c88993714d429b8072991314bc2e245bb991212843be85bb0ac5272e008800d1396126a644cc2518aa16e42df86cb031218d4008800d190b00644834c7d90321dd2615c9850fa9309661285b9185504ee04c813a985b159c04f904c985730ac15082a5094231542e28567013e00d423a86ae985714d429b8070984b0a84152903a977b375c3db4bb78f4e1eac6b08ad5153a37845db8bb995ce3fba5dbcddd15a92dd602c805b07d12dce2948b4585be13422dcc5b9161a2d140074b0d8312060458648ff8ef623fa5a9c6f710d52d16152822693d7375c4f58ac696670064597c78d14ed2c366a585be960b097c0e54ae9885210ac00749eb8dea2b324c6cacb12fb2b1452689db1531252e41187748b8706240c085bf8b7e1df42e148ff8efe072a2dcc5b911fe25f4250807700f210ec29480131296314c09d8552929714a403b80130aa604ec4c641e785b6252c06581e700b926363bd8ca91bfe140c2df413b82a604ea4bec8ff0a5216e403b80130f56314c09d815312ab12842a949538d5e07143c349518a5e158a4a5c3d912530d4417e48ff8d8223fa3f3c7e7154523fe2dc807900ee315400980170936016409d88ff087624a42e185c50a0a1e0465449298efa37fc2df48ff8f5618ec2e148e386ce3daa465c01915a522461b68fb090df0db417e45b98d8221bc29487af18a622442dc88c98942158a448c7af10de14a43f4486f98aa14bc43748778faa1f3c1e6882a90df1ebc3f4c6350b791f9e2ed8ab88f132b543c48ad08f27371c555478b80322b42359caef0f6a2a3c2ed8a928c97006453144d18cfa1e1a243c18502fe0e82207c77b0d8a3092206c6d317c90f1629b8b0481fb063c329817301f90e4600790628707208c799434185921b24124427387c61c743e8424f85a635c201cc52918a63aea00cc0190f1600e20dac05d07b240a20a4c1e3190903d62918c2a8113162c08d403981ea1e2453d8089007234a453640898c7e19046b640398f1229ec01c80890ac615a43c0877d0a6214cc297803514de052407390351ee61abc3fd880f04120fbc13941498f1229ec01c8df914f202242b1852f14de175429985690a6200d40d9877d029229d44de89f5130e2894078857302ce10843fd872d0dee333c4b0896311ee24c429f86eb0dd202b405a84b3096212d44198afb15d6093c63c4089829229d43c48a7b007237e453c85390ada022453986b30e0e161c51281b516ba15ac53787850a6617543da8961123e2ee47ef86890f2602dc0e6832716ea294a0dac55d029229d43c48a7b007237e453c808914e61c1c359856d137a27d44c38a25011606d43da89610afe247c5dc8fdf14e21a243c980a9016e07341938e0314a61b3c15f86a70e5a40d40b38860857f1e0c18041b58b9217545978a6e811315b40a48a750f1229ec01c8df914f203d4044855d0b0e022c0da8791057e0b8c51e8e030d721e4c4a58b95125a3afc39686f7199e1ba42e485d5095e16fc53742e38cea082457442bf81ea1e2453d8df914f2161c0da84210aba19d42b6814914ea00d4080872d0dee0afc36182e31e8a29c42ed848d199e11ec4b184af12621ba2171ca7914ea1eac53785d51a6e11f434d869708f607bc6cb42bf81ea19d410c8b44820319d408041b58cea03c481a801302031a9c35786c3043102260a48a750f1229ec01c80f51bf229e45ae8a6f0baa15ac2999031125219d42b68df914f21b0469b86ab08fa022201cc03914e215fc0da87e3007229c40a48a7514d614e43c48a7b01ea158c2b487850a6214bc01a8a6f057e29cc35982e301ce30b481a903312ee1abc0808105007e29e40dd8301147a1c1c8138a5285c700e4538814914ea1e2453d8a25067603c42b9897d030a252c80b8b951fe629e215fc1b50fc600e4538814914ea1e2453d86c11d7e1aac81a81bb030a039c34d9017144a11f453c85730baa34da0dac0190f121e2c53d803914e218b42998dc080731e2c00c814914ea29ac07a89f5130e1e2453d878f0c8a1fac536856f00721b3c0da82bf0d5a3afc35387ed14e61dec3c087e30fe60504359856b105a0fbc06b8c6701c61ecc1bf8a250676066480e894b12a625545e08bbd108a32dc34480fb0362111464880b507890afe00c878b01ea1e2453d87431ada19043c887e300321e2c07a878914f61d0c6b686410f221cb401c8a6b029229d46668209125214c481880e7144a0cec15f8a73203a252c5e0906a857f1e243c5801914f603d481880d70a62052453a81b50fd629b42b7848d1a1211ec52984af03621ba4495886e836b) (ReplayFast.packedGroup 6 0x17d42508475002e00542d884e508fa12343678bb900322b2c569897d07c20af465a82891ce207e40678eba97730a7c14d86ae931b033403d85c908fa1ac4363848d1c39128624580cc87233d6c4b040cd80f60e4406684e509421b0424d44a18b6a12842d985b11d3e263413c82e1173d263616f825d074126162ca8fa691930da417e47938c6a18e400847898a0a1d1a03dc6cb00f511c653885db14d9072e1cc829308c5054600c8a89154e29345318d81146a0ec44b088b11dbd01ee0e585351192072c2388535002a2ee403d87a70b8a3af4615407b839611f4358807b0f561b1c24687890c46122c3c9801920be385203dc637039611c429a85c517723af41c8847d091a1b1c03d86cf119600644c6407b802a377c0a88057130a11d403d8f73104a119c72482950d5d01ee311882500f540be52c81db14852ee631b81cb08ea2ee2642cd5507312ee63d785351a6a32d256eca7707fa2a624e3c1db1499260656e8335067229022dbc4fd0a0a1dd20fec80502e1072e365852f019a1ebc1c881fd007204dc09c85b7130219f416f87af007204c4249805d04ba0e64141902f039516de5dc863b190a19f4007874500d907f6360852f019a1ebc2db849b18aa016c3678dc71d7a16f40fe89c7130218d4828c2df0cfa2c14109800e938f18ec8288783138d4146642867d160a1a8c03641cb84ba072a4e3c26b05be271a67cc6f719f2301261dc07100e601bc61d4d9ba0a22a92349c3bb180916de06687af07220b4c2db869309ca153c74f8d551b3637fa349c6cb09421a4a612c6fd15291a4e06685b70a520e442a980cb01860b4c3d784931aaa01741cc825d190916de06682d30f5e0e442db84e5094230f46aa869319c60c0c17e8f33027216d406781030ad116de25086cb019a0e446128dc705a61b1c4a88c8520c214bc2b186350b6d418633e87af00ee01d409b87470742070c35745b785a61ebc33e800f04be0e842db8786a0bf176c55e4b05960a003a612c2d30f5e136462a8d550d260e646718dff0272182412e8c24a0b32a1451f8a5514fa1cbc0834cc78efe331a82bc21706393ff68058b7505f938ae53a8a3d1c5629aa759c5291ffa3acc01c413b80ee04ea066c6cb0199415657386869a230b441ab8d110f0e07044db5051959a176c55d504d86060bf41b780ce998f1e142e28ebd198d3eb63d588071f59033636080cca0771ee475a8a5518c229f270dceb51c362952818c52f0c4616f2815c04f16fa0c8a7b9c52f0c4623227a2c09f006939d673a8a8c8b772a2c54185db14fd08fe5468ad5153a16ec7f7407b80f608fc2334eb185a20d4c17e4e1b877629f2689ce1b1411271e31d8f4483bf41540ef4347868e29b2066c52f019901b60368227138d170e04b8034868f0fc454742f786f626da066c0cd1d621e9c17b80cd1d621e9c2e1432f865e0d1c5124cc58e0e21aa066c52f0199170e24d8c5500b212842e14caf8e8a08343574bb98ff623fc2de40cd8d9e033217bc4a105ed2ede0f682fc92ab1fa4325421190d62972066c6c7072211f435884a11ee60844066902b05ef255401c8ff30aa5033617b877f0ef6084425088c90ace18e431a85b316fa154c04b901d044e37d40fe8057019a39c465a48ff8a06352a17bc77f0ef6084425088c90b66154c7d380c31aca23fc3518505064a0c743a3803505ee37d247fc77b195e271a108c4a1187a126c62a80590422170e2e28bdb0acd084624d805b0ef61dfc818821103fa1a8c25088c90ace18e431a8c3b1bea00d46628cb4842340c4351849b09422324282874700ea0a7c2b382110026025c689421188fa1e2435885c311fe073465a877f04220d445db8bb9003225f2818c77b0d5e128481890338ace03b465a50318ef640c2689c77f00b607dc1818b751a2632d2818c9c7205f085465a502b8b923872814ca7d07fa29a280ec567012e2e7a7fec5bd1fe61712108c31f063a00d41088b7c9fe7060c09d4fdf842e0c927e5cabd146a15c45534fc98f1a29e27e1ca8b07ee2a6a758c5ef187925562de8eb112a93ec66348e0c979b2f3452e4f738942254631b89509bff0b4c6ff4f6b830a2df27abca8919d6298a57bc81515ed3d3e5608aab14ce2a7450d8a38996317ac02e4b0d99622c343da4f4580e2326a658cceb19613cce0b0816306053cae1a98d109e070a943f943918d820e4276eca4d1596298c7fe8a989d770b446894eb587620eac52b4e0d950a2e9454a43918d960e4470685ef0b9211f435886c71c3b006470a434d854a0d3270acac515a2376c5654b51902a2d4263ec2c718f938361c884e51f8e30f470681891c2a18d40084e1585420a943574e0d872230f4701c4a10a6a158a6ffcd550605255629489550b8137e624a805c9bd71ebc1e28c250b79371e3d785371f85365e6a8857b012e159a6c0ca891ae32b445658b5314c5334e16b8cd29adb3b743dc4d1f951a2b5453385bb10d532d600c8ca996662b4a61dc74700d90e46360839098530e245444b0d8dee2a1a2ddc6f7159d16e61d28388886701e421843918b7216ec2948b0d08661ebc01c8139184a16f461484130822105c31a83910f1a35b2614c5bb0a5210cc3d785b9007204e461285bd072a2c346148c3b195210e261dc5290f5e18dc2de4c298f5e108c2948c290f0e11d42bd8b9e9853)))) (q (q (ReplayFast.packedGroup 6 0x441471a51278dba447288fc7830649393e2ed911e907f19e441f429d853a0e7a701c8111c06393c2fa8afea24b03bc5be512381e2159a4f7c9ef14a51f9e3dc87b70dfa1f9a88fcd33223e2a52890cae70d19447e3da8c611d4944761bb8c08a23715c40cc86570ea6111a88cc4ab0952137c29250d1951a39d455590d11581445e5418aa1152628bc52e83a51e3d44565478a2b066629b2889c58517d5362e1b08d8a962f171c58b85c0909715c4425511194ca2a6c5668107149d443e2548475141d082e16c84230415443637a8d7aa21717d44d58ba3221307bc34c5107850e0fb260ec0e9183944160348320a20700d401b83208f831f045b44ee786ea3b9a437c1f110dd43ae3d790eaa2033f2456a445d8c7a117287fc05900ae1ca287ec05703e6268287dc7170e4943e636b836d1b2135561698d551e1a0bfc0f980c500b943de34e807b0d3143d613c8260a16342c456a50f3877638c2878c3f9055e111a877cc7514f543b64248c790076075c11850eb8c7a10ac3fb50e986ee2e420cac1950ca5212e47b88731162212a873c2af0ead380e3d787cf1c061f42359c9610d6543962ce8c76a1c70d8c870c59d0e1d437e2cb8b90a07b1b6c85d4d4d901a1eac86f8e151a9a425c81e50df8f5620343fb8e15212d3eae7d588aea1bb207c36d88bc9b0f0dcc6c350db953a3c7c51c50d9952a3c7c5184e8586ea1674742503d8e821fd27d7c3a51e3e38445104f5f8db60aaa445cc7910a22bec44580b105d20bb419e81e09cb30fd42dc48438172210a6d4c0b90a7d104e40984128fe310b43f847c18f8236a26efc7af1bbd350e3a2903c99ef1eac67b445387a2114a139c81704e62e5c7d7484b867e212a4a6cd2f129905463d9815092a70cfc72c48778f5221da24fc7ad1a85104e2c6849e8397104c0e5454985a615223f8c7450fe11f3633e89528f831f343e04e5b80b6396a2dac2d31ebd16ce2d985b48f271eac3c940cd8f5e0332250c05b09413ace2a78eb2960b0b7c58241b18ae206c266fc01719bd33de31b8cf6977f085c5df4e738f0a158a6f4c6331bd138563d58e149b2f14b46cb4c7d8e3a31f2448c2d51121152e33a854a822b160c08a4db18c5a39ca5cec4e91b61114e1688b9c889f114c22740078f52001a4a8c37f12a1431e21e90c6a17b188c85e41e98cf207a24bdc5ef12f54186263906098571ebc6154af78f4e2bda3f4c2e50fd1272e1a889caa06f0b5481b48c78f52231a336c4c70cd9012e143804a94070dc450150d78102020c22450d58322194a869c4dd0e4d434651c8a671dae2a726d2c3751b49433e24e87789cf329b45298a711cf228927bacba51eea3ab2859caab153a299c8598ad49e1707ac785499d83e2364434d848d133943362728696a193166c86450cb8b364012864c3770f41431e85c83331445226e44d8946a18b3b6432c50c388661fea860c6770d2d42fe1bb8ee6a17b14bc64047a39042166c3d150bb86ae1e6a85cc329065a28a285bc967108a2f2a857ca8f068e42bc5365093953a42c45334b75a16a0bfc1808b75212542d604c8153019d42ce56090b1a02228e2857c3331d5542b66ec8a8ca1572b04854c78d14e13eae7d587d29f872a2c5548ad5157e28dc54d8a651f863b5a698c3691a61429e29485e50b1a15424f9c2d513e542962e189b697e32fc43da4e1f8b36387a851c1bb006d40365e08b952019415682a8d32a1430054078509f962232c284ec32b14c533b62de8ced0b8d426e1f88ed6a0ff02e483f5099925624ea84bc41f084232c2440c3ab1fde0fc444041e98e4207a434e5095950e28fc43a8a7c886701dc21950938506055402e509183da3ac2847c58301e137a64078de89a031eac680411982f6061408c4e0d9c1a1ed43dc8bed0e0e0eac54b508d858a118222ec7ab085601bc29b845c9b03136c2e345b58b6a3602845c07700f21cfc21887f8a11310b43fa50879f6216ec3f386fd1fde2a3c6998a92a10b069c337508386e211a275aceb50f6d42060718034a0ff02c4028507d96ce391283dceb70aa515d675b80388ae715d42b98aa0a0f31494252429d853a0e6a83bc25b073141d600980ce92f714a42a8440587de0fdc2028a9912f629da611c085010219624bdc3e106b2308a388c97b15ce1c42839c3cf03da0b4c17e506f80e612fa836c7b510d616ea835c371035211aa22ec2e108b941a621284231961419e0408083088d13ae28f84eaa0c7310c3ea4c3984ee30e2830c4f50cd9417e1e687d69fc3205c3eb4fa78a4615fc3344f7383b63f7276fd069063d35160618d4499ab0eac66a40e181c200d275ec0c5060938761a2834f1445350616c8d4095bb2b745694e158c763262704c73f0ff1380e1ea89aa98570b847f043c585a604e461583c49bbf14d42e085bd026212ec02e445d82720f1413c839b0b8e3a7c2f3816309b6183a1b3c66908ba19aa0dac367036932c60068e088bcf179c6584c7f98fe07d26c0c2791d3d321625e8010981f016c6074c2b8b8e136c6aa854999c60e7c14e8260819b14d400881370b8d01ee6158529019a01ec2a4856298571b0403d84e5019a380c24d498d95320eec53149519bc639d23c9cdb70cca25422d8c8b1131112866ff82d304ee32121efcf7707390af640a83de819b1b2c31b807b131a26ac06687930d8e) (ReplayFast.packedGroup 6 0x14bc31b87ab093e00d403b850312411bb600c8ac50ae614bc31b86ed1a9a003c03b8ddf181d003e00c852f19da18dc83987ab001e32c2376d07300322a9c2b98ad1157a34cc4b189310a5e18dc3d5849f0e5a2c8425785c7026e241a2b9c019157a14bc67686370f5642642b9883f15d21bb2490c5c7120f04e468c46ed8a5e1eac41f863719da00646588921026e241c2e38adb1a9641da2b9cac515961bd45ae86ed1962035c8388a9920e62a9c29787ab0ae628d40458ce90b8e170425c85c913563eb4583ca63036241f443846ed81ae41c454c9073154e14bc3d5842b160e04dc87580e70e5a171c2e0894f146a12bc3e58a63073a06c41268871125a1bb225ec137162d0f1603b852f051212e467b43958a5e18dc3d58395107e12f41e24c2b8cea1af43534c0f878a004c68c43c599da18dc83987ab00e63fe46078261078a37346154c2f80ee14bc14484b9185d399668084331b252ba63a181008ae714bc2c385628adf15cc515856f145d2b5e0738e64819b06145ae400f826e003c00b8b16806b18dc676852f124200d483987ab19e62b5c09b8b170b82005c60780cc806b10ac5748011006945be0e182189d872a845478a591d8628aa8b6c739101a1fca679c7fb19e61fda8a3c67d136d427e0f59146a0e3200c83848e7828e239a84cc7ff21d6427a77dc2b51df5386637a873304aa21d484c8b24816b02d429f48f99c3223e465b47ef841e1fba35bcf2d15961adc5614f2d97663cb4526513d8c6e44f269ec7451a7933b6019863719d9377e00a8d1899db14bc03c8cec806718dc3d5803299db1eac6618745054245a46768b5c95b726ac6ef4335866a2b6a8b5c3a7106945a633d86aea2cf1afc33a9138a2cb120c35a802b1fb9458e2ed903aa2bf006454c515d86c63b4a72acab914ba3c6c5234207840e0c9226bc20f09ad1ade35b8a4a992f2a0c5138c9714f932e60258e5483cb1b640f2432f865e32e451150778d8219d48974c1786e2305a78ac1eb1e292ca6214907696371ba458d8bbc8cdb026c594866c8b670b4c2d9515ba0c6310c72a44cf899e132c328512b9ad61f52790c67b0cfa01c22c7c58f1e4141c63d5912a9eff2e8c02e87d505061a62631c36b1b21001e00387d2851318dc3d580791efe41c46314135826a2c5a11ac2c508c208d4144514d8cf619f4037421184222a0a8a4cac50dfa2b42888c019159541ce31b8d2896c338445b08f1a99db33b425f8b1700b22f6a837cb8314b9411e0cb84449f5b0b4c6ff83cf04ee0e7a7bfc74321853a9e4028e209c2b19ec3c34b198e722c625c1c3bb170532162168f7a98c7318c642914920dd380e0ed83a5178d34f621687fa94430cf45104cf585b62c4a638ca7514c22fce1dd912c979b0eec02a832918e12e0e6388054943f1ad46ed4999933215524a1c525094524e62c88b8491d725844b388b1108a23ac5e649178b2a3e7a485c36d20e523ae1dd82e68f7f16445c1463b8f5618ec5e9463d8daa2d3223bc8130f31117689a913881ab411c4db400d8f5e00dc006863d085643ac7bf8fad0ffa003c16f852f09a1003e09b842b0c7a01d403b87af08ba43d429a82d30b8211dc6078cf4801b00dc00686c5100a07f470a87391de5003601b8637217a00dc3d78033001a1b2c007400d8f5e00dc01980130a6e04e47fc800d0b8e1d0c25c8d3d229900ce2148cc2801f00cc33e803701aa003a019d0bd006e1efc3c0867b0cea00cc0398a1f187a129c27085248f7f44e406ac7430d4d00de3d7913d222219ec33e8037026e06248ac4037a2b61b1406a8037010f207c45e4037a2be03548ad8e0322221e0c89e8635220a00dc0068423010d00de33e867b2096242c01b894300e224e448b88eb1682404475340d5a2b61b148888781227a1efc40f8b4b0f361e645f986350abe03525f9c67d0cf6412c01b8b348f7f456c36291110cfa1e0c3d787bf0272457403c873d0d5a01a45f951618cea1e042c2910f0ace1e7c3f1c10500811efe33e867b0f7e1f8a8afcb3f22b71b2c888867d0cf644f431a915a9b9b26ac6e6515d887243d28add15b00d24514356515ba2b63bcc356807117e70a6c5f9515b8f120a7c5f98070a2b301d403782e121e9311e623800ea22344f488886390d8a455e89c91558a0a1a9a888c6cb222244ea87ad0f50741197e32f86610f311aa614d829f0d51444689e85051da92b1e8888ac6a2a72b3c5288d7b1591454686c8aa2a29f20847c349218f5e04e44908ff888ef373423b8dcb80b2372a8a6cc0f0c1e09840b18c2aa2970dd476951498a0640e26c0c25d073d24866c08920a28f14d429b9142a28b0a943a35143806e1aaa8a0c815174144fe4668a2e96d320545b4513d8a5e3b4289dc6ab0d4e0a8c3a34deb8d9a08343554a1f8f5e3fe42de8deb0066287c2534d8586c2361289cc6ab13fe1a9a89ac5030d4d0e562e38139072a44d43c350c9903a1b74864513786c2082a5f9c7af17e544d633b867900e5441e87f910697e70b845f95133859609d413f8398a2630564235512f8d360a1434b512d865231ca895c4170fed266e05b82ec81ab1ebc1708139001a029c14e815f01a9213e4cd89d5141a213a01ac0350ad544a61968cbc87bf0dcc40f86dd0f3503363d7807700ea04dc03780cd04c2136c1ef47c1902a1f02882c0e906c6)) (q (ReplayFast.packedGroup 6 0x1e34546439593ce2a7453d83951471279e4f38d198f1a29aa4f3c9e70f1a34626d1c6c5169600346c98b3f01d608742dd91010bb6368c54788cf07562e543f34db78f1a2b526d1c5db215e28aa6c9cb3f2155254673a8951205136065428ca7151535367008a789a7b378456a4d33955e1bf455a4d0f94de0ff454840eb985603ac0f58d4f0ec23322075c6750d8a1a9c69980eb0ec2343a699c6c5217631bc33a8fa518552d26615873b22cd03ae3628675228630645a480eb227134665388a6b14f629e45128f7514d10f461e883969a0320747c840eb8cea0b5c87c807501d52d263628b488f230ac407f40eb81d6086468087909a1f19d43628d949a0306245d34cf78dba2d8a679c62d0cd11c2e1d2870a942f09e450b839a800f1ea42fc8006990729c430a8a6e8e4b15ec29387250152154c2e4903b1407280c4b34c4d830e158a60bca9d14ce3edc56a47258e4a23443c688b114a629ac7208a688a3f15ec3df87fd10261b843cf911d06c2147a501c8450e4b1e34384470b9cae320a384ca7114a628945358ec514d119ae2e48f368c4f0b7c6c0451f9aca2d1c694809701d63bac3218e0b0a0a08e481f45158e121c2a1a0c71508190b162aa84ad0f021d8c35342c1892e164476585590f0202a434d81cd05dd0a260ed86b50e0e3c3a11ac8b11e3e2aaa0fdc81f177506562e88194834b3b84553419f96ae2ad455f85cb155105263d487d10f9e0f545cb41199eda03243e58fa11885044689a84be81bf123425340bb80ba2e8c3924011807e0dc416082c90682280c027819f00220a1413b8283046a161c08c4011807e004416483710682280c1048149033e3134160805d03f602ec851848d094e037c144846b030a057c08840df8ec6040205dc3710176037a0a4c05b0a3e07ec24a84a68023161c00841178f061e1423d4011834a052460b819f007e0dc408b80c90d9e189c1608011141d06960d2803f0d9e12ac28a805d03da0b1450144df89d2181a0d2c371018a06946df41758a3a129461e866a8293161c1b8803f0d9e052416084df16fa05d425584a90192170c27f848d221e1a9a26fc6cf06e200fc2c38185033e36fc06284ab0952137c1ec908d00b90b0610682c1049108ce11986aa82eb0dc401f8dbf095612a40d284df07b205d402e40df81be067c6d14ced8ef62b82674c6751a1d32c63e784e30ce50a666178697053212743b74c2fa19e1a5a607c3dd102a1f422fec5fd18852e965f48b1786ee0dcc1b0836d162e00dc8688b1716bb14bc58ec6231b812c5e1b68a6715560d8453d8377147202dc1b98a9d064e2adc58b8ac108ee2b541dd85d522592c5e3cc8a67153a28e455589e5135219140cc90110b963d8c2b88ad51e9e391c47e8b671022185c45b8845121e2b3c72890f1192243124cec6e106da2672445c5ef1e6e222c6a84b0785a60bfc78680cb15d30a1402e4adb80a215024d5c3bb056e3e642214935887a0b9481d4921950221ac52d490794d221ac52940a195120284531488b8f4e3aca3e6c6750f0d1eae0078cb48c77003c31d466584b21bba31dc6352275189e33a86c32271003e89e800e8ae7201c7c3449f866628d21e2c1f30d3100ce3618f5c801f00cc31d8033001e203c24f86650789127e2b9800f101e00cc03b86271cca04e424f40cd8dee32dc8b2868680670064019800f0f5632c43e680cd1b6d1f360198019196215cc0bf8b5c8f27258c4a086b110ea1b3c526474d8bd6179c0f7c1ef13411bb621387f68ccb003c31387ab084e33842818793206118de1d28e53111500ce3d5800f0c4e00cc2d8460f9e0636da2d8c7450fe500ce00786270f56202c407880100322b445658a990dee15cc08e80331512220469e8a768ae714bc00786270f5617043328562893f14bc007862716ba423c2b14289833e420a0efc7412111063e2d88960801f44f4007416f9e66413207dc3f106520c3201ac0b718e5003e07d800f19ee12e431b8d011b2601dc2978ced0f560a2420e80350f9a040201ad07300322a9c01a8abd15a21eac31b852f01f6003c67b84b900ee0a248b68acb1dea259448a89631262258447b891f0dee34046c9841d095e158c2b68b5d07de13b42ed8a89142a27744d18ac51f0a34642c386ef0e66023c04f8a3504ae094c2e0860f027e39ec0c786590ca61d34287816f1fba4154772916503bd03ee31b8ced003232c40668d930e5a41cc5538035001e1eac07d8cf6872b42dc5d240fb895e2af45688cf322da2b2c77a86f7163900d600786370f5600d468087f3100630ba01ac01919da32c401a80ef16b900d600c86370f5633b465880cd0fee200c54c8d931faa2b2c396800f157a14bc01a8ac516ba33dc073808b1a96170483b89aa806b29dc0b39073154e27744d1852f0f562b5c51a8b5d19ee15c4199819901ae022c25785c11f0a17244d5892f126624d41318873122a211407d865921e23f92007d07300322a9c55e8ced0c6e1eac007842719c21fdc396839515a2176c01a873f159620b45ae8ef50dee03a44b08963146a23dc49886eb049a02341e38e4514c500d631b8ced001e006455e8035072b1eac2138ce120e62a9c297907115320e5428185bd0b8e2d742e489ab01ae03a451a90b509422c1a1cad0491961003e37680190ae6127c6a6800f0e7e0e546c9449f8ae6) (q (ReplayFast.packedGroup 6 0x326a10cc1bb043131463168dc089af10b421784d7193523d6076878318a20c9421688f498a3085c47a4c119112256a583c36b0db207c46318f0b160e30da0d7c03f1c8603a4659817d035d2c1e16b848d228526ee320863f193525ee2fc87d292171b5c7e648918daa265c24b863d1e7612b43338ecb0ab21e0469c486f8f9e1a5c408c4e518211d7e4f489ed1b4e28522a3cf1f119a29aa250c42f193510fe17283a505ce45447d7902e886b10cc3fa85050fed09de5cc85471f2905be2738550819f033c16985331fb619d416980cf04ee004c6d688131aaa0f4c3d4816f086a42d4060839f0a92016c13d8607118d10d613b80cf002636b440982d307a61ea421f805b00ae181c8ad416f82de033c29982771b5a1ff440a881305a60f4c3d480c319a615ec28f84351a2230e421c839f00f2027c7e84277819e36b43fe80371f3e3fe46e38b2d1a8905be067801305a60f4c3d4894f0132128421f40cf9b5a20446aa82d307a605bc46382770ebe21bc17f8d77019d21be6d6875f04ee00340b788c710220b4c1e9836d10de35dc826486f987235dc5db475f9b5a0b4c1e9886f05fe1e5c3af486f82de231c39083d305a609dc6d687fd102a35543d490b5073e0a74671854913e6070c1ab8439030a2cd23afcd5507a60b4c437804102de231c6d682ff049e1e5434a84a884ef05bc4638dad07a609dc5d1871f01962c1c12787970d2a156213bc27702de231c6d688110b221c9c6d68d5509ce138c4bd8891008226ec3ca84ac84ef05bc4638dad0ffa205416983d30f52016c02b827b160e043c1cf8bb706ae04dc29484391e423f6a0b7cdad10221ff440a88131aaa0b4c1e987a90f8e3e7c3af816f1732180c485860104ee010417e8d9306ae1e5c7c9807720f105be0b781bd04ee3e4472d81611d1e0bfc33b879518a21a5a72dcf91019e017417f843f09ca1e548604dad87a61ea43e98e5b1b5a003c7cfc5ef006d396e1e987a90fa21f4c2748f3305a6004c747805d0b6a026472d4e8f80ae058421f4dad87a61ea43e887d309d23ccc169875f04f62e6402e816f02c206f421f4d5585a60f4c3d4836f1d1e0bf417f800d018a02f45db827700ba35543e884e90fa5355616983d306de0bfc05e82fd1d1e00340628bb7037a09dc3d488150ffa35546d68f9385a604f414e843919c53e46039807100de013a5dbc2d307a61ea45db4d5585a60f4c1b782ff018a0bf4747800d017a3e4413b81bd1aaa30e489b82609f230b4c1e987a9021e0e7c212813c9aab0b4c1e9836f05fe02f406282fd1aaa07ac5d191030cee123c35f86969f070a746d0c1bd1b4126ee16983d30f520bf417f89bb1872032c5dbcf83021d224616983d30f520db44488bb705fe030c06585b5027a01d40c08261021d3db62bd86cb1a52382e70591189ebb0d5c4d94f3385a60f4c3d487d10fa62e8c39081571e6607ac2a44f4f8e0e3672307c62d0c1d3c761f187d0899f133c29e45fd900209042fe87d09c8f172c7234c9b809e326a6c6cbf11b1a376a781c59103f532ee0548c2696fb2f045e18cba809f2df40278b349dd73f9c2fc82870481345628e8d149dcb17e42a94ee18e2a22ba56cc58b0bf22b62049c0930b513996732879c9d671b2c5b24eab86da1c3a73ac3771f3e39963cf86dd10510e762ca8c76872f0e743bf8396986b283c887801708e630fc3558dc1054630d272bd11909fe12aa729c8291cc5394655585db15a939061688d909c03061c89c4dfd8c2a286a6f0c215012d0e563878357072931361688c4d1655373665f8ed509fe44ea6dfc6751c52336e66d86aa9b2f2bf46f780e7208916661ee87150b31364e27283031e66153c30341ab8cd219c40aec15d0355361e1b08dd09acb20842cb8d86809714ac248855700961a726adca05001e287258cc5271aa2155424c860a8b673c3c7c9440f8b1a3c7210ecb3f0d8a16cc10e8ac10b0a359a10ecd5b0c2208742078b18843b356c30887b30e1e0db41ab8d290439356e2d9870f1e76035407586c51696364c6ad8a9d159206646b28da30ca9364e2d9870f06de356c51c4d659fc6243a656c0570c1516ce6df870f06da0d5c3d987d9043a16445dd8f3b06de0c9c59f86c5169632fc6948b471aca14643b186ad030e365c03486430b66364c6568dd89b7f1c3c1ab8b3f2151364e06a80eb0d8a2d2c7d84cad92ce21146f387d912a23aac68c4bbf875245aa387c5850e1d2dd633e914d1e4201cc77940d59b260d5c4d980d48b7f37f456a40d5a0062cfc6c98357195a067c16886c517ea03542af8639177e0c8206ac6c5167e17246c98bf506ae0b44656819f001a2d2c5ba852f1b7e03ac2e085bf0ef644d46e68321042a035400a811100b63ff26e6c2d106ae03ac3628097188e08540c28f4c812f26dc04b80d49b7f33b4812855f0b81364e3628d9316c716145b1447188e229e26c9c5c91b2636fc6e64b9f8a522e7a6e6c70f06de35440618d649b7f16446c9cb3f072a17240078805033e1e947d5439599960876362821d00822cfc0758b4b1b260e540cf91011b7e2a745558a390ae206646e68d3d0f6937364b289151b4619626dfc6c516963464362821d1bce2cfc0cf80eb03321e345368c830ae2194c4878b951a9a1ed26d1c509197d0e566c986c516962cfc10e800d1b4644041ca90ac93cf) (ReplayFast.packedGroup 6 0x16141b085630ace061c8915061a18e42e452b50558fb2413a7b7c7a91edd413e34787fd1b0908261048ccca09b1ea43fe864092af1fb43a3807712ad3f5633a8e29164614cc6904fb3950229fc5138f6314a91fb63f687889ecf0b4466d4ef195362a3c8b18a929c2f12cc7b344138b1a104c3ce4d179c2e169a5aac9510f1a345a0efcfb316aa077c2504e7995220fdc54040a7814e01ba68bca6b1cf229a2384c70914f52d565aa86331fa930be3fa81891a2d204640887ce853330bc14c86989a4316143658ed10a0a05e25dbc5851cc61b2c41487e50f3e15a4167903501ce0de249dc7ad101234822d0c6f50d6a21d449f891f0d12073449e892d1f0a276c263878d12762d7c3ee84f5164a006469788a3172a041c2cf861f0b4218542d28c69176e09541c483a3209a413c65289f113723bc2827ca1513ba3bc2826c9f5137a3bc65df8aea976f1bd435a8875127e247c34481cd0f1a24f44968b25049a006472a8ef1176e2a245348a830b02204c5e44bb785a60f4c3d4824f073e02640a98bb69de32b4453c8abf0b022fda72ac6b50dea21d449e892d164a093449f8019128e211448f81070cfe298c52a904d07de0ff47788a5b1caa11f44ed4ef1820e295482683ff080226e44f886b50dea21d449e892d164a3e142598aeb113e3bc40ec81d104b1395652982d9056e1f6410d80370f5e429c1cc8e55074625fc51189c31c69413635a86f510ea24fc00c810714c624f44968f8512762d7c5ca891f0fb2086c3ee8611209a296c6948036a09b19fc2d0861518d239547c48a6491af13d412c88a111ae019c30f906088431fdc2108c9aa08b1b4c87d463183be18c281dc2c3083e11a2819c6fd1491400614d90f48c6340046f486309fc317e47f04cdb99b61a9a75ec36b1d7924ce43f89329bdb37b413050318a66403a814c3dd10361f5a7fec6c12275137e3e984df0fa12ee61f28bb88c6318c464d4ffb8b023f426abce0b2232158c2b480771aad3fe62c286d5197e3afc27f9118975f123c34e476787ca2e8a24ec6bf1fb50b2e1ee8aff0e3a1d9c8988bae84671b4433a8d4f19d22eec24e8c2f0ede1aac119827d1f3e07d214cc29904fa0b2a04ac0d70129340e33a8d0285af0b5416b806e9fc73f8c1f183e517463fe27f1c7a510023f8a7fccb970481364e6c987d49fcb003c40086069fc71f443e98721172d0306060806e878b1c841e246338c6218ca7edc5851d7e1d0c88c4fd1900e1e627e6c0df0a4a13fc7144fcb88ca11ac14b82cc9f631b5405d46338c66326a7d7c87f11850b86170806e9f5735f48128185208a3e9610786c90d593e862c68b3a8d231a442ab4f9f802e004c85186a30d31387e4098e1e9f2b14cc3e64f259e4a1ed27c9c78d14a53e463c68a6e890320cc24088349ef70b4c1cf45338a6614c40374ea18fe61fd40b8818919353a3e1dd8ffa96df0dd45b7443780ee01e421b4e5794ce14e43a486451b0a1b2c80185850082458472b86a69cb7172c55b4d859b0a147c5554d858dc214e464fcb890b0a2c5a626c36d17112bce579902488730fbc6c24181873e0e640c08438977335dc3e8464197aa19044d6c42b0852326a320cbd50fee3dec3208c9a8f271d0c64d468f8dc22e2a333c3cd193d102e2d287dd02da0a4420545619fb2126e5ee89d686cf208c84241e58a5a14ac0378781092e0792171c67b0427158c31581798ace38042b141758d8201b42b6811b0a5a14ac03781eb1d4101b62b68bb90ade0064299853100de14bc3be8781154e2acc0368c0102ea3ee45658213158a05e417186af0e5a40d437a8de9030a2a6480b8ad10f263f62171c2150d4603c40c287fa84271b044f982e31d7e32841bd8de9206905d6299853100de05d43608ca1196905d6299853100de1e040ba8179941e1aac104804082eb2b4c299853100de05d481c8b2e82eb1df43c285330d8e1b3c526804115961ac40368c010a6201bc3c0872d06ce2b441098175094a147427f8c430ac2126c0bc45618fa2199c3ea449b81de32d20bccc9b0e4e0a146fa4175893630f427381750faa05e45f04367958a14bc5598aa70a621c1c2ea8fd917e225844b18509123e2504252887508fa126c61e8a990d1e01641b381cd1359084e1ee881b17de1f448278cb9172d01b6299853100de1e143c085610c5618bc3168c9b227201b410986c7228a0c9465a4bb98ade15b42b385630c22061c6e386230c5618b472d8c9b209603c46269157177240b475c86c70e5a451482b835100322b2c5628aa715a62acc5268a990dea25a43c98a891fb2043c568456f8ade3f2a72dc56d2065371e33a86c122ad36b614281f684871b0c1214c4d989a36b211dcac9157218545574233847608ca20ac415073136b63c285669aab14dc29a806e987729bc2e58a70848719d46c840738f060b5416b8c3a80e31b24164824280df01bc0398071193535167bb841508cd34e62cd8b3c995f2a9c2ea8ab2961b1cf439d8c9a924332bc3f5421193d62c3449085cf042122f640488bc91eb1ac447a86a69a232abc35a8a4491eb1ac433d88f516e933ce4078db299c718fc320814d193509d613a82cc99a70d5471a4cb38efa15442a9849318c7032c02e4671901618b43fc415d8a4618b46318cf30ce201d40ae4c638a461eb43be857f0c5a422c2b2867102f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3445088d710aa001409185a89d171eb45658ad3165f1dec796902d165d38663fe87a50fe9385606887868f231e4429f48eb881e23aa21fc43d087d168639785a093570cf44d5470b86521c2a6f5c6b51c31101666584049bbf0b5c8524cd3867e3a3a5d2c00f174930762988dde85b70b6c60e4b7582664562296c533203914ae2948b7485c714c417143d185a60f421caceab07290b761688cd2827b14ac74540d18a5604f2061c2db01a101be061806e826704cc03740ed81da01ba05fc0bf00dd02f605e806e827304e403740a5814a01ba09ec52d00dd026604c806e81a30b74037408f811e01ba00ac0150279004e00980d09b37004c09e40f1802603c2685c5870ad12e0e19980b71705339e2e590d4998f2adc53d8aab153a17541948b1c991302dc2b04bdd98ea28e456a8aab0baa2f7454e87b5077608d44b04bdd86ba374a0c7cbdd20ed015652d8ab514de2a440c7805498e32afc54d8199146d2f9e1f88fc097bf2aa454f8a7f14562a3c7e08aa0852f11ac14b8464976f39445604ba190d6091452c4b9f8bb63912170d15d14e1030606082fe85bf0b7c1704b878afe306a14bc29720812dd606385f10aa52d161988b4481cb10743fa86a30e8603948154b458776339a320c7ad0c812d0e3658afd013e038e071904a966b2f9c1734b1d96863182584c6cb1cc61a9c7e887fd176d2b0e20d86ab22ae3ef2525c18922711f8e00c83e795961f8c567878d14ea1b2c2c28a4b168e149c07683e7013d28ce2e7899f8776318446ecbdf135d1f8e3ec801915961b2c3f185851ff6413c5c28b2315762b34530853311ba28cc08d89ea8fc7006456586cb133e16444d98fd11eda1f8c5a3499f80322b2c3658585133e28cc7318ffb0f3e29843fe8f3b1fb627aa525c01915961e345848beb14e928ce172801915962a944cf8b350ffa20244038acd152e2aec8088a331bae42fc5c3499f80322b2c2c28ac30f321a3c35886d5133e292a561c01915961ff44048807163a2b3454b8abb12c222c45a28a4b16ea0b941dd89af15862e1e5db8ebe96eb006456588070b0a29845ba83571e761e541b78d5696eb00647598aca968b006456588dd189a29824cfc21b16122b3c59a8b1d12c2247c4cf4b358032398c5654b1d80322b2c3fe8807159a366c3da4b0980322b2c3c68a7515ef1b2c56fd16114073284299809e933f2b0c3438cd108fa298400c8acb1d66161479d86cb0951255e28f874691bb28444ec899f04360b940078ab10b9e36744b0896312ce23dc4588931108a2374193837706e60d845198a9714ea31c47b1819907762f2c4ae80a901662a941148449039a32441fd83f90572309c70b88a7158622740ea82650ddd23760078ab11b3a258447b8be90b3a16445198f631549236646c88dd113a216402482650c2e3b02304c5291d3e15442a98039092618224a1c59100151dae2bd8cf68e8f15ec5a6879f06e620a239ec5370b2204d22bacb0d0d59103e8308a2514a60cfc53541358a6e0e743668073001e2e145f4879906e61d1c3b5877b026a20a420790a70bca15d209ac73d0e7604d2445ca9d14ce34f4577476b8a6e1d1c2948d20897b1ebc25e47478a6e2fa41b980730d9a1e64294800f029a1d1c09a809e8e8f1ab411c84ab0a2e1464414413587ce1dec09a8c9a8a6f439401b409f9a421a9a01bc09f07be003c01b8c4d2226027c36680731a0242cc7e18a03210d027e31d809f0a6e2c74039800f1ca518ee1b98b88826b18e429b801500ee04d204fc00f013e0f9c3668c3f1bd61aac1078956813f2c8c037407380e6027a088ce571581028e3c182d51ecd01ce05180730bd2332c35f81110a6b01047fc409f813e01cc2f480a31996222c2f986cd0a5e41c47688585187a18d44a144dd86c2216c6be44bb88d6118c0bd876a857b1afc1e241118cea442a039c0730147439404fcccb11161b2c2978ed122c218ea039c09f189a1e9c039809f0a6e342c44586cb22c1027e731881300e614dc3d381110b8a16f4051809f0f0e332c44586350d963acc8b08b350b0a08e488c41118222003c445803700e614dc00a87a7057a12fc2808b87013e15aa15ec4dd225504463d382bd102a2e843e9804107c2138c65f40739996222c1f38073001e00dc0888af7057a35dc25d411191160f9c039800f006e1e9c08886bf0a6a2e8c6638f7f0faa1a643c3909f1ad514d608886bf07ce01cc3d3853522aa2b7a29acccb02223f5402080591f12149465f4111999601cc3d381111aee1f540aa8c888977331c58443e78cf619f4037411180e6222c00780370f4e331c088806f0a6a3852088c0731116003c01b8cc70cfa2c22039cccb001e222c3658111097601bc33e87a707ce1f5401b82bd1ad601cc58443e79996003c26e86cb02230f9c61f8b7502210f9e281874700ea3c8422e42f982be0a0c17c83e69117222c2c887a70bde14a42a8803902722d142458b9e8b631fdc5e985b11cdf10ac64d47219ede2e643908e6ea107326c0738568a0fb18b43f9428995e20a244b0449b96ae126c6305079a1622a72608cc110b5129068838ee29447233c7664a21948228a45108a22948341e41a1833f148141e652b83491475326631f8c98a0ef2a3c5498e45145141ce54d8a3714f2299455f8aa921362a2a72dce5b155541c629880151712) (ReplayFast.packedGroup 6 0x386c19487b9166a25840e688f70d3611f4119856d0a7908ce04382e50cea43a43c68b091519021e3628087204629f4119897d1ace1c945468a270f1a14b2119cccb151608cc10e8a548467408c1198a270a5a2a1453e808719962a2c0048b4518ee28fa296c0870d8a40145344233a04629f40438b3d0e49021e11980d5001216745138597150629fc362872514fa2d2c52a8e4511fa22dc04383df0a5a29a2119c0d5001216745138597150629fc362872514fa2d2c52a8e4511ee258440f8ccb151608cc379906c8e4b2a0c6658a8b01aa29fc10e901114a911de5dd84971c4a1da47b440d58e4a11dc0208b1501a911de06a86750d7e16440f289de81ab11dc36680d50b1a3f445f590ac81ab253406a8bf71516386c23b8a55150a1c945138a7d067e00244c589c1150624d44b0896512ce22c448a8845192e373c147900914d223ac4a883fb1b6a07742258a871db240546f24bf78a3e11de06a8c6b147e2a1406a8a5508ee24944b38bf719963c6c5434bf7929a29f406a8a55001224d4545447781aa29543928a27129a29f419f88b708ee2a2c70d82e688ef1c946658a870d96164423b8c34929b25345a7c815131d2536654894d0e4a2cbe0208b158d7e164450fc497095125364a68f03150d25366548a85147e1ad406a8a5515161c1c00483910f6922461ae89b28e4b1c94403c36313651c961ce8a3f01aa29540048a690656452c53e872515162d145f98e1b150a02a459a81cd184d1c964c78a6909e71ff44f340d5a00613cc06a8b3f150e16344d9836914fa0db451f8f5d0e4a204c58a8a8d12a22d3c54085a1150913ce06a8b3f0b1a26cc1b4836d064e2a2c4488a3f14fa2a1c15b8645144e00245428bed0d6a38344b0896312ce247c4a08845212a34ec0c984f3129a00242658a1e8b770fec0c6844681ab26cc79d80d5150e332c10e8a8a81ab1d247b6400981aa16ec53f858d100e2fdc2dd8a7f01aa16344038beb147e002453e8b3d150e29545978a8b05122a142938088965f295459785bb14fe03542c6880717d6002459e8a870e4a204c5468b4f20b12cbe2dd8a7f01aa201c0048a7d0b1a2cf4543839d2196387c51f86bf15160a24542480781aa29a4597880713cd2cbe7c380d581aa29a45418b2f150e332c54585cf1502003c4f340d58b7629fc5978a871506332c54585cf150214a42e48f01165e2a1c36285bb14fe021c53e8cbb0b9203545418ccb1516173c5408ae10a5211f47658a8b1c362a146c08c6b0dfa448265dca83165e2a1c6658a8b0b9e2a042dd8a7f0a52035452a85c90cea2a1439e86fd18d62bbc4b08591123e154423e868c965f32ec5978a8c99772a0c2dd8a7f001e2a042e78a8b0ffa263a654c37313652cbe2dd8a7f165e30d451f90091bb130d63a4821b16df01047b64b2f8b7629fc4d983631bb116ee29c8b2f0c8a172c2d285ba96771b2c297809e965f1b2c541859708ee2a2c2ea8a810a5e188c2b1497d8da22cea47ac58d1121236e410863c91af2cd45f98833839a32ea3efc67700dd1c9640387a50825191e1b08e64881f15ec8938cf707be1b742078d010e4916960398a808a5b31ac89445158b3a2dba244c5950f3d11a60d4835b08d1102e107885b0649100e16b830287b716145c280411cc632fc3658bf50952355c61a86610a4e32021d9cdf703d60342175c62f01ce30020efc7a503bd09b630d8fe8835f0d7c2c381ae83cf02c4175416d8d121a1c0ea8480828f1ad415b8c8b028e239c42c85151a75053e33d867d0b85048e565877b0d6205b45698123029e2484796414f8efa1dec6fd4123959605b456987a515a21bdc0078ab3024632bc3da895b029e2b2c56886f7142a27744d186b10ef638fc0b5414f959605b456987a515a21bdc0078caf0f6a256c444884712c624c44b088f712ce2a9c55981231346277450a840b029e095c37586ef0e6616941d9414f8c2224c4569800f15662b2c3d28ad10dee1ac44d189dd142a053c1ed8129024a1bbc129825504da184c0f3426d8efa2c04740414f8c222b4c3d28ad1001e2acc4d189dd142a16940a7838f07de09b453b840307670e341d9848884db1df447a87df04d9122670b83b50719053e2d284b3096a094c12a8aeb10a6385c4198909076a02bc31089d70c8e053a205c16d15a6003c55986b10c2e079e1098abc82db2b2c59787d90d6205b40f342138efa1dec2bf821283cf1df43bd8cb50d4e39c43558ca1054601043f6913b0ad613fc06f80ec82db3104599412382462a240b685790816048c5658a890f522b4437b87ad15a61cbc3d7877d0ef612245628b471a5240b473880ef008236342e48e0f0aa2154c3158d1508fa122c2969069193625f412f81e71eee3adc1cb44898efa046a205ca890f5a32a20b6c5790efa1dec35889df1d15048e565812315121ebc55987ad15a61df40b686110c2a370455e416d95121ebc55987ad15a61cbc3d48ad10dee32bc667896312621ba425a84b309621bac65a878d0cfe256c5af88891282258447b8aa713ba28543be85a90fba05b420582911882217441d8a4d11b623c415b84890eb639c429e85110c8a15ba091ca8915961ebc55987ad15a61ea45688caf199e256c4448963126225044b0891f0dee1cbc4d189dd142a2b147308b21096212d474586890d0e1d5c0db826704ca)) (q (ReplayFast.packedGroup 6 0x2e8c38f882b019637fc3488900809b016c38f804c82a319d475f86c11a421aac66d81c3038a295452b8dc11a5215ac04580f1030a32d47dc8a6116261e940a8907294c31eb41d04a5f8f5e0e8252bc6750d82336c6248ebf1a4226ec65a4a5595fa161c0738dc70ac528fe31986649477253460049fb95aa2a745648acf051229424f5c7450c6525de1d183b1073200224a6c2a51ed5249e3838fee920f1eb465587f3085218ca475c7f3211218ca46ec7a512ee30bc8448c9a8217042c6584779869238e22c1c8bf0b05192e52f8a610e0e0dfc46e864b0ef21e3448348dd91ba00642c28a6291bb192c7c98967108a0dfc5308a3b22ba23747948e1b14ae28846ba48dd8fb20af23bcca5f0e0e002475a835d0ef229744d98ba08ef31604794466b8cf603b209acf030e4a237409a87788ccb39bc3fb428f97822e5434387b508fa19aa09ac8dd064e04d45358725144a26f44c389f514e61d2401b821b0dba0db4529828f1f4229c2147c3bb03321c44577896112c6259c48f88b11e1e24c442286871d3607546e790210892229c454828f113a2bec0b6846f190e19923d0c81d0b1a1e8246ec6db172504d609a86b1172504d639287790896164453d8bbb006e0db45298a6b15de259c42283bb144a1d2440e8a711b9e0ffc200821b137a27d4539878f0d7604d44938a6f1d2221642598b1e8ef308741bc4725806e03cc8718a731d0a29ac80c837706de28f44e183bb11ba2bba31bc7af00710d2e31789fa810f3f4c3dc40378f660d2c6a68dd7006e1ce453440378f660d2c6a68a691bae1ecc00c91490d8a1bcc00788051a661dbc31b894d0b62021c01b8ea51d4e30343bc87248b6320143d685b109fa3a823bcc3271bae1ecc00c91490d8a0d2c6a680371d4a2d2c5f38c248c6f375c3d98019167e452229bc80b0f5a05c431987f2887f18ac694440fa07203b418d9168862b1e0c18a434f842e447c75c434b9bae1b1c650834b01de27aa1a5c7b31bae1b1c65085330ace161447542ab841e3be442d8d7d204a061464d8b0d029908ee31c8635193500de6eb86db006e08ec61282ab0e4a375c40f87b306960ec45a68f39069d0aae6eb881f1b4908ee3d98037069640cc1d886451bae14dc69985cf16b62cd44b0895b004209bc0ed81cf116222244ea8a0d0e061de421f840f069e18dc25a85a7055608ea207c43f0ef2375c2ca8d67081d10fe01b87b30a6e34cc1d8834b16b625844588779087e28fc20747798db6375a29bcdd70f66003c69e878d1a9a14dc362840e8a6f0d3c808915d0e49103e3d98d3d006e1e346a6834b076215ec3cf83630e4a3b147ba88d10b9222c46d58d50806f375c3d9837f0dba29f469e8037184a295469985370af63fb420740378f6629f469e8dd70dba1bcc164881f001636943bc8b4d0ada14241a780370bb634cc30a8eda94fb375c53e83df184929f63d9800f1a66295653e8a55067e1c9253ed1271bad29a63c68d3c94ab173c1d8837f0b0a31cc52a834f016e31dc3924a559bae1ecc2259009081e34f251fcdd71f7219f433d8ccb0d8a33244028d3d0f1a35340768b4722c1289e05b879093cf208c5868f9d13cd27ae5868c3f01d9279e5868c9b05861dc24efc9c10acd25461af895081c727042b3856301ce038c8ab49c18f022b94299498b961a1dca4a8c0e915e5253637e8ab8926b1c1437e884e869f1bf4551434b86960d3c4f58e8511d700648a448bd8832106c64d483185a23b7a1a5c34f064e27ac4188a4f06962a6a418c34f064e27ac81986fd152a0d2e1a590e122910d3e45e90330e4a0d2461288311a9a22f43929033069e452486e89ea917b20c46a68a4f146e0d3c8a4834314ca27ac1a48a9b103e40f2418c831149e0cdc51b4831a0660cdc392c6fd1461169641183d908ca118c0d382c700b9160e31987f889e71b1c28c876e87cb203439c8417195508ce119817f1b3508ce7a2817f002903563288653099a20c2060c58315c500d61dd8c1280131b2c1f28a81018203542798a8b001200d40438bed0f6a2584458823314d2457451386cb14fe165c7c3882117d62fd453e8a5518d6334a1f2c00f217a13cc043823307ca29a2279cf890b4a1b2c060ca8316ca035453f823314d24574513859f006a0c9c1ab836114aa31ac7d980b716d900d61198a69010e035453f80090cea31d451380351cc61ff44098815151a2a0c0608a7d14aa13cc6fe8a8089e701cc01ac035151a15cc365823314d200d454688bd14fa003c5408a8b18ea289c06a8a7f150615c42c28bf514aa126e05b849a806b08cc53480870fb200d41f2c585057b1b2c66c8bf8806b2a2c1198a6918ea289c36580d514fe00242cb90df17ea3ca41938a551c3600d2060cc750d7e0af416883571c823ec4785804100b20f947e680c084671b2c2798233060e021c34dc5851cc620846ab804106e62fa2296cdd31ff20dcc02044f393ce021c2798a8b14fa08cc51380d514fe00242968bed17060f6c52a452d9ff613cc545823301aa29fc5138a830ae229f40438a8700121bdc69b8b8308fa2954684853489e72d941198a2714fa0ccc183808701aa260c2c28e630ffa355c5468f3b16a908ce119900314a908ce1198a8b0b1213cc3cc4233810e2a1c1198a85229629f414490e5147d08ce8a5867505ca035453f800914fa) (q (ReplayFast.packedGroup 6 0x235e0078ad51196003446b4ac9801e00645698d6502212a560078ee711952a36193800f151a2b4c387807a951b1e3c542c00f1195294628686130ca129063c28ff70a6527ee6948b47030e03c24fbc2d11251267e3eb8e4d01962e8a4c2c61719cd11be41c885110fa20dc2378ca2924716fc3dc8ad491cb02fc2aa48d981861e1a445c2b320060f6a23bcbb909bd0ace04482b2846b022411a8534889f1b545c542358daa260a088c07b111604440758a66822304448118a9c8223332c56a888b0bbe0eec0888bb718c2258411a8a39089e43ba088cccb15aa11dc0888a7a88ef265c2c8901f08ed222e5288ac911ca299c2ef88d9153a01ec6658ad511162edc4cf488b91ca299c46c8a9d00f6332c56a83bb14a20cf43658ac903b616444d9898f1a7a222c4b0891f11621a344c482ef08fa29ec054901f058923d63658527013d236646c8a511592239453381db0bbe2b0451c834300f6332c7818ad513ee2aaa472d00307b6332c10e8ad491b33a1403d404b8192012a46bc0090cdb0ec463945e18a4217822fbc1a31a8917862fb8f548bbf2cfc03d4515956a2a4452287071f15131e1cc84250846326a227c59d12fa3a142ce86d51ace2a7454686d51ace1e641dd83291582332c0888e51166a073475f87611a9d044608885c91dee16fa088c3bb0652235a04dcc751f2102262ce86d50cea2e446e6913b020a4554685407b959e01ec4b0891f0136299c04480731b0a294478d8ac90daa260c0884151904236f2044c44f013601ec4b088b102a2453c53384c71472149c54e833f01121efc60b80a91aa2196c6944089811227ea263c527168505462278581159e2b5437b809b14ce01ec4b3884512c2247c5ae8ab7098e145456486d521d22f7477390ef14a2331c54e8151109a19d41098ed505d6073429980091f2e1aac5208d9e8a2b16045678f1b18ee2942263cacf15aa1bdc533891f1472131c5648f1b14a2359454e83bb0469131e5338f1721be2f74263882106f1113e2278a510dc2255c2278a51098f1b8464f444f8136299c567807b12c2247c78d8ac903b22aac5608ad5089e2a7441490111cee28e2227cee70a59076631e82651dce20a204dc07b12ca24544ad888912c624c44a0896110e6247c50e89a913ca2b3c2098c4d14a2145456486f5164a3e1435a844f15aa177c7ee8ddd06d207340e881d9098e313c00482551f1a2b0467787550446088428685e10a7219b446c809a8bc32b0456a8a1d135227945558bb710c22fec2b6859d01fa28e2227cf89159e0b945608e57089d177e56788751539145662687c50567010436a86751b9908fe33a8b3a82230444227407b8bbe08fc555807b0b1a2f1449c851515aa2a7456782b315921bd411f8aab082629448a986b5051e24f22efc51515aa2b3c03d8a670d26453c54e45159f1201ea159c23f155601ec15988130c790ace03d8acf15aa0acc53386931e322a72159c23f155623d403dc23f1556113c28a807b04cb18f44cb882906e62cba03dcacf047e113c56a86f715822aac50e89a908262b243918f4f18d22adc2e485e10bbe14a439e8a510d6a16442a8847d00f61a1c48d8bc1125624f45908b25056633bc3aa8d7b10aa01242868a9d1142239425b800304ca0dfc68f83690f3d145611f844f1556145431e86d5150a20a228ac23f15561654567844f15aa2b0456487231e9e31a455b85c90a5226142a8888b00f60dd43cf411985a204645e4410d8daa125c5c9810d1d39113e55586cb0a2906b640a836907ba118c235817b089e06b228acb4f1b0a14545438b6e8a2b2e4c28a8f3b1ed914562938b9309bb2d0c1bc423f847e1b2c26e8a950223104c56785391582396c0888ac90cea361429a859d1da63afc7fc8105227614142b4411195823614528811114ce3c6c0838923153a2dc428a8e45147104461728110952b2b045678ef515a9137611f8ac1159e3bd454a423f89ba2b3c37b87b30a721ed42ea8ab7001a453c11f44dd9f122b5226bc4d709b92a2e545854a952b003c0398ad4951b1f145334a8b8b22046c24b80d1037630da543c36309112a161ba848888271b2c2098eb306ba0dd434d4a8397261a9c5c491608f3b0dd460444138d962d9439684130f023b52209c4130e5a1e74540cce31da11e7654084130ae61b2c02085851c163b42209ca830d961cb47298413169a1a9c5a38d29029e196c7b844138d96104c5418e530b021cb458b879c95072a0420986cb0e5a260c82786a716de4582540c72d0fbd29fe3fe879894fb338c694449d8ae612724bdc11d014d1e768b086a688271cbc3f1418d8cf619f4037410b8802063411440078b1a204c3ce85f90f52001c4bd84130ab2042c1eb4a698686274a298c5810a6232042b3862f2141295e35f8e2688d31cbc7c242cd8d9e2dda14ac41d06b606a4234846504fe0a541668e49063a1dfc844429787ba0a5c17e4a179d6e285a025c04b03e62ea42aa82ff09220b5a025c30100960c123b1cb4709560c4c3b186ac92031ebc00685290f0d1f7e36586a70f022d0a025c78300960b5a348cb9907c61a42390c6790fbd1a463018b99174607cc34883030f060b5c248869c8d232e640f986031746153c34841c58f521c8416981c5173217bc3e381f31b260c0c348c69d03d21f7a0e2c2d30f521c841d988c70e2a) (ReplayFast.packedGroup 6 0x10407c856d078a03dc1b48bfa81ef286410e8a1101fe251c422893f112a21cc041807f010227f41a480f721ae419c1d18ca513ea0ff41848a1d045e15cc09643c58032285466580cf0b0628444fc89fd01fe0d244a3884520ce0f141f88ca513e9160e1ee88c881f3006450a80f901fe156e5088ccb043a286207fc7490826156a07cc50b13d202a400c8a15008a018c02380610086017c03f8081127e24f44398b9501fe03e419383370692035c17e89f513fa2e041d183dd089a28647ff8ca7109d156e04180850eb63c4c37986f50d623a0c506450b8032400c50a43c587460f7486b89fc83df1b0434c4145818a0f1405d412d8e921ad47fc8a0c82230c9c1a4879f0b3627a2043c2d11f4501ee71686528073232c005c5df00f604b456081111996002c01c8aab010e41e467b8a66810f00e409681110dba2c5c6044039822204b40058ccb1cea04440968cf715820444096800b153a28e40cc8a67010e07bc29485510aa602a475b81451ac200e2043c1111472402453d8ccb15aa04b40058a9d07760cfc56081990e92086c4d489e5143a2adc2df85830ab6248c0438b35016625944b383f907f6211429384491922155415c8e1708fa229c4548859106a142c38188688b0702a42adcccb0b7e0444096800b153a2b542ad8a6720122fcc53d455b8ed604420a2c11120121c2c53d412d8b222b040888aab0b3a3614096907914ce0e544148b78825b04441ef807a822b17ac2c188cb003204b42f587a315962e542c1886b0de604543d98cb5161a163c52687ef229104b608a8b950bd6160c31e886b07621ee426988a315320fdc13782fb00422ffc0a2883910fa2f0c0b3855b146a0cfc79e8f1f025a2a9c2cf8e0f0aee149c1a58cb48ab71e8c08a8b950bd621ac56586f30ab61e342c78a7712a2293231ec115172a21ac00c86f30bd61e8c56581cd0b06163c5268071996a0d6410780708b1f07340ed8d4f1589156e35e86c9138e2b1208ac0190b0617ac5698b330bd62e541d8886b17860bb43f386f30ab6045451a80b71c4a2a9a2adc5eb07622f0c2c782e7064e0cf41558a4c822b17ac5ca83b117860bb40548a99022a2af42ad8b8d154d18c607680a68b1f1e8c3f1458380322e542c187b30bd60b946b8458380322e5443586f30c7a00dc1d887b90b921b4400785eb178632bc46b880b064e160c53b832d146a06a42c7903b0c65160e405841d0c621dec2c1463d972a21ac37986d10bd6250c00c80370c7a23ac39c88e091d72e5443580370de62f0c46b48e1901623ac3bd8f0511c2293231ec5eb17860ec453b863d12b9160e39c86bd0b05250e2f5915e91b727744d18aec883f1fd43f9841f0c651b4600785eb172a0ec43dc80191c1d17ae3f381518da2003c0ec85eb1d462f0c1d887b30b2204445558bb70b36054486d47a1a2aa292a368c3b103b217ac36885730f663a8c2c8819e8da32e543d98581124517ae5e18b950bd61e7c193886b16621bcc0e68e828bd72e541d886d1180a1f8a238c3731ba107660ec84710bd6250c5ca83b111b62ef2238c94308e22e541d887a083b307644a1cb9510d61bcc3f3863d0fce0ec42f58bc305ce0c9c4cb47e7972a00dc43541d9972a0ec45de87b30fb207642f5cbc3172a0ec42f58943133a1f9c2ad8a21180a2aea510c81f15723a547ff8a7106ea44fa3f3cb950cfe250c1d887e6933b250c2f58b9507622a844ce867f0fcd26765ca83b110d61bcc5e18aa30d7e19d434c81cd05ce0c9c7ff881f1ad9250e8a785eb88e22e543d982e506fe3bc45478bc3172a0ec42f587a1980a2a5a2f5c81d1c4234e41938c5f145111c65ca8aef08e219fc01b44718bd62e5457786f3178611c459881cd1a9e00da238c5eb172a318421e82e5064e0cf423887a11486288452485951a591e865ca8c610bd611c419f832921ca28945158a310af6361a238c33f065210f45e18b9507621ecc29c855b0f4211c451290d9145e20746c54471a1922ae463a84708f430cf421e82e514422924523859b12f917ae5ca86930fc50bee5ca8019142a0bec4fe87a10bd61a4c50847a1943a356c2b98bd1141117ae17d89fd0bd6280400c8a1501022f0c5ca83b10f661f645778c610de617244a189ed0dba354405482e90e160c9c19f89f50f4227a42ca86469287384419e8a0d11af2cc431ec1cd1a9d0bee2f58a01003228545e188d7103e0bec598894313da076c31e8a0c91af28443d1cb9516a50bee19382fa8e9b1b247cd45eb972a33ac5e185db0baa2824502800f003228542f580b713d2166c3a68a0d12fa02223a6c59b17862e54172874d13da26fc708832b13fa3ca44fa474d8d9a43243d187e30e0e3ad22f5c06300c2017c0238043008a0ec417482ed064e17ac4f4859b1722213c0ed873d13d917ae1d883431e3e27b44fe81510e79179e2998e7084cb122c80d855483df003c088873d001e09944658675001e044436b81ef0e9a01ea0f7c00f022219d436b910b15aa179c56085eb03de2aac5d2859d212507be74f85f103dd17ae007807a8bcf003c08886750dae442c2f38b7901d620a2132c675001e0994542899d0221179e33a800f0bce17ac0f990f70e3201ec4654265801e099446583df022109960078a951592235c2f782651195235e0078a67152a28e454685c9155602dc46b80731195)))) (q (q (ReplayFast.packedGroup 6 0xff63638212878b17ec6318c02868b17ec2c58cb286731dec7dc4337801e0f743d2880308ed0c0633d867d19290bee11389ba852f161c6cb89590ace19f4840429387ba0a5c7e582db0efe3c7213ac29304e90af616b87850b260af216dc46b05023f2a15ec0c919f908be315862f193508b63678359205a2bcc650866a83f33e7c355412d9ac62c34353411b8cea3afc3608743209244e207dc62d1b8230046a1853301de3302071c6cf13823702017c6cf0b0e038a016c12d1cc600b43fe89e5199603ec2c286cb16ca1e344de8beb1406407c7b69160805b161401789e1005a2764402881f043a27944e289b9023627340fc873d136907e640289e5103e271410e89b90236273429786c504362d9459d8b430ace19ec33e80ed06f1046e07d89d10b9e1854630878d12ca26f448a915d17d626c40208da31bc900b607d8749005a26d43668b6501c627044ef8b2320e20dcc64a8829206a2a02016c74901f600b44e2880900631b2c8a582bd0d3500b601789d50d6a2784383874901f62744018802d087a20a400789cd1b3a25844b188951282327443a83490e5a1f7c4d840fb8ae6207440988210b0227944ec89e1138a03ec4da86cb023503ee5f580fa823700bc4ea828913722fd407dc78d137900be33a86bf1406398c01789e1137a1ff407d402f937a00bc07dc78d13c900be6498573005e397c296402f8ae6046c4de823f03f226e43d98dd3064e1afc33a8031005e271463083bb17e6258459a80a9116222ec0e680fb0d3200243208797045a26d488e89b121fe233458c89c8845b19d410d8b0883f3374c0758f3b0f1a12744f241e58e5a3afa0f1c63f1c1106061af82da825b00644ee411b801e15cc4e685cf13a103de3c086790cee2392042c6c10cea1a9c35584a3186e06ec27f853302f1020e168820f06a62f3c355814f05fd011e03a8077098e0602022cab119962aca021c045008627b400c8b8914290116022804313da006450a836101ed011602189ed003228543668a1d1ab615cc504804514321ff46d38c6f0f3627a44f88327169a011a022c11b13fa287400c8a150ae628246ad85cf008a3a9c04140458032285402189ed064e0db44f88f990089020e5088d5b0032285450e85731412173c02189ed0d9a2a0c00c8a150ae6282402189ed0106021439686f70eb6251448a8c230ada2fa208dca1d003228544048019142a010c4f686cd18de27c450e85731412356c26b87bf0ebe27d41968046822314cc52a40ff8d22155c24c84911886100a07cc7a5100221ba04fc1e5023502063d6880b0a6e05c439f8a3e80ff308416b40639fd6158c0f1853280c30b647a0405f85a20f74494404780fe020450085cb0ae2289a022c3bb21ad010e022804713e2017c4fe8019142a010c6658a19077604b486b80f911a207346dd40438032285402f89fd008e27c4021877f0f06086c5088413020e018450681bf0d7e38ec0fa869500b6015c04f8a1900e620447bf80631026181c50e8491018603de3c689f4813f017c4fe804713e21bdc09640638ffa2042030c019142a104c508805f13fa011c4f8804500861dfc3c287830436041c07f8a0d128e1afc42290d7074a27e469a8cdf05bd017e180804713e2011402187850f06017c8118a1105f61afc04f405fa046452c50886b5141a453c29640478a16010c16889f5008e017c50c83010ffa1e3450e405f808e010c16889f501060214180821d1422104c37b875b00c227f43c688091439011e180855b00861dfc3c1821b010602143a48413008e27f402f80610eb21ac4051406180860b4c4fc82d113ea0fc44f482d7128e211477e85311411017e37986f50dee283450c86bf10dd011e3658b8e808b010c02389f105a227d4022833713d101160218045142a0c9c7694047808601141178a14808b0d1419c89f105a227d2021c301008a011c02f806100c6010c1e2884f01ee073408881f90d6a28446658a19126a33246658a19103e08744fe812d13e107e604180851cd6224c44a8bc1127e3f7450c8ccb1422104c37a875882231b2c1938045008e017c030806300860f1442780f7039a1e6c3cf81110ada28240fc889311322f0448a8d13045a3f7450c80730ffa281430a8a1c845b0c9c11641f9864e0114023805f00c2018c02183c5109e07e4116c6b50e1e28420fcc327078a03dc0e6821b010601fc11681ff0d5619f433d81f9136e377c05e8b4113d20cdc4fa4111822220844fe43c581ee086c1e283010d8219d45a486ab00ea0ff21e2c6c10cea073410d83c5142a38a435582a307fb280c10c43c594221b0433a86b9010601fc35586a703fe1cb4116889b1e250c26360898f15161d8471240f781ee0c0600c8a1485f7018c030805f008e010c022884f1e222f5c78d40f785f628646658a1101ee27c407f893f123e3c6c5068ccb0436398c3fe82b285f703dc4f880f9025a27f41808a092046020c0428a1108261d6c49f893d123e2e5417d8f1b1b5e27e45068a050cea2402180c0f9025a27f40418085167e2844209875b127e247c78d8f19141908be195834313ea45744f4412d87760cf47c090d681f3018c030805f008e010c37989350cea3b8a07bc019142a03dc1808303064e0da41b783a313fa27a486b83c511a628644a0821d01fe284207bc019142a086c054850b13d2) (ReplayFast.packedGroup 6 0x10441408a6f05b644a4516411982322ac41148a9f1e06002c3c78119008a2ad404d8aaf156208a454f8055148a2a441b48a5b03b60cf41dd8f911a66438c653902700822584358891f1162352434682ef0f3211f405482c486d31e3c08c8045156a0874558411984522a7c322874902320da4256c829131d0da608c874904522a7c32285910061046608c88150452263c54f4119801608a454f8a91061229bc08c836906fe033c21cc74900aa291404d8aaf0826395208cc055148a0d2419e8a2d14b6165408c4369861229bc0058e79001201545228a91056e026c55783691c06296a1b4c2291eba2a7a184c78d001508e63af8d3a8453002c7c880550a722bda02ad1130612015487282290d9a332c2c28b8913be27046ab8563030e08e43218505207d0c2682a805484533e2402ac22900aa067c2cb822900aa12b40cf42298f7e08a449c8a5a845301542e4851f0af6354455a80a917d62fa4537832706e62a443c68fb7001622c44028961061101561148a9f0f7e10e452d8229153e015466586dd103e201440e8ab51522002c55683bb18c2259c4228193145a373c7f88d0e83270ddc244405580aa2ad43fe800b04522a7c3c68a6f06c216ea02ac229153e015455685730b1a0da202ac229153e015454883730b7501561148a9f0872296c04d819312ce21144b2891512c624c44b088b1073a28b45588aaf0e0e1ecc4ca843d07760cfc0cc8dcf08920abc15a9009082629bc02a8cf916422f2c1fd81d504b236d42df88a11bca13d403345bb8f1e35245f44439845224e454f4229845243945164229887208a42b68571155a12b62b9836980161e345f58a6e84531b841148ab506d20dcc7e2436984522ad405b809b155e2a4419f8c6d11fa2d9c45b8845121e2694548833f0f1e011437089951306413c5c48aad04da0d840cc8a6f1a1e43c432c83690b7d08a605b853f11ee25840c983df18c22a420c9c09b155e4194558409b81362a4431d844f01362a4440f88090565026e3c7822914b61b543e286930082026c6a48a1e8137113c04d800b100a1a4c1148a5b0f8a010436a87fd1ba61e5c0c9847d0cea12b20c9c995089e026c00587fd156a15cc5568805156208a452d87c5145a1a4c522819f153e15c46e9835714de14f41a482b7033223f45b38845121e38c40c985bb21e219641de85be895b44bc34b84ad18961ca2349c2290873313452d42298136002c227880505ca08a4516858921d210f421c8781161110e61148b4314590c263498ab08453026c0058573155a113c3fe8ab5045229bc8088a9f06520eec4028ab10d2625844588fb710662572114c309153e125c1848a9f089e026c0058805156215cc55687fd156a1afc52b8c37150e1bcc0e68a2d15de0cfc0cc896112ce22c44228b3121e608a4004843914890c26227809b00161ff455a8573155a404463a8a2c8137026c44c844f061220743ec82b2861321bc3ec843d089e20a4184889a914f25e463f489b887a113c43787d9105228b45568ab5153e40441ca8a5a91333e4436b8a5b21ca28b44378ab506c2402486f8a9f20222ab236bc6d716c521be43786bf0cea1e345708a6e90df1f644374895967e2ab2437cccb0469045e08b82de8ea30b4c3a848698f4a200c6ea8bd51be6425c3fb43418cea0d022a5c7450a9506567608ecf032921866f78d29168e1b1c39d8e0090bb0d1438e8fe090b3095412987e690af0dcc485404b8b2a0dbc02548558b222f220d6c815110e06b2086c51f162a0434020427784ee034231fc63f1a51214e2938eec90a3016c65641ad835a2fbc1408b9889a30b5426840c9829e154a037c06f0aa5012e064804b206e034238dc3dd1f9d07a62ac8555173207a4068410d821a2c52300c67b08f513ae300871b092613aa427caff0fae2e6416384ba894319d45ce8be4885b10b425042f985f21a7241cc6011071212e60c8b0d117e326a41dc187165520e62498eee8f57104c73644bd8cee19e405e447985b220e464d423b80ea11e411d8cfe88f312f409b80750a521ebc11d85c708f234d43d54839884a43d241bc0370f6912f616f813700ee14a43d784bd0312297c5ba81c90f0d20d66f88ad0834b24b45928ac516ce069437986ea834b19143be8e2519d22a9c0d2847d0a7a29542b748219c26293484e8a768fdf07ac7a443698772411a16dc82106ea06a483582da804b0da46b280251115163e2c7847688df14dc23b40438086236a0cdc043033500b6016804308dd0356016804301a91f9e021802d1c2d05b6021802d02d9051e021802d028d1f860218bbe8903010c01684808fbf010c0168e8c8f4700b40218f7c8f37010c0168ada8ed700b40218e7a8ebf00b447340cd805a010c0664759808643b239fc04310951cf6016804319191c2e021802d20fd1c0e01680430fc11b4601680431d211ae6021802d10c118f6016804310ad05ae016804302d500ae016804300550146016804300a117ae0218e4a8bbf010c0168e228b7f00b476c4005805a00122cdc043005a38ba2c9c02d106d163e0168afa8b0700b40218aea8ab700b4021885c8a6f010c01688588a6300b4021883a8a5b00b4021885280cf00b402180668a17010c41c44d780862152024c0430091128e0218850893b010c41a4477808631e2235c02d00863172201c72d0fb9)) (q (ReplayFast.packedGroup 6 0xf664028b9a872b00c41ca83cd8fe226ea1cac03106e6091c3fd877b1da90dce3a182cf085a0db66bc82db8a6615aa123d0390a66103c2b540eb9fea14f2018c247006203ac29c86c515bd091e8898030831f2d7c3ee40eb8f6608fa01aca5318c229aa018c7b3006a16148118030806b03ac01a82b30cea1b2c2278ebf1b7e1aac3b08f9e806b1b2c0758035001614e43d9858522c200c459d839500061e345298a3d14e628cc53540eb8b0a14e412382e501d600d400585db0f6600bc01882db07be063c72742478dc2091c1b98b64848f1b8400587b31f2631bc4148539072903ae00590bf048e0f7c1b680eb1f250db601a800b1a320b6e17282da848f1ecc1238829089d0b6e3c689ee848f16140fd4035848e002c854836d006a091c62082b2848f0f3452e836d0a72003c0018b57048e215c85f8a93145e2c2c24d8bf30ada2fac538424785b6091c53842db82360db2123c03515761bdc1b68675079a091c007853916ae0f3452e836d16160b6c5e68a92879b0db401a87c50a6a1b5c1b6c6cb0b0a0f3429c8b57157200d455d87070f66398c018880916ca1ed45498413064e258c4a08d7b148e00bc1b68b0b20dd0f3601a87b3001e08fe2c28030806b14e436d858516ca0f3480f8035047e443c59d40358b0a1b6c6b387b320460f343238a4716ca0d5c52e8363161628bc80f8a930f3214e40018b57006a258447b88b10a86334c23e81cd03b63da455c87690d3d0f3636d85851ace42a4005435d927620241ae80f700c22eb42828a1285b72024227427d896a12c4129858e84933e2401e40318062394a01ec585007a2fac124403d807a2b547e48af705b609f452743698da211da16dd009049109f61b486c505b6086c020827d14f20e462bd8b4d0ec62e4a1b4c2db007a15ec1b486cd17d61d1c5a682e313f634a447a8b470b86196c022436985b60cde020832b9eda34a465f86cb0cbd0bbe2c88be885b7201c124427d807a36da124c03d22010156295871900a907ee0fd8471056500f601e90031cc6202440290e5049209f216ac29b22dd00f673188050d9615cc01e82c587b62d9479d8ff8807b398c404857318e228dc54d8805159a1b2c5328585051e00f4156d16116110a3e402857319fe1fac7b687e5029a010213ec413158d04663a28118849319d4123cee70b3a2c2201ec33f043615cc55f800f0006067c5548571143602dc7b186130c2e1e4447e8b89007a21141b0884914f243c429b4101802e0402111c7ad00ea10ac87a422185aa3fda108c717219906b602e83d902c223520bec89f0b0504260aa823281fb02c405c858e81ef1eb437640e591b232d2067cd290c72455a04ec7c30f9217e40af828700ba32c4271866902fa139c2a880d1019e2f8448e809c819f057c02e81091a29026e3018afe80ab125c07b840c808b1e042a94025848e09f4124400381362abc02a8a45000615cc5568025008a2ac407e8ab50ffa1e940728a91056e104c37a81070eae296c4a38bb9108a033c26f83a312fe302c51640cf81fa2ad40228ab101362abc02a8a4501ca2a440018573155a104c0838a5b019e002401286f5056e1d5c4a388450ffa215453783f11dfa400c51640e5800603f455a87a50ffa03946d98119937633fa072c00301fa2ad43d287fd008a15cc04d8a9f01ca0e8c3e88d7709bd039604d8aaf008a2ac402a800301fa2ad408c8a5b148a3c6c49288b703b61e943fe82e713360c9c1958a2d1f8a29bc64280e482331e942b98c0f035a0cda07ec0451562026c5578707000615cc0128aad00aa291420980fd152221d449e8b95051e278a07ec11914b601142098ab101362abc38380030ae61ecc0128aad00aa29144ca8d310ada084454f819f13c61ae44b0896312ca247c4398941122a16747ee8cef145a088411180fc8423000c08c8a5b1a621e3c6a44119808a104c558809b155e1c1c00185730f66009455687d900aa29141728f1b0a2a246c58188091256258c592886b042230144f18837049a357c20b83a312ee164444385c9072e1e1483d4045804a0154522809b155e332c55a804514b604645488d33204d04660228a5b00aa29147428a2d0686026c55781db19962ad400180251ee6249445b8b3107ca0022022cccb043a2ad2012c05501361e3c6888ab1008a2ad4012821d14b5009604d80551a222ac40018a45155e3d7c5168ea7064e112c2b9878f008a067c54f8a0b1559000e0018ab102322252001c00300120464556800b0f1a29bc2c082c514b60ab455a8b51004a0e9454842c580161e34537915d0e92026c1ed42ad8006002402a8a4501362abc68882298e0e0e4466240258006002c73c8a9102322ab402a8a4501362abc3c780451996387c15b8a2d0692110c469894108264432003c94b0a3614842fb8c9a80070464556800314b6001c0128a90800f000c52d82d301362abc0038d33156a0464556800b00aa291459f8ab1082634446bd893d201a0d5c7c8400382322ab40018b3f1561000e04d8aaf000e2ad41bf800b00aa29144ca8d110e5e3c6c388891b16062f044958963127a2c942348ccf180a33bc79384c907860ab42778477113a237c12c8003096d001e1bf8119155a002c02a8a4501362abc3c780451996204c06780070292296c54f81db1e36249445b843915222da41e687c1172e) (q (ReplayFast.packedGroup 6 0xb64428857b02c60fb47a68ba704664004530457b884e0b640468bb502ae08cc6f643ed82c60fb208cc49b0f5a169416c84ad1c2a046407684751e6d046624d87ad0b4a0b6408c842706ba2e9c18f8363142e3542084c7ad0386367c0848a60895b126c3d685a505b219f42a24119884e169408c8e18893712b401e87a90b4a0b642c68e150cf603442bd849a8b1b1b2c65044ad8b4a224425686c50b4a2a1c804839180820e42256c7b30b1a12b42d2458d8b4a0b6459f87e30b1a149c1a58749201210fc88283368b6f1ff407b45978b2e2faa083cabb15262ae40838a5c8b4b1b2c8898ade820f041c523459d8322100422243298e7a0ca422490f1076e11ba2c7c0091511161639080fe8b03002c5694547896a12c42c745358e66439a07fc55701fe126434a90628a271274289452d9a6a19f4295c67b01da15aa28fc0e90ad511de10a82da85e31e0c16b82f1175d051633a87cd0d820514520427f8cea348c13f84768a2b37544dd44218f4a200c6ea8bd3084113d6296890889c7307484044df901a45b44dd87411add13360f58e9289430d44168831c891305546cd42238306088a23bc7ff1b8906ae291857f035501be0688d7300dd11c616c84c708bb04241d042a587662b620c4c2a50312141464d44398a461b4c3b74433904610e43eb836715fd107e4078cf31bd21e4c20f43fb901e1dfc2388cf31bd21e4a1bbc81b166e1c6c1428b0e86eb33c4758431b83e211dc58342ef87f6160a160c633105909be084839882971ea4400890713d61fda044c14b011108d63ae875704de133424e4193801e000e0018019156501f636086750f423afc03e818504120b6a0a8c6c10cea149c6fd413d8d52098209ac31b0d55044e36086750a6603bc076848d08ba11ea03fc36500fd01be068806e81930b242318b7b1f3605ec586409f806a006453b40898b7e195a039c3a70b7e196201ac09f00e600d43658b6506f20224665821d14f1022601a809f00e61b2c5b2837901120b1204fc0350d96408c34d4089849200c45368035066e01ce039839514f501ce0398a75199629e40188a6d0af6027c6658a79006204d453640738fb20154366874912ae29b40188a7900e6450453540738fb21d247ea803500e60f6c529407380aa1b343a4895705ca10f45368fd514e6015453886cd043600d451289870b0a1cfc4e0856311a224443088709191e003461d40558d9a09240188a6d0b1a1e6429388f51a522d1c32d80c8806b400c5298035229629aa01ac089006a1e5402a82ef011200d43ca8055132e28f401a86b114e601cc53c8d4d204d00d602a8595006a1e7a039ca3d199601ca044c0550b2a221c48b8c070f3229ac51e8a530db639dc039ca7314ea104c08340559da629b40188a7900aa1ff472e405586de0ddc1ba8a6b14a628f4536803114f2332c11a8a730f1e064c53d403586ee28f41ba8a6b06de294c2ca879900e629e401a800f011220a4219859500a902260078a7b103a29d41448a7302a204f4004403580e629e42ca8377147a0dd4535836f14a600d453a828914e6044c7e8808882270ddc51e836f14a60dd4535807314f200d453a828914e629bc1dd832714e2173c3dc896111620b0442884a080e701cc089878f06de294c1ba8a6b06ee28f42ca8ccb14fe29ec539819394ea1eac08341138b2a29fc01a8377056500d66658a79006229b40c98a3d0b2a29bc08984890f32359c535832706de207453d8a5314e2320c2e7803512b6222458e84df03b629ca26fc1cd199629e453583bb130e19d46a789a10de604fc4e780918b52169c04884b509621f7a0c9c6dd032510ce0188a6d0b2229cc63b8a3d229629ac219844b14ea0a248018a5288671ecc0188a6d229629ac2c88c77147a03cc5398d2b06de270c144872514e909fe35e87a081372e6c5cc827f0136137c219842d0b6e2c42219c09b0866138c64d81891a45138e3a086c70ee1137e7ac8f5289931ce47d244bd83e22e8c6218ebc896f15fc25b401d803a008411844b78d8e32841718533093703b42b3407f83e201fc6c84477897a0afa238c77f083d11a625885d30b4d06be0d781810a65113e1a885210a3622f42d2443998fa2e5a0a8c151144504f62c685e5214e1ebc2948637027a20fc09c41fb967e2a9205ec67d0cf602f48a34105993618ac0d54031806204145ae8002820b00c42cb810512fa1f8c2ea8ccf006215cc00581050b2e25f415981fb17d6113c8728f9312c222c43c68a6b144a0eec2a34105887200c48a780310a722d7400185730b2e113c08280090016386c6098967108a11a4238878d0d962b7c6f18e2a88e30414234803116ba000c2b98597089e386c60989611162165c2b9800b005e2fac2a38de688d300c43d985730b2e113c082800b0012192c5f58f92889f2e144454105820a10e659f8030820b1ecc29c8031020a1b846b2840d0b2e398c01789df01c62fac17182131382022c330862b0c5e0b7c3c38dc319363f1c6e5829c820b14e4018840d0b2e15cc365914f15be45845b282e322760de45078105183510362cb8573170a2cfc44542ad89de13dc5f841718f5a05c464c89bb0cc900c601882ad072b1b3473185851382158c3f28ce2855b00c41ca82ad07bf01043658e630b0a20146ab42ad806214e480186cb0b3a359c72f802f0559) (ReplayFast.packedGroup 6 0x8ee004837a846f00241be423380122932112c0091579088e00489a2843b002454c41fd801220aa0fdc00914ed078e00488248393002441341bd80122b420cfc009105904260048aa6820f002453140f7801228d2052c00915890236004833b14ee127c54c400f884e0b640468fdf011a003c3d68079084e11c414d82d90479023616c87ad084e04241cd83a3014a003c083819f049a023400c81c10e5a03da084c2d9001e109c05287ad020e04240cf81c90f0e06f40bf8f4b160907060048ad11ea22b12083d0f5038209ba052c42705b20c94107808d014a1c8c39c80f793763382052c00905b2109c192808d0f5a003c00180a50f0e071c87a86a10cf61a945ba809919c23bcc31984fd01ee1adc0838ebb22220064099c00915a22b145268abd14c636bc5738f7281ef1eb41f291330ee502962138d790a65023621382d90f5a03dc19281331b3e02345da829b1b72368433a826b0d3a11cc052413385b2109c07b83250f5a04cc0e1829b072643d2099c2d9084e03dc18f83250f5a324c09982870e52139c6bc820f03f6078c61b4133992603dc09981fb85b2109c18f83250f5a1a8c10b8fd708b2041a099c2d9084e03dc19281fb0f5a0e846bc8675042e1a5c64d848d026507ee3a1867522aa33820f1c2f3114d03de21382d90f5a003c07b845d073103de16c800f0f5a109c07b81c10536152a0ecc0091db9070687a826100ae08ca07bc42705b21eb4007819f04be03da0cfc487033d03de07b8633059e338207bc2d9084e003c08483eb1376338407b80090f5a1ce481a882d02fe2ec20cfc39909120e82083c00919560b043fd410580121e2a079c67103c61d0464d404b8afe041201ec00913462a2409481250a8d00d600485270aaa0bfc1818475038207b484080ed06f500c61e7825b1ef50036348899e801714542104009801600242d282228017002c0048f030012453c7318815047d00260cf80090017149c11d898e8013067c0048a8f0062002a004c1d9033e003c0018009001700f43fe8e628013041c01a800d00120fc400580f3009600c42e78aa514b226ac52141d9872a067e11281078b4a002c8ae9009066d015638185ae8017002c22586c50016359c0078ccb0b4a1624083400b80aa002c665803d006203cc00680090f1a00d40cf8a59151e04541fb915d119e3b0a0cfc00b0f1a00d40cf86c5150e0e420cfc00b0f1a444c01a4107807a041c018911482fb39cc41d8b46821b1bac42c86e8820f00f40188055001a00241a38bde81e7015480186cb03b20b1205ec7830179012e0be804b01e607f402a8a5d148e2a4c0fd8abb001a0024083800b1d9a234446788b1022a384488b803d021a2ae2083c19f02fa012c07981fd06f207ec02a83cd06e6091c3fc87fb0f2e1dec6cc8413020e0c4c68d41fd8f1e07f42c0819f06ae015402580f302fa0f7a0fec19f06ae08da0fdc00d00120154549817d199600f40188aa10896002c1fb8a4703b2297408a896d03f61f743088cfe83f70034004872d03f622c47088c2b157107ee006800907ee332c01e83ab118225841c386e515dd0766665821d0079067e6e98055157200340048a93033e002c1fb804b02fa291c1a481d914ba0e940ed8bc7056e2aec66586c5007a2e4c0188aa083b3012c079870f07b5067e4d98055154200c460f803c82fb2e240be803d20aa0d84112417d80aa00c45508361006a012c079878f0f1a1604147868e809705f402587fd00aa3974517417d80aa28bc005878d05c1012e02a8a2f15260034004803d00622a842ca817d148e012c467900314ba0cf40cf803506c640645c887e313a62ae20cfca4700622a842ca800d0012213455d86c51ace0c220bec055145e00f402a8031073a2a82025c055145e00c45508595152600340048b95022a29741b7804b0f3e2ae436d89270fc501560be857300161e342cb805482fb0924018817d001a00245478a43081a29642b9800b03b2233c76681fa82fb2cfc0be85730016402411b417d936605f41ab826482fb26cc2938279203e0caa027c17d04b100360278035001a0c241f281fc801b0034293819f0c8208ee5a1828e833f08ec0cf823e84f326cc11184dc84cb00d42b98308847715cc13242378f1a00d2006c00d006200f40cfd04d04c90036027803506120034826803c801b08ec547800d0006067c1328573154207f42098aa50dee36bc4b1894110ea0e5452141fd8d8a1ce440281fd0b62416c7538777046e1ab2132c04f044b0c2401a419f809e00d40cf8a430f1e1e341ca858080fb1eb403e848d05be0e620cfc6b10436067c52c821d154a1ad455182b30f8a15cc162419f843608ec547804f006a0b940cf82890dfa40bc5528989167e22c4359419f84762a3c1dd804f006a0cc435887b3132200343c78aa30cea1e342c087ad0ae62a840cf8c61166a258c4b381cd03ae08944a088450d32322c22484430de6065c1f783f907b2104c55285bf0eb508ee02782239cc61b2c40f879d0d3505be16a8507072d0466274816e809f04642d287af16e6088c1ab83630b4a164408c85290f5e182402b8265203e0b6411d81390d9609e42118311009e029c629854f0951088e4d985a48233126c21387ad0b4a0b6408c84ad06ba38642db8b990a0a088c1ea8b29009d0d7625681190936109c1ae85730f5a))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c1a18e3501ed08161c987d10f9e104c1f040fd8b0203f41fb821d0702095c12a86e7051e01c417683f7043a0c1c29c87010dea089411186f301ee0b8405b899b116622d423c889716e2172c2f58541071a223c45486810466081415d8343045503f612b86e50dce0a3c38086ff044a1bcc07e83a3074a087440c80710fae172423c82ed01ee315c65e8233064e0b2425d42ed8d8e130207ec37f01fa047413c88c1118622c443f85290b5e01c41ce899b08e103f62c084d90a5201c4173899b05da0c9c07b80a901fa03a423680c30642085429980a68a53089410e8ed71c2213ae07b8181046513660c788ac88f322d45b888ad1112169c722839d08e339c407b4071839a076c038823288df02e447b88b10a861a14744440590321d321c8c34301ed0e3640c8393080a104c3e740b58bba02d21a7c611073a1e1c268852a80ab19fc26e82cf0306015218ac7350dca14bc7d783148307042457c877b03050c561c68387024a177a0c1c8610211015633f82cf021213cc26e86f300aa0e441c984150faa0e540c1815f04de04ec2a8831508b22f6c2b543158b0214042068b0d193615f42af829b069e085c75c8fa5062a0c840c6823684df11747f9800282772cb46a5813b08b1060e2c0821d0b1e0fdc1c984150faa0e8c1ca85570aa611bc22e8003023a060c586828f0afa03dc1378fa5069208ca237c393165a136447f845920c6381c0aa8d5287230e4c20a87d510720f5a05fc67d0cf602fa1c5cd350a5a19f4195867b07aa04e423c4191832e0644237405589e619fc167810900aa163c1c281088677041c193828704920cec11943858f520a3c2938a071a69015611284f30b02185410e87010dfe088c1fb805512da1f7439a87370dca1b8c29482b9870e0e3c3f0839080ab13cc2c0821d07ee0dfc11286150cfe0b3c26e87010de6228c452854b00aa1b9c3c681fb057216a408e803d070e06cc1d2853310c2041c0c687830cf618c215cc5c90b461f541d1838a80ab13cc2c082250c2a088c37f87010a2a152c49688a506fe19fc16784dd0de61bc42d3825504ae17242e880550b5e1f5424e846d024e0e142c182b909da310c23884ea8a2b229430a87350e6e1b8c29785d10a29152e33f877b10c21372297c7350e6e1b8c2d58127024a11ba294c8c310fe3b0428ac5af093a0e4609385828573160410e858f07ee1c0437f86f5044a088c08385070ba2135c45585151786228c70883870b7208cc12a86e504ae0ae43ee870312ea11b4147884507220c9c22145158b0208742c78225119e3b1414d8b8d01ed141e1fb850712da1f7437286e3070e3ebc2d3450791462294235838689e719fc16784dd0e721ffc3d287f506ba1ffc3d28c9909d301a43454247885a1d0c1e6824689bb0f9c37a80a481c314f45fe8c8e817b19f433d82d106aa038481280bc898f0f347a38cc32092326a261c6f707cd03e6360867501f1130665085e68973079437443f587ea049c1c443358032041a198c33503f60cc411944ad8d8e14cc14b40bd8cea02f2213c35305550836106857480c715fc11780628543034c15082dc82bb15fc0ae40c98d92032204ec09d1f5105f62bc817c852f39c414b40ff876603fa080c74302010dee3c1837a8297109c0a544a98b3e182a24fc59f0f61126e2cf86428913167c30644878b3e181a240c59f1b3500562cf801488eb167c30244738b3e1302238c59f0985000e2e2800288bb16f400144598b82000a09cc1390005112e2f68002887717c400144218bea000a098c131000504de09b8002882b17bc00144138be6000a206c63900050fb6314800287d7189400143df8c46000a1edc5e900050f662f2800287ab18d400143cf8972000a1ddcd5500050e762978002872b14a400143938f4e000a165c7af0005051e33d801719b500b61988146803f007c0164091803e024200ec01d0eb106963d381a4846b1d94165415d90160572010c021046903261b280c8813b02747f3416d9a5e05b215ec72f1ca9033635a80cc84531ad4114417d857a05f2199c33317cd033e0678e3c852f00bc14b412d8d8e04b202cc0590bc1042e19f810a8723030c7d540ff8d2203fa080c079020103f600f80fc808f10540234295901e0a520e2c3d30389008e011848080231b3c008437d80461e8a1bdc675228d0de602d8fac86e70b64263436f86a220c21b5c73b09e50d8e15187ec86c31cec6f7435d8f4a30ba06fc6c101bd0d5e3d68b2883030d7c0c043478f5a3d9218dc36b06350c8e40088dc841319f410441df8032088a0c4c7ff03bd00ce33a8032830303a40c085330311009601f86cf00490626107902506461e0c35781890ad50b362e38002804b083c42d82cd004a3eec6be433b8d922f643c18faa86571e0c33e82170cf60caa19bc6770cf203b2195c0ed06490026004895486270024410431180121ada072c00901c90c26004886885ef002441a41a580120692179c00905ed01c600480708087002402141c580120712091c009024501b6004806c82eb00240ba42e1801215ba050c00901410b3e0049148858b002483442c180122b72159c00913190a6e0048b32851f002465a428780121fa213cc009185109be004843a84cb00247ab41418012050212fc00910ed01ae004806a84930024782423f80122eca11ec0091861) (ReplayFast.packedGroup 6 0x29433a804903e607ba024c03106e604240728107028e163c11b86f3014a07e433a82250446012426183e70f5606f437d86f906923e541c98179121e25b452887dd0bbe1b0409f80ba82f30e4c11188a508d60692024c03106e604240728107028e163c37980a503f20ebc3ec80490cea1af460c853302f2336c89c80ef06dd05e635e86751832072414c81788093029433a86f30d7a1a5c23e8749046e1f6411282230f660d2460c8f95072614f447988f711123b04234804904e20a3c42580ef06de08741fb859a846f1f6405282250de617242ed85cb037a0e4c83187d50f9e0bc41ee81fd1a9e07ac7ca414781ca041c1b98109044a1bcc0a385c90bb6231c0de41478062039405286750de6051c35e869708fa041c6a781eb05a60dcc0fc81090a7a23cc7ca8031014a039408386f3028e353c0f586750d7a43f434b82250596185411b8df883f307e417042378fb222242d4828f023a04f460c82c507a1055e16987a907a6231c041821102ae121a0a3c0e5020e0b4c3798031014a1f641b984c3037a1ea41e98f33118e07f43e68f9514821fbc11b40e5875e0dcc3ec8031014a1bcc072858f04c6130c0de825f05ca1ea433a839d201e1f3416f86c1028d0b9617286750d820aee3d486990d2e25e440884e50f96121c02b815703ea06fc1cf42638de600c405287d901ca163c17283af046619d41b98109044a1af460c828f10960b6416282bb01de35e42998d4f201e1e1c0e681bd0596104c2ed82b31669039617283af0062029433a837302121f6411282230de60a3c13183150b92176c26985cb0bba06f41ce804907261f543e7874919ea03940fe83e1091e013218ac031014a1b043ec8315073a00c40528675064e130c082839306321f32193c7d9073a02941478675064d0c5601880a506e60ebc3ec828f04c604241128615062a1be423483e712061af447b8f63098203da131c2e504c61c1437d81bd07ce3b1c35e8ca103e90c5601880a50d82088c1128615081208743ec83af06e60a3c1198031014a19d408486f30d320734209846d037a130c1d8811519d6212c18a896d12c2256c0b387dd116222242038e890fce169a236c6750d2e0a3c408842110320c661478785018630fc3558363063215aa210cca11f29104e3be877f158638dc15d8e4701ed10261d28506875f00c405287d9071f310414742918cf23562027c291009d0e365c6828e871719d4361910886e700c40a880a4869308f47ca40a78842029a18ec2ff05fa42d404143038a66390c2b28ad709c507e633a86c1022207e475f42b1873a1f32024c049126e1c4a11bc16120e9072e208839900c2072c2318d9f20a5029e209805c81073e0c7bd407580ea3684023405587a6043c4a790b505fe0c0c1a98c38806319fc16780a700aa14e427984dd0062020c06ac36905c1020e11285cb0b0218542c787010446020c4798b6716be222448785a70b520a3c37184b3023a252410e87dd07fe0352041c5cb0b1e19fc29f853d08fa0a3c36380a90f52130407b80b7020e0f4c1278083187201046c18372806319fc16780a70b1e13cc26e86f3006208dc1f7839d0f520e2c1c682c080630e743d488c705a613443c38421082619ec02e813906f200c40a784050ad508de33f84dd00aa0e7416780a70b1e1ea427982250de6041c1a488d112220e3410e82b10b920e3c07b8eaf1b9d085e16c86630846085c11b831c871f0a3c1ce851f080a108c1c542b1844a0da407b8c8f0c223914158812086d30bb41474349873a0a5c37988f7116206c407b8471016e0cfc65e86850a810bd640c905e852f14e417081b18d8e0a5a090c22501ee15ac06b81b0814f19fc02a84f30b02137416787010dfe089437980a70c2208f430a861b0c320e7417a810708f20484458852f051d0486083839d044623044978121070e0d241d783688243041c1ce837f044a088c12a82570b0617ac24e813f01720ebc13c811d024211641668043082611b402e84bf1f7e13ec63e8b01067623ea1a4c38f0de2047425782cc85eb1604112818f8c2a08f414780fd85a20d3a053c6f30dfe1c0433f82cf09ba13cc02a837f0a720a3c07e81070192029c7a18bcf0d92083c21b80ef129a311c8b480ec814f087429c858102d20b441bf822504461bcc11982a100da03dc1a4818f07260e743c384d10cf603b42b58405042e0c8420485c90faa0e8c17a8ea9014e233c08e8e988813323c488890f121a23dc4518b5f0fba1b9429f838f015225ea0c7c5cb191e243c4868515031d101620683d519350dae2e58cfb191d0a8616e82a101a603a46b48476819320641ee805f1396081406487d702c2121c02d81f72016034c83a416985a20fbc1fb8f4305ba08741a88b811bc2128207ec28f0b0203f423787370e6a1cb438086ff0dea089411186f3081205a42948819080a08cc0ed8e89093a160c0b3836b0d8e1a9c45e832b193505a639b8735044622b445a8847122a0e1c1c783a3074a0ebc10e849d1032160c3eb81690b92144c32a446f851e1604204846f073a16040c788ad0a5f14a473884d981ee315c25dc22d046511be11282ed01ee3d8c0c788f288131c0411282230de6101c20484790b960bb407b846f1ec61f9c68b446f8b9611bc4818ec088f30fdc238c21d071b2064102432790960c1e206905c8577)) (q (ReplayFast.packedGroup 6 0x2e342938ad901ba02742bb8527001a17e42a8847d015202fc2b18611003208742c083e7020e029407b858f067e0e941fb82e9116622b45e18b0316be233c3ee84430e961d3c34340bf8a4e02fa012c35f004902fe2fc858b1dca2b643d480bf0aa2122c2498eb7027502fe05f8d34813b17e41478fe70482200404e8aff02b6162c79a409d851e17e41208eeb0b1602742ac849709261c9a0aac5231eaa19cc0ac815b1e5e154a09dc7a907ae0b7c0f88f610fa904c61ca815f02aa000e001855680df0e54037855281ff064c23985010a06430a001c003165a1162006c0190019011e3d4825d0c4e011c240406f87260e54137813b0aa100360be800d006b1e94068400d843a00340be8b9907c601bc1f38691212208cc0528277082a0b442c085a107ee163c01a900e80df05f4168800d17320f8c01a8860801b00340be821d00de0a8c1f382a5014a3f9c2c0852710723bbc1e2847d2122276c119406f801a09cc098885d04e50036151829902fa00343d280ff0fa61f543d282d1107218fc2a285790e4e10b4037827b050234a40e387e5054e26ea006c3e7001205f410e858103fa1eac00687d3014a1ea411e81230b1e31644b4896f0466247c1ba429985320a8e41c8c4285330a6457f80cb0a4e3ba214cc7d5038b1dec430417d838a2e641f1829b0b021e940be8545006b15e401a8b4685230d5c3f541c58536160429387a50af213440374035831a00d207fc69107661e947f180ff0b0a07140658ba320c61f5424c82f8826b0b446be9025031a1b3c09a427d8662260410e42718f4a17f2131c6170b05097e1fc82ee83e31c9c0f8425b8702163a125c311046f34a43f581f58e8a338a0f8c05d1732154c0af87d483df002411186e904fa1baa0e4c58f00121ba4111810d007a0ea41c441bb8ea20f1c1cb8481059503ae33a86c10d5606ec08880f70a663afc15188f711620724089856b0f12101438a85cb01d507260e681fb043244a40f88106834b19f468e409f813e00bc189413d8cea3412008c01100ee069201fc03f0dbe401c142824a813f027c197813d020d070e33a8c18837f172422e41a58dbe0b2428c898a834715e477788e91a52010425284e109fa14920bfc3a31669039600c80098026137407280090de6068c2bf817e83470024072801309ba068c28b857f170e03a402086c10955061e82b8186834700240728013098606f409b84dd0cea3ff20c3d125063d05fe36c82910a66159c19b8d9501d904de216901681830b2c22e4059902e1f5c06e815f0aee205c2b380c100b23cc2098c3e30689015e02d8057091102ee00b867b0a6611ea03cc6750d7a212a009c0e5096e0022003c0091046039437982d90822004c1658079034a35041cc813101760174163825b04ba001c64d83bb0a0a140c22e40bb88220b64165807907320694411805b0a4205fc1308c9b1b3e0fac1e783250cd2157422e40798596104416c88231eee148403c83a1026e0f7c1ce818708ba068c1e78c9a80271bcc17a80e5059e002405d801283470b0c1518774830f3ddc290841105b2208c030832508ae0e0c2af866e81773ddc41180bb058606fa05dcf770a42208c0c3866f0346116c05d41879eee208c0df8455175a061c35e89e6837f1af45f140799eee1484411807902ff0b0c14f877480f30f24130822f038619bc22b80608027002407286f305ea0b3c20882d91046004c6a0839900f20b1c16182611b3e072c192845f02fe326c1178b5880f310444118467034e068c24080788027002407286f305ea0b3c20888230026119c0d381a300f212041cb825d039101e6208882308ce068c0d380bb1cce01e416c89ff053e0c941cb812f802a3d1205dc82319361b4c6e440138012039437982f5059e06fc16482c7002607d46a7401383de069c161877b037e104411b8c9b025e0e5c0b28da100261a6434e854d017508de411851b06ce141421c41ef858e07263bd904500b906fe20882d910460d441e3845310c6119423182ff03e607ac0d182c304c21d441cb82cb0133005404c41a5859604dc1f6839b0f0a11620bcc3db118d051e2918d06827b0cb407b40f9851e1e9426f40e580121bcc07284dd098606f407c828e81cb03941678c93051d0396004830f051d02ee41182c70eda17ec5d581a70ce5016602c8c4280fb0894647821c8093169c76786528063064c2e58611137616a42d38ec10516049c3f34009806202940248581192602ec01880a50092160437984c3037a002467486c100f9034612384c680fb31043d2867503261a6406880c3037e1244247807d03e903463d2867503261e1c65081f501a2016c03ec057090e3dfa004c0490b02130c0de87a50176041c01880a50cea064c11286f301ca1b0c148838b0d321a5c09e81cd08fa2044401821d001201f42c783a502a204240fc82e70b962daa03ec6c30cea1a5c24a83d700f903960fd80490b02130c0de87a50176041c01880a50cea064c11286f302a21b04674810903f21a6423e88110b96073429e880311fa087445b895d07460e943ea82bb0b1d02ee01880a5009216043798c9301760b5c2468ce8817701242c08031014a130c0de87a51f2a1bcc33a8146809300c405286f30cea039408380bb0092051e0f581ee817700c40728107014a0ebc36080a2809300c407281070de6) (q (ReplayFast.packedGroup 6 0x314104823a80df0c8c3d290130e8610b2034c27110021e940c983d305a61f4c5cb827b1972043c7bd842b09020262023c1970752111201cc039008e0034034871503f200640238225001a04240c885cb0b02185410e803900d21c541478157020e286c07b8ec70d7a340c0e6847d0a7a2d9c48786510a120604119824900de163c3d482d90841055e2c08109044a172c30a82230e2a3b1c35e86751a06055c23e858f0a7a0fdc4798b5f108e22243ee846908d61cdc39a82b8832300e4034808f051d06262ec84ce811f0e74183807880d300e4023800d0032160403482e105da0a6a034c04700320894006810900d2172c2c0861500720874147808f020e286c061c36901ed023e02382250b02185401c800d05a2020c07b80bd01a60a8410a90308107089408485cb043a06641b5807d01c20124054890f08fa12bc45280bb0d8e16a4650811d0a6618c2034c00d0032042401c804700d20e7414b4069803200e4023800d02121604112821d05360e740348107010621c44678e71020e0e74112821d01ee048476283d5080a163c162832b042d020e052810916ce2f0c0d8884301ee0cfc05b8c57197a08cc3cd8209205a19ec0474069873a0e4c04180c307aa10340348b0d167103ae32c85130e02324434440df8e0225aa061c39d07260b44041878706561012041c4d105a214ac3c34055a072179a01cc03900321eac00483e7043a015404189711282037c358812301d6310411982b701861d6a075c08312ea21144b88941008e00e400c87ab001200341f38225043a0b0407582e1005e08cc13e82b7088e193c3ad40eb80320b04023822500721eac02a808312de25c44a080df0d6225d442288f70cea0024006810907ce08740c4823304fa0adc223875b0c9a03ac18b41898032011c01c822500aa19d43d5808312e2250406f86b1024625d44228973122a003408483e71d7e00bc89d89c10a06062206fc00907ce087443a838f0465020e02a8047007200643d5800907ce08741478c4104660adc04187570eb61ac409180c38a121304081804101be030a041c947108a020c2c787a901fb0b640814083844a3164766823d0c2a020a02ac047007200643d58009001a04241f38225043a088c052805512de25b44b8897312ea247c4968941122a2114374910d095e08cc36780fd024600bc10489c101ee0b8439f8107031240b43358bce8313087407b8199011a0b04223911b0ea6184430a81bf0cb103f68868233125a1ba425786eb0212089434386891df614d43aa847d090606dc27780bb005e082404782e100860df430d8c6480ab00640068109008e089401c87ab043a0a3c02a858f07ee316411e8615073a39c407b8ed7010703f4083405580320f9c01c87ab051e029410e837f0f520b640c48233010601543ee85a1069d06263678209138240b4107867b0d5a14b407687890846102a023c04702f312dc14741498bae36a2023c047051e04f62bf86c105c6030c360821302071b042104025843a0cfc143824901ee00941194047808e15fc00c821d0b020f9c052858f0206041c5b08233053640b410486cf024f19ec07689de8207011c00c80a50b0208742c783f70f560f9c004829b020608cc4b485a10c2204961ce8dc082073d0c03a8437228901d60a6822f01c5011e01c87a9008e0dfc03a80838fc6006410e80a5057a08ca03ac57f01c60824367862f045e0b8c4ef814d05be3d14076829f1f2e0e82023c00d008d015600683ef00aa0b02023c3d305a61ea40238d7700ea093c17e812502060bac5c38afd20a214ca03ac0471aee0f4c16987a901060a1403a805d21a6147427381271b86120436781f680ab0b4c02a404787a60b4c46381790292196c02385331b81013609e804c82bf1214783412787be0f6c1ce845c808f1ea43ea8b970bfe011a02ac2dd00a9049683a90b50b69045e4d68743120d00360a8800c80df0fdc1d282e7178e22b41548b5f08061dca02cc1271cb10036006806f066a006410e80590137027c19e833f046603dc264802480b30494467806f001a0cd400c821d022e163c1d28059044a1e940af87ff17362c9c1f7809b1b9e22bc07b8d4710a5057e00c806f0f4a0f9c068815e82fb0fcc791415f80b20064112800d066a087408b858f024a233c1d281fb07e23e3c6e7815b81ee05660178232824b01bc3d280d102490196032873302190496006806f066a006405281170b1e08741d28bc305ce07540ee8e110466055409283e682ab348c39c8ce2824b228c006806f066a006410e81170b1e0e940c981fb07e20e1c13c8059044a029401ec58f024a04a4093892d0446002401e825503de16fc3988583004612742e684d482971ffc5cd873917aa0d7427441178a4e045c037413b8322196432b85d1093a098a08bc83907ae18fc2bc83470f4a064c0f8847305220b7c2458116818f13d431040bf8ca61944528850f032101be01c8527070a01640068019043a041c052858f044a0fdc0378615017e25bc4ba88b1108a3844762823301ee06bc14740bf85361f74396809d968e34a47388a0701de40e463d849b132603b2037c579070a10540374059801a17e404e805903123f9c0a58eeb048235ac02e872702be162c24b81e880b3027405f80dd0a4e17e409d8059018e2bfa09dc8170bf2162c0aa40bf813a) (ReplayFast.packedGroup 6 0xd4402f804d019208d401540498726000440c804880a300641848000809b0004005804b845a0a3a024c2050e3a2bfc0538c32808722f40c3403b8002104433340398a4e06343c340358002206c4e5805f06a20a4c8148dad034e41d2019c1a9052500ae6508dac803b15dc06e85270bf20004814805f01960464574400d829e0112000c0390056007400087ff10823b8438a81630066007401c800110823b840b1802b0326003424380491ad500ce73f8d53028d0006000801d00720034019802d85c215b433a81f9010a295408886c11d7e1aac34a87851bea1d0c1b190828003007401c802b0326003400088411dc2058c016848704fe35aa016c039000200747708841172e0a0c763401f8b96294401683a50446012c00f402d930a0164423890c803f23ec0be80b10fce16fc3b58043003e04ea000c039006a000200fc47f00dd000601c802b066a064c0068019021207ec10e809f005a172c02583e7044600042c783a507e223ec4a980b101ee007c4678f8f02b1007e1d285cb16ce228c4528059070e094c12b825508d6184c3b540018032002401c802b066a064c006810903f6087404f802d0b96012c1f38223003a0dfc00088fb016e02c407b801f1172233c487893d130a294401d82b508860fe4185825f0ab621e402684b50b26074c12881b910c901366518903120a22c4498895d04ce1bba01dc03b0366044200fc02b066a00640fd800d0212087400e8b671786014400f4001801a00e40c9802b066a007400c821d0212027c01685cb0f4a0edc00f88b9119e243c49e8985043a0f9c0c985cb14a20edc0fd837f0012012c3228223007606cc7ca82df020226b4000850f0cb2194422086110eb61cb40a0400180021274194886d04be160c0cc80db04060c3201dc0090b96012c111804d0a8e00ec034850f08fe39a4037c8f710cd01a624e850b0b0621f4399812b0dd224cc2d6404d8012172c02582230cfe3a1c47988fd1256222445b81e7009a12c425c404d893a135c285873d0652097c2c1888d10fa1ccc29a81e10eb6087c3248093061900ee00482230b26010c25182af0e66143c3ad401f803a19d41bf8019007200ac19a8193001a042410e809f0096088c3d28b670a7a11f400f81b31f2a0b7c08080bb08e61c7c026401f96ce14fc29e8e87114a00ec734801e80a314f44ae882f08fa073460a823280772d9c4528e870a7e164c2a3887b194500b600c8039005a089200ec03900561e940068033003200741708047044a0424170833507ce15c4052821d01a2009401781fb04660c440ed82b700a2224c467893d045608c464582010076212400485370a1a34ea028c1db16f9007601c8019043a00ac19a809b0072064c0198019044a003408485cb043a00ac19a87a5003a348c3088a1b01ee011e7dc878103610076084804710e2224c467890f127a03440c982250212172c10e804b003a1ac4188802f138203dc090861100f9012e05c83b911f500760fd822507ce064c08485cb14a226140528223001223e429a873d065214dc0cc801d02b5011e0c982250b962d9c0a48f631d0e14f407b80a500a22f040048689007b00bc1884033807201bc01c802d90021e948098033086a18b451d907c805700e43d2802d001a00ac7f182e10ada0512015c02b006a00e2015c01903f600b40068109043a00e4036808b00d20894017827d00561ce469182fb095900ae119858f07e20024052822303260f9c188803d056e37ac1d483a70056233c49e8238805715b40c98bc1114a1a1c3448cb7006214ec24181d1005615a4381809480671e944008117202500b601c8035003200e4016804b03f6064c00681091fc608942e5821d018a23cc47e8b67006624ac422890f04fa26142c783f1008e002411181e5021900ce0068019021200e40168fe3043a08940c98b67121e261447e884503f6012c2c783f10b96088c01980ff02aa2e8c07b808d07ce04fc0cc844521e201ca025c099005b00e43d280d1005901263ff8170805b00e43d2814b003200240fd803903260034084804b044a172c052821d04461e941f3808b0b1e0fc40248233062237ac47c803d074e1f8403280bf1226243448c894102d62114398802c80cb184c131403d856e163c1f88f8f134e233c12b8253007a3a62024c1fb043a163c1f881930b96088c01780f70332039c0708195191e0124242890f0966228c452892d08d6019415c40e7805e023410481930c22185c16d80d701ce0c0463d8ccd0e5a07fc18688b916ce24b405a810c81cf40d43fd814d0861022e01c87a5001a0f4c169808b026e161c07389bb08520a743a28227021e14cc16a8c2c81cf161c16983d30f4a064c67283030ad219f407390350d5e0b5410c8f7b049e054c240413785a608ec18e408b85a600bc3678209138209ac33d808b0ad607d44dd408b8116170c1bc8548809700e43d28801202e41f430780691b6204dc21784ff009501a601c87a504e620045dc80690c1e405c3168c671801051618d80850d8212540518c43028903fe019871f0979031604c80390f4a14f429f847d015203147ca82d7017603fc38f84db05e21f52062c2210ece3c5204cc67500721e9400683d305a63ccc13580991f2a29043e381611e2a13947f240998cea00e43d283d305a6231c1358f9517461c7c52081eb1e1a)))) (q (q (ReplayFast.packedGroup 6 0xa3c022807901de059c03b810700d210f41c788bd046635e4299804b012a042401a829700a23ed40038c8901ed014603485cf020e088c2c78265022a00a46ae8e9712c2243c0eb819b11ee0622026c28f011e0112025c151008901261ce81b0808b004401b805302f200da01ec3971d6e3dc201dc41119ad00de00c822500d200340c98107014a004401e80370076087201bc037049500ee519803a807b00641128069001a064c2e780a5002220dc4b0891f020e0024668803b846e08ca01bc1c509bd003600c8225020e0294034822300221604006821d056600dc1f3870715e20a244b0896512ce08cc4588915108a167414789cf05ce060429380a903ba03dc0cc8dcf01661f6c1ff85bf011237942b685c90aa500de006801900d20acc10e8581044a041c0528223002200dc147800915de273c4b0896312ce247c4588931108a26bc173859d04661a0c0ee81d5030203dc7568dcf1e7a02cc0228547009900de3a4800d003201a4159821d044a041c052803b119e0a3c01b821b0302002407b8aef139e1c440cc80ab12c202cc810891f02da22a201bc21d014a01a41198037204d00ee5ca8084801b0034028801900d2029400683e70e0e01ac2c081070076163c01e823303b616cc1d1808b0596015c20882d91f6a35041cc8d8f04ea119a01ec0a50076163c013828e807701a41f389d3009608ca006c0190b02041c0528069002200ec35880090092163c01e823303b6218433e867b140e2d1c0068c951e8a15d42e4817f02dd00f6008803b0d620b2401e804c8093006408380a500d221ac4b088b1137e08cc02480578f1a07ea01dc019020e0294034801100e23f745818963007631a2000c00100ad0266000849e812b000423a409380020702045c0010265021600082f680fb000469f407380020b3a037c001020901ae00081e280d300040de405f8002067a027c00107d1013636488611a522d1c180820d08090116590868d0dde1cd40ea804e807b15e40008527019e34a45a38301029e01142aa8b0d0936139428c84a90e561dca01dc5c9001b21845a385790019003e000800e8023000400c803b044a042405281bd00220f9c38385db0f6a258447b8107009a064c7b180f7007a00040de80f70e0e08942ed87b512c23d6c0ac404d8002006408481bd014a00441f3803b044a041c026821d20220a240ad404d80220134028c04b062100ee028809f0032041c008803b062208b4012403b8002014404f801100320f9c08380a5037a017c01d83fb083a003c622858f04660a5453480f68077000402f803b013d017e00c8011004a041a028c001003202940de801107ce1c1c084810700a2064c2ea87b512c223dc45880690622048c20f821d00be00bc07b40698002006405281bd00220f9c383810900a2064c2ea87b512c2247c0838ddb0d121c2c05089cf0f5a107c1594051802200641f380510d620c4411f828f00d63334104857f024d017e2ea80b719a61a0c2a140518002006405281bd00220f9c3838109020e013410e82b315e216cc4b0891f11621a1c38582e8809b0a3c000803b80320294083810900220f9c01d8961123e06f438380a519a212ea01dc0010b0206f43838fd9051e00040de8707198a1edc2c783a30596104416c803b0732246c126892b1cc100ee00081bd004e3dcc119401180320044026803b0e720cea026c011013e006401fc107009208cc1a182ed01ed00460008019037a042400e8225020e004410e901101ee011c01dc019003a041c000821d044a06f408490110185004600c8109003a004417080470032007408480d5002300040de82250bb6041c052803b03260f94004858f076235743de80f712c2004445889bf046500ee01f8106802300ec008404986b20aaa01fc28f000206f411285db014a20dc4b088b106d2136201dc2c906e200fa01ac3c30bc602e46394033878207742d9402b81e60d3464d401d82f2202c39c83fd20f9002e1ef812480030144024800b0002014414789cb05a20064015801d0a4e00e40c68393047a01bc1f784a1019e1a8c04e402b801600040158051051e0d44026803b103600cc01a403b8032002c028828f05a20134000805f187200ec2c7858102d201a4037c02b009a0c4400c80a500160004028828f00be07342c080090f5620f43ee4069803208940058051031e160201ac02b00160144000828f06a2013402f881b06ee00d42bf82930efa19742b1400b80a2002c024c28f0cea00ac75f86c122763284282811305b5002e000800b0032012407b8001051e0d6c07485e715fa08543c28320809300640248109020e02940268233068601442938581051e076c01583110f560024668883d123624946948a07125622dc308900f0dd60b9c12d87dc80930064083804d0466029401583110012316a015c001103203e402483dd00be0d4401585990e2a19d435e81f30fae08440d6402b800203e4024835105a201bc20d8b0d00e601a40154049800203e4176801901ee02140528341003203dc0428049014a041c0268233068601f411281091c8e07347634085803200040c18019020e013411981db068601f41128e47009101f600084b701f101ce00083dd00de113c20c822f086501be000835100be0f7440c804d0942118c163900a80d300041ee881911c63814427402b8002) (ReplayFast.packedGroup 6 0x2641e5816480270064009401780021af4012800703f201b438b80a68023000435e8675073a00cc1474001800e007c01180170042020400080108043007c147401780de077c00c8017000e0424011821d001217543da896111ee00844eb80a9014a057c4b3884512ca245448f801f03f608943c685810e92011c7dc80f7011a1e0c33e8199016a323c064807b0c26086c47780eb118a1aea011c01f00a20a3a010c019003e001c08482970f023ee4147401f8032007c01186c70116005c00382ed096e03dc0368ca1010614cc308856b12be03b200fc04d002e01bc00c80070212008403685610152023c116804301720d8200bc00b00de006411280070326005c10e81090bb620dc4b28915073a0a5c02480f7033219642848581191e18444b388450d8e007c119804112be3bfc253858f18aa30f4060401f80460a3a00bc193051e023c04586c719420eec0108007045a010c1ea80970ad5001e0a88019006a03dc01c8739003e07ec00380170cfa02f402c805b16fe19c40c280f080b701bc00c821d03260894199858f0a4e09aa003c03900a601bc00c801f006a016410e81fb0072064c07b82250666163c03f87ad000e08dc064405980a200e600f828e80070e5416580390196000c067867b089610ec09c80b700b9013600c8072809701bc1d583f4807f15fc03f8059009a082c0258c9a802b01fc01f807d011e104404e8087018a016c5d6905700d241042e1826108c20e5c0bb801480b7016c03880be81ab0b2c1ce8d34803701fc03e809d011e03142088bad003630e41cb80d5025d000e1ca82cb001a032c067867b0272000a01cc07f05960e543c340078072001a06ac1bb000d034e0d1800681a3133400340cf831a001a065c4d1000d03261798006810f021c00340c593ee001a061caf5000d028e0518006817f3c3400340bd85ae001a036c06d000d02ee0ba8006812f025c00340b986f6001a05bc379000d02ce5e7800681630afc00340ab9e86001a053c1b5000d02864f98006813f034c003409d88a6001a04dcd25000d02466848006811f0d44003408b85a2001a044c305000d021617f800680ff0b4c003407d878e001a038c1f3000d01a60f5800680c70d94003405986a6001a027c355000d010e00382d10085012e0038063170d00fe0038365048500f60038237005e01b201bc39d060d00d629381b08067001c1a882d118322b0c0c3402d800e1af433a807e8057001c16883530d9e04d46768f2b05fe07b403e8131009d00a600382d1140e1512012c0070cea43f2011c427000d008600382d1017a04b200fca0710c10046316880b00950006405862d211618b440581930a463e9c07a8001161e0684015400d9a1a001e003800d0032041c0128019001a007c0848107002207ec034821d004616040c985d517e602dc07b80770079007e0a8803c802300640118581000e003c008812301a100460088019004616040c9800707ce01a400682b3043a041c111858f022a233c49e817d0066042460985d5006a25844ad866d005222c442380b700b2310411982b7075a073c224801f0c8a067444188850a6e008424e84f709f21c34792401f8032042408380690b1e045448788cf004616040c9800707ce003410e8225098600b400f403382a2004600c800707ce01a400682b3043a041c01b80a515e2258445882e90152003400c821d000e0f9c0838069014a2bc44b0891f0e0e004401985270aee266201ec019006e004401180530b01008e14d8019000e008c0918033188208cc01e80fd0b1d00ce00380110622281c81640238536008c6208032807b001c00c83e7001a08740838069022a288a019c01900d2003400387ab03b1008e003801907ce01a400682b3043a041c0088037014a149c2bb843f0e0e0a2457885b300660d2c4e7823312c2259c0ea8c9b0152060448f88b1108a0a2c07b8687021636d479e847d004615642c185c907b218741568f24801b006401e800d013e31041198071007d00f60088527001a027c00c822d1ce200fc119400d8032001c006803d083e02240458109020e01a43d6858f0762130c0c985d50f76258445882e9016e0212045c1510113003400c8007007a0044034841f0f5a163c1f38107014a274c119841f0ef6248201ec00d0326001c00c810700d2089401b85cf098636744b088f7007a0424722808580ee03da01ec151006d0036006828f027a0a3c0068007003216041f3810700d20044052838d0aee149c21f8707069622f464d832b010a163c01382330622076c66885b312362c0c1d1892b12c61ed42e4803d049a3982042c0a507ce01a4114902d046500360038019020e01a4112800d051e02142c78fb501ee05440848b9f11ee25842618244810b0a3c1128069076205440848f3900e203da03cc41f0efa314203bc6c102223afc2c38c490e8626ec84140718d82130202bc5d518221ed201fce1d0722041a003c007013e00fc00c821d020e0cf419f84ea807f0064003803f013d011612b8592800f011433a8fb9000d012e291815d0356012c0bd8e7c80a30ce426f400782f2001a00dc4250035013616c834b01de10941038532809718bc6934007808a00641478069020e1604112804d0b9e1854003821d056631846398b3512b622242d48143188202441194007803208942c0804d0c2a)) (q (ReplayFast.packedGroup 5 0x40e41b68141011e025a009c0030016039403787ad0186105c08e87fb0c22015a008c0030032001c037800b014a0044029847d044a173c6ed400d8032039439680a5001a258448f80130d0e11f400840138002000c53e83108023000c000805314fa034a006c019000e01bc0058003014a3d3c02982248017064c00140098fb2000e147806f01ca000400380190b021eac0458003188208cc0058009043a00340848fd912c6250443a8123020500360a88002801300040058003002a0022005c0030cea03540044003800203940378019001216043d5800d043a000c00880ab07de002c0848fd912b62d7c0c087dd0c2a00fc112400b8032003410e80030022002c00440118032000403781df000e02942c087ab04660c4415b910d0b42362449e83ff08020ef41df892d0fce3e12005c0b301560044784840e80070064004800302120b2c006821d073a002c119801107aa14b2005c001000e01bc00c80a50b021eac886893d172a002c77a8224801b0024006802700350036000808f0012018410a8411013a01f4013808b00060b2c01d8d41039609d461c813900d638cc7bc80888013006403780070b02163c00b8c4104660034047804f043a03dc1fb83ab1d920022006c0170cea004c04c801d001a085404f80a0803b149c04d4017800e01bc00080190026163c2c087ab014a005c10e83f7124e0eac4b1895b012624c4423825704a6012c0e440178032077c00080e500de001c2c78013014a02642c087ab011e010c01484ed021217547ec896312b624c40b586eb1f0a187c30a825504a612c43f38531045a0ed447883110a2235fa009c00701ca01bc00c80010b1e022c2c087ab002631041198017043a335409182b0802f004c0a8808f073a010c1ea856b01d20284089401381ca01bc00080070032163c2c087ab014a004c1ce8017043a0fdc49383ab12c6256c58d894116be211c2578389221a316408e82330c220b343bd902c802f006408480190002077c003806f073a023c02183d50ad603a407b85630ada02942c087ab001608b411283110d723bd42ed8cdd04d9004e037800700320004052858f0b021eac009821d124e258c4a0910d005608ca009c08f00860f54694401180320b14055400d8a660032004c019000e1de410e40078fc6000600e800719260002003c06f0032000435e8007002208740048109044a176c3da8965122a070c2c0867522720a3c260803701ee18546474011803a000433a8fb9003201bc2c08007021208942ed8001005a1af40518011012a185400b80130ac2091402b90430152258408e890f11ee194c29e818b08fa03446818f950e32) (q (ReplayFast.packedGroup 4 0x3405280110212175441b8bf11bb625844b184cb0906247c4a089311fba33bc5928f85051a09a400481b709660dfc007825903f6228403384d7000a036408f80af10bd0026037800b000e039400481df0032029400881090baa20dc4b0891f1fba00344b1894119de09a44988b25051a376c2418bf10996259c4ad858f02d613c412b80150a22031c47681730c79005603781df000e002c30b86b88023000c3f587450021003600080190e5a003409180138006000418886b1034a270461f807519c615ac05e85c30fe61fec02f844d08a20212006c00b00de00640008003001a04242ea883712c222ec396801503f6005c2c787ad0c82004c02f862d01c6300479f87fb04fa035c35783ef03fe0c3200bc00700320394037800b03be1cb40068109014a175441b8961123e00540fd8ddb090632dc4ad88470e661cc400b821d009622041f8855b0252011415c40178032000c00b80790449005e005806f000e00640068109014a175441b8961123e3f740e688f70e5a005c07b806d13ae02d405480ad019a08cc03180b118f5005e003801900060394037800b03be003408480a50baa20dc4b0891f1bb6120c7ee8cb712b622244b38733005e161c11980df03a21c0c01880570ad2019406b863c802b0004001808b01f601542628247079a) (ReplayFast.packedGroup 2 0x640058003000e01bc0008151021217543608675023601dc75f80bb0e8a1aac69b847d0122086461b400180020064001800b00de001c00680a5000a1ac409183111382004c11b8209007a1d0c3a281091376326c2ea856b106e34dc64a896308fa180449884af1f090016072806f000e000c00c81df0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476231 : (runProg 6 (evenMask 217) (s2476231,get4 s2476231 0) p2476231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h58 h59 h64 h100 h107 h115 h122
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u99 := (R u115 (R u107 (R u100 Z1780 100) 107) 115)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476231 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3293,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,Z3993,Z903,Z903⟩,Z1544,Z2372⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3458,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),Z4081,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1699,Z2553⟩,⟨⟨Z555,Z3735,Z555,Z555⟩,(R Z1319 u122 122),(R u71 Z1999 71),(R u53 Z2760 53)⟩,⟨⟨(R u71 Z726 71),Z3904,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1430,(R u107 Z2255 107),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3309,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z962,Z4015,Z962,Z962⟩,Z1570,(R Z2407 u43 43)⟩,⟨⟨(R u65 Z408 65),Z3524,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1153 71),Z4115,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1839 100),(R u115 Z2624 115)⟩,⟨⟨Z586,Z3780,Z586,Z586⟩,(R Z1372 u123 123),Z2051,Z2797⟩,⟨⟨Z772,Z3932,Z772,Z772⟩,Z1480,Z2278,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z188,Z3335,Z188,Z188⟩,⟨Z998,Z4035,Z998,Z998⟩,Z1601,(R u107 Z2427 107)⟩,⟨⟨Z453,Z3593,Z453,Z453⟩,⟨Z1194,Z4146,Z1194,Z1194⟩,(R (R Z1902 u69 69) u117 117),(R u115 (R u100 Z2676 100) 115)⟩,⟨⟨(R u6 Z635 6),Z3829,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1388,(R (R Z2141 u41 41) u58 58),Z2841⟩,⟨⟨(R u65 Z828 65),Z3951,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,Z2325,Z3192⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3388,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4059,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1634,Z2469⟩,⟨⟨Z503,Z3663,Z503,Z503⟩,(R u121 Z1261 121),(R u70 Z1946 70),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z677 70),Z3876,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1410,(R u107 Z2209 107),Z2887⟩,⟨⟨Z868,Z3975,Z868,Z868⟩,Z1523,Z2345,Z3240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3297,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u115 Z928 115),Z3999,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1550,Z2378⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3481,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,Z4087,Z1105,Z1105⟩,(R Z1716 u36 36),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z564,Z3754,Z564,Z564⟩,Z1339,Z2011,Z2765⟩,⟨⟨(R u71 Z732 71),Z3910,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u25 25) u61 61),(R u107 Z2259 107),(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3314,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z970,Z4019,Z970,Z970⟩,Z1575,Z2412⟩,⟨⟨Z421,Z3546,Z421,Z421⟩,⟨Z1163,Z4121,Z1163,Z1163⟩,(R u100 (R Z1849 u99 99) 100),(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z599,Z3795,Z599,Z599⟩,Z1376,(R u121 Z2096 121),(R Z2803 u117 117)⟩,⟨⟨Z784,Z3937,Z784,Z784⟩,Z1484,(R (R Z2299 u41 41) u61 61),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3351,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4041,Z1002,Z1002⟩,(R Z1613 u64 64),Z2444⟩,⟨⟨Z463,Z3610,Z463,Z463⟩,⟨Z1207,Z4152,Z1207,Z1207⟩,(R u6 Z1914 6),(R u115 Z2680 115)⟩,⟨⟨(R u6 Z650 6),Z3854,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1392,Z2154,Z2859⟩,⟨⟨(R u65 Z837 65),Z3957,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1509,Z2329,Z3199⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3410,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4063,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1638,Z2482⟩,⟨⟨(R u107 Z510 107),Z3674,(R u107 Z510 107),(R u107 Z510 107)⟩,(R (R Z1292 u25 25) u58 58),(R u70 Z1951 70),(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩,⟨⟨(R u7 Z688 7),Z3880,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1414,(R (R u107 (R Z2221 u99 99) 107) u123 123),Z2899⟩,⟨⟨Z878,Z3979,Z878,Z878⟩,Z1531,Z2358,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3301,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z4007,Z935,Z935⟩,Z1561,Z2382⟩,⟨⟨(R u1 Z373 1),Z3505,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z4093,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1727,Z2577⟩,⟨⟨Z574,Z3760,Z574,Z574⟩,Z1354,(R Z2033 u36 36),Z2771⟩,⟨⟨Z749,Z3917,Z749,Z749⟩,Z1458,(R u100 Z2263 100),(R u59 Z3060 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z4025,Z977,Z977⟩,Z1581,Z2416⟩,⟨⟨Z431,Z3566,Z431,Z431⟩,⟨Z1174,Z4136,Z1174,Z1174⟩,(R u53 Z1860 53),Z2647⟩,⟨⟨Z616,Z3806,Z616,Z616⟩,Z1380,(R u121 (R u107 Z2104 107) 121),(R u53 Z2809 53)⟩,⟨⟨Z790,Z3943,Z790,Z790⟩,Z1488,Z2303,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3375,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u53 Z1011 53),Z4047,(R u53 Z1011 53),(R u53 Z1011 53)⟩,Z1620,(R Z2456 u64 64)⟩,⟨⟨Z471,Z3616,Z471,Z471⟩,⟨(R u121 Z1246 121),Z4165,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1924 6),Z2684⟩,⟨⟨(R u70 Z661 70),Z3862,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1402,(R Z2164 u122 122),Z2875⟩,⟨⟨Z849,Z3963,Z849,Z849⟩,Z1513,Z2333,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3433,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z4069,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1673 65),Z2486⟩,⟨⟨Z521,Z3696,Z521,Z521⟩,Z1300,(R u7 Z1967 7),(R (R u53 (R Z2726 u49 49) 53) u61 61)⟩,⟨⟨(R u7 Z703 7),Z3884,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1418,Z2236,Z2907⟩,⟨⟨Z886,Z3983,Z886,Z886⟩,Z1535,Z2362,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3305,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z4011,Z945,Z945⟩,Z1565,Z2390⟩,⟨⟨(R u65 Z399 65),Z3514,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),Z4099,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1736,(R Z2589 u122 122)⟩,⟨⟨Z578,Z3764,Z578,Z578⟩,Z1362,(R u100 Z2043 100),Z2792⟩,⟨⟨Z758,Z3924,Z758,Z758⟩,Z1476,(R u100 Z2267 100),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z141,Z3325,Z141,Z141⟩,⟨Z985,Z4031,Z985,Z985⟩,Z1585,(R u107 Z2421 107)⟩,⟨⟨Z440,Z3574,Z440,Z440⟩,⟨Z1186,Z4140,Z1186,Z1186⟩,Z1880,Z2665⟩,⟨⟨Z625,Z3823,Z625,Z625⟩,Z1384,Z2117,(R u115 Z2837 115)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3947,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1493,Z2317,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3382,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4052,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,(R Z2461 u64 64)⟩,⟨⟨Z486,Z3632,Z486,Z486⟩,(R u121 Z1255 121),(R u70 Z1938 70),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z670 70),Z3868,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1406,(R Z2169 u122 122),Z2882⟩,⟨⟨Z858,Z3971,Z858,Z858⟩,Z1518,Z2340,Z3211⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3443,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4075,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1685 65),(R u121 Z2523 121)⟩,⟨⟨Z549,Z3712,Z549,Z549⟩,Z1312,(R u7 Z1978 7),(R u53 Z2756 53)⟩,⟨⟨(R u71 Z717 71),Z3898,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1422,(R u107 (R u100 Z2251 100) 107),Z2911⟩,⟨⟨Z895,Z3987,Z895,Z895⟩,Z1539,Z2367,(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3294,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,Z3994,Z909,Z909⟩,Z1545,Z2374⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3469,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z4082,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,Z2557⟩,⟨⟨Z556,Z3737,Z556,Z556⟩,(R Z1320 u122 122),(R u71 Z2000 71),(R u53 Z2761 53)⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1431,(R u107 Z2256 107),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3310,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z963,Z4016,Z963,Z963⟩,Z1571,(R u107 Z2409 107)⟩,⟨⟨(R u65 Z411 65),Z3530,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1155 71),Z4116,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 (R Z1846 u99 99) 100),(R u115 Z2627 115)⟩,⟨⟨Z587,Z3782,Z587,Z587⟩,(R Z1373 u123 123),(R u100 Z2054 100),(R Z2800 u117 117)⟩,⟨⟨Z775,Z3933,Z775,Z775⟩,Z1481,Z2285,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3337,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z4037,Z999,Z999⟩,(R Z1609 u64 64),Z2432⟩,⟨⟨Z457,Z3595,Z457,Z457⟩,⟨Z1198,Z4149,Z1198,Z1198⟩,(R (R Z1904 u69 69) u117 117),(R u115 Z2677 115)⟩,⟨⟨(R u6 Z638 6),Z3830,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R (R Z2142 u41 41) u58 58),(R u115 Z2849 115)⟩,⟨⟨(R u65 Z830 65),Z3952,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2326,Z3193⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3390,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z4060,Z1057,Z1057⟩,Z1635,Z2470⟩,⟨⟨(R u107 Z504 107),Z3668,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1263,(R u70 Z1947 70),(R u53 Z2703 53)⟩,⟨⟨(R u70 Z679 70),Z3877,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1411,(R (R u107 (R Z2217 u99 99) 107) u123 123),Z2893⟩,⟨⟨Z873,Z3976,Z873,Z873⟩,Z1525,Z2348,Z3241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3298,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z4000,Z929,Z929⟩,Z1555,Z2379⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3491,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z4088,Z1110,Z1110⟩,(R u100 Z1721 100),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z565,Z3756,Z565,Z565⟩,(R u59 Z1340 59),Z2013,Z2766⟩,⟨⟨Z739,Z3911,Z739,Z739⟩,(R Z1452 u61 61),(R u100 Z2260 100),(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3315,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z973,Z4021,Z973,Z973⟩,Z1576,(R u107 Z2413 107)⟩,⟨⟨Z424,Z3550,Z424,Z424⟩,⟨Z1168,Z4122,Z1168,Z1168⟩,(R u100 (R Z1850 u99 99) 100),(R (R u115 (R Z2644 u99 99) 115) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3801,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,(R u121 Z2098 121),(R Z2804 u117 117)⟩,⟨⟨Z786,Z3938,Z786,Z786⟩,Z1485,(R Z2300 u61 61),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3352,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4044,Z1003,Z1003⟩,Z1614,Z2446⟩,⟨⟨Z466,Z3611,Z466,Z466⟩,⟨Z1210,Z4162,Z1210,Z1210⟩,(R u6 Z1918 6),(R u115 (R u100 Z2681 100) 115)⟩,⟨⟨(R u6 Z651 6),Z3859,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1393,Z2156,Z2863⟩,⟨⟨Z840,Z3958,Z840,Z840⟩,Z1510,Z2330,Z3200⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3422,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4064,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1639,Z2483⟩,⟨⟨(R u107 Z513 107),Z3677,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R Z1293 u25 25) u58 58),Z1952,(R (R u53 (R Z2722 u49 49) 53) u61 61)⟩,⟨⟨(R u7 Z691 7),Z3881,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R (R u107 (R Z2222 u99 99) 107) u123 123),Z2903⟩,⟨⟨Z880,Z3980,Z880,Z880⟩,Z1532,Z2359,Z3251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u115 Z937 115),Z4008,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1562,Z2384⟩,⟨⟨(R u1 Z379 1),Z3509,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4094,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1730 100),Z2583⟩,⟨⟨Z575,Z3761,Z575,Z575⟩,Z1356,(R Z2034 u36 36),Z2779⟩,⟨⟨Z751,Z3918,Z751,Z751⟩,Z1462,(R u100 Z2264 100),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,Z4028,Z978,Z978⟩,Z1582,Z2418⟩,⟨⟨Z433,Z3568,Z433,Z433⟩,⟨Z1176,Z4137,Z1176,Z1176⟩,(R u53 Z1866 53),Z2658⟩,⟨⟨Z618,Z3808,Z618,Z618⟩,Z1381,(R u121 (R u107 Z2106 107) 121),(R u53 Z2810 53)⟩,⟨⟨Z792,Z3944,Z792,Z792⟩,Z1490,Z2305,Z3158⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3376,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u53 Z1013 53),Z4048,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1623,(R Z2458 u64 64)⟩,⟨⟨Z472,Z3617,Z472,Z472⟩,⟨(R u121 Z1249 121),Z4166,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1925 6),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z664 70),Z3863,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,(R Z2166 u122 122),Z2878⟩,⟨⟨Z850,Z3964,Z850,Z850⟩,Z1514,Z2334,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3434,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1079,Z4070,Z1079,Z1079⟩,(R u65 Z1675 65),Z2487⟩,⟨⟨Z527,Z3707,Z527,Z527⟩,Z1306,(R u7 Z1968 7),Z2753⟩,⟨⟨(R u7 Z704 7),Z3885,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1419,Z2239,Z2908⟩,⟨⟨Z889,Z3984,Z889,Z889⟩,Z1536,Z2363,(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3306,Z35,Z35⟩,⟨Z951,Z4012,Z951,Z951⟩,Z1566,Z2392⟩,⟨⟨(R u65 Z402 65),Z3515,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1148 71),Z4100,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1744,(R Z2591 u122 122)⟩,⟨⟨Z579,Z3775,Z579,Z579⟩,Z1365,Z2045,Z2793⟩,⟨⟨Z760,Z3925,Z760,Z760⟩,Z1477,Z2268,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3328,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z990,Z4032,Z990,Z990⟩,Z1586,Z2422⟩,⟨⟨Z448,Z3575,Z448,Z448⟩,⟨Z1187,Z4143,Z1187,Z1187⟩,Z1883,(R (R Z2672 u36 36) u51 51)⟩,⟨⟨(R Z627 u69 69),Z3826,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1385,Z2132,(R u115 Z2838 115)⟩,⟨⟨(R u65 Z821 65),Z3948,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1494,Z2318,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3384,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z4054,Z1032,Z1032⟩,Z1627,Z2464⟩,⟨⟨(R Z496 u43 43),Z3635,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u121 Z1257 121),(R u70 Z1940 70),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z673 70),Z3873,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1407,(R u107 Z2197 107),(R Z2883 u64 64)⟩,⟨⟨Z860,Z3972,Z860,Z860⟩,Z1519,Z2341,(R u59 Z3230 59)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3445,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4076,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1687 u99 99),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z550,Z3713,Z550,Z550⟩,Z1316,(R u71 Z1988 71),(R u53 Z2757 53)⟩,⟨⟨(R u71 Z720 71),Z3900,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1426,(R u107 Z2252 107),(R u121 Z2939 121)⟩,⟨⟨Z896,Z3988,Z896,Z896⟩,Z1540,Z2368,(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3295,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z924 u51 51),Z3997,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1547,Z2376⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3470,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),Z4083,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,Z2560⟩,⟨⟨Z561,Z3738,Z561,Z561⟩,(R Z1321 u122 122),(R u71 Z2004 71),(R u53 Z2762 53)⟩,⟨⟨(R u71 Z729 71),Z3908,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1436,(R u107 (R u100 Z2257 100) 107),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3311,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z964,Z4017,Z964,Z964⟩,Z1572,Z2410⟩,⟨⟨(R u65 Z412 65),Z3531,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1156 71),Z4119,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 (R Z1847 u99 99) 100),(R u115 Z2633 115)⟩,⟨⟨Z590,Z3783,Z590,Z590⟩,(R Z1374 u123 123),Z2061,(R Z2801 u117 117)⟩,⟨⟨Z777,Z3934,Z777,Z777⟩,Z1482,Z2291,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3339,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z4039,Z1000,Z1000⟩,(R Z1610 u64 64),Z2435⟩,⟨⟨Z459,Z3596,Z459,Z459⟩,⟨Z1200,Z4150,Z1200,Z1200⟩,(R u6 Z1909 6),(R u115 Z2678 115)⟩,⟨⟨(R u6 Z642 6),Z3831,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,(R Z2143 u58 58),(R u115 Z2850 115)⟩,⟨⟨(R u65 Z832 65),Z3953,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1506,Z2327,Z3194⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3403,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z4061,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1636,Z2473⟩,⟨⟨Z506,Z3670,Z506,Z506⟩,Z1269,(R u70 Z1949 70),(R u53 Z2704 53)⟩,⟨⟨Z682,Z3878,Z682,Z682⟩,Z1412,(R (R u107 Z2219 107) u123 123),Z2896⟩,⟨⟨Z875,Z3977,Z875,Z875⟩,Z1526,Z2356,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3299,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 Z931 115),Z4001,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1559,Z2380⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3495,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1113 7),Z4089,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1722 100),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z567,Z3758,Z567,Z567⟩,(R Z1343 u25 25),Z2019,Z2767⟩,⟨⟨Z745,Z3912,Z745,Z745⟩,(R (R Z1453 u25 25) u61 61),Z2261,(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3316,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,Z4023,Z974,Z974⟩,Z1578,(R u107 Z2414 107)⟩,⟨⟨Z425,Z3563,Z425,Z425⟩,⟨Z1170,Z4132,Z1170,Z1170⟩,(R u100 Z1851 100),(R (R u115 (R Z2645 u99 99) 115) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3803,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,(R u121 Z2100 121),Z2806⟩,⟨⟨Z787,Z3940,Z787,Z787⟩,Z1486,(R (R Z2301 u41 41) u61 61),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3372,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4045,Z1004,Z1004⟩,Z1617,Z2450⟩,⟨⟨Z468,Z3613,Z468,Z468⟩,⟨Z1212,Z4163,Z1212,Z1212⟩,(R u6 Z1921 6),(R u115 Z2682 115)⟩,⟨⟨(R u6 Z653 6),Z3860,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1394,Z2158,Z2865⟩,⟨⟨Z845,Z3961,Z845,Z845⟩,Z1511,Z2331,Z3204⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3424,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4066,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1640,Z2484⟩,⟨⟨(R u107 Z516 107),Z3690,(R u107 Z516 107),(R u107 Z516 107)⟩,(R (R Z1294 u25 25) u58 58),Z1958,(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u7 Z700 7),Z3882,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1416,Z2223,Z2904⟩,⟨⟨Z882,Z3981,Z882,Z882⟩,Z1533,Z2360,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3303,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z939 115),Z4009,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1563,Z2385⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3510,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1731 100),Z2586⟩,⟨⟨Z576,Z3762,Z576,Z576⟩,Z1359,(R u100 Z2038 100),Z2790⟩,⟨⟨Z752,Z3921,Z752,Z752⟩,Z1466,Z2265,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z4029,Z979,Z979⟩,Z1583,(R u107 Z2419 107)⟩,⟨⟨Z434,Z3569,Z434,Z434⟩,⟨Z1178,Z4138,Z1178,Z1178⟩,(R u53 Z1869 53),Z2660⟩,⟨⟨Z619,Z3809,Z619,Z619⟩,Z1382,(R u121 Z2107 121),(R u53 Z2820 53)⟩,⟨⟨(R u1 Z795 1),Z3945,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2306,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3378,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u53 Z1019 53),Z4049,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1624,(R Z2459 u64 64)⟩,⟨⟨Z473,Z3619,Z473,Z473⟩,⟨(R u121 Z1251 121),Z4167,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1926,(R u100 Z2687 100)⟩,⟨⟨(R u70 Z667 70),Z3864,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,(R Z2167 u122 122),(R Z2880 u64 64)⟩,⟨⟨Z854,Z3965,Z854,Z854⟩,Z1516,Z2335,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3437,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4073,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1676 65),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z545,Z3708,Z545,Z545⟩,Z1307,(R u7 Z1973 7),(R u53 Z2754 53)⟩,⟨⟨(R u7 Z706 7),Z3886,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1420,Z2242,Z2909⟩,⟨⟨Z892,Z3985,Z892,Z892⟩,Z1537,Z2365,(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3307,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,Z4013,Z952,Z952⟩,Z1567,Z2396⟩,⟨⟨(R u65 Z403 65),Z3517,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1150 71),Z4101,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1836 100),(R Z2592 u122 122)⟩,⟨⟨Z580,Z3776,Z580,Z580⟩,(R Z1370 u123 123),(R u100 Z2048 100),Z2794⟩,⟨⟨Z761,Z3926,Z761,Z761⟩,Z1478,(R u100 Z2269 100),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3331,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z992,Z4033,Z992,Z992⟩,Z1587,Z2424⟩,⟨⟨Z450,Z3589,Z450,Z450⟩,⟨Z1191,Z4144,Z1191,Z1191⟩,Z1889,(R u115 Z2674 115)⟩,⟨⟨(R Z628 u69 69),Z3827,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,(R (R Z2138 u41 41) u58 58),(R u115 Z2839 115)⟩,⟨⟨(R u65 Z824 65),Z3949,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,Z2323,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3385,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4055,Z1035,Z1035⟩,Z1629,Z2465⟩,⟨⟨(R Z500 u43 43),Z3641,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u121 Z1258 121),(R u70 Z1941 70),Z2691⟩,⟨⟨(R u70 Z674 70),Z3874,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1408,(R u107 Z2200 107),(R Z2884 u64 64)⟩,⟨⟨Z863,Z3973,Z863,Z863⟩,Z1520,Z2342,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z315,Z3446,Z315,Z315⟩,⟨(R u70 Z1095 70),Z4077,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z552,Z3715,Z552,Z552⟩,(R Z1317 u122 122),(R u71 Z1993 71),(R u53 Z2758 53)⟩,⟨⟨(R u71 Z721 71),Z3901,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1427,(R u107 Z2253 107),(R u121 Z2940 121)⟩,⟨⟨Z897,Z3989,Z897,Z897⟩,Z1541,Z2369,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3296,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z3998,Z926,Z926⟩,Z1549,Z2377⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3472,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),Z4086,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1715 u36 36),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z563,Z3739,Z563,Z563⟩,Z1322,(R Z2005 u99 99),Z2764⟩,⟨⟨(R u71 Z730 71),Z3909,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u25 25) u61 61),(R u107 (R u100 Z2258 100) 107),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3313,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z967,Z4018,Z967,Z967⟩,Z1573,Z2411⟩,⟨⟨Z417,Z3545,Z417,Z417⟩,⟨Z1158,Z4120,Z1158,Z1158⟩,(R u100 (R Z1848 u99 99) 100),(R (R u115 (R Z2641 u99 99) 115) u123 123)⟩,⟨⟨Z596,Z3793,Z596,Z596⟩,Z1375,(R u121 (R u107 Z2093 107) 121),(R Z2802 u117 117)⟩,⟨⟨Z781,Z3936,Z781,Z781⟩,Z1483,(R (R Z2297 u41 41) u61 61),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3341,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z4040,Z1001,Z1001⟩,(R Z1612 u64 64),Z2442⟩,⟨⟨Z460,Z3602,Z460,Z460⟩,⟨Z1204,Z4151,Z1204,Z1204⟩,(R u6 Z1912 6),(R u115 (R u100 Z2679 100) 115)⟩,⟨⟨(R u6 Z647 6),Z3832,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,Z2150,(R Z2856 u117 117)⟩,⟨⟨(R u65 Z834 65),Z3954,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1508,Z2328,Z3198⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3405,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4062,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1637,Z2475⟩,⟨⟨(R u107 Z507 107),Z3672,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1291 u25 25) u58 58),(R u70 Z1950 70),(R u53 Z2710 53)⟩,⟨⟨Z686,Z3879,Z686,Z686⟩,Z1413,(R (R u107 (R Z2220 u99 99) 107) u123 123),Z2898⟩,⟨⟨Z876,Z3978,Z876,Z876⟩,Z1528,Z2357,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3300,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u115 Z933 115),Z4002,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1560,Z2381⟩,⟨⟨Z368,Z3500,Z368,Z368⟩,⟨(R u7 Z1118 7),Z4091,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R Z2567 u58 58)⟩,⟨⟨Z569,Z3759,Z569,Z569⟩,Z1353,Z2025,Z2768⟩,⟨⟨Z746,Z3914,Z746,Z746⟩,(R (R Z1454 u25 25) u61 61),Z2262,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3317,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z4024,Z976,Z976⟩,Z1579,(R u107 Z2415 107)⟩,⟨⟨Z428,Z3564,Z428,Z428⟩,⟨Z1172,Z4133,Z1172,Z1172⟩,Z1852,(R (R u115 (R Z2646 u99 99) 115) u123 123)⟩,⟨⟨Z609,Z3805,Z609,Z609⟩,Z1379,(R u121 (R u107 Z2102 107) 121),(R u53 Z2808 53)⟩,⟨⟨Z789,Z3942,Z789,Z789⟩,Z1487,(R (R Z2302 u41 41) u61 61),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3373,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u53 Z1008 53),Z4046,(R u53 Z1008 53),(R u53 Z1008 53)⟩,Z1619,Z2453⟩,⟨⟨Z469,Z3615,Z469,Z469⟩,⟨Z1213,Z4164,Z1213,Z1213⟩,(R u6 Z1923 6),(R u115 (R u100 Z2683 100) 115)⟩,⟨⟨Z656,Z3861,Z656,Z656⟩,Z1395,Z2161,Z2866⟩,⟨⟨Z847,Z3962,Z847,Z847⟩,Z1512,Z2332,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3432,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z4068,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1647 1),Z2485⟩,⟨⟨(R u107 Z519 107),Z3691,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1295 u58 58),(R u7 Z1962 7),(R (R u53 (R Z2725 u49 49) 53) u61 61)⟩,⟨⟨(R u7 Z701 7),Z3883,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,Z2235,Z2906⟩,⟨⟨Z884,Z3982,Z884,Z884⟩,Z1534,Z2361,Z3253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3304,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u115 Z942 115),Z4010,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1564,Z2386⟩,⟨⟨(R u65 Z396 65),Z3512,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z4098,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1733 100),(R Z2588 u122 122)⟩,⟨⟨Z577,Z3763,Z577,Z577⟩,Z1360,(R u100 Z2042 100),Z2791⟩,⟨⟨Z755,Z3922,Z755,Z755⟩,Z1475,(R u100 Z2266 100),Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z4030,Z982,Z982⟩,Z1584,(R u107 Z2420 107)⟩,⟨⟨Z437,Z3570,Z437,Z437⟩,⟨Z1181,Z4139,Z1181,Z1181⟩,(R Z1874 u5 5),Z2662⟩,⟨⟨Z622,Z3817,Z622,Z622⟩,Z1383,(R u121 Z2109 121),(R u53 Z2821 53)⟩,⟨⟨(R u1 Z798 1),Z3946,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,Z2315,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3380,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u53 Z1022 53),Z4050,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1625,(R Z2460 u64 64)⟩,⟨⟨Z474,Z3620,Z474,Z474⟩,(R u121 Z1252 121),(R u70 Z1935 70),Z2688⟩,⟨⟨(R u70 Z668 70),Z3866,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,(R Z2168 u122 122),(R Z2881 u64 64)⟩,⟨⟨Z856,Z3966,Z856,Z856⟩,Z1517,Z2336,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3439,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4074,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1684 65),(R u121 Z2522 121)⟩,⟨⟨Z548,Z3710,Z548,Z548⟩,Z1309,(R u7 Z1974 7),(R u53 Z2755 53)⟩,⟨⟨(R u71 Z714 71),Z3897,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u107 Z2250 107),Z2910⟩,⟨⟨Z894,Z3986,Z894,Z894⟩,Z1538,Z2366,(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3308,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z955,Z4014,Z955,Z955⟩,Z1569,Z2398⟩,⟨⟨(R u65 Z405 65),Z3519,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4114,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1837 100),(R Z2593 u122 122)⟩,⟨⟨Z584,Z3778,Z584,Z584⟩,(R Z1371 u123 123),(R u100 Z2049 100),Z2796⟩,⟨⟨Z771,Z3931,Z771,Z771⟩,Z1479,Z2276,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3333,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z995,Z4034,Z995,Z995⟩,Z1589,(R u107 Z2425 107)⟩,⟨⟨Z451,Z3591,Z451,Z451⟩,⟨Z1193,Z4145,Z1193,Z1193⟩,(R (R Z1901 u69 69) u117 117),(R u115 Z2675 115)⟩,⟨⟨Z633,Z3828,Z633,Z633⟩,Z1387,(R (R Z2140 u41 41) u58 58),Z2840⟩,⟨⟨(R u65 Z826 65),Z3950,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1497,Z2324,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3386,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z4056,Z1041,Z1041⟩,Z1630,Z2466⟩,⟨⟨Z501,Z3661,Z501,Z501⟩,(R u121 Z1260 121),(R u70 Z1944 70),(R u100 Z2692 100)⟩,⟨⟨(R u70 Z676 70),Z3875,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1409,(R u107 Z2203 107),(R Z2885 u64 64)⟩,⟨⟨Z866,Z3974,Z866,Z866⟩,Z1522,Z2343,Z3239⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3456,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1097 70),Z4079,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1698,Z2541⟩,⟨⟨Z553,Z3733,Z553,Z553⟩,(R Z1318 u122 122),(R u71 Z1994 71),(R u53 Z2759 53)⟩,⟨⟨(R u71 Z723 71),Z3902,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u107 (R u100 Z2254 100) 107),(R u121 Z2941 121)⟩,⟨⟨Z898,Z3990,Z898,Z898⟩,Z1543,Z2371,Z3292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476231 ok2476231)
