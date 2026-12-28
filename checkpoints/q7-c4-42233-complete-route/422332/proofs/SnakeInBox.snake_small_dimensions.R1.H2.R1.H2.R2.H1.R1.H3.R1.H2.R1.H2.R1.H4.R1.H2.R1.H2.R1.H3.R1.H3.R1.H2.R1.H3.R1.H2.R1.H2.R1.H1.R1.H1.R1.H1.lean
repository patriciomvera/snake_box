import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2457642 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131956025983066) (lf 155655) (lf 155655)) (lf 7449485359) (lf 1794139) (lf 3162371)) (node (lf 1450129) (lf 136901614297257) (lf 8302034753247350751392) (lf 3359031)) (node (lf 6241394717) (lf 7121298999747529801888) (lf 62129722662989) (lf 3441021)) (node (lf 95119098552483) (lf 15906513101) (lf 2072805) (lf 139648178307096))) (node (node (node (lf 873787397950718084) (lf 138554169589866) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 68725987057693) (lf 3293453)) (node (lf 29139004497941) (lf 4362575925) (lf 1603340847750348836) (lf 3227975)) (node (lf 4228112411) (lf 11953832472922519257092) (lf 69826572574827) (lf 13422362629)) (node (lf 11745419427) (lf 14966972615) (lf 17249018041) (lf 14228553780))) (node (node (lf 1630343) (lf 8855301943827497320592) (lf 69825498701903) (lf 3162395)) (node (lf 10671546515) (lf 1564735) (lf 16175145161) (lf 3440993)) (node (lf 53330676293663) (lf 1695943) (lf 140203907735727) (lf 1736711)) (node (lf 8560118009301034123400) (lf 6107586627) (lf 1720444884563640414) (lf 131953610063926))) (node (node (lf 647199) (lf 11437512784544503578662) (lf 140202699612319) (lf 3457321)) (node (lf 1269787) (lf 106115691372703) (lf 13355938164705535475786) (lf 3285391)) (node (lf 6644080675) (lf 120410416439491) (lf 9445818464107210014928) (lf 15033573472)) (node (lf 7315267629) (lf 66526426767385) (lf 141304359002305) (lf 125357748158536)))) (node (node (node (node (lf 548883) (lf 128657893703776) (lf 548883) (lf 548883)) (lf 7449468967) (lf 12765570287955625000986) (lf 3227907)) (node (lf 1812111379) (lf 106115288604825) (lf 9445746396616225063072) (lf 3391803)) (node (lf 14832345243) (lf 9445602264933327044768) (lf 68726792429613) (lf 3359103)) (node (lf 8412526040113556504708) (lf 5436465227) (lf 1745077) (lf 109962437656616))) (node (node (node (lf 565253) (lf 139654083887216) (lf 565253) (lf 565253)) (lf 62126769446953) (lf 139103053766869) (lf 3244303)) (node (lf 117108257235091) (lf 8389107765) (lf 15637995687) (lf 3211601)) (node (lf 10805829783) (lf 125908377215173) (lf 69826572574767) (lf 15033171973)) (node (lf 1384489) (lf 62127843418185) (lf 141303956054201) (lf 128654940913716))) (node (node (lf 7379382255801213173892) (lf 450611) (lf 12913153249393756454942) (lf 3178785)) (node (lf 1253401) (lf 8523358271) (lf 15638012073) (lf 3342691)) (node (lf 87046200935750735069642768) (lf 119311039013063) (lf 140203773485231) (lf 16107044871)) (node (lf 7181000739) (lf 990910679573102740) (lf 141304358887647) (lf 109964048269376))) (node (node (lf 1433735) (lf 104465954168998) (lf 53332690051161) (lf 3260715)) (node (lf 6107127827) (lf 140200551833775) (lf 1071986469458493610) (lf 3457393)) (node (lf 6644129827) (lf 1053955576194228418) (lf 9445818464106941382832) (lf 17046839422)) (node (lf 12684992683) (lf 14564368537) (lf 141304358904033) (lf 139651399532616)))) (node (node (node (node (lf 1335429) (lf 139653010145376) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 122060556427418) (lf 3449251)) (node (lf 5570256915) (lf 7084382990303170461848) (lf 7181459523) (lf 3350935)) (node (lf 12684861589) (lf 13624713411) (lf 132507057873101) (lf 3506559)) (node (lf 30239724216359) (lf 7449862223) (lf 8523800631) (lf 128654135607336))) (node (node (lf 1613957) (lf 91882494649641645356941328) (lf 8265136760400524181660) (lf 3227925)) (node (lf 1237015) (lf 68723839311917) (lf 15570878630) (lf 3342675)) (node (lf 12819095707) (lf 1468216364241534982) (lf 16175194347) (lf 17046683653)) (node (lf 1333091880732491784) (lf 101553901283135817486237712) (lf 208915598770236) (lf 139650057355316))) (node (node (lf 1679505) (lf 1387141674136125476) (lf 17114603743) (lf 3178789)) (node (lf 10330573015638421454856) (lf 4228309039) (lf 132506789159081) (lf 3457381)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 1974385) (lf 17046757502)) (node (lf 129204361715875) (lf 14899937430) (lf 140754603065566) (lf 125357211287616))) (node (node (lf 1695919) (lf 104465886920854) (lf 12986944728738600517712) (lf 3244337)) (node (lf 120407060603027) (lf 1144019871287656606) (lf 62129722712165) (lf 3424627)) (node (lf 93469629776035) (lf 7315628109) (lf 974899) (lf 109961363914776)) (node (lf 15906250925) (lf 16711885001) (lf 141303956250849) (lf 15705210986)))) (node (node (node (node (lf 1597575) (lf 138553766936676) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 68725987057755) (lf 3178765)) (node (lf 84672462880915) (lf 4228358171) (lf 59930162520101) (lf 3473729)) (node (lf 2214846491) (lf 42336097181763) (lf 132507057823949) (lf 11274616837)) (node (lf 11342766243) (lf 16040730831) (lf 8121139288) (lf 139649252048936))) (node (node (lf 581639) (lf 132503030833321) (lf 1826911) (lf 3277079)) (node (lf 10268893331) (lf 106115557138589) (lf 16712016101) (lf 3277149)) (node (lf 14966841503) (lf 13893181639) (lf 17114734831) (lf 12214255623)) (node (lf 6789194545579406164104) (lf 132506252353737) (lf 17249050861) (lf 119858981978166))) (node (node (lf 1679533) (lf 1387141674136010772) (lf 14967070927) (lf 3211559)) (node (lf 7969822190145161576596) (lf 8523341855) (lf 59930565173291) (lf 3457387)) (node (lf 8265006124671624773776) (lf 12175328513094859710530) (lf 1657386792527724592) (lf 12215001142)) (node (lf 3288703019) (lf 1777753) (lf 140203706269886) (lf 138551351017536))) (node (node (lf 401425) (lf 106115288719529) (lf 141302345490641) (lf 3424565)) (node (lf 2214830107) (lf 1441187619047702576) (lf 59930565189677) (lf 3219847)) (node (lf 29140078370853) (lf 14832738507) (lf 2072825) (lf 125354526933016)) (node (lf 1433647) (lf 123709622493337) (lf 9482770506747171700928) (lf 17047388286))))) (node (node (node (node (node (lf 286727) (lf 136354072559706) (lf 286727) (lf 286727)) (lf 4228243499) (lf 52233044189211) (lf 3187075)) (node (lf 1712273) (lf 136901614297241) (lf 9445746397716005191840) (lf 3408183)) (node (lf 6241361941) (lf 9445602264933595545776) (lf 68727060930637) (lf 3473789)) (node (lf 125905424130211) (lf 14832738501) (lf 2072789) (lf 98967321215016))) (node (node (node (lf 73733) (lf 139653681234026) (lf 73733) (lf 73733)) (lf 62126769446959) (lf 12839366271999406604316) (lf 3326221)) (node (lf 10182728842672787832836) (lf 8389140541) (lf 15906676933) (lf 3424585)) (node (lf 6375596059) (lf 117111478853827) (lf 62129856929871) (lf 13422862408)) (node (lf 12282290339) (lf 16040714439) (lf 16712016089) (lf 119858847760436))) (node (node (lf 40134926082057) (lf 3691421747) (lf 69825498701855) (lf 3195163)) (node (lf 12282159251) (lf 4362592311) (lf 16175145129) (lf 3490145)) (node (lf 53330676293661) (lf 1646665) (lf 17114718443) (lf 1736839)) (node (lf 8560118009301034107016) (lf 6107586579) (lf 1720444884563640382) (lf 136351656640566))) (node (node (lf 647215) (lf 11437512784544503578646) (lf 17114587343) (lf 3162411)) (node (lf 50029859676187) (lf 140200686117047) (lf 131407546245323) (lf 3375473)) (node (lf 2886000675) (lf 129207314800843) (lf 9445818464107210014896) (lf 16643981329)) (node (lf 7315234853) (lf 15101272277) (lf 141304358969585) (lf 128656283091016)))) (node (node (node (node (lf 548899) (lf 131956428636256) (lf 548899) (lf 548899)) (lf 7449600047) (lf 12765570287955624935450) (lf 3293443)) (node (lf 3422724115) (lf 136902151184553) (lf 7181475939) (lf 3440955)) (node (lf 10805813397) (lf 9445602263833815416992) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 8412526040113757855876) (lf 6376005711) (lf 1135043460841767092) (lf 14228455464))) (node (node (node (lf 1122437) (lf 138555109113976) (lf 1122437) (lf 1122437)) (lf 91880723694654925561987088) (lf 121510733455517) (lf 3260687)) (node (lf 117110136283283) (lf 8389107757) (lf 16040648871) (lf 3342673)) (node (lf 12819112095) (lf 125908377247941) (lf 69826438324303) (lf 15033475168)) (node (lf 26940786663461) (lf 62128917192781) (lf 1153058409375531192) (lf 131953475846196))) (node (node (lf 7379454313395251101828) (lf 3691405347) (lf 15101321435) (lf 3211553)) (node (lf 18143619768341) (lf 69823350956087) (lf 132506789388489) (lf 3375461)) (node (lf 106113677910169) (lf 8560262142083443769540) (lf 17114718415) (lf 16643981319)) (node (lf 10994736874783114616866) (lf 14967054535) (lf 141304358887615) (lf 14228652096))) (node (node (lf 1695879) (lf 104465954168982) (lf 53332690051105) (lf 3309867)) (node (lf 10404368998033204142098) (lf 140200551833759) (lf 129758144315562) (lf 3482023)) (node (lf 11208532131) (lf 1053962173398221003) (lf 9445818463007429755056) (lf 92369177608216)) (node (lf 15906218155) (lf 15101272265) (lf 141304358904001) (lf 14631469146)))) (node (node (node (node (lf 1597573) (lf 128658162139236) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 120960977551514) (lf 3482023)) (node (lf 10134659219) (lf 9150449853405433594024) (lf 7181459491) (lf 3375425)) (node (lf 14832345237) (lf 13624729795) (lf 132507057873069) (lf 3539327)) (node (lf 10846892702916925472774) (lf 14027448523) (lf 2039929) (lf 131952670539816))) (node (node (lf 73735) (lf 106114751783081) (lf 9298167940976811278492) (lf 3277077)) (node (lf 10256524826167014998022) (lf 68723570810925) (lf 130857454583974) (lf 3359067)) (node (lf 14966579355) (lf 13490512067) (lf 140203907735787) (lf 17046741118)) (node (lf 97318121824421) (lf 132505178595529) (lf 208915598639164) (lf 105565330604086))) (node (node (lf 1286277) (lf 1387141674136125460) (lf 15101321375) (lf 3227941)) (node (lf 10330573015638421438472) (lf 4228309023) (lf 136904835670185) (lf 3539301)) (node (lf 123708011454621) (lf 8560262142083443753096) (lf 62129856716849) (lf 10201735192)) (node (lf 95669055742114) (lf 14497136790) (lf 140754603065534) (lf 128655746220096))) (node (node (lf 927837191354318982) (lf 106115288719541) (lf 12986944728738600452128) (lf 3309873)) (node (lf 120407194820755) (lf 1144019871287591070) (lf 68727060930667) (lf 3252619)) (node (lf 1351717) (lf 100344827939109294114947140) (lf 811091) (lf 14228324376)) (node (lf 12684992677) (lf 14564270233) (lf 141303956250817) (lf 16107864176)))) (node (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 68725718605901) (lf 3195149)) (node (lf 1220629) (lf 1414164371881738282) (lf 1603340847750594628) (lf 3522881)) (node (lf 4228128799) (lf 55530236715075) (lf 132507057823917) (lf 12214255621)) (node (lf 100617059377319) (lf 13893198023) (lf 8121139288) (lf 100067638165556))) (node (node (lf 1122439) (lf 132504104607917) (lf 53332690034767) (lf 3408153)) (node (lf 100615985504407) (lf 1135012671898681516) (lf 15638241481) (lf 3277151)) (node (lf 8191210140627843104918) (lf 1646791) (lf 16175194319) (lf 12214919222)) (node (lf 8560118009301034123428) (lf 8265082710607389065360) (lf 17249050845) (lf 123157516910646))) (node (node (lf 918828892453732484) (lf 12416622757) (lf 17114587355) (lf 3227943)) (node (lf 7969822186296669536392) (lf 69823216672799) (lf 61030076801099) (lf 3309933)) (node (lf 1335331) (lf 120410416455883) (lf 141303419363505) (lf 13422960712)) (node (lf 3020251173) (lf 66526963769417) (lf 141304359002361) (lf 139650862661696))) (node (node (lf 663569) (lf 106115288719513) (lf 141302345474209) (lf 3473717)) (node (lf 1946378261) (lf 1441187619047702560) (lf 68726792478797) (lf 3375485)) (node (lf 55528894308389) (lf 15906480331) (lf 2040037) (lf 128653061865496)) (node (lf 3288719403) (lf 136904298930377) (lf 9482770506747171569856) (lf 123159932829786))))) (node (node (node (node (node (lf 548871) (lf 139652607492186) (lf 548871) (lf 548871)) (lf 7449468971) (lf 51133398278171) (lf 3195139)) (node (lf 1204243) (lf 136902151184565) (lf 9445746397716005126304) (lf 3424567)) (node (lf 10805813403) (lf 9445602264933595545760) (lf 68727060930605) (lf 3506557)) (node (lf 125906229436579) (lf 15906611405) (lf 1876181) (lf 100066832859176))) (node (node (node (lf 172037) (lf 136355548954736) (lf 172037) (lf 172037)) (lf 35737416605737) (lf 123709890978005) (lf 3162383)) (node (lf 86321931657363) (lf 4094074925) (lf 1062977070777794724) (lf 3162443)) (node (lf 6375596055) (lf 117111747322053) (lf 62129856929839) (lf 1736709)) (node (lf 12282355879) (lf 16040845519) (lf 16711884985) (lf 123157382692916))) (node (node (lf 110512261243017) (lf 434227) (lf 69825364451407) (lf 3244315)) (node (lf 12282224791) (lf 4362592303) (lf 16712016073) (lf 3514795)) (node (lf 53330676293657) (lf 12101460473106039095304) (lf 16040943823) (lf 15033171975)) (node (lf 1400875) (lf 1522266157645053970) (lf 1720444884563509310) (lf 138550679928886))) (node (node (lf 9961593105864873607174) (lf 11437512780695877238806) (lf 17114587295) (lf 3195179)) (node (lf 6107144219) (lf 140200686117039) (lf 130857723322570) (lf 3408241)) (node (lf 3422871587) (lf 129207314768067) (lf 8892402629997261095088) (lf 16644186232)) (node (lf 11879686315) (lf 14564368585) (lf 141304358969569) (lf 136352864600136)))) (node (node (node (node (lf 9518817198302440767492) (lf 136354475212896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702699) (lf 122060556427466) (lf 3326211)) (node (lf 5570207763) (lf 136902151184537) (lf 6778806339) (lf 3522875)) (node (lf 12684894365) (lf 4765294659) (lf 132507057873125) (lf 3408255)) (node (lf 1368103) (lf 7449747535) (lf 8523817079) (lf 119858042454056))) (node (node (node (lf 1220741) (lf 139654620758136) (lf 1220741) (lf 1220741)) (lf 91882494582086001678942224) (lf 123709890928845) (lf 3293455)) (node (lf 6641530511650192507012) (lf 35738221977645) (lf 15973810374) (lf 3227987)) (node (lf 14966595743) (lf 8412634141899923931268) (lf 69826438324271) (lf 16643981317)) (node (lf 1333091880732508196) (lf 62128917192777) (lf 2072701) (lf 136351522422836))) (node (node (lf 9887797121271134814212) (lf 1482805) (lf 123710025195727) (lf 3277089)) (node (lf 10330573015638421454868) (lf 69823350956079) (lf 128108474212521) (lf 3391845)) (node (lf 123705863954585) (lf 7969930299079227113608) (lf 17114718383) (lf 16644104312)) (node (lf 129204361732267) (lf 14966907031) (lf 141304358756543) (lf 119859653066816))) (node (node (lf 1433759) (lf 101167352037526) (lf 53332555800657) (lf 3178801)) (node (lf 87421711769747) (lf 864796144030826654) (lf 130857655943338) (lf 3359091)) (node (lf 11476967587) (lf 5436448843) (lf 974947) (lf 98966247473176)) (node (lf 11879686309) (lf 16711950553) (lf 141304358772929) (lf 15034122336)))) (node (node (node (node (lf 1204359) (lf 131956697071716) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 122060489179290) (lf 3547567)) (node (lf 10403094675) (lf 9150418326558640242840) (lf 13060772240729089523746) (lf 3408193)) (node (lf 14832607389) (lf 111063963566275) (lf 139104127639757) (lf 10200743941)) (node (lf 10846928735012479320070) (lf 14027448519) (lf 8121139288) (lf 136350717116456))) (node (node (lf 188423) (lf 132503030849705) (lf 9298154428528259072156) (lf 3211543)) (node (lf 10256632915856606773254) (lf 68723570810909) (lf 15973531814) (lf 3391835)) (node (lf 12819095703) (lf 13490512067) (lf 132507192090831) (lf 10201653272)) (node (lf 97318121824393) (lf 132506252353743) (lf 1711436585126035516) (lf 109963377180726))) (node (node (lf 1417373) (lf 1387137825643986964) (lf 140202833862863) (lf 3309861)) (node (lf 6789122479188201341064) (lf 8523341879) (lf 9150666052578913616040) (lf 3359083)) (node (lf 123708011454617) (lf 1663051) (lf 1657386792662171728) (lf 11274616849)) (node (lf 128654538801323) (lf 122060287819926) (lf 140754602934462) (lf 131954281152576))) (node (node (lf 139273) (lf 101717107974313) (lf 12986944728738332016672) (lf 3375413)) (node (lf 86871888846994) (lf 1144019320927797406) (lf 62129722712141) (lf 3449251)) (node (lf 29139809902627) (lf 14027432139) (lf 811059) (lf 119856968712216)) (node (lf 15906218149) (lf 16711884953) (lf 141303956119745) (lf 16644735096)))) (node (node (node (node (lf 1597587) (lf 131957099724906) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 68725718605853) (lf 3244301)) (node (lf 29138736029715) (lf 1414164371881738266) (lf 1603340847750594596) (lf 3547567)) (node (lf 6375612447) (lf 55530505150531) (lf 9298240007367613317292) (lf 12214902838)) (node (lf 11745435815) (lf 14966972619) (lf 991320) (lf 105565196386356))) (node (node (lf 1237127) (lf 132504104607913) (lf 69825498701915) (lf 3424537)) (node (lf 10671562903) (lf 1135012671898681500) (lf 15638241449) (lf 3318163)) (node (lf 1318945) (lf 13893165251) (lf 16175194287) (lf 12885426183)) (node (lf 8560081976655523119240) (lf 8855378520966094717072) (lf 2089087) (lf 125356540198966))) (node (node (lf 253959) (lf 1499191) (lf 14967070879) (lf 3326247)) (node (lf 7969822190145161576584) (lf 96114251527134608588390430) (lf 61030076801067) (lf 3342701)) (node (lf 2617548835) (lf 120410282221763) (lf 141303419347177) (lf 1736721)) (node (lf 7315234859) (lf 53332287234073) (lf 141304359002353) (lf 14228717640))) (node (node (lf 1187977) (lf 136902151184567) (lf 123709622460577) (lf 3506485)) (node (lf 6241361947) (lf 11806208975238779502624) (lf 68726792478765) (lf 3391869)) (node (lf 55528894341157) (lf 14027432133) (lf 2040021) (lf 131951596797976)) (node (lf 3288719399) (lf 123709622395033) (lf 9482770506746634698944) (lf 125358956118106))))) (node (node (node (node (node (lf 286739) (lf 125359358771296) (lf 286739) (lf 286739)) (lf 4228243495) (lf 12765570287955625001034) (lf 3219847)) (node (lf 1543675923) (lf 136901614280857) (lf 9445746397715736690848) (lf 3359035)) (node (lf 10537361557) (lf 9445602264933595480224) (lf 68726792429645) (lf 3539325)) (node (lf 6641602578041397330052) (lf 1695823) (lf 1876149) (lf 105564391079976))) (node (node (node (lf 303109) (lf 138554572243056) (lf 303109) (lf 303109)) (lf 62126769446957) (lf 121510733455565) (lf 3211535)) (node (lf 99516071190675) (lf 4094074909) (lf 16040927431) (lf 3457357)) (node (lf 6375858207) (lf 125907840344261) (lf 69826572574799) (lf 1736837)) (node (lf 6715398561535624495238) (lf 62128917192783) (lf 141303956185305) (lf 125356405981236))) (node (node (lf 6198790635083801870468) (lf 3557187603) (lf 69825364451359) (lf 3277083)) (node (lf 6715326495144419672198) (lf 4362592287) (lf 16712016041) (lf 3195235)) (node (lf 87045020344130017658339344) (lf 12101460473106039078920) (lf 16040943791) (lf 15033491552)) (node (lf 7181033515) (lf 14832836821) (lf 1720444884026638398) (lf 139650191573046))) (node (node (lf 1302663) (lf 105015642742935) (lf 1843297) (lf 3244331)) (node (lf 6107160603) (lf 140200686117023) (lf 130857723322538) (lf 3441009)) (node (lf 6644097059) (lf 981897982156300482) (lf 9445818464107209818288) (lf 17046683665)) (node (lf 11611234469) (lf 16711885013) (lf 141304358969537) (lf 138551887888456)))) (node (node (node (node (lf 1204357) (lf 138553498501216) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 999920078253801626) (lf 3416479)) (node (lf 1812127763) (lf 136901614182553) (lf 6778806307) (lf 3309887)) (node (lf 14832378013) (lf 5570601027) (lf 139104396091627) (lf 3441023)) (node (lf 30239321546787) (lf 7449731147) (lf 8121147447) (lf 123156577386536))) (node (node (node (lf 1351813) (lf 139654889193596) (lf 1351813) (lf 1351813)) (lf 91882494649641645491191824) (lf 123709890928797) (lf 3178773)) (node (lf 7822230220957885309060) (lf 68723839311925) (lf 15973810342) (lf 3277139)) (node (lf 10671579287) (lf 8412670172895966150788) (lf 13503584176538449985582) (lf 16644087928)) (node (lf 1333088032240467976) (lf 101553310987325458780586000) (lf 208915598770268) (lf 138550545711156))) (node (node (lf 1286289) (lf 33538661834789) (lf 15101321423) (lf 3293473)) (node (lf 10330573011789929414664) (lf 69823350956063) (lf 136905372803241) (lf 3424613)) (node (lf 123708011454623) (lf 8560262138234951729288) (lf 9372026984762365821102) (lf 17046683655)) (node (lf 129204227498147) (lf 14899937478) (lf 140203773386943) (lf 123158187999296))) (node (node (lf 1695903) (lf 855785096552431766) (lf 53332287299617) (lf 3211569)) (node (lf 120407194837147) (lf 1144019871287656622) (lf 1941613) (lf 3391859)) (node (lf 11476983971) (lf 6241755205) (lf 974931) (lf 100065759117336)) (node (lf 12685025453) (lf 15101272217) (lf 141304224751841) (lf 15302557796)))) (node (node (node (node (lf 1335431) (lf 136354743648356) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 1810525) (lf 3383707)) (node (lf 10403111059) (lf 9150449853405299277976) (lf 1876069) (lf 3440961)) (node (lf 1302559) (lf 1613893) (lf 139104127639725) (lf 10201636888)) (node (lf 100616656707747) (lf 14966989007) (lf 991350) (lf 138549740404776))) (node (node (lf 319495) (lf 132504104607919) (lf 9298167940976408625308) (lf 3227927)) (node (lf 100615582834835) (lf 106115557138605) (lf 16175145189) (lf 3440987)) (node (lf 14966579351) (lf 13893181639) (lf 132507192090799) (lf 11274616839)) (node (lf 101716705222821) (lf 132506252353741) (lf 1711436585126035516) (lf 14228570166))) (node (node (lf 1679517) (lf 11363464594523139899412) (lf 140202833862815) (lf 3162407)) (node (lf 7969714099905612644488) (lf 8523341871) (lf 1925227) (lf 3391851)) (node (lf 8264866511433774596240) (lf 58829979639883) (lf 1657386792662171696) (lf 12214255633)) (node (lf 1417261) (lf 14899789974) (lf 1153061708313116862) (lf 136352327729216))) (node (node (lf 270353) (lf 101717107974297) (lf 12986944727638820388896) (lf 3391797)) (node (lf 119857371906203) (lf 1581121) (lf 68726792478821) (lf 3187075)) (node (lf 55528894275619) (lf 13758980293) (lf 1666396739890462770) (lf 123155503644696)) (node (lf 15906349229) (lf 123709622493385) (lf 141303419248833) (lf 16913170556)))) (node (node (node (node (lf 1597603) (lf 136355146301546) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 68725987057741) (lf 3260685)) (node (lf 29139004465171) (lf 1414163271698956314) (lf 1603336999258325028) (lf 3178821)) (node (lf 2080595991) (lf 55530505183301) (lf 1957999) (lf 12885426181)) (node (lf 12282306727) (lf 16040714443) (lf 17249018073) (lf 109963242962996))) (node (node (lf 1368199) (lf 7084346957107568115856) (lf 53332690034719) (lf 3490073)) (node (lf 12282175639) (lf 1135011022027194524) (lf 16712081641) (lf 3408225)) (node (lf 35736342749209) (lf 1630403) (lf 140203907735759) (lf 13422362631)) (node (lf 8560118005452542083208) (lf 8855446076609906966672) (lf 69826975227967) (lf 128655075131446))) (node (node (lf 385055) (lf 11437260579116744491030) (lf 140202699612367) (lf 3408169)) (node (lf 7969822190145161560200) (lf 106115691372719) (lf 61030076604459) (lf 3162479)) (node (lf 2885984291) (lf 129207314784459) (lf 141303419314385) (lf 1736849)) (node (lf 3288703013) (lf 66526963769369) (lf 141304359002337) (lf 123158724870216))) (node (node (lf 1319057) (lf 101717107875993) (lf 9445746397716005191888) (lf 3522869)) (node (lf 2214830101) (lf 1441187618913386528) (lf 68727060930661) (lf 3416479)) (node (lf 88255274378863047984037892) (lf 14832771277) (lf 2039989) (lf 136349643374616)) (node (lf 4228259887) (lf 136904298930329) (lf 9482761497348356702400) (lf 128657491050586))))))
set_option maxRecDepth 524288 in
private def p2457642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18b634e868c86e71bac1b945778de215da315c6ed0aed125636384948c471b2424a43c58d5e0f1230fc6b10789187635683c486e71a9c1b940658c5a0192306c62b00c90136311804c8c17187402646098c3e0132006c60d00190efe305800c87631824006423189fe18f2117c01911e102ee02088a8816709ec05d4035806a02ca03cc079045d08b603c822c845701e4118414780ee051a0a4c0770291028e01280a2832701e4115417f804e05fa05ac035016900de01b8192832b00dc0ca433180720cc2190c02906410ebe03d83ae870301ec1d8404b81060e0201dc03b00950eee04183ba877b020c1df423f81060ef2056c02d01590206040823e808f00ec0234049807601220abc07f02ad09060208850818f00f406341a7807e069a057c02d015d062e0408240805f00bc0c5415980fe0562196c031065906260178188830f00bc0c342bd80620af2491c14505f5246e1a084b48733158c1cc856a8db30d8c2a284e48daf1bac36c467984a2189e37a86788c371bfc36b452b923a14ac03286270df2186c48d84fd09f60132066c09d01992486288851300b518963128064923f11442ea491d88420ad42d9491b8b6216bc15a82b3083e0132105c20b0412098248cc4430b89245e05082b504a5245608182528c43013435e8620922713cc2d8491188321faa23ec47d0ad5241648285548c0b1814006460784560134303866e921f10642d7490d8a861762485c3df01a1242622d85d889a7134c2d549078bee0ee42b449058b62240e43e86e4920313bc27345198a36146247fc19f04d123f612482d505390bc60d1827085df0bc403682ee91f704e417940bb85c202ec135438187020eea377c6ef0aed223e01f888e91f31d3403946258dee189236fc6f70dbd23de122825091eb176c2e848ef89ee16ba367c2290ab118f62d78835093910c637a86ce809f23bc3b28579009d014637a863c809f10c402784250ebd013e4778765009e01442be84368d471bd435148f387ca20fa34dc01d012e1a6a477c6fd11dd23c600e833f018e0f5a477c8f108660f4405f8753079e0cec47748f18eb222de2c785968bdf0a2418045df8492230221ac5430ba110c6219808300fe013c02888b711e210c421a85df0bde1da446b87648d331ba434c48f1886622dc2be83cf07a21d942cb858f0eb202fc19d875311df23ac3ad48ed833212ba475c3e10b391ba637586e88bdf17bc24345df8bbe121a474c2c90b85239e27888c88c5318a403246c58bba14e42e846c38d8a1b0a469c4f30b5d10ce46987650866165a472c89d0b81234e2be88d2886710cc3b488d30b1a15f43b248e390fa1afa219c8d300a2013c228845b0b0610ca470c3ad07b611c246fc24304a1237605f88a491b70f7c2cc48d380a2013c469845108b610c2350c6a100c92366041807d067613141f8835091a7234c46c85790ec91a1637a868491b31da446bc58d0b2d235616485c491a701440278437089610d2468c2290aad233e29085c0919b068c25a48cb834612c2464c48b09391a6e1b484148c2b185434d4835906a1b3a463c3ad0aa923161d6855891870c7c24d48c18586098a45fc4f70b61184613086850c221c3c2e148bd891613c424d46058df21812425c84b00c922ee15082fa9173091415082508c33186402648b78ebe15f437e8764916b0aa42d948ab833e22aa37ec3d90b39183e30786fd0c070aa42d846018c061802459c2af0b6520de24d88370d9d22c604880ea915f219c24e46a58592171a197c6f70d490af61888377065d0aee15e8055057522b629e81a1095d22ae13c8268915317442ea82e710a1228e1a088a2914f14f42b448a587d20f4a442c8850e3522261f98888914714ec25648a1834609b244fc5af113b1c2437d425990f21cb412c859c871b0e2c1c6489b85aa171244cc2a90539146628c805a84b321e412c872c912f16cc44ac8350cf1224e0cf84ae9123118c434c54b0ba11c8619d84ac8c77067c434425981621c82069c027004a008c06982590cee18ea447c21900e5223633b8694871b0e342e046778dfe19da445c44b07a11b3637f86cc8c7f1b1431f488986760f4a443c33b07a91c861f087208c831bdc32048858b1e1662441c5c50722170a321c06501d6189c37c86428cc30a8c2d946138c261982440c5770cea1c2c376487f88b20d8c20a487d8dfe1bf243dc19f04d921e62be872490ef10e41e8487587c611441e8487384920982438c45d07ad21be1b2841490db1094208467f8c2a19fa435c28b047a0702434c27504d9219e368867a8e131c2c384486588b60f5a431c4190b65196e379865a8d0f0a6c30bc6170d0d2186013802504a91c86392872110b70cec42d485f89960ca41a9485d867612c2350c6290de61a8242dc3e507a519a6370866890b30914154825090a30e8c42848578332131c25848558a6213b2429c48b09ee138236ac70b0da9214610e8072909f178c2e8483d907a0032368c6130da1213627384ed03ee0dec02d484b8c4e212602686078c0e186a300c60100191a06006804d0c021bdc30c45178e161a0228ac5170a2a016a423c36308be1032422c59105aa170a421c4ff10830abc2d8483f86760f3a41ec0650c0a1be4313483b8c4e019241cc0e10136026241bc5af106b18443804833817e0f4a418c19f0961) (ReplayFast.packedGroup 6 0x15aa011c4391265002600583490016008c12c84010d161c043878169116a19d4234887905aa0b240ca85c1055216c427782d70011008e01183498afa1d72011c02304b3189c35a80cf8afa03362bd87ee8047100434587010e1e05a433a867d0c7e12540ca8023116a107c15485b1123a10040668348804700940118259019d0d262e082a90b6213bc16482d705aa002616c84010a5600242be87b70f961fc413e834880130b5c16c860d1076191c00443498a3e0e1c29387f3097e12b42b084e50b560dd41a483ba819b0b5c16a82d9048a1104235860d1076034c32386391092077414f80eb12b2033224ac57d0c45002645a841f055216c448e82d705b20914424852b03ba142414f80eb0122001c00484950c55188e16482d50f6e1f2c2548772878b1edc4b1877282d31c04122886102d206562be87408017002c0ca870086530ca425241ad817e036a005c1790016065631386b511ae25920bcc5970ec5002e122800b02f20094011872d04b221841ef867d0c7e033a0bcc00b02f2236c3a5417980161c3c45a817901920f7c23486f30fea17042c2851f0dda257c4124179880205a433d86130e1e1a2c15485b1116a107c20b891d05ae0b642cc87f502f21704295881f032a142445841958e1e170428f868b09de0b2416b82d505b2100412284e7038a1b0414f417985ae0b6412282a90872110441d884903ba226c14f41698e1e1a2c45a841f123a0b5c16c8245055223dc152859b02ea2124310829f107619ac22081cb0a561702005c00b02cf165c3bf400b85920b54160816700161cf4495873882cf1c7c495871a80171c3c34588b5083e0aa42d8891d05ae0b64200824500160f1423485c10a56059c14f81dd1092188441d866b0db6149c0e5850b02d2220435a41678b820b2416b82d505b20914154859b0cf619d4309862b0d8205e428481e102ce03ac00380090c4619744a641678c8a196c0d6816703291b0642486210c121964337883b0db6191c29380eb00f2142c003817b1299166e12282a504a61824044864701d50f1616a83c505b20b5c164891d055216c445a841f0b361b0442485090b3225963fa88b18b0a205a005c8b5083e0aa42d8891d05aa002c45883c58b2e1f0a005c70f0d1622d420f82a90b62247416b82d9048a11a42e0852b12ca0a7c0ee86210c1219ac0e5800700160f124b2c2d705aa0b6404880eb0c8a191c32d861d0c12002c0bc82a503c2065433d8613035922c634582c905ae0b6412289670b361b0442481dd11620a7a360c70f0d82192c4b2883a8b3710e4499859b0fe9259e38786c10c8e19043068649088225961c6814708e91a1e15281dd0d0e19d24b1c3f5126125861fa85aa92bf1304390495d867612d24adc48f091a18124acc08f0169074e0b781d292af1a0c38682630b8a21de058887689530a341fa85ab017e0f4c254826c92ab1f6c16187c6911302fc444495392a2068c1eb8459128d25460d18341128d253e3e182c1125125360ca81ac913703842084209840208240d6420b84c6082c44d8034902b205429088128fab1f4c29087d4929705ec24e41cf839e139a4a1c9430b2e20aa4a4c12d060d251e00c8015007d03ee12980fb05390d1e0218346928b0cfc25a49438b06165c3fa49418af21c4e2be87f681f31c4c30a870d0d121c3c313824505920a8407c4643840a190a49fc33b098224f629884ac926b24d42cb893c854b0914152493d8fee15e43fa493b875a0f74238493987860ec249bc0bf10b524d62c185970afa20aa499c3e9126302fc1e8492f89220f0434e492d82e622e2495c27b125302fc13542a5854a05e4128492784520be207cc253053a248c17d80f90112046407580a30c621912492c2d504c50e561ca83ba91e30b6416b884a8d0303a434048a9875a0d1244dc6370c511ace15086b290a3203420c88028fbf118c23280188eef0e5c1d083508ee30b0c15182f88ea30eac1d3884a8e9b1efc27b87bc8e8f204420c88048e87085c10d81708e77068425a473592421392385c80908321ffa37fc2c905aa1eca37cc6f50f82233c3df46f78916126a377c6ef103a13dc40a46f58b22226a379c6f30dea0f6c1f087768deb1f7c1ef87708de720343bf83dd0fc90d36192834c8de30c8c1a6407d80fa00ea377c4f309fe204a376c7950f5a1b1c40b46eb900e10643fe46e1818609aa364c1e509cd00c6016803107911b1e15484ff0d6a22542d846bd808200fc25a418789ca079c28e416d82da061a35ac17b10b11ace12286b182f609420f5c3650629079e27281eb09d9061e0f3818680431c9c01046af8e3a1ac2356c72b0d5d1a9e39786ac8d231ccc35340738e2e1a4201dc02b0075011e0158046809300ac0244019803201ca00bc01700e5005600a807280431d0c01046b18e760082357c74700411ab63a680208d4f1d4401046918e6a0082034c0690041019e033802080830104010403f807e0082035c06b004100f601e8020809b1a44026400d8d22003232ec6910cb9019635e8064877f1af41df464f8d7a193a306c6e10c19182637086088c3b1bcc30e43b18de60ec2329c6f30ca518de37986368c631bcc31844958df21252332c6f90cc9198e37b86628caf1bdc32b45778dea15da34ec6ff0ddd1a3637f86b48d131bfc344462b8e1618aa31ec70b0d65)) (q (ReplayFast.packedGroup 6 0x53c2e0851f0ace08dc11d805b064a0d341e483a1002a02b2251c5f708660b5416085850e4e1edc311860d008e07bc193c5f708660ee4265835309460c9c2b0856b0a3e08ec02d81530912121c20b843911ca22d2152c59710f1058e15482450cf619d433f86130c2e1c1c45a85b106e2235c39687630fca205c021817b117e14240d781b1054a19b43378663109203f40b1829e9103189c35a88d7102d21e63e1860d0efd188e31187b683df1fd42ca87dc81bf0b2416a86a901f2250c2bc87c50fb20fb42f8827d097e16aa01dc15504f60c240f782bf022a044424480df077200ea049c0930159217e1dc885e8d5312a4354476b82be076c0e546a986921aa23a8c16102fd12a649a84a90e8e1b1c06747478afa1fca39fc4ff0aa91bb62cb83e30fe912a649a84a90b2e1bb438ac5850fe91c4637d863d080d18b631687068de7088c17c46c182aa120a355c17b11cd16561f085948d53165c3ca466988a6113c4a3463f85ae18c629485c28c471dcc306c15504f60c12219c60d00fe020c21984888c1b01fc041848680f306c40d781fd00f10ebe1d7804d0d55166e2c187f48a0b160426a44a98b2e20920b1c163039512561f5883e8703165c3eb40f981f212a41c0441f8a0a16c21c0c0f909290aae0f185b0854b01e40f082ab0b6109761a083d682eb0c441bb832c81f3001412e40d382f220b2066c8e308ed00260a280a2800b0014004844280a3189c1294009801218c43c540098cd200140048631070203342f980d308821f2c3f580f900a2171431f84390789034e22087cb02ea03e42e240cd81a6033421c84410fd60f14028863e819b0aa42e2870d10fa0332069c44101a605d42e24257912a22d20bac75d048a188c22087250e821832069c75d048a188c154870f0e1a189c43e868904ae216415288b50b620a7414d87f302ea107c27986210b3619ac069438185921f2c2f983808d1722d4343c89504a50e061c082a9019b16c43f984ff0199095e012802704ad19f603d87508cd3001431885790fed197626287208c8b0b24321c2a1124d18c62be8004801718c420640059286235c3fa880d0f2a001442888b50e02189c35a88b0800b002c028800b000918e640f848b102d18de16484f58542248a1d4c3a909ea1552318c133082500e60d284b4806700e401988a90e7d14b6122852c8c3b12ec390452d854e2452295c3711091077615585b103ba0a6a254c57d0f41002600487a10afa12a226ec249124912a600484958f62235c3d6447586ea0eea235c2a3124503ee1f8883e81a314c42734009926a002406887990ff21d1c45a87010c4e1ad407d42598b0a1fe2068c009126a03443c7878d08820b0416a82c90f0a0964234c795069315f43c5425984b21e3a068c34901a1110e2be87ec8693002449a83490afa0d242218419116a1c0431386b511ae22c2221c8d71005110620c843d116a22742e2434986921fac20c88b5070318e4380411f823e023c0754009801209763fc85970afa20b20bcc57d0ff103ee2c2881a80130024068c7ed11ae15f440640758846182435c4009880224d400480750f161c643aa82450552014406885c50e1e1c34313887d0d1223dc12988b5053a0a6c0ed815f0112107c30586210c12194c335864702fe03ac45f80d380be072a068c0510e6e1d5412282a90886110406887010df6189c30b870904a60a7414d85c30112190a068c8b508d2166424a40b5802e1a9a011c57d0f86008c3bf4075895201442be800480a3091415480fa800b100412282a900ea014438086fb0c4e185c384886111ee0a94129829d0536170c2e281750112081422180eb0c8a191c31886690146072c26e85770c3a001430688db0ec501462008245055222d42d8841f0a5605e405a85c50e1e1c3438880510c4e1a1434486c310c223dc129829d05362124305862102ea02242cd86a90c6219ac02f8061023e046405181cb04c613cc3e183df01a102d645a852d08d22214396407588020914154825d01a61c0437d80510c4e185c384886111ee0a94129829d0536170c2e281750112081422180eb0c8a191c31886370cd2028c05a81cb09ba15dc30e80050c1a01dc03a890b0ec5034e2008245055222d42d8841f0a5605e406985c50e1e1c3438880510c4e1a24361886111ee094c35a829d0536212430c860902ea02242cd86a90cc618cc02f8061023e046405181cb09e603441ef896481a311d406880430701034e45a82a9087211a4235852d01a624cc38a452d916a11a429685990e9512a61a48245055212a43db863f01f7247438086fb0c4e185c07d463f8eba1c942008245055218fc2e2870f0e1a189c342887d0d12098c45a829d023e107c2cd463f8e821d743928401048a14b4306887d0ee60fd44ab44a98e821d743928401048a12a4311860d0b8a1c3c31cc6270d6a0332311c91d112a245a306c44108860914154852d0e021bec31386170e12094c14e829b0b860274321452d8882110c12282a9116a16c420f852b1092188441d86db0a5a170c387870d0c4e1a242cd829c8a5b0914154852d040a14a414d850b0d16189c35a452b848a1a1a254c77304ba10041e284390952171407c87ca8693235c3fa400980121e2c1a484958afa1e521a4c2d50f0a0b24160825991b61e1c495876a8013002449a41698476) (ReplayFast.packedGroup 6 0x2ee02780ba808f013c0234049809e0122120c04f0481016e027805a8b6f013c2db4515809e14524d5c9ab103215e440b49ab8b0215ec4154947809e10ac213805a91f3122c4a341f383e606220dcc04f0372217402446b18ae21ac205ac04f003202d2230c04f08be118447c423f8906121c1bf823e9353081c4a94969809e09b42588969095d269e4818554934b1054432840d085f04244ba442d809e10b4217805a80230a2c2f9801086cf0e6c18983669347131c257485d899221724d0c0c304e1060e0c18742933f15342ec4975825e25d24cdc1391335267625b84ae933704c4208465786820f3a328c6570ca1226e1a0889a8a7f14fc2e844d189a215aa4ccc0c100cd21560e98854932f14c44cac4af09ce158c0f281d29327158423ac39308e926463868844931f0794040498d8a72213a4c5c0c101e602624c4c3ed079d261e0d284ae930b04e425784ad074221ca4c1c57d130315fc3d0497f84921e6a4bec37906d1104e20985ae92f704d41764979882a103408480f492ef015421b4975812e03d24b9c04f0baa25a42e84971809e005401d491192221fb24b7c39306ea0ef215ec2bd082a10340848383086d25b605e83d092d715242e9491f8bca247c02783ed08a20f442e883cf12d304d4120496784361c5a49bc0c507a11c5e027871689f3013c23287df002e0054357803f007a09c2018c24d006112a60d484a8800b093400244a389f2128a018c1a900611aa612686a8800b16f400244e189161382490c53d1241059e03d816684df09e413741d38426074a0f7c09703dd23662be80cf111f1e2c36387f2860f013c00a8019002e0c1a439c04f111d1c5e00b87168ed319dc47b476585aa21ca3b0c43d083211c23afc0bf04ee09b23acc2a90c25089e2c880f8809f089c3b289670b1e1d64027859c88670abc219875b8e0216c23a9c3db0b39165617d82ff03fe08b2132c24304c9123e21c85d082bb123c0ae849c81070f7c2ce404f809e1d841ef83db0ebe1d4c49b875a809f013c3ad808311b21d92041c0830b2d013e1138765009e020e2c68082809f089c3b2804f0b2a1d4a027c2270eca1d7c1fc804f12d1020e0418768809f1634027876892d3089c4b3c5970ec9089e2be875e81071d7c1f1804e80ff088c113404f810601fc02784510901258e1aa84ef09c925660af829e92a70a8c2d842b185620be24a8c38b072215524a6c365081920c625e8830928f13dc24e483789fe20da4a1c20705f524e611e8562915f05ec45786b289c313c4270463183fe18c249ac21d05ea01bc2a74925878224e2490c4c3109b067425747338a0e230a2f0c5e111221ccc35784650e6b0b9c2ea47338bc21cbe2a6872b85ca174a357c759002e005400c86ae8dbb170c441811b040220ea244c3b90bee1222250c029004e1282026c04d0dba142a393c49906490e761ce841080e71d4c00b8019002a01ca334c24304c1089e113884a801f003c334403b801e00ea391c00f12a11c5e00789468d7b003c4a94069801e01a2353c00f0e69019e0078066807b003c01e406b801e01aa01fc00f007d010600780408a33003c28c45c1801e248202dc00f00b516de007884c8a2b003c28a437786ee0d9a183c00f0d7906b6085830682cf0e2c0b3402b8a8612d2009c2af0b6d004626785aa801f004c008800f00421cbc007801100261c9c010802b0b82235c3998451126623cc03983e10e4500ae2e080130022003c395857d0d4e0f7c38b81ad017e09ec015425784ae216248ac5430ba51cbe2be872e9217130c44948e788ba0f42472c0c504e1238e18d848d093d236e1da8560919311442f484348e4f1c9c2be8013001e00442ce86a6835b0fa40d685c090f702fc43d411d881a0e94272411b823604742e248bb88ca03142ec88a989560f5a44dc4b5110b099c1eb4881817e0fbc445420790fa1a520fec5eb05c6174a029c20700a505960b2815d04a1014e0fe82f8805b0ab412881df05f100ae029802d00560fa406b815907a11c7626184ae8cc7194c0bf45c18e3a004c008800f0cc6170243cc69510fa22ca32dc65b006d217e07a84108ddb0abc17c46ad858622ea343c5210b85198e2be87268c4705ec11846138d0e16c2306c1a709690b6e1cd84b4824b164416d8263024a171220fc2b3083d170645b86a68aeb0b6448c426f83360b7c13741ad805a00ac0d644138c561bea1cec39d0825133609882ec82b304b40ac44a382fa2322219c2af02f60c9a1c0c8d1069b1b3437243278862189c24e83258aea094216bc761002e005435642bb856614242d842a588c6091e2a585d883df04bc0634167824e20ea06fc09d048e094a056c4cd008a0d3a018c0f90dda00c201dc017003200f2018c6a901f2037c2d680ad057617dc16a82c10866165c3e1803b01be165c0f785ad015a0aec35480f900621fd201dc03b02cd07be35480f901be16b405682bb0bee10cc16a82c103de235c3e1803b0efd07be06f85ad015a0aec152858503dd0a9635480f90bee10cc064804710be1c9c354832701f102b607c86ed0159058e29884ae815b0b241c080df0b5a0b5416086a901f217dc251858b054a00c62fb843305920b5c2a880c9008e00c40b186b5102e16543f04031819217dc21982a907722204380870f116a16c420b84ef08fe1224018843902a6))) (q (q (ReplayFast.packedGroup 6 0x25c219ec58f001e0cf43cd80f70b1a1f1c29c895f016e1ed43c2825b0f7a11442f486c5086a1f143a68432867b163c00782b8862b003c2c7833b05e71d4c3da42b98b121eda139c8eb0edd09a637e83d084b71d4c3dd40f7801e163c2c287b681ab15b44a54073840e190a007c00f0b1e01cc23180d50b9a172427c803b834a09c401d83cd0e750356039846308ca03542e982e9060d035603984630a9a173c27c407381aa01cc12d40d580361d7c06a82e905d6097206ac75f0bb212ac4d0407381aa176403982f1014e0f5a06ac2e905d6172c06a825d060e01ac07b82670969096e2ea85d105d601cc12086fd07a909561548603048f18b414e40f781ee00620c2c19f10b902de29c871c814f0cfc0204073818a02da01dc02f04e2268405b8945007900be17588e4801f163437e800f017e03143c0802f034a1c8c38b88a9079d00be007858d017e1bf401780730b2600ec3f4833b10ba0f3c25a8297014e09a201dc00f0b1a02fc01d400f8dfa01cc2c687b1005e1f6c3a787310ae20f4c1e88341067e0cec3f4800f04da09c41608139014e061433d86750cee1b4430b86950b3a23ac1ed87810ff2204413f88810f32201412380a90d22056c00b84af042a05c4150864302e60a7417d882901ca046407484b70292206c32488e30c01091e0eb8583027a20bc0d1c2af05f506162c686fd07a20f4c19f800f04e204e4160826d06761fa41a080730f6200bc3ed857103461a440c2868905421a5412982fb013604f401d81d784fe01f406b41a3802e08544968170830b0b042b882a104a620e414e400f8b1a1bf41e9833b0fd20f440d281a3001e1d4c40840a78fbe0e02017c1850b1a00bc05384c10fd216741ec83e107a602fc3c04185830a069401780a711461c5c06286fd07a5061601780a70b1a06140eb824704b614f425a4247814e14ec25a41d7896a14ec29e8016830b03141708270814f163419d87e9014e061413d803a81670d041cb40a78b1a0cec3f481a501661c8a017c58d057200bc00d80c3048e216c3f480a704ba02ce059803a814f1634061885b0fd2229401dc8eb0f0100be2c682b904e61e04017885b067900be295858d057209cc3c080c5005e1a4401d81a5033e1c5c02380a7067900ee06282730f0212c425a82f30076011c30d88f307ca0c8c05386f1062a25bc1ba844b06d500be2c680c50a5601cc15c82730f02068c465802f0077217419e402f8b1a12d417988230a3e00bc3a1803b074a1942017c58d0f321ec441487670e6215c40b9861b068612ec40d802f0d5613c40eb86cb0da61b3436a867f0dca138412a80830aaa0e24050836d075d186e2c9858509a914ae2c682b904e614ac3c0439785c20b7c120830684e702fc452827b04e50ae62c687f884e70cfc4508690848f069416f89a0830b09b413480c505be1b741a08970814f23cc1f283970de101ce2c680a700e61e04295858d00e6061435e80a70f0218ec123869111122682123c0730b1a029c3c0833d0d7a26b409b858d00e618ec12387991176113c00c81a504d212d425882730a3e0ae417984bb0fb620a4411881b09e2234437386e50862186c45e84e1062e0d5418a48bb8b1a01cc05388ba935b163403981850c761af4053878104e222260d2800f111122ee44487808c77029c03986bd027218ec439858d0f0222a622788898106204231dc58d00e61af40c284b5070304e41d2821d04b7005400c8690830b1af40d181850c76091c1e687df096906162c6807303461af42c98799070206141a083cd04e209b409c825a830b068c46584b5074a1f7c178813712e20ae43a1818509a90e062c6807303461af42b6833b119612d425d84c10a3e0e9440d88290fbe0bc4134813712e20bcc139874310461f6c0b984f1070212723efc3a50272087400b425b802e085412d81708ebf030c1eb46dd84ce0ae425a46bd8b1a01cc05387810a56194637e83ce8a570cec19ec8eb0fd10bce2a3854512e10ae629d853d12e101ce15c807285af194c30542b985d6031445d827084eb119406288a884d714e42f585d6848f09d447f407380e6091c174826b08a203541eb825d867e0d0400a804081ab068c00b854b123501ce12382e904d601cc2e585cd04ba0c1a039c26b048e0ba405382b90ba209042a580d500e50ae612382e9014e118c3ef807385ae020c039424784d609c412381a5056f118c38b424784d609c40d282470e2d0a960d2872307ad09de151846b0d2a21f443141ed838206fc0f6818a84d702dc13584b506820f344d6897084d7030c13381a5054a00ea0a8c4c90965029e05f80a6816f152c2a68970814f02dc053827704da09ac0d281a305d600fc43980f7867a03563ef83d6816f09dc05b826d04d6029c175887305d21c8c23183d6814f09dc494875f017e06940cf81a3056e00fc0538889013201f409880d50d7a0bcc0a880f6856f163405f833f114a1fe20d5c3e30f75014e15c82b700b500b6157805305f2094401681ab006e19440bf41e1855e1a5c380870f0dda0bec42088b303c21b74080852a90cf1aac43386b4935b0ba44cf41d183a2005a2afc54d0ba5013e2af8482801f013c007403b809e00ea391c04f0e451af602786bc8d4f013c3534017809e005a00ac04f0029006602780188fbf013c3ef4519809e14622e0c04f0b81) (ReplayFast.packedGroup 6 0x43c185437f86fe15aa38ec3850a391c6e4d385ae8dc705cc47c442f881a10bc20a46d58daa1b8a34dc2e505ce02d2123c2490546254c161824686df0e7c1b442dd80de0b72158c36f056111b62f68734812f025c34d841506f21042078c46d01e201a237fc36303cd061e1b1818681830d7c06046f1812a0f22377c38508191abe1b186910d5e211a373c5dd0a661742348c5c10d211b762a089708da70b042eb44858fde1fc427b89530f950d960a98484823b0d9408e46cb88b617421efc3df0fd918ae106856688ef04e44a4407b848a18aa03bc07b00ee11da362c4a3106a0aea35fc06b06d11af634880170a6e11b2158c3710935089611282b08d6f05ec47c43e18ee60f843ee46af82121052354c2a9048a0a6a10bc217105914fe22f853e8d2f227c2e140b5802a02d2348c3630a6a13921b0c36100311a3e02c89768d1b1f5c15787ac8d031bfc4aa467f8fda0eb43ee464988b2117400c4481874a153a027c04f09010f6e3ee83db0fd918ee3d0861b82f61e2a10bc7c305961f5a08ec00b023a085c00c45e1828616522e7c8270a4220ba2e6c2af122517260bd82568b731aa43d54599825e0f5a08ec3630239165e14d81cd824203aa0d6c29f053a080c0e540f1802a03c40e6805a822304440d644eb8f6e0b0c3e5421789ca085c275458f830205c20e6c549039a139a2c6c0f300cd160627f86028abf15340ce84b48a57112c1e74505801e165a27cc14f091111be154829e88db074427341cf81de03cc02d81cf00cd10d6122897e88130b543e2440787c6222a1c1c175065a0e0c20643e588b60f3a1d7c397075e22d20b2c01d06ca05921eac6a90f410bd603782f4875f18b414d439785520a8c3ce42f580e20bd20b2c415021204c407a402d82ca00b21c0c3d7079e0fd40f74357801e0a644164207840e1e5218ac7ad048a0a72179c24505420a7216ec07105d90b4e007859885a309744b883d2820f131c3064095812a041a12ac24504a90ae63e882af0f4d09ce377827310310a6600785910f8509ce41084f1104d096e10e821509cd081e25487ac820f041c07a41ab848a22620a8c8410f9503061c284e480cb015c02c82be80570b44169883a801f003c2c7802b0b1a1f1c0a887b711e61ed406081ab00ca09ca0a8c46308ca1aba060c58f001e16343e3802b0ea61ed41b587b680cb0f3c1e88341017a25c2015c58f001e16343e3854d0056067407b87b5062a096a015c58d0b1e003c3e3854d01821f0418a87bb05321ecc2f087c5005613fc1cb87bc8057003c2c7858d0f8e15340a889090f720c543dd82990f6617843e2841901821f0410381f90e721d5c2b7890f0e061bec38286e90c7a1b0c032840711c20ae41aa87b50f7e0cec015821309d90196093895100c90ae6007858f0b1a1f1c2a6815112121ee418a87bb05321ecc2f087c50832081c0fc87390eae15bc203840906ae0484032c0650d1e0b7214cc58f001e05442c687c70a9a174c2c7800f01820bdc18a858d0f8e164c2ff82990f7e16e42a684e7042612bc25a833b0a090a662c6858f001e1f1c2a683150f760a643de861d05e50a662c6858f001e1f1c2a681510bb210e406087c10f0a13c415c86970d6e1b9c367859d0b1e003c06087c1062a1eec3c28229040e16343e3854d02a224243dc856f08da11bc204829905fd0ae62c7800f01821f0421886ab05710c562c7800f02a216343e3854d0629081e0a8858d0b1e003c3e3854d040e1ecc1c084510bda175a1c0c58f001e16343e382070f6617843e2854d02a224243dc87bb07020e5e30e87b5001e163c2c687c70a9a054448487b9083203043e0856f0bb210e447086bf10fa1a3446985af080e258c3df43818b1e003c2c687c70bc21f1406087c10f0a1ef427f890f0e0210c406a82b8840f163c00787850702081a18fc5b909cd081e007858f072e0c7c3de80c10f821f1427f8206872f163c00781510b1a157c3e3431f8b1e003c2c687c70a9a03040a8831e840f163c00780c10f821f14151820712a50c7e17b85930b0217fc18ac4510bb105462c6858f001e1f1c2a680c10582086417282150f660c543c2895d063e05442c087c482a3163c00780c10f820a8c493869510fa254c4898150863f164c26a84ae840f081c4934315801e163c2c687c70a9a0c542e682c104320b941b687bd063e1f142c7800f0703160c3db431f8b1e003c06087c10f66164c2b8856d0b5a0a8c2ff84ff12a61c0437d84310936217430b87b505360c7c14e436d897a12ba18fc58f001e03043e080e10e721d5c38d856d09fe0c7c18d89530f6e1c04218849d03b6057c19e886d0f710cf60728680862b163c007858d0f8e08642a684b5062a1eec22885d082a324043df40f786760542060c58f001e16343e380c10f6617ac29c85d10b1e003c2c687c70a7203043d985eb08ca118c39586ae818316342c7800f0f8e14e406084510f76257c17940c18182163c007858d0f8e0cf429c895f0f6a03dc0d382190bae17a412d40f781ee0cf40d080170682194207bc00f0b1e03043c2858d0f8e1b143e2833d01ee1ef429c806d034e05bc1b6843305730ae43cd436d89de139c3a640c18b1e003c2c687c7067a14e4261819906da0e0406082688703029c256436d867a067426188a30e2d0ade23282b686d723cc42d846508c6)) (q (ReplayFast.packedGroup 6 0xb7418340f580e2116c4348019002e005434d8979002a03d41b4402181e201c422d85d90a960082098c1cd08b6176c47a85d50a8604c413a41758fe21fcc3f7836102ea138213ac0f1039a116c2ed886900e200820e6c1cd066500be13a802e85bb01bc1a082dd06b61cea0e6c45b0ca20d040e6431f87be1dca0e6c31f08b601c41e383d701e2150c0e6895f07f30f6c16943e9833202da1f2c4eb07350f5e22d8071063e0f1c486874f0b76266a098c13502620b6c432431f88b60c7a1e3c0150f710e7e075895887371fb43e587a109ea1dca1aec90d0a860bac18343138a7217ac2e84269833e0db210cc2c30f7d08560cc83a280e3116c0788269133e153410a884f11ea1744038835d04b613b425c85a70a7e0dec28e83d1082201544ba407184d2116c036854d133e086418985d100e222942cf83d084d309a4199c0f10fe909a622d83330a9209a448485d106ba157412d433388b601c418fc33305a50bb640787bb10121f3c40384f7048d09a622d82ed08b609a42a4899f0ba2085418f433381e20f641ed83e507a20ccc452426980da01c422d899f0a9a086418988a504d10c4e00e84b5062625e2086c4c71099014e181830900a607dc08682be869b0d344624383899212ca1b7c809100e1e94355878e86c319fc3f9435d80da01c4413890c85b710541cd83130d3503c645480f081eb015c1ae806701e9073e27f825481df2534206841106be03bc2e081ce839b24242e882e70bfd05960e6829e825f0fe436040f18b0a04bc3a782db08be17a422d86e7121a150c2be80f1082e10ac4a384270b820eec273825b03ca0c1c2b28589026a130c1e883d905a6205c41587950b921eb2078c45f121a05942a1840d082223041af81310aba03c418342db8b0a04bc22d890d02ca0e0c37f8425080e21b41f181350de104be2c2812e82eb1b542aa412f88b604bc29c890902ea01b446684c30c1905d6097853902ea109c36585eb05b60b7622d807106820b743af836085b72424439845b06de12d20bac12f0b0614e4484845b0afa103420881750262025446083c9098616241ec82d3073d03ce079869a825f04bc214857d07d209cc16d845b0a96105c28f83d706df0cfc45283c707a104be16d854d0a96147c1f4845b0afa10441b7812f07a20f642c1858911790b6e1f482db08c20d04256446188b62334413890887d3116c203852b06820b8e19f88a485b7116c2be82db082e10a413982e30a3e129c1ebc3cf07b2223a171c4290afa116c17689090d9617fc173830706820f1c1e742db8afa135422d840d082205d423082db0a96129c2cc836e85b7116c208890905b604c41718095060e0f241a083e903de0f5a37fc8470a861744486857d128e10a437f82ed0bfe0b9c1834847921a150c423841108c204c418348cd80de1afa460c40d0f8210440988826911f0b4c3f2880d104a223c415460d80de04c4175869b082a007c189860c85db15344cf85d105ca17fa16dc411081a176409882ed033e0b6c18348bd84e60b4c3f2880d104a20ac3d683ad05522412230c57d0a9a267c2e882e50b0617fa1cfc461103e205c3ca88bb0f5a0e7c3eb47ab8f4a1eac462879e8bdf052c2f748bb903e205c27b882a9153116c47948a5885e0da434d805712e912ce0ce84b28d7f1764098869b082a0c4c256410780da1764098869b082a007c189810685bb152c16e436186c225e21cfc48b115d0d861b0839f0d7d228644487c1082921362a3884c830f15140c3489f833e0a0444cc96911fd1b3e48186ce912322b400b488f875a1c6a444c3a1074a12b215cc5b309fe0ae2440c211041e12ba3efc7df0fe5217e1a089889073029c4c44815902a206a1cfc39f07362332413c7c710e60904257403f807e010425848058516067411981ba8f73006400b87b88fd3131c0ce84b08fbf14843f847c78962259c25647c1873e0e6c25643a3895e0e8c25847bd8be2133c39843858be2133c1c28731009107d60fa81888237046c17d47b9808200f41eb40cd817e0a0c0668928833708d40cd81c0818b03144b847a78b621e063f884f70fdd1d9e1c084148eaf21f43a643bd82e606f21bec7dd07ba1dca1a7c351069e0df41de469b882a25f420840cd90e609b2009c0cd0025088e11185568a7f1a3c38e44618bd61d9c29f84610d361d5a3b3c5eb0baa14fc34d44d38516134a1c2c28b070a0042025c5690096158a3acc2e512d5008600a801900411d5e2a085d28043005c01042c7858e0bca1bfc59106fd0ebe12683ae80770ba401d474388ce1d0a3a7c5430d96245444885d108ca21cc25a8307042a13b412d837b06cd1d362c8895686ff0b2c1bf43858bee0e121d7c245075d00c62de80308077153401d4743801e0012357c8d9130512a612684a888bf117c35741d783ae036239dc45b13491c8e122875888db115c236446f848a11ba295c3e30a5505960b2894c89bb164426e45e5834a1c8a1bbc44b0bc90c4618883768e6b02240d6456b8ad60e641dd473187fe0a3c2d542dd85ba1762087c10f027517961f683d1131217944b9437f84920dfa23ec5f507fe0a342d54385847a07040e1816b03e6062418581f508f90de63f7888f0f410dbe00a801912f20dbc02b837910bd0dfe0f086851181014602881e0822b0dfc08a843686ff0e141bf4115822a) (ReplayFast.packedGroup 6 0x75600587f8838309344c140ab8a861392033c0ab00cd03b607680668187030c03340a5814a019a054c0a900cd02160428066837f0df43f641b7920623120d9c22901890626120803e82eb180c3d04171816209920abc0e7109504560ba86688213225c12840f783c20abc33c40f3818e16e2066c28307ea24c441980cd014f1b8405340cd87ea20cc1a0893102720332059c0b305c212c41f082670549031e3f9800f0afa2092053c0a7079a0bc204ac139104d015620c82af1166225435840118af6025c0088109021a005200fc1f5031201642b540118afa0154008819d13450046263801b051e00440638015012a228c00f4095898e0a3c1ff8731089a1f04450840d085e025423d80d8818f025c00d4055803601541b1809787ea02f447340558022006c14784c7003e0ffc22584a31116217c452401f801615e42fe89608023006c263800b0af20fd43fc898300220ac413987f70f6e007c21c83cf07a203cc171401f8b221be4307870c803b1354390401b8af2006c00e8921056208f42f9828b0022131c1f683f111460454024801500960b4422e84ab0702104200ec01b018e007407d80f708ba0d8a00ec2b10036131c00f8235003a007c0248055036e006c11a823903aa031c0b8401f8092031c2bf82b10036131c0e081bd012e007c10a889108ba169445283d0812f06240fa805902ae0fb4225888b012e20e20abc00b0d0210d42bc87f90fee12142b587b710fa16a43a640c78562006c2638199033a007202ac2b10036131c11a8055037e066400ec579003a228c0538067002a21c42568649085e147c1aa87ef0fee121438186d710a61fc202ac01b0472002c2bf82b10d02131c2bc81890366085442b89a31122147c2ad845d0b56260c1f682db0ff21fdc24280e10df61c1c17687090c2a0ccc2c885c28037006c063805507da112c445809790be025a02ac57904e6002c3f987f90fee060c24287030dd21fb43ee83ad0fbe155200dc0c7003615fc263800b05160a0410882a100aa070c4028049002a117407d40558516006c2bf84c703e6062402a80af1316209c0ab830084230a2c26385f507be0124158821103850a8606384c708b20d043af80f2850308cc06384c705620072079c00b0af21fe43db85910fee09cc1a087c1095a0e0428f840f082e117a00ec01b003a005412e888901e5007622e801c81e71f043b3401d803a01bc079422f8516131c1f685aa842307cc17a40c78016031c00f84c7014e12043f484b1033e08ba063c4c70016019c10a819910ae12bc2a7821100da031c19d800b098e08540cc84af0a9e08442bf8049038206f444f828b02e60a82063c0670332131c1f6885d1116012406382810381120619f84ac869b08a4278834d0d550c1e42182af060e1c02220c2d5088104ae095823e87cb1a5432242b783322172117c2b70a9e01bc11742a18f961e8415083e5111a23da15bc2b70901086e3d087cb0fda1e2c3b986b3111a18da04cc09900cd083e10d820f0ac513561f884c5067603ec269c3a508c1133611485510f55115622a8457002913260cf84c3113112ce29a85370029129e29880ee88cb1c442d7431d8c0a0c7442443658a8a246a1a5c46500290cd6361893a86471fe43f687eb06c21d8210fc4190e22243a0c0c5f706c9005e0c080170b1d074619a83230695068600a81a103a2151c10f44a3867e0f3c227846187a604dc1e7445f85aa1a5a18fc31f0fe90f8644487c687470f843fa437b86f60d9c22f43058a8a151c00a42f5860a0bd4181823303660c2e25783a30a9d0bd609582f5104d0c161858305036624d4257406b8a422092034c4c3047a06ea033c06700d601a400a445f89c612b222dc53100b214442b2837509d2074c0b1442b833e130c0b1436b851a25821b1c53d0a7600520f3c33b0abe0daa084c87f06c6116420681090a8a1b640f386910a2a1c72214c5ed0e5d109e231846506760e0c00a44078bd211442eb43fb90ee1372175c2eb00290d3e3bb834e816b13fc487401982ee249434e401783ca06f200ac015016a00641694015802e168c00a42d1899e21aa020c2cb0486014200cc3d9002f005c1684015802e006400a80410e2e12c205cc3eb110d00f605e80b9112200f209bc3cd026e1f1a0c1c3f1067613141e788890f8e04dc1e940c593521dc201fc831067e067c25e83a304d2268401f82f1030603121efc5f507f6134a1ebc3270eb50f1e0e3829a86ef1c3c34284dc86d32204453435d88a60fb41e8435b88a211fa199c76f0c6e1eca183c17b09fe0c9a16ec9110fed014615780508563131c44f4241912620c4170824084eb24442d9424f8d9a23e40bb84a310fa122c47788bf0562093c15a869d0c16249403a41cd87a202f41e34187855e08a443c82f882eb1a140f041318c061e6a07ac7230f59002e00583770a0a0cca078c5130d92158a038c0eb0359008627d84fd0c15002e0e6857b039a116c078800b0a8617442f3890d131a04c40388021099a25ec20883d101ea169c25740f58d1e14fc0e984e680430d741b186d90dde061a005c1cd0af604c407881cd08b6008407a853904e6147c07d8275082e002c1aa817484eb03c40e6845b004203d429c813104e603ec28f81078fee1fcc1b0871a81eb1764175806f020e1afa010c1cd00e2008407a85e70b96)))) (q (q (q (ReplayFast.packedGroup 6 0x6600581a3092e034409b887d0552180c2d982bb10c60b9c1b88851083a1d1439485330c1600640d987ce8033003c33b82a9048a006445c41b383fa22dc3dd40198e4e00620d1c87d0552180c27f880b10c620020cec1e305ae0462068c57d004a1fe40ce887d0b5a247c068419d843600962be8024830f0ddc37a4025804a21f4154860309de033c24b85810f4e1fcc29885f3097e2652012c0250f95056630d885881a30b7445a40258d1221f442082c909de1aa40e2802502b2125c06882e682b300942a8887d11661a2416481ab01fa21041b8824503ba04dc33b88610c421b6c28584d7060d03ce43e88b30d120b240d580fd10820dc412280050d3a119c2028422804b21f44598689059206ac07e884106e21aa412281dd026e19dc1548253004a022431086190caa19ac320857d0fe6210c47b815f02fe22cc07e82c9049a06a407985cd0c861dac349805f0a521c2407584030d4904de3ae85050afa1d8a098c46d09661d6417a411989321d4207dc3a7087611c205fc3f30976099a05dc0bf04e2069400a83ef069501de380843101a901ce154868a806713cc487402b8ba626142e840138afa01cc009802b051a060c2bd828b050a1d1c19181d5037e1fac2bc87f70f161f743f885250a4600cc3bc86c70ed900ce019807680e70c8c48f8178805707042be80130a3e0c8c3fc85e70b5612b41e580ba802715ec2be83230ff200ac0e08073130615e428f84ad06821974257857d0e8e002c48f80c5062a04dc0ce807d0026056406e401385ba09cc00940c5895a0d041e885d9026a209a039c51f038212b42be83230796167c2e887f8805715ec2bf8073123e15e4005857d05ba00ac3a3851f04e6031407d87a100271fb40df87f70ee61f2c33f8145002503ee21380fa818b00ac2bc80730016247c2be857f04e603140c387470382011c1b7837d06760fc41a780fa818b0b7436887030b5e1fda039c32302f100ae2bc8287051e0c8c01587b10af60f82015c51f0cba0a3c14381870e8e002c48f802b0fb21f3c3c384f30af606da015c91f0a3e19741478287030e1d1c2c9802b101e1f9c3d78797069a26aa015c91f051e03340c3874709e600ac3dd81b30f1d00ae0c3874709e6247c0058287051e147c32e80cd0a460e5c09880730e321d5439b878d0f121e143c18419075a17341d782550666031438186fb09be072408c80e901ca01fc30b802b06320dca039c4f3045201cc17c8699099904c6161878502620bb43da41878e8e0c8c41187d30016247c0d180cd051e0a1c3c887a90af220843858219030d068e3a383231046247c2bf81a30af220820d1c77b1012002c38587a90fa622cc38287070d86185428f82af028a068c17f82c10aa6176421c8472827f0b3c09f81a2860f15ec17341c18af2070410d83070382002c19241c1838215f43f8432590460c8e2be87de846310642d7843d066a1c120e0c713098e0d240e083230bce247c25c82730a3e08c42b9848b09b61ff4403848f043d08c6191891f09721d1c221830d046215f43f74231883208c40bd8982861b15f43f54077900e219c3d2403380860eb420c88d30e021c1435186c3068a0d1c019893b00ee0c341928330864705e4183c5210e8d070625c84c70382247c18385cf06461f543ed43238972070448f8815098e09cc19187930866260a191c4b90382247c26383070a4205e2183c91f102a20843c887d3103a0c1c4c141c1897209cc26384c50382207441088130fc61e443ff87d3064620220e0c4b904e6131c262874703820df4407878f100e1f3c18387a486fb0d240dbc1b707ce0e841be84190ffa0d343d143e78f9a10643ec41b7836e1f443ec879d0916188a0dbc229036e0e8640c87e7069a1eba0dbc37d036e234a192c43f0d410c8e05a82ed875a1b3a113c43f08e5086e2be81d4839f1c14361832282eb0fb41f383f5043615fc00d87f9044e1eda00dc911082e006c0ba40ef898e043429888a305da03bc00a401b898e15ec49088a300360bb4253801482eb105c488857f0ff20ac43db82d50b221fcc0ba810d05da10442bd898301c2073c3f741758fe213cc343889d02e9086e1f683e707ea0ac42bf87f90af61e8415487ef06f218ec10d84bf07ae17cc27789970f010aae15982ab0649029e13d88dd12660e8415280a6881b15542ac81df0402181a051c0a3000e1cd21fec0b10bbd056606d810b02b10f8641787db103620a4183879887bf090c165875710810f1e20e860a825701bc095407380e617321c0c54b00290a864c382a086fb1f843c487c908661e7a1aac2cf12310d2e229893682370b3c08d4333928616ca18ac46306950c062fb823d0772134217ac4550ba109ae22b826a85e3113c229801485cf16b428282e71175044e089843685db117422c801485cf15f43c042e18bee0d8c46d82e084d70b9c13542e38bee113c22982e186c6005411b856284ff09fc43d42df87a60f3c05e83e0807b0cfc1a0803c85b70ff424442a585be0b8400a42a188aa175a140c44f07c6195a004c08d0011099e390833b09a620fa132c15312e909261c882010c49090629482cd0b85062625e81888473256c24e849b02ee0c72091c123024e0c5211ac6030c5a1aa2015c24907621814314802b078d01062c88040842b164430842118b2600c20f9c5910881) (ReplayFast.packedGroup 6 0x633b887d055216cc296887d0c060aa42d9837103ba078c0078027026e1a2412286090c16188432386530cd6020c00281a9033a1a7400081fd0006001c0af829b053e0b64075400383ba21f430181e3055216cc1b88137004e1884335860b0ca618243238689048a05fc45f81ad012203ac02f812103450006000805d00061d140bf8863117e01c2041c4670336058202dc11901a2016c06388250e921df425481fd0245016e43e82a900b6047400780050352028c04188630e8a07f2041c77501061fea051c11d0802028c2c281230ee5028e43e860305ce135c200811d055216cc1b881dd03c6009c09b86890cee0914129852d0c121884319866b0146048e43e8603055216cc1b881dd03c6009c09b8677048a245c0418074823b21f406885ad00b6180c15485b306e2105c0ee81e309de009c0b98019026e1a241228851101a10040ab891d0fea188433580650f2a067411e80e10d3a048c3e18279038606ec02481970652205c45d8177117e04740d680850261048e0ee802710fa180c15485b306e2078c09b86090c8e0344344824d11fa0244075811f0246061a070c35704f2067c034406582f622c202dc1dd01a2080c02d817b12c9016e06882030302016c2d6824d0f2a03842fb827900c9038610180d10efe19dc15482450fea037c48b874b0302016c23381dd004e04dc344887d05321f0c47e82d50d52057c0ed82110b6a038430580750ca60ec4202817f091a1a72070c87d0552091409b80d103ba016c0c082030cee1dfc48b80df0fea0a6434487c311fa0b54354815f03b608442da80e10836200c225886c84231e5411e874b0bee05cc2778939060201240de8967022e084428388b08423009c304860b033a191c1d8869d078203aa101c4670cee21f415485b3038b066c2968161801e091409b81dd004e21f415485b30c060dc40ce869d03c6188433584670d1201d40fe840500061d040b081ac8337077443e860303c60aa42d98371001e009c08c81370d1219dc35a8211035614b4026819b0389060646b818083fb077443e860303c60aa42d98371004e04dc04483c6830303440ee815782ae130c3ca415782f612dc40b405b8bee0ed402d88d701a21d2c1c3806f03ba009c08c813710fa0aa430185b309de0dc40f18181100610744788157103e0134259817b0ace08f43ca418189de12dc36c82e680b70ed42fb887d0552016c30185b309de105c2b083a50dfa11fa02dc0d10fea03441da806f0bee07740b98677089e016c40b86b50f2a08f41b1856880b70ed42fb81fd0732129411d832b085a060402d41fd8a36146421681808337101403a4065847a0a941848065029e0c0400a80490335071643e860301a21a24122869d0062136435441318c12191c20b80e1080a03ac4018117023a0e7435e8015018609ba08cc677055223dc0e2887d01a2180c27f820303fa1a2443e82a90aa2244c20f85b30c060dc409b841d004e18843358131080a1954122869d095204620fec1c510fa0aa406880190b66180c27f8371083e04dc33b824d0406077401381fd035203e4296821988ce01d20fec1dd10fa034430184ff055216cc0e28203083e244c34481fc8407003c45841c581a21fd40e2887d0aa2180c27f841f0552244c2d98689001e077425481fd83fa03f4237813102be198c33341fd804e21f430184ff055216cc1b8841f122604dc34482450c1218840ce86470caa19ac34e817f026202440af859683bb0aa43b441c590fa0aa406885510b66180c1b8841f026e19dc20e87f50e4a1d04305800f095223dc044c87d055216cc20e860306e204dc3448245036e02220d1c76b0d510066282801882630aa4122829d08de080c3b54089833a1a7200cc87d003203443fa8603104a13fc4584021826e21f415486030b6610740d180208033002c09b867710fa0aa412286030b6613bc00c81310112003c43088590a5a00840ee874103461faa0b0c87d0c06135c0b041a386e204dc34482a9048a068c0db869c811321f430184ef003204c426b82e701a21c5200cc87d0c06034404487f5003205862c282e68033232400c4089838a07f443e82a90b66180c1b880190bd2154409b86890cee091400788b90d3a2184129852d05561c9c0b0860b009a135c24884d905ce0a6c14f82c1058602241d887390a7212dc15041c583fa21f415485b30c060dc427780190bd2002c06881370d1209143eb871f0e7a1f34007869d0a72068c3e984e7038a0864369829a8433091434480190bd221f430181fd01a21f5c00785390d3a115410c85d28347124c27e81a2843313bc16086a904b613643e941fd90fa0aa42d98417003217a40058689048a07f43e587cd080a0a7422883e310ea0b041ad8483080e0ed409486dc83fb21f415485b30c060dc400c8467026e1a2433b824503ba22e4430852d03c601d43058741036d077600c81d58bd211441f1887512e60f3a032c30300ca014a0e4c74b0e5a20f20e0c1c90ba504c600c8677038204c440986b50f22130c13582e0826300642f4813083930b9417a41c78a66139a0e0c0190bd2161409887f082af0344396874b026e1a2435481ab038e03940ab40198032002c43e82a90b5a16cc16e85850dd5068e344892f09b2068a0dbc405124a057c23740198016034400c81b38a0a200a0d1c33d053d)) (q (ReplayFast.packedGroup 6 0x17a087c5ed085211b41c081c080cb196c032410d82ba092c130403782ba00da085c66d0459041e18681b2820b14c42b240f78bba03da07ec57d0f6d03de2878533003503ce1f5833b0982232c25180c307a5021e043826281df139c4c7856681db090c165874c81bb0e241c7871a805f00bc06e85d8805f152c2a6802f0029037644d80dc81af178c25f801e8133035c082809881d70ce41d9835081c7149c03740c18b22030206ec2e905d503664518363130e005201dc03b062901fe0a0807e80d7004c035881e803b018c02e4007803a04dc00340d1826e0722063c137003a08e2062c137003a0922060c01d026e045205ec137003a03da05dc137003a0c72020c01d026e0102028c01d026e014205cc137003a093a059c1370c0d01fe00e813700fd02be00e81370679028e09b801d03c1025e00e8924812b00740b34075826e01d2048c01d0cf9022600e81370415020e00e83be801b00740064073803a1812038c01d0c0101be00e81371075019600e81370c51018e09b801d0c49017e09b884880bb04dc30c405b91f21fda02bc2e70b5d01360aa82da805711dc243401d832a14143a5401b8ba6174412d8314802f15e42cd4011802e0a2c2bc857d0afe0434263801d00360dac23e83f50be61d1c16f8011067e0d0416e8015017a052c1e880dd01b20254025851f095e06640da80a50bde16dc0f482be8037131c00e80170afa15fc2bc857b004205e4086804900560cfc1a080150006013422e805700b6006c28f84af0332163420a841101320d7c089401b8af215f43fb87470afa006c025405b804215ec2bf8017098e0074024800300560d04086801502f20ac4026845d00ae1d1c19f81ef133210440cc84171346147c0254057829e015a001c38500050136026814f08a6015e1f685f5047d01362bc857d0e8e1dcc3fb87ed0fd61f7406784ff0461012e2be85790fee033c27f81068057131c2bc80210afa0ac44c18179021a215c25884ad031a147c2a2801508c20fb40158245009a0aa4025404d809a1bec38488450f6d013612282750097102410a87c4805721c422e81ef10de266200bc579004215f42bf857b021a131c015893d095a1fcc2a28015003a11841f683f5009a005c22e82bd03d500ae015810d098e0cfc1a0801d002a0124025801708a60fb41ae89990252066411f85a103d9005e01085790afe15f43f984c7003a01244c1857b021a013402b82450fee0e5c0cc8017003604240c583bc809b06fc16e87f7039e013202bc9990b1a09143fb83970132006c04d868a8097043400a82b10afa15e401084c70a62058c0cc899906ba012c22e80ef0b1a0bbc060810f086d012e2bc899906ba14c400e857f0afa260c16e87f700b60f442cf804b01da1a9c2e089928097012c1108099015e015c08583bb0276158416084ef02a21c1c30a86ed0f95016e4c181330132026c12280728057008408684c7051e016c25781990056120412e83f5012e02f41e88133025a026406e80a5036a1a9c22d8366805700ac12e405b8a6215140158014809b0ae42d7402b8af20fd405e85ab06ba17f2010c10d098e150c18a874f0b3e031200fc5390055006613c84c8801f18c40c9400783be10340c9866d065e18941ac80e3087e102a001c28b0be608f426782d10afe070c0b5801e800319dc00c800100061e6435a82591035000e00c80d1000220b40d4802102c200840d4801901a20004416800f03ba009c09b868910fa0aa4122881110c6180c2d981e306e218240ce86470d3a0134001800702be0592010c67710fa0aa429685b280030004010800f10fa0aa42d986770e860714002400190fa0aa42d98677035214b4010800f10fa000430182a90b660dc40ee81e3004e04dc34482450c120674323869d009a0b64164873d03fa000c003839e809b21f415485b303ba1a2435481ab02be1014001402190fa03440008603055216cc1b881dd03c6009c08c81370d1209143eb82c90d5206ac0af80fd0c42182436d86b9009a008434e8405000606a407940218042034408c882510fa006430181dd0b5a0d5c1b187f500ca1e54134842b1175008608c81dd10fa034400c80010c060aa42d983710d121f5c16486a903c604dc01381ab01fa188436d804d0c12191c305874b0cee091408b80210efe037c07587f5080206dc428869d07c60d2c1ab402183ba21f406880010c060aa42d983710d121f5c16481e3026e009c0d580fd0c12191c3a5802110a2100408f87f506fe01943e1827f0f290086064811700de077443e80d10032000430182a90b660dc434487d705921aa40f18137004e06ac07e86210c12193435d866b0caa057c3a584670292016c02e876b117e05fc0d4802101760d5a02ec2c900c607ec10282fd0d261c242e384030891016e00c8001029a01b447d82ef026a0aa433b824504a6026c1f780b903ad01360f1849909b2142a000c0d102320004412874b00b607740138019026e1a2443e82a90c0616cc0f1837100ba017c354815f00e206a40bd8817009a00841ab84b7016624aa010c1dd004e21f430182a90b660dc40f1813700320934010821901f101c643e8603055216cc1b881dd03c6009c09b860b01a20464412874b02e600641228795033a038404480030d39017e02d800101a20b543e1827b05aa253a02ec6770a59) (ReplayFast.packedGroup 6 0x33c09a850501a603dc010801b00b203b407a82450552180c1eb870101c205dc218857701f21bdc046830f0032003430f81f3016d005e282801b127e034c010805900020aa4341801707ae038407c84c30032058c0b680b6802f141402c80210002197c022805b0036154417b80f70a12005c23480f902f6029c00f8079008d005e11e84c30209004e00b801280a7005c0294113802e04b207ec01701f902ae00b80aa80b3005c02c404b802e012a03cc01700b2008415480ed00f203ac2d880f507ae1c0404e817d0862031a075c509022501e61548245084202843454047808601e2015c3f709820ee402380eb085a07dc0f8856906c6053c015410d90b605944ae40f18a2e1c2416a83fb0b8903be1f1815c805b0b2c016408189de0b9c29884e709ca020426084750c5603ba040c4e701e2158c106808080cb0b540338883021a0192049c47f025e120c19f83b702a60cb404983c882bb130c2518531127a2134476825d05e226641e8410589de0414173404d89860fdc1dc81d1056e01340ae40eb8bee130402383b902d210b2026c85b13320d8a023c4c107ee013427c804706c603ac4838237002901ee09a807a81c7090408d80e282e70acc0be832681c701bc071838d0e7d05c6159817d07ad05be09583d080b7005c02d416d831a019a0b5c12b092901e63378078827704ec1694167875a0c820b2c18d02e105560be82ad11bd04c621d8154817f04c405f83da82c322bc234415f82560f3a0aec33b07060bc424a40178a0a005a034c4bd04d200fc10e806881ff091415380ff04a5056607382c682870b143794009828600220abc5011185055621f806e820b24f422d8395020905460008990829b0fbc0a640e38a52038a0a6c2f103990346076806301a2027c02e414b918e011201cc01506c600e206cc4b701b105061f1803282770f644b68132827304e40194069833e0c2a005c23d001601a2053c0a7023d04e609c8585003503860b9817b01c211a209cc033092e160c096413787fa21d2003c0070ab1003e007822a820f1044083412b8896041a013c425020d001e0138006818f128406340bb827204aa014c029017503ae26080ea80cf16443b240038006019a070c00301c1034600180d0826b000c31c413380060e8a098c003063d03d600180f4825b000c45d41298006085a091c0030d1904860018298823f000c1ab41198006081a018c003006103f600185f881ef000c40640ed80061cb206bc0030fad033e001881e819b000c14940c980060a5205bc0030f8502b600188248157000c2fd405b8006162a02cc0031055012e00185fe808b000c3f2403380061fd2010c0030f59007e001877e8037000c40b400b837a0a240244005803e02ac29984e7001600140e9821302de01641b3893d0986069c18a88850bb1001600180f71192006c002800b016e1414415881710a21e5433087010c4e1acc3fa85890f59007e00585130e9e15741bd885502c5006e001801b01521f5a00dc0a911921f3c3a9893f0f91001646480250a661434272801f000a00cc2c283f8800b14cc01085d90582143400d85dd0152002c0018585063e0012010c5330042007a019c4cb001602a41f9803306ea0e4c1b38311015a12942c3816c80670fcc2b2820d03ca0204022835106a60cdc188402580061c52010c3150426267200fc50d038d004e001882b103e205c3ca880d0f5a00cc41a86b6802314e44854005820e0b4c001880d0fae1dfc13b882a800715fc00880050afa000c01085f5045e0f52008c0030afa00144a087f30f42247c0bc8591019e03f403b82b10f150016001857d00960d0c2bc857b13061c4c00086e50fe60d8406784ff0aaa004c0088024800700842f984bf0006007c1b58004800715ec2be85790e26008425f847d0ee6012c001878b00861e84000865f0fde18ec0ac81af0cf60634368816300b61fc2001c04b0686008425f847d009215ec00140058afa15e438980210be61e840bc80050af61fbc25f85ab0552091402583430092000c0ba863b02110016010827d051603f42c8800480ef160427f8076809715f40c187dc804b0de43894021819a035c064857d03060334012800b0042004c2bc82dd00961d1a06bc5790d5e1c4a066c0d7019315fc01280c901f200940bc85790e2615fc2c880fd0afa1e843e580010592033434a839a819305e406485910241032601281790af21c4c2bf80c90afa1e843e5800105921a54386839b0c6e235421c83c507ea03b203fc00b020d00ee0a1807e805f00ec01740c9888600962be8981019225042be87250f96247c0bc81190fe600943b983ff0af60ac43f780fd09fe0f7a012c941123e05e401286950d060a8c16482fb023e048615880fc823f137406580408233250448f8179004a1a5434180c90afa1c943e582b10f7a03f43b984dd0082032c35640c9923e05e44a0857d0f960b24392878b0afe1e8412280250d2a19143f985f1097e03243b983ff0b56033c141863b023203f2064c9410afa1f2c3c5857f0f42247c0bc80250d2a19143f980c9097e17c41f685ab05220d2c06c411d80021a0a08cc5910179045e0a082cf05f5022e2928222810f022c0434115833e0d9415288aa815317ac18983150a821caa033c0a900ce0a5a060c56308f21592016c2af0182090c01641138a0e))) (q (q (ReplayFast.packedGroup 6 0x16042348701022a09e411981b908621b8c06740058012000c28280d30042001408c400b8a0a0094006400580b2062405b815100b2147c1b6818d023a019a001c003000a002c2c2800f0022114c24a8012801f000c25b88a306c6005406c87c711221874490888100fa0334007801382661674019400f896e12041f7803d01b60f4405285190181002e001858500660014001800f00161614229813a802301b425b88a30299003e2fb84b711460d8c00a80d90f8e209c448861d090212bc1b482371242083c1db807d0a32014c08880c907de00f404c400b829e17dc1dc845307d6121a002c00b000a00ca005c003000a02fc16940058b0a000e02d800703aa00142b8856d0a0a006c01080ed00b2001c233805b023e034c1f1828101e60d2c0228363002a06944a2800b01ae048c00082c90d2a1bb417d8221027a003c234817b0d6622bc11281090cf619d40898507082e0404368861702c612d40278075093e238c17983cd062e02bc13683c902b6000a007c05b07c60d2c1b18281002a06944a280f3098609fc4768049018606f41e881f50181002e003850501a6004c2fb800a800b141400d802100b2001c02d8009000a04d4089800f01ae0004341816101ae004409b80b6801f00240878006801314140698009001e141400d802101ae016409180ad09fe0f5c0bb88430df61c2438386150e061ba407181710cca090416482350d0e072a007c0090a0a016409180d701a6008400d80ed0aa2091400082c90d2a1c342e286ed0b8602f408d80c5040205ec0be810a8017016c003828107c61414010801b00b203b412280010552197c341800b08d200ac0bd86b5008a19ec33a86d10c2e23e447180cf001e02dc16a84dd00ce23f414d808f031e06440738073010618d433580350396010c0ec81b0801f0d2c1528039002a0cfc2f2823704e20684061400b8a0a016401080010d06016c00383e30986006402680b709ba019c058818d07a2002c17882e3115a07d2004c2f70a0a034c00384670042006c02c80ed00b6002409c80cf02e202e4372870d002e02b403588cf0d0e155c39f84390716049c0ff809511e6018c022866d0752003c02f817b056a0f5a00bc5050272016c00383e30a0a008400d80590552180c1eb86fb02f603c400b8468802717dc02d83e3004e04ac0b5815f012605ba004c05b000e0f8c28280d30036002405680d30042016408c8581022a1bec07880b68013002402d80070a0a008400d805905520f5c0bd80ef08d1002602d80070a0a008400d805901da13fc056800901de11a40bd800104ae00c432f870d083a17142e1888301d6111c104806e801317dc1f180270256120c083826507a1001e004850500b20034010801b00b6001c06b8123004615b402c80f700fe10644598701086204e424d80cf0e0e185438286c30e061ba42b8810902ee05f402a84690d1615bc07681e7008a1ccc18d8047015a004c04583ad118a00ec11380d0808f154429c83e90986120404280710cda178402e4023800a011a003c0090a0a03dc02c800d00fe106400d805b000e015c380870308621ba40108007027215b424e817701aa11a424d8059019e1b1417b857101da02a405681e7008a231c4628157063614940598193056a19b4309809f00e1001e17b856f0ada016403f802109ae001405684ff016a1c0438184310dd203542348013000e079c022400789fe02d43808431093a1bec31e87030dd2106441b88c7118a080400340138832254406e821e8013141407b801b001a01fc02c8023015a02d438286c30e061ba438084310df613fc20c802101da004c06b8123064e05dc02380cf048a01ec37b808b0c260f0c1e0807100e618bc34f8131001211cc1d58166808f012c3a740138a0a016400d8021004602b427f80f7001a01fc05a870102e61c0c37484310df603b402d82f7008e033c03d80130d5623e41e183c102ee01c433681e7008a231c46285250325011e282805b0042003401180f70a86135c17b8059003602b427f807f016a1c040b986850b7a00bc05b810d008a1b1c05a87030dd213fc46288c704020eb438286c30df618f420c81930cda19cc36f864f0a5e018407d895101ba0f74205847301ca051a003c3ad02ae0c6c00340238a0a03dc02c800d00fe106400d8005026a015c38087070c2a10c403f80590832001409c8021048a104c1e083c3019e15440768173093a1adc0bb809700e219c431780a901ae048c30980090b29003628280f70042006c02c80ed01a6003406b8123008e02b427f88430d8e1c04381870708d2189c3748615022e008c2b8811f0c26094413f817d003e248c05085bf059a024439f40238a0a006c006804700b6035c01080ad00b2034c42186fb0e12008c07b40478aa20034055850500b2048c06b80f70042006c02886950e1a011c2b8811f00ca06a4215827f0272033c00f88410c261b140a2809d0e0202842ca8431018e19ba032c0d7003601642348081086501460008058808f141407b800d01ae034c010805b00470d5402c80ed048a000447482c911aa1a0c34a839109ea014401180870111005e00c80b6801b141400d800d01ee008402c80ad09fe034c2c080010d8e1c0434186e50e1a11a42188017022a0614035814a802f034c02c84ff023e02dc2ba863f00c9003628280170272) (ReplayFast.packedGroup 3 0x1a4c43e8709108222cc20f824111060494281810300390006282800b001a11a40018505015a001406b802100b200041f2400d800600142de80fd0a0a035c010805904fe09a401f8069030a007c18282c100021a5423580f7028202ea005c5bd000614140568059000a048c06b802100b6001c00d800907c60a0427f86c710860f5c0b8856d0ade15c41a5861308d21c043838177002a026c13f84310c4e18540fc801f093604fc48b80df062e00a41e4806f082e009c22280dd08c90016002810f0a0a00cc2c28006800b14140198585000a047c00580030a0a008402d80a707c60a041a58015034a006c056805900ee)) (q (ReplayFast.packedGroup 2 0x13fc00280d7001202dc12380e90042210c38086270e0e185435680ff0246050c37d861702b20b0c0aa86850862090c30986c7000e119c063864b0cb2052401b80cb04bd00262828001005e034a000c5bd00061414056800501ae008407680590002048405b81290012090c02080a3092e189c342802d0d2a) (ReplayFast.packedGroup 0 0x5050066162428280330b0a141400080d300fe016400180ad0036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457642 : (runProg 6 (evenMask 217) (s2457642,get4 s2457642 0) p2457642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h28 h29 h42 h52 h61 h64 h107 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457642 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4136,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u7 Z1120 7),Z2276,Z3317⟩,⟨(R u71 (R u70 Z344 70) 71),Z1410,Z2483,Z3572⟩,⟨(R u6 Z648 6),Z1634,Z2765,Z3876⟩,⟨Z872,(R u70 Z1947 70),(R u122 (R u121 Z2977 121) 122),Z4031⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4160,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1163,Z2345,Z3378⟩,⟨Z433,(R u29 Z1482 29),(R (R Z2567 u52 52) u58 58),Z3645⟩,⟨(R u7 Z700 7),(R Z1715 u42 42),Z2808,Z3915⟩,⟨(R u115 Z937 115),(R u71 Z2002 71),(R u122 Z3091 122),(R Z4052 u42 42)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1213,Z2390,Z3441⟩,⟨(R u107 Z513 107),Z1534,(R u115 Z2679 115),Z3760⟩,⟨Z749,(R u115 (R u107 Z1789 107) 115),Z2841,(R Z3957 u42 42)⟩,⟨Z1002,(R u57 Z2081 57),(R (R Z3232 u61 61) u64 64),Z4073⟩⟩,⟨⟨(R u7 Z296 7),(R Z1344 u28 28),Z2424,Z3512⟩,⟨Z580,Z1566,(R Z2721 u61 61),Z3823⟩,⟨(R u1 Z802 1),Z1889,Z2906,Z4000⟩,⟨(R u6 Z1073 6),Z2243,Z3294,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4142,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1129 7),(R Z2299 u61 61),Z3321⟩,⟨(R u1 Z373 1),Z1418,Z2487,Z3591⟩,⟨(R u70 Z668 70),Z1638,Z2771,Z3880⟩,⟨Z896,(R u7 Z1962 7),(R u122 (R u121 Z2982 121) 122),Z4036⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4164,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1181,Z2361,Z3385⟩,⟨Z451,(R u29 Z1488 29),(R u115 Z2630 115),Z3690⟩,⟨(R u71 Z717 71),Z1733,Z2815,Z3923⟩,⟨Z951,Z2023,Z3097,Z4058⟩⟩,⟨⟨Z189,(R u57 (R u29 Z1229 29) 57),(R Z2404 u43 43),Z3469⟩,⟨Z527,(R u29 Z1538 29),(R u115 Z2683 115),Z3774⟩,⟨Z761,Z1830,Z2847,Z3971⟩,⟨(R u29 Z1022 29),(R Z2165 u105 105),Z3245,Z4090⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1370 u89 89) u123 123),Z2436,Z3522⟩,⟨(R u29 Z599 29),Z1578,(R Z2750 u125 125),Z3829⟩,⟨(R u1 Z811 1),(R Z1901 u69 69),Z2910,Z4014⟩,⟨(R u70 Z1091 70),(R u107 Z2253 107),Z3298,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4146,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1146 71),(R (R Z2325 u105 105) u125 125),Z3333⟩,⟨(R u1 Z386 1),Z1422,(R u57 Z2505 57),Z3613⟩,⟨(R u70 Z676 70),(R u65 Z1673 65),Z2782,Z3885⟩,⟨Z903,(R u7 Z1978 7),(R u57 Z3012 57),Z4043⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1189,Z2377,Z3415⟩,⟨Z474,Z1496,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3706⟩,⟨(R u71 Z726 71),(R (R Z1772 u43 43) u51 51),(R u115 Z2833 115),Z3937⟩,⟨(R (R Z977 u28 28) u52 52),Z2034,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4062⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1291 u28 28) u58 58),(R u107 Z2414 107),Z3488⟩,⟨(R Z552 u28 28),(R u29 Z1545 29),Z2692,Z3780⟩,⟨Z777,Z1850,Z2859,Z3978⟩,⟨Z1043,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z3258 u123 123) u125 125),Z4095⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1374 u89 89) u123 123),(R Z2456 u64 64),Z3547⟩,⟨Z613,(R Z1583 u93 93),Z2754,Z3837⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1925 6),(R u57 Z2922 57),Z4020⟩,⟨(R u70 Z1099 70),(R u107 Z2257 107),Z3307,(R Z4118 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4151,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1153 71),Z2332,Z3372⟩,⟨(R (R Z417 u89 89) u105 105),(R u29 Z1431 29),Z2548,Z3617⟩,⟨(R u7 Z688 7),Z1694,Z2791,Z3905⟩,⟨(R u115 Z928 115),(R u71 Z1994 71),(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188),Z4047⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1202,Z2382,Z3427⟩,⟨(R u107 Z504 107),Z1519,(R u115 Z2675 115),Z3746⟩,⟨(R u71 Z732 71),(R u115 Z1778 115),(R u115 Z2837 115),Z3949⟩,⟨Z998,Z2054,(R u122 Z3195 122),Z4068⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1295 u28 28) u58 58),(R u107 Z2419 107),Z3500⟩,⟨Z576,(R u29 Z1550 29),Z2707,Z3806⟩,⟨Z789,(R Z1875 u5 5),(R (R Z2885 u52 52) u64 64),Z3986⟩,⟨(R u6 Z1060 6),Z2223,(R (R Z3263 u123 123) u125 125),Z4100⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1406,Z2469,Z3566⟩,⟨(R u6 Z635 6),(R (R Z1609 u28 28) u64 64),Z2760,Z3868⟩,⟨Z856,(R u70 Z1940 70),(R u122 (R u121 Z2973 121) 122),Z4025⟩,⟨Z1110,Z2262,Z3312,(R Z4122 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4137,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z1124 7),Z2280,Z3318⟩,⟨(R u71 (R u70 Z345 70) 71),Z1411,Z2484,Z3574⟩,⟨(R u6 Z651 6),Z1635,Z2767,Z3877⟩,⟨Z875,(R u70 Z1949 70),(R u122 (R u121 Z2978 121) 122),Z4032⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4161,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1172,(R Z2351 u42 42),Z3380⟩,⟨(R Z443 u42 42),(R u29 Z1485 29),(R u122 Z2584 122),Z3654⟩,⟨(R u7 Z701 7),Z1721,Z2809,Z3916⟩,⟨(R u115 Z939 115),(R u71 Z2003 71),(R u122 Z3092 122),Z4054⟩⟩,⟨⟨Z161,(R u57 Z1220 57),Z2392,Z3443⟩,⟨(R u107 Z516 107),(R u29 Z1535 29),(R u115 Z2680 115),Z3762⟩,⟨Z755,Z1799,(R u115 Z2843 115),(R Z3958 u42 42)⟩,⟨Z1003,(R u57 Z2083 57),(R (R Z3233 u61 61) u64 64),Z4074⟩⟩,⟨⟨(R u7 Z297 7),(R Z1345 u28 28),(R u107 Z2425 107),Z3517⟩,⟨Z584,Z1567,Z2729,Z3826⟩,⟨(R u1 Z804 1),Z1892,Z2907,Z4009⟩,⟨(R u6 Z1076 6),(R u107 Z2250 107),Z3295,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4143,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1130 7),(R Z2300 u61 61),Z3325⟩,⟨(R u1 Z376 1),Z1419,(R u57 Z2493 57),Z3593⟩,⟨(R u70 Z670 70),Z1639,Z2776,Z3881⟩,⟨Z897,(R u7 Z1967 7),(R u122 Z2998 122),(R Z4037 u42 42)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4165,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1184,Z2362,Z3386⟩,⟨Z457,(R u29 Z1490 29),(R u115 Z2639 115),Z3696⟩,⟨(R u71 Z720 71),Z1736,Z2820,Z3924⟩,⟨Z952,Z2025,(R Z3103 u123 123),Z4059⟩⟩,⟨⟨Z190,(R u57 Z1231 57),(R u107 Z2409 107),Z3470⟩,⟨Z528,Z1541,Z2685,Z3775⟩,⟨Z771,Z1846,(R u115 Z2849 115),Z3973⟩,⟨(R Z1027 u5 5),(R u107 Z2201 107),Z3246,(R Z4091 u42 42)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1371 u89 89) u123 123),Z2439,Z3524⟩,⟨(R Z602 u5 5),Z1579,(R (R Z2751 u113 113) u125 125),Z3830⟩,⟨(R u65 Z821 65),(R Z1902 u69 69),Z2911,Z4015⟩,⟨(R u70 Z1093 70),(R u107 Z2254 107),Z3299,(R Z4114 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1148 71),(R (R Z2327 u105 105) u125 125),Z3335⟩,⟨(R u65 Z396 65),Z1423,(R u57 Z2506 57),Z3614⟩,⟨(R u70 Z677 70),(R u65 Z1679 65),Z2783,Z3886⟩,⟨(R Z921 u51 51),(R u71 Z1988 71),Z3052,Z4044⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1194,Z2379,Z3417⟩,⟨(R Z496 u43 43),Z1499,(R (R u115 Z2645 115) u123 123),Z3733⟩,⟨(R u71 Z727 71),(R u107 Z1774 107),Z2834,Z3938⟩,⟨Z978,Z2043,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4064⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1292 u28 28) u58 58),(R u107 Z2415 107),Z3491⟩,⟨(R Z553 u28 28),(R u29 Z1546 29),Z2693,Z3783⟩,⟨Z781,Z1851,Z2869,Z3980⟩,⟨(R (R Z1051 u69 69) u93 93),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R Z3259 u123 123) u125 125),Z4097⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1402,(R Z2459 u64 64),Z3550⟩,⟨Z619,(R Z1584 u93 93),Z2755,Z3854⟩,⟨Z845,Z1926,(R u57 Z2926 57),(R Z4021 u42 42)⟩,⟨(R u70 Z1100 70),(R u107 Z2258 107),Z3308,(R Z4119 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),Z2337,Z3373⟩,⟨Z421,(R (R u29 Z1450 29) u61 61),(R (R Z2562 u52 52) u58 58),Z3619⟩,⟨(R u7 Z694 7),Z1696,Z2792,Z3909⟩,⟨Z929,(R u71 Z1997 71),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u188 188),Z4048⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1204,Z2384,Z3433⟩,⟨Z506,(R Z1529 u93 93),(R u115 Z2676 115),Z3754⟩,⟨Z735,(R u115 (R u107 Z1780 107) 115),(R u115 Z2838 115),Z3950⟩,⟨Z999,Z2059,(R u122 Z3196 122),Z4069⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z1310 122),(R u107 Z2420 107),Z3501⟩,⟨Z577,Z1553,Z2712,Z3816⟩,⟨Z792,Z1880,Z2894,Z3992⟩,⟨(R u6 Z1063 6),Z2240,Z3291,Z4101⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1407,Z2477,Z3568⟩,⟨(R u6 Z638 6),(R (R Z1610 u28 28) u64 64),Z2761,Z3873⟩,⟨Z860,(R u70 Z1941 70),(R u122 (R u121 Z2974 121) 122),Z4027⟩,⟨(R u7 Z1113 7),Z2266,Z3313,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4139,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u7 Z1126 7),Z2283,Z3319⟩,⟨Z368,Z1414,Z2485,Z3575⟩,⟨(R u70 Z661 70),Z1636,Z2768,Z3878⟩,⟨Z880,(R u70 Z1951 70),(R u122 (R u121 Z2980 121) 122),Z4033⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4162,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1174,Z2356,Z3382⟩,⟨Z448,(R u29 Z1486 29),(R Z2590 u113 113),Z3661⟩,⟨(R u7 Z704 7),Z1730,Z2810,(R Z3917 u42 42)⟩,⟨(R u115 Z942 115),(R u71 Z2004 71),(R u122 Z3094 122),Z4055⟩⟩,⟨⟨Z187,(R u57 (R u29 Z1223 29) 57),Z2396,Z3445⟩,⟨(R u107 Z519 107),(R u29 Z1536 29),(R u115 Z2681 115),Z3763⟩,⟨Z758,(R Z1824 u52 52),(R u115 Z2844 115),Z3963⟩,⟨Z1004,(R (R Z2086 u42 42) u43 43),(R (R Z3234 u61 61) u64 64),Z4075⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1346 u28 28),(R u107 Z2427 107),Z3519⟩,⟨(R u29 Z590 29),Z1569,(R (R Z2747 u113 113) u125 125),Z3827⟩,⟨(R u1 Z806 1),Z1895,Z2908,Z4010⟩,⟨(R u70 Z1086 70),(R u107 Z2251 107),Z3296,Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4144,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1139 71),(R (R Z2323 u105 105) u125 125),Z3327⟩,⟨(R u1 Z377 1),Z1420,(R u57 Z2496 57),Z3596⟩,⟨(R u70 Z673 70),(R u1 Z1644 1),Z2780,Z3882⟩,⟨Z898,(R u7 Z1968 7),(R u57 Z3000 57),Z4039⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4166,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1186,Z2366,Z3388⟩,⟨Z468,Z1492,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3701⟩,⟨(R u71 Z721 71),Z1742,Z2821,Z3933⟩,⟨(R (R Z973 u28 28) u52 52),Z2028,Z3158,Z4060⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1269,Z2410,Z3472⟩,⟨(R Z550 u28 28),Z1543,Z2689,Z3776⟩,⟨Z772,Z1847,(R u115 Z2850 115),Z3974⟩,⟨Z1034,(R u107 Z2214 107),Z3247,Z4093⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1372 u89 89) u123 123),Z2446,Z3545⟩,⟨Z607,(R Z1581 u93 93),(R (R Z2752 u113 113) u125 125),Z3833⟩,⟨(R u65 Z824 65),(R u6 Z1909 6),(R u57 Z2920 57),Z4016⟩,⟨(R u70 Z1095 70),(R u107 Z2255 107),Z3300,(R Z4115 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1150 71),(R (R Z2328 u105 105) u125 125),Z3339⟩,⟨(R u65 Z399 65),Z1425,(R Z2511 u51 51),Z3615⟩,⟨(R u70 Z679 70),(R (R Z1687 u105 105) u113 113),Z2787,Z3903⟩,⟨(R Z924 u51 51),(R u71 Z1991 71),(R (R (R (R Z3073 u52 52) u58 58) u64 64) u188 188),Z4045⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1196,Z2380,Z3424⟩,⟨(R Z500 u43 43),Z1500,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3735⟩,⟨(R u71 Z729 71),(R u115 Z1775 115),Z2835,Z3944⟩,⟨Z983,Z2045,(R (R Z3183 u58 58) u61 61),Z4065⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1293 u28 28) u58 58),Z2416,Z3495⟩,⟨Z574,(R u29 Z1547 29),Z2699,Z3801⟩,⟨Z784,Z1852,(R (R Z2880 u52 52) u64 64),Z3981⟩,⟨(R (R Z1054 u69 69) u93 93),(R (R u107 Z2221 107) u123 123),(R (R Z3260 u123 123) u125 125),Z4098⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1403,(R Z2460 u64 64),Z3563⟩,⟨(R (R Z627 u69 69) u93 93),(R Z1586 u93 93),Z2756,Z3861⟩,⟨Z847,(R u70 Z1935 70),(R u57 Z2927 57),Z4023⟩,⟨(R u70 Z1102 70),(R u107 Z2259 107),Z3309,(R Z4120 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4158,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),Z2339,Z3375⟩,⟨Z424,(R (R u29 Z1451 29) u61 61),(R (R Z2563 u52 52) u58 58),Z3620⟩,⟨(R u7 Z695 7),Z1699,Z2805,Z3910⟩,⟨(R u115 Z931 115),(R u71 Z1999 71),(R (R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64) u188 188),Z4050⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1207,Z2385,Z3434⟩,⟨(R u107 Z507 107),(R Z1530 u93 93),(R u115 Z2677 115),Z3756⟩,⟨Z739,(R u115 Z1784 115),(R u115 Z2839 115),Z3953⟩,⟨Z1000,Z2060,Z3211,Z4070⟩⟩,⟨⟨(R u7 Z292 7),Z1322,(R u107 Z2421 107),Z3506⟩,⟨Z578,Z1559,Z2713,Z3817⟩,⟨(R u1 Z795 1),Z1883,Z2896,(R Z3993 u42 42)⟩,⟨(R u6 Z1067 6),Z2241,Z3292,(R Z4102 u42 42)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1408,Z2479,Z3569⟩,⟨(R u6 Z642 6),(R Z1611 u64 64),Z2762,Z3874⟩,⟨Z863,(R u70 Z1944 70),(R u122 (R u121 Z2975 121) 122),Z4028⟩,⟨(R u7 Z1116 7),Z2267,Z3314,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4140,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1127 7),(R Z2297 u61 61),Z3320⟩,⟨(R u1 Z370 1),Z1417,Z2486,Z3589⟩,⟨(R u70 Z664 70),Z1637,Z2770,Z3879⟩,⟨Z892,Z1958,(R u122 (R u121 Z2981 121) 122),Z4035⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4163,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1178,Z2360,Z3384⟩,⟨Z450,(R u29 Z1487 29),(R u115 Z2626 115),Z3675⟩,⟨(R u7 Z706 7),Z1731,Z2814,(R Z3918 u42 42)⟩,⟨Z945,Z2019,Z3095,Z4056⟩⟩,⟨⟨Z188,(R u57 Z1226 57),Z2398,Z3446⟩,⟨Z521,(R u29 Z1537 29),(R u115 Z2682 115),Z3767⟩,⟨Z760,(R Z1825 u52 52),(R u115 Z2845 115),Z3964⟩,⟨(R u29 Z1019 29),(R u122 Z2155 122),(R (R Z3235 u61 61) u64 64),Z4076⟩⟩,⟨⟨(R u71 Z308 71),Z1365,Z2435,Z3521⟩,⟨(R u29 Z596 29),Z1570,(R (R Z2748 u113 113) u125 125),Z3828⟩,⟨(R u1 Z808 1),(R Z1900 u69 69),Z2909,Z4013⟩,⟨(R u70 Z1089 70),(R u107 Z2252 107),Z3297,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4145,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1142 71),(R Z2324 u105 105),Z3331⟩,⟨(R u1 Z379 1),Z1421,(R u57 Z2497 57),Z3611⟩,⟨(R u70 Z674 70),(R u1 Z1649 1),Z2781,Z3883⟩,⟨Z900,(R u7 Z1974 7),(R u57 Z3003 57),Z4040⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4167,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1187,Z2368,Z3412⟩,⟨Z473,Z1494,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3703⟩,⟨(R u71 Z723 71),Z1744,(R Z2832 u51 51),Z3934⟩,⟨(R (R Z975 u28 28) u52 52),Z2033,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4061⟩⟩,⟨⟨(R u70 Z271 70),Z1274,(R u107 Z2413 107),Z3473⟩,⟨(R Z551 u28 28),Z1544,Z2691,Z3778⟩,⟨Z775,Z1849,Z2856,Z3977⟩,⟨Z1037,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3257,Z4094⟩⟩,⟨⟨(R u71 Z312 71),(R Z1373 u123 123),Z2453,Z3546⟩,⟨Z610,(R Z1582 u93 93),Z2753,Z3835⟩,⟨(R u65 Z830 65),(R u6 Z1923 6),(R u57 Z2921 57),Z4017⟩,⟨(R u70 Z1097 70),(R u107 Z2256 107),Z3302,(R Z4116 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4150,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),Z2329,Z3341⟩,⟨(R u65 Z405 65),Z1427,Z2541,Z3616⟩,⟨Z686,Z1693,Z2788,Z3904⟩,⟨Z926,(R u71 Z1993 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64) u188 188),Z4046⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1198,Z2381,Z3425⟩,⟨Z503,Z1518,(R u115 Z2674 115),Z3737⟩,⟨(R u71 Z730 71),(R u107 Z1777 107),Z2836,Z3945⟩,⟨Z988,Z2051,(R (R Z3184 u58 58) u64 64),(R Z4066 u42 42)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1294 u58 58),Z2418,Z3498⟩,⟨Z575,(R u29 Z1549 29),Z2700,Z3803⟩,⟨Z787,Z1866,(R (R Z2881 u52 52) u64 64),Z3985⟩,⟨Z1057,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z3262 u123 123),Z4099⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1404,(R Z2461 u64 64),Z3564⟩,⟨(R (R Z630 u69 69) u93 93),Z1587,Z2758,Z3866⟩,⟨Z854,(R u70 Z1938 70),(R (R (R u57 Z2929 57) u58 58) u61 61),Z4024⟩,⟨(R u70 Z1103 70),Z2260,Z3310,(R Z4121 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4159,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,Z2343,Z3376⟩,⟨Z427,(R (R u29 Z1453 29) u61 61),(R (R Z2565 u52 52) u58 58),Z3632⟩,⟨(R u7 Z697 7),Z1705,Z2806,Z3913⟩,⟨(R u115 Z933 115),(R u71 Z2000 71),(R u122 Z3090 122),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1210,Z2386,Z3437⟩,⟨(R u107 Z510 107),(R Z1532 u93 93),(R u115 Z2678 115),Z3759⟩,⟨Z745,(R u115 (R u107 Z1786 107) 115),Z2840,Z3955⟩,⟨Z1001,Z2061,Z3229,Z4072⟩⟩,⟨⟨(R u7 Z295 7),(R Z1343 u28 28),Z2422,Z3509⟩,⟨Z579,Z1565,Z2716,Z3818⟩,⟨(R u1 Z798 1),Z1886,Z2902,(R Z3994 u42 42)⟩,⟨(R u6 Z1069 6),Z2242,Z3293,Z4105⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1409,Z2482,Z3570⟩,⟨(R u6 Z644 6),(R (R Z1613 u28 28) u64 64),Z2764,Z3875⟩,⟨Z868,(R u70 Z1946 70),(R u122 (R u121 Z2976 121) 122),Z4029⟩,⟨(R u7 Z1118 7),Z2268,Z3316,Z4135⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457642 ok2457642)
