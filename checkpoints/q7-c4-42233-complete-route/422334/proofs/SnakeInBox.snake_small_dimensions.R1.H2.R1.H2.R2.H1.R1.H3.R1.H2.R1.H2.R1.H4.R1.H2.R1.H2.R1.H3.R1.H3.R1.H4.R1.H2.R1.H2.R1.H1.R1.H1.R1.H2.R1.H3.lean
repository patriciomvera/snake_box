import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1821666 : Store4 := (node (node (node (node (node (lf 548883) (lf 12416622761) (lf 15638257833) (lf 126458199326806)) (node (lf 963857191877664914) (lf 1630279) (lf 1777849) (lf 963857191877664914)) (node (lf 10805805208) (lf 5436465223) (lf 3424567) (lf 10805805208)) (node (lf 15906250925) (lf 14564384921) (lf 3375485) (lf 15906250925))) (node (node (lf 1679517) (lf 4094124085) (lf 129758144315562) (lf 1679517)) (node (lf 1269787) (lf 44535120453701) (lf 15973728446) (lf 1269787)) (node (lf 94569275629730) (lf 663631) (lf 3162439) (lf 94569275629730)) (node (lf 401455) (lf 6241869909) (lf 1245208) (lf 401455))) (node (node (lf 10403094675) (lf 34638576148511) (lf 16040943847) (lf 10403094675)) (node (lf 4093878293) (lf 58829979639883) (lf 3195149) (lf 4093878293)) (node (lf 1035927981531660455) (lf 12544308438262711230532) (lf 3359067) (lf 1035927981531660455)) (node (lf 103366442524836) (lf 14967070927) (lf 117659824472116) (lf 103366442524836))) (node (node (lf 117110136348821) (lf 5033746499) (lf 958515) (lf 117110136348821)) (node (lf 6375858207) (lf 5436448837) (lf 3162395) (lf 6375858207)) (node (lf 129204361715875) (lf 122609976533143) (lf 3285391) (lf 129204361715875)) (node (lf 1515577) (lf 1892455) (lf 1523770) (lf 1515577)))) (node (node (node (lf 1597587) (lf 1531963) (lf 1925227) (lf 128657491050586)) (node (lf 18143619768341) (lf 12027736546106405347394) (lf 1007707) (lf 18143619768341)) (node (lf 3422871587) (lf 14027448523) (lf 3391803) (lf 3422871587)) (node (lf 3288719403) (lf 977398781112287384) (lf 3473789) (lf 3288719403))) (node (node (lf 647215) (lf 499741) (lf 893005) (lf 647215)) (node (lf 10404224882845128286226) (lf 128106595147973) (lf 3219847) (lf 10404224882845128286226)) (node (lf 56628540153895) (lf 14027440328) (lf 3162443) (lf 56628540153895)) (node (lf 3691421747) (lf 761885) (lf 100066832859176) (lf 3691421747))) (node (node (lf 1220629) (lf 12819292335) (lf 16040911055) (lf 1220629)) (node (lf 12684861595) (lf 120410416455883) (lf 3162383) (lf 12684861595)) (node (lf 89464347826477860678582280) (lf 14295802005) (lf 3375457) (lf 89464347826477860678582280)) (node (lf 1499191) (lf 1004422578034032798) (lf 128654940913716) (lf 1499191))) (node (node (lf 47832447000599) (lf 1614019) (lf 1007715) (lf 47832447000599)) (node (lf 12819095707) (lf 100344827939109294114947140) (lf 3375401) (lf 12819095707)) (node (lf 1053937981860438178) (lf 48934106603593) (lf 3457393) (lf 1053937981860438178)) (node (lf 3825655849) (lf 108203214782563847118798886) (lf 117661166649416) (lf 3825655849)))) (node (node (node (lf 40134926082057) (lf 105015911211163) (lf 109412288176133265261609034) (lf 40134926082057)) (node (lf 119307280507029) (lf 127008023060679) (lf 1711434936395595836) (lf 119307280507029)) (node (lf 11476983971) (lf 14966972619) (lf 3408193) (lf 11476983971)) (node (lf 16040468655) (lf 12765696388745191309338) (lf 92369177608216) (lf 16040468655))) (node (node (lf 1695919) (lf 103915929829532) (lf 15906472108) (lf 1695919)) (node (lf 120409073901723) (lf 8560262142083443769540) (lf 3449251) (lf 120409073901723)) (node (lf 127005338443943) (lf 1745043) (lf 3391829) (lf 127005338443943)) (node (lf 3691405347) (lf 121510263619740) (lf 119858042454056) (lf 3691405347))) (node (node (lf 46732801155093) (lf 4094107681) (lf 7315726417) (lf 46732801155093)) (node (lf 12684861589) (lf 129207314800843) (lf 3326223) (lf 12684861589)) (node (lf 8560118009301034123400) (lf 12617996333166656798742) (lf 3490145) (lf 8560118009301034123400)) (node (lf 93696104730989123407757334) (lf 1585318752055656480) (lf 117659958689846) (lf 93696104730989123407757334))) (node (node (lf 10256777031044749778962) (lf 1613893) (lf 958549) (lf 10256777031044749778962)) (node (lf 14966841503) (lf 15906480331) (lf 3522857) (lf 14966841503)) (node (lf 7315267629) (lf 48934106505241) (lf 3359091) (lf 7315267629)) (node (lf 31339638497305) (lf 127558852591782) (lf 128656283091016) (lf 31339638497305)))) (node (node (node (lf 13423018121) (lf 104466155389082) (lf 109412288167125515646877738) (lf 13423018121)) (node (lf 7969822190145161576596) (lf 963883583378350274) (lf 1711431637323710524) (lf 7969822190145161576596)) (node (lf 95119098552483) (lf 16040845519) (lf 3547567) (lf 95119098552483)) (node (lf 12819226791) (lf 1810525) (lf 109961363914776) (lf 12819226791))) (node (node (lf 1812111379) (lf 4228341791) (lf 7449960495) (lf 1812111379)) (node (lf 2214830107) (lf 8560262142083443769480) (lf 3383707) (lf 2214830107)) (node (lf 127005875298467) (lf 1794243) (lf 3359063) (lf 127005875298467)) (node (lf 1482805) (lf 6376087583) (lf 100067638165556) (lf 1482805))) (node (node (lf 99516071190675) (lf 1441184869865881632) (lf 1657384043480219696) (lf 99516071190675)) (node (lf 2214846487) (lf 1053962173398212802) (lf 3277077) (lf 2214846487)) (node (lf 58827831894059) (lf 14564384967) (lf 3408231) (lf 58827831894059)) (node (lf 104465954168982) (lf 6913024067) (lf 128655075131446) (lf 104465954168982))) (node (node (lf 100615985488019) (lf 1459208065542299714) (lf 7986798647) (lf 100615985488019)) (node (lf 2214830105) (lf 15906480325) (lf 3473717) (lf 2214830105)) (node (lf 11611234469) (lf 5973286937) (lf 3252619) (lf 11611234469)) (node (lf 12416639157) (lf 7047274569) (lf 126458065109076) (lf 12416639157))))) (node (node (node (node (lf 548899) (lf 12416622745) (lf 128108608430249) (lf 128657222615126)) (node (lf 963870386017198226) (lf 56630687899719) (lf 15638143161) (lf 963870386017198226)) (node (lf 1335331) (lf 5302214727) (lf 3506487) (lf 1335331)) (node (lf 12684992677) (lf 14564368585) (lf 3391869) (lf 12684992677))) (node (node (lf 1679533) (lf 4094124077) (lf 130857655943338) (lf 1679533)) (node (lf 50031738724379) (lf 57729259986953) (lf 3162371) (lf 50031738724379)) (node (lf 98967590576290) (lf 663629) (lf 3342663) (lf 98967590576290)) (node (lf 401453) (lf 761941) (lf 126454038577176) (lf 401453))) (node (node (lf 1220755) (lf 12819325111) (lf 131407411994831) (lf 1220755)) (node (lf 6241361941) (lf 58829979607107) (lf 3244301) (lf 6241361941)) (node (lf 1384489) (lf 12544308438262711230484) (lf 3391835) (lf 1384489)) (node (lf 103366442524820) (lf 14967070879) (lf 119858847760436) (lf 103366442524820))) (node (node (lf 954848893111279762) (lf 6644359235) (lf 1007735) (lf 954848893111279762)) (node (lf 10805829783) (lf 6241787981) (lf 3244315) (lf 10805829783)) (node (lf 129205167055019) (lf 999917878962077846) (lf 3342703) (lf 129205167055019)) (node (lf 3825655861) (lf 56631493189671) (lf 126456320278586) (lf 3825655861)))) (node (node (node (lf 1597603) (lf 94905178124558541550665770) (lf 61030076801099) (lf 1884262)) (node (lf 13745439023113) (lf 127007083520195) (lf 1007675) (lf 13745439023113)) (node (lf 3422904355) (lf 14966989007) (lf 3522875) (lf 3422904355)) (node (lf 7449485359) (lf 1794139) (lf 3506557) (lf 7449485359))) (node (node (lf 148439304618014) (lf 103916399665325) (lf 892973) (lf 148439304618014)) (node (lf 10404368998033204142098) (lf 128106595147913) (lf 3227907) (lf 10404368998033204142098)) (node (lf 100616656707747) (lf 1761493) (lf 3260747) (lf 100616656707747)) (node (lf 3959857203) (lf 6241820749) (lf 109962437656616) (lf 3959857203))) (node (node (lf 46730922074131) (lf 12819292319) (lf 16040911023) (lf 46730922074131)) (node (lf 10805813397) (lf 129206509478091) (lf 3211535) (lf 10805813397)) (node (lf 128104447402149) (lf 990910679573102740) (lf 3408225) (lf 128104447402149)) (node (lf 93696104730989123407855654) (lf 6376071249) (lf 102266795671606) (lf 93696104730989123407855654))) (node (node (lf 47832446984211) (lf 13624729795) (lf 1007667) (lf 47832446984211)) (node (lf 14966579355) (lf 14027432139) (lf 3424553) (lf 14966579355)) (node (lf 1053944579064430763) (lf 48934106603545) (lf 3482023) (lf 1053944579064430763)) (node (lf 3825655833) (lf 108203214755541699262988326) (lf 119860189937736) (lf 3825655833)))) (node (node (node (lf 145140366901257) (lf 104466222637226) (lf 109412288176133265261609002) (lf 145140366901257)) (node (lf 119307280507017) (lf 127007486173379) (lf 1711434936395464764) (lf 119307280507017)) (node (lf 93469629776035) (lf 16040714443) (lf 3440961) (lf 93469629776035)) (node (lf 11745452199) (lf 12765696389844702937114) (lf 98966247473176) (lf 11745452199))) (node (node (lf 13825851550) (lf 1564735) (lf 1957999) (lf 13825851550)) (node (lf 120409073868947) (lf 7969930299079227113608) (lf 3482023) (lf 120409073868947)) (node (lf 127005875314855) (lf 1794263) (lf 3424597) (lf 127005875314855)) (node (lf 3691405331) (lf 1826911) (lf 1376296) (lf 3691405331))) (node (node (lf 46732801187861) (lf 1441185969646010416) (lf 1657385143260479568) (lf 46732801187861)) (node (lf 14832607389) (lf 129207314768067) (lf 3178773) (lf 14832607389)) (node (lf 8560118009301034107016) (lf 12618104422856315822102) (lf 3514795) (lf 8560118009301034107016)) (node (lf 105015777091751) (lf 1585318751787155488) (lf 119858981978166) (lf 105015777091751))) (node (node (lf 100615985504407) (lf 42336097181763) (lf 958517) (lf 100615985504407)) (node (lf 8191210140627843104918) (lf 14027432133) (lf 3260715) (lf 8191210140627843104918)) (node (lf 4094009381) (lf 5973385289) (lf 3391859) (lf 4094009381)) (node (lf 3825541145) (lf 1071984270166769830) (lf 117661971955796) (lf 3825541145)))) (node (node (node (lf 13423149193) (lf 1548349) (lf 130857723322570) (lf 13423149193)) (node (lf 7969822186296669536392) (lf 1035941177416278210) (lf 1958111) (lf 7969822186296669536392)) (node (lf 99517145063587) (lf 8781650092566125297862) (lf 3178821) (lf 99517145063587)) (node (lf 16040452263) (lf 6241869909) (lf 116558433779736) (lf 16040452263))) (node (node (lf 1812127763) (lf 4228309039) (lf 7449927759) (lf 1812127763)) (node (lf 1946378261) (lf 8560262142083443753096) (lf 3178761) (lf 1946378261)) (node (lf 127005875364007) (lf 1794195) (lf 3408215) (lf 127005875364007)) (node (lf 93091568025198314593337380) (lf 6376054863) (lf 102266661453876) (lf 93091568025198314593337380))) (node (node (lf 117110136283283) (lf 1597507) (lf 974965) (lf 117110136283283)) (node (lf 4228128799) (lf 1679437) (lf 3211543) (lf 4228128799)) (node (lf 58827831861283) (lf 122610110881991) (lf 3424615) (lf 58827831861283)) (node (lf 101167352037526) (lf 6913024035) (lf 116560715481146) (lf 101167352037526))) (node (node (lf 118209782145171) (lf 117111747322053) (lf 7986667575) (lf 118209782145171)) (node (lf 270365) (lf 15906611405) (lf 3506485) (lf 270365)) (node (lf 12684992683) (lf 14564384981) (lf 3449251) (lf 12684992683)) (node (lf 101717107875993) (lf 7047274537) (lf 128657088397396) (lf 101717107875993))))) (node (node (node (node (lf 141841429446674) (lf 12416524441) (lf 15638012073) (lf 1785946)) (node (lf 963870386419851410) (lf 56630687883331) (lf 15571026104) (lf 963870386419851410)) (node (lf 2885984291) (lf 6375989323) (lf 3522871) (lf 2885984291)) (node (lf 15906218149) (lf 14564368537) (lf 3416479) (lf 15906218149))) (node (node (lf 13691617436) (lf 499765) (lf 1941613) (lf 13691617436)) (node (lf 50031738740763) (lf 99135754527527676485877828) (lf 3187075) (lf 50031738740763)) (node (lf 98967590600869) (lf 663625) (lf 3424585) (lf 98967590600869)) (node (lf 401449) (lf 6241820701) (lf 128653061865496) (lf 401449))) (node (node (lf 10403111059) (lf 12819325103) (lf 16040943823) (lf 10403111059)) (node (lf 10805813403) (lf 12175256455500821782594) (lf 3260685) (lf 10805813403)) (node (lf 89464347826477860678582308) (lf 12544308438262509764628) (lf 3440987) (lf 89464347826477860678582308)) (node (lf 101167217803412) (lf 14967038159) (lf 1474612) (lf 101167217803412))) (node (node (lf 954862087519248530) (lf 6644392003) (lf 974947) (lf 954862087519248530)) (node (lf 12819112095) (lf 6241755205) (lf 3277083) (lf 12819112095)) (node (lf 129205167022243) (lf 1777753) (lf 3375473) (lf 129205167022243)) (node (lf 31339772813353) (lf 61029808136231) (lf 128655343566906) (lf 31339772813353)))) (node (node (node (lf 13020446866) (lf 94905178124558541550665754) (lf 61030076801067) (lf 1917034)) (node (lf 84628054252200188107210772) (lf 118211393167559) (lf 8255135803) (lf 84628054252200188107210772)) (node (lf 11208532131) (lf 16040730831) (lf 3350935) (lf 11208532131)) (node (lf 4228243495) (lf 12765696389844770185290) (lf 3539325) (lf 4228243495))) (node (node (lf 1433759) (lf 103916399665309) (lf 15906717900) (lf 1433759)) (node (lf 102815008792731) (lf 128106595131529) (lf 3326211) (lf 102815008792731)) (node (lf 127004935774371) (lf 1794261) (lf 3457357) (lf 127004935774371)) (node (lf 3557187619) (lf 121510666338508) (lf 116559507521576) (lf 3557187619))) (node (node (lf 46732801122323) (lf 860289795624386718) (lf 1076488969238724782) (lf 46732801122323)) (node (lf 12684894365) (lf 129207314784459) (lf 3244303) (lf 12684894365)) (node (lf 8560081976655523119240) (lf 1761367) (lf 3440993) (lf 8560081976655523119240)) (node (lf 93696104730989123407855638) (lf 6376071201) (lf 109963377180726) (lf 93696104730989123407855638))) (node (node (lf 47832447049751) (lf 1630403) (lf 811059) (lf 47832447049751)) (node (lf 12819095703) (lf 13758980293) (lf 3457321) (lf 12819095703)) (node (lf 1417261) (lf 5973401673) (lf 3506545) (lf 1417261)) (node (lf 3825639465) (lf 130857454854342) (lf 1638472) (lf 3825639465)))) (node (node (node (lf 110512261243017) (lf 104466222637210) (lf 109411845445267746617638954) (lf 110512261243017)) (node (lf 6789122479188201341064) (lf 127008023044291) (lf 1711434935858593852) (lf 6789122479188201341064)) (node (lf 1351717) (lf 14966972615) (lf 3473729) (lf 1351717)) (node (lf 12819226795) (lf 14832853147) (lf 100065759117336) (lf 12819226795))) (node (node (lf 1204243) (lf 4228341815) (lf 7449960551) (lf 1204243)) (node (lf 837756402579759250) (lf 8560226109437932765320) (lf 3514795) (lf 837756402579759250)) (node (lf 100617059360931) (lf 1761475) (lf 3490133) (lf 100617059360931)) (node (lf 3959840803) (lf 6376087639) (lf 126455112319016) (lf 3959840803))) (node (node (lf 10182836931263069331474) (lf 1441185969646010400) (lf 1657385143260479536) (lf 10182836931263069331474)) (node (lf 1302559) (lf 981897982156300482) (lf 3195157) (lf 1302559)) (node (lf 1400875) (lf 12618104419557713690646) (lf 3539297) (lf 1400875)) (node (lf 101717107859607) (lf 1585317652275527712) (lf 1490998) (lf 101717107859607))) (node (node (lf 118208171548823) (lf 46734143692867) (lf 7852433461) (lf 118208171548823)) (node (lf 1318945) (lf 15906513101) (lf 3457327) (lf 1318945)) (node (lf 7315365933) (lf 5973385241) (lf 3424627) (lf 7315365933)) (node (lf 101717107974313) (lf 130857387475110) (lf 119860995244116) (lf 101717107974313)))) (node (node (node (lf 147339658756124) (lf 4094124085) (lf 130857723322538) (lf 147339658756124)) (node (lf 7969822190145161576584) (lf 1035945575865442498) (lf 1958079) (lf 7969822190145161576584)) (node (lf 99517413499043) (lf 1712209) (lf 3227973) (lf 99517413499043)) (node (lf 16040583343) (lf 761947) (lf 117657945423896) (lf 16040583343))) (node (node (lf 3422773267) (lf 4228309023) (lf 7449927727) (lf 3422773267)) (node (lf 4093878299) (lf 1663051) (lf 3211529) (lf 4093878299)) (node (lf 819750800968704162) (lf 981902380739608722) (lf 3424599) (lf 819750800968704162)) (node (lf 93091568025198314593337364) (lf 6376054815) (lf 109963242962996) (lf 93091568025198314593337364))) (node (node (lf 99516339658901) (lf 4765294659) (lf 1007733) (lf 99516339658901)) (node (lf 4228112411) (lf 5167996997) (lf 3277079) (lf 4228112411)) (node (lf 10994736874783114616866) (lf 14967038151) (lf 3539303) (lf 10994736874783114616866)) (node (lf 855785096552431766) (lf 7181459523) (lf 117660227125306) (lf 855785096552431766))) (node (node (lf 118209782210711) (lf 116561655931074) (lf 1908953) (lf 118209782210711)) (node (lf 270361) (lf 8707854109071898132676) (lf 3359031) (lf 270361)) (node (lf 15906218155) (lf 14564384969) (lf 3187075) (lf 15906218155)) (node (lf 12416639145) (lf 7047028777) (lf 119861129461846) (lf 12416639145))))) (node (node (node (node (lf 1335443) (lf 833265998702641304) (lf 128108541313192) (lf 126458467762266)) (node (lf 1253401) (lf 56630687948871) (lf 1007723) (lf 1253401)) (node (lf 6644080675) (lf 7449731147) (lf 3359035) (lf 6644080675)) (node (lf 15906349229) (lf 14564270233) (lf 3441021) (lf 15906349229))) (node (node (lf 647199) (lf 499757) (lf 893035) (lf 647199)) (node (lf 50031738707987) (lf 99135754527527676485877768) (lf 3195139) (lf 50031738707987)) (node (lf 1368103) (lf 14027440332) (lf 3490121) (lf 1368103)) (node (lf 11879694508) (lf 761933) (lf 98967321215016) (lf 11879694508))) (node (node (lf 1237139) (lf 12819325087) (lf 16040943791) (lf 1237139)) (node (lf 10537361557) (lf 12175328513094859710530) (lf 3326221) (lf 10537361557)) (node (lf 89464347826474012186542088) (lf 14564368533) (lf 3539291) (lf 89464347826474012186542088)) (node (lf 103366241058964) (lf 14967038111) (lf 126455917625396) (lf 103366241058964))) (node (node (lf 1237015) (lf 13624713411) (lf 974899) (lf 1237015)) (node (lf 10671579287) (lf 7315497029) (lf 3178789) (lf 10671579287)) (node (lf 837765199746654370) (lf 5973401685) (lf 3408241) (lf 837765199746654370)) (node (lf 31339772813337) (lf 108203214782563847118798918) (lf 116561655005256) (lf 31339772813337)))) (node (node (node (lf 1122313) (lf 105016045559963) (lf 61030076604459) (lf 1122313)) (node (lf 84628054252200188107210760) (lf 127007486189767) (lf 1711434936395595868) (lf 84628054252200188107210760)) (node (lf 11476967587) (lf 13893198023) (lf 3375425) (lf 11476967587)) (node (lf 91277957943850287122169894) (lf 12765696389844770185242) (lf 3383707) (lf 91277957943850287122169894))) (node (node (lf 1695903) (lf 103916332482716) (lf 15906717868) (lf 1695903)) (node (lf 120409073885339) (lf 128107132035209) (lf 3350935) (lf 120409073885339)) (node (lf 100617059377319) (lf 1745091) (lf 3375445) (lf 100617059377319)) (node (lf 3959873587) (lf 121510666338460) (lf 117659019165736) (lf 3959873587))) (node (node (lf 46731190542357) (lf 4228358177) (lf 7449976913) (lf 46731190542357)) (node (lf 14832378013) (lf 129206509461699) (lf 3260687) (lf 14832378013)) (node (lf 8560118005452542083208) (lf 12618104422856315822150) (lf 3473761) (lf 8560118005452542083208)) (node (lf 93696104703966975552176150) (lf 1585318752055656528) (lf 116560447045686) (lf 93696104703966975552176150))) (node (node (lf 10256632915856673923090) (lf 1663171) (lf 13651140118578578866226) (lf 10256632915856673923090)) (node (lf 14966579351) (lf 14832738507) (lf 3506473) (lf 14966579351)) (node (lf 3288703013) (lf 5973401625) (lf 3539313) (lf 3288703013)) (node (lf 3825639449) (lf 130857454854310) (lf 126457259802696) (lf 3825639449)))) (node (node (node (lf 11275534473) (lf 103366643761306) (lf 109412288176133265261412394) (lf 11275534473)) (node (lf 7969714099905612644488) (lf 127008023109831) (lf 14020074998952721350716) (lf 7969714099905612644488)) (node (lf 1315075283132653602) (lf 16040714439) (lf 3522881) (lf 1315075283132653602)) (node (lf 16040452267) (lf 999920078253801626) (lf 102264782405656) (lf 16040452267))) (node (node (lf 1543675923) (lf 4228341807) (lf 7449960527) (lf 1543675923)) (node (lf 981871590655615122) (lf 8560262138234951729288) (lf 3547567) (lf 981871590655615122)) (node (lf 127005338427555) (lf 1761427) (lf 3539285) (lf 127005338427555)) (node (lf 3959840787) (lf 6376087631) (lf 128654135607336) (lf 3959840787))) (node (node (lf 10182981046451145187346) (lf 1441185969377509408) (lf 1657385142991847472) (lf 10182981046451145187346)) (node (lf 2214846491) (lf 1053955576194228418) (lf 3227925) (lf 2214846491)) (node (lf 58827026571307) (lf 14967054551) (lf 3359079) (lf 58827026571307)) (node (lf 104465954168998) (lf 7181492323) (lf 126456051843126) (lf 104465954168998))) (node (node (lf 118209782161559) (lf 46734412161093) (lf 7986798679) (lf 118209782161559)) (node (lf 270367) (lf 14832738501) (lf 3424565) (lf 270367)) (node (lf 11879686315) (lf 48933972287513) (lf 3506547) (lf 11879686315)) (node (lf 101717107974297) (lf 1908841) (lf 1736788) (lf 101717107974297)))) (node (node (node (lf 1417373) (lf 499771) (lf 1071986469458493610) (lf 1417373)) (node (lf 7969822190145161560200) (lf 1646665) (lf 1827007) (lf 7969822190145161560200)) (node (lf 99517413531813) (lf 5436465225) (lf 3342661) (lf 99517413531813)) (node (lf 3288719405) (lf 6241869853) (lf 119856968712216) (lf 3288719405))) (node (node (lf 10134659219) (lf 34638576148527) (lf 13503516619794991923246) (lf 10134659219)) (node (lf 4093911069) (lf 58829979623499) (lf 3178765) (lf 4093911069)) (node (lf 1035923583082487970) (lf 1744981) (lf 3490135) (lf 1035923583082487970)) (node (lf 93091568007182266614972436) (lf 14967070935) (lf 116560312827956) (lf 93091568007182266614972436))) (node (node (lf 117110136316053) (lf 5033730115) (lf 958563) (lf 117110136316053)) (node (lf 6375596059) (lf 7315497035) (lf 3424537) (lf 6375596059)) (node (lf 129205167038635) (lf 14967038103) (lf 3457387) (lf 129205167038635)) (node (lf 104465886920854) (lf 7181459491) (lf 119859250413626) (lf 104465886920854))) (node (node (lf 819742003801809042) (lf 116561924366530) (lf 1908921) (lf 819742003801809042)) (node (lf 10805821596) (lf 5436465227) (lf 3408183) (lf 10805821596)) (node (lf 11879686309) (lf 119311441666201) (lf 3219847) (lf 11879686309)) (node (lf 12416639129) (lf 15638257865) (lf 1753174) (lf 12416639129))))))
set_option maxRecDepth 524288 in
private def p1821666 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14f238ac13503ad05560aa841c8e27087c07e82548dab0e8c36a40e181c20eec30a47118b1615441e8470f806e0d4a18fc31f07a500ee01d83528e1b01341a1470b8222059a279c4fb0685057605584f302b91c2610e80f704a9135e26b84cc8e0f0dd430f470580ee0762381c1a50a851c061638529097d1bfe2a4856c8dfb0d9c1b685e68df706940f682528df30c5c14c46f58bfe0ed4302430186ce17fa150c1a50a81001613c80050a3d098e131830106860d0402682a105c21bd237bc4ab09c51bd613c851b0a4212941ed82888a470c0c14480050a451bce2e183b50b811bc62fa83b50be51bbe0d781ca8d630f14358430b86160c5415c46ed846a087c129442f82ca10ba375c32306421302374c13707e9179624584870bc91b9e2d186bb0b311b9624484870c111b3e1ce8608882310d4208469b81de0202336c503039d18fe31f85a903d6164231fc1f303d216522c7c4270c1916161ce86048aff167c03485d28af701ec0ec45798912122c2ef4573800e15ca2bbc4e70b8915d620d817d086115ce02d8571838a070c0c181208ad70e0c2b0c3ff0909154e11a81e904a505f620d817d0845150623c85408a8703f40f982588a8306bc11a81e90252072c286c4fd04a5125e1b38496803b143400e40058a1a0012256c561095914ae2b0852a895715e425544d78af2135a26ac57f09a9131e2bd84c68a7f16142b9452d8b0a150a284c5850a1113162c784c48a33163c2a0450b8a32142a27ac5530a7d0ba62b582e8831f15ac0c7446f8aee11ba263c57508dd13162b8846e85d314b4174418f89ea063a00ec4c70039130e261801c895b131400e4005895a0012255c4ab0009125e238849686e311ec1b8457d840a1b3a273c4730d35128e239863e824705e409141d183a2049c33683f2822f0f641ed8005022e128c2be84e68dc703f40f782548dc3034c1d886df804608c236ec2d108351b6e16884430835157e2b5855e89ef15ec27b44c981d60852015c4c900551b6624386d7884e124236ac39d0be9129e25380048a3b15e428e46d38082031c0324123821e048a368c11104251b3e00a838701391b36244839d091d184630886128d9705941094565884e17ea2abc4530aca155a364c0ef00651b1e22a84910d8b160c2b3442f8432084c0648622885b10b4011842e8a4315f429046c38266075a360c5cb08f6177235fc13903bd02fe2c3854d0752124c05f83d086e301a41b883548d7b07fc03b86bf013a0aac35e46bf819603fc07281d88d7b0d8c24f81d88d770c9421a83f9084e114a35cc36706811ade0e281c101a2018a35ac21f0bc91ace0f481af046a072a2b9c57308dd1ac61e380328d5f06ac0d485ca85af0e5c13782d6899315f426444dd8b8a11d42fb44cf805601bc267856109b91ab60d581ba8d5706a431446a9834a1162353c48f0ca20d02299c57b0a65137e2bd84de8d4b081c24245258af61492282c5190a09145629a85148adb0db42b646a3825a0fba2b4c22508e6124a29ac56b0ad113ee29a84fb03790cf6003800b06791336266802a8aa3154c2a846a1890e109c247469f81fa19fc34ec54907a11a6e2458221092512ce24584b28a9313442a446998c7a16022b2c58f0ac91a5e02f809e8d2b0f4424986938b06152a348c1ff01391a3e0d481ba896b12d42a8468d86fa1212345c3750d1303f41e841bf80a206fa343c12907d11a161b9856d864a0f3a280c57b0a01156e2bd855a896b19c425a856c8a0714fc2a985028cff11ec33f4683834a0522340c4750c3d19fe03483528cfb069422a467b867602d233cc1fd03b519de09c83f48a2f04e41f844b7896e145a24bc3a30686194424b467583f20702339c32508a519c619284588cdf08d40e644a78afe129a260c4c1005519b6140835487cf0a0c19284530aca163c23b83e68cd706a40e644bf897e007230fc05106851296252861e8cd30a0c1a746478b16191c1a1466780a206f2294c57d0a51199613382ed04fd198e08681d503891986099815085ef0bdc13f465f8bda0ff42d9465d851e0fb232dc4490065196609581da8caf04e40ed453d85020fd229cc57b0a7913462c78538895f00ac25784d08cab088410645318a6216142a5465383f21212278c4b709e113ae2bd84ea896312c427b4651896214ca327c13307dd193612182148c970a441f6450f833200ca27ec4fd0b1e143a270c57d09c113e6202852689db07e40ec44b3843e124a0a3c4f9028e12cc27645838b0a160a324c37b0909191e25a853489f7154c27d46458b0a14c2293c2010909141e1ce8492897312e428344ef89de12d4293464384960924019464183f2076a279c4e50ac213ca31fc1ab044206ea31ec58f0aad0b1612f82dd058a09e4294857d0a3518d618b86348c77112c18b80328c7305942114637825a10041f84635833a00ca274c1450aae163c2744633848e18c612280328c2f185c002462f80920d0a316c247078e1282315c10101e518a603481cc8c4f04a40e5462586760ce40064623883a108c0c382f10049132e22384450065130626584a9803a12a42604621886a0fa230fc4a300091876002801d094615f425f461b8b1e13f21f3c55707cd186623b83e68c2f00ac253857f09951856265802a896312c42c34613866a0cdc0064611825a0fc2307c11b0389) (q (ReplayFast.packedGroup 6 0x82a404c4b30bc102d619680b4900f179417b88058a2217842ea88038f2616ca17bc58f100502d605a833905ed200e2c1848e8fbb06ac3ee47278ba21c9c2d748018b8e16f42e4877f0b7d1ffe018824c8ffb00fc006405b80b600323fdc07b00191d2620087488c4304a431040b5816a18923fac04501021fd404f46318042008c117435b844a1712154c35b053102d619680b5055219943fd80f10c611fee1cb80b10c6102d6005827f0cca1fe40108007016a127c1cb47f981e203a41cb47f7823a00923fac0c7016919560d5865480cb026c04e80cb00c90fa61eb83e88fe717ec1eb85f88fe30e8c2fb47bf84021efa3f7c20103811b9e37385a48fdb18341eb860a85530cb400583c10cca127415447eb88e217da3f4c7e906ce0dbc2cd47e98be60dd42ce47e78fce11ec23c86008fcf174423b85d685530cb413f827d05e60aa418d47e581da039c10c424181ce0114042423f847e090430a47e3888212823f0c19902790ad633282b48fbf03ac10c84c902f605a23d6c7570df50d8609d81df0f5a0d8437447dd84421e44106c50b04191f6e1cd87068fb3092c01943f388920fca3eac07d0f8d1eb63b087ad0f8e1f54006476184961d823ebc22504a91f5614a83f48fa71afc30947d1834a1b1a3e7c21f0e2614442c1850682ff05440a7817f034d1f3622284a0825f07d409747cb8d6e018c00f81208f9304ec12481d68f8f112422580328743090c25042a585c60a9202ec05d03850e461d0839082fb108c0be870a8f8b0cec00647c3880a0e0c0fe84848f8309243a347bf8236070237cc3ef0df20fc2260c32b0bfd05860b0803282e70afc260416f82e605ba3dec4730b89141e1c585790a0d0fce14783f28f770ed430c47b9819a0a1a3dbc33700fd1ed60c180d381a608ba3d9c7570f111cbe0ed83f10e5e0fba3d8c6c508a5132607884c88337066c09e426b861e09ac16a47af88020fba3d6c07b03bd1eae00480808e8f112c25041a3844e068c12940df87220e3406f87468f5304ec1f747a78b7606bc2dc47a586ce0ed41e7466f83c619ba3d1c725091d1e86076824c8763007c1d8473d8b72164c2dd830983d608d438942eb86120bac19341ef86ea03f439e8706825f04bc0eb408d80a207bc046479f83fa0864088813e8f3b0adc15c82f304fd1e6e212841b0b1d1cbe07686348d57066c01943af8daa123a0f3c1e70d550eb61d68021075d098e22f82628d4f121c353436b88ee1cba044c36b01111cd60d5873489f711d427d46ab88f61aaa30fc1ef0c3d0c7e1b6831e896311cc258472b89161caa383c4750e0d0e7e246839e8a470984291479189161e4230bc3f90c2d1d4e23887528e1b11d4386479988820fd2385c1930e15059e0878166839f01140e7465d8cba00ca3b1c0450ec51e5e10d804903851e5623982250d1f078c347426f84de0b520dfc24303ad051e23a8011028e06fa3c3c6b70f0e001c3ad4793843e154a3c8c473044212423c7c10f02411c2609581d68a8308cc38483d0895f087c2a0443f895e10fa3c6c00b053105d624081d882e305c40ba825887570434090427788e20eac13b83408ed706843b5478b8856068c22a47898916087c2484787838a00fc35b4785844a06f2353c42708e21a9a3c1c75704a91e061d186a08eff11c435d83a30ace160c350477d813e027401f80848eb7076c3ad81d88ef705942104563838a070406885628ef307043bbc22b045a00922b1c187004912be25785628a4f100429347758402080c00b468186d61a023b9c2fb01a60092098c13107dd1dc61f783ed051604e4006452b858e14ac272469b808e1a6a3b7c1a903c6072a1d2c0fb074a0f423b6c1d703b603b404047278c02177423c87268ed7068c260425d84ba0d3a3b4c51b04f10bb617682d482cf05e40b347678386071c10081208ecb14d433844b1844a1262251c4b109451d8e07380808ec301f40ef408d81fa02323afc3b506a51d761d183408eb7066409f475988e6069411286c68eaf160c288461d84ea18720e8c47b0a0214e40e8475588e20e8424484928ea70e841a14751834a1d3e192845682df05bc129474d82c6091410c406d88f606a40f1823d00da0732071c0e301091d2e20084848c3f0894239805107460dd4279431f87760c7a27dc05106d613ec30f4749827a0fd23a3c03901511d161d5848e8e6b014439a47098766128211cc2390e110b8e17082e306811d0e1da856c8aa706942a9461785060f5c30b462988f618a23a0c09f0136038c07f473f8c321524342473d8a620f4239dc40509091c9626285808cd31c9412a461988ee19a230bc4350c310a1e02f81c2850b0a1414386168e7308540bd82188543087c15040f9845203e412c473783f2075a39ac47504420e842794733878a112425041cf81ce01fa0c6c1cd031a073a310c3d70c411cc62c085190719142e285858c8ccf07bc33343dd87ba185a152c27705491cbe1b686688e5b1474261472b844610ac24840898a7214cc1a9808906851ca60f980fd04ad1c9e09486ee8e4b12dc2aa40c381f6030c1e847238b0613fa258c4b109cd1c8625881bc8e3f139c34983ce8e3b0e74273471b8ada17b238bc3ff0c9515861c385608d2301dc1c086908df7087437d4331866200321cfc39f0e2d1c6610e86e28e2f028c1c7453d824e) (ReplayFast.packedGroup 6 0x125a059c67f016500a630684870d6616242c585350abe154427e8028816718cc142803305a602cc3a642858162199431240298a72182c23b87ed058a131c01483bb035a0a12279c387080b101427942d3888e058c33d82d3084519fe16884450c721892142c477069e1c3c14242c58c1a163c35d82c50821140e0f282fa88cb07643cf81de86d306a42ea42e386ce0f6c1ec846508be11a410f83a30926161c2c585330a721544346834306d20d4c1e7803705c600120dbc5a10baa19fc2818062836b0d9c1d18471091612cc2c3858b0a6614e426385510d1a0d0c12e81b7036a0e941e884a501fa134c02a47138d261a12388c0fd0e2102ae0d780ab0cfd11d623a85a08df710d42fd466784121f3a03dc00700f50d86124836081e303c4333462187f61882346c3670d191af623887fe89070e1c35e446188c2120a070c1e301c11b7624587d08daf1f9c41c450b8356142a35ac5e50d691ace24386d68d37039c3fa436188960d82333c02d0fbd11d623a86668d0f11e4343462188f21882346c4710eb90e4624483908d030e6c3d2466f835219ba1b4c3690c3119ee223883a8cab11e4359462f891619521afc36d0f750aa618a82a885db0d7c34d426784ce0bb230bc1870ee5139e0d584750746122c39284e68adf1c24095824902fd13f61de80f781ee0f4221dc43b0c2913ee40e85d689e317cc2cd80630b9d0ac61fc83fb0b5509fe0f181eb0b250956278856e83130954250411d9026173c2cd81eb0be6173c2cd8713011713f4031c1af03d60622029c281063a0ac2007c053001e07e4100827f0c15003e02987eb011612141b2860b0bee1fc440485870ab6018c1c083870bfe17b430b83f90c1a003c08e827e80c71fac3f888090b1a12dc2c585510bc212141b285a101fa0c241ea85d5064a17b4346806280a7014c30583330bee07841d185e10bfe171410f81ab09f6168410281ff04fd014e19980530a1b182c23b85fe80a7182c3d3808b0bee18bc23685c50c3e16841c5850d00a60fe42f6462f8bee18bc2f081ab0b8918be3f583a30e4a20922b2c381090914361c3848480c70cec19c876d00de1ada020c041018e018a27ac38109e7081424244838c5e070a152c483056501ee03d875a85071fe433d408b8116182a11cc56509e90386286876e81170cb4045838b066603820f6c2490e29038614184050f7a17dc2f085b30b8a17fc3f88809043e122c0d5836708ee07b42c3858d098e13cc29c84b7009a1bec11c823701c10a0e1fb805390561ef42fb85e10bda17142ff87f11012122c14181ab0e7e11dc2c383bd0a66149429c84c706860a941aa83d900a50bee17d843081170cb4199808a8ae71ec424744f589161f442d6412183f2190c27687370ae604340398786811717840458121080a17b42fb846f8efe1832090c08b0b1e17943f583f70c1a16cc21a87d081170fdc0908405001f20ac10087eb0bda17dc3f885ff05060c9423b88090b0e162c29985250a7215441a182a706aa0f54024800f00ce022c07a80950b4104862f087eb0bee16cc3f885ff06ce048408ec1f906760ce4404800d0b0e14cc1a18049038a070c086811d0c621cdc21886dd0c85038e02f8203070a038a055c4f508dd01be086800c80a700dc10f848b0926161c299858103561a0402984c507b612ac25384e30986136c055842b041a01ba3ffc3a30f4508360d7848b043e1e2411a820c811b16b42d3808d0b2118a62ed85bb011a165a12ac02f0ffd062611a862882bb094c12a818901ae0572423c5cf0b721c1c2ca4845805e00b422646dd888a1b72070c3d907b6129c14280e1069d10461eb84108aeb0b442ba4843843e1782420c62302f608ba41fc0e501da02723eec48b0fb9142601082fb0cf50886245822082ab087c24585830a121e24105842502a920f63f8880890770914217800c819b032c06681c2816b02d417e467b8cf60e5a3c7c1790f1d1f4610f87d0844308840d5820a83ef007c39c822b016607da1d8c3a30bcd079601183b0832b085410b819502d1051e0f281a90252051a41cc5af0c02180c2e8812907d120de19285e6906b160c404483383f2070a05ac339016920c61d185ce905f17242fd808d0b4920b60588218905304dc01942f787ee0bda36bc2250dad19960b28218816b0cb405a866506760fdc13e840507fe00343bd82f78b1e1fac30585b30c1a1fc42438435034a0bdc416427f84fe178209dc13b03ad201e37d85a88d331a6435040b5865a02d213fc5b302430a842ea40b5816a09c413f827d0cca101419987f1024217843f585f7091620942c385330d7217fa090c7f100461fac19d88290242043c08684210e6e201a416c56708a920ae37e85e906e617ca414c0210c62209e0e381c10406018a359c1290d652096249821f0ad216ea411c21f044a16ea410c07300651ad6249848f084e1ad2022c0450019207e1d185da903b180433f85a2903700cc40a800c9033166c38185ac8e4f17742e882350e4d205e2e686190bad205609a81de86d717e42f9836b0bcd204e11a85ce902306942d9480f80661ba4006480d8232044a3d3c48b0bc11abe35787a68ae7075c00681350065038e04f857301c6026a405c4270bb11d662438427086a1d62285c48b043e142c27341f7838e07040fb806283eb07d40e2450b8a16))) (q (ReplayFast.packedGroup 6 0xe6440f82d7004218c441385d5107a1c8c0a842158bee0ffc3f58215015e1fa400b86b709021ad42c3853306820d0c13880490576071c3188326842b20d427f8511041e054440385b882a3054410a85fe841f172c360876f0b7505ae062802f065a1fac042800f02d610cc19c833b08de197c107881f074608e2107c433010a083a141c5ff02a213fc10ac47b0ddd083e2c785e5042905ae062802f065a003c07084a1049603b419c833b08de0a6400d83f507da01bc23e847f107e1adc10740c58666112c196800f026e1274062812587fe1972062c32d010a04dc225824d093a003c0708339067600cc00681390a1e10443d7847d08fe006c0ed80c503ca05ac0698113024a070c024839910561fac2fb83430a66161c40440c5872e0a0c062869a88970cb4007813701c2196c25043c3822204f21e0c5bf0e32166a1dfc7d90fc5051608a8144856b100c3518624826f0ccc070832d001e1d1c0cc832d001e112c01680310c4a0fbc1ff8136839711ec35e413185d60ad2070c3c107860384019411d823a176a070c487065a021400783bf01c204c4234882a82630cb400783bf010a121c07083b3026106de2f081b70bfd04c6229844b026217842ff85b30baa07a411a81af0396144c3c941cb88f6140429c81cb0a7a0d3a070c30108960ecc24c83ff0bc204c43d485d50bfe08d423d83ef0b8a2044093821d01c112662f685e10b8a0c943f8871e890f0cb42fb4469815e1fa2229c1f90f9104c62008130888704cc1f944178492205220ac5a10b6620442a14389908a03a425042e58712105a170c2e505c20f3a0d1c72b0eae068a1c4c469082904c6225813085ef19c42de410587120bdc2c0858d037612e425b873d044a1b8c0828596841b175410685e087a703f42d042158cbe08542c485350cfa16ca0c4c44903110ef6099817e863f1d8c0ef42d38492128201fc225007d088611284b10352078c390415d864a152c2b3831f07a60f5433883bd05a5041611287d7044218bc07d81050072057208fc0330d56047a184c38309f1022e045830883771abc2c3858d09ee12dc0dd873c8713095c35785870b1a13dc25b87850e79095e3c484b10b7508564218494837708940dd4169888615d2058c13303fa1cbc36140978f9615c2042c00f010a00bc1e1824701621f8c19d8097042a0864199821b0c56043c088822d0e6e13741018168812f02c41238256810b003c042862502721f1c0df847f07dd02160078085077e0f0404b83ff026e18920b4c1c5009217dc2c78168826f002c019829908961ba204bc0850782003c04b8624815f080c2b04097806618cc2258136810b003c122833b012e10041ff801b0c4a00cc224857d094211f423f87eb04660ccc04280af041e033404e86b7021e085c10d860d0b66168440886d90eae1ca2066c0cd01fd083e00d8065071102be00d80af041e03fc04e804103860e2615c85f6848b09143a34097890e00cc007844907da0a5c250823308220444086812d0afa114c2c7809707120e5c10b83990436126410181c5009205a42fb44998b1e1fac35b81e10932163425b881104a50e26057820f104d025e2438033001e11241f68297010a1044096865d0036044422983890cb202bc369809701fe120404a4659872e1b8410b4097815e1b4c07f809687130e243524487801e003432c84870e8e00ca32cc44905260fb212bc02d04ad0c6618a831907d918d61ad849284af095c10c41978326065c1f7462b8dc20b5c2dac0210dbd15f616884430c71143e189830f0ced121e243850f0c6a0fba0b4c1690bfd1376041862a86d30da42e2413787de04dc088882d0065125e0fe86c2890f0fc435583ec88df0a6431b800c88a70c4c18783ec88230fbc18b83f0872b08940144051868601442d0430d8ec6076201fc1a903c600fa014c58f00510bde2bb85e085e7008400f843085930df439d405980b2003215cc5d50b420ae42e242c5858a179c1ba8598858b0dcc1bc859a857306a430f42b185720adc17983268483175432a85b28463080c2b241f78b3607ac2e7419583fa1cea0bcc2b10b6a0ff42f7415183c607a42d3412183c619aa08fc19102a102d60c38230816701dc32c400f8666003a048c5350cf900fe3908492801f17fc2fb800f023e02cc30587eb0baa16cc306862107461a62014c60b0b6618341fd81a5090e10d4363400f823e02cc0078029085a07e412181bf09da00fc003800b02220434331812104321de43c383c105920e5404883a1090a0c3405a403f8052003c12184ed03f206fc08f80b30ae204fc01f802d0102024417b848482d3125c306411f8052003c10085f7023e1efc0b4812f84861c2208fc029040202cc007812f02d21fbc0e1811f08a6065401080b10482010407f857d08dd05a605980290fd60e2c10d858f0c161754306836708de0e8c24c84870d4e13e42c483870a6a157c2d08411058a0c1434f412f801e090c09784dd02d205e40fb44dd801e090c27682190ec613cc237c60b08de17b2059c0b3001d125e243849684ab09540a244538eee0094057819487770fe43a743a980d60d5212bc73902d1068611d81a104ad0e9e0d484c685a70ea41d3876a850b10a419183a708a61b1425840298b8a1374007838b0bee17fc3f88367044a02cc2c7860d0962121c35385870052) (q (ReplayFast.packedGroup 6 0xb14028407f8daa170c2df83bf010a1a4c3aa40378a661b54423827f006e164c2e185bf0b7a119c1138376806f11e428084f70a661b543f581a90242189c112868f037a01f42b48037098e163408b84b702dd01f6244859f0e0e17d2037c0ad06560ccc03e806f078a1f3436a80b10a6601fc42340b18daa15342c383bf0dca15a203fc49908f214cc25a83d70fd6200437283a680df01f4056832b0fd60ccc19b83350c260a6c05884a10daa1264037836300ce01fc0e788450cca15e441285870b1614cc26f85010aa2211c1df8479058a19bc314411989120ce2037c01906ca120423e8119089a047c0bb806f0222054c0c081a70842008c16a411f828205e424c86d50c7e048c08f811502260594243411f828e122408f41238b4e164c15d85bc823f1fac11285690b0e14cc27b868f108d046623e8481003200b4223811f0fd60e5440040b1865602b41998499078e0ecc3f5849b0daa023440086e50162179c2fd85f50df60fe4213833881630b4c0f7877f0b4902363098161089501f619b833500fa0f1c1e282ed103501f6056832b0666128436a807d03be075c3b0806703fa132c046407d865602b419986d50942184c095807d088a0c5c05881d900ce02360bc849910021b9416285690b0e137c4178759011902c624081d506c501f619a829b0d5601f40ba8362815b13743998119015a0cac19980b082330cdc19a835d078e126c40740b18c0a122432f86d50fd612843f18433012316cc2c7848f01221622056c4dd06560ccc1d686d50e660ca400c83350c26100431b812d0162046413e835906ba1ebc3a587470fc618ec0f081a705b210b40a682fd022a048c01281bb015a08620ddc7eb03761ad226ec613093a1374274c643052e19da26ec49d09ba0ccc19586d5093e0cdc2438633048e0a5c03f8362890f18143f58579104a161c2c585330aa2211c1df827f058a121c2fb87350b41137623e835907d9051e2cf86070bea17ac2e185d3028e16c225ac4b50bf512662d186070bf217bc24c839b0a620daa25ac5a50c121f6c2e444998b46181c3ed85c6890f177c2ed85970fb616ea0b9c2c102e5081e10081c281571fac2ed85f30b9e1fcc055407586fa0ffc148849b090a0d8c3ea87c700ea081a17bc1a50b7a0ff417b43eb87b614fc08483ea8337066c1f64475896a0daa233c0fd03d6119a237c3b50d3d0c2e00f86f285630c2c1588363005e1eda234c3fd0ea10176101805c88cf19a41b5430f862a1b220cec41d062610820b1c30f0062058c109819d08970cd41998443883a108c17882d4861f0c3c22181c0861f07e418781650c250c3e109821701d2073c01983c5088a12041b1830f0845110e3c781c3042e0cac0204355869e0d541da857e88631bfc1af44118a9a152c29985830ea61e5c3aa43f58aa20f9634285ec879313f41e780a905fe14aa1dfc5930b7a0dae19282d682d714e4299882b02d60daa1ddc1f90eb600b4076813f0e6d0dde23883770ea60d0413b804f009618721d8c165042d0e661ce817f8e621b320bbc17f005a047a08cc11902ee20321cbc18508610e4608d815480c7178c2eb80630b4501e61fb864f0722197c3b8864b0cba092c03c81d909da07fc00f87bd0c0a17fc2d0839d06de0ed424486350b16154412b4391806200b43e0836102d90cee124824b088600ca19cc325073a15ca198c5a50bb20c9e1b7869e86170c2c15843058f1e0702136c6f904da0fc216bc0fd06f20f520c0c181034d05de0bb814c84d30a44134879c85a716f419f8599003e17ac1d887db091219442b440e584061a4438280e501990b463d986ec8337066c1f840018912000401c8391071e0c1416342cd876a007c2e940fb81f602f412c42bb834a0fe4192801101fa0f542a6854f09d6149429a8683054e0f941dd42b584061682155c01f0c09082e0c485a082b3056410542838a720d4c2d080690ba9095e1e983d0849b0a041f64239873a17f210ac00b0df1083e2bf85fc841b1a242ce41e5843e12520c4c06908f60dbc3af41878556006a0bec401016105b600f83c882d71b541a141698ebe17fa0aac32f066105460308203070a1ee404f413783d204a42748686823b172c3c885b881b7036c06c81cc820b1b742d940e1888e0b4a067c535063a1aa2062c4290e89021610f85ba803f0ccc1968085026e038400780c50fc61104082824d067208cc06783ff07de049c08e87f90f8a0b3419d812d0222043420e84250862007c0c38827010a1abc3f58151103e20c40aa828282a305442c3825682a3140410781510ba904760f285030e161072082c7e3077e092c16886db0a1205a2067c32d0fd6038400780c5088202143f183390466102409b838b019e1e84126829901ca1e641f6840108fa11fc3a4801b013a001c088810d02fa047420e86b7059a1094218816d074618fc08240cf865a02140c4800e818b0ccc062832d0fd60214007816b07fe085424e8625019e145c09c86bf05021cdc03380730bfe17dc3f4883d0b0e137c27b85390c520d542e2821f08ce11d2067c32d0fe20cb404280c50676085424e816b0fd6038410680a1019e13cc41a8804819f00bc04184dd01e6008406782d6841b163c3f5820c842b0cb4007816b07fe031401787eb010a038425082b50466092c074833906760fbc093806f042a) (ReplayFast.packedGroup 6 0x108418982d480d306ec36b403586ba19840c883bc802300dc2ff8035002200dc1bf8377003e03c403c820504021ef403485d30b2a0e7405b406986ee0dfc01a807904021ef4102801f08660214047836f00d21b3c1ce806d0b85023e23d85a50b3e164c21383b501b901e61bb837f002200d4078801f053e00dc1f08433010a15ac3f586d509e61fa403c808f076a167c034c1eb00d103c619d8496806b00d42d940dd83520d6201ac58f006e00d400f80dd06fe004405780850f7a181437a83690baa183423d835881bb00d406ac01f019f161430285a102ee175205bc36f00f101a600f836f00d203f40bb86090d42161c2c581d10aa21502047c331064e109c06e859e80f3176409585950e221a8201ac01f00220dfc1bb8433062e005c01a82430492092c019828f07e601e42c781d30ad61fac41e8131093e1624067831a806b0dfc008843306ee00dc25083b3062e0724219808507da0fbc3d4865d05020a2c187813901aa00d427680f10bc2208c0aa87eb0daa1fa441281f10b0e163421c84370a7212dc1a88703099d004601b80110bfd01b623d842708660e5423981a90b0e162426385010a72157c1ef840b081a01b41f6829b05020ea2008c08f06fe00dc008801f07c2021405b85f10b9a17ac213847b076a04741ac80dd035203e4415411d8fd611cc07cc12301c616f206ec3b508f61b341ac83990b0e06cc0d885390a460d3a05bc43306fe007c00883770c0a0e743a180b70a96116c23d858310161b3205bc36d076a0e743a1854d0a7209341a7408f803e181401b8011003e0664047836d076a0e740de83310d42153422d8282811f007c2c58551037a161c29c84df0b0618242e9859f041e0db4213837103d603f404782a302b90046219837f006e00441ae801f0daa20ac04280b70c1a1b543f580dd0b5a16bc2d8827d0d261d0a06ec1a507fa109c0d340b78fd617c42f385e90bd610e421b86a7076a109c13e817f0b160b0c15f855101ee00ac3b44011803e00dc1bf837708660214051835d002217c42cc85e90b5617ac21c836f01fa06940f983b5084e0e741e8854b0aaa160c29684b7092a0e3c1c6872901f2089c06e8172802310cc1bb837f01460d7400f8037064a00442d285910b3a167c0de842705a6153a008c43306fe0d742d98379064a0dfc1bb8433002207cc1fe83ed07de0a0409380b6814707fc1504037810a0ddc01b86490aca12141be801f0b1e1b543f5848f0b1615442f6836b0b4100de1bf83770866028c00f861307de1c5c09680370cbe054205bc2a709de1a0a051c60d084e007c101820508660dfc38b8147086e078404283890bc2208c08e82f70b6216ac2d485a7073a0c9423980b70a161f7419c82d10b121604207815b01ae029c051876b0972056413982e885ef109c0d2835f04a6145417b438987120dfa08ec5e1046a16a408e85cd034a16241fe876483cb1e4c3ab81e4872b15a405b86ce871310cc31683770c260fb41f7829710510b4e29a82d286ef007c306837f0b1e10041bb83f7071216cc2c287bd034a17b40d3c1a70d410e261bf837708020fdc0a8c5b30b1e02142c281a502a2168423a85ec82a3069400d81410512162429a86710bd90506101838502a205020f7c37903dd0dfe30584350c190dde30683ff086a182a063c0c700110d8621e843a86bf1eb405b41f18c1217ec2d285c90b6e07c439a435d8802193a1acc39d0732102c3d1400d808e003404d43398f06124a19bc3b505550cce1b086b081cf0cb4302404589ca037a004c00901ce001a004c04501ce0022194c2250ea90c5e0ff856085db02bc071407383f215ac091838500be006c04d81510d2e01cc07f42e583f204e40eb864105b303b404042d387fa1aa2166c3fb04ff09fc236868680cb0e0403242bb8a920d7a15bc3b50d3a0d7a150c385090909a61be84f9002e0ffc14882b7065609a2013c489071e0e3400080a9004e0b1a14dc2e5083210e421b83dc847f0f7c2094159835e12ac25384cd047e05620aec36d02b902ae3f380aa80cb051c032416b8fd605aa0bac34d02e90a361fc83e6844311cc11040eb81d60e2201fc473007d0a263f583ae84ff11e431341e589160792062c471018909f62388780816f11cc35940438882106a006c0430019011e023800c806b00d40064009801202da041c0090105001e00380b68103001c04041ef83e60aea0eac28d06fe0d8a046c363078e0f1404640f7873603da0e7c031005a05b407041bd873a1d0a0ddc60107f616ba0d3c6c50ce106662f585990b9a06061ce817786de11ba0bac7e709f6205c1a9861900d216620b7c63f0a0214e4393861900c5058611a866682a7174430085dd054216ba0a6c7eb0bea176c333859a80f71484144406580ee07fc00d807b01ca0192012c1510049038e00d832b01c501d61ff80750c95051e0ff80770cae184a04bc1f902fa1cdc2bd8139012d02c6058858c8283017c3a0412b859a1742091c385040a1d2a090c1fd0e95047e100860e816312dc20a40ad852a0fb2042c01f0dc901fe0cc814080fb184c31b83590e9501be38385a0806f184c199832b015a01bc3f5849d0daa00dc2a68587077e01440588165083a109425840518af2209201bc4990daa08cc3f581030a6600dc121807f00fa20942c684b700a20f042ed40518fd6)))) (q (q (ReplayFast.packedGroup 6 0xf61d1858b0aa20cfc3f481d104ad00661d184710032074401e836500de026c02885870b1615441e8820d01121682028c03d0902006404d801f0c0a0e8c23888090eaa014410d80c680a3007c238875500a2086c121830d0c99026e01e83870bda00640e8801f0c0a026c059c3a30e261d5204dc03d070e00640e8801f0c0a12241d1833f04361a142a6854b02d614b4024838f10660284326882280df0064286403d803201bc286803c80df0d6c032c01f01e100f61d1801903a2007c30287550b0e14e4299847100ca00f42e287ed0bfe07e432981cf06ce0d4c1a180d100ce01240fa814b0cf100f600f8605091200640e887550b0211c42628065060212241d187550b0214641c7803d071a162c2a885870a661624238869506860d0409d82e10172035c12f80c10ed6134c27085290056129405482c7087208dc0764065803e181400c81d107461d542c585510b0e14e429981b90136139c2f0824300ca01ba04dc5ff011b0d9c1a782630d0101be0ec806706021d542c3853902d101960ff81fd0119006600c8065003e11c40378195011a07e4078802901a207b43094091891218d2037c01900ca007c30283a3067e0b14048809b0b8a01bc3288328813707f4242801f0c0a0e8c23880f10eaa161c2998343009207d408d814b0c820cd43fd409180320194203865301190066032801f08e2120400c808d01e200a4068835701c102362e283a300de14dc25b835b08290066240806506fa006423e856f0c2501de08c85ec80cb0cfc03b80650166184a03bc1ff0aca0e0403b84f30122120c04d8187011a126c1b1409187ee007c3028489074611c400880908183161c2c0858b0a6614642a88343071e1a2c1d2803900a902a601c80bb015101fe095807e800311c432285830a5a09dc1a084930d4209d406084c3097e12ac2948000809f07ac19f87eb02c1009e027804b073603f40f584890d9a12cc0b882e701f212fc081800309c214a430981d10d42009a065c0cb020104361c1873a80ff007c22083ef07da0a3c145844303260f0a005c01f0c26002c0b2842f0c72110c20e807f05960bcc3fb811281a3007c0868675038a04840688243037e13b409f80090cc904363c7810d0e6e1274211841d05e20e5a086c10d027d048600f8675038a03443188841045e158c222817b04de1082087c243085d00b601684a08217032400440c7818e20ca078c21b043e20cc2f080c78486193406384ec812710040fe87c10266048407883bd0032024c1ae849d03b9042633e86730b5500c60af8766805b00c4016816c81db0424085818e819f161430280fd056d022e2e68599011617a201ac4730b25009606780250bda182c00f86050b0a07ec2ff82bb0e8500963f5810f004a0af422e87bd0baa168418485b302aa0cb401a864109da043408882330cea083c10d881103e6094c28885830b0a125201ac7eb019e009415e810f0f7a175418481fb065e05541c18653002e07e4305803508b6020401780ed053a075c093810d0222198c107834905660c740e4842105ea158a0e4c60d06ee155c1f4418380b60eec3d5413788e6164c2e0830b0391043e012801f0fd616140e985a0804b033c01a802481a7190c24e849f063500963f587bd00be08543f587bd04060a841c2805f065a117c2038287038a15c408a8183021a00941a582fb021e004406981bf0c16175440881370b65009610182a104f60ab40124215823e0552067c0cf0f79083e21284210b1d046e08d81f481c7090c18f864c819f033c3f583ff0802083c03980e2841f1fac19587eb03e2082e172815483f70cac3f540cf8f7a033c2428653040607c63f5832b01ab03542ff40cf8f7a1fac1c1837b019e05541368347021a0712067c1f9003e1fac1bd85ff070a033a0f0c5530b65076e302820b0ba9074600f86f4806b0fdc3f587bd006a17540e882010c920a842ff81db0b41074601a85d50f7a16cc0e882030b42197c1fd860b04d217fc0edc01f0b0a05da0e9c4c102ef05dc15541d187ee1fac24283830cbd00d63de83f70fd6194c1c1865f0fd60fdc32983830bda028c00c81f907f200d4305412d825a05520e4c327073a007c2e1419987fa06642f441818b46181c0c085d6825b04b410a41bb8b1e123a0d9c305083902f629685830fd61b54350848f09260e3c1c6842b085202f413083030e01018e031860082bb07a413f410f821e057406e41b18ef60bbc06e41a783b60b640eb41a588460c44221419188060a4430840b383f602ca095c12b08021104102835d07de04b430981230ac2007c36a85ff105605cc22083ed0502007c37a817f869e14e42a6871a82e711ec2ea412b803e18142d0840108820d741f6828107de049c0968613003e05cc0bf812b0ba20e7407e836f07a215342a585390b0614b41aa838d08b60af43668425008505fe2d0840108820fbc0968613073a05dc2ff417382e612242cf4173891205cc0f585d282e711ac23184890bfa083c2e9859f06de19b41aa415d85de108209ec78d0279056e00f85830e3a18120a8c4bb097a138425482df05ce037c1a2413b86420edc1e7411d84be09e207bc3b901ed03e625684c309ca12ac12f80de81d304ec41081d881bb002c03640538d720d9c13883cf00a60d3a05bc0e9000d023e0aa807982ca188c1d8406d883a) (q (ReplayFast.packedGroup 6 0x147402a811d0689008e01e801d06ca0dd42f0801907460cfc01182c50b2a13e40f285908047007c30285e109120e8c19f82890b0214641c780a5014e0e7c2c485350b0e14cc2388399003a0dd41b98365000200f40dc823107ee00c40118471074600c416e8323068a15cc22c80550316135a018c2ff060e15ca011c03d000208c41fb801f0c0a122419f82890b12157c2c385330372003400c83a308e200141a2805509a6136426a802b095a067c11186c700460d842f74023880a182c2ea84af0b6500762f0801f0c0a12241d1847100461a141e7813b064600c42c385890b0214cc2af851906820e341c7839f014e0294002c25f04f2001428d851f0a5200ac00e82c70872055c215823e80630e8c2388808804711c441a854a80030064006803d03a200042f087e70372182c2ff82e303690006011803d03a2003400c801f0c0a0e8c19f80010c0217bc0c0856d0166080c2a6821b038601240b54001804600340188179067e20ac00c87e703a2007c3028489074611c401980b30d0a089c2a6854b0ab605ac05e83eb000100ce01185ec80630cfc011882b007a074400f86050746080420883e48047008c0088019001a1f9c0e8803d003e181424483a308e206ec2c3858b0a6614e42ad855100860e1c101840500d20d9c3af834307a2019c02480f50131008e018803d003200343f381d1003e18141d18471067e102419e803b0fd2013401983430682012413881c30ece071c3ba802302be061420f82eb04d60a9409840338032007c29784d1002d00c60238447088a00cc123833f003e00f419e8409003200343f381d10c0a00ec02684c904260104018404d867e1fa41048489074611c410d877709260b6c2c385810b1614cc29c85190aa20d0c1a0838d071e0834061870f04be0f22020c0cb008203cc04187fc80770cfc00f803d067a10241c38203080a15c4024805904b60c041048019001a1f9c0e8801f0c0a12241d18471068614bc322853309a214642a58587017e0e341c785ff018a00ec1e44047886600f400c800d0fce074400f860509120cfc1d683a308e2211402383870406101421681bb0fda163c24280cd0b0e1e8c1cc83f70efa14cc2ad82bd0dae0ab4157836705fa1ddc23040478032007c302804389120e8c23881bb007f161c29c8016807b00f41a6800d0032007c30285c509120e8c238860b0baa0da423c809103c600fc30f85870b0216340268501098e146425b83d907b6129c25584db09c6010c1c7804701b608f43eb404780e219bc054404389b60edc1dc861500e2063201ec00d0032007c30281d10fce17fc2e2836709120e8c23883290b0e16042c585330a7214642a883430d1a1c343af838f07a2097404680d9098e139c05481ad0ded00b6062838d04be1cb413c401783b617fa006c00d002e00641d185d50bfe05dc2d04017801a006400b82b9040201f200bc019001a005c016801f0c0a014c00c800d002e00b41f0801f0c0a110401e847f081218fc19f82c50746175402885890b16163429a8551096e011c09d80f7087e0f4c0d0403d888200640068017005a0cfc01e80ad07da0aa402187e2807b00f414a8297003e01d4220844307de044430940758032003400b802d00f1014e0088076807b00640068017005a11c41f683f1033610cc220844909361aac08883630fca163c32f81050bc100b61ff837d05220ac2006c00d015e00b40c88074805b074400683ff070e006403f801f0c0a12241d184710bfe06ec2c3858b0a6614e42a8817300a50036006801f0c0a12241d18471005a100423f803d08821f8c02883b307ea162a016c00d0032007c03d812b08821f8c1f683ef063200b405686b1032e0692016c02d027901ee00c801f0c0a01e427a81d1067e20ac1f08489074611c42c781bb012602241cc858b01820c0c130855109a61a1403d408989120e8c23880930bfe1754140817303520fb4220858f0376072c2c3858b0a6614e42a8808c801b006400f833f093a00341ff871709e60fbc19e87e0801b127400c83a3001a022427a81d107da0a04049c33f105617542ff847b02fd022619f8019093a003402180798022007c302807788e2197c2c780768087007c1f683ef0fc20cf408882970895003624f849d0032007c3028489074611c4200847f08fa006c41f803d00a2163425b85d5001a200c2f0400d803e0914019800d05e603fc3be809d0c26002403c400d8086107416781650019014624483a308e21d542478091043610940d940478bda11a42d9403d880200440dd86c507ee014200cc047093e0064023849b06ba006401e8147067e0c5c4158047093607440ff801f0c0a12241d18471003603a418a831107da1e6c23e82890b0e162c299855106860f4402480f5013d011e00c803d03fe011c224864301d1011e25083a1003200f43e0814703a2007c3028489074611c404988090b0e16042c585330a3215441c682bd008d01462c78108808f00f400c814703a20e8c125864303fe007c238833f024a20ac00d834307a20f3c02480f5063a0254069833d0526011a01ec019007a0ccc00c803d01120144250408988921f5432187d280df025c321844900a313a4309403d8032007c3028489074611c401e8755091e086c212805108a619d406381670d6a110420e4051807a007c302835b0ea9) (ReplayFast.packedGroup 6 0x8a00dc39d0861006600b800d000a178400f8605003208040fc832b0116054c0e881bd06da05bc2a64019801a006c00e837b003100762428391080d006600f8017001a0d9400c401b838a0704030801f000a18c4117832f0ac605ec06e805a802f000c0a0805f002e085400d401780be0e1410182a1028200141568287038a1ed41a5400d801a17fc00b80290802006c00e80e5065601ba00ec0170052100400d8001003a05042fb401d803e00a4200863f003900a600080050bc208c40158029040219243f5859b102607dc00f86670c0900ae11881f90c9201ba014c2310c7e007c00ec32b000200142f088130299005e0578269015e000400685f30ad607e406a400d800a17841a6800d0fd6007c30286d50002087c25985870b1616342808551096e1d0c2f380af103205f4278400d801a01cc09182ec801b00341b785a0801b0d341058337069a00140db4009835e123410f8427073a002424a40078ae2060c3ad4005800e182c001801f0c0a00840e880050022001c042800d0baa1fb430685ff0b1e1614009828d02ee15642f685a10c420e0c20285b2800f00142c78003065a1814001802103a2005c3de8005067e021400685d5041217fc366839d002611ec2c385810a220e6427b85190b8a0e3c0d484c7044a08840038794802f0074006800305da007c302801706560e740028011010a00342ea81d10052109c19886028053004c29d8567004606640844017800a007c302800d003a000c176808504d2163c0e880130a76005a011c591031216ba00ec003003a149c1bd8401061204b2010c32b00050076001832b003e000c0918005001a175409b86050b1e00fc366400b8a960082003c0bb0072041c13284ab094a138c26980a900ae08f43714005800600740aa832d000a00740aa86cb0eee0cac0e8832d0c0a122433280a10046086c0068007084a0be4014834b00be07c424885810a32002c1c74029865a18142448155070a0d1c0f8811f01621242003c01d02aa1b2c115832b03a20cb430284890cca0324003802f01420cbc006877b057a0e4c2a2852d0a72152c014836507060e141a3848108fa0a6408f81c507560fc40ba8239041900a600e81550cca0284196860509120cac0e8877b057a0e4c2a285390d960324003802f04ce008c006834b00be005a002c6650d96032400240278b161544010c5ff0e8617b200ec155003a0844196832f016e0084179806c803b05540b2801d033a18ca00ec1550762007417980b48047059430b81b0803b05541d8822d011e091c265400d80060cb400681fd000604bc0aa40198b4217fc30580cf0bd90036121800d0032043c365866502ca132c06487e509da001605a800480330554001400d800605541218019001a077c20b86d108ca03240758006801b090c001800d037e07fc00e832b0101007642280ef07410036088800d0da100663028489000604e419581bf03a207fc071821b0b1e004c28884148027160c296839d0d9a00941c6400d82160862005c39d01cd00262c38581097214641c7838d014a029c01282c30582131c1ef8158800b059436585b501b9000e2fb8001800617b41b98001003e181401e800509120e8c23886130f7e047c10d80490c8e124a002c001000a000c01e800d0032007c3028489074611c420382310c7e16842ea81610bc2058c10d80b109250016306800d0c16000c3bf85ec800711c41d1801f0c0a122400184930b0e14cc2c684b709d600f4000837d001213e40068019000a0d0c02484150c16175440885b304060fec0f48129028a0712002c3a308e21224249858d096e0f342ea88110b6607a412c40038032003401e80010012087c2f0837d043613e42ea85b303d2000c1be85d50c1613e42d9812907f620441ba83cb0b42002c10181c108ae045412a4003807a086c1d18471000600141a18049056a070a002c21f0bc2089c114803d00020df427c801f0c0a00241dc83b7001a006424483a308e214bc32285330c7a186c2a58587091e031425f802b000a093c128860b0baa002c16685b2800b0f54228844f0c1617542d9823b02b9000e1138229007a00041be800909f2007c30283b900320e8c04380fd0c7e000c29b86450009000e000837d007a13e400c80870c7e03f41138229043e0a7c00f860500120ee41db83a308e20d0c1a0804b0006151c2968005896e152c1ea86eb03421752001c4890746000c2c4858b0abe15441ea8323095a0014022400389120e8c062827d095a12fc07c84e50a52000c16380de8013007c3028489074611c4004837500260a7c34580fd0a9a152c34a85330b0614b41148227005a0d02009c00906ea00f40068019003e181424483a308e21a2c07e854d0a96155434a85330b0614b425b821b06860d040248027040e175c2d481ef0b9900262d0803d003e181410180130011002e219800b006d004e1d1837308221a12004c03d000208c41fb8203070200740068019003e18142f684050026086c02e81c10f1e084c10b849f0c6600240ea40138baa182c2d9812903d220441048489074611c424980290b0e16242c0858d001614cc27585350a3212dc2198149071e11543c5801301f6054200ec03d0372007c3028489074611c42f0801d06e60dd4011842b085220242c385810a6614641c6838f073e029c25684c309b2))) (q (q (ReplayFast.packedGroup 4 0x182a006c00d0022028c00f86050c16074400985ff073a00142f084b30b0214642c485350b0e12341fb8477073e0e3c05280a7002e06ac26383d907b612ac2538361050a1e2c2614017800e1712009c0070f79004600385c50b66168400285e1043a1c0c007c15b0a21003600380050bc2007c302800d062e208c1ce80b10aed003600285e1003e1814003839d004e15da003c0170042003c0038085001a007c30281d1073a163c009854b0ace1b9c07e83d106de0de42f4400f801a182c007860500020042007c00d065a003a008c007010a004400c858f073a0194058849480330c242fb40118716001c042800d000a0044100830909f20b242cd83650de202aa008c5b30baa003400387ed002200641fd8686803300142f0855d0a0a0902003c00d002e001c00786050032168400e85d5000a013c2f0401d800e17da00cc019000a0034003800f0fd6005c36a80011012166c2f388370b16154416b401983f20034003800f002e1fac00285e10daa000410f84b30b1a12dc00c82c9103100663f58001000a1784259858b0aa2166c07e87e903a20f42003c017001a0064184832b003a07e400381a7026a034200ec00d0032005c184832b000a178424581d1003e18141ce801d0a8a161c1c68025101100762ea80050bc2140429c80630caa) (ReplayFast.packedGroup 3 0x1abc005801108e6131c1f1860a802300042ea847b066e14e4001834f06ce0db410285f7021a17b2004c0050bc200042ea8235002e078c007850108f61bbc09383370a7213dc10e80030802002410281230fd61ab408a83f1029e0a0400a86fd069d0026001812b000a178400085d5046a005c007850108f6007c30281e7066e00242d2400f800a005c2f0821d003e18142c384730a0d003601085fe801700143d34003800e171400285e10002175410e81e1000a003c2f04001800217dc1958003000e00343e18011001616f400385c10616007c00d8604801700343e180050bc2007c302839d02b6002a008c00d02fa)) (q (ReplayFast.packedGroup 1 0x8d400181430d5e002c23d81e7039a01ac00480110b4600d41ce81a30946045c2634011801200142f080010baa08d400b81e3001e140423d86ef000e) (ReplayFast.packedGroup 0 0x3400085d5002e078c00285e1001e1404003801f0c0a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821666 : (runProg 6 (evenMask 217) (s1821666,get4 s1821666 0) p1821666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  intro h50 h60 h63 h105 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have u127 := (R (R (R Z4152 u50 50) u63 63) u114 114)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u32 := (R (R (R Z4095 u50 50) u96 96) u114 114)
  have u48 := (R (R (R Z4140 u50 50) u112 112) u114 114)
  have u56 := (R (R (R Z4149 u50 50) u114 114) u120 120)
  have u62 := (R (R (R Z4151 u50 50) u114 114) u126 126)
  have good : Claims4 f s1821666 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z1416 124),(R u124 Z2682 124),Z4126⟩,⟨(R Z522 u67 67),Z1746,(R u128 (R u124 Z3097 124) 128),(R Z522 u67 67)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u7 Z1965 7),Z3575,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R u70 Z1099 70),(R u124 Z2259 124),Z3873,(R u70 Z1099 70)⟩⟩,⟨⟨(R u70 Z278 70),(R u62 Z1488 62),(R (R Z2751 u113 113) u125 125),(R u70 Z278 70)⟩,⟨Z580,Z1800,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z580⟩,⟨(R (R Z894 u66 66) u114 114),(R u56 (R u48 Z2019 48) 56),Z3642,(R (R Z894 u66 66) u114 114)⟩,⟨(R u56 (R u32 Z1172 32) 56),(R u62 Z2335 62),(R (R Z4025 u50 50) u114 114),(R u56 (R u32 Z1172 32) 56)⟩⟩,⟨⟨(R u65 Z399 65),Z1546,(R u127 Z2843 127),(R u65 Z399 65)⟩,⟨(R u6 Z650 6),Z1866,Z3373,(R u6 Z650 6)⟩,⟨(R Z949 u67 67),(R Z2138 u41 41),Z3733,(R Z949 u67 67)⟩,⟨(R (R Z1317 u89 89) u122 122),(R u127 Z2422 127),Z4053,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z466,(R u1 Z1653 1),(R u57 Z2918 57),Z466⟩,⟨(R u7 Z706 7),(R u6 Z1918 6),Z3441,(R u7 Z706 7)⟩,⟨Z1043,Z2214,Z3823,Z1043⟩,⟨Z1375,Z2594,(R (R Z4083 u50 50) u114 114),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1428,Z2700,Z4135⟩,⟨Z528,(R Z1769 u3 3),(R u62 (R u57 Z3111 57) 62),Z528⟩,⟨(R u1 Z806 1),(R u71 Z1988 71),Z3591,(R u1 Z806 1)⟩,⟨(R u7 Z1113 7),(R Z2271 u112 112),Z3877,(R u7 Z1113 7)⟩⟩,⟨⟨(R u7 Z297 7),(R u62 (R u32 Z1497 32) 62),(R u62 (R u56 Z2767 56) 62),(R u7 Z297 7)⟩,⟨(R Z601 u5 5),Z1828,Z3320,(R Z601 u5 5)⟩,⟨Z907,(R (R (R Z2062 u72 72) u112 112) u120 120),Z3661,Z907⟩,⟨(R u57 Z1220 57),(R u62 (R u48 Z2345 48) 62),Z4033,(R u57 Z1220 57)⟩⟩,⟨⟨Z421,(R u127 Z1578 127),(R u127 Z2849 127),Z421⟩,⟨(R u70 Z667 70),Z1880,Z3382,(R u70 Z667 70)⟩,⟨Z976,(R u105 Z2152 105),Z3758,Z976⟩,⟨Z1322,(R Z2430 u112 112),Z4058,Z1322⟩⟩,⟨⟨Z484,(R u105 (R u65 Z1675 65) 105),(R u57 Z2923 57),Z484⟩,⟨(R u71 Z726 71),Z1926,Z3508,(R u71 Z726 71)⟩,⟨(R Z1053 u69 69),Z2225,Z3829,(R Z1053 u69 69)⟩,⟨(R u32 Z1380 32),Z2616,Z4103,(R u32 Z1380 32)⟩⟩⟩,⟨⟨⟨Z161,Z1468,Z2721,Z161⟩,⟨Z557,Z1780,(R (R u62 Z3180 62) u64 64),Z557⟩,⟨(R u65 Z830 65),(R u71 Z1999 71),Z3615,(R u65 Z830 65)⟩,⟨(R u71 Z1146 71),(R Z2301 u41 41),Z4015,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1533 u96 96) u126 126),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u71 Z313 71)⟩,⟨Z622,Z1846,Z3333,Z622⟩,⟨Z931,(R u121 (R u105 Z2100 105) 121),Z3708,Z931⟩,⟨(R u57 Z1231 57),(R (R Z2381 u112 112) u126 126),Z4039,(R u57 Z1231 57)⟩⟩,⟨⟨Z437,(R u32 Z1599 32),(R u56 Z2871 56),Z437⟩,⟨(R u70 Z676 70),Z1892,Z3390,(R u70 Z676 70)⟩,⟨Z1002,(R Z2192 u41 41),Z3762,Z1002⟩,⟨Z1347,(R (R u48 Z2458 48) u64 64),Z4067,Z1347⟩⟩,⟨⟨(R Z496 u3 3),Z1693,(R u62 (R u57 Z2952 57) 62),(R Z496 u3 3)⟩,⟨(R u71 Z732 71),(R u70 Z1941 70),Z3515,(R u71 Z732 71)⟩,⟨(R u6 Z1073 6),Z2232,Z3833,(R u6 Z1073 6)⟩,⟨Z1389,(R (R Z2644 u113 113) u123 123),Z4108,Z1389⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1480 u89 89) u125 125),Z2725,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z576,(R Z1794 u67 67),(R (R u62 Z3184 62) u64 64),Z576⟩,⟨Z872,(R u71 Z2004 71),Z3620,Z872⟩,⟨(R u71 Z1153 71),Z2329,Z4020,(R u71 Z1153 71)⟩⟩,⟨⟨(R u1 Z373 1),(R u32 Z1537 32),(R u56 Z2810 56),(R u1 Z373 1)⟩,⟨(R u6 Z635 6),Z1850,Z3341,(R u6 Z635 6)⟩,⟨Z939,(R u121 (R u105 Z2107 105) 121),Z3716,Z939⟩,⟨Z1269,(R u48 Z2386 48),Z4048,Z1269⟩⟩,⟨⟨Z450,(R (R u32 Z1613 32) u64 64),(R (R u56 Z2885 56) u64 64),Z450⟩,⟨(R u7 Z691 7),(R Z1904 u69 69),Z3417,(R u7 Z691 7)⟩,⟨Z1019,(R u105 Z2198 105),Z3786,Z1019⟩,⟨(R (R Z1371 u89 89) u123 123),(R u57 Z2502 57),Z4072,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z512,(R (R Z1716 u2 2) u50 50),(R u57 Z3014 57),Z512⟩,⟨(R u32 Z751 32),(R u70 Z1950 70),Z3568,(R u32 Z751 32)⟩,⟨(R u70 Z1089 70),(R u48 Z2241 48),Z3854,(R u70 Z1089 70)⟩,⟨(R u124 Z1405 124),(R u56 Z2653 56),Z4117,(R u124 Z1405 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u124 Z1417 124),Z2683,Z4127⟩,⟨(R Z524 u67 67),Z1754,(R u124 Z3098 124),(R Z524 u67 67)⟩,⟨Z792,(R u7 Z1971 7),Z3578,Z792⟩,⟨(R u70 Z1100 70),(R u124 Z2263 124),Z3874,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 Z279 70),(R u62 Z1490 62),(R (R Z2752 u113 113) u125 125),(R u70 Z279 70)⟩,⟨Z590,Z1809,Z3317,Z590⟩,⟨(R (R Z896 u66 66) u114 114),(R u56 (R u48 Z2025 48) 56),Z3651,(R (R Z896 u66 66) u114 114)⟩,⟨(R u56 (R u32 Z1178 32) 56),(R u62 (R u48 Z2341 48) 62),Z4026,(R u56 (R u32 Z1178 32) 56)⟩⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R u127 Z1573 127),Z2844,(R u105 (R u65 Z403 65) 105)⟩,⟨(R u6 Z651 6),Z1869,Z3375,(R u6 Z651 6)⟩,⟨Z951,(R Z2140 u41 41),Z3735,Z951⟩,⟨(R (R Z1318 u89 89) u122 122),(R u127 Z2424 127),Z4054,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R Z469 u66 66),(R u1 Z1656 1),(R u57 Z2919 57),(R Z469 u66 66)⟩,⟨(R u71 Z717 71),(R u6 Z1920 6),Z3445,(R u71 Z717 71)⟩,⟨Z1045,(R Z2221 u123 123),Z3825,Z1045⟩,⟨(R u32 Z1376 32),Z2610,Z4084,(R u32 Z1376 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1450,Z2712,(R (R Z4147 u50 50) u114 114)⟩,⟨Z529,Z1775,(R u62 (R u57 Z3112 57) 62),Z529⟩,⟨(R u1 Z809 1),(R u71 Z1993 71),Z3596,(R u1 Z809 1)⟩,⟨(R u7 Z1120 7),Z2276,Z3878,(R u7 Z1120 7)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1512,(R u62 (R u56 Z2768 56) 62),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z602 u5 5),Z1835,Z3321,(R Z602 u5 5)⟩,⟨Z926,(R u121 (R u105 Z2093 105) 121),Z3666,Z926⟩,⟨(R u57 Z1223 57),(R u62 Z2346 62),Z4036,(R u57 Z1223 57)⟩⟩,⟨⟨Z425,(R u127 Z1579 127),(R u127 Z2850 127),Z425⟩,⟨(R u70 Z670 70),Z1881,Z3384,(R u70 Z670 70)⟩,⟨Z981,(R Z2169 u122 122),Z3759,Z981⟩,⟨Z1344,(R u48 Z2440 48),Z4063,Z1344⟩⟩,⟨⟨Z490,(R u65 Z1679 65),(R u57 Z2925 57),Z490⟩,⟨(R u71 Z727 71),(R u70 Z1935 70),Z3510,(R u71 Z727 71)⟩,⟨(R Z1054 u69 69),Z2227,Z3830,(R Z1054 u69 69)⟩,⟨(R u32 Z1381 32),Z2618,Z4104,(R u32 Z1381 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z1476 u89 89) u125 125),Z2722,(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z562,Z1784,(R (R u62 Z3181 62) u64 64),Z562⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z2000 71),Z3616,(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1148 71),(R Z2302 u41 41),Z4016,(R u71 Z1148 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1534,Z2806,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z625,Z1847,Z3335,Z625⟩,⟨Z933,(R u121 (R u105 Z2102 105) 121),Z3710,Z933⟩,⟨(R u57 Z1232 57),Z2382,(R (R Z4041 u50 50) u114 114),(R u57 Z1232 57)⟩⟩,⟨⟨Z440,(R (R u32 Z1609 32) u64 64),(R (R u56 Z2880 56) u64 64),Z440⟩,⟨(R u70 Z679 70),Z1895,Z3412,(R u70 Z679 70)⟩,⟨Z1003,(R Z2193 u41 41),Z3763,Z1003⟩,⟨Z1353,(R (R u48 Z2460 48) u64 64),Z4068,Z1353⟩⟩,⟨⟨Z506,Z1694,(R u62 (R u57 Z2953 57) 62),Z506⟩,⟨Z735,(R u70 Z1944 70),Z3522,Z735⟩,⟨(R u6 Z1074 6),(R u48 Z2234 48),Z3835,(R u6 Z1074 6)⟩,⟨(R u32 Z1392 32),(R Z2645 u123 123),Z4113,(R u32 Z1392 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1481,(R (R Z2747 u113 113) u125 125),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z577,(R Z1795 u67 67),(R u128 (R u127 Z3245 127) 128),Z577⟩,⟨Z873,Z2005,Z3632,Z873⟩,⟨(R u71 Z1155 71),(R u48 Z2330 48),Z4021,(R u71 Z1155 71)⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1539 32),(R u56 Z2812 56),(R u1 Z379 1)⟩,⟨(R u6 Z638 6),Z1851,Z3351,(R u6 Z638 6)⟩,⟨Z942,(R u121 (R u105 Z2109 105) 121),Z3718,Z942⟩,⟨Z1291,(R u48 Z2387 48),Z4049,Z1291⟩⟩,⟨⟨Z457,Z1640,(R u57 Z2914 57),Z457⟩,⟨(R u7 Z694 7),Z1905,Z3424,(R u7 Z694 7)⟩,⟨Z1022,Z2201,Z3787,Z1022⟩,⟨(R (R Z1372 u89 89) u123 123),(R u57 Z2503 57),Z4079,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z516,Z1730,(R u57 Z3015 57),Z516⟩,⟨(R u48 (R u32 Z755 32) 48),(R u70 Z1951 70),Z3569,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u70 Z1091 70),(R u124 Z2252 124),Z3861,(R u70 Z1091 70)⟩,⟨Z1409,(R u56 Z2654 56),Z4118,Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u124 Z1421 124),(R u124 Z2693 124),(R (R Z4133 u50 50) u114 114)⟩,⟨(R Z526 u67 67),Z1760,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z526 u67 67)⟩,⟨(R u1 Z798 1),(R u7 Z1973 7),Z3579,(R u1 Z798 1)⟩,⟨(R u70 Z1102 70),(R u124 Z2265 124),Z3875,(R u70 Z1102 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u62 (R u32 Z1494 32) 62),Z2753,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z596,Z1820,Z3318,Z596⟩,⟨(R (R Z897 u66 66) u114 114),(R u56 (R u48 Z2028 48) 56),Z3654,(R (R Z897 u66 66) u114 114)⟩,⟨(R u56 (R u32 Z1181 32) 56),(R u48 Z2342 48),Z4027,(R u56 (R u32 Z1181 32) 56)⟩⟩,⟨⟨(R u65 Z405 65),(R u127 Z1575 127),(R u127 Z2846 127),(R u65 Z405 65)⟩,⟨(R u70 Z661 70),(R Z1874 u5 5),Z3376,(R u70 Z661 70)⟩,⟨Z973,(R Z2142 u41 41),Z3737,Z973⟩,⟨(R (R Z1319 u89 89) u122 122),(R u127 Z2425 127),(R (R Z4056 u50 50) u114 114),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R Z472 u66 66),(R u1 Z1659 1),(R u57 Z2920 57),(R Z472 u66 66)⟩,⟨(R u71 Z720 71),(R u6 Z1923 6),Z3446,(R u71 Z720 71)⟩,⟨Z1048,Z2223,Z3826,Z1048⟩,⟨Z1377,Z2613,Z4085,Z1377⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1451,Z2713,(R (R Z4148 u50 50) u114 114)⟩,⟨Z550,Z1777,(R u57 Z3124 57),Z550⟩,⟨(R u65 Z821 65),(R u71 Z1994 71),Z3613,(R u65 Z821 65)⟩,⟨(R u7 Z1127 7),(R Z2297 u41 41),Z3879,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z311 71),Z1513,(R (R (R Z2800 u114 114) u120 120) u126 126),(R u71 Z311 71)⟩,⟨Z609,Z1841,Z3327,Z609⟩,⟨Z928,(R u121 (R u105 Z2096 105) 121),Z3675,Z928⟩,⟨(R u57 Z1225 57),(R (R Z2376 u112 112) u126 126),Z4037,(R u57 Z1225 57)⟩⟩,⟨⟨Z431,(R Z1581 u96 96),(R Z2855 u120 120),Z431⟩,⟨(R u70 Z673 70),Z1886,Z3385,(R u70 Z673 70)⟩,⟨Z1000,Z2170,Z3760,Z1000⟩,⟨Z1345,(R u48 Z2442 48),Z4065,Z1345⟩⟩,⟨⟨Z493,(R u105 (R u65 Z1681 65) 105),(R u57 Z2927 57),Z493⟩,⟨(R u71 Z729 71),(R u70 Z1938 70),Z3512,(R u71 Z729 71)⟩,⟨Z1057,(R u48 Z2228 48),Z3831,Z1057⟩,⟨(R u32 Z1386 32),(R (R Z2641 u113 113) u123 123),(R (R Z4106 u50 50) u114 114),(R u32 Z1386 32)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1477 u89 89) u125 125),Z2723,Z187⟩,⟨Z574,Z1786,(R (R u62 Z3182 62) u64 64),Z574⟩,⟨Z845,(R u71 Z2002 71),Z3617,Z845⟩,⟨(R u71 Z1150 71),(R u105 Z2309 105),Z4017,(R u71 Z1150 71)⟩⟩,⟨⟨Z368,(R u32 Z1535 32),(R u56 Z2807 56),Z368⟩,⟨(R Z627 u69 69),Z1848,Z3337,(R Z627 u69 69)⟩,⟨Z935,(R u121 (R u105 Z2104 105) 121),Z3713,Z935⟩,⟨(R u57 Z1234 57),(R u48 Z2383 48),Z4042,(R u57 Z1234 57)⟩⟩,⟨⟨(R Z442 u2 2),(R (R u32 Z1610 32) u64 64),(R (R u56 Z2881 56) u64 64),(R Z442 u2 2)⟩,⟨Z686,(R Z1900 u69 69),Z3413,Z686⟩,⟨Z1004,(R Z2194 u41 41),Z3764,Z1004⟩,⟨Z1356,(R (R u48 Z2461 48) u64 64),(R (R Z4070 u50 50) u114 114),Z1356⟩⟩,⟨⟨Z507,Z1695,(R u57 Z2956 57),Z507⟩,⟨Z739,(R u70 Z1947 70),Z3540,Z739⟩,⟨(R u6 Z1077 6),(R u48 Z2236 48),Z3837,(R u6 Z1077 6)⟩,⟨Z1403,(R (R Z2646 u113 113) u123 123),Z4114,Z1403⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u32 Z1482 32),(R (R Z2748 u113 113) u125 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z578,(R Z1798 u67 67),(R u128 (R u127 Z3246 127) 128),Z578⟩,⟨Z876,Z2011,Z3635,Z876⟩,⟨(R u71 Z1156 71),(R u62 (R u48 Z2332 48) 62),Z4022,(R u71 Z1156 71)⟩⟩,⟨⟨(R u1 Z385 1),(R u32 Z1540 32),(R u56 Z2813 56),(R u1 Z385 1)⟩,⟨(R u6 Z641 6),Z1852,Z3352,(R u6 Z641 6)⟩,⟨(R Z945 u67 67),(R u105 Z2112 105),Z3719,(R Z945 u67 67)⟩,⟨Z1292,(R u48 Z2389 48),Z4051,Z1292⟩⟩,⟨⟨Z459,(R u1 Z1644 1),(R u57 Z2915 57),Z459⟩,⟨(R u7 Z700 7),(R u6 Z1912 6),Z3427,(R u7 Z700 7)⟩,⟨(R Z1027 u5 5),(R u105 Z2207 105),Z3792,(R Z1027 u5 5)⟩,⟨(R Z1373 u123 123),(R u57 Z2505 57),Z4080,(R Z1373 u123 123)⟩⟩,⟨⟨Z519,(R (R Z1743 u66 66) u114 114),(R u128 (R u124 Z3095 124) 128),Z519⟩,⟨(R u48 (R u32 Z758 32) 48),Z1952,Z3572,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u70 Z1093 70),(R u124 Z2257 124),Z3866,(R u70 Z1093 70)⟩,⟨(R u124 Z1410 124),(R u56 Z2666 56),Z4123,(R u124 Z1410 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1422 u96 96),(R (R Z2696 u114 114) u120 120),Z4134⟩,⟨Z527,Z1763,(R u62 (R u57 Z3110 57) 62),Z527⟩,⟨(R u1 Z802 1),(R u7 Z1974 7),Z3589,(R u1 Z802 1)⟩,⟨(R u70 Z1103 70),(R u124 Z2269 124),Z3876,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 Z296 7),(R u62 (R u32 Z1496 32) 62),(R u62 (R u56 Z2755 56) 62),(R u7 Z296 7)⟩,⟨Z599,Z1824,Z3319,Z599⟩,⟨Z898,(R (R (R Z2061 u72 72) u112 112) u120 120),Z3658,Z898⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R u62 (R u48 Z2343 48) 62),Z4032,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R u127 Z1576 127),(R u127 Z2847 127),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z664 70),(R Z1875 u5 5),Z3380,(R u70 Z664 70)⟩,⟨Z975,(R u105 Z2147 105),Z3741,Z975⟩,⟨(R (R Z1320 u89 89) u122 122),(R u127 Z2427 127),Z4057,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z474,(R u65 Z1673 65),(R u57 Z2922 57),Z474⟩,⟨(R u71 Z723 71),(R u6 Z1924 6),Z3488,(R u71 Z723 71)⟩,⟨(R Z1051 u69 69),(R u48 Z2224 48),Z3827,(R Z1051 u69 69)⟩,⟨Z1378,Z2615,Z4102,Z1378⟩⟩⟩,⟨⟨⟨Z141,Z1457,Z2716,Z141⟩,⟨Z552,Z1778,(R (R u62 Z3179 62) u64 64),Z552⟩,⟨(R u65 Z824 65),(R u71 Z1997 71),Z3614,(R u65 Z824 65)⟩,⟨Z1132,(R Z2299 u41 41),Z3881,Z1132⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1531 u96 96) u126 126),(R (R (R Z2801 u114 114) u120 120) u126 126),(R u71 Z312 71)⟩,⟨Z616,Z1844,Z3328,Z616⟩,⟨Z929,(R u121 (R u105 Z2098 105) 121),Z3707,Z929⟩,⟨(R u57 Z1229 57),(R (R Z2378 u112 112) u126 126),Z4038,(R u57 Z1229 57)⟩⟩,⟨⟨Z434,(R u32 Z1590 32),(R u56 Z2862 56),Z434⟩,⟨(R u70 Z674 70),Z1890,Z3386,(R u70 Z674 70)⟩,⟨Z1001,(R Z2191 u41 41),Z3761,Z1001⟩,⟨Z1346,(R (R u48 Z2456 48) u64 64),Z4066,Z1346⟩⟩,⟨⟨(R Z495 u3 3),(R u105 (R u65 Z1684 65) 105),(R u57 (R Z2929 u41 41) 57),(R Z495 u3 3)⟩,⟨(R u71 Z730 71),(R u70 Z1940 70),Z3514,(R u71 Z730 71)⟩,⟨(R u6 Z1069 6),(R u48 Z2230 48),Z3832,(R u6 Z1069 6)⟩,⟨(R u32 Z1387 32),(R (R Z2642 u113 113) u123 123),Z4107,(R u32 Z1387 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1479 u89 89) u125 125),Z2724,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z575,Z1789,(R u62 Z3183 62),Z575⟩,⟨(R (R Z868 u2 2) u50 50),(R u71 Z2003 71),Z3619,(R (R Z868 u2 2) u50 50)⟩,⟨(R u71 Z1152 71),(R Z2326 u125 125),Z4018,(R u71 Z1152 71)⟩⟩,⟨⟨(R u1 Z370 1),(R u32 Z1536 32),(R u56 Z2809 56),(R u1 Z370 1)⟩,⟨(R Z628 u69 69),Z1849,Z3339,(R Z628 u69 69)⟩,⟨Z937,(R u121 (R u105 Z2106 105) 121),Z3715,Z937⟩,⟨(R u57 Z1235 57),(R u48 Z2384 48),Z4043,(R u57 Z1235 57)⟩⟩,⟨⟨(R Z443 u2 2),(R (R u32 Z1612 32) u64 64),(R (R u56 Z2884 56) u64 64),(R Z443 u2 2)⟩,⟨(R u7 Z688 7),(R Z1901 u69 69),Z3415,(R u7 Z688 7)⟩,⟨Z1008,(R u105 Z2197 105),Z3784,Z1008⟩,⟨(R (R Z1370 u89 89) u123 123),(R u57 Z2499 57),Z4071,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z510,Z1704,(R u57 Z3013 57),Z510⟩,⟨(R u48 (R u32 Z749 32) 48),(R u70 Z1949 70),Z3566,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u70 Z1086 70),Z2238,Z3840,(R u70 Z1086 70)⟩,⟨Z1404,Z2647,(R (R Z4116 u50 50) u114 114),Z1404⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u62 (R u32 Z1485 32) 62),(R Z2750 u125 125),(R u70 Z277 70)⟩,⟨Z579,Z1799,(R u128 (R u127 Z3247 127) 128),Z579⟩,⟨Z882,(R u48 Z2016 48),Z3641,Z882⟩,⟨(R u56 Z1167 56),(R u48 Z2333 48),Z4023,(R u56 Z1167 56)⟩⟩,⟨⟨(R u65 Z396 65),Z1545,(R Z2832 u63 63),(R u65 Z396 65)⟩,⟨(R u6 Z647 6),Z1860,Z3372,(R u6 Z647 6)⟩,⟨(R Z947 u67 67),Z2117,Z3722,(R Z947 u67 67)⟩,⟨Z1293,(R u127 Z2420 127),Z4052,Z1293⟩⟩,⟨⟨Z463,(R u1 Z1647 1),(R u57 Z2916 57),Z463⟩,⟨(R u7 Z701 7),(R u6 Z1915 6),Z3434,(R u7 Z701 7)⟩,⟨Z1039,(R u105 Z2209 105),Z3806,Z1039⟩,⟨(R (R Z1374 u89 89) u123 123),(R u57 Z2506 57),Z4081,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R Z521 u67 67),(R (R Z1744 u66 66) u114 114),(R u128 (R u124 Z3096 124) 128),(R Z521 u67 67)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u7 Z1962 7),Z3574,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u70 Z1095 70),Z2258,Z3868,(R u70 Z1095 70)⟩,⟨(R u124 Z1411 124),(R u124 Z2681 124),(R (R Z4125 u50 50) u114 114),(R u124 Z1411 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821666 ok1821666)
