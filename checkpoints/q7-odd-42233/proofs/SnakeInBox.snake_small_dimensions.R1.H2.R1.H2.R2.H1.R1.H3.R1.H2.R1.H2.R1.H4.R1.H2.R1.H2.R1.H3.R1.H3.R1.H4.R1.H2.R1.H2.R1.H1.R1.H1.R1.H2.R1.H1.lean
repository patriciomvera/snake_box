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
private def s1821666 : Store4 := (node (node (node (node (node (lf 548883) (lf 16040452263) (lf 1712209) (lf 3350935)) (node (lf 10256777031044749778962) (lf 3825655849) (lf 977398781112287384) (lf 3162439)) (node (lf 14832345237) (lf 12819325087) (lf 56631493189671) (lf 92369177608216)) (node (lf 127005875364007) (lf 128107668906183) (lf 16040943823) (lf 128658296356966))) (node (node (lf 1417373) (lf 3691405347) (lf 102762974726248130400632852) (lf 3244303)) (node (lf 18143619768341) (lf 833265998702641304) (lf 6241869909) (lf 3473751)) (node (lf 14966579355) (lf 6644359235) (lf 1071983720075411622) (lf 119858042454056)) (node (lf 8560118005452542083208) (lf 58829979607107) (lf 958547) (lf 8560118005452542083208))) (node (node (lf 10134659219) (lf 93091568025198314593337364) (lf 103367511432038939215151126) (lf 3178789)) (node (lf 1269787) (lf 855787295844155546) (lf 6376087639) (lf 3424615)) (node (lf 3422904355) (lf 117111747322053) (lf 131407546245347) (lf 117659958689846)) (node (lf 129205167055019) (lf 5167996997) (lf 7986798679) (lf 129205167055019))) (node (node (lf 99516071190675) (lf 93696104730988573316399126) (lf 5973401673) (lf 3506487)) (node (lf 981871590655615122) (lf 103916399665309) (lf 1585318752055656480) (lf 3391859)) (node (lf 99517413531813) (lf 127007486173379) (lf 7315742797) (lf 126457259802696)) (node (lf 15906218149) (lf 8707854109071898132676) (lf 1711434936395595836) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 3288719405) (lf 663625) (lf 3547567)) (node (lf 118208171548823) (lf 3825639449) (lf 104576584825608357357961242) (lf 3490121)) (node (lf 2214846487) (lf 4228358177) (lf 108203214755541699262988326) (lf 109961363914776)) (node (lf 1035927981531652258) (lf 128107668906181) (lf 1076488969238724782) (lf 1035927981531652258))) (node (node (lf 647215) (lf 12282405043) (lf 119311307415701) (lf 3195157)) (node (lf 84628054252200188107194376) (lf 94905178115550791936065562) (lf 761941) (lf 3391835)) (node (lf 8191210140627843104918) (lf 15235326147) (lf 57731273269289) (lf 100067638165556)) (node (lf 58827026571307) (lf 129206509478091) (lf 1007715) (lf 58827026571307))) (node (node (lf 12013723795) (lf 103916265447573) (lf 122610110881943) (lf 3457321)) (node (lf 10404224882845128286226) (lf 4094124085) (lf 6376054815) (lf 3359083)) (node (lf 15235063971) (lf 116561924391109) (lf 130307900137643) (lf 128655075131446)) (node (lf 1053944579064422562) (lf 6241755205) (lf 1908921) (lf 1053944579064422562))) (node (node (lf 99516339658901) (lf 101717107859607) (lf 5973385241) (lf 3522875)) (node (lf 4093878299) (lf 103915929829532) (lf 1859683) (lf 3252619)) (node (lf 1368103) (lf 1035941177416278210) (lf 15906717868) (lf 1736788)) (node (lf 3288719403) (lf 5302214727) (lf 1711431637323710524) (lf 3288719403)))) (node (node (node (lf 40134926082057) (lf 97318524526761) (lf 5839167571) (lf 3227913)) (node (lf 118209782145171) (lf 101717107974297) (lf 121510733373595) (lf 3375445)) (node (lf 6375596059) (lf 1441185969646010400) (lf 128108608643239) (lf 1245208)) (node (lf 89464347826477860678565896) (lf 7969930299079227113608) (lf 1657385143260479568) (lf 89464347826477860678565896))) (node (node (lf 1695919) (lf 12550856883) (lf 118761551593620) (lf 3277079)) (node (lf 119307280507017) (lf 103916399648923) (lf 6241820749) (lf 3408225)) (node (lf 270365) (lf 1017924579749298371) (lf 128108608430249) (lf 117659824472116)) (node (lf 10994736874783114616866) (lf 120410416439491) (lf 811059) (lf 10994736874783114616866))) (node (node (lf 29138736029715) (lf 846776247694688404) (lf 122060287959190) (lf 3457327)) (node (lf 102814874558611) (lf 4094124077) (lf 14967070927) (lf 3375473)) (node (lf 12013887651) (lf 56630687948871) (lf 129207851638955) (lf 119859250413626)) (node (lf 7315365933) (lf 13758980293) (lf 1007723) (lf 7315365933))) (node (node (lf 810733705035423890) (lf 855785096552530070) (lf 119311441764505) (lf 3440961)) (node (lf 10805813403) (lf 4228341791) (lf 7181459491) (lf 3375485)) (node (lf 100616656707747) (lf 1646665) (lf 7449960527) (lf 1753174)) (node (lf 91277957943850287122169894) (lf 14966989007) (lf 15973728446) (lf 91277957943850287122169894)))) (node (node (node (lf 11275534473) (lf 3691421747) (lf 5839151171) (lf 3260685)) (node (lf 963870386017198226) (lf 101716973658265) (lf 999920078253801626) (lf 3539285)) (node (lf 12819112095) (lf 4765294659) (lf 1071984270166999238) (lf 100066832859176)) (node (lf 128104447385737) (lf 8560262142083443753096) (lf 1657384043480219696) (lf 128104447385737))) (node (node (lf 1812111379) (lf 12550824083) (lf 52232641470487) (lf 3522841)) (node (lf 7969822190145161576596) (lf 105015911211163) (lf 121510666338460) (lf 3514795)) (node (lf 1335331) (lf 46734412161093) (lf 61030076801099) (lf 128654940913716)) (node (lf 129204227498147) (lf 981897982156300482) (lf 1851570) (lf 129204227498147))) (node (node (lf 46732801155093) (lf 93696104730989123407855654) (lf 1777753) (lf 3359031)) (node (lf 120407194820755) (lf 499757) (lf 1004422578034032798) (lf 3482023)) (node (lf 29140078370853) (lf 118211393167559) (lf 1062978719843958954) (lf 116561655005256)) (node (lf 11879686309) (lf 14832771277) (lf 8255266875) (lf 11879686309))) (node (node (lf 47832447000599) (lf 1515577) (lf 14564368585) (lf 3547567)) (node (lf 10805813397) (lf 34638576148511) (lf 15772442819) (lf 3473789)) (node (lf 127005875314855) (lf 99135754527527676485877768) (lf 13503516619794991923246) (lf 126458467762266)) (node (lf 11745452199) (lf 14966972615) (lf 3219847) (lf 11745452199))))) (node (node (node (node (lf 548899) (lf 16040583343) (lf 5436465225) (lf 3449251)) (node (lf 100615582834835) (lf 3825655833) (lf 1794139) (lf 3342663)) (node (lf 14832607389) (lf 12819292335) (lf 61029808136231) (lf 98966247473176)) (node (lf 819750800968704162) (lf 119310502125705) (lf 16040943791) (lf 819750800968704162))) (node (node (lf 1679517) (lf 3691405331) (lf 102762974726246480931749908) (lf 3260687)) (node (lf 13745439023113) (lf 1531963) (lf 761947) (lf 3490135)) (node (lf 12819095703) (lf 6644392003) (lf 1908841) (lf 1376296)) (node (lf 8560118009301034123400) (lf 12175256455500821782594) (lf 958515) (lf 8560118009301034123400))) (node (node (lf 10403094675) (lf 101716973740181) (lf 103367511405016791359471638) (lf 3227941)) (node (lf 50031738724379) (lf 846779546229620890) (lf 6376087631) (lf 3457383)) (node (lf 11208532131) (lf 112163609419970) (lf 131407546245323) (lf 119858981978166)) (node (lf 129205167022243) (lf 7315497035) (lf 7986798647) (lf 129205167022243))) (node (node (lf 117108257235091) (lf 101717107957927) (lf 5973401625) (lf 3522871)) (node (lf 981886983818403986) (lf 103916332548268) (lf 1585318752055590944) (lf 3424627)) (node (lf 94569275629730) (lf 127008023044291) (lf 893005) (lf 128656283091016)) (node (lf 15906349229) (lf 1695823) (lf 1711434936395464764) (lf 15906349229)))) (node (node (node (lf 1597603) (lf 401455) (lf 14027440332) (lf 3383707)) (node (lf 118209782161559) (lf 31339638497305) (lf 104576584816600607743361050) (lf 3162443)) (node (lf 4228128799) (lf 4228259873) (lf 108203214782563847118569510) (lf 116558433779736)) (node (lf 1384489) (lf 128106595131529) (lf 7449976913) (lf 1384489))) (node (node (lf 148439304618014) (lf 12550840499) (lf 121510330671253) (lf 3227925)) (node (lf 101715094462613) (lf 105016045559987) (lf 6241820701) (lf 3440987)) (node (lf 1318945) (lf 13624729795) (lf 7047028777) (lf 102266661453876)) (node (lf 58827831877675) (lf 120410282221763) (lf 1007699) (lf 58827831877675))) (node (node (lf 12013756563) (lf 846777897163571364) (lf 119311441649815) (lf 3522857)) (node (lf 10404368998033204142098) (lf 4094124077) (lf 122610245099727) (lf 3457387)) (node (lf 11476983971) (lf 1630279) (lf 131407411962059) (lf 109963645616186)) (node (lf 1417261) (lf 7315497029) (lf 1777849) (lf 1417261))) (node (node (lf 117108525703317) (lf 105015642841239) (lf 5973286937) (lf 3350935)) (node (lf 4093911069) (lf 1564735) (lf 7181492323) (lf 3449251)) (node (lf 56628540153895) (lf 1035945575462789314) (lf 15906472108) (lf 126458065109076)) (node (lf 7449485359) (lf 6375989323) (lf 1958111) (lf 7449485359)))) (node (node (node (lf 145138219417609) (lf 11879694508) (lf 6107603027) (lf 3178765)) (node (lf 118209782210711) (lf 12416639157) (lf 122610245001371) (lf 3391829)) (node (lf 6375858207) (lf 1441185969377509408) (lf 131407277777063) (lf 126454038577176)) (node (lf 128104447402149) (lf 8560226109437932765320) (lf 1657385143260479536) (lf 128104447402149))) (node (node (lf 13825851550) (lf 12282388643) (lf 120960574849172) (lf 3375385)) (node (lf 101715094446217) (lf 103916399583387) (lf 121510733455565) (lf 3440993)) (node (lf 270361) (lf 1613893) (lf 15638012073) (lf 119858847760436)) (node (lf 102816082665643) (lf 129206509461699) (lf 679987) (lf 102816082665643))) (node (node (lf 46730922074131) (lf 846777897163456660) (lf 118761685827734) (lf 3391797)) (node (lf 120407060603027) (lf 4094074925) (lf 14967070879) (lf 3408241)) (node (lf 15235113123) (lf 12027736546106405347394) (lf 1071986469458690250) (lf 1523770)) (node (lf 11611234469) (lf 14832738507) (lf 1007707) (lf 11611234469))) (node (node (lf 954848893111279762) (lf 828762948696850582) (lf 14564384969) (lf 3473729)) (node (lf 10537361557) (lf 4228309039) (lf 15772475619) (lf 3391869)) (node (lf 127004935774371) (lf 44535120453701) (lf 7449960495) (lf 126458199326806)) (node (lf 11879702695) (lf 13893198023) (lf 3162371) (lf 11879702695)))) (node (node (node (lf 13423018121) (lf 3959857203) (lf 5839151123) (lf 3326221)) (node (lf 963870386419859607) (lf 12416622761) (lf 120960977551514) (lf 3359063)) (node (lf 14966595743) (lf 5033730115) (lf 1071984270166999206) (lf 109962437656616)) (node (lf 128104984289417) (lf 1663051) (lf 974965) (lf 128104984289417))) (node (node (lf 3422724115) (lf 6863008549520194945170) (lf 47834326425623) (lf 3162395)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 121510666272924) (lf 3539297)) (node (lf 2885984291) (lf 1459208065542299714) (lf 61030076604459) (lf 102266795671606)) (node (lf 129205167038635) (lf 1053955576194228418) (lf 958549) (lf 129205167038635))) (node (node (lf 46732801187861) (lf 93696104730989123407855638) (lf 5973401685) (lf 3408183)) (node (lf 120409073901723) (lf 499741) (lf 6376071249) (lf 3506545)) (node (lf 1315075283132653602) (lf 127007486189767) (lf 1071985919098699946) (lf 117661166649416)) (node (lf 12685025453) (lf 14832738501) (lf 8255135803) (lf 12685025453))) (node (node (lf 47832446984211) (lf 3825655861) (lf 119311307448473) (lf 3178821)) (node (lf 12684894365) (lf 105015911309487) (lf 15772442787) (lf 3506557)) (node (lf 100617059360931) (lf 99135754527527676485861384) (lf 16040943847) (lf 128657491050586)) (node (lf 12819226795) (lf 16040714439) (lf 3227907) (lf 12819226795))))) (node (node (node (node (lf 141841429446674) (lf 8781505959783715651750) (lf 663631) (lf 3482023)) (node (lf 118207768879251) (lf 31339772715033) (lf 52233044189259) (lf 3408201)) (node (lf 1302559) (lf 12819292319) (lf 108203214782563847118798918) (lf 100065759117336)) (node (lf 1035923583082487970) (lf 128106595147913) (lf 16040911055) (lf 1035923583082487970))) (node (node (lf 1679533) (lf 3959840803) (lf 121510599237829) (lf 3326223)) (node (lf 84628054252200188107210772) (lf 94905178124558541550665770) (lf 6241869853) (lf 3539287)) (node (lf 14966579351) (lf 13356277955) (lf 7047274569) (lf 126455112319016)) (node (lf 8560118009301034107016) (lf 12175328513094859710530) (lf 1007735) (lf 8560118009301034107016))) (node (node (lf 12013707411) (lf 103915996995733) (lf 103367511432038939215052822) (lf 3375401)) (node (lf 50031738740763) (lf 855786745484361882) (lf 6376087583) (lf 3506535)) (node (lf 11476967587) (lf 116561655931074) (lf 131407546245291) (lf 1490998)) (node (lf 837765199746654370) (lf 5436448837) (lf 7986667575) (lf 837765199746654370))) (node (node (lf 117108525670547) (lf 105015777091751) (lf 48934106505241) (lf 3359035)) (node (lf 2214830107) (lf 103916332548252) (lf 1585318751787155488) (lf 3506547)) (node (lf 98967322140834) (lf 127008023109831) (lf 892973) (lf 117661971955796)) (node (lf 8707709976289488486564) (lf 5436465227) (lf 1711434935858593852) (lf 8707709976289488486564)))) (node (node (node (lf 13020446866) (lf 401453) (lf 14027440328) (lf 3178761)) (node (lf 100615985488019) (lf 3825541145) (lf 122610379350219) (lf 3260747)) (node (lf 2080595991) (lf 4094107681) (lf 131407277777123) (lf 117657945423896)) (node (lf 89464347826477860678582308) (lf 128107132035209) (lf 7449747505) (lf 89464347826477860678582308))) (node (node (lf 1433759) (lf 12148170915) (lf 120960776315076) (lf 3277077)) (node (lf 119307280507029) (lf 105016045559979) (lf 761933) (lf 3539291)) (node (lf 270367) (lf 15235342531) (lf 15638257865) (lf 109963242962996)) (node (lf 58827831894059) (lf 129206375243971) (lf 1007667) (lf 58827831894059))) (node (node (lf 801725406134829203) (lf 846777897163571348) (lf 122609976533143) (lf 3244331)) (node (lf 102815008792731) (lf 499771) (lf 14967070935) (lf 3285391)) (node (lf 12013854883) (lf 56630687899719) (lf 131407411962027) (lf 116560715481146)) (node (lf 3020251173) (lf 100344827939109294114947140) (lf 15638143161) (lf 3020251173))) (node (node (lf 117110136316053) (lf 105015642742935) (lf 119311441764553) (lf 3375425)) (node (lf 4093878293) (lf 4228341815) (lf 6913024067) (lf 3187075)) (node (lf 56628540137507) (lf 1035945575865450695) (lf 1957999) (lf 128657088397396)) (node (lf 4228243499) (lf 7449731147) (lf 1958079) (lf 4228243499)))) (node (node (node (lf 145140366901257) (lf 11879694504) (lf 5704933395) (lf 3195149)) (node (lf 819742003801809042) (lf 12416639145) (lf 122060556427466) (lf 3424597)) (node (lf 10805829787) (lf 1441184869865881632) (lf 127008828350631) (lf 128653061865496)) (node (lf 101716168335497) (lf 8560262138234951729288) (lf 1657385143260282928) (lf 101716168335497))) (node (node (lf 1204243) (lf 12282388627) (lf 990910679573102740) (lf 3424537)) (node (lf 6789122479188201341064) (lf 105015911276715) (lf 121510733455517) (lf 3473761)) (node (lf 10805821596) (lf 42336097181763) (lf 128108541313192) (lf 1474612)) (node (lf 129204361732267) (lf 129207314800843) (lf 111830139851395718072385586) (lf 129204361732267))) (node (node (lf 46732801122323) (lf 1499191) (lf 999917878962077846) (lf 3424565)) (node (lf 120409073885339) (lf 4094074909) (lf 14967038159) (lf 3441009)) (node (lf 8338730055520019054755) (lf 118210990497987) (lf 1071986469458690218) (lf 126456320278586)) (node (lf 12684992683) (lf 15906480331) (lf 1007675) (lf 12684992683))) (node (node (lf 954862087519248530) (lf 855785096552431766) (lf 119311441666201) (lf 3506497)) (node (lf 12684861595) (lf 4228309023) (lf 15504007363) (lf 3416479)) (node (lf 100617059377319) (lf 57729259986953) (lf 7449927759) (lf 128657222615126)) (node (lf 12819243183) (lf 14966972619) (lf 3187075) (lf 12819243183)))) (node (node (node (lf 13423149193) (lf 3557187619) (lf 1744981) (lf 3162383)) (node (lf 963870386419851410) (lf 12416622745) (lf 122060489179290) (lf 3408215)) (node (lf 10671579287) (lf 6644342851) (lf 1044962122311188646) (lf 116559507521576)) (node (lf 6789194545579406164104) (lf 58829979623499) (lf 1007733) (lf 6789194545579406164104))) (node (node (lf 1812127763) (lf 1482805) (lf 103367511432038939215151174) (lf 3244315)) (node (lf 7969822190145161576584) (lf 855787295844221098) (lf 121510263619740) (lf 3359079)) (node (lf 6644080675) (lf 117111478853827) (lf 109412288176133265261609034) (lf 109963377180726)) (node (lf 102816082649251) (lf 1053962173398212802) (lf 958517) (lf 102816082649251))) (node (node (lf 10182836931263069331474) (lf 93696104703966975552176150) (lf 48934106603593) (lf 3424567)) (node (lf 120409073868947) (lf 4094074909) (lf 6376071201) (lf 3539313)) (node (lf 99517145063587) (lf 127008023060679) (lf 1941613) (lf 119860189937736)) (node (lf 15906250925) (lf 15906480325) (lf 7852630077) (lf 15906250925))) (node (node (lf 47832447049751) (lf 31339772813353) (lf 14564368537) (lf 3227973)) (node (lf 14832378013) (lf 12819325111) (lf 1053968771877191842) (lf 3539325)) (node (lf 127005338427555) (lf 128106595147973) (lf 131407411994831) (lf 1884262)) (node (lf 16040452267) (lf 16040845519) (lf 3260675) (lf 16040452267))))) (node (node (node (node (lf 1335443) (lf 1450033) (lf 663629) (lf 3514795)) (node (lf 100615985504407) (lf 3825639465) (lf 104576584825608357357961290) (lf 3424585)) (node (lf 2214846491) (lf 860289795624386718) (lf 108203214782563847118798886) (lf 102264782405656)) (node (lf 1035927981531660455) (lf 128107132035269) (lf 16040911023) (lf 1035927981531660455))) (node (node (lf 13691617436) (lf 3959840787) (lf 121510599237781) (lf 3178773)) (node (lf 84628054252200188107210760) (lf 94905178124558541550665754) (lf 6241869909) (lf 3359067)) (node (lf 14966841503) (lf 13624713411) (lf 7047274537) (lf 128654135607336)) (node (lf 1400875) (lf 120410416455883) (lf 974947) (lf 1400875))) (node (node (lf 10403111059) (lf 99517816152213) (lf 122610110881991) (lf 3424553)) (node (lf 50031738707987) (lf 1548349) (lf 6376054863) (lf 3539303)) (node (lf 12013838499) (lf 116561924366530) (lf 130307900334283) (lf 126456051843126)) (node (lf 1053937981860438178) (lf 6241787981) (lf 1908953) (lf 1053937981860438178))) (node (node (lf 117110136283283) (lf 105015777091735) (lf 5973385289) (lf 3391803)) (node (lf 1946378261) (lf 103916332482716) (lf 1585317652275527712) (lf 3539315)) (node (lf 98967590576290) (lf 963883583378350274) (lf 15906717900) (lf 119860995244116)) (node (lf 1433647) (lf 5436465223) (lf 14020074998952721350716) (lf 1433647)))) (node (node (node (lf 1122313) (lf 401449) (lf 14027423944) (lf 3211529)) (node (lf 118208171532435) (lf 101717107974313) (lf 122610379350171) (lf 3457357)) (node (lf 4228112411) (lf 1441185969646010416) (lf 128108608643271) (lf 119856968712216)) (node (lf 89464347826477860678582280) (lf 8560262142083443769540) (lf 7315726417) (lf 89464347826477860678582280))) (node (node (lf 1695903) (lf 12148170899) (lf 120960776315028) (lf 3211543)) (node (lf 101715094462601) (lf 105016045559963) (lf 761885) (lf 3375457)) (node (lf 2214830105) (lf 15235375299) (lf 15638257833) (lf 116560312827956)) (node (lf 58827831861283) (lf 129207314784459) (lf 811091) (lf 58827831861283))) (node (node (lf 1220629) (lf 828761849185206420) (lf 122060287959238) (lf 3260715)) (node (lf 120407194837147) (lf 4094124085) (lf 122610245099679) (lf 3342703)) (node (lf 15235080355) (lf 56630687883331) (lf 131407411765419) (lf 117660227125306)) (node (lf 7315267629) (lf 14027432139) (lf 15571026104) (lf 7315267629))) (node (node (lf 117110136348821) (lf 855785096552530086) (lf 14564384981) (lf 3408193)) (node (lf 6241361941) (lf 4228341807) (lf 6913024035) (lf 3219847)) (node (lf 56628540203047) (lf 1035945575865442498) (lf 7449960551) (lf 119861129461846)) (node (lf 4228243495) (lf 14027448523) (lf 1827007) (lf 4228243495)))) (node (node (node (lf 110512261243017) (lf 1466419) (lf 6107619411) (lf 3244301)) (node (lf 963857191877664914) (lf 12416639129) (lf 122060556427418) (lf 3490133)) (node (lf 10805829783) (lf 1597507) (lf 131407143297191) (lf 98967321215016)) (node (lf 128104447402121) (lf 8560262142083443769480) (lf 1657385142991847472) (lf 128104447402121))) (node (node (lf 1543675923) (lf 12550824099) (lf 1761367) (lf 3490073)) (node (lf 7969714099905612644488) (lf 105015911276699) (lf 121510666338508) (lf 3490145)) (node (lf 10805805208) (lf 46734143692867) (lf 1925227) (lf 126455917625396)) (node (lf 102815948431523) (lf 129207314768067) (lf 1859763) (lf 102815948431523))) (node (node (lf 46731190542357) (lf 93694038668630720082395158) (lf 122060220711062) (lf 3506485)) (node (lf 102815008776339) (lf 499765) (lf 14967038111) (lf 3457393)) (node (lf 1351717) (lf 127007083520195) (lf 1071986469458493610) (lf 128655343566906)) (node (lf 15906218155) (lf 14027432133) (lf 8255266907) (lf 15906218155))) (node (node (lf 1237015) (lf 855784546461073558) (lf 14564384921) (lf 3522881)) (node (lf 14832345243) (lf 34638576148527) (lf 15504007331) (lf 3441021)) (node (lf 127005338443943) (lf 99135754527527676485877828) (lf 7449927727) (lf 1785946)) (node (lf 16040468655) (lf 16040714443) (lf 3195139) (lf 16040468655)))) (node (node (node (lf 147339658756124) (lf 3959873587) (lf 102762974726248130400632900) (lf 3211535)) (node (lf 1253401) (lf 12416524441) (lf 1810525) (lf 3424599)) (node (lf 12819095707) (lf 5033746499) (lf 1071984270166769830) (lf 117659019165736)) (node (lf 8560081976655523119240) (lf 58829979639883) (lf 958563) (lf 8560081976655523119240))) (node (node (lf 3422773267) (lf 93091568025198314593337380) (lf 103366625961301253300994070) (lf 3277083)) (node (lf 7969822190145161560200) (lf 855787295844221082) (lf 1826911) (lf 3408231)) (node (lf 3422871587) (lf 117111747289283) (lf 109412288176133265261609002) (lf 116560447045686)) (node (lf 129204361715875) (lf 1679437) (lf 7852433461) (lf 129204361715875))) (node (node (lf 10182981046451145187346) (lf 93696104730989123407757334) (lf 48934106603545) (lf 3473719)) (node (lf 837756402579759250) (lf 103916399665325) (lf 1585318752055656528) (lf 3359091)) (node (lf 99517413499043) (lf 118211393151171) (lf 893035) (lf 1638472)) (node (lf 12684992677) (lf 15906611405) (lf 1711434936395595868) (lf 12684992677))) (node (node (lf 10256632915856673923090) (lf 31339772813337) (lf 14564270233) (lf 3342661)) (node (lf 12684861589) (lf 12819325103) (lf 1892455) (lf 3383707)) (node (lf 127005875298467) (lf 110514274869385) (lf 131407411994799) (lf 1917034)) (node (lf 12819226791) (lf 8781650092566125297862) (lf 3326211) (lf 12819226791))))))
set_option maxRecDepth 524288 in
private def p1821666 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c2da46518dca16d230dc6e30b69186636f85b4879b1a3c1e641f18ca207c200fc61b003d185e30b801e8bff186400f40058bfe00122fec5fd000917ee2fd80048faf13ec3eb407d8b8601f23d2c5d90f49179e2dd85e690cb012c43242dd8b7a0b7245cc5c5117122fe11988be913f0a7c46f48778b7a21da3f0c5bd0fc120d60e988e28ddb0f4444f464184be096c0b485b3106a147a2f9c4ed09de00140ad85f30dda190247bc231118523d60998289062123ce08184bd11e3009417448ef876a13cc2be855291db0ed41ff46cb8db21b2a32ac6eb0ca9187609082be8057187401542dd895e0b742f140d781ae0032475c5d111d3157c2f048e789461d9a462c8c50b2117de2fb80048cfb1ba433e48e5808603cc03a48e3828a059a470c14d02960af246fc01708fe02f246ec5d311b7128c2ef48d983a60af246bc1c3057923561fe803291a7157c3b648d186aa113a467c4cd0be11b462c886bd8da21af2466c3b30661232e09280329193105c3b348c78b2623162f087b18de61b4a2b4c2c5057a03d43d845678ace00942b446818dda1a02461c17904dd230639d85c50e9d22fe0bf8276917b048c09387da91771bdc35984af0bc603ac27048b980f2119422148b783fa071a45ac297011622d405e838508a522d607c813502361142459c4090ade14942af85909163116c42448af849e092c07f8072915b0b343ab48ab8502087c17682588dc31b842da48a989ae00ca453c0f5004d229610d82190e75228e237842e9143048c22b461d8dda187244fc3270775214e2da8853087918c639a85bf0ed1188e015807f0c461b34318489d843608fa44dc2190f7d22661078598912f177c402841e8d2b1bac34a4895846216e231ac6eb0c69224e15085ce9123154424e488b84321fbc13d888a911f052427e46878dd61a1a446c46d0f2d222e37b865d04b52226033824c8cc719e433148878aa20b12442c04b01bd05be0b786a08ce71b5c339485988c221623f7c2d70b7a178a36bc6d90dad1a5e34b87ef048101f612d807d04b11886310802a8d6f1ae435b48838ba2157c2ef488180120374420487f8faa14fa43ec133109a21ee35784e090f30b1c2f148778baa0b3c2f146498baa1922357c69b0d5d21d63ef86f08da31bfc368487384560afa438c06d017d21be27085e310db1bcc358486b852e02f2434c56f09d61412433c219047d181e30386b6902f022c40b486590aa16e22a6c54d0589218e23985ce90c311a442fc13309c121760b5850690b7119c42cc40909bd1976375865c8d831bac360485789e6154a303c8390c0e1b6a330c6a30d72198242ac007001213f2429c69d0dea1b82426c5c510992146107818e909f16fc416484d80f21102425c20f0b252126208841e908f0a54139484588221082421c17f0a4121061dd849c8cef13f42dc46098c1219da2f3c4110952108440285e6907f087c12d483d852608a4125483b8812164241cc4090b3120de176825a8cb3127c19984328c67196437f86328fd71fac31a45f78dde17da405c80b0be1185630a802a906b0d2c221483380f2110a3d0c34d0812164436886ff0b821e82418c21904b520be09682f50625184e309801e905b10443d4c059084117d62fa87a890570d3421e48298df61fcc210482780b209023d2c1ab035e122424380c3018e0e841ce87a48d171bb434542e5864e0f441a342e385ca0084171482580920252411c179034520860be851a903f0f6c1a3481d8ebe14ac391481b86b6146240cc5850065205e2388452902b1304270481386961482408c16904b11a7e375869e8d371bfc34d4191841e0642312c34d0a09180601586010c49203e16782a6901b0c941b4480b897e1392404c2930b9d201e06e82c48c97182432546478dd6191a301c6030ca920163018694900705e428d480184620bf415f47ff86ba14623fec1ff0065194e33786f50ca518de35c86368cdb196437f866c8c771bb431d47fb8a661fb23fcc229052609c2324c2cd0bc5181630286488fef0ed424e46f38dea1bca3fac46f0b9d1fce30386968fe31a5c3f7c6b90cad1a4e37a86928fdb0a6c2e747eb8dd61b523f4c4cd08ad199625185e28c17182c33246898c0e1a223f3c305060600ca3f2c46d08a51f8e114829304e5193e31f86cd0c9d1f8610d82cf047d1f7e37f86bc8fbb040c25d83d307be15623edc46f08a10e8e18d83c107460cec34586ed0cf51f661fd87d28faf070c2ad47d58de21b2637f86c88fa7080c01947998b7a1e623e8c18d0d7a1bfc32247cf8562125a3e6c3010f970bfc019407d80fa01ec0b646c38cbe05be36c86c282db05b40b787918f2200123e4c04f08411f1e18084d70be11f1609b81288f87040c15f47c181ba125a3dfc07904b51ef60b582588f77134c3dcc4d100651ede27985b88f6b08dc3d9c23900191ec62aa855b03c60f5401347af875e009a3d6c5830c3f160401946158c3e17e600f85f90c291eae2b785068f5317cc00247a789f20edc2ac47a5800a007c2f986ed0c251e8e37f86588f431af4282479f876a1e7626884948f3716dc3c4479985ae17823cbc35d089d1e562e085048f270ec41984791805617dc377861e8f1f187c01546038c061bda3c6c329064e154a3c5c08b08a51e260bc851c8f0f0574127478580da10c23c1c0f3004d) (ReplayFast.packedGroup 6 0x18fa519c21904f60962255c13109561382518c0ff00e128be2b7873886e71c5c39b872906e61caa4dfc7730e9e170c4df49a9841a185218cc319135128b633d833a9457040c07b82c094530f741a14a2788f602da512c1d30389288e279852094430934128829b02c5287e36b8838943b0b5c2f44a1b80f20292301c6030fc1286608e8096942f024c13b4a15882e13042204849895221224e6c52f1399284e24a83fd0aa528462c084d10be1283e0fa8212941b07fc0c24a0b84020612504c5bd041e0b5c4634a078de619ba320c5c50cba1a7c3204a058b76129c2e985e29407104c25384208c23083c169c4090b2d05661698159047d004e3088012940319bc37987ee93ff070417f82c4905b0b5c1874117822e02723f9c52f0b9d195e16b85bd00b212a423482410cae19543f986f7084216ac3f74403898e100a34bc05908be1a5c41649fd8b7a26ac2f049fb830614824fcc039019127de25885de93eb198c12e47f1882601643f849f385d6258e25f85f085e30bc44b140eb862603ac18743c7878a0f1c42449f1898221624f7c20f0dbd0d461a684eb06a11efe2e287be93db02fc05d8117026927ae20886050d5e216a4f4c52d06cd279e42c86b30d621a7c379843d0b56177a4f2c5330b9d20ae30c86f08f2b0fd424d4791823e0c1a350c9b3062118e608d81348c0b170441543518ade1e52185c06d0499097e0b580790b820d34294801111721a8435286050c72198c0c780a70616097a1a7c34f06a21e424f1c3dd004d2786027842e86df0c941b749df88c6131c49749dd857e075416249db859a0dca097c2db025e0c524ecc2fd0579275e182809693ab0a4c13747f18b7e0b3c25382410fe210824e9c11d0129274627a89cf89ee00320f7c25b03de09724e6c179052a06823d5c4eb0f55272e22983f9101907362098488836304ec0e681b0807b18ec01e49c98de219e424346698cd21bf2413c289104d271e19c83768a0b14142d7843c930f08cc4c349c58cfa185a4e1c2d10aca1782050c69f0d2a2594050884493830a340998312937f05ac49e49bd864e26ee1e883429373261421949b790da139a4dac97d10ed184630886169367182435d49b1880e0f2c2c840ef826203bc27049af88da10b24d6c4090e35180e30188769357180c12049a9883210f24d3c87710da137a4d2c4a310ed268e42c875e8ca70a2432949a1882210f24cfc52d0ffd267604682708dc311fc370486b811611dc435499b846600323cbc4730f2d2526164894893330c941be83429317262c24a4991846a16e2252c4a51321265e16488f4932b08cc4c9c4fb0b7126460618488931f0edc006481382d2204a4c6c9850935262e090849a93130604290498782f609ba4c2c0f3008601c24c1c0f308652606333866e8ca7086c329497f834e1552473c2cd02660c42086c4a911cd00f6086803d0195044e08984c70f1d25f637d86b709c1106e01b841b0881100e20184e492f711bc23e870c92f316dc28d4977883600f4220497588ee256220ac41500aa10824b9c14b0389194e164865292e31a5c42246b984661ae24b7c47506ba114a4b6c365006525ae27985548c9f032c32781b092d311cc1cc465380b223d4329824092cf13ec0dc855492cb10442204963859204b4188437b80220dea315c62b0c4125861fa86ec92bf102423584de8f5311a43d4495d897e01dc3ed495b88e22566045845092af022c13849558d0219ea4a9c20f0d9925462048762929f0e943458612929b1abc42c494b88b611843ac4949841e0a1c187494787f60d9a4a1c5b704e11e963b884c10eed0f9e22d877086e7083c35440058676001433f432186420f9c210841f00aa0dcc1e289428d9319e436487a50a7d25162fd863c92870cec33d86810bea13bc1a9468387d20d4c002868292831ccc2608730927f1d9c2608764927b087c12c493b836a155a49cc431064a114a454c4d5115124de1f883f9072d24d617682cd061d15a60e185689267101c202861492631dd43b985d10ade14fa497c079088924b60be8520925700c41fa855b03ae0712494c5d50ba21d5a493c71311661c22492c1250135248e1fc836e9243128c3bd491f8ade14f248ec12101bd246e27d822d0b71246627c85b8922f049404b49158cc20972489c1250139244627a8518921f08b42dc814904952436485871905061c02485c28d05021c12484c55f0efd241e06f849a920b128c3bb49038e1e01e43a1490191fe12ec21648ff8862040421648fd845e16e2375c4b30dd523ee048827091f3174c2ea875091c701b405c48df864e0cfc37a46e9800e08bc37446ff90ee1cd221dc43b04b91bd62a981d70ad51bbe3a282970e211bae24684b503ae009a374c0670dcf093c12681df02c51b961db83af091a0d0c21646e388f21b8629685ce8dbf0bb4140830e8db30edc19841d78aa6075c2ad46a98b861aa2366c133051a0c5235cc23500191aa610f82ed050205ac12c866b8cda0c3a2f3c45b0bcd007e335801e800b19ac00245ff8d9a17fa2fec6cd0bf91a36366868c8bf71ba42fd46438dd2190a315c6e90c55184637486108c531bbc314461b8dd6186a353c6f50dc11a8e37a86a88ccf1bd433346198dfe186233cc6ff0d4d19a633c86688c7319e431c468f8d721a8a1e6c6d9079907c636c81f08b6b)) (q (ReplayFast.packedGroup 6 0x1c1a382e50046037c5b54b6d89521da25b5c4d109312be614d8af896d31dc43be83510ebd2d9e14d824a96cb13dc2dc4b63869a1dd25b0c9270e292d7e3bf84eb0ef92d7632b87109607134411b80070f2a0ae415780d5092a16e41d3814914a614cc5814b5b8b761da25accb5908b6118c3854b598eca11a43864b5796ae17142e1877296af1d042e0874696ab1cf43a488b30e8d2d4e48486f30f322d462e8877e969f048c08e82c485f30474023809c85ef0bdc17c878e88771a7432d843a969b1e54376849a955f05745574b4b8af617c25a4c44f08a20d940448032802704c40998012968f01b42384b45810a115a5a1c1ff03050e4e1728392968322a44464b25940e2522590c4d709aa2d040c08b250b6e08cc5904b25830209dc592844d12592d0611a803303022af259fc2cf14ee2cf633482a6967712843d449f988da27e259cc30500652cde21888ff00e12cd6454817504e92cce21980ad08591e6e29883570f352cc62988af0964f2c7426b8b26960f00cc1af8b06965f0c14046827695e316145784b2d860a021c13a4b2b86c60032594c09316112c9e58e84d500652c9650b8abd16122744590cb210019285e1828a1696470b5c1884b2186c6148258fc09113a11f4e1fe81270fa52c7604884569637135c049851708ad2c6610788c6894f08a414784a6962f0b34473866f0de6199258ac03306062a142f84b13834606840ec8212962316042f84b0f84520a3c5494b0d89ea0032457c8af00e600840b14b0b83020c0c1374b098b0a161c0194b079152115a078c0b501e204d2582c2fd0be1271e1e389c680d301a412644a782f209ca245c4a709152c0e018802f004e03841da82150ace07924f1c8a3147e03fc4f147af892e125406a87ae80fb197430d84ed00f92c0614b829500312bfe237844e95fb14cc23c82950b9d2bee1818ab695f3057412549478a36251c28e41bf837e00ca30ac39d0c292bde0db82bc95eb16f439a4665890623e43324af381aa009a578c35b0a3d2bbe25a84b3004d2bb620b84c10c0911c6238843095d701b4574c0fd085d2b9e1ee83df08652b96226892495c7083c0c7864710d319c453c46c38b8621a4361825a95c3077c56fc10305cd2b760f181e104a52b6e5038a6695b314b41c9838f08fe0062543c2730a3a2a1c28d4ad78f62164256ac0f715352b4e2288ad180820252567c2ff057a07f42f8461d824e1872566c5b70a3a2444565c20103052b262308604958f12cc24d41c58ab2154c0fe81c49587154c5618556958b18a43174ac389f607ec0e2452982d614a4284416f869a11942e0835102de1112560c3f306560ee255fc52f0a352af60488276957708dc0064ab98012025a55bc5870be12a6e08e8a9a956b157c39c4ab3824e047c24b49f986b2113a106c2d9041a0c3a088c48b090e04444fc408f811e0032558c0d9117e0032557c17303412ab6395821f0e512aae1e983ba9553116c26084de906f09ec41b4aa788222a9641585de954709ec143871886e71cac16683729543048c1834a9f893a125407b80de953b008425e4a9b808e037a54cc7290e061cac54bc28305da239a517ca2f0e6d06f60de82bc87df0f3c24e849501ee0f6425e43cf87de0f3c2054a9585ca127424a80f707b612f2549c17504dd2a4607f82e8951f0a54162814b03092a361ca839707ae0d1a545c55d0aa62422544c1f503452a1e09187d8950b080401948fb8cae1c1244dc10d0bbd0c862d7832084bf119412f489784fe226a25cc23511f512de25b802309710c862cf832088bf174444b425f8502097a050c45f014114162e085048fe3086c3f846978b7e1a5a329c5bf0ca52a0e19488de9137171444d46578512195a201c461080528762de8a1c82b30a1c0ac49df8b8a277a4e1c5d513851ea62df87a8894b176c2524683863e1a0a495c3fd125524be2e2892e94ef175453b43518a4a0d42501c5bb140510562df8414925b13dc4964a4789f6291a511c57b1445276611889d892e707e44b944b187e612c2512c1451449274e02389d29037206c0194a19808e2862540c2c7009e093253fc5bd10cf0b5c13d886694fb08c417e826e94f7175416789fc94f30b344f74a778b7a0b3c2f04a75829a060a21dc43b109927d64fa86c694e7281c4f74a71828a058a537c17104dd20fe176883e92c70bac4b184e08d530b343544601843209722bcc6010af129b6005836683a3002403841cf839e074418a4a6b84522752258c32b06d10ce62dd84b10672107a4d4c20b135129a62b2820d0b250646008828d0321299e2ea82cd0bc129961db849494c70cb41b44a6181ba0b0a52fc2d70481225e2af85bb112d2976503831094b712a44414a5986520d1a52bc0dd093529562dd88b309521b4c379888294a70ca41a14a51865228a2527c0490b71293605f80bd00820272525c06d085d10ee2e285b3087526ee3c689ba949309cc50682708dbf0bb410f86df130326041524a4783861562367c24f049603fc36742e185be0b8401346cf83c6009a300c6010d9d291617f85830be1290e29787ec8a0b1f7c34d850494830a6c14e8018909f117c4274a3f88de10b251ec3df0206009a364c1770a35175e2eb86c8947708b451cc22f001928de28d851906ae05fc0064a3580ce01bc07047958f2a125a346c3a50d1a) (q (ReplayFast.packedGroup 6 0x14d401183db16060a6c4428aad049930362998753181a10ac607877d18271c8c608c9db0e89303e1148293173e16e40a486e6981b0e243ca842f1817246c5cd4c09891a17c45e585830a9e08540f24c0785da1d1a483c333103e0d1c1a282e5120e0e245e08b6d180e1d4c5ad87690baa300437b869511621dc2603cb030046221401285b9155a09440a48a20980b1b4c2c94c0392961d6c2338764910b126c4c58884915705ac4554c018bc60b343f7872a86d32f0446783fb06d12ffe16682d70e5522b649488ac97fb021c01948ad8bc6177c2af88ac97f71ae42dc4bf984de02ac13b4bf78eea21243b64bf587f20da25f9c0470019284e254874c8933049408e849886fb0ed450941bf837e1554542837c96c71e043b1895116c60dda5f8c773109a1c4a5f7c70b12a61c72154c5d5055126fe3a7874105da26fa5f6c73d0c0a1d1a564c76b0eca2b243ac4beb89521d925f4c2ed0e7d2f9e2c98be5841e1c8a5f1c4fb17392f862a981fd0ab12f7e2c1893a97bb2dec0064bdb8bc62f662ea875297af160c0da855497ab03640064bd3969613cc47784d30bd6288c2aa81f900652f462f88bcb09292f3e0b0824a97970fdc37647958f2a2d3421784d316fd0aa616782a897932e742294b7b89f606fc2aa41b989f606e42ac4aad892a2dec24d48a5914a2ab25c6c26f001a05ec0194b7b82422dfa46ac18104ed045e05f86e9022e02ea3dcc9bd06860f6c24a4795892a2ec401786ec8cef2ddc43a8b7a82a7054c33b88d5171a0ca419387b9179119de33b879507b6054c4cc8343070e0bfc180888f91da00ca155c2ff042a0aac2dc46778f2a0f6c0a9849f068e0d0c2158aef0a6614b4484867715ea223c1cd8bcb179b28745bd4bcb96be1be4365877f0efa174448f467784561f2c0af8676911f0bfc10a8bcb1786223c2dc4bc384562f0a5e5c2ab0b7213f40db87cd03ca1344157849c91ab0ca4193855916fa1e3415c849d024e23523dcc2ff0f712f2624e82b70b712f1e0dd8558971b049c5c64bc58f6a16e25e1c23702c923b6268858111d92f06266844e8f9708ac3e54bbf8abe1d225dec56f14110aae15a82ab03c924ae0058bab1256049c0194a398b72246c51c4bab80120edc5d54b8390ee2dee441873885230944125829100e5259e080810304a10a3e1478b9e8c3f220c3ab437d82aa00320a9c1530f2a0df42468bad024e1ee21bec79502a62dec1be833d08560e1c1c5838917060f6c4cc861f0a6614b42f68966977323f4006496795de12d424f82eb12ce17245dc8123023e003402686e90b6e085c2aa81a706e61d4c5ddc2cf10ee175433482a4977304d418380bf16fa2eb4006809b0b6e12440264bb7809a003230fc3050606187c5d9c8ed00650df6172837d103d2ebe32487529707054c3ca8b83024e12342658bad00652e0e3ca83db13322e0c1c4844e97070f6c1a48425089d2dee1ed89bd06860df60048baa82a717bc0a9426794f21c8a0a9c79502a600241938baa82a72dec5c6879515de109421584b507b60d0c1c5837d089e2e0c299852d060e04d410a82670d7216e427e8855029e054c0a4809703ca1f8c17149bb921226ea5d5c7d309392e36017811f0dda12725c1c79516f612d4018802d0dda127406f852d10c92dee3ca881f05ca00243e985ef093926ee37985de8fa703dc08f80de8f970b84128479593762acc3ca8b7b171a2eac5c187cb176a26f43e94b8d85fe1e525bdc79517061f2c5328b6b8f8200324ddcb8d0f291f4e3e985570572126a3cacbaf0f962e0c5b58ab317622ecc00480330f2a0ff45bf8b7b13752ece3e58b8316d62acc5d98bb5867a00325d9c9bd0936037c01180211587294c0e249bb93762b0c1a14bb1892a125c4de8b7f16f52ebe3e58b8316d62acc1018bad13760e242178b7f0bde125a5b5c2e516d62eb4019849512560ff452c8ac3804a2b0a5d6c20312762b0a5d0c7c1174212525d5c03307ea295a5d4c063085d2cfe10d8b3e974f115c227847713a526fe3a089bf0e3d2e96033806505c607940134267816e099c05f4ba38e6e1cb439c8a550e5d2e2e018830697072e0c3e58b8b16992e86193800c973f08a41274b9d808200325cdc06700192e661be8b94972f02440064b95864a0d9a5c4c047012d2e0e2f78b8282df1d7c3a2877f0efa1dc40b7871097072e245a6811f16fe12541e8832717052e4e0b281e493f714bc4fd4b9189362e3e06e800c8f5705ac3d54b8d85ca1f2c24d8b8b81ba0adc00683290b712e2617285ef09292dfe0218b7e8bc324242f04b0380460094173490786fa0c941a247cb920e2c0c55987ca970f0b5c39a4b858b92243a483cb031566241c019416f80f205ba223c44706cd241e48384fb16f9241e01689070016001c5a680df16fe008c5c1cb7b0685241e4838b0305ca2e0c09387ca9707126406d87ca96fb080c0fd8554920f002c1a382e516d6008c003890696d7049c08f849896072c0c5b58b7d071200bc003879516fe10ba5c0c15f004d2dfe07980de96fb00bc581800b000e0d0c01180df0f292dee1c4842e901f086c4074b798d7a22ca5bbc7370e621ce41a8872c96eb14840a685b880eb02ec05e80f900e9141e2758506932f1d5439b89970e252dce3b684eb0ed52dc63a784110e992dbe1c4837d089d2dae581802f0016) (ReplayFast.packedGroup 6 0x6641294b5397d619243a74b19810a003257bcaad0865076e4c2842e833b077c0ed819c95e7075c3d74ae395ba2bba55dca6115dd03ee07c80fb049923464688a3a953b07ec15f4a7190aa08e42dc4a6f846629ba530c2df02c208ac1254a5989f20edc0eb4a478c921d2a2b4c4fb046e15a21a4c23906911ebe57787ae8cef13e41db8676814b01dc05246d989f21b62522c1d314e128c604883550019279e0338432937720ec3b049b992a21642498c2cd1631244e041800c8703115c1c084509217238c57789b88f9701bc3e54907859e086c15248e395de125a148c02113ba0b7c06e8290910f0eec52b487389521d62433c23914c11f2e57784328cef0d541984669892e125406a83ab004d0d2606e87c113ba0afc24e8aef02060f4c25e41bd93ba2bba0dbc3b1006506ce0128a9c82df21cc16181fb038d054e0de83db036e14b40b78349096a14bc4de81530a4612740d98a9b169617c448485c90a2609d4391875f0ea61d142048a790ce622620d9c1b7037a0f6c1a4852d14a626f40b7849d0686002c57789990a5e22540d989fb0b0a141e01980db093906de0db816f15290e261c48184870f1c7c3b987750e8205ac283437d88121d620dfc5070a160d343b141b782de06f424f8153096a10ac57785f10b9206dc4838009064e0ca424e85b90182037c10b802f005a16243d381a703aa074c1298af50e6a1d4c5d78669055106de0b781bd07b6266457f81530be215b42e48aef085612d4212849f0a460df433b838b070e0cf429981bf01ba036c09a80bf0f962e244848abb0b7213f40db82bd058e09c45af8af516ae221c2f447cb81b629144474677937a294c24e8c150b72225415882bb16ae1f2c10381e502ae1dfc57a86770ba224244dd85df0da61bdc5aa865510cd1f2e4848b5f0ebe1dc43be86250d7a20e23d9c161049d0df63e5822b03a60df23cac6f3175d0d262968348887707542ac416f899a134c26881bd091a0f6c291816f14b20d24299852d00662f845c6416f89a22e642698153037a123c25f83db093e148c21284b5085605bc296852f17a60d0c529801d001200cc2dc85870a42262431c816903f2244c05b843b0ea61c8c3af87450e22242c0088ae28877242411582c115ea0b1c3b887450b8a1c8c3af87710e8a1c4448585e908c2279c379843a82df06f4577842b096a109426984d102a6123c24684bf093e1e54483800900160ca419e80330b7214d45ef82110f660a6c0b0828f122618e4471816e8f6724a44848b5f097e2bd411d89bb02ea1ac445685eb0df2081436581a7134624c23cac9dd0b6e2f1c3ca833d0f691e564ee82390462244c25f85350c7205bc14f80b8837f06fc3d989dc8d0b07f40fc8520871307e41c442e5845216e20dfc237036e0b120dec1bd064e12540de8327065206fc004852305ca1a1419e853314611a165a6891d00460d242e3879485cb06f4193849b01aa262c19481bf02a60ccc291863909a2133401982e5148e14cc297868518262e8a342cc0316a61a1457985d116c52bce6018b530d7e2d6c48487990dee1a545b48bf6948f0ca41928523146214d400e85870a42171c2e485b90302293410b822b0e6a2d743b442e586520c9419e833f0b72009c15881b3042217ac1724a318a5a2e324b0c34d0ebd2366254873e836706cc29a85b905622f0c0f281f703e614823e7c4a90c91124e1768752871307cc0f2437d85c20af21a3c4110c090b960d988d903c906fe4c5837d17c200ca0dec153037e2f4448381bd037e258424d82b3056203544c58a5705ca054c2498b6509a2133401985b9029e2d441c488f1068d0e265af8af5058e148c3e783890a660d0421780271462076c5fc820516ae15b42f088878dee1b043be874510ba1c8a3e7c8f1068506f60df890702a606f45d08af3046e2bda0dec96114ae262c268800d046e06f4019449392c22e420dfc9070926221c3e08495092e1ebc3e780db03be0ed400684fb037d221e0a98907148e2e440a98907148e221c3d985b88927241c0a988d709262daa60bc2bb0ab1124e0a9890711ae124c5c84c158ab20aec2dc449389261ecc15f4a47948e124c24c48878b6e124c44348d7846e235a24cc23709312bce24a849707a22bca474c0db058921fe2e8855f10fe23a246cc1930409207e16b88e88933070c16242e5920e054c11582e509320f6c2158aef05c223643e5449985ca241c1158499071210a42e689bd049e16e452b81490019126648382e5045610bc0338c05120e0b940a9842f103e1ee44de8498982708ac2dc4499897e10bc0338a4b04560da42688499001a291c0b7481f80ce01bc40f4c0596ca003240fc22b06820b840138af700190b9640f890705ca295c29183450a6614b40068a47171b24245ad877d0e461dfc5b685d10ade083c4dd8c0489331fe4149849917193036556842e9813304c3a94bcb830209ba5dec8751105266e5568b4d0dda00bc5bf4907920e14b44de8343177a0d12483c907133626f41a18bbd87b62ab42e3842e933714cc0a98907181a0b8c4cd8aef17961d4c3be85d50a46304c60489090efe1c8c5de873498132f7c0dc81850d7217241374bcb891a30242f881651796152c0a385b8933714cc1c48795085e1d4c3be8c13182a01144cd4c158b7213ec5ce85c91491303660689bd0686)))) (q (q (ReplayFast.packedGroup 6 0x111a43bc1e3147920ae10d85bf09521754415887682e329bc0b88303162524ae26488d3825a13822bac5750f1d218e4158c00909f0ddc3b8484197e21d1a3e4c47308a228c422742dd85ba1cc23dfc5250a4e1c6a377c877100a213a36ec27b05061c0a325c64b0db91b5645385f08d2f0bb4382464f8cda0dde10f82830c9d016e1a58401071d003e02d800f05260a6c065cc090ef9003e02d8b5b0026173c3be8b6d175e1bdc36080cb08ee11fc3b8875f06a214943bf800f17a9032e5ad8b6d175e1bf430486fb0d6e1bdc34a87690ea6173c22c871102662a5c2738745081208a43af850b10c61dc44228497009e06cc56f824c80b7016c3be876901960ddc02d877d12ea0a7c60440cb8ed209e425487530ee21cd4166821b0d2e1c4414f82971811016e02d801310c6032c23b876906ef1d4c39a83770e21016e02d86c58efa17362e0877080b71df45ec80130ed21b142d887350cae1c4424185cd00b614943af46c58ed21b143a9821b0e691b165ad84a918021bdc5c1861a8d87087c47387048cd71bdc30d865397061da2312c4770b9d173623f85ce8a1701cc126824f16061efa039c04301e601ca282c47708730a7c2e74381842e16cc3e4824c86ef086c32b42dd8e9e1d94329870c859f17341c8411381222922009c0130ef9028e3968b7716f21ce203ec8d3126101c63358a328027028c089801308de1f6c57f8381170a22942998b6f13f20d54216843110822e741b98aef009e13ec038875317ae15745518a7a8027028c009853302262bd439a8c090ea60b3c10d85330e4611e412a84390dee1bf4143820f0caa182412083150d9a013c09587110dde10c41c580be8027044c29a818b01462bd429187530ebe1cd43b885d5069a086c2e0846108120b743a2849304f60ddc00986250b5e01f42e3843880fb170437b86f100fa131c28244398ea62ebc53b849f0aba054c216437784f6124c2e08753043617542b685750be21b0c24f8baf1116269c37b843900f90b763af84090ee217041a687350a6a062c291829512e2261c00986250a1613a45af81690b72160c1198235001a29941db892b00fe09d2009c40908c21d4c2ea85230d7e1b1436086f30d121adc36a8baf05ba270c1bb83790b2e26c424f85f90026082c5798403020a1e3a4c3c5c10ea61cd410d85d50a4617c417586c3093e2ebc56b8bbb0dee157448481a70d821554274862492e315b42b785f10efe0c0c18286c309662eac207836b17651b0e5598af28227044c361897117091b0e08986c312e314cc60446c38146148c241805a8227028c241811307032e141c084730122024c227835906aa00cc00685c90606261a089c6c30a662bd43b487530e461cd43b88b6d175e0b342ea821b08b6170420882870dee1bf430d89710d3e182402a894905e20bbc08946c38a46016e6018af50ed21d4c3af87350ee22db45d784110baa0d3410d89eb0b821bdc26486950d0e1a7c30d8845138e110c276805a8cef0f7c2b5419d87122eb413b40a381462fe4299829b13ce06742e3842c833b028c4ea8bf90a660a6c4f38add0f661f2c33b852315de171c3c2801b182a00340ce82170ebe1d143b887110efe124c1a6807905061b0a0cecc150b722f3c197819d093a062401680de982b08b448785b9029e067256ec91b053619dc29987cb0f660ec400649e7937a1ee40a98495067e15ac2158adc8f67279c11780670f662bba1d8c6d907620db25fcc9d518112e7e2c485f093ab08a414980a30cee16e45fc856710aa054c3e58c1109fa053c0a487e313aa2e7c182806d012d304611485b907620cbc3f3807f0ff12fe6114829312362f4448c85330f7200344f3806715de05845cf40a3814619de33b8533170b171c06546778a6a11cc1c0844f11a201fc1ac83550b7217245ef84fb0cee2e125efcb9d0dcd2b5e56b85de92631754498871c81471d4c0518bdf0a661d7c3b48bf794aa1dfa5efc0a3121224a45ad85230efe1c8c2b789308147148c5ea8533001f300c14d8b5b0ebe1da45b68771069a104420485c1175e1bdc37d86950d0e1a7c35b842106f2110c273804f001e01dc051812b016a1c425eac7530e462f44608411780da0a7423e811697a711bc065468f8d1e1942065c0cb08a12f46149891b0452303c2dc8a4909f22e7256ac0090129032e22784b100ff125456a849c80b700dc20882cd0baa178c37b86950de2086c427805b0c3213bc2fd85f70c7a185c31780cb0aca2cf403f4aa789522a9a59ec21f0baa0b3453382ed16792f0e30582a6971704cc38a4b8388221dc2453c02f17150ec601780090762037c24e47bf83be229a327c2ed0f7d07a6187831103d2041c327467796060eea2c4c02f005a16220dcc49d03722f52038c67708da0e042dc843111fe28ec0198089009201c2089c4ed09de17dc1a781130879247e275891e8c3f2e0c30f4bb1876a1bd25ccc2cd0ea502f608c81230179210625984b508da0e045e08a9b06aa2102579cbb115e52cfe2ea8b3e97130f7c24a4b6986020d240064b6387a61272483c5d5120d2bce24b8b7f086525fe1da8af28ccf0b342ea86f30cce299c152855d12fd06f624781bc82bf10cc373824f02be2bba5aeca670ea52d565b68bae948f0bfc2b4800c9123037444888668f9700843e5487390e6291a14cc299017e) (q (ReplayFast.packedGroup 6 0x5f40a588e90065068e2e78383034523de14a88f697771474542851897670fdc1f9851896f3108402c8710959f28641384a93852a2a4a275c4eb0a7d201e11c8806919f069c102489183c2059a014c21904f6074a007c029099a003c4488473178211441ac835507de131c01982ff10f2233c1a48a85001a08dc5678b5b152a0b1c4b4809516f227ae48480ac92d311cc1138b6714fa00642e48968912300a4266800f13d600a4266800f098e00cc43c8890898f00bc3e38301098e16224f5c9eb11212eb637f87529757008c010856a95cb264c00644cf88e62792113c08b052e089c4ab43af845616e44c9800d01ba0ebc2678ae5006601341248a9d953a0b0a5d3c32f065a2e9a030c06100192e9e5d3849c965f0ebc0064993846e264a1ebc7450e220f5c39a4af9889e114457c8359165d2e365c6875908d21c225c6c46708d61c2a4ffc44f08a212c44ff43d78432195a1cbc397072a0f5c2054b858e8a22ac3914b83853a18925bcc5330a092dde38582830e7d20c6418872e96eb1f8c3fe87f896cf0a544f247bf8f7e1c9429587609677071c1604b2f93a62aae24e8aab092d2246448876892a32e2c4a884e4951b0e541948a8c952708c417d8a92961f09ec1408716906309ec4184af9889e114419589ff93a6127244fc44f09621252334c1f70345179e0f182e8844f1ff413941d39356178a014c7710ed200a40e989ff0efa2d6c3a287230efe1eac2548bbc815b1df4391877f0a4e083c2e8856f118d00a6113802904560a4c53e80ad029e16e2056c029044e0bf43fc829314fa074c4ff822b0dce0614020802d012e02b42e7852317190a462f3877e83a700a4113829b0ed2074c4d8829105f30bf453741d380520a6c4ff82270456074c1488b67049a058457c816f0046036c17c8073026a227c448429193fe00a45ad8483058e0a421d1c7c10cd20032148c41112121df43a2877f08b6224425485e90ba2117c3fd86f908fe1b5c3658711123e0e8c1f5887c83a7089c11582fd161e2cbc0e381d305212cbe11382fd0ff208ac1628a19159a22463be8bf70ebd0ebe06e8891075e12724ffc9ff044d2c86522816303be219a1d7c3af05c12c5e48c800c962b134c5b44aed8ade2bb22f3c5d10bcd192e325818c95f30b8401380d502dd2bb629387ab0d7b1af442542d38a4a0b4a257c8791422131c019431393ba071a105c2f304160c4a256c4af095a26a24dbc9b714391b462b18407095a16443d88a1c86a315bc20483510a4a1b4256ec855132100a639a8631044e120c3b4877116da104422d82d713fe24243bf8a1d0ba2117c37b80290bcd27fe4f589e280531dfc2e8881f0df21bec36b86cb0d6e24ac01449e38f9a131c019887993c608e406e89fe898f036c24c8a8e80531a7c3be85c116be0e8c30d8029098e087443c4a8f805a134c5478b68959b11fc21cc53308712a3e1db850693c7160c0e089e309f2286e1db855a93d7134450883b50b021e7424e81b30cee0ae42ab48798b8210f420d834e87471dfc48488b30746247a319c1b30ced17361188271151e09da2d4c2190e890f1e099828306ee18cc50d42278efa1d4c113800f09a6134425f85cd0ee10d1e22d84ef09da169c2cf85a9059a12a42f186f70df61a5434f86b7109221141a3896509be00dc1e380048b9b1da42e681e70065173622d84ef0b5e169c2cf85a9059a12a42f186f70df61a5434f86b7108a259421e892b006e0d3a113c77d0ea61734113876890c710443e7c7110e8a21343308376844f003c25f87cf0ee2003c26984d1097e17044318293082216ec2ea84a908b600cc18187f900ee110434e86930de61a9c43c8380844b116c25484110b76175432486f70df61a5434f861b0d6e21244228319044e089425584e10bea04cc313805c90c710442e085bb0baa00cc16684a908b6079c2f188630dee1bec11382250d3e1adc21e892b069d21ce29982950b9e17bc019847f02ea09d41378235012d1f3e5ab85bb0f9e300c4398beb0eb62d4c46cc86d10b521ce2dd85d5082221cc10f88d913d61cf2439c61910a61bc41a688728f9f2d5c60485bb0f9e1cc43a08b530ff61bf423f8609152e1c323e7c5bb0baa104456687fb08b211fc3e788d90e0a19244bec13312f91f3e20885bb0baa087c30c86f10f9d2b362dd88a50952218a335c21f0d1e21322dfc5bf0e21173600785cd0ed212fc3a987710b5e169c2cf85a9047a116c2548c01134e1bdc34a869f064210f22e6c77d0b9a19aa55ec56f0ed919ae3a985d5043616f43358b5495670a8c58b4aa981262c52089c007022528f61818a3c8f57149c3d5484988b62122245c41309152a9e11a8b2e930f21dc4c34aa3846a2af2078cb7f01e129ee2dd8aa6916b11fc45a43818b460e020dcc7a70371028e27f80a280e309ec038438796ae0e1a523c21b177527ae23389ea822708d408941bf8b8206fa40fc5d1103d05be115816e947b161c590482789ee2dd22dfc5bf104d21762e1885c933710ac4cd47ab8b861eaa424c5bb1091122e2e9848a8a53170c2944a3180162b324f3c4a1155120de10d8a7a88bb086441b434788ba0d1a4f1c583148d0aa610d82a893ab2eac53248ab8b8622aa4e3c5d5101d26c61168af8930f078c4f1497588262cea421c4f7108525c62308aec926306044b6444787f2) (ReplayFast.packedGroup 6 0x5b657a890902da1e043a387370ba200a616b802882db05b439a81ed85ae287410c827b135505b639e87290e92102416b8350815b0c943dc4051815a00f40f4847900a204e63c2843901972bd45c389ea80a329c42b3847901962cdc19e81530b9e09e43be890915ea2d7c5ab87450efe1c443b88b870e6a0e0c00685d10ade04cc03c88eb13fa04e443f82850dee01440f682f50cba1a7c30d834f04ba10644ef816c81972424530877d0e8a1dfc5768722815b00f405680cb03d3264c0f488790747100c01984f909a216044bf425f826a03e457441e9805e2a3a065c77d0f0a028c065827b04320b5c2b389090f0a2bd423e89eb053e173c0a9842d0862127c027818993562872056c03d003602b40f48879132606241d187450dba1c443b8813316ae01e44f187350706097c508440390f22c54006803301ba16ba1d1c22b0cda0a6c2dc8aef1626171c443842c83d307a43be42af88121ac4369840309ca139c41c84c9095907a64848b5f16ae032c1578af50dba028c3af82d70a4a10241a8871503d21dd21a8c5d10ade23120f4c46b0266149410c834d06a21e8403c81e90ada27cc14242af81962d7c056803d0ebe24243b883510e2a11ac292866d15de0d341a887a10ada07a425f83a311c617c415789b083d32544357892e81971cf45908740815b2d5c01e890d019602b43a281e90e261dcc39b84af026601e410c825f85d60a120f4c7bf03d21ebc012840f0e46264c107825f0b72085c388875f02d600440c786450f46096417584ae84bf21e427c8b1506d6223a0f4c4d113c502b60658af50146242416b80ac819700f411585b9019621e44c98919162a00cc2688b2e81971efc486890901961c4c39287730ec21d1c0998465041e004403c88390fd6029a065c90909d2032c2b785b281971c543a487750ec6097c393403d83d200f4009847d0b9e0a7c06541e9807a004c241884f08de1f6c5e989d315f2125c471849f039614dc23785cf04f2032c5308af5175a1bc437e8a510fee182c3048753153219a416b8b23120e271c098813b007207a2334c2ed0e89076e4718aef03b508462f88013042228441fb849d10ca2a7a108c033150a19a2102c8a7060e1ff4544403d899a134426985eb007a2a320dac1b50422081201ec47d007a10e4065403d807a1e1457a875308fa1b943a287570aba00cc5458b7b127613e40068aef17511d5e3728b3d0182126c56386eb09f613e4529800d00c610c201ecb570e8a242401e874f0eaa1d5c1a8874a8f0b11f4525806d053a2b8c3c2403d843e0b342ea809f083a120c48485670f0a2bd40518a67167a09ec4fe86f70072039c32e805f08ba00f4313478588fa0a743c281530b9d2c865df83510e912a36266884f8ea61c443a28a970ce219744274a878e222a5c3a24a6188f21fea327c64f152d1fde45286f70dfa195430487f7153120b64168a9894bf24b4528c8a50dee1bf432a860914be2a624fac9bd11ca155a496ca67143a1caa472c9bd14a2156a336c29b14c116ce3df8b5f0ee21e843af428584b619b4591425f850a16cc12f43c78e221d143a983c70ee122be5cc85e4910f29440a947f785ae08fa051c0a30e6d074e2de81d28d93159c0a945af89a21fda294c285069a16bc45c4285869a17040b5828500f227d4294457f8afe1b222bec57d1761219e0bc8295150e230a403cbb306562eea2dfc8af0dcd0a461db8a9e813b003c04e84d306022d2c2d480db0602134c01683130456125c5eb81b316750276007809d04620bf42df82910012037443382bf09a200cc58588790526221a2dfc4f702fe2c2453e85c90a350a4604e8231001e0a4460d84d1006617245854291813a003c54684d10066161c006818101ab13d428d409d801e307c26684d101aa14bc2968237013a002411c80dd00662c8454e8879058e1724443824f009e1da44848290846f002c01983670b0e24b204ecc1f099a027400780d50a5a14bc00e84d1006621e400684f50b8e1724609807502fb1dfc5ad8b8711d61bdc32a85bf0e69035660f84d1099a003c0be80d5001208e406e8033153a161c17f8879058e201c0fc88870a3e0d9c44982370ed1224e14e86e0846f242406e823901360134027829083470a6c0d1417d89ee08dc01987cd0b0e05f206acc1f099a308c04e84d1001e00cc2c382ff001a244427a832b0a3607f46098177003a239406a889291cb2ef424d40d581aa239460486391829308e60f84d1001e00cc610c587001a0d5c4884c1f801e16a460d4c1d8da6226207dc0fb0269306e007886713a2219c0078c190066003c0068a950f25219e0078c19000e03743e08033093a0ed41d3886698330bfc55b4c158b9602d2604c0d511ca04d405b48938902224a546c00f13a223ce006836117aa2adc01943618b0a0d8428c488791e223cc44340af86ba11cc54684530b9e02bc00c4bf987f20ff428c4bf7970e178a189c31305892fc60fb81f30a3507f60fc81fd0a352fae440800c8b7f1da41c185be9103037444087c097af23cc24b48f1804623c2433c1b3097a071c081886696c70fdc1f9884291032d8c4404bd597761ff43ec851a979f07fc290429185221dc23e2c0990f892f0624a849701b62eec195800c977b23cc16048e986b62b623c9c3610f2516a611b8b64870716a439a417d8a36))) (q (ReplayFast.packedGroup 6 0x4c26884d3040216a41488c130dd22c32148c03d124a134c268829104720374019804d153a0bfc03289dd05d10a4600985a902ca134c25f87bb001a171c27a880703fa2fc4148898d08650a4657a85671212127c57781e5058e17a437d86b70ebe257c3884285885a17bc0de823904562cda100c52f0fe617ac0198177157e147c27a844681b700f4028801b04020a440098285002616a401e890b0552036a028c03d002611f402887f311fe134c00e86391499036e2b3802102ca036c58682aa81b730642f8858501b600ca148c013183214bc58981730552003414884f506c212d45e042a9801208e406e8b6901361f04213804c8523003427a88f30602036e06d87c48403014400987f304020a16609825d8dd22742100c431009e10b424f8909007a2bd43a2890d03b71cd40c4c21905ae0622028c03d002611f43c287f3085a242400e8af5093e014405e85f10ada07260db86d30de62f32028c25f149900f600981bf007a13cc2bd8991112a00341db81d715de2a0c57b403d807a004c02889bd0392076c2688b95040212cc11fc5cb1819080652987bb0b0e26220edc0ad0f7213d42dc82630b9214720e4c9bd002606fc44a84f514a612cc5c8405185260a5414b80510b96004c0df8165085a10c459b84b3130a08d402081c909a2134c019830311a907260048aab0062072410a856717490146149829705fa08c42e5842d166e06f41a4403d802600f402889bd01be10945a6849513161e7450c85c7172a2eec2f7894281bf1b242e74051802600f4028801b01be076c26884d30b8e17bc2f58033030225e45e541db802606fc57d85c70ace06d410a816d0f961ba4608800c82db0b8c0dc890a81bf004c2e7843102da037c26884d3122e2dd459b41bf84662d920dcc1c91725028e0518a9e836f20745f341b582f22c4a0b6c0130b9e23fc21880df166e08a46088c0481bf08d44c880410a2209ca028c2fd112a08c427b827116162864189403d802611f43c287f30b9e2bd4484856702a610b4218849f009e018c01e8051097e187c37d86b70196037c09dc73110b21cb206fc28702b5032e38f88590e35014657d80510be20c1454f8033014706dc5b1800c80a32bec2c28513165a00ca01ec01305fa225411881bd0a1a17c2009c03d002613343ed805113f21f2457e87e71552265453580ca80a3004c2668aff08de00f45e982fd112a0cb41b44013807a028c23c8afd00a2037c5e88af5002609e414b85c9160204ec0b6879f14220ed424f82eb09a21274060873505ae2f6c37886fd0c1618244e3831102661c1a0b6c36f072d04ee01e80131602172414b80a315fa01445e8899502ca11e459b81b5072a00244914013807a028c57e805117a2265406f84790b9e004c26985ef0bd6097c09d816d067a054c00689910a8e303424f873502a6157416b8a1d03631bf4304819d97ca1c44366872282db10c459b8235008209c209dc13b067a0e2c0068063017d04ee21684310dd6018c27c800c80a300f40518afd00a20a4c06540ab943209da028c567007a028c23c85cf02a602ac01e8add014611e40288b3681572bf43c280ca8027004c582889514fa053c50540a3807a028c4ca80df015609e414a85cb05260594171813b09a2134c2f586e5181a2bbc25986eb0b6e13e4529800d086200cc0278041033a157439a815b906e1d4a09dc03d05262bd44ca829502ca1efc2e5827902da037c0ed81b50f7226f400489191506299424e8291042e15b424f80c10e6a072c29b82d717b61bdc37886550c1608fc3a985d5101e0aa417781a7027606c40dc864d0aba190c504815a836b076c01e80df05c610c459b8985132212742a585470aa217c40f28303042902ae051816d007a265406f81b50b9e11640df84bf09a217bc2f580ab06da2f4410089bd084a2a0c24d800d143208d4524420185c62bd40b286d9001a08d4524826f00ee0104219849f15de0e242ae892d0dee1a7c3be87710b82258422241bf807a028c06f816d036a173c4ca8201037e2f4448580250042103c1d8836b11da003411a8991149201fc046854b0066084618185f0837f00f406f816d036a173c1008995037e08a43d98b1684031ee42128a64837f00f406f816d036a006c0b8890b004a008420783b106d623b43f382110d72267400641b58a6a02ac009416d807a037c23e82970b9e14d400984d109a617bc2f586e5006630340ba81b515dd037e17e84ae814700f4484856701be11f43c282970b9e028c291853502a610b4218849f00c6287437b86f90d821b5c0b68013160a29f42b68169137226ec0df88b30eb505b626884d30bde12341b6803314de05d4006826f027316dc19840df807a014406582950156037c58282fd046229c42c4809704e1037e01e80510146032c14a80ab121224a400985cf08b2037c1cd877d0f321be436586f3123e1dd43b18b8b0a4a0aba06fc495093a12d443287d3173e037a055c4d109a617bc019817504ea09bc11a891680a300f411482930b722154028814f001a0cbc055817506521f2c3dd8c1115761252055c1850402283452489170be1014614982290fc6275c137403d807a0144266846f098e0974055813915f102ae01e8051099a131c12e846f13fe227c3c2849f15fe1f6c0568471009e02ac0b685230c49097643c89930745) (q (ReplayFast.packedGroup 6 0x2aaa0b2c589023e17c20afc3ab0019054e2e8853d0faa17820a8c37f033d051e4e88820822b0f241e284de81bf270c503820c816b007405a40a3899a00c41b281f3163a028a06ac5f103e6035427a8bd481ab17c418381f303fe0d9c28f40cb8be2032c181817900660fcc28f40cb860e07cc02840b392121bcc5ae40518b0e05dc28d81650a3d012639e89ef0e35011627a8793006500f641c872c8027004c01e8045099a2232022c03d08f2004c29686e300a202cc279857b0f6e146428d835706b6098c0a6800d008a0124218842f06fe1bac5a587fd023202dc42740b380a2004c01e86e30a5a0354059858503e62bc413285f08167035401e801308f214b448480510dc609e4059833d13362aac033842f0182127c06580d90066097c2c38afb156e0bac3fe851f06fe02dc49488af0ea6037c37882cd0b462f0a06fcbaf0de21bf430586090ea60b3436182a6819711e429686e3121202cc4cd842f15de127c19e8aab00ce1bb42b3827901962a7c27b8b6502a206fc0a3814d022a08b428e82e315ea0dfc0f280b7040e187c37e8609153220b416b831502661a5c38340d5807a004c296890900a21b8c26884d30bd602cc19e80d5001a13dc5b2814d0a35035623c852d0dc62424059899b085e123c24f825f097e09e406a8afd10120a5c57a861f0dfa18243a982cd01be083c0e5831481bf1c7c38087170266118c4da40d588f210bc24f852d0dc609e406a85b7009a01dc492889315ea187c37b865d0e8a2294249825b01bb17143b840d5806616e45dd851b11fa01241bf8177144e0a82059c27908f210b4218849f0966013c205839914822c040598af514bd014601e8479002614b437185a903d2014460c80d5005e16141ad8af110362c1448881830b6e2dac0068439032a037404d83950856013206ac88101972ed421684b3001a102c1ab838e80a307a400985a9007a11e429684d109a617bc0198c21047203740de8b4d085900f6009803d099a11bc3ed8aff06ca0d8c028806709e615ec3db8b4b042e28ec024800d05d622f413587fd17aa2dec12f8095157e1724579855d003a2bd405f849f009e148c3a28b0f0312080439587170812199c60e406780fe0eec55580231535014600984cd15fe0d8c1b285a903d22faa01ec013007a0144279857b03d202b426884d300ce00cc5ca868511ca1552056c57b09e62d2c0f989d506ce288c28c882703fe27ea033c05103d2004c3db857b09e6134426986eb046e10cc5568045131d014606a806700a200f400985c9019602b43dc8009001613d42dc8a31053608ea065c05100ce03544de801309a2134c5ca80cb047d035603389bd00a2004c2e480d518321ee427a83610a0d035602880670b92004c2d489bd09a2134c5ca80cb14ae2c345dd40cb8966294c2b381531775019e06a8051007a004c06f842d0862159c57780670f0a0a7c03182e3050a2d940a8814703ca0854018802d046d019e06f843101aa014401e8013019607cc0338b37130a002455540678486019c2dc8b651619032e06f842d093e0354028803d002612fc26884d3019614bc14d8b370bd60024019836701b705dc28f40cb9212207406540d5802616a4028803d01b6306406f842d0862242424f815f0f0a0a7c0318af5030617240e4856d01aa00320afc0df085a10c4027849f1212014413c803d0026057c14d8af503b61d12148c1310621080639e81890e59057e1508c130277019c4e840df8b96014206dc051007a172c2168431009e036c3c28af5091e127c48484d309a212fc0288279002617242f781bd006616dc10b81fd05820b1c2f486f70df6195435b82410275036e216848f15de10c406d829b166e17bc11c81bc81b70a8412182df153a1eea028c051002600f44de80df084a10a45a6898b0182036c24a84d1172a080411b85c712122eec2db86e715ea04b63a28b3d0ea5036e02889bd0026037c21285a917421e745ca80130b5226f42128a570f76161c00685c71221014606d8013007a014409687f308b224a4484815f093e0a420afc8af0df61bf435b860902be102427381cb82661c420afc73d0e122a5c3a5415b8be2047c555849d06562442096c12d00a2036c0af85cf085a10c44948909093e013c45786f90dfa1b5c3048013103a00f40f9890d02b62a6437481cb05560cb601685f1023e2aac24e800b09ea0cac4fd41cb846e00cc54f800d0b0e2adc27a832b179d057e02880db007a116414880db002604b40e5802d007a07cc028849f084e171c0af416d903a22bc37c86d717cd057e4848929103a22bc37c86d702da057c2db8a750a360aae2b682a98b22212c4d6416d8df21b5c2b38909042a05b40db800b09ee15b41b385188397004c01e81cb03e7161436a41cb8066161c55b81ff0b8e147c5ea816589ea0d9a096c01309a2134c10084bf01b600f440e812d085a242424f80cb925222bc37c86fb0dfa1b5c35b86090196083c41c873d14f21d2a096c01300a213442698201046e12fc06d81650f961ba448e87bb001a004c0f384590b8e13d4403849b093e2bbc0e58909125222bc37d86b709c2137c09681311265059600984d109a608dc01e8165050a002401983670026161c22c803d0b8e0b8c2b3851f03f207cc0f28aef052310cc02783c6850b08ec00684f50b71036e02880db050a) (ReplayFast.packedGroup 6 0x2fa065c28102d61f4442e40b385ae083c500830e815b1d4453b873281471cec53b8728810717ac2f6812880ff042c084825a80cf160c108404b8dae100444c40498ac627da022c2cd0e55004e0248013001e01142bd84f316960274025807f0f222a84033849708a2020c2e3851a80cf004c04e804b0092003c0228b4b0af601fc3c884f300ce14b428d8497010706cc31989730aa901fe2798195076a23bc5c4857c80cf004c024800f008a0274056404d8666117a022c013001e0124022806703ea01340f98013001e012402280670e8a00bc5ad809d0ea6032c176821f01822aac0c48ba70fd2113c03b80890b8e02cc28e865b02d2095c141871080cf01fc2f68083008a004c04e800f00922a541f780a3005e033c069806715622aaa069c52d06ae13d44338ad8819f1ae43cd835715b1028e024801307de2a540418045005e027400780a3155603044848b5b0259028e2968b5b06ae0e3c23f80b30cde2a1c3a9408380fe17b4022802f00260274007804b00922a540518083093e125c4c580cf06560d9a041c01300922a542b68045005e2d6c04e800f0096034c0678aab093a125c27a83ab097a03f4094808709022424041851d101205e40e440cf8ace047406c80cf0ff222fc4e882e3001a0cc40af8027037214bc3c440d3808a15b4009890916b6003c0248517031229ac08e8275052a0722051c013013a0124051849f1426125c06080ca8147004c03f87450bda01140178b5b013a003c02480a30ea6032c0608189093a125c059865b15560eac197821f05da12f428e80fd02d204a403b80dd04c1032e4848b5b167a1d12051c01300fe15b404e800f010714bc484892902d901fe0228049009b17c4182802f0026003c196815a808b004c04e800f009601140518032808b0834009809d001e012c0248307008a14b401981bd152a0fbc474404580260274025820d060e17b40078049152a0114026849f092a032c5b187e6809b004c3b48013001e012c0248a95008a0fbc04e820d060e17b45ad875300fe210c06580330d720ffc00683a7092212f4080804d04da020c28f852f0f2a19bc166819c8197159c009809d092e12545bf8033001a0e9c06980270196303c17181b88197004c04e800f0a5e032a0dcc215037101fe009809d0ea6003c0258049152a0114106830706ce06241f986b916fe2a7c24a807f000e06cc56f8a21046e0a5c38887710dde1cd211bc013001e09cc28a8990841b004c007804b009220642f8420584fe074a051c02f01450806418873e81d703ac3c741fb980e265a0fac123023e06243f441f396522c6c3f488bf15462caa0d1c14b0305065659c8b4a819717c418280d501961e720c6c2c90436176417781ad13022522075c0eb032905f60ab818c81ab05e4598407189261d12028c1330e11012e0248013001e027455b858703f6012c02884f303b62df42ad85c70c660f542b58451092e008454d40518092012c009800f0f2e00b42c3809d156e07fc038830305d600c40338aab08a203045bf85c708ee172c5ea801b0b6e13dc10286e716b62d5437886fd0c1618243a989c71531012e024802d0026003c2c3809d156e07fc03880310096076c4f48a22809700c4009800f0b0e012455b81ff005a0274038890903ea0c0c1758067155603045bf804b0a5a2f5428f84e90b6e13dc1a580d500a103c62e28a7a81ab2d6c29680d516aa2cfc59e86fd0e0a1ca430488e7034609e437340d591262cfc59e872880a324a45ad874d16e21d3c509873b118208045528b55114a1bdc449869f10661c1a025c02d16fe00c42c38ab7060608dc02880d5001a00742e4804b01e21b9c0be41e7879e0e4a0cac9a90bf20b2c1874071801213d4290832b153d012626884d300661334009807110f2160c00784f303d207cc0ca80491806080429685bb03fa15542ae8a670dfa182422d874114f21c7a0cac013001e13cc2c1887909a6134426681811312146c29685c906ce264458583b714b206545f08677110901260f980710026003c0f48879099a16ec3a9804916a61d0438f8147859a29ca024c4bf00e221e40f98753059a10442dd8013001e07a40f384a90c921bdc37d86fd0d2a1a7c35b8609109224ac42c84df09c20ccc0248401080a2b64099852d0696051c4d0843f006a171431141e989e614bc2bf41478b0e051c61040718efe07cc009809d001e134c26884cd00e208340f48c02841b004c00784cd09a2134c04e81f300e2079425f820d11261d4c4318770841b07942c380510ea61dc45ad85d90e461d1414082ed043e21a42e284110cba1a7c30d8259134213a4409407187ce01c2100c45b0e9d01c63188587097e080429687530bb2083403881810606146c28f85b70696242413b80770ee208e411dc411087d08e634e86f314cd01c645287450ee20bb42ec84110b8a08e4274851b0e6a2f940b482c900e108e61768b0f0b8a214c2da834b0cc6204428f420d897e21cc2c38177157e2b3445284e901b60d2c10682ed05ba10442e28852841b2b3447d872884031d7c3a9873508122db44d341f380261da20f4c89316b10796149822916150146297805081b714c406d41db805a00c45a584f317a906f60bc8af08313062424e419f838e27620bdc30302f608cc13b41958046008437a856b076e2f720c4c3f30656))))) (q (q (q (ReplayFast.packedGroup 6 0x36068800c80c7018c00640438086003201ac0350019002600480e281c30024070409980120262003c00701c102560038094812f001c04b41918e4a1c4c0c8876080fb2d6c3b5874d157a01f2165c28d059511561ac847508a9136625088d280cf00c4016812d00cd134e5038a988853128c4f842ab8c9e1d4415587070946105c21444d18ee6149c38f44cd9152113a265c7b1107113265278098898f1d74384873d094612f6231842889732d5c4208bed0882181403c8708890b243432e869f137e1814048444385da2aca1cbc7410ee61d3c4ed871e865f2d6c3b3874d15661c2a155c4850e95075e27981d7072d09ce3408352822716dc139814f149101d60458297003a044c08c80748487033c0134117803a0aac08b4235937a2a0c5148552846714b4042c96f065e02144e842278a5a110c3ff4127852e11dc4ac878b06ca08d409382330b6e089a11ac4b9097908ce23b878b06ca256409382270fb208cc11a8242865b0a4c114832d14d612e40bf85be897b2cac22688be896b01b44f644b38b6e22244e841678a5e0a540b344af8dba1c14144872885bb0b743a044ad88fa0a7c3f9432f865e1ffa0b3c9cd104607640b3422f845a08ba24ec2950fe5126e14d8786892f0d8c48841ff89ca1abc426418783fe061a24ac7a90e21124e37b849191f23002246cb5b171a2de2022c10d0e661cbc1db804510da28121cac5d307290b8e4ba8710845f08a41178b2b05c5122e1cf8614890b11ac38344718e82105c3a143938ee20e4c20b8776888b0a6c12640b5816a12021fecb5b0e9a1d9439f8b730cd50cbe239852d06ba1e5c1fe832e888711cc296835d0bd6173c22a8b2916120224150403d841e1cb4295803c887f13bc353813f0a110b8e17185188877181c1da42fb82660a0c17d4429898221f2075c2ed0cbe197436b8671107220bc2b080ea884f004c4a0414d829a2d9220cc367089d10462958610875f0ed4099848509c90e66385813317de19d400986b70ece043440a4069853a01a21c7c52f0a090bee35083b485870fe44654203801613dc4a3416384560b0a04ec22b013a1edc1c7409d845600c40e08a9d057a0bec10189d30822094412689930b720ebc0b1839909f211bc012893b013a0ee21eac5550ab60f541dc43af806208ac4c985b908a6058c1cc84f9075e00941dc893a882308ac54e804312322b921c7c22b071e092c1268a45057a0b0c08f841100650e3e1158293084e29140e182510b7213e40068b9d00860afc20c8033024e0e3c06a4427857a0b0c08f89d30066106626a85cb08a1104602180f300e6038423784cb17a22b4a207c43d08861304481424985c20924217840b87b610c2201c06b020610ba1f9c94d12e10fbe209877687d71acc35886950de6280c5408a0487bb1adc1e4c85b0ebd0f1e49584df01920f9434643c58eb21d9c3b280dd180627c435786048777160c45443b78e061cb41dac40906a10196032800c82171a7c34a80dd1806042c56443b184520a4c524802d0246061453543ab89460e8e4e488dc865f114c197844e873307840b1439789e615ec1cc8a2286ef0df426f4243965614843fe80d5824e2282056c9090c3e128c05640918eaa1d1c1bb8712811b148c02388030746207451b87ff103608d4182808d04e21fe414b801315ea1ddc3b887110946118c26085d317ee1bec35b8238808f0e8c29185b7072e011c0bc80d5052a1fcc0da82730162006a023c3970746148c27a89cf012213dc27985b700262074578804705fa099437186e10b9e11640868b5b0f4a090a023c0130a4617c425f83a708b211fc2e5847904e22d6c08680470626090a1d3c5cf160224da1cbc3a30a4613d44e785b700662a9c182808d02f21454138881d0b962c041cb43a3806200b457d8a3d025906f626a84d706ba036c019418186060c140de8032812302442db8181142e09dc181896d164d060628a8181164d0e664b9855a872b10242518ad687271dc43e78752871f11442398a6287130a4c126437f88c621f21bcc7150ef61d24231841710f90dbe1ee842c86d710b421783dd0f05057e0af845286d311bc1ae852d111a0d9e49b839686c329141254351826611ac273434f84321a3a13ec16b04fa086403c85290cc218021a4c43107b6228a198c519168a2742197c44d024a2eea08cc29d045221ac4ab811901f50cb62978229094e2c7c433430795b624d2171cacb0a390b7e43b810309f20f6c193843b004d00062e980010072122c0e683eb07490b7626080130e850b4e09880e906290b2e10785250812004409984e70d661ad432386870dae21441bc850305a50aae23e80cf0f0a2d1c52582a587b612ea142c29d0e2109fe009877684d7008425d426392322ee2130c1890e2109660d682a484871c444be8bae847f1684220871100f21d1211cc1cb09c108de251876e8423048c53540dd842203743b2421592061dba108c0dd1191083642f870c83eb0b342f241f393ba2a4415f41c9885e10c41ed834300120c9449c8095024a113a0dcc19515a106ce23789cb0fb506560178125101a2bfa020c431166e010400487db17ea114a0c4c0790b8a118c50a416d8bde2cd20afc3850039056e092812d80261362085c0dd021a108206ec41308221dba06cca150ee1034e0868bda819f01bc14e847d15d6) (ReplayFast.packedGroup 6 0xa3437b86fb0c821adc175880a851b11d44758733058e0a6c2598c12846f1dec2af875d08122d4425681170e421ccc2a387b1039904be3ba875b046e10242af88830df21bec36b86b70a8e0ed438f84ad0e19043e2b6857d0ade00f408782690ca6004c0974269893a17440bc81af090216dc0588846825f04346018b51025e1dfc0868b5b04d21c7438f8721093621b44f84269841e14ac2af84ca825f2d6c3b187590eb61d742b9857108be13042af849b07461bec1d0839d0d6e13640158a2c821f004c01e856f0afa15b45a881d9003606bc13487630e121d6c38d875d0ae6118c099820f051a130420b855f0946138435886bb0de61a8c30485e50912121c4e0812f05b2043c24542698ada15f42b781d9003606bc009803d081209a438a87010e1a1c3c214855f0c421ad2134c56d0afa15bc0ec801b035e02a439142578abe236a054c40900221b6c484854680230a34008852b026611ac20486370d121adc054837b076a013c32c41d9852e14320d7c9cd0ba205e414a88230b6e09bc0ec8a0e815b1d8c1da8714807b2d442be803d0fea18942e78473002624240868b5b0bbe1bec35b875f076a1c42051c51906ca11442f8812317a900f60568013014604345ad803d0ade15b45a88909035e095c39a82e304d20bee1f7849485c71a5437b85de84d32e34385837d026626da12bc1bd0f2d06be01e8013015a24243bf856f0afa15b400c82a1011a185405bc35d08e60d9c3cb40ad8536004c01e856f0832207425a40a3802600f413c856f0afa15b424b80a30b6e13dc05b851f06ba03ac0278043173a2e6c3ed85ef0b6207cc3a98af5121220dc26980ac81d711bc45185bf086102de27b846f0a2a113c5e488a9114610c40bb83db00320da41a140a38afa00f42b7856d092e146428d80a30fb6135c45485b9126205dc51d82a0814715bc2be856d092e2f143a9851b02d2267c009803d0efe15c42b9827900ee09a40518b9d02e602dc07587210e361c6416684a305da0bea075c20f01d61d0c5df873d094614ac21d40eb841e0bb410f82570cba19c449a40b78e121c143808697043e083c29580eb04ad028e237856f0afa15b424b899f114610c41ed8342807b1dfc2af8013053a0a7c2b78233024e15c413c8b51016e1d4c5ff80a3007a1c8438d87190e2e128c20485bd08ea291c59f85b5060e1be4378853b035e041c06380c31352182c12c8335079900f62af820f0bb20c3c339803c816f1dfc2af8013053a0a7c2b78233016e1d74390852b0c21028e3a982ed0e32028c39e820f0df214ac50f428994f2281c0fa41cd8fde11d449040b796a2138c25187ef0dee1a54144856d0afa125c05b851f0a32053c0e688a906622bfc171870a839b1ed437d86b70de219e421b8c1905fe07e425f82c501822fcc0e6845308b225ec2398376816f15b42be87c7092e2d4427184a30fde1bec35b828900260d941ae8033183212fc226858d09ee2424388838f003a20743af80b70c2a216c3b6458d8afa15b424b8bc489c70a242518a2f0e061ce455a838f04661c5c396852b0c0d0a262518b51013e16342718289145e04cc30286b10de62bd44414605876e1384239835d097e113a144cb510946138c2de82891105138e39c87ef05130a24271458d8afa2d4422c846908d618143fa858d04f21ce427187ee8c0b15f42b687590c0a1ffc1ae80af037a113a2c6c09f0ada1634517872d111a06f4311458d8afa1fd413c85bd1106138e37d86fd0d6e18242b682d702662c8c18a82eb0b1a17c425f84e28c6301dc0608bb68c4700641b446218dae151a302cabd0ed502de23e825f00c602da2bec0130efe15bc484852f0afa148c30286158e461846482860795ea083c3af84cb8996220a302c56f0afa14bc29184b58e4624245a88905041e12d4388843b0ebd12d6107801d019e140c37c86d710721d7a067c29d08fa033c25a460188d60b2a2b7c77d0ade1dfa2bec77f0a5a15bc3be45298afa303a232c98503e50d361a68465125d0e2611483888a1f143c29445e995a22b541a184308a530d8c29445e181e604722bbc0ff058115d62bb85748bb32c9423a428b8ef61db438a87390e4e0a2c3f840598e1e01643b345d18a5e200a29cc4a3082e0eac29c8aa48b7f0f6c52945b594ba178a2d9c4c104fd16c651e88a88a43210c5cb826d09ea14822d7c63f022116a61b186b8823b16a408e80068b532fcc08e80e08b470b5c5024591852e1b822bfc893022d12f620b84bc810f0a4c37184ad08fa01b400e80bb019e21c404381348ac30a4c114817f0ac115f611481bf0b7213d45cd456184de1f8c09180968a9711f40e845478a562262294ca3b0b71145e29384e589ca16c442e407588ee01d2289c6af12e11446260887b12e1143623e85ce883311cc3fd80190a5a0d7420c450989ea13dc5ce42f789e214fa12cc21f0bf617dc31082f704b10abe23082ae897308c44b443fd96ae0ff203ac12700e9054e29b815282172d6c08540d396b6034a0fdc1fb0ea906463df8190850f10dc25c41ff88c607fa0f6c5250f4102ce14380b282cb16f40f6412182420592014c5bd0051141e51d8bde8a072d6c44d41d78af6075a272c5c30f7907d62ea81f484fb170c13e40498b76012224dc5bb14b508b6116849a88eb16f440f40e38af6215a068c79b0d71)) (q (ReplayFast.packedGroup 6 0xe743a98771130e02720efc20f15ea16740d382431826077c3a94243831629140d3820f15ea2d6c2ce85b709f213ec5cd82510dce0b1c36f8753078609220efc2cd0dbd0516008804d02872bd45ad806d028611f421c842f08620f6c52985b904560a74286878504d612ec56f80fd0531050e5ad8af5053a143423e806d0f0a167c29a82dd0616093c373815703be050c12184350cee05140258adf14fa1df43a28be501961c8a121c29d0a1a0d041c5824287df2bf43af43af88120eba1e6c4d513f109ae012826a8023004457a425d82ba0a3a055c2fd0156200208bcb9b085d0046008839b16b614b429783cd04ba021c08b425d96b609741f785290b7228ec1b18139067e06021f7cb5b0a520e8a1e6c5c9002107fe3a28771081207fa008c04d15ea0f342e7880914860a745ad87110e460e8c20c875f0022102436d8675113217740ce43a387461d121e6caf507862d6c23c847d0036004c08781e5036a14a21e1c2930026043e5ad846f0ee211f408743b993de1c8a1d3c20f0875059e0b38afd003509863bb82610e8907fe09981ff0733004c3d2404d8a462d6c57a804d0e8a0e6414d87f50a1a0e8e3b883a30e210e66026874515ea1c8c1cc829d0e222074293877d08321dc41d1c013120a0e7625e827e8733148c5ad85cf08f22072026caf50a462d6c4048479103a2d6c291880908f21d7c0ec801b05261494026877c86ff259c25d437b86fe128c009873286ef14ac263875a84071c4c3bc8747094612f20b9c17304050dd6092882486cf13ec2ac4361881a159c1f043539212177a16ac3610aa903a635186f316b6043444185df0bc6122424385650ac603a418f83e9129d0246048877285230b54148434d8e62105c39943358502139213ec7110e4609f43af430f93721e04292876282931a7c1a68710828b05240a2830f014d0cc62ad83f507a9023e27a84f7011d0c1e08e845285f7018458c80b885bb28ec23d806d060d0216298808483d3043417d40a3906a22442aa4059814614bc2bd829f03d213cc2e88059095a1b84009810d0ee2194c60181d309e615ec28c834b00261e9410ac43d0d3e1acc4d141d38b8a1d12051c0130eee1c44297857b09e6174428c834b0a3605a40f480590026028c0e9847105ba1d04251813308c6138435986b10d3e1bcc351840f090e166c1cd88dd0aba038a0e9c7110a5e15ec27985d103d2016425184bd0ee1028e05185d30e1d028e2e980a305061d0a051c5ad0b5616942e9876f042a1d0c3878463122a103a02cc4f30af614640098497133e22a44b68b4b01461f1c17588bd08ee1d4c2dc8a3916b6043425785d5042e0b34022849303a60cbc34a848d0826016212fc8a91691046e23e895b10d6046c12f431d867a10b2187c3d30ab10c1e19e8430854b0a7c036830b14961e1421884030549060e536818285bf004c37989a50eed0abe18e848713420f041f4833b12aa0d4a155c60d0c1e18ec2fc83c307960444211428d92322e6a145c4050986137a0e6c46d168e26bc21888ff00322e6c01383550399099618d833a847f131426c4237885e10c416f8342844717fc30b863f0bf60c6c08841f797962ff413840a7801613ec053405b9162116c19984df00b626820e6c3d9072106062378aff08a604942f440a980c610ba053c5550ab20fdc1dc408d81661c8a03cc4d1070d01360d7882303ee06d2025c03d0ee2012c053803d0ade15f400980d1009a0a7c14d8af500f21d0c38284a3015101e62be856f014e012c026829b15ea0a7c13c80130ada2d440468079093e043449084a308f2157c39982d7043227844fe408d8b8a1c5438787030abe13040e6404d8afa15bc053804b01a2004c1b8803d09fe15b45a886e316b6194c0868acd16b2013404684c10e1e01e6141807881a3060414a80d11185012e0258722839b086429c404b921200f40258013039a15bc053889316a22bd43bb87a507061d143bf85c50a710736025812f8026043e48287770e2212f43a240a988c6013203cc01308c601e409984bd0ef6220c37b86fb0c821adc4b1408d86f20dfc2af81cd0e1d01363a482dd0e0a25f4441404b8026029c2b7857d0ada164400c804d05fa0c0c182803306b62bc4046890904ca1b8c5ad8b5503ce17bc37c804b07fd01362b780a70ada15f42c88019007a17c405485b709ee043c284815b181e0e9c22c84790062043401e865302b60fc450c80a70ade0b0c189875317fe2b641cc804d0515043e2db8277128614542e58366815315b428c835717f5029e01e8771014e02a42b7803d021e004c27f8b51025e1d8c39e875d0abe171426082370a72073410c8223180508de5ad85bd044712b408b872c839b13042e288dd0a720eac37b822304421a7c341843c825f15b42b78013021e15f405480a70eee128c4f8812f0d62166c2e286f3177e2372097c46100262d4426084a313e21acc358869f0de61a8c220843d039a122403b834b0182147c28c8911029e1cd42db8061176d029e0098777007a043c0548013098e029c23084c1094610a41bc88830d66166c34f823e814f004c37d86b708521bdc34f86350de61dec3a1870f042a11842af88b9050604cc0538375055d02a62b6857d0ade00f408780130b42194c238812f082e1d743bd8461081208dc3878215050602a409982ab0e42) (q (ReplayFast.packedGroup 6 0xfc09383990952216c18282eb00261ddc2e981b90e3602cc172872c808b00fc02285b1007e0114050c0e5014217c2072c5850b0e2ca40198b1b142e16a422b40bb83ca22a419687e70b0a02863f383650a42115a022c03f00261ddc2e984a90b76011450285df058e157405081e5107a05bc51288ad0af625aa050c04500261ddc5c38a04808b12a437d86b7083a2d641cc8238807f12a42dd8045073200fc22c80bb01ca04fc37b86fb0d6e138410680a10e2104fe01f85cb008a03940098777095216ec5d78a05027e0b1c0b7413f802616ec5028491058e08c417e8acf1001039601f847f0ebe01141cc80130eee0394083411580261ddc083c4a911b22812072c03f08fe01141cc80130eee174c20984a9083a0b1c42d86b30d62042c351804f09120e24060880117fd02ee02286c4807f011405d86c5007d02ee5c38093802606d201fc4a9008a0e640098777140a1bdc34f86950b76024c01f873516be1dc4114880908b625944228bd100ee013c1478193108d00fe00987770ba601141cc8413140a1bc42dd861901260f9c2e98413095228143788679091200fc24386fb0d6e1bdc34a86f90b7621bc210841f051604540728107063605544d486270c761a2c01585f501920e942b982ef027d024e00987770ba601141cc84130952281437886fb0d6e1bdc34f86950b7608f40a9882b0c321d4c10b82fd012602ea0a9c77101b3116c4d0832113cd02ee138807707ce281437b869f01b1024e14b829502a5011602280bb002616ec0498b6702d905c62e98bf68127011405d80130eee104c254841d171a024c0b88735092a20142d14171852a173c0098777082612a42dd81b5140a1bdc34a8421009e0a3c12e81930fc629ac5cb87e706060d7c2664093808a02ec29a880902a5011605d80130eee104c25485bb08e60114049816d82a606d45e889ea82a71cd40098777082612a424a86990c122e1c0ce4045883a08a4118804509261a5424a40938b9602ec239801b0b8e05c422c80130eee104c25485bb083a024c17e8303060a2ebc58986f70df609b434a86b7160e125421083b7009e142c5db40938b9611cc22c80bb00261ddc2e984a90b761074138826f012611240ba803316222d7c4848353009605b437c86fb17461b5c35b81b5061e054c49383af0ebd073e1ca875e82db004c3bb85d3082612a420e84950d2a1bdc28140bb88ee022c14b841d017601d40afc16d12b102ee14b862508ee022c56688b502be02ea0aac4130dee1bc437d86950cf21adc210848910c212ac01c805c819300e407380c881db01640aa4001882616ec34986f30d460ce420f85e311060cdc07686170c2617ec345800083470a0c20e8b5b08850646386875b0e3e14ac1d3405780ae014c02784a102660a0c20985d311ba192450281cf07961d4c11182c70c2608ac110844504a218ec0ab8111073608ac2ae85b909d219442e1819101c6242209bc0f9026d02562278453024a02520c3c47913c9055600984f30af6146c28c835b06ae0f540fc81a2815f02bc11340db86ba2bfc5a083690bd6036c00c400b80261f1c11580fb0356002c27d81c30ad21f5c1ea8555030e0ea45d58b8102a906ae17d84f9182504b617e8568812b025456a8506814b11bc009855d121204b42c08583006622a40528aff147e01042588a6304d6246c60981c4825b24242ae8013035604b4237821083ff012c2b6801308de06ac135867703fe08461ed83d3008210c42a9891b09f22e6a0ffc04b0ada004c096c12d14a608d20f8c1f101d613e427d806283e307c411a80a50f5907c6009812d147e00941e986770aa62f842c088a9006602243ed41cd805a17c20dfc0f5023905be0b78388836b0b1c16683890ea605be17e88010bc21fe2070c22b02de093415e80f300860c0407040b18a5e0a5457d8179093a03440da801b08fa02c413485ed04e906e6296881a83670d7c46641ad837628820d5ca3f114606cc11a8a8317c5044e51f81131145059e0df816682830a7c286412d88de28fc47f84ba806304e43da402d806200b4096413f827e05040f84195818603140d681ab091506064828777026614420a2c73d0e12193c3ad4113837206ca026c5bd0e05004657a804d0e8a08a40088113028a1c443af877d15ea004c3bb8905029e1dc428989f0829f004c482875f16b616e407583b50d6a1b5c459877f12360a32089cb5b009a05140088af50e8a29840c0822905262d6c2dc8c0f0226053c5cd83b11571053e04b814f0421060657a8b5b08f22024114829314c22f442dc811303020cf45b784fd029e17bc535418195ea2d6c5308c0f16b628fc049806f045216e4530801908f20a4c00984bb04d60f640e68391121e053c1ac84b915bd01360268af4814b06540d9404d809a09540a2801116b61df4391829b14c21c443af828303fe11bc3fa8013026611ac3bb83af0d661ad435d86350dae182405288b3152e06043bf87530862246c115828c83ff09542d081fe83030f6c4cc8180814b228c51f804f014a06ca065c5a10b7a1c0c398842706f50136008804d0196012c0efc59f0efa242435e885c8197051412a8011009a0e6c5ad859f15ea083c0ef877d0026043c121855906ce155c2db84f9173615b4217843101960f6c0ab837e8487004c2ae8af503162d6c48287110512) (ReplayFast.packedGroup 6 0x154115839900261ddc254829b07d60f22030c061009600b400c8b570732015400987770ba6104c25485bb06a61bdc37d86950d3e1b0435b808f08fe0a7421c807908b6285421084e100ee013c09580b880c301cc02a822b005a00645ab839900261ddc20984a90b76107429b891b00c22d6404c80ad0842107c0278333049a28841288a41004a06ec0f08557079e2b0416781e6815b00b400986910d3600d2039c0ad0b0616040198301083a004c02a891b0a6e08ac016801916ae0e643bb80610132187415e80730359026620e8b590546174c20984a90b760b1c17085e3077e1bdc37886fb0d2a1a7c33c86b70842107c2438489041a03bc20d831b078d01ce09b8073025202645ce406180aa246c29b822b08fe0a7421c86e7009e018418b83e7054600b400c8b570732004c3bb85d3082612a42dd84210d221a4c34a869b0cf21ac437b88bb090e12243b8804912ee0f1a056c56d00aa08ac016801916ae0e6400987770ba6104c20e84b7095216ec2c480ad08fe0a7421c856706a62d7c48485cf01f61bdc55283ab0a46293434a86c107360e1c1c5838d08b60f841708380815b00b40098777011f174c25485bb06a6021637b869f0069016e221870080ab016c21b8019005a004c3bb87350ba6104c25485bb0efa1d141c185c302e209ec01486570dee1bc437e80550cba186c33c860909da13bc2fb85fb0c5e18f40428489011e01fc17a8b22811f020422e80c8810b18bc26184c50f1e02040f7405b803200b4009877707322d5c3b8873508b6174c20984a90b76168c37b86f10df61a5434f86790d6e10844248415142a1224270831901b2042430d882b019208744a240478092121c18d89c5067500d61308770803300d400c802d09521d143b8839d0e21006601a802d00261ddc2e98413083a12dc25485bb003214bc02c8909007e2e3400d804706ca0d8c1a283bd05c60f5c1b084210536290c5578a3b009e112c2228bb705c2142a023c035005a0f5c02385870b0a00cc4548457011e00d401680130eee1d14609875303461c42023c0190a5e00d420e803f171a0164484802d00261ddc2e98413096e12a42dd84970a32147c1a284e90b6e05dc025856705c622a41a9842103d217c422b86f90df6013c39a80d50ffa2a8436b86cb0d6e11141f180ad047e0b8429e83bf07360f8420084e70b2a04c44d4403f88e60d7422785eb0379006601a8019007e004c3bb8085005a00d400c803f00b613fc00987770af602bc2e48537121a10745c684a90e8a011c37c86fb0dfa1b5c35b8609008a0a2c11f85790396082a057c57b005a00d400c803f00b602bc24b8519088e02f45a540af805a00d400c803f00b6173c150822f0f6e00d400c803f0209021602580e480b7004c3bb85d3095216ec279804b121220741a986f90dae0aa201fc52d016d00d620e8035112614b401f8085015d00fe1cc80350a5a11fc01680ed00261ddc2e984a90b761dc41a986f70df61a5434f86b703a6016a01ac0b500261ddc2e984a90b7600d429785c9007e15ec2798b4b008e12fc1ee86fa806b02d40168013006a01642bd84f31696146428d8bf901e2125c45481fd066103c60e68182806b00b40098777020a14140b98399006a107460184ff0ba6104c25485bb12120d4c09380f107561bec0aa83e9063e1adc313885b04e503c62e98413095216ec09387710e8a0d2c0e982190a3215ec484835301e21bdc37d86950d3e1adc06c40b5805a004c3bb85d3082612a42dd85ed016a14b41198acd01da0e6408a851f0a360d4c3b8834b06ae16dc27b86f70de2116c34a869f0cf2108411d8489009e18c208ac14d168502d62f6802d00261ddc20984a9016a0454282817300b20e6401a85190696049e20e8c030e8a1dc42e28214806b107460184ff0ba6104c25485bb09d213d401a835312121d143b886fb0756171407886b7042a088442d8682822b00b42f685ef016a02f4082c04b00261ddc072c5bb103a24240e740bd89e6076c28d8b4314ea2d9205ac5ef0bda00b400987770ba612a42dd852f0b92171c00e80bd007e13cc02386fd0c121d1405a82670ea502d660c8033016a2eac09a825f149902d627980e307662f12023c5d3095216ec50285df175e05c4163855d04560b52022c75f08221c8a01fc52f00960d4c3d88523027d00b602385ef007e011402385eb024e10742c8802d0a5e09a2016c03f008a049c20e85911806011c2f58399052e004c3bb85d3082612a42dd801d005a08c453e81f704e205fc1fc83f51226244427a8a8b0b8e140c37b86fb0d2a1adc21084e1009e04ac05f402d808a00fc2c88047024e0e6414b80130eee174c25485bb01ca2ebc00e841d180600b420986f70de21bec34a86790d6e108424384e1009e0e6c09580bf03ae0b0c05a40e58ea600fc0228127083a300c1cc84ff00261ddc2e98413095216ec02588ad0dee1bc437d86950d3e19e435b841f10b61d6c3b1855f0bae169c1574047807e01140938399052e004c3bb85d3082612a42dd841d15f6011c2bd85850fce07dc0198217045208c40828b2d0b22187c5ff875302f2300c37b86f1022a21bc32a86790e361d8c3968131090e05640c6848a808f17c4582803f008a2bec09384a90b7602c45d786f90df61b5c35b80e509e6011c2c8804b027f242415440e5808a)))) (q (q (ReplayFast.packedGroup 6 0xb82024c55102c60b841e983d10865001e009823105fa001c14a8a9305f209c40248313023a008407a819e80930bf41188007052a09c400282f911ee2bf448c804917e6244c5ce880100ae00ac2174057820612ec1ed843100571164005c7110ee21df40c0875e800f001c00582fd046209ac015810300c229ac3fc811d058a07e40c287b7062500ae17e823113b2200407b811d04ee07e40c287b7038d001e00582fd04d6017402b802b00c2200409080f7000d018608182e880570bf41188a6b00561fe202ec8d709f6070c3ee400b85fa08c402e8061025a235c24c81c30f5a03d45a787f90bce002a030c0050462017448c82fd0b7201543db8bd108ca0054451843308f2019c529818511e202aa02ec2fd000a08c402e85b900c201945cb8329147d01960328bf314320ca45994065858a277418988b703990186002823105fa1fe413882970b96005202ec2fd0462015c02e827702f623842e680f50242001a02ec2fd000a08c40158a7d14d60a5c232805d1146025a02ec589024a2c12015c14b0056238202bc23116c9015623e80a880a712b40b34049846224644c98b96808f1bcc35184a311ba16840088486807b1c743ac82cb0e1500ee2508768806f10b42a58432800700ec001401f863a007a016c31d022d00ae0df82c4803f10b4217834100ca009a00cc6f70de2182c33c8489090e0314063801107420e7c30d84f104b10056232842f08620f6c25d80f70f85002e0e188d711e2029a002c0010ed1000e01b825a8003015411e8019005a004c3bb85d3082612a42dd80030ebe119c00087450efa01c43a98baf0b86068c166821f0dee1bc434a861b0c16108427684ef054e031c061805d0bfa18b2000c40908ce0004009877700aa000c005829b0ba60014115801508ee104c25485bb07d6139c09581ab136208b4163804f1052178a00ac4a9083a2e3438883eb076a1d7a005c001000a000c02a8019005a004c3bb85d3095216ec29a8b83121a1c443a284430ea6027416381b10bc500163bf80190efa000c52a875e800716ec25480130eee104c2e980030bc61bdc34a86fd0c12191c02a800108e6005425f88d10ff6006401680050842013c0ce877d0e8a2f94391829d0a4e0a040b5817d049d001625485bb0ba6178c37e860909ba1d145f2872305020c52001c02d003201540008015059a1d4c23982c70ff61d143918281000612fc23988d10e8a1df43fd872302d6149c5f2846909b61c44005829d0496165c0ab864a8007015400a84bf000211cc46882c700261ddc20984a90b76000c0028421009e0a14126400580060b343a982d905b6015400084730ff6004c3bb8015098a130c00c802d0ba612a42dd86910d261a543ef87a30d621bdc2ef80490c2600ac0028309061a1c443be87450016145c391400589ce163c2c5877d0e8a1c8c179833480070b6416d8055000211cc00a87fb00261ddc262802d0952027c099890d00061a6434980048007000423980550ff600b404f890d02660b6416d82cd06e2004c3bb8015098a130c20984a90b76108420f805300061ab435180058c121ac4273893304161d12001c5d3082612a400186f90df61b2c35b84e7080e17fc00285ae8007174c20984a90092126c2ff8613044618fc3458003074a044200ac0130eee174c20984a90b760054234801f06e2218409986b30d6221bc34a86f30d460b6c16c8047083d007e00a8469013e015400f822b003200b400987770ba6104c25485bb10c204cc35986b10d761adc43786950c8e1bcc3518609058e108420f804f00ae11143a387190c021cf200ac71100aa007c11580130eee0a74030801480170a7423b856d001600f2030c4a908ce0fac42d401580aa00045c18523053a11dc00f822b003200b400987770ebe10e400a82c700d2092c52282bd02c617bc3e6811d08a900563a2877d0e4605ac1408be50546174c20984a90b76178c4f586f70df21bc437e800b0d2a191c36b86790c1215b40c784890b2629a400a82d30555007e02a823d00261ddc2e984a90b761d4c00f846708d201842b28563175e104c37b86f10d2a19e42438489094a031c2ff86170c5a19f402e82650845018602a801f08b211a43a9802d095210740308b8d0e0a1fec144870080c3004c3bb87530ba6104c254841d0a061bc433c8489018a031c25286f90dae1bdc34a85bb0756007c234846708b2000402a823d1706148c03980610b7612a403983c1080e108c56b859900ba07ac315407387ca0fb456b406180aa00045c1852300261ddc2e9841d0a061be436586f70d2a08f400c802d082612a42dd800508460174313862d0c5200ac2ff820905a2231c03085750ec1018621c877d0e8a1aa4391401f8ea6004c3bb85d3082612a42dd806110b6137c145840700e61bdc37c86f10d2a1b2c33c841f090e122425280c7018a001618d833b000a19ec33f868b0056007c1d285730352159417b4073895216ec5d740618b761e543584001805a006402a839900021d4c5ab823d0efa1dc41a382248003018402a822b0732006401680130eee12a420e80010ee61d841018859020e0a7435982c7049a013c085400180c2006403987bf083a300c0168b570732004c3bb85d3082612a42dd8079020e216c16c86b30d621b0408580e9087e000203cc0610ebd01ce20e80611806) (q (ReplayFast.packedGroup 6 0x95c43a87aa803f003448480130eee0014013839900622bd4006841d16a2001c3a282a30ee2237425180470b8a105c37b86f10cde0eac32a86790e6a122410c861b05ae059400f8a7e804f09fc002800d009600c40138af511ba1be436b81b7006b08cc06d4031804e001c002857f0456004c3bb80350062128c006804b16a2001c3a283990092157c1bc87748093128c02381910d3a1b4c20b803906ee0aa201ac00d00261ddc0038027000a15fc5a8841912120e64023869d006900e638081890e3d00c62dc813b006d009e002800d16a212b40138a4314c21164237890900260e643bb804709461ac40194027800a009c2568007001a2d443a280130eee036c57a890911ba1bec35b8031006e013c2518028806f11bc0e4403389be138420480508063128c1db402780260014256800d000e1d1406587771212021446e40238d62008a001c72f04f60804148800311ea017c5628080804301fc17a85b4803f039c01c813d064617ec2fa863d0c4e032402f82f511e90036002801f1326008400680d70f5900360108049123213e415d800d0ab20c9c0138a2b1305009e0108919057613e40068559064e0eb4009822b097600da006c0490042246415d800d14560f7c00984ba801b24641158021001a10cc21680f30a9500362ae89190456264c19f833d064a2244018802703ba00cc217804f04560084060800d000e1d1457a839900261ddc2e988dd0de219e4251848900520d32019c9190456003400f856d000e11f41cc801b15ea1d142e585c7034a1cd440e8a3100261ddc2e98771141223743af872502921bda018c01f004203343d64021803e01240308919045600842a282c103c621dc018833f0ad500c6219842d01fe152a010c049003e018448c802100aa00cc2188031086500ce19f805d004d00c623c8013001a246400f842509760eb401883fb0065018e2178431067e12ea02ac049003e018400987770042246411580070e8a013c0e8847d0ba601540dd8027067e10b424f80290e69015627c82c10ab21f74193842c8043012400f806109f20034003802100d603e42648042806715ec1b640218092007c0308021064e153c515843280430084024801f00c2246411584f9001a001c3a2855917c2004c019847908fa006c07188350426172c2e381a500a900ce024801f00c2004c47f842f067a127c019404381061eb2019c91904562bd43bb800d02e2009637d86b700471dc44f8875e801b007c024899300460094019800d00c100ce23788ff09f20c9c1928be1099900960118993003e0124012802700ae010c01980618f6a15345e24033804600940138057003e246427c833f075a08ac0d98be103a200cc04483bb0fb5010e021891909f20eb460b40258046264c23780490376009421688a300ce01762db87b5064e2f1a012c049004606ec012805d13ba1ed43d384ba80bb0124237802300ba06ec01289930562019425d405d83760af416085b70f6a2f1c3d3832b060d008e237801f0092150403185450a86261c2dc8c13178a0b04011802700ba0184018843106aa0d8c0f8898480c311bc192844f091e09aa02ec46f085a0c941dd844e80470084515836a803f01840dd81c1003e16dc3da802308de0174031802711fe0c94266406387be0dba02ec5530f1a0eb447f80268047018400f87b5045616dc0248569002607040dd80230aa61e341d6832b0146009c47f847908fa006c00387450b96171c10981a5122201563b8873504fa080a011c01f0f6a01541928061045606ec02e8433085a11f40e880230ad5017603081bb0ced01560308549003e1ed42db88df027100be216890107be0f4c2a9401f809215a403081bb123216e403482bf005e015408b842d003e23c45294055809215a448c806900aa2edc60581f280ab11bc0248569000e24640178055013604942f8402f809201a415f8569123201840dd8103004e00bc02e8bb700ae056c2f8405d809215a400987770ba601a415f849f058e246400380630e8900be024856900c2004c3bb81bb0ba601a415f8103004e127c1638919000e1d14017805d00c7013c60580630e6a1c4410c820480bb01745db406980c2001c02485690b7213cc274891900261ddc0dd8745001a010c15980271442015c5ab807107b62bd41cc84310ba6116423c847d00d101c602485690b7213cc0038919008601840dd800d004e015c5ab82b3144213a400987770e8a0154217845908f22bd41cc85d300d31dc439a8417069e0a1a030c0490ad2018403285b714361ed2032c919171e0b12030c0490ad2018403280679232010c162406580ca018402485b704561ed42ad8327085a11f40e889850aed01960248a2b00ce12ea030c06100ca019e1ef83d30aad01960248061145612ec030404980920ae44c982b71232010c08f87ad00c200345c787cd09760ea4573855680c310bc219847913e901264c9804912320ad427c80610ab60c043d6406180920ecc3e64049978a13cc3da804900261ddc175800706020bfc01985ef09461ddc2e9874500c2013c5ce806300521f6c3988427069a0dec38140618eee174c3a28bb700ee01945ab806080cb0f34075406191161cd202ec057013611f4205805480af11bc1a44049845624644c98c1318162edc09180490f5a015c0dd82ad1441015e0b1855715ce) (ReplayFast.packedGroup 6 0x4457e802500461cb40048731084e004c00587768047004457e80070ea6004c3bb84a305be008a012c0110efa0024029401b895a1df2008c0110036076400987770efa0e6400e87710946001c3a986490de219e437c86d70dee176c29184170b82129424480c5018e007c10d861b09da13bc2fd85f70aea1b445348616803f002439a401d80122bd200dc0090e6a1c8c38880070ea60b244a9801585be19ba008c009000e1d4c0098777002216445ff84a303621bfa008c0070ea6004c3bb80090946009437f40098022002402280048013006c00a800f0eee00ec00d8015001e00440048b83000200f2004c5230012005400d800f0eee2d6c025890900020e543ac401580220a74067850d08fa01b43c2801d03320a941298a3b0806018a008c00916a2006c0038753003e005414d802700962d7c0098777000a1fd40528523094607d437c86d70d9626e429e8011039d009e00f800916a2006c00987770732128c48480470d621b4c5b0813309c2118c235875a802b006c3be80130eee006c00380010012007c3df807d005a128c00f801b002a009c3ad871f0c021c3200ac4a3003e10dc2d9801507e6118c384402d80261ddc25180070ea61d1400684370b660fcc0a2401f80361df40098777000200245a8801f005a2424251809303621792016ca610ed1007e241800916a2006c003801f053629843fd84cf0e16116406e893f07f9007e3918745003600245af804b003e149c42e401f800e1d4c36386631709002600d80510012003c3bb801f0e2200b43a2800703461d4a016c0090ed100ae020800116ed007e00f8007003600240078b5b00a204340008baf0e161d641be86fb0d6e0d4200fc29300360024007805116b6001c3a9810d00020b3432486fd0c12007c2678bee803f2d6c00080070ea6192437d86b70e1604cc5ac839909c10026015801b00120144530801f000e1d4c2ea839900261ddc2518397082e00b435586f7090e00445d7402d8e8a001c3a9865d0d3e02444558038803f007c015c00914c2006c5e8401f80a2002423c801f147623441aa83750fc9007e0048479123600b448c8c0b003e004c135401f800e2b7c510401589460e6400587090e3600cc4d9801e8017128c1f9400980a2006c003875300261ddc004829b052600540a28397073210a420b8461090a1aca004c01b001200ac237800a8057001c2e7853502c205740158431085e26f41ed8677158500ae123828c8017004c028801b0055002600980510036002422c846f0015002600980510036001c024813700de015441e824b002a16dc51d84c90012010c541802e80ab01bc00980071606091417389190d9e07540538b9a80a3001c14e8005019e143423e806d008a00740cc804984a62c0c11b404580da11f414e850d019e001c16e838b0616093c5708434807b1dac49f83c48037006c3b8803d008a14bc00e8049023214a405d4049807a0114297801d000201240678768809301142e48013008a14bc486804108de143c04a40458002001c3a98b830092011414d87f516b61c2c5f48b7700262acc3bb404997060a4c3fa80ba808b2e0c0098777121a01042518745000e1d4c2ea80450b3616840088049152e29e43804049800e1d4c338866f0cba1a8c41f895d090d0116251890d0e8a001c3a9805b028e1922020c001000e1d4c5f4832e807b224c20c88930002006c3b286e305260e8a00dc0050026006c020812e8037006c2798041086e08a42b082628037010401e85c50e8a010421b801b0a51010604384ad0afd00f601e84630e2100f601e80770082129c29440418b6610dc00383928033087c2ed82cd0abe128c00c85e4807b001c3a987770bb616cc21b8a150d3a1a7c37986b3007a290c53089510036043c12b403d8a521ddc50a86a50cc6001c3a98745121a20fa00dc52f01a2006c05885eb035d00c600987770efa0074018811b007a1c5c396870309461802018c01300ea00c201ec0070ea60b7c36981ff0089009e00e81190526004c01885350fe9007e10780070ea60b34366400d84aa00343b880158026001c23781f1022609ac01b8677020210ac25d804107a6246c60584f903890036003875300261ddc2ed821f009600343b184a30abe0bb416681f50df21bc4365860b123e13ac0ca82a6801b004c3bb84a30096242429280070ea607d437c86d71075001e00f877d000a004c3bb801507320034025801f16a2001c3a28b5f0efe1dc44848905008e07b41ce86bf0ebe1c443d5847908721c8a00ac00d0096005400f8b51000e1d1400987770efe1c8c3be80270a4e077a00ac005003e0034009877700960054484846f007a141421c852302860e54396822b054900f6002801f08de00f457a87110efa08ac3fd814e807b00340098777002a242446e87350dfa182437c86cb0dae001400f800d0026012c484846f16be2d44003874504561fec33687ed006e148c4dc853f124e069c1418133007a0b1c18882eb058a048451a403d853600344d880e0802b00340098777009600142de80070e8a086411e801f121211bc5af8b5111ba09ec16b86f913fa1b5c365804f00ae10c421784bb01fa005401b83430a0a0a7c19280bf061e113c2668197033614fc2f585ef119d0056002846f079a2b3419e87cd0f6a0052018cb8d021a000401e876a804f))) (q (ReplayFast.packedGroup 4 0x16f4332400180021dc2005c00717b1000e0048735000e1d4c002874505920ee400380150ea5000600387530016003427f800f0eee176c00287450b8610dc004810d00022ffc0698be90e5e1bdc37e827b0052197430482f1000500363be800d00160042006c00b000a004c1c7802a8017002c21b80050e8a006c27f800c8037007c00e8723000a1d140038753001617540098777094600a4027801b006d00760028745000e1d4c17680151291002e004800b000a1d1400e8035000e1d4c17680130eee176c1b984a301190076005801180261ddc0028745000e1d4c17685db00120004251872f01661c72005c01d000e1d4c00987770bb610dc0048005114a1d1401f800117fe128c33286f70dfa195432e860900162fa43b5872f0b8609ec12080210005002e003801d00122ffc00987770cca1bf430486f70cba1954299803f08e6001445287450ea6061c0a0827903f62a643f085c30482055c1768a3308ba24d4027816900ee081c21881510fc900160008005001616c4050400b8efa002c00884ff0a4a1da400283710012008c0098777014a07fc57a839480470a54045847702bd002e008837109fe002a008c76907de002427f8af5000e2ffc00987770cca1bf4304800b033a00140ec811b070a205a005c005001200c2002c0050012) (q (ReplayFast.packedGroup 3 0x3432e800900261ddc17680030316229400585c5112e105c12d807b001e0044389804d0946037c30185f30c35004600780070ea600143a282ed003e09ec006865d0b8a24f40098777082e0024452800b002216f430d85010ef9004600287450b8a16cc34f8003087a116c230829f0ed2061c3af400f800e1d4c002874505da007c13d800d0cba171449e816900261ddc20b85b30d3e1954164800300122294005852f001e0a7c2568b5b0c36227427481570a3a06841a58017129610f2007c00300b2001c3a980050e8a0bb400f800d0cba17140098777082e225c2d980190e290036003801f0ea60b2400987770dee) (ReplayFast.packedGroup 0 0x80050e8a007c13d80070ea6))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h50 h60 h63 h105 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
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
  have good : Claims4 f s1821666 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z1155 71),Z2011,Z3328⟩,⟨(R Z496 u3 3),(R u32 Z1380 32),(R Z2271 u112 112),Z3642⟩,⟨(R u70 Z677 70),(R u127 Z1576 127),Z2610,Z4015⟩,⟨Z942,Z1833,(R u127 Z2846 127),Z4153⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1231 57),Z2140,Z3385⟩,⟨Z528,(R Z1422 u96 96),(R u48 Z2330 48),Z3721⟩,⟨(R u71 Z727 71),(R u1 Z1656 1),(R Z2646 u123 123),Z4039⟩,⟨Z1001,Z1869,(R u57 Z2917 57),Z1001⟩⟩,⟨⟨(R u65 Z396 65),Z1292,Z2193,Z3488⟩,⟨Z580,(R Z1478 u125 125),(R u48 Z2383 48),Z3787⟩,⟨(R u1 Z809 1),Z1730,Z2727,Z4067⟩,⟨Z1045,(R u6 Z1912 6),(R u57 Z3013 57),Z1045⟩⟩,⟨⟨Z450,Z1348,(R u48 Z2228 48),Z3578⟩,⟨(R Z628 u69 69),Z1513,(R (R u48 Z2458 48) u64 64),Z3835⟩,⟨Z882,Z1784,(R u56 Z2756 56),Z4107⟩,⟨(R u70 Z1102 70),Z1952,(R (R u62 Z3180 62) u64 64),(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z1167 56),(R u56 (R u48 Z2028 48) 56),Z3339⟩,⟨Z507,(R u32 Z1387 32),Z2299,Z3658⟩,⟨(R u7 Z691 7),(R u32 Z1590 32),Z2618,Z4020⟩,⟨(R Z950 u67 67),Z1839,(R Z2855 u120 120),(R Z950 u67 67)⟩⟩,⟨⟨(R u7 Z297 7),(R u121 Z1246 121),Z2158,Z3413⟩,⟨Z553,Z1453,(R u62 (R u48 Z2341 48) 62),Z3735⟩,⟨Z735,(R u65 Z1676 65),Z2657,Z4048⟩,⟨Z1008,Z1881,(R u57 Z2923 57),Z1008⟩⟩,⟨⟨(R u65 Z408 65),Z1307,Z2203,Z3512⟩,⟨(R Z601 u5 5),(R u32 Z1482 32),(R u48 Z2389 48),Z3801⟩,⟨(R u65 Z828 65),(R (R Z1745 u66 66) u114 114),Z2736,Z4072⟩,⟨(R Z1056 u69 69),(R u6 Z1923 6),(R u128 (R u124 Z3096 124) 128),(R Z1056 u69 69)⟩⟩,⟨⟨Z459,Z1356,(R u48 Z2236 48),Z3596⟩,⟨(R u6 Z641 6),(R (R Z1533 u96 96) u126 126),Z2488,Z3854⟩,⟨Z898,(R Z1795 u67 67),(R (R (R Z2801 u114 114) u120 120) u126 126),(R (R Z4116 u50 50) u114 114)⟩,⟨(R u7 Z1113 7),(R u7 Z1971 7),(R (R u62 Z3184 62) u64 64),(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨Z161,Z1190,(R u57 Z2067 57),Z3353⟩,⟨Z516,Z1404,Z2311,Z3707⟩,⟨(R u7 Z701 7),(R (R u32 Z1610 32) u64 64),Z2624,(R (R Z4025 u50 50) u114 114)⟩,⟨Z977,Z1847,(R (R u56 Z2880 56) u64 64),Z977⟩⟩,⟨⟨(R u71 Z313 71),(R u121 Z1255 121),(R (R Z2167 u105 105) u122 122),Z3427⟩,⟨Z562,Z1460,(R u62 Z2346 62),Z3759⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1687 u105 105),Z2683,Z4053⟩,⟨(R Z1027 u5 5),Z1889,(R u57 Z2927 57),(R Z1027 u5 5)⟩⟩,⟨⟨Z424,(R Z1320 u122 122),(R (R Z2219 u105 105) u123 123),Z3540⟩,⟨Z612,(R u62 Z1490 62),(R u127 Z2422 127),Z3826⟩,⟨(R u65 Z835 65),Z1763,Z2745,Z4081⟩,⟨(R u6 Z1077 6),(R u70 Z1938 70),(R u62 (R u57 Z3110 57) 62),(R u6 Z1077 6)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1371 u123 123),Z2253,Z3616⟩,⟨(R u70 Z661 70),(R u32 Z1537 32),(R u57 Z2506 57),Z3873⟩,⟨Z926,Z1799,(R u56 Z2809 56),(R (R Z4125 u50 50) u114 114)⟩,⟨Z1132,(R u71 Z1993 71),(R u127 (R (R Z3263 u123 123) u125 125) 127),Z1132⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z1220 57),(R u57 Z2078 57),Z3376⟩,⟨(R Z524 u67 67),Z1415,(R Z2326 u125 125),Z3715⟩,⟨(R u71 Z720 71),(R u1 Z1644 1),(R Z2641 u123 123),Z4033⟩,⟨Z993,Z1851,(R (R u56 Z2885 56) u64 64),Z993⟩⟩,⟨⟨(R u1 Z373 1),(R u121 Z1261 121),Z2183,Z3439⟩,⟨Z576,Z1468,(R (R Z2378 u112 112) u126 126),Z3763⟩,⟨Z792,Z1704,Z2712,Z4058⟩,⟨Z1037,(R Z1900 u69 69),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z1037⟩⟩,⟨⟨Z437,Z1344,Z2223,Z3572⟩,⟨Z619,(R u62 (R u32 Z1496 32) 62),(R Z2430 u112 112),Z3830⟩,⟨Z856,Z1777,(R Z2751 u125 125),Z4102⟩,⟨(R u70 Z1095 70),(R u70 Z1946 70),(R u57 Z3123 57),(R u70 Z1095 70)⟩⟩,⟨⟨Z484,Z1375,(R u124 Z2263 124),Z3620⟩,⟨(R u70 Z670 70),Z1546,(R u121 Z2531 121),Z3877⟩,⟨Z933,Z1824,(R Z2832 u63 63),Z4134⟩,⟨(R u71 Z1148 71),(R u71 Z2002 71),Z3320,(R u71 Z1148 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u71 Z1156 71),(R u48 Z2016 48),Z3333⟩,⟨Z503,(R u32 Z1381 32),Z2276,Z3651⟩,⟨(R u70 Z679 70),(R u127 Z1578 127),Z2613,Z4016⟩,⟨(R Z945 u67 67),Z1834,(R u127 Z2847 127),(R Z945 u67 67)⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1232 57),Z2142,Z3386⟩,⟨Z529,Z1428,(R u62 (R u48 Z2332 48) 62),Z3722⟩,⟨(R u71 Z729 71),(R u1 Z1659 1),Z2647,(R (R Z4041 u50 50) u114 114)⟩,⟨Z1002,(R Z1874 u5 5),(R u57 Z2918 57),Z1002⟩⟩,⟨⟨(R u65 Z399 65),Z1298,Z2194,Z3491⟩,⟨Z590,(R Z1479 u125 125),(R u48 Z2384 48),Z3789⟩,⟨(R u65 Z821 65),(R (R Z1742 u66 66) u114 114),Z2729,Z4068⟩,⟨Z1048,(R u6 Z1915 6),(R u57 Z3014 57),Z1048⟩⟩,⟨⟨Z451,Z1350,(R u48 Z2230 48),Z3579⟩,⟨(R Z631 u69 69),(R (R Z1529 u96 96) u126 126),(R (R u48 Z2459 48) u64 64),Z3837⟩,⟨(R (R Z894 u66 66) u114 114),Z1786,(R u62 (R u56 Z2767 56) 62),Z4108⟩,⟨(R u70 Z1103 70),Z1958,(R (R u62 Z3181 62) u64 64),(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u56 (R u32 Z1172 32) 56),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3341⟩,⟨Z510,Z1389,Z2301,Z3661⟩,⟨(R u7 Z694 7),(R u32 Z1595 32),Z2619,Z4021⟩,⟨Z951,Z1841,(R u56 Z2862 56),Z951⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z1249 121),Z2161,Z3415⟩,⟨Z556,Z1455,(R u48 Z2342 48),Z3737⟩,⟨Z739,(R u65 Z1679 65),(R u56 Z2666 56),Z4049⟩,⟨Z1013,Z1883,(R u57 Z2924 57),Z1013⟩⟩,⟨⟨(R u65 Z411 65),(R Z1317 u122 122),Z2205,Z3515⟩,⟨(R Z602 u5 5),(R u32 Z1483 32),Z2419,Z3806⟩,⟨(R u65 Z830 65),Z1746,Z2738,Z4078⟩,⟨Z1057,(R u6 Z1924 6),(R u128 (R u124 Z3097 124) 128),Z1057⟩⟩,⟨⟨Z460,Z1360,(R u48 Z2241 48),Z3613⟩,⟨(R u6 Z647 6),Z1534,(R u57 Z2499 57),Z3861⟩,⟨Z907,(R Z1796 u67 67),(R (R (R Z2805 u114 114) u120 120) u126 126),Z4117⟩,⟨(R u7 Z1120 7),(R u7 Z1973 7),(R u128 (R u127 Z3245 127) 128),(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z1213 u72 72) u96 96) u120 120),(R u57 Z2070 57),Z3372⟩,⟨Z519,(R u124 Z1405 124),Z2317,Z3708⟩,⟨(R u7 Z706 7),(R (R u32 Z1612 32) u64 64),Z2627,Z4026⟩,⟨Z981,Z1848,(R (R u56 Z2881 56) u64 64),Z981⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z1257 121),(R (R Z2168 u105 105) u122 122),Z3432⟩,⟨Z567,Z1462,Z2360,Z3760⟩,⟨(R u48 (R u32 Z758 32) 48),Z1693,(R u124 Z2693 124),Z4054⟩,⟨Z1032,Z1890,(R u57 Z2928 57),Z1032⟩⟩,⟨⟨Z425,(R Z1321 u122 122),(R (R Z2220 u105 105) u123 123),Z3564⟩,⟨Z613,(R u32 Z1492 32),(R u127 Z2424 127),Z3827⟩,⟨(R u65 Z837 65),(R Z1769 u3 3),(R Z2747 u125 125),(R (R Z4083 u50 50) u114 114)⟩,⟨(R u70 Z1089 70),(R u70 Z1940 70),(R u62 (R u57 Z3111 57) 62),(R u70 Z1089 70)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1372 u123 123),(R u124 Z2257 124),Z3617⟩,⟨(R u70 Z664 70),(R u32 Z1539 32),(R u121 Z2525 121),Z3874⟩,⟨Z928,Z1800,(R u56 Z2810 56),Z4126⟩,⟨(R u71 Z1142 71),(R u71 Z1997 71),Z3317,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z1223 57),(R u57 Z2080 57),Z3380⟩,⟨(R Z525 u67 67),(R u124 Z1416 124),(R (R Z2327 u105 105) u125 125),Z3716⟩,⟨(R u71 Z721 71),(R u1 Z1647 1),(R Z2642 u123 123),Z4036⟩,⟨Z996,Z1852,(R u57 Z2914 57),Z996⟩⟩,⟨⟨(R u1 Z376 1),Z1263,Z2185,Z3441⟩,⟨Z577,Z1471,(R (R Z2379 u112 112) u126 126),Z3764⟩,⟨(R u1 Z798 1),(R (R Z1716 u2 2) u50 50),Z2716,Z4063⟩,⟨Z1039,(R Z1901 u69 69),(R u62 (R u57 Z2952 57) 62),Z1039⟩⟩,⟨⟨Z440,Z1345,(R u48 Z2224 48),Z3574⟩,⟨Z622,(R u62 (R u32 Z1497 32) 62),(R u48 Z2440 48),Z3831⟩,⟨(R (R Z868 u2 2) u50 50),Z1778,(R Z2752 u125 125),Z4103⟩,⟨(R u70 Z1097 70),(R u70 Z1949 70),(R u57 Z3124 57),(R u70 Z1097 70)⟩⟩,⟨⟨Z490,(R u32 Z1376 32),Z2264,Z3632⟩,⟨(R u70 Z673 70),Z1571,(R u121 Z2532 121),Z3878⟩,⟨Z935,Z1825,(R u127 Z2843 127),Z4135⟩,⟨(R u71 Z1150 71),(R u71 Z2003 71),Z3321,(R u71 Z1150 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1158,(R u56 (R u48 Z2019 48) 56),Z3335⟩,⟨Z504,Z1383,Z2278,Z3653⟩,⟨Z686,(R u127 Z1579 127),Z2615,Z4017⟩,⟨(R Z947 u67 67),Z1835,(R u127 Z2849 127),(R Z947 u67 67)⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1234 57),Z2154,Z3390⟩,⟨Z550,Z1450,(R u48 Z2333 48),Z3724⟩,⟨(R u71 Z730 71),(R u65 Z1670 65),(R u56 Z2653 56),Z4042⟩,⟨Z1003,(R Z1875 u5 5),(R u57 Z2919 57),Z1003⟩⟩,⟨⟨(R u65 Z402 65),Z1301,Z2195,Z3508⟩,⟨Z596,(R Z1480 u125 125),(R u48 Z2386 48),Z3791⟩,⟨(R u65 Z824 65),(R (R Z1743 u66 66) u114 114),Z2730,(R (R Z4070 u50 50) u114 114)⟩,⟨(R Z1051 u69 69),(R u6 Z1918 6),(R u57 Z3015 57),(R Z1051 u69 69)⟩⟩,⟨⟨Z454,Z1353,Z2232,Z3589⟩,⟨(R u6 Z635 6),(R (R Z1530 u96 96) u126 126),(R (R u48 Z2460 48) u64 64),Z3840⟩,⟨(R (R Z895 u66 66) u114 114),Z1789,(R u62 (R u56 Z2768 56) 62),Z4113⟩,⟨Z1105,(R u7 Z1962 7),(R (R u62 Z3182 62) u64 64),Z1105⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u56 (R u32 Z1178 32) 56),(R (R (R Z2062 u72 72) u112 112) u120 120),Z3351⟩,⟨Z512,(R u32 Z1392 32),Z2304,Z3666⟩,⟨(R u7 Z697 7),(R u32 Z1599 32),Z2621,Z4022⟩,⟨Z973,Z1844,(R u56 Z2869 56),Z973⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1251 121),(R (R Z2164 u105 105) u122 122),Z3417⟩,⟨Z557,Z1456,(R u62 (R u48 Z2343 48) 62),Z3741⟩,⟨(R u48 (R u32 Z749 32) 48),(R u65 Z1682 65),(R u124 Z2681 124),Z4051⟩,⟨Z1019,Z1884,(R u57 Z2925 57),Z1019⟩⟩,⟨⟨(R Z417 u105 105),(R Z1318 u122 122),Z2214,Z3521⟩,⟨Z609,(R u62 (R u32 Z1485 32) 62),(R u127 Z2420 127),Z3823⟩,⟨(R u65 Z832 65),Z1754,Z2739,Z4079⟩,⟨(R u6 Z1063 6),Z1926,(R u124 Z3098 124),(R u6 Z1063 6)⟩⟩,⟨⟨Z463,Z1365,Z2251,Z3614⟩,⟨(R u6 Z650 6),(R u32 Z1535 32),(R u57 Z2502 57),Z3866⟩,⟨Z913,(R Z1797 u67 67),Z2806,Z4118⟩,⟨(R u7 Z1124 7),(R u7 Z1974 7),(R u128 (R u127 Z3246 127) 128),(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z1214 u72 72) u96 96) u120 120),(R u57 Z2074 57),Z3373⟩,⟨(R Z521 u67 67),(R u124 Z1410 124),(R (R Z2323 u105 105) u125 125),Z3710⟩,⟨(R u71 Z714 71),(R (R u32 Z1613 32) u64 64),Z2636,Z4027⟩,⟨Z985,Z1849,(R (R u56 Z2883 56) u64 64),Z985⟩⟩,⟨⟨Z368,(R u121 Z1258 121),(R Z2169 u122 122),Z3434⟩,⟨Z574,Z1465,Z2362,Z3761⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1694,(R (R Z2696 u114 114) u120 120),(R (R Z4056 u50 50) u114 114)⟩,⟨Z1034,Z1892,(R u57 Z2929 57),Z1034⟩⟩,⟨⟨Z431,Z1322,(R Z2221 u123 123),Z3566⟩,⟨Z616,(R u32 Z1493 32),(R u127 Z2425 127),Z3828⟩,⟨Z840,Z1774,(R Z2748 u125 125),Z4084⟩,⟨(R u70 Z1091 70),(R u70 Z1941 70),(R u62 (R u57 Z3112 57) 62),(R u70 Z1091 70)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1373 u123 123),Z2258,Z3618⟩,⟨(R u70 Z667 70),(R u32 Z1540 32),(R u121 Z2528 121),Z3875⟩,⟨Z929,Z1809,(R u56 Z2812 56),Z4127⟩,⟨(R u71 Z1144 71),(R u71 Z1999 71),Z3318,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z1225 57),Z2117,Z3382⟩,⟨(R Z526 u67 67),(R u124 Z1417 124),(R (R Z2328 u105 105) u125 125),Z3718⟩,⟨(R u71 Z723 71),(R u1 Z1650 1),(R Z2644 u123 123),Z4037⟩,⟨Z998,Z1860,(R u57 Z2915 57),Z998⟩⟩,⟨⟨(R u1 Z379 1),Z1269,Z2191,Z3445⟩,⟨Z578,(R Z1476 u125 125),(R (R Z2381 u112 112) u126 126),Z3784⟩,⟨(R u1 Z802 1),Z1721,Z2721,Z4065⟩,⟨Z1041,(R Z1904 u69 69),(R u62 (R u57 Z2953 57) 62),Z1041⟩⟩,⟨⟨(R Z442 u2 2),Z1346,Z2225,Z3575⟩,⟨Z625,(R u62 Z1500 62),(R u48 Z2442 48),Z3832⟩,⟨Z873,Z1780,Z2753,Z4104⟩,⟨(R u70 Z1099 70),(R u70 Z1950 70),(R u62 Z3176 62),(R u70 Z1099 70)⟩⟩,⟨⟨Z493,Z1377,(R u124 Z2265 124),Z3635⟩,⟨(R u70 Z674 70),(R u127 Z1573 127),(R Z2537 u114 114),Z3879⟩,⟨Z937,Z1828,Z2844,(R (R Z4147 u50 50) u114 114)⟩,⟨(R u71 Z1152 71),(R u71 Z2004 71),Z3323,(R u71 Z1152 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1163,(R u56 (R u48 Z2025 48) 56),Z3337⟩,⟨Z506,(R u32 Z1386 32),Z2297,Z3654⟩,⟨(R u7 Z688 7),(R Z1581 u96 96),Z2616,Z4018⟩,⟨(R Z949 u67 67),Z1837,(R u127 Z2850 127),(R Z949 u67 67)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z1235 57),Z2156,Z3412⟩,⟨Z552,Z1451,(R u62 Z2335 62),Z3733⟩,⟨(R u71 Z732 71),(R u65 Z1673 65),(R u56 Z2654 56),Z4043⟩,⟨Z1004,Z1880,(R u57 Z2920 57),Z1004⟩⟩,⟨⟨(R u65 Z405 65),Z1303,Z2201,Z3510⟩,⟨Z599,Z1481,(R u48 Z2387 48),Z3792⟩,⟨(R u65 Z826 65),(R (R Z1744 u66 66) u114 114),Z2732,Z4071⟩,⟨(R Z1053 u69 69),(R u6 Z1920 6),(R u128 (R u124 Z3095 124) 128),(R Z1053 u69 69)⟩⟩,⟨⟨Z457,Z1354,(R u48 Z2234 48),Z3591⟩,⟨(R u6 Z638 6),(R (R Z1531 u96 96) u126 126),(R (R u48 Z2461 48) u64 64),Z3841⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1794 u67 67),(R (R (R Z2800 u114 114) u120 120) u126 126),Z4114⟩,⟨Z1110,(R u7 Z1965 7),(R u62 Z3183 62),Z1110⟩⟩⟩,⟨⟨⟨Z141,(R u56 (R u32 Z1181 32) 56),(R (R (R Z2063 u72 72) u112 112) u120 120),Z3352⟩,⟨Z513,Z1403,Z2306,Z3675⟩,⟨(R u7 Z700 7),(R (R u32 Z1609 32) u64 64),Z2623,Z4023⟩,⟨Z976,Z1846,(R u56 Z2871 56),Z976⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z1252 121),(R (R Z2166 u105 105) u122 122),Z3424⟩,⟨Z561,Z1457,(R u62 (R u48 Z2345 48) 62),Z3758⟩,⟨(R u32 Z751 32),(R u65 Z1685 65),(R u124 Z2682 124),Z4052⟩,⟨Z1022,Z1886,(R u57 Z2926 57),Z1022⟩⟩,⟨⟨Z421,(R Z1319 u122 122),(R (R Z2217 u105 105) u123 123),Z3522⟩,⟨Z610,(R u62 Z1488 62),Z2421,Z3825⟩,⟨(R u65 Z834 65),Z1760,Z2742,Z4080⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u6 Z1073 6)⟩⟩,⟨⟨Z466,(R Z1370 u123 123),(R u124 Z2252 124),Z3615⟩,⟨(R u6 Z651 6),(R u32 Z1536 32),(R u57 Z2503 57),Z3868⟩,⟨Z916,(R Z1798 u67 67),(R u56 Z2807 56),Z4123⟩,⟨(R u7 Z1127 7),(R u71 Z1988 71),(R u128 (R u127 Z3247 127) 128),(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨Z187,Z1216,(R u57 Z2076 57),Z3375⟩,⟨(R Z522 u67 67),(R u124 Z1411 124),(R (R Z2325 u105 105) u125 125),Z3713⟩,⟨(R u71 Z717 71),Z1640,Z2639,Z4032⟩,⟨Z987,Z1850,(R (R u56 Z2884 56) u64 64),Z987⟩⟩,⟨⟨(R u1 Z370 1),(R u121 Z1260 121),Z2170,Z3437⟩,⟨Z575,Z1466,(R (R Z2376 u112 112) u126 126),Z3762⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1695,Z2700,Z4057⟩,⟨Z1035,Z1895,(R u121 Z2943 121),Z1035⟩⟩,⟨⟨Z434,Z1343,(R (R Z2222 u105 105) u123 123),Z3569⟩,⟨Z618,(R u62 (R u32 Z1494 32) 62),(R u127 Z2427 127),Z3829⟩,⟨Z845,Z1775,(R Z2750 u125 125),Z4085⟩,⟨(R u70 Z1093 70),(R u70 Z1944 70),(R u57 Z3122 57),(R u70 Z1093 70)⟩⟩,⟨⟨Z474,(R Z1374 u123 123),(R u124 Z2259 124),Z3619⟩,⟨(R u70 Z668 70),Z1545,(R u121 Z2529 121),Z3876⟩,⟨Z931,Z1820,(R u56 Z2813 56),(R (R Z4133 u50 50) u114 114)⟩,⟨(R u71 Z1146 71),(R u71 Z2000 71),Z3319,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z1229 57),Z2138,Z3384⟩,⟨Z527,(R u124 Z1421 124),Z2329,Z3719⟩,⟨(R u71 Z726 71),(R u1 Z1653 1),(R Z2645 u123 123),Z4038⟩,⟨Z1000,Z1866,(R u57 Z2916 57),Z1000⟩⟩,⟨⟨(R u1 Z385 1),Z1291,Z2192,Z3446⟩,⟨Z579,(R Z1477 u125 125),Z2382,Z3786⟩,⟨(R u1 Z806 1),Z1724,Z2722,Z4066⟩,⟨Z1043,Z1905,(R u57 Z2956 57),Z1043⟩⟩,⟨⟨(R Z443 u2 2),Z1347,Z2227,Z3577⟩,⟨(R Z627 u69 69),Z1512,(R (R u48 Z2456 48) u64 64),Z3833⟩,⟨Z876,Z1783,(R u62 (R u56 Z2755 56) 62),(R (R Z4106 u50 50) u114 114)⟩,⟨(R u70 Z1100 70),(R u70 Z1951 70),(R (R u62 Z3179 62) u64 64),(R u70 Z1100 70)⟩⟩,⟨⟨(R Z495 u3 3),Z1378,(R u124 Z2269 124),Z3641⟩,⟨(R u70 Z676 70),(R u127 Z1575 127),Z2594,Z3881⟩,⟨Z939,Z1829,Z2845,(R (R Z4148 u50 50) u114 114)⟩,⟨(R u71 Z1153 71),Z2005,Z3327,(R u71 Z1153 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821666 ok1821666)
